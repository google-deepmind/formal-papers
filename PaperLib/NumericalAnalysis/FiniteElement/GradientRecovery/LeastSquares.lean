module

public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.TensorLagrange

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Discrete Least-Squares Polynomial Fitting and Nodal Polynomial-Preserving Recovery

Develops discrete least-squares polynomial approximation (DLSPA) over finite nodal sample families
in `EuclideanSpace ℝ (Fin d)` and the abstract nodal Polynomial-Preserving Recovery (PPR) gradient
operator, proving existence, uniqueness, linearity, polynomial reproduction, reindexing and spatial
pullback invariance of DLSPA, total-degree polynomial closure under directional derivatives and
gradients, and exact polynomial gradient preservation of PPR.

## Main declarations

* Discrete least-squares polynomial approximation (`DLSPA`):
  `FiniteElement.nodalEvalLM`, `FiniteElement.euclideanNodalEvalLM`,
  `FiniteElement.IsNodallyInjective`, `FiniteElement.isNodallyInjective_iff`,
  `FiniteElement.isNodallyInjective_mono`,
  `FiniteElement.isNodallyInjective_coordPolySubmodule_of_product`,
  `FiniteElement.IsDLSPA`, `FiniteElement.isDLSPA_iff_sum_sub_mul_eq_zero`,
  `FiniteElement.dlspaProj`, `FiniteElement.isDLSPA_dlspaProj`,
  `FiniteElement.isDLSPA_iff_eq_dlspaProj`, `FiniteElement.exists_unique_isDLSPA`,
  `FiniteElement.dlspaProj_nodalEvalLM`, `FiniteElement.dlspaProj_eval_eq`,
  `FiniteElement.dlspaProj_comp_equiv`, `FiniteElement.dlspaProj_comp_space`.
* Polynomial gradient closure & nodal PPR operator:
  `FiniteElement.const_mem_totalDegreePolySubmodule`,
  `FiniteElement.const_mem_coordPolySubmodule`,
  `FiniteElement.fderiv_apply_mem_totalDegreePolySubmodule`,
  `FiniteElement.gradient_coord_mem_totalDegreePolySubmodule`,
  `FiniteElement.nodalLagrangeInterp`, `FiniteElement.pprVertexFit`,
  `FiniteElement.pprVertexFitLM`, `FiniteElement.pprNodalGrad`,
  `FiniteElement.pprNodalGradLM`, `FiniteElement.pprRecoveredGrad`,
  `FiniteElement.pprRecoveredGradLM`,
  `FiniteElement.pprRecoveredGrad_eq_gradient_of_mem_totalDegreePolySubmodule`,
  `FiniteElement.pprRecoveredGrad_interp_eq_gradient`,
  `FiniteElement.pprRecoveredGrad_const_eq_zero`,
  `FiniteElement.pprRecoveredGrad_interp_const_eq_zero`.
* Non-vacuity & sharpness witnesses:
  `FiniteElement.exists_dlspa_quadratic_2d_witness`,
  `FiniteElement.exists_not_nodallyInjective_collinear_witness`.

## References

* Ferhat Sindy, Annalisa Buffa, Marco Picasso, *A Recovery-Based Error Indicator for Finite
  Difference Methods*, arXiv:2601.11308 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped BigOperators Gradient InnerProductSpace Polynomial

namespace FiniteElement

/-! ### 1. Discrete Least-Squares Polynomial Approximation (DLSPA) -/

section NodalEval

variable {d : ℕ} {ι : Type*}

/-- Linear nodal evaluation map `p ↦ (p(y_s))_{s ∈ ι}` on a function submodule `P`. -/
def nodalEvalLM (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) : P →ₗ[ℝ] (ι → ℝ) where
  toFun p s := p.val (y s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nodalEvalLM_def (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) (p : P) :
    nodalEvalLM P y p = fun s ↦ p.val (y s) := by rfl

@[simp, grind =]
theorem nodalEvalLM_apply (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) (p : P) (s : ι) :
    nodalEvalLM P y p s = p.val (y s) := by rfl

/-- Linear nodal evaluation map `p ↦ WithLp.toLp 2 (p(y_s))_{s ∈ ι}` into `EuclideanSpace ℝ ι`. -/
def euclideanNodalEvalLM (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) : P →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun p := WithLp.toLp 2 (nodalEvalLM P y p)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem euclideanNodalEvalLM_def (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) (p : P) :
    euclideanNodalEvalLM P y p = WithLp.toLp 2 (fun s ↦ p.val (y s)) := by rfl

@[simp, grind =]
theorem euclideanNodalEvalLM_apply (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) (p : P) (s : ι) :
    euclideanNodalEvalLM P y p s = p.val (y s) := by rfl

/-- Nodal injectivity (`P`-unisolvency in the overdetermined sense) of a sample family `y` on `P`,
defined as injectivity of the linear evaluation map `nodalEvalLM P y`. -/
def IsNodallyInjective (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  Function.Injective (nodalEvalLM P y)

theorem isNodallyInjective_def (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) :
    IsNodallyInjective P y = Function.Injective (nodalEvalLM P y) := by rfl

/-- Injectivity of `euclideanNodalEvalLM P y` induced by `IsNodallyInjective P y`. -/
theorem IsNodallyInjective.injective_euclideanNodalEvalLM
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} {y : ι → EuclideanSpace ℝ (Fin d)}
    (hinj : IsNodallyInjective P y) : Function.Injective (euclideanNodalEvalLM P y) :=
  fun p q h ↦ hinj (funext fun s ↦ by
    have hs := congrArg (fun v : EuclideanSpace ℝ ι ↦ v s) h
    simpa only [nodalEvalLM_apply, euclideanNodalEvalLM_apply] using hs)

/-- Characterization of `IsNodallyInjective P y` by trivial kernel: every `p ∈ P` vanishing at all
nodes `y s` vanishes identically. -/
theorem isNodallyInjective_iff {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {y : ι → EuclideanSpace ℝ (Fin d)} :
    IsNodallyInjective P y ↔ ∀ p ∈ P, (∀ s, p (y s) = 0) → p = 0 := by
  rw [isNodallyInjective_def, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  exact ⟨fun h p hp hp0 ↦ congrArg Subtype.val (h ⟨p, hp⟩ (LinearMap.mem_ker.mpr (funext hp0))),
    fun h p hp0 ↦ Subtype.ext (h p.val p.property (congr_fun (LinearMap.mem_ker.mp hp0)))⟩

/-- Nodal injectivity passes to smaller function submodules `P₁ ≤ P₂`. -/
theorem isNodallyInjective_mono {P₁ P₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {y : ι → EuclideanSpace ℝ (Fin d)} (hP : P₁ ≤ P₂) (hinj : IsNodallyInjective P₂ y) :
    IsNodallyInjective P₁ y :=
  isNodallyInjective_iff.mpr fun p hp hp0 ↦ isNodallyInjective_iff.mp hinj p (hP hp) hp0

/-- Nodal injectivity is invariant under reindexing the sample family along `e : ι' ≃ ι`. -/
theorem isNodallyInjective_comp_equiv {ι' : Type*}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} {y : ι → EuclideanSpace ℝ (Fin d)}
    (e : ι' ≃ ι) : IsNodallyInjective P (y ∘ e) ↔ IsNodallyInjective P y := by
  simp only [isNodallyInjective_iff, Function.comp_apply]
  exact ⟨fun h p hp hp0 ↦ h p hp fun s' ↦ hp0 (e s'),
    fun h p hp hp0 ↦ h p hp fun s ↦ by simpa using hp0 (e.symm s)⟩

/-- Nodal injectivity is preserved when pulling back nodes along a map `T` that induces a linear
automorphism `eP : P ≃ₗ[ℝ] P` via `(eP p).1 x = p.1 (T x)`. -/
theorem isNodallyInjective_comp_space {P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {y : ι → EuclideanSpace ℝ (Fin d)} {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (eP : P ≃ₗ[ℝ] P) (heP : ∀ (p : P) (x : EuclideanSpace ℝ (Fin d)), (eP p).val x = p.val (T x)) :
    IsNodallyInjective P (T ∘ y) ↔ IsNodallyInjective P y := by
  simp only [isNodallyInjective_iff, Function.comp_apply]
  refine ⟨fun h q hq hq0 ↦ ?_, fun h p hp hp0 ↦ ?_⟩
  · let p : P := eP.symm ⟨q, hq⟩
    have hep : eP p = ⟨q, hq⟩ := eP.apply_symm_apply ⟨q, hq⟩
    have hp_eq : p = 0 :=
        Subtype.ext (h p.val p.property fun s ↦ by rw [← heP p (y s), hep]; exact hq0 s)
    exact congrArg Subtype.val (show (⟨q, hq⟩ : P) = 0 by rw [← hep, hp_eq, map_zero])
  · have hep_eq : eP ⟨p, hp⟩ = 0 := Subtype.ext
      (h (eP ⟨p, hp⟩).val (eP ⟨p, hp⟩).property fun s ↦ by rw [heP ⟨p, hp⟩ (y s)]; exact hp0 s)
    exact congrArg Subtype.val (eP.injective (hep_eq.trans (map_zero eP).symm))

/-- Tensor-product grid unisolvency: if each coordinate `k : Fin d` supplies `m k ≥ p k + 1`
distinct univariate nodes `t k : Fin (m k) → ℝ`, then the product grid
`s ↦ WithLp.toLp 2 (fun k ↦ t k (s k))` is nodally injective on `coordPolySubmodule p`. -/
theorem isNodallyInjective_coordPolySubmodule_of_product {m p : Fin d → ℕ}
    (hmp : ∀ k, p k + 1 ≤ m k) {t : ∀ k : Fin d, Fin (m k) → ℝ}
    (ht : ∀ k, Function.Injective (t k)) :
    IsNodallyInjective (coordPolySubmodule p)
      (fun s : (∀ k : Fin d, Fin (m k)) ↦ WithLp.toLp 2 (fun k ↦ t k (s k))) := by
  let x₀ : ∀ k : Fin d, Fin (p k + 1) → ℝ := fun k j ↦ t k (Fin.castLE (hmp k) j)
  have hx₀ : ∀ k, Function.Injective (x₀ k) := fun k ↦ (ht k).comp (Fin.castLE_injective (hmp k))
  have hrepro : ∀ {q : EuclideanSpace ℝ (Fin d) → ℝ}, q ∈ coordPolySubmodule p →
      ∀ x : EuclideanSpace ℝ (Fin d),
        ∑ j : (∀ k : Fin d, Fin (p k + 1)),
          q (WithLp.toLp 2 (fun k ↦ x₀ k (j k))) *
            ∏ k : Fin d, (Lagrange.basis Finset.univ (x₀ k) (j k)).eval (x k) = q x := by
    intro q hq; rw [coordPolySubmodule_def] at hq
    refine Submodule.span_induction ?_ (fun _ ↦ by simp) ?_ ?_ hq
    · rintro _ ⟨β, hβ, rfl⟩ x
      simp only [monomialFun_def]
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun k j ↦
        (x₀ k j) ^ (β k) * (Lagrange.basis Finset.univ (x₀ k) j).eval (x k)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hdeg : (Polynomial.X ^ (β k) : ℝ[X]).degree <
          (Finset.univ : Finset (Fin (p k + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Polynomial.degree_X_pow_le (β k)).trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hβ k)))
      simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_pow,
        Polynomial.eval_X] using congrArg (Polynomial.eval (x k))
          (Lagrange.eq_interpolate (hx₀ k).injOn hdeg).symm
    · intro f g _ _ hf hg x
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hf x, hg x]
    · intro c f _ hf x
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hf x]
  rw [isNodallyInjective_iff]
  intro q hq hq0; ext x; rw [← hrepro hq x]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hq0 (fun k ↦ Fin.castLE (hmp k) (j k)), zero_mul]

end NodalEval

section DLSPA

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- `pStar ∈ P` is a Discrete Least-Squares Polynomial Approximation (DLSPA) of sample values `w`
over `(y, P)` if it minimizes `∑ s, (w s - p(y s)) ^ 2` over all `p : P`. -/
def IsDLSPA (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (pStar : P) : Prop :=
  ∀ p : P, ∑ s : ι, (w s - pStar.val (y s)) ^ 2 ≤ ∑ s : ι, (w s - p.val (y s)) ^ 2

theorem isDLSPA_def (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (pStar : P) :
    IsDLSPA P y w pStar ↔
      ∀ p : P, ∑ s : ι, (w s - pStar.val (y s)) ^ 2 ≤ ∑ s : ι, (w s - p.val (y s)) ^ 2 := by
  rfl

/-- Reformulation of `IsDLSPA` with squared absolute residuals `|w s - p(y s)| ^ 2`. -/
theorem isDLSPA_iff_sum_abs_sq_le (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (pStar : P) :
    IsDLSPA P y w pStar ↔
      ∀ p : P, ∑ s : ι, |w s - pStar.val (y s)| ^ 2 ≤ ∑ s : ι, |w s - p.val (y s)| ^ 2 := by
  simp_rw [isDLSPA_def, sq_abs]

/-- Reformulation of `IsDLSPA` in terms of the squared `L^2` norm on `EuclideanSpace ℝ ι`. -/
theorem isDLSPA_iff_norm_sq_le (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (pStar : P) :
    IsDLSPA P y w pStar ↔ ∀ p : P,
      ‖WithLp.toLp 2 w - euclideanNodalEvalLM P y pStar‖ ^ 2 ≤
        ‖WithLp.toLp 2 w - euclideanNodalEvalLM P y p‖ ^ 2 := by
  simp_rw [isDLSPA_def, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, euclideanNodalEvalLM_apply]

/-- Normal-equation (Euclidean orthogonality) characterization of `IsDLSPA`: `pStar ∈ P` minimizes
the discrete least-squares functional iff `∑ s, (w s - pStar(y s)) * q(y s) = 0` for all `q : P`. -/
theorem isDLSPA_iff_sum_sub_mul_eq_zero (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (y : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (pStar : P) :
    IsDLSPA P y w pStar ↔ ∀ q : P, ∑ s : ι, (w s - pStar.val (y s)) * q.val (y s) = 0 := by
  rw [isDLSPA_def]
  constructor
  · intro hp q
    let A : ℝ := ∑ s : ι, (w s - pStar.val (y s)) * q.val (y s)
    let B : ℝ := ∑ s : ι, (q.val (y s)) ^ 2
    rcases (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (q.val (y _))).eq_or_lt with hB0 | hB_pos
    · have hq0 : ∀ s : ι, q.val (y s) = 0 := fun s ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hB0.symm s (Finset.mem_univ s))
      exact Finset.sum_eq_zero fun s _ ↦ by rw [hq0 s, mul_zero]
    · let t : ℝ := A / B
      have hquad : ∑ s : ι, (w s - (pStar + t • q).val (y s)) ^ 2 =
          (∑ s : ι, (w s - pStar.val (y s)) ^ 2) - 2 * t * A + t ^ 2 * B := by
        have hexp : ∀ s : ι, (w s - (pStar + t • q).val (y s)) ^ 2 =
            (w s - pStar.val (y s)) ^ 2 - 2 * (t * ((w s - pStar.val (y s)) * q.val (y s))) +
              t ^ 2 * (q.val (y s)) ^ 2 := fun s ↦ by
          change (w s - (pStar.val (y s) + t * q.val (y s))) ^ 2 = _; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp [A, B]; ring
      have hle := hp (pStar + t • q)
      rw [hquad] at hle
      have hcalc : -2 * t * A + t ^ 2 * B = -(A ^ 2 / B) := by
        dsimp [t]; field_simp [hB_pos.ne']; ring
      have hdiv_le : A ^ 2 / B ≤ 0 := by linarith
      have hA_sq : A ^ 2 ≤ 0 := by rwa [div_le_iff₀ hB_pos, zero_mul] at hdiv_le
      exact sq_eq_zero_iff.mp (le_antisymm hA_sq (sq_nonneg A))
  · intro horth p
    let q : P := pStar - p
    have hexp : ∑ s : ι, (w s - p.val (y s)) ^ 2 =
        (∑ s : ι, (w s - pStar.val (y s)) ^ 2) +
          2 * (∑ s : ι, (w s - pStar.val (y s)) * q.val (y s)) + ∑ s : ι, (q.val (y s)) ^ 2 := by
      have hs : ∀ s : ι, (w s - p.val (y s)) ^ 2 =
          (w s - pStar.val (y s)) ^ 2 + 2 * ((w s - pStar.val (y s)) * q.val (y s)) +
            (q.val (y s)) ^ 2 := fun s ↦ by
        change (w s - p.val (y s)) ^ 2 = (w s - pStar.val (y s)) ^ 2 +
          2 * ((w s - pStar.val (y s)) * (pStar.val (y s) - p.val (y s))) +
          (pStar.val (y s) - p.val (y s)) ^ 2
        ring
      simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, horth q, mul_zero, add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Linear DLSPA projection operator `Π_{y, P} : (ι → ℝ) →ₗ[ℝ] P` constructed by orthogonal
projection in `EuclideanSpace ℝ ι` onto `LinearMap.range (euclideanNodalEvalLM P y)` followed by
the inverse linear equivalence of `euclideanNodalEvalLM P y`. -/
def dlspaProj (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [FiniteDimensional ℝ P]
    (y : ι → EuclideanSpace ℝ (Fin d)) (hinj : IsNodallyInjective P y) :
    (ι → ℝ) →ₗ[ℝ] P :=
  (LinearEquiv.ofInjective (euclideanNodalEvalLM P y)
      hinj.injective_euclideanNodalEvalLM).symm.toLinearMap.comp
    ((LinearMap.range (euclideanNodalEvalLM P y)).orthogonalProjectionOnto.toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap)

theorem dlspaProj_def (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [FiniteDimensional ℝ P]
    (y : ι → EuclideanSpace ℝ (Fin d)) (hinj : IsNodallyInjective P y) (w : ι → ℝ) :
    dlspaProj P y hinj w =
      (LinearEquiv.ofInjective (euclideanNodalEvalLM P y) hinj.injective_euclideanNodalEvalLM).symm
        ((LinearMap.range (euclideanNodalEvalLM P y)).orthogonalProjectionOnto
          (WithLp.toLp 2 w)) := by
  rfl

/-- `dlspaProj P y hinj w` is a DLSPA minimizer of `w` over `(y, P)`. -/
theorem isDLSPA_dlspaProj (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [FiniteDimensional ℝ P]
    (y : ι → EuclideanSpace ℝ (Fin d)) (hinj : IsNodallyInjective P y) (w : ι → ℝ) :
    IsDLSPA P y w (dlspaProj P y hinj w) := by
  rw [isDLSPA_iff_sum_sub_mul_eq_zero]
  intro q
  let W := LinearMap.range (euclideanNodalEvalLM P y)
  let eW := LinearEquiv.ofInjective (euclideanNodalEvalLM P y) hinj.injective_euclideanNodalEvalLM
  let z : W := W.orthogonalProjectionOnto (WithLp.toLp 2 w)
  have heval : euclideanNodalEvalLM P y (dlspaProj P y hinj w) =
      W.starProjection (WithLp.toLp 2 w) := by
    change (eW (eW.symm z) : EuclideanSpace ℝ ι) = W.starProjection (WithLp.toLp 2 w)
    rw [eW.apply_symm_apply]; rfl
  have horth : ⟪WithLp.toLp 2 w - W.starProjection (WithLp.toLp 2 w),
      euclideanNodalEvalLM P y q⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero (WithLp.toLp 2 w)
      (euclideanNodalEvalLM P y q) (LinearMap.mem_range_self _ q)
  rw [← heval, PiLp.inner_apply] at horth
  have hsum : ∑ s : ι, (w s - (dlspaProj P y hinj w).val (y s)) * q.val (y s) =
      ∑ s : ι, ⟪(WithLp.toLp 2 w - euclideanNodalEvalLM P y (dlspaProj P y hinj w)) s,
        (euclideanNodalEvalLM P y q) s⟫_ℝ :=
    Finset.sum_congr rfl fun s _ ↦ by
      simp [PiLp.sub_apply, euclideanNodalEvalLM_apply, mul_comm]
  rw [hsum, horth]

/-- Under nodal injectivity, `dlspaProj P y hinj w` is the unique DLSPA minimizer of `w`. -/
theorem isDLSPA_iff_eq_dlspaProj (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    [FiniteDimensional ℝ P] (y : ι → EuclideanSpace ℝ (Fin d)) (hinj : IsNodallyInjective P y)
    (w : ι → ℝ) (pStar : P) :
    IsDLSPA P y w pStar ↔ pStar = dlspaProj P y hinj w := by
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ isDLSPA_dlspaProj P y hinj w⟩
  let p₀ := dlspaProj P y hinj w
  let q : P := pStar - p₀
  have h1 := (isDLSPA_iff_sum_sub_mul_eq_zero P y w pStar).mp hp q
  have h2 := (isDLSPA_iff_sum_sub_mul_eq_zero P y w p₀).mp (isDLSPA_dlspaProj P y hinj w) q
  have hsq : ∑ s : ι, (q.val (y s)) ^ 2 = 0 := by
    have hdiff : ∑ s : ι, (q.val (y s)) ^ 2 =
        (∑ s : ι, (w s - p₀.val (y s)) * q.val (y s)) -
          ∑ s : ι, (w s - pStar.val (y s)) * q.val (y s) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change (pStar.val (y s) - p₀.val (y s)) ^ 2 =
        (w s - p₀.val (y s)) * (pStar.val (y s) - p₀.val (y s)) -
          (w s - pStar.val (y s)) * (pStar.val (y s) - p₀.val (y s))
      ring
    rw [hdiff, h2, h1, sub_zero]
  have hq0 : nodalEvalLM P y q = 0 := funext fun s ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq s (Finset.mem_univ s))
  exact sub_eq_zero.mp (hinj (hq0.trans (map_zero (nodalEvalLM P y)).symm))

/-- Existence and uniqueness of the DLSPA minimizer for every `w : ι → ℝ`. -/
theorem exists_unique_isDLSPA (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    [FiniteDimensional ℝ P] (y : ι → EuclideanSpace ℝ (Fin d)) (hinj : IsNodallyInjective P y)
    (w : ι → ℝ) : ∃! pStar : P, IsDLSPA P y w pStar :=
  ⟨dlspaProj P y hinj w, isDLSPA_dlspaProj P y hinj w,
    fun p hp ↦ (isDLSPA_iff_eq_dlspaProj P y hinj w p).mp hp⟩

@[simp, grind =]
theorem dlspaProj_nodalEvalLM (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    [FiniteDimensional ℝ P] (y : ι → EuclideanSpace ℝ (Fin d)) (hinj : IsNodallyInjective P y)
    (p : P) : dlspaProj P y hinj (nodalEvalLM P y p) = p := by
  symm; rw [← isDLSPA_iff_eq_dlspaProj]; intro q
  simp only [nodalEvalLM_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact polynomial reproduction: for every `p ∈ P`, fitting the exact nodal samples
`s ↦ p (y s)` recovers `p`. -/
theorem dlspaProj_eval_eq (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [FiniteDimensional ℝ P]
    (y : ι → EuclideanSpace ℝ (Fin d)) (hinj : IsNodallyInjective P y)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ P) :
    (dlspaProj P y hinj (fun s ↦ p (y s))).val = p :=
  congrArg Subtype.val (dlspaProj_nodalEvalLM P y hinj ⟨p, hp⟩)

/-- Reindexing invariance of `dlspaProj` across `e : ι' ≃ ι`. -/
theorem dlspaProj_comp_equiv {ι' : Type*} [Fintype ι']
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [FiniteDimensional ℝ P]
    (y : ι → EuclideanSpace ℝ (Fin d)) (hinj : IsNodallyInjective P y) (e : ι' ≃ ι)
    (hinj' : IsNodallyInjective P (y ∘ e)) (w : ι → ℝ) :
    dlspaProj P (y ∘ e) hinj' (w ∘ e) = dlspaProj P y hinj w := by
  symm; rw [← isDLSPA_iff_eq_dlspaProj]; intro q
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp e (fun s ↦ (w s - (dlspaProj P y hinj w).val (y s)) ^ 2),
    Equiv.sum_comp e (fun s ↦ (w s - q.val (y s)) ^ 2)]
  exact isDLSPA_dlspaProj P y hinj w q

/-- Pullback covariance of `dlspaProj` as an identity in `P`: if `eP : P ≃ₗ[ℝ] P` is induced by
precomposition with `T`, then `eP (dlspaProj P (T ∘ y) hinj' w) = dlspaProj P y hinj w`. -/
theorem map_dlspaProj_comp_space (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    [FiniteDimensional ℝ P] (y : ι → EuclideanSpace ℝ (Fin d)) (hinj : IsNodallyInjective P y)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (eP : P ≃ₗ[ℝ] P)
    (heP : ∀ (p : P) (x : EuclideanSpace ℝ (Fin d)), (eP p).val x = p.val (T x))
    (hinj' : IsNodallyInjective P (T ∘ y)) (w : ι → ℝ) :
    eP (dlspaProj P (T ∘ y) hinj' w) = dlspaProj P y hinj w := by
  suffices h : eP.symm (dlspaProj P y hinj w) = dlspaProj P (T ∘ y) hinj' w by
    rw [← h, eP.apply_symm_apply]
  rw [← isDLSPA_iff_eq_dlspaProj]; intro q
  have hlhs : ∀ s : ι, (eP.symm (dlspaProj P y hinj w)).val ((T ∘ y) s) =
      (dlspaProj P y hinj w).val (y s) := fun s ↦ by
    rw [Function.comp_apply, ← heP _ (y s), eP.apply_symm_apply]
  have hrhs : ∀ s : ι, q.val ((T ∘ y) s) = (eP q).val (y s) := fun s ↦ (heP q (y s)).symm
  simp_rw [hlhs, hrhs]
  exact isDLSPA_dlspaProj P y hinj w (eP q)

/-- Pointwise spatial pullback covariance of `dlspaProj`: under `(eP p).1 x = p.1 (T x)`,
`(dlspaProj P (T ∘ y) hinj' w).1 (T x) = (dlspaProj P y hinj w).1 x`. -/
theorem dlspaProj_comp_space (P : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    [FiniteDimensional ℝ P] (y : ι → EuclideanSpace ℝ (Fin d)) (hinj : IsNodallyInjective P y)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (eP : P ≃ₗ[ℝ] P)
    (heP : ∀ (p : P) (x : EuclideanSpace ℝ (Fin d)), (eP p).val x = p.val (T x))
    (hinj' : IsNodallyInjective P (T ∘ y)) (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (dlspaProj P (T ∘ y) hinj' w).val (T x) = (dlspaProj P y hinj w).val x := by
  rw [← heP (dlspaProj P (T ∘ y) hinj' w) x, map_dlspaProj_comp_space P y hinj eP heP hinj' w]

end DLSPA

/-! ### 2. Polynomial Gradient Closure and Nodal PPR Operator -/

section PolyGradientClosure

/-- Constant functions belong to `totalDegreePolySubmodule d r` for all `d, r : ℕ`. -/
theorem const_mem_totalDegreePolySubmodule (d r : ℕ) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ totalDegreePolySubmodule d r := by
  have heq : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = c • monomialFun (fun _ ↦ 0) := by
    ext x; simp [monomialFun_def]
  rw [heq]
  exact Submodule.smul_mem _ c (monomialFun_mem_totalDegreePolySubmodule (by simp))

/-- Constant functions belong to `coordPolySubmodule p` for any coordinate degree bound `p`. -/
theorem const_mem_coordPolySubmodule {d : ℕ} (p : Fin d → ℕ) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ coordPolySubmodule p :=
  totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ Nat.zero_le _)
    (const_mem_totalDegreePolySubmodule d 0 c)

private theorem hasFDerivAt_monomialFun {d : ℕ} (α : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (monomialFun α)
      (∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, (x j) ^ (α j)) •
        ((α i • (x i) ^ (α i - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)) x := by
  have hfun : monomialFun α = fun y : EuclideanSpace ℝ (Fin d) ↦
      ∏ i ∈ (Finset.univ : Finset (Fin d)),
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i y) ^ (α i) :=
    funext fun y ↦ monomialFun_def α y
  rw [hfun]
  exact HasFDerivAt.finsetProd fun i _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt.pow (α i)

private theorem fderiv_monomialFun_apply {d : ℕ} (α : Fin d → ℕ)
    (v x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (monomialFun α) x v =
      ∑ i : Fin d, (v i * (α i : ℝ)) *
        monomialFun (Function.update α i (α i - 1)) x := by
  rw [(hasFDerivAt_monomialFun α x).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply,
    nsmul_eq_mul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos (α i) with h0 | hpos
  · simp [h0]
  · have hprod : (x i) ^ (α i - 1) * ∏ j ∈ Finset.univ.erase i, (x j) ^ (α j) =
        monomialFun (Function.update α i (α i - 1)) x := by
      rw [monomialFun_def, ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (x j) ^ (Function.update α i (α i - 1) j)) (Finset.mem_univ i)]
      have herase : ∏ j ∈ Finset.univ.erase i, (x j) ^ (Function.update α i (α i - 1) j) =
          ∏ j ∈ Finset.univ.erase i, (x j) ^ (α j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Function.update_self, herase]
    calc (∏ j ∈ Finset.univ.erase i, (x j) ^ (α j)) * ((α i : ℝ) * (x i) ^ (α i - 1) * v i)
        = (v i * (α i : ℝ)) * ((x i) ^ (α i - 1) * ∏ j ∈ Finset.univ.erase i, (x j) ^ (α j)) := by
          ring
      _ = (v i * (α i : ℝ)) * monomialFun (Function.update α i (α i - 1)) x := by rw [hprod]

/-- Every directional derivative `x ↦ fderiv ℝ p x v` maps `totalDegreePolySubmodule d (r + 1)`
into `totalDegreePolySubmodule d r`. -/
theorem fderiv_apply_mem_totalDegreePolySubmodule {d r : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d (r + 1))
    (v : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ fderiv ℝ p x v) ∈ totalDegreePolySubmodule d r := by
  rw [totalDegreePolySubmodule_def] at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨α, hα, rfl⟩
    have hfun : (fun x ↦ fderiv ℝ (monomialFun α) x v) =
        ∑ i : Fin d, (v i * (α i : ℝ)) • monomialFun (Function.update α i (α i - 1)) := by
      ext x; rw [fderiv_monomialFun_apply, Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos (α i) with h0 | hpos
    · simp [h0]
    · refine Submodule.smul_mem _ _ (monomialFun_mem_totalDegreePolySubmodule ?_)
      have hsum : ∑ j : Fin d, Function.update α i (α i - 1) j + 1 = ∑ j : Fin d, α j := by
        rw [← Finset.add_sum_erase Finset.univ (Function.update α i (α i - 1)) (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)]
        have herase : ∑ j ∈ Finset.univ.erase i, Function.update α i (α i - 1) j =
            ∑ j ∈ Finset.univ.erase i, α j :=
          Finset.sum_congr rfl fun j hj ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hj) (α i - 1) α
        rw [Function.update_self, herase]; omega
      omega
  · have h0 : (fun x : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → ℝ) x v) = 0 := by ext x; simp
    rw [h0]; exact (totalDegreePolySubmodule d r).zero_mem
  · intro f g hf_mem hg_mem hf hg
    rw [← totalDegreePolySubmodule_def] at hf_mem hg_mem
    have hfd := (contDiff_of_mem_totalDegreePolySubmodule hf_mem).differentiable (by simp)
    have hgd := (contDiff_of_mem_totalDegreePolySubmodule hg_mem).differentiable (by simp)
    have hadd : (fun x ↦ fderiv ℝ (f + g) x v) =
        (fun x ↦ fderiv ℝ f x v) + (fun x ↦ fderiv ℝ g x v) := by
      ext x; rw [fderiv_add (hfd x) (hgd x), FunLike.coe_add, Pi.add_apply, Pi.add_apply]
    rw [hadd]; exact Submodule.add_mem _ hf hg
  · intro c f hf_mem hf
    rw [← totalDegreePolySubmodule_def] at hf_mem
    have hfd := (contDiff_of_mem_totalDegreePolySubmodule hf_mem).differentiable (by simp)
    have hsmul : (fun x ↦ fderiv ℝ (c • f) x v) = c • (fun x ↦ fderiv ℝ f x v) := by
      ext x; rw [fderiv_const_smul (hfd x), FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply]
    rw [hsmul]; exact Submodule.smul_mem _ c hf

private theorem gradient_apply_coord {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∇ f x) k = fderiv ℝ f x (WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)) := by
  let ek : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)
  have h := inner_gradient_left (𝕜 := ℝ) (f := f) (x := x) (y := ek)
  rw [PiLp.inner_apply] at h
  have hsum : ∑ i : Fin d, ⟪(∇ f x) i, ek i⟫_ℝ = (∇ f x) k := by
    rw [Finset.sum_eq_single k]
    · simp [ek]
    · intro i _ hik; simp [ek, hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum] at h
  exact h

/-- Every coordinate component `x ↦ (∇ p x) k` of the Euclidean gradient maps
`totalDegreePolySubmodule d (r + 1)` into `totalDegreePolySubmodule d r`. -/
theorem gradient_coord_mem_totalDegreePolySubmodule {d r : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d (r + 1)) (k : Fin d) :
    (fun x ↦ (∇ p x) k) ∈ totalDegreePolySubmodule d r := by
  have heq : (fun x ↦ (∇ p x) k) =
      fun x ↦ fderiv ℝ p x (WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)) :=
    funext fun x ↦ gradient_apply_coord p x k
  rw [heq]
  exact fderiv_apply_mem_totalDegreePolySubmodule hp _

end PolyGradientClosure

section NodalInterp

/-- Abstract nodal Lagrange interpolant `(I_h u)(x) = ∑ i, u(z_i) * φ_i(x)` associated with nodes
`z : J → EuclideanSpace ℝ (Fin d)` and basis functions `φ : J → EuclideanSpace ℝ (Fin d) → ℝ`. -/
def nodalLagrangeInterp {d : ℕ} {J : Type*} [Fintype J]
    (φ : J → EuclideanSpace ℝ (Fin d) → ℝ) (z : J → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : J, u (z i) * φ i x

@[simp, grind =]
theorem nodalLagrangeInterp_apply {d : ℕ} {J : Type*} [Fintype J]
    (φ : J → EuclideanSpace ℝ (Fin d) → ℝ) (z : J → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nodalLagrangeInterp φ z u x = ∑ i : J, u (z i) * φ i x := by rfl

/-- Kronecker-delta nodal interpolation identity `(I_h u)(z_j) = u(z_j)`. -/
theorem nodalLagrangeInterp_node {d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {φ : J → EuclideanSpace ℝ (Fin d) → ℝ} {z : J → EuclideanSpace ℝ (Fin d)}
    (hφ_kron : ∀ i j, φ i (z j) = if i = j then 1 else 0)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : J) :
    nodalLagrangeInterp φ z u (z j) = u (z j) := by
  simp only [nodalLagrangeInterp_apply, hφ_kron, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Compatibility with the Cartesian tensor-product Lagrange interpolant `tensorLagrangeInterp`. -/
theorem nodalLagrangeInterp_tensorLagrangeBasis {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (r : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    nodalLagrangeInterp (tensorLagrangeBasis a b M r) (cartesianNode a b M r) u =
      tensorLagrangeInterp a b M r u := by
  ext x; rw [nodalLagrangeInterp_apply, tensorLagrangeInterp_apply, tensorLagrangeFun_apply]

end NodalInterp

section PPR

private theorem gradient_add_of_differentiableAt {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (f + g) x = ∇ f x + ∇ g x := by
  ext k
  rw [PiLp.add_apply, gradient_apply_coord, gradient_apply_coord, gradient_apply_coord,
    fderiv_add hf hg, FunLike.coe_add, Pi.add_apply]

private theorem gradient_smul_of_differentiableAt {d : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) : ∇ (c • f) x = c • ∇ f x := by
  ext k
  rw [PiLp.smul_apply, gradient_apply_coord, gradient_apply_coord,
    fderiv_const_smul hf, FunLike.coe_smul, Pi.smul_apply]

section VertexFit

variable {d : ℕ} {V : Type*} {ι : V → Type*} [∀ v, Fintype (ι v)]

/-- Vertex-patch DLSPA polynomial fit `p_v[u] ∈ P v` for a function `u` at mesh vertex `v : V`. -/
def pprVertexFit (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    [∀ v, FiniteDimensional ℝ (P v)] (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d))
    (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (v : V) : P v :=
  dlspaProj (P v) (y v) (hinj v) (fun s ↦ u (y v s))

theorem pprVertexFit_apply (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    [∀ v, FiniteDimensional ℝ (P v)] (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d))
    (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (v : V) :
    pprVertexFit P y hinj u v = dlspaProj (P v) (y v) (hinj v) (fun s ↦ u (y v s)) := by rfl

/-- Bundled linear map `u ↦ pprVertexFit P y hinj u` sending functions to vertex-patch fits. -/
def pprVertexFitLM (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    [∀ v, FiniteDimensional ℝ (P v)] (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d))
    (hinj : ∀ v, IsNodallyInjective (P v) (y v)) :
    (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ∀ v : V, P v where
  toFun := pprVertexFit P y hinj
  map_add' u₁ u₂ := funext fun v ↦
    map_add (dlspaProj (P v) (y v) (hinj v)) (fun s ↦ u₁ (y v s)) (fun s ↦ u₂ (y v s))
  map_smul' c u := funext fun v ↦
    map_smul (dlspaProj (P v) (y v) (hinj v)) c (fun s ↦ u (y v s))

@[simp, grind =]
theorem pprVertexFitLM_apply (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    [∀ v, FiniteDimensional ℝ (P v)] (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d))
    (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (v : V) :
    pprVertexFitLM P y hinj u v = pprVertexFit P y hinj u v := by rfl

/-- Locality of `pprVertexFit`: the fit at vertex `v` depends only on `u` at patch nodes `y v s`. -/
theorem pprVertexFit_congr (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    [∀ v, FiniteDimensional ℝ (P v)] (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d))
    (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} {v : V} (hu : ∀ s, u₁ (y v s) = u₂ (y v s)) :
    pprVertexFit P y hinj u₁ v = pprVertexFit P y hinj u₂ v := by
  rw [pprVertexFit_apply, pprVertexFit_apply, funext hu]

end VertexFit

section NodalGrad

variable {d : ℕ} {J V : Type*} [Fintype V] {ι : V → Type*} [∀ v, Fintype (ι v)]

/-- Recovered nodal gradient `(G_h u)(z_i) = ∑ v, w i v • ∇ (p_v[u])(z_i)` at mesh node `i : J`. -/
def pprNodalGrad (z : J → EuclideanSpace ℝ (Fin d))
    (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [∀ v, FiniteDimensional ℝ (P v)]
    (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)) (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (w : J → V → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : J) : EuclideanSpace ℝ (Fin d) :=
  ∑ v : V, w i v • ∇ (pprVertexFit P y hinj u v).val (z i)

theorem pprNodalGrad_apply (z : J → EuclideanSpace ℝ (Fin d))
    (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [∀ v, FiniteDimensional ℝ (P v)]
    (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)) (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (w : J → V → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : J) :
    pprNodalGrad z P y hinj w u i = ∑ v : V, w i v • ∇ (pprVertexFit P y hinj u v).val (z i) := by
  rfl

/-- Bundled linear map `u ↦ pprNodalGrad z P y hinj w u` when every fitting space `P v` consists of
everywhere-differentiable functions on `EuclideanSpace ℝ (Fin d)`. -/
def pprNodalGradLM (z : J → EuclideanSpace ℝ (Fin d))
    (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [∀ v, FiniteDimensional ℝ (P v)]
    (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)) (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (hP : ∀ v, ∀ q ∈ P v, Differentiable ℝ q) (w : J → V → ℝ) :
    (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (J → EuclideanSpace ℝ (Fin d)) where
  toFun := pprNodalGrad z P y hinj w
  map_add' u₁ u₂ := funext fun i ↦ by
    simp only [pprNodalGrad_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hfit := congr_fun (map_add (pprVertexFitLM P y hinj) u₁ u₂) v
    simp only [pprVertexFitLM_apply, Pi.add_apply] at hfit
    rw [hfit, Submodule.coe_add,
      gradient_add_of_differentiableAt (hP v _ (pprVertexFit P y hinj u₁ v).property (z i))
        (hP v _ (pprVertexFit P y hinj u₂ v).property (z i)), smul_add]
  map_smul' c u := funext fun i ↦ by
    simp only [pprNodalGrad_apply, RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hfit := congr_fun (map_smul (pprVertexFitLM P y hinj) c u) v
    simp only [pprVertexFitLM_apply, Pi.smul_apply] at hfit
    rw [hfit, Submodule.coe_smul_of_tower,
      gradient_smul_of_differentiableAt c (hP v _ (pprVertexFit P y hinj u v).property
          (z i)), smul_comm]

@[simp, grind =]
theorem pprNodalGradLM_apply (z : J → EuclideanSpace ℝ (Fin d))
    (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [∀ v, FiniteDimensional ℝ (P v)]
    (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)) (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (hP : ∀ v, ∀ q ∈ P v, Differentiable ℝ q) (w : J → V → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : J) :
    pprNodalGradLM z P y hinj hP w u i = pprNodalGrad z P y hinj w u i := by rfl

/-- Locality of `pprNodalGrad`: `(G_h u)(z_i)` depends only on `u` at patch nodes `y v s` for
vertices `v` with `w i v ≠ 0`. -/
theorem pprNodalGrad_congr (z : J → EuclideanSpace ℝ (Fin d))
    (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [∀ v, FiniteDimensional ℝ (P v)]
    (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)) (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (w : J → V → ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} {i : J}
    (hu : ∀ v, w i v ≠ 0 → ∀ s, u₁ (y v s) = u₂ (y v s)) :
    pprNodalGrad z P y hinj w u₁ i = pprNodalGrad z P y hinj w u₂ i := by
  rw [pprNodalGrad_apply, pprNodalGrad_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hw : w i v = 0
  · simp [hw]
  · rw [pprVertexFit_congr P y hinj (hu v hw)]

end NodalGrad

section RecoveredGrad

variable {d : ℕ} {J V : Type*} [Fintype J] [Fintype V] {ι : V → Type*} [∀ v, Fintype (ι v)]

/-- Global PPR recovered gradient `(G_h u)(x) = ∑ i, φ_i(x) • (G_h u)(z_i)`. -/
def pprRecoveredGrad (z : J → EuclideanSpace ℝ (Fin d)) (φ : J → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [∀ v, FiniteDimensional ℝ (P v)]
    (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)) (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (w : J → V → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : J, φ i x • pprNodalGrad z P y hinj w u i

theorem pprRecoveredGrad_apply (z : J → EuclideanSpace ℝ (Fin d))
    (φ : J → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [∀ v, FiniteDimensional ℝ (P v)]
    (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)) (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (w : J → V → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pprRecoveredGrad z φ P y hinj w u x = ∑ i : J, φ i x • pprNodalGrad z P y hinj w u i := by rfl

/-- Bundled linear global PPR gradient recovery operator `G_h : (ℝ^d → ℝ) →ₗ[ℝ] (ℝ^d → ℝ^d)` when
every fitting space `P v` consists of differentiable functions. -/
def pprRecoveredGradLM (z : J → EuclideanSpace ℝ (Fin d)) (φ : J → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [∀ v, FiniteDimensional ℝ (P v)]
    (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)) (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (hP : ∀ v, ∀ q ∈ P v, Differentiable ℝ q) (w : J → V → ℝ) :
    (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) where
  toFun := pprRecoveredGrad z φ P y hinj w
  map_add' u₁ u₂ := funext fun x ↦ by
    simp only [pprRecoveredGrad_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnod := congr_fun (map_add (pprNodalGradLM z P y hinj hP w) u₁ u₂) i
    simp only [pprNodalGradLM_apply, Pi.add_apply] at hnod
    rw [hnod, smul_add]
  map_smul' c u := funext fun x ↦ by
    simp only [pprRecoveredGrad_apply, RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnod := congr_fun (map_smul (pprNodalGradLM z P y hinj hP w) c u) i
    simp only [pprNodalGradLM_apply, Pi.smul_apply] at hnod
    rw [hnod, smul_comm]

@[simp, grind =]
theorem pprRecoveredGradLM_apply (z : J → EuclideanSpace ℝ (Fin d))
    (φ : J → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [∀ v, FiniteDimensional ℝ (P v)]
    (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)) (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (hP : ∀ v, ∀ q ∈ P v, Differentiable ℝ q) (w : J → V → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pprRecoveredGradLM z φ P y hinj hP w u x = pprRecoveredGrad z φ P y hinj w u x := by rfl

/-- Locality of `pprRecoveredGrad`: `(G_h u)(x)` depends only on `u` at patch nodes `y v s` with
`φ i x ≠ 0` and `w i v ≠ 0`. -/
theorem pprRecoveredGrad_congr (z : J → EuclideanSpace ℝ (Fin d))
    (φ : J → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [∀ v, FiniteDimensional ℝ (P v)]
    (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)) (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (w : J → V → ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, φ i x ≠ 0 → ∀ v, w i v ≠ 0 → ∀ s, u₁ (y v s) = u₂ (y v s)) :
    pprRecoveredGrad z φ P y hinj w u₁ x = pprRecoveredGrad z φ P y hinj w u₂ x := by
  rw [pprRecoveredGrad_apply, pprRecoveredGrad_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hφ : φ i x = 0
  · simp [hφ]
  · rw [pprNodalGrad_congr z P y hinj w (hu i hφ)]

/-- Polynomial gradient preservation for any discrete function `uh` agreeing at all mesh nodes `z j`
with `p ∈ totalDegreePolySubmodule d (r + 1)`. -/
theorem pprRecoveredGrad_eq_gradient_of_mem_totalDegreePolySubmodule {r : ℕ}
    {z : J → EuclideanSpace ℝ (Fin d)} {φ : J → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} [∀ v, FiniteDimensional ℝ (P v)]
    {y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)} (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    {w : J → V → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hyz : ∀ v s, ∃ j, y v s = z j) (hPw : ∀ i, ∑ v : V, w i v = 1)
    (hP_sup : ∀ v, totalDegreePolySubmodule d (r + 1) ≤ P v)
    (hφ_repro : ∀ q ∈ totalDegreePolySubmodule d r, ∀ x ∈ D, ∑ i : J, q (z i) * φ i x = q x)
    {p uh : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d (r + 1))
    (huh : ∀ j, uh (z j) = p (z j)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    pprRecoveredGrad z φ P y hinj w uh x = ∇ p x := by
  have hfit : ∀ v : V, (pprVertexFit P y hinj uh v).val = p := fun v ↦ by
    have hsam : (fun s ↦ uh (y v s)) = fun s ↦ p (y v s) := funext fun s ↦ by
      obtain ⟨j, hj⟩ := hyz v s; rw [hj, huh j]
    rw [pprVertexFit_apply, hsam]
    exact dlspaProj_eval_eq (P v) (y v) (hinj v) (hP_sup v hp)
  have hnod : ∀ i : J, pprNodalGrad z P y hinj w uh i = ∇ p (z i) := fun i ↦ by
    rw [pprNodalGrad_apply]; simp_rw [hfit, ← Finset.sum_smul, hPw i, one_smul]
  ext k
  rw [pprRecoveredGrad_apply]
  simp_rw [hnod]
  have hcoord : (∑ i : J, φ i x • ∇ p (z i)) k = ∑ i : J, (∇ p (z i)) k * φ i x := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcoord]
  exact hφ_repro (fun y₀ ↦ (∇ p y₀) k) (gradient_coord_mem_totalDegreePolySubmodule hp k) x hx

/-- Polynomial preservation of the PPR operator: under Kronecker-delta nodal interpolation, patch
nodal inclusion in `{z j}`, unit weight sums, `totalDegreePolySubmodule d (r + 1) ≤ P v`, and
degree-`r` basis reproduction on `D`, `G_h (I_h p) x = ∇ p x` for every
`p ∈ totalDegreePolySubmodule d (r + 1)` and `x ∈ D`. -/
theorem pprRecoveredGrad_interp_eq_gradient {r : ℕ} [DecidableEq J]
    {z : J → EuclideanSpace ℝ (Fin d)} {φ : J → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} [∀ v, FiniteDimensional ℝ (P v)]
    {y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)} (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    {w : J → V → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hφ_kron : ∀ i j, φ i (z j) = if i = j then 1 else 0)
    (hyz : ∀ v s, ∃ j, y v s = z j) (hPw : ∀ i, ∑ v : V, w i v = 1)
    (hP_sup : ∀ v, totalDegreePolySubmodule d (r + 1) ≤ P v)
    (hφ_repro : ∀ q ∈ totalDegreePolySubmodule d r, ∀ x ∈ D, ∑ i : J, q (z i) * φ i x = q x)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d (r + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    pprRecoveredGrad z φ P y hinj w (nodalLagrangeInterp φ z p) x = ∇ p x :=
  pprRecoveredGrad_eq_gradient_of_mem_totalDegreePolySubmodule hinj hyz hPw hP_sup hφ_repro hp
    (nodalLagrangeInterp_node hφ_kron p) hx

/-- Constant annihilation of `pprRecoveredGrad`: whenever every vertex fitting space `P v` contains
constants (`totalDegreePolySubmodule d r ≤ P v`), `G_h (fun _ ↦ c) x = 0` everywhere. -/
theorem pprRecoveredGrad_const_eq_zero {r : ℕ}
    (z : J → EuclideanSpace ℝ (Fin d)) (φ : J → EuclideanSpace ℝ (Fin d) → ℝ)
    {P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} [∀ v, FiniteDimensional ℝ (P v)]
    (y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)) (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (w : J → V → ℝ) (hP_sup : ∀ v, totalDegreePolySubmodule d r ≤ P v)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pprRecoveredGrad z φ P y hinj w (fun _ ↦ c) x = 0 := by
  have hfit : ∀ v : V, (pprVertexFit P y hinj (fun _ ↦ c) v).val = fun _ ↦ c := fun v ↦
    dlspaProj_eval_eq (P v) (y v) (hinj v) (hP_sup v (const_mem_totalDegreePolySubmodule d r c))
  rw [pprRecoveredGrad_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [pprNodalGrad_apply]; simp [hfit, gradient_fun_const]

/-- Constant-interpolant annihilation of `pprRecoveredGrad`: under Kronecker-delta nodal
interpolation and patch nodal inclusion in `{z j}`, `G_h (I_h (fun _ ↦ c)) x = 0` everywhere. -/
theorem pprRecoveredGrad_interp_const_eq_zero {r : ℕ} [DecidableEq J]
    {z : J → EuclideanSpace ℝ (Fin d)} {φ : J → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : V → Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} [∀ v, FiniteDimensional ℝ (P v)]
    {y : ∀ v, ι v → EuclideanSpace ℝ (Fin d)} (hinj : ∀ v, IsNodallyInjective (P v) (y v))
    (w : J → V → ℝ) (hφ_kron : ∀ i j, φ i (z j) = if i = j then 1 else 0)
    (hyz : ∀ v s, ∃ j, y v s = z j) (hP_sup : ∀ v, totalDegreePolySubmodule d r ≤ P v)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pprRecoveredGrad z φ P y hinj w (nodalLagrangeInterp φ z (fun _ ↦ c)) x = 0 := by
  have hcongr : pprRecoveredGrad z φ P y hinj w (nodalLagrangeInterp φ z (fun _ ↦ c)) x =
      pprRecoveredGrad z φ P y hinj w (fun _ ↦ c) x :=
    pprRecoveredGrad_congr z φ P y hinj w fun _ _ v _ s ↦ by
      obtain ⟨j, hj⟩ := hyz v s; rw [hj, nodalLagrangeInterp_node hφ_kron]
  rw [hcongr]
  exact pprRecoveredGrad_const_eq_zero z φ y hinj w hP_sup c x

end RecoveredGrad

end PPR

/-! ### 3. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

private theorem gradient_sq_first_coord (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) x = WithLp.toLp 2 ![2 * x 0, 0] := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) = monomialFun ![2, 0] := by
    ext y; simp [monomialFun_def, Fin.prod_univ_two]
  rw [heq]
  ext k
  rw [gradient_apply_coord, fderiv_monomialFun_apply, Fin.sum_univ_two]
  fin_cases k
  · simp [monomialFun_def, Fin.prod_univ_two, mul_comm]
  · simp [monomialFun_def, Fin.prod_univ_two]

/-- Concrete 2D witness on `[0, 1]^2`: the `3 × 3` Cartesian grid (`M = ![2, 2]`, `r = 1`) is
nodally injective on both `coordPolySubmodule (fun _ ↦ 2)` (`Q_2`) and
`totalDegreePolySubmodule 2 2` (`P_2`), `dlspaProj` reproduces `x₀^2 + x₁`, and the `2 × 2`
Cartesian bilinear (`Q_1`) PPR operator recovers the exact non-zero gradient `(2 * x₀, 0)` of
`x₀^2` from its piecewise-bilinear nodal interpolant across `(0, 1)^2`. -/
theorem exists_dlspa_quadratic_2d_witness :
    let z := cartesianNode (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1
    let φ := tensorLagrangeBasis (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1
    let P2 := coordPolySubmodule (fun _ : Fin 2 ↦ 2)
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + x 1
    let p0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    ∃ (hinjQ : IsNodallyInjective P2 z)
      (hinjP : IsNodallyInjective (totalDegreePolySubmodule 2 2) z),
      (dlspaProj P2 z hinjQ (fun ν ↦ q (z ν))).val = q ∧
      (dlspaProj (totalDegreePolySubmodule 2 2) z hinjP (fun ν ↦ q (z ν))).val = q ∧
      (∀ x ∈ openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ),
        pprRecoveredGrad z φ (fun _ : CartesianNodeIdx ![2, 2] 1 ↦ P2) (fun _ ↦ z) (fun _ ↦ hinjQ)
          (fun i v ↦ if i = v then 1 else 0) (nodalLagrangeInterp φ z p0) x =
          WithLp.toLp 2 ![2 * x 0, 0]) ∧
      ∇ p0 (WithLp.toLp 2 ![1 / 3, 1 / 4]) ≠ 0 := by
  intro z φ P2 q p0
  have hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k := fun _ ↦ zero_lt_one
  have hM : ∀ k : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> decide
  have hz_eq : z = fun s : CartesianNodeIdx ![2, 2] 1 ↦
      WithLp.toLp 2 (fun k ↦ uniformNode1D ((0 : Fin 2 → ℝ) k) ((1 : Fin 2 → ℝ) k)
        ((![2, 2] : Fin 2 → ℕ) k) 1 (s k)) := by
    funext s; ext k; exact cartesianNode_apply _ _ _ _ s k
  have hinjQ : IsNodallyInjective P2 z := by
    rw [hz_eq]
    exact isNodallyInjective_coordPolySubmodule_of_product
      (m := fun k ↦ 1 * (![2, 2] : Fin 2 → ℕ) k + 1) (p := fun _ ↦ 2)
      (fun k ↦ by fin_cases k <;> decide)
      (fun k ↦ injective_uniformNode1D (hab k) ((![2, 2] : Fin 2 → ℕ) k) 1)
  have hinjP : IsNodallyInjective (totalDegreePolySubmodule 2 2) z :=
    isNodallyInjective_mono (totalDegreePolySubmodule_le_coordPolySubmodule fun _ ↦ le_rfl) hinjQ
  have hp0_mem : p0 ∈ totalDegreePolySubmodule 2 2 := by
    have hp0_eq : p0 = monomialFun ![2, 0] := by
      ext x; simp [p0, monomialFun_def, Fin.prod_univ_two]
    rw [hp0_eq]; exact monomialFun_mem_totalDegreePolySubmodule (by decide)
  have hq_memP : q ∈ totalDegreePolySubmodule 2 2 := by
    have hq_eq : q = p0 + monomialFun ![0, 1] := by
      ext x; simp [q, p0, monomialFun_def, Fin.prod_univ_two]
    rw [hq_eq]
    exact Submodule.add_mem _ hp0_mem (monomialFun_mem_totalDegreePolySubmodule (by decide))
  have hq_mem : q ∈ P2 :=
    totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ le_rfl) hq_memP
  refine ⟨hinjQ, hinjP, dlspaProj_eval_eq P2 z hinjQ hq_mem,
    dlspaProj_eval_eq (totalDegreePolySubmodule 2 2) z hinjP hq_memP, fun x hx ↦ ?_, ?_⟩
  · rw [← gradient_sq_first_coord x]
    refine pprRecoveredGrad_interp_eq_gradient (r := 1)
      (D := (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _))
      (fun _ ↦ hinjQ) (tensorLagrangeBasis_cartesianNode hab hM le_rfl) (fun _ s ↦ ⟨s, rfl⟩)
      (fun i ↦ by simp) (fun _ ↦ totalDegreePolySubmodule_le_coordPolySubmodule fun _ ↦ le_rfl)
      (fun r_poly hr y₀ hy₀ ↦ ?_) hp0_mem hx
    simpa only [← nodalLagrangeInterp_apply, nodalLagrangeInterp_tensorLagrangeBasis] using
      tensorLagrangeInterp_mem_totalDegreePolySubmodule hab hM le_rfl hr (subset_closure hy₀)
  · intro h0
    have hgrad := gradient_sq_first_coord (WithLp.toLp 2 ![1 / 3, 1 / 4])
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hgrad.symm.trans h0)
    norm_num at hc

/-- Negative sharpness witness: for every finite node count `m : ℕ`, collinear nodes
`y k = WithLp.toLp 2 ![(k : ℝ), 0]` on the `x₀`-axis fail `IsNodallyInjective` on
`totalDegreePolySubmodule 2 1` (`P_1(ℝ^2)`). -/
theorem exists_not_nodallyInjective_collinear_witness (m : ℕ) :
    let y : Fin m → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![(k : ℝ), 0]
    ¬ IsNodallyInjective (totalDegreePolySubmodule 2 1) y := by
  intro y hinj
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := monomialFun ![0, 1]
  have hp : p ∈ totalDegreePolySubmodule 2 1 :=
    monomialFun_mem_totalDegreePolySubmodule (by decide)
  have hp0 : ∀ k : Fin m, p (y k) = 0 := fun k ↦ by
    simp [p, y, monomialFun_def, Fin.prod_univ_two]
  have heq0 := isNodallyInjective_iff.mp hinj p hp hp0
  have h1 : p (WithLp.toLp 2 ![0, 1]) = 1 := by
    simp [p, monomialFun_def, Fin.prod_univ_two]
  rw [heq0] at h1
  exact one_ne_zero h1.symm

end Witnesses

end FiniteElement
end
