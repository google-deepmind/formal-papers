module

public import PaperLib.Analysis.Sobolev.PeriodicEuclideanBox
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Coordinate Multi-Index Partial Derivatives and Hilbert–Schmidt Box Sobolev Norms

This module defines coordinate and ordered multi-index partial derivatives (`coordPartial`,
`multiPartialDeriv`) on `EuclideanSpace ℝ (Fin d)`, pointwise Hilbert–Schmidt iterated derivative
norms (`iteratedGradHSNormSq`, `iteratedGradHSNorm`) and their equivalence with iterated Fréchet
operator norms, homogeneous periodic Sobolev energies (`periodicSobolevEnergy`,
`unitSobolevEnergy`),
and periodic box `L^p` and `L^∞` norms (`periodicLpNorm`, `unitLpNorm`, `periodicSupNorm`,
`unitSupNorm`).

## Main declarations

* `PeriodicBox.coordPartial`, `PeriodicBox.multiPartialDeriv`,
  `PeriodicBox.laplacian_eq_sum_coordPartial`.
* `PeriodicBox.iteratedGradHSNormSq`, `PeriodicBox.iteratedGradHSNorm`,
  `PeriodicBox.norm_iteratedFDeriv_le_iteratedGradHSNorm`,
  `PeriodicBox.iteratedGradHSNorm_le_pow_mul_norm_iteratedFDeriv`.
* `PeriodicBox.periodicSobolevEnergy`, `PeriodicBox.unitSobolevEnergy`,
  `PeriodicBox.periodicLpNorm`, `PeriodicBox.unitLpNorm`,
  `PeriodicBox.periodicSupNorm`, `PeriodicBox.unitSupNorm`.

## References

* John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit, *An analytical and
  computational study of the incompressible Toner-Tu Equations*, arXiv:2206.00414 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Coordinate and Multi-Index Partial Derivatives -/

section PartialDerivatives

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace PeriodicBox

/-- Coordinate partial derivative `∂_j f(x) := Df(x)(e_j)` along the `j`-th standard basis
vector of `EuclideanSpace ℝ (Fin d)`. -/
def coordPartial (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) : E :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

theorem coordPartial_def (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) :
    coordPartial j f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) := rfl

@[simp, grind =]
theorem coordPartial_apply (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial j f x = fderiv ℝ f x (EuclideanSpace.single j 1) := rfl

@[simp]
theorem coordPartial_zero (j : Fin d) :
    coordPartial j (0 : EuclideanSpace ℝ (Fin d) → E) = 0 := by ext x; simp

@[simp]
theorem coordPartial_const (j : Fin d) (c : E) :
    coordPartial j (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by ext x; simp

theorem coordPartial_add {f g : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    coordPartial j (fun y ↦ f y + g y) x = coordPartial j f x + coordPartial j g x := by
  simp only [coordPartial_apply, fderiv_fun_add hf hg, add_apply]

theorem coordPartial_sub {f g : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    coordPartial j (fun y ↦ f y - g y) x = coordPartial j f x - coordPartial j g x := by
  simp only [coordPartial_apply, fderiv_fun_sub hf hg, sub_apply]

theorem coordPartial_neg (f : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : coordPartial j (fun y ↦ -f y) x = -coordPartial j f x := by
  simp only [coordPartial_apply, fderiv_fun_neg, neg_apply]

theorem coordPartial_const_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordPartial j (fun y ↦ c • f y) x = c • coordPartial j f x :=
  congrArg (fun g : EuclideanSpace ℝ (Fin d) →L[ℝ] E ↦ g (EuclideanSpace.single j 1))
    (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := E) c
      (f := f)) x)

theorem coordPartial_smul {a : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → E}
    {x : EuclideanSpace ℝ (Fin d)} (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x)
    (j : Fin d) :
    coordPartial j (fun y ↦ a y • f y) x =
      coordPartial j a x • f x + a x • coordPartial j f x := by
  simp only [coordPartial_apply, fderiv_fun_smul ha hf, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, add_comm]

theorem coordPartial_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    coordPartial j (fun y ↦ f y * g y) x =
      coordPartial j f x * g x + f x * coordPartial j g x := by
  simp only [coordPartial_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]; ring

theorem coordPartial_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : EuclideanSpace ℝ (Fin d) → H} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    coordPartial j (fun y ↦ ⟪f y, g y⟫_ℝ) x =
      ⟪coordPartial j f x, g x⟫_ℝ + ⟪f x, coordPartial j g x⟫_ℝ := by
  simp only [coordPartial_apply]; rw [fderiv_inner_apply ℝ hf hg, add_comm]

theorem coordPartial_continuousLinearMap_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {f : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (j : Fin d) :
    coordPartial j (T ∘ f) x = T (coordPartial j f x) := by
  rw [coordPartial_apply, (T.hasFDerivAt.comp x hf.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, coordPartial_apply]

theorem coordPartial_euclidean_apply {m : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (j : Fin d) (i : Fin m) :
    coordPartial j u x i = coordPartial j (fun y ↦ u y i) x :=
  (coordPartial_continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i) hu j).symm

end PeriodicBox

/-- Coordinate partial differentiation lowers `ContDiff` order by `1`. -/
theorem ContDiff.coordPartial {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n) (j : Fin d) :
    ContDiff ℝ m (PeriodicBox.coordPartial j f) :=
  (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
    (hf.fderiv_right hm)

namespace PeriodicBox

theorem IsSpatiallyPeriodic.coordPartial {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IsSpatiallyPeriodic L f) (j : Fin d) :
    IsSpatiallyPeriodic L (coordPartial j f) := by
  intro x k
  have hfun : (fun y ↦ f (y + L • EuclideanSpace.single k 1)) = f := funext fun y ↦ hf y k
  have hfd := congrArg (fun g : EuclideanSpace ℝ (Fin d) → E ↦
    fderiv ℝ g x (EuclideanSpace.single j 1)) hfun
  rwa [fderiv_comp_add_right] at hfd

theorem coordPartial_comm {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 2 f)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial i (coordPartial j f) x = coordPartial j (coordPartial i f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hsymm := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hrewrite : ∀ a b : Fin d,
      coordPartial a (coordPartial b f) x =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b; simp only [coordPartial_def]
    rw [fderiv_clm_apply h1 (differentiableAt_const _), add_apply]; simp
  rw [hrewrite i j, hrewrite j i, hsymm]

theorem laplacian_eq_sum_coordPartial {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ f x = ∑ j : Fin d, coordPartial j (coordPartial j f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) h1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply, coordPartial_def]

theorem coordPartial_comp_smul {L : ℝ} (f : EuclideanSpace ℝ (Fin d) → E)
    (j : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    coordPartial j (fun z ↦ f (L • z)) y = L • coordPartial j f (L • y) := by
  by_cases hL : L = 0
  · subst hL
    have hc : (fun z : EuclideanSpace ℝ (Fin d) ↦ f ((0 : ℝ) • z)) = fun _ ↦ f 0 := by ext z; simp
    change coordPartial j (fun z : EuclideanSpace ℝ (Fin d) ↦ f ((0 : ℝ) • z)) y = _
    rw [hc, coordPartial_const, Pi.zero_apply, zero_smul]
  · let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 L hL)
    have hcomp : (fun z : EuclideanSpace ℝ (Fin d) ↦ f (L • z)) = f ∘ e := rfl
    rw [coordPartial_apply, hcomp, e.comp_right_fderiv, ContinuousLinearMap.comp_apply]
    have he : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single j 1) = L • EuclideanSpace.single j 1 := rfl
    have hey : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y = L • y := rfl
    change fderiv ℝ f (e y) ((e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single j 1)) = L • coordPartial j f (L • y)
    rw [he, hey, map_smul, coordPartial_apply]

/-- Iterated ordered multi-index partial derivative `∂_α f` for `α : Fin n → Fin d`. -/
def multiPartialDeriv :
    ∀ {n : ℕ}, (Fin n → Fin d) → (EuclideanSpace ℝ (Fin d) → E) → EuclideanSpace ℝ (Fin d) → E
  | 0, _, f, x => f x
  | _ + 1, α, f, x => coordPartial (α 0) (multiPartialDeriv (Fin.tail α) f) x

@[simp, grind =]
theorem multiPartialDeriv_zero (α : Fin 0 → Fin d) (f : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) : multiPartialDeriv α f x = f x := rfl

@[simp, grind =]
theorem multiPartialDeriv_succ {n : ℕ} (α : Fin (n + 1) → Fin d)
    (f : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv α f x = coordPartial (α 0) (multiPartialDeriv (Fin.tail α) f) x := rfl

/-- Single-index evaluation of `multiPartialDeriv`. -/
theorem multiPartialDeriv_one (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv (fun _ : Fin 1 ↦ j) f x = coordPartial j f x := rfl

/-- Snoc splitting for `multiPartialDeriv`: unconditional in regularity. -/
theorem multiPartialDeriv_snoc :
    ∀ {n : ℕ} (α : Fin n → Fin d) (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E)
      (x : EuclideanSpace ℝ (Fin d)),
      multiPartialDeriv (Fin.snoc α j) f x = multiPartialDeriv α (coordPartial j f) x
  | 0, α, j, f, x => by
    have hsnoc : Fin.snoc α j = fun _ : Fin 1 ↦ j := by
      ext i; fin_cases i; simp [Fin.snoc]
    rw [hsnoc, multiPartialDeriv_one, multiPartialDeriv_zero]
  | n + 1, α, j, f, x => by
    have h0 : Fin.snoc (α := fun _ ↦ Fin d) α j 0 = α 0 := by
      simpa only [Fin.castSucc_zero] using Fin.snoc_castSucc (α := fun _ ↦ Fin d) j α 0
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ Fin d) α j) =
        Fin.snoc (α := fun _ ↦ Fin d) (Fin.tail α) j := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [Fin.tail, Fin.snoc_last]
      | cast l =>
        rw [Fin.tail_def, Fin.snoc_castSucc]
        dsimp only
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc]; rfl
    change coordPartial (Fin.snoc (α := fun _ ↦ Fin d) α j 0)
      (multiPartialDeriv (Fin.tail (Fin.snoc (α := fun _ ↦ Fin d) α j)) f) x = _
    have hfun : multiPartialDeriv (Fin.tail (Fin.snoc (α := fun _ ↦ Fin d) α j)) f =
        multiPartialDeriv (Fin.tail α) (coordPartial j f) := by
      rw [htail]
      exact funext fun y ↦ multiPartialDeriv_snoc (Fin.tail α) j f y
    rw [h0, hfun]
    rfl

end PeriodicBox

/-- Multi-index partial differentiation of length `n` lowers `ContDiff` order by `n`. -/
theorem ContDiff.boxMultiPartialDeriv :
    ∀ {n : ℕ} {m : WithTop ℕ∞} (α : Fin n → Fin d) {f : EuclideanSpace ℝ (Fin d) → E},
      ContDiff ℝ (m + n) f → ContDiff ℝ m (PeriodicBox.multiPartialDeriv α f)
  | 0, m, _, f, hf => by
    change ContDiff ℝ m f
    simpa using hf
  | n + 1, m, α, f, hf => by
    have hf' : ContDiff ℝ ((m + 1) + n) f := by
      have hcast : m + ↑(n + 1) = (m + 1) + ↑n := by push_cast; ring
      exact hcast ▸ hf
    exact (hf'.boxMultiPartialDeriv (Fin.tail α)).coordPartial le_rfl (α 0)

namespace PeriodicBox

theorem IsSpatiallyPeriodic.multiPartialDeriv {L : ℝ} :
    ∀ {n : ℕ} (α : Fin n → Fin d) {f : EuclideanSpace ℝ (Fin d) → E},
      IsSpatiallyPeriodic L f → IsSpatiallyPeriodic L (multiPartialDeriv α f)
  | 0, _, _, hf => hf
  | _ + 1, α, _, hf => (hf.multiPartialDeriv (Fin.tail α)).coordPartial (α 0)

theorem IsSpatiallyPeriodic.laplacian {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IsSpatiallyPeriodic L f) : IsSpatiallyPeriodic L (Δ f) := by
  intro x j
  have hfun : (fun y ↦ f (y + L • EuclideanSpace.single j 1)) = f := funext fun y ↦ hf y j
  have h := congrArg (fun g : EuclideanSpace ℝ (Fin d) → E ↦ Δ g x) hfun
  rwa [TauCeti.laplacian_comp_add_right] at h

theorem multiPartialDeriv_coordPartial_comm :
    ∀ {n : ℕ} (α : Fin n → Fin d) (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → E},
      ContDiff ℝ (n + 1 : ℕ) f →
        ∀ x, multiPartialDeriv α (coordPartial j f) x = coordPartial j (multiPartialDeriv α f) x
  | 0, α, j, f, _, x => rfl
  | n + 1, α, j, f, hf, x => by
    have htail_c2 : ContDiff ℝ 2 (multiPartialDeriv (Fin.tail α) f) := by
      have h' : ContDiff ℝ ((2 : WithTop ℕ∞) + n) f := by
        have hcast : ((n + 1 + 1 : ℕ) : WithTop ℕ∞) = (2 : WithTop ℕ∞) + n := by
          norm_cast; omega
        exact hcast ▸ hf
      exact h'.boxMultiPartialDeriv (Fin.tail α)
    have hf_sub : ContDiff ℝ (n + 1 : ℕ) f := hf.of_le (by norm_cast; omega)
    have hfun : multiPartialDeriv (Fin.tail α) (coordPartial j f) =
        coordPartial j (multiPartialDeriv (Fin.tail α) f) :=
      funext fun y ↦ multiPartialDeriv_coordPartial_comm (Fin.tail α) j hf_sub y
    rw [multiPartialDeriv_succ, hfun, coordPartial_comm htail_c2 (α 0) j x]; rfl

theorem multiPartialDeriv_euclidean_apply {m : ℕ} :
    ∀ {n : ℕ} (α : Fin n → Fin d)
      {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)},
      ContDiff ℝ n u → ∀ x i,
        multiPartialDeriv α u x i = multiPartialDeriv α (fun y ↦ u y i) x
  | 0, _, _, _, _, _ => rfl
  | n + 1, α, u, hu, x, i => by
    have htail : ContDiff ℝ 1 (multiPartialDeriv (Fin.tail α) u) := by
      have h' : ContDiff ℝ ((1 : WithTop ℕ∞) + n) u := by
        have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
        exact hcast ▸ hu
      exact h'.boxMultiPartialDeriv (Fin.tail α)
    have hcomp : multiPartialDeriv (Fin.tail α) (fun y ↦ u y i) =
        fun y ↦ multiPartialDeriv (Fin.tail α) u y i := funext fun y ↦
      (multiPartialDeriv_euclidean_apply (Fin.tail α)
        (hu.of_le (by norm_cast; omega)) y i).symm
    rw [multiPartialDeriv_succ, multiPartialDeriv_succ, hcomp,
      coordPartial_euclidean_apply (htail.differentiable one_ne_zero x) (α 0) i]

theorem multiPartialDeriv_eq_iteratedFDeriv :
    ∀ {n : ℕ} (α : Fin n → Fin d) {f : EuclideanSpace ℝ (Fin d) → E},
      ContDiff ℝ n f → ∀ x,
        multiPartialDeriv α f x =
          iteratedFDeriv ℝ n f x (fun r ↦ EuclideanSpace.single (α r) 1)
  | 0, α, f, _, x => by simp
  | n + 1, α, f, hf, x => by
    have hcd_n : ContDiff ℝ n f := hf.of_le (by norm_cast; omega)
    have hfun : multiPartialDeriv (Fin.tail α) f =
        fun y ↦ iteratedFDeriv ℝ n f y (fun r ↦ EuclideanSpace.single (Fin.tail α r) 1) :=
      funext fun y ↦ multiPartialDeriv_eq_iteratedFDeriv (Fin.tail α) hcd_n y
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiable one_ne_zero x
    rw [multiPartialDeriv_succ, hfun, coordPartial_apply]
    exact (hdiff.iteratedFDeriv_succ_apply_left' (m := fun r ↦ EuclideanSpace.single (α r) 1)).symm

end PeriodicBox

end PartialDerivatives

/-! ### 2. Hilbert–Schmidt Derivative Tensors and Box Sobolev / `L^p` / `L^∞` Norms -/

section HilbertSchmidtNorm

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace PeriodicBox

/-- Pointwise squared Hilbert–Schmidt `n`-th derivative norm `|∇^n u(x)|_{HS}^2`. -/
def iteratedGradHSNormSq (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α : Fin n → Fin d, ‖multiPartialDeriv α u x‖ ^ 2

theorem iteratedGradHSNormSq_def (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNormSq n u x = ∑ α : Fin n → Fin d, ‖multiPartialDeriv α u x‖ ^ 2 := rfl

/-- Pointwise Hilbert–Schmidt `n`-th derivative norm `|∇^n u(x)|_{HS}`. -/
def iteratedGradHSNorm (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (iteratedGradHSNormSq n u x)

theorem iteratedGradHSNorm_def (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNorm n u x = Real.sqrt (iteratedGradHSNormSq n u x) := rfl

theorem iteratedGradHSNormSq_nonneg (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ iteratedGradHSNormSq n u x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem iteratedGradHSNorm_nonneg (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ iteratedGradHSNorm n u x := Real.sqrt_nonneg _

@[simp]
theorem sq_iteratedGradHSNorm (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNorm n u x ^ 2 = iteratedGradHSNormSq n u x :=
  Real.sq_sqrt (iteratedGradHSNormSq_nonneg n u x)

@[simp]
theorem iteratedGradHSNormSq_zero (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNormSq 0 u x = ‖u x‖ ^ 2 := by simp [iteratedGradHSNormSq_def]

@[simp]
theorem iteratedGradHSNorm_zero (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNorm 0 u x = ‖u x‖ := by
  rw [iteratedGradHSNorm_def, iteratedGradHSNormSq_zero, Real.sqrt_sq (norm_nonneg _)]

theorem iteratedGradHSNormSq_one (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNormSq 1 u x = ∑ j : Fin d, ‖coordPartial j u x‖ ^ 2 := by
  rw [iteratedGradHSNormSq_def]
  let e : (Fin 1 → Fin d) ≃ Fin d := Equiv.funUnique (Fin 1) (Fin d)
  refine Fintype.sum_equiv e (fun α ↦ ‖multiPartialDeriv α u x‖ ^ 2)
    (fun j ↦ ‖coordPartial j u x‖ ^ 2) fun α ↦ ?_
  have hα : α = fun _ : Fin 1 ↦ e α := funext fun i ↦ by fin_cases i; rfl
  conv_lhs => rw [hα, multiPartialDeriv_one]

theorem iteratedGradHSNormSq_succ_left (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNormSq (n + 1) u x =
      ∑ α : Fin n → Fin d, iteratedGradHSNormSq 1 (multiPartialDeriv α u) x := by
  classical
  let e : Fin d × (Fin n → Fin d) ≃ (Fin (n + 1) → Fin d) := Fin.consEquiv (fun _ ↦ Fin d)
  rw [iteratedGradHSNormSq_def, ← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [iteratedGradHSNormSq_one]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : e (j, α) = Fin.cons j α := Fin.consEquiv_apply _ _
  rw [he, multiPartialDeriv_succ]; simp

theorem iteratedGradHSNormSq_succ_right (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNormSq (n + 1) u x =
      ∑ j : Fin d, iteratedGradHSNormSq n (coordPartial j u) x := by
  classical
  let e : Fin d × (Fin n → Fin d) ≃ (Fin (n + 1) → Fin d) := Fin.snocEquiv (fun _ ↦ Fin d)
  rw [iteratedGradHSNormSq_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedGradHSNormSq_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have he : e (j, α) = Fin.snoc α j := Fin.snocEquiv_apply _ _
  rw [he, multiPartialDeriv_snoc]

/-- Double-step Hilbert–Schmidt splitting:
`|∇^{k+2} u(x)|_{HS}^2 = ∑_{|α|=k} |∇^2(∂_α u)(x)|_{HS}^2`. -/
theorem iteratedGradHSNormSq_add_two_eq_sum_two (k : ℕ) (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNormSq (k + 2) u x =
      ∑ α : Fin k → Fin d, iteratedGradHSNormSq 2 (multiPartialDeriv α u) x := by
  classical
  rw [iteratedGradHSNormSq_succ_left (k + 1) u x]
  have h1 : ∀ β : Fin (k + 1) → Fin d,
      iteratedGradHSNormSq 1 (multiPartialDeriv β u) x =
        ∑ j : Fin d, ‖coordPartial j (multiPartialDeriv β u) x‖ ^ 2 := fun β ↦
    iteratedGradHSNormSq_one _ x
  simp_rw [h1]
  let e : Fin d × (Fin k → Fin d) ≃ (Fin (k + 1) → Fin d) := Fin.consEquiv (fun _ ↦ Fin d)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [iteratedGradHSNormSq_succ_left 1 (multiPartialDeriv α u) x]
  let e1 : Fin d ≃ (Fin 1 → Fin d) := (Equiv.funUnique (Fin 1) (Fin d)).symm
  refine Fintype.sum_equiv e1
    (fun i ↦ ∑ j, ‖coordPartial j (multiPartialDeriv (e (i, α)) u) x‖ ^ 2)
    (fun β ↦ iteratedGradHSNormSq 1 (multiPartialDeriv β (multiPartialDeriv α u)) x)
    fun i ↦ ?_
  have he : e (i, α) = Fin.cons i α := Fin.consEquiv_apply _ _
  have he1 : e1 i = fun _ : Fin 1 ↦ i := rfl
  rw [he, he1, iteratedGradHSNormSq_one]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : multiPartialDeriv (Fin.cons i α) u = coordPartial i (multiPartialDeriv α u) :=
    funext fun y ↦ by rw [multiPartialDeriv_succ, Fin.cons_zero, Fin.tail_cons]
  have hfun1 : multiPartialDeriv (fun _ : Fin 1 ↦ i) (multiPartialDeriv α u) =
      coordPartial i (multiPartialDeriv α u) :=
    funext fun y ↦ multiPartialDeriv_one i (multiPartialDeriv α u) y
  rw [hfun, hfun1]

end PeriodicBox

/-- Pointwise squared Hilbert–Schmidt `n`-th derivative norm is continuous on `C^n` maps. -/
theorem ContDiff.continuous_iteratedGradHSNormSq {n : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → E} (hu : ContDiff ℝ n u) :
    Continuous (PeriodicBox.iteratedGradHSNormSq n u) := by
  refine continuous_finsetSum _ fun α _ ↦ ?_
  have hcd : ContDiff ℝ 0 (PeriodicBox.multiPartialDeriv α u) := by
    have h' : ContDiff ℝ ((0 : WithTop ℕ∞) + n) u := by simpa using hu
    exact h'.boxMultiPartialDeriv α
  exact hcd.continuous.norm.pow 2

/-- Pointwise Hilbert–Schmidt `n`-th derivative norm is continuous on `C^n` maps. -/
theorem ContDiff.continuous_iteratedGradHSNorm {n : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → E} (hu : ContDiff ℝ n u) :
    Continuous (PeriodicBox.iteratedGradHSNorm n u) :=
  hu.continuous_iteratedGradHSNormSq.sqrt

namespace PeriodicBox

theorem IsSpatiallyPeriodic.iteratedGradHSNormSq {L : ℝ} (n : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → E} (hu : IsSpatiallyPeriodic L u) :
    IsSpatiallyPeriodic L (iteratedGradHSNormSq n u) := fun x j ↦ by
  simp only [iteratedGradHSNormSq_def]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [(hu.multiPartialDeriv α) x j]

theorem IsSpatiallyPeriodic.iteratedGradHSNorm {L : ℝ} (n : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → E} (hu : IsSpatiallyPeriodic L u) :
    IsSpatiallyPeriodic L (iteratedGradHSNorm n u) :=
  (hu.iteratedGradHSNormSq n).comp Real.sqrt

theorem norm_iteratedFDeriv_le_iteratedGradHSNorm {n : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → E} (hu : ContDiff ℝ n u) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n u x‖ ≤ iteratedGradHSNorm n u x := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound (iteratedGradHSNorm_nonneg n u x) fun v ↦ ?_
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hv : ∀ r : Fin n, v r = ∑ j : Fin d, v r j • EuclideanSpace.single j 1 := fun r ↦ by
    conv_lhs => rw [← b.sum_repr (v r)]
    simp [b]
  have harg : v = fun r ↦ ∑ j : Fin d, v r j • EuclideanSpace.single j 1 := funext hv
  have hexp : iteratedFDeriv ℝ n u x v =
      ∑ α : Fin n → Fin d,
        (∏ r : Fin n, v r (α r)) • multiPartialDeriv α u x := by
    calc iteratedFDeriv ℝ n u x v
        = iteratedFDeriv ℝ n u x (fun r ↦ ∑ j : Fin d, v r j • EuclideanSpace.single j 1) := by
            rw [← harg]
      _ = ∑ α : Fin n → Fin d,
            iteratedFDeriv ℝ n u x (fun r ↦ v r (α r) • EuclideanSpace.single (α r) 1) :=
            (iteratedFDeriv ℝ n u x).toMultilinearMap.map_sum _
      _ = ∑ α : Fin n → Fin d,
            (∏ r : Fin n, v r (α r)) •
              iteratedFDeriv ℝ n u x (fun r ↦ EuclideanSpace.single (α r) 1) :=
            Finset.sum_congr rfl fun α _ ↦
              (iteratedFDeriv ℝ n u x).map_smul_univ (fun r ↦ v r (α r))
                (fun r ↦ EuclideanSpace.single (α r) 1)
      _ = ∑ α : Fin n → Fin d,
            (∏ r : Fin n, v r (α r)) • multiPartialDeriv α u x :=
            Finset.sum_congr rfl fun α _ ↦ by rw [multiPartialDeriv_eq_iteratedFDeriv α hu x]
  have hcs :
      ∑ α : Fin n → Fin d, |(∏ r : Fin n, v r (α r))| * ‖multiPartialDeriv α u x‖ ≤
        Real.sqrt (∑ α : Fin n → Fin d, (∏ r : Fin n, v r (α r)) ^ 2) *
          iteratedGradHSNorm n u x := by
    rw [iteratedGradHSNorm_def, iteratedGradHSNormSq_def]
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n → Fin d))
      (fun α ↦ |(∏ r : Fin n, v r (α r))|) (fun α ↦ ‖multiPartialDeriv α u x‖)
    simpa only [sq_abs] using h
  have hprod_sq :
      ∑ α : Fin n → Fin d, (∏ r : Fin n, v r (α r)) ^ 2 = ∏ r : Fin n, ‖v r‖ ^ 2 := by
    have hpow : ∀ α : Fin n → Fin d,
        (∏ r : Fin n, v r (α r)) ^ 2 = ∏ r : Fin n, v r (α r) ^ 2 :=
      fun α ↦ (Finset.prod_pow (Finset.univ : Finset (Fin n)) 2 fun r ↦ v r (α r)).symm
    simp_rw [hpow, ← Fintype.prod_sum (fun r j ↦ v r j ^ 2)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
  have hsqrt : Real.sqrt (∏ r : Fin n, ‖v r‖ ^ 2) = ∏ r : Fin n, ‖v r‖ := by
    rw [Finset.prod_pow (Finset.univ : Finset (Fin n)) 2 fun r ↦ ‖v r‖,
      Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
  calc ‖iteratedFDeriv ℝ n u x v‖
      = ‖∑ α : Fin n → Fin d, (∏ r : Fin n, v r (α r)) • multiPartialDeriv α u x‖ := by
          rw [hexp]
    _ ≤ ∑ α : Fin n → Fin d, ‖(∏ r : Fin n, v r (α r)) • multiPartialDeriv α u x‖ :=
          norm_sum_le _ _
    _ = ∑ α : Fin n → Fin d, |(∏ r : Fin n, v r (α r))| * ‖multiPartialDeriv α u x‖ :=
          Finset.sum_congr rfl fun α _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ α : Fin n → Fin d, (∏ r : Fin n, v r (α r)) ^ 2) *
          iteratedGradHSNorm n u x := hcs
    _ = (∏ r : Fin n, ‖v r‖) * iteratedGradHSNorm n u x := by rw [hprod_sq, hsqrt]
    _ = iteratedGradHSNorm n u x * ∏ r : Fin n, ‖v r‖ := mul_comm _ _

theorem iteratedGradHSNorm_le_pow_mul_norm_iteratedFDeriv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → E} (hu : ContDiff ℝ n u) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNorm n u x ≤ (d : ℝ) ^ ((n : ℝ) / 2) * ‖iteratedFDeriv ℝ n u x‖ := by
  have hsingle : ∀ j : Fin d, ‖EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)‖ = 1 := fun j ↦ by
    simp [← EuclideanSpace.basisFun_apply]
  have hsq : iteratedGradHSNormSq n u x ≤ (d : ℝ) ^ n * ‖iteratedFDeriv ℝ n u x‖ ^ 2 := by
    rw [iteratedGradHSNormSq_def]
    calc ∑ α : Fin n → Fin d, ‖multiPartialDeriv α u x‖ ^ 2
        ≤ ∑ _α : Fin n → Fin d, ‖iteratedFDeriv ℝ n u x‖ ^ 2 := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          rw [multiPartialDeriv_eq_iteratedFDeriv α hu x]
          have hle := (iteratedFDeriv ℝ n u x).le_opNorm (fun r ↦ EuclideanSpace.single (α r) 1)
          simp only [hsingle, Finset.prod_const_one, mul_one] at hle
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (d : ℝ) ^ n * ‖iteratedFDeriv ℝ n u x‖ ^ 2 := by simp [Finset.sum_const]
  have hrhs : (d : ℝ) ^ n * ‖iteratedFDeriv ℝ n u x‖ ^ 2 =
      ((d : ℝ) ^ ((n : ℝ) / 2) * ‖iteratedFDeriv ℝ n u x‖) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg d),
      show ((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = (n : ℝ) by norm_cast; ring, Real.rpow_natCast]
  rw [iteratedGradHSNorm_def]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hrhs ▸ hsq⟩

end PeriodicBox

end HilbertSchmidtNorm

section BoxEnergiesAndNorms

namespace PeriodicBox

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Homogeneous `n`-th order Hilbert–Schmidt `L²` energy `H_{n,L}(u)` on `periodicBox d L`. -/
def periodicSobolevEnergy [NormedSpace ℝ E] (L : ℝ) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → E) : ℝ :=
  ∫ x in periodicBox d L, iteratedGradHSNormSq n u x

theorem periodicSobolevEnergy_def [NormedSpace ℝ E] (L : ℝ) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → E) :
    periodicSobolevEnergy L n u = ∫ x in periodicBox d L, iteratedGradHSNormSq n u x := rfl

/-- Homogeneous `n`-th order Hilbert–Schmidt `L²` energy `H_n(u)` on `unitPeriodicBox d`. -/
def unitSobolevEnergy [NormedSpace ℝ E] (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → E) : ℝ :=
  periodicSobolevEnergy 1 n u

theorem unitSobolevEnergy_def [NormedSpace ℝ E] (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → E) :
    unitSobolevEnergy n u = periodicSobolevEnergy 1 n u := rfl

@[simp]
theorem periodicSobolevEnergy_one [NormedSpace ℝ E] (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → E) :
    periodicSobolevEnergy 1 n u = unitSobolevEnergy n u := rfl

theorem periodicSobolevEnergy_nonneg [NormedSpace ℝ E] (L : ℝ) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → E) : 0 ≤ periodicSobolevEnergy L n u :=
  integral_nonneg fun x ↦ iteratedGradHSNormSq_nonneg n u x

theorem unitSobolevEnergy_nonneg [NormedSpace ℝ E] (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → E) : 0 ≤ unitSobolevEnergy n u :=
  periodicSobolevEnergy_nonneg 1 n u

@[simp]
theorem periodicSobolevEnergy_zero [NormedSpace ℝ E] (L : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → E) :
    periodicSobolevEnergy L 0 u = ∫ x in periodicBox d L, ‖u x‖ ^ 2 := by
  simp [periodicSobolevEnergy_def]

@[simp]
theorem unitSobolevEnergy_zero [NormedSpace ℝ E] (u : EuclideanSpace ℝ (Fin d) → E) :
    unitSobolevEnergy 0 u = ∫ x in unitPeriodicBox d, ‖u x‖ ^ 2 := by
  simp only [unitSobolevEnergy_def, periodicSobolevEnergy_zero, periodicBox_one]

theorem periodicSobolevEnergy_succ_right [NormedSpace ℝ E] {L : ℝ} (n : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → E} (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    periodicSobolevEnergy L (n + 1) u =
      ∑ j : Fin d, periodicSobolevEnergy L n (coordPartial j u) := by
  simp_rw [periodicSobolevEnergy_def, iteratedGradHSNormSq_succ_right]
  refine integral_finsetSum Finset.univ fun j _ ↦ ?_
  have hcd : ContDiff ℝ n (coordPartial j u) := by
    have h' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) u := by simpa using hu
    exact h'.coordPartial le_rfl j
  exact hcd.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
    (isCompact_periodicBox d L)

theorem unitSobolevEnergy_succ_right [NormedSpace ℝ E] (n : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → E} (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    unitSobolevEnergy (n + 1) u = ∑ j : Fin d, unitSobolevEnergy n (coordPartial j u) :=
  periodicSobolevEnergy_succ_right n hu

/-- Periodic `L^p(V_{d,L})` norm `(∫_{V_{d,L}} ‖u(x)‖^p)^{1/p}`. -/
def periodicLpNorm (L p : ℝ) (u : EuclideanSpace ℝ (Fin d) → E) : ℝ :=
  (∫ x in periodicBox d L, ‖u x‖ ^ p) ^ (1 / p)

theorem periodicLpNorm_def (L p : ℝ) (u : EuclideanSpace ℝ (Fin d) → E) :
    periodicLpNorm L p u = (∫ x in periodicBox d L, ‖u x‖ ^ p) ^ (1 / p) := rfl

/-- Unit-box `L^p(V_d)` norm `(∫_{V_d} ‖u(x)‖^p)^{1/p}`. -/
def unitLpNorm (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → E) : ℝ := periodicLpNorm 1 p u

theorem unitLpNorm_def (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → E) :
    unitLpNorm p u = periodicLpNorm 1 p u := rfl

@[simp]
theorem periodicLpNorm_one (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → E) :
    periodicLpNorm 1 p u = unitLpNorm p u := rfl

theorem periodicLpNorm_nonneg (L p : ℝ) (u : EuclideanSpace ℝ (Fin d) → E) :
    0 ≤ periodicLpNorm L p u :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _

theorem unitLpNorm_nonneg (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → E) : 0 ≤ unitLpNorm p u :=
  periodicLpNorm_nonneg 1 p u

theorem periodicLpNorm_rpow {L p : ℝ} (hp : 0 < p) (u : EuclideanSpace ℝ (Fin d) → E) :
    periodicLpNorm L p u ^ p = ∫ x in periodicBox d L, ‖u x‖ ^ p := by
  rw [periodicLpNorm_def,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    one_div_mul_cancel hp.ne', Real.rpow_one]

theorem unitLpNorm_rpow {p : ℝ} (hp : 0 < p) (u : EuclideanSpace ℝ (Fin d) → E) :
    unitLpNorm p u ^ p = ∫ x in unitPeriodicBox d, ‖u x‖ ^ p := periodicLpNorm_rpow hp u

@[simp]
theorem unitLpNorm_two_iteratedGradHSNorm_sq [NormedSpace ℝ E] (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → E) :
    unitLpNorm 2 (iteratedGradHSNorm n u) ^ 2 = unitSobolevEnergy n u := by
  have h := unitLpNorm_rpow (d := d) (p := 2) zero_lt_two (iteratedGradHSNorm n u)
  rw [← Real.rpow_natCast (unitLpNorm 2 (iteratedGradHSNorm n u)) 2,
    show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, h, unitSobolevEnergy_def, periodicSobolevEnergy_def,
    periodicBox_one]
  refine setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ ?_
  rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg n u x), Real.rpow_two,
    sq_iteratedGradHSNorm]

/-- Periodic `L^∞` supremum norm `sup_{x ∈ V_{d,L}} ‖u(x)‖`. -/
def periodicSupNorm (L : ℝ) (u : EuclideanSpace ℝ (Fin d) → E) : ℝ :=
  sSup ((fun x ↦ ‖u x‖) '' periodicBox d L)

theorem periodicSupNorm_def (L : ℝ) (u : EuclideanSpace ℝ (Fin d) → E) :
    periodicSupNorm L u = sSup ((fun x ↦ ‖u x‖) '' periodicBox d L) := rfl

/-- Unit-box `L^∞` supremum norm `sup_{x ∈ V_d} ‖u(x)‖`. -/
def unitSupNorm (u : EuclideanSpace ℝ (Fin d) → E) : ℝ := periodicSupNorm 1 u

theorem unitSupNorm_def (u : EuclideanSpace ℝ (Fin d) → E) :
    unitSupNorm u = periodicSupNorm 1 u := rfl

@[simp]
theorem periodicSupNorm_one (u : EuclideanSpace ℝ (Fin d) → E) :
    periodicSupNorm 1 u = unitSupNorm u := rfl

theorem periodicSupNorm_nonneg (L : ℝ) (u : EuclideanSpace ℝ (Fin d) → E) :
    0 ≤ periodicSupNorm L u := by
  rw [periodicSupNorm_def]
  exact Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _

theorem unitSupNorm_nonneg (u : EuclideanSpace ℝ (Fin d) → E) : 0 ≤ unitSupNorm u :=
  periodicSupNorm_nonneg 1 u

theorem norm_le_periodicSupNorm_of_mem {L : ℝ} {u : EuclideanSpace ℝ (Fin d) → E}
    (hc : Continuous u) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ periodicBox d L) :
    ‖u x‖ ≤ periodicSupNorm L u :=
  le_csSup ((isCompact_periodicBox d L).image hc.norm).bddAbove ⟨x, hx, rfl⟩

theorem norm_le_periodicSupNorm {L : ℝ} (hL : 0 < L) {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : IsSpatiallyPeriodic L u) (hc : Continuous u) (x : EuclideanSpace ℝ (Fin d)) :
    ‖u x‖ ≤ periodicSupNorm L u := hu.norm_le_sSup_periodicBox hL hc x

theorem norm_le_unitSupNorm {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : IsSpatiallyPeriodic 1 u) (hc : Continuous u) (x : EuclideanSpace ℝ (Fin d)) :
    ‖u x‖ ≤ unitSupNorm u := norm_le_periodicSupNorm zero_lt_one hu hc x

theorem periodicSupNorm_le {L : ℝ} (hL : 0 ≤ L) {u : EuclideanSpace ℝ (Fin d) → E}
    {M : ℝ} (hu : ∀ x ∈ periodicBox d L, ‖u x‖ ≤ M) :
    periodicSupNorm L u ≤ M :=
  csSup_le ((nonempty_periodicBox d hL).image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hu x hx

theorem unitSupNorm_le {u : EuclideanSpace ℝ (Fin d) → E}
    {M : ℝ} (hu : ∀ x ∈ unitPeriodicBox d, ‖u x‖ ≤ M) :
    unitSupNorm u ≤ M := periodicSupNorm_le zero_le_one hu

end PeriodicBox

end BoxEnergiesAndNorms
