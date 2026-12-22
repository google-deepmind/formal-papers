module

public import PaperLib.Data.Fin.ScaledMonomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Coordinate Partial Derivatives, Monomial Smoothness, and Moving-Center Calculus

This module develops coordinate and mixed multi-index partial derivative operators over nontrivially
normed fields, separated-product differentiation, smoothness and derivative recurrences for
anisotropic, isotropic, and divided-power scaled centered monomials, Kronecker-delta center duality,
and moving-center trajectory chain rules:

1. **Coordinate and multi-index partial derivatives**: `MultiIndex.coordDeriv` and
   `MultiIndex.iteratedCoordDeriv` for functions into any normed space over a nontrivially normed
   field, scalar-linearity laws, and separated-product differentiation
   (`MultiIndex.coordDeriv_prod`, `MultiIndex.iteratedCoordDeriv_prod`).
2. **Smoothness and first-order coordinate recurrences**: $C^n$-smoothness of
   `MultiIndex.anisotropicMonomial`, `MultiIndex.scaledMonomial`, and `MultiIndex.taylorMonomial` on
   product coordinate spaces and `EuclideanSpace 𝕜 (Fin d)`, together with
   `MultiIndex.coordDeriv_anisotropicMonomial`, `MultiIndex.coordDeriv_scaledMonomial`,
   characteristic-free vanishing `MultiIndex.coordDeriv_taylorMonomial_of_eq_zero`, and
   characteristic-zero shift `MultiIndex.coordDeriv_taylorMonomial`.
3. **Center-derivative duality and moving-center chain rules**: normalized Kronecker-delta duality
   `MultiIndex.pow_mul_iteratedCoordDeriv_taylorMonomial_self`, the anisotropic moving-center
   trajectory chain rule `MultiIndex.hasDerivAt_anisotropicMonomial_moving_center` and its isotropic
   specialization `MultiIndex.hasDerivAt_scaledMonomial_moving_center`, and a concrete diagonal and
   off-diagonal witness `MultiIndex.pow_mul_iteratedCoordDeriv_taylorMonomial_fin_two_real` on
   `Fin 2 → ℝ`.

## Main declarations

- `MultiIndex.coordDeriv`, `MultiIndex.iteratedCoordDeriv`, `MultiIndex.coordDeriv_prod`,
  `MultiIndex.iteratedCoordDeriv_prod`.
- `MultiIndex.contDiff_anisotropicMonomial`, `MultiIndex.contDiff_scaledMonomial`,
  `MultiIndex.contDiff_taylorMonomial`, `MultiIndex.contDiff_anisotropicMonomial_euclideanSpace`,
  `MultiIndex.contDiff_scaledMonomial_euclideanSpace`,
  `MultiIndex.contDiff_taylorMonomial_euclideanSpace`.
- `MultiIndex.coordDeriv_anisotropicMonomial`, `MultiIndex.coordDeriv_scaledMonomial`,
  `MultiIndex.coordDeriv_taylorMonomial_of_eq_zero`, `MultiIndex.coordDeriv_taylorMonomial`.
- `MultiIndex.pow_mul_iteratedCoordDeriv_taylorMonomial_self`,
  `MultiIndex.hasDerivAt_anisotropicMonomial_moving_center`,
  `MultiIndex.hasDerivAt_scaledMonomial_moving_center`,
  `MultiIndex.pow_mul_iteratedCoordDeriv_taylorMonomial_fin_two_real`.

## References

* Nicolas Resch, Chen Yuan, Yihan Zhang, *Zero-Rate Thresholds and New Capacity Bounds for
  List-Decoding and List-Recovery*, arXiv:2210.07754 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped ContDiff

namespace MultiIndex

noncomputable section PartialDerivAndSmoothness

/-- First-order coordinate partial derivative $(\partial_i f)(x) = Df(x)(e_i)$ over $\mathbb{K}$. -/
def coordDeriv (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {d : ℕ} (i : Fin d) (f : (Fin d → 𝕜) → E) : (Fin d → 𝕜) → E :=
  fun x ↦ fderiv 𝕜 f x (Pi.single i 1)

section CoordDerivGeneral

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {d : ℕ}

/-- Defining formula for `MultiIndex.coordDeriv`. -/
theorem coordDeriv_def (i : Fin d) (f : (Fin d → 𝕜) → E) :
    coordDeriv 𝕜 i f = fun x ↦ fderiv 𝕜 f x (Pi.single i 1) := rfl

/-- Pointwise evaluation of `MultiIndex.coordDeriv` via `fderiv`. -/
@[simp, grind =] theorem coordDeriv_apply (i : Fin d) (f : (Fin d → 𝕜) → E) (x : Fin d → 𝕜) :
    coordDeriv 𝕜 i f x = fderiv 𝕜 f x (Pi.single i 1) := rfl

/-- The coordinate partial derivative of the zero map is identically zero. -/
@[simp, grind =] theorem coordDeriv_zero_fun (i : Fin d) :
    coordDeriv 𝕜 i (0 : (Fin d → 𝕜) → E) = 0 := by ext x; simp [coordDeriv_apply]

/-- `MultiIndex.coordDeriv` commutes with scalar multiplication by constants in $\mathbb{K}$. -/
@[simp, grind =] theorem coordDeriv_const_smul (c : 𝕜) (i : Fin d) (f : (Fin d → 𝕜) → E) :
    coordDeriv 𝕜 i (c • f) = c • coordDeriv 𝕜 i f := by
  ext x; simp [coordDeriv_apply, fderiv_const_smul_field]

/-- `MultiIndex.coordDeriv` commutes with multiplication by a scalar constant in $\mathbb{K}$. -/
@[simp] theorem coordDeriv_const_mul (c : 𝕜) (i : Fin d) (f : (Fin d → 𝕜) → 𝕜) :
    coordDeriv 𝕜 i (fun x ↦ c * f x) = fun x ↦ c * coordDeriv 𝕜 i f x := by
  simp_rw [← smul_eq_mul]; rw [← Pi.smul_def, coordDeriv_const_smul, Pi.smul_def]

/-- Linearity of `MultiIndex.coordDeriv` across finite sums of differentiable maps. -/
theorem coordDeriv_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → 𝕜) → E} (i : Fin d)
    (hF : ∀ a ∈ s, Differentiable 𝕜 (F a)) :
    coordDeriv 𝕜 i (fun x ↦ ∑ a ∈ s, F a x) = fun x ↦ ∑ a ∈ s, coordDeriv 𝕜 i (F a) x := by
  ext x; simp [coordDeriv_apply, fderiv_fun_sum fun a ha ↦ hF a ha x]

private lemma coordDeriv_eq_deriv_update {f : (Fin d → 𝕜) → E} {x : Fin d → 𝕜}
    (hf : DifferentiableAt 𝕜 f x) (i : Fin d) :
    coordDeriv 𝕜 i f x = deriv (fun s ↦ f (Function.update x i s)) (x i) := by
  have hf' : HasFDerivAt f (fderiv 𝕜 f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  refine (((hf'.comp (x i) (hasFDerivAt_update x (x i))).hasDerivAt.deriv.trans ?_)).symm
  simp only [coordDeriv_apply, ContinuousLinearMap.comp_apply]
  congr 1; ext j; by_cases hj : j = i <;> simp [hj]

end CoordDerivGeneral

/-- Mixed multi-index partial derivative $\partial^\alpha f$ over $\mathbb{K}$. -/
def iteratedCoordDeriv (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {d : ℕ} (α : MultiIndex d) (f : (Fin d → 𝕜) → E) : (Fin d → 𝕜) → E :=
  (List.finRange d).foldr (fun i g ↦ (coordDeriv 𝕜 i)^[α i] g) f

section IteratedCoordDerivGeneral

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {d : ℕ}

/-- Defining `List.foldr` formula for `MultiIndex.iteratedCoordDeriv`. -/
theorem iteratedCoordDeriv_def (α : MultiIndex d) (f : (Fin d → 𝕜) → E) :
    iteratedCoordDeriv 𝕜 α f =
      (List.finRange d).foldr (fun i g ↦ (coordDeriv 𝕜 i)^[α i] g) f := rfl

/-- At $\alpha = 0$, `MultiIndex.iteratedCoordDeriv` is the identity on functions. -/
@[simp, grind =] theorem iteratedCoordDeriv_zero (f : (Fin d → 𝕜) → E) :
    iteratedCoordDeriv 𝕜 (0 : MultiIndex d) f = f := by
  rw [iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin d),
      l.foldr (fun i g ↦ (coordDeriv 𝕜 i)^[(0 : MultiIndex d) i] g) f = f from this _
  intro l; induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih]; rfl

/-- Any multi-index partial derivative of the zero map is identically zero. -/
@[simp, grind =] theorem iteratedCoordDeriv_zero_fun (α : MultiIndex d) :
    iteratedCoordDeriv 𝕜 α (0 : (Fin d → 𝕜) → E) = 0 := by
  have hiter : ∀ (i : Fin d) (k : ℕ), (coordDeriv 𝕜 i)^[k] (0 : (Fin d → 𝕜) → E) = 0 :=
    fun i k ↦ by induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, coordDeriv_zero_fun]
  rw [iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin d),
      l.foldr (fun i g ↦ (coordDeriv 𝕜 i)^[α i] g) (0 : (Fin d → 𝕜) → E) = 0 from this _
  intro l; induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, hiter]

/-- `MultiIndex.iteratedCoordDeriv` commutes with scalar multiplication by constants. -/
@[simp, grind =] theorem iteratedCoordDeriv_const_smul (c : 𝕜) (α : MultiIndex d)
    (f : (Fin d → 𝕜) → E) : iteratedCoordDeriv 𝕜 α (c • f) = c • iteratedCoordDeriv 𝕜 α f := by
  have hiter : ∀ (i : Fin d) (k : ℕ) (g : (Fin d → 𝕜) → E),
      (coordDeriv 𝕜 i)^[k] (c • g) = c • (coordDeriv 𝕜 i)^[k] g := fun i k g ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, coordDeriv_const_smul]
  rw [iteratedCoordDeriv_def, iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin d), l.foldr (fun i g ↦ (coordDeriv 𝕜 i)^[α i] g) (c • f) =
      c • l.foldr (fun i g ↦ (coordDeriv 𝕜 i)^[α i] g) f from this _
  intro l; induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, ih, hiter]

/-- `MultiIndex.iteratedCoordDeriv` commutes with multiplication by a scalar constant. -/
@[simp] theorem iteratedCoordDeriv_const_mul (c : 𝕜) (α : MultiIndex d) (f : (Fin d → 𝕜) → 𝕜) :
    iteratedCoordDeriv 𝕜 α (fun x ↦ c * f x) = fun x ↦ c * iteratedCoordDeriv 𝕜 α f x := by
  simp_rw [← smul_eq_mul]; rw [← Pi.smul_def, iteratedCoordDeriv_const_smul, Pi.smul_def]

end IteratedCoordDerivGeneral

section SeparatedProductAndCalculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {d : ℕ}

private lemma natCast_lt_infty (k : ℕ) : (k : WithTop ℕ∞) < ∞ :=
  WithTop.coe_natCast (α := ℕ∞) k ▸ WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)

/-- Coordinate partial derivative of a separated product $x \mapsto \prod_i g_i(x_i)$. -/
theorem coordDeriv_prod {g : Fin d → 𝕜 → 𝕜} (hg : ∀ i, Differentiable 𝕜 (g i)) (j : Fin d) :
    coordDeriv 𝕜 j (fun x ↦ ∏ i : Fin d, g i (x i)) =
      fun x ↦ ∏ i : Fin d, Function.update g j (deriv (g j)) i (x i) := by
  ext x
  have hd : DifferentiableAt 𝕜 (fun x : Fin d → 𝕜 ↦ ∏ i : Fin d, g i (x i)) x :=
    (HasFDerivAt.finsetProd fun i _ ↦
      ((hg i) (x i)).hasFDerivAt.comp x (hasFDerivAt_apply i x)).differentiableAt
  rw [coordDeriv_eq_deriv_update hd]
  have hsplit (u : 𝕜 → 𝕜) (s : 𝕜) :
      ∏ i : Fin d, Function.update g j u i (Function.update x j s i) =
        u s * ∏ i ∈ univ.erase j, g i (x i) := by
    rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self, Function.update_self]
    exact congrArg _ (prod_congr rfl fun i hi ↦ by simp [ne_of_mem_erase hi])
  have hfun : (fun s ↦ ∏ i : Fin d, g i (Function.update x j s i)) =
      fun s ↦ g j s * ∏ i ∈ univ.erase j, g i (x i) :=
    funext fun s ↦ by simpa using hsplit (g j) s
  have hR := hsplit (deriv (g j)) (x j)
  rw [Function.update_eq_self] at hR
  rw [hfun, hR, deriv_mul_const (hg j (x j))]

private lemma iterate_coordDeriv_prod {g : Fin d → 𝕜 → 𝕜} (hg : ∀ i, ContDiff 𝕜 ∞ (g i))
    (j : Fin d) (k : ℕ) :
    (coordDeriv 𝕜 j)^[k] (fun x ↦ ∏ i : Fin d, g i (x i)) =
      fun x ↦ ∏ i : Fin d, Function.update g j (iteratedDeriv k (g j)) i (x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hgk : ∀ i, Differentiable 𝕜 (Function.update g j (iteratedDeriv k (g j)) i) := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simpa using (hg i).differentiable_iteratedDeriv k (natCast_lt_infty k)
      · simpa [hij] using (hg i).differentiable (by simp)
    rw [Function.iterate_succ_apply', ih, coordDeriv_prod hgk, Function.update_idem,
      Function.update_self, iteratedDeriv_succ]

/-- Multi-index partial derivative of a smooth separated product $x \mapsto \prod_i g_i(x_i)$. -/
theorem iteratedCoordDeriv_prod {g : Fin d → 𝕜 → 𝕜} (hg : ∀ i, ContDiff 𝕜 ∞ (g i))
    (α : MultiIndex d) :
    iteratedCoordDeriv 𝕜 α (fun x ↦ ∏ i : Fin d, g i (x i)) =
      fun x ↦ ∏ i : Fin d, iteratedDeriv (α i) (g i) (x i) := by
  have hcd_iter : ∀ i k, ContDiff 𝕜 ∞ (iteratedDeriv k (g i)) := fun i k ↦
    contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
        ← iteratedDeriv_eq_iterate]
      exact (hg i).differentiable_iteratedDeriv (m + k) (natCast_lt_infty (m + k))
  have hfold : ∀ (l : List (Fin d)), l.Nodup →
      l.foldr (fun j F ↦ (coordDeriv 𝕜 j)^[α j] F) (fun x ↦ ∏ i : Fin d, g i (x i)) =
        fun x ↦ ∏ i : Fin d, (if i ∈ l then iteratedDeriv (α i) (g i) else g i) (x i) := by
    intro l hl; induction l with
    | nil => simp
    | cons j tl ih =>
      rcases List.nodup_cons.mp hl with ⟨hj, htl⟩
      let g_tl : Fin d → 𝕜 → 𝕜 := fun i ↦ if i ∈ tl then iteratedDeriv (α i) (g i) else g i
      have hg_tl : ∀ i, ContDiff 𝕜 ∞ (g_tl i) := fun i ↦ by
        dsimp only [g_tl]; split_ifs; exacts [hcd_iter i (α i), hg i]
      rw [List.foldr_cons, ih htl, iterate_coordDeriv_prod hg_tl j (α j)]
      ext x; refine prod_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j <;> simp [g_tl, hij, hj]
  rw [iteratedCoordDeriv_def, hfold (List.finRange d) (List.nodup_finRange d)]
  ext x; exact prod_congr rfl fun i _ ↦ by simp [List.mem_finRange i]

section Smoothness

variable {n : WithTop ℕ∞}

/-- $C^n$-smoothness of `MultiIndex.anisotropicMonomial` on $\mathrm{Fin}\, d \to \mathbb{K}$. -/
theorem contDiff_anisotropicMonomial (c h : Fin d → 𝕜) (ℓ : MultiIndex d) :
    ContDiff 𝕜 n (fun x : Fin d → 𝕜 ↦ anisotropicMonomial c h x ℓ) := by
  simp_rw [anisotropicMonomial_def]
  exact contDiff_prod fun k _ ↦
    (((contDiff_apply 𝕜 (fun _ : Fin d ↦ 𝕜) k).sub contDiff_const).div_const (h k)).pow (ℓ k)

/-- $C^n$-smoothness of `MultiIndex.scaledMonomial` on $\mathrm{Fin}\, d \to \mathbb{K}$. -/
theorem contDiff_scaledMonomial (c : Fin d → 𝕜) (h : 𝕜) (ℓ : MultiIndex d) :
    ContDiff 𝕜 n (fun x : Fin d → 𝕜 ↦ scaledMonomial c h x ℓ) := by
  simp_rw [scaledMonomial_eq_anisotropicMonomial]
  exact contDiff_anisotropicMonomial c (fun _ ↦ h) ℓ

/-- $C^n$-smoothness of `MultiIndex.taylorMonomial` on $\mathrm{Fin}\, d \to \mathbb{K}$. -/
theorem contDiff_taylorMonomial (c : Fin d → 𝕜) (h : 𝕜) (ℓ : MultiIndex d) :
    ContDiff 𝕜 n (fun x : Fin d → 𝕜 ↦ taylorMonomial c h x ℓ) := by
  simp_rw [taylorMonomial_def]
  exact (contDiff_scaledMonomial c h ℓ).div_const _

/-- $C^n$-smoothness of `MultiIndex.anisotropicMonomial` on `EuclideanSpace 𝕜 (Fin d)`. -/
theorem contDiff_anisotropicMonomial_euclideanSpace (c h : Fin d → 𝕜) (ℓ : MultiIndex d) :
    ContDiff 𝕜 n (fun x : EuclideanSpace 𝕜 (Fin d) ↦ anisotropicMonomial c h x.ofLp ℓ) :=
  (contDiff_anisotropicMonomial c h ℓ).comp
    (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin d ↦ 𝕜)).contDiff

/-- $C^n$-smoothness of `MultiIndex.scaledMonomial` on `EuclideanSpace 𝕜 (Fin d)`. -/
theorem contDiff_scaledMonomial_euclideanSpace (c : Fin d → 𝕜) (h : 𝕜) (ℓ : MultiIndex d) :
    ContDiff 𝕜 n (fun x : EuclideanSpace 𝕜 (Fin d) ↦ scaledMonomial c h x.ofLp ℓ) :=
  (contDiff_scaledMonomial c h ℓ).comp
    (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin d ↦ 𝕜)).contDiff

/-- $C^n$-smoothness of `MultiIndex.taylorMonomial` on `EuclideanSpace 𝕜 (Fin d)`. -/
theorem contDiff_taylorMonomial_euclideanSpace (c : Fin d → 𝕜) (h : 𝕜) (ℓ : MultiIndex d) :
    ContDiff 𝕜 n (fun x : EuclideanSpace 𝕜 (Fin d) ↦ taylorMonomial c h x.ofLp ℓ) :=
  (contDiff_taylorMonomial c h ℓ).comp
    (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin d ↦ 𝕜)).contDiff

end Smoothness

/-- First-order coordinate partial derivative of `MultiIndex.anisotropicMonomial`. -/
theorem coordDeriv_anisotropicMonomial (δ : Fin d) (c h : Fin d → 𝕜) (ℓ : MultiIndex d) :
    coordDeriv 𝕜 δ (fun x : Fin d → 𝕜 ↦ anisotropicMonomial c h x ℓ) =
      if ℓ δ = 0 then 0
      else fun x ↦ ((ℓ δ : 𝕜) / h δ) * anisotropicMonomial c h x (ℓ - Pi.single δ 1) := by
  let g : Fin d → 𝕜 → 𝕜 := fun k s ↦ ((s - c k) / h k) ^ (ℓ k)
  have hg : ∀ k, Differentiable 𝕜 (g k) := fun k ↦
    ((differentiable_id.sub_const (c k)).div_const (h k)).pow (ℓ k)
  have hfun : (fun x : Fin d → 𝕜 ↦ anisotropicMonomial c h x ℓ) = fun x ↦ ∏ k : Fin d, g k (x k) :=
    funext fun x ↦ anisotropicMonomial_def c h x ℓ
  rw [hfun, coordDeriv_prod hg δ]
  by_cases hℓ : ℓ δ = 0
  · simp only [hℓ, ↓reduceIte]; ext x
    have hg0 : g δ = fun _ ↦ 1 := funext fun s ↦ by simp [g, hℓ]
    exact prod_eq_zero (mem_univ δ) (by simp [hg0])
  · simp only [hℓ, ↓reduceIte]; ext x
    rw [← mul_prod_erase univ _ (mem_univ δ), Function.update_self]
    have hu : HasDerivAt (fun s ↦ (s - c δ) / h δ) ((1 - 0) / h δ) (x δ) :=
      ((hasDerivAt_id (x δ)).sub (hasDerivAt_const (x δ) (c δ))).div_const (h δ)
    have hder : deriv (g δ) (x δ) = ((ℓ δ : 𝕜) / h δ) * ((x δ - c δ) / h δ) ^ (ℓ δ - 1) :=
      (hu.pow (ℓ δ)).deriv.trans (by ring)
    rw [hder, mul_assoc, anisotropicMonomial_eq_mul_prod_erase c h x (ℓ - Pi.single δ 1) δ]
    congr 2; · simp
    · exact prod_congr rfl fun k hk ↦ by simp [g, ne_of_mem_erase hk]

/-- First-order coordinate partial derivative of `MultiIndex.scaledMonomial`. -/
theorem coordDeriv_scaledMonomial (δ : Fin d) (c : Fin d → 𝕜) (h : 𝕜) (ℓ : MultiIndex d) :
    coordDeriv 𝕜 δ (fun x : Fin d → 𝕜 ↦ scaledMonomial c h x ℓ) =
      if ℓ δ = 0 then 0
      else fun x ↦ ((ℓ δ : 𝕜) / h) * scaledMonomial c h x (ℓ - Pi.single δ 1) := by
  simp_rw [scaledMonomial_eq_anisotropicMonomial]
  exact coordDeriv_anisotropicMonomial δ c (fun _ ↦ h) ℓ

/-- When $\ell_\delta = 0$, the $\delta$-th coordinate partial derivative of
`MultiIndex.taylorMonomial` vanishes over any nontrivially normed field $\mathbb{K}$ (without any
characteristic assumption). -/
theorem coordDeriv_taylorMonomial_of_eq_zero {δ : Fin d} (c : Fin d → 𝕜) (h : 𝕜)
    {ℓ : MultiIndex d} (hℓ : ℓ δ = 0) :
    coordDeriv 𝕜 δ (fun x ↦ taylorMonomial c h x ℓ) = 0 := by
  have hfun : (fun x : Fin d → 𝕜 ↦ taylorMonomial c h x ℓ) =
      fun x ↦ ((ℓ.factorial : 𝕜)⁻¹) * scaledMonomial c h x ℓ :=
    funext fun x ↦ by rw [taylorMonomial_def, div_eq_inv_mul]
  rw [hfun, coordDeriv_const_mul, coordDeriv_scaledMonomial]
  ext x; simp [hℓ]

/-- Over `[CharZero 𝕜]`, `coordDeriv` shifts `taylorMonomial` by $-e_\delta$ scaled by $h^{-1}$. -/
theorem coordDeriv_taylorMonomial [CharZero 𝕜] (δ : Fin d) (c : Fin d → 𝕜) (h : 𝕜)
    (ℓ : MultiIndex d) :
    coordDeriv 𝕜 δ (fun x : Fin d → 𝕜 ↦ taylorMonomial c h x ℓ) =
      if ℓ δ = 0 then 0
      else fun x ↦ h⁻¹ * taylorMonomial c h x (ℓ - Pi.single δ 1) := by
  by_cases hℓ : ℓ δ = 0
  · simp only [hℓ, ↓reduceIte]; exact coordDeriv_taylorMonomial_of_eq_zero c h hℓ
  · simp only [hℓ, ↓reduceIte]
    have hfun : (fun x : Fin d → 𝕜 ↦ taylorMonomial c h x ℓ) =
        fun x ↦ ((ℓ.factorial : 𝕜)⁻¹) * scaledMonomial c h x ℓ :=
      funext fun x ↦ by rw [taylorMonomial_def, div_eq_inv_mul]
    rw [hfun, coordDeriv_const_mul, coordDeriv_scaledMonomial]; simp only [hℓ, ↓reduceIte]; ext x
    let m : MultiIndex d := ℓ - Pi.single δ 1
    have hle : (Pi.single δ 1 : MultiIndex d) ≤ ℓ := fun k ↦ by
      rcases eq_or_ne k δ with rfl | hk <;> simp_all; omega
    have hfac : ℓ.factorial = ℓ δ * m.factorial := by
      have hf := factorial_single_one_add δ m
      rwa [(add_comm _ m).trans (sub_add_cancel hle),
        show m δ + 1 = ℓ δ by simp only [m, Pi.sub_apply, Pi.single_eq_same]; omega] at hf
    have hne : (ℓ δ : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
    rw [taylorMonomial_def, hfac, Nat.cast_mul, mul_inv]
    calc ((ℓ δ : 𝕜)⁻¹ * (m.factorial : 𝕜)⁻¹) * ((ℓ δ : 𝕜) / h * scaledMonomial c h x m)
        = ((ℓ δ : 𝕜)⁻¹ * (ℓ δ : 𝕜)) * (h⁻¹ * (scaledMonomial c h x m / (m.factorial : 𝕜))) := by
          simp only [div_eq_mul_inv]; ring
      _ = h⁻¹ * (scaledMonomial c h x m / (m.factorial : 𝕜)) := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Center-derivative Kronecker-delta duality for `MultiIndex.taylorMonomial` ($h \neq 0$). -/
theorem pow_mul_iteratedCoordDeriv_taylorMonomial_self [CharZero 𝕜] (c : Fin d → 𝕜) {h : 𝕜}
    (hh : h ≠ 0) (α ℓ : MultiIndex d) :
    h ^ α.degree * iteratedCoordDeriv 𝕜 α (fun x ↦ taylorMonomial c h x ℓ) c =
      if α = ℓ then 1 else 0 := by
  let g : Fin d → 𝕜 → 𝕜 := fun i s ↦ (s - c i) ^ (ℓ i)
  have hg : ∀ i, ContDiff 𝕜 ∞ (g i) := fun i ↦ (contDiff_id.sub contDiff_const).pow (ℓ i)
  have hfun : (fun x : Fin d → 𝕜 ↦ taylorMonomial c h x ℓ) =
      fun x ↦ ((h⁻¹) ^ ℓ.degree * (ℓ.factorial : 𝕜)⁻¹) * ∏ i : Fin d, g i (x i) := by
    ext x; rw [taylorMonomial_def, scaledMonomial_eq_inv_pow_mul_monomial, monomial_def,
      div_eq_mul_inv]; simp only [Pi.sub_apply, g]; ring
  rw [hfun, iteratedCoordDeriv_const_mul, iteratedCoordDeriv_prod hg α]
  have h1d : ∀ i : Fin d, iteratedDeriv (α i) (g i) (c i) =
      if α i = ℓ i then ((ℓ i).factorial : 𝕜) else 0 := fun i ↦ by
    have hcomp := congr_fun (iteratedDeriv_comp_sub_const (α i) (fun z : 𝕜 ↦ z ^ (ℓ i)) (c i)) (c i)
    dsimp only [g]; rw [hcomp, sub_self, iteratedDeriv_fun_pow_zero, Nat.cast_ite, Nat.cast_zero]
  simp_rw [h1d]
  by_cases hαℓ : α = ℓ
  · subst hαℓ; simp only [↓reduceIte, ← Nat.cast_prod, ← factorial_def]
    calc h ^ α.degree * (((h⁻¹) ^ α.degree * (α.factorial : 𝕜)⁻¹) * (α.factorial : 𝕜))
        = (h ^ α.degree * (h⁻¹) ^ α.degree) * ((α.factorial : 𝕜)⁻¹ * (α.factorial : 𝕜)) := by ring
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hh, one_pow,
        inv_mul_cancel₀ (cast_factorial_ne_zero α), mul_one]
  · simp only [hαℓ, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i : Fin d, α i ≠ ℓ i := by by_contra! hall; exact hαℓ (funext hall)
    rw [prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero, mul_zero]

/-- Moving-center trajectory chain rule (`HasDerivAt`) for `MultiIndex.anisotropicMonomial` over
$\mathbb{K}$. -/
theorem hasDerivAt_anisotropicMonomial_moving_center (c : 𝕜 → Fin d → 𝕜) (c' h x : Fin d → 𝕜)
    (ℓ : MultiIndex d) (t : 𝕜) (hc : ∀ k : Fin d, HasDerivAt (fun s ↦ c s k) (c' k) t) :
    HasDerivAt (fun s ↦ anisotropicMonomial (c s) h x ℓ)
      (- ∑ k : Fin d, if ℓ k = 0 then 0
        else (c' k / h k) * (ℓ k : 𝕜) * anisotropicMonomial (c t) h x (ℓ - Pi.single k 1)) t := by
  let f : Fin d → 𝕜 → 𝕜 := fun k s ↦ ((x k - c s k) / h k) ^ (ℓ k)
  let f' : Fin d → 𝕜 := fun k ↦
    if ℓ k = 0 then 0 else -((c' k / h k) * (ℓ k : 𝕜) * ((x k - c t k) / h k) ^ (ℓ k - 1))
  have hf : ∀ k ∈ (univ : Finset (Fin d)), HasDerivAt (f k) (f' k) t := fun k _ ↦ by
    dsimp only [f, f']
    by_cases hk : ℓ k = 0
    · simp only [hk, pow_zero, ↓reduceIte]; exact hasDerivAt_const t 1
    · simp only [hk, ↓reduceIte]
      have h1 : HasDerivAt (fun s ↦ (x k - c s k) / h k) ((0 - c' k) / h k) t :=
        ((hasDerivAt_const t (x k)).sub (hc k)).div_const (h k)
      exact (h1.pow (ℓ k)).congr_deriv (by ring)
  have hfun : (fun s ↦ anisotropicMonomial (c s) h x ℓ) = fun s ↦ ∏ k : Fin d, f k s :=
    funext fun s ↦ anisotropicMonomial_def (c s) h x ℓ
  rw [hfun]
  refine (HasDerivAt.fun_finsetProd hf).congr_deriv ?_
  rw [← sum_neg_distrib]; refine sum_congr rfl fun k _ ↦ ?_
  dsimp only [f, f']
  by_cases hk : ℓ k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, smul_eq_mul]
    have hprod : ((x k - c t k) / h k) ^ (ℓ k - 1) *
        (∏ j ∈ univ.erase k, ((x j - c t j) / h j) ^ (ℓ j)) =
        anisotropicMonomial (c t) h x (ℓ - Pi.single k 1) := by
      rw [anisotropicMonomial_eq_mul_prod_erase (c t) h x (ℓ - Pi.single k 1) k]
      congr 1; · simp
      · exact prod_congr rfl fun j hj ↦ by simp [ne_of_mem_erase hj]
    rw [← hprod]; ring

/-- Moving-center trajectory chain rule (`HasDerivAt`) for `MultiIndex.scaledMonomial` over
$\mathbb{K}$. -/
theorem hasDerivAt_scaledMonomial_moving_center (c : 𝕜 → Fin d → 𝕜) (c' : Fin d → 𝕜) (h : 𝕜)
    (x : Fin d → 𝕜) (ℓ : MultiIndex d) (t : 𝕜)
    (hc : ∀ k : Fin d, HasDerivAt (fun s ↦ c s k) (c' k) t) :
    HasDerivAt (fun s ↦ scaledMonomial (c s) h x ℓ)
      (- ∑ k : Fin d, if ℓ k = 0 then 0
        else (c' k / h) * (ℓ k : 𝕜) * scaledMonomial (c t) h x (ℓ - Pi.single k 1)) t := by
  simp_rw [scaledMonomial_eq_anisotropicMonomial]
  exact hasDerivAt_anisotropicMonomial_moving_center c c' (fun _ ↦ h) x ℓ t hc

/-- Diagonal ($= 1$) and off-diagonal ($= 0$) center-derivative witness on `Fin 2 → ℝ`. -/
theorem pow_mul_iteratedCoordDeriv_taylorMonomial_fin_two_real :
    (2 : ℝ) ^ degree (![1, 2] : MultiIndex 2) *
      iteratedCoordDeriv ℝ (![1, 2] : MultiIndex 2)
        (fun x : Fin 2 → ℝ ↦ taylorMonomial (![1, -1]) 2 x ![1, 2]) (![1, -1]) = 1 ∧
    (2 : ℝ) ^ degree (![2, 1] : MultiIndex 2) *
      iteratedCoordDeriv ℝ (![2, 1] : MultiIndex 2)
        (fun x : Fin 2 → ℝ ↦ taylorMonomial (![1, -1]) 2 x ![1, 2]) (![1, -1]) = 0 := by
  have hh : (2 : ℝ) ≠ 0 := by norm_num
  have hne : (![2, 1] : MultiIndex 2) ≠ ![1, 2] := fun h ↦ by
    have h0 := congr_fun h 0; norm_num at h0
  rw [pow_mul_iteratedCoordDeriv_taylorMonomial_self (![1, -1]) hh ![1, 2] ![1, 2],
    pow_mul_iteratedCoordDeriv_taylorMonomial_self (![1, -1]) hh ![2, 1] ![1, 2]]
  simp [hne]

end SeparatedProductAndCalculus

end PartialDerivAndSmoothness

end MultiIndex
