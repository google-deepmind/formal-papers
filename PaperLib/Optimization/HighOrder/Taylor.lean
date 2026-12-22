module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Higher-Order Taylor Expansions, Banach's Polarization Theorem, and Regularized Tensor Steps

Reusable theory of higher-order directional/partial derivatives, $p$-th order Taylor polynomials,
Peano remainders, Banach's 1938 symmetric multilinear polarization theorem on real inner product
spaces, $L_p$-Lipschitz $p$-th derivatives, quadratic-perturbation stability, Nesterov's
high-order Taylor remainder bounds, and regularized tensor-step optimality.

## Main declarations

- `iteratedDirectionalDeriv`, `iteratedPartialDeriv`,
  `iteratedDirectionalDeriv_euclideanSpace_eq_sum`
- `highOrderTaylorPoly`, `peanoTaylorRemainder`, `hasFDerivAt_highOrderTaylorPoly`,
  `fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv`
- `norm_le_of_symmetric_diag_bound` (Banach 1938), `iteratedFDeriv_perm_eq`
- `HasLipschitzIteratedDeriv`, `HasLipschitzIteratedFDeriv`, `IsHighOrderSmoothConvex`,
  `hasLipschitzIteratedFDeriv_iff_of_contDiff`, quadratic stability (`add_quad`)
- `regularizedTaylorModel`, `IsRegularizedTensorStep`, Nesterov Theorem 1 & Lemma 1 bounds
- Nontrivial positive and negative witnesses (`exists_*_witness`)

## References

* M. Marques Alves, *Variants of the A-HPE and large-step A-HPE algorithms for strongly convex
  problems with applications to accelerated high-order tensor methods*, arXiv:2102.02045 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Section 1: Higher-Order Directional and Partial Derivatives -/

section DirectionalDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $i$-th order directional derivative of `g : E → ℝ` at `x` along the constant direction
`h`, defined by evaluating `iteratedFDeriv ℝ i g x` on `(h, …, h)`. -/
noncomputable def iteratedDirectionalDeriv (g : E → ℝ) (i : ℕ) (x h : E) : ℝ :=
  iteratedFDeriv ℝ i g x (fun _ : Fin i ↦ h)
theorem iteratedDirectionalDeriv_def (g : E → ℝ) (i : ℕ) (x h : E) :
    iteratedDirectionalDeriv g i x h = iteratedFDeriv ℝ i g x (fun _ : Fin i ↦ h) := rfl
@[simp, grind =]
theorem iteratedDirectionalDeriv_zero (g : E → ℝ) (x h : E) :
    iteratedDirectionalDeriv g 0 x h = g x := by simp [iteratedDirectionalDeriv_def]
@[simp, grind =]
theorem iteratedDirectionalDeriv_one (g : E → ℝ) (x h : E) :
    iteratedDirectionalDeriv g 1 x h = fderiv ℝ g x h := by
  simp [iteratedDirectionalDeriv_def, iteratedFDeriv_one_apply]
theorem iteratedDirectionalDeriv_two (g : E → ℝ) (x h : E) :
    iteratedDirectionalDeriv g 2 x h = fderiv ℝ (fderiv ℝ g) x h h := by
  simp [iteratedDirectionalDeriv_def, iteratedFDeriv_two_apply]
theorem iteratedDirectionalDeriv_smul (g : E → ℝ) (i : ℕ) (x : E) (t : ℝ) (h : E) :
    iteratedDirectionalDeriv g i x (t • h) = t ^ i * iteratedDirectionalDeriv g i x h := by
  rw [iteratedDirectionalDeriv_def, iteratedDirectionalDeriv_def]
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ i g x).map_smul_univ (fun _ : Fin i ↦ t) (fun _ : Fin i ↦ h)
@[simp, grind =]
theorem iteratedDirectionalDeriv_zero_right (g : E → ℝ) {i : ℕ} (hi : i ≠ 0) (x : E) :
    iteratedDirectionalDeriv g i x 0 = 0 := by
  simpa [zero_pow hi] using iteratedDirectionalDeriv_smul g i x 0 (0 : E)
@[simp]
theorem iteratedDirectionalDeriv_const_of_ne_zero (c : ℝ) {i : ℕ} (hi : i ≠ 0) (x h : E) :
    iteratedDirectionalDeriv (fun _ : E ↦ c) i x h = 0 := by
  rw [iteratedDirectionalDeriv_def, iteratedFDeriv_const_of_ne hi]; simp
theorem iteratedDirectionalDeriv_add {g₁ g₂ : E → ℝ} {i : ℕ} {x : E}
    (hg₁ : ContDiffAt ℝ i g₁ x) (hg₂ : ContDiffAt ℝ i g₂ x) (h : E) :
    iteratedDirectionalDeriv (fun y ↦ g₁ y + g₂ y) i x h =
      iteratedDirectionalDeriv g₁ i x h + iteratedDirectionalDeriv g₂ i x h :=
  congrArg (fun L ↦ L (fun _ ↦ h)) (fun_iteratedFDeriv_add_apply hg₁ hg₂)
theorem iteratedDirectionalDeriv_sub {g₁ g₂ : E → ℝ} {i : ℕ} {x : E}
    (hg₁ : ContDiffAt ℝ i g₁ x) (hg₂ : ContDiffAt ℝ i g₂ x) (h : E) :
    iteratedDirectionalDeriv (fun y ↦ g₁ y - g₂ y) i x h =
      iteratedDirectionalDeriv g₁ i x h - iteratedDirectionalDeriv g₂ i x h :=
  congrArg (fun L ↦ L (fun _ ↦ h)) (fun_iteratedFDeriv_sub_apply hg₁ hg₂)
theorem iteratedDirectionalDeriv_const_smul {g : E → ℝ} {i : ℕ} {x : E}
    (hg : ContDiffAt ℝ i g x) (c : ℝ) (h : E) :
    iteratedDirectionalDeriv (fun y ↦ c • g y) i x h = c * iteratedDirectionalDeriv g i x h :=
  congrArg (fun L ↦ L (fun _ ↦ h)) (iteratedFDeriv_const_smul_apply' (a := c) hg)
theorem iteratedDirectionalDeriv_const_mul {g : E → ℝ} {i : ℕ} {x : E}
    (hg : ContDiffAt ℝ i g x) (c : ℝ) (h : E) :
    iteratedDirectionalDeriv (fun y ↦ c * g y) i x h = c * iteratedDirectionalDeriv g i x h :=
  iteratedDirectionalDeriv_const_smul hg c h
end DirectionalDeriv

section DirectionalDerivInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem iteratedDirectionalDeriv_one_eq_inner {g : E → ℝ} {x v : E}
    (hg : HasFDerivAt g (innerSL ℝ v) x) (h : E) :
    iteratedDirectionalDeriv g 1 x h = ⟪v, h⟫ := by
  rw [iteratedDirectionalDeriv_one, hg.fderiv, innerSL_apply_apply]
theorem iteratedDirectionalDeriv_two_eq_inner {g : E → ℝ} {x : E} {H : E →L[ℝ] E}
    (hg : HasFDerivAt (fderiv ℝ g) ((innerSL ℝ (E := E)).comp H) x) (h : E) :
    iteratedDirectionalDeriv g 2 x h = ⟪H h, h⟫ := by
  rw [iteratedDirectionalDeriv_two, hg.fderiv]; simp
end DirectionalDerivInner

section PartialDeriv

/-- The $i$-th order coordinate partial derivative of `g : EuclideanSpace ℝ (Fin d) → ℝ` at `x`
along the coordinate index tuple `j : Fin i → Fin d`. -/
noncomputable def iteratedPartialDeriv {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ)
    (j : Fin i → Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedFDeriv ℝ i g x (fun r ↦ EuclideanSpace.single (j r) 1)
theorem iteratedPartialDeriv_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ)
    (j : Fin i → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedPartialDeriv g i j x =
      iteratedFDeriv ℝ i g x (fun r ↦ EuclideanSpace.single (j r) 1) := rfl

/-- Coordinate expansion of the $i$-th order directional derivative on `EuclideanSpace ℝ (Fin d)`
as a sum of products of partial derivatives and coordinate entries of `h`. -/
theorem iteratedDirectionalDeriv_euclideanSpace_eq_sum {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ) (x h : EuclideanSpace ℝ (Fin d)) :
    iteratedDirectionalDeriv g i x h =
      ∑ j : Fin i → Fin d, iteratedPartialDeriv g i j x * ∏ r : Fin i, h.ofLp (j r) := by
  rw [iteratedDirectionalDeriv_def, show (fun _ : Fin i ↦ h) =
      fun _ : Fin i ↦ ∑ k ∈ (Finset.univ : Finset (Fin d)),
        h.ofLp k • EuclideanSpace.single k (1 : ℝ) from funext fun _ ↦ by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
  change (iteratedFDeriv ℝ i g x).toMultilinearMap _ = _
  rw [(iteratedFDeriv ℝ i g x).toMultilinearMap.map_sum_finset, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [(iteratedFDeriv ℝ i g x).toMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm,
      iteratedPartialDeriv_def]; rfl
end PartialDeriv

/-! ### Section 2: $p$-th Order Taylor Polynomial, Peano Remainder, and Differentiation -/

section TaylorPoly
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $p$-th order Taylor polynomial of `g : E → ℝ` anchored at `z`, evaluated at `x`:
`g z + ∑ i ∈ Icc 1 p, (1 / i!) * ∇^i g(z)[x - z]`. -/
noncomputable def highOrderTaylorPoly (g : E → ℝ) (p : ℕ) (z x : E) : ℝ :=
  g z + ∑ i ∈ Finset.Icc 1 p, (1 / (i.factorial : ℝ)) * iteratedDirectionalDeriv g i z (x - z)
theorem highOrderTaylorPoly_def (g : E → ℝ) (p : ℕ) (z x : E) :
    highOrderTaylorPoly g p z x = g z + ∑ i ∈ Finset.Icc 1 p,
      (1 / (i.factorial : ℝ)) * iteratedDirectionalDeriv g i z (x - z) := rfl
@[simp, grind =]
theorem highOrderTaylorPoly_zero (g : E → ℝ) (z x : E) :
    highOrderTaylorPoly g 0 z x = g z := by simp [highOrderTaylorPoly_def]
@[simp, grind =]
theorem highOrderTaylorPoly_self (g : E → ℝ) (p : ℕ) (z : E) :
    highOrderTaylorPoly g p z z = g z := by
  rw [highOrderTaylorPoly_def, sub_self, Finset.sum_eq_zero fun i hi ↦ by
    simp [iteratedDirectionalDeriv_zero_right g (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1) z],
    add_zero]
theorem highOrderTaylorPoly_eq_sum_range (g : E → ℝ) (p : ℕ) (z x : E) :
    highOrderTaylorPoly g p z x = ∑ i ∈ Finset.range (p + 1),
      (1 / (i.factorial : ℝ)) * iteratedDirectionalDeriv g i z (x - z) := by
  rw [highOrderTaylorPoly_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos p),
    show Finset.Ico 1 (p + 1) = Finset.Icc 1 p from by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]; simp
theorem highOrderTaylorPoly_succ (g : E → ℝ) (p : ℕ) (z x : E) :
    highOrderTaylorPoly g (p + 1) z x =
      highOrderTaylorPoly g p z x +
        (1 / ((p + 1).factorial : ℝ)) * iteratedDirectionalDeriv g (p + 1) z (x - z) := by
  rw [highOrderTaylorPoly_eq_sum_range, highOrderTaylorPoly_eq_sum_range, Finset.sum_range_succ]
theorem highOrderTaylorPoly_add {g₁ g₂ : E → ℝ} {p : ℕ} {z : E}
    (hg₁ : ContDiffAt ℝ p g₁ z) (hg₂ : ContDiffAt ℝ p g₂ z) (x : E) :
    highOrderTaylorPoly (fun y ↦ g₁ y + g₂ y) p z x =
      highOrderTaylorPoly g₁ p z x + highOrderTaylorPoly g₂ p z x := by
  simp only [highOrderTaylorPoly_eq_sum_range, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ by
    have hip : (i : WithTop ℕ∞) ≤ p := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [iteratedDirectionalDeriv_add (hg₁.of_le hip) (hg₂.of_le hip), mul_add]
theorem highOrderTaylorPoly_sub {g₁ g₂ : E → ℝ} {p : ℕ} {z : E}
    (hg₁ : ContDiffAt ℝ p g₁ z) (hg₂ : ContDiffAt ℝ p g₂ z) (x : E) :
    highOrderTaylorPoly (fun y ↦ g₁ y - g₂ y) p z x =
      highOrderTaylorPoly g₁ p z x - highOrderTaylorPoly g₂ p z x := by
  simp only [highOrderTaylorPoly_eq_sum_range, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ by
    have hip : (i : WithTop ℕ∞) ≤ p := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [iteratedDirectionalDeriv_sub (hg₁.of_le hip) (hg₂.of_le hip), mul_sub]
theorem highOrderTaylorPoly_const_smul {g : E → ℝ} {p : ℕ} {z : E}
    (hg : ContDiffAt ℝ p g z) (c : ℝ) (x : E) :
    highOrderTaylorPoly (fun y ↦ c • g y) p z x = c * highOrderTaylorPoly g p z x := by
  simp only [highOrderTaylorPoly_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    have hip : (i : WithTop ℕ∞) ≤ p := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [iteratedDirectionalDeriv_const_smul (hg.of_le hip)]; ring

/-- The normalized Peano remainder `(g x - Φ_g^p(x; z)) / ‖x - z‖ ^ p`, set to `0` at `x = z`. -/
noncomputable def peanoTaylorRemainder (g : E → ℝ) (p : ℕ) (z x : E) : ℝ :=
  by classical exact if x = z then 0 else (g x - highOrderTaylorPoly g p z x) / ‖x - z‖ ^ p
theorem peanoTaylorRemainder_def (g : E → ℝ) (p : ℕ) (z x : E) :
    peanoTaylorRemainder g p z x =
      by classical exact if x = z then 0 else (g x - highOrderTaylorPoly g p z x) / ‖x - z‖ ^ p :=
  rfl
@[simp, grind =]
theorem peanoTaylorRemainder_self (g : E → ℝ) (p : ℕ) (z : E) :
    peanoTaylorRemainder g p z z = 0 := by classical simp [peanoTaylorRemainder_def]
theorem peanoTaylorRemainder_of_ne (g : E → ℝ) (p : ℕ) {z x : E} (hx : x ≠ z) :
    peanoTaylorRemainder g p z x = (g x - highOrderTaylorPoly g p z x) / ‖x - z‖ ^ p := by
  classical simp [peanoTaylorRemainder_def, hx]

/-- Exact Taylor identity with the Peano remainder for any `p ≥ 1`. -/
theorem eq_highOrderTaylorPoly_add_peanoTaylorRemainder (g : E → ℝ) {p : ℕ} (hp : 1 ≤ p)
    (z x : E) :
    g x = highOrderTaylorPoly g p z x + peanoTaylorRemainder g p z x * ‖x - z‖ ^ p := by
  by_cases hx : x = z
  · subst hx; simp [zero_pow (Nat.ne_of_gt hp)]
  · rw [peanoTaylorRemainder_of_ne g p hx,
      div_mul_cancel₀ _ (pow_ne_zero p (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))), add_sub_cancel]

/-- The $p$-th order Taylor remainder is `o(‖x - z‖^p)` as `x → z` iff the normalized Peano
remainder tends to `0` as `x → z`. -/
theorem isLittleO_sub_highOrderTaylorPoly_iff (g : E → ℝ) {p : ℕ} (hp : 1 ≤ p) (z : E) :
    (fun x ↦ g x - highOrderTaylorPoly g p z x) =o[𝓝 z] (fun x ↦ ‖x - z‖ ^ p) ↔
      Tendsto (peanoTaylorRemainder g p z) (𝓝 z) (𝓝 0) := by
  rw [Asymptotics.isLittleO_iff, Metric.tendsto_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h c hc ↦ ?_⟩
  · filter_upwards [h (half_pos hε)] with x hx
    rw [Real.dist_eq, sub_zero]; by_cases hxz : x = z
    · subst hxz; simpa using hε
    · rw [peanoTaylorRemainder_of_ne g p hxz, abs_div, abs_pow, abs_norm]
      have hpos : 0 < ‖x - z‖ ^ p := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)) p
      rw [div_lt_iff₀ hpos]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hx
      linarith [mul_lt_mul_of_pos_right (half_lt_self hε) hpos]
  · filter_upwards [h c hc] with x hx
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    by_cases hxz : x = z
    · subst hxz; simp [zero_pow (Nat.ne_of_gt hp)]
    · rw [peanoTaylorRemainder_of_ne g p hxz, abs_div, abs_pow, abs_norm] at hx
      exact ((div_lt_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)) p)).mp hx).le

/-- Local symmetry of iterated Fréchet derivatives: for `g` that is `C^i` at `z`,
`iteratedFDeriv ℝ i g z` is invariant under arbitrary permutations of its `i` arguments. -/
theorem iteratedFDeriv_perm_eq {g : E → ℝ} {i : ℕ} {z : E} (hg : ContDiffAt ℝ i g z)
    (σ : Equiv.Perm (Fin i)) (v : Fin i → E) :
    iteratedFDeriv ℝ i g z (v ∘ σ) = iteratedFDeriv ℝ i g z v := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hg.contDiffOn (m := i) le_rfl (by simp)
  obtain ⟨V, hVU, hVopen, hzV⟩ := mem_nhds_iff.mp hU_mem
  have hV : ContDiffOn ℝ i g V := hU_cd.mono hVU
  have hAlong : ∀ (k : ℕ), (k : WithTop ℕ∞) ≤ i → ∀ (m : Fin k → E) {x : E}, x ∈ V →
      TauCeti.iteratedFDerivAlong ℝ (List.ofFn m) g x = iteratedFDeriv ℝ k g x m := fun k ↦ by
    induction k with
    | zero => intro _ m x _; simp [Subsingleton.elim m Fin.elim0]
    | succ k ih =>
      intro hk m x hx
      have hlt : (k : WithTop ℕ∞) < i := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk
      have hev : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun j : Fin k ↦ m j.succ) g =ᶠ[𝓝 x]
          fun y ↦ iteratedFDeriv ℝ k g y (fun j : Fin k ↦ m j.succ) :=
        Filter.eventually_of_mem (hVopen.mem_nhds hx) fun y hy ↦ ih hlt.le _ hy
      rw [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq,
        fderiv_continuousMultilinear_apply_const_apply
          ((hV.contDiffAt (hVopen.mem_nhds hx)).differentiableAt_iteratedFDeriv hlt),
        iteratedFDeriv_succ_apply_left]; rfl
  have hSwap : ∀ (u w : E) (vs : List E), ((u :: w :: vs).length : WithTop ℕ∞) ≤ i →
      ∀ {x : E}, x ∈ V → TauCeti.iteratedFDerivAlong ℝ (u :: w :: vs) g x =
        TauCeti.iteratedFDerivAlong ℝ (w :: u :: vs) g x := fun u w vs hlen x hx ↦ by
    have h2 : ContDiffAt ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs g) x :=
      (hV.iteratedFDerivAlong hVopen vs
        (le_of_eq_of_le (by simp only [List.length_cons]; push_cast; ring) hlen)).contDiffAt
        (hVopen.mem_nhds hx)
    have hd : DifferentiableAt ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs g)) x :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons,
      fderiv_clm_apply hd (differentiableAt_const w), TauCeti.iteratedFDerivAlong_cons_apply,
      TauCeti.iteratedFDerivAlong_cons, fderiv_clm_apply hd (differentiableAt_const u),
      fderiv_const_apply w, fderiv_const_apply u]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    exact h2.isSymmSndFDerivAt (by simp) u w
  have hPerm : ∀ {vs ws : List E}, vs.Perm ws → (vs.length : WithTop ℕ∞) ≤ i → ∀ {x : E}, x ∈ V →
      TauCeti.iteratedFDerivAlong ℝ vs g x = TauCeti.iteratedFDerivAlong ℝ ws g x := by
    intro vs ws h; induction h with
    | nil => intro _ _ _; rfl
    | @cons a l₁ l₂ _ ih =>
      intro hlen x hx
      have hev : TauCeti.iteratedFDerivAlong ℝ l₁ g =ᶠ[𝓝 x] TauCeti.iteratedFDerivAlong ℝ l₂ g :=
        Filter.eventually_of_mem (hVopen.mem_nhds hx) fun y hy ↦
          ih (le_trans (by exact_mod_cast Nat.le_succ _) hlen) hy
      rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
        hev.fderiv_eq]
    | swap a b l => intro hlen x hx; exact hSwap b a l hlen hx
    | trans h₁₂ _ ih₁ ih₂ =>
      intro hlen x hx; exact (ih₁ hlen hx).trans (ih₂ (h₁₂.length_eq ▸ hlen) hx)
  rw [← hAlong i le_rfl (v ∘ σ) hzV, ← hAlong i le_rfl v hzV]
  refine hPerm ?_ (by simp) hzV
  classical
  rw [List.perm_iff_count]; intro a; simp only [List.count_ofFn]
  exact Finset.card_bij (fun k _ ↦ σ k)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h) fun k hk ↦
    ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩

/-- Fréchet derivative of `x ↦ ∇^i g(z)[x - z]` for `C^i` functions at `z` (`i ≥ 1`). -/
theorem hasFDerivAt_iteratedDirectionalDeriv_sub {g : E → ℝ} {i : ℕ} (hi : 1 ≤ i) {z : E}
    (hg : ContDiffAt ℝ i g z) (x : E) :
    HasFDerivAt (fun y ↦ iteratedDirectionalDeriv g i z (y - z))
      ((i : ℝ) • ((iteratedFDeriv ℝ i g z).toContinuousLinearMap (fun _ : Fin i ↦ x - z)
        ⟨0, hi⟩)) x := by
  classical
  have hraw := HasFDerivAt.multilinear_comp (f := iteratedFDeriv ℝ i g z)
    (g := fun (_ : Fin i) (y : E) ↦ y - z) (g' := fun _ : Fin i ↦ ContinuousLinearMap.id ℝ E)
    (x := x) (fun _ ↦ (hasFDerivAt_id x).sub_const z)
  have heq : (i : ℝ) • ((iteratedFDeriv ℝ i g z).toContinuousLinearMap (fun _ : Fin i ↦ x - z)
        ⟨0, hi⟩) =
      ∑ j : Fin i, ((iteratedFDeriv ℝ i g z).toContinuousLinearMap (fun _ : Fin i ↦ x - z) j) ∘L
        ContinuousLinearMap.id ℝ E := by
    ext u
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousMultilinearMap.toContinuousLinearMap_apply, smul_eq_mul]
    have hconst : ∀ j : Fin i,
        iteratedFDeriv ℝ i g z (Function.update (fun _ : Fin i ↦ x - z) j u) =
          iteratedFDeriv ℝ i g z (Function.update (fun _ : Fin i ↦ x - z) ⟨0, hi⟩ u) := fun j ↦ by
      let σ := Equiv.swap j ⟨0, hi⟩
      rw [show Function.update (fun _ : Fin i ↦ x - z) j u =
          Function.update (fun _ : Fin i ↦ x - z) ⟨0, hi⟩ u ∘ σ from by
        ext k; by_cases hkj : k = j
        · subst hkj; simp [σ]
        · by_cases hk0 : k = ⟨0, hi⟩
          · subst hk0; simp [σ, Equiv.swap_apply_right, hkj, Ne.symm hkj]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hkj hk0, hkj, hk0]]
      exact iteratedFDeriv_perm_eq hg σ _
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact heq ▸ hraw

/-- Fréchet derivative of the $p$-th order Taylor polynomial `x ↦ Φ_g^p(x; z)` for `C^p` functions
at `z`. -/
theorem hasFDerivAt_highOrderTaylorPoly {g : E → ℝ} {p : ℕ} {z : E} (hg : ContDiffAt ℝ p g z)
    (x : E) :
    HasFDerivAt (fun y ↦ highOrderTaylorPoly g p z y)
      (∑ j ∈ Finset.range p, (1 / (j.factorial : ℝ)) •
        ((iteratedFDeriv ℝ (j + 1) g z).toContinuousLinearMap
          (fun _ : Fin (j + 1) ↦ x - z) 0)) x := by
  rw [show (fun y ↦ highOrderTaylorPoly g p z y) = fun y ↦ g z + ∑ j ∈ Finset.range p,
      (1 / ((j + 1).factorial : ℝ)) * iteratedDirectionalDeriv g (j + 1) z (y - z)
      from funext fun y ↦
    by
      rw [highOrderTaylorPoly_def]; congr 1
      refine Finset.sum_nbij (· - 1)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun a ha b hb hab ↦ by
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; dsimp at hab; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega),
          Nat.add_sub_cancel j 1⟩) fun i hi ↦ by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
        simp]
  have hsum : HasFDerivAt
      (fun y ↦ ∑ j ∈ Finset.range p,
        (1 / ((j + 1).factorial : ℝ)) * iteratedDirectionalDeriv g (j + 1) z (y - z))
      (∑ j ∈ Finset.range p, (1 / (j.factorial : ℝ)) •
        ((iteratedFDeriv ℝ (j + 1) g z).toContinuousLinearMap
          (fun _ : Fin (j + 1) ↦ x - z) 0)) x := by
    refine HasFDerivAt.fun_sum fun j hj ↦ ?_
    have hjp : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ p := by exact_mod_cast Finset.mem_range.mp hj
    have hd := (hasFDerivAt_iteratedDirectionalDeriv_sub (Nat.succ_pos j)
      (hg.of_le hjp) x).const_mul (1 / ((j + 1).factorial : ℝ))
    convert hd using 1
    rw [smul_smul]; congr 1
    rw [Nat.factorial_succ]; push_cast
    have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h1]
  exact hsum.const_add (g z)
theorem fderiv_highOrderTaylorPoly_apply {g : E → ℝ} {p : ℕ} {z : E} (hg : ContDiffAt ℝ p g z)
    (x u : E) :
    fderiv ℝ (fun y ↦ highOrderTaylorPoly g p z y) x u =
      ∑ j ∈ Finset.range p, (1 / (j.factorial : ℝ)) *
        iteratedFDeriv ℝ (j + 1) g z (Function.update (fun _ : Fin (j + 1) ↦ x - z) 0 u) := by
  rw [(hasFDerivAt_highOrderTaylorPoly hg x).fderiv]; simp

/-- The directional derivative of the $p$-th order Taylor polynomial of `g` in direction `u`
equals the `(p - 1)`-th order Taylor polynomial of `y ↦ Dg(y) u`. -/
theorem fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv {g : E → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {z : E} (hg : ContDiff ℝ p g) (x u : E) :
    fderiv ℝ (fun y ↦ highOrderTaylorPoly g p z y) x u =
      highOrderTaylorPoly (fun y ↦ fderiv ℝ g y u) (p - 1) z x := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [fderiv_highOrderTaylorPoly_apply hg.contDiffAt x u,
    show q + 1 - 1 = q from Nat.add_sub_cancel q 1, highOrderTaylorPoly_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 1
  have hjp : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ q + 1 := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  rw [iteratedDirectionalDeriv_def, hg.iteratedFDeriv_fderiv_apply (by simpa using hjp) u z,
    show Function.update (fun _ : Fin (j + 1) ↦ x - z) 0 u = Fin.cons u (fun _ : Fin j ↦ x - z)
      from by ext k; exact Fin.cases (by simp) (fun r ↦ by simp [Fin.succ_ne_zero]) k]
  exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := g) (x := z)
    (Fin.cons u (fun _ : Fin j ↦ x - z))).trans (by simp)
end TaylorPoly

/-! ### Section 3: Banach's Theorem (1938) for Symmetric Multilinear Forms -/

section BanachPolarization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma card_fin_lt {p k : ℕ} (hkp : k ≤ p) :
    (Finset.univ.filter (fun i : Fin p ↦ i.val < k)).card = k := by
  rw [show Finset.univ.filter (fun i : Fin p ↦ i.val < k) =
      Finset.univ.map ⟨Fin.castLE hkp, Fin.castLE_injective hkp⟩ from by
    ext ⟨m, hm⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hmk ↦ ⟨⟨m, hmk⟩, rfl⟩, fun ⟨⟨r, hr⟩, h⟩ ↦ by cases h; exact hr⟩,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma symmetric_multilinear_diag_add {p : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → E), L (v ∘ σ) = L v) (a b : E) :
    L (fun _ ↦ a + b) =
      ∑ k ∈ Finset.range (p + 1),
        (p.choose k : ℝ) * L (fun i : Fin p ↦ if i.val < k then a else b) := by
  classical
  have hstep : L (fun _ : Fin p ↦ a + b) =
      ∑ s : Finset (Fin p), L (fun i ↦ if i ∈ s then a else b) := by
    rw [show (fun _ : Fin p ↦ a + b) = fun _ : Fin p ↦ ∑ c : Bool, if c then a else b from by
      ext _; simp]
    have hmap := L.toMultilinearMap.map_sum_finset (fun (_ : Fin p) (c : Bool) ↦ if c then a else b)
      (fun _ : Fin p ↦ (Finset.univ : Finset Bool))
    rw [Fintype.piFinset_univ] at hmap; change L.toMultilinearMap _ = _; rw [hmap]
    refine Finset.sum_bij (fun f _ ↦ Finset.univ.filter (fun i ↦ f i = true))
      (fun _ _ ↦ Finset.mem_univ _) (fun f₁ _ f₂ _ h ↦ funext fun i ↦ by
        have hi : i ∈ Finset.univ.filter (fun j ↦ f₁ j = true) ↔
            i ∈ Finset.univ.filter (fun j ↦ f₂ j = true) := by rw [h]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : f₁ i <;> cases h2 : f₂ i <;> simp_all)
      (fun s _ ↦ ⟨fun i ↦ decide (i ∈ s), Finset.mem_univ _, by ext i; simp⟩)
      fun f _ ↦ congrArg L (funext fun i ↦ by simp)
  rw [hstep, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (p + 1))
    (g := Finset.card) (f := fun s : Finset (Fin p) ↦ L (fun i ↦ if i ∈ s then a else b))
    (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_univ s).trans_eq (Fintype.card_fin p))))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkp : k ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hconst : ∀ s ∈ Finset.univ.filter (fun s : Finset (Fin p) ↦ s.card = k),
      L (fun i ↦ if i ∈ s then a else b) = L (fun i : Fin p ↦ if i.val < k then a else b) := by
    intro s hs
    let S₂ := Finset.univ.filter (fun i : Fin p ↦ i.val < k)
    have hcard : s.card = S₂.card := (Finset.mem_filter.mp hs).2.trans (card_fin_lt hkp).symm
    let e₁ : {i : Fin p // i ∈ s} ≃ {i : Fin p // i ∈ S₂} :=
      Fintype.equivOfCardEq (by simp [hcard])
    let e₂ : {i : Fin p // i ∉ s} ≃ {i : Fin p // i ∉ S₂} :=
      Fintype.equivOfCardEq (by simp [hcard])
    let σ : Equiv.Perm (Fin p) :=
      (Equiv.sumCompl (· ∈ s)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S₂)))
    rw [show (fun i : Fin p ↦ if i ∈ s then a else b) =
        (fun i : Fin p ↦ if i.val < k then a else b) ∘ σ from by
      ext i; simp only [Function.comp_apply]
      by_cases hi : i ∈ s
      · simp [σ, hi, (Finset.mem_filter.mp (e₁ ⟨i, hi⟩).property).2]
      · have h2 : ¬ (e₂ ⟨i, hi⟩).val.val < k := by simpa [S₂] using (e₂ ⟨i, hi⟩).property
        simp [σ, hi, h2]]
    exact hsym σ _
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    show Finset.univ.filter (fun s : Finset (Fin p) ↦ s.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin p)) from by ext s; simp,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma cos_mul_add_eq_sum (p : ℕ) (θ α : ℝ) :
    Real.cos ((p : ℝ) * θ + α) =
      ∑ k ∈ Finset.range (p + 1), (p.choose k : ℝ) * Real.cos θ ^ k * Real.sin θ ^ (p - k) *
        (Complex.exp (Complex.I * α) * Complex.I ^ (p - k)).re := by
  have hEuler : Complex.exp ((((p : ℝ) * θ + α : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * α) * (Complex.cos θ + Complex.I * Complex.sin θ) ^ p := by
    rw [show Complex.cos θ + Complex.I * Complex.sin θ = Complex.exp ((θ : ℂ) * Complex.I) from by
      rw [Complex.exp_mul_I]; ring, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← Complex.exp_ofReal_mul_I_re, hEuler, add_pow, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Complex.exp (Complex.I * α) *
      (Complex.cos θ ^ k * (Complex.I * Complex.sin θ) ^ (p - k) * (p.choose k : ℂ)) =
      (((p.choose k : ℝ) * Real.cos θ ^ k * Real.sin θ ^ (p - k) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * α) * Complex.I ^ (p - k)) from by rw [mul_pow]; push_cast; ring,
    Complex.re_ofReal_mul]

private lemma natDegree_ge_of_alternating_sign {p : ℕ} (hp : 1 ≤ p) (Q : Polynomial ℝ) (m : ℤ)
    (t : ℕ → ℝ) (ht : ∀ j : ℕ, j + 1 < p → t (j + 1) < t j)
    (hsign : ∀ j : ℕ, j < p → 0 < (-1 : ℝ) ^ (m + (j : ℤ)) * Q.eval (t j)) :
    Q ≠ 0 ∧ p - 1 ≤ Q.natDegree := by
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by have := hsign 0 hp; simp [h0] at this
  refine ⟨hQ_ne, ?_⟩
  by_cases hp1 : p = 1
  · omega
  have hroot : ∀ j : Fin (p - 1),
      ∃ r : ℝ, t (j.val + 1) < r ∧ r < t j.val ∧ Q.IsRoot r := fun j ↦ by
    have hj1 : j.val + 1 < p := by omega
    have hlt := ht j.val hj1
    have hprod_neg : Q.eval (t (j.val + 1)) * Q.eval (t j.val) < 0 := by
      have h1 : ((-1 : ℝ) ^ (m + ((j.val + 1 : ℕ) : ℤ))) * ((-1 : ℝ) ^ (m + (j.val : ℤ))) = -1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
          show m + ((j.val + 1 : ℕ) : ℤ) + (m + (j.val : ℤ)) = 2 * (m + (j.val : ℤ)) + 1 from by
            push_cast; ring, zpow_add₀ (by norm_num), zpow_mul]; norm_num
      have hmul := mul_pos (hsign (j.val + 1) hj1) (hsign j.val (Nat.lt_of_succ_lt hj1))
      nlinarith [h1]
    rcases lt_or_gt_of_ne (show Q.eval (t j.val) ≠ 0 from fun h ↦ by
      rw [h, mul_zero] at hprod_neg; exact lt_irrefl _ hprod_neg) with hjneg | hjpos
    · obtain ⟨r, hr, hQr⟩ := intermediate_value_Ioo' hlt.le Q.continuousOn ⟨hjneg, by nlinarith⟩
      exact ⟨r, hr.1, hr.2, hQr⟩
    · obtain ⟨r, hr, hQr⟩ := intermediate_value_Ioo hlt.le Q.continuousOn ⟨by nlinarith, hjpos⟩
      exact ⟨r, hr.1, hr.2, hQr⟩
  choose r hr1 hr2 hrRoot using hroot
  have ht_anti : ∀ a b : ℕ, a ≤ b → b < p → t b ≤ t a := fun a b hab hb ↦ by
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact (ht k hb).le.trans (ih (Nat.lt_of_succ_lt hb))
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [ht_anti (i.val + 1) j.val hlt (by omega), hr1 i, hr2 j, hij]
    · linarith [ht_anti (j.val + 1) i.val hgt (by omega), hr1 j, hr2 i, hij]
  classical
  let S : Finset ℝ := Finset.univ.image r
  have hSsub : S.val ≤ Q.roots := by
    rw [Finset.val_le_iff_val_subset]; intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
    exact (Polynomial.mem_roots hQ_ne).mpr (hrRoot j)
  exact (by rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin] :
    p - 1 = S.card).le.trans ((Multiset.card_le_card hSsub).trans (Polynomial.card_roots' Q))

private lemma banach_two_dim_sq_add_sq_le {p : ℕ} (hp : 1 ≤ p)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → E), L (v ∘ σ) = L v)
    {M : ℝ} (hM : 0 ≤ M) (hdiag : ∀ h : E, |L (fun _ ↦ h)| ≤ M * ‖h‖ ^ p)
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    L (fun _ ↦ u) ^ 2 + L (fun i : Fin p ↦ if i.val < p - 1 then u else v) ^ 2 ≤ M ^ 2 := by
  classical
  let a : ℕ → ℝ := fun k ↦ L (fun i : Fin p ↦ if i.val < k then u else v)
  have hap : a p = L (fun _ ↦ u) := by simp only [a]; congr 1; ext i; simp [i.isLt]
  rw [← hap]; by_contra hlt; push Not at hlt
  set R : ℝ := Real.sqrt (a p ^ 2 + a (p - 1) ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg M) hlt)
  have hRM : M < R := by rw [← Real.sqrt_sq hM]; exact Real.sqrt_lt_sqrt (sq_nonneg M) hlt
  have hR_sq : R ^ 2 = a p ^ 2 + a (p - 1) ^ 2 := Real.sq_sqrt (by positivity)
  let z0 : ℂ := ⟨a p / R, -(a (p - 1)) / R⟩
  have hz0_norm : ‖z0‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z0, ← sq, show (a p / R) ^ 2 + (-(a (p - 1)) / R) ^ 2 = 1 by
      field_simp [hR_pos.ne']; linarith [hR_sq], Real.sqrt_one]
  set α : ℝ := Complex.arg z0
  have hz0_ne : z0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz0_norm; norm_num at hz0_norm
  have hRcos : R * Real.cos α = a p := by
    have h := Complex.cos_arg hz0_ne; simp only [z0, hz0_norm, div_one] at h
    rw [show Real.cos α = a p / R from h]; field_simp [hR_pos.ne']
  have hRsin : R * Real.sin α = -(a (p - 1)) := by
    have h := Complex.sin_arg z0; simp only [z0, hz0_norm, div_one] at h
    rw [show Real.sin α = -(a (p - 1)) / R from h]; field_simp [hR_pos.ne']
  have hg_eval : ∀ θ : ℝ, L (fun _ ↦ Real.cos θ • u + Real.sin θ • v) =
      ∑ k ∈ Finset.range (p + 1), (p.choose k : ℝ) * Real.cos θ ^ k * Real.sin θ ^ (p - k) * a k :=
    fun θ ↦ by
      rw [symmetric_multilinear_diag_add L hsym]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkp : k ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hc1 := card_fin_lt hkp
      have hc2 : (Finset.univ.filter (fun i : Fin p ↦ ¬ i.val < k)).card = p - k := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
          (p := fun i : Fin p ↦ i.val < k)
        rw [hc1, Finset.card_univ, Fintype.card_fin] at htot; omega
      rw [show (fun i : Fin p ↦ if i.val < k then Real.cos θ • u else Real.sin θ • v) =
          fun i : Fin p ↦ (if i.val < k then Real.cos θ else Real.sin θ) •
            (if i.val < k then u else v) from by ext i; split_ifs <;> rfl,
        L.map_smul_univ, smul_eq_mul, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
        hc1, hc2]; ring
  have hg_bound : ∀ θ : ℝ, |L (fun _ ↦ Real.cos θ • u + Real.sin θ • v)| ≤ M := fun θ ↦ by
    have hsq : ‖Real.cos θ • u + Real.sin θ • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one,
        inner_smul_left, inner_smul_right, huv, mul_zero, mul_zero, mul_zero, add_zero]
      simp only [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    simpa [show ‖Real.cos θ • u + Real.sin θ • v‖ = 1 by
      nlinarith [norm_nonneg (Real.cos θ • u + Real.sin θ • v)]] using
      hdiag (Real.cos θ • u + Real.sin θ • v)
  have hsin_α_ne : Real.sin α ≠ 0 := fun h0 ↦ by
    have ha0 : a (p - 1) = 0 := by rw [h0, mul_zero] at hRsin; linarith
    have hR_eq : R = |a p| := by simp [R, ha0, Real.sqrt_sq_eq_abs]
    linarith [show |a p| ≤ M by simpa [hap, hu] using hdiag u]
  let c : ℕ → ℝ := fun k ↦
    (p.choose k : ℝ) * (R * (Complex.exp (Complex.I * α) * Complex.I ^ (p - k)).re - a k)
  let Q : Polynomial ℝ := ∑ k ∈ Finset.range (p - 1), Polynomial.C (c k) * Polynomial.X ^ k
  have hc_p : c p = 0 := by
    simp only [c, Nat.sub_self, pow_zero, mul_one]
    rw [show (Complex.exp (Complex.I * α)).re = Real.cos α from by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re], hRcos, sub_self, mul_zero]
  have hc_p1 : c (p - 1) = 0 := by
    simp only [c, show p - (p - 1) = 1 by omega, pow_one]
    rw [show (Complex.exp (Complex.I * α) * Complex.I).re = -Real.sin α from by
      rw [Complex.mul_I_re, mul_comm, Complex.exp_ofReal_mul_I_im],
      mul_neg, hRsin, neg_neg, sub_self, mul_zero]
  have hQ_eval : ∀ θ : ℝ, 0 < θ → θ < Real.pi → Q.eval (Real.cos θ / Real.sin θ) =
      (R * Real.cos ((p : ℝ) * θ + α) - L (fun _ ↦ Real.cos θ • u + Real.sin θ • v)) /
        Real.sin θ ^ p := fun θ hθ0 hθπ ↦ by
    have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
    rw [cos_mul_add_eq_sum, hg_eval, Finset.mul_sum, ← Finset.sum_sub_distrib,
      show Q.eval (Real.cos θ / Real.sin θ) =
          ∑ k ∈ Finset.range (p + 1), c k * (Real.cos θ / Real.sin θ) ^ k from by
        rw [← Polynomial.coe_evalRingHom, map_sum, show p + 1 = (p - 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, show p - 1 + 1 = p by omega, hc_p, hc_p1]
        simp [Polynomial.coe_evalRingHom],
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkp : k ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    simp only [c, div_pow, show Real.sin θ ^ p = Real.sin θ ^ (p - k) * Real.sin θ ^ k from by
      rw [← pow_add, Nat.sub_add_cancel hkp]]; field_simp [hsin_ne]
  have hQ_deg : Q.natDegree ≤ p - 2 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hk; omega)
  let m : ℤ := ⌊α / Real.pi⌋ + 1
  have hm_gt : α < (m : ℝ) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp (by exact_mod_cast Int.lt_floor_add_one (α / Real.pi))
  have hm_le : (m : ℝ) * Real.pi - α < Real.pi := by
    have hne : (⌊α / Real.pi⌋ : ℝ) ≠ α / Real.pi := fun heq ↦ hsin_α_ne <| by
      rw [show α = (⌊α / Real.pi⌋ : ℝ) * Real.pi by rw [heq, div_mul_cancel₀ _ Real.pi_ne_zero]]
      exact Real.sin_int_mul_pi _
    have hlt := (lt_div_iff₀ Real.pi_pos).mp (lt_of_le_of_ne (Int.floor_le (α / Real.pi)) hne)
    have h1 : (m : ℝ) = (⌊α / Real.pi⌋ : ℝ) + 1 := by simp [m]
    nlinarith [Real.pi_pos]
  let θ : ℕ → ℝ := fun j ↦ (((m + (j : ℤ)) : ℝ) * Real.pi - α) / (p : ℝ)
  have hθ_in : ∀ j : ℕ, j < p → 0 < θ j ∧ θ j < Real.pi := fun j hj ↦ by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hjle : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hj
    exact ⟨div_pos (by push_cast; nlinarith [hm_gt, Real.pi_pos, Nat.cast_nonneg (α := ℝ) j])
        hp_pos, (div_lt_iff₀ hp_pos).mpr (by push_cast; nlinarith [hm_le, Real.pi_pos])⟩
  let t : ℕ → ℝ := fun j ↦ Real.cos (θ j) / Real.sin (θ j)
  have ht_strict : ∀ j : ℕ, j + 1 < p → t (j + 1) < t j := fun j hj ↦ by
    obtain ⟨h0j, hπj⟩ := hθ_in j (Nat.lt_of_succ_lt hj); obtain ⟨h0s, hπs⟩ := hθ_in (j + 1) hj
    have hdiff : θ (j + 1) - θ j = Real.pi / (p : ℝ) := by simp only [θ]; push_cast; ring
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hsin_diff := Real.sin_pos_of_pos_of_lt_pi (hdiff ▸ div_pos Real.pi_pos hp_pos)
      (hdiff ▸ (div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos]))
    rw [Real.sin_sub] at hsin_diff; simp only [t]
    rw [div_lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi h0s hπs)
      (Real.sin_pos_of_pos_of_lt_pi h0j hπj)]; linarith
  have hQ_sign : ∀ j : ℕ, j < p → 0 < (-1 : ℝ) ^ (m + (j : ℤ)) * Q.eval (t j) := fun j hj ↦ by
    obtain ⟨h0, hπ⟩ := hθ_in j hj
    rw [show t j = Real.cos (θ j) / Real.sin (θ j) from rfl, hQ_eval (θ j) h0 hπ]
    have hp_ne : (p : ℝ) ≠ 0 := by positivity
    rw [show (p : ℝ) * θ j + α = ((m + (j : ℤ)) : ℝ) * Real.pi from by
        simp only [θ]; field_simp [hp_ne]; ring,
      show Real.cos (((m + (j : ℤ)) : ℝ) * Real.pi) = (-1 : ℝ) ^ (m + (j : ℤ)) from by
        exact_mod_cast Real.cos_int_mul_pi (m + (j : ℤ))]
    have hsq1 : ((-1 : ℝ) ^ (m + (j : ℤ))) ^ 2 = 1 := by
      rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
    have h2 : |(-1 : ℝ) ^ (m + (j : ℤ)) * L (fun _ ↦ Real.cos (θ j) • u + Real.sin (θ j) • v)| ≤
        M := by rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]; exact hg_bound (θ j)
    have hnum : 0 < (-1 : ℝ) ^ (m + (j : ℤ)) *
        (R * (-1 : ℝ) ^ (m + (j : ℤ)) - L (fun _ ↦ Real.cos (θ j) • u + Real.sin (θ j) • v)) := by
      nlinarith [hsq1, (abs_le.mp h2).2]
    rw [← mul_div_assoc]; exact div_pos hnum (pow_pos (Real.sin_pos_of_pos_of_lt_pi h0 hπ) p)
  obtain ⟨hQ_ne, hdeg_ge⟩ := natDegree_ge_of_alternating_sign hp Q m t ht_strict hQ_sign
  by_cases hp1 : p = 1
  · subst hp1; exact hQ_ne (by simp [Q])
  · omega

/-- **Banach's Theorem (1938) for symmetric continuous multilinear forms on real inner product
spaces**: if `L : E [×p]→L[ℝ] ℝ` is symmetric under all permutations of its `p` arguments and
satisfies `|L (h, …, h)| ≤ M * ‖h‖ ^ p` for all `h : E`, then `‖L‖ ≤ M`. -/
theorem norm_le_of_symmetric_diag_bound {p : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → E), L (v ∘ σ) = L v)
    {M : ℝ} (hM : 0 ≤ M) (hdiag : ∀ h : E, |L (fun _ ↦ h)| ≤ M * ‖h‖ ^ p) : ‖L‖ ≤ M := by
  induction p generalizing M with
  | zero =>
    refine ContinuousMultilinearMap.opNorm_le_bound hM fun m ↦ ?_
    rw [Subsingleton.elim m (fun _ : Fin 0 ↦ (0 : E)), Real.norm_eq_abs]; simpa using hdiag 0
  | succ q ih =>
    have hcons : ∀ x y : E, |L.curryLeft x (fun _ : Fin q ↦ y)| ≤ M * ‖x‖ * ‖y‖ ^ q := fun x y ↦ by
      by_cases hy : y = 0
      · subst hy
        cases q with
        | zero =>
          rw [show L.curryLeft x (fun _ : Fin 0 ↦ (0 : E)) = L (fun _ : Fin 1 ↦ x) from by
            rw [ContinuousMultilinearMap.curryLeft_apply]; congr 1; ext i; fin_cases i; rfl]
          simpa using hdiag x
        | succ r =>
          rw [(L.curryLeft x).map_coord_zero (0 : Fin (r + 1)) rfl, abs_zero]; positivity
      · let u : E := (‖y‖⁻¹) • y
        have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
        let c₁ : ℝ := ⟪x, u⟫; let w : E := x - c₁ • u
        have huw : ⟪u, w⟫ = 0 := by
          rw [real_inner_comm]; simp [w, c₁, inner_sub_left, inner_smul_left, hu]
        have hx_norm_sq : ‖x‖ ^ 2 = c₁ ^ 2 + ‖w‖ ^ 2 := by
          conv_lhs => rw [show x = c₁ • u + w from by simp [w]]
          rw [norm_add_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
            inner_smul_left, RCLike.conj_to_real, huw, mul_zero, mul_zero, add_zero]
        have hlin : L.curryLeft x (fun _ : Fin q ↦ y) =
            ‖y‖ ^ q * (c₁ * L (fun _ ↦ u) + L.curryLeft w (fun _ : Fin q ↦ u)) := by
          rw [show (fun _ : Fin q ↦ y) = fun _ : Fin q ↦ ‖y‖ • u from by
              ext _; simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy)],
            (L.curryLeft x).map_smul_univ, smul_eq_mul, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          congr 1
          rw [show x = c₁ • u + w from by simp [w], map_add, map_smul, add_apply, smul_apply,
            smul_eq_mul, ContinuousMultilinearMap.curryLeft_apply,
            show Fin.cons (α := fun _ : Fin (q + 1) ↦ E) u (fun _ : Fin q ↦ u) =
              fun _ : Fin (q + 1) ↦ u from by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i]
        rw [hlin, abs_mul, abs_pow, abs_norm]
        suffices hinner : |c₁ * L (fun _ ↦ u) + L.curryLeft w (fun _ : Fin q ↦ u)| ≤ M * ‖x‖ from
          (mul_le_mul_of_nonneg_left hinner (pow_nonneg (norm_nonneg y) q)).trans_eq (by ring)
        by_cases hw : w = 0
        · rw [hw, map_zero, zero_apply, add_zero, abs_mul]
          have hc1 : |c₁| = ‖x‖ := by
            rw [hw, norm_zero, zero_pow two_ne_zero, add_zero] at hx_norm_sq
            nlinarith [sq_abs c₁, abs_nonneg c₁, norm_nonneg x]
          rw [hc1, mul_comm]
          exact mul_le_mul_of_nonneg_right (by simpa [hu] using hdiag u) (norm_nonneg x)
        · let v : E := (‖w‖⁻¹) • w
          have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
          have huv : ⟪u, v⟫ = 0 := by simp [v, inner_smul_right, huw]
          have hLw : L.curryLeft w (fun _ : Fin q ↦ u) =
              ‖w‖ * L (fun i : Fin (q + 1) ↦ if i.val < q then u else v) := by
            conv_lhs => rw [show w = ‖w‖ • v from by
              simp [v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]]
            rw [map_smul, smul_apply, smul_eq_mul, ContinuousMultilinearMap.curryLeft_apply]
            congr 1; let σ := Equiv.swap (0 : Fin (q + 1)) (Fin.last q)
            rw [show Fin.cons (α := fun _ : Fin (q + 1) ↦ E) v (fun _ : Fin q ↦ u) =
                (fun i : Fin (q + 1) ↦ if i.val < q then u else v) ∘ σ from by
              ext i; simp only [Function.comp_apply, σ]
              refine Fin.cases (by simp [Fin.last]) (fun r ↦ ?_) i; simp only [Fin.cons_succ]
              by_cases hr : r.succ = Fin.last q
              · rw [hr, Equiv.swap_apply_right, Fin.val_zero]
                have hq0 : 0 < q := by
                  have hne := Fin.val_ne_of_ne (hr ▸ Fin.succ_ne_zero r)
                  simp only [Fin.val_zero, Fin.val_last] at hne; omega
                exact (ite_eq_left_iff.mpr fun h ↦ absurd hq0 h).symm
              · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero r) hr]
                have hlt : r.succ.val < q := by
                  have hne := Fin.val_ne_of_ne hr; have h2 := r.succ.isLt
                  simp only [Fin.val_last] at hne; omega
                exact (ite_eq_left_iff.mpr fun h ↦ absurd hlt h).symm]
            exact hsym σ _
          rw [hLw]
          have hbanach := banach_two_dim_sq_add_sq_le (Nat.succ_pos q) L hsym hM hdiag hu hv huv
          rw [show q + 1 - 1 = q from Nat.add_sub_cancel q 1] at hbanach
          set b₀ := L (fun _ ↦ u); set b₁ := L (fun i : Fin (q + 1) ↦ if i.val < q then u else v)
          have hcs : (c₁ * b₀ + ‖w‖ * b₁) ^ 2 ≤ (c₁ ^ 2 + ‖w‖ ^ 2) * (b₀ ^ 2 + b₁ ^ 2) := by
            nlinarith [sq_nonneg (c₁ * b₁ - ‖w‖ * b₀)]
          have hsq_le : (c₁ * b₀ + ‖w‖ * b₁) ^ 2 ≤ (M * ‖x‖) ^ 2 :=
            (hcs.trans (mul_le_mul_of_nonneg_left hbanach (by positivity))).trans_eq
              (by rw [← hx_norm_sq]; ring)
          nlinarith [sq_abs (c₁ * b₀ + ‖w‖ * b₁), abs_nonneg (c₁ * b₀ + ‖w‖ * b₁),
            mul_nonneg hM (norm_nonneg x)]
    refine ContinuousMultilinearMap.opNorm_le_bound hM fun m ↦ ?_
    let L₀ := L.curryLeft (m 0)
    have hL₀_sym : ∀ (σ : Equiv.Perm (Fin q)) (v : Fin q → E), L₀ (v ∘ σ) = L₀ v := fun σ v ↦ by
      simp only [L₀, ContinuousMultilinearMap.curryLeft_apply]
      let τ : Equiv.Perm (Fin (q + 1)) :=
        { toFun := Fin.cases 0 (fun r ↦ (σ r).succ), invFun := Fin.cases 0 (fun r ↦ (σ.symm r).succ)
          left_inv := fun i ↦ Fin.cases (by simp) (fun r ↦ by simp) i
          right_inv := fun i ↦ Fin.cases (by simp) (fun r ↦ by simp) i }
      rw [show Fin.cons (m 0) (v ∘ σ) = Fin.cons (m 0) v ∘ τ from by
        ext i; exact Fin.cases (by simp [τ]) (fun r ↦ by simp [τ]) i]
      exact hsym τ _
    have hL₀_norm := ih L₀ hL₀_sym (mul_nonneg hM (norm_nonneg _)) fun h ↦ hcons (m 0) h
    rw [show L m = L₀ (Fin.tail m) from by simp [L₀, ContinuousMultilinearMap.curryLeft_apply],
      Fin.prod_univ_succ]
    exact (L₀.le_opNorm (Fin.tail m)).trans <| (mul_le_mul_of_nonneg_right hL₀_norm
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by simp [Fin.tail]; ring)
end BanachPolarization

/-! ### Section 4: $L_p$-Lipschitz $p$-th Derivatives and Quadratic Perturbations -/

section LipschitzIteratedDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `g : E → ℝ` has an `L_p`-Lipschitz $p$-th directional derivative if `0 ≤ L_p` and
`|∇^p g(x)[h] - ∇^p g(y)[h]| ≤ L_p * ‖x - y‖` for all `x, y : E` and `‖h‖ ≤ 1`. -/
def HasLipschitzIteratedDeriv (g : E → ℝ) (p : ℕ) (L_p : ℝ) : Prop :=
  0 ≤ L_p ∧ ∀ x y h : E, ‖h‖ ≤ 1 →
    |iteratedDirectionalDeriv g p x h - iteratedDirectionalDeriv g p y h| ≤ L_p * ‖x - y‖
theorem hasLipschitzIteratedDeriv_def (g : E → ℝ) (p : ℕ) (L_p : ℝ) :
    HasLipschitzIteratedDeriv g p L_p = (0 ≤ L_p ∧ ∀ x y h : E, ‖h‖ ≤ 1 →
      |iteratedDirectionalDeriv g p x h - iteratedDirectionalDeriv g p y h| ≤ L_p * ‖x - y‖) := rfl
@[simp, grind =]
theorem hasLipschitzIteratedDeriv_iff (g : E → ℝ) (p : ℕ) (L_p : ℝ) :
    HasLipschitzIteratedDeriv g p L_p ↔ 0 ≤ L_p ∧ ∀ x y h : E, ‖h‖ ≤ 1 →
      |iteratedDirectionalDeriv g p x h - iteratedDirectionalDeriv g p y h| ≤ L_p * ‖x - y‖ :=
  Iff.rfl
theorem HasLipschitzIteratedDeriv.nonneg {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedDeriv g p L_p) : 0 ≤ L_p := hg.1
theorem HasLipschitzIteratedDeriv.abs_sub_le {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedDeriv g p L_p) (x y : E) {h : E} (hh : ‖h‖ ≤ 1) :
    |iteratedDirectionalDeriv g p x h - iteratedDirectionalDeriv g p y h| ≤ L_p * ‖x - y‖ :=
  hg.2 x y h hh
theorem HasLipschitzIteratedDeriv.mono {g : E → ℝ} {p : ℕ} {L₁ L₂ : ℝ}
    (hg : HasLipschitzIteratedDeriv g p L₁) (hL : L₁ ≤ L₂) : HasLipschitzIteratedDeriv g p L₂ :=
  ⟨hg.1.trans hL, fun x y h hh ↦
    (hg.2 x y h hh).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩

/-- Homogeneous rescaling characterization of `HasLipschitzIteratedDeriv` for `p ≥ 1`. -/
theorem hasLipschitzIteratedDeriv_iff_forall_norm_pow (g : E → ℝ) {p : ℕ} (hp : 1 ≤ p) (L_p : ℝ) :
    HasLipschitzIteratedDeriv g p L_p ↔
      0 ≤ L_p ∧ ∀ x y h : E,
        |iteratedDirectionalDeriv g p x h - iteratedDirectionalDeriv g p y h| ≤
          L_p * ‖x - y‖ * ‖h‖ ^ p := by
  refine ⟨fun ⟨hL, hbound⟩ ↦ ⟨hL, fun x y h ↦ ?_⟩, fun ⟨hL, hbound⟩ ↦ ⟨hL, fun x y h hh ↦ ?_⟩⟩
  · by_cases hh : h = 0
    · subst hh
      simp [iteratedDirectionalDeriv_zero_right g (Nat.ne_of_gt hp), zero_pow (Nat.ne_of_gt hp)]
    · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      let u : E := (‖h‖⁻¹) • h
      have hu : ‖u‖ ≤ 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
      have hscale : iteratedDirectionalDeriv g p x h - iteratedDirectionalDeriv g p y h =
          ‖h‖ ^ p * (iteratedDirectionalDeriv g p x u - iteratedDirectionalDeriv g p y u) := by
        rw [mul_sub, ← iteratedDirectionalDeriv_smul, ← iteratedDirectionalDeriv_smul,
          show ‖h‖ • u = h from by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']]
      rw [hscale, abs_mul, abs_pow, abs_norm]
      exact (mul_le_mul_of_nonneg_left (hbound x y u hu) (pow_nonneg hpos.le p)).trans_eq (by ring)
  · exact (hbound x y h).trans <| (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg h) hh)
      (mul_nonneg hL (norm_nonneg _))).trans_eq (mul_one _)

/-- The set of absolute differences `|∇^p g(x)[h] - ∇^p g(y)[h]|` over `‖h‖ ≤ 1`. -/
def unitBallDirectionalDiffSet (g : E → ℝ) (p : ℕ) (x y : E) : Set ℝ :=
  {r : ℝ | ∃ h : E, ‖h‖ ≤ 1 ∧
    r = |iteratedDirectionalDeriv g p x h - iteratedDirectionalDeriv g p y h|}
theorem unitBallDirectionalDiffSet_def (g : E → ℝ) (p : ℕ) (x y : E) :
    unitBallDirectionalDiffSet g p x y = {r : ℝ | ∃ h : E, ‖h‖ ≤ 1 ∧
      r = |iteratedDirectionalDeriv g p x h - iteratedDirectionalDeriv g p y h|} := rfl
theorem unitBallDirectionalDiffSet_nonempty (g : E → ℝ) (p : ℕ) (x y : E) :
    (unitBallDirectionalDiffSet g p x y).Nonempty :=
  ⟨|iteratedDirectionalDeriv g p x 0 - iteratedDirectionalDeriv g p y 0|, 0, by simp, rfl⟩
theorem unitBallDirectionalDiffSet_bddAbove (g : E → ℝ) (p : ℕ) (x y : E) :
    BddAbove (unitBallDirectionalDiffSet g p x y) := by
  refine ⟨‖iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y‖, ?_⟩
  rintro r ⟨h, hh, rfl⟩
  change |(iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y) (fun _ ↦ h)| ≤ _
  rw [← Real.norm_eq_abs]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans <| (mul_le_mul_of_nonneg_left (by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg h) hh) (norm_nonneg _)).trans_eq (mul_one _)

/-- Supremum characterization of `HasLipschitzIteratedDeriv` over the closed unit ball. -/
theorem hasLipschitzIteratedDeriv_iff_sSup_le (g : E → ℝ) (p : ℕ) (L_p : ℝ) :
    HasLipschitzIteratedDeriv g p L_p ↔
      0 ≤ L_p ∧ ∀ x y : E, sSup (unitBallDirectionalDiffSet g p x y) ≤ L_p * ‖x - y‖ :=
  ⟨fun ⟨hL, hbound⟩ ↦ ⟨hL, fun x y ↦ csSup_le (unitBallDirectionalDiffSet_nonempty g p x y)
      fun _ ⟨h, hh, hr⟩ ↦ hr ▸ hbound x y h hh⟩,
   fun ⟨hL, hsup⟩ ↦ ⟨hL, fun x y h hh ↦
      (le_csSup (unitBallDirectionalDiffSet_bddAbove g p x y) ⟨h, hh, rfl⟩).trans (hsup x y)⟩⟩

/-- `g : E → ℝ` has an `L_p`-Lipschitz $p$-th iterated Fréchet derivative in operator norm if
`0 ≤ L_p` and `‖D^p g(x) - D^p g(y)‖ ≤ L_p * ‖x - y‖` for all `x, y : E`. -/
def HasLipschitzIteratedFDeriv (g : E → ℝ) (p : ℕ) (L_p : ℝ) : Prop :=
  0 ≤ L_p ∧ ∀ x y : E, ‖iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y‖ ≤ L_p * ‖x - y‖
theorem hasLipschitzIteratedFDeriv_def (g : E → ℝ) (p : ℕ) (L_p : ℝ) :
    HasLipschitzIteratedFDeriv g p L_p =
      (0 ≤ L_p ∧ ∀ x y : E, ‖iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y‖ ≤ L_p * ‖x - y‖) :=
  rfl
@[simp, grind =]
theorem hasLipschitzIteratedFDeriv_iff (g : E → ℝ) (p : ℕ) (L_p : ℝ) :
    HasLipschitzIteratedFDeriv g p L_p ↔
      0 ≤ L_p ∧ ∀ x y : E, ‖iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y‖ ≤ L_p * ‖x - y‖ :=
  Iff.rfl
theorem HasLipschitzIteratedFDeriv.nonneg {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedFDeriv g p L_p) : 0 ≤ L_p := hg.1
theorem HasLipschitzIteratedFDeriv.norm_sub_le {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedFDeriv g p L_p) (x y : E) :
    ‖iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y‖ ≤ L_p * ‖x - y‖ := hg.2 x y
theorem HasLipschitzIteratedFDeriv.hasLipschitzIteratedDeriv {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedFDeriv g p L_p) : HasLipschitzIteratedDeriv g p L_p :=
  ⟨hg.1, fun x y h hh ↦ by
    change |(iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y) (fun _ ↦ h)| ≤ _
    rw [← Real.norm_eq_abs]
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans <| (mul_le_mul (hg.2 x y) (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg h) hh) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg hg.1 (norm_nonneg _))).trans_eq (mul_one _)⟩

/-- If `g` is `C^p` (`p ≥ 1`) with `L_p`-Lipschitz `p`-th iterated Fréchet derivative, then for
every `u : E`, `y ↦ Dg(y) u` has `(L_p * ‖u‖)`-Lipschitz `(p - 1)`-th directional derivative. -/
theorem HasLipschitzIteratedFDeriv.hasLipschitzIteratedDeriv_fderiv {g : E → ℝ} {p : ℕ}
    (hp : 1 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p g) (hg : HasLipschitzIteratedFDeriv g p L_p)
    (u : E) : HasLipschitzIteratedDeriv (fun y ↦ fderiv ℝ g y u) (p - 1) (L_p * ‖u‖) := by
  refine ⟨mul_nonneg hg.1 (norm_nonneg u), fun x y h hh ↦ ?_⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [show q + 1 - 1 = q from Nat.add_sub_cancel q 1, iteratedDirectionalDeriv_def,
    iteratedDirectionalDeriv_def, hcd.iteratedFDeriv_fderiv_apply (by simp) u x,
    hcd.iteratedFDeriv_fderiv_apply (by simp) u y]
  let m : Fin (q + 1) → E := Fin.cons u (fun _ : Fin q ↦ h)
  rw [show fderiv ℝ (iteratedFDeriv ℝ q g) x u (fun _ ↦ h) = iteratedFDeriv ℝ (q + 1) g x m from by
        rw [iteratedFDeriv_succ_apply_left]; rfl,
    show fderiv ℝ (iteratedFDeriv ℝ q g) y u (fun _ ↦ h) = iteratedFDeriv ℝ (q + 1) g y m from by
        rw [iteratedFDeriv_succ_apply_left]; rfl]
  change |(iteratedFDeriv ℝ (q + 1) g x - iteratedFDeriv ℝ (q + 1) g y) m| ≤ _
  rw [← Real.norm_eq_abs]
  calc ‖(iteratedFDeriv ℝ (q + 1) g x - iteratedFDeriv ℝ (q + 1) g y) m‖
      ≤ ‖iteratedFDeriv ℝ (q + 1) g x - iteratedFDeriv ℝ (q + 1) g y‖ * ∏ i : Fin (q + 1), ‖m i‖ :=
        (iteratedFDeriv ℝ (q + 1) g x - iteratedFDeriv ℝ (q + 1) g y).le_opNorm m
    _ ≤ (L_p * ‖x - y‖) * ‖u‖ := mul_le_mul (hg.2 x y) (by
        rw [Fin.prod_univ_succ]
        simp only [m, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg h) hh) (norm_nonneg u)).trans_eq
          (mul_one _)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (mul_nonneg hg.1 (norm_nonneg _))
    _ = L_p * ‖u‖ * ‖x - y‖ := by ring

/-- `g : E → ℝ` is `(p, L_p)`-high-order smooth convex if it is `C^p`, convex on `Set.univ`, and
has `L_p`-Lipschitz $p$-th directional derivative. -/
def IsHighOrderSmoothConvex (g : E → ℝ) (p : ℕ) (L_p : ℝ) : Prop :=
  ContDiff ℝ p g ∧ ConvexOn ℝ Set.univ g ∧ HasLipschitzIteratedDeriv g p L_p
theorem isHighOrderSmoothConvex_def (g : E → ℝ) (p : ℕ) (L_p : ℝ) :
    IsHighOrderSmoothConvex g p L_p =
      (ContDiff ℝ p g ∧ ConvexOn ℝ Set.univ g ∧ HasLipschitzIteratedDeriv g p L_p) := rfl
@[simp, grind =]
theorem isHighOrderSmoothConvex_iff (g : E → ℝ) (p : ℕ) (L_p : ℝ) :
    IsHighOrderSmoothConvex g p L_p ↔
      ContDiff ℝ p g ∧ ConvexOn ℝ Set.univ g ∧ HasLipschitzIteratedDeriv g p L_p := Iff.rfl
theorem IsHighOrderSmoothConvex.contDiff {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : IsHighOrderSmoothConvex g p L_p) : ContDiff ℝ p g := hg.1
theorem IsHighOrderSmoothConvex.convexOn {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : IsHighOrderSmoothConvex g p L_p) : ConvexOn ℝ Set.univ g := hg.2.1
theorem IsHighOrderSmoothConvex.hasLipschitzIteratedDeriv {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : IsHighOrderSmoothConvex g p L_p) : HasLipschitzIteratedDeriv g p L_p := hg.2.2
end LipschitzIteratedDeriv

section LipschitzIteratedDerivInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any real inner product space, for every `p : ℕ` and every `C^p` function `g : E → ℝ`,
directional `L_p`-Lipschitzness of the `p`-th derivative is unconditionally equivalent to
operator-norm `L_p`-Lipschitzness of `iteratedFDeriv ℝ p g` (by Banach's 1938 theorem). -/
theorem hasLipschitzIteratedFDeriv_iff_of_contDiff {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hcd : ContDiff ℝ p g) :
    HasLipschitzIteratedFDeriv g p L_p ↔ HasLipschitzIteratedDeriv g p L_p := by
  refine ⟨HasLipschitzIteratedFDeriv.hasLipschitzIteratedDeriv, fun hg ↦ ⟨hg.1, fun x y ↦ ?_⟩⟩
  let L := iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y
  have hsym : ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → E), L (v ∘ σ) = L v := fun σ v ↦ by
    change iteratedFDeriv ℝ p g x (v ∘ σ) - iteratedFDeriv ℝ p g y (v ∘ σ) =
      iteratedFDeriv ℝ p g x v - iteratedFDeriv ℝ p g y v
    rw [iteratedFDeriv_perm_eq hcd.contDiffAt σ v, iteratedFDeriv_perm_eq hcd.contDiffAt σ v]
  have hdiag : ∀ h : E, |L (fun _ ↦ h)| ≤ (L_p * ‖x - y‖) * ‖h‖ ^ p := fun h ↦ by
    cases p with
    | zero => simpa [L, iteratedDirectionalDeriv_def] using hg.2 x y 0 (by simp)
    | succ q =>
      exact ((hasLipschitzIteratedDeriv_iff_forall_norm_pow g (Nat.succ_pos q) L_p).mp hg).2 x y h
  exact norm_le_of_symmetric_diag_bound L hsym (mul_nonneg hg.1 (norm_nonneg _)) hdiag
theorem HasLipschitzIteratedDeriv.hasLipschitzIteratedFDeriv {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedDeriv g p L_p) (hcd : ContDiff ℝ p g) :
    HasLipschitzIteratedFDeriv g p L_p := (hasLipschitzIteratedFDeriv_iff_of_contDiff hcd).mpr hg
theorem IsHighOrderSmoothConvex.hasLipschitzIteratedFDeriv {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : IsHighOrderSmoothConvex g p L_p) : HasLipschitzIteratedFDeriv g p L_p :=
  hg.hasLipschitzIteratedDeriv.hasLipschitzIteratedFDeriv hg.contDiff

private lemma fderiv_norm_sub_sq (z : E) :
    fderiv ℝ (fun y : E ↦ ‖y - z‖ ^ 2) = fun y : E ↦ (2 : ℝ) • innerSL ℝ (y - z) := by
  ext y u
  have hd : HasFDerivAt (fun w : E ↦ ‖w - z‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (id y - z)).comp (ContinuousLinearMap.id ℝ E)) y :=
    ((hasFDerivAt_id y).sub_const z).norm_sq
  rw [hd.fderiv]; simp [two_smul]

private lemma fderiv_fderiv_norm_sub_sq (z : E) :
    fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y - z‖ ^ 2)) = fun _ : E ↦ (2 : ℝ) • (innerSL ℝ (E := E)) := by
  rw [fderiv_norm_sub_sq]; ext y u v
  have h1 : HasFDerivAt (fun w : E ↦ innerSL ℝ (w - z)) (innerSL ℝ (E := E)) y := by
    simpa [Function.comp_def] using
      (innerSL ℝ (E := E)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)
  have h2 : HasFDerivAt (fun w : E ↦ (2 : ℝ) • innerSL ℝ (w - z))
      ((2 : ℝ) • (innerSL ℝ (E := E))) y := h1.const_smul (2 : ℝ)
  rw [h2.fderiv]

private lemma iteratedFDeriv_quad_eq_zero {p : ℕ} (hp : 2 < p) (z x : E) :
    iteratedFDeriv ℝ p (fun y : E ↦ ‖y - z‖ ^ 2) x = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
  refine norm_eq_zero.mp ?_
  have h3 : ‖iteratedFDeriv ℝ (r + 3) (fun y : E ↦ ‖y - z‖ ^ 2) x‖ =
      ‖iteratedFDeriv ℝ (r + 1) (fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y - z‖ ^ 2))) x‖ := by
    rw [show r + 3 = (r + 2) + 1 by omega, norm_iteratedFDeriv_fderiv,
      show r + 2 = (r + 1) + 1 by omega, norm_iteratedFDeriv_fderiv]
  rw [h3, fderiv_fderiv_norm_sub_sq, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]; simp

/-- Second directional derivative of `x ↦ f x + c * ‖x - z‖ ^ 2`. -/
theorem iteratedDirectionalDeriv_two_add_quad {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (c : ℝ) (z h : E) :
    iteratedDirectionalDeriv (fun y ↦ f y + c * ‖y - z‖ ^ 2) 2 x h =
      iteratedDirectionalDeriv f 2 x h + 2 * c * ‖h‖ ^ 2 := by
  have hq0 : ContDiffAt ℝ 2 (fun y : E ↦ ‖y - z‖ ^ 2) x :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have hq2 : iteratedDirectionalDeriv (fun y : E ↦ ‖y - z‖ ^ 2) 2 x h = 2 * ‖h‖ ^ 2 := by
    rw [iteratedDirectionalDeriv_two, fderiv_fderiv_norm_sub_sq]
    change (2 : ℝ) * ⟪h, h⟫ = 2 * ‖h‖ ^ 2; rw [real_inner_self_eq_norm_sq]
  rw [iteratedDirectionalDeriv_add hf (contDiffAt_const.mul hq0),
    iteratedDirectionalDeriv_const_mul hq0, hq2]; ring

/-- Higher directional derivatives (`p > 2`) are invariant under adding `c * ‖x - z‖ ^ 2`. -/
theorem iteratedDirectionalDeriv_of_gt_two_add_quad {f : E → ℝ} {p : ℕ} (hp : 2 < p) {x : E}
    (hf : ContDiffAt ℝ p f x) (c : ℝ) (z h : E) :
    iteratedDirectionalDeriv (fun y ↦ f y + c * ‖y - z‖ ^ 2) p x h =
      iteratedDirectionalDeriv f p x h := by
  have hq0 : ContDiffAt ℝ p (fun y : E ↦ ‖y - z‖ ^ 2) x :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have hqp : iteratedDirectionalDeriv (fun y : E ↦ ‖y - z‖ ^ 2) p x h = 0 := by
    rw [iteratedDirectionalDeriv_def, iteratedFDeriv_quad_eq_zero hp]; simp
  rw [iteratedDirectionalDeriv_add hf (contDiffAt_const.mul hq0),
    iteratedDirectionalDeriv_const_mul hq0, hqp]; ring

/-- Differences of `p`-th directional derivatives (`p ≥ 2`) are invariant under adding
`c * ‖x - z‖ ^ 2`. -/
theorem iteratedDirectionalDeriv_add_quad_sub_eq {f : E → ℝ} {p : ℕ} (hp : 2 ≤ p) {x y : E}
    (hfx : ContDiffAt ℝ p f x) (hfy : ContDiffAt ℝ p f y) (c : ℝ) (z h : E) :
    iteratedDirectionalDeriv (fun w ↦ f w + c * ‖w - z‖ ^ 2) p x h -
      iteratedDirectionalDeriv (fun w ↦ f w + c * ‖w - z‖ ^ 2) p y h =
      iteratedDirectionalDeriv f p x h - iteratedDirectionalDeriv f p y h := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · rw [iteratedDirectionalDeriv_two_add_quad hfx, iteratedDirectionalDeriv_two_add_quad hfy]; ring
  · rw [iteratedDirectionalDeriv_of_gt_two_add_quad hgt hfx,
      iteratedDirectionalDeriv_of_gt_two_add_quad hgt hfy]

/-- Quadratic perturbation stability of `HasLipschitzIteratedDeriv` for `p ≥ 2`. -/
theorem HasLipschitzIteratedDeriv.add_quad {f : E → ℝ} {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedDeriv f p L_p) (c : ℝ) (z : E) :
    HasLipschitzIteratedDeriv (fun y ↦ f y + c * ‖y - z‖ ^ 2) p L_p :=
  ⟨hlip.1, fun x y h hh ↦ by
    rw [iteratedDirectionalDeriv_add_quad_sub_eq hp hf.contDiffAt hf.contDiffAt c z h]
    exact hlip.2 x y h hh⟩

/-- Quadratic perturbation stability of `HasLipschitzIteratedFDeriv` for `p ≥ 2`. -/
theorem HasLipschitzIteratedFDeriv.add_quad {f : E → ℝ} {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p) (c : ℝ) (z : E) :
    HasLipschitzIteratedFDeriv (fun y ↦ f y + c * ‖y - z‖ ^ 2) p L_p :=
  (hlip.hasLipschitzIteratedDeriv.add_quad hp hf c z).hasLipschitzIteratedFDeriv
    (hf.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)))

/-- Quadratic perturbation stability of `IsHighOrderSmoothConvex` for `p ≥ 2` and `c ≥ 0`. -/
theorem IsHighOrderSmoothConvex.add_quad {f : E → ℝ} {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ}
    (hf : IsHighOrderSmoothConvex f p L_p) {c : ℝ} (hc : 0 ≤ c) (z : E) :
    IsHighOrderSmoothConvex (fun y ↦ f y + c * ‖y - z‖ ^ 2) p L_p := by
  have hnorm : ConvexOn ℝ Set.univ (fun y : E ↦ ‖y - z‖ ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      change ‖a • x + b • y - z‖ ^ 2 ≤ a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2
      rw [show a • x + b • y - z = a • (x - z) + b • (y - z) from by
        conv_lhs => rw [show z = a • z + b • z from by rw [← add_smul, hab, one_smul]]
        rw [smul_sub, smul_sub]; abel]
      have htri : ‖a • (x - z) + b • (y - z)‖ ≤ a * ‖x - z‖ + b * ‖y - z‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have : a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 =
          (a + b) * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2) := by rw [hab, one_mul]
      nlinarith [norm_nonneg (a • (x - z) + b • (y - z)),
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x - z‖ - ‖y - z‖))]⟩
  exact ⟨hf.contDiff.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)),
    hf.convexOn.add (by simpa [smul_eq_mul] using hnorm.smul hc),
    hf.hasLipschitzIteratedDeriv.add_quad hp hf.contDiff c z⟩
end LipschitzIteratedDerivInner

/-! ### Section 5: Nesterov High-Order Taylor Remainder Bounds & Regularized Tensor Steps -/

section NesterovBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The regularized $p$-th order Taylor model of `g` at `z` with regularization constant `M`:
`Φ_g^p(x; z) + (p * M / (p + 1)!) * ‖x - z‖ ^ (p + 1)`. -/
noncomputable def regularizedTaylorModel (g : E → ℝ) (p : ℕ) (M : ℝ) (z x : E) : ℝ :=
  highOrderTaylorPoly g p z x + ((p : ℝ) * M / ((p + 1).factorial : ℝ)) * ‖x - z‖ ^ (p + 1)
theorem regularizedTaylorModel_def (g : E → ℝ) (p : ℕ) (M : ℝ) (z x : E) :
    regularizedTaylorModel g p M z x =
      highOrderTaylorPoly g p z x + ((p : ℝ) * M / ((p + 1).factorial : ℝ)) * ‖x - z‖ ^ (p + 1) :=
  rfl
@[simp, grind =]
theorem regularizedTaylorModel_self (g : E → ℝ) (p : ℕ) (M : ℝ) (z : E) :
    regularizedTaylorModel g p M z z = g z := by simp [regularizedTaylorModel_def]

/-- First-order optimality condition for a regularized $p$-th order tensor step:
`gradPhi + (M / (p - 1)! * ‖x_plus - z‖ ^ (p - 1)) • (x_plus - z) = 0`. -/
def IsRegularizedTensorStep (gradPhi : E) (p : ℕ) (M : ℝ) (z x_plus : E) : Prop :=
  gradPhi + (M / ((p - 1).factorial : ℝ) * ‖x_plus - z‖ ^ (p - 1)) • (x_plus - z) = 0
theorem isRegularizedTensorStep_def (gradPhi : E) (p : ℕ) (M : ℝ) (z x_plus : E) :
    IsRegularizedTensorStep gradPhi p M z x_plus =
      (gradPhi + (M / ((p - 1).factorial : ℝ) * ‖x_plus - z‖ ^ (p - 1)) • (x_plus - z) = 0) := rfl
@[simp, grind =]
theorem isRegularizedTensorStep_iff (gradPhi : E) (p : ℕ) (M : ℝ) (z x_plus : E) :
    IsRegularizedTensorStep gradPhi p M z x_plus ↔
      gradPhi + (M / ((p - 1).factorial : ℝ) * ‖x_plus - z‖ ^ (p - 1)) • (x_plus - z) = 0 := Iff.rfl

private lemma integral_one_sub_pow (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ k = 1 / ((k : ℝ) + 1) := by
  have hcomp :=
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hcomp; rw [hcomp, integral_pow]; simp

private lemma integral_one_sub_pow_mul_self (p : ℕ) (hp : 1 ≤ p) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ (p - 1) * t = 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [show q + 1 - 1 = q from Nat.add_sub_cancel q 1]
  simp_rw [show ∀ t : ℝ, (1 - t) ^ q * t = (1 - t) ^ q - (1 - t) ^ (q + 1) from fun t ↦ by ring]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_one_sub_pow q, integral_one_sub_pow (q + 1)]
  push_cast
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  have hq2 : (q : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp [hq1, hq2]; ring

/-- **Nesterov high-order Taylor function value remainder bound**: for `p ≥ 1` and `g : E → ℝ`
that is `C^p` with `L_p`-Lipschitz $p$-th directional derivative,
`|g x - Φ_g^p(x; z)| ≤ (L_p / (p + 1)!) * ‖x - z‖ ^ (p + 1)`. -/
theorem HasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le {g : E → ℝ} {p : ℕ}
    (hp : 1 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p g) (hg : HasLipschitzIteratedDeriv g p L_p)
    (z x : E) :
    |g x - highOrderTaylorPoly g p z x| ≤ (L_p / ((p + 1).factorial : ℝ)) * ‖x - z‖ ^ (p + 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := g) (n := q) (x := z) (y := x - z)
    (fun _ _ ↦ hcd.contDiffAt)
  rw [add_sub_cancel] at htay
  have hpoly : highOrderTaylorPoly g (q + 1) z x =
      (∑ k ∈ Finset.range (q + 1),
          ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g z (fun _ ↦ x - z))) +
        ((q + 1).factorial : ℝ)⁻¹ * iteratedDirectionalDeriv g (q + 1) z (x - z) := by
    rw [highOrderTaylorPoly_succ, highOrderTaylorPoly_eq_sum_range]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by
      simp [iteratedDirectionalDeriv_def, one_div]) (by simp [one_div])
  have hint_const : ((q.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) g z (fun _ ↦ x - z)) =
      ((q + 1).factorial : ℝ)⁻¹ * iteratedDirectionalDeriv g (q + 1) z (x - z) := by
    rw [intervalIntegral.integral_smul_const, smul_eq_mul, smul_eq_mul, integral_one_sub_pow,
      iteratedDirectionalDeriv_def, Nat.factorial_succ]; push_cast; field_simp
  have hdiff : g x - highOrderTaylorPoly g (q + 1) z x =
      (q.factorial : ℝ)⁻¹ *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ q *
          (iteratedDirectionalDeriv g (q + 1) (z + t • (x - z)) (x - z) -
            iteratedDirectionalDeriv g (q + 1) z (x - z)) := by
    rw [htay, hpoly, ← hint_const]
    have hc1 : Continuous (fun t : ℝ ↦
        (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) g (z + t • (x - z)) (fun _ ↦ x - z)) :=
      ((continuous_const.sub continuous_id).pow q).smul
        (((hcd.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).eval_const _)
    rw [add_sub_add_left_eq_sub, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    exact congrArg _ (intervalIntegral.integral_congr fun t _ ↦ by
      simp [iteratedDirectionalDeriv_def, smul_eq_mul, mul_sub])
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hbound :
      |∫ t in (0 : ℝ)..1, (1 - t) ^ q *
          (iteratedDirectionalDeriv g (q + 1) (z + t • (x - z)) (x - z) -
            iteratedDirectionalDeriv g (q + 1) z (x - z))| ≤
        ∫ t in (0 : ℝ)..1, (1 - t) ^ q * (L_p * (t * ‖x - z‖) * ‖x - z‖ ^ (q + 1)) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) q)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr ht.2) q)
    simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] using
      ((hasLipschitzIteratedDeriv_iff_forall_norm_pow g (Nat.succ_pos q) L_p).mp hg).2
        (z + t • (x - z)) z (x - z)
  have hRHS :
      ∫ t in (0 : ℝ)..1, (1 - t) ^ q * (L_p * (t * ‖x - z‖) * ‖x - z‖ ^ (q + 1)) =
        (L_p * ‖x - z‖ ^ (q + 2)) * (1 / (((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) + 1))) := by
    rw [show (fun t : ℝ ↦ (1 - t) ^ q * (L_p * (t * ‖x - z‖) * ‖x - z‖ ^ (q + 1))) =
        fun t : ℝ ↦ (L_p * ‖x - z‖ ^ (q + 2)) * ((1 - t) ^ q * t) from by
      ext t; rw [pow_succ]; ring, intervalIntegral.integral_const_mul]
    exact congrArg _ (by simpa [Nat.add_sub_cancel] using
      integral_one_sub_pow_mul_self (q + 1) (Nat.succ_pos q))
  refine (mul_le_mul_of_nonneg_left (hbound.trans_eq hRHS)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [Nat.factorial_succ (q + 1), Nat.factorial_succ q]; push_cast
  have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  have hq2 : ((q : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp [hq0, hq1, hq2]
theorem HasLipschitzIteratedDeriv.le_highOrderTaylorPoly_add {g : E → ℝ} {p : ℕ}
    (hp : 1 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p g) (hg : HasLipschitzIteratedDeriv g p L_p)
    (z x : E) :
    g x ≤ highOrderTaylorPoly g p z x + (L_p / ((p + 1).factorial : ℝ)) * ‖x - z‖ ^ (p + 1) := by
  linarith [(abs_le.mp (hg.abs_sub_highOrderTaylorPoly_le hp hcd z x)).2]

/-- Majorant inequality `g x ≤ regularizedTaylorModel g p M z x` whenever `p ≥ 1`, `g` is `C^p`
with `L_p`-Lipschitz $p$-th directional derivative, and `L_p ≤ M`. -/
theorem HasLipschitzIteratedDeriv.le_regularizedTaylorModel {g : E → ℝ} {p : ℕ}
    (hp : 1 ≤ p) {L_p M : ℝ} (hcd : ContDiff ℝ p g) (hg : HasLipschitzIteratedDeriv g p L_p)
    (hLM : L_p ≤ M) (z x : E) : g x ≤ regularizedTaylorModel g p M z x := by
  have h1 := hg.le_highOrderTaylorPoly_add hp hcd z x; rw [regularizedTaylorModel_def]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hcoeff : L_p / ((p + 1).factorial : ℝ) ≤ (p : ℝ) * M / ((p + 1).factorial : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith [hg.1]) (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (norm_nonneg (x - z)) (p + 1))]

/-- **Nesterov gradient Taylor remainder bound (in operator norm)**: for `p ≥ 1` and `C^p` `g`
with `L_p`-Lipschitz `p`-th iterated Fréchet derivative,
`‖Dg(x) - D_x(Φ_g^p(·; z))(x)‖ ≤ (L_p / p!) * ‖x - z‖ ^ p`. -/
theorem HasLipschitzIteratedFDeriv.norm_fderiv_sub_fderiv_highOrderTaylorPoly_le {g : E → ℝ}
    {p : ℕ} (hp : 1 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p g)
    (hg : HasLipschitzIteratedFDeriv g p L_p) (z x : E) :
    ‖fderiv ℝ g x - fderiv ℝ (fun y ↦ highOrderTaylorPoly g p z y) x‖ ≤
      (L_p / (p.factorial : ℝ)) * ‖x - z‖ ^ p := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (div_nonneg hg.1 (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg _) _)) fun u ↦ ?_
  change ‖fderiv ℝ g x u - fderiv ℝ (fun y ↦ highOrderTaylorPoly g p z y) x u‖ ≤ _
  rw [fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv hp hcd x u, Real.norm_eq_abs]
  have hlip_u := hg.hasLipschitzIteratedDeriv_fderiv hp hcd u
  rcases eq_or_lt_of_le hp with rfl | hgt
  · simp only [Nat.sub_self, highOrderTaylorPoly_zero, Nat.factorial_one, Nat.cast_one, div_one,
      pow_one]
    simpa [iteratedDirectionalDeriv_zero, mul_assoc, mul_comm, mul_left_comm] using
      hlip_u.2 x z 0 (by simp)
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    have hcd_u : ContDiff ℝ q (fun y ↦ fderiv ℝ g y u) :=
      (hcd.fderiv_right (by simp)).clm_apply contDiff_const
    rw [show q + 1 - 1 = q from Nat.add_sub_cancel q 1] at hlip_u ⊢
    exact (hlip_u.abs_sub_highOrderTaylorPoly_le (by omega) hcd_u z x).trans_eq (by
      rw [show q.succ = q + 1 from rfl]; ring)
end NesterovBounds

/-! ### Section 6: Gradient Bounds, Fermat Optimality, and Nesterov Lemma 1 -/

section TensorStepInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gradient Taylor remainder bound in terms of explicit gradient vectors `gradG` and `gradPhi`:
`‖gradG - gradPhi‖ ≤ (L_p / p!) * ‖x - z‖ ^ p`. -/
theorem HasLipschitzIteratedFDeriv.norm_sub_grad_le {g : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {L_p : ℝ}
    (hcd : ContDiff ℝ p g) (hg : HasLipschitzIteratedFDeriv g p L_p) {z x gradG gradPhi : E}
    (hgradG : HasFDerivAt g (innerSL ℝ gradG) x)
    (hgradPhi : HasFDerivAt (fun y ↦ highOrderTaylorPoly g p z y) (innerSL ℝ gradPhi) x) :
    ‖gradG - gradPhi‖ ≤ (L_p / (p.factorial : ℝ)) * ‖x - z‖ ^ p := by
  rw [show ‖gradG - gradPhi‖ = ‖fderiv ℝ g x - fderiv ℝ (fun y ↦ highOrderTaylorPoly g p z y) x‖
    from by rw [hgradG.fderiv, hgradPhi.fderiv, ← map_sub, innerSL_apply_norm]]
  exact hg.norm_fderiv_sub_fderiv_highOrderTaylorPoly_le hp hcd z x

/-- Gradient Taylor remainder bound directly from directional `HasLipschitzIteratedDeriv` on any
real inner product space (via Banach's theorem). -/
theorem HasLipschitzIteratedDeriv.norm_sub_grad_le {g : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {L_p : ℝ}
    (hcd : ContDiff ℝ p g) (hg : HasLipschitzIteratedDeriv g p L_p) {z x gradG gradPhi : E}
    (hgradG : HasFDerivAt g (innerSL ℝ gradG) x)
    (hgradPhi : HasFDerivAt (fun y ↦ highOrderTaylorPoly g p z y) (innerSL ℝ gradPhi) x) :
    ‖gradG - gradPhi‖ ≤ (L_p / (p.factorial : ℝ)) * ‖x - z‖ ^ p :=
  (hg.hasLipschitzIteratedFDeriv hcd).norm_sub_grad_le hp hcd hgradG hgradPhi

/-- Fréchet derivative of `x ↦ regularizedTaylorModel g p M z x` when `p ≥ 1`. -/
theorem hasFDerivAt_regularizedTaylorModel {g : E → ℝ} {p : ℕ} (hp : 1 ≤ p) (M : ℝ) {z x : E}
    {gradPhi : E}
    (hgradPhi : HasFDerivAt (fun y ↦ highOrderTaylorPoly g p z y) (innerSL ℝ gradPhi) x) :
    HasFDerivAt (fun y ↦ regularizedTaylorModel g p M z y)
      (innerSL ℝ
        (gradPhi + (M / ((p - 1).factorial : ℝ) * ‖x - z‖ ^ (p - 1)) • (x - z))) x := by
  simp only [regularizedTaylorModel_def]
  have hp1 : (1 : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p + 1)
  have hpow : HasFDerivAt (fun y : E ↦ ‖y - z‖ ^ (p + 1))
      ((((p + 1 : ℕ) : ℝ) * ‖x - z‖ ^ (p - 1)) • innerSL ℝ (x - z)) x := by
    convert (hasFDerivAt_norm_rpow (x - z) hp1).comp x ((hasFDerivAt_id x).sub_const z) using 1
    · ext y; exact (Real.rpow_natCast ‖y - z‖ (p + 1)).symm
    · rw [ContinuousLinearMap.comp_id]; congr 2
      have hcast : ((p - 1 : ℕ) : ℝ) + 2 = ((p + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : p - 1 + 2 = p + 1)
      rw [show (((p + 1 : ℕ) : ℝ) - 2) = ((p - 1 : ℕ) : ℝ) by linarith, Real.rpow_natCast]
  convert hgradPhi.add (hpow.const_mul ((p : ℝ) * M / ((p + 1).factorial : ℝ))) using 1
  rw [map_add, map_smul, smul_smul]; congr 2
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [show q + 1 - 1 = q from Nat.add_sub_cancel q 1, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  have hq2 : ((q : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp [hq0, hq1, hq2]

/-- Fermat optimality: any local minimizer of `regularizedTaylorModel g p M z` satisfies
`IsRegularizedTensorStep`. -/
theorem IsLocalMin.isRegularizedTensorStep {g : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {M : ℝ}
    {z x_plus gradPhi : E} (hmin : IsLocalMin (fun y ↦ regularizedTaylorModel g p M z y) x_plus)
    (hgradPhi : HasFDerivAt (fun y ↦ highOrderTaylorPoly g p z y) (innerSL ℝ gradPhi) x_plus) :
    IsRegularizedTensorStep gradPhi p M z x_plus := by
  have hfderiv := hmin.fderiv_eq_zero
  rw [(hasFDerivAt_regularizedTaylorModel hp M hgradPhi).fderiv] at hfderiv
  exact norm_eq_zero.mp (by rw [← innerSL_apply_norm (𝕜 := ℝ), hfderiv, norm_zero])

/-- Any global minimizer of `regularizedTaylorModel g p M z` on `Set.univ` satisfies
`IsRegularizedTensorStep`. -/
theorem IsMinOn.isRegularizedTensorStep {g : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {M : ℝ}
    {z x_plus gradPhi : E}
    (hmin : IsMinOn (fun y ↦ regularizedTaylorModel g p M z y) Set.univ x_plus)
    (hgradPhi : HasFDerivAt (fun y ↦ highOrderTaylorPoly g p z y) (innerSL ℝ gradPhi) x_plus) :
    IsRegularizedTensorStep gradPhi p M z x_plus :=
  IsLocalMin.isRegularizedTensorStep hp (hmin.isLocalMin Filter.univ_mem) hgradPhi
theorem IsRegularizedTensorStep.grad_eq_neg_smul {gradPhi : E} {p : ℕ} {M : ℝ} {z x_plus : E}
    (hstep : IsRegularizedTensorStep gradPhi p M z x_plus) :
    gradPhi = -(M / ((p - 1).factorial : ℝ) * ‖x_plus - z‖ ^ (p - 1)) • (x_plus - z) := by
  rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hstep
theorem IsRegularizedTensorStep.norm_grad_eq {gradPhi : E} {p : ℕ} (hp : 1 ≤ p) {M : ℝ}
    (hM : 0 ≤ M) {z x_plus : E} (hstep : IsRegularizedTensorStep gradPhi p M z x_plus) :
    ‖gradPhi‖ = (M / ((p - 1).factorial : ℝ)) * ‖x_plus - z‖ ^ p := by
  rw [hstep.grad_eq_neg_smul, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity), mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
theorem IsRegularizedTensorStep.sub_eq_neg_inv_smul_grad {gradPhi : E} {p : ℕ} {M : ℝ}
    (hM : 0 < M) {z x_plus : E} (hx : x_plus ≠ z)
    (hstep : IsRegularizedTensorStep gradPhi p M z x_plus) :
    x_plus - z = -((M / ((p - 1).factorial : ℝ) * ‖x_plus - z‖ ^ (p - 1))⁻¹) • gradPhi := by
  have hc : M / ((p - 1).factorial : ℝ) * ‖x_plus - z‖ ^ (p - 1) ≠ 0 :=
    mul_ne_zero (div_ne_zero hM.ne' (by positivity))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))
  rw [hstep.grad_eq_neg_smul, neg_smul, neg_smul, smul_neg, neg_neg, smul_smul,
    inv_mul_cancel₀ hc, one_smul]
theorem IsRegularizedTensorStep.eq_sub_inv_smul_grad {gradPhi : E} {p : ℕ} {M : ℝ} (hM : 0 < M)
    {z x_plus : E} (hx : x_plus ≠ z) (hstep : IsRegularizedTensorStep gradPhi p M z x_plus) :
    x_plus = z - (M / ((p - 1).factorial : ℝ) * ‖x_plus - z‖ ^ (p - 1))⁻¹ • gradPhi := by
  have h := hstep.sub_eq_neg_inv_smul_grad hM hx
  rw [neg_smul] at h; exact (eq_add_of_sub_eq h).trans (by abel)

/-- **Regularized tensor-step gradient norm bound (abstract)**: given a regularized tensor step
`x_plus` and `‖gradG - gradPhi‖ ≤ (L_p / p!) * ‖x_plus - z‖ ^ p`, we have
`‖gradG‖ ≤ ((M * p + L_p) / p!) * ‖x_plus - z‖ ^ p`. -/
theorem IsRegularizedTensorStep.norm_grad_le_of_norm_sub_grad_le {gradG gradPhi : E} {p : ℕ}
    (hp : 1 ≤ p) {L_p M : ℝ} (hM : 0 ≤ M) {z x_plus : E}
    (hstep : IsRegularizedTensorStep gradPhi p M z x_plus)
    (hrem : ‖gradG - gradPhi‖ ≤ (L_p / (p.factorial : ℝ)) * ‖x_plus - z‖ ^ p) :
    ‖gradG‖ ≤ (((M * (p : ℝ) + L_p) / (p.factorial : ℝ))) * ‖x_plus - z‖ ^ p := by
  have htri : ‖gradG‖ ≤ ‖gradG - gradPhi‖ + ‖gradPhi‖ := by
    simpa [sub_add_cancel] using norm_add_le (gradG - gradPhi) gradPhi
  have hfac : M / ((p - 1).factorial : ℝ) = M * (p : ℝ) / (p.factorial : ℝ) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [show q + 1 - 1 = q from Nat.add_sub_cancel q 1, Nat.factorial_succ]; push_cast
    have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hq0, hq1]
  rw [hstep.norm_grad_eq hp hM, hfac] at htri
  linarith [show (L_p / (p.factorial : ℝ)) * ‖x_plus - z‖ ^ p +
      (M * (p : ℝ) / (p.factorial : ℝ)) * ‖x_plus - z‖ ^ p =
      ((M * (p : ℝ) + L_p) / (p.factorial : ℝ)) * ‖x_plus - z‖ ^ p by ring]

/-- **Regularized tensor-step fractional-power displacement lower bound**:
`((p! / (M * p + L_p)) * ‖gradG‖) ^ (2 / p) ≤ ‖x_plus - z‖ ^ 2`. -/
theorem IsRegularizedTensorStep.rpow_norm_grad_le_norm_sub_sq {gradG gradPhi : E} {p : ℕ}
    (hp : 1 ≤ p) {L_p M : ℝ} (hL : 0 ≤ L_p) (hM : 0 < M) {z x_plus : E}
    (hstep : IsRegularizedTensorStep gradPhi p M z x_plus)
    (hrem : ‖gradG - gradPhi‖ ≤ (L_p / (p.factorial : ℝ)) * ‖x_plus - z‖ ^ p) :
    (((p.factorial : ℝ) / (M * (p : ℝ) + L_p)) * ‖gradG‖) ^ ((2 : ℝ) / (p : ℝ)) ≤
      ‖x_plus - z‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hden_pos : 0 < M * (p : ℝ) + L_p := by positivity
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := by positivity
  have h1 : ((p.factorial : ℝ) / (M * (p : ℝ) + L_p)) * ‖gradG‖ ≤ ‖x_plus - z‖ ^ p := by
    have hmul := mul_le_mul_of_nonneg_left
      (hstep.norm_grad_le_of_norm_sub_grad_le hp hM.le hrem) (div_nonneg hfac_pos.le hden_pos.le)
    rwa [← mul_assoc, show ((p.factorial : ℝ) / (M * (p : ℝ) + L_p)) *
        ((M * (p : ℝ) + L_p) / (p.factorial : ℝ)) = 1 from by
      field_simp [hden_pos.ne', hfac_pos.ne'], one_mul] at hmul
  exact (Real.rpow_le_rpow (mul_nonneg (div_nonneg hfac_pos.le hden_pos.le) (norm_nonneg _))
    h1 (by positivity)).trans_eq (by rw [← Real.rpow_natCast ‖x_plus - z‖ p,
      ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two])

/-- **Regularized tensor-step gradient bound** from `HasLipschitzIteratedFDeriv`. -/
theorem IsRegularizedTensorStep.norm_grad_le {g : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {L_p M : ℝ}
    (hM : 0 ≤ M) (hcd : ContDiff ℝ p g) (hg : HasLipschitzIteratedFDeriv g p L_p)
    {z x_plus gradG gradPhi : E} (hgradG : HasFDerivAt g (innerSL ℝ gradG) x_plus)
    (hgradPhi : HasFDerivAt (fun y ↦ highOrderTaylorPoly g p z y) (innerSL ℝ gradPhi) x_plus)
    (hstep : IsRegularizedTensorStep gradPhi p M z x_plus) :
    ‖gradG‖ ≤ (((M * (p : ℝ) + L_p) / (p.factorial : ℝ))) * ‖x_plus - z‖ ^ p :=
  hstep.norm_grad_le_of_norm_sub_grad_le hp hM (hg.norm_sub_grad_le hp hcd hgradG hgradPhi)

/-- **Regularized tensor-step gradient norm bound** from directional `HasLipschitzIteratedDeriv`. -/
theorem IsRegularizedTensorStep.norm_grad_le_of_hasLipschitzIteratedDeriv {g : E → ℝ} {p : ℕ}
    (hp : 1 ≤ p) {L_p M : ℝ} (hM : 0 ≤ M) (hcd : ContDiff ℝ p g)
    (hg : HasLipschitzIteratedDeriv g p L_p) {z x_plus gradG gradPhi : E}
    (hgradG : HasFDerivAt g (innerSL ℝ gradG) x_plus)
    (hgradPhi : HasFDerivAt (fun y ↦ highOrderTaylorPoly g p z y) (innerSL ℝ gradPhi) x_plus)
    (hstep : IsRegularizedTensorStep gradPhi p M z x_plus) :
    ‖gradG‖ ≤ (((M * (p : ℝ) + L_p) / (p.factorial : ℝ))) * ‖x_plus - z‖ ^ p :=
  hstep.norm_grad_le hp hM hcd (hg.hasLipschitzIteratedFDeriv hcd) hgradG hgradPhi

/-- **Regularized tensor-step displacement bound** from directional `HasLipschitzIteratedDeriv`. -/
theorem IsRegularizedTensorStep.rpow_norm_grad_le_norm_sub_sq_of_hasLipschitzIteratedDeriv
    {g : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {L_p M : ℝ} (hM : 0 < M) (hcd : ContDiff ℝ p g)
    (hg : HasLipschitzIteratedDeriv g p L_p) {z x_plus gradG gradPhi : E}
    (hgradG : HasFDerivAt g (innerSL ℝ gradG) x_plus)
    (hgradPhi : HasFDerivAt (fun y ↦ highOrderTaylorPoly g p z y) (innerSL ℝ gradPhi) x_plus)
    (hstep : IsRegularizedTensorStep gradPhi p M z x_plus) :
    (((p.factorial : ℝ) / (M * (p : ℝ) + L_p)) * ‖gradG‖) ^ ((2 : ℝ) / (p : ℝ)) ≤
      ‖x_plus - z‖ ^ 2 :=
  hstep.rpow_norm_grad_le_norm_sub_sq hp hg.1 hM (hg.norm_sub_grad_le hp hcd hgradG hgradPhi)
end TensorStepInner

/-! ### Section 7: Nontrivial Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Positive witness: on any nontrivial real inner product space, the nonzero quadratic potential
`x ↦ (1 / 2) * ‖x‖ ^ 2` has `0`-Lipschitz second directional derivative (`p = 2`). -/
theorem exists_hasLipschitzIteratedDeriv_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ g : E → ℝ, g ≠ 0 ∧ HasLipschitzIteratedDeriv g 2 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, fun h0 ↦ ?_, le_rfl, fun x y h _ ↦ ?_⟩
  · have hv0 : (1 / 2 : ℝ) * ‖v‖ ^ 2 = 0 := by simpa using congr_fun h0 v
    nlinarith [pow_pos (norm_pos_iff.mpr hv) 2]
  · have hconst : ∀ w : E, iteratedDirectionalDeriv (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) 2 w h =
        ‖h‖ ^ 2 := fun w ↦ by
      simpa using iteratedDirectionalDeriv_two_add_quad (f := fun _ : E ↦ (0 : ℝ))
        contDiffAt_const (1 / 2 : ℝ) 0 h (x := w)
    rw [hconst x, hconst y, sub_self, abs_zero, zero_mul]

/-- Negative witness: on `EuclideanSpace ℝ (Fin 2)`, `x ↦ (x 0) ^ 3` fails
`HasLipschitzIteratedDeriv g 2 1`. -/
theorem exists_not_hasLipschitzIteratedDeriv_witness :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, ¬ HasLipschitzIteratedDeriv g 2 1 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x.ofLp 0) ^ 3
  refine ⟨g, fun hg ↦ ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hproj : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) (innerSL ℝ e0) x :=
    fun _ ↦ by
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) = innerSL ℝ e0 from by
        ext y; simp [e0, EuclideanSpace.inner_single_left]]
      exact (innerSL ℝ e0).hasFDerivAt
  have hf1 : fderiv ℝ g = fun x ↦ (3 * (x.ofLp 0) ^ 2) • innerSL ℝ e0 := by
    ext x v; rw [((hproj x).pow 3).fderiv]; simp [smul_eq_mul]
  have h2 : ∀ x, iteratedDirectionalDeriv g 2 x e0 = 6 * x.ofLp 0 := fun x ↦ by
    rw [iteratedDirectionalDeriv_two, hf1]
    have hcoeff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 * (y.ofLp 0) ^ 2)
        ((6 * x.ofLp 0) • innerSL ℝ e0) x := by
      convert ((hproj x).pow 2).const_mul 3 using 1; ext v; simp; ring
    rw [(hcoeff.smul_const (innerSL ℝ e0)).fderiv]; simp [e0]
  have hbound := hg.2 e0 0 e0 (by simp [e0])
  rw [h2 e0, h2 0] at hbound; simp [e0] at hbound

/-- Positive witness: on any nontrivial real inner product space, the nonzero quadratic potential
`x ↦ (1 / 2) * ‖x‖ ^ 2` is `(2, 0)`-high-order smooth convex. -/
theorem exists_isHighOrderSmoothConvex_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ g : E → ℝ, g ≠ 0 ∧ IsHighOrderSmoothConvex g 2 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun y ↦ (0 : ℝ) + (1 / 2 : ℝ) * ‖y - 0‖ ^ 2, fun h0 ↦ ?_,
    IsHighOrderSmoothConvex.add_quad le_rfl
      ⟨contDiff_const, convexOn_const 0 convex_univ, le_rfl, fun _ _ _ _ ↦ by simp⟩
      (by norm_num) 0⟩
  have hv0 : (1 / 2 : ℝ) * ‖v‖ ^ 2 = 0 := by simpa using congr_fun h0 v
  nlinarith [pow_pos (norm_pos_iff.mpr hv) 2]

/-- Negative witness: on any nontrivial real inner product space, `x ↦ -‖x‖ ^ 2` fails
`IsHighOrderSmoothConvex g 2 0`. -/
theorem exists_not_isHighOrderSmoothConvex_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] : ∃ g : E → ℝ, ¬ IsHighOrderSmoothConvex g 2 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ -‖x‖ ^ 2, fun hg ↦ ?_⟩
  have hconv := hg.convexOn.2 (Set.mem_univ v) (Set.mem_univ (-v))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hconv
  rw [show (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 from by rw [smul_neg, add_neg_cancel],
    norm_zero, zero_pow two_ne_zero, neg_zero, norm_neg] at hconv
  simp only [smul_eq_mul] at hconv; nlinarith [pow_pos (norm_pos_iff.mpr hv) 2]

/-- Positive witness: nontrivial regularized tensor step with `x_plus ≠ z` and `gradPhi ≠ 0`. -/
theorem exists_isRegularizedTensorStep_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ gradPhi z x_plus : E, x_plus ≠ z ∧ gradPhi ≠ 0 ∧
      IsRegularizedTensorStep gradPhi 2 1 z x_plus := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := (‖v‖⁻¹) • v
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  exact ⟨-u, 0, u, hu_ne, neg_ne_zero.mpr hu_ne, by simp [IsRegularizedTensorStep, hu_norm]⟩

/-- Negative witness: a nonzero gradient at `x_plus = z` fails `IsRegularizedTensorStep`. -/
theorem exists_not_isRegularizedTensorStep_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ gradPhi z x_plus : E, ¬ IsRegularizedTensorStep gradPhi 2 1 z x_plus := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); exact ⟨v, 0, 0, by simp [IsRegularizedTensorStep, hv]⟩
end Witnesses
end Optimization
