module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Smooth Monotone Operators, First-Order Linearizations, and Regularized Subproblems

First-order linearizations of Fréchet-differentiable operators on real normed spaces, quadratic
Taylor remainder bounds under Lipschitz Fréchet derivatives, differential monotonicity on arbitrary
convex sets without interior assumptions, variational inequality to normal-cone inclusion
equivalences, regularized linearized variational inequality subproblems, and nontrivial sharpness
witnesses.

## Main declarations

- First-order linearization: `linearization`, `linearization_def`, `linearization_self`,
  `linearization_sub`, `norm_linearization_sub_le`.
- Quadratic Taylor remainder: `norm_sub_linearization_le_of_lipschitzOn`,
  `norm_sub_linearization_le_of_hasFDerivAt_lipschitzOn`, `norm_sub_linearization_le_of_lipschitz`.
- Differential monotonicity on convex sets: `inner_fderiv_nonneg_of_isMonotoneOperatorOn_convex`,
  `isMonotoneOperatorOn_linearization`.
- VI-to-inclusion equivalence: `isVariationalInequalitySol_iff_zero_mem_opAdd`,
  `isSetMonotone_opAdd_convexNormalCone`, `zeroSet_opAdd_convexNormalCone`.
- Regularized linearized subproblem: `regLinearizedOp`, `regLinearizedOp_def`,
  `regLinearizedOp_self`, `regLinearizedOp_sub`, `isStronglyMonotoneOperatorOn_regLinearizedOp`,
  `lipschitz_regLinearizedOp`, `existsUnique_vi_regLinearizedOp`.
- Nontrivial sharpness & separation witnesses: `hasFDerivAt_sq_witness`,
  `lipschitz_fderiv_sq_witness`, `norm_sub_linearization_sq_eq`,
  `exists_nontrivial_isMonotoneOperatorOn_linearization`,
  `exists_nontrivial_not_isMonotoneOperatorOn_linearization`.

## References

* M. Marques Alves, João M. Pereira, Benar F. Svaiter, *A search-free $O(1/k^{3/2})$ homotopy
  inexact proximal-Newton extragradient algorithm for monotone variational inequalities*,
  arXiv:2308.05887 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace MonotoneOperator

/-! ### First-Order Linearization -/

section Linearization

variable {E F_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]

/-- The first-order linearization $L_F(y; x) := F(y) + F'(y)(x - y)$ of an operator
$F : E \to F_{\mathrm{sp}}$ with derivative map $F' : E \to (E \to_L F_{\mathrm{sp}})$ at
basepoint $y \in E$ evaluated at $x \in E$. -/
def linearization (F : E → F_sp) (F' : E → E →L[ℝ] F_sp) (y x : E) : F_sp :=
  F y + F' y (x - y)

/-- Definitional unfolding of `MonotoneOperator.linearization`. -/
theorem linearization_def (F : E → F_sp) (F' : E → E →L[ℝ] F_sp) (y x : E) :
    linearization F F' y x = F y + F' y (x - y) :=
  rfl

/-- Evaluating the first-order linearization at its basepoint $y$ recovers $F(y)$. -/
@[simp, grind =]
theorem linearization_self (F : E → F_sp) (F' : E → E →L[ℝ] F_sp) (y : E) :
    linearization F F' y y = F y := by
  rw [linearization_def, sub_self, map_zero, add_zero]

/-- Difference of two evaluations of a first-order linearization at the same basepoint $y$:
$L_F(y; x_1) - L_F(y; x_2) = F'(y)(x_1 - x_2)$. -/
theorem linearization_sub (F : E → F_sp) (F' : E → E →L[ℝ] F_sp) (y x₁ x₂ : E) :
    linearization F F' y x₁ - linearization F F' y x₂ = F' y (x₁ - x₂) := by
  rw [linearization_def, linearization_def, add_sub_add_left_eq_sub, ← map_sub]
  congr 1
  abel

/-- Lipschitz bound on a first-order linearization at basepoint $y$:
$\|L_F(y; x_1) - L_F(y; x_2)\| \le \|F'(y)\| \|x_1 - x_2\|$. -/
theorem norm_linearization_sub_le (F : E → F_sp) (F' : E → E →L[ℝ] F_sp) (y x₁ x₂ : E) :
    ‖linearization F F' y x₁ - linearization F F' y x₂‖ ≤ ‖F' y‖ * ‖x₁ - x₂‖ := by
  rw [linearization_sub]
  exact (F' y).le_opNorm (x₁ - x₂)

end Linearization

/-! ### Quadratic Taylor Remainder under Lipschitz Derivative -/

section TaylorRemainder

variable {E F_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]

/-- Quadratic Taylor remainder bound on a convex set $C$: if $F$ has Fréchet derivative $F'(z)$
within $C$ at every $z \in C$ and $F'$ is $L$-Lipschitz on $C$, then for all $x, y \in C$,
$\|F(x) - L_F(y; x)\| \le \frac{L}{2} \|x - y\|^2$. -/
theorem norm_sub_linearization_le_of_lipschitzOn {C : Set E} (hC : Convex ℝ C)
    {F : E → F_sp} {F' : E → E →L[ℝ] F_sp} {L : ℝ}
    (hF : ∀ z ∈ C, HasFDerivWithinAt F (F' z) C z)
    (hF' : ∀ z₁ ∈ C, ∀ z₂ ∈ C, ‖F' z₁ - F' z₂‖ ≤ L * ‖z₁ - z₂‖)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖F x - linearization F F' y x‖ ≤ L / 2 * ‖x - y‖ ^ 2 := by
  let v : E := x - y
  let g : ℝ → F_sp := fun t ↦ F (y + t • v) - F y - t • F' y v
  obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector'' (𝕜 := ℝ) (F x - linearization F F' y x)
  let φ : ℝ → ℝ := fun t ↦ ℓ (g t) - (L / 2) * t ^ 2 * ‖v‖ ^ 2
  let φ' : ℝ → ℝ := fun t ↦ ℓ ((F' (y + t • v) - F' y) v) - L * t * ‖v‖ ^ 2
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • v ∈ C := fun t ht ↦ by
    have hcomb : y + t • v = (1 - t) • y + t • x := by
      dsimp only [v]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hcomb]
    exact hC hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (φ' t) (Set.Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hline : HasDerivWithinAt (fun s : ℝ ↦ y + s • v) v (Set.Icc (0 : ℝ) 1) t := by
      simpa using (((hasDerivAt_id t).smul_const v).const_add y).hasDerivWithinAt
    have hF_comp : HasDerivWithinAt (fun s : ℝ ↦ F (y + s • v)) (F' (y + t • v) v)
        (Set.Icc (0 : ℝ) 1) t :=
      (hF (y + t • v) (hseg t ht)).comp_hasDerivWithinAt t hline hseg
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ F y + s • F' y v) (F' y v)
        (Set.Icc (0 : ℝ) 1) t := by
      simpa using (((hasDerivAt_id t).smul_const (F' y v)).const_add (F y)).hasDerivWithinAt
    have hg_deriv : HasDerivWithinAt g ((F' (y + t • v) - F' y) v) (Set.Icc (0 : ℝ) 1) t := by
      have hg_eq : g = fun s : ℝ ↦ F (y + s • v) - (F y + s • F' y v) := by
        ext s
        dsimp only [g]
        rw [sub_sub]
      rw [hg_eq]
      exact hF_comp.sub hlin
    have hℓ_comp : HasDerivWithinAt (fun s : ℝ ↦ ℓ (g s)) (ℓ ((F' (y + t • v) - F' y) v))
        (Set.Icc (0 : ℝ) 1) t :=
      ℓ.hasFDerivAt.comp_hasDerivWithinAt t hg_deriv
    have hquad : HasDerivWithinAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖v‖ ^ 2)
        (L * t * ‖v‖ ^ 2) (Set.Icc (0 : ℝ) 1) t := by
      have hpow := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖v‖ ^ 2)
      convert hpow.hasDerivWithinAt using 1
      ring
    exact hℓ_comp.sub hquad
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousWithinAt
  have hφ'_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), φ' t ≤ 0 := fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hnorm_op : ‖F' (y + t • v) - F' y‖ ≤ L * (t * ‖v‖) := by
      calc ‖F' (y + t • v) - F' y‖ ≤ L * ‖(y + t • v) - y‖ := hF' _ (hseg t ht_icc) _ hy
        _ = L * ‖t • v‖ := by rw [add_sub_cancel_left]
        _ = L * (t * ‖v‖) := by rw [norm_smul, Real.norm_of_nonneg ht_icc.1]
    have hnorm_v : ‖(F' (y + t • v) - F' y) v‖ ≤ L * t * ‖v‖ ^ 2 := by
      calc ‖(F' (y + t • v) - F' y) v‖ ≤ ‖F' (y + t • v) - F' y‖ * ‖v‖ :=
            (F' (y + t • v) - F' y).le_opNorm v
        _ ≤ L * (t * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg v)
        _ = L * t * ‖v‖ ^ 2 := by ring
    have hℓ_le : ℓ ((F' (y + t • v) - F' y) v) ≤ L * t * ‖v‖ ^ 2 := by
      calc ℓ ((F' (y + t • v) - F' y) v)
          ≤ ‖ℓ ((F' (y + t • v) - F' y) v)‖ := Real.le_norm_self _
        _ ≤ ‖ℓ‖ * ‖(F' (y + t • v) - F' y) v‖ := ℓ.le_opNorm _
        _ ≤ 1 * ‖(F' (y + t • v) - F' y) v‖ :=
            mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)
        _ ≤ L * t * ‖v‖ ^ 2 := by linarith
    dsimp only [φ']
    linarith
  have hanti : AntitoneOn φ (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hφ_cont
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).mono interior_subset) hφ'_nonpos
  have hle0 : φ 1 ≤ φ 0 := hanti (by simp) (by simp) zero_le_one
  have hφ0 : φ 0 = 0 := by
    simp [φ, g]
  have hg1 : g 1 = F x - linearization F F' y x := by
    simp only [g, one_smul, v, add_sub_cancel, linearization_def]
    abel
  have hφ1 : φ 1 = ‖F x - linearization F F' y x‖ - L / 2 * ‖x - y‖ ^ 2 := by
    dsimp only [φ, v]
    rw [hg1, hℓ_eq, RCLike.ofReal_real_eq_id, id_eq, one_pow, mul_one]
  linarith

/-- Quadratic Taylor remainder bound on a convex set $C$ assuming full Fréchet differentiability
`HasFDerivAt` at every point of $C$. -/
theorem norm_sub_linearization_le_of_hasFDerivAt_lipschitzOn {C : Set E} (hC : Convex ℝ C)
    {F : E → F_sp} {F' : E → E →L[ℝ] F_sp} {L : ℝ}
    (hF : ∀ z ∈ C, HasFDerivAt F (F' z) z)
    (hF' : ∀ z₁ ∈ C, ∀ z₂ ∈ C, ‖F' z₁ - F' z₂‖ ≤ L * ‖z₁ - z₂‖)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖F x - linearization F F' y x‖ ≤ L / 2 * ‖x - y‖ ^ 2 :=
  norm_sub_linearization_le_of_lipschitzOn hC (fun z hz ↦ (hF z hz).hasFDerivWithinAt) hF' hx hy

/-- Global quadratic Taylor remainder bound for an everywhere Fréchet-differentiable operator with
globally $L$-Lipschitz derivative $F'$. -/
theorem norm_sub_linearization_le_of_lipschitz {F : E → F_sp} {F' : E → E →L[ℝ] F_sp} {L : ℝ}
    (hF : ∀ z : E, HasFDerivAt F (F' z) z)
    (hF' : ∀ z₁ z₂ : E, ‖F' z₁ - F' z₂‖ ≤ L * ‖z₁ - z₂‖) (x y : E) :
    ‖F x - linearization F F' y x‖ ≤ L / 2 * ‖x - y‖ ^ 2 :=
  norm_sub_linearization_le_of_hasFDerivAt_lipschitzOn convex_univ (fun z _ ↦ hF z)
    (fun z₁ _ z₂ _ ↦ hF' z₁ z₂) (Set.mem_univ x) (Set.mem_univ y)

end TaylorRemainder

/-! ### Differential Monotonicity on Arbitrary Convex Sets -/

section DifferentialMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Differential monotonicity on an arbitrary convex set $C$ (without interior assumptions): if
$F$ is monotone on convex $C$, Fréchet differentiable at every point of $C$, and $F'$ is continuous
within $C$ at $y \in C$, then $\langle F'(y)(x_1 - x_2), x_1 - x_2 \rangle \ge 0$ for all
$x_1, x_2 \in C$. -/
theorem inner_fderiv_nonneg_of_isMonotoneOperatorOn_convex {C : Set H} (hC : Convex ℝ C)
    {F : H → H} {F' : H → H →L[ℝ] H}
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hF : ∀ z ∈ C, HasFDerivAt F (F' z) z)
    {y : H} (hcont : ContinuousWithinAt F' C y) (hy : y ∈ C)
    {x₁ x₂ : H} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C) :
    0 ≤ ⟪F' y (x₁ - x₂), x₁ - x₂⟫_ℝ := by
  let v : H := x₁ - x₂
  let m : H := (2 : ℝ)⁻¹ • (x₁ + x₂)
  have hm : m ∈ C := by
    have hm_eq : m = (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ := by
      dsimp only [m]
      rw [smul_add, one_div]
    rw [hm_eq]
    exact hC hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  let z : ℝ → H := fun s ↦ (1 - s) • y + s • m
  have hz_mem : ∀ s ∈ Set.Ioo (0 : ℝ) 1, z s ∈ C := fun s hs ↦
    hC hy hm (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
  have hzs_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ⟪F' (z s) v, v⟫_ℝ := fun s hs ↦ by
    have hs_pos : 0 < s := hs.1
    have hzt_mem : ∀ t ∈ Set.Ioo (0 : ℝ) (s / 2), z s + t • v ∈ C := fun t ht ↦ by
      have ht_pos : 0 < t := ht.1
      have hw_mem : (1 / 2 + t / s) • x₁ + (1 / 2 - t / s) • x₂ ∈ C := by
        have hts : t / s < 1 / 2 := (div_lt_iff₀ hs_pos).mpr (by linarith [ht.2])
        exact hC hx₁ hx₂ (by positivity) (by linarith) (by ring)
      have hcomb : z s + t • v =
          (1 - s) • y + s • ((1 / 2 + t / s) • x₁ + (1 / 2 - t / s) • x₂) := by
        dsimp only [z, m, v]
        have hmul1 : s * (1 / 2 + t / s) = s * (2 : ℝ)⁻¹ + t := by
          field_simp [hs_pos.ne']
        have hmul2 : s * (1 / 2 - t / s) = s * (2 : ℝ)⁻¹ - t := by
          field_simp [hs_pos.ne']
        have hlhs : (1 - s) • y + s • ((2 : ℝ)⁻¹ • (x₁ + x₂)) + t • (x₁ - x₂) =
            (1 - s) • y + ((s * (2 : ℝ)⁻¹ + t) • x₁ + (s * (2 : ℝ)⁻¹ - t) • x₂) := by
          rw [smul_smul, smul_add, smul_sub, add_smul, sub_smul (s * (2 : ℝ)⁻¹) t x₂]
          abel
        have hrhs : s • ((1 / 2 + t / s) • x₁ + (1 / 2 - t / s) • x₂) =
            (s * (2 : ℝ)⁻¹ + t) • x₁ + (s * (2 : ℝ)⁻¹ - t) • x₂ := by
          rw [smul_add, smul_smul, smul_smul, hmul1, hmul2]
        rw [hlhs, hrhs]
      rw [hcomb]
      exact hC hy hw_mem (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
    have hderiv : HasDerivAt (fun t : ℝ ↦ F (z s + t • v)) (F' (z s) v) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ z s + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (z s)
      have hFz : HasFDerivAt F (F' (z s)) (z s + (0 : ℝ) • v) := by
        simpa using hF (z s) (hz_mem s hs)
      exact hFz.comp_hasDerivAt 0 hline
    have htend_slope :
        Tendsto (fun t : ℝ ↦ t⁻¹ • (F (z s + t • v) - F (z s))) (𝓝[>] (0 : ℝ))
          (𝓝 (F' (z s) v)) := by
      have hsub_ioi : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ :=
        fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono (0 : ℝ) hsub_ioi)
      refine hslope.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ ?_)
      simp only [slope, vsub_eq_sub, sub_zero, zero_smul, add_zero]
    have htend_inner :
        Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (F (z s + t • v) - F (z s)), v⟫_ℝ) (𝓝[>] (0 : ℝ))
          (𝓝 ⟪F' (z s) v, v⟫_ℝ) :=
      htend_slope.inner tendsto_const_nhds
    have hev_nonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ ⟪t⁻¹ • (F (z s + t • v) - F (z s)), v⟫_ℝ := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hs.1)] with t ht
      have hm_ineq := hmono (z s + t • v) (hzt_mem t ht) (z s) (hz_mem s hs)
      rw [add_sub_cancel_left, real_inner_smul_right] at hm_ineq
      have hinner_nn : 0 ≤ ⟪F (z s + t • v) - F (z s), v⟫_ℝ :=
        nonneg_of_mul_nonneg_right hm_ineq ht.1
      rw [real_inner_smul_left]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) hinner_nn
    exact ge_of_tendsto htend_inner hev_nonneg
  have hz_lim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have h0 : Tendsto z (𝓝 (0 : ℝ)) (𝓝 ((1 - (0 : ℝ)) • y + (0 : ℝ) • m)) :=
      ((tendsto_const_nhds.sub continuous_id.continuousAt).smul_const y).add
        (continuous_id.continuousAt.smul_const m)
    simpa [z] using h0.mono_left nhdsWithin_le_nhds
  have hz_within : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝[C] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hz_mem⟩
  let ev : (H →L[ℝ] H) →L[ℝ] H := ContinuousLinearMap.apply ℝ H v
  have hF'_lim : Tendsto (fun s ↦ F' (z s) v) (𝓝[>] (0 : ℝ)) (𝓝 (F' y v)) :=
    (ev.continuous.tendsto (F' y)).comp (hcont.tendsto.comp hz_within)
  exact ge_of_tendsto (hF'_lim.inner tendsto_const_nhds)
    (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hzs_nonneg)

/-- If $F$ is monotone on a convex set $C$, Fréchet differentiable on $C$, and $F'$ is continuous
within $C$ at $y \in C$, then its first-order linearization $L_F(y; \cdot)$ is monotone on $C$. -/
theorem isMonotoneOperatorOn_linearization {C : Set H} (hC : Convex ℝ C)
    {F : H → H} {F' : H → H →L[ℝ] H}
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hF : ∀ z ∈ C, HasFDerivAt F (F' z) z)
    {y : H} (hcont : ContinuousWithinAt F' C y) (hy : y ∈ C) :
    GameTheory.IsMonotoneOperatorOn C (linearization F F' y) := by
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro x₁ hx₁ x₂ hx₂
  rw [linearization_sub]
  exact inner_fderiv_nonneg_of_isMonotoneOperatorOn_convex hC hmono hF hcont hy hx₁ hx₂

end DifferentialMonotonicity

/-! ### Variational Inequality Equivalence and Monotonicity of `F + N_C` -/

section NormalConeInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point $x \in H$ solves the Stampacchia variational inequality `VI(C, F)` if and only if
$0 \in F(x) + N_C(x)$, where $N_C$ is the convex normal cone. -/
theorem isVariationalInequalitySol_iff_zero_mem_opAdd {C : Set H} {F : H → H} {x : H} :
    GameTheory.IsVariationalInequalitySol C F x ↔
      (0 : H) ∈ opAdd (ofFun F) (VariationalAnalysis.convexNormalCone C) x := by
  rw [GameTheory.isVariationalInequalitySol_iff, mem_opAdd_iff]
  simp only [mem_ofFun_iff, VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨hx, hvi⟩
    refine ⟨F x, rfl, -F x, ⟨hx, fun y hy ↦ ?_⟩, add_neg_cancel (F x)⟩
    rw [inner_neg_left, neg_nonpos]
    exact hvi y hy
  · rintro ⟨u, rfl, v, ⟨hx, hv⟩, huv⟩
    have hv_eq : v = -F x := eq_neg_of_add_eq_zero_right huv
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hle := hv y hy
    rw [hv_eq, inner_neg_left, neg_nonpos] at hle
    exact hle

/-- If $F : H \to H$ is monotone on $C \subseteq H$, then $F + N_C$ is a set-valued monotone
operator on $H$. -/
theorem isSetMonotone_opAdd_convexNormalCone {C : Set H} {F : H → H}
    (hmono : GameTheory.IsMonotoneOperatorOn C F) :
    IsSetMonotone (opAdd (ofFun F) (VariationalAnalysis.convexNormalCone C)) := by
  rw [isSetMonotone_iff]
  rintro x y _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
  rw [mem_ofFun_iff] at hu₁ hu₂
  subst hu₁; subst hu₂
  have hx : x ∈ C := (VariationalAnalysis.mem_convexNormalCone_iff.mp hv₁).1
  have hy : y ∈ C := (VariationalAnalysis.mem_convexNormalCone_iff.mp hv₂).1
  have hF_mono : 0 ≤ ⟪x - y, F x - F y⟫_ℝ := by
    rw [real_inner_comm]
    exact hmono x hx y hy
  have hN_mono : 0 ≤ ⟪x - y, v₁ - v₂⟫_ℝ := isSetMonotone_convexNormalCone C hv₁ hv₂
  rw [show (F x + v₁) - (F y + v₂) = (F x - F y) + (v₁ - v₂) by abel, inner_add_right]
  exact add_nonneg hF_mono hN_mono

/-- The zero set of $F + N_C$ equals the Stampacchia variational inequality solution set of
`VI(C, F)`. -/
theorem zeroSet_opAdd_convexNormalCone (C : Set H) (F : H → H) :
    zeroSet (opAdd (ofFun F) (VariationalAnalysis.convexNormalCone C)) =
      {x : H | GameTheory.IsVariationalInequalitySol C F x} := by
  ext x
  rw [mem_zeroSet_iff, Set.mem_ofPred_eq]
  exact isVariationalInequalitySol_iff_zero_mem_opAdd.symm

end NormalConeInclusion

/-! ### Regularized Linearized Subproblem Operator -/

section RegLinearizedOp

section RegLinearizedOpDef

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The regularized linearized subproblem operator
$y \mapsto \lambda L_F(y_0; y) + y - x_0$ associated with basepoint $y_0$, proximal center $x_0$,
and step size $\lambda$. -/
def regLinearizedOp (F : H → H) (F' : H → H →L[ℝ] H) (lam : ℝ) (x₀ y₀ y : H) : H :=
  lam • linearization F F' y₀ y + y - x₀

/-- Definitional unfolding of `MonotoneOperator.regLinearizedOp`. -/
theorem regLinearizedOp_def (F : H → H) (F' : H → H →L[ℝ] H) (lam : ℝ) (x₀ y₀ y : H) :
    regLinearizedOp F F' lam x₀ y₀ y = lam • linearization F F' y₀ y + y - x₀ :=
  rfl

/-- Evaluating `regLinearizedOp` at its linearization basepoint $y_0$ yields
$\lambda F(y_0) + y_0 - x_0$. -/
@[simp, grind =]
theorem regLinearizedOp_self (F : H → H) (F' : H → H →L[ℝ] H) (lam : ℝ) (x₀ y₀ : H) :
    regLinearizedOp F F' lam x₀ y₀ y₀ = lam • F y₀ + y₀ - x₀ := by
  rw [regLinearizedOp_def, linearization_self]

/-- Difference of two evaluations of `regLinearizedOp`:
$\lambda F'(y_0)(y_1 - y_2) + (y_1 - y_2)$. -/
theorem regLinearizedOp_sub (F : H → H) (F' : H → H →L[ℝ] H) (lam : ℝ) (x₀ y₀ y₁ y₂ : H) :
    regLinearizedOp F F' lam x₀ y₀ y₁ - regLinearizedOp F F' lam x₀ y₀ y₂ =
      lam • F' y₀ (y₁ - y₂) + (y₁ - y₂) := by
  rw [regLinearizedOp_def, regLinearizedOp_def]
  have hsub : (lam • linearization F F' y₀ y₁ + y₁ - x₀) -
      (lam • linearization F F' y₀ y₂ + y₂ - x₀) =
      lam • (linearization F F' y₀ y₁ - linearization F F' y₀ y₂) + (y₁ - y₂) := by
    rw [smul_sub]
    abel
  rw [hsub, linearization_sub]

/-- Global Lipschitz bound on `regLinearizedOp` for `0 ≤ lam`: Lipschitz constant
$\lambda \|F'(y_0)\| + 1$. -/
theorem lipschitz_regLinearizedOp {F : H → H} {F' : H → H →L[ℝ] H} {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ y₀ y₁ y₂ : H) :
    ‖regLinearizedOp F F' lam x₀ y₀ y₁ - regLinearizedOp F F' lam x₀ y₀ y₂‖ ≤
      (lam * ‖F' y₀‖ + 1) * ‖y₁ - y₂‖ := by
  rw [regLinearizedOp_sub]
  calc ‖lam • F' y₀ (y₁ - y₂) + (y₁ - y₂)‖
      ≤ ‖lam • F' y₀ (y₁ - y₂)‖ + ‖y₁ - y₂‖ := norm_add_le _ _
    _ = lam * ‖F' y₀ (y₁ - y₂)‖ + ‖y₁ - y₂‖ := by rw [norm_smul, Real.norm_of_nonneg hlam]
    _ ≤ lam * (‖F' y₀‖ * ‖y₁ - y₂‖) + ‖y₁ - y₂‖ := by gcongr; exact (F' y₀).le_opNorm _
    _ = (lam * ‖F' y₀‖ + 1) * ‖y₁ - y₂‖ := by ring

end RegLinearizedOpDef

section RegLinearizedOpHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $\lambda \ge 0$ and the linearization $L_F(y_0; \cdot)$ is monotone on $C$, then
`regLinearizedOp F F' lam x₀ y₀` is $1$-strongly monotone on $C$. -/
theorem isStronglyMonotoneOperatorOn_regLinearizedOp {C : Set H} {F : H → H}
    {F' : H → H →L[ℝ] H} {lam : ℝ} {x₀ y₀ : H} (hlam : 0 ≤ lam)
    (hmono : GameTheory.IsMonotoneOperatorOn C (linearization F F' y₀)) :
    GameTheory.IsStronglyMonotoneOperatorOn C 1 (regLinearizedOp F F' lam x₀ y₀) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro y₁ hy₁ y₂ hy₂
  rw [one_mul, regLinearizedOp_sub, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hlin : 0 ≤ ⟪F' y₀ (y₁ - y₂), y₁ - y₂⟫_ℝ := by
    rw [← linearization_sub F F' y₀ y₁ y₂]
    exact hmono y₁ hy₁ y₂ hy₂
  linarith [mul_nonneg hlam hlin]

/-- On a real Hilbert space, if $C$ is nonempty, closed, and convex, $\lambda \ge 0$, and
$L_F(y_0; \cdot)$ is monotone on $C$, then the regularized linearized variational inequality
`VI(C, regLinearizedOp F F' lam x₀ y₀)` admits a unique solution. -/
theorem existsUnique_vi_regLinearizedOp [CompleteSpace H] {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {F : H → H} {F' : H → H →L[ℝ] H}
    {lam : ℝ} (hlam : 0 ≤ lam) (x₀ y₀ : H)
    (hmono : GameTheory.IsMonotoneOperatorOn C (linearization F F' y₀)) :
    ∃! y_star : H,
      GameTheory.IsVariationalInequalitySol C (regLinearizedOp F F' lam x₀ y₀) y_star :=
  GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone hne hclosed.isComplete
    hconv one_pos (by linarith [mul_nonneg hlam (norm_nonneg (F' y₀))])
    (isStronglyMonotoneOperatorOn_regLinearizedOp hlam hmono)
    (fun y₁ _ y₂ _ ↦ lipschitz_regLinearizedOp hlam x₀ y₀ y₁ y₂)

end RegLinearizedOpHilbert

end RegLinearizedOp

/-! ### Nontrivial Sharpness and Separation Witnesses -/

section Witnesses

/-- Fréchet differentiability witness for $x \mapsto x^2$ on $\mathbb{R}$. -/
theorem hasFDerivAt_sq_witness (z : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ x ^ 2) ((2 * z) • ContinuousLinearMap.id ℝ ℝ) z := by
  refine (hasDerivAt_pow 2 z).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun t ↦ ?_)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, Nat.cast_ofNat]
  ring

/-- Global $2$-Lipschitz bound on the Fréchet derivative of $x \mapsto x^2$ on $\mathbb{R}$. -/
theorem lipschitz_fderiv_sq_witness (z₁ z₂ : ℝ) :
    ‖(2 * z₁) • ContinuousLinearMap.id ℝ ℝ - (2 * z₂) • ContinuousLinearMap.id ℝ ℝ‖ ≤
      2 * ‖z₁ - z₂‖ := by
  rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, show 2 * z₁ - 2 * z₂ = 2 * (z₁ - z₂) by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact sharpness of the $L / 2$ quadratic Taylor remainder constant on $\mathbb{R}$ for
$F(x) = x^2$ ($L = 2$): $\|x^2 - L_F(y; x)\| = \frac{2}{2} \|x - y\|^2$ for all
$x, y \in \mathbb{R}$. -/
theorem norm_sub_linearization_sq_eq (x y : ℝ) :
    ‖x ^ 2 - linearization (fun t : ℝ ↦ t ^ 2)
        (fun t ↦ (2 * t) • ContinuousLinearMap.id ℝ ℝ) y x‖ =
      (2 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [linearization_def]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hid : x ^ 2 - (y ^ 2 + 2 * y * (x - y)) = (x - y) ^ 2 := by ring
  rw [hid, abs_of_nonneg (sq_nonneg (x - y))]
  norm_num

/-- Nontrivial positive witness for `isMonotoneOperatorOn_linearization` via $F = \mathrm{id}$ on
any nontrivial real inner product space $H$. -/
theorem exists_nontrivial_isMonotoneOperatorOn_linearization (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (F : H → H) (F' : H → H →L[ℝ] H) (y : H),
      (∀ z : H, HasFDerivAt F (F' z) z) ∧
      (∃ x₁ x₂ : H, x₁ ≠ x₂ ∧ F x₁ ≠ F x₂) ∧
      GameTheory.IsMonotoneOperatorOn Set.univ (linearization F F' y) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨id, fun _ ↦ ContinuousLinearMap.id ℝ H, 0, fun z ↦ hasFDerivAt_id z,
    ⟨v, 0, hv, hv⟩, ?_⟩
  exact isMonotoneOperatorOn_linearization convex_univ
    (fun x _ y _ ↦ real_inner_self_nonneg) (fun z _ ↦ hasFDerivAt_id z)
    continuousWithinAt_const (Set.mem_univ 0)

/-- Nontrivial negative witness separating monotone linearizations from arbitrary smooth
operators via $F = -\mathrm{id}$ on any nontrivial real inner product space $H$. -/
theorem exists_nontrivial_not_isMonotoneOperatorOn_linearization (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (F : H → H) (F' : H → H →L[ℝ] H) (y : H),
      (∀ z : H, HasFDerivAt F (F' z) z) ∧
      ¬ GameTheory.IsMonotoneOperatorOn Set.univ (linearization F F' y) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨fun x ↦ -x, fun _ ↦ -ContinuousLinearMap.id ℝ H, 0,
    fun z ↦ (hasFDerivAt_id z).neg, fun hmono ↦ ?_⟩
  rw [GameTheory.isMonotoneOperatorOn_iff] at hmono
  have h := hmono v (Set.mem_univ v) 0 (Set.mem_univ 0)
  simp only [linearization_def, neg_zero, neg_apply, ContinuousLinearMap.id_apply, sub_zero,
    zero_add, add_zero, inner_neg_left, real_inner_self_eq_norm_sq, neg_nonneg] at h
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]

end Witnesses

end MonotoneOperator
