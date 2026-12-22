module

public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Set-Constrained Proximal Regularization, Tikhonov Selection, and Güler's Accelerated Method

Nonsmooth set-constrained proximal operators, Tikhonov minimum-norm selection, and Güler's
accelerated proximal-point method on real inner product spaces:

1. **Set-constrained proximal operators**: minimizing `z ↦ ψ z + (1 / (2 * γ)) * ‖z - y‖ ^ 2` over a
   convex set `C` for convex `ψ` and `0 < γ` is equivalent to
   `ψ zPlus + (1 / γ) * inner ℝ (y - zPlus) (u - zPlus) ≤ ψ u` and the three-point descent
   inequality, yielding uniqueness and finite-dimensional attainment under affine lower bounds.
2. **Tikhonov minimum-norm selection**: `tikhonovRegPoint C ψ ρ = proxSetStep C ψ (1 / ρ) 0`
   converges as `ρ → 0⁺` in finite dimensions to `GameTheory.hilbertProjection SStar _ _ _ 0`.
3. **Güler's accelerated proximal-point method**: `gulerThetaStep` and `gulerThetaSeq` satisfy
   `0 < θ_k ≤ 1`, `θ_{k+1} ^ 2 / γ_{k+1} = (1 - θ_{k+1}) * (θ_k ^ 2 / γ_k)`, and
   `Real.sqrt (γ_k) / θ_k ≥ (1 / 2) * ∑ j ∈ Finset.range (k + 1), Real.sqrt (γ_j)`, giving
   `ψ (z_k) - ψ zStar ≤ 2 * ‖z_0 - zStar‖ ^ 2 / (∑ j ∈ Finset.range k, Real.sqrt (γ_j)) ^ 2`.
4. **Planar witnesses**: `EuclideanSpace ℝ (Fin 2)` benchmarks for Tikhonov selection on
   `(x₀ + x₁ - 1) ^ 2` and `(10 / 9) / k ^ 2` Güler decay on `x₀ ^ 2 + 2 * x₁ ^ 2`.

## Main declarations

- Proximal: `Optimization.prox_three_point_iff_inner_le`, `Optimization.isMinOn_prox_inner_le`,
  `Optimization.isMinOn_prox_three_point`, `Optimization.isMinOn_prox_iff_inner_le`,
  `Optimization.eq_of_isMinOn_prox`, `Optimization.exists_affine_lower_bound_of_bddBelow`,
  `Optimization.existsUnique_isMinOn_prox_of_affine_lower_bound`,
  `Optimization.existsUnique_isMinOn_prox_of_bddBelow`, `Optimization.proxSetStep`,
  `Optimization.proxSetStep_mem`, `Optimization.isMinOn_proxSetStep`,
  `Optimization.proxSetStep_three_point`, `Optimization.proxSetStep_inner_le`,
  `Optimization.eq_proxSetStep_of_isMinOn`.
- Tikhonov: `Optimization.tikhonovRegPoint`, `Optimization.isMinOn_tikhonov_iff_prox`,
  `Optimization.tikhonov_obj_le`, `Optimization.tikhonov_sub_le`, `Optimization.tikhonov_norm_le`,
  `Optimization.eq_tikhonovRegPoint_of_isMinOn`, `Optimization.isClosed_setOf_isMinOn`,
  `Optimization.convex_setOf_isMinOn`, `Optimization.norm_hilbertProjection_zero_le`,
  `Optimization.norm_hilbertProjection_zero_lt_of_ne`,
  `Optimization.tikhonovRegPoint_mem_and_bounds`, `Optimization.tendsto_tikhonovRegPoint_minNorm`.
- Güler: `Optimization.gulerThetaStep`, `Optimization.gulerThetaStep_sq_div`,
  `Optimization.gulerThetaStep_const`, `Optimization.gulerThetaSeq`,
  `Optimization.gulerInvRootStep`, `Optimization.gulerInvRoot_ge_half_sum`,
  `Optimization.gulerThetaSeq_sq_div_le_four_div_sum_sq`, `Optimization.IsGulerProxSeq`,
  `Optimization.gulerProxState`, `Optimization.gulerProxSeq`, `Optimization.gulerProxExtrap`,
  `Optimization.isGulerProxSeq_gulerProxSeq`, `Optimization.gulerAnchor`,
  `Optimization.guler_prox_lyapunov_prod_le`, `Optimization.guler_prox_sub_le`,
  `Optimization.guler_prox_sub_le_sum_sqrt`, `Optimization.guler_prox_sub_le_const`,
  `Optimization.gulerProxSeq_sub_le_const`.
- Witnesses: `Optimization.planarQuadrant`, `Optimization.planarSimplexQuad`,
  `Optimization.setOf_isMinOn_planarSimplexQuad`, `Optimization.tikhonovRegPoint_planarSimplexQuad`,
  `Optimization.tendsto_tikhonovRegPoint_planarSimplexQuad`, `Optimization.planarHalfspace`,
  `Optimization.planarAnisoQuad`, `Optimization.isMinOn_planarAnisoQuad`,
  `Optimization.gulerProxSeq_planarAnisoQuad_rate`.

## References

* Alberto Bemporad, Tatiana Tatarenko, *Solving Monotone Linear-Quadratic Generalized Nash
  Equilibrium Problems via Quadratic Programming*, arXiv:2608.07336 (2026) (source licensed
  under CC BY 4.0).
-/

public section
open Filter Set
open scoped Topology
namespace Optimization
section NormedDefs
variable {H : Type*} [NormedAddCommGroup H]

/-- Set-constrained proximal operator selecting a minimizer of
`w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2` over `C` when one exists, and returning `y` otherwise. -/
noncomputable def proxSetStep (C : Set H) (ψ : H → ℝ) (γ : ℝ) (y : H) : H := by
  classical
  exact if h : ∃ z ∈ C, IsMinOn (fun w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2) C z then h.choose else y

theorem proxSetStep_def (C : Set H) (ψ : H → ℝ) (γ : ℝ) (y : H) :
    proxSetStep C ψ γ y = (by
      classical
      exact if h : ∃ z ∈ C, IsMinOn (fun w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2) C z
        then h.choose else y) := by rfl

/-- Membership `proxSetStep C ψ γ y ∈ C` whenever a constrained proximal minimizer exists. -/
theorem proxSetStep_mem {C : Set H} {ψ : H → ℝ} {γ : ℝ} {y : H}
    (hex : ∃ z ∈ C, IsMinOn (fun w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2) C z) :
    proxSetStep C ψ γ y ∈ C := by
  classical
  have heq : proxSetStep C ψ γ y = hex.choose := by simp only [proxSetStep_def, hex, ↓reduceDIte]
  rw [heq]; exact hex.choose_spec.1

/-- Optimality of `proxSetStep C ψ γ y` on `C` whenever a constrained proximal minimizer exists. -/
theorem isMinOn_proxSetStep {C : Set H} {ψ : H → ℝ} {γ : ℝ} {y : H}
    (hex : ∃ z ∈ C, IsMinOn (fun w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2) C z) :
    IsMinOn (fun w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2) C (proxSetStep C ψ γ y) := by
  classical
  have heq : proxSetStep C ψ γ y = hex.choose := by simp only [proxSetStep_def, hex, ↓reduceDIte]
  rw [heq]; exact hex.choose_spec.2

/-- Tikhonov regularizer `proxSetStep C ψ (1 / ρ) 0` minimizing `z ↦ ψ z + (ρ / 2) * ‖z‖ ^ 2`. -/
noncomputable def tikhonovRegPoint (C : Set H) (ψ : H → ℝ) (ρ : ℝ) : H := proxSetStep C ψ (1 / ρ) 0

theorem tikhonovRegPoint_def (C : Set H) (ψ : H → ℝ) (ρ : ℝ) :
    tikhonovRegPoint C ψ ρ = proxSetStep C ψ (1 / ρ) 0 := by rfl

private lemma proxObj_inv_zero_eq_tikhonov (ψ : H → ℝ) (ρ : ℝ) :
    (fun z : H ↦ ψ z + (1 / (2 * (1 / ρ))) * ‖z - 0‖ ^ 2) =
      fun z : H ↦ ψ z + (ρ / 2) * ‖z‖ ^ 2 := by
  ext z; rw [sub_zero]
  by_cases hρ : ρ = 0; · subst hρ; simp
  · congr 2; field_simp [hρ]

/-- Equivalence between proximal optimality at `(1 / ρ, 0)` and Tikhonov optimality on `C`. -/
theorem isMinOn_tikhonov_iff_prox {C : Set H} {ψ : H → ℝ} {ρ : ℝ} {zRho : H} :
    IsMinOn (fun z ↦ ψ z + (1 / (2 * (1 / ρ))) * ‖z - 0‖ ^ 2) C zRho ↔
      IsMinOn (fun z ↦ ψ z + (ρ / 2) * ‖z‖ ^ 2) C zRho := by rw [proxObj_inv_zero_eq_tikhonov]

/-- Any Tikhonov minimizer `zRho` on `C` has regularized objective bounded above on `C`. -/
theorem tikhonov_obj_le {C : Set H} {ψ : H → ℝ} {ρ : ℝ} {zRho zStar : H}
    (hmin : IsMinOn (fun z ↦ ψ z + (ρ / 2) * ‖z‖ ^ 2) C zRho) (hzStar : zStar ∈ C) :
    ψ zRho + (ρ / 2) * ‖zRho‖ ^ 2 ≤ ψ zStar + (ρ / 2) * ‖zStar‖ ^ 2 := hmin hzStar

/-- Suboptimality bound `ψ zRho - ψ zStar ≤ (ρ / 2) * ‖zStar‖ ^ 2` for `0 < ρ` and `zStar ∈ C`. -/
theorem tikhonov_sub_le {C : Set H} {ψ : H → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {zRho zStar : H}
    (hmin : IsMinOn (fun z ↦ ψ z + (ρ / 2) * ‖z‖ ^ 2) C zRho) (hzStar : zStar ∈ C) :
    ψ zRho - ψ zStar ≤ (ρ / 2) * ‖zStar‖ ^ 2 := by
  have hnonneg : 0 ≤ (ρ / 2) * ‖zRho‖ ^ 2 := by positivity
  linarith [tikhonov_obj_le hmin hzStar]

/-- Norm bound `‖zRho‖ ≤ ‖zStar‖` whenever `0 < ρ` and `ψ zStar ≤ ψ zRho`. -/
theorem tikhonov_norm_le {C : Set H} {ψ : H → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {zRho zStar : H}
    (hmin : IsMinOn (fun z ↦ ψ z + (ρ / 2) * ‖z‖ ^ 2) C zRho) (hzStar : zStar ∈ C)
    (hψ_le : ψ zStar ≤ ψ zRho) : ‖zRho‖ ≤ ‖zStar‖ := by
  have hobj := tikhonov_obj_le hmin hzStar
  have hsq : ‖zRho‖ ^ 2 ≤ ‖zStar‖ ^ 2 :=
    le_of_mul_le_mul_left (by linarith) (by positivity : 0 < ρ / 2)
  nlinarith [norm_nonneg zRho, norm_nonneg zStar]

/-- If `C` is closed and `ψ` is continuous on `C`, then `{z ∈ C | IsMinOn ψ C z}` is closed. -/
theorem isClosed_setOf_isMinOn {C : Set H} (hC : IsClosed C) {ψ : H → ℝ}
    (hψ : ContinuousOn ψ C) : IsClosed {z ∈ C | IsMinOn ψ C z} := by
  let S : Set ↥C := ⋂ u : ↥C, {z : ↥C | ψ z.val ≤ ψ u.val}
  have hS_closed : IsClosed S := isClosed_iInter fun u ↦
    isClosed_le (continuousOn_iff_continuous_domRestrict.mp hψ) continuous_const
  have hS_img : Subtype.val '' S = {z ∈ C | IsMinOn ψ C z} := by
    ext x
    simp only [S, mem_image, mem_iInter, mem_ofPred_eq, IsMinOn, IsMinFilter,
      eventually_principal, Subtype.exists]
    exact ⟨fun ⟨w, hw, hf, hwx⟩ ↦ hwx ▸ ⟨hw, fun u hu ↦ hf ⟨u, hu⟩⟩,
      fun ⟨hxC, hmin⟩ ↦ ⟨x, hxC, fun u ↦ hmin u.val u.property, rfl⟩⟩
  rw [← hS_img]; exact (Topology.IsClosedEmbedding.subtypeVal hC).isClosedMap S hS_closed

end NormedDefs

section ConvexSetMin
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- If `ψ` is convex on `C`, then `{z ∈ C | IsMinOn ψ C z}` is convex. -/
theorem convex_setOf_isMinOn {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ) :
    Convex ℝ {z ∈ C | IsMinOn ψ C z} := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦
  ⟨hψ.1 hz₁.1 hz₂.1 ha hb hab, fun u hu ↦ by
    calc ψ (a • z₁ + b • z₂) ≤ a * ψ z₁ + b * ψ z₂ := hψ.2 hz₁.1 hz₂.1 ha hb hab
      _ ≤ a * ψ u + b * ψ u := add_le_add (mul_le_mul_of_nonneg_left (hz₁.2 hu) ha)
          (mul_le_mul_of_nonneg_left (hz₂.2 hu) hb)
      _ = ψ u := by rw [← add_mul, hab, one_mul]⟩

end ConvexSetMin

section ProximalAndTikhonov
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma prox_quad_polarization {γ : ℝ} (hγ : γ ≠ 0) (y zPlus u : H) :
    (1 / (2 * γ)) * ‖zPlus - y‖ ^ 2 + (1 / (2 * γ)) * ‖u - zPlus‖ ^ 2 -
        (1 / (2 * γ)) * ‖u - y‖ ^ 2 = (1 / γ) * inner ℝ (y - zPlus) (u - zPlus) := by
  rw [show u - y = (u - zPlus) + (zPlus - y) by abel, norm_add_sq_real,
    show zPlus - y = -(y - zPlus) by abel, inner_neg_right, real_inner_comm (u - zPlus) (y - zPlus),
    norm_neg]
  field_simp [hγ]; ring

/-- Equivalence between the three-point proximal descent inequality and the nonsmooth proximal
variational inequality at `zPlus` for any `γ ≠ 0`. -/
theorem prox_three_point_iff_inner_le {ψ : H → ℝ} {γ : ℝ} (hγ : γ ≠ 0) {y zPlus u : H} :
    ψ zPlus + (1 / (2 * γ)) * ‖zPlus - y‖ ^ 2 + (1 / (2 * γ)) * ‖u - zPlus‖ ^ 2 ≤
        ψ u + (1 / (2 * γ)) * ‖u - y‖ ^ 2 ↔
      ψ zPlus + (1 / γ) * inner ℝ (y - zPlus) (u - zPlus) ≤ ψ u := by
  have hpol := prox_quad_polarization hγ y zPlus u; constructor <;> intro h <;> linarith

/-- Nonsmooth proximal variational inequality for any minimizer `zPlus ∈ C` of
`z ↦ ψ z + (1 / (2 * γ)) * ‖z - y‖ ^ 2` when `ψ` is convex on `C` and `0 < γ`. -/
theorem isMinOn_prox_inner_le {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ) {γ : ℝ} (hγ : 0 < γ)
    {y zPlus : H} (hzPlus : zPlus ∈ C)
    (hmin : IsMinOn (fun z ↦ ψ z + (1 / (2 * γ)) * ‖z - y‖ ^ 2) C zPlus) {u : H} (hu : u ∈ C) :
    ψ zPlus + (1 / γ) * inner ℝ (y - zPlus) (u - zPlus) ≤ ψ u := by
  set A := ψ u - ψ zPlus + (1 / γ) * inner ℝ (zPlus - y) (u - zPlus)
  set B := (1 / (2 * γ)) * ‖u - zPlus‖ ^ 2
  have hline : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ A + t * B := fun t ht0 ht1 ↦ by
    let zt : H := (1 - t) • zPlus + t • u
    have hψ_zt : ψ zt ≤ (1 - t) * ψ zPlus + t * ψ u :=
      hψ.2 hzPlus hu (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hopt : ψ zPlus + (1 / (2 * γ)) * ‖zPlus - y‖ ^ 2 ≤ ψ zt + (1 / (2 * γ)) * ‖zt - y‖ ^ 2 :=
      hmin (hψ.1 hzPlus hu (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t))
    have hnorm : ‖zt - y‖ ^ 2 =
        ‖zPlus - y‖ ^ 2 + 2 * t * inner ℝ (zPlus - y) (u - zPlus) + t ^ 2 * ‖u - zPlus‖ ^ 2 := by
      rw [show zt - y = (zPlus - y) + t • (u - zPlus) by dsimp [zt]; module, norm_add_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]; ring
    have hexp : (1 - t) * ψ zPlus + t * ψ u + (1 / (2 * γ)) *
          (‖zPlus - y‖ ^ 2 + 2 * t * inner ℝ (zPlus - y) (u - zPlus) + t ^ 2 * ‖u - zPlus‖ ^ 2) -
        (ψ zPlus + (1 / (2 * γ)) * ‖zPlus - y‖ ^ 2) = t * (A + t * B) := by
      dsimp only [A, B]; field_simp [hγ.ne']; ring
    rw [hnorm] at hopt; exact (mul_nonneg_iff_of_pos_left ht0).mp (by linarith)
  have hB_nonneg : 0 ≤ B := by positivity
  have hA_nonneg : 0 ≤ A := by
    by_contra hlt; push Not at hlt
    let t := min (1 / 2 : ℝ) ((-A) / (2 * (B + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hlt) (by positivity))
    have hne : B + 1 ≠ 0 := by positivity
    have htB : t * B ≤ -A / 2 := by
      calc t * B ≤ t * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ ≤ ((-A) / (2 * (B + 1))) * (B + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = -A / 2 := by field_simp [hne]
    linarith [hline t ht0 (lt_of_le_of_lt (min_le_left _ _) (by norm_num))]
  dsimp only [A] at hA_nonneg
  rw [show zPlus - y = -(y - zPlus) by abel, inner_neg_left] at hA_nonneg; linarith

/-- Three-point proximal descent inequality for any minimizer `zPlus ∈ C` of
`z ↦ ψ z + (1 / (2 * γ)) * ‖z - y‖ ^ 2` when `ψ` is convex on `C` and `0 < γ`. -/
theorem isMinOn_prox_three_point {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ) {γ : ℝ} (hγ : 0 < γ)
    {y zPlus : H} (hzPlus : zPlus ∈ C)
    (hmin : IsMinOn (fun z ↦ ψ z + (1 / (2 * γ)) * ‖z - y‖ ^ 2) C zPlus) {u : H} (hu : u ∈ C) :
    ψ zPlus + (1 / (2 * γ)) * ‖zPlus - y‖ ^ 2 + (1 / (2 * γ)) * ‖u - zPlus‖ ^ 2 ≤
      ψ u + (1 / (2 * γ)) * ‖u - y‖ ^ 2 :=
  (prox_three_point_iff_inner_le hγ.ne').mpr (isMinOn_prox_inner_le hψ hγ hzPlus hmin hu)

/-- Equivalence between constrained proximal optimality on `C` and the nonsmooth proximal
variational inequality when `ψ` is convex on `C` and `0 < γ`. -/
theorem isMinOn_prox_iff_inner_le {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ) {γ : ℝ} (hγ : 0 < γ)
    {y zPlus : H} (hzPlus : zPlus ∈ C) :
    IsMinOn (fun z ↦ ψ z + (1 / (2 * γ)) * ‖z - y‖ ^ 2) C zPlus ↔
      ∀ u ∈ C, ψ zPlus + (1 / γ) * inner ℝ (y - zPlus) (u - zPlus) ≤ ψ u := by
  refine ⟨fun hmin u hu ↦ isMinOn_prox_inner_le hψ hγ hzPlus hmin hu, fun hvi u hu ↦ ?_⟩
  change ψ zPlus + (1 / (2 * γ)) * ‖zPlus - y‖ ^ 2 ≤ ψ u + (1 / (2 * γ)) * ‖u - y‖ ^ 2
  have hnonneg : 0 ≤ (1 / (2 * γ)) * ‖u - zPlus‖ ^ 2 := by positivity
  linarith [(prox_three_point_iff_inner_le hγ.ne').mpr (hvi u hu)]

/-- Uniqueness of set-constrained proximal minimizers for convex `ψ` on `C` and `0 < γ`. -/
theorem eq_of_isMinOn_prox {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ) {γ : ℝ} (hγ : 0 < γ)
    {y z₁ z₂ : H} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hmin₁ : IsMinOn (fun z ↦ ψ z + (1 / (2 * γ)) * ‖z - y‖ ^ 2) C z₁)
    (hmin₂ : IsMinOn (fun z ↦ ψ z + (1 / (2 * γ)) * ‖z - y‖ ^ 2) C z₂) : z₁ = z₂ := by
  have h3 := isMinOn_prox_three_point hψ hγ hz₁ hmin₁ hz₂
  have hle : ψ z₂ + (1 / (2 * γ)) * ‖z₂ - y‖ ^ 2 ≤ ψ z₁ + (1 / (2 * γ)) * ‖z₁ - y‖ ^ 2 :=
    hmin₂ hz₁
  have hsq : ‖z₂ - z₁‖ ^ 2 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith) (by positivity : 0 < 1 / (2 * γ))) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm

/-- Every function `ψ` bounded from below on `C` admits an affine lower bound on `C`. -/
theorem exists_affine_lower_bound_of_bddBelow {C : Set H} {ψ : H → ℝ}
    (hbdd : BddBelow (ψ '' C)) : ∃ a : H, ∃ c₀ : ℝ, ∀ z ∈ C, inner ℝ a z + c₀ ≤ ψ z := by
  rcases hbdd with ⟨c₀, hc₀⟩; exact ⟨0, c₀, fun z hz ↦ by simpa using hc₀ (mem_image_of_mem ψ hz)⟩

/-- Finite-dimensional existence and uniqueness of the set-constrained proximal minimizer whenever
`C` is closed, convex, and nonempty, `ψ` is continuous and convex on `C` with an affine lower
bound, and `0 < γ`. -/
theorem existsUnique_isMinOn_prox_of_affine_lower_bound [FiniteDimensional ℝ H] {C : Set H}
    (hC_closed : IsClosed C) (hC_ne : C.Nonempty) {ψ : H → ℝ}
    (hψ_cont : ContinuousOn ψ C) (hψ_conv : ConvexOn ℝ C ψ)
    (h_aff : ∃ a : H, ∃ c₀ : ℝ, ∀ z ∈ C, inner ℝ a z + c₀ ≤ ψ z) {γ : ℝ} (hγ : 0 < γ)
    (y : H) : ∃! z, z ∈ C ∧ IsMinOn (fun w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2) C z := by
  rcases hC_ne with ⟨z₀, hz₀⟩; rcases h_aff with ⟨a, c₀, hlb⟩
  let Φ : H → ℝ := fun w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2
  have hcoerc : ∀ w ∈ C,
      (1 / (4 * γ)) * ‖w - y‖ ^ 2 - γ * ‖a‖ ^ 2 + inner ℝ a y + c₀ ≤ Φ w := fun w hw ↦ by
    have ha_split : inner ℝ a w = inner ℝ a (w - y) + inner ℝ a y := by
      rw [← inner_add_right, sub_add_cancel]
    have hcs : -‖a‖ * ‖w - y‖ ≤ inner ℝ a (w - y) := by
      linarith [abs_real_inner_le_norm a (w - y), neg_abs_le (inner ℝ a (w - y))]
    have hsq_nonneg : 0 ≤ (1 / (4 * γ)) * (‖w - y‖ - 2 * γ * ‖a‖) ^ 2 := by positivity
    have hident : (1 / (2 * γ)) * ‖w - y‖ ^ 2 - ‖a‖ * ‖w - y‖ = (1 / (4 * γ)) * ‖w - y‖ ^ 2 +
        (1 / (4 * γ)) * (‖w - y‖ - 2 * γ * ‖a‖) ^ 2 - γ * ‖a‖ ^ 2 := by field_simp [hγ.ne']; ring
    dsimp only [Φ]; linarith [hlb w hw]
  let M : ℝ := Φ z₀ + γ * ‖a‖ ^ 2 - inner ℝ a y - c₀
  let R : ℝ := max ‖z₀ - y‖ (Real.sqrt (max 0 (4 * γ * M)) + 1)
  have hz₀_K : z₀ ∈ C ∩ Metric.closedBall y R :=
    ⟨hz₀, by simp [Metric.mem_closedBall, dist_eq_norm, R]⟩
  have hΦ_cont : ContinuousOn Φ (C ∩ Metric.closedBall y R) :=
    (hψ_cont.mono inter_subset_left).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
  obtain ⟨zPlus, hzPlus_K, hmin_K⟩ :=
    ((isCompact_closedBall y R).inter_left hC_closed).exists_isMinOn ⟨z₀, hz₀_K⟩ hΦ_cont
  have hzPlus_le_z₀ : Φ zPlus ≤ Φ z₀ := hmin_K hz₀_K
  have hmin_C : IsMinOn Φ C zPlus := fun w hw ↦ by
    by_cases hwR : ‖w - y‖ ≤ R
    · exact hmin_K ⟨hw, by simpa [Metric.mem_closedBall, dist_eq_norm] using hwR⟩
    · push Not at hwR
      have hsqrt_lt : Real.sqrt (max 0 (4 * γ * M)) + 1 < ‖w - y‖ :=
        lt_of_le_of_lt (le_max_right _ _) hwR
      have h1 : (Real.sqrt (max 0 (4 * γ * M)) + 1) ^ 2 < ‖w - y‖ ^ 2 :=
        pow_lt_pow_left₀ hsqrt_lt (by positivity) (by norm_num)
      have h2 : max 0 (4 * γ * M) = (Real.sqrt (max 0 (4 * γ * M))) ^ 2 :=
        (Real.sq_sqrt (le_max_left 0 _)).symm
      have h4γM : 4 * γ * M < ‖w - y‖ ^ 2 :=
        lt_of_le_of_lt (le_max_right 0 _) (by nlinarith [Real.sqrt_nonneg (max 0 (4 * γ * M))])
      have hM_lt : M < (1 / (4 * γ)) * ‖w - y‖ ^ 2 := by
        rw [one_div, inv_mul_eq_div]
        exact (lt_div_iff₀ (by positivity : 0 < 4 * γ)).mpr (by linarith)
      dsimp only [M] at hM_lt; change Φ zPlus ≤ Φ w; linarith [hcoerc w hw]
  exact ⟨zPlus, ⟨hzPlus_K.1, hmin_C⟩, fun w ⟨hwC, hwMin⟩ ↦
    eq_of_isMinOn_prox hψ_conv hγ hwC hzPlus_K.1 hwMin hmin_C⟩

/-- Finite-dimensional existence and uniqueness of the proximal minimizer under `BddBelow`. -/
theorem existsUnique_isMinOn_prox_of_bddBelow [FiniteDimensional ℝ H] {C : Set H}
    (hC_closed : IsClosed C) (hC_ne : C.Nonempty) {ψ : H → ℝ} (hψ_cont : ContinuousOn ψ C)
    (hψ_conv : ConvexOn ℝ C ψ) (hbdd : BddBelow (ψ '' C)) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    ∃! z, z ∈ C ∧ IsMinOn (fun w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2) C z :=
  existsUnique_isMinOn_prox_of_affine_lower_bound hC_closed hC_ne hψ_cont hψ_conv
    (exists_affine_lower_bound_of_bddBelow hbdd) hγ y

/-- Three-point proximal descent inequality for `proxSetStep C ψ γ y`. -/
theorem proxSetStep_three_point {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ) {γ : ℝ} (hγ : 0 < γ)
    {y : H} (hex : ∃ z ∈ C, IsMinOn (fun w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2) C z) {u : H}
    (hu : u ∈ C) :
    ψ (proxSetStep C ψ γ y) + (1 / (2 * γ)) * ‖proxSetStep C ψ γ y - y‖ ^ 2 +
        (1 / (2 * γ)) * ‖u - proxSetStep C ψ γ y‖ ^ 2 ≤ ψ u + (1 / (2 * γ)) * ‖u - y‖ ^ 2 :=
  isMinOn_prox_three_point hψ hγ (proxSetStep_mem hex) (isMinOn_proxSetStep hex) hu

/-- Nonsmooth proximal variational inequality for `proxSetStep C ψ γ y`. -/
theorem proxSetStep_inner_le {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ) {γ : ℝ} (hγ : 0 < γ)
    {y : H} (hex : ∃ z ∈ C, IsMinOn (fun w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2) C z) {u : H}
    (hu : u ∈ C) :
    ψ (proxSetStep C ψ γ y) +
      (1 / γ) * inner ℝ (y - proxSetStep C ψ γ y) (u - proxSetStep C ψ γ y) ≤ ψ u :=
  isMinOn_prox_inner_le hψ hγ (proxSetStep_mem hex) (isMinOn_proxSetStep hex) hu

/-- Any constrained proximal minimizer `z ∈ C` equals `proxSetStep C ψ γ y` when `0 < γ`. -/
theorem eq_proxSetStep_of_isMinOn {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ) {γ : ℝ}
    (hγ : 0 < γ) {y z : H} (hz : z ∈ C)
    (hmin : IsMinOn (fun w ↦ ψ w + (1 / (2 * γ)) * ‖w - y‖ ^ 2) C z) : z = proxSetStep C ψ γ y :=
  eq_of_isMinOn_prox hψ hγ hz (proxSetStep_mem ⟨z, hz, hmin⟩) hmin
    (isMinOn_proxSetStep ⟨z, hz, hmin⟩)

/-- Unique characterization of `tikhonovRegPoint C ψ ρ` from `IsMinOn` on `C` for `0 < ρ`. -/
theorem eq_tikhonovRegPoint_of_isMinOn {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ) {ρ : ℝ}
    (hρ : 0 < ρ) {zRho : H} (hzRho : zRho ∈ C)
    (hmin : IsMinOn (fun z ↦ ψ z + (ρ / 2) * ‖z‖ ^ 2) C zRho) : zRho = tikhonovRegPoint C ψ ρ :=
  eq_proxSetStep_of_isMinOn hψ (one_div_pos.mpr hρ) hzRho (isMinOn_tikhonov_iff_prox.mpr hmin)

private lemma norm_sq_hilbertProjection_zero_add_le {S : Set H} (hne : S.Nonempty)
    (hcomp : IsComplete S) (hconv : Convex ℝ S) {z : H} (hz : z ∈ S) :
    ‖GameTheory.hilbertProjection S hne hcomp hconv 0‖ ^ 2 +
        ‖z - GameTheory.hilbertProjection S hne hcomp hconv 0‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  set zMin := GameTheory.hilbertProjection S hne hcomp hconv 0
  have hinner := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv 0 hz
  rw [zero_sub, inner_neg_left, neg_nonpos] at hinner
  have hexp : ‖z‖ ^ 2 = ‖zMin‖ ^ 2 + 2 * inner ℝ zMin (z - zMin) + ‖z - zMin‖ ^ 2 := by
    conv_lhs => rw [show z = zMin + (z - zMin) by abel]
    exact norm_add_sq_real zMin (z - zMin)
  linarith

/-- Minimum-Euclidean-norm bound `‖zMin‖ ≤ ‖z‖` for every `z ∈ S`. -/
theorem norm_hilbertProjection_zero_le {S : Set H} (hne : S.Nonempty) (hcomp : IsComplete S)
    (hconv : Convex ℝ S) {z : H} (hz : z ∈ S) :
    ‖GameTheory.hilbertProjection S hne hcomp hconv 0‖ ≤ ‖z‖ := by
  have hsq := norm_sq_hilbertProjection_zero_add_le hne hcomp hconv hz
  have hnonneg : 0 ≤ ‖z - GameTheory.hilbertProjection S hne hcomp hconv 0‖ ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (GameTheory.hilbertProjection S hne hcomp hconv 0), norm_nonneg z]

/-- Strict minimum-norm bound `‖zMin‖ < ‖z‖` for every `z ∈ S` distinct from `zMin`. -/
theorem norm_hilbertProjection_zero_lt_of_ne {S : Set H} (hne : S.Nonempty) (hcomp : IsComplete S)
    (hconv : Convex ℝ S) {z : H} (hz : z ∈ S)
    (hne_z : z ≠ GameTheory.hilbertProjection S hne hcomp hconv 0) :
    ‖GameTheory.hilbertProjection S hne hcomp hconv 0‖ < ‖z‖ := by
  have hsq := norm_sq_hilbertProjection_zero_add_le hne hcomp hconv hz
  have hpos : 0 < ‖z - GameTheory.hilbertProjection S hne hcomp hconv 0‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr hne_z)
  nlinarith [norm_nonneg (GameTheory.hilbertProjection S hne hcomp hconv 0), norm_nonneg z]

/-- Finite-dimensional membership, optimality, norm, and suboptimality bounds for
`tikhonovRegPoint C ψ ρ` relative to any constrained minimizer `zStar`. -/
theorem tikhonovRegPoint_mem_and_bounds [FiniteDimensional ℝ H] {C : Set H} (hC_closed : IsClosed C)
    {ψ : H → ℝ} (hψ_cont : ContinuousOn ψ C) (hψ_conv : ConvexOn ℝ C ψ) {zStar : H}
    (hzStar : zStar ∈ {z ∈ C | IsMinOn ψ C z}) {ρ : ℝ} (hρ : 0 < ρ) :
    tikhonovRegPoint C ψ ρ ∈ C ∧
      IsMinOn (fun z ↦ ψ z + (ρ / 2) * ‖z‖ ^ 2) C (tikhonovRegPoint C ψ ρ) ∧
      ‖tikhonovRegPoint C ψ ρ‖ ≤ ‖zStar‖ ∧ 0 ≤ ψ (tikhonovRegPoint C ψ ρ) - ψ zStar ∧
      ψ (tikhonovRegPoint C ψ ρ) - ψ zStar ≤ (ρ / 2) * ‖zStar‖ ^ 2 := by
  have hbdd : BddBelow (ψ '' C) := ⟨ψ zStar, by rintro _ ⟨w, hw, rfl⟩; exact hzStar.2 hw⟩
  obtain ⟨z, ⟨hzC, hzMin⟩, -⟩ := existsUnique_isMinOn_prox_of_bddBelow hC_closed ⟨zStar, hzStar.1⟩
    hψ_cont hψ_conv hbdd (one_div_pos.mpr hρ) 0
  have hmem : tikhonovRegPoint C ψ ρ ∈ C := proxSetStep_mem ⟨z, hzC, hzMin⟩
  have hmin : IsMinOn (fun u ↦ ψ u + (ρ / 2) * ‖u‖ ^ 2) C (tikhonovRegPoint C ψ ρ) :=
    isMinOn_tikhonov_iff_prox.mp (isMinOn_proxSetStep ⟨z, hzC, hzMin⟩)
  exact ⟨hmem, hmin, tikhonov_norm_le hρ hmin hzStar.1 (hzStar.2 hmem),
    sub_nonneg.mpr (hzStar.2 hmem), tikhonov_sub_le hρ hmin hzStar.1⟩

/-- **Tikhonov Minimum-Norm Selection Theorem**: on a finite-dimensional real inner product space
`H`, if `C` is closed and convex, `ψ` is continuous and convex on `C`, and
`SStar = {z ∈ C | IsMinOn ψ C z}` is nonempty, then `tikhonovRegPoint C ψ ρ` converges as `ρ → 0⁺`
to `GameTheory.hilbertProjection SStar hneS _ _ 0`. -/
theorem tendsto_tikhonovRegPoint_minNorm [FiniteDimensional ℝ H] {C : Set H}
    (hC_closed : IsClosed C) {ψ : H → ℝ} (hψ_cont : ContinuousOn ψ C) (hψ_conv : ConvexOn ℝ C ψ)
    (hneS : {z ∈ C | IsMinOn ψ C z}.Nonempty) :
    Filter.Tendsto (tikhonovRegPoint C ψ) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (GameTheory.hilbertProjection {z ∈ C | IsMinOn ψ C z} hneS
        (isClosed_setOf_isMinOn hC_closed hψ_cont).isComplete
        (convex_setOf_isMinOn hψ_conv) 0)) := by
  set SStar := {z ∈ C | IsMinOn ψ C z}
  have hS_closed : IsClosed SStar := isClosed_setOf_isMinOn hC_closed hψ_cont
  have hS_conv : Convex ℝ SStar := convex_setOf_isMinOn hψ_conv
  set zMin := GameTheory.hilbertProjection SStar hneS hS_closed.isComplete hS_conv 0
  have hzMin_S : zMin ∈ SStar :=
    GameTheory.hilbertProjection_mem SStar hneS hS_closed.isComplete hS_conv 0
  by_contra hnot; rw [Metric.tendsto_nhdsWithin_nhds] at hnot; push Not at hnot
  rcases hnot with ⟨ε, hε, hbad⟩
  have hex_seq : ∀ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / ((n : ℝ) + 1) ∧
      ε ≤ dist (tikhonovRegPoint C ψ ρ) zMin := fun n ↦ by
    obtain ⟨ρ, hρ_pos, hρ_dist, hε_le⟩ := hbad (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    exact ⟨ρ, hρ_pos, by simpa [Real.dist_eq, abs_of_pos hρ_pos] using hρ_dist, hε_le⟩
  choose ρ hρ_pos hρ_lt hε_dist using hex_seq
  let x : ℕ → H := fun n ↦ tikhonovRegPoint C ψ (ρ n)
  have hx_K : ∀ n, x n ∈ C ∩ Metric.closedBall 0 ‖zMin‖ := fun n ↦ by
    have hb := tikhonovRegPoint_mem_and_bounds hC_closed hψ_cont hψ_conv hzMin_S (hρ_pos n)
    exact ⟨hb.1, by simpa [Metric.mem_closedBall, dist_eq_norm] using hb.2.2.1⟩
  obtain ⟨zHat, hzHat_K, φ, hφ_mono, hφ_tendsto⟩ :=
    ((isCompact_closedBall (0 : H) ‖zMin‖).inter_left hC_closed).tendsto_subseq hx_K
  have hρ_tendsto : Filter.Tendsto (fun k ↦ ρ (φ k)) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hρ_pos (φ k)).le) (fun k ↦ (hρ_lt (φ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have hψ_lim : Filter.Tendsto (fun k ↦ ψ (x (φ k))) Filter.atTop (𝓝 (ψ zHat)) :=
    (hψ_cont zHat hzHat_K.1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hφ_tendsto, Eventually.of_forall fun k ↦ (hx_K (φ k)).1⟩)
  have hupper_lim : Filter.Tendsto (fun k ↦ ψ zMin + (ρ (φ k) / 2) * ‖zMin‖ ^ 2)
      Filter.atTop (𝓝 (ψ zMin)) := by
    have h0 : Filter.Tendsto (fun k ↦ (ρ (φ k) / 2) * ‖zMin‖ ^ 2) Filter.atTop (𝓝 0) := by
      simpa using (hρ_tendsto.div_const 2).mul_const (‖zMin‖ ^ 2)
    simpa using tendsto_const_nhds.add h0
  have hψ_zHat_le : ψ zHat ≤ ψ zMin := le_of_tendsto_of_tendsto' hψ_lim hupper_lim fun k ↦ by
    linarith [(tikhonovRegPoint_mem_and_bounds hC_closed hψ_cont hψ_conv hzMin_S
      (hρ_pos (φ k))).2.2.2.2]
  have hzHat_S : zHat ∈ SStar := ⟨hzHat_K.1, fun u hu ↦ le_trans hψ_zHat_le (hzMin_S.2 hu)⟩
  have hzHat_norm : ‖zHat‖ ≤ ‖zMin‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hzHat_K.2
  have hzHat_eq : zHat = zMin := by
    by_contra hne
    linarith [norm_hilbertProjection_zero_lt_of_ne hneS hS_closed.isComplete hS_conv hzHat_S hne]
  subst hzHat_eq
  have hdist_zero : Filter.Tendsto (fun k ↦ dist (x (φ k)) zMin) Filter.atTop (𝓝 0) := by
    simpa [dist_self] using hφ_tendsto.dist (tendsto_const_nhds (x := zMin))
  linarith [ge_of_tendsto' hdist_zero fun k ↦ hε_dist (φ k)]

end ProximalAndTikhonov

section GulerParameters

/-- Single-step Güler extrapolation update solving
`θNext ^ 2 / γNext = (1 - θNext) * (θPrev ^ 2 / γPrev)` on `(0, 1)`. -/
noncomputable def gulerThetaStep (γPrev θPrev γNext : ℝ) : ℝ :=
  let c := γNext * (θPrev ^ 2 / γPrev); (-c + Real.sqrt (c ^ 2 + 4 * c)) / 2

theorem gulerThetaStep_def (γPrev θPrev γNext : ℝ) :
    gulerThetaStep γPrev θPrev γNext =
      let c := γNext * (θPrev ^ 2 / γPrev); (-c + Real.sqrt (c ^ 2 + 4 * c)) / 2 := by rfl

/-- Strict positivity `0 < gulerThetaStep γPrev θPrev γNext` for positive inputs. -/
theorem gulerThetaStep_pos {γPrev θPrev γNext : ℝ} (hγPrev : 0 < γPrev) (hθPrev : 0 < θPrev)
    (hγNext : 0 < γNext) : 0 < gulerThetaStep γPrev θPrev γNext := by
  rw [gulerThetaStep_def]; dsimp only; set c := γNext * (θPrev ^ 2 / γPrev)
  have hc : 0 < c := by positivity
  linarith [calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc.le).symm
    _ < Real.sqrt (c ^ 2 + 4 * c) := Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)]

/-- Strict upper bound `gulerThetaStep γPrev θPrev γNext < 1` for positive inputs. -/
theorem gulerThetaStep_lt_one {γPrev θPrev γNext : ℝ} (hγPrev : 0 < γPrev) (hθPrev : 0 < θPrev)
    (hγNext : 0 < γNext) : gulerThetaStep γPrev θPrev γNext < 1 := by
  rw [gulerThetaStep_def]; dsimp only; set c := γNext * (θPrev ^ 2 / γPrev)
  have hc : 0 < c := by positivity
  linarith [calc Real.sqrt (c ^ 2 + 4 * c)
      < Real.sqrt ((c + 2) ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    _ = c + 2 := Real.sqrt_sq (by linarith)]

/-- Exact quadratic identity `(gulerThetaStep γPrev θPrev γNext) ^ 2 / γNext =
(1 - gulerThetaStep γPrev θPrev γNext) * (θPrev ^ 2 / γPrev)` for positive inputs. -/
theorem gulerThetaStep_sq_div {γPrev θPrev γNext : ℝ} (hγPrev : 0 < γPrev) (hθPrev : 0 < θPrev)
    (hγNext : 0 < γNext) :
    (gulerThetaStep γPrev θPrev γNext) ^ 2 / γNext =
      (1 - gulerThetaStep γPrev θPrev γNext) * (θPrev ^ 2 / γPrev) := by
  set θ := gulerThetaStep γPrev θPrev γNext; set c := γNext * (θPrev ^ 2 / γPrev)
  have hc : 0 < c := by positivity
  have h2θ : 2 * θ + c = Real.sqrt (c ^ 2 + 4 * c) := by
    dsimp only [θ, c]; rw [gulerThetaStep_def]; ring
  have hsq : (2 * θ + c) ^ 2 = c ^ 2 + 4 * c := by rw [h2θ, Real.sq_sqrt (by positivity)]
  have hquad : θ ^ 2 = (1 - θ) * c := by linear_combination hsq / 4
  rw [div_eq_iff hγNext.ne', hquad]; dsimp only [c]; ring

/-- Constant-step formula `gulerThetaStep γ θPrev γ =
θPrev * (Real.sqrt (θPrev ^ 2 + 4) - θPrev) / 2` for `0 < γ` and `0 < θPrev`. -/
theorem gulerThetaStep_const {γ θPrev : ℝ} (hγ : 0 < γ) (hθPrev : 0 < θPrev) :
    gulerThetaStep γ θPrev γ = θPrev * (Real.sqrt (θPrev ^ 2 + 4) - θPrev) / 2 := by
  rw [gulerThetaStep_def]; dsimp only
  rw [mul_div_cancel₀ _ hγ.ne',
    show (θPrev ^ 2) ^ 2 + 4 * θPrev ^ 2 = θPrev ^ 2 * (θPrev ^ 2 + 4) by ring,
    Real.sqrt_mul (sq_nonneg θPrev), Real.sqrt_sq hθPrev.le]; ring

/-- Canonical Güler extrapolation sequence initialized at `1` and updated via `gulerThetaStep`. -/
noncomputable def gulerThetaSeq (γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => gulerThetaStep (γ k) (gulerThetaSeq γ k) (γ (k + 1))

theorem gulerThetaSeq_def (γ : ℕ → ℝ) : ∀ k : ℕ, gulerThetaSeq γ k =
    match k with | 0 => 1 | m + 1 => gulerThetaStep (γ m) (gulerThetaSeq γ m) (γ (m + 1)) := by
  intro k; cases k <;> rfl

@[simp, grind =] theorem gulerThetaSeq_zero (γ : ℕ → ℝ) : gulerThetaSeq γ 0 = 1 := by rfl

@[simp, grind =] theorem gulerThetaSeq_succ (γ : ℕ → ℝ) (k : ℕ) :
    gulerThetaSeq γ (k + 1) = gulerThetaStep (γ k) (gulerThetaSeq γ k) (γ (k + 1)) := by rfl

/-- Strict positivity `0 < gulerThetaSeq γ k` when `∀ j, 0 < γ j`. -/
theorem gulerThetaSeq_pos {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (k : ℕ) : 0 < gulerThetaSeq γ k := by
  induction k with | zero => simp | succ k ih => exact gulerThetaStep_pos (hγ k) ih (hγ (k + 1))

/-- Strict upper bound `gulerThetaSeq γ k < 1` for every `k ≥ 1` when `∀ j, 0 < γ j`. -/
theorem gulerThetaSeq_lt_one_of_one_le {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {k : ℕ} (hk : 1 ≤ k) :
    gulerThetaSeq γ k < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact gulerThetaStep_lt_one (hγ m) (gulerThetaSeq_pos hγ m) (hγ (m + 1))

/-- Upper bound `gulerThetaSeq γ k ≤ 1` for all `k : ℕ` when `∀ j, 0 < γ j`. -/
theorem gulerThetaSeq_le_one {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (k : ℕ) : gulerThetaSeq γ k ≤ 1 := by
  rcases k with _ | m; · simp
  · exact (gulerThetaStep_lt_one (hγ m) (gulerThetaSeq_pos hγ m) (hγ (m + 1))).le

/-- Membership `gulerThetaSeq γ k ∈ Set.Ioc 0 1` for all `k : ℕ` when `∀ j, 0 < γ j`. -/
theorem gulerThetaSeq_mem_Ioc {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (k : ℕ) :
    gulerThetaSeq γ k ∈ Ioc 0 1 := ⟨gulerThetaSeq_pos hγ k, gulerThetaSeq_le_one hγ k⟩

/-- Exact recurrence `(gulerThetaSeq γ (k + 1)) ^ 2 / γ (k + 1) =
(1 - gulerThetaSeq γ (k + 1)) * ((gulerThetaSeq γ k) ^ 2 / γ k)`. -/
theorem gulerThetaSeq_sq_div_succ {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (k : ℕ) :
    (gulerThetaSeq γ (k + 1)) ^ 2 / γ (k + 1) =
      (1 - gulerThetaSeq γ (k + 1)) * ((gulerThetaSeq γ k) ^ 2 / γ k) :=
  gulerThetaStep_sq_div (hγ k) (gulerThetaSeq_pos hγ k) (hγ (k + 1))

/-- One-step growth `(1 / 2) * Real.sqrt (γ (j + 1)) ≤
Real.sqrt (γ (j + 1)) / gulerThetaSeq γ (j + 1) - Real.sqrt (γ j) / gulerThetaSeq γ j`. -/
theorem gulerInvRootStep {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (j : ℕ) :
    (1 / 2 : ℝ) * Real.sqrt (γ (j + 1)) ≤
      Real.sqrt (γ (j + 1)) / gulerThetaSeq γ (j + 1) -
        Real.sqrt (γ j) / gulerThetaSeq γ j := by
  set θ₀ := gulerThetaSeq γ j; set θ₁ := gulerThetaSeq γ (j + 1)
  set s₀ := Real.sqrt (γ j); set s₁ := Real.sqrt (γ (j + 1))
  have hθ₀ : 0 < θ₀ := gulerThetaSeq_pos hγ j; have hθ₁ : 0 < θ₁ := gulerThetaSeq_pos hγ (j + 1)
  set a₀ := s₀ / θ₀; set a₁ := s₁ / θ₁
  have ha₀ : 0 < a₀ := div_pos (Real.sqrt_pos.mpr (hγ j)) hθ₀
  have ha₁ : 0 < a₁ := div_pos (Real.sqrt_pos.mpr (hγ (j + 1))) hθ₁
  have hrec := gulerThetaSeq_sq_div_succ hγ j
  have ha_sq : a₀ ^ 2 = (1 - θ₁) * a₁ ^ 2 := by
    have hγ₀_ne : γ j ≠ 0 := (hγ j).ne'; have hγ₁_ne : γ (j + 1) ≠ 0 := (hγ (j + 1)).ne'
    dsimp only [a₀, a₁]
    rw [div_pow, div_pow, Real.sq_sqrt (hγ j).le, Real.sq_sqrt (hγ (j + 1)).le]
    have hmul : θ₁ ^ 2 * γ j = (1 - θ₁) * θ₀ ^ 2 * γ (j + 1) := by
      field_simp [hγ₀_ne, hγ₁_ne] at hrec ⊢; linarith
    field_simp [hθ₀.ne', hθ₁.ne']; linarith
  have ha_le : a₀ ≤ a₁ := by nlinarith [show a₀ ^ 2 ≤ a₁ ^ 2 by nlinarith [sq_nonneg a₁]]
  have hdiff : (a₁ - a₀) * (a₁ + a₀) = s₁ * a₁ := by
    calc (a₁ - a₀) * (a₁ + a₀) = a₁ ^ 2 - a₀ ^ 2 := by ring
      _ = (θ₁ * a₁) * a₁ := by linarith [ha_sq]
      _ = s₁ * a₁ := by rw [mul_div_cancel₀ s₁ hθ₁.ne']
  have h2 : s₁ * a₁ ≤ (a₁ - a₀) * (2 * a₁) := by
    rw [← hdiff]; exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ha_le)
  nlinarith

/-- Cumulative inverse-root growth `(1 / 2) * ∑ j ∈ Finset.range (k + 1), Real.sqrt (γ j) ≤
Real.sqrt (γ k) / gulerThetaSeq γ k`. -/
theorem gulerInvRoot_ge_half_sum {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (k : ℕ) :
    (1 / 2 : ℝ) * (∑ j ∈ Finset.range (k + 1), Real.sqrt (γ j)) ≤
      Real.sqrt (γ k) / gulerThetaSeq γ k := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, gulerThetaSeq_zero, div_one]
    linarith [Real.sqrt_pos.mpr (hγ 0)]
  | succ k ih => rw [Finset.sum_range_succ, mul_add]; linarith [gulerInvRootStep hγ k]

/-- Decay rate `(gulerThetaSeq γ k) ^ 2 / γ k ≤
4 / (∑ j ∈ Finset.range (k + 1), Real.sqrt (γ j)) ^ 2` for positive step sizes. -/
theorem gulerThetaSeq_sq_div_le_four_div_sum_sq {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (k : ℕ) :
    (gulerThetaSeq γ k) ^ 2 / γ k ≤ 4 / (∑ j ∈ Finset.range (k + 1), Real.sqrt (γ j)) ^ 2 := by
  set S := ∑ j ∈ Finset.range (k + 1), Real.sqrt (γ j)
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ Real.sqrt_pos.mpr (hγ j))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  have hsq : ((1 / 2 : ℝ) * S) ^ 2 ≤ (Real.sqrt (γ k) / gulerThetaSeq γ k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (gulerInvRoot_ge_half_sum hγ k) 2
  rw [div_pow, Real.sq_sqrt (hγ k).le] at hsq
  rw [div_le_div_iff₀ (hγ k) (sq_pos_of_pos hS_pos)]
  have hmul : (S ^ 2 / 4) * (gulerThetaSeq γ k) ^ 2 ≤ γ k :=
    (le_div_iff₀ (sq_pos_of_pos (gulerThetaSeq_pos hγ k))).mp (by linarith)
  linarith
end GulerParameters
section GulerTrajectoryDefs
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
/-- Trajectory predicate for Güler's accelerated proximal-point method on `(C, ψ)`. -/
def IsGulerProxSeq (C : Set H) (ψ : H → ℝ) (γ θ : ℕ → ℝ) (z y : ℕ → H) : Prop :=
  θ 0 = 1 ∧ (∀ k, 0 < γ k) ∧ (∀ k, θ k ∈ Ioc 0 1) ∧
    (∀ k, θ (k + 1) ^ 2 / γ (k + 1) ≤ (1 - θ (k + 1)) * (θ k ^ 2 / γ k)) ∧
    (z 1 ∈ C ∧ IsMinOn (fun w ↦ ψ w + (1 / (2 * γ 0)) * ‖w - z 0‖ ^ 2) C (z 1)) ∧
    ∀ k ≥ 1, y k = z k + (θ k * (1 / θ (k - 1) - 1)) • (z k - z (k - 1)) ∧
      z (k + 1) ∈ C ∧ IsMinOn (fun w ↦ ψ w + (1 / (2 * γ k)) * ‖w - y k‖ ^ 2) C (z (k + 1))

lemma isGulerProxSeq_def (C : Set H) (ψ : H → ℝ) (γ θ : ℕ → ℝ) (z y : ℕ → H) :
    IsGulerProxSeq C ψ γ θ z y = (θ 0 = 1 ∧ (∀ k, 0 < γ k) ∧ (∀ k, θ k ∈ Ioc 0 1) ∧
      (∀ k, θ (k + 1) ^ 2 / γ (k + 1) ≤ (1 - θ (k + 1)) * (θ k ^ 2 / γ k)) ∧
      (z 1 ∈ C ∧ IsMinOn (fun w ↦ ψ w + (1 / (2 * γ 0)) * ‖w - z 0‖ ^ 2) C (z 1)) ∧
      ∀ k ≥ 1, y k = z k + (θ k * (1 / θ (k - 1) - 1)) • (z k - z (k - 1)) ∧ z (k + 1) ∈ C ∧
        IsMinOn (fun w ↦ ψ w + (1 / (2 * γ k)) * ‖w - y k‖ ^ 2) C (z (k + 1))) := by rfl

@[simp, grind =] lemma isGulerProxSeq_iff {C : Set H} {ψ : H → ℝ} {γ θ : ℕ → ℝ} {z y : ℕ → H} :
    IsGulerProxSeq C ψ γ θ z y ↔ θ 0 = 1 ∧ (∀ k, 0 < γ k) ∧ (∀ k, θ k ∈ Ioc 0 1) ∧
      (∀ k, θ (k + 1) ^ 2 / γ (k + 1) ≤ (1 - θ (k + 1)) * (θ k ^ 2 / γ k)) ∧
      (z 1 ∈ C ∧ IsMinOn (fun w ↦ ψ w + (1 / (2 * γ 0)) * ‖w - z 0‖ ^ 2) C (z 1)) ∧
      ∀ k ≥ 1, y k = z k + (θ k * (1 / θ (k - 1) - 1)) • (z k - z (k - 1)) ∧ z (k + 1) ∈ C ∧
        IsMinOn (fun w ↦ ψ w + (1 / (2 * γ k)) * ‖w - y k‖ ^ 2) C (z (k + 1)) := by exact Iff.rfl

/-- Every iterate `z k` with `1 ≤ k` along an `IsGulerProxSeq` trajectory belongs to `C`. -/
theorem IsGulerProxSeq.mem_of_one_le {C : Set H} {ψ : H → ℝ} {γ θ : ℕ → ℝ} {z y : ℕ → H}
    (hg : IsGulerProxSeq C ψ γ θ z y) {k : ℕ} (hk : 1 ≤ k) : z k ∈ C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases m with _ | m; · exact hg.2.2.2.2.1.1
  · exact (hg.2.2.2.2.2 (m + 1) (Nat.succ_pos m)).2.1

/-- Constructive two-point state `(z_k, z_{k+1})` for Güler's accelerated proximal-point method. -/
noncomputable def gulerProxState (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H) : ℕ → H × H
  | 0 => (z₀, proxSetStep C ψ (γ 0) z₀)
  | k + 1 => let p := gulerProxState C ψ γ z₀ k
      (p.2, proxSetStep C ψ (γ (k + 1))
        (p.2 + (gulerThetaSeq γ (k + 1) * (1 / gulerThetaSeq γ k - 1)) • (p.2 - p.1)))

theorem gulerProxState_def (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H) :
    ∀ k : ℕ, gulerProxState C ψ γ z₀ k = match k with
      | 0 => (z₀, proxSetStep C ψ (γ 0) z₀)
      | m + 1 => let p := gulerProxState C ψ γ z₀ m
          (p.2, proxSetStep C ψ (γ (m + 1))
            (p.2 + (gulerThetaSeq γ (m + 1) * (1 / gulerThetaSeq γ m - 1)) • (p.2 - p.1))) := by
  intro k; cases k <;> rfl

@[simp, grind =] theorem gulerProxState_zero (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H) :
    gulerProxState C ψ γ z₀ 0 = (z₀, proxSetStep C ψ (γ 0) z₀) := by rfl

@[simp, grind =] theorem gulerProxState_succ (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H)
    (k : ℕ) : gulerProxState C ψ γ z₀ (k + 1) =
      ((gulerProxState C ψ γ z₀ k).2, proxSetStep C ψ (γ (k + 1))
        ((gulerProxState C ψ γ z₀ k).2 + (gulerThetaSeq γ (k + 1) * (1 / gulerThetaSeq γ k - 1)) •
          ((gulerProxState C ψ γ z₀ k).2 - (gulerProxState C ψ γ z₀ k).1))) := by rfl

/-- Constructive primal iterate sequence `z_k` of Güler's accelerated proximal-point method. -/
noncomputable def gulerProxSeq (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H) (k : ℕ) : H :=
  (gulerProxState C ψ γ z₀ k).1

theorem gulerProxSeq_def (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    gulerProxSeq C ψ γ z₀ k = (gulerProxState C ψ γ z₀ k).1 := by rfl

@[simp, grind =] theorem gulerProxSeq_zero (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H) :
    gulerProxSeq C ψ γ z₀ 0 = z₀ := by rfl

@[simp] theorem gulerProxState_snd (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    (gulerProxState C ψ γ z₀ k).2 = gulerProxSeq C ψ γ z₀ (k + 1) := by rfl

/-- Constructive extrapolated center sequence `y_k` associated with `gulerProxSeq`. -/
noncomputable def gulerProxExtrap (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H) : ℕ → H
  | 0 => z₀
  | k + 1 => gulerProxSeq C ψ γ z₀ (k + 1) +
      (gulerThetaSeq γ (k + 1) * (1 / gulerThetaSeq γ k - 1)) •
        (gulerProxSeq C ψ γ z₀ (k + 1) - gulerProxSeq C ψ γ z₀ k)

theorem gulerProxExtrap_def (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H) :
    ∀ k : ℕ, gulerProxExtrap C ψ γ z₀ k = match k with
      | 0 => z₀
      | m + 1 => gulerProxSeq C ψ γ z₀ (m + 1) +
          (gulerThetaSeq γ (m + 1) * (1 / gulerThetaSeq γ m - 1)) •
            (gulerProxSeq C ψ γ z₀ (m + 1) - gulerProxSeq C ψ γ z₀ m) := by
  intro k; cases k <;> rfl

@[simp, grind =] theorem gulerProxExtrap_zero (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H) :
    gulerProxExtrap C ψ γ z₀ 0 = z₀ := by rfl

@[simp, grind =] theorem gulerProxExtrap_succ (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H)
    (k : ℕ) : gulerProxExtrap C ψ γ z₀ (k + 1) = gulerProxSeq C ψ γ z₀ (k + 1) +
      (gulerThetaSeq γ (k + 1) * (1 / gulerThetaSeq γ k - 1)) •
        (gulerProxSeq C ψ γ z₀ (k + 1) - gulerProxSeq C ψ γ z₀ k) := by rfl

private theorem gulerProxSeq_succ_eq_proxSetStep (C : Set H) (ψ : H → ℝ) (γ : ℕ → ℝ) (z₀ : H)
    (k : ℕ) : gulerProxSeq C ψ γ z₀ (k + 1) = proxSetStep C ψ (γ k) (gulerProxExtrap C ψ γ z₀ k) :=
  by rcases k with _ | m <;> rfl

/-- Güler anchor sequence `v_0 = z_0`, `v_{k+1} = z_k + (1 / θ_k) • (z_{k+1} - z_k)`. -/
noncomputable def gulerAnchor (θ : ℕ → ℝ) (z : ℕ → H) : ℕ → H
  | 0 => z 0
  | k + 1 => z k + (1 / θ k) • (z (k + 1) - z k)

theorem gulerAnchor_def (θ : ℕ → ℝ) (z : ℕ → H) : ∀ k : ℕ, gulerAnchor θ z k =
    match k with | 0 => z 0 | m + 1 => z m + (1 / θ m) • (z (m + 1) - z m) := by
  intro k; cases k <;> rfl

@[simp, grind =] theorem gulerAnchor_zero (θ : ℕ → ℝ) (z : ℕ → H) :
    gulerAnchor θ z 0 = z 0 := by rfl

@[simp, grind =] theorem gulerAnchor_succ (θ : ℕ → ℝ) (z : ℕ → H) (k : ℕ) :
    gulerAnchor θ z (k + 1) = z k + (1 / θ k) • (z (k + 1) - z k) := by rfl

/-- When `θ 0 = 1`, the first anchor satisfies `gulerAnchor θ z 1 = z 1`. -/
theorem gulerAnchor_one {θ : ℕ → ℝ} (hθ₀ : θ 0 = 1) (z : ℕ → H) : gulerAnchor θ z 1 = z 1 := by
  rw [gulerAnchor_succ, hθ₀, div_one, one_smul, add_sub_cancel]

/-- Along any `IsGulerProxSeq`, `y k = (1 - θ k) • z k + θ k • gulerAnchor θ z k` for `k ≥ 1`. -/
theorem IsGulerProxSeq.extrap_eq_comb_anchor {C : Set H} {ψ : H → ℝ} {γ θ : ℕ → ℝ} {z y : ℕ → H}
    (hg : IsGulerProxSeq C ψ γ θ z y) {k : ℕ} (hk : 1 ≤ k) :
    y k = (1 - θ k) • z k + θ k • gulerAnchor θ z k := by
  have hy := (hg.2.2.2.2.2 k hk).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel] at hy; rw [hy, gulerAnchor_succ]; module

/-- Along any `IsGulerProxSeq`,
`y k - z (k + 1) = θ k • (gulerAnchor θ z k - gulerAnchor θ z (k + 1))` for `k ≥ 1`. -/
theorem IsGulerProxSeq.extrap_sub_next_eq_smul_anchor {C : Set H} {ψ : H → ℝ} {γ θ : ℕ → ℝ}
    {z y : ℕ → H} (hg : IsGulerProxSeq C ψ γ θ z y) {k : ℕ} (hk : 1 ≤ k) :
    y k - z (k + 1) = θ k • (gulerAnchor θ z k - gulerAnchor θ z (k + 1)) := by
  have hz_comb : z (k + 1) = (1 - θ k) • z k + θ k • gulerAnchor θ z (k + 1) := by
    rw [gulerAnchor_succ, smul_add, smul_smul, mul_one_div_cancel (hg.2.2.1 k).1.ne', one_smul]
    module
  rw [hg.extrap_eq_comb_anchor hk, hz_comb]; module
end GulerTrajectoryDefs

section GulerRates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite-dimensional realization of `IsGulerProxSeq` by `gulerProxSeq` and `gulerProxExtrap`. -/
theorem isGulerProxSeq_gulerProxSeq [FiniteDimensional ℝ H] {C : Set H} (hC_closed : IsClosed C)
    (hC_ne : C.Nonempty) {ψ : H → ℝ} (hψ_cont : ContinuousOn ψ C) (hψ_conv : ConvexOn ℝ C ψ)
    (hbdd : BddBelow (ψ '' C)) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (z₀ : H) :
    IsGulerProxSeq C ψ γ (gulerThetaSeq γ) (gulerProxSeq C ψ γ z₀)
      (gulerProxExtrap C ψ γ z₀) := by
  have hex : ∀ k : ℕ, ∃ w ∈ C,
      IsMinOn (fun u ↦ ψ u + (1 / (2 * γ k)) * ‖u - gulerProxExtrap C ψ γ z₀ k‖ ^ 2) C w := fun k ↦
    let ⟨w, hw, _⟩ := existsUnique_isMinOn_prox_of_bddBelow hC_closed hC_ne hψ_cont hψ_conv
      hbdd (hγ k) (gulerProxExtrap C ψ γ z₀ k); ⟨w, hw.1, hw.2⟩
  refine ⟨gulerThetaSeq_zero γ, hγ, gulerThetaSeq_mem_Ioc hγ,
    fun k ↦ (gulerThetaSeq_sq_div_succ hγ k).le, ?_, fun k hk ↦ ?_⟩
  · rw [gulerProxSeq_succ_eq_proxSetStep]
    exact ⟨proxSetStep_mem (hex 0), isMinOn_proxSetStep (hex 0)⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine ⟨rfl, ?_, ?_⟩ <;> rw [gulerProxSeq_succ_eq_proxSetStep]
    · exact proxSetStep_mem (hex (m + 1))
    · exact isMinOn_proxSetStep (hex (m + 1))

/-- General Güler Lyapunov product inequality along any `IsGulerProxSeq` on `(C, ψ)` with `ψ`
convex on `C`, for all `k ≥ 1` and `zStar ∈ C`. -/
theorem guler_prox_lyapunov_prod_le {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ)
    {γ θ : ℕ → ℝ} {z y : ℕ → H} (hg : IsGulerProxSeq C ψ γ θ z y) {k : ℕ} (hk : 1 ≤ k)
    {zStar : H} (hzStar : zStar ∈ C) :
    ψ (z k) - ψ zStar + (θ (k - 1) ^ 2 / (2 * γ (k - 1))) * ‖gulerAnchor θ z k - zStar‖ ^ 2 ≤
      ((∏ i ∈ Finset.Icc 1 (k - 1), (1 - θ i)) / (2 * γ 0)) * ‖z 0 - zStar‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
      Finset.prod_empty]
    rw [hg.1, gulerAnchor_one hg.1, one_pow]
    have hγ₀ : 0 < γ 0 := hg.2.1 0
    have h3 := isMinOn_prox_three_point hψ hγ₀ hg.2.2.2.2.1.1 hg.2.2.2.2.1.2 hzStar
    have hnonneg : 0 ≤ (1 / (2 * γ 0)) * ‖z 1 - z 0‖ ^ 2 := by positivity
    rw [norm_sub_rev zStar (z 1), norm_sub_rev zStar (z 0)] at h3; linarith
  | succ m ih =>
    have hk1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hprev := ih hk1
    simp only [Nat.add_sub_cancel] at hprev ⊢
    set k := m + 1
    have hθk_mem : θ k ∈ Ioc 0 1 := hg.2.2.1 k
    have hθk_pos : 0 < θ k := hθk_mem.1
    have h1_sub_nonneg : 0 ≤ 1 - θ k := sub_nonneg.mpr hθk_mem.2
    have hγk : 0 < γ k := hg.2.1 k
    have hzk_C : z k ∈ C := hg.mem_of_one_le hk1
    let u : H := (1 - θ k) • z k + θ k • zStar
    have hψ_u : ψ u ≤ (1 - θ k) * ψ (z k) + θ k * ψ zStar :=
      hψ.2 hzk_C hzStar h1_sub_nonneg hθk_pos.le (sub_add_cancel 1 (θ k))
    have hstep := hg.2.2.2.2.2 k hk1
    have hvi := isMinOn_prox_inner_le hψ hγk hstep.2.1 hstep.2.2
      (hψ.1 hzk_C hzStar h1_sub_nonneg hθk_pos.le (sub_add_cancel 1 (θ k)))
    have hu_sub : u - z (k + 1) = θ k • (zStar - gulerAnchor θ z (k + 1)) := by
      have hz_comb : z (k + 1) = (1 - θ k) • z k + θ k • gulerAnchor θ z (k + 1) := by
        rw [gulerAnchor_succ, smul_add, smul_smul, mul_one_div_cancel hθk_pos.ne', one_smul]; module
      dsimp only [u]; rw [hz_comb]; module
    rw [hg.extrap_sub_next_eq_smul_anchor hk1, hu_sub, real_inner_smul_left, real_inner_smul_right]
      at hvi
    set v₀ := gulerAnchor θ z k; set v₁ := gulerAnchor θ z (k + 1)
    have hpol : -inner ℝ (v₀ - v₁) (zStar - v₁) ≤
        (1 / 2) * (‖v₀ - zStar‖ ^ 2 - ‖v₁ - zStar‖ ^ 2) := by
      have hexp : ‖v₀ - zStar‖ ^ 2 =
          ‖v₀ - v₁‖ ^ 2 + 2 * inner ℝ (v₀ - v₁) (v₁ - zStar) + ‖v₁ - zStar‖ ^ 2 := by
        conv_lhs => rw [show v₀ - zStar = (v₀ - v₁) + (v₁ - zStar) by abel]
        exact norm_add_sq_real (v₀ - v₁) (v₁ - zStar)
      rw [show zStar - v₁ = -(v₁ - zStar) by abel, inner_neg_right, neg_neg]
      linarith [sq_nonneg ‖v₀ - v₁‖]
    have hstep_lyap : ψ (z (k + 1)) - ψ zStar + (θ k ^ 2 / (2 * γ k)) * ‖v₁ - zStar‖ ^ 2 ≤
        (1 - θ k) * (ψ (z k) - ψ zStar) + (θ k ^ 2 / (2 * γ k)) * ‖v₀ - zStar‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hpol (by positivity : 0 ≤ θ k ^ 2 / γ k)
      linarith [show (1 / γ k) * (θ k * (θ k * inner ℝ (v₀ - v₁) (zStar - v₁))) =
          (θ k ^ 2 / γ k) * inner ℝ (v₀ - v₁) (zStar - v₁) by ring,
        show (θ k ^ 2 / γ k) * ((1 / 2) * (‖v₀ - zStar‖ ^ 2 - ‖v₁ - zStar‖ ^ 2)) =
          (θ k ^ 2 / (2 * γ k)) * (‖v₀ - zStar‖ ^ 2 - ‖v₁ - zStar‖ ^ 2) by ring]
    have hθ_rec : θ k ^ 2 / (2 * γ k) ≤ (1 - θ k) * (θ m ^ 2 / (2 * γ m)) := by
      have hr : θ k ^ 2 / γ k ≤ (1 - θ k) * (θ m ^ 2 / γ m) := hg.2.2.2.1 m
      linarith [show θ k ^ 2 / (2 * γ k) = (1 / 2) * (θ k ^ 2 / γ k) by ring,
        show (1 - θ k) * (θ m ^ 2 / (2 * γ m)) = (1 / 2) * ((1 - θ k) * (θ m ^ 2 / γ m)) by ring]
    have hv_le : (θ k ^ 2 / (2 * γ k)) * ‖v₀ - zStar‖ ^ 2 ≤
        (1 - θ k) * ((θ m ^ 2 / (2 * γ m)) * ‖v₀ - zStar‖ ^ 2) := by
      calc (θ k ^ 2 / (2 * γ k)) * ‖v₀ - zStar‖ ^ 2
          ≤ ((1 - θ k) * (θ m ^ 2 / (2 * γ m))) * ‖v₀ - zStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hθ_rec (sq_nonneg _)
        _ = (1 - θ k) * ((θ m ^ 2 / (2 * γ m)) * ‖v₀ - zStar‖ ^ 2) := by ring
    have hmul_prev := mul_le_mul_of_nonneg_left hprev h1_sub_nonneg
    rw [show (∏ i ∈ Finset.Icc 1 k, (1 - θ i)) =
        (∏ i ∈ Finset.Icc 1 m, (1 - θ i)) * (1 - θ k) from
      Finset.prod_Icc_succ_top (Nat.succ_pos m) (fun i ↦ 1 - θ i)]
    linarith [show ((∏ i ∈ Finset.Icc 1 m, (1 - θ i)) * (1 - θ k) / (2 * γ 0)) *
        ‖z 0 - zStar‖ ^ 2 =
      (1 - θ k) * (((∏ i ∈ Finset.Icc 1 m, (1 - θ i)) / (2 * γ 0)) * ‖z 0 - zStar‖ ^ 2) by ring]

private lemma prod_one_sub_div_eq_theta_sq_div {γ θ : ℕ → ℝ} (hθ₀ : θ 0 = 1)
    (hrec : ∀ j, θ (j + 1) ^ 2 / γ (j + 1) = (1 - θ (j + 1)) * (θ j ^ 2 / γ j)) (m : ℕ) :
    (∏ i ∈ Finset.Icc 1 m, (1 - θ i)) / (2 * γ 0) = θ m ^ 2 / (2 * γ m) := by
  induction m with
  | zero => simp [hθ₀]
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos m) (fun i ↦ 1 - θ i)]
    calc ((∏ i ∈ Finset.Icc 1 m, (1 - θ i)) * (1 - θ (m + 1))) / (2 * γ 0)
        = (1 - θ (m + 1)) * (θ m ^ 2 / (2 * γ m)) := by rw [← ih]; ring
      _ = (1 / 2) * ((1 - θ (m + 1)) * (θ m ^ 2 / γ m)) := by ring
      _ = θ (m + 1) ^ 2 / (2 * γ (m + 1)) := by rw [← hrec m]; ring

/-- **Güler's Accelerated Proximal-Point Rate (Exact Schedule)**: under the exact recurrence
`∀ j, θ (j + 1) ^ 2 / γ (j + 1) = (1 - θ (j + 1)) * (θ j ^ 2 / γ j)`, every `k ≥ 1` and
`zStar ∈ C` satisfy `ψ (z k) - ψ zStar ≤ (θ (k - 1) ^ 2 / (2 * γ (k - 1))) * ‖z 0 - zStar‖ ^ 2`. -/
theorem guler_prox_sub_le {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ)
    {γ θ : ℕ → ℝ} {z y : ℕ → H} (hg : IsGulerProxSeq C ψ γ θ z y)
    (hrec : ∀ j, θ (j + 1) ^ 2 / γ (j + 1) = (1 - θ (j + 1)) * (θ j ^ 2 / γ j))
    {k : ℕ} (hk : 1 ≤ k) {zStar : H} (hzStar : zStar ∈ C) :
    ψ (z k) - ψ zStar ≤ (θ (k - 1) ^ 2 / (2 * γ (k - 1))) * ‖z 0 - zStar‖ ^ 2 := by
  have hlyap := guler_prox_lyapunov_prod_le hψ hg hk hzStar
  rw [prod_one_sub_div_eq_theta_sq_div hg.1 hrec (k - 1)] at hlyap
  have hγ_pos : 0 < γ (k - 1) := hg.2.1 (k - 1)
  have hnonneg : 0 ≤ (θ (k - 1) ^ 2 / (2 * γ (k - 1))) * ‖gulerAnchor θ z k - zStar‖ ^ 2 := by
    positivity
  linarith

/-- **Güler's Accelerated Proximal-Point Rate (`O(1 / (∑ √γ_j)^2)`)**: along
`IsGulerProxSeq C ψ γ (gulerThetaSeq γ) z y`, every `k ≥ 1` and `zStar ∈ C` satisfy
`ψ (z k) - ψ zStar ≤ 2 * ‖z 0 - zStar‖ ^ 2 / (∑ j ∈ Finset.range k, Real.sqrt (γ j)) ^ 2`. -/
theorem guler_prox_sub_le_sum_sqrt {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ)
    {γ : ℕ → ℝ} {z y : ℕ → H} (hg : IsGulerProxSeq C ψ γ (gulerThetaSeq γ) z y)
    {k : ℕ} (hk : 1 ≤ k) {zStar : H} (hzStar : zStar ∈ C) :
    ψ (z k) - ψ zStar ≤
      2 * ‖z 0 - zStar‖ ^ 2 / (∑ j ∈ Finset.range k, Real.sqrt (γ j)) ^ 2 := by
  have hbase := guler_prox_sub_le hψ hg (gulerThetaSeq_sq_div_succ hg.2.1) hk hzStar
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel] at hbase
  have hbound := gulerThetaSeq_sq_div_le_four_div_sum_sq hg.2.1 m
  calc ψ (z (m + 1)) - ψ zStar
      ≤ ((gulerThetaSeq γ m) ^ 2 / (2 * γ m)) * ‖z 0 - zStar‖ ^ 2 := hbase
    _ = (1 / 2) * ((gulerThetaSeq γ m) ^ 2 / γ m) * ‖z 0 - zStar‖ ^ 2 := by ring
    _ ≤ (1 / 2) * (4 / (∑ j ∈ Finset.range (m + 1), Real.sqrt (γ j)) ^ 2) * ‖z 0 - zStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity)) (sq_nonneg _)
    _ = 2 * ‖z 0 - zStar‖ ^ 2 / (∑ j ∈ Finset.range (m + 1), Real.sqrt (γ j)) ^ 2 := by ring

/-- **Güler's Accelerated Proximal-Point Rate (Constant Step Size `O(1 / (γ k^2))`)**: for
constant step size `γ > 0`, every `k ≥ 1` and `zStar ∈ C` satisfy
`ψ (z k) - ψ zStar ≤ 2 * ‖z 0 - zStar‖ ^ 2 / (γ * (k : ℝ) ^ 2)`. -/
theorem guler_prox_sub_le_const {C : Set H} {ψ : H → ℝ} (hψ : ConvexOn ℝ C ψ) {γ : ℝ} {z y : ℕ → H}
    (hg : IsGulerProxSeq C ψ (fun _ ↦ γ) (gulerThetaSeq (fun _ ↦ γ)) z y)
    {k : ℕ} (hk : 1 ≤ k) {zStar : H} (hzStar : zStar ∈ C) :
    ψ (z k) - ψ zStar ≤ 2 * ‖z 0 - zStar‖ ^ 2 / (γ * (k : ℝ) ^ 2) := by
  have hsum := guler_prox_sub_le_sum_sqrt hψ hg hk hzStar
  have hden : (∑ _j ∈ Finset.range k, Real.sqrt γ) ^ 2 = γ * (k : ℝ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt (hg.2.1 0).le]
    ring
  rwa [hden] at hsum

/-- Direct `O(1 / (γ k^2))` bound for `gulerProxSeq` with constant step size `γ > 0` on a
finite-dimensional closed convex domain. -/
theorem gulerProxSeq_sub_le_const [FiniteDimensional ℝ H] {C : Set H} (hC_closed : IsClosed C)
    (hC_ne : C.Nonempty) {ψ : H → ℝ} (hψ_cont : ContinuousOn ψ C) (hψ_conv : ConvexOn ℝ C ψ)
    (hbdd : BddBelow (ψ '' C)) {γ : ℝ} (hγ : 0 < γ) (z₀ : H) {k : ℕ} (hk : 1 ≤ k)
    {zStar : H} (hzStar : zStar ∈ C) :
    ψ (gulerProxSeq C ψ (fun _ ↦ γ) z₀ k) - ψ zStar ≤
      2 * ‖z₀ - zStar‖ ^ 2 / (γ * (k : ℝ) ^ 2) :=
  guler_prox_sub_le_const hψ_conv
    (isGulerProxSeq_gulerProxSeq hC_closed hC_ne hψ_cont hψ_conv hbdd (fun _ ↦ hγ) z₀) hk hzStar
end GulerRates
section PlanarWitnesses
private lemma continuous_coord_fin2 (i : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) := PiLp.continuous_apply 2 _ i

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

/-- Nonnegative planar quadrant `{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1}`. -/
def planarQuadrant : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

lemma planarQuadrant_def :
    planarQuadrant = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} := by rfl

/-- Degenerate convex quadratic `(x 0 + x 1 - 1) ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarSimplexQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 + x 1 - 1) ^ 2

lemma planarSimplexQuad_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarSimplexQuad x = (x 0 + x 1 - 1) ^ 2 := by rfl

private lemma isClosed_planarQuadrant : IsClosed planarQuadrant :=
  (isClosed_le continuous_const (continuous_coord_fin2 0)).inter
    (isClosed_le continuous_const (continuous_coord_fin2 1))

private lemma convex_planarQuadrant : Convex ℝ planarQuadrant := fun _ ⟨hx0, hx1⟩ _ ⟨hy0, hy1⟩
    _ _ ha hb _ ↦ ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity,
      by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity⟩

private lemma continuousOn_planarSimplexQuad (S : Set (EuclideanSpace ℝ (Fin 2))) :
    ContinuousOn planarSimplexQuad S :=
  (((continuous_coord_fin2 0).add (continuous_coord_fin2 1)).sub continuous_const).pow 2
    |>.continuousOn

private lemma convexOn_planarSimplexQuad_quadrant :
    ConvexOn ℝ planarQuadrant planarSimplexQuad := by
  refine ⟨convex_planarQuadrant, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [planarSimplexQuad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hnonneg : 0 ≤ a * b * ((x 0 + x 1) - (y 0 + y 1)) ^ 2 := by positivity
  linarith [show a * (x 0 + x 1 - 1) ^ 2 + b * (y 0 + y 1 - 1) ^ 2 -
    (a * x 0 + b * y 0 + (a * x 1 + b * y 1) - 1) ^ 2 =
    a * b * ((x 0 + x 1) - (y 0 + y 1)) ^ 2 by subst hb_eq; ring]

/-- Minimizer set of `planarSimplexQuad` on `planarQuadrant` is the unit `1`-simplex. -/
theorem setOf_isMinOn_planarSimplexQuad :
    {x ∈ planarQuadrant | IsMinOn planarSimplexQuad planarQuadrant x} =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1} := by
  ext x
  simp only [mem_ofPred_eq, planarQuadrant_def, IsMinOn, IsMinFilter, eventually_principal]
  refine ⟨fun ⟨⟨hx0, hx1⟩, hmin⟩ ↦ ⟨hx0, hx1, ?_⟩,
    fun ⟨hx0, hx1, hsum⟩ ↦ ⟨⟨hx0, hx1⟩, fun _ _ ↦ ?_⟩⟩
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hle : planarSimplexQuad x ≤ planarSimplexQuad e₀ := hmin e₀ (by simp [e₀])
    rw [show planarSimplexQuad e₀ = 0 by simp [planarSimplexQuad, e₀], planarSimplexQuad_def] at hle
    linarith [sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))]
  · rw [planarSimplexQuad_def, hsum, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _

/-- Closed-form Tikhonov regularizer `(2 / (4 + ρ), 2 / (4 + ρ))` for `0 < ρ`. -/
theorem tikhonovRegPoint_planarSimplexQuad {ρ : ℝ} (hρ : 0 < ρ) :
    tikhonovRegPoint planarQuadrant planarSimplexQuad ρ =
      WithLp.toLp 2 ![2 / (4 + ρ), 2 / (4 + ρ)] := by
  symm; set t := 2 / (4 + ρ)
  let zRho : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t]
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hz_mem : zRho ∈ planarQuadrant := ⟨ht_pos.le, ht_pos.le⟩
  refine eq_tikhonovRegPoint_of_isMinOn convexOn_planarSimplexQuad_quadrant hρ hz_mem ?_
  rw [← isMinOn_tikhonov_iff_prox,
    isMinOn_prox_iff_inner_le convexOn_planarSimplexQuad_quadrant (one_div_pos.mpr hρ) hz_mem]
  intro u _
  rw [one_div_one_div, zero_sub, inner_neg_left, inner_fin2]
  simp only [PiLp.sub_apply, planarSimplexQuad_def]
  rw [show zRho 0 = t from rfl, show zRho 1 = t from rfl]
  have hzero : 2 * (2 * t - 1) + ρ * t = 0 := by
    dsimp only [t]; field_simp [(by positivity : 4 + ρ ≠ 0)]; ring
  have hident : (u 0 + u 1 - 1) ^ 2 - (t + t - 1) ^ 2 -
      (ρ * -(t * (u 0 - t) + t * (u 1 - t))) =
      ((u 0 - t) + (u 1 - t)) ^ 2 + (2 * (2 * t - 1) + ρ * t) * ((u 0 - t) + (u 1 - t)) := by ring
  rw [hzero, zero_mul, add_zero] at hident; linarith [sq_nonneg ((u 0 - t) + (u 1 - t))]

/-- Concrete planar Tikhonov selection benchmark converging to `(1 / 2, 1 / 2)` as `ρ → 0⁺`. -/
theorem tendsto_tikhonovRegPoint_planarSimplexQuad :
    Filter.Tendsto (tikhonovRegPoint planarQuadrant planarSimplexQuad)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (WithLp.toLp 2 ![1 / 2, 1 / 2])) := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hp_S : p ∈ {x ∈ planarQuadrant | IsMinOn planarSimplexQuad planarQuadrant x} := by
    rw [setOf_isMinOn_planarSimplexQuad]
    simp only [mem_ofPred_eq, p, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hneS : {x ∈ planarQuadrant | IsMinOn planarSimplexQuad planarQuadrant x}.Nonempty :=
    ⟨p, hp_S⟩
  have hproj : WithLp.toLp 2 ![1 / 2, 1 / 2] = GameTheory.hilbertProjection
      {x ∈ planarQuadrant | IsMinOn planarSimplexQuad planarQuadrant x} hneS
      (isClosed_setOf_isMinOn isClosed_planarQuadrant
        (continuousOn_planarSimplexQuad planarQuadrant)).isComplete
      (convex_setOf_isMinOn convexOn_planarSimplexQuad_quadrant) 0 := by
    change p = _; rw [GameTheory.eq_hilbertProjection_iff]; refine ⟨hp_S, fun y hy ↦ ?_⟩
    rw [setOf_isMinOn_planarSimplexQuad] at hy; rcases hy with ⟨_, _, hsum⟩
    rw [zero_sub, inner_neg_left, inner_fin2]; simp only [PiLp.sub_apply]
    rw [show p 0 = 1 / 2 from rfl, show p 1 = 1 / 2 from rfl]; linarith
  rw [hproj]
  exact tendsto_tikhonovRegPoint_minNorm isClosed_planarQuadrant
    (continuousOn_planarSimplexQuad planarQuadrant) convexOn_planarSimplexQuad_quadrant hneS

/-- Closed convex planar halfspace `{x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0 + x 1}`. -/
def planarHalfspace : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ x 0 + x 1}

lemma planarHalfspace_def :
    planarHalfspace = {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0 + x 1} := by rfl

/-- Anisotropic convex quadratic `(x 0) ^ 2 + 2 * (x 1) ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarAnisoQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2 + 2 * (x 1) ^ 2

lemma planarAnisoQuad_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarAnisoQuad x = (x 0) ^ 2 + 2 * (x 1) ^ 2 := by rfl

private lemma isClosed_planarHalfspace : IsClosed planarHalfspace :=
  isClosed_le continuous_const ((continuous_coord_fin2 0).add (continuous_coord_fin2 1))

private lemma convex_planarHalfspace : Convex ℝ planarHalfspace := by
  intro x hx y hy a b ha hb hab
  change 1 ≤ x 0 + x 1 at hx; change 1 ≤ y 0 + y 1 at hy
  change 1 ≤ (a • x + b • y) 0 + (a • x + b • y) 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith

private lemma convexOn_planarAnisoQuad : ConvexOn ℝ planarHalfspace planarAnisoQuad := by
  refine ⟨convex_planarHalfspace, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [planarAnisoQuad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hnonneg : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + 2 * (x 1 - y 1) ^ 2) := by positivity
  linarith [show a * ((x 0) ^ 2 + 2 * (x 1) ^ 2) + b * ((y 0) ^ 2 + 2 * (y 1) ^ 2) -
    ((a * x 0 + b * y 0) ^ 2 + 2 * (a * x 1 + b * y 1) ^ 2) =
    a * b * ((x 0 - y 0) ^ 2 + 2 * (x 1 - y 1) ^ 2) by subst hb_eq; ring]

/-- The point `(2 / 3, 1 / 3)` minimizes `planarAnisoQuad` on `planarHalfspace` at value `2 / 3`. -/
theorem isMinOn_planarAnisoQuad :
    WithLp.toLp 2 ![2 / 3, 1 / 3] ∈ planarHalfspace ∧
      planarAnisoQuad (WithLp.toLp 2 ![2 / 3, 1 / 3]) = 2 / 3 ∧
      IsMinOn planarAnisoQuad planarHalfspace (WithLp.toLp 2 ![2 / 3, 1 / 3]) := by
  let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 3, 1 / 3]
  have hz0 : zStar 0 = 2 / 3 := rfl; have hz1 : zStar 1 = 1 / 3 := rfl
  refine ⟨by change 1 ≤ zStar 0 + zStar 1; rw [hz0, hz1]; norm_num,
    by change zStar 0 ^ 2 + 2 * zStar 1 ^ 2 = 2 / 3; rw [hz0, hz1]; norm_num, fun u hu ↦ ?_⟩
  change 1 ≤ u 0 + u 1 at hu; change zStar 0 ^ 2 + 2 * zStar 1 ^ 2 ≤ u 0 ^ 2 + 2 * u 1 ^ 2
  rw [hz0, hz1]
  have hsos : 0 ≤ (u 0 - 2 / 3) ^ 2 + 2 * (u 1 - 1 / 3) ^ 2 := by positivity
  linarith [show u 0 ^ 2 + 2 * u 1 ^ 2 - ((2 / 3 : ℝ) ^ 2 + 2 * (1 / 3 : ℝ) ^ 2) =
    (u 0 - 2 / 3) ^ 2 + 2 * (u 1 - 1 / 3) ^ 2 + (4 / 3) * (u 0 + u 1 - 1) by ring]

/-- Concrete Güler accelerated proximal-point benchmark on `EuclideanSpace ℝ (Fin 2)` with explicit
two-sided `O(1 / k^2)` rate `0 ≤ planarAnisoQuad (z_k) - 2 / 3 ≤ (10 / 9) / (k : ℝ) ^ 2`. -/
theorem gulerProxSeq_planarAnisoQuad_rate {k : ℕ} (hk : 1 ≤ k) :
    gulerProxSeq planarHalfspace planarAnisoQuad (fun _ ↦ 1) 0 k ∈ planarHalfspace ∧
      0 ≤ planarAnisoQuad (gulerProxSeq planarHalfspace planarAnisoQuad (fun _ ↦ 1) 0 k) - 2 / 3 ∧
      planarAnisoQuad (gulerProxSeq planarHalfspace planarAnisoQuad (fun _ ↦ 1) 0 k) - 2 / 3 ≤
        (10 / 9 : ℝ) / (k : ℝ) ^ 2 := by
  let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 3, 1 / 3]
  obtain ⟨hzStar_C, hzStar_val, hzStar_min⟩ := isMinOn_planarAnisoQuad
  have hcont : ContinuousOn planarAnisoQuad planarHalfspace :=
    (((continuous_coord_fin2 0).pow 2).add
      (continuous_const.mul ((continuous_coord_fin2 1).pow 2))).continuousOn
  have hbdd : BddBelow (planarAnisoQuad '' planarHalfspace) :=
    ⟨0, by rintro _ ⟨w, _, rfl⟩; rw [planarAnisoQuad_def]; positivity⟩
  have hg := isGulerProxSeq_gulerProxSeq isClosed_planarHalfspace ⟨zStar, hzStar_C⟩ hcont
    convexOn_planarAnisoQuad hbdd (fun _ ↦ one_pos) 0
  have hmem := hg.mem_of_one_le hk
  have hle_min : planarAnisoQuad zStar ≤
      planarAnisoQuad (gulerProxSeq planarHalfspace planarAnisoQuad (fun _ ↦ 1) 0 k) :=
    hzStar_min hmem
  have hlow : 0 ≤
      planarAnisoQuad (gulerProxSeq planarHalfspace planarAnisoQuad (fun _ ↦ 1) 0 k) - 2 / 3 := by
    change planarAnisoQuad zStar = 2 / 3 at hzStar_val; linarith
  have hrate := guler_prox_sub_le_const convexOn_planarAnisoQuad hg hk hzStar_C
  rw [gulerProxSeq_zero, hzStar_val,
    show ‖(0 : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![2 / 3, 1 / 3]‖ ^ 2 = 5 / 9 by
      rw [zero_sub, norm_neg, ← real_inner_self_eq_norm_sq, inner_fin2]
      change (2 / 3 : ℝ) * (2 / 3) + (1 / 3) * (1 / 3) = 5 / 9; norm_num, one_mul] at hrate
  exact ⟨hmem, hlow, by linarith [show (2 : ℝ) * (5 / 9) / (k : ℝ) ^ 2 =
    (10 / 9 : ℝ) / (k : ℝ) ^ 2 by ring]⟩
end PlanarWitnesses
end Optimization
