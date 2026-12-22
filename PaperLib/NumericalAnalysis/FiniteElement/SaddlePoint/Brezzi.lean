module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic

import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.WeakSolution

/-!
# Brezzi's Saddle-Point Splitting Theorem and Mixed Finite Element Error Bounds

This module develops continuous and discrete saddle-point theory for mixed variational problems on
real Hilbert spaces, building on the inf–sup foundations of
`PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic`:

1. **Brezzi's Saddle-Point Splitting Theorem**: existence, uniqueness, and sharp primal and
   multiplier stability bounds for `ContinuousLinearMap.brezziSolution` (`brezziPrimal`,
   `brezziMultiplier`) solving `a u v + b v p = f v` and `b u q = g q` under coercivity of `a` on
   `b.ker` and the Ladyzhenskaya–Babuška–Brezzi (LBB) inf–sup condition on `b.flip`.
2. **Brezzi–Falk Mixed Finite Element Error Bounds**: discrete constraint kernels
   `ContinuousLinearMap.discreteConstraintKer`, coupled primal and multiplier quasi-optimal error
   estimates on closed subspaces `V_h × Q_h`, and pressure-robust primal error decoupling when
   `Z_h ⊆ b.ker` (`mixed_primal_error_le_of_kernel_conforming`).
3. **Domain-authentic Brezzi separation witnesses**: `brezziPrimalFormWitness` and
   `brezziConstraintWitness` on `EuclideanSpace ℝ (Fin 2) × ℝ`, where `a` fails global coercivity
   yet satisfies all hypotheses of Brezzi's theorem.

## Main declarations

- `ContinuousLinearMap.existsUnique_saddlePoint`, `ContinuousLinearMap.brezziSolution`,
  `ContinuousLinearMap.brezziPrimal`, `ContinuousLinearMap.brezziMultiplier`,
  `ContinuousLinearMap.brezziPrimal_eq`, `ContinuousLinearMap.brezziConstraint_eq`,
  `ContinuousLinearMap.eq_brezziSolution`,
  `ContinuousLinearMap.norm_brezziPrimal_le`, `ContinuousLinearMap.norm_brezziMultiplier_le`.
- `ContinuousLinearMap.discreteConstraintKer`,
  `ContinuousLinearMap.mem_discreteConstraintKer_iff`,
  `ContinuousLinearMap.mixed_primal_error_le`, `ContinuousLinearMap.mixed_multiplier_error_le`,
  `ContinuousLinearMap.mixed_primal_error_le_of_kernel_conforming`.
- `ContinuousLinearMap.brezziPrimalFormWitness`, `ContinuousLinearMap.brezziConstraintWitness`,
  `ContinuousLinearMap.brezziWitness_hypotheses`.
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### 1. Brezzi's Saddle-Point Existence, Uniqueness, and Sharp Stability -/

section Brezzi

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Bounded right inverse to the constraint operator `b : V →L[ℝ] StrongDual ℝ Q` under the LBB
inf–sup condition `b.flip.SatisfiesInfSupWith β`, landing in `(b.ker)ᗮ` with norm at most `β⁻¹`. -/
private lemma exists_constraint_rightInverse (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ}
    (hb : b.flip.SatisfiesInfSupWith β) :
    ∃ R : StrongDual ℝ Q →L[ℝ] V, ‖R‖ ≤ β⁻¹ ∧
      (∀ (g : StrongDual ℝ Q) (v₀ : V), v₀ ∈ b.ker → ⟪R g, v₀⟫_ℝ = 0) ∧
      (∀ (g : StrongDual ℝ Q) (q : Q), b (R g) q = g q) := by
  let S : Q →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b.flip
  have hS_inner (q : Q) (v : V) : ⟪S q, v⟫_ℝ = b v q := by
    change ⟪(InnerProductSpace.toDual ℝ V).symm (b.flip q), v⟫_ℝ = b v q
    exact InnerProductSpace.toDual_symm_apply
  have hS_norm (q : Q) : ‖S q‖ = ‖b.flip q‖ :=
    (InnerProductSpace.toDual ℝ V).symm.norm_map (b.flip q)
  have hS_bound (q : Q) : β * ‖(LinearMap.id : Q →ₗ[ℝ] Q) q‖ ≤ ‖S.toLinearMap q‖ := by
    simpa [hS_norm] using hb.mul_norm_le q
  obtain ⟨R₀, hR₀_norm, hR₀_mem, hR₀_eq⟩ :=
    LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le
      S.toLinearMap (LinearMap.id : Q →ₗ[ℝ] Q) hb.pos hS_bound
  let R : StrongDual ℝ Q →L[ℝ] V :=
    R₀.comp (InnerProductSpace.toDual ℝ Q).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨R, ?_, ?_, ?_⟩
  · refine R.opNorm_le_bound (inv_nonneg.mpr hb.pos.le) fun g ↦ ?_
    calc ‖R g‖ = ‖R₀ ((InnerProductSpace.toDual ℝ Q).symm g)‖ := rfl
      _ ≤ ‖R₀‖ * ‖(InnerProductSpace.toDual ℝ Q).symm g‖ := R₀.le_opNorm _
      _ = ‖R₀‖ * ‖g‖ := by rw [(InnerProductSpace.toDual ℝ Q).symm.norm_map]
      _ ≤ β⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_right hR₀_norm (norm_nonneg g)
  · intro g v₀ hv₀
    have hv₀orth : v₀ ∈ S.toLinearMap.rangeᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨q, rfl⟩
      have hbq : b v₀ q = 0 := by
        have hker : b v₀ = 0 := hv₀
        simp [hker]
      rw [show S.toLinearMap q = S q from rfl, hS_inner, hbq]
    have hRg_mem : R g ∈ S.toLinearMap.rangeᗮᗮ := hR₀_mem _
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hRg_mem v₀ hv₀orth
  · intro g q
    have h1 := hR₀_eq ((InnerProductSpace.toDual ℝ Q).symm g) q
    rw [real_inner_comm] at h1
    calc b (R g) q = ⟪S q, R g⟫_ℝ := (hS_inner q (R g)).symm
      _ = ⟪(InnerProductSpace.toDual ℝ Q).symm g, q⟫_ℝ := h1
      _ = g q := InnerProductSpace.toDual_symm_apply

omit [CompleteSpace V] [CompleteSpace Q] in
private lemma saddlePoint_unique {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β)
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {up₁ up₂ : V × Q}
    (h₁ : (∀ v : V, a up₁.1 v + b v up₁.2 = f v) ∧ (∀ q : Q, b up₁.1 q = g q))
    (h₂ : (∀ v : V, a up₂.1 v + b v up₂.2 = f v) ∧ (∀ q : Q, b up₂.1 q = g q)) :
    up₁ = up₂ := by
  let du : V := up₁.1 - up₂.1
  let dp : Q := up₁.2 - up₂.2
  have hdu_ker : du ∈ b.ker := by
    rw [LinearMap.mem_ker]
    ext q
    simp [du, h₁.2 q, h₂.2 q]
  have h_eq1 (v : V) : a du v + b v dp = 0 := by
    have hv1 := h₁.1 v
    have hv2 := h₂.1 v
    simp only [du, dp, map_sub, sub_apply]
    linarith
  have hb_dudp : b du dp = 0 := by
    have hker : b du = 0 := hdu_ker
    simp [hker]
  have ha_du : a du du = 0 := by
    have h := h_eq1 du
    linarith
  have hdu_zero : du = 0 := by
    have hle := ha du hdu_ker
    rw [ha_du] at hle
    have hsq : ‖du‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hα
    have hsq0 : ‖du‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hdp_ker : dp ∈ b.flip.ker := by
    rw [LinearMap.mem_ker]
    ext v
    have hv := h_eq1 v
    simpa [hdu_zero] using hv
  have hdp_zero : dp = 0 := (Submodule.eq_bot_iff _).mp hb.ker_eq_bot dp hdp_ker
  exact Prod.ext (sub_eq_zero.mp hdu_zero) (sub_eq_zero.mp hdp_zero)

private lemma exists_saddlePoint_with_bounds {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃ up : V × Q,
      ((∀ v : V, a up.1 v + b v up.2 = f v) ∧ (∀ q : Q, b up.1 q = g q)) ∧
      ‖up.1‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ ∧
      ‖up.2‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  obtain ⟨R, hR_norm, -, hR_eq⟩ := exists_constraint_rightInverse b hb
  let u_g : V := R g
  have hu_g_norm : ‖u_g‖ ≤ β⁻¹ * ‖g‖ :=
    (R.le_opNorm g).trans (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg g))
  let K : Submodule ℝ V := b.ker
  let a_K : K →L[ℝ] K →L[ℝ] ℝ := a.bilinearComp K.subtypeL K.subtypeL
  have ha_coercive : IsCoercive a_K := ⟨α, hα, fun z ↦ by
    change α * ‖z‖ * ‖z‖ ≤ a z.val z.val
    rw [← Submodule.norm_coe, mul_assoc, ← sq]
    exact ha z.val z.property⟩
  let ℓK : StrongDual ℝ K := (f - a u_g).comp K.subtypeL
  let u_0 : K := ha_coercive.solutionOfFunctional ℓK
  have hu_0_eq (z : K) : a u_0.val z.val = f z.val - a u_g z.val := by
    have hsol := ha_coercive.apply_solutionOfFunctional_eq ℓK z
    exact hsol
  have hu_0_norm : ‖u_0.val‖ ≤ α⁻¹ * (‖f‖ + ‖a‖ * ‖u_g‖) := by
    by_cases hu0 : u_0.val = 0
    · rw [hu0, norm_zero]
      positivity
    · have hpos : 0 < ‖u_0.val‖ := norm_pos_iff.mpr hu0
      have h1 : α * ‖u_0.val‖ ^ 2 ≤ (‖f‖ + ‖a‖ * ‖u_g‖) * ‖u_0.val‖ := by
        calc α * ‖u_0.val‖ ^ 2 ≤ a u_0.val u_0.val := ha u_0.val u_0.property
          _ = f u_0.val - a u_g u_0.val := hu_0_eq u_0
          _ ≤ |f u_0.val - a u_g u_0.val| := le_abs_self _
          _ = ‖(f - a u_g) u_0.val‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f - a u_g‖ * ‖u_0.val‖ := (f - a u_g).le_opNorm u_0.val
          _ ≤ (‖f‖ + ‖a u_g‖) * ‖u_0.val‖ :=
              mul_le_mul_of_nonneg_right (norm_sub_le f (a u_g)) hpos.le
          _ ≤ (‖f‖ + ‖a‖ * ‖u_g‖) * ‖u_0.val‖ := by
              gcongr
              exact a.le_opNorm u_g
      have h2 : α * ‖u_0.val‖ ≤ ‖f‖ + ‖a‖ * ‖u_g‖ := by
        refine le_of_mul_le_mul_right ?_ hpos
        simpa [sq, mul_assoc] using h1
      rwa [le_inv_mul_iff₀ hα]
  let u : V := u_0.val + u_g
  have hu_b (q : Q) : b u q = g q := by
    have hb0 : b u_0.val = 0 := u_0.property
    simp [u, hb0, u_g, hR_eq g q]
  have hu_bound : ‖u‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ := by
    have hαpos : 0 ≤ α⁻¹ * ‖a‖ := mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg a)
    calc ‖u‖ ≤ ‖u_0.val‖ + ‖u_g‖ := norm_add_le _ _
      _ ≤ α⁻¹ * (‖f‖ + ‖a‖ * ‖u_g‖) + ‖u_g‖ := by gcongr
      _ = α⁻¹ * ‖f‖ + (1 + α⁻¹ * ‖a‖) * ‖u_g‖ := by ring
      _ ≤ α⁻¹ * ‖f‖ + (1 + α⁻¹ * ‖a‖) * (β⁻¹ * ‖g‖) := by
          have hcoef : 0 ≤ 1 + α⁻¹ * ‖a‖ := by linarith
          gcongr
      _ = (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ := by
          simp only [div_eq_mul_inv]
          ring
  let ρ : StrongDual ℝ V := f - a u
  have hρ_ker (v₀ : V) (hv₀ : v₀ ∈ b.ker) : ρ v₀ = 0 := by
    have hz := hu_0_eq ⟨v₀, hv₀⟩
    simp only [ρ, u, map_add, sub_apply, add_apply]
    linarith
  let S : Q →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b.flip
  have hS_inner (q : Q) (v : V) : ⟪S q, v⟫_ℝ = b v q := by
    change ⟪(InnerProductSpace.toDual ℝ V).symm (b.flip q), v⟫_ℝ = b v q
    exact InnerProductSpace.toDual_symm_apply
  have hS_norm (q : Q) : ‖S q‖ = ‖b.flip q‖ :=
    (InnerProductSpace.toDual ℝ V).symm.norm_map (b.flip q)
  have hanti : AntilipschitzWith β⁻¹.toNNReal S := by
    refine S.antilipschitz_of_bound fun q ↦ ?_
    rw [Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr hb.pos.le),
      le_inv_mul_iff₀ hb.pos, hS_norm]
    exact hb.mul_norm_le q
  have hclosed : IsClosed (S.range : Set V) := hanti.isClosed_range S.uniformContinuous
  have : CompleteSpace S.range := hclosed.completeSpace_coe
  let rρ : V := (InnerProductSpace.toDual ℝ V).symm ρ
  have hr_orth : rρ ∈ S.rangeᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv_ker : v ∈ b.ker := by
      rw [LinearMap.mem_ker]
      ext q
      simp [← hS_inner q v, (Submodule.mem_orthogonal S.range v).mp hv (S q) ⟨q, rfl⟩]
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact hρ_ker v hv_ker
  have hr_mem : rρ ∈ S.range := by rwa [S.range.orthogonal_orthogonal] at hr_orth
  obtain ⟨p, hp⟩ := hr_mem
  have hp' : S p = rρ := hp
  have hp_eq (v : V) : a u v + b v p = f v := by
    have hbp : b v p = ρ v := by
      calc b v p = ⟪S p, v⟫_ℝ := (hS_inner p v).symm
        _ = ⟪rρ, v⟫_ℝ := by rw [hp']
        _ = ρ v := InnerProductSpace.toDual_symm_apply
    simp only [ρ, sub_apply] at hbp
    linarith
  have hp_bound :
      ‖p‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
    have hSp : β * ‖p‖ ≤ ‖f‖ + ‖a‖ * ‖u‖ := by
      calc β * ‖p‖ ≤ ‖b.flip p‖ := hb.mul_norm_le p
        _ = ‖S p‖ := (hS_norm p).symm
        _ = ‖rρ‖ := by rw [hp']
        _ = ‖ρ‖ := (InnerProductSpace.toDual ℝ V).symm.norm_map ρ
        _ ≤ ‖f‖ + ‖a u‖ := norm_sub_le f (a u)
        _ ≤ ‖f‖ + ‖a‖ * ‖u‖ := by gcongr; exact a.le_opNorm u
    have hp1 : ‖p‖ ≤ β⁻¹ * (‖f‖ + ‖a‖ * ‖u‖) := (le_inv_mul_iff₀ hb.pos).mpr hSp
    have hβinv : 0 ≤ β⁻¹ := inv_nonneg.mpr hb.pos.le
    calc ‖p‖ ≤ β⁻¹ * (‖f‖ + ‖a‖ * ‖u‖) := hp1
      _ ≤ β⁻¹ * (‖f‖ + ‖a‖ * ((1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖)) := by gcongr
      _ = (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
          simp only [div_eq_mul_inv, sq]
          ring
  exact ⟨(u, p), ⟨hp_eq, hu_b⟩, hu_bound, hp_bound⟩

/-- **Brezzi's Saddle-Point Existence and Uniqueness Theorem.** Let `V` and `Q` be real Hilbert
spaces, and let `a : V →L[ℝ] V →L[ℝ] ℝ` and `b : V →L[ℝ] Q →L[ℝ] ℝ` be continuous bilinear forms.
If `a` is coercive with constant `α > 0` on `b.ker` and `b.flip` satisfies the LBB inf–sup
condition with constant `β > 0`, then for every `(f, g) ∈ V' × Q'` there exists a unique pair
`(u, p) : V × Q` solving `a u v + b v p = f v` (`∀ v : V`) and `b u q = g q` (`∀ q : Q`). -/
theorem existsUnique_saddlePoint {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! up : V × Q, (∀ v : V, a up.1 v + b v up.2 = f v) ∧ (∀ q : Q, b up.1 q = g q) := by
  obtain ⟨up, hup, -, -⟩ := exists_saddlePoint_with_bounds hα ha hb f g
  exact ⟨up, hup, fun _ h' ↦ saddlePoint_unique hα ha hb h' hup⟩

/-- **Brezzi Saddle-Point Solution Pair.** Unique solution `(u, p) : V × Q` of the mixed
saddle-point system for `(a, b)` and forcing `(f, g)`. -/
def brezziSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) : V × Q :=
  (existsUnique_saddlePoint hα ha hb f g).choose

/-- Definitional unfolding of `ContinuousLinearMap.brezziSolution`. -/
lemma brezziSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    brezziSolution a b hα ha hb f g = (existsUnique_saddlePoint hα ha hb f g).choose := by rfl

/-- Primal component `u : V` of the Brezzi saddle-point solution. -/
def brezziPrimal (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) : V :=
  (brezziSolution a b hα ha hb f g).1

/-- Definitional unfolding of `ContinuousLinearMap.brezziPrimal`. -/
lemma brezziPrimal_def (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    brezziPrimal a b hα ha hb f g = (brezziSolution a b hα ha hb f g).1 := by rfl

/-- Multiplier component `p : Q` of the Brezzi saddle-point solution. -/
def brezziMultiplier (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) : Q :=
  (brezziSolution a b hα ha hb f g).2

/-- Definitional unfolding of `ContinuousLinearMap.brezziMultiplier`. -/
lemma brezziMultiplier_def (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    brezziMultiplier a b hα ha hb f g = (brezziSolution a b hα ha hb f g).2 := by rfl

/-- The first projection of `ContinuousLinearMap.brezziSolution` is `brezziPrimal`. -/
@[simp, grind =]
lemma brezziSolution_fst (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    (brezziSolution a b hα ha hb f g).1 = brezziPrimal a b hα ha hb f g := by rfl

/-- The second projection of `ContinuousLinearMap.brezziSolution` is `brezziMultiplier`. -/
@[simp, grind =]
lemma brezziSolution_snd (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    (brezziSolution a b hα ha hb f g).2 = brezziMultiplier a b hα ha hb f g := by rfl

/-- First Brezzi variational equation: `a u v + b v p = f v` for all `v : V`. -/
@[simp, grind =]
theorem brezziPrimal_eq (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) (v : V) :
    a (brezziPrimal a b hα ha hb f g) v + b v (brezziMultiplier a b hα ha hb f g) = f v := by
  rw [brezziPrimal_def, brezziMultiplier_def, brezziSolution_def]
  exact (existsUnique_saddlePoint hα ha hb f g).choose_spec.1.1 v

/-- Second Brezzi variational equation: `b u q = g q` for all `q : Q`. -/
@[simp, grind =]
theorem brezziConstraint_eq (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) (q : Q) :
    b (brezziPrimal a b hα ha hb f g) q = g q := by
  rw [brezziPrimal_def, brezziSolution_def]
  exact (existsUnique_saddlePoint hα ha hb f g).choose_spec.1.2 q

/-- Uniqueness characterization of `brezziSolution`. -/
theorem eq_brezziSolution {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {up : V × Q}
    (h1 : ∀ v : V, a up.1 v + b v up.2 = f v) (h2 : ∀ q : Q, b up.1 q = g q) :
    up = brezziSolution a b hα ha hb f g := by
  rw [brezziSolution_def]
  exact (existsUnique_saddlePoint hα ha hb f g).choose_spec.2 up ⟨h1, h2⟩

/-- **Sharp Brezzi Primal Stability Estimate:**
`‖u‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖`. -/
theorem norm_brezziPrimal_le (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ‖brezziPrimal a b hα ha hb f g‖ ≤
      (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ := by
  obtain ⟨up, hup, hu_le, -⟩ := exists_saddlePoint_with_bounds hα ha hb f g
  have heq : up = brezziSolution a b hα ha hb f g := eq_brezziSolution hα ha hb hup.1 hup.2
  rw [brezziPrimal_def, ← heq]
  exact hu_le

/-- **Sharp Brezzi Multiplier Stability Estimate:**
`‖p‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖`. -/
theorem norm_brezziMultiplier_le (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ‖brezziMultiplier a b hα ha hb f g‖ ≤
      (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  obtain ⟨up, hup, -, hp_le⟩ := exists_saddlePoint_with_bounds hα ha hb f g
  have heq : up = brezziSolution a b hα ha hb f g := eq_brezziSolution hα ha hb hup.1 hup.2
  rw [brezziMultiplier_def, ← heq]
  exact hp_le

end Brezzi

/-! ### 2. Discrete Constraint Kernel and Brezzi–Falk Mixed Error Bounds -/

section DiscreteConstraintKer

variable {V Q : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **Discrete Constraint Kernel** `Z_h = {v_h ∈ V_h | ∀ q_h ∈ Q_h, b v_h q_h = 0}`, defined as a
submodule of `V_h` via the kernel of the restricted constraint form `b.bilinearComp`. -/
def discreteConstraintKer (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) (Q_h : Submodule ℝ Q) : Submodule ℝ V_h :=
  (b.bilinearComp V_h.subtypeL Q_h.subtypeL).ker

/-- Definitional unfolding of `ContinuousLinearMap.discreteConstraintKer`. -/
lemma discreteConstraintKer_def (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) (Q_h : Submodule ℝ Q) :
    b.discreteConstraintKer V_h Q_h = (b.bilinearComp V_h.subtypeL Q_h.subtypeL).ker := by rfl

/-- Membership characterization for `ContinuousLinearMap.discreteConstraintKer`:
`v_h ∈ b.discreteConstraintKer V_h Q_h` iff `b v_h q_h = 0` for all `q_h ∈ Q_h`. -/
@[simp, grind =]
lemma mem_discreteConstraintKer_iff {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} {Q_h : Submodule ℝ Q} {v_h : V_h} :
    v_h ∈ b.discreteConstraintKer V_h Q_h ↔ ∀ q_h ∈ Q_h, b v_h.val q_h = 0 := by
  rw [discreteConstraintKer_def, LinearMap.mem_ker]
  refine ⟨fun h q_h hq_h ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr($h ⟨q_h, hq_h⟩)
  · ext ⟨q_h, hq_h⟩
    exact h q_h hq_h

end DiscreteConstraintKer

section MixedError

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Discrete right-inverse lifting helper for mixed Galerkin error decomposition: given `u : V` and
`v_h ∈ V_h` with `b u r_h = b u_h r_h` (`∀ r_h ∈ Q_h`), constructs `w_h ∈ V_h` with
`w_h - u_h ∈ Z_h` and `‖u - w_h‖ ≤ (1 + ‖b‖ / βh) * ‖u - v_h‖`. -/
private lemma exists_discrete_constraint_lift (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (Q_h : Submodule ℝ Q) [CompleteSpace Q_h] {βh : ℝ}
    (hb_h : (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith βh)
    {u u_h v_h : V} (hu_h : u_h ∈ V_h) (hv_h : v_h ∈ V_h)
    (horth_b : ∀ r_h ∈ Q_h, b u r_h = b u_h r_h) :
    ∃ w_h : V_h, (⟨w_h.val - u_h, Submodule.sub_mem V_h w_h.property hu_h⟩ : V_h) ∈
        b.discreteConstraintKer V_h Q_h ∧
      ‖u - w_h.val‖ ≤ (1 + ‖b‖ / βh) * ‖u - v_h‖ := by
  let b_h : V_h →L[ℝ] Q_h →L[ℝ] ℝ := b.bilinearComp V_h.subtypeL Q_h.subtypeL
  obtain ⟨R_h, hRh_norm, -, hRh_eq⟩ := exists_constraint_rightInverse b_h hb_h
  let g_err : StrongDual ℝ Q_h :=
    b.bilinearComp (ContinuousLinearMap.id ℝ V) Q_h.subtypeL (u - v_h)
  have hg_err_norm : ‖g_err‖ ≤ ‖b‖ * ‖u - v_h‖ := by
    refine g_err.opNorm_le_bound (mul_nonneg (norm_nonneg b) (norm_nonneg _)) fun r_h ↦ ?_
    change ‖b (u - v_h) r_h.val‖ ≤ ‖b‖ * ‖u - v_h‖ * ‖r_h‖
    rw [← Submodule.norm_coe]
    exact b.le_opNorm₂ (u - v_h) r_h.val
  let y_h : V_h := R_h g_err
  have hy_h_norm : ‖y_h.val‖ ≤ (‖b‖ / βh) * ‖u - v_h‖ := by
    calc ‖y_h.val‖ = ‖y_h‖ := rfl
      _ ≤ ‖R_h‖ * ‖g_err‖ := R_h.le_opNorm g_err
      _ ≤ βh⁻¹ * (‖b‖ * ‖u - v_h‖) :=
          mul_le_mul hRh_norm hg_err_norm (norm_nonneg g_err) (inv_nonneg.mpr hb_h.pos.le)
      _ = (‖b‖ / βh) * ‖u - v_h‖ := by rw [div_eq_mul_inv]; ring
  let w_h : V_h := ⟨v_h, hv_h⟩ + y_h
  refine ⟨w_h, ?_, ?_⟩
  · rw [mem_discreteConstraintKer_iff]
    intro r_h hr_h
    have hy_eq : b y_h.val r_h = b (u - v_h) r_h := hRh_eq g_err ⟨r_h, hr_h⟩
    have hob := horth_b r_h hr_h
    change b ((v_h + y_h.val) - u_h) r_h = 0
    simp only [map_sub, map_add, sub_apply, add_apply] at hy_eq ⊢
    linarith
  · have hdecomp : u - w_h.val = (u - v_h) - y_h.val := by
      change u - (v_h + y_h.val) = (u - v_h) - y_h.val
      abel
    calc ‖u - w_h.val‖ = ‖(u - v_h) - y_h.val‖ := by rw [hdecomp]
      _ ≤ ‖u - v_h‖ + ‖y_h.val‖ := norm_sub_le _ _
      _ ≤ ‖u - v_h‖ + (‖b‖ / βh) * ‖u - v_h‖ := by gcongr
      _ = (1 + ‖b‖ / βh) * ‖u - v_h‖ := by ring

/-- **Brezzi–Falk Mixed Finite Element Primal Error Bound.** For continuous saddle-point solution
`(u, p)` and discrete saddle-point solution `(u_h, p_h) ∈ V_h × Q_h` under discrete kernel
coercivity `αh > 0` on `Z_h = b.discreteConstraintKer V_h Q_h` and discrete LBB constant
`βh > 0`, every `v_h ∈ V_h` and `q_h ∈ Q_h` satisfy
`‖u - u_h‖ ≤ (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖ + (‖b‖ / αh) * ‖p - q_h‖`. -/
theorem mixed_primal_error_le {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} [CompleteSpace V_h] {Q_h : Submodule ℝ Q} [CompleteSpace Q_h]
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u u_h : V} {p p_h : Q} {αh βh : ℝ}
    (hu_eq : ∀ v : V, a u v + b v p = f v) (hb_eq : ∀ q : Q, b u q = g q)
    (hu_h_mem : u_h ∈ V_h) (hp_h_mem : p_h ∈ Q_h)
    (hu_h_eq : ∀ v_h ∈ V_h, a u_h v_h + b v_h p_h = f v_h)
    (hb_h_eq : ∀ q_h ∈ Q_h, b u_h q_h = g q_h)
    (hαh : 0 < αh)
    (ha_h : ∀ z_h ∈ b.discreteConstraintKer V_h Q_h, αh * ‖(z_h : V)‖ ^ 2 ≤ a z_h z_h)
    (hb_h : (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith βh)
    {v_h : V} (hv_h : v_h ∈ V_h) {q_h : Q} (hq_h : q_h ∈ Q_h) :
    ‖u - u_h‖ ≤ (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖ +
      (‖b‖ / αh) * ‖p - q_h‖ := by
  have horth_b : ∀ r_h ∈ Q_h, b u r_h = b u_h r_h := fun r_h hr_h ↦
    (hb_eq r_h).trans (hb_h_eq r_h hr_h).symm
  obtain ⟨w_h, hz_mem, hw_bound⟩ :=
    exists_discrete_constraint_lift b V_h Q_h hb_h hu_h_mem hv_h horth_b
  let z_h : V_h := ⟨w_h.val - u_h, Submodule.sub_mem V_h w_h.property hu_h_mem⟩
  have hz_bound : ‖z_h.val‖ ≤ (‖a‖ / αh) * ‖u - w_h.val‖ + (‖b‖ / αh) * ‖p - q_h‖ := by
    by_cases hz0 : z_h.val = 0
    · rw [hz0, norm_zero]
      positivity
    · have hz_pos : 0 < ‖z_h.val‖ := norm_pos_iff.mpr hz0
      have horth_a : a (u - u_h) z_h.val + b z_h.val (p - p_h) = 0 := by
        have hc := hu_eq z_h.val
        have hd := hu_h_eq z_h.val z_h.property
        simp only [map_sub, sub_apply]
        linarith
      have hb_zh_diff : b z_h.val (q_h - p_h) = 0 :=
        (mem_discreteConstraintKer_iff.mp hz_mem) (q_h - p_h)
          (Submodule.sub_mem Q_h hq_h hp_h_mem)
      have hazz_eq : a z_h.val z_h.val = a (w_h.val - u) z_h.val - b z_h.val (p - q_h) := by
        have hz_val : z_h.val = (w_h.val - u) + (u - u_h) := by
          change w_h.val - u_h = (w_h.val - u) + (u - u_h)
          abel
        have hp_val : p - p_h = (p - q_h) + (q_h - p_h) := by abel
        have ha_split : a z_h.val z_h.val = a (w_h.val - u) z_h.val + a (u - u_h) z_h.val := by
          have hfun : a z_h.val = a (w_h.val - u) + a (u - u_h) := by rw [hz_val, map_add]
          exact congr($hfun z_h.val)
        calc a z_h.val z_h.val = a (w_h.val - u) z_h.val + a (u - u_h) z_h.val := ha_split
          _ = a (w_h.val - u) z_h.val - b z_h.val (p - p_h) := by linarith
          _ = a (w_h.val - u) z_h.val - (b z_h.val (p - q_h) + b z_h.val (q_h - p_h)) := by
              rw [hp_val, map_add]
          _ = a (w_h.val - u) z_h.val - b z_h.val (p - q_h) := by rw [hb_zh_diff, add_zero]
      have hsq : αh * ‖z_h.val‖ ^ 2 ≤ (‖a‖ * ‖u - w_h.val‖ + ‖b‖ * ‖p - q_h‖) * ‖z_h.val‖ := by
        calc αh * ‖z_h.val‖ ^ 2 ≤ a z_h.val z_h.val := ha_h z_h hz_mem
          _ = a (w_h.val - u) z_h.val - b z_h.val (p - q_h) := hazz_eq
          _ ≤ ‖a (w_h.val - u) z_h.val - b z_h.val (p - q_h)‖ := by
              rw [Real.norm_eq_abs]
              exact le_abs_self _
          _ ≤ ‖a (w_h.val - u) z_h.val‖ + ‖b z_h.val (p - q_h)‖ := norm_sub_le _ _
          _ ≤ ‖a‖ * ‖w_h.val - u‖ * ‖z_h.val‖ + ‖b‖ * ‖z_h.val‖ * ‖p - q_h‖ :=
              add_le_add (a.le_opNorm₂ _ _) (b.le_opNorm₂ _ _)
          _ = (‖a‖ * ‖u - w_h.val‖ + ‖b‖ * ‖p - q_h‖) * ‖z_h.val‖ := by
              rw [norm_sub_rev w_h.val u]
              ring
      have hlin : αh * ‖z_h.val‖ ≤ ‖a‖ * ‖u - w_h.val‖ + ‖b‖ * ‖p - q_h‖ := by
        refine le_of_mul_le_mul_right ?_ hz_pos
        simpa [sq, mul_assoc] using hsq
      rw [← le_div_iff₀' hαh] at hlin
      calc ‖z_h.val‖ ≤ (‖a‖ * ‖u - w_h.val‖ + ‖b‖ * ‖p - q_h‖) / αh := hlin
        _ = (‖a‖ / αh) * ‖u - w_h.val‖ + (‖b‖ / αh) * ‖p - q_h‖ := by
            simp only [div_eq_mul_inv]
            ring
  have hdecomp : u - u_h = (u - w_h.val) + z_h.val := by
    change u - u_h = (u - w_h.val) + (w_h.val - u_h)
    abel
  have haαnonneg : 0 ≤ 1 + ‖a‖ / αh := by positivity
  calc ‖u - u_h‖ = ‖(u - w_h.val) + z_h.val‖ := by rw [hdecomp]
    _ ≤ ‖u - w_h.val‖ + ‖z_h.val‖ := norm_add_le _ _
    _ ≤ ‖u - w_h.val‖ + ((‖a‖ / αh) * ‖u - w_h.val‖ + (‖b‖ / αh) * ‖p - q_h‖) := by gcongr
    _ = (1 + ‖a‖ / αh) * ‖u - w_h.val‖ + (‖b‖ / αh) * ‖p - q_h‖ := by ring
    _ ≤ (1 + ‖a‖ / αh) * ((1 + ‖b‖ / βh) * ‖u - v_h‖) + (‖b‖ / αh) * ‖p - q_h‖ := by gcongr
    _ = (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖ + (‖b‖ / αh) * ‖p - q_h‖ := by ring

/-- **Brezzi–Falk Mixed Finite Element Multiplier Error Bound.** Under the discrete LBB condition
with constant `βh > 0`, every `q_h ∈ Q_h` satisfies
`‖p - p_h‖ ≤ (‖a‖ / βh) * ‖u - u_h‖ + (1 + ‖b‖ / βh) * ‖p - q_h‖`. -/
theorem mixed_multiplier_error_le {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} {Q_h : Submodule ℝ Q}
    {f : StrongDual ℝ V} {u u_h : V} {p p_h : Q} {βh : ℝ}
    (hu_eq : ∀ v : V, a u v + b v p = f v)
    (hp_h_mem : p_h ∈ Q_h)
    (hu_h_eq : ∀ v_h ∈ V_h, a u_h v_h + b v_h p_h = f v_h)
    (hb_h : (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith βh)
    {q_h : Q} (hq_h : q_h ∈ Q_h) :
    ‖p - p_h‖ ≤ (‖a‖ / βh) * ‖u - u_h‖ + (1 + ‖b‖ / βh) * ‖p - q_h‖ := by
  let b_h := b.bilinearComp V_h.subtypeL Q_h.subtypeL
  let e_p : Q_h := ⟨q_h - p_h, Submodule.sub_mem Q_h hq_h hp_h_mem⟩
  have hflip_bound : ‖b_h.flip e_p‖ ≤ ‖a‖ * ‖u - u_h‖ + ‖b‖ * ‖p - q_h‖ := by
    refine (b_h.flip e_p).opNorm_le_bound (by positivity) fun w ↦ ?_
    have horth : a (u - u_h) w.val + b w.val (p - p_h) = 0 := by
      have hc := hu_eq w.val
      have hd := hu_h_eq w.val w.property
      simp only [map_sub, sub_apply]
      linarith
    have hbw : b w.val e_p.val = b w.val (q_h - p) - a (u - u_h) w.val := by
      have hp_split : e_p.val = (q_h - p) + (p - p_h) := by
        change q_h - p_h = (q_h - p) + (p - p_h)
        abel
      rw [hp_split, map_add]
      linarith
    calc ‖b_h.flip e_p w‖ = ‖b w.val e_p.val‖ := rfl
      _ = ‖b w.val (q_h - p) - a (u - u_h) w.val‖ := by rw [hbw]
      _ ≤ ‖b w.val (q_h - p)‖ + ‖a (u - u_h) w.val‖ := norm_sub_le _ _
      _ ≤ ‖b‖ * ‖w.val‖ * ‖q_h - p‖ + ‖a‖ * ‖u - u_h‖ * ‖w.val‖ :=
          add_le_add (b.le_opNorm₂ _ _) (a.le_opNorm₂ _ _)
      _ = (‖a‖ * ‖u - u_h‖ + ‖b‖ * ‖p - q_h‖) * ‖w‖ := by
          rw [norm_sub_rev q_h p, ← Submodule.norm_coe]
          ring
  have hep_norm : ‖q_h - p_h‖ ≤ (‖a‖ / βh) * ‖u - u_h‖ + (‖b‖ / βh) * ‖p - q_h‖ := by
    have h1 : βh * ‖q_h - p_h‖ ≤ ‖a‖ * ‖u - u_h‖ + ‖b‖ * ‖p - q_h‖ :=
      (hb_h.mul_norm_le e_p).trans hflip_bound
    rw [← le_div_iff₀' hb_h.pos] at h1
    calc ‖q_h - p_h‖ ≤ (‖a‖ * ‖u - u_h‖ + ‖b‖ * ‖p - q_h‖) / βh := h1
      _ = (‖a‖ / βh) * ‖u - u_h‖ + (‖b‖ / βh) * ‖p - q_h‖ := by
          simp only [div_eq_mul_inv]
          ring
  have hp_decomp : p - p_h = (p - q_h) + (q_h - p_h) := by abel
  calc ‖p - p_h‖ = ‖(p - q_h) + (q_h - p_h)‖ := by rw [hp_decomp]
    _ ≤ ‖p - q_h‖ + ‖q_h - p_h‖ := norm_add_le _ _
    _ ≤ ‖p - q_h‖ + ((‖a‖ / βh) * ‖u - u_h‖ + (‖b‖ / βh) * ‖p - q_h‖) := by gcongr
    _ = (‖a‖ / βh) * ‖u - u_h‖ + (1 + ‖b‖ / βh) * ‖p - q_h‖ := by ring

/-- **Kernel-Conforming Mixed Primal Error Decoupling.** When the discrete constraint kernel
embeds into the continuous constraint kernel (`Z_h ⊆ b.ker`), the primal mixed error `‖u - u_h‖`
decouples completely from the multiplier approximation error:
`‖u - u_h‖ ≤ (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖` for all `v_h ∈ V_h`. -/
theorem mixed_primal_error_le_of_kernel_conforming
    {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} [CompleteSpace V_h] {Q_h : Submodule ℝ Q} [CompleteSpace Q_h]
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u u_h : V} {p p_h : Q} {αh βh : ℝ}
    (hu_eq : ∀ v : V, a u v + b v p = f v) (hb_eq : ∀ q : Q, b u q = g q)
    (hu_h_mem : u_h ∈ V_h) (hp_h_mem : p_h ∈ Q_h)
    (hu_h_eq : ∀ v_h ∈ V_h, a u_h v_h + b v_h p_h = f v_h)
    (hb_h_eq : ∀ q_h ∈ Q_h, b u_h q_h = g q_h)
    (hαh : 0 < αh)
    (ha_h : ∀ z_h ∈ b.discreteConstraintKer V_h Q_h, αh * ‖(z_h : V)‖ ^ 2 ≤ a z_h z_h)
    (hb_h : (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith βh)
    (hconf : ∀ z_h ∈ b.discreteConstraintKer V_h Q_h, (z_h : V) ∈ b.ker)
    {v_h : V} (hv_h : v_h ∈ V_h) :
    ‖u - u_h‖ ≤ (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖ := by
  have horth_b : ∀ r_h ∈ Q_h, b u r_h = b u_h r_h := fun r_h hr_h ↦
    (hb_eq r_h).trans (hb_h_eq r_h hr_h).symm
  obtain ⟨w_h, hz_mem, hw_bound⟩ :=
    exists_discrete_constraint_lift b V_h Q_h hb_h hu_h_mem hv_h horth_b
  let z_h : V_h := ⟨w_h.val - u_h, Submodule.sub_mem V_h w_h.property hu_h_mem⟩
  have hz_bound : ‖z_h.val‖ ≤ (‖a‖ / αh) * ‖u - w_h.val‖ := by
    by_cases hz0 : z_h.val = 0
    · rw [hz0, norm_zero]
      positivity
    · have hz_pos : 0 < ‖z_h.val‖ := norm_pos_iff.mpr hz0
      have hz_ker : z_h.val ∈ b.ker := hconf z_h hz_mem
      have hb_zp : b z_h.val p = 0 := by
        have hk : b z_h.val = 0 := hz_ker
        simp [hk]
      have hb_zph : b z_h.val p_h = 0 := (mem_discreteConstraintKer_iff.mp hz_mem) p_h hp_h_mem
      have horth_a : a (u - u_h) z_h.val = 0 := by
        have hc := hu_eq z_h.val
        have hd := hu_h_eq z_h.val z_h.property
        simp only [map_sub, sub_apply]
        linarith
      have hazz_eq : a z_h.val z_h.val = a (w_h.val - u) z_h.val := by
        have hz_val : z_h.val = (w_h.val - u) + (u - u_h) := by
          change w_h.val - u_h = (w_h.val - u) + (u - u_h)
          abel
        have ha_split : a z_h.val z_h.val = a (w_h.val - u) z_h.val + a (u - u_h) z_h.val := by
          have hfun : a z_h.val = a (w_h.val - u) + a (u - u_h) := by rw [hz_val, map_add]
          exact congr($hfun z_h.val)
        linarith
      have hsq : αh * ‖z_h.val‖ ^ 2 ≤ ‖a‖ * ‖u - w_h.val‖ * ‖z_h.val‖ := by
        calc αh * ‖z_h.val‖ ^ 2 ≤ a z_h.val z_h.val := ha_h z_h hz_mem
          _ = a (w_h.val - u) z_h.val := hazz_eq
          _ ≤ ‖a (w_h.val - u) z_h.val‖ := by
              rw [Real.norm_eq_abs]
              exact le_abs_self _
          _ ≤ ‖a‖ * ‖w_h.val - u‖ * ‖z_h.val‖ := a.le_opNorm₂ _ _
          _ = ‖a‖ * ‖u - w_h.val‖ * ‖z_h.val‖ := by rw [norm_sub_rev w_h.val u]
      have hlin : αh * ‖z_h.val‖ ≤ ‖a‖ * ‖u - w_h.val‖ := by
        refine le_of_mul_le_mul_right ?_ hz_pos
        simpa [sq, mul_assoc] using hsq
      rw [← le_div_iff₀' hαh] at hlin
      calc ‖z_h.val‖ ≤ (‖a‖ * ‖u - w_h.val‖) / αh := hlin
        _ = (‖a‖ / αh) * ‖u - w_h.val‖ := by
            simp only [div_eq_mul_inv]
            ring
  have hdecomp : u - u_h = (u - w_h.val) + z_h.val := by
    change u - u_h = (u - w_h.val) + (w_h.val - u_h)
    abel
  have haαnonneg : 0 ≤ 1 + ‖a‖ / αh := by positivity
  calc ‖u - u_h‖ = ‖(u - w_h.val) + z_h.val‖ := by rw [hdecomp]
    _ ≤ ‖u - w_h.val‖ + ‖z_h.val‖ := norm_add_le _ _
    _ ≤ ‖u - w_h.val‖ + (‖a‖ / αh) * ‖u - w_h.val‖ := by gcongr
    _ = (1 + ‖a‖ / αh) * ‖u - w_h.val‖ := by ring
    _ ≤ (1 + ‖a‖ / αh) * ((1 + ‖b‖ / βh) * ‖u - v_h‖) :=
        mul_le_mul_of_nonneg_left hw_bound haαnonneg
    _ = (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖ := by ring

end MixedError

/-! ### 3. Domain-Authentic Brezzi Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Nontrivial Brezzi primal form `(u, v) ↦ u 0 * v 0 - u 1 * v 1` on `EuclideanSpace ℝ (Fin 2)`,
indefinite on the full space `V` yet coercive with constant `1` on `brezziConstraintWitness.ker`. -/
abbrev brezziPrimalFormWitness :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  indefiniteInfSupWitness

/-- Nontrivial Brezzi constraint form `(v, q) ↦ v 1 * q` on `EuclideanSpace ℝ (Fin 2) × ℝ`, whose
kernel is `{v | v 1 = 0}`. -/
def brezziConstraintWitness :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ContinuousLinearMap.id ℝ ℝ)

/-- Definitional unfolding of `ContinuousLinearMap.brezziConstraintWitness`. -/
lemma brezziConstraintWitness_def :
    brezziConstraintWitness =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ContinuousLinearMap.id ℝ ℝ) := by rfl

/-- Coordinate formula for `ContinuousLinearMap.brezziConstraintWitness`. -/
@[simp, grind =]
lemma brezziConstraintWitness_apply (v : EuclideanSpace ℝ (Fin 2)) (q : ℝ) :
    brezziConstraintWitness v q = v 1 * q := by
  simp [brezziConstraintWitness_def, mul_comm]

/-- Active non-vacuity witness for Brezzi's saddle-point theorem: `brezziPrimalFormWitness` is NOT
coercive on `EuclideanSpace ℝ (Fin 2)`, yet is coercive with constant `1` on
`brezziConstraintWitness.ker`, while `brezziConstraintWitness.flip` satisfies the LBB condition
with constant `1`. -/
theorem brezziWitness_hypotheses :
    ¬ IsCoercive brezziPrimalFormWitness ∧
      (∀ v ∈ brezziConstraintWitness.ker, 1 * ‖v‖ ^ 2 ≤ brezziPrimalFormWitness v v) ∧
      brezziConstraintWitness.flip.SatisfiesInfSupWith 1 := by
  refine ⟨not_isCoercive_indefiniteInfSupWitness, ?_, ?_⟩
  · intro v hv
    have hv1 : v 1 = 0 := by
      have hk : brezziConstraintWitness v = 0 := hv
      simpa using congr($hk 1)
    rw [one_mul, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, indefiniteInfSupWitness_apply]
    change ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 ≤ v 0 * v 0 - v 1 * v 1
    rw [hv1]
    simp only [norm_zero, Real.norm_eq_abs, sq_abs]
    ring_nf
    exact le_rfl
  · rw [satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun q ↦ ?_⟩
    rw [one_mul]
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁norm : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change ‖e₁ 0‖ ^ 2 + ‖e₁ 1‖ ^ 2 = 1
        simp [e₁]
      nlinarith [norm_nonneg e₁, sq_nonneg (‖e₁‖ - 1)]
    calc ‖q‖ = ‖brezziConstraintWitness.flip q e₁‖ := by simp [e₁]
      _ ≤ ‖brezziConstraintWitness.flip q‖ * ‖e₁‖ :=
          (brezziConstraintWitness.flip q).le_opNorm e₁
      _ = ‖brezziConstraintWitness.flip q‖ := by rw [he₁norm, mul_one]

end Witnesses

end ContinuousLinearMap

end
