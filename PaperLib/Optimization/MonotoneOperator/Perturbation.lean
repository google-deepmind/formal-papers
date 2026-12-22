module

public import PaperLib.Analysis.FormalizedPaper.XuRecurrence
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Monotone Operator Perturbations, Weighted Metrics, Inexact Quasi-Fejér, and Halpern Convergence

Reusable perturbation, weighted-metric, and convergence theory for maximally monotone and
nonexpansive operators on real inner product and Hilbert spaces:

1. **Full-domain Lipschitz sums, strong-monotonicity shifts, and binary products**:
   Bauschke–Combettes maximal monotonicity of $A + G$ for maximally monotone $A$ and full-domain
   Lipschitz monotone $G$ (`IsMaximalMonotone.add_ofFun_of_lipschitzWith`), maximality of
   $A - \mu I$ for $\mu$-strongly monotone maximally monotone $A$
   (`IsMaximalMonotone.sub_smul_id_of_isSetStronglyMonotone`), and coordinatewise $L^2$-binary
   products (`prodPairOp`, `IsMaximalMonotone.prodPairOp`).
2. **Weighted metric-operator monotonicity, firm nonexpansiveness, and preconditioned transfer**:
   `IsMetricMonotone`, `IsMetricMaximalMonotone`, `IsMetricStronglyMonotone`,
   `IsMetricFirmlyNonexpansive`, `IsMetricAveraged`, continuous linear invertibility of metric
   operators (`IsMetricOperator.bijective`, `IsMetricOperator.toContinuousLinearEquiv`),
   equivalence between `P`-maximal monotonicity and maximal monotonicity of `P ∘ A`, closure under
   `P`-monotone Lipschitz perturbations and value shifts, and the preconditioned transfer theorem
   for warped resolvents $K(z - T z) \in M(T z)$ with $W = P K$.
3. **Inexact quasi-Fejér weak convergence and proximal point convergence**:
   weak-to-strong upgrade in finite dimensions
   (`tendsto_of_tendsto_toWeakSpace_of_finiteDimensional`), Opial weak convergence for firmly
   nonexpansive iterations with summable additive errors
   (`existsUnique_mem_and_tendsto_toWeakSpace_of_inexact_firmlyNonexpansive`), and weak/strong
   convergence of exact resolvent iterations
   (`existsUnique_mem_and_tendsto_toWeakSpace_iterate_resolvent`).
4. **Vanishing-input contractions and Halpern–Wittmann strong convergence**:
   linear contraction with vanishing additive forcing (`tendsto_zero_of_le_mul_add_vanishing`),
   closedness and convexity of fixed-point sets of $1$-Lipschitz maps, and Halpern–Wittmann strong
   convergence (`halpernIter`, `tendsto_halpernIter_nearestPointProj`).
5. **Non-vacuity and hypothesis-sharpness witnesses**.

## Main declarations

- Perturbations & binary products: `IsMaximalMonotone.add_ofFun_of_lipschitzWith`,
  `IsMaximalMonotone.sub_smul_id_of_isSetStronglyMonotone`, `prodPairOp`, `prodPairOp_def`,
  `mem_prodPairOp_iff`, `isSetMonotone_prodPairOp`, `IsMaximalMonotone.prodPairOp`.
- Weighted metric monotonicity & transfer: `IsMetricMonotone`, `isMetricMonotone_ofFun_iff`,
  `isMetricMonotone_ofFun_id_iff`, `IsMetricMonotone.ofFun_add`, `IsMetricMonotone.ofFun_smul`,
  `IsMetricMaximalMonotone`, `IsMetricStronglyMonotone`, `IsMetricFirmlyNonexpansive`,
  `IsMetricAveraged`, `isMetricFirmlyNonexpansive_iff_two_smul_sub_id_nonexpansive`,
  `IsMetricFirmlyNonexpansive.isMetricAveraged_half`, `bijective_of_coercive`,
  `IsMetricOperator.bijective`, `IsMetricOperator.toContinuousLinearEquiv`,
  `isMetricMaximalMonotone_iff_image`, `isMetricMaximalMonotone_add_ofFun_of_lipschitzWith`,
  `IsMetricMaximalMonotone.shiftValOp`, `isMetricMaximalMonotone_preimage_of_comp`,
  `isMetricFirmlyNonexpansive_of_warped_resolvent`, `isMetricAveraged_half_of_warped_resolvent`.
- Inexact quasi-Fejér & proximal point: `tendsto_of_tendsto_toWeakSpace_of_finiteDimensional`,
  `existsUnique_mem_and_tendsto_toWeakSpace_of_inexact_firmlyNonexpansive`,
  `existsUnique_mem_and_tendsto_of_inexact_firmlyNonexpansive_of_finiteDimensional`,
  `existsUnique_mem_and_tendsto_toWeakSpace_iterate_resolvent`,
  `existsUnique_mem_and_tendsto_iterate_resolvent_of_finiteDimensional`.
- Vanishing-input contraction & Halpern–Wittmann: `tendsto_zero_of_le_mul_add_vanishing`,
  `isClosed_fixedPoints_of_lipschitzWith_one`, `convex_fixedPoints_of_lipschitzWith_one`,
  `halpernIter`, `halpernIter_def`, `halpernIter_zero`, `halpernIter_succ`,
  `tendsto_halpernIter_nearestPointProj`.
- Witness: `vanishing_input_contraction_sharpness_kappa_one`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer, Cham, 2017, doi:10.1007/978-3-319-48311-5.
* Haïm Brézis, *Opérateurs maximaux monotones et semi-groupes de contractions dans les espaces de
  Hilbert*, North-Holland, Amsterdam, 1973, doi:10.1016/s0304-0208(08)x7125-7.
* Benjamin R. Halpern, *Fixed points of nonexpanding maps*, Bulletin of the American Mathematical
  Society (1967), doi:10.1090/s0002-9904-1967-11864-0.
* Patrick L. Combettes and Bằng Công Vũ, *Variable metric quasi-Fejér monotonicity*, Nonlinear
  Analysis (2012), doi:10.1016/j.na.2012.09.008.
* Andrzej Cegielski, *Iterative Methods for Fixed Point Problems in Hilbert Spaces*,
  Springer-Verlag, Berlin, 2012, doi:10.1007/978-3-642-30901-4.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Full-Domain Lipschitz Perturbations, Strong-Monotonicity Shifts, and Binary Products -/

section PerturbationAndProduct

variable {H H₁ H₂ : Type*}

/-- Coordinatewise $L^2$-binary product operator on `WithLp 2 (H₁ × H₂)`. -/
@[expose] def prodPairOp (A : H₁ → Set H₁) (B : H₂ → Set H₂) (z : WithLp 2 (H₁ × H₂)) :
    Set (WithLp 2 (H₁ × H₂)) :=
  {w | w.ofLp.1 ∈ A z.ofLp.1 ∧ w.ofLp.2 ∈ B z.ofLp.2}

/-- Definitional unfolding of `MonotoneOperator.prodPairOp`. -/
theorem prodPairOp_def (A : H₁ → Set H₁) (B : H₂ → Set H₂) (z : WithLp 2 (H₁ × H₂)) :
    prodPairOp A B z = {w | w.ofLp.1 ∈ A z.ofLp.1 ∧ w.ofLp.2 ∈ B z.ofLp.2} := rfl

/-- Membership characterization for `MonotoneOperator.prodPairOp`. -/
@[simp, grind =]
theorem mem_prodPairOp_iff {A : H₁ → Set H₁} {B : H₂ → Set H₂} {z w : WithLp 2 (H₁ × H₂)} :
    w ∈ prodPairOp A B z ↔ w.ofLp.1 ∈ A z.ofLp.1 ∧ w.ofLp.2 ∈ B z.ofLp.2 := Iff.rfl

section PairMonotonicity

variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The binary $L^2$-product of two monotone operators is monotone. -/
theorem isSetMonotone_prodPairOp {A : H₁ → Set H₁} {B : H₂ → Set H₂}
    (hA : IsSetMonotone A) (hB : IsSetMonotone B) :
    IsSetMonotone (prodPairOp A B) := by
  intro x y u v hu hv
  rw [WithLp.prod_inner_apply]
  exact add_nonneg (hA hu.1 hv.1) (hB hu.2 hv.2)

/-- The binary $L^2$-product of two maximally monotone operators is maximally monotone. -/
theorem IsMaximalMonotone.prodPairOp {A : H₁ → Set H₁} {B : H₂ → Set H₂}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) :
    IsMaximalMonotone (MonotoneOperator.prodPairOp A B) := by
  refine ⟨isSetMonotone_prodPairOp hA.isSetMonotone hB.isSetMonotone, fun x u h ↦ ?_⟩
  have h1 : u.ofLp.1 ∈ A x.ofLp.1 := by
    refine hA.mem_of_monotone fun y₁ v₁ hv₁ ↦ ?_
    by_contra hlt
    push Not at hlt
    by_cases hu2 : u.ofLp.2 ∈ B x.ofLp.2
    · have hnn := h (y := WithLp.toLp 2 (y₁, x.ofLp.2)) (v := WithLp.toLp 2 (v₁, u.ofLp.2))
        ⟨hv₁, hu2⟩
      rw [WithLp.prod_inner_apply] at hnn
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, sub_self, inner_zero_left,
        add_zero] at hnn
      exact not_lt_of_ge hnn hlt
    · have hnot2 : ¬ ∀ ⦃y₂ v₂ : H₂⦄, v₂ ∈ B y₂ → 0 ≤ ⟪x.ofLp.2 - y₂, u.ofLp.2 - v₂⟫_ℝ :=
        fun hm ↦ hu2 (hB.mem_of_monotone hm)
      push Not at hnot2
      obtain ⟨y₂, v₂, hv₂, hlt₂⟩ := hnot2
      have hnn := h (y := WithLp.toLp 2 (y₁, y₂)) (v := WithLp.toLp 2 (v₁, v₂)) ⟨hv₁, hv₂⟩
      rw [WithLp.prod_inner_apply] at hnn
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at hnn
      linarith
  have h2 : u.ofLp.2 ∈ B x.ofLp.2 := by
    refine hB.mem_of_monotone fun y₂ v₂ hv₂ ↦ ?_
    have hnn := h (y := WithLp.toLp 2 (x.ofLp.1, y₂)) (v := WithLp.toLp 2 (u.ofLp.1, v₂))
      ⟨h1, hv₂⟩
    rw [WithLp.prod_inner_apply] at hnn
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, sub_self, inner_zero_left,
      zero_add] at hnn
    exact hnn
  exact ⟨h1, h2⟩

end PairMonotonicity

section HilbertPerturbations

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Full-domain Lipschitz monotone perturbation theorem**: if $A : H \to \mathcal{P}(H)$ is
maximally monotone on a real Hilbert space and $G : H \to H$ is monotone and $K$-Lipschitz, then
$A + G$ is maximally monotone. -/
theorem IsMaximalMonotone.add_ofFun_of_lipschitzWith {A : H → Set H} (hA : IsMaximalMonotone A)
    {G : H → H} {K : ℝ≥0} (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith K G) :
    IsMaximalMonotone (opAdd A (ofFun G)) := by
  have hmono : IsSetMonotone (opAdd A (ofFun G)) :=
    isSetMonotone_opAdd hA.isSetMonotone (isSetMonotone_ofFun_iff.mpr hG_mono)
  let γ : ℝ := ((K : ℝ) + 1)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr (by positivity)
  have hγK_lt : γ * (K : ℝ) < 1 := by
    dsimp only [γ]
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  let q : ℝ≥0 := ⟨γ * (K : ℝ), mul_nonneg hγ_pos.le K.coe_nonneg⟩
  have hq_lt : q < 1 := by exact_mod_cast hγK_lt
  have hsurj_scaled : ∀ y : H, ∃ x : H,
      y - x ∈ MonotoneOperator.opSmul γ (opAdd A (ofFun G)) x := by
    intro y
    let Φ : H → H := fun x ↦ resolvent A γ (y - γ • G x)
    have hΦ_lip : LipschitzWith q Φ := by
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
      have hres := (hA.isFirmlyNonexpansive_resolvent hγ_pos).lipschitzWith_one.dist_le_mul
        (y - γ • G x₁) (y - γ • G x₂)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hres
      have hsub : (y - γ • G x₁) - (y - γ • G x₂) = -(γ • (G x₁ - G x₂)) := by
        rw [smul_sub]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le] at hres
      have hG := hG_lip.dist_le_mul x₁ x₂
      rw [dist_eq_norm, dist_eq_norm] at hG
      change dist (Φ x₁) (Φ x₂) ≤ (γ * (K : ℝ)) * dist x₁ x₂
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖Φ x₁ - Φ x₂‖ ≤ γ * ‖G x₁ - G x₂‖ := hres
        _ ≤ γ * ((K : ℝ) * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hG hγ_pos.le
        _ = (γ * (K : ℝ)) * ‖x₁ - x₂‖ := by ring
    have hcontr : ContractingWith q Φ := ⟨hq_lt, hΦ_lip⟩
    let x : H := hcontr.fixedPoint Φ
    have hx_fix : Φ x = x := hcontr.fixedPoint_isFixedPt
    have hmemA : γ⁻¹ • ((y - γ • G x) - x) ∈ A x := by
      have h := hA.sub_resolvent_mem hγ_pos (y - γ • G x)
      change γ⁻¹ • ((y - γ • G x) - Φ x) ∈ A (Φ x) at h
      rwa [hx_fix] at h
    refine ⟨x, γ⁻¹ • ((y - γ • G x) - x) + G x,
      ⟨γ⁻¹ • ((y - γ • G x) - x), hmemA, G x, rfl, rfl⟩, ?_⟩
    dsimp only
    rw [smul_add, smul_inv_smul₀ hγ_pos.ne']
    abel
  have hmax_scaled : IsMaximalMonotone (MonotoneOperator.opSmul γ (opAdd A (ofFun G))) :=
    (isSetMonotone_opSmul hγ_pos.le hmono).isMaximalMonotone_of_surjective_id_add hsurj_scaled
  have hback := hmax_scaled.opSmul (inv_pos.mpr hγ_pos)
  rwa [opSmul_smul, inv_mul_cancel₀ hγ_pos.ne', opSmul_one] at hback

/-- If $A : H \to \mathcal{P}(H)$ is maximally monotone and $\mu$-strongly monotone ($\mu \ge 0$)
on a real Hilbert space, then the shifted operator $A - \mu I$ is maximally monotone. -/
theorem IsMaximalMonotone.sub_smul_id_of_isSetStronglyMonotone {A : H → Set H} {μ : ℝ}
    (hA : IsMaximalMonotone A) (hμ : 0 ≤ μ) (hstrong : IsSetStronglyMonotone μ A) :
    IsMaximalMonotone (opAdd A (ofFun fun x ↦ -(μ • x))) := by
  have hmono : IsSetMonotone (opAdd A (ofFun fun x ↦ -(μ • x))) :=
    isSetStronglyMonotone_iff_sub_smul_id.mp hstrong
  let γ : ℝ := (μ + 1)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr (by linarith)
  have h1m_pos : 0 < 1 - γ * μ := by
    have hlt : γ * μ < 1 := by
      dsimp only [γ]
      rw [inv_mul_lt_iff₀ (by linarith)]
      linarith
    linarith
  have hsurj_scaled : ∀ y : H, ∃ x : H,
      y - x ∈ MonotoneOperator.opSmul γ (opAdd A (ofFun fun x ↦ -(μ • x))) x := by
    intro y
    let α : ℝ := γ / (1 - γ * μ)
    have hα_pos : 0 < α := div_pos hγ_pos h1m_pos
    let x : H := resolvent A α ((1 - γ * μ)⁻¹ • y)
    have hu : α⁻¹ • ((1 - γ * μ)⁻¹ • y - x) ∈ A x := hA.sub_resolvent_mem hα_pos _
    refine ⟨x, α⁻¹ • ((1 - γ * μ)⁻¹ • y - x) + -(μ • x),
      ⟨α⁻¹ • ((1 - γ * μ)⁻¹ • y - x), hu, -(μ • x), rfl, rfl⟩, ?_⟩
    dsimp only
    rw [smul_add, smul_neg, smul_smul, smul_sub, smul_smul, smul_smul]
    have h1 : γ * α⁻¹ * (1 - γ * μ)⁻¹ = 1 := by
      dsimp only [α]
      field_simp [hγ_pos.ne', h1m_pos.ne']
    have h2 : γ * α⁻¹ = 1 - γ * μ := by
      dsimp only [α]
      field_simp [hγ_pos.ne', h1m_pos.ne']
    rw [h1, h2, one_smul, sub_smul, one_smul]
    abel
  have hmax_scaled :
      IsMaximalMonotone (MonotoneOperator.opSmul γ (opAdd A (ofFun fun x ↦ -(μ • x)))) :=
    (isSetMonotone_opSmul hγ_pos.le hmono).isMaximalMonotone_of_surjective_id_add hsurj_scaled
  have hback := hmax_scaled.opSmul (inv_pos.mpr hγ_pos)
  rwa [opSmul_smul, inv_mul_cancel₀ hγ_pos.ne', opSmul_one] at hback

end HilbertPerturbations

end PerturbationAndProduct

/-! ### Metric-Operator Monotonicity, Firm Nonexpansiveness, and Preconditioned Transfer -/

section WeightedMetricMonotonicity

section WeightedDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *$W$-monotone* with respect to a linear
operator $W : H \to_L H$ if $\langle x - y, W(u - v) \rangle \ge 0$ for all $(x, u), (y, v) \in
\mathrm{gra}(A)$. -/
@[expose] def IsMetricMonotone (W : H →L[ℝ] H) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → 0 ≤ ⟪x - y, W (u - v)⟫_ℝ

/-- Definitional unfolding of `MonotoneOperator.IsMetricMonotone`. -/
theorem isMetricMonotone_def (W : H →L[ℝ] H) (A : H → Set H) :
    IsMetricMonotone W A ↔ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → 0 ≤ ⟪x - y, W (u - v)⟫_ℝ :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsMetricMonotone`. -/
@[simp, grind =]
theorem isMetricMonotone_iff {W : H →L[ℝ] H} {A : H → Set H} :
    IsMetricMonotone W A ↔ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → 0 ≤ ⟪x - y, W (u - v)⟫_ℝ :=
  Iff.rfl

/-- Specialization of `IsMetricMonotone` to a single-valued map `ofFun f`. -/
theorem isMetricMonotone_ofFun_iff {W : H →L[ℝ] H} {f : H → H} :
    IsMetricMonotone W (ofFun f) ↔ ∀ x y : H, 0 ≤ ⟪x - y, W (f x - f y)⟫_ℝ := by
  simp [isMetricMonotone_iff, mem_ofFun_iff]

/-- Under `W = id`, `IsMetricMonotone W (ofFun f)` coincides with `IsMonotoneOperator f`. -/
theorem isMetricMonotone_ofFun_id_iff {f : H → H} :
    IsMetricMonotone (ContinuousLinearMap.id ℝ H) (ofFun f) ↔ IsMonotoneOperator f := by
  simp only [isMetricMonotone_ofFun_iff, ContinuousLinearMap.id_apply, isMonotoneOperator_iff]
  exact forall₂_congr fun x y ↦ by rw [real_inner_comm]

/-- Pointwise addition preserves `IsMetricMonotone W (ofFun _)`. -/
theorem IsMetricMonotone.ofFun_add {W : H →L[ℝ] H} {f g : H → H}
    (hf : IsMetricMonotone W (ofFun f)) (hg : IsMetricMonotone W (ofFun g)) :
    IsMetricMonotone W (ofFun (f + g)) :=
  isMetricMonotone_ofFun_iff.mpr fun x y ↦ by
    have hsub : (f + g) x - (f + g) y = (f x - f y) + (g x - g y) := by
      simp only [Pi.add_apply]; abel
    rw [hsub, map_add, inner_add_right]
    exact add_nonneg (isMetricMonotone_ofFun_iff.mp hf x y) (isMetricMonotone_ofFun_iff.mp hg x y)

/-- Nonnegative scaling preserves `IsMetricMonotone W (ofFun _)`. -/
theorem IsMetricMonotone.ofFun_smul {W : H →L[ℝ] H} {c : ℝ} {f : H → H}
    (hf : IsMetricMonotone W (ofFun f)) (hc : 0 ≤ c) :
    IsMetricMonotone W (ofFun (c • f)) :=
  isMetricMonotone_ofFun_iff.mpr fun x y ↦ by
    simp only [Pi.smul_apply, ← smul_sub, map_smul, real_inner_smul_right]
    exact mul_nonneg hc (isMetricMonotone_ofFun_iff.mp hf x y)

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *$W$-maximally monotone* if it is
$W$-monotone and every pair $(x, u)$ that is $W$-monotonically related to $\mathrm{gra}(A)$ belongs
to $\mathrm{gra}(A)$. -/
@[expose] def IsMetricMaximalMonotone (W : H →L[ℝ] H) (A : H → Set H) : Prop :=
  IsMetricMonotone W A ∧ ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪x - y, W (u - v)⟫_ℝ) → u ∈ A x

/-- Definitional unfolding of `MonotoneOperator.IsMetricMaximalMonotone`. -/
theorem isMetricMaximalMonotone_def (W : H →L[ℝ] H) (A : H → Set H) :
    IsMetricMaximalMonotone W A ↔
      IsMetricMonotone W A ∧
        ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪x - y, W (u - v)⟫_ℝ) → u ∈ A x :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsMetricMaximalMonotone`. -/
@[grind =]
theorem isMetricMaximalMonotone_iff {W : H →L[ℝ] H} {A : H → Set H} :
    IsMetricMaximalMonotone W A ↔
      IsMetricMonotone W A ∧
        ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪x - y, W (u - v)⟫_ℝ) → u ∈ A x :=
  Iff.rfl

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *$\mu$-strongly $W$-monotone* if
$\mu \langle x - y, W(x - y) \rangle \le \langle x - y, W(u - v) \rangle$ for all
$(x, u), (y, v) \in \mathrm{gra}(A)$. -/
@[expose] def IsMetricStronglyMonotone (W : H →L[ℝ] H) (μ : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → μ * ⟪x - y, W (x - y)⟫_ℝ ≤ ⟪x - y, W (u - v)⟫_ℝ

/-- Definitional unfolding of `MonotoneOperator.IsMetricStronglyMonotone`. -/
theorem isMetricStronglyMonotone_def (W : H →L[ℝ] H) (μ : ℝ) (A : H → Set H) :
    IsMetricStronglyMonotone W μ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → μ * ⟪x - y, W (x - y)⟫_ℝ ≤ ⟪x - y, W (u - v)⟫_ℝ :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsMetricStronglyMonotone`. -/
@[simp, grind =]
theorem isMetricStronglyMonotone_iff {W : H →L[ℝ] H} {μ : ℝ} {A : H → Set H} :
    IsMetricStronglyMonotone W μ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → μ * ⟪x - y, W (x - y)⟫_ℝ ≤ ⟪x - y, W (u - v)⟫_ℝ :=
  Iff.rfl

/-- A map $T : H \to H$ is *$W$-firmly nonexpansive* if
$\langle T(x) - T(y), W(T(x) - T(y)) \rangle \le \langle T(x) - T(y), W(x - y) \rangle$ for all
$x, y \in H$. -/
@[expose] def IsMetricFirmlyNonexpansive (W : H →L[ℝ] H) (T : H → H) : Prop :=
  ∀ x y : H, ⟪T x - T y, W (T x - T y)⟫_ℝ ≤ ⟪T x - T y, W (x - y)⟫_ℝ

/-- Definitional unfolding of `MonotoneOperator.IsMetricFirmlyNonexpansive`. -/
theorem isMetricFirmlyNonexpansive_def (W : H →L[ℝ] H) (T : H → H) :
    IsMetricFirmlyNonexpansive W T ↔
      ∀ x y : H, ⟪T x - T y, W (T x - T y)⟫_ℝ ≤ ⟪T x - T y, W (x - y)⟫_ℝ :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsMetricFirmlyNonexpansive`. -/
@[simp, grind =]
theorem isMetricFirmlyNonexpansive_iff {W : H →L[ℝ] H} {T : H → H} :
    IsMetricFirmlyNonexpansive W T ↔
      ∀ x y : H, ⟪T x - T y, W (T x - T y)⟫_ℝ ≤ ⟪T x - T y, W (x - y)⟫_ℝ :=
  Iff.rfl

/-- A map $T : H \to H$ is *$\alpha$-averaged in the $W$-metric* if $\alpha \in (0, 1)$ and there
exists $R : H \to H$ that is $W$-nonexpansive with $T(x) = (1 - \alpha) x + \alpha R(x)$ for all
$x \in H$. -/
@[expose] def IsMetricAveraged (W : H →L[ℝ] H) (α : ℝ) (T : H → H) : Prop :=
  α ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ R : H → H, (∀ x y : H, metricNorm W (R x - R y) ≤ metricNorm W (x - y)) ∧
      ∀ x : H, T x = (1 - α) • x + α • R x

/-- Definitional unfolding of `MonotoneOperator.IsMetricAveraged`. -/
theorem isMetricAveraged_def (W : H →L[ℝ] H) (α : ℝ) (T : H → H) :
    IsMetricAveraged W α T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ R : H → H, (∀ x y : H, metricNorm W (R x - R y) ≤ metricNorm W (x - y)) ∧
          ∀ x : H, T x = (1 - α) • x + α • R x :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsMetricAveraged`. -/
@[simp, grind =]
theorem isMetricAveraged_iff {W : H →L[ℝ] H} {α : ℝ} {T : H → H} :
    IsMetricAveraged W α T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ R : H → H, (∀ x y : H, metricNorm W (R x - R y) ≤ metricNorm W (x - y)) ∧
          ∀ x : H, T x = (1 - α) • x + α • R x :=
  Iff.rfl

/-- For a metric operator $W$, $W$-firm nonexpansiveness of $T$ is equivalent to
$W$-nonexpansiveness of the reflected operator $2 T - I$. -/
theorem isMetricFirmlyNonexpansive_iff_two_smul_sub_id_nonexpansive {W : H →L[ℝ] H}
    {lMin lMax : ℝ} (hW : IsMetricOperator W lMin lMax) {T : H → H} :
    IsMetricFirmlyNonexpansive W T ↔
      ∀ x y : H, metricNorm W (((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y)) ≤
        metricNorm W (x - y) := by
  simp only [isMetricFirmlyNonexpansive_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : ((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y) =
      (2 : ℝ) • (T x - T y) - (x - y) := by rw [smul_sub]; abel
  have hsq_iff : metricNorm W ((2 : ℝ) • (T x - T y) - (x - y)) ≤ metricNorm W (x - y) ↔
      metricNorm W ((2 : ℝ) • (T x - T y) - (x - y)) ^ 2 ≤ metricNorm W (x - y) ^ 2 := by
    constructor
    · intro h; exact pow_le_pow_left₀ (metricNorm_nonneg W _) h 2
    · intro h
      have habs := sq_le_sq.mp h
      rwa [abs_of_nonneg (metricNorm_nonneg W _), abs_of_nonneg (metricNorm_nonneg W _)] at habs
  have hexp : metricNorm W ((2 : ℝ) • (T x - T y) - (x - y)) ^ 2 =
      4 * ⟪T x - T y, W (T x - T y)⟫_ℝ - 4 * ⟪T x - T y, W (x - y)⟫_ℝ +
        metricNorm W (x - y) ^ 2 := by
    rw [metricNorm_sub_sq hW, metricNorm_smul, mul_pow, metricNorm_sq hW, real_inner_smul_left]
    norm_num
    ring
  rw [hsub, hsq_iff, hexp]
  constructor <;> intro h <;> linarith

/-- Every $W$-firmly nonexpansive operator (for a metric operator $W$) is $(1/2)$-averaged in the
$W$-metric. -/
theorem IsMetricFirmlyNonexpansive.isMetricAveraged_half {W : H →L[ℝ] H} {lMin lMax : ℝ}
    (hW : IsMetricOperator W lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive W T) :
    IsMetricAveraged W (1 / 2 : ℝ) T := by
  refine ⟨by norm_num, fun x ↦ (2 : ℝ) • T x - x,
    (isMetricFirmlyNonexpansive_iff_two_smul_sub_id_nonexpansive hW).mp hT, fun x ↦ ?_⟩
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_sub, smul_smul]
  norm_num

/-- Value shifting preserves $W$-maximal monotonicity. -/
theorem IsMetricMaximalMonotone.shiftValOp {W : H →L[ℝ] H} {A : H → Set H}
    (hA : IsMetricMaximalMonotone W A) (u : H) :
    IsMetricMaximalMonotone W (MonotoneOperator.shiftValOp A u) := by
  refine ⟨fun x y w₁ w₂ hw₁ hw₂ ↦ ?_, fun x w h ↦ ?_⟩
  · rw [mem_shiftValOp_iff_sub] at hw₁ hw₂
    rw [show w₁ - w₂ = (w₁ - u) - (w₂ - u) by abel]
    exact hA.1 hw₁ hw₂
  · rw [mem_shiftValOp_iff_sub]
    refine hA.2 x (w - u) fun y v hv ↦ ?_
    have hineq := h (show v + u ∈ MonotoneOperator.shiftValOp A u y from ⟨v, hv, rfl⟩)
    rwa [show w - (v + u) = (w - u) - v by abel] at hineq

end WeightedDefs

section MetricInvertibilityAndTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every coercive bounded linear operator $P : H \to_L H$ on a real Hilbert space
($\langle x, P x \rangle \ge c \|x\|^2$, $c > 0$) is bijective. -/
theorem bijective_of_coercive [CompleteSpace H] {P : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hP : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ) : Function.Bijective P := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hsub : P (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 : c * ‖x - y‖ ^ 2 ≤ 0 := by
      have := hP (x - y); rw [hsub, inner_zero_right] at this; exact this
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (sq_nonneg _))))
  · let S : H →L[ℝ] H := c⁻¹ • (P - c • ContinuousLinearMap.id ℝ H)
    have hS : ∀ x : H, 0 ≤ ⟪x, S x⟫_ℝ := fun x ↦ by
      change 0 ≤ ⟪x, c⁻¹ • (P x - c • x)⟫_ℝ
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (sub_nonneg.mpr (hP x))
    obtain ⟨x, hx⟩ :=
      (isMaximalMonotone_ofFun_continuousLinearMap hS).surjective_id_add (c⁻¹ • y)
    rw [mem_ofFun_iff] at hx
    refine ⟨x, ?_⟩
    have h1 : x + S x = c⁻¹ • y := by rw [← hx, add_sub_cancel]
    have h2 : c • (x + S x) = y := by rw [h1, smul_inv_smul₀ hc.ne']
    have h3 : c • (x + S x) = P x := by
      change c • (x + c⁻¹ • (P x - c • x)) = P x
      rw [smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      abel
    exact h3.symm.trans h2

/-- Every metric operator $P : H \to_L H$ on a real Hilbert space is bijective. -/
theorem IsMetricOperator.bijective [CompleteSpace H] {P : H →L[ℝ] H} {lMin lMax : ℝ}
    (hP : IsMetricOperator P lMin lMax) : Function.Bijective P :=
  bijective_of_coercive hP.pos_lower hP.lower_le

/-- A metric operator $P : H \to_L H$ on a real Hilbert space defines a continuous linear
equivalence $H \simeq_L H$. -/
@[expose] noncomputable def IsMetricOperator.toContinuousLinearEquiv [CompleteSpace H]
    {P : H →L[ℝ] H} {lMin lMax : ℝ} (hP : IsMetricOperator P lMin lMax) : H ≃L[ℝ] H :=
  ContinuousLinearEquiv.ofBijective P
    (LinearMap.ker_eq_bot.mpr hP.bijective.1)
    (LinearMap.range_eq_top.mpr hP.bijective.2)

@[simp, grind =]
theorem IsMetricOperator.toContinuousLinearEquiv_apply [CompleteSpace H] {P : H →L[ℝ] H}
    {lMin lMax : ℝ} (hP : IsMetricOperator P lMin lMax) (x : H) :
    hP.toContinuousLinearEquiv x = P x := rfl

@[simp, grind =]
theorem IsMetricOperator.toContinuousLinearEquiv_toContinuousLinearMap [CompleteSpace H]
    {P : H →L[ℝ] H} {lMin lMax : ℝ} (hP : IsMetricOperator P lMin lMax) :
    hP.toContinuousLinearEquiv.toContinuousLinearMap = P := rfl

/-- For any bijective continuous linear operator $P : H \to_L H$ (in particular any metric operator
on a Hilbert space), $A$ is $P$-maximally monotone if and only if the image operator
$x \mapsto P '' A(x)$ is maximally monotone in the unweighted inner product. -/
theorem isMetricMaximalMonotone_iff_image {P : H →L[ℝ] H} (hP_bij : Function.Bijective P)
    {A : H → Set H} :
    IsMetricMaximalMonotone P A ↔ IsMaximalMonotone (fun x ↦ P '' A x) := by
  constructor
  · rintro ⟨hmono, hmax⟩
    refine ⟨?_, fun x w h ↦ ?_⟩
    · rintro x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      rw [← map_sub]; exact hmono hu hv
    · obtain ⟨u, rfl⟩ := hP_bij.2 w
      refine ⟨u, hmax x u fun y v hv ↦ ?_, rfl⟩
      rw [map_sub]; exact h ⟨v, hv, rfl⟩
  · rintro ⟨hmono, hmax⟩
    refine ⟨fun x y u v hu hv ↦ ?_, fun x u h ↦ ?_⟩
    · rw [map_sub]; exact hmono ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    · have hmem : P u ∈ P '' A x := hmax x (P u) fun y w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := hw
        rw [← map_sub]; exact h hv
      obtain ⟨u', hu', heq⟩ := hmem
      exact (hP_bij.1 heq) ▸ hu'

/-- Full-domain $P$-monotone Lipschitz perturbation of a $P$-maximally monotone operator on a real
Hilbert space: if $P$ is a metric operator, $A$ is $P$-maximally monotone, and $G : H \to H$ is
$P$-monotone and $K$-Lipschitz, then $A + G$ is $P$-maximally monotone. -/
theorem isMetricMaximalMonotone_add_ofFun_of_lipschitzWith [CompleteSpace H] {P : H →L[ℝ] H}
    {lMin lMax : ℝ} (hP : IsMetricOperator P lMin lMax) {A : H → Set H}
    (hA : IsMetricMaximalMonotone P A) {G : H → H} {K : ℝ≥0}
    (hG_mono : IsMetricMonotone P (ofFun G)) (hG_lip : LipschitzWith K G) :
    IsMetricMaximalMonotone P (opAdd A (ofFun G)) := by
  rw [isMetricMaximalMonotone_iff_image hP.bijective] at hA ⊢
  have heq : (fun x ↦ P '' opAdd A (ofFun G) x) =
      opAdd (fun x ↦ P '' A x) (ofFun (fun x ↦ P (G x))) := by
    funext x; ext w
    simp only [Set.mem_image, mem_opAdd_iff, mem_ofFun_iff]
    constructor
    · rintro ⟨_, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      exact ⟨P u, ⟨u, hu, rfl⟩, P (G x), rfl, (map_add P u (G x)).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, rfl, rfl⟩
      exact ⟨u + G x, ⟨u, hu, G x, rfl, rfl⟩, map_add P u (G x)⟩
  rw [heq]
  have hPG_mono : IsMonotoneOperator (fun x ↦ P (G x)) := fun x y ↦ by
    rw [← map_sub, real_inner_comm]
    exact hG_mono (x := x) (y := y) rfl rfl
  have hPG_lip : LipschitzWith (‖P‖₊ * K) (fun x ↦ P (G x)) := P.lipschitzWith.comp hG_lip
  exact hA.add_ofFun_of_lipschitzWith hPG_mono hPG_lip

/-- **Preconditioned monotonicity transfer**: if $W = P \circ K$ for a continuous linear equivalence
$K : H \simeq_L H$ and $M : H \to \mathcal{P}(H)$ is $P$-maximally monotone, then
$N(x) := K^{-1}(M(x))$ is $W$-maximally monotone. -/
theorem isMetricMaximalMonotone_preimage_of_comp {P W : H →L[ℝ] H} (K : H ≃L[ℝ] H)
    (hcomp : W = P.comp K.toContinuousLinearMap) {M : H → Set H}
    (hM : IsMetricMaximalMonotone P M) :
    IsMetricMaximalMonotone W (fun x ↦ K.symm '' M x) := by
  have hW_eq : ∀ z : H, W z = P (K z) := fun z ↦ by
    rw [hcomp]; rfl
  refine ⟨?_, fun x u h ↦ ?_⟩
  · rintro x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    rw [← map_sub, hW_eq, K.apply_symm_apply]
    exact hM.1 hu hv
  · refine ⟨K u, hM.2 x (K u) fun y v hv ↦ ?_, K.symm_apply_apply u⟩
    have hineq := h (y := y) (v := K.symm v) ⟨v, hv, rfl⟩
    rw [hW_eq, map_sub, K.apply_symm_apply] at hineq
    exact hineq

/-- **Preconditioned warped-resolvent firm nonexpansiveness**: if $W = P \circ K$ for a continuous
linear equivalence $K : H \simeq_L H$, $M : H \to \mathcal{P}(H)$ is $P$-monotone, and
$T : H \to H$ satisfies the warped-resolvent inclusion $K(z - T z) \in M(T z)$ for all $z \in H$,
then $T$ is $W$-firmly nonexpansive. -/
theorem isMetricFirmlyNonexpansive_of_warped_resolvent {P W : H →L[ℝ] H} (K : H ≃L[ℝ] H)
    (hcomp : W = P.comp K.toContinuousLinearMap) {M : H → Set H}
    (hM : IsMetricMonotone P M) {T : H → H} (hT : ∀ z : H, K (z - T z) ∈ M (T z)) :
    IsMetricFirmlyNonexpansive W T := by
  intro x y
  have hmono := hM (hT x) (hT y)
  have hdiff : K (x - T x) - K (y - T y) = K ((x - y) - (T x - T y)) := by
    rw [← map_sub]; congr 1; abel
  rw [hdiff] at hmono
  have hW_eq : ∀ z : H, W z = P (K z) := fun z ↦ by rw [hcomp]; rfl
  rw [← hW_eq, map_sub, inner_sub_right] at hmono
  linarith

/-- **Preconditioned warped-resolvent $(1/2)$-averagedness**: under the assumptions of
`isMetricFirmlyNonexpansive_of_warped_resolvent` and `IsMetricOperator W lMin lMax`, $T$ is
$(1/2)$-averaged in the $W$-metric. -/
theorem isMetricAveraged_half_of_warped_resolvent {P W : H →L[ℝ] H} {lMin lMax : ℝ}
    (hW : IsMetricOperator W lMin lMax) (K : H ≃L[ℝ] H)
    (hcomp : W = P.comp K.toContinuousLinearMap) {M : H → Set H}
    (hM : IsMetricMonotone P M) {T : H → H} (hT : ∀ z : H, K (z - T z) ∈ M (T z)) :
    IsMetricAveraged W (1 / 2 : ℝ) T :=
  (isMetricFirmlyNonexpansive_of_warped_resolvent K hcomp hM hT).isMetricAveraged_half hW

end MetricInvertibilityAndTransfer

end WeightedMetricMonotonicity

/-! ### Inexact Quasi-Fejér Weak Convergence and Exact Proximal Point -/

section InexactQuasiFejer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a finite-dimensional real normed space, weak convergence of a sequence implies strong
convergence. -/
theorem tendsto_of_tendsto_toWeakSpace_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : ℕ → E} {xStar : E}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E xStar))) :
    Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range_of_toWeakSpace
  refine TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : E) C)
    (Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.mpr (hC (x k) (mem_range_self k)))
    hx

/-- **Inexact firmly nonexpansive weak convergence (quasi-Fejér + Opial)**: let $Q : H \to H$ be
firmly nonexpansive on a real Hilbert space with nonempty fixed-point set $C = \mathrm{Fix}(Q)$,
and let $x_{k+1} = Q(x_k) + e_k$ with $\sum_k \|e_k\| < \infty$. Then:
1. For every $p \in C$, $\|x_k - p\|$ converges to a finite nonnegative limit, and $(x_k)$ is
   bounded;
2. $\sum_k \|x_k - Q(x_k)\|^2 < \infty$ and $x_k - Q(x_k) \to 0$;
3. There is a unique $x^* \in C$ such that $x_k \rightharpoonup x^*$ weakly. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_inexact_firmlyNonexpansive [CompleteSpace H]
    {Q : H → H} (hQ : IsFirmlyNonexpansive Q) (hC : (Function.fixedPoints Q).Nonempty)
    {x e : ℕ → H} (hstep : ∀ k, x (k + 1) = Q (x k) + e k)
    (he_sum : Summable (fun k ↦ ‖e k‖)) :
    (∀ p ∈ Function.fixedPoints Q, ∃ l ≥ 0, Tendsto (fun k ↦ ‖x k - p‖) atTop (𝓝 l)) ∧
      Bornology.IsBounded (Set.range x) ∧
      Summable (fun k ↦ ‖x k - Q (x k)‖ ^ 2) ∧
      Tendsto (fun k ↦ x k - Q (x k)) atTop (𝓝 0) ∧
      ∃! xStar : H, xStar ∈ Function.fixedPoints Q ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hnorm_step : ∀ p ∈ Function.fixedPoints Q, ∀ k,
      ‖x (k + 1) - p‖ ≤ ‖x k - p‖ + ‖e k‖ := fun p hp k ↦ by
    have hQp : ‖Q (x k) - p‖ ≤ ‖x k - p‖ := hQ.isQuasiNonexpansive (x k) p hp
    calc ‖x (k + 1) - p‖ = ‖(Q (x k) - p) + e k‖ := by rw [hstep k]; congr 1; abel
      _ ≤ ‖Q (x k) - p‖ + ‖e k‖ := norm_add_le _ _
      _ ≤ ‖x k - p‖ + ‖e k‖ := add_le_add_left hQp _
  have hdist_lim : ∀ p ∈ Function.fixedPoints Q,
      ∃ l ≥ 0, Tendsto (fun k ↦ ‖x k - p‖) atTop (𝓝 l) := fun p hp ↦
    (quasi_fejer_additive (u := fun k ↦ ‖x k - p‖) (b := fun _ ↦ 0) (ε := fun k ↦ ‖e k‖)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [sub_zero] using hnorm_step p hp k) he_sum).2.2
  obtain ⟨p₀, hp₀⟩ := hC
  have hbdd_dist : ∀ p ∈ Function.fixedPoints Q, ∃ M ≥ 0, ∀ k, ‖x k - p‖ ≤ M := fun p hp ↦ by
    obtain ⟨M, hM⟩ := robbins_siegmund_bddAbove (u := fun k ↦ ‖x k - p‖) (α := fun _ ↦ 0)
      (b := fun _ ↦ 0) (ε := fun k ↦ ‖e k‖) (norm_nonneg _) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using hnorm_step p hp k) summable_zero he_sum
    exact ⟨max 0 M, le_max_left _ _, fun k ↦ (hM (mem_range_self k)).trans (le_max_right _ _)⟩
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hbdd_dist p₀ hp₀
  have hbdd : Bornology.IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M₀ + ‖p₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    calc ‖x k‖ = ‖(x k - p₀) + p₀‖ := by abel_nf
      _ ≤ ‖x k - p₀‖ + ‖p₀‖ := norm_add_le _ _
      _ ≤ M₀ + ‖p₀‖ := add_le_add_left (hM₀ k) _
  have he_sq_sum : Summable (fun k ↦ ‖e k‖ ^ 2) := by
    have he_lim : Tendsto (fun k ↦ ‖e k‖) atTop (𝓝 0) := he_sum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp he_lim).2 1 zero_lt_one)
    refine (summable_nat_add_iff N).mp <|
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr he_sum)
    have hle1 : ‖e (k + N)‖ ≤ 1 := (hN (k + N) (Nat.le_add_left N k)).le
    nlinarith [norm_nonneg (e (k + N))]
  have hres_sum : Summable (fun k ↦ ‖x k - Q (x k)‖ ^ 2) := by
    have hrec_sq : ∀ k, ‖x (k + 1) - p₀‖ ^ 2 ≤
        ‖x k - p₀‖ ^ 2 - ‖x k - Q (x k)‖ ^ 2 + (2 * M₀ * ‖e k‖ + ‖e k‖ ^ 2) := fun k ↦ by
      have hfirm := hQ.isStronglyQuasiNonexpansive_one (x k) p₀ hp₀
      rw [one_mul] at hfirm
      have hQbd : ‖Q (x k) - p₀‖ ≤ M₀ :=
        (hQ.isQuasiNonexpansive (x k) p₀ hp₀).trans (hM₀ k)
      have hexp : ‖x (k + 1) - p₀‖ ^ 2 ≤ ‖Q (x k) - p₀‖ ^ 2 + 2 * ‖Q (x k) - p₀‖ * ‖e k‖ +
          ‖e k‖ ^ 2 := by
        rw [hstep k, show Q (x k) + e k - p₀ = (Q (x k) - p₀) + e k by abel, norm_add_sq_real]
        linarith [real_inner_le_norm (Q (x k) - p₀) (e k)]
      have hcross : 2 * ‖Q (x k) - p₀‖ * ‖e k‖ ≤ 2 * M₀ * ‖e k‖ := by
        nlinarith [norm_nonneg (e k)]
      linarith
    exact (quasi_fejer_additive (u := fun k ↦ ‖x k - p₀‖ ^ 2)
      (b := fun k ↦ ‖x k - Q (x k)‖ ^ 2) (ε := fun k ↦ 2 * M₀ * ‖e k‖ + ‖e k‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (fun _ ↦ by positivity) hrec_sq
      ((he_sum.mul_left (2 * M₀)).add he_sq_sum)).1
  have hres_zero : Tendsto (fun k ↦ x k - Q (x k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hres_sum.tendsto_atTop_zero
  have hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      z ∈ Function.fixedPoints Q := fun φ hφ z hz ↦
    hQ.isWeaklyDemiclosedAtZero (fun k ↦ x (φ k)) z hz (hres_zero.comp hφ.tendsto_atTop)
  have huniq_cl : ∀ {φ ψ : ℕ → ℕ}, StrictMono φ → StrictMono ψ →
      ∀ {z₁ z₂ : H}, z₁ ∈ Function.fixedPoints Q → z₂ ∈ Function.fixedPoints Q →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂)) →
      z₁ = z₂ := fun {φ ψ} hφ hψ {z₁ z₂} hz₁ hz₂ hlim₁ hlim₂ ↦ by
    obtain ⟨l₁, -, hl₁⟩ := hdist_lim z₁ hz₁
    obtain ⟨l₂, -, hl₂⟩ := hdist_lim z₂ hz₂
    have hdiff : Tendsto (fun n ↦ ‖x n - z₁‖ ^ 2 - ‖x n - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
      (hl₁.pow 2).sub (hl₂.pow 2)
    have hid : ∀ w : H, ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 =
        ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := fun w ↦ by
      rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
      have hi : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
        rw [← inner_sub_right, real_inner_comm]
      linarith
    have hφ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
    have hψ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
    have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
        ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm)
    have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
        ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm)
    have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxStar_mem : xStar ∈ Function.fixedPoints Q := hcluster φ₀ hφ₀ xStar hlim₀
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ Function.fixedPoints Q := hcluster _ hψ z hlim_z
    have hz_eq : z = xStar := huniq_cl hψ hφ₀ hz_mem hxStar_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨hdist_lim, hbdd, hres_sum, hres_zero, ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- Finite-dimensional strong convergence of inexact firmly nonexpansive iterations with summable
additive perturbations. -/
theorem existsUnique_mem_and_tendsto_of_inexact_firmlyNonexpansive_of_finiteDimensional
    [FiniteDimensional ℝ H] {Q : H → H} (hQ : IsFirmlyNonexpansive Q)
    (hC : (Function.fixedPoints Q).Nonempty) {x e : ℕ → H}
    (hstep : ∀ k, x (k + 1) = Q (x k) + e k) (he_sum : Summable (fun k ↦ ‖e k‖)) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints Q ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨-, -, -, -, xStar, ⟨hx_mem, hx_weak⟩, _⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_of_inexact_firmlyNonexpansive hQ hC hstep he_sum
  have hx_strong : Tendsto x atTop (𝓝 xStar) :=
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  refine ⟨xStar, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
  exact tendsto_nhds_unique hy hx_strong

/-- Weak convergence of the exact proximal point iteration $y_{k+1} = J_{\alpha A}(y_k)$ of a
maximally monotone operator $A$ with nonempty zero set on a real Hilbert space. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_iterate_resolvent [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty)
    {α : ℝ} (hα : 0 < α) {y : ℕ → H} (hstep : ∀ k, y (k + 1) = resolvent A α (y k)) :
    ∃! yStar : H, yStar ∈ zeroSet A ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H yStar)) := by
  have hfix : Function.fixedPoints (resolvent A α) = zeroSet A := hA.fixedPoints_resolvent hα
  have hC : (Function.fixedPoints (resolvent A α)).Nonempty := hfix.symm ▸ hzer
  obtain ⟨-, -, -, -, yStar, ⟨hy_mem, hy_weak⟩, huniq⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_of_inexact_firmlyNonexpansive
      (hA.isFirmlyNonexpansive_resolvent hα) hC (x := y) (e := fun _ ↦ 0)
      (fun k ↦ by rw [hstep k, add_zero]) (by simp)
  rw [hfix] at hy_mem
  refine ⟨yStar, ⟨hy_mem, hy_weak⟩, fun z ⟨hz_mem, hz_weak⟩ ↦ ?_⟩
  exact huniq z ⟨hfix.symm ▸ hz_mem, hz_weak⟩

/-- Strong convergence of the exact proximal point iteration $y_{k+1} = J_{\alpha A}(y_k)$ in a
finite-dimensional real inner product space. -/
theorem existsUnique_mem_and_tendsto_iterate_resolvent_of_finiteDimensional
    [FiniteDimensional ℝ H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {α : ℝ} (hα : 0 < α) {y : ℕ → H}
    (hstep : ∀ k, y (k + 1) = resolvent A α (y k)) :
    ∃! yStar : H, yStar ∈ zeroSet A ∧ Tendsto y atTop (𝓝 yStar) := by
  obtain ⟨yStar, ⟨hy_mem, hy_weak⟩, _⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_iterate_resolvent hA hzer hα hstep
  have hy_strong : Tendsto y atTop (𝓝 yStar) :=
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hy_weak
  exact ⟨yStar, ⟨hy_mem, hy_strong⟩, fun z ⟨_, hz⟩ ↦ tendsto_nhds_unique hz hy_strong⟩

end InexactQuasiFejer

/-! ### Vanishing-Input Contraction and Halpern–Wittmann Strong Convergence -/

section VanishingContractionAndHalpern

/-- **Vanishing-input contraction lemma**: if nonnegative sequences $(e_k)$ and $(\delta_k)$ satisfy
$e_{k+1} \le \kappa e_k + c \delta_k$ with $\kappa \in [0, 1)$, $c \ge 0$, and $\delta_k \to 0$,
then $e_k \to 0$. -/
theorem tendsto_zero_of_le_mul_add_vanishing {e δ : ℕ → ℝ} {κ c : ℝ}
    (he : ∀ k, 0 ≤ e k) (hδ : ∀ k, 0 ≤ δ k) (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1) (hc : 0 ≤ c)
    (hrec : ∀ k, e (k + 1) ≤ κ * e k + c * δ k) (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  have hrec_iter : ∀ k, e k ≤ κ ^ k * e 0 +
      c * ∑ j ∈ Finset.range k, κ ^ (k - 1 - j) * δ j := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : κ * e k ≤ κ * (κ ^ k * e 0 +
          c * ∑ j ∈ Finset.range k, κ ^ (k - 1 - j) * δ j) :=
        mul_le_mul_of_nonneg_left ih hκ₀
      have hsum : κ * ∑ j ∈ Finset.range k, κ ^ (k - 1 - j) * δ j + δ k =
          ∑ j ∈ Finset.range (k + 1), κ ^ (k - j) * δ j := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp : k - 1 - j + 1 = k - j := by omega
        rw [← mul_assoc, ← pow_succ', hexp]
      calc e (k + 1) ≤ κ * e k + c * δ k := hrec k
        _ ≤ κ * (κ ^ k * e 0 + c * ∑ j ∈ Finset.range k, κ ^ (k - 1 - j) * δ j) + c * δ k :=
            add_le_add_left hmul _
        _ = κ ^ (k + 1) * e 0 +
            c * (κ * ∑ j ∈ Finset.range k, κ ^ (k - 1 - j) * δ j + δ k) := by
            rw [pow_succ']; ring
        _ = κ ^ (k + 1) * e 0 + c * ∑ j ∈ Finset.range (k + 1), κ ^ (k - j) * δ j := by
            rw [hsum]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  have hη : 0 < ε * (1 - κ) / (3 * (c + 1)) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hδ_lim).2 _ hη)
  let M : ℝ := ∑ j ∈ Finset.range N, δ j
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ hδ j
  have hpow0 : Tendsto (fun k : ℕ ↦ κ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hκ₀ hκ₁
  have hterm1 : Tendsto (fun k : ℕ ↦ κ ^ k * e 0) atTop (𝓝 0) := by
    simpa using hpow0.mul_const (e 0)
  have hterm2 : Tendsto (fun k : ℕ ↦ c * (κ ^ (k - N) * M)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ ↦ κ ^ (k - N)) atTop (𝓝 0) :=
      hpow0.comp (tendsto_sub_atTop_nat N)
    simpa using (hshift.mul_const M).const_mul c
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((tendsto_order.mp hterm1).2 (ε / 3) (by linarith))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp ((tendsto_order.mp hterm2).2 (ε / 3) (by linarith))
  refine ⟨max N (max K₁ K₂), fun k hk ↦ ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hkK₁ : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkK₂ : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he k)]
  have hsplit : ∑ j ∈ Finset.range k, κ ^ (k - 1 - j) * δ j =
      (∑ j ∈ Finset.range N, κ ^ (k - 1 - j) * δ j) +
        (∑ j ∈ Finset.Ico N k, κ ^ (k - 1 - j) * δ j) := by
    rw [← Finset.sum_range_add_sum_Ico _ hkN]
  have hpref : ∑ j ∈ Finset.range N, κ ^ (k - 1 - j) * δ j ≤ κ ^ (k - N) * M := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    have hexp : k - N ≤ k - 1 - j := by omega
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ₀ hκ₁.le hexp) (hδ j)
  have htail : ∑ j ∈ Finset.Ico N k, κ ^ (k - 1 - j) * δ j ≤
      (ε * (1 - κ) / (3 * (c + 1))) / (1 - κ) := by
    have h1 : ∑ j ∈ Finset.Ico N k, κ ^ (k - 1 - j) * δ j ≤
        ∑ j ∈ Finset.Ico N k, κ ^ (k - 1 - j) * (ε * (1 - κ) / (3 * (c + 1))) :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hN j (Finset.mem_Ico.mp hj).1).le (pow_nonneg hκ₀ _)
    have hgeom : ∑ j ∈ Finset.Ico N k, κ ^ (k - 1 - j) ≤ (1 - κ)⁻¹ := by
      have hreidx : ∑ j ∈ Finset.Ico N k, κ ^ (k - 1 - j) =
          ∑ i ∈ Finset.range (k - N), κ ^ i := by
        refine Finset.sum_nbij (fun j ↦ k - 1 - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro j hj
          have ⟨h1j, h2j⟩ := Finset.mem_Ico.mp hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have ⟨_, h1b⟩ := Finset.mem_Ico.mp hj₁
          have ⟨_, h2b⟩ := Finset.mem_Ico.mp hj₂
          omega
        · intro i hi
          have hi' : i < k - N := Finset.mem_range.mp hi
          refine ⟨k - 1 - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          dsimp only
          omega
      rw [hreidx, geom_sum_eq hκ₁.ne]
      have hnum : 1 - κ ^ (k - N) ≤ 1 := by linarith [pow_nonneg hκ₀ (k - N)]
      rw [show (κ ^ (k - N) - 1) / (κ - 1) = (1 - κ ^ (k - N)) / (1 - κ) by
        have hne : 1 - κ ≠ 0 := h1κ.ne'
        have hne' : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ₁.ne
        field_simp; ring]
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h1κ.le) hnum
    calc ∑ j ∈ Finset.Ico N k, κ ^ (k - 1 - j) * δ j
        ≤ (∑ j ∈ Finset.Ico N k, κ ^ (k - 1 - j)) * (ε * (1 - κ) / (3 * (c + 1))) := by
          rw [Finset.sum_mul]; exact h1
      _ ≤ (1 - κ)⁻¹ * (ε * (1 - κ) / (3 * (c + 1))) :=
          mul_le_mul_of_nonneg_right hgeom hη.le
      _ = (ε * (1 - κ) / (3 * (c + 1))) / (1 - κ) := by rw [div_eq_mul_inv, mul_comm]; rfl
  have hctail : c * ((ε * (1 - κ) / (3 * (c + 1))) / (1 - κ)) ≤ ε / 3 := by
    have hsimp : (ε * (1 - κ) / (3 * (c + 1))) / (1 - κ) = ε / (3 * (c + 1)) := by
      field_simp [h1κ.ne']
    rw [hsimp]
    have hfrac : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc c * (ε / (3 * (c + 1))) = (c / (c + 1)) * (ε / 3) := by
          have hc1 : c + 1 ≠ 0 := by linarith
          field_simp [hc1]
      _ ≤ 1 * (ε / 3) := mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = ε / 3 := one_mul _
  have hbound := hrec_iter k
  rw [hsplit, mul_add] at hbound
  have h1 := hK₁ k hkK₁
  have h2 := hK₂ k hkK₂
  have hpref_c : c * ∑ j ∈ Finset.range N, κ ^ (k - 1 - j) * δ j ≤ c * (κ ^ (k - N) * M) :=
    mul_le_mul_of_nonneg_left hpref hc
  have htail_c : c * ∑ j ∈ Finset.Ico N k, κ ^ (k - 1 - j) * δ j ≤
      c * ((ε * (1 - κ) / (3 * (c + 1))) / (1 - κ)) :=
    mul_le_mul_of_nonneg_left htail hc
  linarith

section HalpernWittmann

/-- The fixed-point set of a $1$-Lipschitz map on a normed space is closed. -/
theorem isClosed_fixedPoints_of_lipschitzWith_one {E : Type*} [NormedAddCommGroup E]
    {T : E → E} (hT : LipschitzWith 1 T) :
    IsClosed (Function.fixedPoints T) :=
  isClosed_fixedPoints hT.continuous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The fixed-point set of a $1$-Lipschitz map on a real inner product space is convex. -/
theorem convex_fixedPoints_of_lipschitzWith_one {T : H → H} (hT : LipschitzWith 1 T) :
    Convex ℝ (Function.fixedPoints T) := by
  intro x hx y hy a b ha hb hab
  change T (a • x + b • y) = a • x + b • y
  set z : H := a • x + b • y
  have hzx : z - x = b • (y - x) := by
    have ha1 : a = 1 - b := by linarith
    calc z - x = (1 - b) • x + b • y - x := by dsimp only [z]; rw [ha1]
      _ = b • (y - x) := by rw [sub_smul, one_smul, smul_sub]; abel
  have hzy : z - y = -(a • (y - x)) := by
    have hb1 : b = 1 - a := by linarith
    calc z - y = a • x + (1 - a) • y - y := by dsimp only [z]; rw [hb1]
      _ = -(a • (y - x)) := by rw [sub_smul, one_smul, smul_sub]; abel
  have hTx : ‖T z - x‖ ≤ ‖z - x‖ := hT.isQuasiNonexpansive z x hx
  have hTy : ‖T z - y‖ ≤ ‖z - y‖ := hT.isQuasiNonexpansive z y hy
  have hcomb : T z - z = a • (T z - x) + b • (T z - y) := by
    calc T z - z = (a + b) • T z - (a • x + b • y) := by rw [hab, one_smul]
      _ = a • (T z - x) + b • (T z - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have haff := norm_one_sub_smul_add_smul_sq b (T z - x) (T z - y)
  have h1b : 1 - b = a := by linarith
  rw [h1b, ← hcomb, show (T z - x) - (T z - y) = y - x by abel] at haff
  have hzx_sq : ‖z - x‖ ^ 2 = b ^ 2 * ‖y - x‖ ^ 2 := by
    rw [hzx, norm_smul, Real.norm_of_nonneg hb, mul_pow]
  have hzy_sq : ‖z - y‖ ^ 2 = a ^ 2 * ‖y - x‖ ^ 2 := by
    rw [hzy, norm_neg, norm_smul, Real.norm_of_nonneg ha, mul_pow]
  have hle : ‖T z - z‖ ^ 2 ≤ 0 := by
    have h1 : ‖T z - x‖ ^ 2 ≤ b ^ 2 * ‖y - x‖ ^ 2 := by
      rw [← hzx_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hTx 2
    have h2 : ‖T z - y‖ ^ 2 ≤ a ^ 2 * ‖y - x‖ ^ 2 := by
      rw [← hzy_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hTy 2
    have h3 : a * ‖T z - x‖ ^ 2 + b * ‖T z - y‖ ^ 2 - b * a * ‖y - x‖ ^ 2 ≤
        (a * b ^ 2 + b * a ^ 2 - b * a) * ‖y - x‖ ^ 2 := by
      nlinarith
    have hcoef : a * b ^ 2 + b * a ^ 2 - b * a = 0 := by
      have : a * b ^ 2 + b * a ^ 2 - b * a = a * b * (a + b - 1) := by ring
      rw [this, hab, sub_self, mul_zero]
    rw [hcoef, zero_mul] at h3
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (T z - z)]))

/-- The **Halpern iteration** with anchor $u \in H$, step-size schedule $\lambda : \mathbb{N} \to
\mathbb{R}$, and initial point $y_0 \in H$: $y_{k+1} = \lambda_k u + (1 - \lambda_k) T(y_k)$. -/
@[expose] def halpernIter {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : F → F) (u : F) (lam : ℕ → ℝ) (y₀ : F) : ℕ → F
  | 0 => y₀
  | k + 1 => lam k • u + (1 - lam k) • T (halpernIter T u lam y₀ k)

/-- Stepwise definitional equation for `MonotoneOperator.halpernIter`. -/
theorem halpernIter_def {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : F → F) (u : F) (lam : ℕ → ℝ) (y₀ : F) :
    ∀ k : ℕ, halpernIter T u lam y₀ k =
      match k with
      | 0 => y₀
      | m + 1 => lam m • u + (1 - lam m) • T (halpernIter T u lam y₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `MonotoneOperator.halpernIter` at index `0`. -/
@[simp, grind =]
theorem halpernIter_zero {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : F → F) (u : F) (lam : ℕ → ℝ) (y₀ : F) :
    halpernIter T u lam y₀ 0 = y₀ := rfl

/-- Recursive step of `MonotoneOperator.halpernIter` at index `k + 1`. -/
@[simp, grind =]
theorem halpernIter_succ {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : F → F) (u : F) (lam : ℕ → ℝ) (y₀ : F) (k : ℕ) :
    halpernIter T u lam y₀ (k + 1) =
      lam k • u + (1 - lam k) • T (halpernIter T u lam y₀ k) := rfl

/-- **Halpern–Wittmann strong convergence theorem**: let $T : H \to H$ be $1$-Lipschitz on a real
Hilbert space with nonempty fixed-point set $\mathrm{Fix}(T)$, let $u, y_0 \in H$, and let
$(\lambda_k) \subset (0, 1)$ satisfy $\lambda_k \to 0$, $\sum_k \lambda_k = \infty$, and
$\sum_k |\lambda_{k+1} - \lambda_k| < \infty$. Then the Halpern sequence
$y_{k+1} = \lambda_k u + (1 - \lambda_k) T(y_k)$ converges strongly to the metric projection
$P_{\mathrm{Fix}(T)}(u)$. -/
theorem tendsto_halpernIter_nearestPointProj [CompleteSpace H] {T : H → H}
    (hT : LipschitzWith 1 T) (hfix : (Function.fixedPoints T).Nonempty)
    (u y₀ : H) {lam : ℕ → ℝ} (hlam_Ioo : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_zero : Tendsto lam atTop (𝓝 0)) (hlam_div : ¬ Summable lam)
    (hlam_var : Summable (fun k ↦ |lam (k + 1) - lam k|)) :
    Tendsto (halpernIter T u lam y₀) atTop
      (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) u)) := by
  let y : ℕ → H := halpernIter T u lam y₀
  have hclosed : IsClosed (Function.fixedPoints T) := isClosed_fixedPoints_of_lipschitzWith_one hT
  have hconv : Convex ℝ (Function.fixedPoints T) := convex_fixedPoints_of_lipschitzWith_one hT
  set p : H := Metric.nearestPointProj (Function.fixedPoints T) u
  have hp_mem : p ∈ Function.fixedPoints T :=
    Metric.nearestPointProj_mem_of_mem_unpSet <| by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hfix hclosed hconv]; trivial
  have hp_vi : ∀ q ∈ Function.fixedPoints T, ⟪u - p, q - p⟫_ℝ ≤ 0 :=
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hfix hclosed hconv u).2
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ (hlam_Ioo k).1
  have hlam_lt : ∀ k, lam k < 1 := fun k ↦ (hlam_Ioo k).2
  set R : ℝ := max ‖y₀ - p‖ ‖u - p‖
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  have hy_bd : ∀ k, ‖y k - p‖ ≤ R := fun k ↦ by
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      have hsub : y (k + 1) - p = lam k • (u - p) + (1 - lam k) • (T (y k) - p) := by
        calc lam k • u + (1 - lam k) • T (y k) - p
            = lam k • u + (1 - lam k) • T (y k) - (lam k • p + (1 - lam k) • p) := by
                rw [← add_smul, add_sub_cancel, one_smul]
          _ = lam k • (u - p) + (1 - lam k) • (T (y k) - p) := by
                rw [smul_sub, smul_sub]; abel
      have hT_le : ‖T (y k) - p‖ ≤ ‖y k - p‖ := hT.isQuasiNonexpansive (y k) p hp_mem
      calc ‖y (k + 1) - p‖
          ≤ ‖lam k • (u - p)‖ + ‖(1 - lam k) • (T (y k) - p)‖ := by rw [hsub]; exact norm_add_le _ _
        _ = lam k * ‖u - p‖ + (1 - lam k) * ‖T (y k) - p‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (hlam_pos k).le,
              Real.norm_of_nonneg (sub_nonneg.mpr (hlam_lt k).le)]
        _ ≤ lam k * R + (1 - lam k) * R := by
            have h1 : lam k * ‖u - p‖ ≤ lam k * R :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (hlam_pos k).le
            have h2 : (1 - lam k) * ‖T (y k) - p‖ ≤ (1 - lam k) * R :=
              mul_le_mul_of_nonneg_left (hT_le.trans ih) (sub_nonneg.mpr (hlam_lt k).le)
            linarith
        _ = R := by ring
  have hrange_bd : Bornology.IsBounded (Set.range y) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R + ‖p‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    calc ‖y k‖ = ‖(y k - p) + p‖ := by abel_nf
      _ ≤ ‖y k - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ R + ‖p‖ := add_le_add_left (hy_bd k) _
  have huTy_bd : ∀ k, ‖u - T (y k)‖ ≤ 2 * R := fun k ↦ by
    calc ‖u - T (y k)‖ = ‖(u - p) - (T (y k) - p)‖ := by congr 1; abel
      _ ≤ ‖u - p‖ + ‖T (y k) - p‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (le_max_right _ _)
          ((hT.isQuasiNonexpansive (y k) p hp_mem).trans (hy_bd k))
      _ = 2 * R := by ring
  have hsum_div : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, lam k) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hlam_pos k).le).mp hlam_div
  have hsucc_diff_zero : Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) := by
    have hrec_diff : ∀ k, ‖y (k + 2) - y (k + 1)‖ ≤
        (1 - lam (k + 1)) * ‖y (k + 1) - y k‖ + lam (k + 1) * 0 +
          2 * R * |lam (k + 1) - lam k| := fun k ↦ by
      have hdecomp : y (k + 2) - y (k + 1) =
          (1 - lam (k + 1)) • (T (y (k + 1)) - T (y k)) +
            (lam (k + 1) - lam k) • (u - T (y k)) := by
        change (lam (k + 1) • u + (1 - lam (k + 1)) • T (y (k + 1))) -
          (lam k • u + (1 - lam k) • T (y k)) = _
        rw [smul_sub, smul_sub, sub_smul, sub_smul, sub_smul, sub_smul, sub_smul,
          one_smul, one_smul]
        abel
      have hTlip : ‖T (y (k + 1)) - T (y k)‖ ≤ ‖y (k + 1) - y k‖ := by
        simpa [dist_eq_norm] using hT.dist_le_mul (y (k + 1)) (y k)
      calc ‖y (k + 2) - y (k + 1)‖
          ≤ ‖(1 - lam (k + 1)) • (T (y (k + 1)) - T (y k))‖ +
              ‖(lam (k + 1) - lam k) • (u - T (y k))‖ := by rw [hdecomp]; exact norm_add_le _ _
        _ = (1 - lam (k + 1)) * ‖T (y (k + 1)) - T (y k)‖ +
              |lam (k + 1) - lam k| * ‖u - T (y k)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hlam_lt _).le),
              Real.norm_eq_abs]
        _ ≤ (1 - lam (k + 1)) * ‖y (k + 1) - y k‖ + |lam (k + 1) - lam k| * (2 * R) :=
            add_le_add (mul_le_mul_of_nonneg_left hTlip (sub_nonneg.mpr (hlam_lt _).le))
              (mul_le_mul_of_nonneg_left (huTy_bd k) (abs_nonneg _))
        _ = (1 - lam (k + 1)) * ‖y (k + 1) - y k‖ + lam (k + 1) * 0 +
              2 * R * |lam (k + 1) - lam k| := by ring
    have hshift_div : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, lam (k + 1)) atTop atTop := by
      have hnsum : ¬ Summable (fun k ↦ lam (k + 1)) := by
        rwa [summable_nat_add_iff 1]
      exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hlam_pos (k + 1)).le).mp hnsum
    exact xu_tendsto_zero_of_summable_add (U := fun k ↦ ‖y (k + 1) - y k‖)
      (θ := fun k ↦ lam (k + 1)) (ε := fun _ ↦ 0) (γ := fun k ↦ 2 * R * |lam (k + 1) - lam k|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun k ↦ (hlam_pos (k + 1)).le)
      (Eventually.of_forall fun k ↦ (hlam_lt (k + 1)).le)
      (Eventually.of_forall hrec_diff)
      hshift_div (fun _ hδ ↦ Eventually.of_forall fun _ ↦ hδ.le)
      (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
      (hlam_var.mul_left (2 * R))
  have hres_zero : Tendsto (fun k ↦ y k - T (y k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbound : ∀ k, ‖y k - T (y k)‖ ≤ ‖y (k + 1) - y k‖ + lam k * (2 * R) := fun k ↦ by
      have h1 : y (k + 1) - T (y k) = lam k • (u - T (y k)) := by
        change lam k • u + (1 - lam k) • T (y k) - T (y k) = _
        rw [sub_smul, one_smul, smul_sub]; abel
      calc ‖y k - T (y k)‖ = ‖(y k - y (k + 1)) + (y (k + 1) - T (y k))‖ := by congr 1; abel
        _ ≤ ‖y k - y (k + 1)‖ + ‖y (k + 1) - T (y k)‖ := norm_add_le _ _
        _ = ‖y (k + 1) - y k‖ + lam k * ‖u - T (y k)‖ := by
            rw [norm_sub_rev, h1, norm_smul, Real.norm_of_nonneg (hlam_pos k).le]
        _ ≤ ‖y (k + 1) - y k‖ + lam k * (2 * R) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (huTy_bd k) (hlam_pos k).le) _
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa using hsucc_diff_zero.add (hlam_zero.mul_const (2 * R)))
  let s : ℕ → ℝ := fun k ↦ ⟪u - p, y (k + 1) - p⟫_ℝ
  have hs_limsup_le : limsup s atTop ≤ 0 := by
    have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range y)) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded
        TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hrange_bd
    have hle_of_eps : ∀ ε > 0, limsup s atTop ≤ ε := fun ε hε ↦ by
      have hfreq : ∃ᶠ k in atTop, limsup s atTop - ε < s k :=
        frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le atTop
          (Eventually.of_forall fun k ↦ by
            have habs := (abs_real_inner_le_norm (u - p) (y (k + 1) - p)).trans
              (mul_le_mul_of_nonneg_left (hy_bd (k + 1)) (norm_nonneg _))
            exact neg_le_of_abs_le habs)) (by linarith)
      obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
      obtain ⟨z, ψ, hψ_mono, hz_weak⟩ :=
        TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
          (u := fun n ↦ y (φ n + 1)) fun n ↦ mem_range_self _
      have hcomp_mono : StrictMono (fun n ↦ φ (ψ n) + 1) :=
        (hφ_mono.comp hψ_mono).add_const 1
      have hz_fix : z ∈ Function.fixedPoints T :=
        hT.isWeaklyDemiclosedAtZero (fun n ↦ y (φ (ψ n) + 1)) z hz_weak
          (hres_zero.comp hcomp_mono.tendsto_atTop)
      have hs_sub : Tendsto (fun n ↦ s (φ (ψ n))) atTop (𝓝 ⟪u - p, z - p⟫_ℝ) := by
        have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_weak)
          (innerSL ℝ (u - p))
        simpa only [s, innerSL_apply_apply, inner_sub_right] using
          heval.sub_const ⟪u - p, p⟫_ℝ
      have hle_z : limsup s atTop - ε ≤ ⟪u - p, z - p⟫_ℝ :=
        ge_of_tendsto hs_sub (Eventually.of_forall fun n ↦ (hφ_lt (ψ n)).le)
      linarith [hp_vi z hz_fix]
    exact le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle_of_eps ε hε
  have hrec_sq : ∀ k, ‖y (k + 1) - p‖ ^ 2 ≤
      (1 - lam k) * ‖y k - p‖ ^ 2 + lam k * (2 * s k) := fun k ↦ by
    have hsplit : (1 - lam k) • (T (y k) - p) = (y (k + 1) - p) - lam k • (u - p) := by
      calc (1 - lam k) • (T (y k) - p)
          = (lam k • u + (1 - lam k) • T (y k) - (lam k • p + (1 - lam k) • p)) -
              lam k • (u - p) := by rw [smul_sub, smul_sub]; abel
        _ = (y (k + 1) - p) - lam k • (u - p) := by
              rw [← add_smul, add_sub_cancel, one_smul]; rfl
    have hexp : ‖(1 - lam k) • (T (y k) - p)‖ ^ 2 =
        ‖y (k + 1) - p‖ ^ 2 - 2 * lam k * s k + lam k ^ 2 * ‖u - p‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real, real_inner_smul_right,
        real_inner_comm (u - p) (y (k + 1) - p), norm_smul,
        Real.norm_of_nonneg (hlam_pos k).le, mul_pow]
      dsimp only [s]; ring
    have hT_sq : ‖(1 - lam k) • (T (y k) - p)‖ ^ 2 ≤ (1 - lam k) * ‖y k - p‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hlam_lt k).le), mul_pow]
      have h1 : (1 - lam k) ^ 2 ≤ 1 - lam k := by
        nlinarith [hlam_pos k, hlam_lt k]
      have h2 : ‖T (y k) - p‖ ^ 2 ≤ ‖y k - p‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hT.isQuasiNonexpansive (y k) p hp_mem) 2
      calc (1 - lam k) ^ 2 * ‖T (y k) - p‖ ^ 2
          ≤ (1 - lam k) * ‖T (y k) - p‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ (1 - lam k) * ‖y k - p‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (hlam_lt k).le)
    have hsq_nn : 0 ≤ lam k ^ 2 * ‖u - p‖ ^ 2 := by positivity
    linarith
  have h2s_ev : ∀ δ > 0, ∀ᶠ k in atTop, 2 * s k ≤ δ := fun δ hδ ↦ by
    have hs_bdd : IsBoundedUnder (· ≤ ·) atTop s :=
      isBoundedUnder_of ⟨‖u - p‖ * R, fun k ↦
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hy_bd (k + 1)) (norm_nonneg _))⟩
    have hev : ∀ᶠ k in atTop, s k < δ / 2 :=
      eventually_lt_of_limsup_lt (hs_limsup_le.trans_lt (half_pos hδ)) hs_bdd
    exact hev.mono fun k hk ↦ by linarith
  have hnorm_sq_zero : Tendsto (fun k ↦ ‖y k - p‖ ^ 2) atTop (𝓝 0) :=
    xu_tendsto_zero_of_eventually_mul
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun k ↦ (hlam_pos k).le)
      (Eventually.of_forall fun k ↦ (hlam_lt k).le)
      (Eventually.of_forall hrec_sq) hsum_div h2s_ev
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_zero

end HalpernWittmann

end VanishingContractionAndHalpern

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nontrivial positive and negative witnesses for `IsMetricMonotone` (with $W = \mathrm{Id}$). -/
private theorem exists_nontrivial_isMetricMonotone_witness [Nontrivial H] :
    ∃ (W : H →L[ℝ] H) (A B : H → Set H),
      IsMetricOperator W 1 1 ∧ IsMetricMonotone W A ∧ ¬ IsMetricMonotone W B := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨ContinuousLinearMap.id ℝ H, ofFun id, ofFun (fun x ↦ -x), isMetricOperator_id,
    fun _ _ _ _ hu hv' ↦ by
      rw [mem_ofFun_iff] at hu hv'; subst hu; subst hv'
      simp,
    fun h ↦ ?_⟩
  have hneg : 0 ≤ ⟪v - 0, ContinuousLinearMap.id ℝ H ((-v) - (-0))⟫_ℝ :=
    h (x := v) (y := 0) rfl rfl
  simp only [sub_zero, neg_zero, ContinuousLinearMap.id_apply, inner_neg_right,
    real_inner_self_eq_norm_sq, neg_nonneg] at hneg
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]

/-- Nontrivial positive and negative witnesses for `IsMetricMaximalMonotone`
(with $W = \mathrm{Id}$). -/
private theorem exists_nontrivial_isMetricMaximalMonotone_witness [Nontrivial H] :
    ∃ (W : H →L[ℝ] H) (A B : H → Set H),
      IsMetricOperator W 1 1 ∧ IsMetricMaximalMonotone W A ∧ ¬ IsMetricMaximalMonotone W B := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨ContinuousLinearMap.id ℝ H, ofFun id, ofFun fun x ↦ -x, isMetricOperator_id, ?_, ?_⟩
  · rw [isMetricMaximalMonotone_iff_image Function.bijective_id]
    have heq : (fun x : H ↦ ContinuousLinearMap.id ℝ H '' ofFun id x) = ofFun id := by
      funext x; simp [ofFun_def]
    rw [heq]; exact isMaximalMonotone_ofFun_id
  · intro h
    have hneg : 0 ≤ ⟪v - 0, ContinuousLinearMap.id ℝ H ((-v) - (-0))⟫_ℝ :=
      h.1 (x := v) (y := 0) rfl rfl
    simp only [sub_zero, neg_zero, ContinuousLinearMap.id_apply, inner_neg_right,
      real_inner_self_eq_norm_sq, neg_nonneg] at hneg
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]

/-- Nontrivial positive and negative witnesses for `IsMetricFirmlyNonexpansive` (with $W =
\mathrm{Id}$). -/
private theorem exists_nontrivial_isMetricFirmlyNonexpansive_witness [Nontrivial H] :
    ∃ (W : H →L[ℝ] H) (T S : H → H),
      IsMetricOperator W 1 1 ∧ IsMetricFirmlyNonexpansive W T ∧
        ¬ IsMetricFirmlyNonexpansive W S := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨ContinuousLinearMap.id ℝ H, fun x ↦ (1 / 2 : ℝ) • x, fun x ↦ -x, isMetricOperator_id,
    fun x y ↦ ?_, fun h ↦ ?_⟩
  · simp only [ContinuousLinearMap.id_apply, ← smul_sub, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow]
    norm_num
    nlinarith [sq_nonneg ‖x - y‖]
  · have hbad := h v 0
    simp only [neg_zero, sub_zero, ContinuousLinearMap.id_apply, inner_neg_left, inner_neg_right,
      neg_neg, real_inner_self_eq_norm_sq] at hbad
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]

/-- Nontrivial positive and negative witnesses for `IsMetricAveraged` (with $W = \mathrm{Id}$). -/
private theorem exists_nontrivial_isMetricAveraged_witness [Nontrivial H] :
    ∃ (W : H →L[ℝ] H) (T S : H → H),
      IsMetricOperator W 1 1 ∧ IsMetricAveraged W (1 / 2) T ∧ ¬ IsMetricAveraged W (1 / 2) S := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨ContinuousLinearMap.id ℝ H, fun x ↦ (1 / 2 : ℝ) • x, fun x ↦ (2 : ℝ) • x,
    isMetricOperator_id, ?_, ?_⟩
  · refine ⟨by norm_num, fun _ ↦ 0, fun _ _ ↦ by simp [metricNorm_nonneg], fun x ↦ ?_⟩
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_zero, add_zero]
  · rintro ⟨-, R, hR, hS⟩
    have hRv : R v - R 0 = (3 : ℝ) • v := by
      have h1 := hS v; have h0 := hS 0
      simp only [smul_zero, zero_add] at h0
      have hR0 : R 0 = 0 := by
        have hmul := congrArg (fun z : H ↦ (2 : ℝ) • z) h0
        simp only [smul_zero] at hmul
        rw [smul_smul] at hmul
        norm_num at hmul
        exact hmul.symm
      rw [hR0, sub_zero]
      have h2 := congrArg (fun z : H ↦ (2 : ℝ) • z) h1
      rw [smul_add, smul_smul, smul_smul, smul_smul] at h2
      norm_num at h2
      have h3 : R v = (4 : ℝ) • v - v := eq_sub_of_add_eq' h2.symm
      rw [h3, show (4 : ℝ) • v - v = (3 : ℝ) • v by
        rw [show (3 : ℝ) • v = (4 - 1 : ℝ) • v by norm_num, sub_smul, one_smul]]
    have hle := hR v 0
    rw [hRv, sub_zero, metricNorm_smul, show |(3 : ℝ)| = 3 by norm_num] at hle
    have hpos : 0 < metricNorm (ContinuousLinearMap.id ℝ H) v := by
      rw [metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
      exact norm_pos_iff.mpr hv
    linarith

/-- Hypothesis sharpness for `tendsto_zero_of_le_mul_add_vanishing`: at the boundary $\kappa = 1$,
even with $\delta_k = 0$ and $c = 1$, the constant sequence $e_k = 1$ satisfies
$e_{k+1} \le 1 \cdot e_k + c \delta_k$ yet fails to converge to $0$. -/
theorem vanishing_input_contraction_sharpness_kappa_one :
    let e : ℕ → ℝ := fun _ ↦ 1
    let δ : ℕ → ℝ := fun _ ↦ 0
    (∀ k, 0 ≤ e k) ∧ (∀ k, 0 ≤ δ k) ∧ (∀ k, e (k + 1) ≤ 1 * e k + 1 * δ k) ∧
      Tendsto δ atTop (𝓝 0) ∧ ¬ Tendsto e atTop (𝓝 0) := by
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun _ ↦ by norm_num, tendsto_const_nhds,
    fun h ↦ ?_⟩
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h10

end Witnesses

end MonotoneOperator
