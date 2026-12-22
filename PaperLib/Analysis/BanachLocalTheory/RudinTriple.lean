module

public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.PartitionOfUnity

/-!
# Projection Constants in `C(K)` and Rudin Triples

This module establishes two foundational pillars linking Banach local theory in spaces of
continuous functions on compact Hausdorff spaces with compact group symmetries and reproducing
kernels:

1. **Equality of absolute and relative projection constants in `C(K, 𝕜)`.** For every compact
   Hausdorff space `K` and every finite-dimensional subspace `M ⊆ C(K, 𝕜)` over `𝕜 ∈ {ℝ, ℂ}`,
   `NormedSpace.projectionConstant 𝕜 M = M.relativeProjectionConstant`. The proof is elementary
   and avoids Riesz–Markov representation or biduals: equicontinuity of the unit ball of `M`,
   a continuous partition of unity subordinate to a finite open cover of `K`, coordinatewise
   Hahn–Banach extension into finite `ℓ_∞` (`Submodule.exists_extension_piLp_top`), and Neumann
   series inversion yield retractions of norm arbitrarily close to any retraction `C(K, 𝕜) →L[𝕜] M`.

2. **Rudin triples, Haar pushforward, orthogonal projections, and reproducing kernels.** For a
   compact Hausdorff space `K` with a Borel probability measure `μ`, a compact Hausdorff group `G`
   with normalized left-invariant Borel measure `m`, and a continuous action of `G` on `K`
   satisfying transitivity, `G`-invariance of `μ` on `C(K, ℂ)`, and uniform density of the span
   of finite-dimensional `G`-invariant subspaces (`IsRudinTriple μ m`), we prove:
   - strict positivity of `∫ f ∂μ` for nonzero nonnegative `f ∈ C(K, ℝ)` and full support
     (`μ.IsOpenPosMeasure`), yielding injectivity of `C(K, ℂ) → Lp ℂ 2 μ`;
   - the scalar and Banach-valued Haar pushforward integral identity
     `∫ x, f x ∂μ = ∫ g, f (g • y) ∂m`;
   - equivariance of the `L²(μ)`-orthogonal projection `π_S : C(K, ℂ) →L[ℂ] S` onto any
     finite-dimensional `G`-invariant subspace `S`;
   - existence, uniqueness, and all structural properties of the continuous reproducing kernel
     `k_S : C(K × K, ℂ)`, including the exact operator norm identity
     `‖π_S‖ = ∫ y, ‖k_S (x, y)‖ ∂μ` for every `x ∈ K`;
   - concrete nontrivial Rudin triple witnesses on finite discrete groups and on the compact
     connected Lie group `Circle`.

## Main declarations

- `Submodule.projectionConstant_eq_relativeProjectionConstant_continuousMap`:
  `NormedSpace.projectionConstant 𝕜 M = M.relativeProjectionConstant` for finite-dimensional
  `M ⊆ C(K, 𝕜)` over `𝕜 ∈ {ℝ, ℂ}`.
- `ContinuousMap.compSmulCLM`: continuous linear precomposition operator `f ↦ (x ↦ f (g • x))`
  on `C(K, 𝕜)` with `@[simp, grind =]` evaluation, monoid, and isometry API.
- `Submodule.IsSmulInvariant`: `G`-invariance predicate for subspaces of `C(K, 𝕜)`.
- `IsRudinTriple`: structure packaging transitivity (R1), integral invariance (R2), and density
  of finite-dimensional `G`-invariant subspaces (R3).
- `IsRudinTriple.integral_pos_of_nonneg_of_ne_zero`, `IsRudinTriple.isOpenPosMeasure`,
  `IsRudinTriple.eq_zero_of_integral_norm_sq_eq_zero`: full-support and `L²`-injectivity results.
- `IsRudinTriple.integral_eq_integral_haar`, `IsRudinTriple.integral_eq_integral_haar_banach`:
  scalar and Banach-valued Haar pushforward integral identities.
- `IsRudinTriple.orthoProjLp`, `IsRudinTriple.orthoProjCLM`,
  `IsRudinTriple.orthoProjCLM_compSmul`: `L²(μ)`-orthogonal projections onto finite-dimensional
  subspaces and `G`-equivariance on invariant subspaces.
- `IsRudinTriple.reproducingKernel`, `IsRudinTriple.reproducingKernelSection`,
  `IsRudinTriple.reproducingKernel_unique`, `IsRudinTriple.orthoProjLp_apply_eq_inner`,
  `IsRudinTriple.orthoProjLp_apply_eq_integral`, `IsRudinTriple.orthoProjCLM_apply_eq_integral`,
  `IsRudinTriple.reproducingKernel_mem`, `IsRudinTriple.reproducingKernel_conj_symm`,
  `IsRudinTriple.reproducingKernel_smul`, `IsRudinTriple.reproducingKernel_diag`,
  `IsRudinTriple.integral_norm_sq_reproducingKernel`,
  `IsRudinTriple.sqrt_integral_norm_sq_reproducingKernel`,
  `IsRudinTriple.opNorm_orthoProjCLM_eq_integral`: complete reproducing kernel theory.
- `IsRudinTriple.of_finite_group`, `IsRudinTriple.circle`,
  `IsRudinTriple.circle_twoDim_witness`: concrete nontrivial Rudin triple witnesses.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Ryll-Wojtaszczyk Formulas for bihomogeneous polynomials on the sphere*, arXiv:2411.12579
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Module Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal

universe u v

/-! ### Part 1: Absolute vs. relative projection constant in `C(K, 𝕜)` -/

namespace Submodule

section ContinuousMapProjectionConstant

variable {𝕜 : Type u} {K : Type v} [RCLike 𝕜]
  [TopologicalSpace K] [CompactSpace K] [T2Space K]

omit [T2Space K] in
/-- Equicontinuity of the unit ball of a finite-dimensional subspace `M ⊆ C(K, 𝕜)`. -/
private theorem exists_open_nhds_norm_sub_le (M : Submodule 𝕜 C(K, 𝕜)) [FiniteDimensional 𝕜 M]
    {ε : ℝ} (hε : 0 < ε) (x : K) :
    ∃ U : Set K, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ f : M, ‖f.val y - f.val x‖ ≤ ε * ‖f‖ := by
  let b := Module.finBasis 𝕜 M
  let φ : Fin (Module.finrank 𝕜 M) → M →L[𝕜] 𝕜 := fun i ↦ (b.coord i).toContinuousLinearMap
  set C : ℝ := ∑ i : Fin (Module.finrank 𝕜 M), ‖φ i‖
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ norm_nonneg (φ i)
  have hC1_pos : 0 < C + 1 := by linarith
  set δ : ℝ := ε / (C + 1)
  have hδ_pos : 0 < δ := div_pos hε hC1_pos
  let U : Set K := ⋂ i : Fin (Module.finrank 𝕜 M), {y : K | ‖(b i).val y - (b i).val x‖ < δ}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((b i).val.continuous.sub continuous_const).norm continuous_const
  refine ⟨U, hU_open, mem_iInter.2 fun i ↦ by simpa using hδ_pos, fun y hy f ↦ ?_⟩
  have hf_eq : f = ∑ i, φ i f • b i := (b.sum_repr f).symm
  have hval : ∀ z : K, f.val z = ∑ i, φ i f * (b i).val z := fun z ↦ by
    conv_lhs => rw [hf_eq]
    simp
  have hdiff : f.val y - f.val x = ∑ i, φ i f * ((b i).val y - (b i).val x) := by
    rw [hval y, hval x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  calc ‖∑ i, φ i f * ((b i).val y - (b i).val x)‖
      ≤ ∑ i, ‖φ i f * ((b i).val y - (b i).val x)‖ := norm_sum_le _ _
    _ = ∑ i, ‖φ i f‖ * ‖(b i).val y - (b i).val x‖ := by simp_rw [norm_mul]
    _ ≤ ∑ i, (‖φ i‖ * ‖f‖) * δ := Finset.sum_le_sum fun i _ ↦ by
        have hi : ‖(b i).val y - (b i).val x‖ < δ := by simpa [U] using mem_iInter.1 hy i
        exact mul_le_mul ((φ i).le_opNorm f) hi.le (norm_nonneg _) (by positivity)
    _ = (C * δ) * ‖f‖ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    _ ≤ ε * ‖f‖ := mul_le_mul_of_nonneg_right
        (by dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ hC1_pos]; nlinarith) (norm_nonneg f)

/-- Approximate norm-one factorization of `M ↪ C(K, 𝕜)` through `PiLp ∞ (fun _ : Fin N ↦ 𝕜)`. -/
private theorem exists_approx_factorization_piLp_top (M : Submodule 𝕜 C(K, 𝕜))
    [FiniteDimensional 𝕜 M] {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (E : M →L[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜))
      (R : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] C(K, 𝕜)),
      ‖E‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧ ∀ f : M, ‖R (E f) - f.val‖ ≤ ε * ‖f‖ := by
  choose U hU_open hxU hU_osc using fun x : K ↦ exists_open_nhds_norm_sub_le M hε x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ ↦ mem_iUnion.2 ⟨x, hxU x⟩
  let N : ℕ := t.card
  let e : Fin N ≃ t := t.equivFin.symm
  let pts : Fin N → K := fun i ↦ (e i).val
  let V : Fin N → Set K := fun i ↦ U (pts i)
  have hV_cover : (univ : Set K) ⊆ ⋃ i : Fin N, V i := fun y hy ↦ by
    obtain ⟨x, hx⟩ := mem_iUnion.1 (ht hy)
    obtain ⟨hxt, hyU⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨e.symm ⟨x, hxt⟩, by simpa [V, pts] using hyU⟩
  obtain ⟨ψ, hψ_supp, hψ_sum, hψ_mem, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun i ↦ hU_open (pts i)) isCompact_univ hV_cover
  have hψ_nonneg : ∀ (i : Fin N) (y : K), 0 ≤ ψ i y := fun i y ↦ (hψ_mem i y).1
  have hψ_sum_eq : ∀ y : K, ∑ i : Fin N, ψ i y = 1 := fun y ↦ by
    simpa [Finset.sum_apply] using hψ_sum (mem_univ y)
  let E_lin : M →ₗ[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜) :=
    { toFun := fun f ↦ WithLp.toLp ∞ (fun i ↦ f.val (pts i))
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
  let E : M →L[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜) := E_lin.mkContinuous 1 fun f ↦ by
    rw [one_mul, PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · simp
    · exact ciSup_le fun i ↦ f.val.norm_coe_le_norm (pts i)
  let R_lin : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →ₗ[𝕜] C(K, 𝕜) :=
    { toFun := fun a ↦ ⟨fun y ↦ ∑ i : Fin N, (RCLike.ofReal (ψ i y) : 𝕜) * a i, by fun_prop⟩
      map_add' := fun a b ↦ by
        ext y
        simp only [ContinuousMap.coe_mk, add_apply, PiLp.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        ext y
        simp only [ContinuousMap.coe_mk, smul_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  let R : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] C(K, 𝕜) := R_lin.mkContinuous 1 fun a ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg a)]
    intro y
    change ‖∑ i : Fin N, (RCLike.ofReal (ψ i y) : 𝕜) * a i‖ ≤ ‖a‖
    calc ‖∑ i : Fin N, (RCLike.ofReal (ψ i y) : 𝕜) * a i‖
        ≤ ∑ i : Fin N, ‖(RCLike.ofReal (ψ i y) : 𝕜) * a i‖ := norm_sum_le _ _
      _ = ∑ i : Fin N, ψ i y * ‖a i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hψ_nonneg i y)]
      _ ≤ ∑ i : Fin N, ψ i y * ‖a‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le a i) (hψ_nonneg i y)
      _ = (∑ i : Fin N, ψ i y) * ‖a‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖a‖ := by rw [hψ_sum_eq y, one_mul]
  refine ⟨N, E, R, LinearMap.mkContinuous_norm_le _ zero_le_one _,
    LinearMap.mkContinuous_norm_le _ zero_le_one _, fun f ↦ ?_⟩
  rw [ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg f))]
  intro y
  have hsum_cast : (∑ i : Fin N, (RCLike.ofReal (ψ i y) : 𝕜)) = 1 := by
    rw [← map_sum, hψ_sum_eq y, map_one]
  have hdiff : (R (E f) - f.val) y =
      ∑ i : Fin N, (RCLike.ofReal (ψ i y) : 𝕜) * (f.val (pts i) - f.val y) := by
    change (∑ i : Fin N, (RCLike.ofReal (ψ i y) : 𝕜) * f.val (pts i)) - f.val y = _
    conv_lhs => rw [← one_mul (f.val y), ← hsum_cast, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  calc ‖∑ i : Fin N, (RCLike.ofReal (ψ i y) : 𝕜) * (f.val (pts i) - f.val y)‖
      ≤ ∑ i : Fin N, ‖(RCLike.ofReal (ψ i y) : 𝕜) * (f.val (pts i) - f.val y)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ψ i y * (ε * ‖f‖) := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hψ_nonneg i y)]
        by_cases h0 : ψ i y = 0
        · simp [h0]
        · have hyV : y ∈ V i := hψ_supp i (subset_tsupport (ψ i) h0)
          exact mul_le_mul_of_nonneg_left
            (by rw [norm_sub_rev]; exact hU_osc (pts i) y hyV f) (hψ_nonneg i y)
    _ = (∑ i : Fin N, ψ i y) * (ε * ‖f‖) := (Finset.sum_mul _ _ _).symm
    _ = ε * ‖f‖ := by rw [hψ_sum_eq y, one_mul]

/-- Bound `(range j).relativeProjectionConstant ≤ ‖P‖ₑ` from any retraction `P : C(K, 𝕜) →L[𝕜] M`.
-/
private theorem relativeProjectionConstant_range_le_of_retraction_continuousMap
    (M : Submodule 𝕜 C(K, 𝕜)) [FiniteDimensional 𝕜 M]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (j : M →ₗᵢ[𝕜] X)
    (P : C(K, 𝕜) →L[𝕜] M) (hP : ∀ y : M, P y.val = y) :
    (LinearMap.range j.toLinearMap).relativeProjectionConstant ≤ ‖P‖ₑ := by
  have _ : CompleteSpace M := FiniteDimensional.completeSpace 𝕜 M
  have hstep : ∀ ε : ℝ, 0 < ε → ‖P‖ * ε < 1 →
      (LinearMap.range j.toLinearMap).relativeProjectionConstant ≤
        ENNReal.ofReal (‖P‖ / (1 - ‖P‖ * ε)) := by
    intro ε hε hPε
    obtain ⟨N, E, R, hE_le, hR_le, hRE_approx⟩ := exists_approx_factorization_piLp_top M hε
    let e_j : M ≃ₗᵢ[𝕜] LinearMap.range j.toLinearMap := j.equivRange
    obtain ⟨S, hS_ext, hS_norm⟩ :=
      (LinearMap.range j.toLinearMap).exists_extension_piLp_top
        (E.comp e_j.symm.toLinearIsometry.toContinuousLinearMap)
    have hS_le : ‖S‖ ≤ 1 := by
      rw [hS_norm]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul hE_le e_j.symm.toLinearIsometry.norm_toContinuousLinearMap_le
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    let A : X →L[𝕜] C(K, 𝕜) := R.comp S
    have hA_le : ‖A‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le R S).trans <|
      (mul_le_mul hR_le hS_le (norm_nonneg S) zero_le_one).trans_eq (one_mul 1)
    have hAj : ∀ f : M, A (j f) = R (E f) := fun f ↦ by
      change R (S (e_j f)) = R (E f)
      rw [hS_ext (e_j f)]
      change R (E (e_j.symm (e_j f))) = R (E f)
      rw [e_j.symm_apply_apply]
    let T : M →L[𝕜] M := P.comp (A.comp j.toContinuousLinearMap)
    let D : M →L[𝕜] M := (1 : M →L[𝕜] M) - T
    have hD_le : ‖D‖ ≤ ‖P‖ * ε :=
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg P) hε.le) fun f ↦ by
        have hDf : D f = P (f.val - R (E f)) := by
          change f - P (A (j f)) = P (f.val - R (E f))
          rw [hAj f, map_sub, hP f]
        rw [hDf]
        calc ‖P (f.val - R (E f))‖
            ≤ ‖P‖ * ‖f.val - R (E f)‖ := P.le_opNorm _
          _ = ‖P‖ * ‖R (E f) - f.val‖ := by rw [norm_sub_rev]
          _ ≤ ‖P‖ * (ε * ‖f‖) := mul_le_mul_of_nonneg_left (hRE_approx f) (norm_nonneg P)
          _ = ‖P‖ * ε * ‖f‖ := by ring
    let u : (M →L[𝕜] M)ˣ := Units.oneSub D (hD_le.trans_lt hPε)
    let Tinv : M →L[𝕜] M := (↑u⁻¹ : M →L[𝕜] M)
    have hTinv_oneSub : Tinv * (1 - D) = 1 := u.inv_mul
    have hu_val : (1 : M →L[𝕜] M) - D = T := sub_sub_cancel (1 : M →L[𝕜] M) T
    have hTinv_le : ‖Tinv‖ ≤ (1 - ‖P‖ * ε)⁻¹ := by
      have h_id : Tinv = 1 + Tinv * D := ContinuousLinearMap.ext fun f ↦ by
        have h1 : (Tinv * (1 - D)) f = f := by rw [hTinv_oneSub]; rfl
        change Tinv f = f + Tinv (D f)
        have h2 : Tinv (f - D f) = f := h1
        rw [map_sub] at h2
        exact eq_add_of_sub_eq h2
      have h1_le : ‖(1 : M →L[𝕜] M)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hnorm : ‖Tinv‖ ≤ 1 + ‖Tinv‖ * (‖P‖ * ε) := by
        calc ‖Tinv‖ = ‖(1 : M →L[𝕜] M) + Tinv * D‖ := by rw [← h_id]
          _ ≤ ‖(1 : M →L[𝕜] M)‖ + ‖Tinv * D‖ := ContinuousLinearMap.opNorm_add_le _ _
          _ ≤ 1 + ‖Tinv‖ * ‖D‖ := add_le_add h1_le (ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ 1 + ‖Tinv‖ * (‖P‖ * ε) := by gcongr
      rw [inv_eq_one_div, le_div_iff₀ (sub_pos.2 hPε)]
      linarith
    let Q : X →L[𝕜] LinearMap.range j.toLinearMap :=
      e_j.toLinearIsometry.toContinuousLinearMap.comp (Tinv.comp (P.comp A))
    have hQ_retract : ∀ y : LinearMap.range j.toLinearMap, Q y = y := by
      rintro ⟨_, f, rfl⟩
      change e_j (Tinv (P (A (j f)))) = e_j f
      have hTf : (Tinv * T) f = f := by rw [← hu_val, hTinv_oneSub]; rfl
      exact congrArg e_j hTf
    refine (Submodule.relativeProjectionConstant_le_of_retraction Q hQ_retract).trans ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖Q‖
        ≤ ‖e_j.toLinearIsometry.toContinuousLinearMap‖ * ‖Tinv.comp (P.comp A)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖Tinv‖ * ‖P.comp A‖) :=
          mul_le_mul e_j.toLinearIsometry.norm_toContinuousLinearMap_le
            (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_nonneg _)
            zero_le_one
      _ ≤ 1 * ((1 - ‖P‖ * ε)⁻¹ * (‖P‖ * 1)) := by
          gcongr
          exact (ContinuousLinearMap.opNorm_comp_le P A).trans
            (mul_le_mul_of_nonneg_left hA_le (norm_nonneg P))
      _ = ‖P‖ / (1 - ‖P‖ * ε) := by ring
  let εSeq : ℕ → ℝ := fun n ↦ (2 * (‖P‖ + 1) * ((n : ℝ) + 1))⁻¹
  have hεSeq_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ by dsimp only [εSeq]; positivity
  have hPεSeq_lt : ∀ n : ℕ, ‖P‖ * εSeq n < 1 := fun n ↦ by
    dsimp only [εSeq]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    nlinarith [norm_nonneg P, Nat.cast_nonneg (α := ℝ) n]
  have h_tendsto_ε : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <|
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
  have h_tendsto_real : Tendsto (fun n : ℕ ↦ ‖P‖ / (1 - ‖P‖ * εSeq n)) atTop (𝓝 ‖P‖) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 - ‖P‖ * εSeq n) atTop (𝓝 (1 - ‖P‖ * 0)) :=
      tendsto_const_nhds.sub (h_tendsto_ε.const_mul ‖P‖)
    have hdiv := (tendsto_const_nhds (x := ‖P‖)).div hden (by norm_num)
    simpa [Pi.div_def] using hdiv
  have h_tendsto_enn :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖P‖ / (1 - ‖P‖ * εSeq n))) atTop (𝓝 ‖P‖ₑ) := by
    rw [← ofReal_norm]
    exact (ENNReal.continuous_ofReal.tendsto ‖P‖).comp h_tendsto_real
  exact ge_of_tendsto h_tendsto_enn (Eventually.of_forall fun n ↦
    hstep (εSeq n) (hεSeq_pos n) (hPεSeq_lt n))

/-- **Absolute equals relative projection constant in `C(K, 𝕜)`.** For every compact Hausdorff space
`K`, scalar field `𝕜 ∈ {ℝ, ℂ}`, and finite-dimensional subspace `M ⊆ C(K, 𝕜)`, the absolute
projection constant of `M` equals its relative projection constant in `C(K, 𝕜)`. -/
theorem projectionConstant_eq_relativeProjectionConstant_continuousMap
    (M : Submodule 𝕜 C(K, 𝕜)) [FiniteDimensional 𝕜 M] :
    NormedSpace.projectionConstant 𝕜 M = M.relativeProjectionConstant := by
  refine le_antisymm ?_ M.relativeProjectionConstant_le_projectionConstant
  rw [NormedSpace.projectionConstant_le_iff]
  intro X _ _ j
  rw [Submodule.le_relativeProjectionConstant_iff]
  intro P hP
  exact relativeProjectionConstant_range_le_of_retraction_continuousMap M j P hP

end ContinuousMapProjectionConstant

end Submodule

/-! ### Part 2: Group action on `C(K, 𝕜)`, invariant subspaces, and Rudin triples -/

namespace ContinuousMap

section CompSmul

variable {𝕜 G K : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace K] [CompactSpace K]

/-- Precomposition by a continuous action `g • ·` as a continuous `𝕜`-linear operator
`C(K, 𝕜) →L[𝕜] C(K, 𝕜)`. -/
noncomputable def compSmulCLM [SMul G K] [ContinuousConstSMul G K] (g : G) :
    C(K, 𝕜) →L[𝕜] C(K, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp ⟨fun x ↦ g • x, continuous_const_smul g⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    1 fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      exact fun x ↦ f.norm_coe_le_norm (g • x)

/-- Defining pointwise formula for `ContinuousMap.compSmulCLM`. -/
theorem compSmulCLM_def [SMul G K] [ContinuousConstSMul G K] (g : G) (f : C(K, 𝕜)) :
    (compSmulCLM g f : K → 𝕜) = fun x ↦ f (g • x) := by
  rfl

@[simp, grind =]
theorem compSmulCLM_apply [SMul G K] [ContinuousConstSMul G K] (g : G) (f : C(K, 𝕜)) (x : K) :
    compSmulCLM g f x = f (g • x) := by
  rfl

@[simp, grind =]
theorem compSmulCLM_one [Monoid G] [MulAction G K] [ContinuousConstSMul G K] (f : C(K, 𝕜)) :
    compSmulCLM (1 : G) f = f := by
  ext x; simp

@[simp, grind =]
theorem compSmulCLM_mul [Monoid G] [MulAction G K] [ContinuousConstSMul G K]
    (g h : G) (f : C(K, 𝕜)) :
    compSmulCLM h (compSmulCLM g f) = compSmulCLM (g * h) f := by
  ext x; simp [mul_smul]

@[simp, grind =]
theorem norm_compSmulCLM_apply [Group G] [MulAction G K] [ContinuousConstSMul G K]
    (g : G) (f : C(K, 𝕜)) :
    ‖compSmulCLM g f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    exact fun x ↦ f.norm_coe_le_norm (g • x)
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    have hx : f x = compSmulCLM g f (g⁻¹ • x) := by simp
    rw [hx]
    exact (compSmulCLM g f).norm_coe_le_norm (g⁻¹ • x)

end CompSmul

end ContinuousMap

namespace Submodule

section SmulInvariant

variable {𝕜 K : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace K] [CompactSpace K]

/-- A subspace `S ⊆ C(K, 𝕜)` is **`G`-invariant** if precomposition `f ↦ (x ↦ f (g • x))` preserves
`S` for every `g : G`. -/
def IsSmulInvariant (S : Submodule 𝕜 C(K, 𝕜)) (G : Type*) [SMul G K]
    [ContinuousConstSMul G K] : Prop :=
  ∀ (g : G) (f : C(K, 𝕜)), f ∈ S → ContinuousMap.compSmulCLM g f ∈ S

@[simp, grind =]
theorem isSmulInvariant_iff (S : Submodule 𝕜 C(K, 𝕜)) (G : Type*) [SMul G K]
    [ContinuousConstSMul G K] :
    S.IsSmulInvariant G ↔ ∀ (g : G) (f : C(K, 𝕜)), f ∈ S → ContinuousMap.compSmulCLM g f ∈ S :=
  Iff.rfl

end SmulInvariant

end Submodule

namespace MeasureTheory

/-- A **Rudin triple** consists of a compact Hausdorff space `K` with a Borel probability measure
`μ`, a compact Hausdorff topological group `G` with a normalized left-invariant Borel measure `m`,
and a continuous action of `G` on `K` satisfying:
- **(R1)** transitivity (`MulAction.IsPretransitive G K`),
- **(R2)** `G`-invariance of `∫ · ∂μ` on `C(K, ℂ)`,
- **(R3)** uniform density in `C(K, ℂ)` of the linear span of a family of finite-dimensional
  `G`-invariant subspaces. -/
structure IsRudinTriple {K G : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MulAction G K] [ContinuousSMul G K]
    (μ : Measure K) [IsProbabilityMeasure μ]
    (m : Measure G) [IsProbabilityMeasure m] [m.IsMulLeftInvariant] : Prop where
  /-- **(R1) Transitivity:** the group `G` acts transitively on `K`. -/
  isPretransitive : MulAction.IsPretransitive G K
  /-- **(R2) Invariance:** integration against `μ` is `G`-invariant on `C(K, ℂ)`. -/
  integral_smul : ∀ (g : G) (f : C(K, ℂ)), ∫ x, f (g • x) ∂μ = ∫ x, f x ∂μ
  /-- **(R3) Density:** there exists a family of finite-dimensional `G`-invariant subspaces of
  `C(K, ℂ)` whose linear span is uniformly dense in `C(K, ℂ)`. -/
  exists_dense_invariant_span :
    ∃ ℱ : Set (Submodule ℂ C(K, ℂ)),
      (∀ S ∈ ℱ, FiniteDimensional ℂ S ∧ S.IsSmulInvariant G) ∧
        Dense ((sSup ℱ : Submodule ℂ C(K, ℂ)) : Set C(K, ℂ))

/-! ### Part 3: Full support, `L²` embedding, and Haar pushforward -/

namespace IsRudinTriple

section HaarPushforward

variable {K G : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G K] [ContinuousSMul G K]
  {μ : Measure K} [IsProbabilityMeasure μ]
  {m : Measure G} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]

/-- `G`-invariance of `μ` for real-valued continuous functions on `K`. -/
theorem integral_smul_real (hR : IsRudinTriple μ m) (g : G) (f : C(K, ℝ)) :
    ∫ x, f (g • x) ∂μ = ∫ x, f x ∂μ := by
  let fC : C(K, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h := hR.integral_smul g fC
  change ∫ x, ((f (g • x) : ℝ) : ℂ) ∂μ = ∫ x, ((f x : ℝ) : ℂ) ∂μ at h
  rw [integral_complex_ofReal, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

omit [T2Space K] in
/-- Every continuous function on compact `K` with values in a normed space is integrable against a
finite Borel measure. -/
private theorem integrable_continuousMap_measure {E : Type*} [NormedAddCommGroup E]
    (f : C(K, E)) : Integrable f μ := by
  simpa only [integrableOn_univ] using
    f.continuous.continuousOn.integrableOn_compact' (μ := μ) isCompact_univ MeasurableSet.univ

/-- **Strict positivity on nonzero nonnegative continuous functions.** In a Rudin triple, every
nonnegative continuous function `f : C(K, ℝ)` with `f ≠ 0` has strictly positive integral
`0 < ∫ x, f x ∂μ`. -/
theorem integral_pos_of_nonneg_of_ne_zero (hR : IsRudinTriple μ m) {f : C(K, ℝ)}
    (hf_nonneg : 0 ≤ f) (hf_ne : f ≠ 0) : 0 < ∫ x, f x ∂μ := by
  have hx0_exists : ∃ x₀ : K, f x₀ ≠ 0 := by
    by_contra! h
    exact hf_ne (ContinuousMap.ext h)
  obtain ⟨x₀, hx₀⟩ := hx0_exists
  have hfx₀_pos : 0 < f x₀ := lt_of_le_of_ne (hf_nonneg x₀) hx₀.symm
  set c : ℝ := f x₀ / 2
  have hc_pos : 0 < c := half_pos hfx₀_pos
  let U : G → Set K := fun g ↦ {y : K | c < f (g • y)}
  have hU_open : ∀ g : G, IsOpen (U g) := fun g ↦
    isOpen_lt continuous_const (f.continuous.comp (continuous_const_smul g))
  have _ : MulAction.IsPretransitive G K := hR.isPretransitive
  have hcover : (univ : Set K) ⊆ ⋃ g : G, U g := fun y _ ↦ by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G y x₀
    refine mem_iUnion.2 ⟨g, ?_⟩
    change c < f (g • y)
    rw [hg]; dsimp only [c]; linarith
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
  have ht_nonempty : t.Nonempty := by
    obtain ⟨g, hg⟩ := mem_iUnion.1 (ht (mem_univ x₀))
    obtain ⟨hgt, _⟩ := mem_iUnion.1 hg
    exact ⟨g, hgt⟩
  have hsum_ge : ∀ y : K, c ≤ ∑ g ∈ t, f (g • y) := fun y ↦ by
    obtain ⟨g₀, hg₀⟩ := mem_iUnion.1 (ht (mem_univ y))
    obtain ⟨hg₀t, hyU⟩ := mem_iUnion.1 hg₀
    exact (hyU : c < f (g₀ • y)).le.trans
      (Finset.single_le_sum (fun g _ ↦ hf_nonneg (g • y)) hg₀t)
  have hint_g : ∀ g ∈ t, Integrable (fun y : K ↦ f (g • y)) μ := fun g _ ↦
    integrable_continuousMap_measure
      ⟨fun y ↦ f (g • y), f.continuous.comp (continuous_const_smul g)⟩
  have hmono : c ≤ ∫ y, (∑ g ∈ t, f (g • y)) ∂μ :=
    (by simp : c = ∫ _ : K, c ∂μ).trans_le <|
      integral_mono (integrable_const c) (integrable_finsetSum t hint_g) hsum_ge
  have heval : ∫ y, (∑ g ∈ t, f (g • y)) ∂μ = (t.card : ℝ) * ∫ y, f y ∂μ := by
    rw [integral_finsetSum t hint_g,
      Finset.sum_congr rfl fun g _ ↦ hR.integral_smul_real g f, Finset.sum_const, nsmul_eq_mul]
  exact (mul_pos_iff_of_pos_left (Nat.cast_pos.2 ht_nonempty.card_pos)).1 (by linarith)

/-- **Full topological support of `μ`.** Every nonempty open subset of `K` has strictly positive
`μ`-measure. -/
theorem isOpenPosMeasure (hR : IsRudinTriple μ m) : μ.IsOpenPosMeasure := by
  refine ⟨fun U hU_open ⟨x₀, hx₀⟩ hμU ↦ ?_⟩
  obtain ⟨f, hf_compl, hf_x₀, hf_range⟩ :=
    exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl isClosed_singleton
      (Set.disjoint_singleton_right.2 (Set.notMem_compl_iff.2 hx₀))
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have h1 : f x₀ = 1 := hf_x₀ (mem_singleton x₀)
    have h2 : f x₀ = 0 := congrArg (fun g : C(K, ℝ) ↦ g x₀) h0
    linarith
  have hpos : 0 < ∫ x, f x ∂μ :=
    hR.integral_pos_of_nonneg_of_ne_zero (fun x ↦ (hf_range x).1) hf_ne
  have hle_ind : ∀ x : K, f x ≤ U.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx]; exact (hf_range x).2
    · simp only [Set.indicator_of_notMem hx]; exact (hf_compl hx).le
  have hle : ∫ x, f x ∂μ ≤ ∫ x, U.indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
    integral_mono (integrable_continuousMap_measure f)
      ((integrable_const (1 : ℝ)).indicator hU_open.measurableSet) hle_ind
  rw [integral_indicator_const _ hU_open.measurableSet, smul_eq_mul, mul_one,
    Measure.real, hμU, ENNReal.toReal_zero] at hle
  linarith

/-- **Injectivity of `C(K, ℂ) → L²(μ)`.** A continuous complex-valued function with vanishing
`L²(μ)` norm is identically zero. -/
theorem eq_zero_of_integral_norm_sq_eq_zero (hR : IsRudinTriple μ m) {f : C(K, ℂ)}
    (hf : ∫ x, ‖f x‖ ^ 2 ∂μ = 0) : f = 0 := by
  let g : C(K, ℝ) := ⟨fun x ↦ ‖f x‖ ^ 2, (continuous_norm.comp f.continuous).pow 2⟩
  have hg_nonneg : 0 ≤ g := fun x ↦ sq_nonneg ‖f x‖
  have hg_zero : g = 0 := by
    by_contra hg_ne
    exact (hR.integral_pos_of_nonneg_of_ne_zero hg_nonneg hg_ne).ne' hf
  ext x
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (congrArg (fun h : C(K, ℝ) ↦ h x) hg_zero))

/-- Helper: if `∫ z, d z * star (d z) ∂μ = 0` for `d : C(K, ℂ)`, then `d = 0`. -/
private theorem eq_zero_of_integral_mul_star_eq_zero (hR : IsRudinTriple μ m) {d : C(K, ℂ)}
    (hd : ∫ z, d z * star (d z) ∂μ = 0) : d = 0 := by
  have hcast : (fun z : K ↦ d z * star (d z)) = fun z : K ↦ ((‖d z‖ ^ 2 : ℝ) : ℂ) := by
    funext z
    rw [RCLike.star_def, RCLike.mul_conj]
    norm_cast
  rw [hcast, integral_complex_ofReal] at hd
  exact hR.eq_zero_of_integral_norm_sq_eq_zero (Complex.ofReal_injective hd)

/-- Helper: two continuous functions `u, v : C(K, ℂ)` with identical `L²(μ)` pairings against all
`f : C(K, ℂ)` coincide. -/
private theorem eq_of_forall_integral_mul_star_eq (hR : IsRudinTriple μ m) {u v : C(K, ℂ)}
    (h : ∀ f : C(K, ℂ), ∫ z, f z * star (u z) ∂μ = ∫ z, f z * star (v z) ∂μ) : u = v := by
  let d : C(K, ℂ) := u - v
  have hint1 : Integrable (fun z : K ↦ d z * star (u z)) μ :=
    integrable_continuousMap_measure ⟨fun z ↦ d z * star (u z), by fun_prop⟩
  have hint2 : Integrable (fun z : K ↦ d z * star (v z)) μ :=
    integrable_continuousMap_measure ⟨fun z ↦ d z * star (v z), by fun_prop⟩
  have hzero : ∫ z, d z * star (d z) ∂μ = 0 := by
    have hpt : (fun z : K ↦ d z * star (d z)) =
        fun z : K ↦ d z * star (u z) - d z * star (v z) := by
      funext z; simp only [d, sub_apply, star_sub, mul_sub]
    rw [hpt, integral_sub hint1 hint2, h d, sub_self]
  exact sub_eq_zero.1 (hR.eq_zero_of_integral_mul_star_eq_zero hzero)

/-- **Haar pushforward identity (scalar case).** For every continuous function `f : C(K, ℂ)` and
every basepoint `y : K`, integrating `f` against `μ` equals integrating the orbit map
`g ↦ f (g • y)` against the normalized Haar measure `m`. -/
theorem integral_eq_integral_haar (hR : IsRudinTriple μ m) (f : C(K, ℂ)) (y : K) :
    ∫ x, f x ∂μ = ∫ g, f (g • y) ∂m := by
  have hm_eq : m = TauCeti.haarProb G :=
    Measure.isMulLeftInvariant_eq_of_measure_univ_eq m (TauCeti.haarProb G) (by simp)
  have _ : m.IsMulRightInvariant := by rw [hm_eq]; infer_instance
  let F : G → K → ℂ := fun g x ↦ f (g • x)
  have hF_cont : Continuous F.uncurry :=
    f.continuous.comp (continuous_smul.comp (continuous_fst.prodMk continuous_snd))
  have hswap : ∫ g, (∫ x, f (g • x) ∂μ) ∂m = ∫ x, (∫ g, f (g • x) ∂m) ∂μ :=
    integral_integral_swap_of_hasCompactSupport hF_cont (HasCompactSupport.of_compactSpace _)
  have hlhs : ∫ g, (∫ x, f (g • x) ∂μ) ∂m = ∫ x, f x ∂μ := by
    have hcongr : (fun g : G ↦ ∫ x, f (g • x) ∂μ) = fun _ ↦ ∫ x, f x ∂μ :=
      funext fun g ↦ hR.integral_smul g f
    rw [hcongr, integral_const]; simp
  have _ : MulAction.IsPretransitive G K := hR.isPretransitive
  have hrhs : ∫ x, (∫ g, f (g • x) ∂m) ∂μ = ∫ g, f (g • y) ∂m := by
    have hcongr : (fun x : K ↦ ∫ g, f (g • x) ∂m) = fun _ ↦ ∫ g, f (g • y) ∂m := by
      funext x
      obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G y x
      have hrewrite : (fun g : G ↦ f (g • x)) = fun g : G ↦ f ((g * h) • y) :=
        funext fun g ↦ by rw [← hh, mul_smul]
      rw [hrewrite]
      exact integral_mul_right_eq_self (μ := m) (fun g : G ↦ f (g • y)) h
    rw [hcongr, integral_const]; simp
  rw [← hlhs, hswap, hrhs]

/-- **Haar pushforward identity (Banach-valued case).** For any complex Banach space `E`, every
continuous function `f : C(K, E)`, and every basepoint `y : K`, the Bochner integrals against `μ`
and along the `G`-orbit of `y` coincide: `∫ x, f x ∂μ = ∫ g, f (g • y) ∂m`. -/
theorem integral_eq_integral_haar_banach (hR : IsRudinTriple μ m) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (f : C(K, E)) (y : K) :
    ∫ x, f x ∂μ = ∫ g, f (g • y) ∂m := by
  have hf_int : Integrable f μ := integrable_continuousMap_measure f
  have hfg_int : Integrable (fun g : G ↦ f (g • y)) m := by
    have hcont : Continuous (fun g : G ↦ f (g • y)) :=
      f.continuous.comp (continuous_smul.comp (continuous_id.prodMk continuous_const))
    simpa only [integrableOn_univ] using
      hcont.continuousOn.integrableOn_compact' (μ := m) isCompact_univ MeasurableSet.univ
  by_contra hne
  have hsub_ne : (∫ x, f x ∂μ) - (∫ g, f (g • y) ∂m) ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨φ, _, hφ_val⟩ := exists_dual_vector ℂ ((∫ x, f x ∂μ) - (∫ g, f (g • y) ∂m))
    (norm_ne_zero_iff.2 hsub_ne)
  have hφ_eq : φ (∫ x, f x ∂μ) = φ (∫ g, f (g • y) ∂m) := by
    rw [← ContinuousLinearMap.integral_comp_comm φ hf_int,
      ← ContinuousLinearMap.integral_comp_comm φ hfg_int]
    exact hR.integral_eq_integral_haar ⟨fun x ↦ φ (f x), φ.continuous.comp f.continuous⟩ y
  have hzero : φ ((∫ x, f x ∂μ) - (∫ g, f (g • y) ∂m)) = 0 := by rw [map_sub, hφ_eq, sub_self]
  rw [hzero] at hφ_val
  exact hsub_ne (norm_eq_zero.1 (Complex.ofReal_injective hφ_val.symm))

end HaarPushforward

/-! ### Part 4: Orthogonal projections and reproducing kernels -/

section ReproducingKernel

variable {K G : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G K] [ContinuousSMul G K]
  {μ : Measure K} [IsProbabilityMeasure μ]
  {m : Measure G} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]

/-- Image of a finite-dimensional subspace `S ⊆ C(K, ℂ)` inside `Lp ℂ 2 μ`. -/
private noncomputable def lpSubmodule (S : Submodule ℂ C(K, ℂ)) : Submodule ℂ (Lp ℂ 2 μ) :=
  S.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap

/-- Linear equivalence between `S` and its image in `Lp ℂ 2 μ`. -/
private noncomputable def lpSubmoduleEquiv (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ)) :
    S ≃ₗ[ℂ] lpSubmodule (μ := μ) S :=
  have _ : μ.IsOpenPosMeasure := hR.isOpenPosMeasure
  Submodule.equivMapOfInjective (ContinuousMap.toLp 2 μ ℂ).toLinearMap
    (ContinuousMap.toLp_injective μ) S

private theorem lpSubmodule_finiteDimensional (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] : FiniteDimensional ℂ (lpSubmodule (μ := μ) S) :=
  (lpSubmoduleEquiv hR S).finiteDimensional

private theorem lpSubmodule_hasOrthogonalProjection (hR : IsRudinTriple μ m)
    (S : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ S] :
    (lpSubmodule (μ := μ) S).HasOrthogonalProjection := by
  have _ : FiniteDimensional ℂ (lpSubmodule (μ := μ) S) := lpSubmodule_finiteDimensional hR S
  have _ : CompleteSpace (lpSubmodule (μ := μ) S) := FiniteDimensional.completeSpace ℂ _
  infer_instance

/-- The **`L²(μ)`-orthogonal projection** from `Lp ℂ 2 μ` onto a finite-dimensional subspace
`S ⊆ C(K, ℂ)`, defined canonically via orthogonal projection onto the image of `S` in `Lp ℂ 2 μ`
and the inverse of the injective inclusion `S ≃ₗ[ℂ] S_L2`. -/
noncomputable def orthoProjLp (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] : Lp ℂ 2 μ →L[ℂ] S :=
  have _ : FiniteDimensional ℂ (lpSubmodule (μ := μ) S) := lpSubmodule_finiteDimensional hR S
  have _ : (lpSubmodule (μ := μ) S).HasOrthogonalProjection :=
    lpSubmodule_hasOrthogonalProjection hR S
  (lpSubmoduleEquiv hR S).symm.toLinearMap.toContinuousLinearMap.comp
    (lpSubmodule (μ := μ) S).orthogonalProjectionOnto

/-- Restriction of the `L²(μ)`-orthogonal projection onto a finite-dimensional subspace
`S ⊆ C(K, ℂ)` to a continuous linear operator `C(K, ℂ) →L[ℂ] S`. -/
noncomputable def orthoProjCLM (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] : C(K, ℂ) →L[ℂ] S :=
  (hR.orthoProjLp S).comp (ContinuousMap.toLp 2 μ ℂ)

/-- Relationship between `orthoProjCLM` and `orthoProjLp` on continuous functions. -/
theorem orthoProjCLM_eq_orthoProjLp (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (f : C(K, ℂ)) :
    hR.orthoProjCLM S f = hR.orthoProjLp S (ContinuousMap.toLp 2 μ ℂ f) := by
  rfl

private theorem toLp_orthoProjLp (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (f : Lp ℂ 2 μ) :
    ContinuousMap.toLp 2 μ ℂ (hR.orthoProjLp S f).val =
      (have _ := lpSubmodule_hasOrthogonalProjection hR S;
        (lpSubmodule (μ := μ) S).starProjection f) := by
  have _ : FiniteDimensional ℂ (lpSubmodule (μ := μ) S) := lpSubmodule_finiteDimensional hR S
  have _ : (lpSubmodule (μ := μ) S).HasOrthogonalProjection :=
    lpSubmodule_hasOrthogonalProjection hR S
  change (lpSubmoduleEquiv hR S
    ((lpSubmoduleEquiv hR S).symm ((lpSubmodule (μ := μ) S).orthogonalProjectionOnto f))).val = _
  rw [(lpSubmoduleEquiv hR S).apply_symm_apply]
  rfl

/-- `orthoProjCLM hR S` restricts to the identity on `S`. -/
@[simp]
theorem orthoProjCLM_apply_mem (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (f : S) :
    hR.orthoProjCLM S f.val = f := by
  have _ : μ.IsOpenPosMeasure := hR.isOpenPosMeasure
  have _ : (lpSubmodule (μ := μ) S).HasOrthogonalProjection :=
    lpSubmodule_hasOrthogonalProjection hR S
  apply Subtype.ext
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ
  rw [orthoProjCLM_eq_orthoProjLp, toLp_orthoProjLp]
  exact Submodule.starProjection_eq_self_iff.2 (Submodule.mem_map_of_mem f.property)

/-- Orthogonality of the residual `f - π_S f` against every `s ∈ S` in `L²(μ)`. -/
theorem orthoProjCLM_orthogonal (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (f : C(K, ℂ)) {s : C(K, ℂ)} (hs : s ∈ S) :
    ∫ x, star (s x) * (f x - (hR.orthoProjCLM S f).val x) ∂μ = 0 := by
  have _ : (lpSubmodule (μ := μ) S).HasOrthogonalProjection :=
    lpSubmodule_hasOrthogonalProjection hR S
  have hinner : inner ℂ (ContinuousMap.toLp 2 μ ℂ s)
      (ContinuousMap.toLp 2 μ ℂ (f - (hR.orthoProjCLM S f).val)) = 0 := by
    rw [map_sub, orthoProjCLM_eq_orthoProjLp, toLp_orthoProjLp]
    have h0 := Submodule.starProjection_inner_eq_zero (K := lpSubmodule (μ := μ) S)
      (ContinuousMap.toLp 2 μ ℂ f) (ContinuousMap.toLp 2 μ ℂ s) (Submodule.mem_map_of_mem hs)
    rw [← inner_conj_symm, h0, map_zero]
  rw [ContinuousMap.inner_toLp] at hinner
  simpa only [sub_apply, RCLike.star_def, mul_comm] using hinner

/-- **`G`-equivariance of `π_S`.** For every finite-dimensional `G`-invariant subspace
`S ⊆ C(K, ℂ)`, the orthogonal projection `π_S` commutes with the group action on `C(K, ℂ)`. -/
theorem orthoProjCLM_compSmul (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (hS : S.IsSmulInvariant G) (g : G) (f : C(K, ℂ)) :
    (hR.orthoProjCLM S (ContinuousMap.compSmulCLM g f)).val =
      ContinuousMap.compSmulCLM g (hR.orthoProjCLM S f).val := by
  set u : C(K, ℂ) := (hR.orthoProjCLM S (ContinuousMap.compSmulCLM g f)).val
  set v : C(K, ℂ) := ContinuousMap.compSmulCLM g (hR.orthoProjCLM S f).val
  have huv_mem : u - v ∈ S :=
    S.sub_mem (hR.orthoProjCLM S (ContinuousMap.compSmulCLM g f)).property (hS g _
        (hR.orthoProjCLM S f).property)
  have horth_u : ∫ x, star ((u - v) x) * (f (g • x) - u x) ∂μ = 0 := by
    simpa [u] using hR.orthoProjCLM_orthogonal S (ContinuousMap.compSmulCLM g f) huv_mem
  have horth_v : ∫ x, star ((u - v) x) * (f (g • x) - v x) ∂μ = 0 := by
    let s' : C(K, ℂ) := ContinuousMap.compSmulCLM g⁻¹ (u - v)
    have h0 := hR.orthoProjCLM_orthogonal S f (hS g⁻¹ (u - v) huv_mem)
    let integrand : C(K, ℂ) :=
      ⟨fun y ↦ star (s' y) * (f y - (hR.orthoProjCLM S f).val y), by fun_prop⟩
    have hshift := hR.integral_smul g integrand
    have hEq : (fun x : K ↦ integrand (g • x)) =
        fun x : K ↦ star ((u - v) x) * (f (g • x) - v x) :=
      funext fun x ↦ by simp [integrand, s', v]
    rw [hEq] at hshift
    exact hshift.trans h0
  have hint_u : Integrable (fun x : K ↦ star ((u - v) x) * (f (g • x) - u x)) μ :=
    integrable_continuousMap_measure ⟨fun x ↦ star ((u - v) x) * (f (g • x) - u x), by fun_prop⟩
  have hint_v : Integrable (fun x : K ↦ star ((u - v) x) * (f (g • x) - v x)) μ :=
    integrable_continuousMap_measure ⟨fun x ↦ star ((u - v) x) * (f (g • x) - v x), by fun_prop⟩
  have hzero : ∫ x, (u - v) x * star ((u - v) x) ∂μ = 0 := by
    have hpt : (fun x : K ↦ (u - v) x * star ((u - v) x)) =
        fun x : K ↦ star ((u - v) x) * (f (g • x) - v x) -
          star ((u - v) x) * (f (g • x) - u x) :=
      funext fun x ↦ by simp only [sub_apply]; ring
    rw [hpt, integral_sub hint_v hint_u, horth_v, horth_u, sub_zero]
  exact sub_eq_zero.1 (hR.eq_zero_of_integral_mul_star_eq_zero hzero)

/-- Chosen `L²(μ)`-orthonormal basis of `S`, obtained by pulling back `stdOrthonormalBasis` of
`lpSubmodule S` along `lpSubmoduleEquiv`. -/
private noncomputable def orthoBasisS (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] :
    Fin (Module.finrank ℂ (lpSubmodule (μ := μ) S)) → S :=
  have _ : FiniteDimensional ℂ (lpSubmodule (μ := μ) S) := lpSubmodule_finiteDimensional hR S
  fun j ↦ (lpSubmoduleEquiv hR S).symm (stdOrthonormalBasis ℂ (lpSubmodule (μ := μ) S) j)

private theorem toLp_orthoBasisS (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (j : Fin (Module.finrank ℂ (lpSubmodule (μ := μ) S))) :
    ContinuousMap.toLp 2 μ ℂ (orthoBasisS hR S j).val =
      (have _ := lpSubmodule_finiteDimensional hR S;
        (stdOrthonormalBasis ℂ (lpSubmodule (μ := μ) S) j : Lp ℂ 2 μ)) := by
  have _ : FiniteDimensional ℂ (lpSubmodule (μ := μ) S) := lpSubmodule_finiteDimensional hR S
  change (lpSubmoduleEquiv hR S (orthoBasisS hR S j)).val = _
  dsimp only [orthoBasisS]
  rw [(lpSubmoduleEquiv hR S).apply_symm_apply]

/-- The **reproducing kernel** `k_S : C(K × K, ℂ)` of a finite-dimensional subspace `S ⊆ C(K, ℂ)`
with respect to `L²(μ)`, given in an `L²(μ)`-orthonormal basis `(f_j)` of `S` by
`k_S (x, y) = ∑ j, star (f_j x) * f_j y`. -/
noncomputable def reproducingKernel (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] : C(K × K, ℂ) :=
  ⟨fun p ↦ ∑ j, star ((orthoBasisS hR S j).val p.1) * (orthoBasisS hR S j).val p.2, by fun_prop⟩

/-- The section `y ↦ k_S (x, y)` of the reproducing kernel as an element of `C(K, ℂ)`. -/
noncomputable def reproducingKernelSection (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (x : K) : C(K, ℂ) :=
  ⟨fun y ↦ hR.reproducingKernel S (x, y),
    (hR.reproducingKernel S).continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Defining formula for `IsRudinTriple.reproducingKernelSection`. -/
theorem reproducingKernelSection_def (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (x : K) :
    (hR.reproducingKernelSection S x : K → ℂ) = fun y ↦ hR.reproducingKernel S (x, y) := by
  rfl

@[simp, grind =]
theorem reproducingKernelSection_apply (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (x y : K) :
    hR.reproducingKernelSection S x y = hR.reproducingKernel S (x, y) := by
  rfl

private theorem reproducingKernelSection_eq_sum (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (x : K) :
    hR.reproducingKernelSection S x =
      ∑ j, star ((orthoBasisS hR S j).val x) • (orthoBasisS hR S j).val := by
  ext y
  change ∑ j, star ((orthoBasisS hR S j).val x) * (orthoBasisS hR S j).val y = _
  simp

/-- **Membership of kernel sections in `S`.** For every `x : K`, the continuous function
`y ↦ k_S (x, y)` belongs to `S`. -/
theorem reproducingKernel_mem (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (x : K) :
    hR.reproducingKernelSection S x ∈ S := by
  rw [reproducingKernelSection_eq_sum]
  exact S.sum_mem fun j _ ↦ S.smul_mem _ (orthoBasisS hR S j).property

/-- **Conjugate symmetry of the reproducing kernel.** For all `x, y : K`,
`k_S (x, y) = star (k_S (y, x))`. -/
theorem reproducingKernel_conj_symm (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (x y : K) :
    hR.reproducingKernel S (x, y) = star (hR.reproducingKernel S (y, x)) := by
  change (∑ j, star ((orthoBasisS hR S j).val x) * (orthoBasisS hR S j).val y) =
    star (∑ j, star ((orthoBasisS hR S j).val y) * (orthoBasisS hR S j).val x)
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul, star_star, mul_comm]

/-- **Reproducing formula on `Lp ℂ 2 μ` (inner-product form).** For every `f : Lp ℂ 2 μ` and
`x : K`, `(π_S f).1 x = ⟪toLp (k_S (x, ·)), f⟫_ℂ`. -/
theorem orthoProjLp_apply_eq_inner (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (f : Lp ℂ 2 μ) (x : K) :
    (hR.orthoProjLp S f).val x =
      inner ℂ (ContinuousMap.toLp 2 μ ℂ (hR.reproducingKernelSection S x)) f := by
  have _ : FiniteDimensional ℂ (lpSubmodule (μ := μ) S) := lpSubmodule_finiteDimensional hR S
  have _ : (lpSubmodule (μ := μ) S).HasOrthogonalProjection :=
    lpSubmodule_hasOrthogonalProjection hR S
  let b := stdOrthonormalBasis ℂ (lpSubmodule (μ := μ) S)
  have hproj : hR.orthoProjLp S f = ∑ j, inner ℂ (b j : Lp ℂ 2 μ) f • orthoBasisS hR S j := by
    have hrepr : (lpSubmodule (μ := μ) S).orthogonalProjectionOnto f =
        ∑ j, inner ℂ (b j) ((lpSubmodule (μ := μ) S).orthogonalProjectionOnto f) • b j :=
      (b.sum_repr' ((lpSubmodule (μ := μ) S).orthogonalProjectionOnto f)).symm
    have hcoeff : ∀ j, inner ℂ (b j) ((lpSubmodule (μ := μ) S).orthogonalProjectionOnto f) =
        inner ℂ (b j : Lp ℂ 2 μ) f := fun j ↦ by
      change inner ℂ (b j : Lp ℂ 2 μ) ((lpSubmodule (μ := μ) S).starProjection f) = _
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (b j).property]
    change (lpSubmoduleEquiv hR S).symm ((lpSubmodule (μ := μ) S).orthogonalProjectionOnto f) = _
    rw [hrepr, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hcoeff j]; rfl
  have hlhs : (hR.orthoProjLp S f).val x =
      ∑ j, inner ℂ (b j : Lp ℂ 2 μ) f * (orthoBasisS hR S j).val x := by
    rw [hproj]
    simp
  rw [hlhs, reproducingKernelSection_eq_sum, map_sum, sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, inner_smul_left, RCLike.star_def, starRingEnd_self_apply, toLp_orthoBasisS,
      mul_comm]

/-- **Reproducing formula on `Lp ℂ 2 μ` (integral form).** For every `f : Lp ℂ 2 μ` and `x : K`,
`(π_S f).1 x = ∫ y, f y * star (k_S (x, y)) ∂μ`. -/
theorem orthoProjLp_apply_eq_integral (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (f : Lp ℂ 2 μ) (x : K) :
    (hR.orthoProjLp S f).val x = ∫ y, f y * star (hR.reproducingKernel S (x, y)) ∂μ := by
  rw [orthoProjLp_apply_eq_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hR.reproducingKernelSection S x).coeFn_toLp (p := 2) (𝕜 := ℂ) μ] with y hy
  rw [hy, RCLike.inner_apply, reproducingKernelSection_apply, RCLike.star_def]

/-- **Reproducing formula on `C(K, ℂ)`.** For every `f : C(K, ℂ)` and `x : K`,
`(π_S f).1 x = ∫ y, f y * star (k_S (x, y)) ∂μ`. -/
theorem orthoProjCLM_apply_eq_integral (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (f : C(K, ℂ)) (x : K) :
    (hR.orthoProjCLM S f).val x = ∫ y, f y * star (hR.reproducingKernel S (x, y)) ∂μ := by
  rw [orthoProjCLM_eq_orthoProjLp, orthoProjLp_apply_eq_inner, ContinuousMap.inner_toLp]
  simp only [reproducingKernelSection_apply, RCLike.star_def]

/-- **Uniqueness of the continuous reproducing kernel.** Any `k : C(K × K, ℂ)` representing
`hR.orthoProjCLM S` via `(π_S f).1 x = ∫ y, f y * star (k (x, y)) ∂μ` for all `f : C(K, ℂ)` and
`x : K` coincides with `hR.reproducingKernel S`. -/
theorem reproducingKernel_unique (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] {k : C(K × K, ℂ)}
    (hk : ∀ (f : C(K, ℂ)) (x : K), (hR.orthoProjCLM S f).val x = ∫ y, f y * star (k (x, y)) ∂μ) :
    k = hR.reproducingKernel S := by
  ext ⟨x, y⟩
  let u : C(K, ℂ) := ⟨fun z ↦ k (x, z), k.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have heq : u = hR.reproducingKernelSection S x :=
    hR.eq_of_forall_integral_mul_star_eq fun f ↦
      (hk f x).symm.trans (hR.orthoProjCLM_apply_eq_integral S f x)
  exact congrArg (fun h : C(K, ℂ) ↦ h y) heq

/-- **Diagonal `G`-invariance of the reproducing kernel.** For every finite-dimensional
`G`-invariant subspace `S ⊆ C(K, ℂ)`, `k_S (g • x, g • y) = k_S (x, y)`. -/
theorem reproducingKernel_smul (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (hS : S.IsSmulInvariant G) (g : G) (x y : K) :
    hR.reproducingKernel S (g • x, g • y) = hR.reproducingKernel S (x, y) := by
  let u : C(K, ℂ) := hR.reproducingKernelSection S (g • x)
  let v : C(K, ℂ) := ContinuousMap.compSmulCLM g⁻¹ (hR.reproducingKernelSection S x)
  have heq : u = v := hR.eq_of_forall_integral_mul_star_eq fun f ↦ by
    change ∫ z, f z * star (hR.reproducingKernel S (g • x, z)) ∂μ =
      ∫ z, f z * star (hR.reproducingKernel S (x, g⁻¹ • z)) ∂μ
    rw [← hR.orthoProjCLM_apply_eq_integral S f (g • x)]
    have hcomm : (hR.orthoProjCLM S f).val (g • x) =
        (hR.orthoProjCLM S (ContinuousMap.compSmulCLM g f)).val x := by
      have h := congrArg (fun h' : C(K, ℂ) ↦ h' x) (hR.orthoProjCLM_compSmul S hS g f)
      simpa using h.symm
    rw [hcomm, hR.orthoProjCLM_apply_eq_integral S (ContinuousMap.compSmulCLM g f) x]
    let integrand : C(K, ℂ) :=
      ⟨fun ζ ↦ f (g • ζ) * star (hR.reproducingKernel S (x, ζ)), by fun_prop⟩
    simpa [integrand] using (hR.integral_smul g⁻¹ integrand).symm
  simpa [u, v] using congrArg (fun h : C(K, ℂ) ↦ h (g • y)) heq

/-- **Diagonal value of the reproducing kernel.** For every finite-dimensional `G`-invariant
subspace `S ⊆ C(K, ℂ)` and every `x : K`, `k_S (x, x) = Module.finrank ℂ S`. -/
theorem reproducingKernel_diag (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (hS : S.IsSmulInvariant G) (x : K) :
    hR.reproducingKernel S (x, x) = (Module.finrank ℂ S : ℂ) := by
  have _ : MulAction.IsPretransitive G K := hR.isPretransitive
  have _ : FiniteDimensional ℂ (lpSubmodule (μ := μ) S) := lpSubmodule_finiteDimensional hR S
  have hconst : ∀ y : K, hR.reproducingKernel S (y, y) = hR.reproducingKernel S (x, x) := fun y ↦ by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G y x
    rw [← hg, hR.reproducingKernel_smul S hS g y y]
  have hint_const : hR.reproducingKernel S (x, x) = ∫ y, hR.reproducingKernel S (y, y) ∂μ := by
    simp_rw [hconst, integral_const]; simp
  rw [hint_const]
  have hint_j : ∀ j : Fin (Module.finrank ℂ (lpSubmodule (μ := μ) S)),
      Integrable (fun y : K ↦ star ((orthoBasisS hR S j).val y) * (orthoBasisS hR S j).val y) μ :=
    fun j ↦ integrable_continuousMap_measure
      ⟨fun y ↦ star ((orthoBasisS hR S j).val y) * (orthoBasisS hR S j).val y, by fun_prop⟩
  change ∫ y, (∑ j, star ((orthoBasisS hR S j).val y) * (orthoBasisS hR S j).val y) ∂μ = _
  rw [integral_finsetSum _ fun j _ ↦ hint_j j]
  have hone : ∀ j : Fin (Module.finrank ℂ (lpSubmodule (μ := μ) S)),
      ∫ y, star ((orthoBasisS hR S j).val y) * (orthoBasisS hR S j).val y ∂μ = 1 := fun j ↦ by
    have hinner := ContinuousMap.inner_toLp (μ := μ) (𝕜 := ℂ)
      (orthoBasisS hR S j).val (orthoBasisS hR S j).val
    rw [toLp_orthoBasisS, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinner
    have hnorm1 : ‖((stdOrthonormalBasis ℂ (lpSubmodule (μ := μ) S) j : lpSubmodule (μ := μ) S) :
        Lp ℂ 2 μ)‖ = 1 :=
      (stdOrthonormalBasis ℂ (lpSubmodule (μ := μ) S)).orthonormal.1 j
    rw [hnorm1] at hinner
    simpa only [RCLike.star_def, mul_comm, RCLike.ofReal_one, one_pow] using hinner.symm
  simp_rw [hone]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    (lpSubmoduleEquiv hR S).finrank_eq]

/-- Squared `L²(μ)`-norm of a reproducing kernel section equals `Module.finrank ℂ S`. -/
theorem integral_norm_sq_reproducingKernel (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (hS : S.IsSmulInvariant G) (x : K) :
    ∫ y, ‖hR.reproducingKernel S (x, y)‖ ^ 2 ∂μ = (Module.finrank ℂ S : ℝ) := by
  let kx : S := ⟨hR.reproducingKernelSection S x, hR.reproducingKernel_mem S x⟩
  have hrepr := hR.orthoProjCLM_apply_eq_integral S kx.val x
  rw [hR.orthoProjCLM_apply_mem S kx] at hrepr
  have hlhs : kx.val x = (Module.finrank ℂ S : ℂ) := hR.reproducingKernel_diag S hS x
  have hpt : (fun y : K ↦ kx.val y * star (hR.reproducingKernel S (x, y))) =
      fun y : K ↦ ((‖hR.reproducingKernel S (x, y)‖ ^ 2 : ℝ) : ℂ) := funext fun y ↦ by
    change hR.reproducingKernel S (x, y) * star (hR.reproducingKernel S (x, y)) = _
    rw [RCLike.star_def, RCLike.mul_conj]
    norm_cast
  rw [hlhs, hpt, integral_complex_ofReal] at hrepr
  exact Complex.ofReal_injective hrepr.symm

/-- **`L²(μ)`-norm of reproducing kernel sections.** For every finite-dimensional
`G`-invariant subspace `S ⊆ C(K, ℂ)` and every `x : K`,
`Real.sqrt (∫ y, ‖k_S (x, y)‖ ^ 2 ∂μ) = Real.sqrt (Module.finrank ℂ S)`. -/
theorem sqrt_integral_norm_sq_reproducingKernel (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (hS : S.IsSmulInvariant G) (x : K) :
    Real.sqrt (∫ y, ‖hR.reproducingKernel S (x, y)‖ ^ 2 ∂μ) =
      Real.sqrt (Module.finrank ℂ S) := by
  rw [hR.integral_norm_sq_reproducingKernel S hS x]

/-- **Exact `C(K)` operator norm of `π_S`.** For every finite-dimensional `G`-invariant
subspace `S ⊆ C(K, ℂ)` and every `x : K`,
`‖hR.orthoProjCLM S‖ = ∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ`. -/
theorem opNorm_orthoProjCLM_eq_integral (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (hS : S.IsSmulInvariant G) (x : K) :
    ‖hR.orthoProjCLM S‖ = ∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ := by
  have _ : MulAction.IsPretransitive G K := hR.isPretransitive
  have hint_indep : ∀ z : K,
      ∫ y, ‖hR.reproducingKernel S (z, y)‖ ∂μ = ∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ := by
    intro z
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x z
    let F : C(K, ℝ) := ⟨fun y ↦ ‖hR.reproducingKernel S (x, y)‖, by fun_prop⟩
    have hpt : (fun y : K ↦ ‖hR.reproducingKernel S (z, y)‖) = fun y : K ↦ F (g⁻¹ • y) :=
      funext fun y ↦ by
        dsimp only [F, ContinuousMap.coe_mk]
        rw [← hg, ← hR.reproducingKernel_smul S hS g⁻¹ (g • x) y, inv_smul_smul]
    rw [hpt]
    exact hR.integral_smul_real g⁻¹ F
  have hle : ‖hR.orthoProjCLM S‖ ≤ ∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _) fun f ↦ ?_
    change ‖(hR.orthoProjCLM S f).val‖ ≤ (∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ) * ‖f‖
    rw [ContinuousMap.norm_le _
      (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg f))]
    intro z
    rw [hR.orthoProjCLM_apply_eq_integral S f z, ← hint_indep z]
    have hdom : Integrable (fun y : K ↦ ‖f‖ * ‖hR.reproducingKernel S (z, y)‖) μ :=
      integrable_continuousMap_measure
        ⟨fun y ↦ ‖f‖ * ‖hR.reproducingKernel S (z, y)‖, by fun_prop⟩
    have hf_int : Integrable (fun y : K ↦ ‖f y * star (hR.reproducingKernel S (z, y))‖) μ :=
      integrable_continuousMap_measure
        ⟨fun y ↦ ‖f y * star (hR.reproducingKernel S (z, y))‖, by fun_prop⟩
    calc ‖∫ y, f y * star (hR.reproducingKernel S (z, y)) ∂μ‖
        ≤ ∫ y, ‖f y * star (hR.reproducingKernel S (z, y))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖f‖ * ‖hR.reproducingKernel S (z, y)‖ ∂μ := integral_mono hf_int hdom fun y ↦ by
          rw [norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y) (norm_nonneg _)
      _ = (∫ y, ‖hR.reproducingKernel S (z, y)‖ ∂μ) * ‖f‖ := by rw [integral_const_mul, mul_comm]
  have hge : ∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ ≤ ‖hR.orthoProjCLM S‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let denom : K → ℝ := fun y ↦ Real.sqrt (‖hR.reproducingKernel S (x, y)‖ ^ 2 + ε ^ 2)
    have hdenom_pos : ∀ y : K, 0 < denom y := fun y ↦ Real.sqrt_pos.2 (by positivity)
    have hdenom_cont : Continuous denom := by fun_prop
    let fε : C(K, ℂ) :=
      ⟨fun y ↦ hR.reproducingKernel S (x, y) / (denom y : ℂ),
        ((hR.reproducingKernel S).continuous.comp (continuous_const.prodMk continuous_id)).div
          (Complex.continuous_ofReal.comp hdenom_cont) fun y ↦
            Complex.ofReal_ne_zero.2 (hdenom_pos y).ne'⟩
    have hfε_norm : ‖fε‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro y
      change ‖hR.reproducingKernel S (x, y) / (denom y : ℂ)‖ ≤ 1
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hdenom_pos y),
        div_le_one (hdenom_pos y)]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    let gε : C(K, ℝ) :=
      ⟨fun y ↦ ‖hR.reproducingKernel S (x, y)‖ ^ 2 / denom y,
        (((continuous_norm.comp ((hR.reproducingKernel S).continuous.comp
          (continuous_const.prodMk continuous_id))).pow 2)).div hdenom_cont
          fun y ↦ (hdenom_pos y).ne'⟩
    have hval : (hR.orthoProjCLM S fε).val x = ((∫ y, gε y ∂μ : ℝ) : ℂ) := by
      rw [hR.orthoProjCLM_apply_eq_integral S fε x]
      have hpt : (fun y : K ↦ fε y * star (hR.reproducingKernel S (x, y))) =
          fun y : K ↦ ((gε y : ℝ) : ℂ) := funext fun y ↦ by
        change (hR.reproducingKernel S (x, y) / (denom y : ℂ)) *
          star (hR.reproducingKernel S (x, y)) = _
        rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.mul_conj]
        change (‖hR.reproducingKernel S (x, y)‖ : ℂ) ^ 2 / (denom y : ℂ) =
          ((‖hR.reproducingKernel S (x, y)‖ ^ 2 / denom y : ℝ) : ℂ)
        push_cast
        rfl
      rw [hpt, integral_complex_ofReal]
    have hgε_int_le : ∫ y, gε y ∂μ ≤ ‖hR.orthoProjCLM S‖ := by
      have hg_nonneg : 0 ≤ ∫ y, gε y ∂μ :=
        integral_nonneg fun y ↦ div_nonneg (sq_nonneg _) (hdenom_pos y).le
      calc ∫ y, gε y ∂μ
          = ‖((∫ y, gε y ∂μ : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg_nonneg]
        _ = ‖(hR.orthoProjCLM S fε).val x‖ := by rw [← hval]
        _ ≤ ‖(hR.orthoProjCLM S fε).val‖ := (hR.orthoProjCLM S fε).val.norm_coe_le_norm x
        _ ≤ ‖hR.orthoProjCLM S‖ * ‖fε‖ := (hR.orthoProjCLM S).le_opNorm fε
        _ ≤ ‖hR.orthoProjCLM S‖ * 1 :=
            mul_le_mul_of_nonneg_left hfε_norm (ContinuousLinearMap.opNorm_nonneg _)
        _ = ‖hR.orthoProjCLM S‖ := mul_one _
    have hpt_bound : ∀ y : K, ‖hR.reproducingKernel S (x, y)‖ ≤ gε y + ε := fun y ↦ by
      set r : ℝ := ‖hR.reproducingKernel S (x, y)‖
      set s : ℝ := denom y
      have hs_pos : 0 < s := hdenom_pos y
      have hr_nonneg : 0 ≤ r := norm_nonneg _
      have hs_le : s ≤ r + ε := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      change r ≤ r ^ 2 / s + ε
      rw [← sub_le_iff_le_add, le_div_iff₀ hs_pos]
      by_cases hre : r ≤ ε
      · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hre) hs_pos.le).trans (sq_nonneg r)
      · push Not at hre
        calc (r - ε) * s ≤ (r - ε) * (r + ε) :=
              mul_le_mul_of_nonneg_left hs_le (sub_nonneg.2 hre.le)
          _ = r ^ 2 - ε ^ 2 := by ring
          _ ≤ r ^ 2 := by nlinarith
    have hint_k : Integrable (fun y : K ↦ ‖hR.reproducingKernel S (x, y)‖) μ :=
      integrable_continuousMap_measure ⟨fun y ↦ ‖hR.reproducingKernel S (x, y)‖, by fun_prop⟩
    calc ∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ
        ≤ ∫ y, (gε y + ε) ∂μ :=
          integral_mono hint_k ((integrable_continuousMap_measure gε).add (integrable_const ε))
            hpt_bound
      _ = (∫ y, gε y ∂μ) + ε := by
          rw [integral_add (integrable_continuousMap_measure gε) (integrable_const ε),
            integral_const]
          simp
      _ ≤ ‖hR.orthoProjCLM S‖ + ε := by gcongr
  exact le_antisymm hle hge

end ReproducingKernel

/-! ### Part 5: Concrete nontrivial Rudin triple witnesses -/

section Witnesses

/-- Every finite discrete group `G` acting on itself by left multiplication with normalized Haar
measure `TauCeti.haarProb G` forms a Rudin triple. -/
theorem of_finite_group (G : Type*) [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] :
    IsRudinTriple (K := G) (G := G) (TauCeti.haarProb G) (TauCeti.haarProb G) where
  isPretransitive := ⟨fun x y ↦ ⟨y * x⁻¹, by simp⟩⟩
  integral_smul g f := integral_mul_left_eq_self f g
  exists_dense_invariant_span := by
    have _ := Fintype.ofFinite G
    refine ⟨{(⊤ : Submodule ℂ C(G, ℂ))}, ?_, ?_⟩
    · rintro S rfl
      have hfd : FiniteDimensional ℂ C(G, ℂ) := by
        let e : C(G, ℂ) ≃ₗ[ℂ] (G → ℂ) :=
          { toFun := fun f ↦ f
            invFun := fun f ↦ ⟨f, continuous_of_discreteTopology⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact e.symm.finiteDimensional
      exact ⟨inferInstance, fun _ _ _ ↦ Submodule.mem_top⟩
    · rw [sSup_singleton]; exact dense_univ

/-- **Compact Lie group witness.** The unit circle `Circle` acting on itself by multiplication with
normalized Haar measure `TauCeti.haarProb Circle` forms a Rudin triple whose invariant span is
generated by the one-dimensional character spaces `span ℂ {z ↦ z ^ n}` (`n : ℤ`). -/
theorem circle :
    IsRudinTriple (K := Circle) (G := Circle)
      (TauCeti.haarProb Circle) (TauCeti.haarProb Circle) where
  isPretransitive := ⟨fun x y ↦ ⟨y * x⁻¹, by simp⟩⟩
  integral_smul g f := integral_mul_left_eq_self f g
  exists_dense_invariant_span := by
    let e : ℤ → C(Circle, ℂ) := fun n ↦
      ⟨fun z ↦ (z : ℂ) ^ n,
        (continuous_subtypeVal).zpow₀ n fun z ↦ Or.inl (Circle.coe_ne_zero z)⟩
    let S : ℤ → Submodule ℂ C(Circle, ℂ) := fun n ↦ Submodule.span ℂ {e n}
    refine ⟨Set.range S, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      refine ⟨FiniteDimensional.span_of_finite ℂ (Set.finite_singleton (e n)), ?_⟩
      intro g f hf
      rw [Submodule.mem_span_singleton] at hf ⊢
      obtain ⟨c, rfl⟩ := hf
      refine ⟨c * (g : ℂ) ^ n, ?_⟩
      ext z
      change (c * (g : ℂ) ^ n) * (z : ℂ) ^ n = c * ((g * z : Circle) : ℂ) ^ n
      rw [Circle.coe_mul, mul_zpow]; ring
    · have hsSup : sSup (Set.range S) = Submodule.span ℂ (Set.range e) := by
        refine le_antisymm (sSup_le ?_) (Submodule.span_le.2 ?_)
        · rintro _ ⟨n, rfl⟩
          exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨n, rfl⟩)
        · rintro _ ⟨n, rfl⟩
          have hle : S n ≤ sSup (Set.range S) := le_sSup ⟨n, rfl⟩
          exact hle (Submodule.subset_span (Set.mem_singleton (e n)))
      rw [hsSup]
      let M : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ (Set.range e)
      have he_mul : ∀ m n : ℤ, e m * e n = e (m + n) := fun m n ↦ by
        ext z; exact (zpow_add₀ (Circle.coe_ne_zero z) m n).symm
      have he_star : ∀ n : ℤ, star (e n) = e (-n) := fun n ↦ by
        ext z
        change star ((z : ℂ) ^ n) = (z : ℂ) ^ (-n)
        rw [star_zpow₀, RCLike.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow',
          zpow_neg]
      have hmul_mem : ∀ f ∈ M, ∀ g ∈ M, f * g ∈ M := fun f hf g hg ↦ by
        refine Submodule.span_induction (p := fun f _ ↦ f * g ∈ M) ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨m, rfl⟩
          refine Submodule.span_induction (p := fun g _ ↦ e m * g ∈ M) ?_ ?_ ?_ ?_ hg
          · rintro _ ⟨n, rfl⟩; rw [he_mul]; exact Submodule.subset_span ⟨m + n, rfl⟩
          · simp
          · intro g₁ g₂ _ _ h₁ h₂; rw [mul_add]; exact M.add_mem h₁ h₂
          · intro c g₁ _ h₁; rw [mul_smul_comm]; exact M.smul_mem c h₁
        · simp
        · intro f₁ f₂ _ _ h₁ h₂; rw [add_mul]; exact M.add_mem h₁ h₂
        · intro c f₁ _ h₁; rw [smul_mul_assoc]; exact M.smul_mem c h₁
      have hstar_mem : ∀ f ∈ M, star f ∈ M := fun f hf ↦ by
        refine Submodule.span_induction (p := fun f _ ↦ star f ∈ M) ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨n, rfl⟩; rw [he_star]; exact Submodule.subset_span ⟨-n, rfl⟩
        · simp
        · intro f₁ f₂ _ _ h₁ h₂; rw [star_add]; exact M.add_mem h₁ h₂
        · intro c f₁ _ h₁; rw [star_smul]; exact M.smul_mem (star c) h₁
      have hone_mem : (1 : C(Circle, ℂ)) ∈ M := by
        have h0 : e 0 = 1 := by ext z; simp [e]
        rw [← h0]; exact Submodule.subset_span ⟨0, rfl⟩
      let A : StarSubalgebra ℂ C(Circle, ℂ) :=
        { carrier := M
          mul_mem' := fun {f g} hf hg ↦ hmul_mem f hf g hg
          add_mem' := fun {f g} hf hg ↦ M.add_mem hf hg
          algebraMap_mem' := fun c ↦ by
            have hc : algebraMap ℂ C(Circle, ℂ) c = c • (1 : C(Circle, ℂ)) := by ext z; simp
            rw [hc]; exact M.smul_mem c hone_mem
          star_mem' := fun {f} hf ↦ hstar_mem f hf }
      have hsep : A.SeparatesPoints := fun z₁ z₂ hne ↦ by
        refine ⟨e 1, ⟨e 1, Submodule.subset_span (Set.mem_range_self 1), rfl⟩, fun h ↦ hne ?_⟩
        exact Subtype.ext (by simpa [e] using h)
      have htop : A.topologicalClosure = ⊤ :=
        ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
      intro f
      have hf : f ∈ (A.topologicalClosure : Set C(Circle, ℂ)) := by rw [htop]; trivial
      exact hf

/-- **Nontrivial active witness on `Circle`.** The two-dimensional trigonometric subspace
`S = span ℂ {1, z} ⊆ C(Circle, ℂ)` is `Circle`-invariant, has dimension `2`, satisfies
`k_S (x, x) = 2` and `NormedSpace.projectionConstant ℂ S = S.relativeProjectionConstant`. -/
theorem circle_twoDim_witness :
    ∃ (S : Submodule ℂ C(Circle, ℂ)) (_ : FiniteDimensional ℂ S),
      S.IsSmulInvariant Circle ∧ Module.finrank ℂ S = 2 ∧
        (∀ x : Circle, IsRudinTriple.circle.reproducingKernel S (x, x) = 2) ∧
        NormedSpace.projectionConstant ℂ S = S.relativeProjectionConstant := by
  let e₀ : C(Circle, ℂ) := 1
  let e₁ : C(Circle, ℂ) := ⟨fun z ↦ (z : ℂ), continuous_subtypeVal⟩
  let S : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ ({e₀, e₁} : Set C(Circle, ℂ))
  have _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  have hS_inv : S.IsSmulInvariant Circle := by
    intro g f hf
    refine Submodule.span_induction (p := fun f _ ↦ ContinuousMap.compSmulCLM g f ∈ S)
      ?_ ?_ ?_ ?_ hf
    · rintro h (rfl | rfl)
      · have h0 : ContinuousMap.compSmulCLM g e₀ = e₀ := by ext z; rfl
        rw [h0]; exact Submodule.subset_span (Or.inl rfl)
      · have h1 : ContinuousMap.compSmulCLM g e₁ = (g : ℂ) • e₁ := by
          ext z
          change ((g * z : Circle) : ℂ) = (g : ℂ) * (z : ℂ)
          exact Circle.coe_mul g z
        rw [h1]; exact S.smul_mem (g : ℂ) (Submodule.subset_span (Or.inr rfl))
    · simp
    · intro f₁ f₂ _ _ h₁ h₂; rw [map_add]; exact S.add_mem h₁ h₂
    · intro c f₁ _ h₁; rw [map_smul]; exact S.smul_mem c h₁
  have hli : LinearIndependent ℂ ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : c 0 + c 1 = 0 := by
      have h := congrArg (fun f : C(Circle, ℂ) ↦ f 1) hc
      simp only [Fin.sum_univ_two, FunLike.coe_add, FunLike.coe_smul,
        FunLike.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      change c 0 * 1 + c 1 * ((1 : Circle) : ℂ) = 0 at h
      simpa using h
    have hm1 : c 0 - c 1 = 0 := by
      have h := congrArg (fun f : C(Circle, ℂ) ↦ f (-1)) hc
      simp only [Fin.sum_univ_two, FunLike.coe_add, FunLike.coe_smul,
        FunLike.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      change c 0 * 1 + c 1 * ((-1 : Circle) : ℂ) = 0 at h
      simpa [Circle.coe_neg, sub_eq_add_neg] using h
    intro i
    fin_cases i
    · have h2 : (2 : ℂ) * c 0 = 0 := by linear_combination h1 + hm1
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    · have h2 : (2 : ℂ) * c 1 = 0 := by linear_combination h1 - hm1
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hset : ({e₀, e₁} : Set C(Circle, ℂ)) = Set.range ![e₀, e₁] := by
    ext f
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  have hdim : Module.finrank ℂ S = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ ({e₀, e₁} : Set C(Circle, ℂ))) = 2
    rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨S, inferInstance, hS_inv, hdim, fun x ↦ ?_,
    Submodule.projectionConstant_eq_relativeProjectionConstant_continuousMap S⟩
  rw [IsRudinTriple.circle.reproducingKernel_diag S hS_inv x, hdim]
  norm_num

end Witnesses

end IsRudinTriple

end MeasureTheory
