module

public import PaperLib.Analysis.BanachLocalTheory.AsymptoticConvexity
public import PaperLib.Analysis.BanachLocalTheory.SzlenkIndex

import PaperLib.Analysis.Normed.SzlenkSubmultiplicativity
import PaperLib.Analysis.Normed.WeakStarRenorming
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weak$^*$ Kadec--Klee Duality and $\mathrm{AUC}^*$ Renorming for $\mathrm{Sz}(X) \le \omega$

This module establishes the duality between weak$^*$ asymptotic uniform convexity
(`AsymptoticConvexity.IsWeakStarAUC`) and the weak$^*$ uniform Kadec--Klee property
(`AsymptoticConvexity.IsUKKStar`), proves the countable Szlenk index bound `Sz(X) ≤ ω` from
`UKK^*` and `AUC^*` together with infinite-dimensional base-case and sharpness witnesses on
`ℓ₂(ℕ, ℝ)` and `ℓ₁(ℕ, ℝ)`, proves the Knaust--Odell--Schlumprecht / Godefroy--Kalton--Lancien /
Raja / Lancien--Procházka--Raja power-type `p`-`AUC^*` renorming theorem for real Banach spaces
with `Sz(X) ≤ ω`, and derives the full renorming equivalences, all under standard Lean axioms.

## Main declarations

- `NormedSpace.isWeakStarAUC_iff_isUKKStar`: equivalence of `AUC^*` and `UKK^*` over `[RCLike 𝕜]`.
- `NormedSpace.szlenkIndex_le_omega_of_isUKKStar`,
  `NormedSpace.szlenkIndex_le_omega_of_isWeakStarAUC`: countable Szlenk bound `Sz(X) ≤ ω` from
  `UKK^*` and `AUC^*`.
- `NormedSpace.szlenkIndex_lp_two_le_omega`, `NormedSpace.exists_pWeakStarAUC_equiv_lp_two`,
  `NormedSpace.omega_lt_szlenkIndex_lp_one`, `NormedSpace.not_szlenkIndex_lp_one_le_omega`,
  `NormedSpace.not_exists_weakStarAUC_equiv_lp_one`: base-case and sharpness witnesses on
  `ℓ₂(ℕ, ℝ)` and `ℓ₁(ℕ, ℝ)`.
- `NormedSpace.exists_pWeakStarAUC_equiv_of_szlenkIndex_le_omega`: power-type `p`-`AUC^*`
  renorming theorem for real Banach spaces with `Sz(X) ≤ ω`.
- `NormedSpace.szlenkIndex_le_omega_iff_exists_weakStarAUC_equiv`,
  `NormedSpace.szlenkIndex_le_omega_iff_exists_pWeakStarAUC_equiv`: isomorphic characterizations
  of `Sz(X) ≤ ω` via `AUC^*` and `p`-`AUC^*` renormings.

## References

* H. Knaust, E. Odell, and Th. Schlumprecht, *On asymptotic structure, the Szlenk index and UKK
  properties in Banach spaces*, Positivity 3 (1999), no. 2, 173–199.
* G. Godefroy, N. J. Kalton, and G. Lancien, *Szlenk indices and uniform homeomorphisms*,
  Trans. Amer. Math. Soc. 353 (2001), no. 10, 3895–3918.
* M. Raja, *On weak$^*$ uniformly Kadec--Klee renormings*, Bull. London Math. Soc. 42 (2010),
  221–228.
* G. Lancien, A. Procházka, and M. Raja, *Szlenk indices of convex hulls*, J. Funct. Anal. 272
  (2017), no. 2, 498–521.
* Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces*,
  arXiv:2104.10494 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace NormedSpace

universe u

section PrivateHelpers

private lemma norm_add_ge_of_sphere_bound {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {y : E} (hy : ‖y‖ = 1)
    {Z : Submodule 𝕜 E} {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hZ : ∀ z₀ : Z, ‖(z₀ : E)‖ = 1 → 1 + δ ≤ ‖y + (t : 𝕜) • (z₀ : E)‖)
    {z : E} (hz : z ∈ Z) (htz : t ≤ ‖z‖) :
    1 + δ ≤ ‖y + z‖ := by
  have hz_pos : 0 < ‖z‖ := ht.trans_le htz
  let z₀ : Z := ⟨(‖z‖⁻¹ : 𝕜) • z, Z.smul_mem _ hz⟩
  have hz₀_norm : ‖(z₀ : E)‖ = 1 := by
    change ‖(‖z‖⁻¹ : 𝕜) • z‖ = 1
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos, inv_mul_cancel₀ hz_pos.ne']
  set r : ℝ := ‖z‖ / t
  have hr_ge : 1 ≤ r := (one_le_div ht).mpr htz
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
  have hrinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_ge
  have hconv : y + (t : 𝕜) • (z₀ : E) =
      ((r⁻¹ : ℝ) : 𝕜) • (y + z) + ((1 - r⁻¹ : ℝ) : 𝕜) • y := by
    change y + (t : 𝕜) • ((‖z‖⁻¹ : 𝕜) • z) =
      ((r⁻¹ : ℝ) : 𝕜) • (y + z) + ((1 - r⁻¹ : ℝ) : 𝕜) • y
    rw [smul_add, add_right_comm, ← add_smul, ← RCLike.ofReal_add, add_sub_cancel,
      RCLike.ofReal_one, one_smul, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
    congr 2
    dsimp [r]
    field_simp [ht.ne', hz_pos.ne']
  have hbound := hZ z₀ hz₀_norm
  rw [hconv] at hbound
  have htri : ‖((r⁻¹ : ℝ) : 𝕜) • (y + z) + ((1 - r⁻¹ : ℝ) : 𝕜) • y‖ ≤
      r⁻¹ * ‖y + z‖ + (1 - r⁻¹) := by
    calc ‖((r⁻¹ : ℝ) : 𝕜) • (y + z) + ((1 - r⁻¹ : ℝ) : 𝕜) • y‖
        ≤ ‖((r⁻¹ : ℝ) : 𝕜) • (y + z)‖ + ‖((1 - r⁻¹ : ℝ) : 𝕜) • y‖ := norm_add_le _ _
      _ = r⁻¹ * ‖y + z‖ + (1 - r⁻¹) := by
          rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_pos hrinv_pos, abs_of_nonneg (sub_nonneg.mpr hrinv_le), hy, mul_one]
  have hmul : r * (1 + δ) ≤ r * (r⁻¹ * ‖y + z‖ + (1 - r⁻¹)) :=
    mul_le_mul_of_nonneg_left (hbound.trans htri) hr_pos.le
  have hsimp : r * (r⁻¹ * ‖y + z‖ + (1 - r⁻¹)) = ‖y + z‖ + r - 1 := by
    field_simp [hr_pos.ne']; ring
  rw [hsimp] at hmul
  nlinarith

private lemma exists_nhds_zero_approx_of_mem_weakStarCofSubspaces
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Z : Submodule 𝕜 (StrongDual 𝕜 X)} (hZ : Z ∈ AsymptoticConvexity.weakStarCofSubspaces 𝕜 X)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ U ∈ 𝓝 (0 : WeakDual 𝕜 X), ∀ wStar : StrongDual 𝕜 X,
      StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) wStar ∈ U →
        ∃ z ∈ Z, ‖wStar - z‖ < μ := by
  rw [AsymptoticConvexity.mem_weakStarCofSubspaces_iff] at hZ
  let e : StrongDual 𝕜 X ≃ₗ[𝕜] WeakDual 𝕜 X := StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)
  let W : Submodule 𝕜 (WeakDual 𝕜 X) := Z.map e.toLinearMap
  have hW_eq : (W : Set (WeakDual 𝕜 X)) = e '' (Z : Set (StrongDual 𝕜 X)) := by ext w; simp [W]
  have hW_closed : IsClosed (W : Set (WeakDual 𝕜 X)) := hW_eq ▸ hZ.1
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 X ⧸ Z) := hZ.2
  let qLift : (StrongDual 𝕜 X ⧸ Z) →ₗ[𝕜] (WeakDual 𝕜 X ⧸ W) :=
    Z.liftQ (W.mkQ.comp e.toLinearMap) fun z hz ↦
      LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero W).mpr (Submodule.mem_map_of_mem hz))
  have hq_surj : Function.Surjective qLift := fun q ↦ by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective W q
    exact ⟨Submodule.Quotient.mk (e.symm w), by simp [qLift]⟩
  have : FiniteDimensional 𝕜 (WeakDual 𝕜 X ⧸ W) := Module.Finite.of_surjective qLift hq_surj
  let d : ℕ := Module.finrank 𝕜 (WeakDual 𝕜 X ⧸ W)
  let b : Module.Basis (Fin d) 𝕜 (WeakDual 𝕜 X ⧸ W) := Module.finBasis 𝕜 (WeakDual 𝕜 X ⧸ W)
  let φ : Fin d → (WeakDual 𝕜 X →ₗ[𝕜] 𝕜) := fun i ↦ (b.coord i).comp W.mkQ
  have hφ_cont (i : Fin d) : Continuous (φ i) := by
    refine (φ i).continuous_of_isClosed_ker ?_
    refine Submodule.isClosed_mono_of_finiteDimensional_quotient hW_closed fun w hw ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]
  let φCLM : Fin d → StrongDual 𝕜 (WeakDual 𝕜 X) := fun i ↦ ⟨φ i, hφ_cont i⟩
  have hx_ex (i : Fin d) :
      ∃ x : X, LinearMap.IsWeak.eval (WeakBilin.pairing (topDualPairing 𝕜 X)) x = φCLM i :=
    LinearMap.IsCompatibleDual.toStrongDual_surjective
      (hB := LinearMap.IsWeak.isCompatibleDual (E := WeakBilin (topDualPairing 𝕜 X))
        (WeakBilin.pairing (topDualPairing 𝕜 X)))
      (WeakBilin.pairing (topDualPairing 𝕜 X)) (φCLM i)
  let x : Fin d → X := fun i ↦ (hx_ex i).choose
  have hx_eval (i : Fin d) (w : WeakDual 𝕜 X) : w (x i) = b.coord i (W.mkQ w) :=
    congrArg (fun f : StrongDual 𝕜 (WeakDual 𝕜 X) ↦ f w) (hx_ex i).choose_spec
  have hv_ex (i : Fin d) : ∃ v : StrongDual 𝕜 X, W.mkQ (e v) = b i := by
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective W (b i)
    exact ⟨e.symm w, by simpa using hw⟩
  let v : Fin d → StrongDual 𝕜 X := fun i ↦ (hv_ex i).choose
  have hv_spec (i : Fin d) : W.mkQ (e (v i)) = b i := (hv_ex i).choose_spec
  let S : ℝ := ∑ i : Fin d, ‖v i‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let M : ℝ := 1 + S
  have hM_pos : 0 < M := by linarith
  let η : ℝ := μ / M
  have hη_pos : 0 < η := div_pos hμ hM_pos
  let U : Set (WeakDual 𝕜 X) := ⋂ i : Fin d, {w : WeakDual 𝕜 X | ‖w (x i)‖ < η}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt (WeakDual.continuous_eval continuous_id (x i)).norm continuous_const
  have hU_zero : (0 : WeakDual 𝕜 X) ∈ U := mem_iInter.mpr fun i ↦ by
    change ‖(0 : WeakDual 𝕜 X) (x i)‖ < η
    have hz0 : (0 : WeakDual 𝕜 X) (x i) = 0 := by
      rw [← map_zero StrongDual.toWeakDual, StrongDual.toWeakDual_apply, zero_apply]
    rw [hz0, norm_zero]
    exact hη_pos
  refine ⟨U, hU_open.mem_nhds hU_zero, fun wStar hwU ↦ ?_⟩
  let p : StrongDual 𝕜 X := ∑ i : Fin d, wStar (x i) • v i
  refine ⟨wStar - p, ?_, ?_⟩
  · have he_mem : e (wStar - p) ∈ W := by
      rw [← Submodule.ker_mkQ W, LinearMap.mem_ker, map_sub, map_sub]
      dsimp only [p]
      rw [map_sum, map_sum]
      have hsum : ∑ i : Fin d, W.mkQ (e (wStar (x i) • v i)) = W.mkQ (e wStar) := by
        calc ∑ i : Fin d, W.mkQ (e (wStar (x i) • v i))
            = ∑ i : Fin d, b.repr (W.mkQ (e wStar)) i • b i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, map_smul, hv_spec i, ← b.coord_apply]
              have hwx : wStar (x i) = (e wStar) (x i) := rfl
              rw [hwx, hx_eval i (e wStar)]
          _ = W.mkQ (e wStar) := b.sum_repr _
      rw [hsum, sub_self]
    obtain ⟨z, hz, hez⟩ := Submodule.mem_map.mp he_mem
    exact e.injective hez ▸ hz
  · rw [sub_sub_cancel]
    have hcoord (i : Fin d) : ‖wStar (x i)‖ ≤ η := le_of_lt (mem_iInter.mp hwU i)
    calc ‖p‖ = ‖∑ i : Fin d, wStar (x i) • v i‖ := rfl
      _ ≤ ∑ i : Fin d, ‖wStar (x i) • v i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖wStar (x i)‖ * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
      _ ≤ ∑ i : Fin d, η * ‖v i‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)
      _ = η * S := (Finset.mul_sum _ _ _).symm
      _ < η * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) hη_pos
      _ = μ := div_mul_cancel₀ μ hM_pos.ne'

private lemma exists_weakStarKerInterSubspace_subset_of_mem_nhds_zero
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {U : Set (WeakDual 𝕜 X)} (hU : U ∈ 𝓝 (0 : WeakDual 𝕜 X)) :
    ∃ (m : ℕ) (x : Fin m → X),
      ∀ z ∈ AsymptoticConvexity.weakStarKerInterSubspace 𝕜 X x,
        StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) z ∈ U := by
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_induced (fun (w : WeakDual 𝕜 X) (y : X) ↦ w y) 0 U).mp hU
  have hzero_fn : (fun y : X ↦ (0 : WeakDual 𝕜 X) y) = (0 : X → 𝕜) := by
    ext y
    rw [← map_zero StrongDual.toWeakDual, StrongDual.toWeakDual_apply, zero_apply]
    rfl
  have hW0 : W ∈ 𝓝 (0 : X → 𝕜) := hzero_fn ▸ hW
  obtain ⟨s, t, ht, hst⟩ := Filter.mem_pi'.mp (by rwa [nhds_pi] at hW0)
  let eFin : Fin s.card ≃ s := s.equivFin.symm
  let x : Fin s.card → X := fun i ↦ (eFin i).val
  refine ⟨s.card, x, fun z hz ↦ hWU (hst fun y hy ↦ ?_)⟩
  rw [AsymptoticConvexity.mem_weakStarKerInterSubspace_iff] at hz
  let i : Fin s.card := eFin.symm ⟨y, hy⟩
  have hxy : x i = y := congrArg Subtype.val (eFin.apply_symm_apply ⟨y, hy⟩)
  change z y ∈ t y
  have hzy : z y = 0 := hxy ▸ hz i
  rw [hzy]
  exact mem_of_mem_nhds (ht y)

end PrivateHelpers

/-- Equivalence of weak$^*$ asymptotic uniform convexity (`AUC^*`) and the weak$^*$ uniform
Kadec--Klee property (`UKK^*`) on the continuous dual of any normed space over `[RCLike 𝕜]`. -/
theorem isWeakStarAUC_iff_isUKKStar {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    AsymptoticConvexity.IsWeakStarAUC 𝕜 X ↔ AsymptoticConvexity.IsUKKStar 𝕜 X := by
  rw [AsymptoticConvexity.isWeakStarAUC_iff, AsymptoticConvexity.isUKKStar_iff]
  constructor
  · intro hAUC ε hε
    let t : ℝ := ε / 4
    have ht : 0 < t := by positivity
    obtain ⟨δ₀, hδ₀, hZ_ex⟩ := hAUC t ht
    let δ : ℝ := min δ₀ 1
    have hδ_pos : 0 < δ := lt_min hδ₀ zero_lt_one
    have hδ_le_one : δ ≤ 1 := min_le_right _ _
    have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
    let Δ : ℝ := δ / 4
    have hΔ_pos : 0 < Δ := by positivity
    let μ : ℝ := min (ε / 4) (δ / 4)
    have hμ_pos : 0 < μ := lt_min (by positivity) (by positivity)
    refine ⟨Δ, hΔ_pos, fun xStar hxBall hxNorm ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hxBall
    have hx_gt : 3 / 4 < ‖xStar‖ := by dsimp [Δ] at hxNorm; linarith
    have hx_pos : 0 < ‖xStar‖ := by linarith
    let yStar : StrongDual 𝕜 X := (‖xStar‖⁻¹ : 𝕜) • xStar
    have hy_norm : ‖yStar‖ = 1 := by
      dsimp [yStar]
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
    obtain ⟨Z, hZ, hz_sph⟩ := hZ_ex yStar hy_norm
    have hz_sph' : ∀ z₀ : Z, ‖(z₀ : StrongDual 𝕜 X)‖ = 1 →
        1 + δ ≤ ‖yStar + (t : 𝕜) • (z₀ : StrongDual 𝕜 X)‖ :=
      fun z₀ hz₀ ↦ (by linarith : 1 + δ ≤ 1 + δ₀).trans (hz_sph z₀ hz₀)
    obtain ⟨U, hU, hU_approx⟩ := exists_nhds_zero_approx_of_mem_weakStarCofSubspaces hZ hμ_pos
    let xW : WeakDual 𝕜 X := StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) xStar
    let V : Set (WeakDual 𝕜 X) := (fun w : WeakDual 𝕜 X ↦ w - xW) ⁻¹' U
    have hV_nhds : V ∈ 𝓝 xW := by
      have hcont : Continuous (fun w : WeakDual 𝕜 X ↦ w - xW) :=
        continuous_id.sub continuous_const
      exact hcont.continuousAt (by simpa [sub_self] using hU)
    have hclose : ∀ uStar ∈ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1,
        ‖uStar - xStar‖ ≤ ε / 2 := by
      intro uStar ⟨huV, huBall⟩
      rw [mem_closedBall_zero_iff] at huBall
      by_contra! hgt
      have hdiff_U : StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) (uStar - xStar) ∈ U := by
        simpa [V, xW, map_sub] using huV
      obtain ⟨z, hzZ, hdist⟩ := hU_approx (uStar - xStar) hdiff_U
      have hz_norm : t ≤ ‖z‖ := by
        have htri : ‖uStar - xStar‖ ≤ ‖(uStar - xStar) - z‖ + ‖z‖ := by
          simpa using norm_add_le ((uStar - xStar) - z) z
        have hμ1 : μ ≤ ε / 4 := min_le_left _ _
        dsimp [t]; linarith
      let z' : StrongDual 𝕜 X := (‖xStar‖⁻¹ : 𝕜) • z
      have hz'_mem : z' ∈ Z := Z.smul_mem _ hzZ
      have hxinv_ge : 1 ≤ ‖xStar‖⁻¹ := one_le_inv₀ hx_pos |>.mpr hxBall
      have hz'_norm : t ≤ ‖z'‖ := by
        dsimp [z']
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos]
        nlinarith
      have hyz' : 1 + δ ≤ ‖yStar + z'‖ :=
        norm_add_ge_of_sphere_bound hy_norm ht hδ_pos hz_sph' hz'_mem hz'_norm
      have hxz_eq : xStar + z = (‖xStar‖ : 𝕜) • (yStar + z') := by
        dsimp [yStar, z']
        rw [smul_add, smul_smul, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ hx_pos.ne', RCLike.ofReal_one, one_smul, one_smul]
      have hxz_ge : 1 + δ / 2 ≤ ‖xStar + z‖ := by
        rw [hxz_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hx_pos]
        have h1 : (1 - δ / 4) * (1 + δ) ≤ ‖xStar‖ * ‖yStar + z'‖ :=
          mul_le_mul hxNorm.le hyz' (by linarith) (by linarith)
        nlinarith [hδ_le_one, hδ_pos]
      have hu_decomp : xStar + z = uStar - ((uStar - xStar) - z) := by abel
      have hxz_lt : ‖xStar + z‖ < 1 + δ / 4 := by
        rw [hu_decomp]
        have hμ2 : μ ≤ δ / 4 := min_le_right _ _
        calc ‖uStar - ((uStar - xStar) - z)‖
            ≤ ‖uStar‖ + ‖(uStar - xStar) - z‖ := norm_sub_le _ _
          _ < 1 + δ / 4 := by linarith
      linarith
    refine ⟨V, hV_nhds, fun uStar hu vStar hv ↦ ?_⟩
    calc ‖uStar - vStar‖ = ‖(uStar - xStar) - (vStar - xStar)‖ := by congr 1; abel
      _ ≤ ‖uStar - xStar‖ + ‖vStar - xStar‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hclose uStar hu) (hclose vStar hv)
      _ = ε := add_halves ε
  · intro hUKK t ht
    obtain ⟨Δ₀, hΔ₀, hV_ex⟩ := hUKK (t / 2) (half_pos ht)
    let Δ : ℝ := min Δ₀ (1 / 2)
    have hΔ_pos : 0 < Δ := lt_min hΔ₀ (by norm_num)
    have hΔ_le_half : Δ ≤ 1 / 2 := min_le_right _ _
    have hΔ_le_Δ₀ : Δ ≤ Δ₀ := min_le_left _ _
    let δ : ℝ := Δ / 2
    let r : ℝ := 1 - Δ / 2
    have hr_ge : 3 / 4 ≤ r := by dsimp [r]; linarith
    have hr_pos : 0 < r := by linarith
    have hr_lt_one : r < 1 := by dsimp [r]; linarith
    refine ⟨δ, half_pos hΔ_pos, fun xStar hxStar ↦ ?_⟩
    let wStar : StrongDual 𝕜 X := (r : 𝕜) • xStar
    have hw_norm : ‖wStar‖ = r := by
      dsimp [wStar]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos, hxStar, mul_one]
    have hw_ball : wStar ∈ closedBall (0 : StrongDual 𝕜 X) 1 := by
      rw [mem_closedBall_zero_iff, hw_norm]; exact hr_lt_one.le
    have hw_gt : 1 - Δ₀ < ‖wStar‖ := by rw [hw_norm]; dsimp [r]; linarith
    obtain ⟨V, hV, hV_diam⟩ := hV_ex wStar hw_ball hw_gt
    let wW : WeakDual 𝕜 X := StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) wStar
    let U : Set (WeakDual 𝕜 X) := (fun u : WeakDual 𝕜 X ↦ wW + u) ⁻¹' V
    have hU : U ∈ 𝓝 (0 : WeakDual 𝕜 X) := by
      have hcont : Continuous (fun u : WeakDual 𝕜 X ↦ wW + u) :=
        continuous_const.add continuous_id
      exact hcont.continuousAt (by simpa using hV)
    obtain ⟨m, x, hxU⟩ := exists_weakStarKerInterSubspace_subset_of_mem_nhds_zero hU
    let Z := AsymptoticConvexity.weakStarKerInterSubspace 𝕜 X x
    refine ⟨Z, AsymptoticConvexity.weakStarKerInterSubspace_mem_weakStarCofSubspaces 𝕜 X x,
      fun zStar hzStar ↦ ?_⟩
    let z₁ : StrongDual 𝕜 X := ((r * t : ℝ) : 𝕜) • (zStar : StrongDual 𝕜 X)
    have hz₁_mem : z₁ ∈ Z := Z.smul_mem _ zStar.property
    have hw_in_V : StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) wStar ∈ V := mem_of_mem_nhds hV
    have hwz₁_in_V : StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) (wStar + z₁) ∈ V := by
      have h := hxU z₁ hz₁_mem
      simpa [U, wW, map_add] using h
    have hz₁_norm : ‖z₁‖ = r * t := by
      dsimp [z₁]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (mul_pos hr_pos ht), hzStar, mul_one]
    have hwz₁_not_ball : wStar + z₁ ∉ closedBall (0 : StrongDual 𝕜 X) 1 := by
      intro hmem
      have hle := hV_diam (wStar + z₁) ⟨hwz₁_in_V, hmem⟩ wStar ⟨hw_in_V, hw_ball⟩
      rw [add_sub_cancel_left, hz₁_norm] at hle
      nlinarith
    rw [mem_closedBall_zero_iff, not_le] at hwz₁_not_ball
    have hwz₁_eq : wStar + z₁ = (r : 𝕜) • (xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)) := by
      dsimp [wStar, z₁]
      rw [smul_add, smul_smul, ← RCLike.ofReal_mul]
    rw [hwz₁_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos] at hwz₁_not_ball
    have hprod : r * (1 + δ) < 1 := by
      have hsq : 0 < Δ ^ 2 := sq_pos_of_pos hΔ_pos
      dsimp [r, δ]; nlinarith
    have hlt_mul : r * (1 + δ) < r * ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ :=
      hprod.trans hwz₁_not_ball
    nlinarith

/-- If the continuous dual of a normed space `X` over `[RCLike 𝕜]` satisfies `UKK^*`, then its
Szlenk index satisfies `Sz(X) ≤ ω`. -/
theorem szlenkIndex_le_omega_of_isUKKStar {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (h : AsymptoticConvexity.IsUKKStar 𝕜 X) :
    szlenkIndex 𝕜 X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}) := by
  by_contra! hlt
  obtain ⟨ε, hε, hne⟩ := lt_szlenkIndex_iff.mp hlt
  rw [AsymptoticConvexity.isUKKStar_iff] at h
  obtain ⟨Δ₀, hΔ₀, hV_ex⟩ := h ε hε
  let Δ : ℝ := min Δ₀ (1 / 2)
  have hΔ_pos : 0 < Δ := lt_min hΔ₀ (by norm_num)
  have hΔ_le_half : Δ ≤ 1 / 2 := min_le_right _ _
  have hΔ_le_Δ₀ : Δ ≤ Δ₀ := min_le_left _ _
  let q : ℝ := 1 - Δ
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt_one : q < 1 := by dsimp [q]; linarith
  let B : Set (WeakDual 𝕜 X) := weakStarClosedUnitBall 𝕜 X
  have hiter_bound : ∀ k : ℕ, ∀ w ∈ szlenkIter 𝕜 ε B (k : Ordinal.{u}),
      ‖WeakDual.toStrongDual w‖ ≤ q ^ k := by
    intro k
    induction k with
    | zero =>
      intro w hw
      rw [Nat.cast_zero, szlenkIter_zero, mem_weakStarClosedUnitBall_iff] at hw
      simpa using hw
    | succ k ih =>
      intro w hw
      rw [Nat.cast_add, Nat.cast_one, szlenkIter_add_one, mem_szlenkDeriv_iff] at hw
      obtain ⟨hw_k, hw_deriv⟩ := hw
      by_contra! hgt
      let R : ℝ := q ^ k
      have hR_pos : 0 < R := pow_pos hq_pos k
      have hR_le_one : R ≤ 1 := pow_le_one₀ hq_pos.le hq_lt_one.le
      let xStar : StrongDual 𝕜 X := ((R⁻¹ : ℝ) : 𝕜) • WeakDual.toStrongDual w
      have hx_norm : ‖xStar‖ = R⁻¹ * ‖WeakDual.toStrongDual w‖ := by
        dsimp [xStar]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hR_pos)]
      have hx_ball : xStar ∈ closedBall (0 : StrongDual 𝕜 X) 1 := by
        rw [mem_closedBall_zero_iff, hx_norm]
        exact (mul_le_mul_of_nonneg_left (ih w hw_k) (inv_nonneg.mpr hR_pos.le)).trans_eq
          (inv_mul_cancel₀ hR_pos.ne')
      have hx_gt : 1 - Δ₀ < ‖xStar‖ := by
        rw [hx_norm]
        have hqR : q * R < ‖WeakDual.toStrongDual w‖ := by
          simpa [R, pow_succ, mul_comm] using hgt
        have hmul := mul_lt_mul_of_pos_left hqR (inv_pos.mpr hR_pos)
        rw [← mul_assoc, mul_comm R⁻¹ q, mul_assoc, inv_mul_cancel₀ hR_pos.ne', mul_one] at hmul
        dsimp [q] at hmul; linarith
      obtain ⟨V₀, hV₀, hV₀_diam⟩ := hV_ex xStar hx_ball hx_gt
      let φ : WeakDual 𝕜 X → WeakDual 𝕜 X := fun z ↦ ((R⁻¹ : ℝ) : 𝕜) • z
      have hφ_cont : Continuous φ :=
        (continuous_const : Continuous fun _ : WeakDual 𝕜 X ↦ ((R⁻¹ : ℝ) : 𝕜)).smul continuous_id
      have hφ_eq (z : WeakDual 𝕜 X) :
          StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)
            (((R⁻¹ : ℝ) : 𝕜) • WeakDual.toStrongDual z) = φ z := by
        dsimp [φ]; rw [map_smul, WeakDual.toWeakDual_toStrongDual]
      have hφw : φ w = StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) xStar := (hφ_eq w).symm
      have hV_nhds : φ ⁻¹' V₀ ∈ 𝓝 w := hφ_cont.continuousAt (hφw ▸ hV₀)
      obtain ⟨u, ⟨huV, huk⟩, v, ⟨hvV, hvk⟩, huv⟩ := hw_deriv (φ ⁻¹' V₀) hV_nhds
      let uStar : StrongDual 𝕜 X := ((R⁻¹ : ℝ) : 𝕜) • WeakDual.toStrongDual u
      let vStar : StrongDual 𝕜 X := ((R⁻¹ : ℝ) : 𝕜) • WeakDual.toStrongDual v
      have hu_mem :
          uStar ∈ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V₀) ∩ closedBall 0 1 := by
        refine ⟨?_, ?_⟩
        · change StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) uStar ∈ V₀
          dsimp [uStar]; rw [hφ_eq u]; exact huV
        · rw [mem_closedBall_zero_iff]
          dsimp [uStar]
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hR_pos)]
          exact (mul_le_mul_of_nonneg_left (ih u huk) (inv_nonneg.mpr hR_pos.le)).trans_eq
            (inv_mul_cancel₀ hR_pos.ne')
      have hv_mem :
          vStar ∈ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V₀) ∩ closedBall 0 1 := by
        refine ⟨?_, ?_⟩
        · change StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) vStar ∈ V₀
          dsimp [vStar]; rw [hφ_eq v]; exact hvV
        · rw [mem_closedBall_zero_iff]
          dsimp [vStar]
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hR_pos)]
          exact (mul_le_mul_of_nonneg_left (ih v hvk) (inv_nonneg.mpr hR_pos.le)).trans_eq
            (inv_mul_cancel₀ hR_pos.ne')
      have hle := hV₀_diam uStar hu_mem vStar hv_mem
      have hdiff : uStar - vStar =
          ((R⁻¹ : ℝ) : 𝕜) • (WeakDual.toStrongDual u - WeakDual.toStrongDual v) := by
        dsimp [uStar, vStar]; rw [smul_sub]
      rw [hdiff, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hR_pos)] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hR_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at hmul
      nlinarith [hR_le_one, hε]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) hq_lt_one
  obtain ⟨w₀, hw₀⟩ := hne
  have hw_succ : w₀ ∈ szlenkIter 𝕜 ε B (((k + 1 : ℕ) : Ordinal.{u})) :=
    szlenkIter_antitone_ord (Ordinal.natCast_lt_omega0 (k + 1)).le hw₀
  rw [Nat.cast_add, Nat.cast_one, szlenkIter_add_one, mem_szlenkDeriv_iff] at hw_succ
  obtain ⟨u, ⟨-, huk⟩, v, ⟨-, hvk⟩, huv⟩ := hw_succ.2 univ univ_mem
  have htri : ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖ ≤ 2 * q ^ k := by
    calc ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖
        ≤ ‖WeakDual.toStrongDual u‖ + ‖WeakDual.toStrongDual v‖ := norm_sub_le _ _
      _ ≤ q ^ k + q ^ k := add_le_add (hiter_bound k u huk) (hiter_bound k v hvk)
      _ = 2 * q ^ k := (two_mul _).symm
  linarith

/-- If the continuous dual of a normed space `X` over `[RCLike 𝕜]` is weak$^*$ asymptotically
uniformly convex (`AUC^*`), then its Szlenk index satisfies `Sz(X) ≤ ω`. -/
theorem szlenkIndex_le_omega_of_isWeakStarAUC {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (h : AsymptoticConvexity.IsWeakStarAUC 𝕜 X) :
    szlenkIndex 𝕜 X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}) :=
  szlenkIndex_le_omega_of_isUKKStar (isWeakStarAUC_iff_isUKKStar.mp h)

/-- Base-case witness: the infinite-dimensional real Hilbert space `ℓ₂(ℕ, ℝ)` satisfies
`Sz(ℓ₂(ℕ, ℝ)) ≤ ω`. -/
theorem szlenkIndex_lp_two_le_omega :
    szlenkIndex ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ≤ (Ordinal.omega0 : WithTop Ordinal.{0}) :=
  szlenkIndex_le_omega_of_isWeakStarAUC AsymptoticConvexity.isWeakStarAUC_lp_two

/-- Base-case witness: `ℓ₂(ℕ, ℝ)` unconditionally satisfies the conclusion of the power-type
`p`-`AUC^*` renorming theorem (`Y = ℓ₂(ℕ, ℝ)`, `p = 2`) under standard Lean axioms. -/
theorem exists_pWeakStarAUC_equiv_lp_two :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
      Nonempty (lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] Y) ∧
        ∃ p : ℝ, AsymptoticConvexity.IsPWeakStarAUC ℝ p Y :=
  ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance,
    ⟨ContinuousLinearEquiv.refl ℝ _⟩, 2, AsymptoticConvexity.isPWeakStarAUC_lp_two⟩

/-- Sharpness witness: the sequence space `ℓ₁(ℕ, ℝ)` has Szlenk index strictly greater than `ω`
(`ω < Sz(ℓ₁(ℕ, ℝ))`), proved directly under standard Lean axioms. -/
theorem omega_lt_szlenkIndex_lp_one :
    (Ordinal.omega0 : WithTop Ordinal.{0}) < szlenkIndex ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
  let E := lp (fun _ : ℕ ↦ ℝ) 1
  let B : Set (WeakDual ℝ E) := weakStarClosedUnitBall ℝ E
  let eStar : ℕ → StrongDual ℝ E := fun m ↦ LinearMap.mkContinuous
    { toFun := fun x : E ↦ x m, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x m)
  have heStar_apply (m : ℕ) (x : E) : eStar m x = x m := rfl
  have heStar_ge_one (m : ℕ) : 1 ≤ ‖eStar m‖ := by
    have h1 := ContinuousLinearMap.le_opNorm (eStar m) (lp.single 1 m (1 : ℝ))
    rw [heStar_apply, lp.single_apply_self, lp.norm_single (by norm_num)] at h1
    simpa using h1
  let φ : Finset ℕ → (ℕ → ℝ) → WeakDual ℝ E :=
    fun s σ ↦ StrongDual.toWeakDual (∑ i ∈ s, σ i • eStar i)
  have hφ_ball (s : Finset ℕ) (σ : ℕ → ℝ) (hσ : ∀ i ∈ s, |σ i| ≤ 1) : φ s σ ∈ B := by
    rw [mem_weakStarClosedUnitBall_iff]
    dsimp [φ]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, FunLike.coe_sum, Finset.sum_apply, Real.norm_eq_abs]
    have hsumm1 : Summable fun n : ℕ ↦ ‖x n‖ ^ (1 : ℝ≥0∞).toReal :=
      (memℓp_gen_iff (by norm_num)).mp x.memℓp
    simp only [ENNReal.toReal_one, Real.rpow_one] at hsumm1
    have hnorm_x : ∑' n : ℕ, ‖x n‖ = ‖x‖ := by
      simpa using (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x).symm
    calc |∑ i ∈ s, (σ i • eStar i) x|
        ≤ ∑ i ∈ s, |(σ i • eStar i) x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, |σ i| * ‖x i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [FunLike.coe_smul, Pi.smul_apply, heStar_apply, smul_eq_mul, abs_mul,
            Real.norm_eq_abs]
      _ ≤ ∑ i ∈ s, ‖x i‖ := Finset.sum_le_sum fun i hi ↦
          mul_le_of_le_one_left (norm_nonneg _) (hσ i hi)
      _ ≤ ∑' n : ℕ, ‖x n‖ := hsumm1.sum_le_tsum s (fun _ _ ↦ norm_nonneg _)
      _ = ‖x‖ := hnorm_x
  have htendsto_eStar : Tendsto (fun m : ℕ ↦ StrongDual.toWeakDual (eStar m)) atTop
      (𝓝 (0 : WeakDual ℝ E)) := by
    refine (LinearMap.IsWeak.tendsto_iff_forall_eval_tendsto
      (B := WeakBilin.pairing (topDualPairing ℝ E))
      ContinuousLinearMap.coe_injective).mpr fun x ↦ ?_
    have hsumm1 : Summable fun n : ℕ ↦ ‖x n‖ ^ (1 : ℝ≥0∞).toReal :=
      (memℓp_gen_iff (by norm_num)).mp x.memℓp
    simp only [ENNReal.toReal_one, Real.rpow_one] at hsumm1
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hsumm1.tendsto_atTop_zero
  have hφ_iter : ∀ (k : ℕ) (s : Finset ℕ) (σ : ℕ → ℝ),
      (∀ i ∈ s, |σ i| ≤ 1) → φ s σ ∈ szlenkIter ℝ (1 / 2) B (k : Ordinal.{0}) := by
    intro k
    induction k with
    | zero =>
      intro s σ hσ
      rw [Nat.cast_zero, szlenkIter_zero]
      exact hφ_ball s σ hσ
    | succ k ih =>
      intro s σ hσ
      rw [Nat.cast_add, Nat.cast_one, szlenkIter_add_one, mem_szlenkDeriv_iff]
      refine ⟨ih s σ hσ, fun V hV ↦ ?_⟩
      have htend : Tendsto (fun m : ℕ ↦ φ s σ + StrongDual.toWeakDual (eStar m)) atTop
          (𝓝 (φ s σ)) := by
        simpa [add_zero] using tendsto_const_nhds.add htendsto_eStar
      have hevV : ∀ᶠ m : ℕ in atTop, φ s σ + StrongDual.toWeakDual (eStar m) ∈ V := htend hV
      have hevS : ∀ᶠ m : ℕ in atTop, m ∉ s :=
        eventually_atTop.mpr ⟨s.sup id + 1, fun m hm hm_in ↦
          by have := Finset.le_sup (f := id) hm_in; dsimp at this; omega⟩
      obtain ⟨m, hmV, hms⟩ := (hevV.and hevS).exists
      let σ' : ℕ → ℝ := fun i ↦ if i = m then 1 else σ i
      have hσ' : ∀ i ∈ insert m s, |σ' i| ≤ 1 := by
        intro i hi
        by_cases him : i = m
        · simp [σ', him]
        · simp [σ', him, hσ i (Finset.mem_of_mem_insert_of_ne hi him)]
      have hφ_ins : φ (insert m s) σ' = φ s σ + StrongDual.toWeakDual (eStar m) := by
        dsimp [φ]
        rw [Finset.sum_insert hms]
        have hsum_eq : ∑ i ∈ s, σ' i • eStar i = ∑ i ∈ s, σ i • eStar i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have him : i ≠ m := fun h ↦ hms (h ▸ hi)
            simp [σ', him]
        have hm_eq : σ' m • eStar m = eStar m := by simp [σ']
        rw [hm_eq, hsum_eq, add_comm, map_add]
      refine ⟨φ (insert m s) σ', ⟨hφ_ins ▸ hmV, ih (insert m s) σ' hσ'⟩,
        φ s σ, ⟨mem_of_mem_nhds hV, ih s σ hσ⟩, ?_⟩
      rw [hφ_ins, map_add, add_sub_cancel_left, StrongDual.toStrongDual_toWeakDual]
      linarith [heStar_ge_one m]
  rw [lt_szlenkIndex_iff]
  refine ⟨1 / 2, by norm_num, 0, ?_⟩
  rw [szlenkIter_limit ℝ (1 / 2) B Ordinal.isSuccLimit_omega0, mem_iInter]
  rintro ⟨β, hβ⟩
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβ
  have hzero : φ ∅ (fun _ ↦ 0) = 0 := by simp [φ]
  exact hzero ▸ hφ_iter k ∅ (fun _ ↦ 0) (by simp)

/-- Sharpness witness: the Szlenk index of `ℓ₁(ℕ, ℝ)` does not satisfy `Sz(ℓ₁(ℕ, ℝ)) ≤ ω`. -/
theorem not_szlenkIndex_lp_one_le_omega :
    ¬ szlenkIndex ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ≤ (Ordinal.omega0 : WithTop Ordinal.{0}) :=
  not_le_of_gt omega_lt_szlenkIndex_lp_one

/-- Hypothesis-sharpness witness: dropping `Sz(X) ≤ ω` refutes the renorming conclusion on
`ℓ₁(ℕ, ℝ)` — no normed space isomorphic to `ℓ₁(ℕ, ℝ)` has `AUC^*` dual (proved under standard Lean
axioms). -/
theorem not_exists_weakStarAUC_equiv_lp_one :
    ¬ ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y),
      Nonempty (lp (fun _ : ℕ ↦ ℝ) 1 ≃L[ℝ] Y) ∧ AsymptoticConvexity.IsWeakStarAUC ℝ Y := by
  rintro ⟨Y, _, _, ⟨e⟩, hY⟩
  apply not_szlenkIndex_lp_one_le_omega
  rw [szlenkIndex_congr e]
  exact szlenkIndex_le_omega_of_isWeakStarAUC hY

/-- **Power-Type `AUC^*` Renorming Theorem for `Sz(X) ≤ ω`** (H. Knaust, E. Odell, and
Th. Schlumprecht, *Positivity* 3 (1999), no. 2, 173–199; G. Godefroy, N. J. Kalton, and
G. Lancien, *Trans. Amer. Math. Soc.* 353 (2001), no. 10, 3895–3918; M. Raja, *Bull. London Math.
Soc.* 42 (2010), 221–228; G. Lancien, A. Procházka, and M. Raja, *J. Funct. Anal.* 272 (2017),
no. 2, 498–521): every real Banach space `X` satisfying `Sz(X) ≤ ω` is topologically linearly
isomorphic to a real Banach space `Y` whose continuous dual is `p`-`AUC^*` for some `p ≥ 1`. -/
theorem exists_pWeakStarAUC_equiv_of_szlenkIndex_le_omega
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hSz : szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u})) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
      Nonempty (X ≃L[ℝ] Y) ∧ ∃ p : ℝ, AsymptoticConvexity.IsPWeakStarAUC ℝ p Y := by
  obtain ⟨M, hM, hpow⟩ :=
    PaperLib.NormedSpace.exists_pow_szlenkIter_eq_empty_of_szlenkIndex_le_omega hSz
  obtain ⟨N, p, c₀, hp, hc₀, hsub, hsmul, hbounds, hlsc, hpUKK⟩ :=
    PaperLib.NormedSpace.exists_weakStarLscNorm_pUKKStar_of_pow_szlenkIter_eq_empty hM hpow
  obtain ⟨Y, hG, hS, hC, e, hdual⟩ :=
    PaperLib.NormedSpace.exists_banachEquiv_with_dualNorm N (by norm_num : (0 : ℝ) < 1 / 2)
      zero_lt_one hsub hsmul (fun f ↦ (hbounds f).1) (fun f ↦ by simpa using (hbounds f).2) hlsc
  refine ⟨Y, hG, hS, hC, ⟨e⟩, p, PaperLib.NormedSpace.isPWeakStarAUC_of_pUKKStar hp hc₀ ?_⟩
  intro ε hε0 hε1 xStar hxBall hxNorm
  rw [mem_closedBall_zero_iff] at hxBall
  let φ : WeakDual ℝ Y → WeakDual ℝ X := fun w ↦
    StrongDual.toWeakDual (𝕜 := ℝ) (E := X) ((WeakDual.toStrongDual w).comp (e : X →L[ℝ] Y))
  have hφ_cont : Continuous φ :=
    WeakDual.continuous_of_continuous_eval fun x ↦ WeakDual.continuous_eval continuous_id (e x)
  have hφ_eq (g : StrongDual ℝ Y) :
      φ (StrongDual.toWeakDual (𝕜 := ℝ) (E := Y) g) =
        StrongDual.toWeakDual (𝕜 := ℝ) (E := X) (g.comp (e : X →L[ℝ] Y)) := by
    simp [φ]
  have hxN_le : N (xStar.comp (e : X →L[ℝ] Y)) ≤ 1 := by rwa [← hdual xStar]
  have hxN_gt : 1 - c₀ * ε ^ p < N (xStar.comp (e : X →L[ℝ] Y)) := by rwa [← hdual xStar]
  obtain ⟨V₀, hV₀, hV₀_diam⟩ := hpUKK ε hε0 hε1 (xStar.comp (e : X →L[ℝ] Y)) hxN_le hxN_gt
  refine ⟨φ ⁻¹' V₀, hφ_cont.continuousAt (by rwa [hφ_eq xStar]), fun uStar hu vStar hv ↦ ?_⟩
  have huV : StrongDual.toWeakDual (𝕜 := ℝ) (E := X) (uStar.comp (e : X →L[ℝ] Y)) ∈ V₀ := by
    simpa [hφ_eq uStar] using hu.1
  have hvV : StrongDual.toWeakDual (𝕜 := ℝ) (E := X) (vStar.comp (e : X →L[ℝ] Y)) ∈ V₀ := by
    simpa [hφ_eq vStar] using hv.1
  have huN : N (uStar.comp (e : X →L[ℝ] Y)) ≤ 1 := by
    rw [← hdual uStar]; exact mem_closedBall_zero_iff.mp hu.2
  have hvN : N (vStar.comp (e : X →L[ℝ] Y)) ≤ 1 := by
    rw [← hdual vStar]; exact mem_closedBall_zero_iff.mp hv.2
  have hdiff : (uStar - vStar).comp (e : X →L[ℝ] Y) =
      uStar.comp (e : X →L[ℝ] Y) - vStar.comp (e : X →L[ℝ] Y) := by
    ext x; simp
  rw [hdual (uStar - vStar), hdiff]
  exact hV₀_diam _ huV huN _ hvV hvN

/-- A real Banach space `X` satisfies `Sz(X) ≤ ω` if and only if `X` is topologically linearly
isomorphic to a real Banach space `Y` whose continuous dual is `AUC^*`. -/
theorem szlenkIndex_le_omega_iff_exists_weakStarAUC_equiv
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}) ↔
      ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
        Nonempty (X ≃L[ℝ] Y) ∧ AsymptoticConvexity.IsWeakStarAUC ℝ Y := by
  constructor
  · intro hSz
    obtain ⟨Y, hG, hS, hC, he, p, hp⟩ :=
      exists_pWeakStarAUC_equiv_of_szlenkIndex_le_omega hSz
    exact ⟨Y, hG, hS, hC, he, hp.isWeakStarAUC⟩
  · rintro ⟨Y, _, _, _, ⟨e⟩, hY⟩
    rw [szlenkIndex_congr e]
    exact szlenkIndex_le_omega_of_isWeakStarAUC hY

/-- A real Banach space `X` satisfies `Sz(X) ≤ ω` if and only if `X` is topologically linearly
isomorphic to a real Banach space `Y` whose continuous dual is `p`-`AUC^*` for some `p ≥ 1`. -/
theorem szlenkIndex_le_omega_iff_exists_pWeakStarAUC_equiv
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    szlenkIndex ℝ X ≤ (Ordinal.omega0 : WithTop Ordinal.{u}) ↔
      ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
        Nonempty (X ≃L[ℝ] Y) ∧ ∃ p : ℝ, AsymptoticConvexity.IsPWeakStarAUC ℝ p Y := by
  constructor
  · exact exists_pWeakStarAUC_equiv_of_szlenkIndex_le_omega
  · rintro ⟨Y, _, _, _, ⟨e⟩, p, hp⟩
    rw [szlenkIndex_congr e]
    exact szlenkIndex_le_omega_of_isWeakStarAUC hp.isWeakStarAUC

end NormedSpace

end
