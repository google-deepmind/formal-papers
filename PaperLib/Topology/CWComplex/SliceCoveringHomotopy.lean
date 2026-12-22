module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.UnitInterval
public import PaperLib.Geometry.Manifold.CompactLieSlice.SliceTheorem
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType

import PaperLib.Geometry.Manifold.CompactLieSlice.OrbitTypeFiniteness
import PaperLib.Topology.Algebra.OrbitSpaceCompact.TwistedProduct

/-!
# Local Equivariant Covering Homotopy Inside a Riemannian Slice Tube

This module defines the same-orbit-type equivalence relation on orbit quotients and establishes the
local stationary equivariant covering homotopy theorem inside a single swept Riemannian slice tube
`G • exp_{x₀}(B_ε(W))` for smooth actions of compact finite-dimensional real Lie groups on compact
boundaryless smooth manifolds, unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Topology.HasSameOrbitType`: equivalence relation on `MulAction.orbitRel.Quotient G M`
  asserting that all orbit representatives have conjugate stabilizers in `G`.

## Main results

* `PaperLib.Topology.hasSameOrbitType_mk_iff`, `PaperLib.Topology.hasSameOrbitType_refl`,
  `PaperLib.Topology.hasSameOrbitType_symm`, `PaperLib.Topology.hasSameOrbitType_trans`: basic
  equivalence-relation API for `HasSameOrbitType`.
* `PaperLib.Topology.exists_equivariant_covering_homotopy_sliceTube`: local stationary equivariant
  covering homotopy inside a single Riemannian slice tube `G • exp_{x₀}(B_ε(W))`, reduced to a
  lower-dimensional orthogonal unit sphere via the fixed-orthogonal radial decomposition and
  twisted-product homeomorphism.

## References

* R. S. Palais, *The Classification of $G$-Spaces*, Memoirs of the American Mathematical Society
  **36**, AMS, 1960.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics
  **46**, Academic Press, 1972 (Ch. II, §7).
* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics **8**, Walter de
  Gruyter, 1987.
* Aleksandar Miladinović, *$G\operatorname{-CGWH}$ spaces and their (homotopy) colimits*,
  arXiv:2508.19037 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Pointwise

namespace PaperLib.Topology

universe u v w

/-! ### 1. Same-orbit-type equivalence relation -/

section HasSameOrbitType

/-- Two orbits in `M / G` have the same `G`-orbit type if the stabilizers of any representatives
are conjugate in `G`. -/
def HasSameOrbitType (G : Type u) {M : Type v} [Group G] [MulAction G M]
    (q₁ q₂ : MulAction.orbitRel.Quotient G M) : Prop :=
  ∀ x₁ x₂ : M,
    Quotient.mk (MulAction.orbitRel G M) x₁ = q₁ →
    Quotient.mk (MulAction.orbitRel G M) x₂ = q₂ →
    Subgroup.IsConjugate (MulAction.stabilizer G x₁) (MulAction.stabilizer G x₂)

private theorem isConjugate_stabilizer_of_mk_eq {G : Type u} {M : Type v}
    [Group G] [MulAction G M] {x y : M}
    (h : Quotient.mk (MulAction.orbitRel G M) x = Quotient.mk (MulAction.orbitRel G M) y) :
    Subgroup.IsConjugate (MulAction.stabilizer G x) (MulAction.stabilizer G y) := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  have hsm : g • y = x := hg
  exact ⟨g⁻¹, by
    rw [← hsm, MulAction.stabilizer_smul_eq, ← mul_smul, ← map_mul,
      inv_mul_cancel, map_one, one_smul]⟩

/-- Orbit classes of `x₁` and `x₂` have the same `G`-orbit type if and only if their stabilizers
are conjugate in `G`. -/
@[simp]
theorem hasSameOrbitType_mk_iff {G : Type u} {M : Type v} [Group G] [MulAction G M]
    (x₁ x₂ : M) :
    HasSameOrbitType G (Quotient.mk (MulAction.orbitRel G M) x₁)
        (Quotient.mk (MulAction.orbitRel G M) x₂) ↔
      Subgroup.IsConjugate (MulAction.stabilizer G x₁) (MulAction.stabilizer G x₂) :=
  ⟨fun h ↦ h x₁ x₂ rfl rfl, fun h _ _ hy₁ hy₂ ↦
    Subgroup.isConjugate_trans (isConjugate_stabilizer_of_mk_eq hy₁)
      (Subgroup.isConjugate_trans h
        (Subgroup.isConjugate_symm (isConjugate_stabilizer_of_mk_eq hy₂)))⟩

/-- `HasSameOrbitType` is reflexive. -/
theorem hasSameOrbitType_refl {G : Type u} {M : Type v} [Group G] [MulAction G M]
    (q : MulAction.orbitRel.Quotient G M) : HasSameOrbitType G q q := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact (hasSameOrbitType_mk_iff x x).mpr (Subgroup.isConjugate_refl _)

/-- `HasSameOrbitType` is symmetric. -/
theorem hasSameOrbitType_symm {G : Type u} {M : Type v} [Group G] [MulAction G M]
    {q₁ q₂ : MulAction.orbitRel.Quotient G M} (h : HasSameOrbitType G q₁ q₂) :
    HasSameOrbitType G q₂ q₁ :=
  fun x₂ x₁ hx₂ hx₁ ↦ Subgroup.isConjugate_symm (h x₁ x₂ hx₁ hx₂)

/-- `HasSameOrbitType` is transitive. -/
theorem hasSameOrbitType_trans {G : Type u} {M : Type v} [Group G] [MulAction G M]
    {q₁ q₂ q₃ : MulAction.orbitRel.Quotient G M}
    (h₁₂ : HasSameOrbitType G q₁ q₂) (h₂₃ : HasSameOrbitType G q₂ q₃) :
    HasSameOrbitType G q₁ q₃ := by
  intro x₁ x₃ hx₁ hx₃
  obtain ⟨x₂, hx₂⟩ := Quotient.exists_rep q₂
  exact Subgroup.isConjugate_trans (h₁₂ x₁ x₂ hx₁ hx₂) (h₂₃ x₂ x₃ hx₂ hx₃)

end HasSameOrbitType

/-! ### 2. Orthogonal slice-ball lifting and twisted-product helpers -/

section SliceTubeHelpers

/-- Lifting an orbit-type-preserving homotopy on an orthogonal ball `Metric.ball (0 : W) ε`
via the fixed-orthogonal radial-sphere decomposition and the induction hypothesis on the
lower-dimensional unit sphere `S((W^K)ᗮ)`. -/
private theorem exists_orthogonal_ball_covering_homotopy
    {K : Type u} [Group K] [TopologicalSpace K]
    {dK n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dK)) K] [LieGroup (𝓡 dK) ∞ K]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hdimW_le : Module.finrank ℝ W ≤ n)
    (ρ : K →* (W →L[ℝ] W)) (hρ_cont : Continuous ρ)
    {ε : ℝ} (hε : 0 < ε)
    [DistribMulAction K W] [SMulCommClass ℝ K W] [ContinuousSMul K W]
    (hsmul_eq : ∀ (k : K) (w : W), k • w = ρ k w)
    (hIH : ∀ (m : ℕ), m < n →
      ∀ (N : Type v) [TopologicalSpace N] [T2Space N] [CompactSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
        [MulAction K N] [ContMDiffSMul (𝓡 dK) (𝓡 m) ∞ K N]
        (Y : Type w) [TopologicalSpace Y] [SecondCountableTopology Y]
        [TopologicalSpace.MetrizableSpace Y] [MulAction K Y] [ContinuousSMul K Y]
        (g₀ : Y → N), Continuous g₀ → (∀ (k : K) (y : Y), g₀ (k • y) = k • g₀ y) →
        ∀ (Hhom : MulAction.orbitRel.Quotient K Y × unitInterval → MulAction.orbitRel.Quotient K N),
        Continuous Hhom →
        (∀ y : Y, Hhom (Quotient.mk (MulAction.orbitRel K Y) y, 0) =
          Quotient.mk (MulAction.orbitRel K N) (g₀ y)) →
        (∀ (q : MulAction.orbitRel.Quotient K Y) (t : unitInterval),
          HasSameOrbitType K (Hhom (q, t)) (Hhom (q, 0))) →
        ∃ Htilde : Y × unitInterval → N,
          Continuous Htilde ∧
          (∀ (k : K) (y : Y) (t : unitInterval), Htilde (k • y, t) = k • Htilde (y, t)) ∧
          (∀ y : Y, Htilde (y, 0) = g₀ y) ∧
          (∀ (y : Y) (t : unitInterval),
            Quotient.mk (MulAction.orbitRel K N) (Htilde (y, t)) =
              Hhom (Quotient.mk (MulAction.orbitRel K Y) y, t)) ∧
          (∀ y : Y,
            (∀ t : unitInterval, Hhom (Quotient.mk (MulAction.orbitRel K Y) y, t) =
              Hhom (Quotient.mk (MulAction.orbitRel K Y) y, 0)) →
            ∀ t : unitInterval, Htilde (y, t) = g₀ y))
    {X₀ : Type w} [TopologicalSpace X₀] [SecondCountableTopology X₀]
    [TopologicalSpace.MetrizableSpace X₀] [MulAction K X₀] [ContinuousSMul K X₀]
    (hnormW : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖)
    (w₀ : X₀ → Metric.ball (0 : W) ε) (hw₀_cont : Continuous w₀)
    (hw₀_eq : let _ := PaperLib.Manifold.ballMulAction hnormW ε
      ∀ (k : K) (x : X₀), w₀ (k • x) = k • w₀ x)
    (F₀ : let _ := PaperLib.Manifold.ballMulAction hnormW ε
      MulAction.orbitRel.Quotient K X₀ × unitInterval →
        MulAction.orbitRel.Quotient K (Metric.ball (0 : W) ε))
    (hF₀_cont : Continuous F₀)
    (hF₀_zero : let _ := PaperLib.Manifold.ballMulAction hnormW ε
      ∀ x : X₀, F₀ (Quotient.mk (MulAction.orbitRel K X₀) x, 0) =
        Quotient.mk (MulAction.orbitRel K (Metric.ball (0 : W) ε)) (w₀ x))
    (hF₀_orbit : let _ := PaperLib.Manifold.ballMulAction hnormW ε
      ∀ (q : MulAction.orbitRel.Quotient K X₀) (t : unitInterval),
        HasSameOrbitType K (F₀ (q, t)) (F₀ (q, 0))) :
    let _ := PaperLib.Manifold.ballMulAction hnormW ε
    ∃ wtilde : X₀ × unitInterval → Metric.ball (0 : W) ε,
      Continuous wtilde ∧
      (∀ (k : K) (x : X₀) (t : unitInterval), wtilde (k • x, t) = k • wtilde (x, t)) ∧
      (∀ x : X₀, wtilde (x, 0) = w₀ x) ∧
      (∀ (x : X₀) (t : unitInterval),
        Quotient.mk (MulAction.orbitRel K (Metric.ball (0 : W) ε)) (wtilde (x, t)) =
          F₀ (Quotient.mk (MulAction.orbitRel K X₀) x, t)) ∧
      (∀ x : X₀,
        (∀ t : unitInterval, F₀ (Quotient.mk (MulAction.orbitRel K X₀) x, t) =
          F₀ (Quotient.mk (MulAction.orbitRel K X₀) x, 0)) →
        ∀ t : unitInterval, wtilde (x, t) = w₀ x) := by
  classical
  let B := Metric.ball (0 : W) ε
  let _ : MulAction K B := PaperLib.Manifold.ballMulAction hnormW ε
  let πB : B → MulAction.orbitRel.Quotient K B := Quotient.mk (MulAction.orbitRel K B)
  let πX₀ : X₀ → MulAction.orbitRel.Quotient K X₀ := Quotient.mk (MulAction.orbitRel K X₀)
  let decomp := PaperLib.Manifold.sliceOrbitRadialDecomp hnormW hε
  let W_fix := PaperLib.Manifold.fixedSubspace K W
  let W_perp := W_fixᗮ
  have hproj_add : ∀ w : W,
      (W_fix.orthogonalProjectionOnto w : W) + (W_perp.orthogonalProjectionOnto w : W) = w := by
    intro w
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := W_fix) w
    rw [Submodule.starProjection_apply, Submodule.starProjection_apply] at hsum
    exact hsum
  let a : X₀ × unitInterval → W_fix := fun p ↦ decomp.fixedProj (F₀ (πX₀ p.1, p.2))
  let r : X₀ × unitInterval → ℝ := fun p ↦ decomp.radialNorm (F₀ (πX₀ p.1, p.2))
  have ha_cont : Continuous a := decomp.continuous_fixedProj.comp
    (hF₀_cont.comp ((continuous_quotient_mk'.comp continuous_fst).prodMk continuous_snd))
  have hr_cont : Continuous r := decomp.continuous_radialNorm.comp
    (hF₀_cont.comp ((continuous_quotient_mk'.comp continuous_fst).prodMk continuous_snd))
  have hr_zero_iff : ∀ (x : X₀) (t : unitInterval), r (x, t) = 0 ↔ r (x, 0) = 0 := fun x t ↦ by
    obtain ⟨w, hw⟩ := Quotient.exists_rep (F₀ (πX₀ x, t))
    obtain ⟨k, hk⟩ := (hasSameOrbitType_mk_iff w (w₀ x)).mp (by
      rw [hw, ← hF₀_zero]; exact hF₀_orbit (πX₀ x) t)
    dsimp only [r]
    rw [← hw, hF₀_zero, decomp.radialNorm_eq_zero_iff, decomp.radialNorm_eq_zero_iff,
      ← PaperLib.Manifold.stabilizer_ballMulAction_eq hnormW ε w,
      ← PaperLib.Manifold.stabilizer_ballMulAction_eq hnormW ε (w₀ x)]
    refine ⟨fun htop ↦ by rw [← hk, htop]; simp, fun htop ↦ ?_⟩
    have h1 : MulAction.stabilizer K w = MulAut.conj k⁻¹ • (⊤ : Subgroup K) := by
      rw [← htop, ← hk, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    rw [h1]; simp
  rcases hdim_perp : Module.finrank ℝ W_perp with _ | m
  · have _ : Subsingleton W_perp := Module.finrank_zero_iff.mp hdim_perp
    have ha_mem : ∀ p : X₀ × unitInterval, (a p : W) ∈ Metric.ball (0 : W) ε := fun p ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have hlt := decomp.norm_sq_add_radialNorm_sq_lt (F₀ (πX₀ p.1, p.2))
      nlinarith [sq_nonneg (decomp.radialNorm (F₀ (πX₀ p.1, p.2))), norm_nonneg (a p : W)]
    have hproj_eq : ∀ w : B, (W_fix.orthogonalProjectionOnto (w : W) : W) = (w : W) := fun w ↦ by
      have h0 : (W_perp.orthogonalProjectionOnto (w : W) : W) = 0 :=
        congrArg Subtype.val (Subsingleton.elim _ 0)
      have hsum := hproj_add (w : W); rwa [h0, add_zero] at hsum
    refine ⟨fun p ↦ ⟨(a p : W), ha_mem p⟩,
      Continuous.subtype_mk (continuous_subtypeVal.comp ha_cont) _, ?_, ?_, ?_, ?_⟩
    · intro k x t; apply Subtype.ext
      have hπ : πX₀ (k • x) = πX₀ x := Quotient.sound ⟨k, rfl⟩
      change (a (k • x, t) : W) = k • (a (x, t) : W); rw [(a (x, t)).property k]; simp only [a, hπ]
    · intro x; apply Subtype.ext
      change (decomp.fixedProj (F₀ (πX₀ x, 0)) : W) = (w₀ x : W)
      rw [hF₀_zero, decomp.fixedProj_mk, hproj_eq]
    · intro x t; obtain ⟨w, hw⟩ := Quotient.exists_rep (F₀ (πX₀ x, t))
      rw [← hw]; congr 1; apply Subtype.ext
      change (decomp.fixedProj (F₀ (πX₀ x, t)) : W) = (w : W)
      rw [← hw, decomp.fixedProj_mk, hproj_eq]
    · intro x hconst t; apply Subtype.ext
      change (decomp.fixedProj (F₀ (πX₀ x, t)) : W) = (w₀ x : W)
      rw [hconst t, hF₀_zero, decomp.fixedProj_mk, hproj_eq]
  · have hm_lt : m < n := by
      have h1 : Module.finrank ℝ W_perp ≤ Module.finrank ℝ W := Submodule.finrank_le _
      omega
    let ρ_perp : K →* (W_perp →L[ℝ] W_perp) :=
      { toFun := fun k ↦ LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ ⟨k • (v : W),
              PaperLib.Manifold.smul_mem_fixedSubspace_orthogonal hnormW k v.property⟩
            map_add' := fun u v ↦ Subtype.ext (smul_add k (u : W) (v : W))
            map_smul' := fun c v ↦ Subtype.ext (smul_comm c k (v : W)).symm }
        map_one' := by ext v; exact one_smul K (v : W)
        map_mul' := fun k₁ k₂ ↦ by ext v; exact mul_smul k₁ k₂ (v : W) }
    have hρ_perp_cont : Continuous ρ_perp := by
      have hfun : (ρ_perp : K → (W_perp →L[ℝ] W_perp)) =
          fun k ↦ W_perp.orthogonalProjectionOnto.comp ((ρ k).comp W_perp.subtypeL) := by
        funext k; ext v
        change ((ρ_perp k v : W_perp) : W) = (W_perp.orthogonalProjectionOnto (ρ k (v : W)) : W)
        rw [← hsmul_eq k (v : W)]
        exact (congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          ⟨k • (v : W), PaperLib.Manifold.smul_mem_fixedSubspace_orthogonal hnormW k
              v.property⟩)).symm
      rw [hfun]
      exact (ContinuousLinearMap.compL ℝ W_perp W W_perp
        W_perp.orthogonalProjectionOnto).continuous.comp
        ((ContinuousLinearMap.compL ℝ W_perp W W).flip W_perp.subtypeL |>.continuous.comp hρ_cont)
    obtain ⟨actS, csS, hactS, hmanS, hT2S, hCompS, _, hsmulS⟩ :=
      PaperLib.Manifold.exists_smooth_orthogonal_sphere_action.{u, v, 0}
        (dK := dK) hdim_perp ρ_perp hρ_perp_cont fun k v ↦ hnormW k (v : W)
    let Su : Type v := ULift.{v} (Metric.sphere (0 : W_perp) 1)
    let _ := actS; let _ := csS; have _ := hmanS; have _ := hT2S; have _ := hCompS; have _ := hsmulS
    let U₀ : Set X₀ := {x : X₀ | 0 < r (x, 0)}
    have hU₀_open : IsOpen U₀ :=
      isOpen_lt continuous_const (hr_cont.comp (continuous_id.prodMk continuous_const))
    have hU₀_inv : ∀ (k : K) {x : X₀}, x ∈ U₀ → k • x ∈ U₀ := fun k x hx ↦ by
      have hπ : πX₀ (k • x) = πX₀ x := Quotient.sound ⟨k, rfl⟩
      change 0 < decomp.radialNorm (F₀ (πX₀ (k • x), 0)); rwa [hπ]
    let actU₀ : MulAction K U₀ :=
      { smul := fun k x ↦ ⟨k • x.val, hU₀_inv k x.property⟩
        one_smul := fun x ↦ Subtype.ext (one_smul K x.val)
        mul_smul := fun k₁ k₂ x ↦ Subtype.ext (mul_smul k₁ k₂ x.val) }
    let _ := actU₀
    have _ : ContinuousSMul K U₀ :=
      ⟨Continuous.subtype_mk (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)) _⟩
    have _ : SecondCountableTopology U₀ := Topology.IsInducing.subtypeVal.secondCountableTopology
    have hb₀_pos : ∀ x : U₀, 0 < ‖W_perp.orthogonalProjectionOnto (w₀ x.val : W)‖ := fun x ↦ by
      have hx : 0 < decomp.radialNorm (F₀ (πX₀ x.val, 0)) := x.property
      rwa [hF₀_zero, decomp.radialNorm_mk] at hx
    let b₀_hat : U₀ → Su := fun x ↦
      ULift.up ⟨‖W_perp.orthogonalProjectionOnto (w₀ x.val : W)‖⁻¹ •
          W_perp.orthogonalProjectionOnto (w₀ x.val : W),
        PaperLib.Manifold.inv_norm_smul_mem_sphere (hb₀_pos x).ne'⟩
    have hb₀_cont : Continuous b₀_hat := by
      have hproj : Continuous fun x : U₀ ↦ W_perp.orthogonalProjectionOnto (w₀ x.val : W) :=
        W_perp.orthogonalProjectionOnto.continuous.comp
          (continuous_subtypeVal.comp (hw₀_cont.comp continuous_subtypeVal))
      exact continuous_uliftUp.comp (Continuous.subtype_mk
        (((continuous_norm.comp hproj).inv₀ fun x ↦ (hb₀_pos x).ne').smul hproj) _)
    have hb₀_eq : ∀ (k : K) (x : U₀), b₀_hat (k • x) = k • b₀_hat x := fun k x ↦ by
      refine ULift.ext (Subtype.ext (Subtype.ext ?_))
      have h1 : (W_perp.orthogonalProjectionOnto (w₀ (k • x).val : W) : W) =
          k • (W_perp.orthogonalProjectionOnto (w₀ x.val : W) : W) := by
        change (W_perp.orthogonalProjectionOnto (w₀ (k • x.val) : W) : W) = _
        rw [hw₀_eq k x.val]
        exact PaperLib.Manifold.orthogonalProjectionOnto_fixedSubspace_orthogonal_smul
          hnormW k (w₀ x.val : W)
      have hnorm_eq : ‖W_perp.orthogonalProjectionOnto (w₀ (k • x).val : W)‖ =
          ‖W_perp.orthogonalProjectionOnto (w₀ x.val : W)‖ := by
        change ‖(W_perp.orthogonalProjectionOnto (w₀ (k • x).val : W) : W)‖ =
          ‖(W_perp.orthogonalProjectionOnto (w₀ x.val : W) : W)‖; rw [h1, hnormW]
      rw [congrArg Subtype.val (hactS k (b₀_hat x))]
      change ‖W_perp.orthogonalProjectionOnto (w₀ (k • x).val : W)‖⁻¹ •
          (W_perp.orthogonalProjectionOnto (w₀ (k • x).val : W) : W) =
        k • (‖W_perp.orthogonalProjectionOnto (w₀ x.val : W)‖⁻¹ •
          (W_perp.orthogonalProjectionOnto (w₀ x.val : W) : W))
      rw [hnorm_eq, h1, smul_comm]
    let πU₀ : U₀ → MulAction.orbitRel.Quotient K U₀ := Quotient.mk (MulAction.orbitRel K U₀)
    let πSu : Su → MulAction.orbitRel.Quotient K Su := Quotient.mk (MulAction.orbitRel K Su)
    let ιU₀ : MulAction.orbitRel.Quotient K U₀ → MulAction.orbitRel.Quotient K X₀ :=
      Quotient.lift (fun x : U₀ ↦ πX₀ x.val) fun _ _ ⟨k, hk⟩ ↦
        Quotient.sound ⟨k, congrArg Subtype.val hk⟩
    have hιU₀_cont : Continuous ιU₀ :=
      continuous_quot_lift _ (continuous_quotient_mk'.comp continuous_subtypeVal)
    have hrad_pos : ∀ (q : MulAction.orbitRel.Quotient K U₀) (t : unitInterval),
        0 < decomp.radialNorm (F₀ (ιU₀ q, t)) := fun q t ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact lt_of_le_of_ne (decomp.radialNorm_nonneg _)
        (fun h0 ↦ (x.property).ne' ((hr_zero_iff x.val t).mp h0.symm))
    let toSuQ :
        @MulAction.orbitRel.Quotient K (Metric.sphere (0 : W_perp) 1) _
            (PaperLib.Manifold.orthogonalSphereMulAction hnormW) →
          MulAction.orbitRel.Quotient K Su :=
      Quotient.lift (fun u ↦ πSu (ULift.up u)) fun _ u₂ ⟨k, hk⟩ ↦
        Quotient.sound ⟨k, ULift.ext (Subtype.ext (Subtype.ext (by
          rw [congrArg Subtype.val (hactS k (ULift.up u₂))]
          exact congrArg (fun a : Metric.sphere (0 : W_perp) 1 ↦ (a.val : W)) hk)))⟩
    let F_hat : MulAction.orbitRel.Quotient K U₀ × unitInterval →
        MulAction.orbitRel.Quotient K Su :=
      fun p ↦ toSuQ (decomp.unitDir ⟨F₀ (ιU₀ p.1, p.2), hrad_pos p.1 p.2⟩)
    have hF_hat_cont : Continuous F_hat :=
      (continuous_quot_lift _ (continuous_quotient_mk'.comp continuous_uliftUp)).comp
        (decomp.continuous_unitDir.comp (Continuous.subtype_mk
          (hF₀_cont.comp ((hιU₀_cont.comp continuous_fst).prodMk continuous_snd)) _))
    have hF_hat_zero : ∀ x : U₀, F_hat (πU₀ x, 0) = πSu (b₀_hat x) := fun x ↦ by
      dsimp only [F_hat]
      have hpos' : 0 < decomp.radialNorm (πB (w₀ x.val)) := by
        have h : 0 < decomp.radialNorm (F₀ (πX₀ x.val, 0)) := hrad_pos (πU₀ x) 0
        rwa [hF₀_zero] at h
      rw [show (⟨F₀ (ιU₀ (πU₀ x), 0), hrad_pos (πU₀ x) 0⟩ : {q // 0 < decomp.radialNorm q}) =
        ⟨πB (w₀ x.val), hpos'⟩ from Subtype.ext (hF₀_zero x.val), decomp.unitDir_mk]; rfl
    have hstab_Su_eq : ∀ u : Metric.sphere (0 : W_perp) 1,
        MulAction.stabilizer K (ULift.up u : Su) =
          @MulAction.stabilizer K (Metric.sphere (0 : W_perp) 1) _
            (PaperLib.Manifold.orthogonalSphereMulAction hnormW) u := fun u ↦ by
      ext k
      refine ⟨fun hk ↦ Subtype.ext (Subtype.ext ?_),
        fun hk ↦ ULift.ext (Subtype.ext (Subtype.ext ?_))⟩
      · have hk' := congrArg (fun a : Su ↦ (a.down.val : W)) hk
        rwa [congrArg Subtype.val (hactS k (ULift.up u))] at hk'
      · rw [congrArg Subtype.val (hactS k (ULift.up u))]
        exact congrArg (fun a : Metric.sphere (0 : W_perp) 1 ↦ (a.val : W)) hk
    have hF_hat_orbit : ∀ (q : MulAction.orbitRel.Quotient K U₀) (t : unitInterval),
        HasSameOrbitType K (F_hat (q, t)) (F_hat (q, 0)) := fun q t ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨w, hw⟩ := Quotient.exists_rep (F₀ (πX₀ x.val, t))
      have hpos_w : 0 < decomp.radialNorm (πB w) := by
        have h : 0 < decomp.radialNorm (F₀ (πX₀ x.val, t)) := hrad_pos (πU₀ x) t
        rwa [← hw] at h
      have hne_w : ‖W_perp.orthogonalProjectionOnto (w : W)‖ ≠ 0 :=
        (decomp.radialNorm_mk w ▸ hpos_w).ne'
      let u_w : Metric.sphere (0 : W_perp) 1 :=
        ⟨‖W_perp.orthogonalProjectionOnto (w : W)‖⁻¹ • W_perp.orthogonalProjectionOnto (w : W),
          PaperLib.Manifold.inv_norm_smul_mem_sphere hne_w⟩
      have hFt : F_hat (πU₀ x, t) = πSu (ULift.up u_w) := by
        dsimp only [F_hat]
        rw [show (⟨F₀ (ιU₀ (πU₀ x), t), hrad_pos (πU₀ x) t⟩ : {q // 0 < decomp.radialNorm q}) =
          ⟨πB w, hpos_w⟩ from Subtype.ext hw.symm, decomp.unitDir_mk]; rfl
      rw [hFt, hF_hat_zero, hasSameOrbitType_mk_iff, hstab_Su_eq u_w,
        show MulAction.stabilizer K (b₀_hat x) = MulAction.stabilizer K (w₀ x.val : W) by
          rw [hstab_Su_eq, decomp.stabilizer_unitDir_eq (w₀ x.val) (hb₀_pos x).ne'],
        decomp.stabilizer_unitDir_eq w hne_w,
        ← PaperLib.Manifold.stabilizer_ballMulAction_eq hnormW ε w,
        ← PaperLib.Manifold.stabilizer_ballMulAction_eq hnormW ε (w₀ x.val)]
      exact (hasSameOrbitType_mk_iff w (w₀ x.val)).mp (by
        rw [hw, ← hF₀_zero]; exact hF₀_orbit (πX₀ x.val) t)
    obtain ⟨btilde_sph, hbtilde_cont, hbtilde_eq, hbtilde_zero, hbtilde_lift, hbtilde_stat⟩ :=
      hIH m hm_lt Su U₀ b₀_hat hb₀_cont hb₀_eq F_hat hF_hat_cont hF_hat_zero hF_hat_orbit
    let btilde : X₀ × unitInterval → W_perp := fun p ↦
      if hx : p.1 ∈ U₀ then r p • (btilde_sph (⟨p.1, hx⟩, p.2)).down.val else 0
    have hnorm_btilde : ∀ p : X₀ × unitInterval, ‖btilde p‖ = r p := fun p ↦ by
      dsimp only [btilde]; split_ifs with hx
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (decomp.radialNorm_nonneg _),
          mem_sphere_zero_iff_norm.mp (btilde_sph (⟨p.1, hx⟩, p.2)).down.property, mul_one]
      · rw [norm_zero, ((hr_zero_iff p.1 p.2).mpr
          (le_antisymm (not_lt.mp hx) (decomp.radialNorm_nonneg _))).symm]
    have hbtilde_cont_all : Continuous btilde := by
      rw [continuous_iff_continuousAt]; rintro ⟨x_star, t_star⟩
      by_cases hx : x_star ∈ U₀
      · have hopen : IsOpen (U₀ ×ˢ (univ : Set unitInterval)) := hU₀_open.prod isOpen_univ
        let g_loc : (U₀ ×ˢ (univ : Set unitInterval)) → W_perp := fun p ↦
          r p.val • (btilde_sph (⟨p.val.1, p.property.1⟩, p.val.2)).down.val
        have hg_cont : Continuous g_loc :=
          (hr_cont.comp continuous_subtypeVal).smul
            (continuous_subtypeVal.comp (continuous_uliftDown.comp
              (hbtilde_cont.comp ((Continuous.subtype_mk
                (continuous_fst.comp continuous_subtypeVal) _).prodMk
                (continuous_snd.comp continuous_subtypeVal)))))
        have hres : (U₀ ×ˢ (univ : Set unitInterval)).domRestrict btilde = g_loc :=
          funext fun p ↦ dite_eq_left p.property.1
        exact (continuousOn_iff_continuous_domRestrict.mpr (hres ▸ hg_cont)).continuousAt
          (hopen.mem_nhds ⟨hx, mem_univ _⟩)
      · have hr_star : r (x_star, t_star) = 0 :=
          (hr_zero_iff x_star t_star).mpr (le_antisymm (not_lt.mp hx) (decomp.radialNorm_nonneg _))
        rw [ContinuousAt, show btilde (x_star, t_star) = 0 from dite_eq_right hx,
          tendsto_zero_iff_norm_tendsto_zero,
          show (fun p ↦ ‖btilde p‖) = r from funext hnorm_btilde, ← hr_star]
        exact hr_cont.continuousAt
    have hwtilde_mem : ∀ p : X₀ × unitInterval,
        (a p : W) + (btilde p : W) ∈ Metric.ball (0 : W) ε := fun p ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have horth : inner ℝ (a p : W) (btilde p : W) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (a p).property (btilde p).property
      have hpyth : ‖(a p : W) + (btilde p : W)‖ ^ 2 = ‖(a p : W)‖ ^ 2 + (r p) ^ 2 := by
        rw [norm_add_sq_real, horth, mul_zero, add_zero,
          show ‖(btilde p : W)‖ = r p from hnorm_btilde p]
      have hlt := decomp.norm_sq_add_radialNorm_sq_lt (F₀ (πX₀ p.1, p.2))
      nlinarith [norm_nonneg ((a p : W) + (btilde p : W))]
    let wtilde : X₀ × unitInterval → B := fun p ↦ ⟨(a p : W) + (btilde p : W), hwtilde_mem p⟩
    have hwtilde_zero : ∀ x : X₀, wtilde (x, 0) = w₀ x := fun x ↦ by
      apply Subtype.ext
      have ha0 : (a (x, 0) : W) = (W_fix.orthogonalProjectionOnto (w₀ x : W) : W) := by
        dsimp only [a]; rw [hF₀_zero, decomp.fixedProj_mk]
      have hb0 : (btilde (x, 0) : W) = (W_perp.orthogonalProjectionOnto (w₀ x : W) : W) := by
        dsimp only [btilde]; split_ifs with hx
        · rw [hbtilde_zero]
          have hr0 : r (x, 0) = ‖W_perp.orthogonalProjectionOnto (w₀ x : W)‖ := by
            dsimp only [r]; rw [hF₀_zero, decomp.radialNorm_mk]
          change r (x, 0) • (‖W_perp.orthogonalProjectionOnto (w₀ x : W)‖⁻¹ •
            (W_perp.orthogonalProjectionOnto (w₀ x : W) : W)) = _
          rw [hr0, smul_smul, mul_inv_cancel₀ (hb₀_pos ⟨x, hx⟩).ne', one_smul]
        · have hr0 : r (x, 0) = 0 := le_antisymm (not_lt.mp hx) (decomp.radialNorm_nonneg _)
          dsimp only [r] at hr0; rw [hF₀_zero, decomp.radialNorm_mk, norm_eq_zero] at hr0
          exact (congrArg Subtype.val hr0).symm
      change (a (x, 0) : W) + (btilde (x, 0) : W) = (w₀ x : W); rw [ha0, hb0]; exact hproj_add _
    refine ⟨wtilde, Continuous.subtype_mk
      ((continuous_subtypeVal.comp ha_cont).add
        (continuous_subtypeVal.comp hbtilde_cont_all)) _, ?_, hwtilde_zero, ?_, ?_⟩
    · intro k x t; apply Subtype.ext
      have hπ : πX₀ (k • x) = πX₀ x := Quotient.sound ⟨k, rfl⟩
      have ha_eq : (a (k • x, t) : W) = k • (a (x, t) : W) := by
        rw [(a (x, t)).property k]; simp only [a, hπ]
      have hr_eq : r (k • x, t) = r (x, t) := by simp only [r, hπ]
      have hb_eq : (btilde (k • x, t) : W) = k • (btilde (x, t) : W) := by
        dsimp only [btilde]; by_cases hx : x ∈ U₀
        · have hkx : k • x ∈ U₀ := hU₀_inv k hx
          rw [dite_eq_left hkx, dite_eq_left hx, show (⟨k • x, hkx⟩ : U₀) = k • ⟨x, hx⟩ from rfl,
            hbtilde_eq, hr_eq]
          change r (x, t) • ((k • btilde_sph (⟨x, hx⟩, t)).down.val : W) =
            k • (r (x, t) • ((btilde_sph (⟨x, hx⟩, t)).down.val : W))
          rw [congrArg Subtype.val (hactS k (btilde_sph (⟨x, hx⟩, t))),
            (smul_comm (r (x, t)) k _).symm]; rfl
        · have hkx : k • x ∉ U₀ := fun h ↦ hx (by simpa using hU₀_inv k⁻¹ h)
          rw [dite_eq_right hkx, dite_eq_right hx]; simp
      change (a (k • x, t) : W) + (btilde (k • x, t) : W) =
        k • ((a (x, t) : W) + (btilde (x, t) : W))
      rw [smul_add, ha_eq, hb_eq]
    · intro x t
      obtain ⟨w, hw⟩ := Quotient.exists_rep (F₀ (πX₀ x, t)); rw [← hw]
      have ha_w : (a (x, t) : W) = (W_fix.orthogonalProjectionOnto (w : W) : W) := by
        dsimp only [a]; rw [← hw, decomp.fixedProj_mk]
      have hr_w : r (x, t) = ‖W_perp.orthogonalProjectionOnto (w : W)‖ := by
        dsimp only [r]; rw [← hw, decomp.radialNorm_mk]
      by_cases hx : x ∈ U₀
      · have hpos_w : 0 < decomp.radialNorm (πB w) := by
          have h : 0 < decomp.radialNorm (F₀ (πX₀ x, t)) := hrad_pos (πU₀ ⟨x, hx⟩) t
          rwa [← hw] at h
        have hne_w : ‖W_perp.orthogonalProjectionOnto (w : W)‖ ≠ 0 :=
          (decomp.radialNorm_mk w ▸ hpos_w).ne'
        let u_w : Metric.sphere (0 : W_perp) 1 :=
          ⟨‖W_perp.orthogonalProjectionOnto (w : W)‖⁻¹ • W_perp.orthogonalProjectionOnto (w : W),
            PaperLib.Manifold.inv_norm_smul_mem_sphere hne_w⟩
        have hlift_sph : πSu (btilde_sph (⟨x, hx⟩, t)) = πSu (ULift.up u_w) := by
          dsimp only [πSu]; rw [hbtilde_lift]; dsimp only [F_hat]
          rw [show (⟨F₀ (ιU₀ (πU₀ ⟨x, hx⟩), t), hrad_pos (πU₀ ⟨x, hx⟩) t⟩ :
            {q // 0 < decomp.radialNorm q}) = ⟨πB w, hpos_w⟩ from Subtype.ext hw.symm,
            decomp.unitDir_mk]; rfl
        obtain ⟨k, hk⟩ := Quotient.exact hlift_sph
        refine Quotient.sound ⟨k, Subtype.ext ?_⟩
        have hk_val : k • (u_w.val : W) = ((btilde_sph (⟨x, hx⟩, t)).down.val : W) := by
          have h := congrArg (fun a : Su ↦ (a.down.val : W)) hk
          rwa [congrArg Subtype.val (hactS k (ULift.up u_w))] at h
        have hb_w : (btilde (x, t) : W) = k • (W_perp.orthogonalProjectionOnto (w : W) : W) := by
          dsimp only [btilde]; rw [dite_eq_left hx]
          change r (x, t) • ((btilde_sph (⟨x, hx⟩, t)).down.val : W) = _
          rw [← hk_val, smul_comm, hr_w]
          change k • (‖W_perp.orthogonalProjectionOnto (w : W)‖ •
            (‖W_perp.orthogonalProjectionOnto (w : W)‖⁻¹ •
              (W_perp.orthogonalProjectionOnto (w : W) : W))) = _
          rw [smul_smul, mul_inv_cancel₀ hne_w, one_smul]
        change k • (w : W) = (a (x, t) : W) + (btilde (x, t) : W)
        conv_lhs => rw [← hproj_add (w : W)]
        rw [smul_add, (W_fix.orthogonalProjectionOnto (w : W)).property k, ha_w, hb_w]
      · have hr0 : r (x, t) = 0 :=
          (hr_zero_iff x t).mpr (le_antisymm (not_lt.mp hx) (decomp.radialNorm_nonneg _))
        rw [hr_w, norm_eq_zero] at hr0
        have hweq : wtilde (x, t) = w := Subtype.ext (by
          change (a (x, t) : W) + (btilde (x, t) : W) = (w : W)
          rw [ha_w, show (btilde (x, t) : W) = 0 by dsimp only [btilde]; rw [dite_eq_right hx]; rfl,
            add_zero]
          have hsum := hproj_add (w : W)
          rwa [congrArg Subtype.val hr0, ZeroMemClass.coe_zero, add_zero] at hsum)
        rw [hweq]
    · intro x hconst t
      rw [← hwtilde_zero x]; apply Subtype.ext
      have ha_eq : (a (x, t) : W) = (a (x, 0) : W) := by dsimp only [a, πX₀]; rw [hconst t]
      have hr_eq : r (x, t) = r (x, 0) := by dsimp only [r, πX₀]; rw [hconst t]
      have hb_eq : (btilde (x, t) : W) = (btilde (x, 0) : W) := by
        dsimp only [btilde]; split_ifs with hx
        · have hFc : ∀ s : unitInterval, F_hat (πU₀ ⟨x, hx⟩, s) = F_hat (πU₀ ⟨x, hx⟩, 0) :=
            fun s ↦ by dsimp only [F_hat, ιU₀, πU₀, πX₀]; congr 2; exact Subtype.ext (hconst s)
          rw [hr_eq, hbtilde_stat ⟨x, hx⟩ hFc t, hbtilde_zero]
        · rfl
      change (a (x, t) : W) + (btilde (x, t) : W) = (a (x, 0) : W) + (btilde (x, 0) : W)
      rw [ha_eq, hb_eq]

/-- Pulling back a `G`-orbit-type-preserving homotopy on a slice tube along `B / K ≃ₜ π_M '' V`
preserves `K`-orbit types via local constancy on the connected interval `[0, 1]`. -/
private theorem hasSameOrbitType_sliceBall_of_tube
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d dK : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [MulAction G M]
    (K : Subgroup G) (hK_closed : IsClosed (K : Set G))
    [ChartedSpace (EuclideanSpace ℝ (Fin dK)) K] [LieGroup (𝓡 dK) ∞ K]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (ρ : K →* (W →L[ℝ] W)) (hρ_cont : Continuous ρ)
    (hρ_norm : ∀ (k : K) (w : W), ‖ρ k w‖ = ‖w‖)
    {ε : ℝ} [DistribMulAction K W]
    (hnormW : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖)
    (hsmul_eq : ∀ (k : K) (w : W), k • w = ρ k w)
    (expW : Metric.ball (0 : W) ε → M)
    (htube_iff : ∀ (g : G) (v w : Metric.ball (0 : W) ε),
      g • expW v = expW w ↔ ∃ hg : g ∈ K, ρ ⟨g, hg⟩ (v : W) = (w : W))
    (γ : let _ := PaperLib.Manifold.ballMulAction hnormW ε
      unitInterval → MulAction.orbitRel.Quotient K (Metric.ball (0 : W) ε))
    (hγ_cont : Continuous γ)
    (w₀ : Metric.ball (0 : W) ε) (hγ0 : γ 0 = Quotient.mk _ w₀)
    (hγ_Gorb : ∀ (s : unitInterval) (w : Metric.ball (0 : W) ε),
      Quotient.mk _ w = γ s →
      Subgroup.IsConjugate (MulAction.stabilizer G (expW w)) (MulAction.stabilizer G (expW w₀)))
    (t : unitInterval) :
    let _ := PaperLib.Manifold.ballMulAction hnormW ε
    HasSameOrbitType K (γ t) (γ 0) := by
  classical
  let B := Metric.ball (0 : W) ε
  let _ : MulAction K B := PaperLib.Manifold.ballMulAction hnormW ε
  have hG_lie : TopologicalGroup.IsFiniteDimRealLieGroup G :=
    ⟨inferInstance, d, inferInstance, show LieGroup (𝓡 d) ∞ G from inferInstance⟩
  obtain ⟨actB_u, csB_u, hactB_u, hmanB_u, hT2B_u, hscB_u, hsmulB_u⟩ :=
    PaperLib.Manifold.exists_smooth_orthogonal_ball_action.{u, v, 0}
      (dK := dK) (m := Module.finrank ℝ W) rfl (ε := ε) ρ hρ_cont hρ_norm
  let Bu := ULift.{v} B
  let _ := actB_u; let _ := csB_u; have _ := hmanB_u; have _ := hT2B_u
  have _ := hscB_u; have _ := hsmulB_u
  let liftQ : MulAction.orbitRel.Quotient K B → MulAction.orbitRel.Quotient K Bu :=
    Quotient.lift (fun v : B ↦ Quotient.mk (MulAction.orbitRel K Bu) (ULift.up v))
      fun _ v₂ ⟨k, hk⟩ ↦ Quotient.sound ⟨k, ULift.ext (Subtype.ext (by
        rw [hactB_u k (ULift.up v₂), ← hsmul_eq]; exact congrArg Subtype.val hk))⟩
  have hliftQ_cont : Continuous liftQ :=
    continuous_quot_lift _ (continuous_quotient_mk'.comp continuous_uliftUp)
  let A : Set (MulAction.orbitRel.Quotient K Bu) := Set.range (fun s : unitInterval ↦ liftQ (γ s))
  have hA_conn : IsPreconnected A := by
    dsimp only [A]; rw [← Set.image_univ]
    exact isPreconnected_univ.image _ (hliftQ_cont.comp hγ_cont).continuousOn
  have hstab_map : ∀ u : Bu,
      (MulAction.stabilizer K u).map K.subtype = MulAction.stabilizer G (expW u.down) := fun u ↦ by
    ext g; refine ⟨?_, ?_⟩
    · rintro ⟨⟨g, hgK⟩, hgu, rfl⟩
      refine (htube_iff g u.down u.down).mpr ⟨hgK, ?_⟩
      have hval := congrArg (fun a : Bu ↦ (a.down : W)) hgu
      rwa [hactB_u ⟨g, hgK⟩ u] at hval
    · intro hg; obtain ⟨hgK, hρu⟩ := (htube_iff g u.down u.down).mp hg
      exact ⟨⟨g, hgK⟩, ULift.ext (Subtype.ext (by rw [hactB_u ⟨g, hgK⟩ u]; exact hρu)), rfl⟩
  have hA_orb : ∀ u : Bu, Quotient.mk (MulAction.orbitRel K Bu) u ∈ A →
      Subgroup.IsConjugate ((MulAction.stabilizer K u).map K.subtype)
        (MulAction.stabilizer G (expW w₀)) := by
    rintro u ⟨s, hs⟩
    obtain ⟨w, hw⟩ := Quotient.exists_rep (γ s)
    obtain ⟨k, hk⟩ := Quotient.exact (show Quotient.mk (MulAction.orbitRel K Bu) (ULift.up w) =
      Quotient.mk (MulAction.orbitRel K Bu) u by dsimp only at hs; rw [← hw] at hs; exact hs)
    have hku : (k : G) • expW u.down = expW w := by
      have hval := congrArg (fun a : Bu ↦ (a.down : W)) hk
      rw [hactB_u k u] at hval; exact (htube_iff (k : G) u.down w).mpr ⟨k.property, hval⟩
    rw [hstab_map u]
    have hconj_uw : Subgroup.IsConjugate (MulAction.stabilizer G (expW u.down))
        (MulAction.stabilizer G (expW w)) := ⟨(k : G), by
      rw [← hku, MulAction.stabilizer_smul_eq]⟩
    exact Subgroup.isConjugate_trans hconj_uw (hγ_Gorb s w hw)
  obtain ⟨w_t, hw_t⟩ := Quotient.exists_rep (γ t)
  rw [← hw_t, hγ0, hasSameOrbitType_mk_iff]
  have hconj_u := PaperLib.Manifold.isConjugate_stabilizer_of_isPreconnected_slice_orbitType
    (dK := dK) (n := Module.finrank ℝ W) hG_lie hK_closed hA_orb hA_conn
    (w₁ := ULift.up w₀) (w₂ := ULift.up w_t)
    ⟨0, by dsimp only [liftQ]; rw [hγ0]; rfl⟩ ⟨t, by dsimp only [liftQ]; rw [← hw_t]; rfl⟩
  have hstab_u : ∀ v : B, MulAction.stabilizer K (ULift.up v : Bu) = MulAction.stabilizer K v :=
    fun v ↦ by
      ext k; simp only [MulAction.mem_stabilizer_iff]
      refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ ULift.ext (Subtype.ext ?_)⟩
      · have hval := congrArg (fun a : Bu ↦ (a.down : W)) h
        rw [hactB_u k (ULift.up v), ← hsmul_eq] at hval; exact hval
      · rw [hactB_u k (ULift.up v), ← hsmul_eq]; exact congrArg Subtype.val h
  rwa [hstab_u w_t, hstab_u w₀] at hconj_u

/-- Continuous slice projection `V → G ⧸ K` and orbit-space homeomorphism `B / K ≃ₜ π_M '' V`
for an open swept slice tube `sw : G × B → M`. -/
private theorem exists_sliceTube_proj_and_orbitHomeomorph
    {G : Type u} [Group G] [TopologicalSpace G]
    {M : Type v} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]
    (K : Subgroup G)
    {B : Type*} [TopologicalSpace B] [MulAction K B]
    (expW : B → M) (hexp_cont : Continuous expW)
    (hexpW_eq : ∀ (k : K) (v : B), (k : G) • expW v = expW (k • v))
    (sw : G × B → M) (hsw_apply : ∀ p : G × B, sw p = p.1 • expW p.2)
    (hopen_swept : IsOpenMap sw)
    (htube_iff : ∀ (g : G) (v w : B), g • expW v = expW w ↔ ∃ hg : g ∈ K, (⟨g, hg⟩ : K) • v = w) :
    (∃ projV : Set.range sw → G ⧸ K,
      Continuous projV ∧
      ∀ (g : G) (v : B) (h : sw (g, v) ∈ Set.range sw), projV ⟨sw (g, v), h⟩ = (g : G ⧸ K)) ∧
    (∃ ψ : MulAction.orbitRel.Quotient K B ≃ₜ
        (Quotient.mk (MulAction.orbitRel G M) '' Set.range sw),
      ∀ v : B, (ψ (Quotient.mk (MulAction.orbitRel K B) v)).val =
        Quotient.mk (MulAction.orbitRel G M) (expW v)) := by
  classical
  let V : Set M := Set.range sw
  let πM : M → MulAction.orbitRel.Quotient G M := Quotient.mk (MulAction.orbitRel G M)
  let πB : B → MulAction.orbitRel.Quotient K B := Quotient.mk (MulAction.orbitRel K B)
  constructor
  · let sweptToV : G × B → V := fun p ↦ ⟨sw p, ⟨p, rfl⟩⟩
    have hsweptToV_cont : Continuous sweptToV := Continuous.subtype_mk
      (by rw [show sw = fun p : G × B ↦ p.1 • expW p.2 from funext hsw_apply]
          exact continuous_fst.smul (hexp_cont.comp continuous_snd)) _
    have hsweptToV_openQuot : IsOpenQuotientMap sweptToV := by
      refine ⟨fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩, hsweptToV_cont, fun O hO ↦ ?_⟩
      have heq : sweptToV '' O = Subtype.val ⁻¹' (sw '' O) := by
        ext ⟨y, hy⟩; simp only [mem_image, mem_preimage, sweptToV]
        exact ⟨fun ⟨p, hp, hpy⟩ ↦ ⟨p, hp, congrArg Subtype.val hpy⟩,
          fun ⟨p, hp, hpy⟩ ↦ ⟨p, hp, Subtype.ext hpy⟩⟩
      exact heq ▸ (hopen_swept O hO).preimage continuous_subtypeVal
    let projV : V → G ⧸ K := fun y ↦ ((show ∃ p, sw p = y.val from y.property).choose.1 : G ⧸ K)
    have hprojV_swept : ∀ p : G × B, projV (sweptToV p) = (p.1 : G ⧸ K) := fun p ↦ by
      dsimp only [projV]
      set hex : ∃ q, sw q = (sweptToV p).val := (sweptToV p).property
      have hp' : hex.choose.1 • expW hex.choose.2 = p.1 • expW p.2 := by
        have h : sw hex.choose = sw p := hex.choose_spec; rwa [hsw_apply, hsw_apply] at h
      have hmul : (p.1⁻¹ * hex.choose.1) • expW hex.choose.2 = expW p.2 := by
        rw [mul_smul, hp', inv_smul_smul]
      obtain ⟨hmem, _⟩ := (htube_iff (p.1⁻¹ * hex.choose.1) hex.choose.2 p.2).mp hmul
      exact (QuotientGroup.eq.mpr hmem).symm
    have hprojV_cont : Continuous projV := hsweptToV_openQuot.isQuotientMap.continuous_iff.mpr (by
      rw [show projV ∘ sweptToV = fun p : G × B ↦ (p.1 : G ⧸ K) from funext hprojV_swept]
      exact continuous_quotient_mk'.comp continuous_fst)
    exact ⟨projV, hprojV_cont, fun g v _ ↦ hprojV_swept (g, v)⟩
  · let ψFun : MulAction.orbitRel.Quotient K B → (πM '' V) :=
      Quotient.lift (fun v : B ↦ ⟨πM (expW v), expW v, ⟨(1, v), by rw [hsw_apply, one_smul]⟩, rfl⟩)
        fun v₁ v₂ ⟨k, hk⟩ ↦ Subtype.ext (Quotient.sound (s := MulAction.orbitRel G M)
          ⟨(k : G), by dsimp only; rw [hexpW_eq k v₂, show k • v₂ = v₁ from hk]⟩)
    have hψ_cont : Continuous ψFun :=
      continuous_quot_lift _ (Continuous.subtype_mk (continuous_quotient_mk'.comp hexp_cont) _)
    have hψ_bij : Function.Bijective ψFun :=
      ⟨fun q₁ q₂ hq ↦ by
        obtain ⟨v₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨v₂, rfl⟩ := Quotient.exists_rep q₂
        obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val hq)
        obtain ⟨hgK, hkv⟩ := (htube_iff g v₂ v₁).mp hg
        exact Quotient.sound ⟨⟨g, hgK⟩, hkv⟩,
      fun ⟨_, _, ⟨⟨g, v⟩, rfl⟩, rfl⟩ ↦ ⟨πB v, Subtype.ext (by
        change πM (expW v) = πM (sw (g, v)); rw [hsw_apply]
        exact (Quotient.sound (s := MulAction.orbitRel G M) ⟨g, rfl⟩).symm)⟩⟩
    have hψ_open : IsOpenMap ψFun := fun O hO ↦ by
      have hQ_open : IsOpen (πM '' (sw '' (univ ×ˢ (πB ⁻¹' O)))) :=
        MulAction.isOpenQuotientMap_quotientMk.isOpenMap _
          (hopen_swept _ (isOpen_univ.prod (hO.preimage continuous_quotient_mk')))
      have hset : ψFun '' O = Subtype.val ⁻¹' (πM '' (sw '' (univ ×ˢ (πB ⁻¹' O)))) := by
        ext ⟨q, hq⟩; simp only [mem_image, mem_preimage]; refine ⟨?_, ?_⟩
        · rintro ⟨q', hq'O, hqq'⟩; obtain ⟨v, rfl⟩ := Quotient.exists_rep q'
          exact ⟨expW v, ⟨(1, v), ⟨mem_univ _, hq'O⟩, by rw [hsw_apply, one_smul]⟩,
            congrArg Subtype.val hqq'⟩
        · rintro ⟨_, ⟨⟨g, v⟩, ⟨_, hvO⟩, rfl⟩, rfl⟩
          exact ⟨πB v, hvO, Subtype.ext (by
            change πM (expW v) = πM (sw (g, v)); rw [hsw_apply]
            exact (Quotient.sound (s := MulAction.orbitRel G M) ⟨g, rfl⟩).symm)⟩
      rw [hset]
      exact hQ_open.preimage continuous_subtypeVal
    let ψ : MulAction.orbitRel.Quotient K B ≃ₜ (πM '' V) :=
      (Equiv.ofBijective ψFun hψ_bij).toHomeomorphOfIsInducing
        (Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
          ⟨hψ_cont, hψ_bij.1, hψ_open⟩).isInducing
    exact ⟨ψ, fun _ ↦ rfl⟩

/-- Assembles a `G`-equivariant stationary covering homotopy on `X × [0, 1]` from a `K`-equivariant
stationary lift on the slice fiber `X₀ = hEquiv⁻¹(1 K)` via `TwistedProduct G K X₀ ≃ₜ X`. -/
private theorem extend_sliceBall_lift_to_tube
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    {M : Type v} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]
    (K : Subgroup G) (hK_closed : IsClosed (K : Set G))
    {B : Type*} [TopologicalSpace B] [MulAction K B]
    (expW : B → M) (hexp_cont : Continuous expW)
    (hexpW_eq : ∀ (k : K) (v : B), (k : G) • expW v = expW (k • v))
    (sw : G × B → M) (hsw_apply : ∀ p : G × B, sw p = p.1 • expW p.2)
    {X : Type w} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (hEquiv : EquivariantMap G X (G ⧸ K))
    (f₀ : X → M) (hf₀_eq : ∀ (g : G) (x : X), f₀ (g • x) = g • f₀ x)
    (F : MulAction.orbitRel.Quotient G X × unitInterval → MulAction.orbitRel.Quotient G M)
    (ψ : MulAction.orbitRel.Quotient K B ≃ₜ
      (Quotient.mk (MulAction.orbitRel G M) '' Set.range sw))
    (hψ_mk : ∀ v : B, (ψ (Quotient.mk (MulAction.orbitRel K B) v)).val =
      Quotient.mk (MulAction.orbitRel G M) (expW v))
    (w₀ : MulAction.equivMapFiberSubMulAction hEquiv → B)
    (hw₀_exp : ∀ x : MulAction.equivMapFiberSubMulAction hEquiv, expW (w₀ x) = f₀ x.val)
    (F₀ : MulAction.orbitRel.Quotient K (MulAction.equivMapFiberSubMulAction hEquiv) ×
      unitInterval → MulAction.orbitRel.Quotient K B)
    (hF₀_psi : ∀ (x : MulAction.equivMapFiberSubMulAction hEquiv) (t : unitInterval),
      (ψ (F₀ (Quotient.mk (MulAction.orbitRel K _) x, t))).val =
        F (Quotient.mk (MulAction.orbitRel G X) x.val, t))
    (wtilde : MulAction.equivMapFiberSubMulAction hEquiv × unitInterval → B)
    (hwtilde_cont : Continuous wtilde)
    (hwtilde_eq : ∀ (k : K) (x : MulAction.equivMapFiberSubMulAction hEquiv) (t : unitInterval),
      wtilde (k • x, t) = k • wtilde (x, t))
    (hwtilde_zero : ∀ x, wtilde (x, 0) = w₀ x)
    (hwtilde_lift : ∀ (x : MulAction.equivMapFiberSubMulAction hEquiv) (t : unitInterval),
      Quotient.mk (MulAction.orbitRel K B) (wtilde (x, t)) =
        F₀ (Quotient.mk (MulAction.orbitRel K _) x, t))
    (hwtilde_stat : ∀ x,
      (∀ t : unitInterval,
        F₀ (Quotient.mk (MulAction.orbitRel K _) x, t) =
          F₀ (Quotient.mk (MulAction.orbitRel K _) x, 0)) →
      ∀ t : unitInterval, wtilde (x, t) = w₀ x) :
    ∃ Ftilde : X × unitInterval → M,
      Continuous Ftilde ∧
      (∀ (g : G) (x : X) (t : unitInterval), Ftilde (g • x, t) = g • Ftilde (x, t)) ∧
      (∀ x : X, Ftilde (x, 0) = f₀ x) ∧
      (∀ (x : X) (t : unitInterval),
        Quotient.mk (MulAction.orbitRel G M) (Ftilde (x, t)) =
          F (Quotient.mk (MulAction.orbitRel G X) x, t)) ∧
      (∀ (x : X) (t : unitInterval), Ftilde (x, t) ∈ Set.range sw) ∧
      (∀ x : X,
        (∀ t : unitInterval,
          F (Quotient.mk (MulAction.orbitRel G X) x, t) =
            F (Quotient.mk (MulAction.orbitRel G X) x, 0)) →
        ∀ t : unitInterval, Ftilde (x, t) = f₀ x) := by
  let X₀ := MulAction.equivMapFiberSubMulAction hEquiv
  let πX₀ : X₀ → MulAction.orbitRel.Quotient K X₀ := Quotient.mk (MulAction.orbitRel K X₀)
  let e_tw := MulAction.equivariantHomeomorphTwistedProduct hK_closed hEquiv
  let F_tw : MulAction.TwistedProduct G K X₀ × unitInterval → M := fun p ↦
    MulAction.TwistedProduct.lift (fun g x₁ ↦ g • expW (wtilde (x₁, p.2)))
      (fun g₁ g₂ x₁ x₂ ⟨k, hkg, hkx⟩ ↦ by
        dsimp only at hkg hkx
        rw [← hkg, hkx, hwtilde_eq, ← hexpW_eq k (wtilde (x₂, p.2)), mul_smul]) p.1
  have hF_tw_cont : Continuous F_tw := by
    have hq : IsOpenQuotientMap (Prod.map (fun p : G × X₀ ↦
        MulAction.TwistedProduct.mk G K X₀ p.1 p.2) (id : unitInterval → unitInterval)) :=
      (MulAction.TwistedProduct.isOpenQuotientMap_mk G K X₀).prodMap IsOpenQuotientMap.id
    refine hq.isQuotientMap.continuous_iff.mpr ?_
    have hcomp : F_tw ∘ Prod.map (fun p : G × X₀ ↦
          MulAction.TwistedProduct.mk G K X₀ p.1 p.2) id =
        fun p : (G × X₀) × unitInterval ↦ p.1.1 • expW (wtilde (p.1.2, p.2)) := by
      funext ⟨⟨g, x₁⟩, t⟩
      dsimp only [Function.comp_apply, Prod.map_apply, id_eq, F_tw]
      exact MulAction.TwistedProduct.lift_mk _ _ g x₁
    rw [hcomp]
    exact (continuous_fst.comp continuous_fst).smul
      (hexp_cont.comp (hwtilde_cont.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  let Ftilde : X × unitInterval → M := fun p ↦ F_tw (e_tw.symm p.1, p.2)
  have hFtilde_mk : ∀ (g : G) (x₁ : X₀) (t : unitInterval),
      Ftilde (g • x₁.val, t) = g • expW (wtilde (x₁, t)) := fun g x₁ t ↦ by
    have he : e_tw (MulAction.TwistedProduct.mk G K X₀ g x₁) = g • x₁.val :=
      MulAction.equivariantHomeomorphTwistedProduct_apply_mk hK_closed hEquiv g x₁
    dsimp only [Ftilde]
    rw [← he, show e_tw.symm (e_tw (MulAction.TwistedProduct.mk G K X₀ g x₁)) =
      MulAction.TwistedProduct.mk G K X₀ g x₁ from e_tw.toHomeomorph.symm_apply_apply _]
    exact MulAction.TwistedProduct.lift_mk _ _ g x₁
  have hrep : ∀ x : X, ∃ (g : G) (x₁ : X₀), g • x₁.val = x := fun x ↦ by
    obtain ⟨⟨g, x₁⟩, hgx⟩ := MulAction.TwistedProduct.mk_surjective G K X₀ (e_tw.symm x)
    have hgx' : e_tw (MulAction.TwistedProduct.mk G K X₀ g x₁) = x := by
      have h1 := congrArg e_tw hgx
      rwa [show e_tw (e_tw.symm x) = x from e_tw.toHomeomorph.apply_symm_apply x] at h1
    exact ⟨g, x₁,
      (MulAction.equivariantHomeomorphTwistedProduct_apply_mk hK_closed hEquiv g x₁).symm.trans
        hgx'⟩
  refine ⟨Ftilde, hF_tw_cont.comp
    ((e_tw.toHomeomorph.symm.continuous.comp continuous_fst).prodMk continuous_snd),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro g x t; obtain ⟨g₁, x₁, rfl⟩ := hrep x
    rw [← mul_smul, hFtilde_mk, hFtilde_mk, mul_smul]
  · intro x; obtain ⟨g₁, x₁, rfl⟩ := hrep x
    rw [hFtilde_mk, hwtilde_zero, hw₀_exp, hf₀_eq]
  · intro x t; obtain ⟨g₁, x₁, rfl⟩ := hrep x; rw [hFtilde_mk]
    have h1 : Quotient.mk (MulAction.orbitRel G M) (g₁ • expW (wtilde (x₁, t))) =
        Quotient.mk (MulAction.orbitRel G M) (expW (wtilde (x₁, t))) :=
      Quotient.sound (s := MulAction.orbitRel G M) ⟨g₁, rfl⟩
    have h4 : Quotient.mk (MulAction.orbitRel G X) (g₁ • x₁.val) =
        Quotient.mk (MulAction.orbitRel G X) x₁.val := Quotient.sound ⟨g₁, rfl⟩
    rw [h1, ← hψ_mk (wtilde (x₁, t)), hwtilde_lift, hF₀_psi x₁ t, h4]
  · intro x t; obtain ⟨g₁, x₁, rfl⟩ := hrep x; rw [hFtilde_mk]
    exact ⟨(g₁, wtilde (x₁, t)), hsw_apply _⟩
  · intro x hconst t; obtain ⟨g₁, x₁, rfl⟩ := hrep x
    have hF₀_const : ∀ s : unitInterval, F₀ (πX₀ x₁, s) = F₀ (πX₀ x₁, 0) := fun s ↦
      ψ.injective (Subtype.ext (by
        rw [hF₀_psi x₁ s, hF₀_psi x₁ 0]
        have hπ : Quotient.mk (MulAction.orbitRel G X) (g₁ • x₁.val) =
            Quotient.mk (MulAction.orbitRel G X) x₁.val := Quotient.sound ⟨g₁, rfl⟩
        simpa [hπ] using hconst s))
    rw [hFtilde_mk, hwtilde_stat x₁ hF₀_const t, hw₀_exp, hf₀_eq]

/-- Abstract slice-tube lifting lemma independent of the Riemannian bundle and tangent-space
instances, avoiding expensive typeclass unfolding during elaboration. -/
private theorem exists_equivariant_covering_homotopy_of_sliceTube_data
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G] [IsTopologicalGroup G]
    {d dK n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]
    (K : Subgroup G) (hK_closed : IsClosed (K : Set G))
    [ChartedSpace (EuclideanSpace ℝ (Fin dK)) K] [LieGroup (𝓡 dK) ∞ K]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hdimW_le : Module.finrank ℝ W ≤ n)
    (ρ : K →* (W →L[ℝ] W)) (hρ_cont : Continuous ρ)
    (hρ_norm : ∀ (k : K) (w : W), ‖ρ k w‖ = ‖w‖)
    {ε : ℝ} (hε : 0 < ε)
    [DistribMulAction K W] [SMulCommClass ℝ K W] [ContinuousSMul K W]
    (hsmul_eq : ∀ (k : K) (w : W), k • w = ρ k w)
    (expW : Metric.ball (0 : W) ε → M) (hexp_cont : Continuous expW)
    (hexp_leftInv : ∃ logW : M → W, ContinuousOn logW (Set.range expW) ∧
      ∀ v : Metric.ball (0 : W) ε, logW (expW v) = (v : W))
    (sw : G × Metric.ball (0 : W) ε → M) (hsw_apply : ∀ p, sw p = p.1 • expW p.2)
    (hopen_swept : IsOpenMap sw)
    (htube_iff : ∀ (g : G) (v w : Metric.ball (0 : W) ε),
      g • expW v = expW w ↔ ∃ hg : g ∈ K, ρ ⟨g, hg⟩ (v : W) = (w : W))
    (hIH : ∀ (m : ℕ), m < n →
      ∀ (N : Type v) [TopologicalSpace N] [T2Space N] [CompactSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
        [MulAction K N] [ContMDiffSMul (𝓡 dK) (𝓡 m) ∞ K N]
        (Y : Type w) [TopologicalSpace Y] [SecondCountableTopology Y]
        [TopologicalSpace.MetrizableSpace Y] [MulAction K Y] [ContinuousSMul K Y]
        (g₀ : Y → N), Continuous g₀ → (∀ (k : K) (y : Y), g₀ (k • y) = k • g₀ y) →
        ∀ (Hhom : MulAction.orbitRel.Quotient K Y × unitInterval → MulAction.orbitRel.Quotient K N),
        Continuous Hhom →
        (∀ y : Y, Hhom (Quotient.mk (MulAction.orbitRel K Y) y, 0) =
          Quotient.mk (MulAction.orbitRel K N) (g₀ y)) →
        (∀ (q : MulAction.orbitRel.Quotient K Y) (t : unitInterval),
          HasSameOrbitType K (Hhom (q, t)) (Hhom (q, 0))) →
        ∃ Htilde : Y × unitInterval → N,
          Continuous Htilde ∧
          (∀ (k : K) (y : Y) (t : unitInterval), Htilde (k • y, t) = k • Htilde (y, t)) ∧
          (∀ y : Y, Htilde (y, 0) = g₀ y) ∧
          (∀ (y : Y) (t : unitInterval),
            Quotient.mk (MulAction.orbitRel K N) (Htilde (y, t)) =
              Hhom (Quotient.mk (MulAction.orbitRel K Y) y, t)) ∧
          (∀ y : Y,
            (∀ t : unitInterval, Hhom (Quotient.mk (MulAction.orbitRel K Y) y, t) =
              Hhom (Quotient.mk (MulAction.orbitRel K Y) y, 0)) →
            ∀ t : unitInterval, Htilde (y, t) = g₀ y))
    {X : Type w} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace.MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
    (f₀ : X → M) (hf₀_cont : Continuous f₀)
    (hf₀_eq : ∀ (g : G) (x : X), f₀ (g • x) = g • f₀ x)
    (hf₀_range : ∀ x : X, f₀ x ∈ Set.range sw)
    (F : MulAction.orbitRel.Quotient G X × unitInterval → MulAction.orbitRel.Quotient G M)
    (hF_cont : Continuous F)
    (hF_zero : ∀ x : X,
      F (Quotient.mk (MulAction.orbitRel G X) x, 0) =
        Quotient.mk (MulAction.orbitRel G M) (f₀ x))
    (hF_orbit : ∀ (q : MulAction.orbitRel.Quotient G X) (t : unitInterval),
      HasSameOrbitType G (F (q, t)) (F (q, 0)))
    (hF_range : ∀ (q : MulAction.orbitRel.Quotient G X) (t : unitInterval),
      F (q, t) ∈ Quotient.mk (MulAction.orbitRel G M) '' Set.range sw) :
    ∃ Ftilde : X × unitInterval → M,
      Continuous Ftilde ∧
      (∀ (g : G) (x : X) (t : unitInterval), Ftilde (g • x, t) = g • Ftilde (x, t)) ∧
      (∀ x : X, Ftilde (x, 0) = f₀ x) ∧
      (∀ (x : X) (t : unitInterval),
        Quotient.mk (MulAction.orbitRel G M) (Ftilde (x, t)) =
          F (Quotient.mk (MulAction.orbitRel G X) x, t)) ∧
      (∀ (x : X) (t : unitInterval), Ftilde (x, t) ∈ Set.range sw) ∧
      (∀ x : X,
        (∀ t : unitInterval,
          F (Quotient.mk (MulAction.orbitRel G X) x, t) =
            F (Quotient.mk (MulAction.orbitRel G X) x, 0)) →
        ∀ t : unitInterval, Ftilde (x, t) = f₀ x) := by
  classical
  have hnormW : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖ := fun k w ↦ by rw [hsmul_eq, hρ_norm]
  let B := Metric.ball (0 : W) ε
  let _ : MulAction K B := PaperLib.Manifold.ballMulAction hnormW ε
  have _ : ContinuousSMul K B :=
    ⟨Continuous.subtype_mk (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)) _⟩
  obtain ⟨logW, hlogW_cont, hlogW_left⟩ := hexp_leftInv
  have hexpW_inj : Function.Injective expW := fun v₁ v₂ h ↦
    Subtype.ext (by rw [← hlogW_left v₁, ← hlogW_left v₂, h])
  have hexpW_eq : ∀ (k : K) (v : B), (k : G) • expW v = expW (k • v) := fun k v ↦
    (htube_iff (k : G) v (k • v)).mpr ⟨k.property, (hsmul_eq k (v : W)).symm⟩
  have htube_ball_iff : ∀ (g : G) (v w : B),
      g • expW v = expW w ↔ ∃ hg : g ∈ K, (⟨g, hg⟩ : K) • v = w := fun g v w ↦
    (htube_iff g v w).trans
      ⟨fun ⟨hg, h⟩ ↦ ⟨hg, Subtype.ext (by rw [← h]; exact hsmul_eq ⟨g, hg⟩ (v : W))⟩,
       fun ⟨hg, h⟩ ↦ ⟨hg, by rw [← hsmul_eq ⟨g, hg⟩ (v : W)]; exact congrArg Subtype.val h⟩⟩
  obtain ⟨⟨projV, hprojV_cont, hprojV_apply⟩, ⟨ψ, hψ_mk⟩⟩ :=
    exists_sliceTube_proj_and_orbitHomeomorph K expW hexp_cont hexpW_eq sw hsw_apply
      hopen_swept htube_ball_iff
  let hEquiv : EquivariantMap G X (G ⧸ K) :=
    { toFun := fun x ↦ projV ⟨f₀ x, hf₀_range x⟩
      continuous_toFun := hprojV_cont.comp (Continuous.subtype_mk hf₀_cont _)
      map_smul' := fun g x ↦ by
        obtain ⟨⟨g₁, v₁⟩, hv₁⟩ := hf₀_range x
        have hx : (⟨f₀ x, hf₀_range x⟩ : Set.range sw) =
            ⟨sw (g₁, v₁), Set.mem_range_self (g₁, v₁)⟩ := Subtype.ext hv₁.symm
        have hgx : (⟨f₀ (g • x), hf₀_range (g • x)⟩ : Set.range sw) =
            ⟨sw (g * g₁, v₁), Set.mem_range_self (g * g₁, v₁)⟩ := Subtype.ext (by
          change f₀ (g • x) = sw (g * g₁, v₁)
          rw [hf₀_eq, ← hv₁, hsw_apply, hsw_apply, mul_smul])
        change projV ⟨f₀ (g • x), hf₀_range (g • x)⟩ = g • projV ⟨f₀ x, hf₀_range x⟩
        rw [hx, hgx, hprojV_apply, hprojV_apply]; rfl }
  let X₀ := MulAction.equivMapFiberSubMulAction hEquiv
  have hX₀_mem_slice : ∀ x : X₀, f₀ x.val ∈ Set.range expW := fun x ↦ by
    obtain ⟨⟨g, v⟩, hv⟩ := hf₀_range x.val
    have h1 : (g : G ⧸ K) = ((1 : G) : G ⧸ K) := by
      have hx_mem : projV ⟨f₀ x.val, hf₀_range x.val⟩ = ((1 : G) : G ⧸ K) :=
        (MulAction.mem_equivMapFiberSubMulAction_iff hEquiv).mp x.property
      have hxV : (⟨f₀ x.val, hf₀_range x.val⟩ : Set.range sw) =
          ⟨sw (g, v), Set.mem_range_self (g, v)⟩ := Subtype.ext hv.symm
      rw [hxV, hprojV_apply] at hx_mem
      exact hx_mem
    have hgK : g ∈ K := by simpa using K.inv_mem (QuotientGroup.eq.mp h1)
    exact ⟨(⟨g, hgK⟩ : K) • v, by rw [← hexpW_eq ⟨g, hgK⟩ v, ← hv, hsw_apply]⟩
  have _ : ContinuousSMul K X₀ := ⟨Continuous.subtype_mk
    ((continuous_subtypeVal.comp continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd)) _⟩
  have _ : SecondCountableTopology X₀ := Topology.IsInducing.subtypeVal.secondCountableTopology
  let πM : M → MulAction.orbitRel.Quotient G M := Quotient.mk (MulAction.orbitRel G M)
  let πX : X → MulAction.orbitRel.Quotient G X := Quotient.mk (MulAction.orbitRel G X)
  let πB : B → MulAction.orbitRel.Quotient K B := Quotient.mk (MulAction.orbitRel K B)
  let πX₀ : X₀ → MulAction.orbitRel.Quotient K X₀ := Quotient.mk (MulAction.orbitRel K X₀)
  let w₀ : X₀ → B := fun x ↦ (hX₀_mem_slice x).choose
  have hw₀_exp : ∀ x : X₀, expW (w₀ x) = f₀ x.val := fun x ↦ (hX₀_mem_slice x).choose_spec
  have hw₀_cont : Continuous w₀ := by
    have hval : (fun x : X₀ ↦ (w₀ x : W)) = fun x : X₀ ↦ logW (f₀ x.val) :=
      funext fun x ↦ by rw [← hw₀_exp x, hlogW_left]
    exact Continuous.subtype_mk (hval ▸ hlogW_cont.comp_continuous
      (hf₀_cont.comp continuous_subtypeVal) fun x ↦ ⟨w₀ x, hw₀_exp x⟩) _
  have hw₀_eq : ∀ (k : K) (x : X₀), w₀ (k • x) = k • w₀ x := fun k x ↦
    hexpW_inj (by rw [hw₀_exp, ← hexpW_eq k (w₀ x), hw₀_exp]; exact hf₀_eq (k : G) x.val)
  let ιX₀ : MulAction.orbitRel.Quotient K X₀ → MulAction.orbitRel.Quotient G X :=
    Quotient.lift (fun x : X₀ ↦ πX x.val) fun _ _ ⟨k, hk⟩ ↦
      Quotient.sound ⟨(k : G), congrArg Subtype.val hk⟩
  have hιX₀_cont : Continuous ιX₀ :=
    continuous_quot_lift _ (continuous_quotient_mk'.comp continuous_subtypeVal)
  let F₀ : MulAction.orbitRel.Quotient K X₀ × unitInterval → MulAction.orbitRel.Quotient K B :=
    fun p ↦ ψ.symm ⟨F (ιX₀ p.1, p.2), hF_range (ιX₀ p.1) p.2⟩
  have hF₀_cont : Continuous F₀ := ψ.symm.continuous.comp
    (Continuous.subtype_mk (hF_cont.comp ((hιX₀_cont.comp continuous_fst).prodMk continuous_snd)) _)
  have hF₀_psi : ∀ (x : X₀) (t : unitInterval), (ψ (F₀ (πX₀ x, t))).val = F (πX x.val, t) :=
    fun x t ↦ by dsimp only [F₀]; rw [ψ.apply_symm_apply]; rfl
  have hF₀_zero : ∀ x : X₀, F₀ (πX₀ x, 0) = πB (w₀ x) := fun x ↦ ψ.injective (by
    apply Subtype.ext; rw [hF₀_psi, hψ_mk, hF_zero, hw₀_exp])
  have hF₀_orbit : ∀ (q : MulAction.orbitRel.Quotient K X₀) (t : unitInterval),
      HasSameOrbitType K (F₀ (q, t)) (F₀ (q, 0)) := fun q t ↦ by
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q
    refine hasSameOrbitType_sliceBall_of_tube (d := d) (dK := dK) K hK_closed ρ hρ_cont hρ_norm
      hnormW hsmul_eq expW htube_iff (fun s ↦ F₀ (πX₀ x₁, s))
      (hF₀_cont.comp (continuous_const.prodMk continuous_id)) (w₀ x₁) (hF₀_zero x₁) (fun s w hw ↦ by
        have hF_s : πM (expW w) = F (πX x₁.val, s) := by
          have h1 := hF₀_psi x₁ s; rwa [← hw, hψ_mk] at h1
        rw [hw₀_exp x₁]
        exact hF_orbit (πX x₁.val) s (expW w) (f₀ x₁.val) hF_s (hF_zero x₁.val).symm) t
  obtain ⟨wtilde, hwtilde_cont, hwtilde_eq, hwtilde_zero, hwtilde_lift, hwtilde_stat⟩ :=
    exists_orthogonal_ball_covering_homotopy (dK := dK) (n := n) hdimW_le ρ hρ_cont hε
      hsmul_eq hIH hnormW w₀ hw₀_cont hw₀_eq F₀ hF₀_cont hF₀_zero hF₀_orbit
  exact extend_sliceBall_lift_to_tube K hK_closed expW hexp_cont hexpW_eq sw hsw_apply hEquiv
    f₀ hf₀_eq F ψ hψ_mk w₀ hw₀_exp F₀ hF₀_psi wtilde hwtilde_cont hwtilde_eq hwtilde_zero
    hwtilde_lift hwtilde_stat

end SliceTubeHelpers

/-! ### 3. Local stationary equivariant covering homotopy inside a slice tube -/

section SliceTubeLift

/-- **Stationary equivariant covering homotopy inside a single Riemannian slice tube**
(`lem:ech-slice-tube-lift`). Given the global covering homotopy theorem for compact smooth
manifolds of dimension strictly less than `n`, any orbit-type-preserving homotopy taking values
inside a single swept Riemannian slice tube `G • exp_{x₀}(B_ε(W))` admits a continuous
`G`-equivariant stationary lift. -/
theorem exists_equivariant_covering_homotopy_sliceTube
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [Bundle.RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 n) y)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : M ↦ TangentSpace (𝓡 n) y)]
    [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M]
    (hinv : ∀ (a : G) (y : M) (v w : TangentSpace (𝓡 n) y),
      inner ℝ (((mfderiv (𝓡 n) (𝓡 n) (fun x : M ↦ a • x) y) v))
        (((mfderiv (𝓡 n) (𝓡 n) (fun x : M ↦ a • x) y) w)) = inner ℝ v w)
    (x₀ : M) {ε : ℝ} (hε : 0 < ε)
    (hnormDom : TauCeti.Manifold.IsNormalDomain (𝓡 n) M x₀ (Metric.ball 0 ε))
    (hopen_swept : IsOpenMap (_root_.Manifold.sweptExpSliceMap (𝓡 d) (𝓡 n) G x₀ ε))
    (hexp_cont : Continuous fun v : Metric.ball
        (0 : (_root_.Manifold.orbitTangentSubspace (𝓡 d) (𝓡 n) G x₀)ᗮ) ε ↦
      TauCeti.Manifold.riemannianExp (𝓡 n) M x₀
        ((v : (_root_.Manifold.orbitTangentSubspace (𝓡 d) (𝓡 n) G x₀)ᗮ) : TangentSpace (𝓡 n) x₀))
    (htube_iff : ∀ (g : G)
      (v w : Metric.ball (0 : (_root_.Manifold.orbitTangentSubspace (𝓡 d) (𝓡 n) G x₀)ᗮ) ε),
      g • TauCeti.Manifold.riemannianExp (𝓡 n) M x₀
          ((v : (_root_.Manifold.orbitTangentSubspace (𝓡 d) (𝓡 n) G x₀)ᗮ) :
            TangentSpace (𝓡 n) x₀) =
        TauCeti.Manifold.riemannianExp (𝓡 n) M x₀
          ((w : (_root_.Manifold.orbitTangentSubspace (𝓡 d) (𝓡 n) G x₀)ᗮ) :
            TangentSpace (𝓡 n) x₀) ↔
        ∃ hg : g ∈ MulAction.stabilizer G x₀,
          (_root_.Manifold.orthogonalSubrepresentation (𝓡 d) (𝓡 n) G x₀ hinv ⟨g, hg⟩)
            (v : (_root_.Manifold.orbitTangentSubspace (𝓡 d) (𝓡 n) G x₀)ᗮ) =
          (w : (_root_.Manifold.orbitTangentSubspace (𝓡 d) (𝓡 n) G x₀)ᗮ))
    (hIH : ∀ (m : ℕ), m < n →
      ∀ (H : Type u) [Group H] [TopologicalSpace H] [T2Space H] [CompactSpace H]
        (dH : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin dH)) H] [LieGroup (𝓡 dH) ∞ H]
        (N : Type v) [TopologicalSpace N] [T2Space N] [CompactSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
        [MulAction H N] [ContMDiffSMul (𝓡 dH) (𝓡 m) ∞ H N]
        (Y : Type w) [TopologicalSpace Y] [SecondCountableTopology Y]
        [TopologicalSpace.MetrizableSpace Y] [MulAction H Y] [ContinuousSMul H Y]
        (g₀ : Y → N), Continuous g₀ → (∀ (h : H) (y : Y), g₀ (h • y) = h • g₀ y) →
        ∀ (Hhom : MulAction.orbitRel.Quotient H Y × unitInterval → MulAction.orbitRel.Quotient H N),
        Continuous Hhom →
        (∀ y : Y, Hhom (Quotient.mk (MulAction.orbitRel H Y) y, 0) =
          Quotient.mk (MulAction.orbitRel H N) (g₀ y)) →
        (∀ (q : MulAction.orbitRel.Quotient H Y) (t : unitInterval),
          HasSameOrbitType H (Hhom (q, t)) (Hhom (q, 0))) →
        ∃ Htilde : Y × unitInterval → N,
          Continuous Htilde ∧
          (∀ (h : H) (y : Y) (t : unitInterval), Htilde (h • y, t) = h • Htilde (y, t)) ∧
          (∀ y : Y, Htilde (y, 0) = g₀ y) ∧
          (∀ (y : Y) (t : unitInterval),
            Quotient.mk (MulAction.orbitRel H N) (Htilde (y, t)) =
              Hhom (Quotient.mk (MulAction.orbitRel H Y) y, t)) ∧
          (∀ y : Y,
            (∀ t : unitInterval, Hhom (Quotient.mk (MulAction.orbitRel H Y) y, t) =
              Hhom (Quotient.mk (MulAction.orbitRel H Y) y, 0)) →
            ∀ t : unitInterval, Htilde (y, t) = g₀ y))
    {X : Type w} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace.MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
    (f₀ : X → M) (hf₀_cont : Continuous f₀)
    (hf₀_eq : ∀ (g : G) (x : X), f₀ (g • x) = g • f₀ x)
    (hf₀_range : ∀ x : X,
      f₀ x ∈ Set.range (_root_.Manifold.sweptExpSliceMap (𝓡 d) (𝓡 n) G x₀ ε))
    (F : MulAction.orbitRel.Quotient G X × unitInterval → MulAction.orbitRel.Quotient G M)
    (hF_cont : Continuous F)
    (hF_zero : ∀ x : X,
      F (Quotient.mk (MulAction.orbitRel G X) x, 0) =
        Quotient.mk (MulAction.orbitRel G M) (f₀ x))
    (hF_orbit : ∀ (q : MulAction.orbitRel.Quotient G X) (t : unitInterval),
      HasSameOrbitType G (F (q, t)) (F (q, 0)))
    (hF_range : ∀ (q : MulAction.orbitRel.Quotient G X) (t : unitInterval),
      F (q, t) ∈ Quotient.mk (MulAction.orbitRel G M) ''
        Set.range (_root_.Manifold.sweptExpSliceMap (𝓡 d) (𝓡 n) G x₀ ε)) :
    ∃ Ftilde : X × unitInterval → M,
      Continuous Ftilde ∧
      (∀ (g : G) (x : X) (t : unitInterval), Ftilde (g • x, t) = g • Ftilde (x, t)) ∧
      (∀ x : X, Ftilde (x, 0) = f₀ x) ∧
      (∀ (x : X) (t : unitInterval),
        Quotient.mk (MulAction.orbitRel G M) (Ftilde (x, t)) =
          F (Quotient.mk (MulAction.orbitRel G X) x, t)) ∧
      (∀ (x : X) (t : unitInterval),
        Ftilde (x, t) ∈ Set.range (_root_.Manifold.sweptExpSliceMap (𝓡 d) (𝓡 n) G x₀ ε)) ∧
      (∀ x : X,
        (∀ t : unitInterval,
          F (Quotient.mk (MulAction.orbitRel G X) x, t) =
            F (Quotient.mk (MulAction.orbitRel G X) x, 0)) →
        ∀ t : unitInterval, Ftilde (x, t) = f₀ x) := by
  have _ : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := 𝓡 d) (I' := 𝓡 n) ∞
  have _ : IsTopologicalGroup G :=
    { continuous_mul := (contMDiff_mul (I := 𝓡 d) (n := ∞)).continuous
      continuous_inv := (contMDiff_inv (I := 𝓡 d) (n := ∞)).continuous }
  let K : Subgroup G := MulAction.stabilizer G x₀
  let W := (_root_.Manifold.orbitTangentSubspace (𝓡 d) (𝓡 n) G x₀)ᗮ
  let ρ : K →* (W →L[ℝ] W) :=
    (_root_.Manifold.orthogonalSubrepresentation (𝓡 d) (𝓡 n) G x₀ hinv).toMonoidHom
  have hρ_cont : Continuous ρ :=
    _root_.Manifold.continuous_orthogonalSubrepresentation (𝓡 d) (𝓡 n) G x₀ hinv
  have hρ_norm : ∀ (k : K) (w : W), ‖ρ k w‖ = ‖w‖ :=
    _root_.Manifold.norm_orthogonalSubrepresentation_apply (𝓡 d) (𝓡 n) G x₀ hinv
  have hK_closed : IsClosed (K : Set G) := by
    rw [show (K : Set G) =
      (fun g : G ↦ g • x₀) ⁻¹' {x₀} by ext g; exact MulAction.mem_stabilizer_iff]
    exact isClosed_singleton.preimage (continuous_id.smul continuous_const)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  obtain ⟨dK, csK, hLieK, _⟩ := PaperLib.Manifold.exists_smooth_closedSubgroup (d := d) K hK_closed
  let _ := csK; have _ : LieGroup (𝓡 dK) ∞ K := hLieK
  let actW : DistribMulAction K W :=
    { smul := fun k w ↦ ρ k w
      one_smul := fun w ↦ by change ρ 1 w = w; simp
      mul_smul := fun k₁ k₂ w ↦ by change ρ (k₁ * k₂) w = ρ k₁ (ρ k₂ w); simp
      smul_zero := fun k ↦ map_zero (ρ k)
      smul_add := fun k u v ↦ map_add (ρ k) u v }
  let _ := actW
  have _ : SMulCommClass ℝ K W := ⟨fun r k w ↦ (map_smul (ρ k) r w).symm⟩
  have _ : ContinuousSMul K W := ⟨(hρ_cont.comp continuous_fst).clm_apply continuous_snd⟩
  let expW : Metric.ball (0 : W) ε → M := fun v ↦
    TauCeti.Manifold.riemannianExp (𝓡 n) M x₀ ((v : W) : TangentSpace (𝓡 n) x₀)
  have hmem_tan : ∀ v : Metric.ball (0 : W) ε,
      ((v : W) : TangentSpace (𝓡 n) x₀) ∈ Metric.ball (0 : TangentSpace (𝓡 n) x₀) ε :=
    fun v ↦ Metric.mem_ball.mpr (by rw [dist_zero_right]; exact mem_ball_zero_iff.mp v.property)
  have hexp_leftInv : ∃ logW : M → W, ContinuousOn logW (Set.range expW) ∧
      ∀ v : Metric.ball (0 : W) ε, logW (expW v) = (v : W) :=
    ⟨fun y ↦ W.orthogonalProjectionOnto
        (TauCeti.Manifold.riemannianLog (𝓡 n) M x₀ (Metric.ball 0 ε) y),
      W.orthogonalProjectionOnto.continuous.comp_continuousOn
        (hnormDom.continuousOn_riemannianLog.mono (by
          rintro _ ⟨v, rfl⟩; exact ⟨_, hmem_tan v, rfl⟩)),
      fun v ↦ by
        dsimp only [expW]
        rw [hnormDom.riemannianLog_riemannianExp (hmem_tan v)]
        exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (v : W)⟩
  have hdimW_le : Module.finrank ℝ W ≤ n :=
    (Submodule.finrank_le W).trans (le_of_eq finrank_euclideanSpace_fin)
  exact exists_equivariant_covering_homotopy_of_sliceTube_data (d := d) (dK := dK) (n := n)
    K hK_closed hdimW_le ρ hρ_cont hρ_norm hε (fun _ _ ↦ rfl) expW hexp_cont hexp_leftInv
    (_root_.Manifold.sweptExpSliceMap (𝓡 d) (𝓡 n) G x₀ ε)
    (_root_.Manifold.sweptExpSliceMap_apply (𝓡 d) (𝓡 n) G x₀ ε)
    hopen_swept htube_iff
    (fun m hm N _ _ _ _ _ _ _ Y _ _ _ _ _ g₀ hg₀ hg₀_eq Hh hHh hHh0 hHho ↦
      hIH m hm K dK N Y g₀ hg₀ hg₀_eq Hh hHh hHh0 hHho)
    f₀ hf₀_cont hf₀_eq hf₀_range F hF_cont hF_zero hF_orbit hF_range

end SliceTubeLift

end PaperLib.Topology
