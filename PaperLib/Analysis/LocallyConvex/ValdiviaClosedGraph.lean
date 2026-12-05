module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_2.BanachDiskPermanence
public import PaperLib.Analysis.LocallyConvex.QuasiLB

import PaperLib.Topology.Baire.PseudocompleteProducts
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Valdivia's Closed Graph Theorem, Quasi-(LB) Permanence, and Baire Strictly Barrelled Spaces

This module formalizes Valdivia's closed graph theorem for quasi-(LB) targets (`[QLB, 5.11]`,
`[QLB, 6.1.5]`), permanence of quasi-(LB) spaces under fast closed subspaces and continuous
linear surjections (`[QLB, 3.1]`), Restrepo's quotient graph equivalence (`[Rest, Lemma 3]`),
the implication from strictly barrelled spaces to barrelled spaces, Valdivia's theorem that
every Baire real topological vector space is strictly barrelled (`[QLB, 6.17]`), and the Baire
property for arbitrary products of complete metric spaces.

## Main declarations

- `isBanachDisk_preimage_submodule`, `QuasiLBWeb.comapSubmodule`, `QuasiLBWeb.comapSubmodule_sets`,
  `QuasiLBWeb.comapSubmodule_strandSet`, `IsQuasiLB.of_isFastClosed`: restriction of Banach
  disks and quasi-(LB) representations to fast closed linear subspaces.
- `QuasiLBWeb.mapQuotient`, `QuasiLBWeb.mapQuotient_sets`,
  `IsQuasiLB.of_continuousLinearSurjection`: pushforward of a quasi-(LB) representation along a
  continuous linear surjection onto a real TVS (`[QLB, 3.1]`).
- `HasPreimageStrandNhds`, `hasPreimageStrandNhds_iff`, `HasImageStrandNhds`,
  `hasImageStrandNhds_iff`: strand-neighborhood conditions for linear maps.
- `valdivia_interior_closure_preimage_strandSet_nonempty`, `valdivia_preimage_strandSet_mem_nhds`,
  `valdivia_interior_closure_preimage_strandSet_subset`, `valdivia_closed_graph_theorem`:
  Valdivia's closed graph theorem (`[QLB, 5.11, 6.1.5]`).
- `restrepo_isClosed_graph_liftQ_iff`: Restrepo's quotient graph lemma (`[Rest, Lemma 3]`).
- `BarrelledSpace.of_strictlyBarrelledSpace`, `StrictlyBarrelledSpace.of_baireSpace`,
  `BaireSpace.pi_of_completeMetric`, `baireSpace_pi_real`: barrelledness of strictly barrelled
  spaces, Baire strict barrelledness (`[QLB, 6.17]`), and Baire products of complete metric
  spaces.
-/

public section

open Bornology Filter Function Set Topology
open scoped BigOperators Pointwise
open PaperLib

section QuasiLBPermanence

private lemma isBoundedDisk_preimage_submodule {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (H : Submodule ℝ F) {B : Set F} (hB : IsBoundedDisk B) :
    IsBoundedDisk {x : H | (x : F) ∈ B} := by
  refine ⟨hB.zero_mem, hB.balanced.mulActionHom_preimage H.subtype.toMulActionHom,
    hB.convex.linear_preimage H.subtype, fun U hU ↦ ?_⟩
  rw [nhds_induced, Filter.mem_comap] at hU
  rcases hU with ⟨V, hV, hVU⟩
  rcases (hB.isVonNBounded hV).exists_pos with ⟨r, _, hrV⟩
  refine Absorbs.of_norm ⟨max r 1, fun a ha x hx ↦ ?_⟩
  have hane : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ((le_max_right r 1).trans ha))
  rcases hrV a ((le_max_left r 1).trans ha) hx with ⟨v, hvV, hxv⟩
  have hv_mem : v ∈ H := by
    have hmem : a⁻¹ • (x : F) ∈ H := H.smul_mem a⁻¹ x.2
    change a • v = (x : F) at hxv
    rwa [← hxv, inv_smul_smul₀ hane] at hmem
  exact ⟨⟨v, hv_mem⟩, hVU hvV, Subtype.ext hxv⟩

private lemma exists_pos_mem_smul_of_isBoundedDisk {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {B : Set F} (hB : IsBoundedDisk B) {w : F}
    (hw : w ∈ Submodule.span ℝ B) : ∃ R : ℝ, 0 < R ∧ w ∈ R • B := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, ⟨x, hx, one_smul ℝ x⟩⟩
  | zero => exact ⟨1, one_pos, ⟨0, hB.zero_mem, smul_zero (1 : ℝ)⟩⟩
  | add _ _ _ _ ihx ihy =>
    rcases ihx with ⟨R₁, hR₁, hxB⟩
    rcases ihy with ⟨R₂, hR₂, hyB⟩
    exact ⟨R₁ + R₂, add_pos hR₁ hR₂, hB.convex.add_smul hR₁.le hR₂.le ▸ add_mem_add hxB hyB⟩
  | smul a _ _ ihx =>
    rcases ihx with ⟨R, hR, z, hz, rfl⟩
    refine ⟨(|a| + 1) * R, mul_pos (by positivity) hR, hB.balanced.smul_mono ?_
      ⟨z, hz, mul_smul a R z⟩⟩
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hR, abs_of_pos (by positivity : 0 < |a| + 1)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hR.le

private lemma mem_span_preimage_submodule_of_mem_span {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {B : Set F} (hB : IsBoundedDisk B) {H : Submodule ℝ F} {w : F}
    (hwB : w ∈ Submodule.span ℝ B) (hwH : w ∈ H) :
    (⟨w, hwH⟩ : H) ∈ Submodule.span ℝ {x : H | (x : F) ∈ B} := by
  rcases exists_pos_mem_smul_of_isBoundedDisk hB hwB with ⟨R, hR, b, hbB, hwb⟩
  have hbH : b ∈ H := by
    have hmem : R⁻¹ • w ∈ H := H.smul_mem R⁻¹ hwH
    rwa [← hwb, inv_smul_smul₀ hR.ne'] at hmem
  rw [show (⟨w, hwH⟩ : H) = R • (⟨b, hbH⟩ : H) from Subtype.ext hwb.symm]
  exact (Submodule.span ℝ _).smul_mem R (Submodule.subset_span hbB)

/-- If `H` is a fast closed linear subspace of `F` and `B` is a Banach disk in `F`, then
`{x : H | (x : F) ∈ B}` is a Banach disk in `H`. -/
theorem isBanachDisk_preimage_submodule {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {H : Submodule ℝ F} (hH : IsFastClosed H) {B : Set F}
    (hB : IsBanachDisk B) : IsBanachDisk {x : H | (x : F) ∈ B} := by
  let B_H : Set H := {x : H | (x : F) ∈ B}
  have : IsBoundedDisk B := hB.isBoundedDisk
  have : IsBoundedDisk B_H := isBoundedDisk_preimage_submodule H hB.isBoundedDisk
  let S : Submodule ℝ (DiskSpan B) := H.comap (DiskSpan.inclusionLinear B)
  have hS_complete : CompleteSpace S := (hH B).completeSpace_coe
  have hmap_le : Submodule.map H.subtype (Submodule.span ℝ B_H) ≤ Submodule.span ℝ B := by
    rw [Submodule.map_span]
    exact Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact Submodule.subset_span hx)
  let e : DiskSpan B_H ≃ₗ[ℝ] S :=
    { toFun := fun y ↦
        ⟨DiskSpan.ofMem B (hmap_le (Submodule.mem_map_of_mem (DiskSpan.equivSubmodule B_H y).2)),
          (DiskSpan.equivSubmodule B_H y).1.2⟩
      invFun := fun z ↦
        DiskSpan.ofMem B_H
          (mem_span_preimage_submodule_of_mem_span hB.isBoundedDisk z.1.coe_mem z.2)
      left_inv := fun _ ↦ DiskSpan.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (DiskSpan.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (DiskSpan.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (DiskSpan.ext rfl) }
  have hnorm : ∀ y : DiskSpan B_H, ‖(e y : DiskSpan B)‖ = ‖y‖ := fun y ↦ by
    change gauge B (H.subtype (y : H)) = gauge (H.subtype ⁻¹' B) (y : H)
    simp only [gauge]
    refine congr_arg sInf (Set.ext fun r ↦ ?_)
    simp only [mem_ofPred_eq, and_congr_right_iff]
    refine fun _ ↦ ⟨?_, fun ⟨u, huB, hru⟩ ↦ ⟨(u : F), huB, congrArg Subtype.val hru⟩⟩
    rintro ⟨b, hbB, hrb⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨0, hB.zero_mem, Subtype.ext (by simpa using hrb)⟩
    · have hbH : b ∈ H := by
        have hmem : r⁻¹ • H.subtype (y : H) ∈ H := H.smul_mem r⁻¹ (y : H).2
        rwa [← hrb, inv_smul_smul₀ hr0] at hmem
      exact ⟨⟨b, hbH⟩, hbB, Subtype.ext hrb⟩
  have hisom : Isometry e := by
    rw [isometry_iff_dist_eq]
    intro y₁ y₂
    change dist (e y₁ : DiskSpan B) (e y₂ : DiskSpan B) = dist y₁ y₂
    rw [dist_eq_norm, dist_eq_norm, ← Submodule.coe_sub, ← map_sub e, hnorm]
  let ue : DiskSpan B_H ≃ᵤ S :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := hisom.uniformContinuous
      uniformContinuous_invFun := Metric.uniformContinuous_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun {z₁ z₂} hz ↦ by
          have h1 := hisom.dist_eq (e.symm z₁) (e.symm z₂)
          simpa [e.apply_symm_apply, ← h1] using hz⟩ }
  exact
    { toIsBoundedDisk := this
      completeSpace := ue.completeSpace_iff.mpr hS_complete }

namespace PaperLib

namespace QuasiLBWeb

/-- Restriction of a quasi-(LB) representation `Q` on `F` to a fast closed linear subspace
`H : Submodule ℝ F` (`[QLB, p. 151]`). -/
@[expose] def comapSubmodule {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (Q : QuasiLBWeb F) (H : Submodule ℝ F) (hH : IsFastClosed H) : QuasiLBWeb H where
  sets α := {x : H | (x : F) ∈ Q.sets α}
  banachDisk α := isBanachDisk_preimage_submodule hH (Q.banachDisk α)
  iUnion_eq_univ := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact mem_iUnion.mp (Q.iUnion_eq_univ.symm ▸ mem_univ (x : F))
  mono _ _ hab _ hx := Q.mono hab hx

/-- Evaluation of `(Q.comapSubmodule H hH).sets`. -/
@[simp, grind =] theorem comapSubmodule_sets {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (Q : QuasiLBWeb F) (H : Submodule ℝ F) (hH : IsFastClosed H)
    (α : ℕ → ℕ) : (Q.comapSubmodule H hH).sets α = {x : H | (x : F) ∈ Q.sets α} := rfl

/-- Evaluation of `(Q.comapSubmodule H hH).strandSet`. -/
@[simp, grind =] theorem comapSubmodule_strandSet {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (Q : QuasiLBWeb F) (H : Submodule ℝ F) (hH : IsFastClosed H)
    (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (Q.comapSubmodule H hH).strandSet k t = H.subtype ⁻¹' Q.strandSet k t := by
  ext x
  simp only [mem_preimage, mem_strandSet_iff, comapSubmodule_sets]
  rfl

/-- Pushforward of a quasi-(LB) representation `Q` on `F` along a continuous linear surjection
`φ : F →L[ℝ] G` onto a real TVS `G` (`[QLB, 3.1, p. 151]`). -/
@[expose] def mapQuotient {F G : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    (Q : QuasiLBWeb F) (φ : F →L[ℝ] G) (hφ : Function.Surjective φ) : QuasiLBWeb G where
  sets α := φ '' Q.sets α
  banachDisk α := (Q.banachDisk α).image_of_continuousLinearMap φ
  iUnion_eq_univ := by
    rw [← image_iUnion, Q.iUnion_eq_univ, image_univ, hφ.range_eq]
  mono _ _ hab := image_mono (Q.mono hab)

/-- Evaluation of `(Q.mapQuotient φ hφ).sets`. -/
@[simp, grind =] theorem mapQuotient_sets {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    (Q : QuasiLBWeb F) (φ : F →L[ℝ] G) (hφ : Function.Surjective φ) (α : ℕ → ℕ) :
    (Q.mapQuotient φ hφ).sets α = φ '' Q.sets α := rfl

end QuasiLBWeb

/-- Every fast closed linear subspace of a quasi-(LB) space is a quasi-(LB) space. -/
theorem IsQuasiLB.of_isFastClosed {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsQuasiLB F] {H : Submodule ℝ F} (hH : IsFastClosed H) : IsQuasiLB H := by
  obtain ⟨Q⟩ := IsQuasiLB.nonempty_quasiLBWeb (F := F)
  exact ⟨⟨Q.comapSubmodule H hH⟩⟩

/-- Every continuous linear surjective image of a quasi-(LB) space is a quasi-(LB) space
(`[QLB, 3.1, p. 151]`). -/
theorem IsQuasiLB.of_continuousLinearSurjection {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsQuasiLB F] (φ : F →L[ℝ] G) (hφ : Function.Surjective φ) : IsQuasiLB G := by
  obtain ⟨Q⟩ := IsQuasiLB.nonempty_quasiLBWeb (F := F)
  exact ⟨⟨Q.mapQuotient φ hφ⟩⟩

end PaperLib

end QuasiLBPermanence

section StrandNeighborhoods

/-- A linear map `T : E →ₗ[ℝ] F` satisfies `HasPreimageStrandNhds Q T` with respect to a
quasi-(LB) representation `Q` on `F` if there exists `r : ℕ → ℕ` such that
`closure (T ⁻¹' Q.strandSet k (fun i ↦ r i)) ∈ 𝓝 (0 : E)` for every `k : ℕ`. -/
def HasPreimageStrandNhds {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (Q : QuasiLBWeb F) (T : E →ₗ[ℝ] F) : Prop :=
  ∃ r : ℕ → ℕ, ∀ k : ℕ, closure (T ⁻¹' Q.strandSet k (fun i ↦ r i)) ∈ 𝓝 (0 : E)

/-- Characterization of `HasPreimageStrandNhds`. -/
@[simp, grind =] theorem hasPreimageStrandNhds_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {Q : QuasiLBWeb F} {T : E →ₗ[ℝ] F} :
    HasPreimageStrandNhds Q T ↔
      ∃ r : ℕ → ℕ, ∀ k : ℕ, closure (T ⁻¹' Q.strandSet k (fun i ↦ r i)) ∈ 𝓝 (0 : E) :=
  Iff.rfl

/-- A linear map `T : H →ₗ[ℝ] E` defined on a linear subspace `H : Submodule ℝ F` satisfies
`HasImageStrandNhds Q T` with respect to `Q : QuasiLBWeb F` if there exists `r : ℕ → ℕ` such that
`closure (T '' (H.subtype ⁻¹' Q.strandSet k (fun i ↦ r i))) ∈ 𝓝 (0 : E)` for every `k : ℕ`. -/
def HasImageStrandNhds {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (Q : QuasiLBWeb F) {H : Submodule ℝ F} (T : H →ₗ[ℝ] E) : Prop :=
  ∃ r : ℕ → ℕ, ∀ k : ℕ,
    closure (T '' (H.subtype ⁻¹' Q.strandSet k (fun i ↦ r i))) ∈ 𝓝 (0 : E)

/-- Characterization of `HasImageStrandNhds`. -/
@[simp, grind =] theorem hasImageStrandNhds_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {Q : QuasiLBWeb F} {H : Submodule ℝ F} {T : H →ₗ[ℝ] E} :
    HasImageStrandNhds Q T ↔
      ∃ r : ℕ → ℕ, ∀ k : ℕ,
        closure (T '' (H.subtype ⁻¹' Q.strandSet k (fun i ↦ r i))) ∈ 𝓝 (0 : E) :=
  Iff.rfl

end StrandNeighborhoods

section ValdiviaClosedGraph

private lemma series_of_strand_mem {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (Q : QuasiLBWeb F) (s : ℕ → ℕ) (x : ℕ → F)
    (hx : ∀ k, x k ∈ Q.strandSet k (fun i ↦ s i)) (p : ℕ) :
    ∃ γ : ℕ → ℕ, (∀ i : Fin (p + 1), γ i = s i) ∧ ∀ k ≥ p, x k ∈ Q.sets γ := by
  classical
  choose α hα hxα using fun k ↦ (Q.mem_strandSet_iff k (fun i ↦ s i)).mp (hx k)
  let γ : ℕ → ℕ := fun n ↦
    if n < p + 1 then s n else max (s n) ((Finset.range (n + 1)).sup (fun k ↦ α k n))
  refine ⟨γ, fun i ↦ ?_, fun k hk ↦ Q.mono (fun n ↦ ?_) (hxα k)⟩
  · simp only [γ, i.isLt, ↓reduceIte]
  · by_cases hn : n < p + 1
    · have hnk : n < k + 1 := Nat.lt_of_lt_of_le hn (Nat.add_le_add_right hk 1)
      simp only [γ, hn, ↓reduceIte]
      exact le_of_eq (hα k ⟨n, hnk⟩)
    · simp only [γ, hn, ↓reduceIte]
      rcases le_or_gt k n with hkn | hnk
      · exact le_trans (Finset.le_sup (f := fun j ↦ α j n)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))) (le_max_right _ _)
      · exact le_trans (le_of_eq (hα k ⟨n, Nat.lt_succ_of_lt hnk⟩)) (le_max_left _ _)

private lemma strandSet_antitone {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (Q : QuasiLBWeb F) (r : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    Q.strandSet b (fun i ↦ r i) ⊆ Q.strandSet a (fun i ↦ r i) := by
  intro y hy
  rcases (Q.mem_strandSet_iff b (fun i ↦ r i)).mp hy with ⟨α, hα, hyα⟩
  exact (Q.mem_strandSet_iff a (fun i ↦ r i)).mpr
    ⟨α, fun i ↦ hα ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hab 1)⟩, hyα⟩

private lemma eq_of_tendsto_nhds_of_eventually_scaled_sub_mem_closure
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (Q : QuasiLBWeb F) (r : ℕ → ℕ) (T : E →ₗ[ℝ] F)
    (hG : IsClosed (LinearMap.graph T : Set (E × F)))
    {z : ℕ → E} {x : E} {v : F}
    (hz_cl : ∀ j : ℕ, ∀ᶠ n in atTop,
      (2 : ℝ) ^ j • (z n - x) ∈ closure (T ⁻¹' Q.strandSet j (fun i ↦ r i)))
    (hz_lim : Tendsto (fun n ↦ T (z n)) atTop (𝓝 v)) :
    T x = v := by
  classical
  let U : ℕ → Set E := fun j ↦ T ⁻¹' Q.strandSet j (fun i ↦ r i)
  have h0_mem : ((0 : E), -(v - T x)) ∈ closure (LinearMap.graph T : Set (E × F)) := by
    rw [mem_closure_iff_nhds]
    intro P hP
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hP
    rcases hP with ⟨A, hA, B, hB, hAB⟩
    obtain ⟨W, ⟨hW_nhds, _⟩, hWA⟩ := (nhds_basis_balanced ℝ E).mem_iff.mp hA
    obtain ⟨V, ⟨hV_nhds, _⟩, hVB⟩ := (nhds_basis_balanced ℝ F).mem_iff.mp <|
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hB)
    obtain ⟨V₀, hV₀_nhds, hV₀_sub⟩ := exists_nhds_zero_half hV_nhds
    let V₁ : Set F := balancedCore ℝ V₀
    have hV₁_nhds : V₁ ∈ 𝓝 (0 : F) := balancedCore_mem_nhds_zero hV₀_nhds
    have hV₁_sub : V₁ + V₁ ⊆ V := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hV₀_sub a (balancedCore_subset V₀ ha) b (balancedCore_subset V₀ hb)
    have hlim_sub : Tendsto (fun n ↦ T (z n) - v) atTop (𝓝 0) := by
      simpa using hz_lim.sub (tendsto_const_nhds (x := v))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim_sub.eventually_mem hV₁_nhds)
    have hpick : ∀ j : ℕ, ∃ w' ∈ U j, ∃ n ≥ N₀,
        w' - (2 : ℝ) ^ j • (z n - x) ∈ (2 : ℝ) ^ j • W := fun j ↦ by
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hz_cl j)
      let n : ℕ := max N₀ N₁
      have h2W : (2 : ℝ) ^ j • W ∈ 𝓝 (0 : E) :=
        (set_smul_mem_nhds_zero_iff (by positivity : (2 : ℝ) ^ j ≠ 0)).mpr hW_nhds
      have hnhds : (fun u ↦ u - (2 : ℝ) ^ j • (z n - x)) ⁻¹' ((2 : ℝ) ^ j • W) ∈
          𝓝 ((2 : ℝ) ^ j • (z n - x)) :=
        (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using h2W)
      obtain ⟨w', hw'_in, hw'U⟩ := mem_closure_iff_nhds.mp (hN₁ n (le_max_right N₀ N₁)) _ hnhds
      exact ⟨w', hw'U, n, le_max_left N₀ N₁, hw'_in⟩
    choose w' hw'U n hn_ge hw'_sub using hpick
    obtain ⟨γ, _, hw'γ⟩ := series_of_strand_mem Q r (fun j ↦ T (w' j)) (fun j ↦ hw'U j) 0
    obtain ⟨c, hc_pos, hcV₁⟩ := ((Q.banachDisk γ).isVonNBounded hV₁_nhds).exists_pos
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hc_pos)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h2J_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    have hTu_mem : ((1 / 2 : ℝ) ^ J) • T (w' J) ∈ V₁ := by
      have hc_le : c ≤ ‖(2 : ℝ) ^ J‖ := by
        rw [Real.norm_of_nonneg h2J_pos.le]
        exact ((inv_lt_inv₀ h2J_pos hc_pos).mp (by simpa [one_div, inv_pow] using hJ)).le
      rcases hcV₁ ((2 : ℝ) ^ J) hc_le (hw'γ J (Nat.zero_le J)) with ⟨v₁, hv₁, hv₁_eq⟩
      have heq : ((1 / 2 : ℝ) ^ J) • T (w' J) = v₁ := by
        dsimp only at hv₁_eq
        rw [← hv₁_eq, one_div, inv_pow, inv_smul_smul₀ h2J_pos.ne']
      rwa [heq]
    let p : E := ((1 / 2 : ℝ) ^ J) • w' J - (z (n J) - x)
    have hpW : p ∈ W := by
      rcases hw'_sub J with ⟨w, hwW, hweq⟩
      have hw'J : w' J = (2 : ℝ) ^ J • w + (2 : ℝ) ^ J • (z (n J) - x) :=
        eq_add_of_sub_eq hweq.symm
      have hp_eq : p = w := by
        dsimp only [p]
        rw [hw'J, smul_add, smul_smul, smul_smul, one_div, inv_pow,
          inv_mul_cancel₀ h2J_pos.ne', one_smul, one_smul, add_sub_cancel_right]
      rwa [hp_eq]
    have hTpV : T p - (-(v - T x)) ∈ V := by
      have hTp_eq : T p - (-(v - T x)) =
          ((1 / 2 : ℝ) ^ J) • T (w' J) + -(T (z (n J)) - v) := by
        dsimp only [p]; rw [map_sub, map_smul, map_sub]; abel
      rw [hTp_eq]
      have hV₁_bal : Balanced ℝ V₁ := balancedCore.balanced V₀
      exact hV₁_sub (add_mem_add hTu_mem
        (by simpa using hV₁_bal.smul_mem (a := (-1 : ℝ)) (by simp) (hN₀ (n J) (hn_ge J))))
    have hTpB : T p ∈ B := by
      have hmem := hVB hTpV
      change (T x - v) + (T p - -(v - T x)) ∈ B at hmem
      rwa [show (T x - v) + (T p - -(v - T x)) = T p by abel] at hmem
    refine ⟨(p, T p), hAB ⟨hWA hpW, hTpB⟩, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
  have hmem : ((0 : E), -(v - T x)) ∈ (LinearMap.graph T : Set (E × F)) := hG.closure_eq ▸ h0_mem
  rw [SetLike.mem_coe, LinearMap.mem_graph_iff, map_zero] at hmem
  exact (sub_eq_zero.mp (neg_eq_zero.mp hmem)).symm

/-- **Valdivia's Closed Graph Theorem (`[QLB, 5.11, p. 157, 6.1.5, p. 163]`)**, nonemptiness of
interior: if `closure (T ⁻¹' Q.strandSet k r) ∈ 𝓝 (0 : E)`, its interior is nonempty. -/
theorem valdivia_interior_closure_preimage_strandSet_nonempty
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (Q : QuasiLBWeb F) (T : E →ₗ[ℝ] F) (r : ℕ → ℕ)
    (hr : ∀ k : ℕ, closure (T ⁻¹' Q.strandSet k (fun i ↦ r i)) ∈ 𝓝 (0 : E)) (k : ℕ) :
    (interior (closure (T ⁻¹' Q.strandSet k (fun i ↦ r i)))).Nonempty :=
  ⟨0, mem_interior_iff_mem_nhds.mpr (hr k)⟩

/-- **Valdivia's Closed Graph Theorem (`[QLB, 5.11, p. 157, 6.1.5, p. 163]`)**, strand
neighborhood property: for a linear map `T : E →ₗ[ℝ] F` with closed graph between real TVSs,
if `closure (T ⁻¹' Q.strandSet k r) ∈ 𝓝 (0 : E)` for all `k`, then
`T ⁻¹' Q.strandSet k r ∈ 𝓝 (0 : E)` for all `k`. -/
theorem valdivia_preimage_strandSet_mem_nhds
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (Q : QuasiLBWeb F) (T : E →ₗ[ℝ] F)
    (hG : IsClosed (LinearMap.graph T : Set (E × F))) (r : ℕ → ℕ)
    (hr : ∀ k : ℕ, closure (T ⁻¹' Q.strandSet k (fun i ↦ r i)) ∈ 𝓝 (0 : E)) (k : ℕ) :
    T ⁻¹' Q.strandSet k (fun i ↦ r i) ∈ 𝓝 (0 : E) := by
  classical
  let U : ℕ → Set E := fun m ↦ T ⁻¹' Q.strandSet m (fun i ↦ r i)
  have hU_abs : ∀ m, AbsConvex ℝ (U m) := fun m ↦
    ⟨(Q.absConvex_strandSet m _).1.mulActionHom_preimage T.toMulActionHom,
      (Q.absConvex_strandSet m _).2.linear_preimage T⟩
  have hcl_sub : closure (U k) ⊆ (3 : ℝ) • U k := by
    intro x hx
    have hstep : ∀ (j : ℕ) (w : E),
        w ∈ ((1 / 2 : ℝ) ^ j) • closure (U (k + j)) →
        ∃ y ∈ ((1 / 2 : ℝ) ^ j) • U (k + j),
          w - y ∈ ((1 / 2 : ℝ) ^ (j + 1)) • closure (U (k + j + 1)) := fun j w hw ↦ by
      have hne_j : ((1 / 2 : ℝ) ^ j : ℝ) ≠ 0 := by positivity
      have hne_j1 : ((1 / 2 : ℝ) ^ (j + 1) : ℝ) ≠ 0 := by positivity
      have hw_cl : w ∈ closure (((1 / 2 : ℝ) ^ j) • U (k + j)) := by
        have himg_eq : ((1 / 2 : ℝ) ^ j) • U (k + j) =
            Homeomorph.smulOfNeZero ((1 / 2 : ℝ) ^ j) hne_j '' U (k + j) := by
          ext z; simp [Homeomorph.smulOfNeZero_apply]
        rw [himg_eq, ← (Homeomorph.smulOfNeZero ((1 / 2 : ℝ) ^ j) hne_j).image_closure]
        simpa [Homeomorph.smulOfNeZero_apply] using hw
      have hnhds : (fun u ↦ w - u) ⁻¹' (((1 / 2 : ℝ) ^ (j + 1)) • closure (U (k + j + 1))) ∈
          𝓝 w := by
        refine (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds ?_
        simpa using (set_smul_mem_nhds_zero_iff hne_j1).mpr (hr (k + j + 1))
      obtain ⟨y, hy_in, hyU⟩ := mem_closure_iff_nhds.mp hw_cl _ hnhds
      exact ⟨y, hyU, hy_in⟩
    let remSeq : ∀ j : ℕ, {w : E // w ∈ ((1 / 2 : ℝ) ^ j) • closure (U (k + j))} :=
      Nat.rec ⟨x, by simpa using hx⟩ fun j prev ↦
        ⟨prev.1 - (hstep j prev.1 prev.2).choose, (hstep j prev.1 prev.2).choose_spec.2⟩
    let y : ℕ → E := fun j ↦ (hstep j (remSeq j).1 (remSeq j).2).choose
    have hy_mem : ∀ j, y j ∈ ((1 / 2 : ℝ) ^ j) • U (k + j) :=
      fun j ↦ (hstep j (remSeq j).1 (remSeq j).2).choose_spec.1
    have htele : ∀ n : ℕ, x - ∑ j ∈ Finset.range n, y j = (remSeq n).1 :=
      Nat.rec (by simp [remSeq]) fun n ih ↦ by rw [Finset.sum_range_succ, ← sub_sub, ih]
    let z : ℕ → E := fun n ↦ ∑ j ∈ Finset.range n, y j
    have hz_cl : ∀ j : ℕ, ∀ᶠ n in atTop, (2 : ℝ) ^ j • (z n - x) ∈ closure (U j) := fun j ↦ by
      refine eventually_atTop.mpr ⟨j, fun n hn ↦ ?_⟩
      have hrem : x - z n ∈ ((1 / 2 : ℝ) ^ n) • closure (U (k + n)) := by
        simpa [z, htele n] using (remSeq n).2
      rcases hrem with ⟨c, hc_cl, hceq⟩
      dsimp only at hceq
      have hratio_le : ‖-(((1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ j)‖ ≤ 1 := by
        rw [norm_neg, Real.norm_of_nonneg (by positivity)]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        have hpow : (1 / 2 : ℝ) ^ (j + d) * (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ d := by
          rw [pow_add, mul_assoc, mul_comm ((1 / 2 : ℝ) ^ d) ((2 : ℝ) ^ j), ← mul_assoc,
            ← mul_pow]
          norm_num
        rw [hpow]
        exact pow_le_one₀ (by positivity) (by norm_num)
      have hscaled : (2 : ℝ) ^ j • (z n - x) = (-(((1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ j)) • c := by
        have hzx : z n - x = -(x - z n) := (neg_sub x (z n)).symm
        rw [hzx, ← hceq, smul_neg, neg_smul, smul_smul, mul_comm]
      rw [hscaled]
      exact closure_mono (preimage_mono (strandSet_antitone Q r (show j ≤ k + n by omega)))
        ((hU_abs (k + n)).1.closure.smul_mem hratio_le hc_cl)
    let wSeq : ℕ → F := fun m ↦ if h : k ≤ m then (2 : ℝ) ^ (m - k) • T (y (m - k)) else 0
    have hwSeq_mem : ∀ m, wSeq m ∈ Q.strandSet m (fun i ↦ r i) := fun m ↦ by
      by_cases hm : k ≤ m
      · simp only [wSeq, hm, ↓reduceDIte]
        rcases hy_mem (m - k) with ⟨u, huU, huy⟩
        dsimp only at huy
        have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (m - k) := by positivity
        have hTu : T u ∈ Q.strandSet (k + (m - k)) (fun i ↦ r i) := huU
        have hidx : k + (m - k) = m := by omega
        rw [hidx] at hTu
        have heq : (2 : ℝ) ^ (m - k) • T (y (m - k)) = T u := by
          rw [← huy, map_smul, smul_smul, one_div, inv_pow, mul_inv_cancel₀ h2_pos.ne', one_smul]
        rwa [heq]
      · simp only [wSeq, hm, ↓reduceDIte]
        obtain ⟨v₀, hv₀⟩ := closure_nonempty_iff.mp (Filter.nonempty_of_mem (hr m))
        exact (Q.absConvex_strandSet m _).1.zero_mem ⟨T v₀, hv₀⟩
    obtain ⟨γ, hγ_eq, hwγ⟩ := series_of_strand_mem Q r wSeq hwSeq_mem k
    have : IsBoundedDisk (Q.sets γ) := (Q.banachDisk γ).isBoundedDisk
    have : CompleteSpace (DiskSpan (Q.sets γ)) := (Q.banachDisk γ).completeSpace
    let a : ℕ → DiskSpan (Q.sets γ) := fun j ↦
      ((1 / 2 : ℝ) ^ j) • DiskSpan.ofMem (Q.sets γ)
        (Submodule.subset_span (hwγ (k + j) (Nat.le_add_right k j)))
    have ha_coe : ∀ j, (a j : F) = T (y j) := fun j ↦ by
      change ((1 / 2 : ℝ) ^ j) • wSeq (k + j) = T (y j)
      simp only [wSeq, dite_eq_left (Nat.le_add_right k j), Nat.add_sub_cancel_left]
      rw [smul_smul, one_div, inv_pow, inv_mul_cancel₀ (by positivity), one_smul]
    have ha_norm : ∀ j, ‖a j‖ ≤ (1 / 2 : ℝ) ^ j := fun j ↦ by
      change ‖((1 / 2 : ℝ) ^ j) • DiskSpan.ofMem (Q.sets γ)
        (Submodule.subset_span (hwγ (k + j) (Nat.le_add_right k j)))‖ ≤ (1 / 2 : ℝ) ^ j
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (DiskSpan.norm_le_one_of_mem (by simpa using hwγ (k + j) (Nat.le_add_right k j)))
    have hsum_a : Summable a := Summable.of_norm_bounded summable_geometric_two ha_norm
    let sDisk : DiskSpan (Q.sets γ) := ∑' j : ℕ, a j
    let v : F := (sDisk : F)
    have hz_lim : Tendsto (fun n ↦ T (z n)) atTop (𝓝 v) :=
      (((diskSpanInclusion (Q.sets γ)).continuous.tendsto sDisk).comp
        hsum_a.hasSum.tendsto_sum_nat).congr fun n ↦ by
        simp only [Function.comp_def, diskSpanInclusion_apply, ha_coe, z, map_sum]
    have hTx_eq : T x = v :=
      eq_of_tendsto_nhds_of_eventually_scaled_sub_mem_closure Q r T hG hz_cl hz_lim
    have hsDisk_norm : ‖sDisk‖ ≤ 2 := by
      refine le_of_tendsto hsum_a.hasSum.tendsto_sum_nat.norm (Eventually.of_forall fun N ↦ ?_)
      calc ‖∑ j ∈ Finset.range N, a j‖
          ≤ ∑ j ∈ Finset.range N, ‖a j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j _ ↦ ha_norm j
        _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
            summable_geometric_two.sum_le_tsum (Finset.range N) fun j _ ↦ by positivity
        _ = 2 := tsum_geometric_two
    obtain ⟨q, hqγ, hqv⟩ := DiskSpan.norm_lt_imp_mem_smul (show ‖sDisk‖ < 3 by linarith)
    refine ⟨((1 / 3 : ℝ) • x), ?_, ?_⟩
    · change T ((1 / 3 : ℝ) • x) ∈ Q.strandSet k (fun i ↦ r i)
      rw [map_smul, hTx_eq, ← show (3 : ℝ) • q = v by simpa using hqv,
        smul_smul, one_div, inv_mul_cancel₀ (by norm_num), one_smul]
      exact (Q.mem_strandSet_iff k (fun i ↦ r i)).mpr ⟨γ, fun i ↦ hγ_eq ⟨i.1, i.isLt⟩, hqγ⟩
    · change (3 : ℝ) • ((1 / 3 : ℝ) • x) = x
      rw [smul_smul, mul_one_div_cancel (by norm_num), one_smul]
  exact (set_smul_mem_nhds_zero_iff (by norm_num : (3 : ℝ) ≠ 0)).mp
    (mem_of_superset (hr k) hcl_sub)

/-- **Valdivia's Closed Graph Theorem (`[QLB, 5.11, p. 157, 6.1.5, p. 163]`)**, interior
inclusion: under the hypotheses of `valdivia_preimage_strandSet_mem_nhds`,
`interior (closure (T ⁻¹' Q.strandSet k r)) ⊆ T ⁻¹' Q.strandSet k r` for all `k`. -/
theorem valdivia_interior_closure_preimage_strandSet_subset
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (Q : QuasiLBWeb F) (T : E →ₗ[ℝ] F)
    (hG : IsClosed (LinearMap.graph T : Set (E × F))) (r : ℕ → ℕ)
    (hr : ∀ k : ℕ, closure (T ⁻¹' Q.strandSet k (fun i ↦ r i)) ∈ 𝓝 (0 : E)) (k : ℕ) :
    interior (closure (T ⁻¹' Q.strandSet k (fun i ↦ r i))) ⊆
      T ⁻¹' Q.strandSet k (fun i ↦ r i) := by
  intro x hx
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 + t) • x) 0 :=
    ((continuous_const.add continuous_id).smul continuous_const).continuousAt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (hcont.preimage_mem_nhds (by rw [add_zero, one_smul]; exact isOpen_interior.mem_nhds hx))
  have ht_pos : 0 < δ / 2 := half_pos hδ_pos
  have ht_mem : (1 + δ / 2) • x ∈ closure (T ⁻¹' Q.strandSet k (fun i ↦ r i)) :=
    interior_subset (hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith))
  have h1t_pos : 0 < 1 + δ / 2 := by linarith
  have hmid := ((Q.absConvex_strandSet k _).2.linear_preimage T).combo_interior_closure_mem_interior
    (mem_interior_iff_mem_nhds.mpr (valdivia_preimage_strandSet_mem_nhds Q T hG r hr k))
    ht_mem (div_pos ht_pos h1t_pos) (div_nonneg zero_le_one h1t_pos.le)
    (by field_simp [h1t_pos.ne']; ring)
  rw [show ((δ / 2) / (1 + δ / 2)) • (0 : E) + (1 / (1 + δ / 2)) • ((1 + δ / 2) • x) = x by
    rw [smul_zero, zero_add, smul_smul, one_div, inv_mul_cancel₀ h1t_pos.ne', one_smul]] at hmid
  exact interior_subset hmid

/-- **Valdivia's Closed Graph Theorem (`[QLB, 5.11, p. 157, 6.1.5, p. 163]`)**: let `E` and `F`
be real topological vector spaces, `Q : QuasiLBWeb F`, `T : E →ₗ[ℝ] F` have closed graph, and
`r : ℕ → ℕ` satisfy `∀ k : ℕ, closure (T ⁻¹' Q.strandSet k (fun i ↦ r i)) ∈ 𝓝 (0 : E)`.
Then for every `k : ℕ`, `interior (closure (T ⁻¹' Q.strandSet k r))` is nonempty and contained in
`T ⁻¹' Q.strandSet k r`, `T ⁻¹' Q.strandSet k r ∈ 𝓝 (0 : E)`, and `T` is continuous. -/
theorem valdivia_closed_graph_theorem
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (Q : QuasiLBWeb F) (T : E →ₗ[ℝ] F)
    (hG : IsClosed (LinearMap.graph T : Set (E × F))) (r : ℕ → ℕ)
    (hr : ∀ k : ℕ, closure (T ⁻¹' Q.strandSet k (fun i ↦ r i)) ∈ 𝓝 (0 : E)) :
    (∀ k : ℕ,
      (interior (closure (T ⁻¹' Q.strandSet k (fun i ↦ r i)))).Nonempty ∧
      interior (closure (T ⁻¹' Q.strandSet k (fun i ↦ r i))) ⊆
        T ⁻¹' Q.strandSet k (fun i ↦ r i) ∧
      T ⁻¹' Q.strandSet k (fun i ↦ r i) ∈ 𝓝 (0 : E)) ∧
    Continuous T := by
  have hnhds := valdivia_preimage_strandSet_mem_nhds Q T hG r hr
  refine ⟨fun k ↦
    ⟨valdivia_interior_closure_preimage_strandSet_nonempty Q T r hr k,
     valdivia_interior_closure_preimage_strandSet_subset Q T hG r hr k,
     hnhds k⟩, continuous_of_continuousAt_zero T ?_⟩
  rw [ContinuousAt, map_zero]
  intro V hV
  rw [Filter.mem_map]
  obtain ⟨K, hK_sub⟩ : ∃ K : ℕ, ((1 / 2 : ℝ) ^ K) • Q.strandSet K (fun i ↦ r i) ⊆ V := by
    by_contra! hnot
    have hex_y : ∀ k : ℕ, ∃ y ∈ Q.strandSet k (fun i ↦ r i),
        ((1 / 2 : ℝ) ^ k) • y ∉ V := fun k ↦ by
      obtain ⟨_, ⟨y, hy, rfl⟩, hy_not⟩ := not_subset.mp (hnot k)
      exact ⟨y, hy, hy_not⟩
    choose y hy_mem hy_not using hex_y
    obtain ⟨γ, _, hyγ⟩ := series_of_strand_mem Q r y hy_mem 0
    have ht0 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • y k) atTop (𝓝 0) :=
      (Q.banachDisk γ).isVonNBounded.smul_tendsto_zero
        (Eventually.of_forall fun k ↦ hyγ k (Nat.zero_le k))
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (ht0.eventually_mem hV)
    exact hy_not K (hK K le_rfl)
  refine mem_of_superset
    ((set_smul_mem_nhds_zero_iff (by positivity : ((1 / 2 : ℝ) ^ K : ℝ) ≠ 0)).mpr (hnhds K)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hK_sub ⟨T x, hx, by dsimp only; rw [map_smul]⟩

end ValdiviaClosedGraph

section RestrepoAndBarrelled

/-- **Restrepo's Quotient Graph Lemma (`[Rest, Lemma 3, p. 60]`)**: for an `ℝ`-linear map
`T : F →ₗ[ℝ] E` between real topological vector spaces, `LinearMap.graph T` is closed in
`F × E` if and only if `LinearMap.graph (Submodule.liftQ (LinearMap.ker T) T le_rfl)` is closed
in `(F ⧸ LinearMap.ker T) × E`. -/
theorem restrepo_isClosed_graph_liftQ_iff
    {F E : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (T : F →ₗ[ℝ] E) :
    IsClosed (LinearMap.graph T : Set (F × E)) ↔
      IsClosed (LinearMap.graph (Submodule.liftQ (LinearMap.ker T) T le_rfl) :
        Set ((F ⧸ LinearMap.ker T) × E)) := by
  have hq :=
    (Submodule.isOpenQuotientMap_mkQ (LinearMap.ker T)).prodMap (IsOpenQuotientMap.id (X := E))
  have hpre :
      (Prod.map (LinearMap.ker T).mkQ (id : E → E)) ⁻¹'
        (LinearMap.graph (Submodule.liftQ (LinearMap.ker T) T le_rfl) :
          Set ((F ⧸ LinearMap.ker T) × E)) =
        (LinearMap.graph T : Set (F × E)) := by
    ext ⟨x, y⟩
    simp [LinearMap.mem_graph_iff]
  rw [← hpre]
  exact hq.isQuotientMap.isClosed_preimage

/-- Every strictly barrelled real topological vector space is barrelled. -/
theorem BarrelledSpace.of_strictlyBarrelledSpace
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [StrictlyBarrelledSpace E] :
    BarrelledSpace ℝ E := by
  rw [barrelledSpace_iff_forall_isBarrel_mem_nhds]
  intro T hT
  let W : RobertsonWeb E :=
    { sets := fun k _ ↦ ((1 / 2 : ℝ) ^ k) • T
      absConvex := fun k _ ↦ ⟨hT.balanced.smul _, hT.convex.smul _⟩
      add_subset := fun k _ _ ↦ by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y,
          hT.convex hx hy (by positivity) (by positivity) (by norm_num), ?_⟩
        dsimp only
        rw [smul_add, smul_smul, smul_smul, pow_succ]
      absorbent_zero := by simpa [iUnion_const] using hT.absorbent
      absorbsIn_succ := fun k _ z hz ↦ by
        rcases hz with ⟨x, hx, rfl⟩
        rw [iUnion_const]
        refine ⟨2, by norm_num, fun c hc ↦ ?_⟩
        have hc0 : c ≠ 0 := norm_pos_iff.mp (by linarith)
        have hc_le : ‖(2 * c⁻¹ : ℝ)‖ ≤ 1 := by
          rw [norm_mul, norm_inv, Real.norm_of_nonneg (by positivity)]
          exact mul_inv_le_one_of_le₀ hc (norm_nonneg c)
        refine ⟨(2 * c⁻¹ : ℝ) • (((1 / 2 : ℝ) ^ (k + 1)) • x),
          ⟨(2 * c⁻¹ : ℝ) • x, hT.balanced.smul_mem hc_le hx,
            by dsimp only; rw [smul_smul, smul_smul, mul_comm]⟩, ?_⟩
        dsimp only
        rw [smul_smul, smul_smul, pow_succ']
        congr 1
        field_simp }
  obtain ⟨s, hs⟩ := StrictlyBarrelledSpace.exists_strand_closure_mem_nhds W
    (fun _ _ _ _ ↦ Subset.rfl)
  have h0 : W.strand s 0 = T := by
    rw [W.strand_apply]; change ((1 / 2 : ℝ) ^ 0) • T = T; rw [pow_zero, one_smul]
  have hs0 := hs 0
  rwa [h0, hT.isClosed.closure_eq] at hs0

private lemma isMeagre_smul_set_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {c : ℝ} (hc : c ≠ 0) {s : Set E}
    (hs : IsMeagre s) : IsMeagre (c • s) := by
  let h : E ≃ₜ E := Homeomorph.smulOfNeZero c hc
  have himg : c • s = h '' s := by ext z; simp [h, Homeomorph.smulOfNeZero_apply]
  rw [himg]
  rcases isMeagre_iff_countable_union_isNowhereDense.mp hs with ⟨S, hS_nd, hS_cnt, hs_sub⟩
  refine isMeagre_iff_countable_union_isNowhereDense.mpr
    ⟨(fun t ↦ h '' t) '' S, ?_, hS_cnt.image _, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [IsNowhereDense, ← h.image_closure, ← h.image_interior, hS_nd t ht, image_empty]
  · rw [sUnion_image]
    exact image_subset_iff.mpr (hs_sub.trans fun x hx ↦
      let ⟨t, ht, hxt⟩ := mem_sUnion.mp hx
      mem_biUnion ht (mem_image_of_mem h hxt))

private lemma subset_iUnion_nat_smul_of_absorbsIn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {B : ℕ → Set E} (habs : AbsorbsIn E A (⋃ n : ℕ, B n)) :
    A ⊆ ⋃ p : ℕ × ℕ, (((p.1 : ℝ) + 1) • B p.2) := by
  intro x hx
  obtain ⟨r, _, hr⟩ := habs x hx
  obtain ⟨m, hm⟩ := exists_nat_ge r
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨y, hy, hyx⟩ := hr ((m : ℝ) + 1) (by simp [abs_of_pos hm_pos]; linarith)
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨⟨m, n⟩, ⟨y, hn, hyx⟩⟩

private lemma closure_mem_nhds_zero_of_absConvex_not_isMeagre {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {A : Set E} (hA_abs : AbsConvex ℝ A) (hA_nm : ¬ IsMeagre A) :
    closure A ∈ 𝓝 (0 : E) := by
  have hne : (interior (closure A)).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
    hA_nm (isMeagre_iff_countable_union_isNowhereDense.mpr
      ⟨{A}, by simp [IsNowhereDense, h], countable_singleton A, by simp⟩)
  obtain ⟨y, hy⟩ := hne
  have hy_cl : y ∈ closure A := interior_subset hy
  have hneg_cl : -y ∈ closure A := by
    simpa using hA_abs.1.closure.smul_mem (a := (-1 : ℝ)) (by simp) hy_cl
  have h0_int : (0 : E) ∈ interior (closure A) := by
    have hmid := hA_abs.2.closure.combo_interior_closure_mem_interior
      hy (subset_closure hneg_cl) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-y) = 0 := by rw [smul_neg, add_neg_cancel]
    rwa [hzero] at hmid
  exact mem_interior_iff_mem_nhds.mp h0_int

/-- **Valdivia's Baire Strict Barrelledness Theorem (`[QLB, 6.17, p. 160]`)**: every Baire real
topological vector space is strictly barrelled. -/
theorem StrictlyBarrelledSpace.of_baireSpace
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [BaireSpace E] :
    StrictlyBarrelledSpace E := by
  classical
  refine ⟨fun W _ ↦ ?_⟩
  have h0_ex : ∃ n₀ : ℕ, ¬ IsMeagre (W.sets 0 (fun _ ↦ n₀)) := by
    by_contra! hall
    have : Nonempty E := ⟨0⟩
    refine not_isMeagre_of_isOpen (isOpen_univ (X := E)) univ_nonempty ?_
    have hcov : (⋃ p : ℕ × ℕ, (((p.1 : ℝ) + 1) • W.sets 0 (fun _ ↦ p.2))) = univ :=
      eq_univ_of_forall fun x ↦
        subset_iUnion_nat_smul_of_absorbsIn (absorbent_iff_absorbsIn_univ.mp W.absorbent_zero)
          (mem_univ x)
    exact hcov ▸ isMeagre_iUnion fun p ↦ isMeagre_smul_set_of_ne_zero (by positivity) (hall p.2)
  have hstep : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ), ¬ IsMeagre (W.sets k t) →
      ∃ n : ℕ, ¬ IsMeagre (W.sets (k + 1) (Fin.snoc t n)) := fun k t hnm ↦ by
    by_contra! hall
    have hsub := subset_iUnion_nat_smul_of_absorbsIn (W.absorbsIn_succ k t)
    have hmeag : IsMeagre (⋃ p : ℕ × ℕ,
        (((p.1 : ℝ) + 1) • W.sets (k + 1) (Fin.snoc t p.2))) :=
      isMeagre_iUnion fun p ↦ isMeagre_smul_set_of_ne_zero (by positivity) (hall p.2)
    exact hnm (hmeag.mono hsub)
  let build : ∀ k : ℕ, {t : Fin (k + 1) → ℕ // ¬ IsMeagre (W.sets k t)} :=
    Nat.rec ⟨fun _ ↦ h0_ex.choose, h0_ex.choose_spec⟩ fun k prev ↦
      ⟨Fin.snoc prev.1 (hstep k prev.1 prev.2).choose, (hstep k prev.1 prev.2).choose_spec⟩
  let s : ℕ → ℕ := fun k ↦ (build k).1 (Fin.last k)
  have hbuild_eq : ∀ (k : ℕ) (i : Fin (k + 1)), (build k).1 i = s i := fun k ↦ by
    induction k with
    | zero => intro i; fin_cases i; rfl
    | succ k ih =>
      refine Fin.lastCases rfl fun j ↦ ?_
      change Fin.snoc (α := fun _ ↦ ℕ) (build k).1 _ j.castSucc = s j
      rw [Fin.snoc_castSucc, ih j]
  refine ⟨s, fun k ↦ closure_mem_nhds_zero_of_absConvex_not_isMeagre (W.absConvex k _) ?_⟩
  rw [W.strand_apply, show (fun i : Fin (k + 1) ↦ s i) = (build k).1 from
    funext fun i ↦ (hbuild_eq k i).symm]
  exact (build k).2

/-- An arbitrary Cartesian product of complete metric spaces is a Baire space. -/
theorem BaireSpace.pi_of_completeMetric {ι : Type*} {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)] : BaireSpace (∀ i, X i) :=
  baireSpace_pi_of_completelyPseudoMetrizable

/-- An arbitrary Cartesian product `ι → ℝ` of copies of `ℝ` is a Baire space. -/
theorem baireSpace_pi_real {ι : Type*} : BaireSpace (ι → ℝ) := BaireSpace.pi_of_completeMetric

end RestrepoAndBarrelled
end
