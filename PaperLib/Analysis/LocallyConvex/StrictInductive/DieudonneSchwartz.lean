module

public import PaperLib.Analysis.LocallyConvex.StrictInductive.Basic
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The Dieudonné–Schwartz Theorem: Regularity, Completeness, Permanence, and Non-Baire

This module proves Parts (ii) and (iii) of the Dieudonné–Schwartz theorem on strict countable
locally convex inductive limits with closed steps, building on
`PaperLib.Analysis.LocallyConvex.StrictInductive.Basic`:

1. **Regularity**:
   `LocallyConvex.IsStrictInductiveSystem.isRegularInductiveLimit`,
   `LocallyConvex.IsStrictInductiveSystem.isVonNBounded_iff_exists_subset`.
2. **Real/`[RCLike 𝕜]` barrelled and bornological permanence**
: `BarrelledSpace.of_rclike_real`, `BarrelledSpace.to_real`,
   `BarrelledSpace.finalLocallyConvexTopology_rclike`, `BornologicalSpace.of_real`,
   `BornologicalSpace.finalLocallyConvexTopology_rclike`.
3. **Completeness, barrelled/bornological permanence, and non-Baire**
: `LocallyConvex.IsStrictInductiveSystem.completeSpace`,
   `LocallyConvex.IsStrictInductiveSystem.barrelledSpace_real`,
   `LocallyConvex.IsStrictInductiveSystem.barrelledSpace`,
   `LocallyConvex.IsStrictInductiveSystem.bornologicalSpace_real`,
   `LocallyConvex.IsStrictInductiveSystem.bornologicalSpace`,
   `LocallyConvex.IsStrictInductiveSystem.not_baireSpace`,
   `LocallyConvex.IsStrictInductiveSystem.not_isCompletelyMetrizableSpace`,
   `LocallyConvex.IsStrictInductiveSystem.not_firstCountableTopology`,
   `LocallyConvex.IsStrictInductiveSystem.not_metrizableSpace`.

## Main declarations

- `LocallyConvex.IsStrictInductiveSystem.isRegularInductiveLimit`,
  `LocallyConvex.IsStrictInductiveSystem.isVonNBounded_iff_exists_subset`
- `BarrelledSpace.of_rclike_real`, `BarrelledSpace.to_real`,
  `BarrelledSpace.finalLocallyConvexTopology_rclike`, `BornologicalSpace.of_real`,
  `BornologicalSpace.finalLocallyConvexTopology_rclike`
- `LocallyConvex.IsStrictInductiveSystem.completeSpace`,
  `LocallyConvex.IsStrictInductiveSystem.barrelledSpace_real`,
  `LocallyConvex.IsStrictInductiveSystem.barrelledSpace`,
  `LocallyConvex.IsStrictInductiveSystem.bornologicalSpace_real`,
  `LocallyConvex.IsStrictInductiveSystem.bornologicalSpace`,
  `LocallyConvex.IsStrictInductiveSystem.not_baireSpace_of_ne_top`,
  `LocallyConvex.IsStrictInductiveSystem.not_baireSpace`,
  `LocallyConvex.IsStrictInductiveSystem.not_baireSpace_of_frequently_lt`,
  `LocallyConvex.IsStrictInductiveSystem.not_isCompletelyPseudoMetrizableSpace`,
  `LocallyConvex.IsStrictInductiveSystem.not_isCompletelyMetrizableSpace`,
  `LocallyConvex.IsStrictInductiveSystem.not_firstCountableTopology`,
  `LocallyConvex.IsStrictInductiveSystem.not_pseudoMetrizableSpace`,
  `LocallyConvex.IsStrictInductiveSystem.not_metrizableSpace`

## References

* Saak Gabriyelyan, *Limited type subsets of locally convex spaces*, arXiv:2403.02016 (2024)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise Uniformity

section RegularitySection

private lemma isVonNBounded_of_isInducing_image {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] {f : X →ₗ[𝕜] Y} (hf : Topology.IsInducing f) {A : Set X}
    (hB : IsVonNBounded 𝕜 (f '' A)) : IsVonNBounded 𝕜 A := by
  intro U hU
  rw [hf.nhds_eq_comap, map_zero, Filter.mem_comap] at hU
  rcases hU with ⟨V, hV, hVU⟩
  obtain ⟨r, _, hr⟩ := (hB hV).exists_pos
  refine Absorbs.of_norm ⟨max r 1, fun c hc x hx ↦ ?_⟩
  have hc_ne : c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hc)
  obtain ⟨v, hv, hxv⟩ := hr c ((le_max_left r 1).trans hc) (mem_image_of_mem f hx)
  refine ⟨c⁻¹ • x, hVU ?_, smul_inv_smul₀ hc_ne x⟩
  change f (c⁻¹ • x) ∈ V; dsimp only at hxv; rw [map_smul, ← hxv, inv_smul_smul₀ hc_ne]; exact hv

namespace LocallyConvex

namespace IsStrictInductiveSystem

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] {S : ℕ → Submodule 𝕜 E} {τ : ∀ n, TopologicalSpace (S n)}

/-- **Dieudonné–Schwartz Theorem, Part (ii) (Regularity)**: every strict countable locally convex
inductive limit with closed steps is regular over `𝕜`. -/
theorem isRegularInductiveLimit (hS : IsStrictInductiveSystem S τ) (hclosed : HasClosedSteps S τ) :
    IsRegularInductiveLimit S τ := by
  classical
  intro B
  let _ := strictInductiveTopology S τ
  have : IsTopologicalAddGroup E := strictInductiveTopology_isTopologicalAddGroup S τ
  have : ContinuousSMul 𝕜 E := strictInductiveTopology_continuousSMul S τ hS.continuousSMul
  refine ⟨fun hB ↦ ?_, fun ⟨N, hBN, hBN_bdd⟩ ↦ ?_⟩
  · by_cases hex : ∃ N : ℕ, B ⊆ (S N : Set E)
    · obtain ⟨N, hBN⟩ := hex
      refine ⟨N, hBN, ?_⟩
      let _ := τ N
      refine isVonNBounded_of_isInducing_image (f := (S N).subtype)
        (hS.isInducing_subtype hclosed N) ?_
      rwa [Submodule.coe_subtype, Set.image_preimage_eq_of_subset (by simpa using hBN)]
    · exfalso
      have hstep_ex : ∀ m : ℕ,
          ∃ p : { q : ℕ × E // m < q.1 ∧ q.2 ∈ B ∧ q.2 ∈ S q.1 ∧ q.2 ∉ S m }, True :=
        fun m ↦ by
          obtain ⟨b, hbB, hb_not⟩ := not_subset.mp fun h ↦ hex ⟨m, h⟩
          obtain ⟨k, hbk⟩ := hS.exists_mem b
          have hmk : m < k := by by_contra! hkm; exact hb_not (hS.mono hkm hbk)
          exact ⟨⟨(k, b), hmk, hbB, hbk, hb_not⟩, trivial⟩
      let pick (m : ℕ) := (hstep_ex m).choose
      let n : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (pick prev).val.1
      let b : ℕ → E := fun j ↦ (pick (n j)).val.2
      have hn_lt : ∀ j : ℕ, n j < n (j + 1) := fun j ↦ (pick (n j)).property.1
      have hn_strict : StrictMono n := strictMono_nat_of_lt_succ hn_lt
      let P (j : ℕ) :=
        { W : Set (S (n j)) // W ∈ @nhds (S (n j)) (τ (n j)) 0 ∧ AbsConvex 𝕜 W }
      have hW_step : ∀ (j : ℕ) (w : P j), ∃ w' : P (j + 1),
          Submodule.inclusion (hS.mono (hn_lt j).le) ⁻¹' w'.val = w.val ∧
            ((((j : ℝ) + 1)⁻¹ : ℝ) : 𝕜) •
              (⟨b j, (pick (n j)).property.2.2.1⟩ : S (n (j + 1))) ∉ w'.val :=
        fun j w ↦ by
          have hcl_j : @IsClosed (S (n (j + 1))) (τ (n (j + 1)))
              {x : S (n (j + 1)) | (x : E) ∈ S (n j)} :=
            (hS.isClosed_submodule hclosed (n j)).preimage
              (strictInductiveTopology_continuous_subtype S τ (n (j + 1)))
          have hnot_sc : (((((j : ℝ) + 1)⁻¹ : ℝ) : 𝕜) •
              (⟨b j, (pick (n j)).property.2.2.1⟩ : S (n (j + 1))) : E) ∉ S (n j) := fun hmem ↦ by
            have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
            have hmul :
                (((j : ℝ) + 1 : ℝ) : 𝕜) • (((((j : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • b j) ∈ S (n j) :=
              (S (n j)).smul_mem (((j : ℝ) + 1 : ℝ) : 𝕜) hmem
            rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne', RCLike.ofReal_one,
              one_smul] at hmul
            exact (pick (n j)).property.2.2.2 hmul
          obtain ⟨V, hV_nhds, hV_abs, hV_eq, hV_not⟩ :=
            hS.exists_absConvex_step_extension_avoid (hS.mono (hn_lt j).le) hcl_j
              (hS.isInducing_inclusion_le (hn_lt j).le) w.property.1 w.property.2
              (some ⟨((((j : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • ⟨b j, (pick (n j)).property.2.2.1⟩,
                hnot_sc⟩)
          exact ⟨⟨V, hV_nhds, hV_abs⟩, hV_eq, hV_not _ rfl⟩
      let Wseq : ∀ j : ℕ, P j := Nat.rec ⟨Set.univ, Filter.univ_mem, AbsConvex.univ⟩
        fun j w ↦ (hW_step j w).choose
      obtain ⟨hW_nhds, _, hW_pre_eq⟩ := hS.absConvex_nhds_zero_of_stepSeq hn_strict.monotone
        hn_strict.id_le Wseq (fun j ↦ (hW_step j (Wseq j)).choose_spec.1)
      obtain ⟨R, _, hR⟩ := (hB hW_nhds).exists_pos
      obtain ⟨j, hjR⟩ := exists_nat_ge R
      have hj_norm : R ≤ ‖(((j : ℝ) + 1 : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]; exact hjR.trans (lt_add_one _).le
      have hbj_smul := hR (((j : ℝ) + 1 : ℝ) : 𝕜) hj_norm (pick (n j)).property.2.1
      rw [mem_smul_set_iff_inv_smul_mem₀
        (by exact_mod_cast (by positivity : (0 : ℝ) < (j : ℝ) + 1).ne')] at hbj_smul
      have hbj_W : (S (n (j + 1))).subtype
          (((((j : ℝ) + 1)⁻¹ : ℝ) : 𝕜) •
            (⟨b j, (pick (n j)).property.2.2.1⟩ : S (n (j + 1)))) ∈
          ⋃ m : ℕ, (S (n m)).subtype '' (Wseq m).val := by simpa using hbj_smul
      rw [← mem_preimage (f := (S (n (j + 1))).subtype), hW_pre_eq (j + 1)] at hbj_W
      exact (hW_step j (Wseq j)).choose_spec.2 hbj_W
  · let _ := τ N
    let ιN : S N →L[𝕜] E := ⟨(S N).subtype, strictInductiveTopology_continuous_subtype S τ N⟩
    have himg : ιN '' ((S N).subtype ⁻¹' B) = B := by
      simpa [ιN] using Set.image_preimage_eq_of_subset (by simpa using hBN)
    exact himg ▸ hBN_bdd.image ιN

/-- Boundedness characterization for regular strict countable inductive limits. -/
theorem isVonNBounded_iff_exists_subset (hS : IsStrictInductiveSystem S τ)
    (hclosed : HasClosedSteps S τ) {B : Set E} :
    @Bornology.IsVonNBounded 𝕜 E _ _ _ (strictInductiveTopology S τ) B ↔
      ∃ N : ℕ, B ⊆ (S N : Set E) ∧
        @Bornology.IsVonNBounded 𝕜 (S N) _ _ _ (τ N) ((S N).subtype ⁻¹' B) :=
  hS.isRegularInductiveLimit hclosed B

end IsStrictInductiveSystem

end LocallyConvex

end RegularitySection

section RealRCLikePermanence

namespace BarrelledSpace

/-- Every real barrelled space with a compatible `[RCLike 𝕜]` module structure is `𝕜`-barrelled. -/
theorem of_rclike_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [BarrelledSpace ℝ E] :
    BarrelledSpace 𝕜 E where
  continuous_of_lowerSemicontinuous p hp :=
    Seminorm.continuous_of_lowerSemicontinuous (p.restrictScalars ℝ) hp

/-- Every `[RCLike 𝕜]`-barrelled space with continuous scalar action and addition is
`ℝ`-barrelled. -/
theorem to_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E] :
    BarrelledSpace ℝ E where
  continuous_of_lowerSemicontinuous p hp := by
    have : Nonempty (Metric.closedBall (0 : 𝕜) 1) := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
    let q_fun : E → ℝ := fun x ↦ ⨆ c : Metric.closedBall (0 : 𝕜) 1, p (c.val • x)
    have hbdd : ∀ x : E,
        BddAbove (Set.range fun c : Metric.closedBall (0 : 𝕜) 1 ↦ p (c.val • x)) :=
      fun x ↦ ⟨p x + p ((RCLike.I : 𝕜) • x), by
        rintro _ ⟨⟨c, hc⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hc
        have hdecomp :
            c • x = (RCLike.re c : ℝ) • x + (RCLike.im c : ℝ) • ((RCLike.I : 𝕜) • x) := by
          calc c • x = ((RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * RCLike.I) • x := by
                rw [RCLike.re_add_im c]
            _ = (RCLike.re c : ℝ) • x + (RCLike.im c : ℝ) • ((RCLike.I : 𝕜) • x) := by
                rw [add_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), ← smul_smul,
                  RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        dsimp only; rw [hdecomp]
        calc p ((RCLike.re c : ℝ) • x + (RCLike.im c : ℝ) • ((RCLike.I : 𝕜) • x))
            ≤ p ((RCLike.re c : ℝ) • x) + p ((RCLike.im c : ℝ) • ((RCLike.I : 𝕜) • x)) :=
              map_add_le_add p _ _
          _ ≤ 1 * p x + 1 * p ((RCLike.I : 𝕜) • x) := by
              simp only [map_smul_eq_mul]
              gcongr
              · exact (RCLike.abs_re_le_norm c).trans hc
              · exact (RCLike.abs_im_le_norm c).trans hc
          _ = p x + p ((RCLike.I : 𝕜) • x) := by ring⟩
    have hq0 : q_fun 0 = 0 := by simp [q_fun]
    have hq_add : ∀ x y : E, q_fun (x + y) ≤ q_fun x + q_fun y := fun x y ↦ ciSup_le fun c ↦ by
      rw [smul_add]
      exact (map_add_le_add p _ _).trans (add_le_add (le_ciSup (hbdd x) c) (le_ciSup (hbdd y) c))
    have hq_smul : ∀ (r : 𝕜) (x : E), q_fun (r • x) ≤ ‖r‖ * q_fun x := fun r x ↦ by
      rcases eq_or_ne r 0 with rfl | hr_ne
      · simp [hq0]
      have hnr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
      refine ciSup_le fun c ↦ ?_
      let c₀ : 𝕜 := c.val * r * (‖r‖ : 𝕜)⁻¹
      have hc₀ : c₀ ∈ Metric.closedBall (0 : 𝕜) 1 := by
        have hc := c.property; rw [Metric.mem_closedBall, dist_zero_right] at hc ⊢
        have hnorm : ‖c₀‖ = ‖c.val‖ := by
          simp only [c₀, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnr_pos]
          field_simp [hnr_pos.ne']
        exact hnorm.symm ▸ hc
      have hsmul_eq : c.val • (r • x) = (‖r‖ : ℝ) • (c₀ • x) := by
        have hcoe_ne : ((‖r‖ : ℝ) : 𝕜) ≠ 0 := by simpa [RCLike.ofReal_eq_zero] using hnr_pos.ne'
        rw [smul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]; congr 1
        dsimp only [c₀]; field_simp [hcoe_ne]
      rw [hsmul_eq, map_smul_eq_mul, Real.norm_of_nonneg hnr_pos.le]
      exact mul_le_mul_of_nonneg_left (le_ciSup (hbdd x) ⟨c₀, hc₀⟩) hnr_pos.le
    let q : Seminorm 𝕜 E := Seminorm.ofSMulLE q_fun hq0 hq_add hq_smul
    have hq_cont : Continuous q := q.continuous_of_lowerSemicontinuous
      (lowerSemicontinuous_ciSup hbdd fun c ↦ hp.comp (continuous_const_smul c.val))
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    refine Seminorm.continuous' (r := 1) (Filter.mem_of_superset (q.ball_mem_nhds hq_cont one_pos)
      fun x hx ↦ p.mem_closedBall_zero.mpr ?_)
    have h1 : p ((1 : 𝕜) • x) ≤ q x := le_ciSup (hbdd x) ⟨1, by simp [Metric.mem_closedBall]⟩
    rw [one_smul] at h1; exact h1.trans (q.mem_ball_zero.mp hx).le

/-- Every final locally convex inductive limit of `[RCLike 𝕜]`-barrelled spaces is `𝕜`-barrelled. -/
theorem finalLocallyConvexTopology_rclike {ι : Type*} {E : ι → Type*}
    {F : Type*} {𝕜 : Type*} [RCLike 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, Module ℝ (E i)] [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul 𝕜 (E i)] [∀ i, BarrelledSpace 𝕜 (E i)]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] (f : ∀ i, E i →ₗ[𝕜] F) :
    @BarrelledSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  have : ∀ i, BarrelledSpace ℝ (E i) := fun i ↦ BarrelledSpace.to_real (𝕜 := 𝕜)
  have : BarrelledSpace ℝ F :=
    TauCeti.FinalLocallyConvexTopology.barrelledSpace fun i ↦ (f i).restrictScalars ℝ
  exact BarrelledSpace.of_rclike_real

end BarrelledSpace

namespace BornologicalSpace

/-- Every real bornological space with continuous `[RCLike 𝕜]` scalar action is `𝕜`-bornological. -/
theorem of_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    [BornologicalSpace ℝ E] :
    BornologicalSpace 𝕜 E where
  continuous_of_isBornivorous p hp :=
    Seminorm.continuous_of_isBornivorous (p := p.restrictScalars ℝ) fun B hB ↦
      hp B (Bornology.isVonNBounded_rclike_iff_real.mpr hB)

/-- Every final locally convex inductive limit of `[RCLike 𝕜]`-bornological spaces is
`𝕜`-bornological. -/
theorem finalLocallyConvexTopology_rclike {ι : Type*} {E : ι → Type*}
    {F : Type*} {𝕜 : Type*} [RCLike 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, Module ℝ (E i)] [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul 𝕜 (E i)]
    [∀ i, BornologicalSpace 𝕜 (E i)] [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] (f : ∀ i, E i →ₗ[𝕜] F) :
    @BornologicalSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  have : ContinuousSMul 𝕜 F :=
    TauCeti.FinalLocallyConvexTopology.continuousSMul
      (fun i ↦ (f i).restrictScalars ℝ) fun i c x ↦ (f i).map_smul c x
  have : ∀ i, BornologicalSpace ℝ (E i) := fun i ↦ BornologicalSpace.to_real (𝕜 := 𝕜)
  have : BornologicalSpace ℝ F :=
    TauCeti.FinalLocallyConvexTopology.bornologicalSpace fun i ↦ (f i).restrictScalars ℝ
  exact BornologicalSpace.of_real

end BornologicalSpace

end RealRCLikePermanence

section DieudonneSchwartzPartThree

namespace LocallyConvex

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] {S : ℕ → Submodule 𝕜 E} {τ : ∀ n, TopologicalSpace (S n)}

private lemma completeSpace_of_exists_trace (hS : IsStrictInductiveSystem S τ)
    (hclosed : HasClosedSteps S τ)
    (hcomp : ∀ n, @CompleteSpace (S n) (@IsTopologicalAddGroup.rightUniformSpace (S n) _ (τ n)
      (hS.isTopologicalAddGroup n)))
    {ℱ : Filter E} (hℱ : @Cauchy E (@IsTopologicalAddGroup.rightUniformSpace E _
      (strictInductiveTopology S τ) (strictInductiveTopology_isTopologicalAddGroup S τ)) ℱ)
    (k : ℕ) (hk : ∀ V ∈ @nhds E (strictInductiveTopology S τ) 0, (S k : Set E) + V ∈ ℱ) :
    ∃ x : E, ℱ ≤ @nhds E (strictInductiveTopology S τ) x := by
  let _ := strictInductiveTopology S τ
  have : IsTopologicalAddGroup E := strictInductiveTopology_isTopologicalAddGroup S τ
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let ℱ' : Filter E := Filter.map (fun p : E × E ↦ p.1 + p.2) (ℱ ×ˢ 𝓝 (0 : E))
  have hℱ'_cauchy : Cauchy ℱ' := (hℱ.prod cauchy_nhds).map uniformContinuous_add
  have hℱ_le : ℱ ≤ ℱ' := fun s hs ↦ by
    rw [Filter.mem_map, Filter.mem_prod_iff] at hs
    rcases hs with ⟨A, hA, V, hV, hAV⟩
    exact Filter.mem_of_superset hA fun a ha ↦ by
      simpa using hAV (mk_mem_prod ha (mem_of_mem_nhds hV))
  have hne_comap : (Filter.comap (S k).subtype ℱ').NeBot := by
    refine comap_neBot fun M hM ↦ ?_
    rw [Filter.mem_map, Filter.mem_prod_iff] at hM
    rcases hM with ⟨A, hA, V, hV, hAV⟩
    have hnegV : -V ∈ 𝓝 (0 : E) :=
      continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hV)
    rcases hℱ.1.nonempty_of_mem (inter_mem hA (hk (-V) hnegV)) with ⟨a, ha, s, hs, w, hw, hsw⟩
    have hwV : -w ∈ V := Set.mem_neg.mp hw
    have hadd_eq : a + -w = s := by change s + w = a at hsw; rw [← hsw]; abel
    exact ⟨⟨s, hs⟩, hadd_eq ▸ hAV (mk_mem_prod ha hwV)⟩
  let u_k := @IsTopologicalAddGroup.rightUniformSpace (S k) _ (τ k) (hS.isTopologicalAddGroup k)
  have hU_k : @IsUniformAddGroup (S k) u_k _ :=
    let _ := τ k; let _ := hS.isTopologicalAddGroup k; isUniformAddGroup_of_addCommGroup
  have hind_k : @IsUniformInducing (S k) E u_k inferInstance (S k).subtype.toAddMonoidHom :=
    let _ := τ k; let _ := u_k
    AddMonoidHom.isUniformInducing_of_isInducing (hS.isInducing_subtype hclosed k)
  have hG_cauchy : @Cauchy (S k) u_k (Filter.comap (S k).subtype ℱ') :=
    let _ := u_k; hℱ'_cauchy.comap' hind_k.comap_uniformity.le hne_comap
  obtain ⟨x₀, hx₀⟩ := let _ := u_k; let _ := hcomp k; CompleteSpace.complete hG_cauchy
  have hmap_le : Filter.map (S k).subtype (Filter.comap (S k).subtype ℱ') ≤ 𝓝 (x₀ : E) :=
    let _ := τ k; ((strictInductiveTopology_continuous_subtype S τ k).tendsto x₀).comp hx₀
  have hcluster : ClusterPt (x₀ : E) ℱ' :=
    (hne_comap.map _).mono (le_inf hmap_le Filter.map_comap_le)
  exact ⟨(x₀ : E), hℱ_le.trans (le_nhds_of_cauchy_adhp hℱ'_cauchy hcluster)⟩

private lemma absurd_of_forall_not_mem_add (hS : IsStrictInductiveSystem S τ)
    {ℱ : Filter E} (hℱ : @Cauchy E (@IsTopologicalAddGroup.rightUniformSpace E _
      (strictInductiveTopology S τ) (strictInductiveTopology_isTopologicalAddGroup S τ)) ℱ)
    (htrace : ∀ k : ℕ, ∃ V ∈ @nhds E (strictInductiveTopology S τ) 0, (S k : Set E) + V ∉ ℱ) :
    False := by
  classical
  let _ := strictInductiveTopology S τ
  have : IsTopologicalAddGroup E := strictInductiveTopology_isTopologicalAddGroup S τ
  have : ContinuousSMul ℝ E := strictInductiveTopology_continuousSMul_real S τ
  have : ContinuousSMul 𝕜 E := strictInductiveTopology_continuousSMul S τ hS.continuousSMul
  have : LocallyConvexSpace 𝕜 E := strictInductiveTopology_locallyConvexSpace S τ
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have hex_V : ∀ k : ℕ, ∃ V : Set E, V ∈ 𝓝 (0 : E) ∧ AbsConvex 𝕜 V ∧ (S k : Set E) + V ∉ ℱ :=
    fun k ↦ by
      obtain ⟨V₀, hV₀_nhds, hV₀_not⟩ := htrace k
      obtain ⟨V, ⟨hV_nhds, hV_abs⟩, hVV₀⟩ := (nhds_hasBasis_absConvex 𝕜 E).mem_iff.mp hV₀_nhds
      exact ⟨V, hV_nhds, hV_abs, fun hmem ↦ hV₀_not (Filter.mem_of_superset hmem
        (Set.add_subset_add_left hVV₀))⟩
  let U₀ : ℕ → { V : Set E // V ∈ 𝓝 (0 : E) ∧ AbsConvex 𝕜 V } := fun k ↦
    ⟨(hex_V k).choose, (hex_V k).choose_spec.1, (hex_V k).choose_spec.2.1⟩
  let V : ℕ → { V : Set E // V ∈ 𝓝 (0 : E) ∧ AbsConvex 𝕜 V } := Nat.rec (U₀ 0) fun k prev ↦
    ⟨prev.val ∩ (U₀ (k + 1)).val, inter_mem prev.property.1 (U₀ (k + 1)).property.1,
      prev.property.2.inter (U₀ (k + 1)).property.2⟩
  have hV_anti : Antitone (fun k ↦ (V k).val) :=
    antitone_nat_of_succ_le fun _ ↦ inter_subset_left
  have hV_not : ∀ k : ℕ, (S k : Set E) + (V k).val ∉ ℱ := fun k hmem ↦ by
    have hsub : (V k).val ⊆ (U₀ k).val := by
      cases k with | zero => exact Subset.rfl | succ k => exact inter_subset_right
    exact (hex_V k).choose_spec.2.2 (Filter.mem_of_superset hmem (Set.add_subset_add_left hsub))
  let W : ℕ → Set E := Nat.rec (((1 / 2 : ℝ) : 𝕜) • ((V 0).val ∩ (S 0 : Set E))) fun m prev ↦
    prev + (((1 / 2 : ℝ) ^ (m + 2) : ℝ) : 𝕜) • ((V m).val ∩ (S (m + 1) : Set E))
  have hW_sub_S : ∀ m : ℕ, W m ⊆ (S m : Set E) := fun m ↦ by
    induction m with
    | zero => rintro _ ⟨x, hx, rfl⟩; exact (S 0).smul_mem _ hx.2
    | succ m ih =>
      rintro _ ⟨a, ha, b, ⟨y, hy, rfl⟩, rfl⟩
      exact (S (m + 1)).add_mem (hS.le_succ m (ih ha)) ((S (m + 1)).smul_mem _ hy.2)
  have hW_abs : ∀ m : ℕ, AbsConvex 𝕜 (W m) := fun m ↦ by
    induction m with
    | zero =>
      have h := (V 0).property.2.inter
        ⟨by rintro c _ _ ⟨y, hy, rfl⟩; exact (S 0).smul_mem c hy, (S 0).convex⟩
      exact ⟨h.1.smul _, h.2.smul _⟩
    | succ m ih =>
      have h := (V m).property.2.inter
        ⟨by rintro c _ _ ⟨y, hy, rfl⟩; exact (S (m + 1)).smul_mem c hy, (S (m + 1)).convex⟩
      exact ⟨ih.1.add (h.1.smul _), ih.2.add (h.2.smul _)⟩
  have hW_zero : ∀ m : ℕ, (0 : E) ∈ W m := fun m ↦ by
    induction m with
    | zero => exact ⟨0, ⟨mem_of_mem_nhds (V 0).property.1, (S 0).zero_mem⟩, smul_zero _⟩
    | succ m ih =>
      exact ⟨0, ih, 0,
        ⟨0, ⟨mem_of_mem_nhds (V m).property.1, (S (m + 1)).zero_mem⟩, smul_zero _⟩, zero_add 0⟩
  have hW_mono : Monotone W := monotone_nat_of_le_succ fun m x hx ↦
    ⟨x, hx, 0,
      ⟨0, ⟨mem_of_mem_nhds (V m).property.1, (S (m + 1)).zero_mem⟩, smul_zero _⟩, add_zero x⟩
  have hW_nhds : ∀ m : ℕ, (S m).subtype ⁻¹' W m ∈ @nhds (S m) (τ m) 0 := fun m ↦ by
    cases m with
    | zero =>
      let _ := τ 0; have _ := hS.isTopologicalAddGroup 0; have _ := hS.continuousSMul 0
      have hpre := ((strictInductiveTopology_continuous_subtype S τ 0).tendsto' 0 0 rfl)
        (V 0).property.1
      refine Filter.mem_of_superset ((set_smul_mem_nhds_zero_iff
        (by norm_num : ((1 / 2 : ℝ) : 𝕜) ≠ 0)).mpr hpre) ?_
      rintro x ⟨y, hy, rfl⟩; exact ⟨(y : E), ⟨hy, y.property⟩, rfl⟩
    | succ m =>
      let _ := τ (m + 1); have _ := hS.isTopologicalAddGroup (m + 1)
      have _ := hS.continuousSMul (m + 1)
      have hpre := ((strictInductiveTopology_continuous_subtype S τ (m + 1)).tendsto' 0 0 rfl)
        (V m).property.1
      have hne : (((1 / 2 : ℝ) ^ (m + 2) : ℝ) : 𝕜) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2)).ne'
      refine Filter.mem_of_superset ((set_smul_mem_nhds_zero_iff hne).mpr hpre) ?_
      rintro x ⟨y, hy, rfl⟩
      exact ⟨0, hW_zero m, _, ⟨(y : E), ⟨hy, y.property⟩, rfl⟩, zero_add _⟩
  let W_union : Set E := ⋃ m : ℕ, W m
  have hWu_abs : AbsConvex 𝕜 W_union := by
    refine ⟨balanced_iUnion fun m ↦ (hW_abs m).1, convex_RCLike_iff_convex_real.mpr ?_⟩
    rintro x hx y hy a b ha hb hab
    rcases mem_iUnion.mp hx with ⟨m₁, hx₁⟩; rcases mem_iUnion.mp hy with ⟨m₂, hy₂⟩
    exact mem_iUnion.mpr ⟨max m₁ m₂, ((hW_abs (max m₁ m₂)).2.lift ℝ)
      (hW_mono (le_max_left m₁ m₂) hx₁) (hW_mono (le_max_right m₁ m₂) hy₂) ha hb hab⟩
  have hWu_nhds : W_union ∈ 𝓝 (0 : E) := hS.nhds_zero_of_absConvex_preimage_nhds hWu_abs
    fun m ↦ Filter.mem_of_superset (hW_nhds m) (preimage_mono (subset_iUnion W m))
  have hW_sub_add : ∀ k d : ℕ, W (k + d) ⊆ (S k : Set E) + (1 - (1 / 2 : ℝ) ^ (k + d + 1)) •
      (V k).val := fun k d ↦ by
    induction d with
    | zero =>
      cases k with
      | zero =>
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨0, (S 0).zero_mem, ((1 / 2 : ℝ) : 𝕜) • x, ?_, zero_add _⟩
        rw [Nat.add_zero, pow_one, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        exact ⟨x, hx.1, RCLike.real_smul_eq_coe_smul (K := 𝕜) (1 / 2 : ℝ) x⟩
      | succ k =>
        intro x hx
        refine ⟨x, hW_sub_S (k + 1) hx, 0,
          ⟨0, mem_of_mem_nhds (V (k + 1)).property.1, smul_zero _⟩, add_zero x⟩
    | succ d ih =>
      rintro _ ⟨a, ha, b, ⟨y, hy, rfl⟩, rfl⟩
      rcases ih ha with ⟨s, hs, v, hv, hsv⟩
      have hadd_smul := ((V k).property.2.2.lift ℝ).add_smul
        (show (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (k + d + 1) by
          linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
            (n := k + d + 1)])
        (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + d + 2))
      have hsum_eq : (1 - (1 / 2 : ℝ) ^ (k + d + 1)) + (1 / 2 : ℝ) ^ (k + d + 2) =
          1 - (1 / 2 : ℝ) ^ (k + (d + 1) + 1) := by rw [← Nat.add_assoc k d 1, pow_succ]; ring
      rw [hsum_eq] at hadd_smul
      have hy_Vk : (((1 / 2 : ℝ) ^ (k + d + 2) : ℝ) : 𝕜) • y ∈
          ((1 / 2 : ℝ) ^ (k + d + 2)) • (V k).val :=
        ⟨y, hV_anti (Nat.le_add_right k d) hy.1, RCLike.real_smul_eq_coe_smul (K := 𝕜) _ y⟩
      have hw_mem : v + (((1 / 2 : ℝ) ^ (k + d + 2) : ℝ) : 𝕜) • y ∈
          (1 - (1 / 2 : ℝ) ^ (k + (d + 1) + 1)) • (V k).val := by
        rw [hadd_smul]
        exact Set.add_mem_add hv hy_Vk
      exact ⟨s, hs, v + (((1 / 2 : ℝ) ^ (k + d + 2) : ℝ) : 𝕜) • y, hw_mem, by
        change s + v = a at hsv; change s + (v + _) = a + _; rw [← add_assoc, hsv]; rfl⟩
  have hWu_sub : ∀ k : ℕ, W_union ⊆ (S k : Set E) + (V k).val := fun k x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨m, hm⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left k m)
    have hm_max := hW_sub_add k d (hd ▸ hW_mono (le_max_right k m) hm)
    rcases hm_max with ⟨s, hs, _, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨s, hs, (1 - (1 / 2 : ℝ) ^ (k + d + 1)) • v, ?_, rfl⟩
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    refine (V k).property.2.1.smul_mem ?_ hv
    rw [RCLike.norm_ofReal, abs_of_nonneg] <;>
      linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (n := k + d + 1), show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + d + 1) by positivity]
  have hentourage : {p : E × E | p.2 - p.1 ∈ W_union} ∈ 𝓤 E := by
    rw [uniformity_eq_comap_nhds_zero E]; exact Filter.preimage_mem_comap hWu_nhds
  obtain ⟨A, hA_mem, hA_sub⟩ := (cauchy_iff.mp hℱ).2 _ hentourage
  obtain ⟨y, hyA⟩ := hℱ.1.nonempty_of_mem hA_mem
  obtain ⟨k, hy_k⟩ := hS.exists_mem y
  refine hV_not k (Filter.mem_of_superset hA_mem fun x hxA ↦ ?_)
  rcases hWu_sub k (hA_sub (mk_mem_prod hyA hxA)) with ⟨s, hs, v, hv, hsv⟩
  change s + v = x - y at hsv
  exact ⟨y + s, (S k).add_mem hy_k hs, v, hv, by dsimp only; rw [add_assoc, hsv, add_sub_cancel]⟩

namespace IsStrictInductiveSystem

/-- **Dieudonné–Schwartz Theorem, Part (iii) (Cauchy-Filter Completeness)**: if every step
`(S n, τ n)` is complete, then `(E, strictInductiveTopology S τ)` is complete. -/
theorem completeSpace (hS : IsStrictInductiveSystem S τ) (hclosed : HasClosedSteps S τ)
    (hcomp : ∀ n, @CompleteSpace (S n) (@IsTopologicalAddGroup.rightUniformSpace (S n) _ (τ n)
      (hS.isTopologicalAddGroup n))) :
    @CompleteSpace E (@IsTopologicalAddGroup.rightUniformSpace E _ (strictInductiveTopology S τ)
      (strictInductiveTopology_isTopologicalAddGroup S τ)) := by
  let _ := strictInductiveTopology S τ
  have : IsTopologicalAddGroup E := strictInductiveTopology_isTopologicalAddGroup S τ
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  by_cases htrace : ∃ k : ℕ, ∀ V ∈ @nhds E (strictInductiveTopology S τ) 0, (S k : Set E) + V ∈ ℱ
  · obtain ⟨k, hk⟩ := htrace; exact completeSpace_of_exists_trace hS hclosed hcomp hℱ k hk
  · push Not at htrace; exact absurd (absurd_of_forall_not_mem_add hS hℱ htrace) False.elim

/-- **Dieudonné–Schwartz Theorem, Part (iii) (Barrelled Permanence over `ℝ`)**. -/
theorem barrelledSpace_real (hS : IsStrictInductiveSystem S τ)
    (hbar : ∀ n, @BarrelledSpace ℝ (S n) _ _ _ (τ n)) :
    @BarrelledSpace ℝ E _ _ _ (strictInductiveTopology S τ) := by
  rw [strictInductiveTopology_def]; let _ := τ; let _ := hS.isTopologicalAddGroup; let _ := hbar
  exact TauCeti.FinalLocallyConvexTopology.barrelledSpace (fun n ↦ (S n).subtype.restrictScalars ℝ)

/-- **Dieudonné–Schwartz Theorem, Part (iii) (Barrelled Permanence over `𝕜`)**. -/
theorem barrelledSpace (hS : IsStrictInductiveSystem S τ)
    (hbar : ∀ n, @BarrelledSpace 𝕜 (S n) _ _ _ (τ n)) :
    @BarrelledSpace 𝕜 E _ _ _ (strictInductiveTopology S τ) := by
  rw [strictInductiveTopology_def]; let _ := τ; let _ := hS.isTopologicalAddGroup
  let _ := hS.continuousSMul; let _ := hbar
  exact BarrelledSpace.finalLocallyConvexTopology_rclike (fun n ↦ (S n).subtype)

/-- **Dieudonné–Schwartz Theorem, Part (iii) (Bornological Permanence over `ℝ`)**. -/
theorem bornologicalSpace_real (hS : IsStrictInductiveSystem S τ)
    (hborn : ∀ n, @BornologicalSpace ℝ (S n) _ _ _ (τ n)) :
    @BornologicalSpace ℝ E _ _ _ (strictInductiveTopology S τ) := by
  rw [strictInductiveTopology_def]; let _ := τ; let _ := hS.isTopologicalAddGroup; let _ := hborn
  exact TauCeti.FinalLocallyConvexTopology.bornologicalSpace
    (fun n ↦ (S n).subtype.restrictScalars ℝ)

/-- **Dieudonné–Schwartz Theorem, Part (iii) (Bornological Permanence over `𝕜`)**. -/
theorem bornologicalSpace (hS : IsStrictInductiveSystem S τ)
    (hborn : ∀ n, @BornologicalSpace 𝕜 (S n) _ _ _ (τ n)) :
    @BornologicalSpace 𝕜 E _ _ _ (strictInductiveTopology S τ) := by
  rw [strictInductiveTopology_def]; let _ := τ; let _ := hS.isTopologicalAddGroup
  let _ := hS.continuousSMul; let _ := hborn
  exact BornologicalSpace.finalLocallyConvexTopology_rclike (fun n ↦ (S n).subtype)

private lemma interior_eq_empty_of_ne_top {M : Submodule 𝕜 E} (hM : M ≠ ⊤) :
    @interior E (strictInductiveTopology S τ) (M : Set E) = ∅ := by
  let _ := strictInductiveTopology S τ
  have : ContinuousSMul ℝ E := strictInductiveTopology_continuousSMul_real S τ
  by_contra hne
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hxM : x ∈ M := interior_subset hx
  have hM_nhds_0 : (M : Set E) ∈ 𝓝 (0 : E) := by
    have hpre : (fun y : E ↦ y + x) ⁻¹' (M : Set E) ∈ 𝓝 (0 : E) :=
      (continuous_add_const x).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp hx)
    refine Filter.mem_of_superset hpre fun y hy ↦ by simpa using M.sub_mem hy hxM
  apply hM; rw [eq_top_iff]; intro z _
  obtain ⟨r, hr_pos, hr⟩ := ((absorbent_nhds_zero (𝕜 := ℝ) hM_nhds_0) z).exists_pos
  obtain ⟨y, hyM, hyz⟩ := hr r (by rw [Real.norm_of_nonneg hr_pos.le]) (mem_singleton z)
  dsimp only at hyz
  rw [← hyz, RCLike.real_smul_eq_coe_smul (K := 𝕜)]; exact M.smul_mem _ hyM

/-- **Dieudonné–Schwartz Theorem, Part (iii) (Non-Baire when steps are proper)**. -/
theorem not_baireSpace_of_ne_top (hS : IsStrictInductiveSystem S τ) (hclosed : HasClosedSteps S τ)
    (hproper : ∀ n : ℕ, S n ≠ ⊤) :
    ¬ @BaireSpace E (strictInductiveTopology S τ) := by
  let _ := strictInductiveTopology S τ; intro _
  have hcov : (⋃ n : ℕ, (S n : Set E)) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (hS.exists_mem x)
  obtain ⟨n, hne⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n ↦ hS.isClosed_submodule hclosed n) hcov
  rw [interior_eq_empty_of_ne_top (S := S) (τ := τ) (hproper n)] at hne
  exact Set.not_nonempty_empty hne

/-- **Dieudonné–Schwartz Theorem, Part (iii) (Non-Baire)**: if `S n < S (n + 1)` infinitely often,
`(E, strictInductiveTopology S τ)` is not a Baire space. -/
theorem not_baireSpace (hS : IsStrictInductiveSystem S τ) (hclosed : HasClosedSteps S τ)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, S n < S (n + 1)) :
    ¬ @BaireSpace E (strictInductiveTopology S τ) :=
  hS.not_baireSpace_of_ne_top hclosed fun k ↦ by
    obtain ⟨n, hkn, hn⟩ := hinf k; exact ((hS.mono hkn).trans_lt hn).trans_le le_top |>.ne

/-- Filter-frequency formulation of `IsStrictInductiveSystem.not_baireSpace`. -/
theorem not_baireSpace_of_frequently_lt (hS : IsStrictInductiveSystem S τ)
    (hclosed : HasClosedSteps S τ) (hinf : ∃ᶠ n in atTop, S n < S (n + 1)) :
    ¬ @BaireSpace E (strictInductiveTopology S τ) :=
  hS.not_baireSpace hclosed (Filter.frequently_atTop.mp hinf)

/-- When `S n < S (n + 1)` infinitely often, `(E, strictInductiveTopology S τ)` is not
completely pseudometrizable. -/
theorem not_isCompletelyPseudoMetrizableSpace (hS : IsStrictInductiveSystem S τ)
    (hclosed : HasClosedSteps S τ) (hinf : ∀ N : ℕ, ∃ n ≥ N, S n < S (n + 1)) :
    ¬ @TopologicalSpace.IsCompletelyPseudoMetrizableSpace E (strictInductiveTopology S τ) :=
  let _ := strictInductiveTopology S τ; fun _ ↦ hS.not_baireSpace hclosed hinf inferInstance

/-- When `S n < S (n + 1)` infinitely often, `(E, strictInductiveTopology S τ)` is not
completely metrizable. -/
theorem not_isCompletelyMetrizableSpace (hS : IsStrictInductiveSystem S τ)
    (hclosed : HasClosedSteps S τ) (hinf : ∀ N : ℕ, ∃ n ≥ N, S n < S (n + 1)) :
    ¬ @TopologicalSpace.IsCompletelyMetrizableSpace E (strictInductiveTopology S τ) :=
  let _ := strictInductiveTopology S τ
  fun _ ↦ hS.not_isCompletelyPseudoMetrizableSpace hclosed hinf inferInstance

/-- When every step is complete and `S n < S (n + 1)` infinitely often, the strict inductive limit
is not first-countable. -/
theorem not_firstCountableTopology (hS : IsStrictInductiveSystem S τ)
    (hclosed : HasClosedSteps S τ)
    (hcomp : ∀ n, @CompleteSpace (S n) (@IsTopologicalAddGroup.rightUniformSpace (S n) _ (τ n)
      (hS.isTopologicalAddGroup n)))
    (hinf : ∀ N : ℕ, ∃ n ≥ N, S n < S (n + 1)) :
    ¬ @FirstCountableTopology E (strictInductiveTopology S τ) := by
  let _ := strictInductiveTopology S τ
  have : IsTopologicalAddGroup E := strictInductiveTopology_isTopologicalAddGroup S τ
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace E := hS.completeSpace hclosed hcomp
  intro _
  have : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact hS.not_isCompletelyPseudoMetrizableSpace hclosed hinf inferInstance

/-- When every step is complete and `S n < S (n + 1)` infinitely often, the strict inductive limit
is not pseudometrizable. -/
theorem not_pseudoMetrizableSpace (hS : IsStrictInductiveSystem S τ)
    (hclosed : HasClosedSteps S τ)
    (hcomp : ∀ n, @CompleteSpace (S n) (@IsTopologicalAddGroup.rightUniformSpace (S n) _ (τ n)
      (hS.isTopologicalAddGroup n)))
    (hinf : ∀ N : ℕ, ∃ n ≥ N, S n < S (n + 1)) :
    ¬ @TopologicalSpace.PseudoMetrizableSpace E (strictInductiveTopology S τ) :=
  let _ := strictInductiveTopology S τ
  fun _ ↦ hS.not_firstCountableTopology hclosed hcomp hinf inferInstance

/-- When every step is complete and `S n < S (n + 1)` infinitely often, the strict inductive limit
is not metrizable. -/
theorem not_metrizableSpace (hS : IsStrictInductiveSystem S τ) (hclosed : HasClosedSteps S τ)
    (hcomp : ∀ n, @CompleteSpace (S n) (@IsTopologicalAddGroup.rightUniformSpace (S n) _ (τ n)
      (hS.isTopologicalAddGroup n)))
    (hinf : ∀ N : ℕ, ∃ n ≥ N, S n < S (n + 1)) :
    ¬ @TopologicalSpace.MetrizableSpace E (strictInductiveTopology S τ) :=
  let _ := strictInductiveTopology S τ
  fun _ ↦ hS.not_pseudoMetrizableSpace hclosed hcomp hinf inferInstance

end IsStrictInductiveSystem

end LocallyConvex

end DieudonneSchwartzPartThree
