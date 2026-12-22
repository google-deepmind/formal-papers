/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual

import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Weak-* Cones, Carathéodory Closedness, and Linear Infinite Farkas Lemmas

Weak-* closures, sequential Painlevé–Kuratowski weak-* outer limits, finitely supported
nonnegative conic hulls, conic Carathéodory representation, closedness of compact and finitely
generated conic hulls, and linear infinite Farkas lemmas on real normed spaces.

## Main declarations

- `VariationalAnalysis.weakStarClosure`, `VariationalAnalysis.weakStarClosureProd`,
  `VariationalAnalysis.seqWeakStarLimsup`, `VariationalAnalysis.toWeakDualHomeomorph`,
  `VariationalAnalysis.toWeakDualProdHomeomorph`,
  `VariationalAnalysis.le_liminf_norm_of_tendsto_weakDual`.
- `VariationalAnalysis.posMultiplierCone`, `VariationalAnalysis.finsuppCombo`,
  `VariationalAnalysis.indexedConicHull`,
  `VariationalAnalysis.apply_nonpos_of_mem_weakStarClosure_indexedConicHull`,
  `VariationalAnalysis.mul_norm_le_neg_apply_of_mem_weakStarClosure_indexedConicHull`.
- `VariationalAnalysis.exists_linearIndependent_finsuppCombo_of_mem_indexedConicHull`,
  `VariationalAnalysis.mem_indexedConicHull_iff_exists_card_le_finrank`,
  `VariationalAnalysis.isClosed_pointedCone_hull_of_isCompact_of_zero_notMem_convexHull`,
  `VariationalAnalysis.isClosed_indexedConicHull_of_isCompact_of_zero_notMem_convexHull`,
  `VariationalAnalysis.isClosed_conicHull_of_isCompact_of_forall_apply_le_neg`,
  `VariationalAnalysis.isClosed_indexedConicHull_of_finite`,
  `VariationalAnalysis.isClosed_preimage_toStrongDual_indexedConicHull_of_finite`,
  `VariationalAnalysis.isClosed_preimage_prod_indexedConicHull_of_finite`.
- `VariationalAnalysis.exists_eval_eq_of_strongDual_weakDual_prod`,
  `VariationalAnalysis.exists_weakStar_sep_of_notMem_weakStarClosure`,
  `VariationalAnalysis.exists_weakStarProd_sep_of_notMem_weakStarClosureProd`,
  `VariationalAnalysis.mem_weakStarClosure_indexedConicHull_iff`,
  `VariationalAnalysis.mem_weakStarClosureProd_characteristicCone_iff`,
  `VariationalAnalysis.mem_weakStarClosureProd_convexCone_hull_characteristic_iff`.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise NNReal

namespace VariationalAnalysis

/-! ### Weak-* closures and sequential weak-* outer limits -/

section WeakStarClosure

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma convex_preimage_toStrongDual {S : Set (StrongDual ℝ X)} (hS : Convex ℝ S) :
    Convex ℝ ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S) := fun _ h₁ _ h₂ _ _ ha hb hab ↦ by
  rw [mem_preimage, map_add, map_smul, map_smul]; exact hS h₁ h₂ ha hb hab

private lemma convex_preimage_prod_toStrongDual {S : Set (StrongDual ℝ X × ℝ)} (hS : Convex ℝ S) :
    Convex ℝ ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹' S) :=
  fun p₁ h₁ p₂ h₂ a b ha hb hab ↦ by
    have hlin : (Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) (a • p₁ + b • p₂) =
        a • Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id p₁ +
        b • Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id p₂ := by ext <;> simp
    rw [mem_preimage, hlin]; exact hS h₁ h₂ ha hb hab

/-- The weak-* closure of `S ⊆ StrongDual ℝ X`. -/
noncomputable def weakStarClosure (S : Set (StrongDual ℝ X)) : Set (StrongDual ℝ X) :=
  (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ''
    closure ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S)

/-- Definitional unfolding of `weakStarClosure`. -/
lemma weakStarClosure_def (S : Set (StrongDual ℝ X)) :
    weakStarClosure S = (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ''
      closure ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S) := rfl

/-- Membership characterization for `weakStarClosure`. -/
@[simp, grind =] lemma mem_weakStarClosure_iff {S : Set (StrongDual ℝ X)} {ξ : StrongDual ℝ X} :
    ξ ∈ weakStarClosure S ↔
      StrongDual.toWeakDual ξ ∈ closure ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S) :=
  ⟨fun ⟨_, hη, h⟩ ↦ h ▸ by simpa [WeakDual.toWeakDual_toStrongDual] using hη,
    fun hξ ↦ ⟨StrongDual.toWeakDual ξ, hξ, StrongDual.toStrongDual_toWeakDual ξ⟩⟩

/-- Every subset of `StrongDual ℝ X` is contained in its weak-* closure. -/
theorem subset_weakStarClosure {S : Set (StrongDual ℝ X)} : S ⊆ weakStarClosure S := fun _ hξ ↦
  mem_weakStarClosure_iff.mpr <|
    subset_closure (by simpa [StrongDual.toStrongDual_toWeakDual] using hξ)

/-- Weak-* closure is monotone with respect to set inclusion. -/
theorem weakStarClosure_mono {S₁ S₂ : Set (StrongDual ℝ X)} (h : S₁ ⊆ S₂) :
    weakStarClosure S₁ ⊆ weakStarClosure S₂ := fun _ hξ ↦
  mem_weakStarClosure_iff.mpr (closure_mono (preimage_mono h) (mem_weakStarClosure_iff.mp hξ))

/-- The preimage of `weakStarClosure S` in `WeakDual ℝ X` is closed. -/
theorem isClosed_preimage_toStrongDual_weakStarClosure (S : Set (StrongDual ℝ X)) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' weakStarClosure S) := by
  have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' weakStarClosure S =
      closure ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S) := by
    ext η; simp [WeakDual.toWeakDual_toStrongDual]
  exact heq ▸ isClosed_closure

/-- A weak-* closed subset of `StrongDual ℝ X` equals its weak-* closure. -/
theorem weakStarClosure_eq_self_of_isClosed {S : Set (StrongDual ℝ X)}
    (hS : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S)) :
    weakStarClosure S = S := by
  ext ξ; rw [mem_weakStarClosure_iff, hS.closure_eq, mem_preimage,
    StrongDual.toStrongDual_toWeakDual]

/-- Weak-* closure is idempotent. -/
@[simp] theorem weakStarClosure_weakStarClosure (S : Set (StrongDual ℝ X)) :
    weakStarClosure (weakStarClosure S) = weakStarClosure S :=
  weakStarClosure_eq_self_of_isClosed (isClosed_preimage_toStrongDual_weakStarClosure S)

/-- The weak-* closure of a convex subset of `StrongDual ℝ X` is convex. -/
theorem convex_weakStarClosure {S : Set (StrongDual ℝ X)} (hS : Convex ℝ S) :
    Convex ℝ (weakStarClosure S) := fun _ h₁ _ h₂ _ _ ha hb hab ↦ by
  rw [mem_weakStarClosure_iff] at h₁ h₂ ⊢
  simpa [map_add, map_smul] using (convex_preimage_toStrongDual hS).closure h₁ h₂ ha hb hab

/-- If `S ⊆ StrongDual ℝ X` is closed under scaling by `c : ℝ`, so is `weakStarClosure S`. -/
theorem smul_mem_weakStarClosure {S : Set (StrongDual ℝ X)} {c : ℝ} {ξ : StrongDual ℝ X}
    (hS : ∀ η ∈ S, c • η ∈ S) (hξ : ξ ∈ weakStarClosure S) : c • ξ ∈ weakStarClosure S := by
  rw [mem_weakStarClosure_iff] at hξ ⊢
  have hcont : Continuous fun η : WeakDual ℝ X ↦ c • η := continuous_const_smul c
  have hsub : (fun η : WeakDual ℝ X ↦ c • η) ''
      ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S) ⊆
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S := by
    rintro _ ⟨η, hη, rfl⟩; rw [mem_preimage, map_smul]; exact hS _ hη
  simpa [map_smul] using closure_mono hsub
    (image_closure_subset_closure_image hcont ⟨StrongDual.toWeakDual ξ, hξ, rfl⟩)

/-- If `S ⊆ StrongDual ℝ X` is closed under addition, so is `weakStarClosure S`. -/
theorem add_mem_weakStarClosure {S : Set (StrongDual ℝ X)}
    (hS : ∀ η₁ ∈ S, ∀ η₂ ∈ S, η₁ + η₂ ∈ S) {ξ₁ ξ₂ : StrongDual ℝ X}
    (h₁ : ξ₁ ∈ weakStarClosure S) (h₂ : ξ₂ ∈ weakStarClosure S) :
    ξ₁ + ξ₂ ∈ weakStarClosure S := by
  rw [mem_weakStarClosure_iff] at h₁ h₂ ⊢
  have hprod : (StrongDual.toWeakDual ξ₁, StrongDual.toWeakDual ξ₂) ∈
      closure (((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S) ×ˢ
        ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S)) := by
    rw [closure_prod_eq]; exact ⟨h₁, h₂⟩
  have hsub : (fun p : WeakDual ℝ X × WeakDual ℝ X ↦ p.1 + p.2) ''
      (((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S) ×ˢ
        ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S)) ⊆
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S := by
    rintro _ ⟨⟨η₁, η₂⟩, ⟨hη₁, hη₂⟩, rfl⟩; rw [mem_preimage, map_add]; exact hS _ hη₁ _ hη₂
  simpa [map_add] using closure_mono hsub
    (image_closure_subset_closure_image continuous_add ⟨_, hprod, rfl⟩)

/-- Weak-* closure of an indexed intersection is contained in the intersection of closures. -/
theorem weakStarClosure_iInter_subset {ι : Type*} (S : ι → Set (StrongDual ℝ X)) :
    weakStarClosure (⋂ i, S i) ⊆ ⋂ i, weakStarClosure (S i) :=
  subset_iInter fun i ↦ weakStarClosure_mono (iInter_subset S i)

/-- If `S ⊆ Metric.closedBall 0 r`, every element of `weakStarClosure S` has norm at most `r`. -/
theorem norm_le_of_mem_weakStarClosure_closedBall {S : Set (StrongDual ℝ X)} {r : ℝ}
    (hS : S ⊆ Metric.closedBall (0 : StrongDual ℝ X) r) {ξ : StrongDual ℝ X}
    (hξ : ξ ∈ weakStarClosure S) : ‖ξ‖ ≤ r := by
  have hmem := weakStarClosure_mono hS hξ
  rw [weakStarClosure_eq_self_of_isClosed (WeakDual.isClosed_closedBall 0 r)] at hmem
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- Weak-* lower semicontinuity of the dual norm under cobounded norms. -/
theorem le_liminf_norm_of_tendsto_weakDual {ξ : ℕ → StrongDual ℝ X} {ξ₀ : StrongDual ℝ X}
    (htend : Tendsto (fun n ↦ StrongDual.toWeakDual (ξ n)) atTop (𝓝 (StrongDual.toWeakDual ξ₀)))
    (hcb : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖ξ n‖)) :
    ‖ξ₀‖ ≤ liminf (fun n ↦ ‖ξ n‖) atTop := by
  set L := liminf (fun n ↦ ‖ξ n‖) atTop
  have hL : 0 ≤ L := le_liminf_of_le hcb (Eventually.of_forall fun n ↦ norm_nonneg (ξ n))
  refine le_of_forall_pos_le_add fun ε hε ↦ ContinuousLinearMap.opNorm_le_bound ξ₀ (by linarith)
    fun x ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hfreq : ∃ᶠ n in atTop, ‖ξ n x‖ ≤ (L + ε) * ‖x‖ :=
    (frequently_lt_of_liminf_lt hcb (lt_add_of_pos_right L hε)).mono fun n hn ↦
      ((ξ n).le_opNorm x).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg x))
  have heval : Tendsto (fun n ↦ ‖ξ n x‖) atTop (𝓝 ‖ξ₀ x‖) :=
    ((WeakDual.continuous_eval continuous_id x).continuousAt.tendsto.comp htend).norm
  obtain ⟨n, hball, hbound⟩ :=
    ((heval.eventually (Metric.ball_mem_nhds ‖ξ₀ x‖ hδ)).and_frequently hfreq).exists
  have hlt := abs_sub_lt_iff.mp (by rwa [← Real.dist_eq])
  linarith

/-- The weak-* × ℝ closure of `S ⊆ StrongDual ℝ X × ℝ` in `WeakDual ℝ X × ℝ`. -/
noncomputable def weakStarClosureProd (S : Set (StrongDual ℝ X × ℝ)) :
    Set (StrongDual ℝ X × ℝ) :=
  (Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ''
    closure ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹' S)

/-- Definitional unfolding of `weakStarClosureProd`. -/
lemma weakStarClosureProd_def (S : Set (StrongDual ℝ X × ℝ)) :
    weakStarClosureProd S = (Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ''
      closure ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹' S) := rfl

/-- Membership characterization for `weakStarClosureProd`. -/
@[simp, grind =] lemma mem_weakStarClosureProd_iff {S : Set (StrongDual ℝ X × ℝ)}
    {p : StrongDual ℝ X × ℝ} : p ∈ weakStarClosureProd S ↔ (StrongDual.toWeakDual p.1, p.2) ∈
      closure ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹' S) := by
  refine ⟨fun ⟨⟨η, α⟩, hηα, hp⟩ ↦ ?_, fun hp ↦
    ⟨(StrongDual.toWeakDual p.1, p.2), hp, Prod.ext (StrongDual.toStrongDual_toWeakDual p.1) rfl⟩⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj hp
  have h1' : StrongDual.toWeakDual p.1 = η := by rw [← h1, WeakDual.toWeakDual_toStrongDual]
  rw [h1', ← h2]; exact hηα

/-- Every subset of `StrongDual ℝ X × ℝ` is contained in its weak-* product closure. -/
theorem subset_weakStarClosureProd {S : Set (StrongDual ℝ X × ℝ)} : S ⊆ weakStarClosureProd S :=
  fun _ hp ↦ mem_weakStarClosureProd_iff.mpr <|
    subset_closure (by simpa [StrongDual.toStrongDual_toWeakDual] using hp)

/-- Weak-* product closure is monotone with respect to set inclusion. -/
theorem weakStarClosureProd_mono {S₁ S₂ : Set (StrongDual ℝ X × ℝ)} (h : S₁ ⊆ S₂) :
    weakStarClosureProd S₁ ⊆ weakStarClosureProd S₂ := fun _ hp ↦
  mem_weakStarClosureProd_iff.mpr (closure_mono (preimage_mono h)
    (mem_weakStarClosureProd_iff.mp hp))

/-- The preimage of `weakStarClosureProd S` in `WeakDual ℝ X × ℝ` is closed. -/
theorem isClosed_preimage_weakStarClosureProd (S : Set (StrongDual ℝ X × ℝ)) :
    IsClosed ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹'
      weakStarClosureProd S) := by
  have heq : (Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹' weakStarClosureProd S =
      closure ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹' S) := by
    ext ⟨η, α⟩; simp [WeakDual.toWeakDual_toStrongDual]
  exact heq ▸ isClosed_closure

/-- A set with closed preimage in `WeakDual ℝ X × ℝ` equals its weak-* product closure. -/
theorem weakStarClosureProd_eq_self_of_isClosed {S : Set (StrongDual ℝ X × ℝ)}
    (hS : IsClosed ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹' S)) :
    weakStarClosureProd S = S := by
  ext ⟨ξ, α⟩
  rw [mem_weakStarClosureProd_iff, hS.closure_eq, mem_preimage, Prod.map_apply, id_eq,
    StrongDual.toStrongDual_toWeakDual]

/-- Weak-* product closure is idempotent. -/
@[simp] theorem weakStarClosureProd_weakStarClosureProd (S : Set (StrongDual ℝ X × ℝ)) :
    weakStarClosureProd (weakStarClosureProd S) = weakStarClosureProd S :=
  weakStarClosureProd_eq_self_of_isClosed (isClosed_preimage_weakStarClosureProd S)

/-- The sequential Painlevé–Kuratowski weak-* outer limit of `F : X → Set (StrongDual ℝ X)`. -/
def seqWeakStarLimsup (F : X → Set (StrongDual ℝ X)) (xBar : X) : Set (StrongDual ℝ X) :=
  {ξ | ∃ (u : ℕ → X) (η : ℕ → StrongDual ℝ X), (∀ n, η n ∈ F (u n)) ∧
    Tendsto u atTop (𝓝 xBar) ∧
    Tendsto (fun n ↦ StrongDual.toWeakDual (η n)) atTop (𝓝 (StrongDual.toWeakDual ξ))}

/-- Definitional unfolding of `seqWeakStarLimsup`. -/
lemma seqWeakStarLimsup_def (F : X → Set (StrongDual ℝ X)) (xBar : X) :
    seqWeakStarLimsup F xBar =
      {ξ | ∃ (u : ℕ → X) (η : ℕ → StrongDual ℝ X), (∀ n, η n ∈ F (u n)) ∧
        Tendsto u atTop (𝓝 xBar) ∧
        Tendsto (fun n ↦ StrongDual.toWeakDual (η n)) atTop (𝓝 (StrongDual.toWeakDual ξ))} := rfl

/-- Membership characterization for `seqWeakStarLimsup`. -/
@[simp, grind =] lemma mem_seqWeakStarLimsup_iff {F : X → Set (StrongDual ℝ X)} {xBar : X}
    {ξ : StrongDual ℝ X} : ξ ∈ seqWeakStarLimsup F xBar ↔
      ∃ (u : ℕ → X) (η : ℕ → StrongDual ℝ X), (∀ n, η n ∈ F (u n)) ∧
        Tendsto u atTop (𝓝 xBar) ∧
        Tendsto (fun n ↦ StrongDual.toWeakDual (η n)) atTop (𝓝 (StrongDual.toWeakDual ξ)) := Iff.rfl

/-- Every element of `F xBar` belongs to `seqWeakStarLimsup F xBar`. -/
theorem subset_seqWeakStarLimsup_self (F : X → Set (StrongDual ℝ X)) (xBar : X) :
    F xBar ⊆ seqWeakStarLimsup F xBar :=
  fun ξ hξ ↦ ⟨fun _ ↦ xBar, fun _ ↦ ξ, fun _ ↦ hξ, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Sequential weak-* outer limit is monotone in the set-valued map. -/
theorem seqWeakStarLimsup_mono {F₁ F₂ : X → Set (StrongDual ℝ X)}
    (h : ∀ x, F₁ x ⊆ F₂ x) (xBar : X) : seqWeakStarLimsup F₁ xBar ⊆ seqWeakStarLimsup F₂ xBar :=
  fun _ ⟨u, η, hη, hu, htend⟩ ↦ ⟨u, η, fun n ↦ h (u n) (hη n), hu, htend⟩

/-- The sequential weak-* outer limit of a constant map lies in its weak-* closure. -/
theorem seqWeakStarLimsup_const_subset_weakStarClosure (S : Set (StrongDual ℝ X)) (xBar : X) :
    seqWeakStarLimsup (fun _ ↦ S) xBar ⊆ weakStarClosure S := fun _ ⟨_, _, hη, _, htend⟩ ↦
  mem_weakStarClosure_iff.mpr <| mem_closure_of_tendsto htend
    (Eventually.of_forall fun n ↦ by simpa [StrongDual.toStrongDual_toWeakDual] using hη n)

end WeakStarClosure

section FiniteDimWeakDual

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- In finite dimension, `StrongDual ℝ X ≃ₗ[ℝ] WeakDual ℝ X` is a homeomorphism. -/
noncomputable def toWeakDualHomeomorph : StrongDual ℝ X ≃ₜ WeakDual ℝ X where
  toEquiv := (StrongDual.toWeakDual (𝕜 := ℝ) (E := X)).toEquiv
  continuous_toFun := NormedSpace.Dual.toWeakDual_continuous
  continuous_invFun := by
    have : FiniteDimensional ℝ (WeakDual ℝ X) :=
      (StrongDual.toWeakDual (𝕜 := ℝ) (E := X)).finiteDimensional
    exact (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)).toLinearMap.continuous_of_finiteDimensional

/-- Forward evaluation of `toWeakDualHomeomorph`. -/
@[simp] lemma toWeakDualHomeomorph_apply (ξ : StrongDual ℝ X) :
    toWeakDualHomeomorph ξ = StrongDual.toWeakDual ξ := rfl

/-- Inverse evaluation of `toWeakDualHomeomorph`. -/
@[simp] lemma toWeakDualHomeomorph_symm_apply (ξ : WeakDual ℝ X) :
    (toWeakDualHomeomorph (X := X)).symm ξ = WeakDual.toStrongDual ξ := rfl

/-- In finite dimension, `StrongDual ℝ X × ℝ` is homeomorphic to `WeakDual ℝ X × ℝ`. -/
noncomputable def toWeakDualProdHomeomorph : (StrongDual ℝ X × ℝ) ≃ₜ (WeakDual ℝ X × ℝ) :=
  (toWeakDualHomeomorph (X := X)).prodCongr (Homeomorph.refl ℝ)

/-- Forward evaluation of `toWeakDualProdHomeomorph`. -/
@[simp] lemma toWeakDualProdHomeomorph_apply (p : StrongDual ℝ X × ℝ) :
    toWeakDualProdHomeomorph p = (StrongDual.toWeakDual p.1, p.2) := rfl

/-- Inverse evaluation of `toWeakDualProdHomeomorph`. -/
@[simp] lemma toWeakDualProdHomeomorph_symm_apply (p : WeakDual ℝ X × ℝ) :
    (toWeakDualProdHomeomorph (X := X)).symm p = (WeakDual.toStrongDual p.1, p.2) := rfl

/-- In finite dimension, weak-* closure coincides with norm closure in `StrongDual ℝ X`. -/
theorem weakStarClosure_eq_closure_of_finiteDimensional (S : Set (StrongDual ℝ X)) :
    weakStarClosure S = closure S := by
  ext ξ; rw [mem_weakStarClosure_iff]
  change (toWeakDualHomeomorph (X := X)) ξ ∈
    closure ((toWeakDualHomeomorph (X := X)).symm ⁻¹' S) ↔ ξ ∈ closure S
  rw [← (toWeakDualHomeomorph (X := X)).symm.preimage_closure]; simp

/-- In finite dimension, weak-* product closure coincides with norm closure. -/
theorem weakStarClosureProd_eq_closure_of_finiteDimensional (S : Set (StrongDual ℝ X × ℝ)) :
    weakStarClosureProd S = closure S := by
  ext p; rw [mem_weakStarClosureProd_iff]
  change (toWeakDualProdHomeomorph (X := X)) p ∈
    closure ((toWeakDualProdHomeomorph (X := X)).symm ⁻¹' S) ↔ p ∈ closure S
  rw [← (toWeakDualProdHomeomorph (X := X)).symm.preimage_closure]; simp

end FiniteDimWeakDual

/-! ### Positive finitely-supported multiplier cone and indexed conic hull -/

section MultiplierCone

/-- The cone of nonnegative finitely supported real multipliers on `T`. -/
def posMultiplierCone (T : Type*) : Set (T →₀ ℝ) := {μ | ∀ t, 0 ≤ μ t}

/-- Definitional unfolding of `posMultiplierCone`. -/
lemma posMultiplierCone_def (T : Type*) : posMultiplierCone T = {μ : T →₀ ℝ | ∀ t, 0 ≤ μ t} := rfl

/-- Membership in `posMultiplierCone T` is pointwise nonnegativity. -/
@[simp, grind =] lemma mem_posMultiplierCone_iff {T : Type*} {μ : T →₀ ℝ} :
    μ ∈ posMultiplierCone T ↔ ∀ t, 0 ≤ μ t := Iff.rfl

/-- Zero belongs to `posMultiplierCone T`. -/
theorem zero_mem_posMultiplierCone (T : Type*) : (0 : T →₀ ℝ) ∈ posMultiplierCone T :=
  fun _ ↦ le_rfl

/-- `posMultiplierCone T` is closed under addition. -/
theorem add_mem_posMultiplierCone {T : Type*} {μ₁ μ₂ : T →₀ ℝ}
    (h₁ : μ₁ ∈ posMultiplierCone T) (h₂ : μ₂ ∈ posMultiplierCone T) :
    μ₁ + μ₂ ∈ posMultiplierCone T := fun t ↦ add_nonneg (h₁ t) (h₂ t)

/-- `posMultiplierCone T` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_posMultiplierCone {T : Type*} {c : ℝ} {μ : T →₀ ℝ}
    (hc : 0 ≤ c) (hμ : μ ∈ posMultiplierCone T) : c • μ ∈ posMultiplierCone T :=
  fun t ↦ mul_nonneg hc (hμ t)

end MultiplierCone

section IndexedConicHull

variable {T E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The finite linear combination of `v : T → E` weighted by `μ : T →₀ ℝ`. -/
def finsuppCombo (v : T → E) (μ : T →₀ ℝ) : E := μ.sum fun t c ↦ c • v t

/-- Definitional unfolding of `finsuppCombo`. -/
lemma finsuppCombo_def (v : T → E) (μ : T →₀ ℝ) :
    finsuppCombo v μ = μ.sum fun t c ↦ c • v t := rfl

/-- `finsuppCombo` vanishes at zero. -/
@[simp, grind =] lemma finsuppCombo_zero (v : T → E) : finsuppCombo v (0 : T →₀ ℝ) = 0 := by
  simp [finsuppCombo]

/-- `finsuppCombo` is additive in the multiplier. -/
@[simp, grind =] lemma finsuppCombo_add (v : T → E) (μ₁ μ₂ : T →₀ ℝ) :
    finsuppCombo v (μ₁ + μ₂) = finsuppCombo v μ₁ + finsuppCombo v μ₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- `finsuppCombo` is homogeneous in the multiplier. -/
@[simp, grind =] lemma finsuppCombo_smul (v : T → E) (c : ℝ) (μ : T →₀ ℝ) :
    finsuppCombo v (c • μ) = c • finsuppCombo v μ := by
  classical
  simp only [finsuppCombo, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_subset Finsupp.support_smul
    (fun _ _ ht ↦ by simp [Finsupp.notMem_support_iff.mp ht])]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_smul]

/-- `finsuppCombo` on a single-point multiplier is scalar multiplication. -/
@[simp, grind =] lemma finsuppCombo_single (v : T → E) (t : T) (c : ℝ) :
    finsuppCombo v (Finsupp.single t c) = c • v t := by
  simp [finsuppCombo, Finsupp.sum_single_index]

/-- Any `ℝ`-linear map commutes with `finsuppCombo`. -/
theorem map_finsuppCombo {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (v : T → E) (μ : T →₀ ℝ) : L (finsuppCombo v μ) = finsuppCombo (L ∘ v) μ := by
  simp [finsuppCombo, Finsupp.sum, map_sum, map_smul]

/-- Evaluation of a `StrongDual ℝ X` finitely supported combination at `d : X`. -/
theorem apply_finsuppCombo {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (v : T → StrongDual ℝ X) (μ : T →₀ ℝ) (d : X) :
    finsuppCombo v μ d = μ.sum fun t c ↦ c * v t d := by
  simp [finsuppCombo, Finsupp.sum, smul_eq_mul]

/-- `finsuppCombo` into a product space computes componentwise. -/
theorem finsuppCombo_prod {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (v : T → E₁) (w : T → E₂) (μ : T →₀ ℝ) :
    finsuppCombo (fun t ↦ (v t, w t)) μ = (finsuppCombo v μ, finsuppCombo w μ) := by
  refine Prod.ext ?_ ?_
  · simpa [Function.comp_def] using map_finsuppCombo (LinearMap.fst ℝ E₁ E₂) (fun t ↦ (v t, w t)) μ
  · simpa [Function.comp_def] using map_finsuppCombo (LinearMap.snd ℝ E₁ E₂) (fun t ↦ (v t, w t)) μ

/-- The conic hull of an indexed family `v : T → E` over `I ⊆ T`. -/
def indexedConicHull (v : T → E) (I : Set T) : Set E :=
  {w | ∃ μ ∈ posMultiplierCone T, (μ.support : Set T) ⊆ I ∧ finsuppCombo v μ = w}

/-- Definitional unfolding of `indexedConicHull`. -/
lemma indexedConicHull_def (v : T → E) (I : Set T) :
    indexedConicHull v I =
      {w | ∃ μ ∈ posMultiplierCone T, (μ.support : Set T) ⊆ I ∧ finsuppCombo v μ = w} := rfl

/-- Membership characterization for `indexedConicHull`. -/
@[simp, grind =] lemma mem_indexedConicHull_iff {v : T → E} {I : Set T} {w : E} :
    w ∈ indexedConicHull v I ↔
      ∃ μ ∈ posMultiplierCone T, (μ.support : Set T) ⊆ I ∧ finsuppCombo v μ = w := Iff.rfl

/-- Zero belongs to `indexedConicHull v I`. -/
theorem zero_mem_indexedConicHull (v : T → E) (I : Set T) : (0 : E) ∈ indexedConicHull v I :=
  ⟨0, zero_mem_posMultiplierCone T, by simp, finsuppCombo_zero v⟩

/-- Every generator `v t` (`t ∈ I`) belongs to `indexedConicHull v I`. -/
theorem mem_indexedConicHull_of_mem {v : T → E} {I : Set T} {t : T} (ht : t ∈ I) :
    v t ∈ indexedConicHull v I := by
  classical
  refine ⟨Finsupp.single t (1 : ℝ), fun s ↦ ?_,
    fun _ hs ↦ (by simpa using hs : _ = t) ▸ ht, by simp⟩
  by_cases h : t = s
  · subst h; rw [Finsupp.single_eq_same]; exact zero_le_one
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]

/-- `indexedConicHull v I` is closed under addition. -/
theorem add_mem_indexedConicHull {v : T → E} {I : Set T} {w₁ w₂ : E}
    (h₁ : w₁ ∈ indexedConicHull v I) (h₂ : w₂ ∈ indexedConicHull v I) :
    w₁ + w₂ ∈ indexedConicHull v I := by
  classical
  obtain ⟨μ₁, hμ₁, hsupp₁, rfl⟩ := h₁; obtain ⟨μ₂, hμ₂, hsupp₂, rfl⟩ := h₂
  exact ⟨μ₁ + μ₂, add_mem_posMultiplierCone hμ₁ hμ₂,
    fun _ ht ↦ (Finset.mem_union.mp (Finsupp.support_add ht)).elim (hsupp₁ ·) (hsupp₂ ·),
    finsuppCombo_add v μ₁ μ₂⟩

/-- `indexedConicHull v I` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_indexedConicHull {v : T → E} {I : Set T} {c : ℝ} {w : E}
    (hc : 0 ≤ c) (hw : w ∈ indexedConicHull v I) : c • w ∈ indexedConicHull v I := by
  obtain ⟨μ, hμ, hsupp, rfl⟩ := hw
  exact ⟨c • μ, smul_mem_posMultiplierCone hc hμ,
    (Finset.coe_subset.mpr Finsupp.support_smul).trans hsupp, finsuppCombo_smul v c μ⟩

/-- `indexedConicHull v I` is convex. -/
theorem convex_indexedConicHull (v : T → E) (I : Set T) : Convex ℝ (indexedConicHull v I) :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦
    add_mem_indexedConicHull (smul_mem_indexedConicHull ha h₁) (smul_mem_indexedConicHull hb h₂)

/-- `indexedConicHull v I` is monotone in `I`. -/
theorem indexedConicHull_mono {v : T → E} {I₁ I₂ : Set T} (h : I₁ ⊆ I₂) :
    indexedConicHull v I₁ ⊆ indexedConicHull v I₂ :=
  fun _ ⟨μ, hμ, hsupp, hw⟩ ↦ ⟨μ, hμ, hsupp.trans h, hw⟩

private lemma finsuppCombo_mem_convexCone_of_nonempty {v : T → E} {C : ConvexCone ℝ E}
    {μ : T →₀ ℝ} (hμ : μ ∈ posMultiplierCone T) (hμ0 : μ ≠ 0)
    (hgen : ∀ t ∈ μ.support, v t ∈ C) : finsuppCombo v μ ∈ C := by
  classical
  have hsum : ∀ s : Finset T, s.Nonempty → (∀ t ∈ s, μ t • v t ∈ C) →
      (s.sum fun t ↦ μ t • v t) ∈ C := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro hne; exact False.elim (Finset.not_nonempty_empty hne)
    | insert a s ha ih =>
      intro _ hs; rw [Finset.sum_insert ha]
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · simpa using hs a (Finset.mem_insert_self a ∅)
      · exact C.add_mem (hs a (Finset.mem_insert_self a s))
          (ih hsne fun t ht ↦ hs t (Finset.mem_insert_of_mem ht))
  exact hsum μ.support (Finsupp.support_nonempty_iff.mpr hμ0) fun t ht ↦
    C.smul_mem (lt_of_le_of_ne (hμ t) (Ne.symm (Finsupp.mem_support_iff.mp ht))) (hgen t ht)

/-- `indexedConicHull v I` equals the carrier of `PointedCone.hull ℝ (v '' I)`. -/
theorem indexedConicHull_eq_pointedCone_hull (v : T → E) (I : Set T) :
    indexedConicHull v I = (PointedCone.hull ℝ (v '' I) : Set E) := by
  apply subset_antisymm
  · rintro _ ⟨μ, hμ, hsupp, rfl⟩; rw [finsuppCombo_def, Finsupp.sum]
    exact Submodule.sum_mem _ fun t ht ↦
      Submodule.smul_mem _ (⟨μ t, hμ t⟩ : ℝ≥0) (PointedCone.subset_hull ⟨t, hsupp ht, rfl⟩)
  · let K : PointedCone ℝ E :=
      PointedCone.ofConeComb (indexedConicHull v I) ⟨0, zero_mem_indexedConicHull v I⟩
        (fun _ hx _ hy _ ha _ hb ↦ add_mem_indexedConicHull
          (smul_mem_indexedConicHull ha hx) (smul_mem_indexedConicHull hb hy))
    have hle : PointedCone.hull ℝ (v '' I) ≤ K :=
      Submodule.span_le.mpr (by rintro _ ⟨t, ht, rfl⟩; exact mem_indexedConicHull_of_mem ht)
    exact hle

/-- `indexedConicHull v I` equals the carrier of `ConvexCone.hull ℝ (insert 0 (v '' I))`. -/
theorem indexedConicHull_eq_convexCone_hull (v : T → E) (I : Set T) :
    indexedConicHull v I = (ConvexCone.hull ℝ (insert (0 : E) (v '' I)) : Set E) := by
  apply subset_antisymm
  · rintro _ ⟨μ, hμ, hsupp, rfl⟩
    by_cases hμ0 : μ = 0
    · subst hμ0; simpa using ConvexCone.subset_hull (R := ℝ) (mem_insert (0 : E) (v '' I))
    · exact finsuppCombo_mem_convexCone_of_nonempty hμ hμ0 fun t ht ↦
        ConvexCone.subset_hull (mem_insert_of_mem 0 ⟨t, hsupp ht, rfl⟩)
  · let K : ConvexCone ℝ E :=
      { carrier := indexedConicHull v I
        smul_mem' := fun _ hc _ hw ↦ smul_mem_indexedConicHull hc.le hw
        add_mem' := fun _ h₁ _ h₂ ↦ add_mem_indexedConicHull h₁ h₂ }
    refine ConvexCone.hull_min (C := K) ?_
    rintro w (rfl | ⟨t, ht, rfl⟩)
    · exact zero_mem_indexedConicHull v I
    · exact mem_indexedConicHull_of_mem ht

private lemma preimage_indexedConicHull_linearEquiv {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (e : F ≃ₗ[ℝ] E) (v : T → E) (I : Set T) :
    e ⁻¹' indexedConicHull v I = indexedConicHull (fun t ↦ e.symm (v t)) I := by
  ext y; simp only [mem_preimage, mem_indexedConicHull_iff]
  refine ⟨fun ⟨μ, hμ, hsupp, hsum⟩ ↦ ⟨μ, hμ, hsupp, ?_⟩,
    fun ⟨μ, hμ, hsupp, hsum⟩ ↦ ⟨μ, hμ, hsupp, ?_⟩⟩
  · calc finsuppCombo (fun t ↦ e.symm (v t)) μ
        = e.symm.toLinearMap (finsuppCombo v μ) := (map_finsuppCombo e.symm.toLinearMap v μ).symm
      _ = y := by rw [hsum]; exact e.symm_apply_apply y
  · calc finsuppCombo v μ
        = finsuppCombo (fun t ↦ e (e.symm (v t))) μ := by simp
      _ = e.toLinearMap (finsuppCombo (fun t ↦ e.symm (v t)) μ) :=
          (map_finsuppCombo e.toLinearMap _ μ).symm
      _ = e y := by rw [hsum]; rfl

end IndexedConicHull

section DualConicBounds

variable {T X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `v t d ≤ 0` for all `t ∈ I`, then `ξ d ≤ 0` on
`weakStarClosure (indexedConicHull v I)`. -/
theorem apply_nonpos_of_mem_weakStarClosure_indexedConicHull {v : T → StrongDual ℝ X}
    {I : Set T} {d : X} (hv : ∀ t ∈ I, v t d ≤ 0) :
    ∀ ξ ∈ weakStarClosure (indexedConicHull v I), ξ d ≤ 0 := fun _ hξ ↦ by
  have hcl : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹'
      {η : StrongDual ℝ X | η d ≤ 0}) :=
    isClosed_le (WeakDual.continuous_eval continuous_id d) continuous_const
  have hsub : indexedConicHull v I ⊆ {η : StrongDual ℝ X | η d ≤ 0} := by
    rintro _ ⟨μ, hμ, hsupp, rfl⟩; rw [mem_ofPred_eq, apply_finsuppCombo]
    exact Finsupp.sum_nonpos fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (hμ t) (hv t (hsupp ht))
  have hmem := weakStarClosure_mono hsub hξ
  rwa [weakStarClosure_eq_self_of_isClosed hcl] at hmem

/-- If `c ≥ 0` and `c * ‖v t‖ ≤ -(v t d)` for all `t ∈ I`, then `c * ‖ξ‖ ≤ -(ξ d)` on
`weakStarClosure (indexedConicHull v I)`. -/
theorem mul_norm_le_neg_apply_of_mem_weakStarClosure_indexedConicHull {v : T → StrongDual ℝ X}
    {I : Set T} {d : X} {c : ℝ} (hc : 0 ≤ c) (hv : ∀ t ∈ I, c * ‖v t‖ ≤ -(v t d)) :
    ∀ ξ ∈ weakStarClosure (indexedConicHull v I), c * ‖ξ‖ ≤ -(ξ d) := fun _ hξ ↦ by
  set S : Set (StrongDual ℝ X) := {η | c * ‖η‖ ≤ -(η d)}
  have hcl : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S) := by
    have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S =
        {η : WeakDual ℝ X | 0 ≤ -(η d)} ∩
          ⋂ x : X, {η : WeakDual ℝ X | c * ‖η x‖ ≤ -(η d) * ‖x‖} := by
      ext η; simp only [mem_preimage, mem_ofPred_eq, S, mem_inter_iff, mem_iInter,
        WeakDual.toStrongDual_apply]
      refine ⟨fun h ↦ ⟨le_trans (mul_nonneg hc (norm_nonneg _)) h, fun x ↦ ?_⟩, fun ⟨h0, hx⟩ ↦ ?_⟩
      · calc c * ‖η x‖ ≤ c * (‖WeakDual.toStrongDual η‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left ((WeakDual.toStrongDual η).le_opNorm x) hc
          _ = (c * ‖WeakDual.toStrongDual η‖) * ‖x‖ := by ring
          _ ≤ -(η d) * ‖x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg x)
      · rcases eq_or_lt_of_le hc with rfl | hcpos
        · simpa using h0
        · refine (le_div_iff₀' hcpos).mp
            (ContinuousLinearMap.opNorm_le_bound _ (div_nonneg h0 hc) fun x ↦
              (mul_le_mul_iff_right₀ hcpos).mp ?_)
          calc c * ‖η x‖ ≤ -(η d) * ‖x‖ := hx x
            _ = c * (-(η d) / c * ‖x‖) := by rw [← mul_assoc, mul_div_cancel₀ _ hcpos.ne']
    rw [heq]
    exact (isClosed_le continuous_const (WeakDual.continuous_eval continuous_id d).neg).inter <|
      isClosed_iInter fun x ↦ isClosed_le
        (continuous_const.mul (WeakDual.continuous_eval continuous_id x).norm)
        ((WeakDual.continuous_eval continuous_id d).neg.mul continuous_const)
  have hsub : indexedConicHull v I ⊆ S := by
    rintro _ ⟨μ, hμ, hsupp, rfl⟩; rw [mem_ofPred_eq, apply_finsuppCombo, finsuppCombo_def]
    calc c * ‖μ.sum fun t a ↦ a • v t‖
        ≤ c * (μ.sum fun t a ↦ ‖a • v t‖) := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc
      _ = μ.sum fun t a ↦ a * (c * ‖v t‖) := by
          rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hμ t)]; ring
      _ ≤ μ.sum fun t a ↦ a * (-(v t d)) :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hv t (hsupp ht)) (hμ t)
      _ = -(μ.sum fun t a ↦ a * v t d) := by simp [Finsupp.sum, Finset.sum_neg_distrib]
  have hmem := weakStarClosure_mono hsub hξ
  rwa [weakStarClosure_eq_self_of_isClosed hcl] at hmem

end DualConicBounds

/-! ### Carathéodory conic representation and closedness of conic hulls -/

section CaratheodoryAndClosedness

/-- **Conic Carathéodory representation**: every element of `indexedConicHull v I` is a
nonnegative combination of a linearly independent finite subfamily of `{v t | t ∈ I}`. -/
theorem exists_linearIndependent_finsuppCombo_of_mem_indexedConicHull
    {T E : Type*} [AddCommGroup E] [Module ℝ E] {v : T → E} {I : Set T} {w : E}
    (hw : w ∈ indexedConicHull v I) :
    ∃ μ ∈ posMultiplierCone T, (μ.support : Set T) ⊆ I ∧
      LinearIndependent ℝ (fun t : μ.support ↦ v t) ∧ finsuppCombo v μ = w := by
  classical
  have hstrong : ∀ n : ℕ, ∀ μ ∈ posMultiplierCone T, (μ.support : Set T) ⊆ I →
      μ.support.card = n → finsuppCombo v μ = w →
      ∃ μ' ∈ posMultiplierCone T, (μ'.support : Set T) ⊆ I ∧
        LinearIndependent ℝ (fun t : μ'.support ↦ v t) ∧ finsuppCombo v μ' = w := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro μ hμ hsupp hcard hsum
      by_cases hli : LinearIndependent ℝ (fun t : μ.support ↦ v t)
      · exact ⟨μ, hμ, hsupp, hli, hsum⟩
      · obtain ⟨g₀, hg₀_sum, ⟨t₀, ht₀_ne⟩⟩ := Fintype.not_linearIndependent_iff.mp hli
        obtain ⟨g, hg_sum, t₁, ht₁_pos⟩ :
            ∃ g : μ.support → ℝ, (∑ t : μ.support, g t • v t.val = 0) ∧
              ∃ t₁ : μ.support, 0 < g t₁ := by
          rcases lt_or_gt_of_ne ht₀_ne with hlt | hgt
          · exact ⟨-g₀, by simpa [neg_smul, Finset.sum_neg_distrib] using congrArg Neg.neg hg₀_sum,
              t₀, neg_pos.mpr hlt⟩
          · exact ⟨g₀, hg₀_sum, t₀, hgt⟩
        let Spos : Finset μ.support := Finset.univ.filter fun t ↦ 0 < g t
        obtain ⟨tStar, htStar_mem, htStar_min⟩ := Spos.exists_min_image
          (fun t : μ.support ↦ μ t.val / g t) ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ht₁_pos⟩⟩
        have hgStar_pos : 0 < g tStar := (Finset.mem_filter.mp htStar_mem).2
        have hr_pos : 0 < μ tStar.val / g tStar :=
          div_pos (lt_of_le_of_ne (hμ tStar.val)
            (Ne.symm (Finsupp.mem_support_iff.mp tStar.property)))
            hgStar_pos
        let r : ℝ := μ tStar.val / g tStar
        let μ' : T →₀ ℝ := Finsupp.onFinset μ.support
          (fun t ↦ if ht : t ∈ μ.support then μ t - r * g ⟨t, ht⟩ else 0)
          (fun _ ht ↦ by by_contra hnot; exact ht (dite_eq_right hnot))
        have hμ'_pos : μ' ∈ posMultiplierCone T := fun t ↦ by
          change 0 ≤ if ht : t ∈ μ.support then μ t - r * g ⟨t, ht⟩ else 0
          split_ifs with ht
          · by_cases hgt : 0 < g ⟨t, ht⟩
            · linarith [(le_div_iff₀ hgt).mp
                (htStar_min ⟨t, ht⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))]
            · push Not at hgt; linarith [mul_nonpos_of_nonneg_of_nonpos hr_pos.le hgt, hμ t]
          · exact le_rfl
        have hμ'_sub : μ'.support ⊆ μ.support := fun _ ht ↦ by
          by_contra hnot; exact Finsupp.mem_support_iff.mp ht (dite_eq_right hnot)
        have htStar_notMem : tStar.val ∉ μ'.support := by
          rw [Finsupp.mem_support_iff]
          change ¬ (if ht : tStar.val ∈ μ.support then μ tStar.val - r * g ⟨tStar.val, ht⟩ else 0) ≠
            0
          rw [dite_eq_left tStar.property]; simp [r, div_mul_cancel₀ _ hgStar_pos.ne']
        have hlt_card : μ'.support.card < n := by
          rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hμ'_sub, fun heq ↦ htStar_notMem (by rw [heq]; exact tStar.property)⟩)
        have hμ'_sum : finsuppCombo v μ' = w := by
          rw [← hsum, finsuppCombo_def, finsuppCombo_def, Finsupp.sum, Finsupp.sum,
            Finset.sum_subset hμ'_sub (fun _ _ ht ↦ by simp [Finsupp.notMem_support_iff.mp ht])]
          have hrewrite : (∑ t ∈ μ.support, μ' t • v t) =
              (∑ t ∈ μ.support, μ t • v t) - r • (∑ t : μ.support, g t • v t.val) := by
            rw [Finset.smul_sum, ← Finset.sum_coe_sort μ.support (fun t ↦ μ' t • v t),
              ← Finset.sum_coe_sort μ.support (fun t ↦ μ t • v t), ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            change (if ht : t.val ∈ μ.support then μ t.val - r * g ⟨t.val, ht⟩ else 0) • v t.val = _
            rw [dite_eq_left t.property, sub_smul, smul_smul]
          rw [hrewrite, hg_sum, smul_zero, sub_zero]
        exact ih μ'.support.card hlt_card μ' hμ'_pos
          ((Finset.coe_subset.mpr hμ'_sub).trans hsupp) rfl hμ'_sum
  obtain ⟨μ, hμ, hsupp, hsum⟩ := hw; exact hstrong μ.support.card μ hμ hsupp rfl hsum

/-- **Conic Carathéodory theorem**: in a finite-dimensional real vector space `E`, every element
of `indexedConicHull v I` uses at most `Module.finrank ℝ E` generators from `I`. -/
theorem mem_indexedConicHull_iff_exists_card_le_finrank
    {T E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    {v : T → E} {I : Set T} {w : E} : w ∈ indexedConicHull v I ↔
      ∃ μ ∈ posMultiplierCone T, (μ.support : Set T) ⊆ I ∧
        μ.support.card ≤ Module.finrank ℝ E ∧ finsuppCombo v μ = w := by
  refine ⟨fun hw ↦ ?_, fun ⟨μ, hμ, hsupp, _, hsum⟩ ↦ ⟨μ, hμ, hsupp, hsum⟩⟩
  obtain ⟨μ, hμ, hsupp, hli, hsum⟩ :=
    exists_linearIndependent_finsuppCombo_of_mem_indexedConicHull hw
  exact ⟨μ, hμ, hsupp, by simpa [Fintype.card_coe] using hli.fintype_card_le_finrank, hsum⟩

private lemma pointedCone_hull_eq_zero_union_pos_smul_convexHull
    {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) : (PointedCone.hull ℝ K : Set E) =
      {0} ∪ {w | ∃ r : ℝ, 0 < r ∧ ∃ c ∈ convexHull ℝ K, r • c = w} := by
  classical
  ext w; rw [SetLike.mem_coe, PointedCone.mem_hull_set, mem_union, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨μ, hμK, hμ0, rfl⟩; set s : ℝ := μ.support.sum μ
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun x _ ↦ hμ0 x) with hs_eq | hs_pos
    · left
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hμ0 x)).mp hs_eq.symm
      exact Finset.sum_eq_zero fun x hx ↦ by simp [hall x hx]
    · right
      refine ⟨s, hs_pos, μ.support.sum (fun x ↦ (μ x / s) • x), ?_, ?_⟩
      · exact (convex_convexHull ℝ K).sum_mem (fun x _ ↦ div_nonneg (hμ0 x) hs_pos.le)
          (by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, mul_inv_cancel₀ hs_pos.ne'])
          (fun x hx ↦ subset_convexHull ℝ K (hμK hx))
      · rw [Finset.smul_sum, Finsupp.sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
  · rintro (rfl | ⟨r, hr, c, hc, rfl⟩)
    · exact ⟨0, by simp, fun _ ↦ le_rfl, by simp⟩
    · exact PointedCone.mem_hull_set.mp ((PointedCone.hull ℝ K).smul_mem hr.le
        (convexHull_min PointedCone.subset_hull (PointedCone.hull ℝ K).convex hc))

/-- **Closedness of a compact conic hull**: if `K` is compact in a finite-dimensional real normed
space and `0 ∉ convexHull ℝ K`, then `PointedCone.hull ℝ K` is closed. -/
theorem isClosed_pointedCone_hull_of_isCompact_of_zero_notMem_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (h0 : (0 : E) ∉ convexHull ℝ K) :
    IsClosed (PointedCone.hull ℝ K : Set E) := by
  have hC : IsCompact (convexHull ℝ K) := hK.convexHull
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hC.isClosed.isOpen_compl.mem_nhds h0)
  have hδ_le : ∀ c ∈ convexHull ℝ K, δ ≤ ‖c‖ := fun c hc ↦ by
    by_contra hlt; push Not at hlt
    exact hball (by simpa [Metric.mem_ball, dist_zero_right] using hlt) hc
  refine isSeqClosed_iff_isClosed.mp fun u w hu htend ↦ ?_
  by_cases hw0 : w = 0
  · exact hw0 ▸ (PointedCone.hull ℝ K).zero_mem
  · obtain ⟨N, hN⟩ := eventually_atTop.mp ((htend.eventually (isOpen_ne.mem_nhds hw0)).and
      (htend.norm.eventually (ge_mem_nhds (lt_add_one ‖w‖))))
    have hrep : ∀ k : ℕ, ∃ r ∈ Icc (0 : ℝ) ((‖w‖ + 1) / δ),
        ∃ c ∈ convexHull ℝ K, r • c = u (k + N) := fun k ↦ by
      have hk := hN (k + N) (Nat.le_add_left N k); have hmem := hu (k + N)
      rw [pointedCone_hull_eq_zero_union_pos_smul_convexHull] at hmem
      rcases hmem with hzero | ⟨r, hr, c, hc, hrc⟩
      · exact False.elim (hk.1 hzero)
      · refine ⟨r, ⟨hr.le, (le_div_iff₀ hδ_pos).mpr ?_⟩, c, hc, hrc⟩
        calc r * δ ≤ r * ‖c‖ := mul_le_mul_of_nonneg_left (hδ_le c hc) hr.le
          _ = ‖u (k + N)‖ := by rw [← hrc, norm_smul, Real.norm_of_nonneg hr.le]
          _ ≤ ‖w‖ + 1 := hk.2
    choose r hr c hc hrc using hrep
    obtain ⟨⟨r₀, c₀⟩, ⟨hr₀, hc₀⟩, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_Icc.prod hC).tendsto_subseq (x := fun k ↦ (r k, c k)) fun k ↦ ⟨hr k, hc k⟩
    have hsmul_tend : Tendsto (fun k ↦ r (φ k) • c (φ k)) atTop (𝓝 (r₀ • c₀)) :=
      (continuous_fst.smul continuous_snd).continuousAt.tendsto.comp hφ_tend
    rw [show (fun k ↦ r (φ k) • c (φ k)) = (fun k ↦ u (φ k + N)) from funext fun k ↦ hrc (φ k)]
      at hsmul_tend
    rw [tendsto_nhds_unique (htend.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop))
      hsmul_tend]
    exact (PointedCone.hull ℝ K).smul_mem hr₀.1
      (convexHull_min PointedCone.subset_hull (PointedCone.hull ℝ K).convex hc₀)

/-- **Closedness of an indexed compact conic hull**: if `v '' I` is compact and
`0 ∉ convexHull ℝ (v '' I)` in a finite-dimensional real normed space, then
`indexedConicHull v I` is closed. -/
theorem isClosed_indexedConicHull_of_isCompact_of_zero_notMem_convexHull
    {T E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : T → E} {I : Set T} (hK : IsCompact (v '' I))
    (h0 : (0 : E) ∉ convexHull ℝ (v '' I)) : IsClosed (indexedConicHull v I) :=
  indexedConicHull_eq_pointedCone_hull v I ▸
    isClosed_pointedCone_hull_of_isCompact_of_zero_notMem_convexHull hK h0

/-- If `K` is compact in a finite-dimensional real normed space and `φ k ≤ -δ` (`δ > 0`) on `K`
for a continuous linear functional `φ`, then `PointedCone.hull ℝ K` is closed. -/
theorem isClosed_conicHull_of_isCompact_of_forall_apply_le_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {φ : E →L[ℝ] ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ : ∀ k ∈ K, φ k ≤ -δ) : IsClosed (PointedCone.hull ℝ K : Set E) := by
  refine isClosed_pointedCone_hull_of_isCompact_of_zero_notMem_convexHull hK fun h0 ↦ ?_
  have hsub : convexHull ℝ K ⊆ {x : E | φ x ≤ -δ} :=
    convexHull_min hφ ((convex_Iic (-δ)).linear_preimage φ.toLinearMap)
  have hle : φ 0 ≤ -δ := hsub h0
  rw [map_zero] at hle; linarith

/-- Every finitely generated conic hull in a Hausdorff real topological vector space is closed. -/
theorem isClosed_indexedConicHull_of_finite
    {T E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {v : T → E} {I : Set T} (hI : I.Finite) :
    IsClosed (indexedConicHull v I) := by
  let V : Submodule ℝ E := Submodule.span ℝ (v '' I)
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (hI.image v)
  let S : Set V := ((↑) : V → E) ⁻¹' (v '' I)
  let C : PointedCone ℝ V := PointedCone.hull ℝ S
  have hC_closed : IsClosed (C : Set V) := by
    have hC_fg : C.FG := Submodule.fg_span ((hI.image v).preimage Subtype.val_injective.injOn)
    obtain ⟨s, hs⟩ := hC_fg.cone_dualFG
    rw [← hs]; exact PointedCone.isClosed_dual fun f ↦ f.continuous_of_finiteDimensional
  have himg_closed : IsClosed (((↑) : V → E) '' (C : Set V)) :=
    V.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isClosedMap (C : Set V) hC_closed
  have heq : ((↑) : V → E) '' (C : Set V) = indexedConicHull v I := by
    rw [indexedConicHull_eq_pointedCone_hull]; ext w; constructor
    · rintro ⟨_, hx, rfl⟩
      have hmap : C ≤ Submodule.comap (V.subtype.restrictScalars ℝ≥0)
          (PointedCone.hull ℝ (v '' I)) :=
        Submodule.span_le.mpr fun _ hy ↦ PointedCone.subset_hull hy
      exact hmap hx
    · intro hw
      have hmap : PointedCone.hull ℝ (v '' I) ≤ Submodule.map (V.subtype.restrictScalars ℝ≥0) C :=
        Submodule.span_le.mpr fun y hy ↦
          ⟨⟨y, Submodule.subset_span hy⟩, PointedCone.subset_hull hy, rfl⟩
      exact hmap hw
  exact heq ▸ himg_closed

/-- Every finitely generated conic hull in `StrongDual ℝ X` is weak-* closed. -/
theorem isClosed_preimage_toStrongDual_indexedConicHull_of_finite
    {T X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {v : T → StrongDual ℝ X} {I : Set T} (hI : I.Finite) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' indexedConicHull v I) := by
  rw [preimage_indexedConicHull_linearEquiv (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) v I]
  exact @isClosed_indexedConicHull_of_finite T (WeakDual ℝ X) _ _ _ _ _
    (WeakDual.instContinuousSMul ℝ) _ I hI

/-- Every finitely generated conic hull in `StrongDual ℝ X` equals its weak-* closure. -/
theorem weakStarClosure_indexedConicHull_eq_of_finite
    {T X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {v : T → StrongDual ℝ X} {I : Set T} (hI : I.Finite) :
    weakStarClosure (indexedConicHull v I) = indexedConicHull v I :=
  weakStarClosure_eq_self_of_isClosed (isClosed_preimage_toStrongDual_indexedConicHull_of_finite hI)

/-- Every finitely generated conic hull in `StrongDual ℝ X × ℝ` is weak-* × ℝ closed. -/
theorem isClosed_preimage_prod_indexedConicHull_of_finite
    {T X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {v : T → StrongDual ℝ X × ℝ} {I : Set T} (hI : I.Finite) :
    IsClosed ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹'
      indexedConicHull v I) := by
  let e : (WeakDual ℝ X × ℝ) ≃ₗ[ℝ] (StrongDual ℝ X × ℝ) :=
    LinearEquiv.prodCongr (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) (LinearEquiv.refl ℝ ℝ)
  change IsClosed (e ⁻¹' indexedConicHull v I)
  rw [preimage_indexedConicHull_linearEquiv e v I]
  have hsmul : ContinuousSMul ℝ (WeakDual ℝ X × ℝ) := by
    let _ : ContinuousSMul ℝ (WeakDual ℝ X) := WeakDual.instContinuousSMul ℝ
    exact Prod.continuousSMul
  exact @isClosed_indexedConicHull_of_finite T (WeakDual ℝ X × ℝ) _ _ _ _ _ hsmul _ I hI

/-- Every finitely generated conic hull in `StrongDual ℝ X × ℝ` equals its weak-* closure. -/
theorem weakStarClosureProd_indexedConicHull_eq_of_finite
    {T X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {v : T → StrongDual ℝ X × ℝ} {I : Set T} (hI : I.Finite) :
    weakStarClosureProd (indexedConicHull v I) = indexedConicHull v I :=
  weakStarClosureProd_eq_self_of_isClosed (isClosed_preimage_prod_indexedConicHull_of_finite hI)

end CaratheodoryAndClosedness

/-! ### Linear infinite Farkas lemmas via weak-* Hahn–Banach separation -/

section LinearInfiniteFarkas

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every continuous linear functional on `WeakDual ℝ X × ℝ` has the form
`(ξ, α) ↦ ξ d + r * α`. -/
theorem exists_eval_eq_of_strongDual_weakDual_prod (Φ : StrongDual ℝ (WeakDual ℝ X × ℝ)) :
    ∃ (d : X) (r : ℝ), ∀ (ξ : WeakDual ℝ X) (α : ℝ), Φ (ξ, α) = ξ d + r * α := by
  obtain ⟨d, hd⟩ := WeakDual.exists_forall_apply_eq_apply
    (Φ.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ X) ℝ))
  refine ⟨d, Φ (0, 1), fun ξ α ↦ ?_⟩
  have hsplit : (ξ, α) = (ξ, (0 : ℝ)) + α • ((0 : WeakDual ℝ X), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, smul_eq_mul, mul_comm]; exact congrArg (· + Φ (0, 1) * α) (hd ξ)

/-- Weak-* strict hyperplane separation of `ξ ∉ weakStarClosure S` from a convex set `S`. -/
theorem exists_weakStar_sep_of_notMem_weakStarClosure {S : Set (StrongDual ℝ X)}
    (hS : Convex ℝ S) {ξ : StrongDual ℝ X} (hξ : ξ ∉ weakStarClosure S) :
    ∃ (d : X) (u : ℝ), (∀ η ∈ weakStarClosure S, η d < u) ∧ u < ξ d := by
  obtain ⟨φ, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point
    (convex_preimage_toStrongDual hS).closure isClosed_closure
    (by simpa [mem_weakStarClosure_iff] using hξ)
  obtain ⟨d, hd⟩ := WeakDual.exists_forall_apply_eq_apply φ
  refine ⟨d, u, fun η hη ↦ ?_, ?_⟩
  · simpa [hd, StrongDual.toWeakDual_apply] using hlt _ (mem_weakStarClosure_iff.mp hη)
  · simpa [hd, StrongDual.toWeakDual_apply] using hgt

/-- Weak-* × ℝ strict hyperplane separation of `(ξ, β) ∉ weakStarClosureProd S` from a convex
set `S ⊆ StrongDual ℝ X × ℝ`. -/
theorem exists_weakStarProd_sep_of_notMem_weakStarClosureProd
    {S : Set (StrongDual ℝ X × ℝ)} (hS : Convex ℝ S) {ξ : StrongDual ℝ X} {β : ℝ}
    (hξβ : (ξ, β) ∉ weakStarClosureProd S) : ∃ (d : X) (r u : ℝ),
      (∀ p ∈ weakStarClosureProd S, p.1 d + r * p.2 < u) ∧ u < ξ d + r * β := by
  obtain ⟨Φ, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point
    (convex_preimage_prod_toStrongDual hS).closure isClosed_closure
    (by simpa [mem_weakStarClosureProd_iff] using hξβ)
  obtain ⟨d, r, hdr⟩ := exists_eval_eq_of_strongDual_weakDual_prod Φ
  refine ⟨d, r, u, fun p hp ↦ ?_, ?_⟩
  · simpa [hdr, StrongDual.toWeakDual_apply] using hlt _ (mem_weakStarClosureProd_iff.mp hp)
  · simpa [hdr, StrongDual.toWeakDual_apply] using hgt

/-- **Homogeneous linear infinite Farkas lemma**: `ξ ∈ weakStarClosure (indexedConicHull v I)`
iff every `d : X` with `∀ t ∈ I, v t d ≤ 0` satisfies `ξ d ≤ 0`. -/
theorem mem_weakStarClosure_indexedConicHull_iff {T : Type*} {v : T → StrongDual ℝ X}
    {I : Set T} {ξ : StrongDual ℝ X} :
    ξ ∈ weakStarClosure (indexedConicHull v I) ↔ ∀ d : X, (∀ t ∈ I, v t d ≤ 0) → ξ d ≤ 0 := by
  refine ⟨fun hξ d hd ↦ apply_nonpos_of_mem_weakStarClosure_indexedConicHull hd ξ hξ,
    fun himp ↦ ?_⟩
  by_contra hnot
  obtain ⟨d, u, hlt, hgt⟩ :=
    exists_weakStar_sep_of_notMem_weakStarClosure (convex_indexedConicHull v I) hnot
  have hu_pos : 0 < u := by
    simpa using hlt 0 (subset_weakStarClosure (zero_mem_indexedConicHull v I))
  have hd : ∀ t ∈ I, v t d ≤ 0 := fun t ht ↦ by
    by_contra hpos; push Not at hpos
    have hstrict := hlt _ (subset_weakStarClosure
      (smul_mem_indexedConicHull (div_nonneg hu_pos.le hpos.le) (mem_indexedConicHull_of_mem ht)))
    simp only [smul_apply, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hstrict
    exact lt_irrefl u hstrict
  linarith [himp d hd]

/-- **Homogeneous finite Farkas lemma**: for finite `I`, `ξ ∈ indexedConicHull v I` iff
every `d : X` with `∀ t ∈ I, v t d ≤ 0` satisfies `ξ d ≤ 0`. -/
theorem mem_indexedConicHull_iff_of_finite {T : Type*} {v : T → StrongDual ℝ X}
    {I : Set T} (hI : I.Finite) {ξ : StrongDual ℝ X} :
    ξ ∈ indexedConicHull v I ↔ ∀ d : X, (∀ t ∈ I, v t d ≤ 0) → ξ d ≤ 0 := by
  rw [← weakStarClosure_indexedConicHull_eq_of_finite hI, mem_weakStarClosure_indexedConicHull_iff]

/-- **Inhomogeneous (characteristic-cone) linear infinite Farkas lemma**: assuming consistency
`∃ d₀ : X, ∀ t ∈ I, v t d₀ ≤ b t`, `(ξ, β)` lies in the weak-* × ℝ closure of the characteristic
cone generated by `(0, 1)` and `{(v t, b t) | t ∈ I}` iff `ξ d ≤ β` for every feasible `d`. -/
theorem mem_weakStarClosureProd_characteristicCone_iff {T : Type*}
    {v : T → StrongDual ℝ X} {b : T → ℝ} {I : Set T}
    (hfeas : ∃ d₀ : X, ∀ t ∈ I, v t d₀ ≤ b t) {ξ : StrongDual ℝ X} {β : ℝ} :
    (ξ, β) ∈ weakStarClosureProd (indexedConicHull
        (fun o : Option T ↦ Option.elim o ((0 : StrongDual ℝ X), (1 : ℝ)) (fun t ↦ (v t, b t)))
        (insert none (some '' I))) ↔
      ∀ d : X, (∀ t ∈ I, v t d ≤ b t) → ξ d ≤ β := by
  let gen : Option T → StrongDual ℝ X × ℝ :=
    fun o ↦ Option.elim o ((0 : StrongDual ℝ X), (1 : ℝ)) (fun t ↦ (v t, b t))
  let J : Set (Option T) := insert none (some '' I)
  change (ξ, β) ∈ weakStarClosureProd (indexedConicHull gen J) ↔ _
  constructor
  · intro hmem d hd
    let L : (StrongDual ℝ X × ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ p.1 d - p.2
        map_add' := fun _ _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ by simp [smul_eq_mul]; ring }
    have hcl : IsClosed ((Prod.map (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) id) ⁻¹'
        {p : StrongDual ℝ X × ℝ | L p ≤ 0}) :=
      isClosed_le ((WeakDual.continuous_eval continuous_fst d).sub continuous_snd) continuous_const
    have hsub : indexedConicHull gen J ⊆ {p : StrongDual ℝ X × ℝ | L p ≤ 0} := by
      rintro _ ⟨μ, hμ, hsupp, rfl⟩; rw [mem_ofPred_eq, map_finsuppCombo, finsuppCombo_def]
      refine Finsupp.sum_nonpos fun o ho ↦ mul_nonpos_of_nonneg_of_nonpos (hμ o) ?_
      rcases hsupp ho with rfl | ⟨t, ht, rfl⟩
      · simp [L, gen]
      · simpa [L, gen] using sub_nonpos.mpr (hd t ht)
    have hmemH := weakStarClosureProd_mono hsub hmem
    rw [weakStarClosureProd_eq_self_of_isClosed hcl] at hmemH; exact sub_nonpos.mp hmemH
  · intro himp; by_contra hnot
    obtain ⟨d, r, u, hlt, hgt⟩ :=
      exists_weakStarProd_sep_of_notMem_weakStarClosureProd (convex_indexedConicHull gen J) hnot
    have hu_pos : 0 < u := by
      simpa using hlt (0, 0) (subset_weakStarClosureProd (zero_mem_indexedConicHull gen J))
    have hcone_nonpos : ∀ p ∈ indexedConicHull gen J, p.1 d + r * p.2 ≤ 0 := fun p hp ↦ by
      by_contra hpos; push Not at hpos
      have hstrict := hlt _ (subset_weakStarClosureProd
        (smul_mem_indexedConicHull (div_nonneg hu_pos.le hpos.le) hp))
      have hval : ((u / (p.1 d + r * p.2)) • p).1 d + r * ((u / (p.1 d + r * p.2)) • p).2 = u := by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_apply, smul_eq_mul]
        have : u / (p.1 d + r * p.2) * p.1 d + r * (u / (p.1 d + r * p.2) * p.2) =
            u / (p.1 d + r * p.2) * (p.1 d + r * p.2) := by ring
        rw [this, div_mul_cancel₀ _ hpos.ne']
      linarith
    have hr_nonpos : r ≤ 0 := by
      simpa [gen] using hcone_nonpos (gen none) (mem_indexedConicHull_of_mem (mem_insert none _))
    have hgen_nonpos : ∀ t ∈ I, v t d + r * b t ≤ 0 := fun t ht ↦ hcone_nonpos (gen (some t))
      (mem_indexedConicHull_of_mem (mem_insert_of_mem none ⟨t, ht, rfl⟩))
    rcases lt_or_eq_of_le hr_nonpos with hr_neg | rfl
    · have hnr : 0 < -r := neg_pos.mpr hr_neg
      have hξd' := himp ((-r)⁻¹ • d) fun t ht ↦ by
        calc v t ((-r)⁻¹ • d) = (-r)⁻¹ * v t d := by simp [map_smul, smul_eq_mul]
          _ ≤ (-r)⁻¹ * ((-r) * b t) :=
              mul_le_mul_of_nonneg_left (by linarith [hgen_nonpos t ht]) (inv_nonneg.mpr hnr.le)
          _ = b t := inv_mul_cancel_left₀ hnr.ne' _
      simp only [map_smul, smul_eq_mul] at hξd'
      have hmul := mul_le_mul_of_nonneg_left hξd' hnr.le
      rw [mul_inv_cancel_left₀ hnr.ne'] at hmul; linarith
    · obtain ⟨d₀, hd₀⟩ := hfeas; have hξd_pos : 0 < ξ d := by linarith
      let lam : ℝ := max 0 ((β - ξ d₀ + 1) / ξ d)
      have hbound := himp (d₀ + lam • d) fun t ht ↦ by
        have hvt : v t d ≤ 0 := by simpa using hgen_nonpos t ht
        rw [map_add, map_smul, smul_eq_mul]
        nlinarith [hd₀ t ht, le_max_left (0 : ℝ) ((β - ξ d₀ + 1) / ξ d)]
      rw [map_add, map_smul, smul_eq_mul] at hbound
      linarith [(div_le_iff₀ hξd_pos).mp (le_max_right (0 : ℝ) ((β - ξ d₀ + 1) / ξ d))]

/-- The weak-* × ℝ closure of `ConvexCone.hull ℝ (insert (0, 1) ((v ·, b ·) '' I))` equals
the weak-* × ℝ closure of the corresponding indexed conic hull. -/
theorem weakStarClosureProd_convexCone_hull_characteristic_eq {T : Type*}
    (v : T → StrongDual ℝ X) (b : T → ℝ) (I : Set T) :
    weakStarClosureProd (ConvexCone.hull ℝ (insert ((0 : StrongDual ℝ X), (1 : ℝ))
        ((fun t ↦ (v t, b t)) '' I)) : Set (StrongDual ℝ X × ℝ)) =
      weakStarClosureProd (indexedConicHull
        (fun o : Option T ↦ Option.elim o ((0 : StrongDual ℝ X), (1 : ℝ)) (fun t ↦ (v t, b t)))
        (insert none (some '' I))) := by
  let S : Set (StrongDual ℝ X × ℝ) :=
    insert ((0 : StrongDual ℝ X), (1 : ℝ)) ((fun t ↦ (v t, b t)) '' I)
  let gen : Option T → StrongDual ℝ X × ℝ :=
    fun o ↦ Option.elim o ((0 : StrongDual ℝ X), (1 : ℝ)) (fun t ↦ (v t, b t))
  let J : Set (Option T) := insert none (some '' I)
  change weakStarClosureProd (ConvexCone.hull ℝ S : Set _) =
    weakStarClosureProd (indexedConicHull gen J)
  have himg : gen '' J = S := by ext p; simp [J, S, gen]
  apply subset_antisymm
  · refine weakStarClosureProd_mono ?_
    rw [indexedConicHull_eq_convexCone_hull, himg]
    exact ConvexCone.hull_min ((subset_insert 0 S).trans ConvexCone.subset_hull)
  · have hzero : ((0 : StrongDual ℝ X), (0 : ℝ)) ∈
        weakStarClosureProd (ConvexCone.hull ℝ S : Set (StrongDual ℝ X × ℝ)) := by
      rw [mem_weakStarClosureProd_iff]
      have htend : Tendsto (fun n : ℕ ↦ ((0 : WeakDual ℝ X), (1 : ℝ) / ((n : ℝ) + 1))) atTop
          (𝓝 ((0 : WeakDual ℝ X), (0 : ℝ))) :=
        tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using mem_closure_of_tendsto htend <| Eventually.of_forall fun n : ℕ ↦ by
        have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        simpa [Prod.smul_mk] using (ConvexCone.hull ℝ S).smul_mem hpos
          (ConvexCone.subset_hull (mem_insert _ _))
    have hsub : indexedConicHull gen J ⊆
        weakStarClosureProd (ConvexCone.hull ℝ S : Set (StrongDual ℝ X × ℝ)) := by
      rintro _ ⟨μ, hμ, hsupp, rfl⟩
      by_cases hμ0 : μ = 0
      · subst hμ0; simpa using hzero
      · exact subset_weakStarClosureProd <| finsuppCombo_mem_convexCone_of_nonempty hμ hμ0
          fun t ht ↦ ConvexCone.subset_hull (himg ▸ ⟨t, hsupp ht, rfl⟩)
    exact (weakStarClosureProd_mono hsub).trans_eq (weakStarClosureProd_weakStarClosureProd _)

/-- **Inhomogeneous linear infinite Farkas lemma (`ConvexCone.hull` form)**: under consistency,
`(ξ, β)` lies in `weakStarClosureProd (ConvexCone.hull ℝ (insert (0, 1) ((v ·, b ·) '' I)))`
iff `ξ d ≤ β` for every feasible `d : X`. -/
theorem mem_weakStarClosureProd_convexCone_hull_characteristic_iff {T : Type*}
    {v : T → StrongDual ℝ X} {b : T → ℝ} {I : Set T}
    (hfeas : ∃ d₀ : X, ∀ t ∈ I, v t d₀ ≤ b t) {ξ : StrongDual ℝ X} {β : ℝ} :
    (ξ, β) ∈ weakStarClosureProd (ConvexCone.hull ℝ (insert ((0 : StrongDual ℝ X), (1 : ℝ))
        ((fun t ↦ (v t, b t)) '' I)) : Set (StrongDual ℝ X × ℝ)) ↔
      ∀ d : X, (∀ t ∈ I, v t d ≤ b t) → ξ d ≤ β := by
  rw [weakStarClosureProd_convexCone_hull_characteristic_eq,
    mem_weakStarClosureProd_characteristicCone_iff hfeas]

/-- **Inhomogeneous finite Farkas lemma**: for a consistent finite linear inequality system,
`(ξ, β)` belongs to the characteristic cone iff `ξ d ≤ β` for every feasible `d : X`. -/
theorem mem_characteristicCone_iff_of_finite {T : Type*}
    {v : T → StrongDual ℝ X} {b : T → ℝ} {I : Set T} (hI : I.Finite)
    (hfeas : ∃ d₀ : X, ∀ t ∈ I, v t d₀ ≤ b t) {ξ : StrongDual ℝ X} {β : ℝ} :
    (ξ, β) ∈ indexedConicHull
        (fun o : Option T ↦ Option.elim o ((0 : StrongDual ℝ X), (1 : ℝ)) (fun t ↦ (v t, b t)))
        (insert none (some '' I)) ↔ ∀ d : X, (∀ t ∈ I, v t d ≤ b t) → ξ d ≤ β := by
  rw [← weakStarClosureProd_indexedConicHull_eq_of_finite ((hI.image some).insert none),
    mem_weakStarClosureProd_characteristicCone_iff hfeas]

end LinearInfiniteFarkas

/-! ### Non-vacuity and sharpness witnesses on `ℝ × ℝ` -/

section Witnesses

private def witnessGen (n : ℕ) : StrongDual ℝ (ℝ × ℝ) :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + (n : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma witnessGen_apply (n : ℕ) (p : ℝ × ℝ) : witnessGen n p = p.1 + (n : ℝ) * p.2 := by
  simp [witnessGen]

private lemma snd_notMem_indexedConicHull_witnessGen :
    ContinuousLinearMap.snd ℝ ℝ ℝ ∉ indexedConicHull witnessGen Set.univ := by
  rintro ⟨μ, hμ, _, hsum⟩
  have h10 := congrArg (fun f : StrongDual ℝ (ℝ × ℝ) ↦ f (1, 0)) hsum
  have h01 := congrArg (fun f : StrongDual ℝ (ℝ × ℝ) ↦ f (0, 1)) hsum
  rw [apply_finsuppCombo] at h10 h01
  simp only [witnessGen_apply, mul_zero, add_zero, zero_add, mul_one,
    ContinuousLinearMap.coe_snd', Finsupp.sum] at h10 h01
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ hμ n)).mp h10
  have hzero : (∑ n ∈ μ.support, μ n * (n : ℝ)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by simp [hall n hn]
  linarith

private lemma snd_mem_weakStarClosure_indexedConicHull_witnessGen :
    ContinuousLinearMap.snd ℝ ℝ ℝ ∈ weakStarClosure (indexedConicHull witnessGen Set.univ) := by
  rw [mem_weakStarClosure_indexedConicHull_iff]
  rintro ⟨a, b⟩ hab; simp only [ContinuousLinearMap.coe_snd']
  by_contra hb; push Not at hb
  obtain ⟨n, hn⟩ := exists_nat_gt (-a / b)
  have hle : a + (n : ℝ) * b ≤ 0 := by simpa [witnessGen_apply] using hab n (mem_univ n)
  linarith [(div_lt_iff₀ hb).mp hn]

/-- Non-vacuity witness for `weakStarClosure` and `indexedConicHull` on `ℝ × ℝ`. -/
theorem exists_nontrivial_mem_weakStarClosure_and_notMem :
    ∃ (S : Set (StrongDual ℝ (ℝ × ℝ))) (ξ₁ ξ₂ : StrongDual ℝ (ℝ × ℝ)),
      ξ₁ ∈ weakStarClosure S ∧ ξ₂ ∉ weakStarClosure S := by
  refine ⟨indexedConicHull witnessGen Set.univ,
    ContinuousLinearMap.fst ℝ ℝ ℝ, -ContinuousLinearMap.fst ℝ ℝ ℝ,
    subset_weakStarClosure (by simpa [witnessGen] using
      mem_indexedConicHull_of_mem (v := witnessGen) (I := Set.univ) (t := 0) (mem_univ 0)),
    fun hmem ↦ ?_⟩
  have hle : (-ContinuousLinearMap.fst ℝ ℝ ℝ) (-1, 0) ≤ 0 :=
    apply_nonpos_of_mem_weakStarClosure_indexedConicHull
      (fun n _ ↦ by simp [witnessGen_apply]) _ hmem
  simp at hle; linarith

/-- Sharpness witness on `ℝ × ℝ`: an infinite indexed conic hull need not be closed. -/
theorem exists_nontrivial_indexedConicHull_not_isClosed :
    ∃ (v : ℕ → StrongDual ℝ (ℝ × ℝ)), ¬ IsClosed (indexedConicHull v Set.univ) ∧
      ∃ ξ ∈ weakStarClosure (indexedConicHull v Set.univ), ξ ∉ indexedConicHull v Set.univ := by
  refine ⟨witnessGen, fun hcl ↦ ?_, ContinuousLinearMap.snd ℝ ℝ ℝ,
    snd_mem_weakStarClosure_indexedConicHull_witnessGen, snd_notMem_indexedConicHull_witnessGen⟩
  have hmem := snd_mem_weakStarClosure_indexedConicHull_witnessGen
  rw [weakStarClosure_eq_closure_of_finiteDimensional, hcl.closure_eq] at hmem
  exact snd_notMem_indexedConicHull_witnessGen hmem

/-- Closedness witness on `ℝ × ℝ`: a finite indexed conic hull is closed and weak-* closed. -/
theorem exists_nontrivial_indexedConicHull_isClosed :
    ∃ (v : ℕ → StrongDual ℝ (ℝ × ℝ)) (I : Set ℕ), I.Nonempty ∧ IsClosed (indexedConicHull v I) ∧
      weakStarClosure (indexedConicHull v I) = indexedConicHull v I :=
  ⟨witnessGen, ({0, 1} : Set ℕ), ⟨0, mem_insert 0 _⟩,
    isClosed_indexedConicHull_of_finite (by simp),
    weakStarClosure_indexedConicHull_eq_of_finite (by simp)⟩

/-- Non-vacuity witness for `seqWeakStarLimsup` on `ℝ × ℝ` at `0`. -/
theorem exists_nontrivial_seqWeakStarLimsup_mem_and_notMem :
    ∃ (F : (ℝ × ℝ) → Set (StrongDual ℝ (ℝ × ℝ))) (ξ₁ ξ₂ : StrongDual ℝ (ℝ × ℝ)),
      ξ₁ ∈ seqWeakStarLimsup F 0 ∧ ξ₂ ∉ seqWeakStarLimsup F 0 := by
  refine ⟨fun _ ↦ indexedConicHull witnessGen Set.univ,
    ContinuousLinearMap.snd ℝ ℝ ℝ, -ContinuousLinearMap.fst ℝ ℝ ℝ, ?_, fun hmem ↦ ?_⟩
  · refine ⟨fun _ ↦ 0, fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • witnessGen (n + 1),
      fun n ↦ smul_mem_indexedConicHull (by positivity)
        (mem_indexedConicHull_of_mem (mem_univ (n + 1))), tendsto_const_nhds,
      WeakDual.tendsto_iff_forall_eval_tendsto.mpr fun p ↦ ?_⟩
    have heq : (fun n : ℕ ↦ (((1 : ℝ) / ((n : ℝ) + 1)) • witnessGen (n + 1)) p) =
        (fun n : ℕ ↦ p.1 * ((1 : ℝ) / ((n : ℝ) + 1)) + p.2) := by
      ext n; simp only [smul_apply, smul_eq_mul, witnessGen_apply, Nat.cast_add, Nat.cast_one]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    change Tendsto (fun n : ℕ ↦ (((1 : ℝ) / ((n : ℝ) + 1)) • witnessGen (n + 1)) p) atTop (𝓝 p.2)
    rw [heq]
    have ht : Tendsto (fun n : ℕ ↦ p.1 * ((1 : ℝ) / ((n : ℝ) + 1)) + p.2) atTop
        (𝓝 (p.1 * 0 + p.2)) :=
      (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat).add tendsto_const_nhds
    simpa using ht
  · have hle : (-ContinuousLinearMap.fst ℝ ℝ ℝ) (-1, 0) ≤ 0 :=
      apply_nonpos_of_mem_weakStarClosure_indexedConicHull
        (fun n _ ↦ by simp [witnessGen_apply]) _
        (seqWeakStarLimsup_const_subset_weakStarClosure _ 0 hmem)
    simp at hle; linarith

end Witnesses

end VariationalAnalysis
