module

public import PaperLib.Topology.Covering.DoubleCover
public import TauCeti.Topology.MappingTorus.Basic

/-!
# Two-Sheeted Unwrapping Covers of Mapping Tori

This module constructs the universal two-sheeted unwrapping cover
`MappingTorus (φ ^ (2 : ℤ)) → MappingTorus φ` and its involutive specialization
`F × UnitAddCircle → MappingTorus φ` on arbitrary topological spaces without separation
assumptions.

## Main declarations

* `TauCeti.MappingTorus.doubleCoverMap`, `TauCeti.MappingTorus.doubleCoverMap_def`,
  `TauCeti.MappingTorus.doubleCoverMap_mk`, `TauCeti.MappingTorus.halfPeriodInvolution`,
  `TauCeti.MappingTorus.halfPeriodInvolution_def`,
  `TauCeti.MappingTorus.halfPeriodInvolution_apply_mk`,
  `TauCeti.MappingTorus.isQuotientCoveringMap_doubleCoverMap`,
  `TauCeti.MappingTorus.isDoubleCover_doubleCoverMap`,
  `TauCeti.MappingTorus.finite_and_natCard_fiber_doubleCoverMap`,
  `TauCeti.MappingTorus.sheetSwapHomeomorph_doubleCoverMap`: universal two-sheeted unwrapping
  cover `M_{φ²} → M_φ` and its fixed-point-free half-period deck involution.
* `TauCeti.MappingTorus.involutiveHomeomorph`, `TauCeti.MappingTorus.involutiveProductCover`,
  `TauCeti.MappingTorus.involutiveProductCover_def`,
  `TauCeti.MappingTorus.involutiveProductCover_coe`,
  `TauCeti.MappingTorus.isDoubleCover_involutiveProductCover`,
  `TauCeti.MappingTorus.finite_and_natCard_fiber_involutiveProductCover`,
  `TauCeti.MappingTorus.involutiveDeckHomeomorph`,
  `TauCeti.MappingTorus.sheetSwapHomeomorph_involutiveProductCover`: product double cover
  `F × (ℝ/ℤ) → M_φ` and its deck involution when `φ` is involutive.
-/

public section

noncomputable section

open Function Set Topology

namespace TauCeti

namespace MappingTorus

section DoubleCover

variable {F : Type*} [TopologicalSpace F]

private lemma doubleCover_orbit_eq (φ : F ≃ₜ F) (n : ℤ) (x : F) (t : ℝ) :
    mk φ (((φ ^ (2 : ℤ)) ^ n) x) (2 * (t + n)) = mk φ x (2 * t) := by
  rw [← zpow_mul, show 2 * (t + (n : ℝ)) = 2 * t + ((2 * n : ℤ) : ℝ) by push_cast; ring, mk_vadd]

/-- The universal double-unwrapping continuous map `M_{φ²} → M_φ` sending `[x, t]_{φ²}` to
`[x, 2t]_φ`. -/
def doubleCoverMap (φ : F ≃ₜ F) : C(MappingTorus (φ ^ (2 : ℤ)), MappingTorus φ) :=
  ⟨lift (φ ^ (2 : ℤ)) (fun p ↦ mk φ p.1 (2 * p.2)) (doubleCover_orbit_eq φ),
    continuous_lift (φ ^ (2 : ℤ)) _
      ((continuous_mk φ).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))⟩

/-- Definitional characterization of `MappingTorus.doubleCoverMap` via `MappingTorus.lift`. -/
theorem doubleCoverMap_def (φ : F ≃ₜ F) :
    ⇑(doubleCoverMap φ) =
      lift (φ ^ (2 : ℤ)) (fun p ↦ mk φ p.1 (2 * p.2)) (fun n x t ↦ by
        rw [← zpow_mul, show 2 * (t + (n : ℝ)) = 2 * t + ((2 * n : ℤ) : ℝ) by push_cast; ring,
          mk_vadd]) := (rfl)

/-- `doubleCoverMap φ` maps the cylinder class `mk (φ ^ (2 : ℤ)) x t` to `mk φ x (2 * t)`. -/
@[simp, grind =] theorem doubleCoverMap_mk (φ : F ≃ₜ F) (x : F) (t : ℝ) :
    doubleCoverMap φ (mk (φ ^ (2 : ℤ)) x t) = mk φ x (2 * t) := by
  rw [doubleCoverMap_def, lift_mk]

private lemma halfPeriod_orbit_eq (φ : F ≃ₜ F) (n : ℤ) (x : F) (t : ℝ) :
    mk (φ ^ (2 : ℤ)) (φ (((φ ^ (2 : ℤ)) ^ n) x)) (t + n + 1 / 2) =
      mk (φ ^ (2 : ℤ)) (φ x) (t + 1 / 2) := by
  have h1 : φ (((φ ^ (2 : ℤ)) ^ n) x) = ((φ ^ (2 : ℤ)) ^ n) (φ x) := by
    change (φ * (φ ^ (2 : ℤ)) ^ n) x = ((φ ^ (2 : ℤ)) ^ n * φ) x
    rw [← zpow_mul, ← zpow_one_add, ← zpow_add_one, show 1 + 2 * n = 2 * n + 1 by omega]
  rw [h1, show t + (n : ℝ) + 1 / 2 = (t + 1 / 2) + (n : ℝ) by ring, mk_vadd]

private lemma halfPeriod_inv_apply (φ : F ≃ₜ F) (x : F) (t : ℝ) :
    mk (φ ^ (2 : ℤ)) (φ (φ x)) (t + 1 / 2 + 1 / 2) = mk (φ ^ (2 : ℤ)) x t := by
  have h1 : φ (φ x) = (φ ^ (2 : ℤ)) x := by rw [zpow_two]; rfl
  rw [h1, show t + 1 / 2 + 1 / 2 = t + ((1 : ℤ) : ℝ) by norm_num; ring]
  simpa using mk_vadd (φ ^ (2 : ℤ)) 1 x t

/-- The fixed-point-free half-period deck involution `δ_φ : M_{φ²} ≃ₜ M_{φ²}` sending
`[x, t]_{φ²}` to `[φ(x), t + 1/2]_{φ²}`. -/
def halfPeriodInvolution (φ : F ≃ₜ F) :
    MappingTorus (φ ^ (2 : ℤ)) ≃ₜ MappingTorus (φ ^ (2 : ℤ)) where
  toFun := lift (φ ^ (2 : ℤ)) (fun p ↦ mk (φ ^ (2 : ℤ)) (φ p.1) (p.2 + 1 / 2))
    (halfPeriod_orbit_eq φ)
  invFun := lift (φ ^ (2 : ℤ)) (fun p ↦ mk (φ ^ (2 : ℤ)) (φ p.1) (p.2 + 1 / 2))
    (halfPeriod_orbit_eq φ)
  left_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective (φ ^ (2 : ℤ)) z
    change lift (φ ^ (2 : ℤ)) _ _ (lift (φ ^ (2 : ℤ)) _ _ (mk (φ ^ (2 : ℤ)) x t)) = _
    rw [lift_mk, lift_mk]; exact halfPeriod_inv_apply φ x t
  right_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective (φ ^ (2 : ℤ)) z
    change lift (φ ^ (2 : ℤ)) _ _ (lift (φ ^ (2 : ℤ)) _ _ (mk (φ ^ (2 : ℤ)) x t)) = _
    rw [lift_mk, lift_mk]; exact halfPeriod_inv_apply φ x t
  continuous_toFun := continuous_lift (φ ^ (2 : ℤ)) _
    ((continuous_mk (φ ^ (2 : ℤ))).comp
      ((φ.continuous.comp continuous_fst).prodMk (continuous_snd.add continuous_const)))
  continuous_invFun := continuous_lift (φ ^ (2 : ℤ)) _
    ((continuous_mk (φ ^ (2 : ℤ))).comp
      ((φ.continuous.comp continuous_fst).prodMk (continuous_snd.add continuous_const)))

/-- Definitional characterization of `MappingTorus.halfPeriodInvolution` via `MappingTorus.lift`. -/
theorem halfPeriodInvolution_def (φ : F ≃ₜ F) :
    ⇑(halfPeriodInvolution φ) =
      lift (φ ^ (2 : ℤ)) (fun p ↦ mk (φ ^ (2 : ℤ)) (φ p.1) (p.2 + 1 / 2))
        (fun n x t ↦ by
          have h1 : φ (((φ ^ (2 : ℤ)) ^ n) x) = ((φ ^ (2 : ℤ)) ^ n) (φ x) := by
            change (φ * (φ ^ (2 : ℤ)) ^ n) x = ((φ ^ (2 : ℤ)) ^ n * φ) x
            rw [← zpow_mul, ← zpow_one_add, ← zpow_add_one, show 1 + 2 * n = 2 * n + 1 by omega]
          rw [h1, show t + (n : ℝ) + 1 / 2 = (t + 1 / 2) + (n : ℝ) by ring, mk_vadd]) := (rfl)

/-- `halfPeriodInvolution φ` sends `mk (φ ^ (2 : ℤ)) x t` to
`mk (φ ^ (2 : ℤ)) (φ x) (t + 1 / 2)`. -/
@[simp, grind =] theorem halfPeriodInvolution_apply_mk (φ : F ≃ₜ F) (x : F) (t : ℝ) :
    halfPeriodInvolution φ (mk (φ ^ (2 : ℤ)) x t) = mk (φ ^ (2 : ℤ)) (φ x) (t + 1 / 2) := by
  rw [halfPeriodInvolution_def, lift_mk]

/-- `halfPeriodInvolution φ` equals its own inverse homeomorphism. -/
@[simp, grind =] theorem halfPeriodInvolution_symm (φ : F ≃ₜ F) :
    (halfPeriodInvolution φ).symm = halfPeriodInvolution φ := by
  ext z
  obtain ⟨⟨x, t⟩, hz⟩ := mk_surjective (φ ^ (2 : ℤ)) z
  rw [← hz]
  change lift (φ ^ (2 : ℤ)) _ _ (mk (φ ^ (2 : ℤ)) x t) =
    halfPeriodInvolution φ (mk (φ ^ (2 : ℤ)) x t)
  rw [lift_mk, halfPeriodInvolution_apply_mk]

/-- Applying `halfPeriodInvolution φ` twice returns the original point. -/
@[simp, grind =]
theorem halfPeriodInvolution_apply_apply (φ : F ≃ₜ F) (z : MappingTorus (φ ^ (2 : ℤ))) :
    halfPeriodInvolution φ (halfPeriodInvolution φ z) = z :=
  (halfPeriodInvolution φ).left_inv z

/-- `halfPeriodInvolution φ` is an involution on `MappingTorus (φ ^ (2 : ℤ))`. -/
theorem halfPeriodInvolution_involutive (φ : F ≃ₜ F) :
    Involutive (halfPeriodInvolution φ) :=
  halfPeriodInvolution_apply_apply φ

/-- `halfPeriodInvolution φ` has no fixed points on `MappingTorus (φ ^ (2 : ℤ))`. -/
theorem halfPeriodInvolution_ne_self (φ : F ≃ₜ F) (z : MappingTorus (φ ^ (2 : ℤ))) :
    halfPeriodInvolution φ z ≠ z := by
  obtain ⟨⟨x, t⟩, hz⟩ := mk_surjective (φ ^ (2 : ℤ)) z
  rw [← hz, halfPeriodInvolution_apply_mk, Ne, mk_eq_iff]
  rintro ⟨n, -, hn⟩
  have h2n_int : 2 * n = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
  omega

/-- `doubleCoverMap φ` is surjective onto `MappingTorus φ`. -/
theorem doubleCoverMap_surjective (φ : F ≃ₜ F) : Surjective (doubleCoverMap φ) := fun y ↦ by
  obtain ⟨⟨x, u⟩, hy⟩ := mk_surjective φ y
  exact ⟨mk (φ ^ (2 : ℤ)) x (u / 2), by rw [← hy]; simp [mul_div_cancel₀ _ (two_ne_zero' ℝ)]⟩

/-- `doubleCoverMap φ` is invariant under `halfPeriodInvolution φ`. -/
@[simp, grind =]
theorem doubleCoverMap_halfPeriodInvolution (φ : F ≃ₜ F) (z : MappingTorus (φ ^ (2 : ℤ))) :
    doubleCoverMap φ (halfPeriodInvolution φ z) = doubleCoverMap φ z := by
  obtain ⟨⟨x, t⟩, hz⟩ := mk_surjective (φ ^ (2 : ℤ)) z
  rw [← hz, halfPeriodInvolution_apply_mk, doubleCoverMap_mk, doubleCoverMap_mk,
    show 2 * (t + 1 / 2) = 2 * t + 1 by ring, mk_apply_add_one]

/-- Two points of `MappingTorus (φ ^ (2 : ℤ))` have the same image under `doubleCoverMap φ` if and
only if they are equal or exchanged by `halfPeriodInvolution φ`. -/
theorem doubleCoverMap_eq_iff (φ : F ≃ₜ F) {z w : MappingTorus (φ ^ (2 : ℤ))} :
    doubleCoverMap φ z = doubleCoverMap φ w ↔ w = z ∨ w = halfPeriodInvolution φ z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨⟨x, t⟩, hz⟩ := mk_surjective (φ ^ (2 : ℤ)) z
    obtain ⟨⟨y, s⟩, hw⟩ := mk_surjective (φ ^ (2 : ℤ)) w
    rw [← hz, ← hw] at h ⊢
    dsimp only at h ⊢
    rw [doubleCoverMap_mk, doubleCoverMap_mk, mk_eq_iff] at h
    obtain ⟨k, hk_x, hk_t⟩ := h
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [mk_eq_iff]
      refine ⟨-m, ?_, by push_cast at hk_t ⊢; linarith⟩
      rw [← hk_x, ← zpow_mul, show (2 : ℤ) * (-m) = -(m + m) by omega,
        ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
    · right
      rw [halfPeriodInvolution_apply_mk, mk_eq_iff]
      refine ⟨-m - 1, ?_, by push_cast at hk_t ⊢; linarith⟩
      rw [← hk_x, ← zpow_mul]
      change ((φ ^ (2 * (-m - 1))) * φ) ((φ ^ (2 * m + 1)) y) = y
      rw [← zpow_add_one, show 2 * (-m - 1) + 1 = -(2 * m + 1) by omega,
        ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  · rintro (rfl | rfl)
    · rfl
    · exact (doubleCoverMap_halfPeriodInvolution φ z).symm

/-- `doubleCoverMap φ` is an open map for any topological space `F` (without separation
hypotheses). -/
theorem isOpenMap_doubleCoverMap (φ : F ≃ₜ F) : IsOpenMap (doubleCoverMap φ) := by
  let q₂ : F × ℝ → MappingTorus (φ ^ (2 : ℤ)) := fun p ↦ mk (φ ^ (2 : ℤ)) p.1 p.2
  let q₁ : F × ℝ → MappingTorus φ := fun p ↦ mk φ p.1 p.2
  have hq₂ : IsOpenQuotientMap q₂ := ⟨mk_surjective _, continuous_mk _, isOpenMap_mk _⟩
  let hscale : F × ℝ ≃ₜ F × ℝ :=
    (Homeomorph.refl F).prodCongr (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero)
  have hcomp : doubleCoverMap φ ∘ q₂ = q₁ ∘ hscale := funext fun ⟨x, t⟩ ↦ doubleCoverMap_mk φ x t
  rw [hq₂.isOpenMap_iff, hcomp]
  exact (isOpenMap_mk φ).comp hscale.isOpenMap

/-- `doubleCoverMap φ` is an open quotient covering map for the cyclic group generated by
`halfPeriodInvolution φ`, without any separation assumption on `F`. -/
theorem isQuotientCoveringMap_doubleCoverMap (φ : F ≃ₜ F) :
    IsQuotientCoveringMap (doubleCoverMap φ) ↥(Subgroup.zpowers (halfPeriodInvolution φ)) where
  toIsQuotientMap :=
    (isOpenMap_doubleCoverMap φ).isQuotientMap (doubleCoverMap φ).continuous
      (doubleCoverMap_surjective φ)
  continuous_const_smul γ := (γ.val : MappingTorus (φ ^ (2 : ℤ)) ≃ₜ _).continuous
  apply_eq_iff_mem_orbit {z w} := by
    rw [eq_comm, doubleCoverMap_eq_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨⟨halfPeriodInvolution φ, Subgroup.mem_zpowers _⟩, rfl⟩
    · rintro ⟨γ, rfl⟩
      rcases (Homeomorph.mem_zpowers_iff_eq_one_or_eq
        (halfPeriodInvolution_involutive φ)).mp γ.property with h1 | hδ
      · exact Or.inl (by simp [MulAction.subgroup_smul_def, h1])
      · exact Or.inr (by simp [MulAction.subgroup_smul_def, hδ])
  disjoint z := by
    obtain ⟨⟨x, t⟩, hz⟩ := mk_surjective (φ ^ (2 : ℤ)) z
    rw [← hz]
    dsimp only
    let S : Set (F × ℝ) := univ ×ˢ Ioo (t - 1 / 4) (t + 1 / 4)
    let U : Set (MappingTorus (φ ^ (2 : ℤ))) := (fun p : F × ℝ ↦ mk (φ ^ (2 : ℤ)) p.1 p.2) '' S
    have hU_open : IsOpen U := isOpenMap_mk (φ ^ (2 : ℤ)) S (isOpen_univ.prod isOpen_Ioo)
    have hzU : mk (φ ^ (2 : ℤ)) x t ∈ U := ⟨(x, t), ⟨trivial, by linarith, by linarith⟩, rfl⟩
    refine ⟨U, hU_open.mem_nhds hzU, fun γ hmeet ↦ ?_⟩
    rcases (Homeomorph.mem_zpowers_iff_eq_one_or_eq
      (halfPeriodInvolution_involutive φ)).mp γ.property with h1 | hδ
    · exact Subtype.ext h1
    · exfalso
      obtain ⟨_, ⟨z₁, ⟨⟨w₁, u₁⟩, ⟨-, hu₁⟩, rfl⟩, rfl⟩, ⟨w₂, u₂⟩, ⟨-, hu₂⟩, heq⟩ := hmeet
      have heq' : mk (φ ^ (2 : ℤ)) (φ w₁) (u₁ + 1 / 2) = mk (φ ^ (2 : ℤ)) w₂ u₂ := by
        simpa [MulAction.subgroup_smul_def, hδ] using heq.symm
      obtain ⟨n, -, hn⟩ := (mk_eq_iff (φ ^ (2 : ℤ))).mp heq'
      rw [mem_Ioo] at hu₁ hu₂
      have hn0 : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
      have hn1 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
      omega

/-- `doubleCoverMap φ : M_{φ²} → M_φ` is a two-sheeted covering map (`IsDoubleCover`) for any
self-homeomorphism `φ : F ≃ₜ F` of any topological space `F`. -/
theorem isDoubleCover_doubleCoverMap (φ : F ≃ₜ F) : IsDoubleCover (doubleCoverMap φ) := by
  have hq := isQuotientCoveringMap_doubleCoverMap φ
  rw [isDoubleCover_iff]
  refine ⟨hq.isCoveringMap, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hq.surjective y
  have : Nonempty (MappingTorus (φ ^ (2 : ℤ))) := ⟨z⟩
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact (Nat.card_congr ((hq.fiberEquivGroup ⟨z, rfl⟩).trans
    (Homeomorph.zpowersMulEquivZMod2
      (halfPeriodInvolution_involutive φ)
      (halfPeriodInvolution_ne_self φ)).toEquiv)).trans hcard

/-- Every fiber of `doubleCoverMap φ` is finite of cardinality `2`. -/
theorem finite_and_natCard_fiber_doubleCoverMap (φ : F ≃ₜ F) (y : MappingTorus φ) :
    Finite (doubleCoverMap φ ⁻¹' {y}) ∧ Nat.card (doubleCoverMap φ ⁻¹' {y}) = 2 :=
  ⟨(isDoubleCover_doubleCoverMap φ).finite_fiber y,
    (isDoubleCover_doubleCoverMap φ).natCard_fiber y⟩

/-- The canonical sheet-exchange homeomorphism of `isDoubleCover_doubleCoverMap φ` is
`halfPeriodInvolution φ`. -/
@[simp, grind =] theorem sheetSwapHomeomorph_doubleCoverMap (φ : F ≃ₜ F) :
    (isDoubleCover_doubleCoverMap φ).sheetSwapHomeomorph = halfPeriodInvolution φ := by
  ext z; symm
  rw [IsDoubleCover.sheetSwapHomeomorph_apply, IsDoubleCover.eq_sheetSwapFun_iff]
  exact ⟨doubleCoverMap_halfPeriodInvolution φ z, halfPeriodInvolution_ne_self φ z⟩

/-! ### Involutive Product Double Cover -/

private lemma involutive_sq_zpow (φ : F ≃ₜ F) (hφ : Involutive φ) (n : ℤ) (x : F) :
    ((φ ^ (2 : ℤ)) ^ n) x = x := by
  have hsq : φ ^ (2 : ℤ) = 1 := by
    ext y; rw [zpow_two, Homeomorph.mul_apply, Homeomorph.one_apply]; exact hφ y
  rw [hsq, one_zpow, Homeomorph.one_apply]

/-- When `φ : F ≃ₜ F` is involutive, `F × UnitAddCircle` is canonically homeomorphic to
`MappingTorus (φ ^ (2 : ℤ))` via `(x, [t]) ↦ [x, t]_{φ²}`. -/
def involutiveHomeomorph (φ : F ≃ₜ F) (hφ : Involutive φ) :
    F × UnitAddCircle ≃ₜ MappingTorus (φ ^ (2 : ℤ)) where
  toFun p := Quotient.liftOn' p.2 (fun t : ℝ ↦ mk (φ ^ (2 : ℤ)) p.1 t) fun t s hts ↦ by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hts)
    have hst : s = t + (n : ℝ) := by
      have hn' : (n : ℝ) * 1 = -t + s := by simpa [zsmul_eq_mul] using hn
      linarith
    calc
      mk (φ ^ (2 : ℤ)) p.1 t
        = mk (φ ^ (2 : ℤ)) (((φ ^ (2 : ℤ)) ^ n) p.1) (t + n) :=
            (mk_vadd (φ ^ (2 : ℤ)) n p.1 t).symm
      _ = mk (φ ^ (2 : ℤ)) p.1 s := by rw [involutive_sq_zpow φ hφ, ← hst]
  invFun := lift (φ ^ (2 : ℤ)) (fun p ↦ (p.1, (p.2 : UnitAddCircle))) fun n x t ↦ by
    apply Prod.ext
    · exact involutive_sq_zpow φ hφ n x
    · rw [AddCircle.coe_add]; simp
  left_inv := fun ⟨x, θ⟩ ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change lift (φ ^ (2 : ℤ)) _ _ (mk (φ ^ (2 : ℤ)) x t) = (x, (t : UnitAddCircle))
    rw [lift_mk]
  right_inv z := by
    obtain ⟨⟨x, t⟩, hz⟩ := mk_surjective (φ ^ (2 : ℤ)) z
    rw [← hz]
    change (fun p : F × UnitAddCircle ↦ Quotient.liftOn' p.2 _ _)
      (lift (φ ^ (2 : ℤ)) _ _ (mk (φ ^ (2 : ℤ)) x t)) = mk (φ ^ (2 : ℤ)) x t
    rw [lift_mk]; rfl
  continuous_toFun := by
    have hq : IsOpenQuotientMap (Prod.map (id : F → F) ((↑) : ℝ → UnitAddCircle)) :=
      IsOpenQuotientMap.id.prodMap
        ⟨QuotientAddGroup.mk_surjective, AddCircle.continuous_mk' 1,
          QuotientAddGroup.isOpenMap_coe⟩
    rw [hq.isQuotientMap.continuous_iff]
    exact continuous_mk (φ ^ (2 : ℤ))
  continuous_invFun := continuous_lift (φ ^ (2 : ℤ)) _
    (continuous_fst.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))

/-- The inverse of `involutiveHomeomorph φ hφ` maps `[x, t]_{φ²}` to `(x, ↑t)`. -/
@[simp, grind =]
theorem involutiveHomeomorph_symm_mk (φ : F ≃ₜ F) (hφ : Involutive φ) (x : F) (t : ℝ) :
    (involutiveHomeomorph φ hφ).symm (mk (φ ^ (2 : ℤ)) x t) = (x, (t : UnitAddCircle)) := by
  change lift (φ ^ (2 : ℤ)) (fun p ↦ (p.1, (p.2 : UnitAddCircle))) _ (mk (φ ^ (2 : ℤ)) x t) =
    (x, (t : UnitAddCircle))
  rw [lift_mk]

/-- `involutiveHomeomorph φ hφ` maps `(x, ↑t)` to `[x, t]_{φ²}`. -/
@[simp, grind =] theorem involutiveHomeomorph_coe (φ : F ≃ₜ F) (hφ : Involutive φ) (x : F) (t : ℝ) :
    involutiveHomeomorph φ hφ (x, (t : UnitAddCircle)) = mk (φ ^ (2 : ℤ)) x t :=
  (involutiveHomeomorph φ hφ).symm.injective <| by
    rw [Homeomorph.symm_apply_apply, involutiveHomeomorph_symm_mk]

/-- When `φ : F ≃ₜ F` is involutive, the product double cover
`q_φ : F × UnitAddCircle → MappingTorus φ` sends `(x, [t])` to `[x, 2t]_φ`. -/
def involutiveProductCover (φ : F ≃ₜ F) (hφ : Involutive φ) :
    C(F × UnitAddCircle, MappingTorus φ) :=
  (doubleCoverMap φ).comp ⟨involutiveHomeomorph φ hφ, (involutiveHomeomorph φ hφ).continuous⟩

/-- Definitional unfolding of `MappingTorus.involutiveProductCover`. -/
theorem involutiveProductCover_def (φ : F ≃ₜ F) (hφ : Involutive φ) :
    involutiveProductCover φ hφ =
      (doubleCoverMap φ).comp
        ⟨involutiveHomeomorph φ hφ, (involutiveHomeomorph φ hφ).continuous⟩ := by
  ext ⟨x, θ⟩; rfl

/-- `involutiveProductCover φ hφ` sends `(x, ↑t)` to `mk φ x (2 * t)`. -/
@[simp, grind =]
theorem involutiveProductCover_coe (φ : F ≃ₜ F) (hφ : Involutive φ) (x : F) (t : ℝ) :
    involutiveProductCover φ hφ (x, (t : UnitAddCircle)) = mk φ x (2 * t) := by
  change doubleCoverMap φ (involutiveHomeomorph φ hφ (x, (t : UnitAddCircle))) = mk φ x (2 * t)
  rw [involutiveHomeomorph_coe, doubleCoverMap_mk]

/-- `involutiveProductCover φ hφ` is a two-sheeted covering map (`IsDoubleCover`). -/
theorem isDoubleCover_involutiveProductCover (φ : F ≃ₜ F) (hφ : Involutive φ) :
    IsDoubleCover (involutiveProductCover φ hφ) := by
  rw [involutiveProductCover_def]
  exact (isDoubleCover_doubleCoverMap φ).comp_homeomorph (involutiveHomeomorph φ hφ)

/-- Every fiber of `involutiveProductCover φ hφ` is finite of cardinality `2`. -/
theorem finite_and_natCard_fiber_involutiveProductCover (φ : F ≃ₜ F) (hφ : Involutive φ)
    (y : MappingTorus φ) :
    Finite (involutiveProductCover φ hφ ⁻¹' {y}) ∧
      Nat.card (involutiveProductCover φ hφ ⁻¹' {y}) = 2 :=
  ⟨(isDoubleCover_involutiveProductCover φ hφ).finite_fiber y,
    (isDoubleCover_involutiveProductCover φ hφ).natCard_fiber y⟩

/-- The fixed-point-free deck involution on `F × UnitAddCircle` sending `(x, θ)` to
`(φ x, θ + ↑(1 / 2 : ℝ))`. -/
def involutiveDeckHomeomorph (φ : F ≃ₜ F) : F × UnitAddCircle ≃ₜ F × UnitAddCircle :=
  φ.prodCongr (Homeomorph.addRight ((1 / 2 : ℝ) : UnitAddCircle))

/-- Definitional unfolding of `MappingTorus.involutiveDeckHomeomorph`. -/
theorem involutiveDeckHomeomorph_def (φ : F ≃ₜ F) :
    involutiveDeckHomeomorph φ =
      φ.prodCongr (Homeomorph.addRight ((1 / 2 : ℝ) : UnitAddCircle)) := by
  ext ⟨x, θ⟩ <;> rfl

/-- `involutiveDeckHomeomorph φ` acts on `(x, θ)` by `(φ x, θ + ↑(1 / 2))`. -/
@[simp, grind =] theorem involutiveDeckHomeomorph_apply (φ : F ≃ₜ F) (x : F) (θ : UnitAddCircle) :
    involutiveDeckHomeomorph φ (x, θ) = (φ x, θ + ((1 / 2 : ℝ) : UnitAddCircle)) := by
  rw [involutiveDeckHomeomorph_def]; rfl

/-- `involutiveHomeomorph φ hφ` intertwines `involutiveDeckHomeomorph φ` with
`halfPeriodInvolution φ`. -/
@[simp, grind =]
theorem involutiveHomeomorph_involutiveDeckHomeomorph (φ : F ≃ₜ F) (hφ : Involutive φ)
    (p : F × UnitAddCircle) :
    involutiveHomeomorph φ hφ (involutiveDeckHomeomorph φ p) =
      halfPeriodInvolution φ (involutiveHomeomorph φ hφ p) := by
  obtain ⟨x, θ⟩ := p
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [involutiveDeckHomeomorph_apply, ← AddCircle.coe_add, involutiveHomeomorph_coe,
    involutiveHomeomorph_coe, halfPeriodInvolution_apply_mk]

/-- When `φ` is involutive, `involutiveDeckHomeomorph φ` is an involution. -/
theorem involutiveDeckHomeomorph_involutive (φ : F ≃ₜ F) (hφ : Involutive φ) :
    Involutive (involutiveDeckHomeomorph φ) := fun p ↦ by
  apply (involutiveHomeomorph φ hφ).injective
  rw [involutiveHomeomorph_involutiveDeckHomeomorph,
    involutiveHomeomorph_involutiveDeckHomeomorph, halfPeriodInvolution_apply_apply]

/-- When `φ` is involutive, `involutiveDeckHomeomorph φ` is fixed-point-free. -/
theorem involutiveDeckHomeomorph_ne_self (φ : F ≃ₜ F) (hφ : Involutive φ)
    (p : F × UnitAddCircle) :
    involutiveDeckHomeomorph φ p ≠ p := fun h ↦
  halfPeriodInvolution_ne_self φ (involutiveHomeomorph φ hφ p)
    ((involutiveHomeomorph_involutiveDeckHomeomorph φ hφ p).symm.trans
      (congrArg (involutiveHomeomorph φ hφ) h))

/-- `involutiveProductCover φ hφ` is invariant under `involutiveDeckHomeomorph φ`. -/
@[simp, grind =]
theorem involutiveProductCover_involutiveDeckHomeomorph (φ : F ≃ₜ F) (hφ : Involutive φ)
    (p : F × UnitAddCircle) :
    involutiveProductCover φ hφ (involutiveDeckHomeomorph φ p) =
      involutiveProductCover φ hφ p := by
  obtain ⟨x, θ⟩ := p; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [involutiveDeckHomeomorph_apply, ← AddCircle.coe_add, involutiveProductCover_coe,
    involutiveProductCover_coe, show 2 * (t + 1 / 2) = 2 * t + 1 by ring, mk_apply_add_one]

/-- The canonical sheet-exchange homeomorphism of `isDoubleCover_involutiveProductCover φ hφ` is
`involutiveDeckHomeomorph φ`. -/
@[simp, grind =]
theorem sheetSwapHomeomorph_involutiveProductCover (φ : F ≃ₜ F) (hφ : Involutive φ) :
    (isDoubleCover_involutiveProductCover φ hφ).sheetSwapHomeomorph =
      involutiveDeckHomeomorph φ := by
  refine Homeomorph.ext fun p ↦ ?_; symm
  rw [IsDoubleCover.sheetSwapHomeomorph_apply, IsDoubleCover.eq_sheetSwapFun_iff]
  exact ⟨involutiveProductCover_involutiveDeckHomeomorph φ hφ p,
    involutiveDeckHomeomorph_ne_self φ hφ p⟩

end DoubleCover

end MappingTorus

end TauCeti

end

end
