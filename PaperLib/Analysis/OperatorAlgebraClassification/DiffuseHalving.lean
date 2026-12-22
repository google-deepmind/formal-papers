/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CentralBisection

/-!
# Diffuse Projection Halving and Arbitrary Equal Partitions

This module proves projection-halving and equal-partition theorems in concrete von Neumann
algebras `M` equipped with a faithful normal tracial state `τ` and no nonzero abelian projections:
* `VonNeumannAlgebra.exists_nonzero_equiv_orthogonal_subproj`: every nonzero projection in a von
  Neumann algebra with no nonzero abelian projections contains two nonzero orthogonal equivalent
  subprojections.
* `VonNeumannAlgebra.exists_split_halves_of_no_abelian`: exact orthogonal halving of any
  projection.
* `VonNeumannAlgebra.exists_dyadic_partition_of_no_abelian`: orthogonal partition into `2 ^ k`
  mutually equivalent projections.
* `VonNeumannAlgebra.exists_equal_partition_of_no_abelian`: orthogonal partition into `N ≥ 1`
  mutually equivalent projections (including odd `N`).
* `VonNeumannAlgebra.exists_matrixUnits_of_equiv_proj`: matrix units from mutually equivalent
  pairwise orthogonal projections.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace VonNeumannAlgebra

section DiffuseHalving

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every nonzero projection in a von Neumann algebra without nonzero abelian projections contains
two nonzero, pairwise orthogonal, Murray–von Neumann equivalent subprojections. -/
theorem exists_nonzero_equiv_orthogonal_subproj {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {r : M} (hr : IsStarProjection r) (hr0 : r ≠ 0) :
    ∃ a b : M, IsStarProjection a ∧ IsStarProjection b ∧ a ≠ 0 ∧ b ≠ 0 ∧
      StarProjection.ProjLe a r ∧ StarProjection.ProjLe b r ∧ a * b = 0 ∧
      StarProjection.MurrayVonNeumannEquiv a b := by
  have hnot_all : ¬ ∀ p : M, IsStarProjection p → StarProjection.ProjLe p r →
      PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M p
        * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M (r - p) = 0 := by
    intro hall
    have hr_ab : StarProjection.IsAbelianProjection r := by
      refine ⟨hr, fun x y ↦ ?_⟩
      let C := cornerVonNeumannAlgebra M r.property (M.isStarProjection_coe hr)
      have hcomm_proj : ∀ q : C, IsStarProjection q →
          ∀ c : C, Commute c.val q.val := fun q hq c ↦ by
        let p : M := ⟨liftCornerOp r.val q.val, q.property⟩
        have hp_proj : IsStarProjection p := by
          have hq1 : IsStarProjection q.val := C.isStarProjection_coe hq
          refine ⟨?_, ?_⟩
          · apply Subtype.ext
            change liftCornerOp r.val q.val * liftCornerOp r.val q.val = liftCornerOp r.val q.val
            rw [← liftCornerOp_mul, hq1.isIdempotentElem.eq]
          · rw [IsSelfAdjoint]
            apply Subtype.ext
            change star (liftCornerOp r.val q.val) = liftCornerOp r.val q.val
            rw [← liftCornerOp_star, hq1.isSelfAdjoint.star_eq]
        have hp_le : StarProjection.ProjLe p r := by
          rw [StarProjection.projLe_iff]
          apply Subtype.ext
          exact (mul_liftCornerOp_eq (M.isStarProjection_coe hr) q.val).2
        have hdisj : PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M p
          * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M (r - p) = 0 :=
          hall p hp_proj hp_le
        let z := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M p
        have hz : StarProjection.IsCentralStarProjection z :=
          isCentralStarProjection_centralSupport M p
        have hz_rp : z * (r - p) = 0 := by
          calc z * (r - p) = z * (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M
            (r - p) * (r - p)) := by
                rw [mul_centralSupport_eq_self]
            _ = (z * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M (r - p)) *
              (r - p) := by rw [mul_assoc]
            _ = 0 := by rw [hdisj, zero_mul]
        have hp_eq : p = z * r := by
          calc p = z * p := (mul_centralSupport_eq_self M p).symm
            _ = z * p + z * (r - p) := by rw [hz_rp, add_zero]
            _ = z * (p + (r - p)) := by rw [mul_add]
            _ = z * r := by rw [add_sub_cancel]
        have hcomm_lift : liftCornerOp r.val c.val * p.val = p.val * liftCornerOp r.val c.val := by
          have hm := mul_liftCornerOp_eq (M.isStarProjection_coe hr) c.val
          have hmc : ⟨liftCornerOp r.val c.val, c.property⟩ * p =
              p * ⟨liftCornerOp r.val c.val, c.property⟩ := by
            apply Subtype.ext
            rw [hp_eq]
            have hcz_val :=
                congrArg Subtype.val (hz.mul_comm ⟨liftCornerOp r.val c.val, c.property⟩)
            dsimp at hcz_val ⊢
            calc liftCornerOp r.val c.val * (z.val * r.val)
                = (liftCornerOp r.val c.val * z.val) * r.val := (mul_assoc _ _ _).symm
              _ = (z.val * liftCornerOp r.val c.val) * r.val := by rw [hcz_val.symm]
              _ = z.val * (liftCornerOp r.val c.val * r.val) := mul_assoc _ _ _
              _ = z.val * (r.val * liftCornerOp r.val c.val) := by rw [hm.2, hm.1]
              _ = (z.val * r.val) * liftCornerOp r.val c.val := (mul_assoc _ _ _).symm
          exact congrArg Subtype.val hmc
        rw [commute_iff_eq]
        apply Function.LeftInverse.injective (compressOp_liftCornerOp r.val)
        rw [liftCornerOp_mul, liftCornerOp_mul]
        exact hcomm_lift
      have hcomm_C : ∀ c₁ c₂ : C, c₁ * c₂ = c₂ * c₁ := fun c₁ c₂ ↦ by
        have hc₁ : c₁.val ∈ C.commutant := commute_of_forall_starProjection fun q hq ↦
          hcomm_proj q hq c₁
        exact Subtype.ext ((mem_commutant_iff.mp hc₁ c₂.val c₂.property).symm)
      let cx : C := ⟨compressOp r.val (r.val * x.val * r.val),
        compressOp_mem_cornerVonNeumannAlgebra r.property (M.isStarProjection_coe hr)
            (r * x * r).property⟩
      let cy : C := ⟨compressOp r.val (r.val * y.val * r.val),
        compressOp_mem_cornerVonNeumannAlgebra r.property (M.isStarProjection_coe hr)
            (r * y * r).property⟩
      have hrr : r.val * r.val = r.val := (M.isStarProjection_coe hr).isIdempotentElem.eq
      have hcx : liftCornerOp r.val cx.val = r.val * x.val * r.val := by
        dsimp [cx]; rw [liftCornerOp_compressOp (M.isStarProjection_coe hr)]
        rw [← mul_assoc r.val (r.val * x.val), ← mul_assoc r.val r.val x.val, hrr,
          mul_assoc (r.val * x.val) r.val r.val, hrr]
      have hcy : liftCornerOp r.val cy.val = r.val * y.val * r.val := by
        dsimp [cy]; rw [liftCornerOp_compressOp (M.isStarProjection_coe hr)]
        rw [← mul_assoc r.val (r.val * y.val), ← mul_assoc r.val r.val y.val, hrr,
          mul_assoc (r.val * y.val) r.val r.val, hrr]
      have hxy := congrArg (fun c : C ↦ liftCornerOp r.val c.val) (hcomm_C cx cy)
      change liftCornerOp r.val (cx.val * cy.val) = liftCornerOp r.val (cy.val * cx.val) at hxy
      rw [liftCornerOp_mul, liftCornerOp_mul, hcx, hcy] at hxy
      apply Subtype.ext
      exact hxy
    exact hr0 (hno_ab r hr_ab)
  push Not at hnot_all
  obtain ⟨p, hp, hp_le, hw0⟩ := hnot_all
  let w : M := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M p
    * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M (r - p)
  have hcp := isCentralStarProjection_centralSupport M p
  have hcrp := isCentralStarProjection_centralSupport M (r - p)
  have hw : StarProjection.IsCentralStarProjection w := isCentralStarProjection_mul' hcp hcrp
  have hrp : IsStarProjection (r - p) := hp_le.isStarProjection_sub hp hr
  let e₁ : M := w * p
  let e₂ : M := w * (r - p)
  have he₁ : IsStarProjection e₁ := isStarProjection_mul_central' hw hp
  have he₂ : IsStarProjection e₂ := isStarProjection_mul_central' hw hrp
  have he₁_le : StarProjection.ProjLe e₁ r := by
    rw [StarProjection.projLe_iff]; dsimp [e₁]; rw [mul_assoc, hp_le.mul_eq]
  have he₂_le : StarProjection.ProjLe e₂ r := by
    have hrp_le : StarProjection.ProjLe (r - p) r := by
      rw [StarProjection.projLe_iff, sub_mul, hr.isIdempotentElem.eq, hp_le.mul_eq]
    rw [StarProjection.projLe_iff]; dsimp [e₂]; rw [mul_assoc, hrp_le.mul_eq]
  have he_orth : e₁ * e₂ = 0 := by
    dsimp [e₁, e₂]
    calc (w * p) * (w * (r - p))
        = (w * w) * (p * (r - p)) := by
            rw [mul_assoc w p, ← mul_assoc p w, hw.mul_comm p, mul_assoc w p, ← mul_assoc]
      _ = (w * w) * 0 := by rw [mul_sub, hp.isIdempotentElem.eq, hp_le.mul_eq, sub_self]
      _ = 0 := mul_zero _
  obtain ⟨z, hz, hz1, hz2⟩ := generalized_projection_comparison M he₁ he₂
  have hw_cs1 : PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M e₁ = w := by
    calc PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M e₁ = w
      * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M p :=
      centralSupport_mul_central M hw
      _ = PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M p *
        (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M (r - p)
        * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M p) := mul_assoc _ _ _
      _ = PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M p *
        (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M p
        * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M (r - p)) := by
          rw [hcrp.mul_comm]
      _ = (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M p
        * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M p)
        * PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M (r - p) :=
          (mul_assoc _ _ _).symm
      _ = w := by rw [hcp.isStarProjection.isIdempotentElem.eq]
  have hw_cs2 : PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M e₂ = w := by
    dsimp [e₂]; rw [centralSupport_mul_central M hw]
    dsimp [w]; rw [mul_assoc, hcrp.isStarProjection.isIdempotentElem.eq]
  have hdisj : z * e₁ ≠ 0 ∨ (1 - z) * e₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hc : ∀ x : M, PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M x = 0 ↔ x
      = 0 := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport_eq_zero_iff M
    have hz_w : z * w = 0 := by
      have hc0 : PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M (z * e₁) = 0 :=
        (hc _).mpr hboth.1
      rwa [centralSupport_mul_central M hz, hw_cs1] at hc0
    have h1z_w : (1 - z) * w = 0 := by
      have hc0 : PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M ((1 - z) * e₂) = 0
        := (hc _).mpr hboth.2
      rwa [centralSupport_mul_central M (isCentralStarProjection_one_sub' hz), hw_cs2] at hc0
    have hw_zero : w = 0 := by
      calc w = z * w + (1 - z) * w := by rw [← add_mul, add_sub_cancel, one_mul]
        _ = 0 := by rw [hz_w, h1z_w, add_zero]
    exact hw0 hw_zero
  have hne_of_equiv :
      ∀ {x y : M}, StarProjection.MurrayVonNeumannEquiv x y → x ≠ 0 → y ≠ 0 := by
    rintro x y ⟨v, rfl, rfl⟩ hx0 hy0
    have hsv : star (star v) * star v = 0 := by simpa [star_star] using hy0
    have hv0 : v = 0 := star_eq_zero.mp (star_mul_self_eq_zero.mp hsv)
    exact hx0 (by simp [hv0])
  rcases hdisj with hne | hne
  · obtain ⟨b, hb, hb_le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hz1
    have ha : IsStarProjection (z * e₁) := isStarProjection_mul_central' hz he₁
    have hb_r : StarProjection.ProjLe b r := hb_le.trans (by
      rw [StarProjection.projLe_iff, mul_assoc, he₂_le.mul_eq])
    have ha_r : StarProjection.ProjLe (z * e₁) r := by
      rw [StarProjection.projLe_iff, mul_assoc, he₁_le.mul_eq]
    have hab_orth : (z * e₁) * b = 0 := by
      have hb_l : (z * e₂) * b = b :=
        hb_le.mul_eq_right hb (isStarProjection_mul_central' hz he₂)
      calc (z * e₁) * b = (z * e₁) * ((z * e₂) * b) := by rw [hb_l]
        _ = ((z * z) * (e₁ * e₂)) * b := by
            rw [← mul_assoc (z * e₁), mul_assoc z e₁ (z * e₂), ← mul_assoc e₁ z e₂,
              hz.mul_comm e₁, mul_assoc z e₁ e₂, ← mul_assoc z z]
        _ = 0 := by rw [he_orth, mul_zero, zero_mul]
    exact ⟨z * e₁, b, ha, hb, hne, hne_of_equiv heq hne, ha_r, hb_r, hab_orth, heq⟩
  · obtain ⟨b, hb, hb_le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hz2
    have h1z := isCentralStarProjection_one_sub' hz
    have ha : IsStarProjection ((1 - z) * e₂) := isStarProjection_mul_central' h1z he₂
    have hb_r : StarProjection.ProjLe b r := hb_le.trans (by
      rw [StarProjection.projLe_iff, mul_assoc, he₁_le.mul_eq])
    have ha_r : StarProjection.ProjLe ((1 - z) * e₂) r := by
      rw [StarProjection.projLe_iff, mul_assoc, he₂_le.mul_eq]
    have hab_orth : ((1 - z) * e₂) * b = 0 := by
      have h21 : e₂ * e₁ = 0 :=
        StarProjection.mul_eq_zero_symm_of_isStarProjection he₁ he₂ he_orth
      calc ((1 - z) * e₂) * b = ((1 - z) * e₂) * (((1 - z) * e₁) * b) := by
            rw [hb_le.mul_eq_right hb (isStarProjection_mul_central' h1z he₁)]
        _ = (((1 - z) * (1 - z)) * (e₂ * e₁)) * b := by
            rw [← mul_assoc ((1 - z) * e₂), mul_assoc (1 - z) e₂ ((1 - z) * e₁),
              ← mul_assoc e₂ (1 - z) e₁, h1z.mul_comm e₂, mul_assoc (1 - z) e₂ e₁,
              ← mul_assoc (1 - z) (1 - z)]
        _ = 0 := by rw [h21, mul_zero, zero_mul]
    exact ⟨(1 - z) * e₂, b, ha, hb, hne, hne_of_equiv heq hne, ha_r, hb_r, hab_orth, heq⟩

private lemma dite_emb_proj {α : Type*} [Zero α] {S : Type*} (f : S → ℕ)
    (hf : Function.Injective f) (g : S → α) (s : S) [Decidable (∃ s' : S, f s' = f s)] :
    (if h : ∃ s' : S, f s' = f s then g h.choose else 0) = g s := by
  split_ifs with h
  · exact congrArg g (hf h.choose_spec)
  · exact absurd ⟨s, rfl⟩ h

/-- Any projection `e` in a von Neumann algebra without nonzero abelian projections and with a
faithful normal tracial state splits into two orthogonal Murray–von Neumann equivalent halves. -/
theorem exists_split_halves_of_no_abelian {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (_hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) {e : M} (he : IsStarProjection e) :
    ∃ e₁ e₂ : M, IsStarProjection e₁ ∧ IsStarProjection e₂ ∧ e₁ * e₂ = 0 ∧
      e₁ + e₂ = e ∧ StarProjection.MurrayVonNeumannEquiv e₁ e₂ := by
  let Valid : M × M → Prop := fun p ↦
    IsStarProjection p.1 ∧ IsStarProjection p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      StarProjection.ProjLe p.1 e ∧ StarProjection.ProjLe p.2 e ∧
      p.1 * p.2 = 0 ∧ StarProjection.MurrayVonNeumannEquiv p.1 p.2
  let P : Set (Set (M × M)) := {S | (∀ x ∈ S, Valid x) ∧
    S.Pairwise fun x y ↦ (x.1 + x.2) * (y.1 + y.2) = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun x ⟨T, hTc, hxT⟩ ↦ (hc hTc).1 x hxT,
      fun x ⟨T₁, hT₁, hx⟩ y ⟨T₂, hT₂, hy⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hx) hy hne) (fun h ↦ (hc hT₁).2 hx (h hy) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hsum_proj : ∀ x ∈ S, IsStarProjection (x.1 + x.2) := fun x hx ↦
    isStarProjection_add' (hSP.1 x hx).1 (hSP.1 x hx).2.1 (hSP.1 x hx).2.2.2.2.2.2.1
  have hsum_le : ∀ x ∈ S, StarProjection.ProjLe (x.1 + x.2) e := fun x hx ↦ by
    rw [StarProjection.projLe_iff, add_mul, (hSP.1 x hx).2.2.2.2.1.mul_eq,
      (hSP.1 x hx).2.2.2.2.2.1.mul_eq]
  let Q : M := projSupFamily (fun x : S ↦ x.val.1 + x.val.2)
  have hQ : IsStarProjection Q := isStarProjection_projSupFamily _
  have hQ_le : StarProjection.ProjLe Q e := projSupFamily_projLe
    (fun x : S ↦ hsum_proj x.val x.property) he (fun x ↦ hsum_le x.val x.property)
  let rem : M := e - Q
  have hrem : IsStarProjection rem := hQ_le.isStarProjection_sub hQ he
  have hrem_zero : rem = 0 := by
    by_contra hrem0
    obtain ⟨a, b, ha, hb, ha0, hb0, ha_rem, hb_rem, hab, heq⟩ :=
      exists_nonzero_equiv_orthogonal_subproj hno_ab hrem hrem0
    have hrem_le_e : StarProjection.ProjLe rem e := by
      rw [StarProjection.projLe_iff]; dsimp [rem]
      rw [sub_mul, he.isIdempotentElem.eq, hQ_le.mul_eq]
    have ha_e : StarProjection.ProjLe a e := ha_rem.trans hrem_le_e
    have hb_e : StarProjection.ProjLe b e := hb_rem.trans hrem_le_e
    have hQ_rem : Q * rem = 0 := by
      dsimp [rem]; rw [mul_sub, hQ_le.mul_eq, hQ.isIdempotentElem.eq, sub_self]
    have hnot_mem : (a, b) ∉ S := fun hmem ↦ by
      have hle := projLe_projSupFamily (fun x : S ↦ x.val.1 + x.val.2)
        (fun x ↦ hsum_proj x.val x.property) ⟨(a, b), hmem⟩
      have ha_Q : StarProjection.ProjLe a Q := (StarProjection.projLe_iff.mpr <| by
        calc a * (a + b) = a * a + a * b := mul_add _ _ _
          _ = a := by rw [ha.isIdempotentElem.eq, hab, add_zero]).trans hle
      have hzero : a = a * (Q * rem) := by
        calc a = a * rem := ha_rem.mul_eq.symm
          _ = (a * Q) * rem := by rw [ha_Q.mul_eq]
          _ = a * (Q * rem) := mul_assoc _ _ _
      rw [hQ_rem, mul_zero] at hzero
      exact ha0 hzero
    have hins : insert (a, b) S ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro x (rfl | hx)
        · exact ⟨ha, hb, ha0, hb0, ha_e, hb_e, hab, heq⟩
        · exact hSP.1 x hx
      · have horth_rem : ∀ y ∈ S, (a + b) * (y.1 + y.2) = 0 := fun y hy ↦ by
          have hy_Q : StarProjection.ProjLe (y.1 + y.2) Q :=
            projLe_projSupFamily (fun x : S ↦ x.val.1 + x.val.2)
              (fun x ↦ hsum_proj x.val x.property) ⟨y, hy⟩
          have hab_rem : StarProjection.ProjLe (a + b) rem := by
            rw [StarProjection.projLe_iff, add_mul, ha_rem.mul_eq, hb_rem.mul_eq]
          have hrem_Q : rem * Q = 0 :=
            StarProjection.mul_eq_zero_symm_of_isStarProjection hQ hrem hQ_rem
          calc (a + b) * (y.1 + y.2)
              = ((a + b) * rem) * (Q * (y.1 + y.2)) := by
                  rw [hab_rem.mul_eq, hy_Q.mul_eq_right (hsum_proj y hy) hQ]
            _ = (a + b) * ((rem * Q) * (y.1 + y.2)) := by simp only [mul_assoc]
            _ = 0 := by rw [hrem_Q, zero_mul, mul_zero]
        rintro x (rfl | hx) y (rfl | hy) hxy
        · exact (hxy rfl).elim
        · exact horth_rem y hy
        · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
            (isStarProjection_add' ha hb hab) (hsum_proj x hx) (horth_rem x hx)
        · exact hSP.2 hx hy hxy
    exact hnot_mem (hSmax hins (Set.subset_insert _ _) (Set.mem_insert _ _))
  have hQe : Q = e := (sub_eq_zero.mp hrem_zero).symm
  have hhorth_S : ∀ x y : S, x ≠ y → (x.val.1 + x.val.2) * (y.val.1 + y.val.2) = 0 := fun x y hxy ↦
    hSP.2 x.property y.property (fun h ↦ hxy (Subtype.ext h))
  have hhas := hasSum_trace_projSupFamily_of_isUltraweakNormLimit hτ_ul hfaith
    (fun x : S ↦ x.val.1 + x.val.2) (fun x ↦ hsum_proj x.val x.property) hhorth_S
  have hcnt : Countable S := by
    have hsupp : Function.support (fun x : S ↦ (τ (x.val.1 + x.val.2)).re) = Set.univ := by
      ext x; simp only [Function.mem_support, Set.mem_univ, iff_true]
      have hx_proj := hsum_proj x.val x.property
      have him := (positiveLinearMap_map_proj_nonneg_im_zero τ hx_proj).2
      intro h0
      have hz : x.val.1 + x.val.2 = 0 := hfaith _ (by
        rw [hx_proj.isSelfAdjoint.star_eq, hx_proj.isIdempotentElem.eq]
        exact Complex.ext h0 him)
      have ha0 : x.val.1 = 0 := by
        have hmul := congrArg (· * x.val.1) hz
        rw [add_mul, (hSP.1 x.val x.property).1.isIdempotentElem.eq,
          StarProjection.mul_eq_zero_symm_of_isStarProjection (hSP.1 x.val x.property).1
              (hSP.1 x.val x.property).2.1
            (hSP.1 x.val x.property).2.2.2.2.2.2.1, add_zero, zero_mul] at hmul
        exact hmul
      exact (hSP.1 x.val x.property).2.2.1 ha0
    have hcnt_univ := hhas.summable.countable_support
    rw [hsupp] at hcnt_univ
    exact Set.countable_univ_iff.mp hcnt_univ
  obtain ⟨emb_fn, hemb_inj⟩ := Countable.exists_injective_nat S
  classical
  let p : ℕ → M := fun n ↦ if h : ∃ s : S, emb_fn s = n then h.choose.val.1 else 0
  let q : ℕ → M := fun n ↦ if h : ∃ s : S, emb_fn s = n then h.choose.val.2 else 0
  have hp_proj (n : ℕ) : IsStarProjection (p n) := by
    dsimp [p]; split_ifs with h
    · exact (hSP.1 h.choose.val h.choose.property).1
    · exact IsStarProjection.zero M
  have hq_proj (n : ℕ) : IsStarProjection (q n) := by
    dsimp [q]; split_ifs with h
    · exact (hSP.1 h.choose.val h.choose.property).2.1
    · exact IsStarProjection.zero M
  have hpq_sum_orth : ∀ i j : ℕ, i ≠ j → (p i + q i) * (p j + q j) = 0 := fun i j hij ↦ by
    dsimp [p, q]; split_ifs with hi hj
    · refine hSP.2 hi.choose.property hj.choose.property fun heq ↦ hij ?_
      rw [← hi.choose_spec, ← hj.choose_spec]; exact congrArg emb_fn (Subtype.ext heq)
    · simp
    · simp
    · simp
  have hpq_same : ∀ n : ℕ, p n * q n = 0 := fun n ↦ by
    dsimp [p, q]; split_ifs with h
    · exact (hSP.1 h.choose.val h.choose.property).2.2.2.2.2.2.1
    · simp
  have hcross : ∀ m n : ℕ, p m * q n = 0 := fun m n ↦ by
    by_cases hmn : m = n
    · subst hmn; exact hpq_same m
    · have hor := hpq_sum_orth m n hmn
      have h1 : p m * ((p m + q m) * (p n + q n)) * q n = 0 := by rw [hor, mul_zero, zero_mul]
      have hmp : p m * (p m + q m) = p m := by
        rw [mul_add, (hp_proj m).isIdempotentElem.eq, hpq_same m, add_zero]
      have hnq : (p n + q n) * q n = q n := by
        rw [add_mul, hpq_same n, (hq_proj n).isIdempotentElem.eq, zero_add]
      calc p m * q n = (p m * (p m + q m)) * ((p n + q n) * q n) := by rw [hmp, hnq]
        _ = p m * ((p m + q m) * (p n + q n)) * q n := by simp only [mul_assoc]
        _ = 0 := h1
  have hp_orth : ∀ i j : ℕ, i ≠ j → p i * p j = 0 := fun i j hij ↦ by
    have hor := hpq_sum_orth i j hij
    have hip : p i * (p i + q i) = p i := by
      rw [mul_add, (hp_proj i).isIdempotentElem.eq, hpq_same i, add_zero]
    have hjp : (p j + q j) * p j = p j := by
      rw [add_mul, (hp_proj j).isIdempotentElem.eq,
        StarProjection.mul_eq_zero_symm_of_isStarProjection (hp_proj j) (hq_proj j) (hpq_same j),
        add_zero]
    calc p i * p j = (p i * (p i + q i)) * ((p j + q j) * p j) := by rw [hip, hjp]
      _ = p i * ((p i + q i) * (p j + q j)) * p j := by simp only [mul_assoc]
      _ = 0 := by rw [hor, mul_zero, zero_mul]
  have hq_orth : ∀ i j : ℕ, i ≠ j → q i * q j = 0 := fun i j hij ↦ by
    have hor := hpq_sum_orth i j hij
    have hiq : q i * (p i + q i) = q i := by
      rw [mul_add, StarProjection.mul_eq_zero_symm_of_isStarProjection (hp_proj i) (hq_proj i)
        (hpq_same i), (hq_proj i).isIdempotentElem.eq, zero_add]
    have hjq : (p j + q j) * q j = q j := by
      rw [add_mul, hpq_same j, (hq_proj j).isIdempotentElem.eq, zero_add]
    calc q i * q j = (q i * (p i + q i)) * ((p j + q j) * q j) := by rw [hiq, hjq]
      _ = q i * ((p i + q i) * (p j + q j)) * q j := by simp only [mul_assoc]
      _ = 0 := by rw [hor, mul_zero, zero_mul]
  have hpq_eq : ∀ n : ℕ, StarProjection.MurrayVonNeumannEquiv (p n) (q n) := fun n ↦ by
    dsimp [p, q]; split_ifs with h
    · exact (hSP.1 h.choose.val h.choose.property).2.2.2.2.2.2.2
    · exact ⟨0, by simp, by simp⟩
  let e₁ : M := projSupFamily p
  let e₂ : M := projSupFamily q
  have he₁ : IsStarProjection e₁ := isStarProjection_projSupFamily p
  have he₂ : IsStarProjection e₂ := isStarProjection_projSupFamily q
  have he_orth : e₁ * e₂ = 0 := by
    apply Subtype.ext; ext x
    have hhas_q := (hasSum_projSupFamily_apply hq_proj (fun i j hij ↦ hq_orth i j hij) x).1
    have hmap := hhas_q.map (e₁ : H →L[ℂ] H) (e₁ : H →L[ℂ] H).continuous
    have hzero : ∀ n : ℕ, (e₁ : H →L[ℂ] H) ((q n : H →L[ℂ] H) x) = 0 := fun n ↦ by
      have hhas_p := (hasSum_projSupFamily_apply hp_proj hp_orth ((q n : H →L[ℂ] H) x)).1
      have h0 : (fun m : ℕ ↦ (p m : H →L[ℂ] H) ((q n : H →L[ℂ] H) x)) = 0 := by
        ext m; change ((p m * q n : M) : H →L[ℂ] H) x = 0; rw [hcross m n]; simp
      rw [h0] at hhas_p
      exact hhas_p.unique hasSum_zero
    have hzero' : (fun n : ℕ ↦ (e₁ : H →L[ℂ] H) ((q n : H →L[ℂ] H) x)) = fun _ ↦ 0 :=
      funext hzero
    change HasSum (fun n : ℕ ↦ (e₁ : H →L[ℂ] H) ((q n : H →L[ℂ] H) x)) _ at hmap
    rw [hzero'] at hmap
    change (e₁ : H →L[ℂ] H) ((projSupFamily q : H →L[ℂ] H) x) = 0
    exact hmap.unique hasSum_zero
  have he_le₁ : StarProjection.ProjLe e₁ e := projSupFamily_projLe hp_proj he fun n ↦ by
    dsimp [p]; split_ifs with h
    · exact (hSP.1 h.choose.val h.choose.property).2.2.2.2.1
    · rw [StarProjection.projLe_iff, zero_mul]
  have he_le₂ : StarProjection.ProjLe e₂ e := projSupFamily_projLe hq_proj he fun n ↦ by
    dsimp [q]; split_ifs with h
    · exact (hSP.1 h.choose.val h.choose.property).2.2.2.2.2.1
    · rw [StarProjection.projLe_iff, zero_mul]
  have he_sum_proj : IsStarProjection (e₁ + e₂) := isStarProjection_add' he₁ he₂ he_orth
  have he_sum_le : StarProjection.ProjLe (e₁ + e₂) e := by
    rw [StarProjection.projLe_iff, add_mul, he_le₁.mul_eq, he_le₂.mul_eq]
  have hhas_p := hasSum_trace_projSupFamily_nat_of_isUltraweakNormLimit hτ_ul p hp_proj hp_orth
  have hhas_q := hasSum_trace_projSupFamily_nat_of_isUltraweakNormLimit hτ_ul q hq_proj hq_orth
  have hp_emb : ∀ s : S, p (emb_fn s) = s.val.1 :=
    fun s ↦ dite_emb_proj emb_fn hemb_inj (fun u : S ↦ u.val.1) s
  have hq_emb : ∀ s : S, q (emb_fn s) = s.val.2 :=
    fun s ↦ dite_emb_proj emb_fn hemb_inj (fun u : S ↦ u.val.2) s
  have hhas_nat_Q : HasSum (fun n : ℕ ↦ (τ (p n + q n)).re) (τ Q).re := by
    refine (hemb_inj.hasSum_iff (f := fun n ↦ (τ (p n + q n)).re) ?_).mp ?_
    · intro n hn
      have hnex : ¬ ∃ s : S, emb_fn s = n := fun ⟨s, hs⟩ ↦ hn ⟨s, hs⟩
      have hp0 : p n = 0 := dite_eq_right_of_eq_false (eq_false hnex)
      have hq0 : q n = 0 := dite_eq_right_of_eq_false (eq_false hnex)
      rw [hp0, hq0, add_zero, map_zero, Complex.zero_re]
    · have hcomp : ((fun n ↦ (τ (p n + q n)).re) ∘ emb_fn) =
          fun s : S ↦ (τ (s.val.1 + s.val.2)).re := by
        ext s
        change (τ (p (emb_fn s) + q (emb_fn s))).re = (τ (s.val.1 + s.val.2)).re
        rw [hp_emb s, hq_emb s]
      rw [hcomp]
      exact hhas
  have hτ_sum : (τ (e₁ + e₂)).re = (τ e).re := by
    have hadd_nat : HasSum (fun n : ℕ ↦ (τ (p n + q n)).re) ((τ e₁).re + (τ e₂).re) := by
      simpa [map_add, Complex.add_re] using hhas_p.add hhas_q
    rw [map_add, Complex.add_re, hadd_nat.unique hhas_nat_Q, hQe]
  exact ⟨e₁, e₂, he₁, he₂, he_orth,
    re_eq_of_projLe_trace hfaith he_sum_proj he he_sum_le hτ_sum,
    murrayVonNeumannEquiv_projSupFamily hp_proj hq_proj hp_orth hq_orth hpq_eq⟩

private lemma murrayVonNeumannEquiv_trans' {M : VonNeumannAlgebra H} {p q r : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hr : IsStarProjection r)
    (hpq : StarProjection.MurrayVonNeumannEquiv p q)
    (hqr : StarProjection.MurrayVonNeumannEquiv q r) :
    StarProjection.MurrayVonNeumannEquiv p r := by
  obtain ⟨u, hu1, hu2⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp hpq
  obtain ⟨v, hv1, hv2⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp hqr
  have hnu := StarProjection.normalized_partialIsometry_of_star_mul hp hq hu1 hu2
  have hnv := StarProjection.normalized_partialIsometry_of_star_mul hq hr hv1 hv2
  let u' := q * u * p
  let v' := r * v * q
  refine StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨v' * u', ?_, ?_⟩
  · calc star (v' * u') * (v' * u')
        = star u' * (star v' * v') * u' := by simp only [star_mul, mul_assoc]
      _ = star u' * q * u' := by rw [hnv.1]
      _ = (star u' * (u' * star u')) * u' := by rw [hnu.2.1]
      _ = (star u' * u') * (star u' * u') := by simp only [mul_assoc]
      _ = p := by rw [hnu.1, hp.isIdempotentElem.eq]
  · calc (v' * u') * star (v' * u')
        = v' * (u' * star u') * star v' := by simp only [star_mul, mul_assoc]
      _ = v' * q * star v' := by rw [hnu.2.1]
      _ = (v' * (star v' * v')) * star v' := by rw [hnv.1]
      _ = (v' * star v') * (v' * star v') := by simp only [mul_assoc]
      _ = r := by rw [hnv.2.1, hr.isIdempotentElem.eq]

/-- Any projection `e` in a diffuse finite von Neumann algebra partitions into `2 ^ k`
pairwise orthogonal, mutually Murray–von Neumann equivalent projections. -/
theorem exists_dyadic_partition_of_no_abelian {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) (k : ℕ) {e : M} (he : IsStarProjection e) :
    ∃ q : Fin (2 ^ k) → M, (∀ i, IsStarProjection (q i)) ∧
      (∀ i j, i ≠ j → q i * q j = 0) ∧
      (∀ i j, StarProjection.MurrayVonNeumannEquiv (q i) (q j)) ∧
      ∑ i : Fin (2 ^ k), q i = e := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ e, fun _ ↦ he,
      fun i j hij ↦ False.elim (hij (Fin.ext (by
        have hi : i.val < 1 := by simp
        have hj : j.val < 1 := by simp
        omega))),
      fun _ _ ↦ ⟨e, by rw [he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq],
        by rw [he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq]⟩,
      by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, horth, heq, hsum⟩ := ih
    have hk_pos : 0 < 2 ^ k := pow_pos (by decide) k
    let z0 : Fin (2 ^ k) := ⟨0, hk_pos⟩
    obtain ⟨a0, b0, ha0, hb0, hab0_orth, hab0_sum, hab0_eq⟩ :=
      exists_split_halves_of_no_abelian hno_ab hτ_tr hfaith hτ_ul (hp z0)
    choose v hv_star hv_mul using fun i : Fin (2 ^ k) ↦
      StarProjection.murrayVonNeumannEquiv_iff.mp (heq z0 i)
    let w : Fin (2 ^ k) → M := fun i ↦ p i * v i * p z0
    have hw_star : ∀ i, star (w i) * w i = p z0 := fun i ↦
      (StarProjection.normalized_partialIsometry_of_star_mul (hp z0) (hp i) (hv_star i)
        (hv_mul i)).1
    have hw_mul : ∀ i, w i * star (w i) = p i := fun i ↦
      (StarProjection.normalized_partialIsometry_of_star_mul (hp z0) (hp i) (hv_star i)
        (hv_mul i)).2.1
    have hw_right : ∀ i, w i * p z0 = w i := fun i ↦ by
      dsimp [w]; rw [mul_assoc, (hp z0).isIdempotentElem.eq]
    let a : Fin (2 ^ k) → M := fun i ↦ w i * a0 * star (w i)
    let b : Fin (2 ^ k) → M := fun i ↦ w i * b0 * star (w i)
    have ha0_le : StarProjection.ProjLe a0 (p z0) := by
      rw [StarProjection.projLe_iff]
      calc a0 * p z0 = a0 * (a0 + b0) := by rw [hab0_sum]
        _ = a0 := by rw [mul_add, ha0.isIdempotentElem.eq, hab0_orth, add_zero]
    have hb0_le : StarProjection.ProjLe b0 (p z0) := by
      rw [StarProjection.projLe_iff]
      calc b0 * p z0 = b0 * (a0 + b0) := by rw [hab0_sum]
        _ = b0 := by
            rw [mul_add, StarProjection.mul_eq_zero_symm_of_isStarProjection ha0 hb0 hab0_orth,
              hb0.isIdempotentElem.eq, zero_add]
    have ha_proj : ∀ i, IsStarProjection (a i) := fun i ↦
      ⟨by dsimp [a]
          calc (w i * a0 * star (w i)) * (w i * a0 * star (w i))
              = w i * (a0 * (star (w i) * w i) * a0) * star (w i) := by simp only [mul_assoc]
            _ = w i * (a0 * p z0 * a0) * star (w i) := by rw [hw_star i]
            _ = w i * (a0 * a0) * star (w i) := by rw [ha0_le.mul_eq]
            _ = w i * a0 * star (w i) := by rw [ha0.isIdempotentElem.eq],
       by dsimp [a]
          rw [IsSelfAdjoint, star_mul (w i * a0) (star (w i)), star_star (w i), star_mul (w i) a0,
            ha0.isSelfAdjoint.star_eq, ← mul_assoc]⟩
    have hb_proj : ∀ i, IsStarProjection (b i) := fun i ↦
      ⟨by dsimp [b]
          calc (w i * b0 * star (w i)) * (w i * b0 * star (w i))
              = w i * (b0 * (star (w i) * w i) * b0) * star (w i) := by simp only [mul_assoc]
            _ = w i * (b0 * p z0 * b0) * star (w i) := by rw [hw_star i]
            _ = w i * (b0 * b0) * star (w i) := by rw [hb0_le.mul_eq]
            _ = w i * b0 * star (w i) := by rw [hb0.isIdempotentElem.eq],
       by dsimp [b]
          rw [IsSelfAdjoint, star_mul (w i * b0) (star (w i)), star_star (w i), star_mul (w i) b0,
            hb0.isSelfAdjoint.star_eq, ← mul_assoc]⟩
    have hab_orth : ∀ i, a i * b i = 0 := fun i ↦ by
      dsimp [a, b]
      calc (w i * a0 * star (w i)) * (w i * b0 * star (w i))
          = w i * (a0 * (star (w i) * w i) * b0) * star (w i) := by simp only [mul_assoc]
        _ = w i * (a0 * p z0 * b0) * star (w i) := by rw [hw_star i]
        _ = w i * (a0 * b0) * star (w i) := by rw [ha0_le.mul_eq]
        _ = 0 := by rw [hab0_orth, mul_zero, zero_mul]
    have hab_sum : ∀ i, a i + b i = p i := fun i ↦ by
      dsimp [a, b]
      rw [← add_mul (w i * a0) (w i * b0) (star (w i)), ← mul_add (w i) a0 b0,
        hab0_sum, hw_right i, hw_mul i]
    have ha_eq_a0 : ∀ i, StarProjection.MurrayVonNeumannEquiv (a i) a0 := fun i ↦ by
      refine StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨a0 * star (w i), ?_, ?_⟩
      · calc star (a0 * star (w i)) * (a0 * star (w i))
            = w i * (a0 * a0) * star (w i) := by
                rw [star_mul a0 (star (w i)), star_star (w i), ha0.isSelfAdjoint.star_eq]
                simp only [mul_assoc]
          _ = w i * a0 * star (w i) := by rw [ha0.isIdempotentElem.eq]
      · calc (a0 * star (w i)) * star (a0 * star (w i))
            = a0 * (star (w i) * w i) * a0 := by
                rw [star_mul a0 (star (w i)), star_star (w i), ha0.isSelfAdjoint.star_eq]
                simp only [mul_assoc]
          _ = a0 * p z0 * a0 := by rw [hw_star i]
          _ = a0 := by rw [ha0_le.mul_eq, ha0.isIdempotentElem.eq]
    have hb_eq_b0 : ∀ i, StarProjection.MurrayVonNeumannEquiv (b i) b0 := fun i ↦ by
      refine StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨b0 * star (w i), ?_, ?_⟩
      · calc star (b0 * star (w i)) * (b0 * star (w i))
            = w i * (b0 * b0) * star (w i) := by
                rw [star_mul b0 (star (w i)), star_star (w i), hb0.isSelfAdjoint.star_eq]
                simp only [mul_assoc]
          _ = w i * b0 * star (w i) := by rw [hb0.isIdempotentElem.eq]
      · calc (b0 * star (w i)) * star (b0 * star (w i))
            = b0 * (star (w i) * w i) * b0 := by
                rw [star_mul b0 (star (w i)), star_star (w i), hb0.isSelfAdjoint.star_eq]
                simp only [mul_assoc]
          _ = b0 * p z0 * b0 := by rw [hw_star i]
          _ = b0 := by rw [hb0_le.mul_eq, hb0.isIdempotentElem.eq]
    let splitFin : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) × Fin 2 := by
      rw [pow_succ]; exact finProdFinEquiv.symm
    let q : Fin (2 ^ (k + 1)) → M := fun idx ↦
      if (splitFin idx).2 = 0 then a (splitFin idx).1 else b (splitFin idx).1
    have hq_proj : ∀ idx, IsStarProjection (q idx) := fun idx ↦ by
      dsimp [q]; split_ifs
      · exact ha_proj _
      · exact hb_proj _
    have hle_parent : ∀ idx, StarProjection.ProjLe (q idx) (p (splitFin idx).1) := fun idx ↦ by
      rw [StarProjection.projLe_iff]
      dsimp [q]; split_ifs
      · calc a _ * p _ = a _ * (a _ + b _) := by rw [hab_sum]
          _ = a _ := by rw [mul_add, (ha_proj _).isIdempotentElem.eq, hab_orth, add_zero]
      · calc b _ * p _ = b _ * (a _ + b _) := by rw [hab_sum]
          _ = b _ := by
              rw [mul_add, StarProjection.mul_eq_zero_symm_of_isStarProjection (ha_proj _)
                (hb_proj _) (hab_orth _), (hb_proj _).isIdempotentElem.eq, zero_add]
    have hq_orth : ∀ idx₁ idx₂, idx₁ ≠ idx₂ → q idx₁ * q idx₂ = 0 := by
      intro idx₁ idx₂ hne
      by_cases h1 : (splitFin idx₁).1 = (splitFin idx₂).1
      · have h2 : (splitFin idx₁).2 ≠ (splitFin idx₂).2 := fun he2 ↦
          hne (splitFin.injective (Prod.ext h1 he2))
        dsimp [q]
        by_cases hx : (splitFin idx₁).2 = 0 <;> by_cases hy : (splitFin idx₂).2 = 0
        · exact absurd (hx.trans hy.symm) h2
        · simp only [hx, hy, ↓reduceIte]
          rw [h1]; exact hab_orth _
        · simp only [hx, hy, ↓reduceIte]
          rw [h1]
          exact StarProjection.mul_eq_zero_symm_of_isStarProjection (ha_proj _) (hb_proj _)
            (hab_orth _)
        · exact absurd (by omega : (splitFin idx₁).2 = (splitFin idx₂).2) h2
      · calc q idx₁ * q idx₂
            = (q idx₁ * p (splitFin idx₁).1) * (p (splitFin idx₂).1 * q idx₂) := by
                rw [(hle_parent idx₁).mul_eq,
                  (hle_parent idx₂).mul_eq_right (hq_proj idx₂) (hp _)]
          _ = q idx₁ * (p (splitFin idx₁).1 * p (splitFin idx₂).1) * q idx₂ := by
                simp only [mul_assoc]
          _ = 0 := by rw [horth _ _ h1, mul_zero, zero_mul]
    have hq_eq_a0 : ∀ idx, StarProjection.MurrayVonNeumannEquiv (q idx) a0 := fun idx ↦ by
      dsimp [q]; split_ifs
      · exact ha_eq_a0 _
      · exact murrayVonNeumannEquiv_trans' (hb_proj _) hb0 ha0 (hb_eq_b0 _) hab0_eq.symm
    refine ⟨q, hq_proj, hq_orth, fun idx₁ idx₂ ↦
      murrayVonNeumannEquiv_trans' (hq_proj idx₁) ha0 (hq_proj idx₂) (hq_eq_a0 idx₁)
        (hq_eq_a0 idx₂).symm, ?_⟩
    have hbij : ∑ idx : Fin (2 ^ (k + 1)), q idx =
        ∑ pr : Fin (2 ^ k) × Fin 2, if pr.2 = 0 then a pr.1 else b pr.1 :=
      Fintype.sum_equiv splitFin q (fun pr ↦ if pr.2 = 0 then a pr.1 else b pr.1) fun _ ↦ rfl
    rw [hbij, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one]
    simp_rw [hab_sum, hsum]

/-- Any projection `e` in a diffuse finite von Neumann algebra partitions into `N` (`N ≥ 1`)
pairwise orthogonal, mutually Murray–von Neumann equivalent projections. -/
theorem exists_equal_partition_of_no_abelian {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) {N : ℕ} (hN : 0 < N) {e : M} (he : IsStarProjection e) :
    ∃ q : Fin N → M, (∀ i, IsStarProjection (q i)) ∧
      (∀ i j, i ≠ j → q i * q j = 0) ∧
      (∀ i j, StarProjection.MurrayVonNeumannEquiv (q i) (q j)) ∧
      ∑ i : Fin N, q i = e := by
  have hN_le : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  let tail : Finset (Fin (2 ^ N)) := Finset.univ.filter fun j ↦ N ≤ j.val
  let head : Finset (Fin (2 ^ N)) := Finset.univ.filter fun j ↦ j.val < N
  let RemType := { r : M // IsStarProjection r }
  let nextRem : RemType → RemType := fun r ↦
    let d := (exists_dyadic_partition_of_no_abelian hno_ab hτ_tr hfaith hτ_ul N r.property).choose
    let hd :=
      (exists_dyadic_partition_of_no_abelian hno_ab hτ_tr hfaith hτ_ul N r.property).choose_spec
    ⟨∑ j ∈ tail, d j,
      isStarProjection_finset_sum tail d
        (fun j _ ↦ hd.1 j) (fun a _ b _ hab ↦ hd.2.1 a b hab)⟩
  let remSeq : ℕ → RemType := Nat.rec ⟨e, he⟩ fun _ prev ↦ nextRem prev
  let dAt (n : ℕ) : Fin (2 ^ N) → M :=
    (exists_dyadic_partition_of_no_abelian hno_ab hτ_tr hfaith hτ_ul N (remSeq n).property).choose
  have hdAt (n : ℕ) :=
    (exists_dyadic_partition_of_no_abelian hno_ab hτ_tr hfaith hτ_ul N
        (remSeq n).property).choose_spec
  let step (n : ℕ) (i : Fin N) : M := dAt n ⟨i.val, i.isLt.trans_le hN_le⟩
  have hstep_proj (n : ℕ) (i : Fin N) : IsStarProjection (step n i) := (hdAt n).1 _
  have hstep_eq (n : ℕ) (i j : Fin N) :
      StarProjection.MurrayVonNeumannEquiv (step n i) (step n j) := (hdAt n).2.2.1 _ _
  have hstep_le_rem (n : ℕ) (i : Fin N) :
      StarProjection.ProjLe (step n i) (remSeq n).val := by
    rw [StarProjection.projLe_iff, ← (hdAt n).2.2.2, Finset.mul_sum]
    rw [Finset.sum_eq_single ⟨i.val, i.isLt.trans_le hN_le⟩]
    · exact ((hdAt n).1 _).isIdempotentElem.eq
    · intro b _ hb; exact (hdAt n).2.1 _ _ hb.symm
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrem_next_le (n : ℕ) : StarProjection.ProjLe (remSeq (n + 1)).val (remSeq n).val := by
    rw [StarProjection.projLe_iff]
    change (∑ j ∈ tail, dAt n j) * (remSeq n).val = ∑ j ∈ tail, dAt n j
    rw [← (hdAt n).2.2.2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · exact ((hdAt n).1 j).isIdempotentElem.eq
    · intro b _ hb; exact (hdAt n).2.1 j b hb.symm
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hrem_le_of_le : ∀ {m n : ℕ}, m ≤ n →
      StarProjection.ProjLe (remSeq n).val (remSeq m).val := by
    intro m n hmn
    induction hmn with
    | refl => exact StarProjection.projLe_refl (remSeq m).property
    | step h ih => exact (hrem_next_le _).trans ih
  have hrem_next_orth (n : ℕ) (i : Fin N) : (remSeq (n + 1)).val * step n i = 0 := by
    change (∑ j ∈ tail, dAt n j) * dAt n ⟨i.val, i.isLt.trans_le hN_le⟩ = 0
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun j hj ↦ (hdAt n).2.1 j _ fun heq ↦ ?_
    have h1 : N ≤ j.val := (Finset.mem_filter.mp hj).2
    have h2 : j.val = i.val := congrArg Fin.val heq
    omega
  have hstep_orth_diff : ∀ m n : ℕ, m ≠ n → ∀ i j : Fin N, step m i * step n j = 0 := by
    intro m n hmn i j
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : StarProjection.ProjLe (step n j) (remSeq (m + 1)).val :=
        (hstep_le_rem n j).trans (hrem_le_of_le (Nat.succ_le_of_lt hlt))
      have h1 : step m i * (remSeq (m + 1)).val = 0 :=
        StarProjection.mul_eq_zero_symm_of_isStarProjection (remSeq (m +
            1)).property (hstep_proj m i)
          (hrem_next_orth m i)
      calc step m i * step n j
          = step m i * ((remSeq (m + 1)).val * step n j) := by
              rw [hle.mul_eq_right (hstep_proj n j) (remSeq (m + 1)).property]
        _ = (step m i * (remSeq (m + 1)).val) * step n j := by rw [mul_assoc]
        _ = 0 := by rw [h1, zero_mul]
    · have hle : StarProjection.ProjLe (step m i) (remSeq (n + 1)).val :=
        (hstep_le_rem m i).trans (hrem_le_of_le (Nat.succ_le_of_lt hgt))
      calc step m i * step n j
          = (step m i * (remSeq (n + 1)).val) * step n j := by rw [hle.mul_eq]
        _ = step m i * ((remSeq (n + 1)).val * step n j) := by rw [mul_assoc]
        _ = 0 := by rw [hrem_next_orth n j, mul_zero]
  have hstep_orth_same : ∀ n : ℕ, ∀ i j : Fin N, i ≠ j → step n i * step n j = 0 :=
    fun n i j hij ↦ (hdAt n).2.1 _ _ fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
  let q : Fin N → M := fun i ↦ projSupFamily (fun n ↦ step n i)
  have hq_proj : ∀ i, IsStarProjection (q i) := fun i ↦ isStarProjection_projSupFamily _
  have hq_orth : ∀ i j, i ≠ j → q i * q j = 0 := fun i j hij ↦ by
    apply Subtype.ext; ext x
    have hhas_j := (hasSum_projSupFamily_apply (fun n ↦ hstep_proj n j)
      (fun a b hab ↦ hstep_orth_diff a b hab j j) x).1
    have hmap := hhas_j.map (q i : H →L[ℂ] H) (q i : H →L[ℂ] H).continuous
    have hzero : ∀ n : ℕ, (q i : H →L[ℂ] H) ((step n j : H →L[ℂ] H) x) = 0 := by
      intro n
      have hhas_i := (hasSum_projSupFamily_apply (fun m ↦ hstep_proj m i)
        (fun a b hab ↦ hstep_orth_diff a b hab i i) ((step n j : H →L[ℂ] H) x)).1
      have h0 :
          (fun m : ℕ ↦ (step m i : H →L[ℂ] H) ((step n j : H →L[ℂ] H) x)) = 0 := by
        ext m; change ((step m i * step n j : M) : H →L[ℂ] H) x = 0
        by_cases hmn : m = n
        · subst hmn; rw [hstep_orth_same m i j hij]; simp
        · rw [hstep_orth_diff m n hmn i j]; simp
      rw [h0] at hhas_i
      exact hhas_i.unique hasSum_zero
    have hzero' : (fun n : ℕ ↦ (q i : H →L[ℂ] H) ((step n j : H →L[ℂ] H) x)) = fun _ ↦ 0 :=
      funext hzero
    change HasSum (fun n : ℕ ↦ (q i : H →L[ℂ] H) ((step n j : H →L[ℂ] H) x)) _ at hmap
    rw [hzero'] at hmap
    change (q i : H →L[ℂ] H) ((projSupFamily (fun n ↦ step n j) : H →L[ℂ] H) x) = 0
    exact hmap.unique hasSum_zero
  have hq_eq : ∀ i j, StarProjection.MurrayVonNeumannEquiv (q i) (q j) := fun i j ↦
    murrayVonNeumannEquiv_projSupFamily (fun n ↦ hstep_proj n i) (fun n ↦ hstep_proj n j)
      (fun a b hab ↦ hstep_orth_diff a b hab i i) (fun a b hab ↦ hstep_orth_diff a b hab j j)
      (fun n ↦ hstep_eq n i j)
  have hq_le_e : ∀ i, StarProjection.ProjLe (q i) e := fun i ↦
    projSupFamily_projLe (fun n ↦ hstep_proj n i) he fun n ↦
      (hstep_le_rem n i).trans (hrem_le_of_le (Nat.zero_le n))
  have hsum_proj : IsStarProjection (∑ i : Fin N, q i) :=
    isStarProjection_finset_sum Finset.univ q (fun i _ ↦ hq_proj i)
      (fun i _ j _ hij ↦ hq_orth i j hij)
  have hsum_le_e : StarProjection.ProjLe (∑ i : Fin N, q i) e := by
    rw [StarProjection.projLe_iff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (hq_le_e i).mul_eq
  have hstep_decomp : ∀ n : ℕ, (remSeq (n + 1)).val + ∑ i : Fin N, step n i = (remSeq n).val := by
    intro n
    have hpart :
        (∑ j ∈ tail, dAt n j) + ∑ j ∈ head, dAt n j = ∑ j : Fin (2 ^ N), dAt n j := by
      have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun j : Fin (2 ^ N) ↦ N ≤ j.val) (dAt n)
      simpa only [tail, head, not_le] using h
    have hhead : ∑ j ∈ head, dAt n j = ∑ i : Fin N, step n i :=
      Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin N))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.val, i.isLt.trans_le hN_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hhead]
    exact hpart.trans (hdAt n).2.2.2
  have hrem_sum : ∀ K : ℕ,
      (remSeq K).val + ∑ n ∈ Finset.range K, ∑ i : Fin N, step n i = e := by
    intro K
    induction K with
    | zero => simp [remSeq]
    | succ K ih =>
      rw [Finset.sum_range_succ, ← add_assoc, add_right_comm (remSeq (K + 1)).val _ _,
        hstep_decomp K, ih]
  let c : ℝ := 1 - (N : ℝ) / (2 ^ N : ℝ)
  have hc_nn : 0 ≤ c := by
    dsimp [c]; rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hN_le
  have hc_lt : c < 1 := by
    dsimp [c]; rw [sub_lt_self_iff]; positivity
  have hrem_decay : ∀ n : ℕ, (τ (remSeq n).val).re = c ^ n * (τ e).re := by
    intro n
    induction n with
    | zero => simp [remSeq]
    | succ n ih =>
      let j0 : Fin (2 ^ N) := ⟨0, pow_pos (by decide) N⟩
      have hd_re : ∀ j : Fin (2 ^ N), (τ (dAt n j)).re = (τ (dAt n j0)).re := fun j ↦
        re_eq_of_murrayVonNeumannEquiv hτ_tr ((hdAt n).2.2.1 j j0)
      have htot_re : (τ (remSeq n).val).re = (2 ^ N : ℝ) * (τ (dAt n j0)).re := by
        rw [← (hdAt n).2.2.2, map_sum, Complex.re_sum,
          Finset.sum_congr rfl fun j _ ↦ hd_re j]
        simp
      have hstep_re : (τ (∑ i : Fin N, step n i)).re = (N : ℝ) * (τ (dAt n j0)).re := by
        rw [map_sum, Complex.re_sum,
          Finset.sum_congr rfl fun i _ ↦ hd_re ⟨i.val, i.isLt.trans_le hN_le⟩]
        simp
      have hnext_re : (τ (remSeq (n + 1)).val).re + (τ (∑ i : Fin N, step n i)).re =
          (τ (remSeq n).val).re := by
        rw [← Complex.add_re, ← map_add, hstep_decomp n]
      have hval : (τ (remSeq (n + 1)).val).re = c * (τ (remSeq n).val).re := by
        have h1 : (τ (remSeq (n + 1)).val).re =
            (τ (remSeq n).val).re - (N : ℝ) * (τ (dAt n j0)).re := by linarith
        have h2 : (N : ℝ) * (τ (dAt n j0)).re =
            ((N : ℝ) / (2 ^ N : ℝ)) * (τ (remSeq n).val).re := by
          rw [htot_re]; field_simp
        rw [h1, h2]; dsimp [c]; ring
      rw [hval, ih, pow_succ]; ring
  have hhas_i : ∀ i : Fin N,
      HasSum (fun n : ℕ ↦ (τ (step n i)).re) (τ (q i)).re := fun i ↦
    hasSum_trace_projSupFamily_nat_of_isUltraweakNormLimit hτ_ul (fun n ↦ step n i)
      (fun n ↦ hstep_proj n i) (fun a b hab ↦ hstep_orth_diff a b hab i i)
  have hhas_sum : HasSum (fun n : ℕ ↦ ∑ i : Fin N, (τ (step n i)).re)
      (∑ i : Fin N, (τ (q i)).re) :=
    hasSum_sum fun i _ ↦ hhas_i i
  have hlim_rem : Tendsto (fun K : ℕ ↦ (τ (remSeq K).val).re) atTop (𝓝 0) := by
    simp_rw [hrem_decay]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt).mul_const (τ e).re
  have hlim_sum :
      Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, ∑ i : Fin N, (τ (step n i)).re)
        atTop (𝓝 (τ e).re) := by
    have heq_seq : ∀ K : ℕ, (∑ n ∈ Finset.range K, ∑ i : Fin N, (τ (step n i)).re) =
        (τ e).re - (τ (remSeq K).val).re := fun K ↦ by
      have h := congrArg (fun x : M ↦ (τ x).re) (hrem_sum K)
      simp only [map_add, map_sum, Complex.add_re, Complex.re_sum] at h
      linarith
    simp_rw [heq_seq]
    simpa using tendsto_const_nhds.sub hlim_rem
  have hτ_sum_eq : (τ (∑ i : Fin N, q i)).re = (τ e).re := by
    rw [map_sum, Complex.re_sum]
    exact tendsto_nhds_unique hhas_sum.tendsto_sum_nat hlim_sum
  exact ⟨q, hq_proj, hq_orth, hq_eq,
    re_eq_of_projLe_trace hfaith hsum_proj he hsum_le_e hτ_sum_eq⟩

/-- Any finite pairwise orthogonal family of mutually Murray–von Neumann equivalent projections in
a von Neumann algebra extends to a system of matrix units. -/
theorem exists_matrixUnits_of_equiv_proj {M : VonNeumannAlgebra H}
    {ι : Type*} [DecidableEq ι] (i₀ : ι) (p : ι → M) (hp : ∀ i, IsStarProjection (p i))
    (horth : ∀ i j, i ≠ j → p i * p j = 0)
    (heq : ∀ i, StarProjection.MurrayVonNeumannEquiv (p i) (p i₀)) :
    ∃ u : ι → ι → M, (∀ i, u i i = p i) ∧ (∀ i j, star (u i j) = u j i) ∧
      (∀ i j k l, u i j * u k l = if j = k then u i l else 0) := by
  choose v hv_star hv_mul using fun i ↦ StarProjection.murrayVonNeumannEquiv_iff.mp (heq i).symm
  let w : ι → M := fun i ↦ p i * v i * p i₀
  have hw_star : ∀ i, star (w i) * w i = p i₀ := fun i ↦
    (StarProjection.normalized_partialIsometry_of_star_mul (hp i₀) (hp i) (hv_star i)
      (hv_mul i)).1
  have hw_mul : ∀ i, w i * star (w i) = p i := fun i ↦
    (StarProjection.normalized_partialIsometry_of_star_mul (hp i₀) (hp i) (hv_star i)
      (hv_mul i)).2.1
  have hw_left : ∀ i, p i * w i = w i := fun i ↦ by
    dsimp [w]; rw [← mul_assoc, ← mul_assoc, (hp i).isIdempotentElem.eq]
  have hw_right : ∀ i, w i * p i₀ = w i := fun i ↦ by
    dsimp [w]; rw [mul_assoc, (hp i₀).isIdempotentElem.eq]
  refine ⟨fun i j ↦ w i * star (w j), fun i ↦ hw_mul i, fun i j ↦ ?_, fun i j k l ↦ ?_⟩
  · rw [star_mul, star_star]
  · by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, mul_assoc (w i), ← mul_assoc (star (w j)), hw_star j,
        ← mul_assoc, hw_right i]
    · simp only [hjk, ↓reduceIte]
      have h0 : star (w j) * w k = 0 := by
        have h1 : star (w j) = star (w j) * p j := by
          simpa [star_mul, (hp j).isSelfAdjoint.star_eq] using congrArg star (hw_left j).symm
        calc star (w j) * w k = (star (w j) * p j) * (p k * w k) := by rw [← h1, hw_left k]
          _ = star (w j) * (p j * p k) * w k := by simp only [mul_assoc]
          _ = 0 := by rw [horth j k hjk, mul_zero, zero_mul]
      calc w i * star (w j) * (w k * star (w l))
          = w i * ((star (w j) * w k) * star (w l)) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, zero_mul, mul_zero]

end DiffuseHalving

end VonNeumannAlgebra
