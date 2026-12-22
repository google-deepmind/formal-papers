/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SimplicialCone

/-!
# Radial Cone Maps on Standard Simplices and Pinched Bands

This module constructs the explicit continuous radial cone maps needed to lift a finite simplicial
triangulation across a cylindrical algebraic decomposition, handling both section cells (over a
standard closed simplex) and bounded sector cells (over a pinched band between two ordered
continuous root extensions).

## Main declarations

* `AlgebraicGeometry.exists_standardSimplex_coneMap`: radial cone map on a standard closed simplex
  `StandardSimplex σ` joining its boundary `{t | t.1.support ≠ σ}` to its barycenter (used for CAD
  sections).
* `AlgebraicGeometry.exists_pinchedBand_coneMap`: explicit convex rescaling and radial cone map on
  a pinched band `{(t, y) : StandardSimplex σ × ℝ | g₀ t ≤ y ∧ y ≤ g₁ t}` whose coincidence locus
  `{t | g₀ t = g₁ t}` is characterized by membership of `t.1.support` in a downward-closed family
  `FZ` of proper faces of `σ` (used for bounded CAD sectors).
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike AbstractSimplicialComplex

namespace AlgebraicGeometry

/-! ### Phase 1: Radial cone map on a standard closed simplex -/

/-- Explicit radial cone map on a standard closed simplex `StandardSimplex σ` with apex at the
barycenter `simplexBarycenter hσ`. Joins the boundary `{t : StandardSimplex σ // t.1.support ≠ σ}`
at `lam = 0` to `simplexBarycenter hσ` at `lam = 1`, bijecting
`(0, 1) × {t : StandardSimplex σ // t.1.support ≠ σ}` onto
`{t : StandardSimplex σ | t.1.support = σ ∧ t ≠ simplexBarycenter hσ}`. -/
theorem exists_standardSimplex_coneMap {ι : Type*} {σ : Finset ι}
    (hσ : σ.Nonempty) :
    ∃ c : unitInterval × {t : StandardSimplex σ // t.val.support ≠ σ} → StandardSimplex σ,
      Continuous c ∧
      (∀ s, c (0, s) = s.val) ∧
      (∀ s, c (1, s) = simplexBarycenter hσ) ∧
      (∀ lam : unitInterval, 0 < (lam : ℝ) → (lam : ℝ) < 1 → ∀ s,
        (c (lam, s)).val.support = σ ∧ c (lam, s) ≠ simplexBarycenter hσ) ∧
      (∀ lam₁ lam₂ : unitInterval, 0 < (lam₁ : ℝ) → (lam₁ : ℝ) < 1 →
        0 < (lam₂ : ℝ) → (lam₂ : ℝ) < 1 →
        ∀ s₁ s₂, c (lam₁, s₁) = c (lam₂, s₂) → lam₁ = lam₂ ∧ s₁ = s₂) ∧
      (∀ t : StandardSimplex σ, t.val.support = σ → t ≠ simplexBarycenter hσ →
        ∃ lam : unitInterval, 0 < (lam : ℝ) ∧ (lam : ℝ) < 1 ∧ ∃ s, c (lam, s) = t) := by
  classical
  let b := simplexBarycenter hσ
  have hcard_pos : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr hσ.card_pos
  let c : unitInterval × {t : StandardSimplex σ // t.val.support ≠ σ} → StandardSimplex σ :=
    fun p ↦ StandardSimplex.lineMap p.2.val b p.1
  have hc_apply (lam : unitInterval) (s : {t : StandardSimplex σ // t.val.support ≠ σ}) (v : ι) :
      (c (lam, s)).val v = (1 - (lam : ℝ)) * s.val.val v + (lam : ℝ) * b.val v := by
    simp [c, StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
  have hs_zero (s : {t : StandardSimplex σ // t.val.support ≠ σ}) :
      ∃ v ∈ σ, s.val.val v = 0 := by
    by_contra h
    push Not at h
    apply s.property
    refine Finset.Subset.antisymm (StandardSimplex.support_subset s.val) fun v hv ↦ ?_
    exact Finsupp.mem_support_iff.mpr (h v hv)
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_to_standardSimplex fun v ↦ ?_
    have heq : (fun p : unitInterval × {t : StandardSimplex σ // t.val.support ≠ σ} ↦ (c p).val v) =
        fun p ↦ (1 - (p.1 : ℝ)) * p.2.val.val v + (p.1 : ℝ) * b.val v := by
      ext p; exact hc_apply p.1 p.2 v
    rw [heq]
    have hsv : Continuous fun p : unitInterval × {t : StandardSimplex σ // t.val.support ≠ σ} ↦
        p.2.val.val v :=
      (continuous_standardSimplex_coord σ v).comp (continuous_subtypeVal.comp continuous_snd)
    have hlam : Continuous fun p : unitInterval × {t : StandardSimplex σ // t.val.support ≠ σ} ↦
        (p.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub hlam).mul hsv).add (hlam.mul continuous_const)
  · intro s; exact StandardSimplex.lineMap_zero s.val b
  · intro s; exact StandardSimplex.lineMap_one s.val b
  · intro lam hlam0 hlam1 s
    have h1lam : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam1
    constructor
    · refine Finset.Subset.antisymm (StandardSimplex.support_subset _) fun v hv ↦ ?_
      rw [Finsupp.mem_support_iff, hc_apply, simplexBarycenter_apply]
      simp only [hv, ↓reduceIte]
      have hs0 : 0 ≤ s.val.val v := StandardSimplex.nonneg s.val v
      exact (add_pos_of_nonneg_of_pos (mul_nonneg h1lam.le hs0)
        (mul_pos hlam0 (inv_pos.mpr hcard_pos))).ne'
    · intro heq
      obtain ⟨v, hvσ, hv0⟩ := hs_zero s
      have hv := congrArg (fun x : StandardSimplex σ ↦ x.val v) heq
      rw [hc_apply, hv0, mul_zero, zero_add, simplexBarycenter_apply] at hv
      simp only [hvσ, ↓reduceIte] at hv
      have hlam1' : (lam : ℝ) = 1 :=
        mul_right_cancel₀ (inv_ne_zero hcard_pos.ne') (by simpa using hv)
      exact hlam1.ne hlam1'
  · intro lam₁ lam₂ hlam₁0 hlam₁1 hlam₂0 hlam₂1 s₁ s₂ heq
    have hmin (lam : unitInterval) (s : {t : StandardSimplex σ // t.val.support ≠ σ}) :
        (σ.image fun v ↦ (c (lam, s)).val v).min' (hσ.image _) = (lam : ℝ) * (σ.card : ℝ)⁻¹ := by
      refine le_antisymm ?_ ?_
      · obtain ⟨v, hvσ, hv0⟩ := hs_zero s
        calc (σ.image fun w ↦ (c (lam, s)).val w).min' (hσ.image _)
            ≤ (c (lam, s)).val v := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hvσ)
          _ = (lam : ℝ) * (σ.card : ℝ)⁻¹ := by
              rw [hc_apply, hv0, mul_zero, zero_add, simplexBarycenter_apply]
              simp only [hvσ, ↓reduceIte]
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        obtain ⟨v, hvσ, rfl⟩ := Finset.mem_image.mp hy
        rw [hc_apply, simplexBarycenter_apply]
        simp only [hvσ, ↓reduceIte]
        have : 0 ≤ (1 - (lam : ℝ)) * s.val.val v :=
          mul_nonneg (sub_nonneg.mpr lam.property.2) (StandardSimplex.nonneg s.val v)
        linarith
    have hmeq : (lam₁ : ℝ) * (σ.card : ℝ)⁻¹ = (lam₂ : ℝ) * (σ.card : ℝ)⁻¹ := by
      rw [← hmin lam₁ s₁, ← hmin lam₂ s₂, heq]
    have hlameq : (lam₁ : ℝ) = (lam₂ : ℝ) := mul_right_cancel₀ (inv_ne_zero hcard_pos.ne') hmeq
    refine ⟨Subtype.ext hlameq, Subtype.ext (Subtype.ext (Finsupp.ext fun v ↦ ?_))⟩
    have hv := congrArg (fun x : StandardSimplex σ ↦ x.val v) heq
    rw [hc_apply, hc_apply, hlameq] at hv
    have h1lam : (1 - (lam₂ : ℝ)) ≠ 0 := (sub_pos.mpr hlam₂1).ne'
    exact mul_left_cancel₀ h1lam (add_right_cancel hv)
  · intro t htsupp htb
    let m := (σ.image fun v ↦ t.val v).min' (hσ.image _)
    have hm_le (v : ι) (hv : v ∈ σ) : m ≤ t.val v :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)
    obtain ⟨v₀, hv₀σ, hv₀eq⟩ : ∃ v ∈ σ, t.val v = m := by
      have hmem := Finset.min'_mem (σ.image fun v ↦ t.val v) (hσ.image _)
      exact Finset.mem_image.mp hmem
    have hm_pos : 0 < m := by
      rw [← hv₀eq]
      have hv₀_supp : v₀ ∈ t.val.support := by rw [htsupp]; exact hv₀σ
      exact (StandardSimplex.nonneg t v₀).lt_of_ne' (Finsupp.mem_support_iff.mp hv₀_supp)
    have hm_lt : m < (σ.card : ℝ)⁻¹ := by
      by_contra hge
      push Not at hge
      have hsum : ∑ v ∈ σ, t.val v = 1 := sum_standardSimplex_eq_one' t
      have hall : ∀ v ∈ σ, t.val v = (σ.card : ℝ)⁻¹ := by
        intro v hv
        by_contra hne
        have hgt : (σ.card : ℝ)⁻¹ < t.val v := lt_of_le_of_ne (hge.trans (hm_le v hv)) (Ne.symm hne)
        have hlt : ∑ _w ∈ σ, (σ.card : ℝ)⁻¹ < ∑ w ∈ σ, t.val w :=
          Finset.sum_lt_sum (fun w hw ↦ hge.trans (hm_le w hw)) ⟨v, hv, hgt⟩
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne', hsum] at hlt
        exact lt_irrefl 1 hlt
      apply htb
      apply Subtype.ext; ext v
      rw [simplexBarycenter_apply]
      by_cases hv : v ∈ σ
      · simp only [hv, ↓reduceIte]; exact hall v hv
      · simp only [hv, ↓reduceIte]
        have hv_not : v ∉ t.val.support := by rw [htsupp]; exact hv
        exact Finsupp.notMem_support_iff.mp hv_not
    let tr : ℝ := (σ.card : ℝ) * m
    have hlam0 : 0 < tr := mul_pos hcard_pos hm_pos
    have hlam1 : tr < 1 := by
      calc (σ.card : ℝ) * m < (σ.card : ℝ) * (σ.card : ℝ)⁻¹ :=
            mul_lt_mul_of_pos_left hm_lt hcard_pos
        _ = 1 := mul_inv_cancel₀ hcard_pos.ne'
    let lam : unitInterval := ⟨tr, hlam0.le, hlam1.le⟩
    let sf : ι →₀ ℝ := Finsupp.onFinset σ
      (fun v ↦ if v ∈ σ then (1 - tr)⁻¹ * (t.val v - m) else 0)
      (fun v hv ↦ by by_contra h; exact hv (by simp [h]))
    have hsf_apply (v : ι) : sf v = if v ∈ σ then (1 - tr)⁻¹ * (t.val v - m) else 0 := rfl
    have hsf_sub : sf.support ⊆ σ := fun v hv ↦ by
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hv) (by simp [hsf_apply, hnot])
    let sPoint : StandardSimplex σ := mkStandardSimplex sf (fun v ↦ by
        rw [hsf_apply]
        split_ifs with hv
        · exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hlam1).le) (sub_nonneg.mpr (hm_le v hv))
        · exact le_rfl)
      (by
        rw [Finsupp.sum, Finset.sum_subset hsf_sub fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv]
        calc ∑ v ∈ σ, sf v
            = ∑ v ∈ σ, (1 - tr)⁻¹ * (t.val v - m) :=
              Finset.sum_congr rfl fun v hv ↦ by simp [hsf_apply, hv]
          _ = (1 - tr)⁻¹ * ∑ v ∈ σ, (t.val v - m) := (Finset.mul_sum _ _ _).symm
          _ = (1 - tr)⁻¹ * (∑ v ∈ σ, t.val v - ∑ _v ∈ σ, m) := by rw [Finset.sum_sub_distrib]
          _ = (1 - tr)⁻¹ * (1 - tr) := by
              rw [sum_standardSimplex_eq_one' t, Finset.sum_const, nsmul_eq_mul]
          _ = 1 := inv_mul_cancel₀ (sub_pos.mpr hlam1).ne')
      hsf_sub
    have hsf_bdry : sPoint.val.support ≠ σ := by
      intro heq
      have hv₀ : v₀ ∈ sf.support := by rw [show sf = sPoint.val from rfl, heq]; exact hv₀σ
      rw [Finsupp.mem_support_iff, hsf_apply] at hv₀
      simp only [hv₀σ, ↓reduceIte, hv₀eq, sub_self, mul_zero] at hv₀
      exact hv₀ rfl
    refine ⟨lam, hlam0, hlam1, ⟨sPoint, hsf_bdry⟩, Subtype.ext (Finsupp.ext fun v ↦ ?_)⟩
    rw [hc_apply, simplexBarycenter_apply]
    change (1 - tr) * sf v + tr * (if v ∈ σ then (σ.card : ℝ)⁻¹ else 0) = t.val v
    by_cases hv : v ∈ σ
    · rw [hsf_apply]
      simp only [hv, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hlam1).ne', one_mul]
      have htrm : tr * (σ.card : ℝ)⁻¹ = m := by
        dsimp only [tr]
        rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
      rw [htrm]; ring
    · rw [hsf_apply]
      simp only [hv, ↓reduceIte, mul_zero, add_zero]
      have hv_not : v ∉ t.val.support := by rw [htsupp]; exact hv
      exact (Finsupp.notMem_support_iff.mp hv_not).symm

/-! ### Phase 2: Pinched-band convex rescaling and radial cone map -/

/-- Explicit continuous radial cone map on a pinched band
`B = {(t, y) : StandardSimplex σ × ℝ | g₀ t ≤ y ∧ y ≤ g₁ t}` whose coincidence locus
`{t | g₀ t = g₁ t}` is characterized by membership of `t.1.support` in a downward-closed family
`FZ` of proper faces of `σ`. Joins the band boundary at `lam = 0` to the interior midpoint apex
`(simplexBarycenter hσ, (g₀ b + g₁ b) / 2)` at `lam = 1`, bijecting `(0, 1) × Bdry` onto the
punctured open interior `Bint \ {p₀}`. -/
theorem exists_pinchedBand_coneMap {ι : Type*} {σ : Finset ι}
    (hσ : σ.Nonempty) (g₀ g₁ : StandardSimplex σ → ℝ)
    (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (hle : ∀ t, g₀ t ≤ g₁ t)
    (FZ : Finset (Finset ι))
    (hFZ_sub : ∀ τ ∈ FZ, τ ⊆ σ ∧ τ ≠ σ)
    (hFZ_down : ∀ τ ∈ FZ, ∀ τ', τ' ⊆ τ → τ'.Nonempty → τ' ∈ FZ)
    (hFZ_iff : ∀ t : StandardSimplex σ, g₀ t = g₁ t ↔ t.val.support ∈ FZ) :
    let b := simplexBarycenter hσ
    let p₀ : StandardSimplex σ × ℝ := (b, (g₀ b + g₁ b) / 2)
    let B : Set (StandardSimplex σ × ℝ) := {p | g₀ p.1 ≤ p.2 ∧ p.2 ≤ g₁ p.1}
    let Bdry : Set (StandardSimplex σ × ℝ) :=
      {p | p ∈ B ∧ (p.1.val.support ≠ σ ∨ p.2 = g₀ p.1 ∨ p.2 = g₁ p.1)}
    let Bint : Set (StandardSimplex σ × ℝ) :=
      {p | p.1.val.support = σ ∧ g₀ p.1 < p.2 ∧ p.2 < g₁ p.1}
    ∃ c : unitInterval × Bdry → StandardSimplex σ × ℝ,
      Continuous c ∧
      (∀ p, c (0, p) = p.val) ∧
      (∀ p, c (1, p) = p₀) ∧
      (∀ lam : unitInterval, 0 < (lam : ℝ) → (lam : ℝ) < 1 → ∀ p,
        c (lam, p) ∈ Bint ∧ c (lam, p) ≠ p₀) ∧
      (∀ lam₁ lam₂ : unitInterval, 0 < (lam₁ : ℝ) → (lam₁ : ℝ) < 1 →
        0 < (lam₂ : ℝ) → (lam₂ : ℝ) < 1 →
        ∀ p₁ p₂, c (lam₁, p₁) = c (lam₂, p₂) → lam₁ = lam₂ ∧ p₁ = p₂) ∧
      (∀ q ∈ Bint, q ≠ p₀ →
        ∃ lam : unitInterval, 0 < (lam : ℝ) ∧ (lam : ℝ) < 1 ∧ ∃ p, c (lam, p) = q) := by
  classical
  intro b p₀ B Bdry Bint
  have hcard_pos : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr hσ.card_pos
  -- Piecewise-affine concave radius function `rNice : StandardSimplex σ → ℝ`.
  let rNice : StandardSimplex σ → ℝ := fun t ↦
    if h : FZ.Nonempty then
      (FZ.image fun τ ↦ ∑ v ∈ σ \ τ, t.val v).min' (h.image _)
    else 1
  have hrNice_cont : Continuous rNice := by
    have hsum_cont (s : Finset ι) : Continuous (fun t : StandardSimplex σ ↦ ∑ v ∈ s, t.val v) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_standardSimplex_coord σ a).add ih
    have hmin_cont (S : Finset (Finset ι)) (hS : S.Nonempty) :
        Continuous (fun t : StandardSimplex σ ↦
          (S.image fun τ ↦ ∑ v ∈ σ \ τ, t.val v).min' (hS.image _)) := by
      induction hS using Finset.Nonempty.cons_induction with
      | singleton τ =>
        simp only [Finset.image_singleton, Finset.min'_singleton]
        exact hsum_cont (σ \ τ)
      | cons τ s hτs hs ih =>
        have heq2 : (fun t : StandardSimplex σ ↦
            ((Finset.cons τ s hτs).image fun ρ ↦ ∑ v ∈ σ \ ρ, t.val v).min'
              ((Finset.cons_nonempty _).image _)) =
            fun t ↦ min (∑ v ∈ σ \ τ, t.val v)
              ((s.image fun ρ ↦ ∑ v ∈ σ \ ρ, t.val v).min' (hs.image _)) := by
          ext t
          simp only [Finset.cons_eq_insert, Finset.image_insert]
          exact Finset.min'_insert _ _ (hs.image _)
        rw [heq2]
        exact (hsum_cont (σ \ τ)).min ih
    by_cases hne : FZ.Nonempty
    · have heq : rNice = fun t ↦ (FZ.image fun τ ↦ ∑ v ∈ σ \ τ, t.val v).min' (hne.image _) := by
        ext t; simp [rNice, hne]
      rw [heq]
      exact hmin_cont FZ hne
    · have heq : rNice = fun _ ↦ (1 : ℝ) := by ext t; simp [rNice, hne]
      rw [heq]; exact continuous_const
  have hrNice_nonneg (t : StandardSimplex σ) : 0 ≤ rNice t := by
    dsimp only [rNice]
    split_ifs with hne
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.sum_nonneg fun v _ ↦ StandardSimplex.nonneg t v
    · exact zero_le_one
  have hrNice_zero_iff (t : StandardSimplex σ) : rNice t = 0 ↔ t.val.support ∈ FZ := by
    dsimp only [rNice]
    split_ifs with hne
    · constructor
      · intro h0
        have hmem := Finset.min'_mem (FZ.image fun τ ↦ ∑ v ∈ σ \ τ, t.val v) (hne.image _)
        rw [h0] at hmem
        obtain ⟨τ, hτ, hsum0⟩ := Finset.mem_image.mp hmem
        have hsub : t.val.support ⊆ τ := by
          intro v hv
          have hvσ := StandardSimplex.support_subset t hv
          by_contra hvτ
          have hmem' : v ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hvσ, hvτ⟩
          have hv0 : t.val v = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ StandardSimplex.nonneg t w).mp
              hsum0 v hmem'
          exact (Finsupp.mem_support_iff.mp hv) hv0
        have hsupp_ne : t.val.support.Nonempty := by
          rw [Finsupp.support_nonempty_iff]
          intro h0'
          have hs := StandardSimplex.sum_eq_one t
          rw [h0'] at hs; simp at hs
        exact hFZ_down τ hτ t.val.support hsub hsupp_ne
      · intro htFZ
        refine le_antisymm ?_ ?_
        · calc (FZ.image fun τ ↦ ∑ v ∈ σ \ τ, t.val v).min' (hne.image _)
              ≤ ∑ v ∈ σ \ t.val.support, t.val v :=
                Finset.min'_le _ _ (Finset.mem_image_of_mem _ htFZ)
            _ = 0 := Finset.sum_eq_zero fun v hv ↦
                Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hv).2
        · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
          obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.sum_nonneg fun v _ ↦ StandardSimplex.nonneg t v
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hrNice_pos_iff (t : StandardSimplex σ) : 0 < rNice t ↔ t.val.support ∉ FZ := by
    rw [← hrNice_zero_iff]
    exact ⟨fun h h0 ↦ h.ne' h0, fun h ↦ (hrNice_nonneg t).lt_of_ne' h⟩
  have hσ_notFZ : σ ∉ FZ := fun h ↦ (hFZ_sub σ h).2 rfl
  have hrNice_b_pos : 0 < rNice b := (hrNice_pos_iff b).mpr (by simpa [b] using hσ_notFZ)
  -- Midpoint `mid(t)` and half-width `rad(t)` of the band `[g₀(t), g₁(t)]`.
  let mid : StandardSimplex σ → ℝ := fun t ↦ (g₀ t + g₁ t) / 2
  let rad : StandardSimplex σ → ℝ := fun t ↦ (g₁ t - g₀ t) / 2
  have hmid_cont : Continuous mid := (hg₀.add hg₁).div_const 2
  have hrad_cont : Continuous rad := (hg₁.sub hg₀).div_const 2
  have hrad_nonneg (t : StandardSimplex σ) : 0 ≤ rad t := by
    dsimp only [rad]; linarith [hle t]
  have hrad_zero_iff (t : StandardSimplex σ) : rad t = 0 ↔ t.val.support ∈ FZ := by
    rw [← hFZ_iff t]
    dsimp only [rad]
    constructor <;> intro h <;> linarith
  have hrad_pos_iff (t : StandardSimplex σ) : 0 < rad t ↔ t.val.support ∉ FZ := by
    rw [← hrad_zero_iff]
    exact ⟨fun h h0 ↦ h.ne' h0, fun h ↦ (hrad_nonneg t).lt_of_ne' h⟩
  have hB_iff (p : StandardSimplex σ × ℝ) : p ∈ B ↔ |p.2 - mid p.1| ≤ rad p.1 := by
    rw [abs_le]
    change (g₀ p.1 ≤ p.2 ∧ p.2 ≤ g₁ p.1) ↔ _
    dsimp only [mid, rad]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hBint_iff (p : StandardSimplex σ × ℝ) :
      p ∈ Bint ↔ p.1.val.support = σ ∧ |p.2 - mid p.1| < rad p.1 := by
    rw [abs_lt]
    change (p.1.val.support = σ ∧ g₀ p.1 < p.2 ∧ p.2 < g₁ p.1) ↔ _
    dsimp only [mid, rad]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> refine ⟨h0, ?_, ?_⟩ <;> linarith
  have hBdry_iff (p : StandardSimplex σ × ℝ) :
      p ∈ Bdry ↔ |p.2 - mid p.1| ≤ rad p.1 ∧ (p.1.val.support ≠ σ ∨ |p.2 - mid p.1| = rad p.1) := by
    change (p ∈ B ∧ (p.1.val.support ≠ σ ∨ p.2 = g₀ p.1 ∨ p.2 = g₁ p.1)) ↔ _
    rw [hB_iff]
    refine and_congr_right fun _ ↦ or_congr_right ?_
    constructor
    · rintro (h | h)
      · rw [h]; dsimp only [mid, rad]
        rw [show g₀ p.1 - (g₀ p.1 + g₁ p.1) / 2 = -((g₁ p.1 - g₀ p.1) / 2) by ring, abs_neg,
          abs_of_nonneg (by linarith [hle p.1])]
      · rw [h]; dsimp only [mid, rad]
        rw [show g₁ p.1 - (g₀ p.1 + g₁ p.1) / 2 = (g₁ p.1 - g₀ p.1) / 2 by ring,
          abs_of_nonneg (by linarith [hle p.1])]
    · intro habs
      rcases eq_or_eq_neg_of_abs_eq habs with h | h
      · right; dsimp only [mid, rad] at h; linarith
      · left; dsimp only [mid, rad] at h; linarith
  -- Model convex set `C = {(t, v) | |v| ≤ rNice t}` and its boundary / interior.
  let C : Set (StandardSimplex σ × ℝ) := {q | |q.2| ≤ rNice q.1}
  let Cdry : Set (StandardSimplex σ × ℝ) :=
    {q | |q.2| ≤ rNice q.1 ∧ (q.1.val.support ≠ σ ∨ |q.2| = rNice q.1)}
  let Cint : Set (StandardSimplex σ × ℝ) := {q | q.1.val.support = σ ∧ |q.2| < rNice q.1}
  let q₀ : StandardSimplex σ × ℝ := (b, 0)
  -- Rescaling maps `Θ : B → C` and `Θinv : C → B`.
  let Θ : StandardSimplex σ × ℝ → StandardSimplex σ × ℝ := fun p ↦
    (p.1, if rad p.1 = 0 then 0 else (rNice p.1 / rad p.1) * (p.2 - mid p.1))
  let Θinv : StandardSimplex σ × ℝ → StandardSimplex σ × ℝ := fun q ↦
    (q.1, if rNice q.1 = 0 then mid q.1 else mid q.1 + (rad q.1 / rNice q.1) * q.2)
  have hΘ_abs (p : StandardSimplex σ × ℝ) :
      |(Θ p).2| = if rad p.1 = 0 then 0 else (rNice p.1 / rad p.1) * |p.2 - mid p.1| := by
    dsimp only [Θ]
    split_ifs with h0
    · simp
    · rw [abs_mul, abs_of_nonneg (div_nonneg (hrNice_nonneg p.1) (hrad_nonneg p.1))]
  have hΘ_mapsTo_C {p : StandardSimplex σ × ℝ} (hp : p ∈ B) : Θ p ∈ C := by
    rw [hB_iff] at hp
    change |(Θ p).2| ≤ rNice p.1
    rw [hΘ_abs]
    split_ifs with h0
    · exact hrNice_nonneg p.1
    · have hrpos : 0 < rad p.1 := (hrad_nonneg p.1).lt_of_ne' h0
      calc (rNice p.1 / rad p.1) * |p.2 - mid p.1|
          ≤ (rNice p.1 / rad p.1) * rad p.1 :=
            mul_le_mul_of_nonneg_left hp (div_nonneg (hrNice_nonneg p.1) hrpos.le)
        _ = rNice p.1 := div_mul_cancel₀ _ h0
  have hΘ_mapsTo_Cdry {p : StandardSimplex σ × ℝ} (hp : p ∈ Bdry) : Θ p ∈ Cdry := by
    have hp' := (hBdry_iff p).mp hp
    refine ⟨hΘ_mapsTo_C ((hB_iff p).mpr hp'.1), ?_⟩
    rcases hp'.2 with hsupp | heq
    · exact Or.inl hsupp
    · right
      rw [hΘ_abs]
      split_ifs with h0
      · exact ((hrNice_zero_iff p.1).mpr ((hrad_zero_iff p.1).mp h0)).symm
      · rw [heq, div_mul_cancel₀ _ h0]
  have hΘinv_leftInv {p : StandardSimplex σ × ℝ} (hp : p ∈ B) : Θinv (Θ p) = p := by
    rw [hB_iff] at hp
    refine Prod.ext rfl ?_
    dsimp only [Θ, Θinv]
    by_cases h0 : rad p.1 = 0
    · have hr0 : rNice p.1 = 0 := (hrNice_zero_iff p.1).mpr ((hrad_zero_iff p.1).mp h0)
      simp only [hr0, ↓reduceIte]
      rw [h0, abs_nonpos_iff, sub_eq_zero] at hp
      exact hp.symm
    · have hr0 : rNice p.1 ≠ 0 := fun h ↦
        h0 ((hrad_zero_iff p.1).mpr ((hrNice_zero_iff p.1).mp h))
      simp only [h0, hr0, ↓reduceIte]
      field_simp
      ring
  have hΘ_rightInv {q : StandardSimplex σ × ℝ} (hq : q ∈ C) : Θ (Θinv q) = q := by
    refine Prod.ext rfl ?_
    dsimp only [Θ, Θinv]
    by_cases hr0 : rNice q.1 = 0
    · have h0 : rad q.1 = 0 := (hrad_zero_iff q.1).mpr ((hrNice_zero_iff q.1).mp hr0)
      simp only [h0, ↓reduceIte]
      have hq0 : |q.2| ≤ 0 := hr0 ▸ hq
      exact (abs_nonpos_iff.mp hq0).symm
    · have h0 : rad q.1 ≠ 0 := fun h ↦
        hr0 ((hrNice_zero_iff q.1).mpr ((hrad_zero_iff q.1).mp h))
      simp only [hr0, h0, ↓reduceIte]
      field_simp
      ring
  have hΘinv_mapsTo_Bint {q : StandardSimplex σ × ℝ} (hq : q ∈ Cint) : Θinv q ∈ Bint := by
    rw [hBint_iff]
    refine ⟨hq.1, ?_⟩
    have hr0 : rNice q.1 ≠ 0 := by
      rw [ne_eq, hrNice_zero_iff, hq.1]; exact hσ_notFZ
    have hrpos : 0 < rNice q.1 := (hrNice_nonneg q.1).lt_of_ne' hr0
    have hradpos : 0 < rad q.1 := (hrad_pos_iff q.1).mpr (by rw [hq.1]; exact hσ_notFZ)
    dsimp only [Θinv]
    simp only [hr0, ↓reduceIte]
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (div_pos hradpos hrpos)]
    calc (rad q.1 / rNice q.1) * |q.2|
        < (rad q.1 / rNice q.1) * rNice q.1 :=
          mul_lt_mul_of_pos_left hq.2 (div_pos hradpos hrpos)
      _ = rad q.1 := div_mul_cancel₀ _ hr0
  have hΘ_mapsTo_Cint {p : StandardSimplex σ × ℝ} (hp : p ∈ Bint) : Θ p ∈ Cint := by
    rw [hBint_iff] at hp
    refine ⟨hp.1, ?_⟩
    have hrpos : 0 < rNice p.1 := (hrNice_pos_iff p.1).mpr (by rw [hp.1]; exact hσ_notFZ)
    have hradpos : 0 < rad p.1 := (hrad_pos_iff p.1).mpr (by rw [hp.1]; exact hσ_notFZ)
    rw [hΘ_abs]
    simp only [hradpos.ne', ↓reduceIte]
    calc (rNice p.1 / rad p.1) * |p.2 - mid p.1|
        < (rNice p.1 / rad p.1) * rad p.1 :=
          mul_lt_mul_of_pos_left hp.2 (div_pos hrpos hradpos)
      _ = rNice p.1 := div_mul_cancel₀ _ hradpos.ne'
  have hΘ_contOn : ContinuousOn Θ B := by
    intro p₀ hp₀
    refine continuousWithinAt_fst.prodMk ?_
    change ContinuousWithinAt (fun p ↦ (Θ p).2) B p₀
    by_cases h0 : rad p₀.1 = 0
    · have hr0 : rNice p₀.1 = 0 := (hrNice_zero_iff p₀.1).mpr ((hrad_zero_iff p₀.1).mp h0)
      have hval₀ : (Θ p₀).2 = 0 := by simp [Θ, h0]
      rw [ContinuousWithinAt, hval₀, Metric.tendsto_nhds]
      intro ε hε
      have hnhds : {p : StandardSimplex σ × ℝ | rNice p.1 < ε} ∈ 𝓝 p₀ :=
        (isOpen_lt (hrNice_cont.comp continuous_fst) continuous_const).mem_nhds
          (by simpa [hr0] using hε)
      refine Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hnhds))
        fun p ⟨hpB, hpε⟩ ↦ ?_
      change dist (Θ p).2 0 < ε
      rw [Real.dist_eq, sub_zero]
      exact (hΘ_mapsTo_C hpB).trans_lt hpε
    · have hopen : IsOpen {p : StandardSimplex σ × ℝ | rad p.1 ≠ 0} :=
        isOpen_ne_fun (hrad_cont.comp continuous_fst) continuous_const
      have hcont : ContinuousOn (fun p : StandardSimplex σ × ℝ ↦
          (rNice p.1 / rad p.1) * (p.2 - mid p.1)) {p | rad p.1 ≠ 0} :=
        ((hrNice_cont.comp continuous_fst).continuousOn.div
          (hrad_cont.comp continuous_fst).continuousOn fun _ hp ↦ hp).mul
          (continuous_snd.sub (hmid_cont.comp continuous_fst)).continuousOn
      have hcongr : ContinuousAt (fun p ↦ (Θ p).2) p₀ :=
        (hcont.congr fun p hp ↦ by
          have hp' : rad p.1 ≠ 0 := hp
          simp [Θ, hp']).continuousAt (hopen.mem_nhds h0)
      exact hcongr.continuousWithinAt
  have hΘinv_contOn : ContinuousOn Θinv C := by
    intro q₀ hq₀
    refine continuousWithinAt_fst.prodMk ?_
    change ContinuousWithinAt (fun q ↦ (Θinv q).2) C q₀
    by_cases hr0 : rNice q₀.1 = 0
    · have h0 : rad q₀.1 = 0 := (hrad_zero_iff q₀.1).mpr ((hrNice_zero_iff q₀.1).mp hr0)
      have hval₀ : (Θinv q₀).2 = mid q₀.1 := by simp [Θinv, hr0]
      rw [ContinuousWithinAt, hval₀, Metric.tendsto_nhds]
      intro ε hε
      have hnhds1 : {q : StandardSimplex σ × ℝ | rad q.1 < ε / 2} ∈ 𝓝 q₀ :=
        (isOpen_lt (hrad_cont.comp continuous_fst) continuous_const).mem_nhds
          (by change rad q₀.1 < ε / 2; rw [h0]; exact half_pos hε)
      have hnhds2 : {q : StandardSimplex σ × ℝ | |mid q.1 - mid q₀.1| < ε / 2} ∈ 𝓝 q₀ :=
        (isOpen_lt ((hmid_cont.comp continuous_fst).sub continuous_const).abs
          continuous_const).mem_nhds
          (by change |mid q₀.1 - mid q₀.1| < ε / 2; rw [sub_self, abs_zero]; exact half_pos hε)
      refine Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem hnhds1 hnhds2)))
        fun q ⟨hqC, hq1, hq2⟩ ↦ ?_
      change dist (Θinv q).2 (mid q₀.1) < ε
      rw [Real.dist_eq]
      have hdiff : |(Θinv q).2 - mid q.1| ≤ rad q.1 := by
        dsimp only [Θinv]
        split_ifs with hq0
        · simp [hrad_nonneg q.1]
        · rw [add_sub_cancel_left, abs_mul,
            abs_of_nonneg (div_nonneg (hrad_nonneg q.1) (hrNice_nonneg q.1))]
          have hpos : 0 < rNice q.1 := (hrNice_nonneg q.1).lt_of_ne' hq0
          calc (rad q.1 / rNice q.1) * |q.2|
              ≤ (rad q.1 / rNice q.1) * rNice q.1 :=
                mul_le_mul_of_nonneg_left hqC (div_nonneg (hrad_nonneg q.1) hpos.le)
            _ = rad q.1 := div_mul_cancel₀ _ hq0
      calc |(Θinv q).2 - mid q₀.1|
          = |((Θinv q).2 - mid q.1) + (mid q.1 - mid q₀.1)| := by ring_nf
        _ ≤ |(Θinv q).2 - mid q.1| + |mid q.1 - mid q₀.1| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hdiff.trans_lt hq1) hq2
        _ = ε := add_halves ε
    · have hopen : IsOpen {q : StandardSimplex σ × ℝ | rNice q.1 ≠ 0} :=
        isOpen_ne_fun (hrNice_cont.comp continuous_fst) continuous_const
      have hcont : ContinuousOn (fun q : StandardSimplex σ × ℝ ↦
          mid q.1 + (rad q.1 / rNice q.1) * q.2) {q | rNice q.1 ≠ 0} :=
        (hmid_cont.comp continuous_fst).continuousOn.add
          (((hrad_cont.comp continuous_fst).continuousOn.div
            (hrNice_cont.comp continuous_fst).continuousOn fun _ hq ↦ hq).mul
            continuous_snd.continuousOn)
      have hcongr : ContinuousAt (fun q ↦ (Θinv q).2) q₀ :=
        (hcont.congr fun q hq ↦ by
          have hq' : rNice q.1 ≠ 0 := hq
          simp [Θinv, hq']).continuousAt (hopen.mem_nhds hr0)
      exact hcongr.continuousWithinAt
  -- Coordinate formula and concavity of `rNice` along `StandardSimplex.lineMap`.
  have hlineMap_apply (s : StandardSimplex σ) (lam : unitInterval) (v : ι) :
      (StandardSimplex.lineMap s b lam).val v =
          (1 - (lam : ℝ)) * s.val v + (lam : ℝ) * b.val v := by
    simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
  have hrNice_lineMap (s : StandardSimplex σ) (lam : unitInterval) :
      (1 - (lam : ℝ)) * rNice s + (lam : ℝ) * rNice b ≤
        rNice (StandardSimplex.lineMap s b lam) := by
    have h1lam : 0 ≤ 1 - (lam : ℝ) := sub_nonneg.mpr lam.property.2
    dsimp only [rNice]
    split_ifs with hne
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
      have hlin : ∑ v ∈ σ \ τ, (StandardSimplex.lineMap s b lam).val v =
          (1 - (lam : ℝ)) * (∑ v ∈ σ \ τ, s.val v) + (lam : ℝ) * (∑ v ∈ σ \ τ, b.val v) := by
        simp only [hlineMap_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hτ)) h1lam)
        (mul_le_mul_of_nonneg_left (Finset.min'_le _ _
            (Finset.mem_image_of_mem _ hτ)) lam.property.1)
    · linarith
  -- Radial map `U : [0, 1] × Cdry → C` on the convex model.
  let U : unitInterval × (StandardSimplex σ × ℝ) → StandardSimplex σ × ℝ := fun p ↦
    (StandardSimplex.lineMap p.2.1 b p.1, (1 - (p.1 : ℝ)) * p.2.2)
  have hU_cont : Continuous U := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_to_standardSimplex fun v ↦ ?_
      have heq : (fun p : unitInterval × (StandardSimplex σ × ℝ) ↦
          (StandardSimplex.lineMap p.2.1 b p.1).val v) =
          fun p ↦ (1 - (p.1 : ℝ)) * p.2.1.val v + (p.1 : ℝ) * b.val v := by
        ext p; exact hlineMap_apply p.2.1 p.1 v
      rw [heq]
      have hsv : Continuous fun p : unitInterval × (StandardSimplex σ × ℝ) ↦ p.2.1.val v :=
        (continuous_standardSimplex_coord σ v).comp (continuous_fst.comp continuous_snd)
      have hlam : Continuous fun p : unitInterval × (StandardSimplex σ × ℝ) ↦ (p.1 : ℝ) :=
        continuous_subtypeVal.comp continuous_fst
      exact ((continuous_const.sub hlam).mul hsv).add (hlam.mul continuous_const)
    · exact (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
        (continuous_snd.comp continuous_snd)
  have hU_mapsTo_C {lam : unitInterval} {q : StandardSimplex σ × ℝ} (hq : q ∈ C) :
      U (lam, q) ∈ C := by
    have h1lam : 0 ≤ 1 - (lam : ℝ) := sub_nonneg.mpr lam.property.2
    change |(1 - (lam : ℝ)) * q.2| ≤ rNice (StandardSimplex.lineMap q.1 b lam)
    rw [abs_mul, abs_of_nonneg h1lam]
    calc (1 - (lam : ℝ)) * |q.2|
        ≤ (1 - (lam : ℝ)) * rNice q.1 := mul_le_mul_of_nonneg_left hq h1lam
      _ ≤ (1 - (lam : ℝ)) * rNice q.1 + (lam : ℝ) * rNice b :=
          le_add_of_nonneg_right (mul_nonneg lam.property.1 hrNice_b_pos.le)
      _ ≤ rNice (StandardSimplex.lineMap q.1 b lam) := hrNice_lineMap q.1 lam
  have hU_mapsTo_Cint {lam : unitInterval} (hlam0 : 0 < (lam : ℝ)) (hlam1 : (lam : ℝ) < 1)
      {q : StandardSimplex σ × ℝ} (hq : q ∈ Cdry) :
      U (lam, q) ∈ Cint ∧ U (lam, q) ≠ q₀ := by
    have h1lam : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine Finset.Subset.antisymm (StandardSimplex.support_subset _) fun v hv ↦ ?_
      rw [Finsupp.mem_support_iff]
      change (StandardSimplex.lineMap q.1 b lam).val v ≠ 0
      rw [hlineMap_apply, simplexBarycenter_apply]
      simp only [hv, ↓reduceIte]
      exact (add_pos_of_nonneg_of_pos (mul_nonneg h1lam.le (StandardSimplex.nonneg q.1 v))
        (mul_pos hlam0 (inv_pos.mpr hcard_pos))).ne'
    · change |(1 - (lam : ℝ)) * q.2| < rNice (StandardSimplex.lineMap q.1 b lam)
      rw [abs_mul, abs_of_nonneg h1lam.le]
      calc (1 - (lam : ℝ)) * |q.2|
          ≤ (1 - (lam : ℝ)) * rNice q.1 := mul_le_mul_of_nonneg_left hq.1 h1lam.le
        _ < (1 - (lam : ℝ)) * rNice q.1 + (lam : ℝ) * rNice b :=
            lt_add_of_pos_right _ (mul_pos hlam0 hrNice_b_pos)
        _ ≤ rNice (StandardSimplex.lineMap q.1 b lam) := hrNice_lineMap q.1 lam
    · intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have hq1 : q.1 = b := by
        apply Subtype.ext; ext v
        have hv := congrArg (fun x : StandardSimplex σ ↦ x.val v) h1
        change (StandardSimplex.lineMap q.1 b lam).val v = b.val v at hv
        rw [hlineMap_apply] at hv
        have : (1 - (lam : ℝ)) * (q.1.val v - b.val v) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h h1lam.ne'
        · linarith
      have hq2 : q.2 = 0 := by
        change (1 - (lam : ℝ)) * q.2 = 0 at h2
        exact (mul_eq_zero.mp h2).resolve_left h1lam.ne'
      rcases hq.2 with hsupp | habs
      · exact hsupp (by rw [hq1]; exact support_simplexBarycenter hσ)
      · rw [hq1, hq2, abs_zero] at habs
        exact hrNice_b_pos.ne habs
  -- Explicit inverse parameter `tVal q` for `q ∈ Cint \ {q₀}`.
  let tVert (q : StandardSimplex σ × ℝ) : ℝ :=
    (σ.image fun v ↦ (σ.card : ℝ) * q.1.val v).min' (hσ.image _)
  let tRad (q : StandardSimplex σ × ℝ) : ℝ :=
    if h : FZ.Nonempty then
      (FZ.image fun τ ↦
        ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) * ((∑ v ∈ σ \ τ, q.1.val v) - |q.2|)).min' (h.image _)
    else 1 - |q.2|
  let tVal (q : StandardSimplex σ × ℝ) : ℝ := min (tVert q) (tRad q)
  have hsdiff_pos (τ : Finset ι) (hτ : τ ∈ FZ) : (0 : ℝ) < ((σ \ τ).card : ℝ) := by
    have hne : (σ \ τ).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact (hFZ_sub τ hτ).2 (Finset.Subset.antisymm (hFZ_sub τ hτ).1 hsub)
    exact Nat.cast_pos.mpr hne.card_pos
  have hb_sdiff_sum (τ : Finset ι) :
      ∑ v ∈ σ \ τ, b.val v = ((σ \ τ).card : ℝ) / (σ.card : ℝ) := by
    calc ∑ v ∈ σ \ τ, b.val v
        = ∑ _v ∈ σ \ τ, (σ.card : ℝ)⁻¹ := Finset.sum_congr rfl fun v hv ↦ by
            rw [simplexBarycenter_apply]
            simp only [(Finset.mem_sdiff.mp hv).1, ↓reduceIte]
      _ = ((σ \ τ).card : ℝ) / (σ.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  -- Key recovery identity: `tVal (U (lam, q)) = lam` for `lam ∈ (0, 1)` and `q ∈ Cdry`.
  have htVal_U {lam : unitInterval} (hlam1 : (lam : ℝ) < 1)
      {q : StandardSimplex σ × ℝ} (hq : q ∈ Cdry) :
      tVal (U (lam, q)) = (lam : ℝ) := by
    have h1lam : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam1
    have hVert_ge : (lam : ℝ) ≤ tVert (U (lam, q)) := by
      refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨v, hvσ, rfl⟩ := Finset.mem_image.mp hy
      change (lam : ℝ) ≤ (σ.card : ℝ) * (StandardSimplex.lineMap q.1 b lam).val v
      rw [hlineMap_apply, simplexBarycenter_apply]
      simp only [hvσ, ↓reduceIte]
      have hcancel : (σ.card : ℝ) * ((lam : ℝ) * (σ.card : ℝ)⁻¹) = (lam : ℝ) := by field_simp
      have hnn : 0 ≤ (σ.card : ℝ) * ((1 - (lam : ℝ)) * q.1.val v) :=
        mul_nonneg hcard_pos.le (mul_nonneg h1lam.le (StandardSimplex.nonneg q.1 v))
      linarith
    have hRad_ge : (lam : ℝ) ≤ tRad (U (lam, q)) := by
      dsimp only [tRad]
      split_ifs with hne
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
        have hsd : (0 : ℝ) < ((σ \ τ).card : ℝ) := hsdiff_pos τ hτ
        have hlin : ∑ v ∈ σ \ τ, (StandardSimplex.lineMap q.1 b lam).val v =
            (1 - (lam : ℝ)) * (∑ v ∈ σ \ τ, q.1.val v) +
              (lam : ℝ) * (((σ \ τ).card : ℝ) / (σ.card : ℝ)) := by
          simp only [hlineMap_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hb_sdiff_sum τ]
        change (lam : ℝ) ≤ ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) *
          ((∑ v ∈ σ \ τ, (StandardSimplex.lineMap q.1 b lam).val v) - |(1 - (lam : ℝ)) * q.2|)
        rw [hlin, abs_mul, abs_of_pos h1lam]
        have hqle : |q.2| ≤ ∑ v ∈ σ \ τ, q.1.val v := by
          have := hq.1
          simp only [rNice, hne, ↓reduceDIte] at this
          exact this.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hτ))
        have hcoeff : ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) *
            ((1 - (lam : ℝ)) * ((∑ v ∈ σ \ τ, q.1.val v) - |q.2|)) ≥ 0 :=
          mul_nonneg (div_nonneg hcard_pos.le hsd.le)
            (mul_nonneg h1lam.le (sub_nonneg.mpr hqle))
        have hcalc : ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) *
            ((1 - (lam : ℝ)) * (∑ v ∈ σ \ τ, q.1.val v) +
              (lam : ℝ) * (((σ \ τ).card : ℝ) / (σ.card : ℝ)) -
              (1 - (lam : ℝ)) * |q.2|) =
            (lam : ℝ) + ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) *
              ((1 - (lam : ℝ)) * ((∑ v ∈ σ \ τ, q.1.val v) - |q.2|)) := by
          field_simp; ring
        rw [hcalc]
        linarith
      · change (lam : ℝ) ≤ 1 - |(1 - (lam : ℝ)) * q.2|
        rw [abs_mul, abs_of_pos h1lam]
        have hqle : |q.2| ≤ 1 := by simpa [rNice, hne] using hq.1
        nlinarith
    refine le_antisymm ?_ (le_min hVert_ge hRad_ge)
    rcases hq.2 with hsupp | habs
    · obtain ⟨v, hvσ, hv0⟩ : ∃ v ∈ σ, q.1.val v = 0 := by
        by_contra h; push Not at h
        exact hsupp (Finset.Subset.antisymm (StandardSimplex.support_subset q.1)
          fun v hv ↦ Finsupp.mem_support_iff.mpr (h v hv))
      refine (min_le_left _ _).trans ?_
      calc tVert (U (lam, q))
          ≤ (σ.card : ℝ) * (U (lam, q)).1.val v :=
              Finset.min'_le _ _ (Finset.mem_image_of_mem _ hvσ)
        _ = (σ.card : ℝ) * ((1 - (lam : ℝ)) * q.1.val v + (lam : ℝ) * b.val v) := by
            rw [hlineMap_apply]
        _ = (lam : ℝ) := by
            rw [hv0, mul_zero, zero_add, simplexBarycenter_apply]
            simp only [hvσ, ↓reduceIte]
            field_simp
    · refine (min_le_right _ _).trans ?_
      dsimp only [tRad]
      split_ifs with hne
      · have hmem := Finset.min'_mem (FZ.image fun τ ↦ ∑ v ∈ σ \ τ, q.1.val v) (hne.image _)
        obtain ⟨τ, hτ, hτeq⟩ := Finset.mem_image.mp hmem
        have hqeq : |q.2| = ∑ v ∈ σ \ τ, q.1.val v := by
          simpa [rNice, hne, hτeq] using habs
        have hsd : (0 : ℝ) < ((σ \ τ).card : ℝ) := hsdiff_pos τ hτ
        have hlin : ∑ v ∈ σ \ τ, (StandardSimplex.lineMap q.1 b lam).val v =
            (1 - (lam : ℝ)) * (∑ v ∈ σ \ τ, q.1.val v) +
              (lam : ℝ) * (((σ \ τ).card : ℝ) / (σ.card : ℝ)) := by
          simp only [hlineMap_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hb_sdiff_sum τ]
        calc (FZ.image fun ρ ↦
                ((σ.card : ℝ) / ((σ \ ρ).card : ℝ)) *
                  ((∑ v ∈ σ \ ρ, (U (lam, q)).1.val v) - |(U (lam, q)).2|)).min' (hne.image _)
            ≤ ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) *
                ((∑ v ∈ σ \ τ, (U (lam, q)).1.val v) - |(U (lam, q)).2|) :=
              Finset.min'_le _ _ (Finset.mem_image_of_mem _ hτ)
          _ = (lam : ℝ) := by
              change ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) *
                ((∑ v ∈ σ \ τ, (StandardSimplex.lineMap q.1 b lam).val v) -
                  |(1 - (lam : ℝ)) * q.2|) = _
              rw [hlin, abs_mul, abs_of_pos h1lam, hqeq]
              field_simp; ring
      · change 1 - |(1 - (lam : ℝ)) * q.2| ≤ (lam : ℝ)
        have hqeq : |q.2| = 1 := by simpa [rNice, hne] using habs
        rw [abs_mul, abs_of_pos h1lam, hqeq, mul_one]; linarith
  -- Surjectivity of `U` onto `Cint \ {q₀}`.
  have hU_surj {q : StandardSimplex σ × ℝ} (hq : q ∈ Cint) (hq0 : q ≠ q₀) :
      ∃ lam : unitInterval, 0 < (lam : ℝ) ∧ (lam : ℝ) < 1 ∧ ∃ s ∈ Cdry, U (lam, s) = q := by
    let tr := tVal q
    have htVert_pos : 0 < tVert q := by
      refine (Finset.lt_min'_iff _ _).mpr fun y hy ↦ ?_
      obtain ⟨v, hvσ, rfl⟩ := Finset.mem_image.mp hy
      have hv_supp : v ∈ q.1.val.support := by rw [hq.1]; exact hvσ
      have hvpos : 0 < q.1.val v :=
        (StandardSimplex.nonneg q.1 v).lt_of_ne' (Finsupp.mem_support_iff.mp hv_supp)
      exact mul_pos hcard_pos hvpos
    have htRad_pos : 0 < tRad q := by
      dsimp only [tRad]
      split_ifs with hne
      · refine (Finset.lt_min'_iff _ _).mpr fun y hy ↦ ?_
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
        have hlt : |q.2| < ∑ v ∈ σ \ τ, q.1.val v := by
          have := hq.2
          simp only [rNice, hne, ↓reduceDIte] at this
          exact this.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hτ))
        exact mul_pos (div_pos hcard_pos (hsdiff_pos τ hτ)) (sub_pos.mpr hlt)
      · have : |q.2| < 1 := by simpa [rNice, hne] using hq.2
        linarith
    have hlam0 : 0 < tr := lt_min htVert_pos htRad_pos
    have hlam1 : tr < 1 := by
      by_cases hqb : q.1 = b
      · have hq2ne : q.2 ≠ 0 := fun h0 ↦ hq0 (Prod.ext hqb h0)
        have hq2pos : 0 < |q.2| := abs_pos.mpr hq2ne
        refine (min_le_right _ _).trans_lt ?_
        dsimp only [tRad]
        split_ifs with hne
        · have ⟨τ, hτ⟩ := hne
          have hsd : (0 : ℝ) < ((σ \ τ).card : ℝ) := hsdiff_pos τ hτ
          have hbτ : ∑ v ∈ σ \ τ, q.1.val v = ((σ \ τ).card : ℝ) / (σ.card : ℝ) := by
            rw [hqb]; exact hb_sdiff_sum τ
          calc (FZ.image fun ρ ↦
                  ((σ.card : ℝ) / ((σ \ ρ).card : ℝ)) * ((∑ v ∈ σ \ ρ, q.1.val v) - |q.2|)).min'
                  (hne.image _)
              ≤ ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) * ((∑ v ∈ σ \ τ, q.1.val v) - |q.2|) :=
                Finset.min'_le _ _ (Finset.mem_image_of_mem _ hτ)
            _ = 1 - ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) * |q.2| := by
                rw [hbτ]; field_simp
            _ < 1 := by
                have : 0 < ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) * |q.2| :=
                  mul_pos (div_pos hcard_pos hsd) hq2pos
                linarith
        · linarith
      · refine (min_le_left _ _).trans_lt ?_
        obtain ⟨v, hvσ, hvlt⟩ : ∃ v ∈ σ, q.1.val v < (σ.card : ℝ)⁻¹ := by
          by_contra h; push Not at h
          apply hqb
          apply Subtype.ext; ext v
          rw [simplexBarycenter_apply]
          by_cases hv : v ∈ σ
          · simp only [hv, ↓reduceIte]
            by_contra hne'
            have hgt : (σ.card : ℝ)⁻¹ < q.1.val v := lt_of_le_of_ne (h v hv) (Ne.symm hne')
            have hsum := Finset.sum_lt_sum (fun w hw ↦ h w hw) ⟨v, hv, hgt⟩
            rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne',
              sum_standardSimplex_eq_one' q.1] at hsum
            exact lt_irrefl 1 hsum
          · simp only [hv, ↓reduceIte]
            have hv_not : v ∉ q.1.val.support := by rw [hq.1]; exact hv
            exact Finsupp.notMem_support_iff.mp hv_not
        calc tVert q
            ≤ (σ.card : ℝ) * q.1.val v := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hvσ)
          _ < (σ.card : ℝ) * (σ.card : ℝ)⁻¹ := mul_lt_mul_of_pos_left hvlt hcard_pos
          _ = 1 := mul_inv_cancel₀ hcard_pos.ne'
    have h1lam : 0 < 1 - tr := sub_pos.mpr hlam1
    let lam : unitInterval := ⟨tr, hlam0.le, hlam1.le⟩
    let sf : ι →₀ ℝ := Finsupp.onFinset σ
      (fun v ↦ if v ∈ σ then (1 - tr)⁻¹ * (q.1.val v - tr * (σ.card : ℝ)⁻¹) else 0)
      (fun v hv ↦ by by_contra h; exact hv (by simp [h]))
    have hsf_apply (v : ι) :
        sf v = if v ∈ σ then (1 - tr)⁻¹ * (q.1.val v - tr * (σ.card : ℝ)⁻¹) else 0 := rfl
    have htr_le_v (v : ι) (hv : v ∈ σ) : tr * (σ.card : ℝ)⁻¹ ≤ q.1.val v := by
      have h1 : tr ≤ (σ.card : ℝ) * q.1.val v :=
        (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv))
      calc tr * (σ.card : ℝ)⁻¹
          ≤ ((σ.card : ℝ) * q.1.val v) * (σ.card : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hcard_pos.le)
        _ = q.1.val v := by field_simp
    have hsf_sub : sf.support ⊆ σ := fun v hv ↦ by
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hv) (by simp [hsf_apply, hnot])
    let s : StandardSimplex σ := mkStandardSimplex sf (fun v ↦ by
        rw [hsf_apply]
        split_ifs with hv
        · exact mul_nonneg (inv_nonneg.mpr h1lam.le) (sub_nonneg.mpr (htr_le_v v hv))
        · exact le_rfl)
      (by
        rw [Finsupp.sum, Finset.sum_subset hsf_sub fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv]
        calc ∑ v ∈ σ, sf v
            = (1 - tr)⁻¹ * ∑ v ∈ σ, (q.1.val v - tr * (σ.card : ℝ)⁻¹) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v hv ↦ by simp [hsf_apply, hv]
          _ = (1 - tr)⁻¹ * (1 - tr) := by
              rw [Finset.sum_sub_distrib, sum_standardSimplex_eq_one' q.1, Finset.sum_const,
                nsmul_eq_mul]
              congr 1; field_simp
          _ = 1 := inv_mul_cancel₀ h1lam.ne')
      hsf_sub
    let w : ℝ := (1 - tr)⁻¹ * q.2
    have hsum_s (τ : Finset ι) :
        ∑ v ∈ σ \ τ, s.val v = (1 - tr)⁻¹ * ((∑ v ∈ σ \ τ, q.1.val v) -
          tr * (((σ \ τ).card : ℝ) / (σ.card : ℝ))) := by
      calc ∑ v ∈ σ \ τ, s.val v
          = ∑ v ∈ σ \ τ, (1 - tr)⁻¹ * (q.1.val v - tr * (σ.card : ℝ)⁻¹) :=
            Finset.sum_congr rfl fun v hv ↦ by
              change sf v = _
              rw [hsf_apply]
              simp only [(Finset.mem_sdiff.mp hv).1, ↓reduceIte]
        _ = (1 - tr)⁻¹ * ∑ v ∈ σ \ τ, (q.1.val v - tr * (σ.card : ℝ)⁻¹) :=
            (Finset.mul_sum _ _ _).symm
        _ = (1 - tr)⁻¹ * ((∑ v ∈ σ \ τ, q.1.val v) - tr * (((σ \ τ).card : ℝ) / (σ.card : ℝ))) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            congr 1; ring
    have hw_le : |w| ≤ rNice s := by
      rw [show |w| = (1 - tr)⁻¹ * |q.2| by simp [w, abs_mul, abs_of_pos h1lam]]
      dsimp only [rNice]
      split_ifs with hne
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
        rw [hsum_s τ]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1lam.le)
        have hsd : (0 : ℝ) < ((σ \ τ).card : ℝ) := hsdiff_pos τ hτ
        have htrle : tr ≤ ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) *
            ((∑ v ∈ σ \ τ, q.1.val v) - |q.2|) := by
          refine (min_le_right _ _).trans ?_
          simpa [tRad, hne] using Finset.min'_le _ _ (Finset.mem_image_of_mem _ hτ)
        have hmul := mul_le_mul_of_nonneg_right htrle (div_nonneg hsd.le hcard_pos.le)
        have hcancel : (((σ.card : ℝ) / ((σ \ τ).card : ℝ)) *
            ((∑ v ∈ σ \ τ, q.1.val v) - |q.2|)) *
            (((σ \ τ).card : ℝ) / (σ.card : ℝ)) = (∑ v ∈ σ \ τ, q.1.val v) - |q.2| := by
          field_simp
        rw [hcancel] at hmul
        linarith
      · have htrle : tr ≤ 1 - |q.2| := by
          simp [tr, tVal, tRad, hne]
        rw [inv_mul_le_iff₀ h1lam, mul_one]
        linarith
    have hs_bdry : (s, w) ∈ Cdry := by
      refine ⟨hw_le, ?_⟩
      rcases min_cases (tVert q) (tRad q) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · left
        have hmem := Finset.min'_mem (σ.image fun v ↦ (σ.card : ℝ) * q.1.val v) (hσ.image _)
        obtain ⟨v₀, hv₀σ, hv₀eq⟩ := Finset.mem_image.mp hmem
        intro hsupp
        have hv₀ : v₀ ∈ s.val.support := by rw [hsupp]; exact hv₀σ
        rw [Finsupp.mem_support_iff] at hv₀
        change sf v₀ ≠ 0 at hv₀
        rw [hsf_apply] at hv₀
        simp only [hv₀σ, ↓reduceIte] at hv₀
        have hqeq : tr * (σ.card : ℝ)⁻¹ = q.1.val v₀ := by
          have : tr = (σ.card : ℝ) * q.1.val v₀ := by simpa [tr, tVal, tVert, hv₀eq] using hmin
          rw [this]; field_simp
        rw [hqeq, sub_self, mul_zero] at hv₀
        exact hv₀ rfl
      · right
        refine le_antisymm hw_le ?_
        rw [show |w| = (1 - tr)⁻¹ * |q.2| by simp [w, abs_mul, abs_of_pos h1lam]]
        dsimp only [rNice]
        split_ifs with hne
        · have hmem := Finset.min'_mem (FZ.image fun τ ↦
            ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) * ((∑ v ∈ σ \ τ, q.1.val v) - |q.2|)) (hne.image _)
          obtain ⟨τ, hτ, hτeq⟩ := Finset.mem_image.mp hmem
          have hsd : (0 : ℝ) < ((σ \ τ).card : ℝ) := hsdiff_pos τ hτ
          have htreq : tr = ((σ.card : ℝ) / ((σ \ τ).card : ℝ)) *
              ((∑ v ∈ σ \ τ, q.1.val v) - |q.2|) := by
            simpa [tr, tVal, tRad, hne, hτeq] using hmin
          calc (FZ.image fun ρ ↦ ∑ v ∈ σ \ ρ, s.val v).min' (hne.image _)
              ≤ ∑ v ∈ σ \ τ, s.val v := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hτ)
            _ = (1 - tr)⁻¹ * |q.2| := by
                rw [hsum_s τ, htreq]
                congr 1; field_simp; ring
        · have htreq : tr = 1 - |q.2| := by simpa [tr, tVal, tRad, hne] using hmin
          rw [htreq, sub_sub_cancel]
          have : |q.2| ≠ 0 := by linarith
          rw [inv_mul_cancel₀ this]
    refine ⟨lam, hlam0, hlam1, (s, w), hs_bdry, Prod.ext ?_ ?_⟩
    · apply Subtype.ext; ext v
      change (StandardSimplex.lineMap s b lam).val v = q.1.val v
      rw [hlineMap_apply, show (lam : ℝ) = tr from rfl, show s.val = sf from rfl,
        hsf_apply, simplexBarycenter_apply]
      by_cases hv : v ∈ σ
      · simp only [hv, ↓reduceIte]
        rw [← mul_assoc, mul_inv_cancel₀ h1lam.ne', one_mul]; ring
      · simp only [hv, ↓reduceIte, mul_zero, add_zero]
        have hv_not : v ∉ q.1.val.support := by rw [hq.1]; exact hv
        exact (Finsupp.notMem_support_iff.mp hv_not).symm
    · change (1 - tr) * ((1 - tr)⁻¹ * q.2) = q.2
      rw [← mul_assoc, mul_inv_cancel₀ h1lam.ne', one_mul]
  -- Assemble the cone map `c : unitInterval × Bdry → StandardSimplex σ × ℝ` by conjugating `U`.
  let c : unitInterval × Bdry → StandardSimplex σ × ℝ :=
    fun p ↦ Θinv (U (p.1, Θ p.2.val))
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hΘ_sub : Continuous fun p : unitInterval × Bdry ↦ Θ p.2.val :=
      (continuousOn_iff_continuous_domRestrict.mp
        (hΘ_contOn.mono fun (p : StandardSimplex σ × ℝ) (hp : p ∈ Bdry) ↦ hp.1)).comp
        continuous_snd
    have hU_sub : Continuous fun p : unitInterval × Bdry ↦ U (p.1, Θ p.2.val) :=
      hU_cont.comp (continuous_fst.prodMk hΘ_sub)
    exact hΘinv_contOn.comp_continuous hU_sub fun p ↦ hU_mapsTo_C (hΘ_mapsTo_C p.2.property.1)
  · intro p
    dsimp only [c, U]
    rw [StandardSimplex.lineMap_zero]
    rw [show (1 - ((0 : unitInterval) : ℝ)) * (Θ p.val).2 = (Θ p.val).2 by simp, Prod.mk.eta]
    exact hΘinv_leftInv p.property.1
  · intro p
    dsimp only [c, U]
    rw [StandardSimplex.lineMap_one]
    have h1 : (1 - ((1 : unitInterval) : ℝ)) * (Θ p.val).2 = 0 := by simp
    change Θinv (b, (1 - ((1 : unitInterval) : ℝ)) * (Θ p.val).2) = p₀
    rw [h1]
    dsimp only [Θinv, p₀, mid]
    simp only [hrNice_b_pos.ne', ↓reduceIte, mul_zero, add_zero]
  · intro lam hlam0 hlam1 p
    have hU' := hU_mapsTo_Cint hlam0 hlam1 (hΘ_mapsTo_Cdry p.property)
    refine ⟨hΘinv_mapsTo_Bint hU'.1, fun heq ↦ hU'.2 ?_⟩
    have hΘp₀ : Θ p₀ = q₀ := by
      dsimp only [Θ, p₀, q₀, mid]
      refine Prod.ext rfl ?_
      simp
    calc U (lam, Θ p.val) = Θ (Θinv (U (lam, Θ p.val))) :=
          (hΘ_rightInv (hU_mapsTo_C (hΘ_mapsTo_C p.property.1))).symm
      _ = Θ p₀ := congrArg Θ heq
      _ = q₀ := hΘp₀
  · intro lam₁ lam₂ hlam₁0 hlam₁1 hlam₂0 hlam₂1 p₁ p₂ heq
    have hUeq : U (lam₁, Θ p₁.val) = U (lam₂, Θ p₂.val) := by
      calc U (lam₁, Θ p₁.val) = Θ (Θinv (U (lam₁, Θ p₁.val))) :=
            (hΘ_rightInv (hU_mapsTo_C (hΘ_mapsTo_C p₁.property.1))).symm
        _ = Θ (Θinv (U (lam₂, Θ p₂.val))) := congrArg Θ heq
        _ = U (lam₂, Θ p₂.val) := hΘ_rightInv (hU_mapsTo_C (hΘ_mapsTo_C p₂.property.1))
    have hlameq : (lam₁ : ℝ) = (lam₂ : ℝ) := by
      rw [← htVal_U hlam₁1 (hΘ_mapsTo_Cdry p₁.property), ← htVal_U hlam₂1
          (hΘ_mapsTo_Cdry p₂.property), hUeq]
    refine ⟨Subtype.ext hlameq, Subtype.ext ?_⟩
    have h1lam : (1 - (lam₂ : ℝ)) ≠ 0 := (sub_pos.mpr hlam₂1).ne'
    have hΘeq : Θ p₁.val = Θ p₂.val := by
      apply Prod.ext
      · apply Subtype.ext; ext v
        have hv := congrArg (fun x : StandardSimplex σ × ℝ ↦ x.1.val v) hUeq
        change (StandardSimplex.lineMap (Θ p₁.val).1 b lam₁).val v =
          (StandardSimplex.lineMap (Θ p₂.val).1 b lam₂).val v at hv
        rw [hlineMap_apply, hlineMap_apply, hlameq] at hv
        exact mul_left_cancel₀ h1lam (add_right_cancel hv)
      · have h2 := congrArg Prod.snd hUeq
        change (1 - (lam₁ : ℝ)) * (Θ p₁.val).2 = (1 - (lam₂ : ℝ)) * (Θ p₂.val).2 at h2
        rw [hlameq] at h2
        exact mul_left_cancel₀ h1lam h2
    calc p₁.val = Θinv (Θ p₁.val) := (hΘinv_leftInv p₁.property.1).symm
      _ = Θinv (Θ p₂.val) := congrArg Θinv hΘeq
      _ = p₂.val := hΘinv_leftInv p₂.property.1
  · intro q hq hq0
    have hΘq_int : Θ q ∈ Cint := hΘ_mapsTo_Cint hq
    have hΘq_ne : Θ q ≠ q₀ := by
      intro heq
      apply hq0
      have hΘinv_q₀ : Θinv q₀ = p₀ := by
        dsimp only [Θinv, q₀, p₀, mid]
        simp only [hrNice_b_pos.ne', ↓reduceIte, mul_zero, add_zero]
      have hqB : q ∈ B := ⟨hq.2.1.le, hq.2.2.le⟩
      calc q = Θinv (Θ q) := (hΘinv_leftInv hqB).symm
        _ = Θinv q₀ := congrArg Θinv heq
        _ = p₀ := hΘinv_q₀
    obtain ⟨lam, hlam0, hlam1, s, hsCdry, hUs⟩ := hU_surj hΘq_int hΘq_ne
    have hsBdry : Θinv s ∈ Bdry := by
      rw [hBdry_iff]
      have hsC : s ∈ C := hsCdry.1
      have hrad_iff : rNice s.1 = 0 ↔ rad s.1 = 0 :=
        (hrNice_zero_iff s.1).trans (hrad_zero_iff s.1).symm
      refine ⟨?_, ?_⟩
      · dsimp only [Θinv]
        split_ifs with hr0
        · rw [sub_self, abs_zero]; exact hrad_nonneg s.1
        · rw [add_sub_cancel_left, abs_mul,
            abs_of_nonneg (div_nonneg (hrad_nonneg s.1) (hrNice_nonneg s.1))]
          have hpos : 0 < rNice s.1 := (hrNice_nonneg s.1).lt_of_ne' hr0
          calc (rad s.1 / rNice s.1) * |s.2|
              ≤ (rad s.1 / rNice s.1) * rNice s.1 :=
                mul_le_mul_of_nonneg_left hsC (div_nonneg (hrad_nonneg s.1) hpos.le)
            _ = rad s.1 := div_mul_cancel₀ _ hr0
      · rcases hsCdry.2 with hsupp | habs
        · exact Or.inl hsupp
        · right
          dsimp only [Θinv]
          split_ifs with hr0
          · rw [sub_self, abs_zero, hrad_iff.mp hr0]
          · rw [add_sub_cancel_left, abs_mul,
              abs_of_nonneg (div_nonneg (hrad_nonneg s.1) (hrNice_nonneg s.1)),
              habs, div_mul_cancel₀ _ hr0]
    refine ⟨lam, hlam0, hlam1, ⟨Θinv s, hsBdry⟩, ?_⟩
    dsimp only [c]
    rw [hΘ_rightInv hsCdry.1, hUs]
    exact hΘinv_leftInv ⟨hq.2.1.le, hq.2.2.le⟩

end AlgebraicGeometry
