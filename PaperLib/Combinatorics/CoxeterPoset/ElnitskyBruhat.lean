module

public import PaperLib.Combinatorics.CoxeterPoset.ElnitskyPolygon
public import PaperLib.GroupTheory.Perm.Bruhat

/-!
# Symmetric-Group Bruhat Order and Elnitsky Border Precedence

Connects the strong Bruhat order on `TauCeti.permCoxeterSystem n` (`Equiv.Perm (Fin n)`) to the
planar border geometry of `ElnitskyPolygon` (Elnitsky 1997; Björner–Brenti 2005).

Given a strictly increasing angle sequence `θ : Fin n → ℝ` in `[π / 4, 3 * π / 4]` and a Bruhat
edge `v = w * Equiv.swap a b` (`a < b`, `w a < w b`), the difference vector
`δ = angleVec θ (w b) - angleVec θ (w a)` satisfies `|δ.2| < δ.1`. Combining `1`-Lipschitzness
of `angleHorizCoord` with affine edge comparisons at the shifted endpoints yields the exact strict
separation `angleHorizCoord θ w y < angleHorizCoord θ (w * Equiv.swap a b) y` precisely on the
open height interval `(y_a, y_{b+1})`, establishing:

* `Elnitsky.angleHorizCoord_lt_angleHorizCoord_mul_swap_iff`
* `Elnitsky.angleBorderPrecedes_of_bruhatStep` and `Elnitsky.angleBorderPrecedes_of_bruhatLE`
* Equally-spaced specializations `Elnitsky.horizCoord_lt_horizCoord_mul_swap_iff`,
  `Elnitsky.borderPrecedes_of_bruhatStep`, `Elnitsky.borderPrecedes_of_bruhatLE`, and
  `Elnitsky.isTile_of_bruhatLE` for `α ∈ [π / 4, π / 2)`
* Positive and negative witnesses on `Equiv.Perm (Fin 3)` at `α = π / 4`.

## References

* S. Elnitsky, *Rhombic tilings of polygons and classes of reduced words in Coxeter groups*,
  J. Combin. Theory Ser. A 77(2) (1997), 193–221.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005).
* Robert Nicolaides, Peter Rowley, *The Bruhat Order of a Finite Coxeter Group and Elnitsky
  Tilings*, arXiv:2407.07975 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Elnitsky

open TauCeti

/-! ### Section 1: Vertex Shifts Under a Length-Increasing Transposition -/

section VertexShift

variable {n : ℕ}

/-- Below index `a`, multiplying `w` on the right by `Equiv.swap a b` (`a < b`) fixes every
border vertex. -/
theorem angleBorderVertex_mul_swap_of_le (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : a < b) {m : ℕ} (hm : m ≤ a.val) :
    angleBorderVertex θ (w * Equiv.swap a b) m = angleBorderVertex θ w m := by
  rw [angleBorderVertex_def, angleBorderVertex_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j.val < m := (Finset.mem_filter.mp hj).2
  have hja : j ≠ a := Fin.ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le hjm hm))
  have hjb : j ≠ b := Fin.ne_of_lt (Fin.lt_def.mpr ((lt_of_lt_of_le hjm hm).trans hab))
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hja hjb]

/-- Strictly between `a` and `b + 1`, multiplying `w` on the right by `Equiv.swap a b` shifts
every border vertex by `angleVec θ (w b) - angleVec θ (w a)`. -/
theorem angleBorderVertex_mul_swap_of_lt_le (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n)) {a b : Fin n}
    {m : ℕ} (ham : a.val < m) (hmb : m ≤ b.val) :
    angleBorderVertex θ (w * Equiv.swap a b) m =
      angleBorderVertex θ w m + (angleVec θ (w b) - angleVec θ (w a)) := by
  let F := Finset.univ.filter fun j : Fin n ↦ j.val < m
  have haF : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ham⟩
  have hsum : ∀ u : Equiv.Perm (Fin n),
      angleBorderVertex θ u m =
        angleVec θ (u a) + ∑ j ∈ F.erase a, angleVec θ (u j) := fun u ↦ by
    rw [angleBorderVertex_def]; exact (Finset.add_sum_erase F (fun j ↦ angleVec θ (u j)) haF).symm
  have herase :
      ∑ j ∈ F.erase a, angleVec θ ((w * Equiv.swap a b) j) =
        ∑ j ∈ F.erase a, angleVec θ (w j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hja, hjF⟩ := Finset.mem_erase.mp hj
    have hjb : j ≠ b :=
      Fin.ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hjF).2 hmb))
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hja hjb]
  rw [hsum (w * Equiv.swap a b), hsum w, herase]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  abel

/-- From index `b + 1` upward, multiplying `w` on the right by `Equiv.swap a b` fixes every
border vertex. -/
theorem angleBorderVertex_mul_swap_of_add_one_le (θ : Fin n → ℝ) (w : Equiv.Perm (Fin n))
    {a b : Fin n} (hab : a < b) {m : ℕ} (hm : b.val + 1 ≤ m) :
    angleBorderVertex θ (w * Equiv.swap a b) m = angleBorderVertex θ w m := by
  rw [angleBorderVertex_def, angleBorderVertex_def]
  refine Finset.sum_equiv (Equiv.swap a b) (fun j ↦ ?_) (fun j _ ↦ by simp [Equiv.Perm.mul_apply])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have ha_lt : a.val < m := lt_trans (Fin.lt_def.mp hab) (Nat.lt_of_succ_le hm)
  have hb_lt : b.val < m := Nat.lt_of_succ_le hm
  by_cases hja : j = a
  · simp [hja, ha_lt, hb_lt]
  · by_cases hjb : j = b
    · simp [hjb, ha_lt, hb_lt]
    · simp [Equiv.swap_apply_of_ne_of_ne hja hjb]

end VertexShift

/-! ### Section 2: Trigonometric Cone Estimate and Edge-Interval Localization -/

section ConeAndRange

private theorem abs_sub_sin_lt_neg_cos_sub {u v : ℝ}
    (hu : Real.pi / 4 ≤ u) (hv : v ≤ 3 * Real.pi / 4) (huv : u < v) :
    |Real.sin v - Real.sin u| < (-Real.cos v) - (-Real.cos u) := by
  let s : ℝ := (u + v) / 2
  let d : ℝ := (v - u) / 2
  let r : ℝ := s - Real.pi / 2
  have hs_lo : Real.pi / 4 < s := by dsimp only [s]; linarith
  have hs_hi : s < 3 * Real.pi / 4 := by dsimp only [s]; linarith
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hd_le : d ≤ Real.pi / 4 := by dsimp only [d]; linarith
  have hsd_pos : 0 < Real.sin d :=
    Real.sin_pos_of_pos_of_lt_pi hd_pos (lt_of_le_of_lt hd_le (by linarith [Real.pi_pos]))
  have hr_lo : -(Real.pi / 4) < r := by dsimp only [r]; linarith
  have hr_hi : r < Real.pi / 4 := by dsimp only [r]; linarith
  have hcos2 : 0 < Real.cos (2 * r) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosr : 0 < Real.cos r :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsq : Real.sin r ^ 2 < Real.cos r ^ 2 := by
    have hcos_eq : Real.cos (2 * r) = Real.cos r ^ 2 - Real.sin r ^ 2 := by
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq r]
    linarith
  have habs_r : |Real.sin r| < Real.cos r := by
    calc
      |Real.sin r| < |Real.cos r| := sq_lt_sq.mp hsq
      _ = Real.cos r := abs_of_pos hcosr
  have hsin_s : Real.sin s = Real.cos r := by
    rw [show s = r + Real.pi / 2 by dsimp only [r]; ring, Real.sin_add_pi_div_two]
  have hcos_s : Real.cos s = -Real.sin r := by
    rw [show s = r + Real.pi / 2 by dsimp only [r]; ring, Real.cos_add_pi_div_two]
  have hdx : (-Real.cos v) - (-Real.cos u) = 2 * Real.sin s * Real.sin d := by
    rw [show u = s - d by dsimp only [s, d]; ring, show v = s + d by dsimp only [s, d]; ring,
      Real.cos_sub, Real.cos_add]
    ring
  have hdy : Real.sin v - Real.sin u = 2 * Real.cos s * Real.sin d := by
    rw [show u = s - d by dsimp only [s, d]; ring, show v = s + d by dsimp only [s, d]; ring,
      Real.sin_add, Real.sin_sub]
    ring
  rw [hdx, hdy, abs_mul, abs_mul, abs_two, abs_of_pos hsd_pos, hsin_s, hcos_s, abs_neg]
  nlinarith

private theorem exists_mem_Icc_angleBorderVertex_range {n : ℕ} (θ : Fin n → ℝ)
    (w : Equiv.Perm (Fin n)) {k₁ k₂ : ℕ} (hk : k₁ < k₂) (hk₂ : k₂ ≤ n) {y : ℝ}
    (hy : y ∈ Set.Icc (angleBorderVertex θ w k₁).2 (angleBorderVertex θ w k₂).2) :
    ∃ i : Fin n, k₁ ≤ i.val ∧ i.val < k₂ ∧
      y ∈ Set.Icc (angleBorderVertex θ w i.val).2 (angleBorderVertex θ w (i.val + 1)).2 := by
  induction k₂ with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt
    · exact ⟨⟨k₁, hk₂⟩, le_rfl, Nat.lt_succ_self k₁, hy⟩
    · by_cases hyk : y ≤ (angleBorderVertex θ w k).2
      · obtain ⟨i, hi1, hi2, hyi⟩ := ih hklt (Nat.le_of_lt hk₂) ⟨hy.1, hyk⟩
        exact ⟨i, hi1, Nat.lt_succ_of_lt hi2, hyi⟩
      · exact ⟨⟨k, hk₂⟩, hklt.le, Nat.lt_succ_self k, (not_le.mp hyk).le, hy.2⟩

end ConeAndRange

/-! ### Section 3: Strict Separation and Bruhat-to-Border-Precedence Theorems -/

section GeneralAngles

variable {n : ℕ}

private theorem angleIoo_of_Icc {θ : Fin n → ℝ}
    (hIcc : ∀ k, θ k ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) :
    ∀ k, θ k ∈ Set.Ioo 0 Real.pi := fun k ↦
  ⟨lt_of_lt_of_le (by positivity) (hIcc k).1,
    lt_of_le_of_lt (hIcc k).2 (by linarith [Real.pi_pos])⟩

/-- Outside the open vertical window `(y_a, y_{b+1})`, right multiplication by `Equiv.swap a b`
(`a < b`) leaves `angleHorizCoord` unchanged. -/
theorem angleHorizCoord_mul_swap_eq_of_not_mem_Ioo {θ : Fin n → ℝ}
    (hIcc : ∀ k, θ k ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4))
    (w : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a < b) {y : ℝ}
    (hy : y ∉ Set.Ioo (angleBorderVertex θ w a.val).2 (angleBorderVertex θ w (b.val + 1)).2) :
    angleHorizCoord θ (w * Equiv.swap a b) y = angleHorizCoord θ w y := by
  have hIoo := angleIoo_of_Icc hIcc
  have hIcc0 : ∀ k, θ k ∈ Set.Icc 0 Real.pi := fun k ↦ Set.Ioo_subset_Icc_self (hIoo k)
  let w' : Equiv.Perm (Fin n) := w * Equiv.swap a b
  by_cases hyH : y ∈ Set.Icc 0 (angleMaxHeight θ)
  · rcases not_and_or.mp hy with hle | hge
    · have hya : y ≤ (angleBorderVertex θ w a.val).2 := le_of_not_gt hle
      rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
      · have hy0 : y = 0 := le_antisymm (by simpa [ha0] using hya) hyH.1
        rw [hy0, angleHorizCoord_zero w' hIoo, angleHorizCoord_zero w hIoo]
      · have hy' : y ∈ Set.Icc (angleBorderVertex θ w 0).2 (angleBorderVertex θ w a.val).2 := by
          simpa [angleBorderVertex_zero] using ⟨hyH.1, hya⟩
        obtain ⟨i, _, hia, hyi⟩ := exists_mem_Icc_angleBorderVertex_range θ w hapos a.isLt.le hy'
        have hi_le : i.val ≤ a.val := hia.le
        have hi1_le : i.val + 1 ≤ a.val := hia
        have hja : i ≠ a := Fin.ne_of_lt (Fin.lt_def.mpr hia)
        have hjb : i ≠ b :=
          Fin.ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le hia (Fin.lt_def.mp hab).le))
        have hv0 := angleBorderVertex_mul_swap_of_le θ w hab hi_le
        have hv1 := angleBorderVertex_mul_swap_of_le θ w hab hi1_le
        have hwi : w' i = w i := by simp [w', Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hja hjb]
        have hyi' : y ∈ Set.Icc (angleBorderVertex θ w' i.val).2
            (angleBorderVertex θ w' (i.val + 1)).2 := by rwa [hv0, hv1]
        rw [angleHorizCoord_eq_of_mem_Icc w' hIoo hyi', angleHorizCoord_eq_of_mem_Icc w hIoo hyi,
          angleEdgeHorizCoord_def, angleEdgeHorizCoord_def, hv0, hwi]
    · have hyb : (angleBorderVertex θ w (b.val + 1)).2 ≤ y := le_of_not_gt hge
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt b.isLt) with hb1 | hb1
      · have hbn : angleBorderVertex θ w (b.val + 1) = angleBorderVertex θ w n :=
          congrArg (angleBorderVertex θ w) hb1
        have hyM : y = angleMaxHeight θ :=
          le_antisymm hyH.2 (by rwa [← angleBorderVertex_n_snd θ w, ← hbn])
        rw [hyM, angleHorizCoord_maxHeight w' hIoo, angleHorizCoord_maxHeight w hIoo]
      · have hy' : y ∈ Set.Icc (angleBorderVertex θ w (b.val + 1)).2
            (angleBorderVertex θ w n).2 := by simpa [angleBorderVertex_n_snd] using ⟨hyb, hyH.2⟩
        obtain ⟨i, hbi, _, hyi⟩ := exists_mem_Icc_angleBorderVertex_range θ w hb1 le_rfl hy'
        have hja : i ≠ a :=
          Fin.ne_of_gt (Fin.lt_def.mpr (lt_trans (Fin.lt_def.mp hab) (Nat.lt_of_succ_le hbi)))
        have hjb : i ≠ b := Fin.ne_of_gt (Fin.lt_def.mpr (Nat.lt_of_succ_le hbi))
        have hv0 := angleBorderVertex_mul_swap_of_add_one_le θ w hab hbi
        have hv1 := angleBorderVertex_mul_swap_of_add_one_le θ w hab (hbi.trans (Nat.le_succ _))
        have hwi : w' i = w i := by simp [w', Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hja hjb]
        have hyi' : y ∈ Set.Icc (angleBorderVertex θ w' i.val).2
            (angleBorderVertex θ w' (i.val + 1)).2 := by rwa [hv0, hv1]
        rw [angleHorizCoord_eq_of_mem_Icc w' hIoo hyi', angleHorizCoord_eq_of_mem_Icc w hIoo hyi,
          angleEdgeHorizCoord_def, angleEdgeHorizCoord_def, hv0, hwi]
  · rw [angleHorizCoord_eq_zero_of_not_mem_Icc w' hIcc0 hyH,
      angleHorizCoord_eq_zero_of_not_mem_Icc w hIcc0 hyH]

/-- **Strict horizontal separation for a symmetric-group Bruhat swap**: for strictly increasing
`θ : Fin n → ℝ` in `[π / 4, 3 * π / 4]` and `a < b` with `w a < w b`, the border of
`w * Equiv.swap a b` lies strictly right of `w` at height `y` if and only if
`y ∈ ((angleBorderVertex θ w a.val).2, (angleBorderVertex θ w (b.val + 1)).2)`. -/
theorem angleHorizCoord_lt_angleHorizCoord_mul_swap_iff {θ : Fin n → ℝ} (hmono : StrictMono θ)
    (hIcc : ∀ k, θ k ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4))
    (w : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a < b) (hwab : w a < w b) (y : ℝ) :
    angleHorizCoord θ w y < angleHorizCoord θ (w * Equiv.swap a b) y ↔
      y ∈ Set.Ioo (angleBorderVertex θ w a.val).2 (angleBorderVertex θ w (b.val + 1)).2 := by
  refine ⟨fun hlt ↦ by_contra fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [angleHorizCoord_mul_swap_eq_of_not_mem_Ioo hIcc w hab hy] at hlt
    exact lt_irrefl _ hlt
  have hIoo := angleIoo_of_Icc hIcc
  have hIcc0 : ∀ k, θ k ∈ Set.Icc 0 Real.pi := fun k ↦ Set.Ioo_subset_Icc_self (hIoo k)
  let w' : Equiv.Perm (Fin n) := w * Equiv.swap a b
  let δ : ℝ × ℝ := angleVec θ (w b) - angleVec θ (w a)
  have hδ : |δ.2| < δ.1 := by
    simpa [δ, Prod.fst_sub, Prod.snd_sub, angleVec_fst, angleVec_snd] using
      abs_sub_sin_lt_neg_cos_sub (hIcc (w a)).1 (hIcc (w b)).2 (hmono hwab)
  have hδ1 : 0 < δ.1 := lt_of_le_of_lt (abs_nonneg _) hδ
  have hδ_sub : 0 < δ.1 - δ.2 := sub_pos.mpr ((le_abs_self _).trans_lt hδ)
  have hδ_add : 0 < δ.1 + δ.2 := by linarith [(abs_lt.mp hδ).1]
  have hab_le : a.val + 1 ≤ b.val := hab
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hyH : y ∈ Set.Icc 0 (angleMaxHeight θ) :=
    ⟨(angleBorderVertex_snd_mem_Icc w hIcc0 a.val).1.trans hy.1.le,
      hy.2.le.trans (angleBorderVertex_snd_mem_Icc w hIcc0 (b.val + 1)).2⟩
  have hva : angleBorderVertex θ w' a.val = angleBorderVertex θ w a.val :=
    angleBorderVertex_mul_swap_of_le θ w hab le_rfl
  have hva1 : angleBorderVertex θ w' (a.val + 1) = angleBorderVertex θ w (a.val + 1) + δ :=
    angleBorderVertex_mul_swap_of_lt_le θ w (Nat.lt_succ_self a.val) hab_le
  have hvb : angleBorderVertex θ w' b.val = angleBorderVertex θ w b.val + δ :=
    angleBorderVertex_mul_swap_of_lt_le θ w (Nat.lt_of_lt_of_le hab le_rfl) le_rfl
  have hvb1 : angleBorderVertex θ w' (b.val + 1) = angleBorderVertex θ w (b.val + 1) :=
    angleBorderVertex_mul_swap_of_add_one_le θ w hab le_rfl
  have hslope : angleSlope θ (w a) < angleSlope θ (w b) := strictMono_angleSlope hmono hIoo hwab
  have hwa' : w' a = w b := by simp [w']
  have hwb' : w' b = w a := by simp [w']
  by_cases h1 : y ≤ (angleBorderVertex θ w' (a.val + 1)).2
  · by_cases h1w : y ≤ (angleBorderVertex θ w (a.val + 1)).2
    · have hy_w : y ∈ Set.Icc (angleBorderVertex θ w a.val).2
          (angleBorderVertex θ w (a.val + 1)).2 := ⟨hy.1.le, h1w⟩
      have hy_w' : y ∈ Set.Icc (angleBorderVertex θ w' a.val).2
          (angleBorderVertex θ w' (a.val + 1)).2 := ⟨hva ▸ hy.1.le, h1⟩
      rw [angleHorizCoord_eq_of_mem_Icc w hIoo hy_w, angleHorizCoord_eq_of_mem_Icc w' hIoo hy_w',
        angleEdgeHorizCoord_def, angleEdgeHorizCoord_def, hva, hwa']
      have hdy : 0 < y - (angleBorderVertex θ w a.val).2 := sub_pos.mpr hy.1
      nlinarith
    · have hya1 : (angleBorderVertex θ w (a.val + 1)).2 ≤ y := (not_le.mp h1w).le
      have hmem1 : (angleBorderVertex θ w (a.val + 1)).2 ∈ Set.Icc 0 (angleMaxHeight θ) :=
        angleBorderVertex_snd_mem_Icc w hIcc0 _
      have hmem1' : (angleBorderVertex θ w' (a.val + 1)).2 ∈ Set.Icc 0 (angleMaxHeight θ) :=
        angleBorderVertex_snd_mem_Icc w' hIcc0 _
      have hlip_w := (abs_le.mp (abs_angleHorizCoord_sub_angleHorizCoord_le w hIcc hyH hmem1)).2
      have hlip_w' := (abs_le.mp
        (abs_angleHorizCoord_sub_angleHorizCoord_le w' hIcc hmem1' hyH)).2
      rw [abs_of_nonneg (sub_nonneg.mpr hya1)] at hlip_w
      rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hlip_w'
      rw [angleHorizCoord_vertex w hIoo hn a.isLt] at hlip_w
      rw [angleHorizCoord_vertex w' hIoo hn a.isLt, hva1, Prod.fst_add, Prod.snd_add] at hlip_w'
      linarith
  · have hy_a1' : (angleBorderVertex θ w' (a.val + 1)).2 < y := not_le.mp h1
    by_cases h2 : (angleBorderVertex θ w' b.val).2 ≤ y
    · by_cases h2w : (angleBorderVertex θ w b.val).2 ≤ y
      · have hy_w : y ∈ Set.Icc (angleBorderVertex θ w b.val).2
            (angleBorderVertex θ w (b.val + 1)).2 := ⟨h2w, hy.2.le⟩
        have hy_w' : y ∈ Set.Icc (angleBorderVertex θ w' b.val).2
            (angleBorderVertex θ w' (b.val + 1)).2 := ⟨h2, hvb1 ▸ hy.2.le⟩
        rw [angleHorizCoord_eq_of_mem_Icc w hIoo hy_w, angleHorizCoord_eq_of_mem_Icc w' hIoo hy_w',
          angleEdgeHorizCoord_eq_right_sub w b (hIoo _),
          angleEdgeHorizCoord_eq_right_sub w' b (hIoo _), hvb1, hwb']
        have hdy : 0 < (angleBorderVertex θ w (b.val + 1)).2 - y := sub_pos.mpr hy.2
        nlinarith
      · have hyb : y ≤ (angleBorderVertex θ w b.val).2 := (not_le.mp h2w).le
        have hmem_b : (angleBorderVertex θ w b.val).2 ∈ Set.Icc 0 (angleMaxHeight θ) :=
          angleBorderVertex_snd_mem_Icc w hIcc0 _
        have hmem_b' : (angleBorderVertex θ w' b.val).2 ∈ Set.Icc 0 (angleMaxHeight θ) :=
          angleBorderVertex_snd_mem_Icc w' hIcc0 _
        have hlip_w := (abs_le.mp (abs_angleHorizCoord_sub_angleHorizCoord_le w hIcc hyH hmem_b)).2
        have hlip_w' := (abs_le.mp
          (abs_angleHorizCoord_sub_angleHorizCoord_le w' hIcc hmem_b' hyH)).2
        rw [abs_of_nonpos (sub_nonpos.mpr hyb), neg_sub] at hlip_w
        rw [abs_of_nonpos (sub_nonpos.mpr h2), neg_sub] at hlip_w'
        rw [angleHorizCoord_vertex w hIoo hn b.isLt.le] at hlip_w
        rw [angleHorizCoord_vertex w' hIoo hn b.isLt.le, hvb, Prod.fst_add, Prod.snd_add] at hlip_w'
        linarith
    · have hy_b' : y < (angleBorderVertex θ w' b.val).2 := not_le.mp h2
      have hab_lt : a.val + 1 < b.val := by
        rcases eq_or_lt_of_le hab_le with h_eq | h_lt
        · have : (angleBorderVertex θ w' (a.val + 1)).2 = (angleBorderVertex θ w' b.val).2 := by
            rw [h_eq]
          linarith
        · exact h_lt
      have hy_mid : y ∈ Set.Icc (angleBorderVertex θ w' (a.val + 1)).2
          (angleBorderVertex θ w' b.val).2 := ⟨hy_a1'.le, hy_b'.le⟩
      obtain ⟨i, hai, hib, hyi'⟩ :=
        exists_mem_Icc_angleBorderVertex_range θ w' hab_lt b.isLt.le hy_mid
      have ha_lt_i : a.val < i.val := hai
      have hi1_le_b : i.val + 1 ≤ b.val := hib
      have hja : i ≠ a := Fin.ne_of_gt ha_lt_i
      have hjb : i ≠ b := Fin.ne_of_lt hib
      have hvi0 := angleBorderVertex_mul_swap_of_lt_le θ w ha_lt_i hib.le
      have hvi1 := angleBorderVertex_mul_swap_of_lt_le θ w
        (lt_trans ha_lt_i (Nat.lt_succ_self _)) hi1_le_b
      have hwi : w' i = w i := by simp [w', Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hja hjb]
      have hyi_shift : y - δ.2 ∈ Set.Icc (angleBorderVertex θ w i.val).2
          (angleBorderVertex θ w (i.val + 1)).2 := by
        rw [hvi0, hvi1, Prod.snd_add, Prod.snd_add] at hyi'
        exact ⟨by linarith [hyi'.1], by linarith [hyi'.2]⟩
      have hshift_eq : angleHorizCoord θ w' y = angleHorizCoord θ w (y - δ.2) + δ.1 := by
        rw [angleHorizCoord_eq_of_mem_Icc w' hIoo hyi',
          angleHorizCoord_eq_of_mem_Icc w hIoo hyi_shift, angleEdgeHorizCoord_def,
          angleEdgeHorizCoord_def, hvi0, Prod.fst_add, Prod.snd_add, hwi]
        ring
      have hmem_shift : y - δ.2 ∈ Set.Icc 0 (angleMaxHeight θ) :=
        ⟨(angleBorderVertex_snd_mem_Icc w hIcc0 i.val).1.trans hyi_shift.1,
          hyi_shift.2.trans (angleBorderVertex_snd_mem_Icc w hIcc0 (i.val + 1)).2⟩
      have hlip := abs_angleHorizCoord_sub_angleHorizCoord_le w hIcc hyH hmem_shift
      have hlip_hi := (abs_le.mp hlip).2
      have hsub_le : y - (y - δ.2) ≤ |δ.2| := by
        rw [sub_sub_cancel]; exact le_abs_self _
      have hsub_abs : |y - (y - δ.2)| = |δ.2| := by simp
      rw [hsub_abs] at hlip_hi
      linarith

/-- Right multiplication by a length-increasing transposition `Equiv.swap a b` (`a < b`,
`w a < w b`) yields generalized border precedence `AngleBorderPrecedes θ w (w * Equiv.swap a b)`.
-/
theorem angleBorderPrecedes_mul_swap {θ : Fin n → ℝ} (hmono : StrictMono θ)
    (hIcc : ∀ k, θ k ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4))
    (w : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a < b) (hwab : w a < w b) :
    AngleBorderPrecedes θ w (w * Equiv.swap a b) := by
  intro y _
  by_cases hy : y ∈ Set.Ioo (angleBorderVertex θ w a.val).2 (angleBorderVertex θ w (b.val + 1)).2
  · exact ((angleHorizCoord_lt_angleHorizCoord_mul_swap_iff hmono hIcc w hab hwab y).mpr hy).le
  · rw [angleHorizCoord_mul_swap_eq_of_not_mem_Ioo hIcc w hab hy]

/-- Every Bruhat step in `TauCeti.permCoxeterSystem n` implies generalized border precedence
`AngleBorderPrecedes θ u v` when `θ` is strictly increasing in `[π / 4, 3 * π / 4]`. -/
theorem angleBorderPrecedes_of_bruhatStep {θ : Fin n → ℝ} (hmono : StrictMono θ)
    (hIcc : ∀ k, θ k ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) {u v : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).BruhatStep u v) : AngleBorderPrecedes θ u v := by
  obtain ⟨a, b, hab, huab, rfl⟩ := Equiv.Perm.bruhatStep_permCoxeterSystem_iff.mp h
  exact angleBorderPrecedes_mul_swap hmono hIcc u hab huab

/-- Strong Bruhat order `BruhatLE u v` in `TauCeti.permCoxeterSystem n` implies generalized
border precedence `AngleBorderPrecedes θ u v` (Elnitsky 1997). -/
theorem angleBorderPrecedes_of_bruhatLE {θ : Fin n → ℝ} (hmono : StrictMono θ)
    (hIcc : ∀ k, θ k ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) {u v : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).BruhatLE u v) : AngleBorderPrecedes θ u v := by
  rw [CoxeterSystem.bruhatLE_iff_reflTransGen] at h
  induction h with
  | refl => exact AngleBorderPrecedes.refl θ u
  | tail _ hs ih => exact ih.trans (angleBorderPrecedes_of_bruhatStep hmono hIcc hs)

end GeneralAngles

/-! ### Section 4: Equally-Spaced Specializations and `Fin 3` Witnesses -/

section EquallySpacedBruhat

variable {n : ℕ}

/-- Equally-spaced horizontal separation for a Bruhat swap when `α ∈ [π / 4, π / 2)`. -/
theorem horizCoord_lt_horizCoord_mul_swap_iff {α : ℝ}
    (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2)) (w : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : a < b) (hwab : w a < w b) (y : ℝ) :
    horizCoord α w y < horizCoord α (w * Equiv.swap a b) y ↔
      y ∈ Set.Ioo (borderVertex α w a.val).2 (borderVertex α w (b.val + 1)).2 := by
  rw [horizCoord_def, horizCoord_def, borderVertex_def, borderVertex_def]
  exact angleHorizCoord_lt_angleHorizCoord_mul_swap_iff (strictMono_edgeAngle hα.2)
    (edgeAngle_mem_Icc_pi_div_four hα) w hab hwab y

/-- Every Bruhat step in `TauCeti.permCoxeterSystem n` implies `BorderPrecedes α u v` for
`α ∈ [π / 4, π / 2)`. -/
theorem borderPrecedes_of_bruhatStep {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {u v : Equiv.Perm (Fin n)} (h : (permCoxeterSystem n).BruhatStep u v) :
    BorderPrecedes α u v := by
  rw [borderPrecedes_def]
  exact angleBorderPrecedes_of_bruhatStep (strictMono_edgeAngle hα.2)
    (edgeAngle_mem_Icc_pi_div_four hα) h

/-- Strong Bruhat order `BruhatLE u v` in `TauCeti.permCoxeterSystem n` implies
`BorderPrecedes α u v` for `α ∈ [π / 4, π / 2)`. -/
theorem borderPrecedes_of_bruhatLE {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {u v : Equiv.Perm (Fin n)} (h : (permCoxeterSystem n).BruhatLE u v) :
    BorderPrecedes α u v := by
  rw [borderPrecedes_def]
  exact angleBorderPrecedes_of_bruhatLE (strictMono_edgeAngle hα.2)
    (edgeAngle_mem_Icc_pi_div_four hα) h

/-- Strong Bruhat order `BruhatLE u v` in `TauCeti.permCoxeterSystem n` yields an Elnitsky tile
`IsTile α u v` for `α ∈ [π / 4, π / 2)`. -/
theorem isTile_of_bruhatLE {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2))
    {u v : Equiv.Perm (Fin n)} (h : (permCoxeterSystem n).BruhatLE u v) : IsTile α u v := by
  have hIoo : α ∈ Set.Ioo 0 (Real.pi / 2) := ⟨lt_of_lt_of_le (by positivity) hα.1, hα.2⟩
  exact (isTile_iff hIoo u v).mpr (borderPrecedes_of_bruhatLE hα h)

end EquallySpacedBruhat

section Witnesses

private theorem pi_div_four_mem_Ico : Real.pi / 4 ∈ Set.Ico (Real.pi / 4) (Real.pi / 2) :=
  ⟨le_rfl, by linarith [Real.pi_pos]⟩

/-- Positive Bruhat-step border-precedence witness on `Equiv.Perm (Fin 3)` at `α = π / 4`:
`Equiv.swap 0 1` precedes `Equiv.swap 0 1 * Equiv.swap 1 2`. -/
theorem borderPrecedes_finThree_step_witness :
    BorderPrecedes (Real.pi / 4) (Equiv.swap (0 : Fin 3) 1)
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) := by
  refine borderPrecedes_of_bruhatStep pi_div_four_mem_Ico ?_
  exact Equiv.Perm.bruhatStep_permCoxeterSystem_iff.mpr ⟨1, 2, by decide, by decide, rfl⟩

/-- Positive length-2 Bruhat-order witness on `Equiv.Perm (Fin 3)` at `α = π / 4`. -/
theorem borderPrecedes_finThree_bruhat_witness :
    BorderPrecedes (Real.pi / 4) (1 : Equiv.Perm (Fin 3))
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) := by
  have h1 : (permCoxeterSystem 3).BruhatLE (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1) :=
    (Equiv.Perm.bruhatStep_permCoxeterSystem_iff.mpr ⟨0, 1, by decide, by decide, by simp⟩).bruhatLE
  have h2 : (permCoxeterSystem 3).BruhatLE (Equiv.swap (0 : Fin 3) 1)
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) :=
    (Equiv.Perm.bruhatStep_permCoxeterSystem_iff.mpr ⟨1, 2, by decide, by decide, rfl⟩).bruhatLE
  exact borderPrecedes_of_bruhatLE pi_div_four_mem_Ico (h1.trans h2)

/-- Positive tile witness on `Equiv.Perm (Fin 3)` at `α = π / 4`. -/
theorem isTile_finThree_bruhat_witness :
    IsTile (Real.pi / 4) (1 : Equiv.Perm (Fin 3))
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) :=
  (isTile_iff ⟨by positivity, by linarith [Real.pi_pos]⟩ _ _).mpr
    borderPrecedes_finThree_bruhat_witness

/-- Negative Bruhat-incomparability witness on `Equiv.Perm (Fin 3)`:
`(0 1)` is not Bruhat-below `(1 2)`. -/
theorem not_bruhatLE_finThree_witness :
    ¬ (permCoxeterSystem 3).BruhatLE (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) :=
  (Equiv.Perm.bruhatLE_permCoxeterSystem_iff_wordTableauLe _ _).not.mpr
    Function.not_wordTableauLe_finThree_witness

/-- Negative border-precedence witness on `Equiv.Perm (Fin 3)` at `α = π / 4`:
`Equiv.swap 0 1` does not border-precede `Equiv.swap 1 2`. -/
theorem not_borderPrecedes_finThree_witness :
    ¬ BorderPrecedes (Real.pi / 4) (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) := fun h ↦ by
  have hα : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h0 : edgeAngle 3 (Real.pi / 4) 0 = Real.pi / 4 := by rw [edgeAngle_def]; split_ifs <;> simp
  have h1 : edgeAngle 3 (Real.pi / 4) 1 = Real.pi / 2 := by
    rw [edgeAngle_def]; split_ifs <;> [omega; (simp; ring)]
  have hv_u : borderVertex (Real.pi / 4) (Equiv.swap (0 : Fin 3) 1) 1 = (0, 1) := by
    have hz : ∀ x : ℝ × ℝ, (0, 0) + x = x := zero_add
    rw [borderVertex_def, angleBorderVertex_succ _ _ (by decide), angleBorderVertex_zero, hz]
    change angleVec (edgeAngle 3 (Real.pi / 4)) (Equiv.swap (0 : Fin 3) 1 0) = (0, 1)
    simp [angleVec_def, h1]
  have hv_v : borderVertex (Real.pi / 4) (Equiv.swap (1 : Fin 3) 2) 1 =
      (-(Real.sqrt 2 / 2), Real.sqrt 2 / 2) := by
    have hz : ∀ x : ℝ × ℝ, (0, 0) + x = x := zero_add
    rw [borderVertex_def, angleBorderVertex_succ _ _ (by decide), angleBorderVertex_zero, hz]
    change angleVec (edgeAngle 3 (Real.pi / 4)) (Equiv.swap (1 : Fin 3) 2 0) = _
    have hsw : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    rw [angleVec_def, hsw, h0, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hu_at_1 : horizCoord (Real.pi / 4) (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by
    simpa [hv_u] using horizCoord_vertex (n := 3) hα (Equiv.swap 0 1) (by decide) (m := 1)
      (by decide)
  have hmax : maxHeight 3 (Real.pi / 4) = Real.sqrt 2 + 1 := by
    have h2 : edgeAngle 3 (Real.pi / 4) 2 = 3 * Real.pi / 4 := by
      rw [edgeAngle_def]; split_ifs <;> [omega; (simp; ring)]
    rw [maxHeight_def, angleMaxHeight_def, Fin.sum_univ_three, h0, h1, h2, Real.sin_pi_div_four,
      Real.sin_pi_div_two, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
    ring
  have h1_mem : (1 : ℝ) ∈ Set.Icc 0 (maxHeight 3 (Real.pi / 4)) := by
    rw [hmax]; exact ⟨by norm_num, by linarith [Real.sqrt_nonneg 2]⟩
  have hle := (borderPrecedes_iff _ _ _).mp h 1 h1_mem
  have hv_mem : (Real.sqrt 2 / 2) ∈ Set.Icc 0 (maxHeight 3 (Real.pi / 4)) := by
    rw [hmax]; exact ⟨by positivity, by linarith [Real.sqrt_nonneg 2]⟩
  have hv_at_s :
      horizCoord (Real.pi / 4) (Equiv.swap (1 : Fin 3) 2) (Real.sqrt 2 / 2) =
        -(Real.sqrt 2 / 2) := by
    simpa [hv_v] using horizCoord_vertex (n := 3) hα (Equiv.swap 1 2) (by decide) (m := 1)
      (by decide)
  have hlip := abs_horizCoord_sub_horizCoord_le pi_div_four_mem_Ico (Equiv.swap (1 : Fin 3) 2)
    h1_mem hv_mem
  rw [hv_at_s] at hlip
  have hle2 := (abs_le.mp hlip).2
  have hbd : (0 : ℝ) ≤ horizCoord (Real.pi / 4) (Equiv.swap (1 : Fin 3) 2) 1 := by linarith
  have hneg : horizCoord (Real.pi / 4) (Equiv.swap (1 : Fin 3) 2) 1 ≤ 1 - Real.sqrt 2 := by
    have : |1 - Real.sqrt 2 / 2| = 1 - Real.sqrt 2 / 2 := by
      have : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      exact abs_of_nonneg (by linarith)
    linarith
  have hsq : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end Witnesses

end Elnitsky
