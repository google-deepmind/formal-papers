module

public import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanRimHook
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.HookLength.Erase
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Fun
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Path
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Skew

/-!
# Corner-Probability Bounds and Two-Step Supermultiplicativity

This module proves the hook-length corner-probability estimates and two-corner
supermultiplicativity bounds used in the unconditional proof of Roichman's symmetric-group
character ratio bound (`TauCeti.roichman_spechtChar_bound`).

## Main declarations

- `PaperLib.Roichman.standardCount_pos`, `PaperLib.Roichman.standardCount_mono`.
- `PaperLib.Roichman.cornerProb`, `PaperLib.Roichman.cornerProb_eq_prod_hookLength`.
- `PaperLib.Roichman.cornerProb_le_rect`, `PaperLib.Roichman.cornerProb_le_cornerProb_erase`.
- `PaperLib.Roichman.rimHookWeight_two_le_of_forall_cornerProb_le`.
-/

public section

open scoped BigOperators Nat

namespace PaperLib.Roichman

open YoungDiagram

/-! ### 1. Basic Positivity, Monotonicity, and Corner Probabilities -/

/-- Every Young diagram admits at least one standard Young tableau (`f^D > 0`). -/
theorem standardCount_pos (D : YoungDiagram) : 0 < TauCeti.standardCount D := by
  have h := TauCeti.standardCount_mul_prod_hookLength D
  have hfac : 0 < D.card ! := Nat.factorial_pos _
  exact Nat.pos_of_mul_pos_right (h.symm ▸ hfac)

/-- Monotonicity of `TauCeti.standardCount`: if `E ≤ D`, then `f^E ≤ f^D`. -/
theorem standardCount_mono {D E : YoungDiagram} (hle : E ≤ D) :
    TauCeti.standardCount E ≤ TauCeti.standardCount D := by
  have hcard : E.card ≤ D.card := Finset.card_le_card (show E.cells ⊆ D.cells from hle)
  have hbr := standardCount_eq_sum_skewSYT_mul (D.card - E.card) D (Nat.sub_le _ _)
  have hmem : E ∈ subdiagramsOfSub D (D.card - E.card) :=
    mem_subdiagramsOfSub.mpr ⟨hle, by omega⟩
  rw [hbr]
  calc
    TauCeti.standardCount E
      ≤ Fintype.card (TauCeti.SkewStandardYoungTableau E D) * TauCeti.standardCount E :=
        Nat.le_mul_of_pos_left _ (card_skewSYT_pos hle)
    _ ≤ ∑ F ∈ subdiagramsOfSub D (D.card - E.card),
          Fintype.card (TauCeti.SkewStandardYoungTableau F D) * TauCeti.standardCount F :=
        Finset.single_le_sum
          (f := fun F => Fintype.card (TauCeti.SkewStandardYoungTableau F D) *
            TauCeti.standardCount F)
          (fun _ _ => Nat.zero_le _) hmem

/-- The Plancherel corner transition probability $p_c(D) = f^{D \setminus \{c\}} / f^D$. -/
noncomputable def cornerProb (D : YoungDiagram) (c : ℕ × ℕ) : ℝ :=
  (TauCeti.standardCount (D.erase c) : ℝ) / (TauCeti.standardCount D : ℝ)

/-- Unfolding formula for `PaperLib.Roichman.cornerProb`. -/
theorem cornerProb_def (D : YoungDiagram) (c : ℕ × ℕ) :
    cornerProb D c = (TauCeti.standardCount (D.erase c) : ℝ) / (TauCeti.standardCount D : ℝ) := by
  unfold cornerProb
  rfl

/-- Corner probabilities are nonnegative. -/
theorem cornerProb_nonneg (D : YoungDiagram) (c : ℕ × ℕ) : 0 ≤ cornerProb D c := by
  unfold cornerProb
  positivity

/-- Transposition preserves `cornerProb`. -/
theorem cornerProb_transpose (D : YoungDiagram) (c : ℕ × ℕ) :
    cornerProb D.transpose c.swap = cornerProb D c := by
  unfold cornerProb
  have her : D.transpose.erase c.swap = (D.erase c).transpose := by
    ext ⟨i, j⟩
    simp [mem_transpose, mem_erase]
  rw [her, TauCeti.standardCount_transpose, TauCeti.standardCount_transpose]

/-- For a nonempty diagram `D`, corner probabilities sum to `1`. -/
theorem sum_cornerProb_eq_one {D : YoungDiagram} (hD : 0 < D.card) :
    ∑ c ∈ D.corners, cornerProb D c = 1 := by
  have hpos : (0 : ℝ) < (TauCeti.standardCount D : ℝ) :=
    Nat.cast_pos.mpr (standardCount_pos D)
  simp only [cornerProb, ← Finset.sum_div, ← Nat.cast_sum]
  rw [← TauCeti.standardCount_eq_sum_corners hD, div_self hpos.ne']

/-- Every corner probability is at most `1`. -/
theorem cornerProb_le_one {D : YoungDiagram} {c : ℕ × ℕ} (_hc : D.IsCorner c) :
    cornerProb D c ≤ 1 := by
  unfold cornerProb
  have hpos : (0 : ℝ) < (TauCeti.standardCount D : ℝ) :=
    Nat.cast_pos.mpr (standardCount_pos D)
  rw [div_le_one hpos]
  exact_mod_cast standardCount_mono (erase_le D c)

/-- Every corner `c = (r, s)` has the entire rectangle `[0..r] × [0..s]` inside `D`,
so `(r + 1) * (s + 1) ≤ D.card`. -/
theorem rect_card_le_of_mem {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) :
    (c.1 + 1) * (c.2 + 1) ≤ D.card := by
  let R : Finset (ℕ × ℕ) := Finset.range (c.1 + 1) ×ˢ Finset.range (c.2 + 1)
  have hsub : R ⊆ D.cells := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
    exact D.up_left_mem (by omega) (by omega) hc
  have hcard := Finset.card_le_card hsub
  simpa [R, Finset.card_product] using hcard

/-! ### 2. Hook-Length Product Formula and Telescoping Bounds -/

/-- Exact hook-length product formula for `cornerProb D c` when `c` is a corner of `D`. -/
theorem cornerProb_eq_prod_hookLength {D : YoungDiagram} {c : ℕ × ℕ} (hc : D.IsCorner c) :
    cornerProb D c =
      (1 / (D.card : ℝ)) *
        (∏ j ∈ Finset.range c.2,
          (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1)) *
        (∏ i ∈ Finset.range c.1,
          (D.hookLength (i, c.2) : ℝ) / ((D.hookLength (i, c.2) : ℝ) - 1)) := by
  have hD_pos : 0 < D.card := Finset.card_pos.mpr ⟨c, hc.mem⟩
  have hcard_er : (D.erase c).card + 1 = D.card := hc.card_erase
  have hfac : (D.card ! : ℝ) = (D.card : ℝ) * ((D.erase c).card ! : ℝ) := by
    have : D.card ! = D.card * (D.erase c).card ! := by
      rw [← hcard_er, Nat.factorial_succ]
    exact_mod_cast this
  have hHL_D : (TauCeti.standardCount D : ℝ) * ∏ d ∈ D.cells, (D.hookLength d : ℝ) =
      (D.card ! : ℝ) := by
    exact_mod_cast TauCeti.standardCount_mul_prod_hookLength D
  have hHL_E : (TauCeti.standardCount (D.erase c) : ℝ) *
      ∏ d ∈ (D.erase c).cells, ((D.erase c).hookLength d : ℝ) = ((D.erase c).card ! : ℝ) := by
    exact_mod_cast TauCeti.standardCount_mul_prod_hookLength (D.erase c)
  have hprod_D_pos : (0 : ℝ) < ∏ d ∈ D.cells, (D.hookLength d : ℝ) :=
    Finset.prod_pos fun d _ => Nat.cast_pos.mpr (hookLength_pos D d)
  have hprod_E_pos : (0 : ℝ) < ∏ d ∈ (D.erase c).cells, ((D.erase c).hookLength d : ℝ) :=
    Finset.prod_pos fun d _ => Nat.cast_pos.mpr (hookLength_pos (D.erase c) d)
  have hhook_c : D.hookLength c = 1 := by
    rw [hookLength_def, armLength_def, legLength_def, hc.rowLen_eq_snd_add_one,
      hc.colLen_eq_fst_add_one]
    omega
  have hrow_ge2 : ∀ j < c.2, 2 ≤ D.hookLength (c.1, j) := fun j hj => by
    rw [hookLength_def, armLength_def, hc.rowLen_eq_snd_add_one]
    omega
  have hcol_ge2 : ∀ i < c.1, 2 ≤ D.hookLength (i, c.2) := fun i hi => by
    rw [hookLength_def, legLength_def, hc.colLen_eq_fst_add_one]
    omega
  -- Express ratio of hook products over `D.cells.erase c`
  have hratio :
      (∏ d ∈ D.cells, (D.hookLength d : ℝ)) /
          (∏ d ∈ (D.erase c).cells, ((D.erase c).hookLength d : ℝ)) =
        (∏ j ∈ Finset.range c.2,
          (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1)) *
        (∏ i ∈ Finset.range c.1,
          (D.hookLength (i, c.2) : ℝ) / ((D.hookLength (i, c.2) : ℝ) - 1)) := by
    have hD_split : ∏ d ∈ D.cells, (D.hookLength d : ℝ) =
        ∏ d ∈ D.cells.erase c, (D.hookLength d : ℝ) := by
      rw [← Finset.mul_prod_erase D.cells _ hc.mem, hhook_c, Nat.cast_one, one_mul]
    have hE_eq : ∏ d ∈ (D.erase c).cells, ((D.erase c).hookLength d : ℝ) =
        ∏ d ∈ D.cells.erase c,
          if d.1 = c.1 ∨ d.2 = c.2 then ((D.hookLength d : ℝ) - 1) else (D.hookLength d : ℝ) := by
      have hnat := hc.prod_hookLength_erase
      have hcast : (∏ d ∈ (D.erase c).cells, ((D.erase c).hookLength d : ℝ)) =
          ∏ d ∈ D.cells.erase c,
            ((if d.1 = c.1 ∨ d.2 = c.2 then D.hookLength d - 1 else D.hookLength d : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [hcast]
      refine Finset.prod_congr rfl fun d _ => ?_
      split_ifs with hrc
      · have hpos : 1 ≤ D.hookLength d := hookLength_pos D d
        rw [Nat.cast_sub hpos, Nat.cast_one]
      · rfl
    rw [hD_split, hE_eq, ← Finset.prod_div_distrib]
    -- Factors outside row `c.1` and col `c.2` are `1`
    let S_row : Finset (ℕ × ℕ) := (Finset.range c.2).image fun j => (c.1, j)
    let S_col : Finset (ℕ × ℕ) := (Finset.range c.1).image fun i => (i, c.2)
    have hdisj : Disjoint S_row S_col := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [S_row, S_col, Finset.mem_image, Finset.mem_range] at hd1 hd2
      rcases hd1 with ⟨j, hj, rfl⟩
      rcases hd2 with ⟨i, hi, heq⟩
      have := congrArg Prod.snd heq
      omega
    have hsub : S_row ∪ S_col ⊆ D.cells.erase c := by
      intro d hd
      rw [Finset.mem_union] at hd
      rcases hd with hd | hd
      · simp only [S_row, Finset.mem_image, Finset.mem_range] at hd
        rcases hd with ⟨j, hj, rfl⟩
        exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.snd h; omega,
          D.up_left_mem le_rfl hj.le hc.mem⟩
      · simp only [S_col, Finset.mem_image, Finset.mem_range] at hd
        rcases hd with ⟨i, hi, rfl⟩
        exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; omega,
          D.up_left_mem hi.le le_rfl hc.mem⟩
    have hone : ∀ d ∈ D.cells.erase c, d ∉ S_row ∪ S_col →
        (D.hookLength d : ℝ) /
          (if d.1 = c.1 ∨ d.2 = c.2 then (D.hookLength d : ℝ) - 1 else (D.hookLength d : ℝ)) =
          1 := by
      intro d hd hnot
      have hne : d ≠ c := Finset.ne_of_mem_erase hd
      have hdD : d ∈ D := Finset.mem_of_mem_erase hd
      have hnot_rc : ¬ (d.1 = c.1 ∨ d.2 = c.2) := by
        rintro (hr | hcol)
        · have hj : d.2 < c.2 := by
            have := mem_iff_lt_rowLen.mp hdD
            rw [hr, hc.rowLen_eq_snd_add_one] at this
            have : d.2 ≠ c.2 := fun h => hne (Prod.ext hr h)
            omega
          exact hnot (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨d.2, Finset.mem_range.mpr hj, Prod.ext hr.symm rfl⟩))
        · have hi : d.1 < c.1 := by
            have := mem_iff_lt_colLen.mp hdD
            rw [hcol, hc.colLen_eq_fst_add_one] at this
            have : d.1 ≠ c.1 := fun h => hne (Prod.ext h hcol)
            omega
          exact hnot (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨d.1, Finset.mem_range.mpr hi, Prod.ext rfl hcol.symm⟩))
      rw [ite_eq_right hnot_rc]
      have hpos : (D.hookLength d : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (hookLength_pos D d)).ne'
      exact div_self hpos
    rw [← Finset.prod_subset hsub hone, Finset.prod_union hdisj]
    congr 1
    · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [ite_eq_left (Or.inl rfl)]
    · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ite_eq_left (Or.inr rfl)]
  -- Combine `hHL_D`, `hHL_E`, `hfac`, and `hratio`
  have hD_ne : (D.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD_pos).ne'
  have hfD_ne : (TauCeti.standardCount D : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (standardCount_pos D)).ne'
  unfold cornerProb
  rw [mul_assoc, ← hratio]
  have h1 : (TauCeti.standardCount (D.erase c) : ℝ) =
      ((D.erase c).card ! : ℝ) / ∏ d ∈ (D.erase c).cells, ((D.erase c).hookLength d : ℝ) :=
    eq_div_of_mul_eq hprod_E_pos.ne' hHL_E
  have h2 : (TauCeti.standardCount D : ℝ) =
      (D.card ! : ℝ) / ∏ d ∈ D.cells, (D.hookLength d : ℝ) :=
    eq_div_of_mul_eq hprod_D_pos.ne' hHL_D
  rw [h1, h2, hfac]
  have hEfac_ne : ((D.erase c).card ! : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  field_simp [hprod_D_pos.ne', hprod_E_pos.ne', hD_ne, hEfac_ne]

/-- Pointwise comparison of `x / (x - 1)` on integers `≥ 2`. -/
private theorem div_sub_one_le_div_sub_one {a b : ℕ} (hb : 2 ≤ b) (hle : b ≤ a) :
    (a : ℝ) / ((a : ℝ) - 1) ≤ (b : ℝ) / ((b : ℝ) - 1) := by
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hb.trans hle
    linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  rw [div_le_div_iff₀ ha1 hb1]
  have hab : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
  nlinarith

/-- Product comparison for `∏ a_j / (a_j - 1)`. -/
private theorem prod_div_sub_one_le {m : ℕ} {a b : ℕ → ℕ}
    (hb : ∀ j < m, 2 ≤ b j) (hle : ∀ j < m, b j ≤ a j) :
    ∏ j ∈ Finset.range m, (a j : ℝ) / ((a j : ℝ) - 1) ≤
      ∏ j ∈ Finset.range m, (b j : ℝ) / ((b j : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hih := ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))
      (fun j hj => hle j (Nat.lt_succ_of_lt hj))
    have hstep := div_sub_one_le_div_sub_one (hb m (Nat.lt_succ_self m))
      (hle m (Nat.lt_succ_self m))
    have ha_nn : (0 : ℝ) ≤ (a m : ℝ) / ((a m : ℝ) - 1) := by
      have h2 : (2 : ℝ) ≤ (a m : ℝ) := by
        exact_mod_cast (hb m (Nat.lt_succ_self m)).trans (hle m (Nat.lt_succ_self m))
      have h1 : (0 : ℝ) < (a m : ℝ) - 1 := by linarith
      positivity
    have hb_nn : 0 ≤ ∏ j ∈ Finset.range m, (b j : ℝ) / ((b j : ℝ) - 1) :=
      Finset.prod_nonneg fun j hj => by
        have h2 : (2 : ℝ) ≤ (b j : ℝ) := by
          exact_mod_cast hb j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
        have h1 : (0 : ℝ) < (b j : ℝ) - 1 := by linarith
        positivity
    exact mul_le_mul hih hstep ha_nn hb_nn

/-- Telescoping product `∏_{j < m} (j + k + 1) / (j + k) = (m + k) / k`. -/
private theorem prod_shift_div (m k : ℕ) (hk : 1 ≤ k) :
    ∏ j ∈ Finset.range m, ((j + k + 1 : ℕ) : ℝ) / ((j + k : ℕ) : ℝ) =
      ((m + k : ℕ) : ℝ) / (k : ℝ) := by
  induction m with
  | zero =>
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    simp [div_self hk0]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hmk0 : ((m + k : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    have hcast : ((m + 1 + k : ℕ) : ℝ) = ((m + k + 1 : ℕ) : ℝ) := by
      congr 1; omega
    rw [hcast]
    field_simp [hmk0, hk0]

/-- Reversed telescoping product
`∏_{j < m} ((m - 1 - j) + k + 1) / ((m - 1 - j) + k) = (m + k) / k`. -/
private theorem prod_rev_shift_div (m k : ℕ) (hk : 1 ≤ k) :
    ∏ j ∈ Finset.range m,
        (((m - 1 - j) + k + 1 : ℕ) : ℝ) / ((((m - 1 - j) + k + 1 : ℕ) : ℝ) - 1) =
      ((m + k : ℕ) : ℝ) / (k : ℝ) := by
  have h1 : ∏ j ∈ Finset.range m,
        (((m - 1 - j) + k + 1 : ℕ) : ℝ) / ((((m - 1 - j) + k + 1 : ℕ) : ℝ) - 1) =
      ∏ j ∈ Finset.range m, ((j + k + 1 : ℕ) : ℝ) / ((j + k : ℕ) : ℝ) := by
    refine Finset.prod_nbij (fun j => m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      dsimp only at h
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨m - 1 - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only
      omega
    · intro j _
      push_cast
      ring
  rw [h1, prod_shift_div m k hk]

/-- Standard row-hook product bound at a corner `c`: `∏_{j < c.2} h/(h-1) ≤ c.2 + 1`. -/
theorem prod_row_hookLength_le {D : YoungDiagram} {c : ℕ × ℕ} (hc : D.IsCorner c) :
    ∏ j ∈ Finset.range c.2, (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1) ≤
      (c.2 + 1 : ℝ) := by
  have hle : ∀ j < c.2, (c.2 - 1 - j) + 1 + 1 ≤ D.hookLength (c.1, j) := fun j hj => by
    rw [hookLength_def, armLength_def, hc.rowLen_eq_snd_add_one]
    omega
  calc
    ∏ j ∈ Finset.range c.2, (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1)
      ≤ ∏ j ∈ Finset.range c.2,
          (((c.2 - 1 - j) + 1 + 1 : ℕ) : ℝ) / ((((c.2 - 1 - j) + 1 + 1 : ℕ) : ℝ) - 1) :=
        prod_div_sub_one_le (fun _ _ => by omega) hle
    _ = ((c.2 + 1 : ℕ) : ℝ) / (1 : ℝ) := by simpa using prod_rev_shift_div c.2 1 le_rfl
    _ = (c.2 + 1 : ℝ) := by push_cast; ring

/-- Standard column-hook product bound at a corner `c`: `∏_{i < c.1} h/(h-1) ≤ c.1 + 1`. -/
theorem prod_col_hookLength_le {D : YoungDiagram} {c : ℕ × ℕ} (hc : D.IsCorner c) :
    ∏ i ∈ Finset.range c.1, (D.hookLength (i, c.2) : ℝ) / ((D.hookLength (i, c.2) : ℝ) - 1) ≤
      (c.1 + 1 : ℝ) := by
  have hle : ∀ i < c.1, (c.1 - 1 - i) + 1 + 1 ≤ D.hookLength (i, c.2) := fun i hi => by
    rw [hookLength_def, legLength_def, hc.colLen_eq_fst_add_one]
    omega
  calc
    ∏ i ∈ Finset.range c.1, (D.hookLength (i, c.2) : ℝ) / ((D.hookLength (i, c.2) : ℝ) - 1)
      ≤ ∏ i ∈ Finset.range c.1,
          (((c.1 - 1 - i) + 1 + 1 : ℕ) : ℝ) / ((((c.1 - 1 - i) + 1 + 1 : ℕ) : ℝ) - 1) :=
        prod_div_sub_one_le (fun _ _ => by omega) hle
    _ = ((c.1 + 1 : ℕ) : ℝ) / (1 : ℝ) := by simpa using prod_rev_shift_div c.1 1 le_rfl
    _ = (c.1 + 1 : ℝ) := by push_cast; ring

/-- **Rectangle upper bound** on corner probability:
`cornerProb D (r, s) ≤ (r + 1) * (s + 1) / D.card`. -/
theorem cornerProb_le_rect {D : YoungDiagram} {c : ℕ × ℕ} (hc : D.IsCorner c) :
    cornerProb D c ≤ ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ)) / (D.card : ℝ) := by
  rw [cornerProb_eq_prod_hookLength hc]
  have hrow_nn : 0 ≤ ∏ j ∈ Finset.range c.2,
      (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1) :=
    Finset.prod_nonneg fun j hj => by
      have h2 : 2 ≤ D.hookLength (c.1, j) := by
        rw [hookLength_def, armLength_def, hc.rowLen_eq_snd_add_one]
        have := Finset.mem_range.mp hj; omega
      have h2' : (2 : ℝ) ≤ (D.hookLength (c.1, j) : ℝ) := by exact_mod_cast h2
      have h1 : (0 : ℝ) < (D.hookLength (c.1, j) : ℝ) - 1 := by linarith
      positivity
  have hcol_nn : 0 ≤ ∏ i ∈ Finset.range c.1,
      (D.hookLength (i, c.2) : ℝ) / ((D.hookLength (i, c.2) : ℝ) - 1) :=
    Finset.prod_nonneg fun i hi => by
      have h2 : 2 ≤ D.hookLength (i, c.2) := by
        rw [hookLength_def, legLength_def, hc.colLen_eq_fst_add_one]
        have := Finset.mem_range.mp hi; omega
      have h2' : (2 : ℝ) ≤ (D.hookLength (i, c.2) : ℝ) := by exact_mod_cast h2
      have h1 : (0 : ℝ) < (D.hookLength (i, c.2) : ℝ) - 1 := by linarith
      positivity
  have h1 : (∏ j ∈ Finset.range c.2,
        (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1)) *
      (∏ i ∈ Finset.range c.1,
        (D.hookLength (i, c.2) : ℝ) / ((D.hookLength (i, c.2) : ℝ) - 1)) ≤
      (c.2 + 1 : ℝ) * (c.1 + 1 : ℝ) :=
    mul_le_mul (prod_row_hookLength_le hc) (prod_col_hookLength_le hc) hcol_nn (by positivity)
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c, hc.mem⟩)
  calc
    (1 / (D.card : ℝ)) *
        (∏ j ∈ Finset.range c.2,
          (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1)) *
        (∏ i ∈ Finset.range c.1,
          (D.hookLength (i, c.2) : ℝ) / ((D.hookLength (i, c.2) : ℝ) - 1))
      = (1 / (D.card : ℝ)) *
          ((∏ j ∈ Finset.range c.2,
              (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1)) *
            (∏ i ∈ Finset.range c.1,
              (D.hookLength (i, c.2) : ℝ) / ((D.hookLength (i, c.2) : ℝ) - 1))) := by ring
    _ ≤ (1 / (D.card : ℝ)) * ((c.2 + 1 : ℝ) * (c.1 + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((c.1 + 1 : ℝ) * (c.2 + 1 : ℝ)) / (D.card : ℝ) := by ring

/-- Missing-hook-2 bound for a row product: if `legLength (c.1, j) ≥ 1` for all `j < c.2`,
then `∏_{j < c.2} h/(h-1) ≤ (c.2 + 2) / 2`. -/
theorem prod_row_hookLength_le_of_missing_two {D : YoungDiagram} {c : ℕ × ℕ}
    (hc : D.IsCorner c) (hleg : ∀ j < c.2, 1 ≤ D.legLength (c.1, j)) :
    ∏ j ∈ Finset.range c.2, (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1) ≤
      ((c.2 + 2 : ℝ) / 2) := by
  have hle : ∀ j < c.2, (c.2 - 1 - j) + 2 + 1 ≤ D.hookLength (c.1, j) := fun j hj => by
    have := hleg j hj
    rw [hookLength_def, armLength_def, hc.rowLen_eq_snd_add_one]
    omega
  calc
    ∏ j ∈ Finset.range c.2, (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1)
      ≤ ∏ j ∈ Finset.range c.2,
          (((c.2 - 1 - j) + 2 + 1 : ℕ) : ℝ) / ((((c.2 - 1 - j) + 2 + 1 : ℕ) : ℝ) - 1) :=
        prod_div_sub_one_le (fun _ _ => by omega) hle
    _ = ((c.2 + 2 : ℕ) : ℝ) / (2 : ℝ) := by simpa using prod_rev_shift_div c.2 2 (by omega)
    _ = (c.2 + 2 : ℝ) / 2 := by push_cast; ring

/-- Missing-hook-3 bound for a row product: if `1 ≤ c.2` and `legLength (c.1, j) ≥ 1` for all
`j < c.2 - 1`, then `∏_{j < c.2} h/(h-1) ≤ 2 * (c.2 + 2) / 3`. -/
theorem prod_row_hookLength_le_of_missing_three {D : YoungDiagram} {c : ℕ × ℕ}
    (hc : D.IsCorner c) (hc2 : 1 ≤ c.2) (hleg : ∀ j < c.2 - 1, 1 ≤ D.legLength (c.1, j)) :
    ∏ j ∈ Finset.range c.2, (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1) ≤
      2 * (c.2 + 2 : ℝ) / 3 := by
  have hsplit : c.2 = (c.2 - 1) + 1 := by omega
  have hlast : (D.hookLength (c.1, c.2 - 1) : ℝ) / ((D.hookLength (c.1, c.2 - 1) : ℝ) - 1) ≤ 2 := by
    have h2 : 2 ≤ D.hookLength (c.1, c.2 - 1) := by
      rw [hookLength_def, armLength_def, hc.rowLen_eq_snd_add_one]; omega
    have := div_sub_one_le_div_sub_one (a := D.hookLength (c.1, c.2 - 1)) (b := 2) le_rfl h2
    norm_num at this
    exact this
  have hle : ∀ j < c.2 - 1, ((c.2 - 1) - 1 - j) + 3 + 1 ≤ D.hookLength (c.1, j) := fun j hj => by
    have := hleg j hj
    rw [hookLength_def, armLength_def, hc.rowLen_eq_snd_add_one]
    omega
  have hprefix : ∏ j ∈ Finset.range (c.2 - 1),
        (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1) ≤
      (c.2 + 2 : ℝ) / 3 := by
    calc
      ∏ j ∈ Finset.range (c.2 - 1),
          (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1)
        ≤ ∏ j ∈ Finset.range (c.2 - 1),
            ((((c.2 - 1) - 1 - j) + 3 + 1 : ℕ) : ℝ) /
              (((((c.2 - 1) - 1 - j) + 3 + 1 : ℕ) : ℝ) - 1) :=
          prod_div_sub_one_le (fun _ _ => by omega) hle
      _ = (((c.2 - 1) + 3 : ℕ) : ℝ) / (3 : ℝ) := by
          simpa using prod_rev_shift_div (c.2 - 1) 3 (by omega)
      _ = (c.2 + 2 : ℝ) / 3 := by
          have : (c.2 - 1) + 3 = c.2 + 2 := by omega
          rw [this]; push_cast; ring
  have hlast_nn : 0 ≤ (D.hookLength (c.1, c.2 - 1) : ℝ) /
      ((D.hookLength (c.1, c.2 - 1) : ℝ) - 1) := by
    have h2 : (2 : ℝ) ≤ (D.hookLength (c.1, c.2 - 1) : ℝ) := by
      exact_mod_cast (show 2 ≤ D.hookLength (c.1, c.2 - 1) by
        rw [hookLength_def, armLength_def, hc.rowLen_eq_snd_add_one]; omega)
    have h1 : (0 : ℝ) < (D.hookLength (c.1, c.2 - 1) : ℝ) - 1 := by linarith
    positivity
  conv_lhs => rw [hsplit]
  rw [Finset.prod_range_succ]
  calc
    (∏ j ∈ Finset.range (c.2 - 1),
        (D.hookLength (c.1, j) : ℝ) / ((D.hookLength (c.1, j) : ℝ) - 1)) *
      ((D.hookLength (c.1, c.2 - 1) : ℝ) / ((D.hookLength (c.1, c.2 - 1) : ℝ) - 1))
      ≤ ((c.2 + 2 : ℝ) / 3) * 2 :=
        mul_le_mul hprefix hlast hlast_nn (by positivity)
    _ = 2 * (c.2 + 2 : ℝ) / 3 := by ring

/-- Missing-hooks-2-and-3 bound for a column product: if `armLength (i, c.2) ≥ 2` for all
`i < c.1`, then `∏_{i < c.1} h/(h-1) ≤ (c.1 + 3) / 3`. -/
theorem prod_col_hookLength_le_of_missing_two_three {D : YoungDiagram} {c : ℕ × ℕ}
    (hc : D.IsCorner c) (harm : ∀ i < c.1, 2 ≤ D.armLength (i, c.2)) :
    ∏ i ∈ Finset.range c.1, (D.hookLength (i, c.2) : ℝ) / ((D.hookLength (i, c.2) : ℝ) - 1) ≤
      (c.1 + 3 : ℝ) / 3 := by
  have hle : ∀ i < c.1, (c.1 - 1 - i) + 3 + 1 ≤ D.hookLength (i, c.2) := fun i hi => by
    have := harm i hi
    rw [hookLength_def, legLength_def, hc.colLen_eq_fst_add_one]
    omega
  calc
    ∏ i ∈ Finset.range c.1, (D.hookLength (i, c.2) : ℝ) / ((D.hookLength (i, c.2) : ℝ) - 1)
      ≤ ∏ i ∈ Finset.range c.1,
          (((c.1 - 1 - i) + 3 + 1 : ℕ) : ℝ) / ((((c.1 - 1 - i) + 3 + 1 : ℕ) : ℝ) - 1) :=
        prod_div_sub_one_le (fun _ _ => by omega) hle
    _ = ((c.1 + 3 : ℕ) : ℝ) / (3 : ℝ) := by simpa using prod_rev_shift_div c.1 3 (by omega)
    _ = (c.1 + 3 : ℝ) / 3 := by push_cast; ring

/-! ### 3. Two-Corner Supermultiplicativity and `R(D; [2]) ≤ max_C p_C` -/

/-- Two distinct corners of `D` have distinct rows and distinct columns. -/
private theorem isCorner_ne_row_col {D : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (hc₁ : D.IsCorner c₁) (hc₂ : D.IsCorner c₂) (hne : c₁ ≠ c₂) :
    c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 := by
  constructor
  · intro hr
    have h1 := hc₁.rowLen_eq_snd_add_one
    have h2 := hc₂.rowLen_eq_snd_add_one
    rw [hr] at h1
    exact hne (Prod.ext hr (by omega))
  · intro hc
    have h1 := hc₁.colLen_eq_fst_add_one
    have h2 := hc₂.colLen_eq_fst_add_one
    rw [hc] at h1
    exact hne (Prod.ext (by omega) hc)

/-- Erasing one corner `c₁` preserves any other corner `c₂ ≠ c₁`. -/
theorem isCorner_erase_of_ne {D : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (hc₁ : D.IsCorner c₁) (hc₂ : D.IsCorner c₂) (hne : c₁ ≠ c₂) :
    (D.erase c₁).IsCorner c₂ := by
  rw [isCorner_def]
  refine ⟨hc₁.mem_erase_iff.mpr ⟨hc₂.mem, hne.symm⟩,
    fun hr => hc₂.right_notMem (mem_of_mem_erase hr),
    fun hb => hc₂.below_notMem (mem_of_mem_erase hb)⟩

/-- **Two-corner monotonicity**: erasing a distinct corner `c₁` can only increase the corner
probability of another corner `c₂`: `cornerProb D c₂ ≤ cornerProb (D.erase c₁) c₂`. -/
theorem cornerProb_le_cornerProb_erase {D : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (hc₁ : D.IsCorner c₁) (hc₂ : D.IsCorner c₂) (hne : c₁ ≠ c₂) :
    cornerProb D c₂ ≤ cornerProb (D.erase c₁) c₂ := by
  have hc₂' : (D.erase c₁).IsCorner c₂ := isCorner_erase_of_ne hc₁ hc₂ hne
  have hrc := isCorner_ne_row_col hc₁ hc₂ hne
  rw [cornerProb_eq_prod_hookLength hc₂, cornerProb_eq_prod_hookLength hc₂']
  have hcard_er : (D.erase c₁).card + 1 = D.card := hc₁.card_erase
  have hE_pos : 0 < (D.erase c₁).card := Finset.card_pos.mpr ⟨c₂, hc₂'.mem⟩
  have hinv_le : 1 / (D.card : ℝ) ≤ 1 / ((D.erase c₁).card : ℝ) := by
    have h1 : (0 : ℝ) < ((D.erase c₁).card : ℝ) := Nat.cast_pos.mpr hE_pos
    have h2 : ((D.erase c₁).card : ℝ) ≤ (D.card : ℝ) := by
      exact_mod_cast (by omega : (D.erase c₁).card ≤ D.card)
    exact one_div_le_one_div_of_le h1 h2
  have hrow_le :
      ∏ j ∈ Finset.range c₂.2,
          (D.hookLength (c₂.1, j) : ℝ) / ((D.hookLength (c₂.1, j) : ℝ) - 1) ≤
        ∏ j ∈ Finset.range c₂.2,
          ((D.erase c₁).hookLength (c₂.1, j) : ℝ) /
            (((D.erase c₁).hookLength (c₂.1, j) : ℝ) - 1) := by
    refine prod_div_sub_one_le (fun j hj => ?_) (fun j hj => ?_)
    · rw [hookLength_def, armLength_def, hc₂'.rowLen_eq_snd_add_one]; omega
    · have hmem : (c₂.1, j) ∈ D.erase c₁ := (D.erase c₁).up_left_mem le_rfl hj.le hc₂'.mem
      rw [hc₁.hookLength_erase hmem]
      split_ifs <;> omega
  have hcol_le :
      ∏ i ∈ Finset.range c₂.1,
          (D.hookLength (i, c₂.2) : ℝ) / ((D.hookLength (i, c₂.2) : ℝ) - 1) ≤
        ∏ i ∈ Finset.range c₂.1,
          ((D.erase c₁).hookLength (i, c₂.2) : ℝ) /
            (((D.erase c₁).hookLength (i, c₂.2) : ℝ) - 1) := by
    refine prod_div_sub_one_le (fun i hi => ?_) (fun i hi => ?_)
    · rw [hookLength_def, legLength_def, hc₂'.colLen_eq_fst_add_one]; omega
    · have hmem : (i, c₂.2) ∈ D.erase c₁ := (D.erase c₁).up_left_mem hi.le le_rfl hc₂'.mem
      rw [hc₁.hookLength_erase hmem]
      split_ifs <;> omega
  have hrow_nn : 0 ≤ ∏ j ∈ Finset.range c₂.2,
      (D.hookLength (c₂.1, j) : ℝ) / ((D.hookLength (c₂.1, j) : ℝ) - 1) :=
    Finset.prod_nonneg fun j hj => by
      have h2 : (2 : ℝ) ≤ (D.hookLength (c₂.1, j) : ℝ) := by
        exact_mod_cast (show 2 ≤ D.hookLength (c₂.1, j) by
          rw [hookLength_def, armLength_def, hc₂.rowLen_eq_snd_add_one]
          have := Finset.mem_range.mp hj; omega)
      have h1 : (0 : ℝ) < (D.hookLength (c₂.1, j) : ℝ) - 1 := by linarith
      positivity
  have hcol_nn : 0 ≤ ∏ i ∈ Finset.range c₂.1,
      (D.hookLength (i, c₂.2) : ℝ) / ((D.hookLength (i, c₂.2) : ℝ) - 1) :=
    Finset.prod_nonneg fun i hi => by
      have h2 : (2 : ℝ) ≤ (D.hookLength (i, c₂.2) : ℝ) := by
        exact_mod_cast (show 2 ≤ D.hookLength (i, c₂.2) by
          rw [hookLength_def, legLength_def, hc₂.colLen_eq_fst_add_one]
          have := Finset.mem_range.mp hi; omega)
      have h1 : (0 : ℝ) < (D.hookLength (i, c₂.2) : ℝ) - 1 := by linarith
      positivity
  exact mul_le_mul (mul_le_mul hinv_le hrow_le hrow_nn (by positivity)) hcol_le hcol_nn
    (mul_nonneg (by positivity) (hrow_nn.trans hrow_le))

/-- A corner `c₂` of `D.erase c₁` that is not a corner of `D` must be immediately left of or
immediately above `c₁`, and `(D.erase c₁).erase c₂` is a size-`2` rim-hook removal of `D`. -/
theorem isRimHook_erase_erase_of_not_isCorner {D : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (hc₁ : D.IsCorner c₁) (hc₂ : (D.erase c₁).IsCorner c₂) (hnot : ¬ D.IsCorner c₂) :
    ((c₂ = (c₁.1, c₁.2 - 1) ∧ 1 ≤ c₁.2) ∨ (c₂ = (c₁.1 - 1, c₁.2) ∧ 1 ≤ c₁.1)) ∧
      ((D.erase c₁).erase c₂) ∈ rimHookRemovals D 2 := by
  have hc₂D : c₂ ∈ D := mem_of_mem_erase hc₂.mem
  have hne : c₂ ≠ c₁ := (hc₁.mem_erase_iff.mp hc₂.mem).2
  have hadj : (c₂ = (c₁.1, c₁.2 - 1) ∧ 1 ≤ c₁.2) ∨ (c₂ = (c₁.1 - 1, c₁.2) ∧ 1 ≤ c₁.1) := by
    by_contra hcon
    push Not at hcon
    apply hnot
    rw [isCorner_def]
    refine ⟨hc₂D, fun hr => ?_, fun hb => ?_⟩
    · have hr_eq : (c₂.1, c₂.2 + 1) = c₁ := by
        by_contra hne'
        exact hc₂.right_notMem (hc₁.mem_erase_iff.mpr ⟨hr, hne'⟩)
      have h1 : c₂.1 = c₁.1 := by simpa using congrArg Prod.fst hr_eq
      have h2 : c₂.2 + 1 = c₁.2 := by simpa using congrArg Prod.snd hr_eq
      have := hcon.1 (Prod.ext h1 (by omega))
      omega
    · have hb_eq : (c₂.1 + 1, c₂.2) = c₁ := by
        by_contra hne'
        exact hc₂.below_notMem (hc₁.mem_erase_iff.mpr ⟨hb, hne'⟩)
      have h1 : c₂.1 + 1 = c₁.1 := by simpa using congrArg Prod.fst hb_eq
      have h2 : c₂.2 = c₁.2 := by simpa using congrArg Prod.snd hb_eq
      have := hcon.2 (Prod.ext (by omega) h2)
      omega
  refine ⟨hadj, mem_rimHookRemovals.mpr ⟨?_, ?_⟩⟩
  · have hle : (D.erase c₁).erase c₂ ≤ D :=
      (erase_le _ _).trans (erase_le _ _)
    have hcard : D.card = ((D.erase c₁).erase c₂).card + 2 := by
      have h1 := hc₁.card_erase
      have h2 := hc₂.card_erase
      omega
    have hne_diag : (D.erase c₁).erase c₂ ≠ D := fun h => by rw [h] at hcard; omega
    rcases hadj with ⟨rfl, hc12⟩ | ⟨rfl, hc11⟩
    · -- Horizontal 2-rim-hook in row `c₁.1`
      have hrow : ∀ i, ((D.erase c₁).erase (c₁.1, c₁.2 - 1)).rowLen i =
          if i = c₁.1 then D.rowLen c₁.1 - 2 else D.rowLen i := fun i => by
        rw [hc₂.rowLen_erase, hc₁.rowLen_erase]
        dsimp only
        split_ifs with h1 h2
        · subst h1; omega
        · omega
        · omega
        · rfl
      have hlen_pos : 2 ≤ D.rowLen c₁.1 := by rw [hc₁.rowLen_eq_snd_add_one]; omega
      refine isRimHook_of_forall hle hne_diag ?_ ?_ ?_
      · have hset : {i | ((D.erase c₁).erase (c₁.1, c₁.2 - 1)).rowLen i < D.rowLen i} = {c₁.1} := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hrow]
          split_ifs with hi
          · subst hi; simp; omega
          · simp [hi]
        rw [hset]
        exact Set.ordConnected_singleton
      · intro i j hD hE hD'
        rw [mem_iff_lt_rowLen, hrow] at hE ⊢
        rw [mem_iff_lt_rowLen] at hD hD'
        split_ifs at hE ⊢ with h1 h2 <;> omega
      · intro i hi hi'
        rw [hrow] at hi hi'
        split_ifs at hi hi' <;> omega
    · -- Vertical 2-rim-hook in rows `c₁.1 - 1` and `c₁.1`
      have hrow : ∀ i, ((D.erase c₁).erase (c₁.1 - 1, c₁.2)).rowLen i =
          if i = c₁.1 - 1 ∨ i = c₁.1 then D.rowLen i - 1 else D.rowLen i := fun i => by
        rw [hc₂.rowLen_erase, hc₁.rowLen_erase]
        dsimp only
        split_ifs <;> omega
      have hlen1 : D.rowLen c₁.1 = c₁.2 + 1 := hc₁.rowLen_eq_snd_add_one
      have hlen0 : D.rowLen (c₁.1 - 1) = c₁.2 + 1 := by
        have h := hc₂.rowLen_eq_snd_add_one
        rw [hc₁.rowLen_erase, ite_eq_right (by omega : c₁.1 ≠ c₁.1 - 1)] at h
        exact h
      refine isRimHook_of_forall hle hne_diag ?_ ?_ ?_
      · have hset : {i | ((D.erase c₁).erase (c₁.1 - 1, c₁.2)).rowLen i < D.rowLen i} =
            Set.Icc (c₁.1 - 1) c₁.1 := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_Icc, hrow]
          by_cases hi1 : i = c₁.1 - 1
          · subst hi1; simp [hlen0]
          · by_cases hi2 : i = c₁.1
            · subst hi2; simp [hlen1]
            · simp [hi1, hi2]; omega
        rw [hset]
        exact Set.ordConnected_Icc
      · intro i j hD hE hD'
        rw [mem_iff_lt_rowLen, hrow] at hE ⊢
        rw [mem_iff_lt_rowLen] at hD hD'
        by_cases hi1 : i = c₁.1 - 1
        · subst hi1
          have hjeq : j = c₁.2 := by simp [hlen0] at hD hE; omega
          subst hjeq
          have : c₁.1 - 1 + 1 = c₁.1 := by omega
          rw [this, hlen1] at hD'
          omega
        · by_cases hi2 : i = c₁.1
          · subst hi2
            have : c₁.1 + 1 ≠ c₁.1 - 1 ∧ c₁.1 + 1 ≠ c₁.1 := by omega
            simp [this.1, hD']
          · simp [hi1, hi2] at hE
            omega
      · intro i hi hi'
        rw [hrow] at hi hi'
        have hi_eq : i = c₁.1 - 1 := by
          by_cases h1 : i = c₁.1 - 1
          · exact h1
          · by_cases h2 : i = c₁.1
            · subst h2
              have : c₁.1 + 1 ≠ c₁.1 - 1 ∧ c₁.1 + 1 ≠ c₁.1 := by omega
              simp [this.1] at hi'
            · simp [h1, h2] at hi
        subst hi_eq
        have hstep : c₁.1 - 1 + 1 = c₁.1 := by omega
        rw [hstep, mem_iff_lt_rowLen, hrow, hlen1]
        simp [hlen0]
  · have h1 := hc₁.card_erase
    have h2 := hc₂.card_erase
    omega

/-- Every size-`2` rim-hook removal `ν ∈ rimHookRemovals D 2` arises uniquely as
`(D.erase c₁).erase c₂` with `c₁ ∈ D.corners` and `c₂ ∈ (D.erase c₁).corners \ D.corners`. -/
theorem rimHookWeight_two_eq_sum_nonCorner {D : YoungDiagram} :
    rimHookWeight D [2] =
      ∑ c₁ ∈ D.corners, ∑ c₂ ∈ (D.erase c₁).corners.filter (· ∉ D.corners),
        TauCeti.standardCount ((D.erase c₁).erase c₂) := by
  classical
  rw [rimHookWeight_cons]
  simp_rw [rimHookWeight_nil]
  rw [← Finset.sum_sigma (s := D.corners)
    (t := fun c₁ => (D.erase c₁).corners.filter (· ∉ D.corners))
    (f := fun p : Σ _ : ℕ × ℕ, ℕ × ℕ => TauCeti.standardCount ((D.erase p.1).erase p.2))]
  refine (Finset.sum_nbij (fun p : Σ _ : ℕ × ℕ, ℕ × ℕ => (D.erase p.1).erase p.2)
    ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_filter, mem_corners, mem_corners, mem_corners] at hp
    exact (isRimHook_erase_erase_of_not_isCorner hp.1 hp.2.1 hp.2.2).2
  · intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_corners, mem_corners,
      mem_corners] at hp₁ hp₂
    -- Recover `p₁.1 = p₂.1` as the unique corner of `D` outside `ν`
    have hdiff : ∀ p : Σ _ : ℕ × ℕ, ℕ × ℕ, D.IsCorner p.1 → (D.erase p.1).IsCorner p.2 →
        ¬ D.IsCorner p.2 →
        ∀ x, x ∈ D ∧ x ∉ (D.erase p.1).erase p.2 ↔ x = p.1 ∨ x = p.2 := fun p h1 h2 _ x => by
      have hp1 : p.1 ∈ D := h1.mem
      have hp2 : p.2 ∈ D := mem_of_mem_erase h2.mem
      rw [h2.mem_erase_iff, h1.mem_erase_iff]
      constructor
      · rintro ⟨hx, hnot⟩
        by_contra hne
        push Not at hne
        exact hnot ⟨⟨hx, hne.1⟩, hne.2⟩
      · rintro (rfl | rfl)
        · exact ⟨hp1, fun h => h.1.2 rfl⟩
        · exact ⟨hp2, fun h => h.2 rfl⟩
    have hp1_out : p₁.1 ∈ D ∧ p₁.1 ∉ (D.erase p₂.1).erase p₂.2 := by
      rw [← heq]
      exact (hdiff p₁ hp₁.1 hp₁.2.1 hp₁.2.2 p₁.1).mpr (Or.inl rfl)
    have h1_or := (hdiff p₂ hp₂.1 hp₂.2.1 hp₂.2.2 p₁.1).mp hp1_out
    have hfst : p₁.1 = p₂.1 := by
      rcases h1_or with h | h
      · exact h
      · exact absurd (h ▸ hp₁.1) hp₂.2.2
    have hp12_out : p₁.2 ∈ D ∧ p₁.2 ∉ (D.erase p₂.1).erase p₂.2 := by
      rw [← heq]
      exact (hdiff p₁ hp₁.1 hp₁.2.1 hp₁.2.2 p₁.2).mpr (Or.inr rfl)
    have h2_or := (hdiff p₂ hp₂.1 hp₂.2.1 hp₂.2.2 p₁.2).mp hp12_out
    have hsnd : p₁.2 = p₂.2 := by
      rcases h2_or with h | h
      · exact absurd (h ▸ hp₂.1) hp₁.2.2
      · exact h
    exact Sigma.ext hfst (heq_of_eq hsnd)
  · intro ν hν
    rw [Finset.mem_coe, mem_rimHookRemovals] at hν
    obtain ⟨a, b, hab_le, hab⟩ := hν.1.exists_rimHookRows_eq_Icc
    have hcard_row := hν.1.card_add_rowLen hab
    have hba_lt : b - a < 2 := by
      have := hν.1.card_add_rimHookHeight_lt
      rw [rimHookHeight_eq_sub hab] at this
      omega
    have hcases : b = a ∨ b = a + 1 := by omega
    rcases hcases with hba | hba
    · -- Horizontal 2-rim-hook in row `a`: `c₁ = (a, D.rowLen a - 1)`, `c₂ = (a, D.rowLen a - 2)`
      subst b
      have hlen : 2 ≤ D.rowLen a := by omega
      have hν_len : ν.rowLen a = D.rowLen a - 2 := by omega
      have hnext : ν.rowLen (a + 1) = D.rowLen (a + 1) :=
        rowLen_eq_of_notMem_rimHookRows hν.1.le (by rw [hab]; simp)
      have hnext_le : D.rowLen (a + 1) ≤ D.rowLen a - 2 := by
        have := ν.rowLen_anti a (a + 1) (Nat.le_succ a); omega
      let c₁ : ℕ × ℕ := (a, D.rowLen a - 1)
      let c₂ : ℕ × ℕ := (a, D.rowLen a - 2)
      have hc₁ : D.IsCorner c₁ := by
        rw [isCorner_def]
        refine ⟨mem_iff_lt_rowLen.mpr (by omega),
          fun h => by have := mem_iff_lt_rowLen.mp h; dsimp only [c₁] at this; omega,
          fun h => by have := mem_iff_lt_rowLen.mp h; dsimp only [c₁] at this; omega⟩
      have hc₂ : (D.erase c₁).IsCorner c₂ := by
        rw [isCorner_def]
        refine ⟨hc₁.mem_erase_iff.mpr ⟨mem_iff_lt_rowLen.mpr (by omega),
            by intro h; have := congrArg Prod.snd h; dsimp only [c₁, c₂] at this; omega⟩,
          fun h => by
            have := hc₁.mem_erase_iff.mp h
            have hlt := mem_iff_lt_rowLen.mp this.1
            dsimp only [c₁, c₂] at hlt this
            exact this.2 (Prod.ext rfl (by omega)),
          fun h => by
            have := mem_iff_lt_rowLen.mp (mem_of_mem_erase h)
            dsimp only [c₂] at this; omega⟩
      have hnot : ¬ D.IsCorner c₂ := fun h =>
        h.right_notMem (mem_iff_lt_rowLen.mpr (by change D.rowLen a - 2 + 1 < D.rowLen a; omega))
      have heq_ν : (D.erase c₁).erase c₂ = ν := by
        apply rowLen_injective
        funext i
        rw [hc₂.rowLen_erase, hc₁.rowLen_erase]
        by_cases hi : a = i
        · subst hi; simp [c₁, c₂, hν_len]; omega
        · have hni : i ∉ D.rimHookRows ν := by rw [hab]; simp; omega
          simp [c₁, c₂, hi, rowLen_eq_of_notMem_rimHookRows hν.1.le hni]
      exact ⟨⟨c₁, c₂⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨mem_corners.mpr hc₁, Finset.mem_filter.mpr ⟨mem_corners.mpr hc₂,
          by rwa [mem_corners]⟩⟩), heq_ν⟩
    · -- Vertical 2-rim-hook in rows `a` and `a + 1`: `c₁ = (a + 1, j)`, `c₂ = (a, j)`
      subst b
      have hstep := hν.1.rowLen_succ a
        (rowLen_lt_of_rimHookRows_eq_Icc hab le_rfl (by omega))
        (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) le_rfl)
      have hantiD : D.rowLen (a + 1) ≤ D.rowLen a := D.rowLen_anti a (a + 1) (Nat.le_succ a)
      have hantiν : ν.rowLen (a + 1) ≤ ν.rowLen a := ν.rowLen_anti a (a + 1) (Nat.le_succ a)
      have ha_lt := rowLen_lt_of_rimHookRows_eq_Icc hab le_rfl (by omega)
      have hb_lt := rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) le_rfl
      have hlen_eq : D.rowLen a = D.rowLen (a + 1) := by omega
      have hνa : ν.rowLen a = D.rowLen a - 1 := by omega
      have hνb : ν.rowLen (a + 1) = D.rowLen a - 1 := by omega
      have hnext : ν.rowLen (a + 2) = D.rowLen (a + 2) :=
        rowLen_eq_of_notMem_rimHookRows hν.1.le (by rw [hab]; simp)
      have hnext_le : D.rowLen (a + 2) ≤ D.rowLen a - 1 := by
        have := ν.rowLen_anti (a + 1) (a + 2) (Nat.le_succ _); omega
      let c₁ : ℕ × ℕ := (a + 1, D.rowLen a - 1)
      let c₂ : ℕ × ℕ := (a, D.rowLen a - 1)
      have hc₁ : D.IsCorner c₁ := by
        rw [isCorner_def]
        refine ⟨mem_iff_lt_rowLen.mpr (by omega),
          fun h => by have := mem_iff_lt_rowLen.mp h; dsimp only [c₁] at this; omega,
          fun h => by
            have := mem_iff_lt_rowLen.mp h
            dsimp only [c₁] at this
            have h2 : a + 1 + 1 = a + 2 := by omega
            rw [h2] at this
            omega⟩
      have hc₂ : (D.erase c₁).IsCorner c₂ := by
        rw [isCorner_def]
        refine ⟨hc₁.mem_erase_iff.mpr ⟨mem_iff_lt_rowLen.mpr (by omega),
            by intro h; have := congrArg Prod.fst h; dsimp only [c₁, c₂] at this; omega⟩,
          fun h => by
            have := mem_iff_lt_rowLen.mp (mem_of_mem_erase h)
            dsimp only [c₂] at this; omega,
          fun h => by
            have := hc₁.mem_erase_iff.mp h
            exact this.2 rfl⟩
      have hnot : ¬ D.IsCorner c₂ := fun h =>
        h.below_notMem (mem_iff_lt_rowLen.mpr (by change D.rowLen a - 1 < D.rowLen (a + 1); omega))
      have heq_ν : (D.erase c₁).erase c₂ = ν := by
        apply rowLen_injective
        funext i
        rw [hc₂.rowLen_erase, hc₁.rowLen_erase]
        by_cases hi1 : a = i
        · subst hi1
          simp [c₁, c₂, hνa]
        · by_cases hi2 : a + 1 = i
          · subst hi2
            simp [c₁, c₂, hνb, hlen_eq]
          · have hni : i ∉ D.rimHookRows ν := by rw [hab]; simp [Finset.mem_Icc]; omega
            simp [c₁, c₂, hi1, hi2, rowLen_eq_of_notMem_rimHookRows hν.1.le hni]
      exact ⟨⟨c₁, c₂⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨mem_corners.mpr hc₁, Finset.mem_filter.mpr ⟨mem_corners.mpr hc₂,
          by rwa [mem_corners]⟩⟩), heq_ν⟩
  · intro _ _; rfl

/-- Partition identity for `f^D` when `2 ≤ D.card`:
`f^D = rimHookWeight D [2] + ∑ c₁ ∈ D.corners, ∑ c₂ ∈ D.corners.erase c₁,
f^{(D.erase c₁).erase c₂}`. -/
theorem standardCount_eq_rimHookWeight_two_add {D : YoungDiagram} (hD : 2 ≤ D.card) :
    TauCeti.standardCount D =
      rimHookWeight D [2] +
        ∑ c₁ ∈ D.corners, ∑ c₂ ∈ D.corners.erase c₁,
          TauCeti.standardCount ((D.erase c₁).erase c₂) := by
  classical
  rw [rimHookWeight_two_eq_sum_nonCorner, ← Finset.sum_add_distrib]
  rw [TauCeti.standardCount_eq_sum_corners (by omega : 0 < D.card)]
  refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
  have hcor₁ := mem_corners.mp hc₁
  have hE_pos : 0 < (D.erase c₁).card := by have := hcor₁.card_erase; omega
  rw [TauCeti.standardCount_eq_sum_corners hE_pos]
  have hfilt : (D.erase c₁).corners.filter (· ∈ D.corners) = D.corners.erase c₁ := by
    ext c₂
    rw [Finset.mem_filter, Finset.mem_erase, mem_corners, mem_corners]
    constructor
    · rintro ⟨hc₂', hc₂⟩
      exact ⟨(hcor₁.mem_erase_iff.mp hc₂'.mem).2, hc₂⟩
    · rintro ⟨hne, hc₂⟩
      exact ⟨isCorner_erase_of_ne hcor₁ hc₂ hne.symm, hc₂⟩
  rw [← hfilt, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not (D.erase c₁).corners (· ∈ D.corners) _).symm

/-- **Two-cycle rim-hook weight bound by maximum corner probability**:
if `2 ≤ D.card` and `cornerProb D c ≤ M` for all corners `c ∈ D.corners`, then
`rimHookWeight D [2] ≤ M * standardCount D`. -/
theorem rimHookWeight_two_le_of_forall_cornerProb_le {D : YoungDiagram} (hD : 2 ≤ D.card)
    {M : ℝ} (hM : ∀ c ∈ D.corners, cornerProb D c ≤ M) :
    (rimHookWeight D [2] : ℝ) ≤ M * (TauCeti.standardCount D : ℝ) := by
  classical
  have hf_pos : (0 : ℝ) < (TauCeti.standardCount D : ℝ) :=
    Nat.cast_pos.mpr (standardCount_pos D)
  have hpart : (TauCeti.standardCount D : ℝ) =
      (rimHookWeight D [2] : ℝ) +
        ∑ c₁ ∈ D.corners, ∑ c₂ ∈ D.corners.erase c₁,
          (TauCeti.standardCount ((D.erase c₁).erase c₂) : ℝ) := by
    exact_mod_cast standardCount_eq_rimHookWeight_two_add hD
  have hterm : ∀ c₁ ∈ D.corners, ∀ c₂ ∈ D.corners.erase c₁,
      cornerProb D c₁ * cornerProb D c₂ * (TauCeti.standardCount D : ℝ) ≤
        (TauCeti.standardCount ((D.erase c₁).erase c₂) : ℝ) := fun c₁ hc₁ c₂ hc₂ => by
    have hcor₁ := mem_corners.mp hc₁
    have hne : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂).1
    have hcor₂ := mem_corners.mp (Finset.mem_erase.mp hc₂).2
    have hmono := cornerProb_le_cornerProb_erase hcor₁ hcor₂ hne.symm
    have hfE_pos : (0 : ℝ) < (TauCeti.standardCount (D.erase c₁) : ℝ) :=
      Nat.cast_pos.mpr (standardCount_pos _)
    have hmul : cornerProb D c₁ * cornerProb (D.erase c₁) c₂ * (TauCeti.standardCount D : ℝ) =
        (TauCeti.standardCount ((D.erase c₁).erase c₂) : ℝ) := by
      unfold cornerProb
      field_simp [hf_pos.ne', hfE_pos.ne']
    rw [← hmul]
    have h1 := mul_le_mul_of_nonneg_left hmono (cornerProb_nonneg D c₁)
    exact mul_le_mul_of_nonneg_right h1 hf_pos.le
  have hsum_ge :
      (∑ c₁ ∈ D.corners, ∑ c₂ ∈ D.corners.erase c₁, cornerProb D c₁ * cornerProb D c₂) *
          (TauCeti.standardCount D : ℝ) ≤
        ∑ c₁ ∈ D.corners, ∑ c₂ ∈ D.corners.erase c₁,
          (TauCeti.standardCount ((D.erase c₁).erase c₂) : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c₁ hc₁ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun c₂ hc₂ => hterm c₁ hc₁ c₂ hc₂
  have hsum1 : ∑ c ∈ D.corners, cornerProb D c = 1 := sum_cornerProb_eq_one (by omega)
  have hsq : ∑ c₁ ∈ D.corners, ∑ c₂ ∈ D.corners.erase c₁, cornerProb D c₁ * cornerProb D c₂ =
      1 - ∑ c ∈ D.corners, (cornerProb D c) ^ 2 := by
    have hdiag : ∀ c₁ ∈ D.corners,
        ∑ c₂ ∈ D.corners.erase c₁, cornerProb D c₁ * cornerProb D c₂ =
          cornerProb D c₁ * (1 - cornerProb D c₁) := fun c₁ hc₁ => by
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hc₁, hsum1]
    rw [Finset.sum_congr rfl hdiag]
    have hexp : ∑ c₁ ∈ D.corners, cornerProb D c₁ * (1 - cornerProb D c₁) =
        (∑ c₁ ∈ D.corners, cornerProb D c₁) - ∑ c₁ ∈ D.corners, (cornerProb D c₁) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c₁ _ => by ring
    rw [hexp, hsum1]
  have hsum_sq_le : ∑ c ∈ D.corners, (cornerProb D c) ^ 2 ≤ M := by
    calc
      ∑ c ∈ D.corners, (cornerProb D c) ^ 2
        ≤ ∑ c ∈ D.corners, M * cornerProb D c := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hM c hc) (cornerProb_nonneg D c)
      _ = M * ∑ c ∈ D.corners, cornerProb D c := (Finset.mul_sum _ _ _).symm
      _ = M := by rw [hsum1, mul_one]
  rw [hsq] at hsum_ge
  nlinarith


end PaperLib.Roichman
