module

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Syndetic, Thick, and Piecewise Syndetic Sets of Natural Numbers

This module develops bounded-gap finite sets, relative intervals, syndetic sets, thick sets,
piecewise syndetic sets, arithmetic-progression sets, and partition regularity on `ℕ`:

1. **Bounded gaps and gap size on `Finset ℕ`**: `Finset.HasBoundedGaps` and `Finset.gapSize`
   (defined as `1` when `H.card ≤ 1` and as the maximum consecutive gap via `orderEmbOfFin`
   otherwise), with monotonicity, shift invariance, and interval evaluations.
2. **Relative intervals (`Set.IsIntervalOf`, `Finset.IsIntervalOf`)**: order-convex subsets
   `I ⊆ X`, closed-interval filter characterization `Finset.isIntervalOf_iff_eq_filter_Icc`,
   shift invariance, and the interval-hull theorem
   (`Finset.exists_isIntervalOf_superset_hasBoundedGaps`).
3. **Syndetic, thick, piecewise syndetic, AP sets, and partition regularity**:
   `Set.IsSyndeticWith`, `Set.IsSyndetic`, `Set.IsThick`, `Set.IsPiecewiseSyndeticWith`,
   `Set.IsPiecewiseSyndetic`, `Set.ContainsArithProgOfLength`, `Set.IsAPSet`, and
   `Set.IsPartitionRegular`, with syndetic--thick duality, syndetic-intersection-thick
   decomposition, and four-way TFAE characterization.
4. **Rabung's theorem, Brown's lemma, and partition regularity**: Rabung's theorem
   `Set.IsPiecewiseSyndetic.isAPSet`, the AP-vs-piecewise-syndetic separation
   `exists_isAPSet_not_isPiecewiseSyndetic`, Brown's lemma `brown_lemma`, partition regularity of
   piecewise syndetic and AP sets, infinitary van der Waerden, and non-vacuity witnesses.

## Main declarations

- `Finset.HasBoundedGaps`, `Finset.hasBoundedGaps_def`, `Finset.hasBoundedGaps_iff`,
  `Finset.HasBoundedGaps.mono`, `Finset.hasBoundedGaps_image_add_left_iff`,
  `Finset.hasBoundedGaps_image_add_right_iff`, `Finset.hasBoundedGaps_iff_orderEmbOfFin`,
  `Finset.gapSize`, `Finset.gapSize_def`, `Finset.gapSize_pos`,
  `Finset.gapSize_eq_one_of_card_le_one`, `Finset.hasBoundedGaps_gapSize`,
  `Finset.gapSize_le_of_hasBoundedGaps`, `Finset.gapSize_le_iff_of_one_le`,
  `Finset.gapSize_eq_iff_of_two_le`, `Finset.gapSize_image_add_left`,
  `Finset.gapSize_image_add_right`, `Finset.gapSize_Ico`, `Finset.gapSize_Icc`.
- `Set.IsIntervalOf`, `Set.isIntervalOf_def`, `Set.isIntervalOf_iff`, `Finset.IsIntervalOf`,
  `Finset.isIntervalOf_def`, `Finset.isIntervalOf_iff`,
  `Finset.isIntervalOf_iff_eq_filter_Icc`, `Finset.exists_isIntervalOf_superset_hasBoundedGaps`.
- `Set.IsSyndeticWith`, `Set.IsSyndetic`, `Set.IsThick`, `Set.isSyndetic_iff_not_isThick_compl`,
  `Set.IsPiecewiseSyndeticWith`, `Set.IsPiecewiseSyndetic`, `Set.ContainsArithProgOfLength`,
  `Set.IsAPSet`, `Set.IsPartitionRegular`.
- `Set.isPiecewiseSyndetic_iff_exists_syndetic_inter_thick`, `Set.isPiecewiseSyndetic_tfae`,
  `Set.IsPiecewiseSyndetic.isAPSet`, `exists_isAPSet_not_isPiecewiseSyndetic`,
  `brown_lemma`, `isPartitionRegular_piecewiseSyndetic`, `vanDerWaerden_infinitary`,
  `isPartitionRegular_isAPSet`.
-/

@[expose] public section

open scoped Finset

/-! ### 1. Bounded gaps and gap size on `Finset ℕ` -/

namespace Finset

/-- A finite set `H : Finset ℕ` has gaps bounded by `d` if every consecutive pair `x < y` in `H`
satisfies `y - x ≤ d`. -/
def HasBoundedGaps (H : Finset ℕ) (d : ℕ) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x < y → (∀ z ∈ H, ¬ (x < z ∧ z < y)) → y - x ≤ d

/-- Definitional equality for `Finset.HasBoundedGaps`. -/
theorem hasBoundedGaps_def (H : Finset ℕ) (d : ℕ) :
    H.HasBoundedGaps d =
      (∀ x ∈ H, ∀ y ∈ H, x < y → (∀ z ∈ H, ¬ (x < z ∧ z < y)) → y - x ≤ d) := rfl

@[simp, grind =] theorem hasBoundedGaps_iff {H : Finset ℕ} {d : ℕ} :
    H.HasBoundedGaps d ↔
      ∀ x ∈ H, ∀ y ∈ H, x < y → (∀ z ∈ H, ¬ (x < z ∧ z < y)) → y - x ≤ d := Iff.rfl

/-- Increasing the gap bound preserves `Finset.HasBoundedGaps`. -/
theorem HasBoundedGaps.mono {H : Finset ℕ} {d₁ d₂ : ℕ} (h : H.HasBoundedGaps d₁) (hd : d₁ ≤ d₂) :
    H.HasBoundedGaps d₂ :=
  fun x hx y hy hxy hcons ↦ le_trans (h x hx y hy hxy hcons) hd

/-- The empty finset vacuously has bounded gaps. -/
theorem hasBoundedGaps_empty (d : ℕ) : (∅ : Finset ℕ).HasBoundedGaps d :=
  fun _ hx ↦ False.elim (notMem_empty _ hx)

/-- Every singleton finset vacuously has bounded gaps. -/
theorem hasBoundedGaps_singleton (a d : ℕ) : ({a} : Finset ℕ).HasBoundedGaps d := by
  intro x hx y hy hxy
  rw [mem_singleton] at hx hy; omega

/-- A two-element finset `{a, b}` with `a < b` has gaps bounded by `d` iff `b - a ≤ d`. -/
theorem hasBoundedGaps_pair_iff {a b d : ℕ} (hab : a < b) :
    ({a, b} : Finset ℕ).HasBoundedGaps d ↔ b - a ≤ d := by
  constructor
  · intro h
    refine h a (by simp) b (by simp) hab fun z hz ↦ ?_
    simp only [mem_insert, mem_singleton] at hz; omega
  · intro h x hx y hy hxy _
    simp only [mem_insert, mem_singleton] at hx hy; omega

/-- Every half-open interval `Finset.Ico a b` has gaps bounded by `d` whenever `1 ≤ d`. -/
theorem hasBoundedGaps_Ico (a b : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (Finset.Ico a b).HasBoundedGaps d := by
  intro x hx y hy hxy hcons
  rw [mem_Ico] at hx hy
  by_contra hgt
  exact hcons (x + 1) (mem_Ico.mpr ⟨by omega, by omega⟩) ⟨by omega, by omega⟩

/-- Every closed interval `Finset.Icc a b` has gaps bounded by `d` whenever `1 ≤ d`. -/
theorem hasBoundedGaps_Icc (a b : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (Finset.Icc a b).HasBoundedGaps d := by
  intro x hx y hy hxy hcons
  rw [mem_Icc] at hx hy
  by_contra hgt
  exact hcons (x + 1) (mem_Icc.mpr ⟨by omega, by omega⟩) ⟨by omega, by omega⟩

/-- Left translation preserves `Finset.HasBoundedGaps`. -/
theorem hasBoundedGaps_image_add_left_iff (H : Finset ℕ) (c d : ℕ) :
    (H.image (c + ·)).HasBoundedGaps d ↔ H.HasBoundedGaps d := by
  constructor
  · intro h x hx y hy hxy hcons
    have hle := h (c + x) (mem_image_of_mem _ hx) (c + y) (mem_image_of_mem _ hy) (by omega)
      fun z hz ⟨h1, h2⟩ ↦ by
        rcases mem_image.mp hz with ⟨w, hw, rfl⟩
        exact hcons w hw ⟨by omega, by omega⟩
    omega
  · intro h x hx y hy hxy hcons
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases mem_image.mp hy with ⟨b, hb, rfl⟩
    have hle := h a ha b hb (by omega) fun z hz ⟨h1, h2⟩ ↦
      hcons (c + z) (mem_image_of_mem _ hz) ⟨by omega, by omega⟩
    omega

/-- Right translation preserves `Finset.HasBoundedGaps`. -/
theorem hasBoundedGaps_image_add_right_iff (H : Finset ℕ) (c d : ℕ) :
    (H.image (· + c)).HasBoundedGaps d ↔ H.HasBoundedGaps d := by
  have heq : H.image (· + c) = H.image (c + ·) := by ext x; simp [Nat.add_comm]
  rw [heq, hasBoundedGaps_image_add_left_iff]

/-- Characterization of `Finset.HasBoundedGaps` via consecutive elements in `orderEmbOfFin`. -/
theorem hasBoundedGaps_iff_orderEmbOfFin (H : Finset ℕ) (d : ℕ) :
    H.HasBoundedGaps d ↔
      ∀ i : Fin (H.card - 1),
        H.orderEmbOfFin rfl ⟨i.val + 1, by omega⟩ - H.orderEmbOfFin rfl ⟨i.val, by omega⟩ ≤ d := by
  let e := H.orderEmbOfFin rfl
  constructor
  · intro h i
    refine h _ (orderEmbOfFin_mem H rfl _) _ (orderEmbOfFin_mem H rfl _)
      (e.strictMono (by simp [Fin.lt_def])) fun z hz ⟨hxz, hzy⟩ ↦ ?_
    have ⟨k, hk⟩ : z ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hz
    subst hk
    have h1 : (⟨i.val, by omega⟩ : Fin H.card) < k := e.lt_iff_lt.mp hxz
    have h2 : k < (⟨i.val + 1, by omega⟩ : Fin H.card) := e.lt_iff_lt.mp hzy
    simp only [Fin.lt_def] at h1 h2; omega
  · intro h x hx y hy hxy hcons
    have ⟨ix, hix⟩ : x ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hx
    have ⟨iy, hiy⟩ : y ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hy
    subst hix; subst hiy
    have hixy : ix.val < iy.val := e.lt_iff_lt.mp hxy
    have hsucc : iy.val = ix.val + 1 := by
      by_contra hne
      let iz : Fin H.card := ⟨ix.val + 1, by omega⟩
      exact hcons (e iz) (orderEmbOfFin_mem H rfl iz)
        ⟨e.strictMono (by simp [Fin.lt_def, iz]),
         e.strictMono (by simp [Fin.lt_def, iz]; omega)⟩
    have hle := h ⟨ix.val, by omega⟩
    have hiy_eq : iy = ⟨ix.val + 1, by omega⟩ := Fin.ext hsucc
    simpa [e, hiy_eq] using hle

/-- The gap size of a finite set `H : Finset ℕ`: `1` if `H.card ≤ 1`, and the maximum consecutive
gap `H.orderEmbOfFin rfl ⟨i + 1, _⟩ - H.orderEmbOfFin rfl ⟨i, _⟩` otherwise. -/
def gapSize (H : Finset ℕ) : ℕ :=
  if H.card ≤ 1 then 1
  else Finset.univ.sup fun i : Fin (H.card - 1) ↦
    H.orderEmbOfFin rfl ⟨i.val + 1, by omega⟩ - H.orderEmbOfFin rfl ⟨i.val, by omega⟩

/-- Definitional equality for `Finset.gapSize`. -/
theorem gapSize_def (H : Finset ℕ) :
    H.gapSize =
      if H.card ≤ 1 then 1
      else Finset.univ.sup fun i : Fin (H.card - 1) ↦
        H.orderEmbOfFin rfl ⟨i.val + 1, by omega⟩ - H.orderEmbOfFin rfl ⟨i.val, by omega⟩ := rfl

/-- If `H.card ≤ 1`, then `H.gapSize = 1`. -/
theorem gapSize_eq_one_of_card_le_one {H : Finset ℕ} (h : H.card ≤ 1) : H.gapSize = 1 := by
  rw [gapSize_def, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

@[simp, grind =] theorem gapSize_empty : (∅ : Finset ℕ).gapSize = 1 :=
  gapSize_eq_one_of_card_le_one (by simp)

@[simp, grind =] theorem gapSize_singleton (a : ℕ) : ({a} : Finset ℕ).gapSize = 1 :=
  gapSize_eq_one_of_card_le_one (by simp)

/-- Every finite set `H : Finset ℕ` has positive gap size (`1 ≤ H.gapSize`). -/
theorem gapSize_pos (H : Finset ℕ) : 0 < H.gapSize := by
  rw [gapSize_def]
  split_ifs with h
  · exact Nat.zero_lt_one
  · let i₀ : Fin (H.card - 1) := ⟨0, by omega⟩
    have hlt : H.orderEmbOfFin rfl ⟨0, by omega⟩ < H.orderEmbOfFin rfl ⟨1, by omega⟩ :=
      (H.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
    have hle := Finset.le_sup (f := fun i : Fin (H.card - 1) ↦
      H.orderEmbOfFin rfl ⟨i.val + 1, by omega⟩ - H.orderEmbOfFin rfl ⟨i.val, by omega⟩)
      (mem_univ i₀)
    dsimp [i₀] at hle; omega

/-- Every finite set `H : Finset ℕ` has gaps bounded by `H.gapSize`. -/
theorem hasBoundedGaps_gapSize (H : Finset ℕ) : H.HasBoundedGaps H.gapSize := by
  rw [hasBoundedGaps_iff_orderEmbOfFin]
  intro i
  have hnot : ¬ H.card ≤ 1 := by have := i.isLt; omega
  rw [gapSize_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  exact Finset.le_sup (f := fun j : Fin (H.card - 1) ↦
    H.orderEmbOfFin rfl ⟨j.val + 1, by omega⟩ - H.orderEmbOfFin rfl ⟨j.val, by omega⟩)
    (mem_univ i)

/-- If `H` has gaps bounded by `d` and `1 ≤ d`, then `H.gapSize ≤ d`. -/
theorem gapSize_le_of_hasBoundedGaps {H : Finset ℕ} {d : ℕ} (hd : 1 ≤ d)
    (h : H.HasBoundedGaps d) : H.gapSize ≤ d := by
  rw [gapSize_def]
  split_ifs with hc
  · exact hd
  · rw [hasBoundedGaps_iff_orderEmbOfFin] at h
    exact Finset.sup_le fun i _ ↦ h i

/-- For `1 ≤ d`, `H.gapSize ≤ d` holds iff `H.HasBoundedGaps d`. -/
theorem gapSize_le_iff_of_one_le {H : Finset ℕ} {d : ℕ} (hd : 1 ≤ d) :
    H.gapSize ≤ d ↔ H.HasBoundedGaps d :=
  ⟨fun h ↦ (hasBoundedGaps_gapSize H).mono h, gapSize_le_of_hasBoundedGaps hd⟩

/-- For `2 ≤ H.card`, `H.gapSize = d` iff `H.HasBoundedGaps d` and some consecutive pair achieves
gap `d`. -/
theorem gapSize_eq_iff_of_two_le {H : Finset ℕ} {d : ℕ} (hc : 2 ≤ H.card) :
    H.gapSize = d ↔
      H.HasBoundedGaps d ∧
        ∃ x ∈ H, ∃ y ∈ H, x < y ∧ (∀ z ∈ H, ¬ (x < z ∧ z < y)) ∧ y - x = d := by
  have hnot : ¬ H.card ≤ 1 := by omega
  constructor
  · rintro rfl
    refine ⟨hasBoundedGaps_gapSize H, ?_⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin (H.card - 1))))
      ⟨⟨0, by omega⟩, mem_univ _⟩ (fun j : Fin (H.card - 1) ↦
        H.orderEmbOfFin rfl ⟨j.val + 1, by omega⟩ - H.orderEmbOfFin rfl ⟨j.val, by omega⟩)
    let e := H.orderEmbOfFin rfl
    refine ⟨e ⟨i.val, by omega⟩, orderEmbOfFin_mem H rfl _,
      e ⟨i.val + 1, by omega⟩, orderEmbOfFin_mem H rfl _,
      e.strictMono (by simp [Fin.lt_def]), ?_, ?_⟩
    · intro z hz ⟨h1, h2⟩
      have ⟨k, hk⟩ : z ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hz
      subst hk
      have hk1 : (⟨i.val, by omega⟩ : Fin H.card) < k := e.lt_iff_lt.mp h1
      have hk2 : k < (⟨i.val + 1, by omega⟩ : Fin H.card) := e.lt_iff_lt.mp h2
      simp only [Fin.lt_def] at hk1 hk2; omega
    · rw [gapSize_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hi]
  · rintro ⟨hbg, x, hx, y, hy, hxy, hcons, hdiff⟩
    apply le_antisymm
    · exact gapSize_le_of_hasBoundedGaps (by omega) hbg
    · have hle := hasBoundedGaps_gapSize H x hx y hy hxy hcons; omega

@[simp, grind =] theorem gapSize_image_add_left (H : Finset ℕ) (c : ℕ) :
    (H.image (c + ·)).gapSize = H.gapSize :=
  le_antisymm
    (gapSize_le_of_hasBoundedGaps (gapSize_pos H)
      ((hasBoundedGaps_image_add_left_iff H c H.gapSize).mpr (hasBoundedGaps_gapSize H)))
    (gapSize_le_of_hasBoundedGaps (gapSize_pos _)
      ((hasBoundedGaps_image_add_left_iff H c _).mp (hasBoundedGaps_gapSize _)))

@[simp, grind =] theorem gapSize_image_add_right (H : Finset ℕ) (c : ℕ) :
    (H.image (· + c)).gapSize = H.gapSize := by
  have heq : H.image (· + c) = H.image (c + ·) := by ext x; simp [Nat.add_comm]
  rw [heq, gapSize_image_add_left]

@[simp, grind =] theorem gapSize_Ico (a b : ℕ) : (Finset.Ico a b).gapSize = 1 :=
  le_antisymm (gapSize_le_of_hasBoundedGaps le_rfl (hasBoundedGaps_Ico a b le_rfl))
    (gapSize_pos _)

@[simp, grind =] theorem gapSize_Icc (a b : ℕ) : (Finset.Icc a b).gapSize = 1 :=
  le_antisymm (gapSize_le_of_hasBoundedGaps le_rfl (hasBoundedGaps_Icc a b le_rfl))
    (gapSize_pos _)

/-- For a two-element finset `{a, b}` with `a < b`, the gap size is `b - a`. -/
theorem gapSize_pair {a b : ℕ} (hab : a < b) : ({a, b} : Finset ℕ).gapSize = b - a := by
  have hc : 2 ≤ ({a, b} : Finset ℕ).card := by rw [card_pair (ne_of_lt hab)]
  rw [gapSize_eq_iff_of_two_le hc]
  refine ⟨(hasBoundedGaps_pair_iff hab).mpr le_rfl, a, by simp, b, by simp, hab, ?_, rfl⟩
  intro z hz; simp only [mem_insert, mem_singleton] at hz; omega

/-- Taking a prefix of a finite set along its order embedding preserves `HasBoundedGaps`. -/
theorem HasBoundedGaps.image_orderEmbOfFin_take {H : Finset ℕ} {d k : ℕ}
    (h : H.HasBoundedGaps d) (hk : k ≤ H.card) :
    ((Finset.univ : Finset (Fin k)).image
      (fun i ↦ H.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).HasBoundedGaps d := by
  let e := H.orderEmbOfFin rfl
  let f : Fin k → ℕ := fun i ↦ e ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  have hf_strict : StrictMono f := fun i j hij ↦
    e.strictMono (show (⟨i.val, _⟩ : Fin H.card) < ⟨j.val, _⟩ from hij)
  intro x hx y hy hxy hcons
  rcases mem_image.mp hx with ⟨ix, _, rfl⟩
  rcases mem_image.mp hy with ⟨iy, _, rfl⟩
  have hixy : ix.val < iy.val := hf_strict.lt_iff_lt.mp hxy
  have hsucc : iy.val = ix.val + 1 := by
    by_contra hne
    let iz : Fin k := ⟨ix.val + 1, by omega⟩
    exact hcons (f iz) (mem_image_of_mem f (mem_univ iz))
      ⟨hf_strict (show ix < iz from Nat.lt_succ_self _),
       hf_strict (show iz < iy from by simp [Fin.lt_def, iz]; omega)⟩
  have hle := (hasBoundedGaps_iff_orderEmbOfFin H d).mp h ⟨ix.val, by omega⟩
  have heq : (⟨iy.val, lt_of_lt_of_le iy.isLt hk⟩ : Fin H.card) = ⟨ix.val + 1, by omega⟩ :=
    Fin.ext hsucc
  simpa [f, e, heq] using hle

/-- Filtering a finite set by `a < ·` preserves `Finset.HasBoundedGaps`. -/
theorem HasBoundedGaps.filter_gt {H : Finset ℕ} {d : ℕ} (h : H.HasBoundedGaps d) (a : ℕ) :
    (H.filter (a < ·)).HasBoundedGaps d := by
  intro x hx y hy hxy hcons
  rw [mem_filter] at hx hy
  refine h x hx.1 y hy.1 hxy fun z hz ⟨hxz, hzy⟩ ↦
    hcons z (mem_filter.mpr ⟨hz, lt_trans hx.2 hxz⟩) ⟨hxz, hzy⟩

/-- Distance bound along `orderEmbOfFin` for a finite set with gaps bounded by `d`. -/
theorem orderEmbOfFin_sub_le_mul_of_hasBoundedGaps {H : Finset ℕ} {d : ℕ}
    (h : H.HasBoundedGaps d) {i j : Fin H.card} (hij : i.val ≤ j.val) :
    H.orderEmbOfFin rfl j - H.orderEmbOfFin rfl i ≤ (j.val - i.val) * d := by
  let e := H.orderEmbOfFin rfl
  obtain ⟨k, hk⟩ : ∃ k, j.val = i.val + k := ⟨j.val - i.val, by omega⟩
  have haux : ∀ m (hm : i.val + m < H.card), e ⟨i.val + m, hm⟩ - e i ≤ m * d := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hstep : e ⟨i.val + m + 1, hm⟩ - e ⟨i.val + m, by omega⟩ ≤ d := by
        simpa [e] using (hasBoundedGaps_iff_orderEmbOfFin H d).mp h ⟨i.val + m, by omega⟩
      have h1 : e i ≤ e ⟨i.val + m, by omega⟩ := e.monotone (by simp [Fin.le_def])
      have h2 : e ⟨i.val + m, by omega⟩ ≤ e ⟨i.val + m + 1, hm⟩ := e.monotone (by simp [Fin.le_def])
      have hmul : (m + 1) * d = m * d + d := Nat.succ_mul m d
      have hadd : e ⟨i.val + (m + 1), hm⟩ = e ⟨i.val + m + 1, hm⟩ :=
        congrArg e (Fin.ext (Nat.add_assoc i.val m 1).symm)
      rw [hadd]; omega
  have hj_eq : j = ⟨i.val + k, by omega⟩ := Fin.ext hk
  have hres := haux k (by omega)
  rw [← hj_eq] at hres
  have hsub : j.val - i.val = k := by omega
  rwa [hsub]

end Finset

/-! ### 2. Relative intervals of sets (`Set.IsIntervalOf`, `Finset.IsIntervalOf`) -/

namespace Set

/-- A subset `I ⊆ X` of natural numbers is a relative interval of `X` if `I` is order-convex
inside `X`: whenever `x, y ∈ I` and `z ∈ X` satisfies `x < z < y`, we have `z ∈ I`. -/
def IsIntervalOf (I X : Set ℕ) : Prop :=
  I ⊆ X ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ X, x < z → z < y → z ∈ I

/-- Definitional equality for `Set.IsIntervalOf`. -/
theorem isIntervalOf_def (I X : Set ℕ) :
    I.IsIntervalOf X =
      (I ⊆ X ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ X, x < z → z < y → z ∈ I) := rfl

@[simp, grind =] theorem isIntervalOf_iff {I X : Set ℕ} :
    I.IsIntervalOf X ↔ I ⊆ X ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ X, x < z → z < y → z ∈ I := Iff.rfl

/-- Reflexivity of `Set.IsIntervalOf`. -/
theorem IsIntervalOf.refl (X : Set ℕ) : X.IsIntervalOf X :=
  ⟨Subset.rfl, fun _ _ _ _ _ hz _ _ ↦ hz⟩

/-- Transitivity of `Set.IsIntervalOf`. -/
theorem IsIntervalOf.trans {I J X : Set ℕ} (hIJ : I.IsIntervalOf J) (hJX : J.IsIntervalOf X) :
    I.IsIntervalOf X :=
  ⟨hIJ.1.trans hJX.1, fun x hx y hy z hz hxz hzy ↦
    hIJ.2 x hx y hy z (hJX.2 x (hIJ.1 hx) y (hIJ.1 hy) z hz hxz hzy) hxz hzy⟩

/-- Left translation `x ↦ c + x` preserves `Set.IsIntervalOf`. -/
theorem isIntervalOf_image_add_left_iff (I X : Set ℕ) (c : ℕ) :
    ((c + ·) '' I).IsIntervalOf ((c + ·) '' X) ↔ I.IsIntervalOf X := by
  constructor
  · rintro ⟨hsub, hconv⟩
    refine ⟨fun x hx ↦ ?_, fun x hx y hy z hz hxz hzy ↦ ?_⟩
    · rcases hsub ⟨x, hx, rfl⟩ with ⟨w, hw, hwx⟩
      dsimp only at hwx
      have : w = x := by omega
      rwa [← this]
    · rcases hconv (c + x) ⟨x, hx, rfl⟩ (c + y) ⟨y, hy, rfl⟩ (c + z) ⟨z, hz, rfl⟩
        (by omega) (by omega) with ⟨w, hw, hwz⟩
      dsimp only at hwz
      have : w = z := by omega
      rwa [← this]
  · rintro ⟨hsub, hconv⟩
    refine ⟨image_mono hsub, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxz hzy
    dsimp only at hxz hzy
    exact ⟨z, hconv x hx y hy z hz (by omega) (by omega), rfl⟩

end Set

namespace Finset

/-- A finite set `I : Finset ℕ` is a relative interval of `X : Set ℕ` if `(I : Set ℕ)` satisfies
`Set.IsIntervalOf (I : Set ℕ) X`. -/
def IsIntervalOf (I : Finset ℕ) (X : Set ℕ) : Prop :=
  (I : Set ℕ).IsIntervalOf X

/-- Definitional equality for `Finset.IsIntervalOf`. -/
theorem isIntervalOf_def (I : Finset ℕ) (X : Set ℕ) :
    I.IsIntervalOf X = (I : Set ℕ).IsIntervalOf X := rfl

@[simp, grind =] theorem isIntervalOf_iff {I : Finset ℕ} {X : Set ℕ} :
    I.IsIntervalOf X ↔
      (I : Set ℕ) ⊆ X ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ X, x < z → z < y → z ∈ I := Iff.rfl

/-- Reflexivity of `Finset.IsIntervalOf`. -/
theorem IsIntervalOf.refl (I : Finset ℕ) : I.IsIntervalOf (I : Set ℕ) :=
  Set.IsIntervalOf.refl (I : Set ℕ)

/-- Transitivity of `Finset.IsIntervalOf`. -/
theorem IsIntervalOf.trans {J I : Finset ℕ} {X : Set ℕ}
    (hJI : J.IsIntervalOf (I : Set ℕ)) (hIX : I.IsIntervalOf X) : J.IsIntervalOf X :=
  Set.IsIntervalOf.trans hJI hIX

/-- Every nonempty relative interval `I` of `X` equals `[min' I, max' I] ∩ X`. -/
theorem isIntervalOf_iff_eq_filter_Icc {I : Finset ℕ} (hI : I.Nonempty) (X : Set ℕ)
    [DecidablePred (· ∈ X)] :
    I.IsIntervalOf X ↔ I = (Finset.Icc (I.min' hI) (I.max' hI)).filter (· ∈ X) := by
  constructor
  · intro h
    ext z
    simp only [mem_filter, mem_Icc]
    constructor
    · intro hz; exact ⟨⟨min'_le I z hz, le_max' I z hz⟩, h.1 hz⟩
    · rintro ⟨⟨hmin, hmax⟩, hzX⟩
      rcases eq_or_lt_of_le hmin with rfl | hlt1
      · exact min'_mem I hI
      · rcases eq_or_lt_of_le hmax with rfl | hlt2
        · exact max'_mem I hI
        · exact h.2 (I.min' hI) (min'_mem I hI) (I.max' hI) (max'_mem I hI) z hzX hlt1 hlt2
  · intro heq
    rw [isIntervalOf_iff]
    refine ⟨fun z hz ↦ ?_, fun x hx y hy z hz hxz hzy ↦ ?_⟩
    · rw [mem_coe, heq, mem_filter] at hz; exact hz.2
    · rw [heq, mem_filter, mem_Icc]
      have hmin : I.min' hI ≤ x := min'_le I x hx
      have hmax : y ≤ I.max' hI := le_max' I y hy
      exact ⟨⟨by omega, by omega⟩, hz⟩

/-- Left translation preserves `Finset.IsIntervalOf`. -/
theorem isIntervalOf_image_add_left_iff (I : Finset ℕ) (X : Set ℕ) (c : ℕ) :
    (I.image (c + ·)).IsIntervalOf ((c + ·) '' X) ↔ I.IsIntervalOf X := by
  rw [isIntervalOf_def, isIntervalOf_def, coe_image, Set.isIntervalOf_image_add_left_iff]

/-- Right translation preserves `Finset.IsIntervalOf`. -/
theorem isIntervalOf_image_add_right_iff (I : Finset ℕ) (X : Set ℕ) (c : ℕ) :
    (I.image (· + c)).IsIntervalOf ((· + c) '' X) ↔ I.IsIntervalOf X := by
  have hI : I.image (· + c) = I.image (c + ·) := by ext x; simp [Nat.add_comm]
  have hX : (· + c) '' X = (c + ·) '' X := by ext x; simp [Nat.add_comm]
  rw [hI, hX, isIntervalOf_image_add_left_iff]

/-- Left filter `I.filter (· ≤ x)` is a relative interval of `I`. -/
theorem isIntervalOf_filter_le (I : Finset ℕ) (x : ℕ) :
    (I.filter (· ≤ x)).IsIntervalOf (I : Set ℕ) := by
  rw [isIntervalOf_iff]
  refine ⟨coe_subset.mpr (filter_subset _ _), fun a _ b hb z hz haz hzb ↦ ?_⟩
  rw [mem_filter] at hb ⊢; exact ⟨hz, by omega⟩

/-- Right filter `I.filter (y ≤ ·)` is a relative interval of `I`. -/
theorem isIntervalOf_filter_ge (I : Finset ℕ) (y : ℕ) :
    (I.filter (y ≤ ·)).IsIntervalOf (I : Set ℕ) := by
  rw [isIntervalOf_iff]
  refine ⟨coe_subset.mpr (filter_subset _ _), fun a ha b _ z hz haz hzb ↦ ?_⟩
  rw [mem_filter] at ha ⊢; exact ⟨hz, by omega⟩

/-- Interval-hull lemma: any finite subset `H ⊆ X` with gaps bounded by `d` is contained in a
finite relative interval `I` of `X` with `H ⊆ I`, `H.card ≤ I.card`, and `I.HasBoundedGaps d`. -/
theorem exists_isIntervalOf_superset_hasBoundedGaps {H : Finset ℕ} {X : Set ℕ} {d : ℕ}
    (hHX : (H : Set ℕ) ⊆ X) (hgap : H.HasBoundedGaps d) :
    ∃ I : Finset ℕ, I.IsIntervalOf X ∧ H ⊆ I ∧ H.card ≤ I.card ∧ I.HasBoundedGaps d := by
  classical
  rcases H.eq_empty_or_nonempty with rfl | hH
  · exact ⟨∅, isIntervalOf_iff.mpr ⟨by simp, fun _ hx ↦ False.elim (notMem_empty _ hx)⟩,
      Subset.rfl, le_rfl, hasBoundedGaps_empty d⟩
  · let I : Finset ℕ := (Finset.Icc (H.min' hH) (H.max' hH)).filter (· ∈ X)
    have hHI : H ⊆ I := fun x hx ↦
      mem_filter.mpr ⟨mem_Icc.mpr ⟨min'_le H x hx, le_max' H x hx⟩, hHX hx⟩
    have hI_int : I.IsIntervalOf X := by
      rw [isIntervalOf_iff]
      refine ⟨fun x hx ↦ (mem_filter.mp hx).2, fun x hx y hy z hz hxz hzy ↦ ?_⟩
      rw [mem_filter, mem_Icc] at hx hy ⊢
      exact ⟨⟨by omega, by omega⟩, hz⟩
    have hI_gap : I.HasBoundedGaps d := by
      intro x hx y hy hxy hcons
      rw [mem_filter, mem_Icc] at hx hy
      let H_le := H.filter (· ≤ x)
      have hle_ne : H_le.Nonempty := ⟨H.min' hH, mem_filter.mpr ⟨min'_mem H hH, hx.1.1⟩⟩
      let u := H_le.max' hle_ne
      have hu : u ∈ H ∧ u ≤ x := mem_filter.mp (max'_mem H_le hle_ne)
      let H_ge := H.filter (y ≤ ·)
      have hge_ne : H_ge.Nonempty := ⟨H.max' hH, mem_filter.mpr ⟨max'_mem H hH, hy.1.2⟩⟩
      let v := H_ge.min' hge_ne
      have hv : v ∈ H ∧ y ≤ v := mem_filter.mp (min'_mem H_ge hge_ne)
      have huv_cons : ∀ z ∈ H, ¬ (u < z ∧ z < v) := by
        intro z hz ⟨huz, hzv⟩
        have hzx : x < z := by
          by_contra hle
          have := le_max' H_le z (mem_filter.mpr ⟨hz, by omega⟩); omega
        have hzy : z < y := by
          by_contra hge
          have := min'_le H_ge z (mem_filter.mpr ⟨hz, by omega⟩); omega
        exact hcons z (hHI hz) ⟨hzx, hzy⟩
      have huv_le : v - u ≤ d := hgap u hu.1 v hv.1 (by omega) huv_cons
      omega
    exact ⟨I, hI_int, hHI, card_le_card hHI, hI_gap⟩

end Finset

/-! ### 3. Syndetic, thick, piecewise syndetic, AP sets, and partition regularity -/

namespace Set

/-- A set `X : Set ℕ` is `d`-syndetic if `X` is infinite and every `x ∈ X` is followed by an
element `y ∈ X` with `x < y ≤ x + d`. -/
def IsSyndeticWith (X : Set ℕ) (d : ℕ) : Prop :=
  X.Infinite ∧ ∀ x ∈ X, ∃ y ∈ X, x < y ∧ y ≤ x + d

/-- Definitional equality for `Set.IsSyndeticWith`. -/
theorem isSyndeticWith_def (X : Set ℕ) (d : ℕ) :
    X.IsSyndeticWith d = (X.Infinite ∧ ∀ x ∈ X, ∃ y ∈ X, x < y ∧ y ≤ x + d) := rfl

@[simp, grind =] theorem isSyndeticWith_iff {X : Set ℕ} {d : ℕ} :
    X.IsSyndeticWith d ↔ X.Infinite ∧ ∀ x ∈ X, ∃ y ∈ X, x < y ∧ y ≤ x + d := Iff.rfl

/-- Increasing the gap bound preserves `Set.IsSyndeticWith`. -/
theorem IsSyndeticWith.mono_gap {X : Set ℕ} {d₁ d₂ : ℕ} (h : X.IsSyndeticWith d₁) (hd : d₁ ≤ d₂) :
    X.IsSyndeticWith d₂ :=
  ⟨h.1, fun x hx ↦ let ⟨y, hy, hxy, hle⟩ := h.2 x hx; ⟨y, hy, hxy, by omega⟩⟩

/-- If `X` is `d`-syndetic, then `1 ≤ d`. -/
theorem IsSyndeticWith.one_le {X : Set ℕ} {d : ℕ} (h : X.IsSyndeticWith d) : 1 ≤ d := by
  obtain ⟨x, hx⟩ := h.1.nonempty
  obtain ⟨y, _, hxy, hle⟩ := h.2 x hx; omega

/-- Every `d`-syndetic set meets every interval `[a, a + d)` above any member `x₀ ∈ X`. -/
theorem IsSyndeticWith.exists_mem_Ico_of_le {X : Set ℕ} {d x₀ a : ℕ} (h : X.IsSyndeticWith d)
    (hx₀ : x₀ ∈ X) (hxa : x₀ ≤ a) : ∃ y ∈ X, a ≤ y ∧ y < a + d := by
  classical
  let s := (Finset.Icc x₀ a).filter (· ∈ X)
  have hs : s.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hxa⟩, hx₀⟩⟩
  let u := s.max' hs
  have hu_mem := Finset.mem_filter.mp (Finset.max'_mem s hs)
  have hu_icc := Finset.mem_Icc.mp hu_mem.1
  rcases eq_or_lt_of_le hu_icc.2 with hu_eq | hlt
  · exact ⟨u, hu_mem.2, by omega, by have := h.one_le; omega⟩
  · obtain ⟨y, hyX, huy, hle⟩ := h.2 u hu_mem.2
    have hay : a ≤ y := by
      by_contra hya
      have hy_s : y ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hyX⟩
      have := Finset.le_max' s y hy_s; omega
    exact ⟨y, hyX, hay, by omega⟩

/-- A set `X : Set ℕ` is syndetic if it is `d`-syndetic for some `d : ℕ`. -/
def IsSyndetic (X : Set ℕ) : Prop :=
  ∃ d : ℕ, X.IsSyndeticWith d

/-- Definitional equality for `Set.IsSyndetic`. -/
theorem isSyndetic_def (X : Set ℕ) : X.IsSyndetic = (∃ d : ℕ, X.IsSyndeticWith d) := rfl

@[simp, grind =] theorem isSyndetic_iff {X : Set ℕ} :
    X.IsSyndetic ↔ ∃ d : ℕ, X.IsSyndeticWith d := Iff.rfl

/-- Window characterization of syndeticity: `X` meets every interval `[a, a + d)` for some
`d > 0`. -/
theorem isSyndetic_iff_exists_forall_mem_Ico (X : Set ℕ) :
    X.IsSyndetic ↔ ∃ d : ℕ, 0 < d ∧ ∀ a : ℕ, ∃ y ∈ X, a ≤ y ∧ y < a + d := by
  constructor
  · rintro ⟨d, hX⟩
    obtain ⟨x₀, hx₀⟩ := hX.1.nonempty
    refine ⟨x₀ + d + 1, by omega, fun a ↦ ?_⟩
    rcases le_or_gt x₀ a with hle | hgt
    · obtain ⟨y, hyX, hay, hlt⟩ := hX.exists_mem_Ico_of_le hx₀ hle
      exact ⟨y, hyX, hay, by omega⟩
    · exact ⟨x₀, hx₀, by omega, by omega⟩
  · rintro ⟨d, hd, hwin⟩
    refine ⟨d, ?_, fun x _ ↦ ?_⟩
    · rw [infinite_iff_exists_gt]
      intro a; obtain ⟨y, hyX, hay, _⟩ := hwin (a + 1); exact ⟨y, hyX, by omega⟩
    · obtain ⟨y, hyX, hxy, hlt⟩ := hwin (x + 1); exact ⟨y, hyX, by omega, by omega⟩

/-- Upward closure of syndetic sets. -/
theorem IsSyndetic.mono {X Y : Set ℕ} (hX : X.IsSyndetic) (hXY : X ⊆ Y) : Y.IsSyndetic := by
  rw [isSyndetic_iff_exists_forall_mem_Ico] at hX ⊢
  rcases hX with ⟨d, hd, hwin⟩
  exact ⟨d, hd, fun a ↦ let ⟨y, hy, h1, h2⟩ := hwin a; ⟨y, hXY hy, h1, h2⟩⟩

/-- A set `X : Set ℕ` is thick if it contains arbitrarily long contiguous intervals. -/
def IsThick (X : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ a : ℕ, ∀ i < n, a + i ∈ X

/-- Definitional equality for `Set.IsThick`. -/
theorem isThick_def (X : Set ℕ) : X.IsThick = (∀ n : ℕ, ∃ a : ℕ, ∀ i < n, a + i ∈ X) := rfl

@[simp, grind =] theorem isThick_iff {X : Set ℕ} :
    X.IsThick ↔ ∀ n : ℕ, ∃ a : ℕ, ∀ i < n, a + i ∈ X := Iff.rfl

/-- Upward closure of thick sets. -/
theorem IsThick.mono {X Y : Set ℕ} (hX : X.IsThick) (hXY : X ⊆ Y) : Y.IsThick :=
  fun n ↦ let ⟨a, ha⟩ := hX n; ⟨a, fun i hi ↦ hXY (ha i hi)⟩

/-- Duality between syndetic sets and thick complements: `X` is syndetic iff `Xᶜ` is not thick. -/
theorem isSyndetic_iff_not_isThick_compl (X : Set ℕ) : X.IsSyndetic ↔ ¬ Xᶜ.IsThick := by
  rw [isSyndetic_iff_exists_forall_mem_Ico, isThick_iff]
  push Not
  constructor
  · rintro ⟨d, _, hwin⟩
    refine ⟨d, fun a ↦ ?_⟩
    obtain ⟨y, hyX, hay, hlt⟩ := hwin a
    exact ⟨y - a, by omega, by simpa [show a + (y - a) = y by omega] using hyX⟩
  · rintro ⟨d, hd⟩
    refine ⟨max d 1, by omega, fun a ↦ ?_⟩
    obtain ⟨i, hi, hmem⟩ := hd a
    exact ⟨a + i, not_not.mp hmem, by omega, by omega⟩

/-- A set `X : Set ℕ` is piecewise `d`-syndetic if it contains finite subsets of every cardinality
with gaps bounded by `d`. -/
def IsPiecewiseSyndeticWith (X : Set ℕ) (d : ℕ) : Prop :=
  ∀ n : ℕ, ∃ H : Finset ℕ, (H : Set ℕ) ⊆ X ∧ H.card = n ∧ H.HasBoundedGaps d

/-- Definitional equality for `Set.IsPiecewiseSyndeticWith`. -/
theorem isPiecewiseSyndeticWith_def (X : Set ℕ) (d : ℕ) :
    X.IsPiecewiseSyndeticWith d =
      (∀ n : ℕ, ∃ H : Finset ℕ, (H : Set ℕ) ⊆ X ∧ H.card = n ∧ H.HasBoundedGaps d) := rfl

@[simp, grind =] theorem isPiecewiseSyndeticWith_iff {X : Set ℕ} {d : ℕ} :
    X.IsPiecewiseSyndeticWith d ↔
      ∀ n : ℕ, ∃ H : Finset ℕ, (H : Set ℕ) ⊆ X ∧ H.card = n ∧ H.HasBoundedGaps d := Iff.rfl

/-- Upward closure of `Set.IsPiecewiseSyndeticWith` in the set `X`. -/
theorem IsPiecewiseSyndeticWith.mono {X Y : Set ℕ} {d : ℕ} (hX : X.IsPiecewiseSyndeticWith d)
    (hXY : X ⊆ Y) : Y.IsPiecewiseSyndeticWith d :=
  fun n ↦ let ⟨H, hHX, hcard, hgap⟩ := hX n; ⟨H, hHX.trans hXY, hcard, hgap⟩

/-- Increasing the gap bound preserves `Set.IsPiecewiseSyndeticWith`. -/
theorem IsPiecewiseSyndeticWith.mono_gap {X : Set ℕ} {d₁ d₂ : ℕ}
    (hX : X.IsPiecewiseSyndeticWith d₁) (hd : d₁ ≤ d₂) : X.IsPiecewiseSyndeticWith d₂ :=
  fun n ↦ let ⟨H, hHX, hcard, hgap⟩ := hX n; ⟨H, hHX, hcard, hgap.mono hd⟩

/-- Equivalent formulation of `Set.IsPiecewiseSyndeticWith` using `n ≤ H.card`. -/
theorem isPiecewiseSyndeticWith_iff_exists_le_card (X : Set ℕ) (d : ℕ) :
    X.IsPiecewiseSyndeticWith d ↔
      ∀ n : ℕ, ∃ H : Finset ℕ, (H : Set ℕ) ⊆ X ∧ n ≤ H.card ∧ H.HasBoundedGaps d := by
  constructor
  · intro h n; obtain ⟨H, hHX, hcard, hgap⟩ := h n; exact ⟨H, hHX, hcard.ge, hgap⟩
  · intro h n
    obtain ⟨H, hHX, hcard, hgap⟩ := h n
    let H' := (Finset.univ : Finset (Fin n)).image
      (fun j ↦ H.orderEmbOfFin rfl ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩)
    refine ⟨H', ?_, ?_, hgap.image_orderEmbOfFin_take hcard⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hHX (Finset.orderEmbOfFin_mem H rfl _)
    · rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        exact Fin.ext (by simpa using congrArg Fin.val ((H.orderEmbOfFin rfl).injective hij))

/-- A set `X : Set ℕ` is piecewise syndetic if it is piecewise `d`-syndetic for some `d : ℕ`. -/
def IsPiecewiseSyndetic (X : Set ℕ) : Prop :=
  ∃ d : ℕ, X.IsPiecewiseSyndeticWith d

/-- Definitional equality for `Set.IsPiecewiseSyndetic`. -/
theorem isPiecewiseSyndetic_def (X : Set ℕ) :
    X.IsPiecewiseSyndetic = (∃ d : ℕ, X.IsPiecewiseSyndeticWith d) := rfl

@[simp, grind =] theorem isPiecewiseSyndetic_iff {X : Set ℕ} :
    X.IsPiecewiseSyndetic ↔ ∃ d : ℕ, X.IsPiecewiseSyndeticWith d := Iff.rfl

/-- Upward closure of piecewise syndetic sets. -/
theorem IsPiecewiseSyndetic.mono {X Y : Set ℕ} (hX : X.IsPiecewiseSyndetic) (hXY : X ⊆ Y) :
    Y.IsPiecewiseSyndetic :=
  let ⟨d, hd⟩ := hX; ⟨d, hd.mono hXY⟩

/-- Every piecewise `d`-syndetic set is infinite. -/
theorem IsPiecewiseSyndeticWith.infinite {X : Set ℕ} {d : ℕ} (hX : X.IsPiecewiseSyndeticWith d) :
    X.Infinite := by
  intro hfin
  obtain ⟨H, hHX, hcard, _⟩ := hX (hfin.toFinset.card + 1)
  have hle : H.card ≤ hfin.toFinset.card :=
    Finset.card_le_card fun x hx ↦ hfin.mem_toFinset.mpr (hHX hx)
  omega

/-- Every piecewise syndetic set is infinite. -/
theorem IsPiecewiseSyndetic.infinite {X : Set ℕ} (hX : X.IsPiecewiseSyndetic) : X.Infinite :=
  let ⟨_, hd⟩ := hX; hd.infinite

/-- A set `X : Set ℕ` contains an arithmetic progression of length `l` with positive step. -/
def ContainsArithProgOfLength (X : Set ℕ) (l : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < l, a + i * d ∈ X

/-- Definitional equality for `Set.ContainsArithProgOfLength`. -/
theorem containsArithProgOfLength_def (X : Set ℕ) (l : ℕ) :
    X.ContainsArithProgOfLength l = (∃ a d : ℕ, 0 < d ∧ ∀ i < l, a + i * d ∈ X) := rfl

@[simp, grind =] theorem containsArithProgOfLength_iff {X : Set ℕ} {l : ℕ} :
    X.ContainsArithProgOfLength l ↔ ∃ a d : ℕ, 0 < d ∧ ∀ i < l, a + i * d ∈ X := Iff.rfl

/-- A set `X : Set ℕ` is an AP set if it contains arbitrarily long positive-step APs. -/
def IsAPSet (X : Set ℕ) : Prop :=
  ∀ l : ℕ, X.ContainsArithProgOfLength l

/-- Definitional equality for `Set.IsAPSet`. -/
theorem isAPSet_def (X : Set ℕ) : X.IsAPSet = (∀ l : ℕ, X.ContainsArithProgOfLength l) := rfl

@[simp, grind =] theorem isAPSet_iff {X : Set ℕ} :
    X.IsAPSet ↔ ∀ l : ℕ, X.ContainsArithProgOfLength l := Iff.rfl

/-- Upward closure of AP sets. -/
theorem IsAPSet.mono {X Y : Set ℕ} (hX : X.IsAPSet) (hXY : X ⊆ Y) : Y.IsAPSet :=
  fun l ↦ let ⟨a, d, hd, hap⟩ := hX l; ⟨a, d, hd, fun i hi ↦ hXY (hap i hi)⟩

/-- A family `S : Set (Set ℕ)` is partition regular if whenever `X ∈ S` is finitely colored by
`f : ℕ → Fin r`, some color class `X ∩ {x | f x = i}` belongs to `S`. -/
def IsPartitionRegular (S : Set (Set ℕ)) : Prop :=
  ∀ X ∈ S, ∀ r : ℕ, ∀ f : ℕ → Fin r, ∃ i : Fin r, (X ∩ {x | f x = i}) ∈ S

/-- Definitional equality for `Set.IsPartitionRegular`. -/
theorem isPartitionRegular_def (S : Set (Set ℕ)) :
    IsPartitionRegular S =
      (∀ X ∈ S, ∀ r : ℕ, ∀ f : ℕ → Fin r, ∃ i : Fin r, (X ∩ {x | f x = i}) ∈ S) := rfl

@[simp, grind =] theorem isPartitionRegular_iff {S : Set (Set ℕ)} :
    IsPartitionRegular S ↔
      ∀ X ∈ S, ∀ r : ℕ, ∀ f : ℕ → Fin r, ∃ i : Fin r, (X ∩ {x | f x = i}) ∈ S := Iff.rfl

/-! ### 4. Core characterizations of piecewise syndetic sets -/

private lemma card_filter_Ico_ge_of_syndetic {Y : Set ℕ} {d x₀ b n : ℕ}
    (hY : Y.IsSyndeticWith d) (hx₀ : x₀ ∈ Y) (hb : x₀ ≤ b) :
    ∃ K : Finset ℕ, (K : Set ℕ) ⊆ Y ∧ (∀ x ∈ K, b ≤ x ∧ x < b + n * d) ∧
      n ≤ K.card ∧ K.HasBoundedGaps d := by
  classical
  let K : Finset ℕ := (Finset.Ico b (b + n * d)).filter (· ∈ Y)
  have hK_gaps : K.HasBoundedGaps d := by
    intro x hx y hy hxy hcons
    rw [Finset.mem_filter, Finset.mem_Ico] at hx hy
    obtain ⟨w, hwY, hxw, hle⟩ := hY.2 x hx.2
    by_contra hgt
    exact hcons w (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hwY⟩)
      ⟨hxw, by omega⟩
  have hblock : ∀ j < n, ∃ x ∈ K, b + j * d ≤ x ∧ x < b + j * d + d := by
    intro j hj
    obtain ⟨x, hxY, hbx, hlt⟩ := hY.exists_mem_Ico_of_le hx₀ (by omega : x₀ ≤ b + j * d)
    have hltN : x < b + n * d := by
      have : (j + 1) * d ≤ n * d := Nat.mul_le_mul_right d hj; nlinarith
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hltN⟩, hxY⟩, hbx, hlt⟩
  choose g hg_mem hg_lo hg_hi using hblock
  have hg_inj : Function.Injective (fun j : Fin n ↦ g j.val j.isLt) := by
    intro j₁ j₂ hjeq; ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right d hlt; have := hg_hi j₁.val j₁.isLt; have := hg_lo j₂.val j₂.isLt
      nlinarith
    · have := Nat.mul_le_mul_right d hgt; have := hg_lo j₁.val j₁.isLt; have := hg_hi j₂.val j₂.isLt
      nlinarith
  have hcard : n ≤ K.card := by
    have hsub : (Finset.univ : Finset (Fin n)).image (fun j ↦ g j.val j.isLt) ⊆ K := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hg_mem j.val j.isLt
    calc n = ((Finset.univ : Finset (Fin n)).image (fun j ↦ g j.val j.isLt)).card := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ K.card := Finset.card_le_card hsub
  exact ⟨K, fun x hx ↦ (Finset.mem_filter.mp hx).2,
    fun x hx ↦ Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1, hcard, hK_gaps⟩

/-- The intersection of a `d`-syndetic set and a thick set is piecewise `d`-syndetic. -/
theorem IsSyndeticWith.inter_isThick {Y Z : Set ℕ} {d : ℕ}
    (hY : Y.IsSyndeticWith d) (hZ : Z.IsThick) : (Y ∩ Z).IsPiecewiseSyndeticWith d := by
  rw [isPiecewiseSyndeticWith_iff_exists_le_card]
  obtain ⟨y₀, hy₀⟩ := hY.1.nonempty
  intro n
  obtain ⟨a, ha⟩ := hZ (y₀ + n * d)
  let b := max a y₀
  obtain ⟨K, hKY, hK_Ico, hK_card, hK_gaps⟩ :=
    card_filter_Ico_ge_of_syndetic hY hy₀ (le_max_right a y₀)
  refine ⟨K, fun x hx ↦ ⟨hKY hx, ?_⟩, hK_card, hK_gaps⟩
  have h := hK_Ico x hx
  have heq : x = a + (x - a) := by omega
  rw [heq]; exact ha (x - a) (by omega)

/-- Every syndetic set is piecewise syndetic. -/
theorem IsSyndetic.isPiecewiseSyndetic {X : Set ℕ} (hX : X.IsSyndetic) :
    X.IsPiecewiseSyndetic := by
  rcases hX with ⟨d, hd⟩
  have hthick : (Set.univ : Set ℕ).IsThick := fun _ ↦ ⟨0, fun _ _ ↦ trivial⟩
  have h := hd.inter_isThick hthick
  rw [Set.inter_univ] at h
  exact ⟨d, h⟩

/-- Every thick set is piecewise syndetic. -/
theorem IsThick.isPiecewiseSyndetic {X : Set ℕ} (hX : X.IsThick) : X.IsPiecewiseSyndetic := by
  have hsyn : (Set.univ : Set ℕ).IsSyndeticWith 1 :=
    ⟨Set.infinite_univ, fun x _ ↦ ⟨x + 1, trivial, by omega, by omega⟩⟩
  have h := hsyn.inter_isThick hX
  rw [Set.univ_inter] at h
  exact ⟨1, h⟩

/-- A set `X : Set ℕ` is piecewise syndetic iff it is the intersection of a syndetic set and a
thick set. -/
theorem isPiecewiseSyndetic_iff_exists_syndetic_inter_thick (X : Set ℕ) :
    X.IsPiecewiseSyndetic ↔ ∃ Y Z : Set ℕ, Y.IsSyndetic ∧ Z.IsThick ∧ X = Y ∩ Z := by
  constructor
  · rintro ⟨d, hX⟩
    let d' := max d 1
    have hd' : 1 ≤ d' := le_max_right d 1
    have hX' : X.IsPiecewiseSyndeticWith d' := hX.mono_gap (le_max_left d 1)
    let Z : Set ℕ := {y | ∃ s < d', s ≤ y ∧ y - s ∈ X}
    let Y : Set ℕ := X ∪ Zᶜ
    have hZ_thick : Z.IsThick := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · exact ⟨0, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
      · obtain ⟨H, hHX, hcard, hgap⟩ := hX' n
        have hH : H.Nonempty := Finset.card_pos.mp (by omega)
        have hmin_le_max : H.min' hH ≤ H.max' hH := Finset.min'_le H _ (Finset.max'_mem H hH)
        have hspan : n ≤ H.max' hH - H.min' hH + 1 := by
          have hc := Finset.card_le_card (show H ⊆ Finset.Icc (H.min' hH) (H.max' hH) from
            fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le H x hx, Finset.le_max' H x hx⟩)
          rw [Nat.card_Icc] at hc; omega
        refine ⟨H.min' hH, fun i hi ↦ ?_⟩
        let y := H.min' hH + i
        have hy_le : y ≤ H.max' hH := by omega
        let H_le := H.filter (· ≤ y)
        have hle_ne : H_le.Nonempty :=
          ⟨H.min' hH, Finset.mem_filter.mpr ⟨Finset.min'_mem H hH, by omega⟩⟩
        let u := H_le.max' hle_ne
        have hu : u ∈ H ∧ u ≤ y := Finset.mem_filter.mp (Finset.max'_mem H_le hle_ne)
        have hyu_lt : y - u < d' := by
          by_cases hub : u = H.max' hH
          · omega
          · have hub_lt : u < H.max' hH := lt_of_le_of_ne (Finset.le_max' H u hu.1) hub
            let H_gt := H.filter (u < ·)
            have hgt_ne : H_gt.Nonempty :=
              ⟨H.max' hH, Finset.mem_filter.mpr ⟨Finset.max'_mem H hH, hub_lt⟩⟩
            let v := H_gt.min' hgt_ne
            have hv : v ∈ H ∧ u < v := Finset.mem_filter.mp (Finset.min'_mem H_gt hgt_ne)
            have hcons : ∀ z ∈ H, ¬ (u < z ∧ z < v) := fun z hz ⟨huz, hzv⟩ ↦ by
              have := Finset.min'_le H_gt z (Finset.mem_filter.mpr ⟨hz, huz⟩); omega
            have hvu := hgap u hu.1 v hv.1 hv.2 hcons
            have hyv : y < v := by
              by_contra hvy
              have := Finset.le_max' H_le v (Finset.mem_filter.mpr ⟨hv.1, by omega⟩); omega
            omega
        refine ⟨y - u, hyu_lt, by omega, ?_⟩
        have hsub : H.min' hH + i - (y - u) = u := by dsimp [y]; omega
        rw [hsub]; exact hHX hu.1
    have hY_syn : Y.IsSyndetic := by
      rw [isSyndetic_iff_exists_forall_mem_Ico]
      refine ⟨d', hd', fun a ↦ ?_⟩
      by_cases ha : a ∈ Z
      · by_cases hall : ∀ t < d', a + t ∈ Z
        · rcases hall (d' - 1) (by omega) with ⟨s', hs', _, hmem'⟩
          exact ⟨a + (d' - 1) - s', Or.inl hmem', by omega, by omega⟩
        · push Not at hall
          rcases hall with ⟨t, ht, hnotZ⟩
          exact ⟨a + t, Or.inr hnotZ, by omega, by omega⟩
      · exact ⟨a, Or.inr ha, le_rfl, by omega⟩
    have hEq : X = Y ∩ Z := by
      ext x; constructor
      · intro hx; exact ⟨Or.inl hx, ⟨0, hd', Nat.zero_le x, by simpa using hx⟩⟩
      · rintro ⟨hx | hx, hxZ⟩
        · exact hx
        · exact False.elim (hx hxZ)
    exact ⟨Y, Z, hY_syn, hZ_thick, hEq⟩
  · rintro ⟨Y, Z, ⟨d, hY⟩, hZ, rfl⟩
    exact ⟨d, hY.inter_isThick hZ⟩

/-- Four-way characterization of piecewise syndeticity on `ℕ`:
(1) `X.IsPiecewiseSyndetic`,
(2) `∃ d, ∀ n, ∃ H ⊆ X, n ≤ H.card ∧ H.gapSize = d`,
(3) `∃ d, ∀ n, ∃ I, I.IsIntervalOf X ∧ n ≤ I.card ∧ I.gapSize ≤ d`,
(4) `∃ d, ∀ n, ∃ I, I.IsIntervalOf X ∧ n ≤ I.card ∧ I.gapSize = d`. -/
theorem isPiecewiseSyndetic_tfae (X : Set ℕ) :
    List.TFAE
      [X.IsPiecewiseSyndetic,
       ∃ d : ℕ, ∀ n : ℕ, ∃ H : Finset ℕ, (H : Set ℕ) ⊆ X ∧ n ≤ H.card ∧ H.gapSize = d,
       ∃ d : ℕ, ∀ n : ℕ, ∃ I : Finset ℕ, I.IsIntervalOf X ∧ n ≤ I.card ∧ I.gapSize ≤ d,
       ∃ d : ℕ, ∀ n : ℕ, ∃ I : Finset ℕ, I.IsIntervalOf X ∧ n ≤ I.card ∧ I.gapSize = d] := by
  have h13 : X.IsPiecewiseSyndetic →
      ∃ d : ℕ, ∀ n : ℕ, ∃ I : Finset ℕ, I.IsIntervalOf X ∧ n ≤ I.card ∧ I.gapSize ≤ d := by
    rintro ⟨d, hX⟩
    refine ⟨max d 1, fun n ↦ ?_⟩
    obtain ⟨H, hHX, hcard, hgap⟩ := hX n
    obtain ⟨I, hI_int, _, hle, hI_gap⟩ :=
      Finset.exists_isIntervalOf_superset_hasBoundedGaps hHX (hgap.mono (le_max_left d 1))
    exact ⟨I, hI_int, hcard ▸ hle,
      Finset.gapSize_le_of_hasBoundedGaps (le_max_right d 1) hI_gap⟩
  have h34 :
      (∃ d : ℕ, ∀ n : ℕ, ∃ I : Finset ℕ, I.IsIntervalOf X ∧ n ≤ I.card ∧ I.gapSize ≤ d) →
      (∃ d : ℕ, ∀ n : ℕ, ∃ I : Finset ℕ, I.IsIntervalOf X ∧ n ≤ I.card ∧ I.gapSize = d) := by
    rintro ⟨d, hX⟩
    by_contra hnone
    push Not at hnone
    have hbound : ∀ k ≤ d, ∃ N : ℕ, ∀ I : Finset ℕ,
        I.IsIntervalOf X → N ≤ I.card → I.gapSize ≠ k := fun k _ ↦ hnone k
    choose N hN using hbound
    let M := (Finset.range (d + 1)).sup (fun k ↦ if hk : k ≤ d then N k hk else 0)
    obtain ⟨I, hI_int, hI_card, hI_gap⟩ := hX M
    have hN_le : N I.gapSize hI_gap ≤ M := by
      have hsup := Finset.le_sup (f := fun k ↦ if hk : k ≤ d then N k hk else 0)
        (Finset.mem_range.mpr (by omega : I.gapSize < d + 1))
      split_ifs at hsup
      exact hsup
    exact hN I.gapSize hI_gap I hI_int (le_trans hN_le hI_card) rfl
  have h42 :
      (∃ d : ℕ, ∀ n : ℕ, ∃ I : Finset ℕ, I.IsIntervalOf X ∧ n ≤ I.card ∧ I.gapSize = d) →
      (∃ d : ℕ, ∀ n : ℕ, ∃ H : Finset ℕ, (H : Set ℕ) ⊆ X ∧ n ≤ H.card ∧ H.gapSize = d) :=
    fun ⟨d, hX⟩ ↦ ⟨d, fun n ↦ let ⟨I, hI, hc, hg⟩ := hX n; ⟨I, hI.1, hc, hg⟩⟩
  have h21 :
      (∃ d : ℕ, ∀ n : ℕ, ∃ H : Finset ℕ, (H : Set ℕ) ⊆ X ∧ n ≤ H.card ∧ H.gapSize = d) →
      X.IsPiecewiseSyndetic := fun ⟨d, hX⟩ ↦
    ⟨d, (isPiecewiseSyndeticWith_iff_exists_le_card X d).2 fun n ↦
      let ⟨H, hHX, hc, hg⟩ := hX n; ⟨H, hHX, hc, hg ▸ Finset.hasBoundedGaps_gapSize H⟩⟩
  tfae_have 1 → 3 := h13
  tfae_have 3 → 4 := h34
  tfae_have 4 → 2 := h42
  tfae_have 2 → 1 := h21
  tfae_finish

/-! ### 5. Rabung's theorem, Brown's lemma, and partition regularity -/

/-- **Rabung's theorem**: every piecewise syndetic subset of `ℕ` contains arbitrarily long
positive-step arithmetic progressions (`Set.IsAPSet`). -/
theorem IsPiecewiseSyndetic.isAPSet {X : Set ℕ} (hX : X.IsPiecewiseSyndetic) : X.IsAPSet := by
  classical
  rcases hX with ⟨d, hd⟩
  let d' := max d 1
  have hX' : X.IsPiecewiseSyndeticWith d' := hd.mono_gap (le_max_left d 1)
  intro l
  rcases eq_or_ne l 0 with rfl | hl
  · exact ⟨0, 1, Nat.zero_lt_one, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
  · let W := Nat.vanDerWaerden d' l
    obtain ⟨H, hHX, hcard, hgap⟩ := hX' (W + 1)
    have hH : H.Nonempty := Finset.card_pos.mp (by omega)
    have hmin_le_max : H.min' hH ≤ H.max' hH := Finset.min'_le H _ (Finset.max'_mem H hH)
    have hH_ge : W ≤ H.max' hH - H.min' hH := by
      have hc := Finset.card_le_card (show H ⊆ Finset.Icc (H.min' hH) (H.max' hH) from
        fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le H x hx, Finset.le_max' H x hx⟩)
      rw [Nat.card_Icc] at hc; omega
    have hnear : ∀ k : Fin W, ∃ s : Fin d', H.min' hH + k.val + s.val ∈ H := by
      intro k
      let y := H.min' hH + k.val
      have hy_le : y ≤ H.max' hH := by omega
      let H_ge := H.filter (y ≤ ·)
      have hge_ne : H_ge.Nonempty :=
        ⟨H.max' hH, Finset.mem_filter.mpr ⟨Finset.max'_mem H hH, hy_le⟩⟩
      let v := H_ge.min' hge_ne
      have hv : v ∈ H ∧ y ≤ v := Finset.mem_filter.mp (Finset.min'_mem H_ge hge_ne)
      have hvy_lt : v - y < d' := by
        by_cases hvy0 : v = y
        · have : 1 ≤ d' := le_max_right d 1; omega
        · have hy_lt_v : y < v := lt_of_le_of_ne hv.2 (Ne.symm hvy0)
          let H_lt := H.filter (· < v)
          have hlt_ne : H_lt.Nonempty :=
            ⟨H.min' hH, Finset.mem_filter.mpr ⟨Finset.min'_mem H hH, by omega⟩⟩
          let u := H_lt.max' hlt_ne
          have hu : u ∈ H ∧ u < v := Finset.mem_filter.mp (Finset.max'_mem H_lt hlt_ne)
          have hcons : ∀ z ∈ H, ¬ (u < z ∧ z < v) := fun z hz ⟨_, hzv⟩ ↦ by
            have := Finset.le_max' H_lt z (Finset.mem_filter.mpr ⟨hz, hzv⟩); omega
          have huv := hgap u hu.1 v hv.1 hu.2 hcons
          have huy : u < y := by
            by_contra hyu
            have := Finset.min'_le H_ge u (Finset.mem_filter.mpr ⟨hu.1, by omega⟩); omega
          omega
      refine ⟨⟨v - y, hvy_lt⟩, ?_⟩
      have heq : H.min' hH + k.val + (v - y) = v := by dsimp [y]; omega
      rw [heq]; exact hv.1
    let c : Fin W → Fin d' := fun k ↦ (hnear k).choose
    obtain ⟨s, a, step, hstep, hap⟩ := Nat.isArithProgRamsey_vanDerWaerden d' l c
    refine ⟨H.min' hH + a + s.val, step, hstep, fun i hi ↦ ?_⟩
    obtain ⟨hk_lt, hck⟩ := hap i hi
    have hmem := (hnear ⟨a + i * step, hk_lt⟩).choose_spec
    change H.min' hH + (a + i * step) + (c ⟨a + i * step, hk_lt⟩).val ∈ H at hmem
    rw [hck] at hmem
    have heq : H.min' hH + a + s.val + i * step = H.min' hH + (a + i * step) + s.val := by ring
    rw [heq]; exact hHX hmem

end Set

/-- Separation between AP sets and piecewise syndetic sets: there exists `X : Set ℕ` that contains
arbitrarily long arithmetic progressions (`X.IsAPSet`) yet is not piecewise syndetic. -/
theorem exists_isAPSet_not_isPiecewiseSyndetic :
    ∃ X : Set ℕ, X.IsAPSet ∧ ¬ X.IsPiecewiseSyndetic := by
  let block : ℕ → Set ℕ := fun k ↦ {x | ∃ i < k, x = 4 ^ (k + 1) + i * 2 ^ k}
  let X : Set ℕ := ⋃ k : ℕ, block k
  refine ⟨X, fun l ↦ ⟨4 ^ (l + 1), 2 ^ l, Nat.two_pow_pos l,
      fun i hi ↦ Set.mem_iUnion.mpr ⟨l, i, hi, rfl⟩⟩, ?_⟩
  rintro ⟨d, hd⟩
  let k₀ := d + 1
  let B := 4 ^ (k₀ + 1)
  have hpow_gt : ∀ k ≥ k₀, d < 2 ^ k := fun k hk ↦ by
    have : k < 2 ^ k := Nat.lt_two_pow_self; omega
  have hblock_bounds : ∀ k x, x ∈ block k → 4 ^ (k + 1) ≤ x ∧ x < 4 ^ (k + 1) + 4 ^ k := by
    rintro k x ⟨i, hi, rfl⟩
    have h2k : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← Nat.mul_pow]
    have hi_le : i * 2 ^ k < 4 ^ k := calc
      i * 2 ^ k < k * 2 ^ k := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos k)
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 4 ^ k := h2k
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi_le _⟩
  have h4_step : ∀ k, 4 ^ (k + 1) + 4 ^ k < 4 ^ (k + 2) := fun k ↦ by
    have h1 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    have h2 : 4 ^ (k + 2) = 16 * 4 ^ k := by rw [pow_succ, pow_succ]; ring
    have h3 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    omega
  have hdiff_gt : ∀ x ∈ X, ∀ y ∈ X, B ≤ x → x < y → d < y - x := by
    intro x hx y hy hBx hxy
    rcases Set.mem_iUnion.mp hx with ⟨kx, hkx⟩
    rcases Set.mem_iUnion.mp hy with ⟨ky, hky⟩
    have hkx_ge : k₀ ≤ kx := by
      by_contra hlt
      have := (hblock_bounds kx x hkx).2
      have := h4_step kx
      have : 4 ^ (kx + 2) ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hky_ge : kx ≤ ky := by
      by_contra hlt
      have := (hblock_bounds kx x hkx).1
      have := (hblock_bounds ky y hky).2
      have := h4_step ky
      have : 4 ^ (ky + 2) ≤ 4 ^ (kx + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rcases eq_or_lt_of_le hky_ge with rfl | hkx_lt
    · rcases hkx with ⟨ix, _, rfl⟩
      rcases hky with ⟨iy, _, rfl⟩
      have hixy : ix < iy := by
        by_contra hle
        have := Nat.mul_le_mul_right (2 ^ kx) (show iy ≤ ix by omega); omega
      have hstep : (ix + 1) * 2 ^ kx ≤ iy * 2 ^ kx := Nat.mul_le_mul_right (2 ^ kx) hixy
      have hmul : (ix + 1) * 2 ^ kx = ix * 2 ^ kx + 2 ^ kx := Nat.succ_mul ix (2 ^ kx)
      have := hpow_gt kx hkx_ge; omega
    · have := (hblock_bounds kx x hkx).2
      have := (hblock_bounds ky y hky).1
      have := hpow_gt kx hkx_ge
      have : 2 ^ kx ≤ 4 ^ kx := Nat.pow_le_pow_left (by omega) kx
      have h1 : 4 ^ (kx + 1) = 4 * 4 ^ kx := by rw [pow_succ]; ring
      have h2 : 4 ^ (kx + 2) = 16 * 4 ^ kx := by rw [pow_succ, pow_succ]; ring
      have : 4 ^ (kx + 2) ≤ 4 ^ (ky + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  obtain ⟨H, hHX, hcard, hgap⟩ := hd (B + 2)
  let H_ge := H.filter (B ≤ ·)
  have hcard_ge : 2 ≤ H_ge.card := by
    have hsplit : H = H.filter (· < B) ∪ H_ge := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, H_ge]
      constructor
      · intro hx
        rcases lt_or_ge x B with hlt | hge
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, hge⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hcard_le : H.card ≤ (H.filter (· < B)).card + H_ge.card := calc
      H.card = (H.filter (· < B) ∪ H_ge).card := congrArg Finset.card hsplit
      _ ≤ (H.filter (· < B)).card + H_ge.card := Finset.card_union_le _ _
    have hle : (H.filter (· < B)).card ≤ B :=
      le_trans (Finset.card_le_card (t := Finset.range B) fun x hx ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hx).2) (by simp)
    omega
  have hH_ge_gap : H_ge.HasBoundedGaps d := by
    intro x hx y hy hxy hcons
    rw [Finset.mem_filter] at hx hy
    exact hgap x hx.1 y hy.1 hxy fun z hz ⟨hxz, hzy⟩ ↦
      hcons z (Finset.mem_filter.mpr ⟨hz, by omega⟩) ⟨hxz, hzy⟩
  let x := H_ge.orderEmbOfFin rfl ⟨0, by omega⟩
  let y := H_ge.orderEmbOfFin rfl ⟨1, by omega⟩
  have hx_mem : x ∈ H_ge := Finset.orderEmbOfFin_mem H_ge rfl _
  have hy_mem : y ∈ H_ge := Finset.orderEmbOfFin_mem H_ge rfl _
  have hxy : x < y := (H_ge.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
  have hle_d : y - x ≤ d :=
    (Finset.hasBoundedGaps_iff_orderEmbOfFin H_ge d).mp hH_ge_gap ⟨0, by omega⟩
  have hgt_d : d < y - x :=
    hdiff_gt x (hHX (Finset.mem_filter.mp hx_mem).1) y (hHX (Finset.mem_filter.mp hy_mem).1)
      (Finset.mem_filter.mp hx_mem).2 hxy
  omega

/-- Binary partition lemma for `d`-syndetic sets: if `X` is `d`-syndetic, `X ⊆ X₀ ∪ X₁`, and
`X₀` is not syndetic, then `X₁` is piecewise `d`-syndetic. -/
theorem Set.IsSyndeticWith.isPiecewiseSyndeticWith_of_not_isSyndetic_of_subset_union
    {X X₀ X₁ : Set ℕ} {d : ℕ} (hX : X.IsSyndeticWith d) (hcov : X ⊆ X₀ ∪ X₁)
    (hX₀ : ¬ X₀.IsSyndetic) : X₁.IsPiecewiseSyndeticWith d := by
  have hthick : X₀ᶜ.IsThick := by
    by_contra hnt; exact hX₀ ((Set.isSyndetic_iff_not_isThick_compl X₀).mpr hnt)
  refine (hX.inter_isThick hthick).mono fun x ⟨hxX, hx₀⟩ ↦ ?_
  rcases hcov hxX with h0 | h1
  · exact False.elim (hx₀ h0)
  · exact h1

/-- **Brown's lemma**: for every finite coloring `c : ℕ → Fin r`, some color class
`{x | c x = i}` is piecewise syndetic. -/
theorem brown_lemma {r : ℕ} (c : ℕ → Fin r) :
    ∃ i : Fin r, {x : ℕ | c x = i}.IsPiecewiseSyndetic := by
  classical
  let colorUnion : Finset (Fin r) → Set ℕ := fun A ↦ {x | c x ∈ A}
  have huniv : (colorUnion Finset.univ).IsSyndetic := by
    have heq : colorUnion Finset.univ = Set.univ := by ext x; simp [colorUnion]
    rw [heq]; exact ⟨1, Set.infinite_univ, fun x _ ↦ ⟨x + 1, trivial, by omega, by omega⟩⟩
  let S := (Finset.univ : Finset (Finset (Fin r))).filter (fun A ↦ (colorUnion A).IsSyndetic)
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image S Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  rcases (Finset.mem_filter.mp hA_mem).2 with ⟨d, hAd⟩
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hinf := hAd.1
    rw [hemp] at hinf
    have heq : colorUnion ∅ = ∅ := by ext x; simp [colorUnion]
    rw [heq] at hinf
    exact hinf Set.finite_empty
  obtain ⟨i, hiA⟩ := hA_ne
  have hnot_erase : ¬ (colorUnion (A.erase i)).IsSyndetic := fun hsyn ↦ by
    have hle := hA_min (A.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsyn⟩)
    have hlt := Finset.card_erase_lt_of_mem hiA; omega
  have hcov : colorUnion A ⊆ colorUnion (A.erase i) ∪ {x | c x = i} := fun x hx ↦
    if hci : c x = i then Or.inr hci else Or.inl (Finset.mem_erase.mpr ⟨hci, hx⟩)
  exact ⟨i, d, hAd.isPiecewiseSyndeticWith_of_not_isSyndetic_of_subset_union hcov hnot_erase⟩

private lemma exists_finset_gt_of_isPiecewiseSyndeticWith {X : Set ℕ} {d : ℕ}
    (hX : X.IsPiecewiseSyndeticWith d) (a n : ℕ) :
    ∃ H : Finset ℕ, (H : Set ℕ) ⊆ X ∧ H.card = n ∧ H.HasBoundedGaps d ∧ ∀ x ∈ H, a < x := by
  obtain ⟨H, hHX, hcard, hgap⟩ := hX (a + 1 + n)
  let H_gt := H.filter (a < ·)
  have hle : H.card ≤ (a + 1) + H_gt.card := by
    have hsplit : H = H.filter (· ≤ a) ∪ H_gt := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, H_gt]
      constructor
      · intro hx
        rcases le_or_gt x a with hle | hgt
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr ⟨hx, hgt⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hcard_le : H.card ≤ (H.filter (· ≤ a)).card + H_gt.card := calc
      H.card = (H.filter (· ≤ a) ∪ H_gt).card := congrArg Finset.card hsplit
      _ ≤ (H.filter (· ≤ a)).card + H_gt.card := Finset.card_union_le _ _
    have hle1 : (H.filter (· ≤ a)).card ≤ a + 1 :=
      le_trans (Finset.card_le_card (t := Finset.range (a + 1)) fun x hx ↦
        Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega)) (by simp)
    omega
  have hn_le : n ≤ H_gt.card := by omega
  let H' := (Finset.univ : Finset (Fin n)).image
    (fun j ↦ H_gt.orderEmbOfFin rfl ⟨j.val, lt_of_lt_of_le j.isLt hn_le⟩)
  refine ⟨H', ?_, ?_, (hgap.filter_gt a).image_orderEmbOfFin_take hn_le, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact hHX (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem H_gt rfl _)).1
  · rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      exact Fin.ext (by simpa using congrArg Fin.val ((H_gt.orderEmbOfFin rfl).injective hij))
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem H_gt rfl _)).2

private def triNum (m : ℕ) : ℕ := m * (m + 1) / 2

private lemma triNum_succ (m : ℕ) : triNum (m + 1) = triNum m + (m + 1) := by
  dsimp [triNum]
  have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by omega)]

private lemma triNum_mono {a b : ℕ} (hab : a ≤ b) : triNum a ≤ triNum b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [triNum_succ]; omega

private lemma exists_triBlock (k : ℕ) : ∃ m : ℕ, triNum m ≤ k ∧ k < triNum (m + 1) := by
  induction k with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨m, hlo, hhi⟩
    by_cases hlt : k + 1 < triNum (m + 1)
    · exact ⟨m, by omega, hlt⟩
    · refine ⟨m + 1, by omega, ?_⟩; rw [triNum_succ]; omega

private noncomputable def triIdx (k : ℕ) : ℕ := (exists_triBlock k).choose

private lemma triIdx_spec (k : ℕ) : triNum (triIdx k) ≤ k ∧ k < triNum (triIdx k + 1) :=
  (exists_triBlock k).choose_spec

private lemma triIdx_add (m : ℕ) (j : Fin (m + 1)) : triIdx (triNum m + j.val) = m := by
  have hm' := triIdx_spec (triNum m + j.val)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := triNum_mono (show triIdx (triNum m + j.val) + 1 ≤ m by omega)
    omega
  · have hle := triNum_mono (show m + 1 ≤ triIdx (triNum m + j.val) by omega)
    rw [triNum_succ] at hle
    omega

/-- **Partition regularity of piecewise syndetic sets**: if `X` is piecewise syndetic and finitely
colored by `f : ℕ → Fin r`, then some color class `X ∩ {x | f x = i}` is piecewise syndetic. -/
theorem isPartitionRegular_piecewiseSyndetic :
    Set.IsPartitionRegular {X : Set ℕ | X.IsPiecewiseSyndetic} := by
  classical
  rintro X ⟨d, hX⟩ r f
  let B : ℕ → Finset ℕ := Nat.rec
    ((exists_finset_gt_of_isPiecewiseSyndeticWith hX 0 1).choose)
    (fun m prev ↦ (exists_finset_gt_of_isPiecewiseSyndeticWith hX (prev.sup id) (m + 2)).choose)
  have hB_spec : ∀ m, (∀ x ∈ B m, x ∈ X) ∧ (B m).card = m + 1 ∧
      (B m).HasBoundedGaps d := by
    intro m; cases m with
    | zero =>
      have h := (exists_finset_gt_of_isPiecewiseSyndeticWith hX 0 1).choose_spec
      exact ⟨fun x hx ↦ h.1 hx, h.2.1, h.2.2.1⟩
    | succ m =>
      have h := (exists_finset_gt_of_isPiecewiseSyndeticWith hX ((B m).sup id) (m + 2)).choose_spec
      exact ⟨fun x hx ↦ h.1 hx, h.2.1, h.2.2.1⟩
  have hB_gt : ∀ m, ∀ x ∈ B m, ∀ y ∈ B (m + 1), x < y := by
    intro m x hx y hy
    have h := (exists_finset_gt_of_isPiecewiseSyndeticWith hX ((B m).sup id) (m + 2)).choose_spec
    have hx_le : x ≤ (B m).sup id := Finset.le_sup (f := id) hx
    have hy_gt : (B m).sup id < y := h.2.2.2 y hy
    omega
  have hB_gt_of_lt : ∀ {m₁ m₂}, m₁ < m₂ → ∀ x ∈ B m₁, ∀ y ∈ B m₂, x < y := by
    intro m₁ m₂ hlt
    induction hlt with
    | refl => exact hB_gt m₁
    | @step m' _ ih =>
      intro x hx y hy
      obtain ⟨z, hz⟩ : (B m').Nonempty := Finset.card_pos.mp (by rw [(hB_spec m').2.1]; omega)
      exact lt_trans (ih x hx z hz) (hB_gt m' z hz y hy)
  let seqAt : ∀ m (r : ℕ), r < m + 1 → ℕ := fun m r hr ↦
    (B m).orderEmbOfFin rfl ⟨r, by rw [(hB_spec m).2.1]; exact hr⟩
  let seq : ℕ → ℕ := fun k ↦
    seqAt (triIdx k) (k - triNum (triIdx k)) (by
      have hm := triIdx_spec k
      rw [triNum_succ] at hm; omega)
  have hseq_mem_X : ∀ k, seq k ∈ X := fun k ↦
    (hB_spec (triIdx k)).1 _ (Finset.orderEmbOfFin_mem (B (triIdx k)) rfl _)
  have hseq_block : ∀ m (j : Fin (m + 1)),
      seq (triNum m + j.val) =
          (B m).orderEmbOfFin rfl ⟨j.val, by rw [(hB_spec m).2.1]; exact j.isLt⟩ := by
    intro m j
    have h1 : ∀ m' r' (hr' : r' < m' + 1), m' = m → r' = j.val →
        seqAt m' r' hr' =
            (B m).orderEmbOfFin rfl ⟨j.val, by rw [(hB_spec m).2.1]; exact j.isLt⟩ := by
      rintro _ _ _ rfl rfl; rfl
    exact h1 _ _ (by have hm := triIdx_spec (triNum m + j.val); rw [triNum_succ] at hm; omega)
      (triIdx_add m j) (by rw [triIdx_add m j]; omega)
  have hseq_strict : StrictMono seq := by
    intro k₁ k₂ hk
    have hm₁ := triIdx_spec k₁
    have hm₂ := triIdx_spec k₂
    have hm_le : triIdx k₁ ≤ triIdx k₂ := by
      by_contra hgt
      have hle := triNum_mono (show triIdx k₂ + 1 ≤ triIdx k₁ by omega)
      omega
    rcases eq_or_lt_of_le hm_le with heq | hlt
    · set m := triIdx k₁
      have hm₁' : triNum m ≤ k₁ ∧ k₁ < triNum (m + 1) := hm₁
      have hm₂' : triNum m ≤ k₂ ∧ k₂ < triNum (m + 1) := heq ▸ hm₂
      have hk1 : k₁ = triNum m + (k₁ - triNum m) := by omega
      have hk2 : k₂ = triNum m + (k₂ - triNum m) := by omega
      have hj1 : k₁ - triNum m < m + 1 := by rw [triNum_succ] at hm₁'; omega
      have hj2 : k₂ - triNum m < m + 1 := by rw [triNum_succ] at hm₂'; omega
      rw [hk1, hk2, hseq_block m ⟨k₁ - triNum m, hj1⟩, hseq_block m ⟨k₂ - triNum m, hj2⟩]
      exact (B m).orderEmbOfFin rfl |>.strictMono (by simp [Fin.lt_def]; omega)
    · exact hB_gt_of_lt hlt _ (Finset.orderEmbOfFin_mem (B _) rfl _)
        _ (Finset.orderEmbOfFin_mem (B _) rfl _)
  obtain ⟨i, hi_ps⟩ := brown_lemma (fun k ↦ f (seq k))
  obtain ⟨Y, Z, ⟨e, hY⟩, hZ, hEq⟩ :=
    (Set.isPiecewiseSyndetic_iff_exists_syndetic_inter_thick _).mp hi_ps
  refine ⟨i, e * d, (Set.isPiecewiseSyndeticWith_iff_exists_le_card _ _).2 fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨∅, by simp, le_rfl, Finset.hasBoundedGaps_empty _⟩
  · obtain ⟨y₀, hy₀⟩ := hY.1.nonempty
    let k := n * e
    let y₁ := max y₀ (triNum k)
    let L := y₁ + 2 * k + 2
    obtain ⟨a', ha'Z⟩ := hZ L
    let b0 := a' + y₁
    let m₁ := triIdx b0
    have hm₁ : triNum m₁ ≤ b0 ∧ b0 < triNum (m₁ + 1) := triIdx_spec b0
    have hm₁_ge : k ≤ m₁ := by
      by_contra hm_lt
      have hle := triNum_mono (show m₁ + 1 ≤ k by omega)
      have htk : triNum k ≤ b0 := by dsimp [b0, y₁]; omega
      omega
    have hsub_block : ∃ m b, triNum m ≤ b ∧ b + k ≤ triNum (m + 1) ∧ y₀ ≤ b ∧
        a' ≤ b ∧ b + k ≤ a' + L := by
      rcases le_or_gt (b0 + k) (triNum (m₁ + 1)) with hfit | hno
      · exact ⟨m₁, b0, hm₁.1, hfit, by dsimp [b0, y₁]; omega, by dsimp [b0]; omega,
          by dsimp [b0, L]; omega⟩
      · refine ⟨m₁ + 1, triNum (m₁ + 1), le_rfl, ?_, by dsimp [b0, y₁] at hm₁; omega,
          by dsimp [b0] at hm₁; omega, by dsimp [b0, L] at hno ⊢; omega⟩
        rw [triNum_succ (m₁ + 1)]
        exact Nat.add_le_add_left (le_trans hm₁_ge (Nat.le_add_right m₁ 2)) (triNum (m₁ + 1))
    rcases hsub_block with ⟨m, b, hmb_lo, hmb_hi, hy₀_le, ha'_le, hb_hi⟩
    obtain ⟨K, hK_sub_Y, hK_Ico, hK_card, hK_gaps⟩ :=
      Set.card_filter_Ico_ge_of_syndetic hY hy₀ hy₀_le (n := n)
    refine ⟨K.image seq, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, huK, rfl⟩
      have hu_Ico := hK_Ico u huK
      have hu_Z : u ∈ Z := by
        have hlt_L : u - a' < L := by dsimp [k] at hb_hi; omega
        have heq : u = a' + (u - a') := by omega
        rw [heq]; exact ha'Z (u - a') hlt_L
      have hu_mem : u ∈ Y ∩ Z := ⟨hK_sub_Y huK, hu_Z⟩
      rw [← hEq] at hu_mem
      exact ⟨hseq_mem_X u, hu_mem⟩
    · rw [Finset.card_image_of_injective _ hseq_strict.injective]; exact hK_card
    · intro x hx y hy hxy hcons
      rcases Finset.mem_image.mp hx with ⟨u, huK, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hvK, rfl⟩
      have huv : u < v := hseq_strict.lt_iff_lt.mp hxy
      have huv_le : v - u ≤ e := hK_gaps u huK v hvK huv
        fun w hw ⟨huw, hwv⟩ ↦ hcons (seq w) (Finset.mem_image_of_mem seq hw)
          ⟨hseq_strict huw, hseq_strict hwv⟩
      have hu_Ico := hK_Ico u huK; have hv_Ico := hK_Ico v hvK
      have hu_lt : u - triNum m < m + 1 := by rw [triNum_succ] at hmb_hi; dsimp [k] at hmb_hi; omega
      have hv_lt : v - triNum m < m + 1 := by rw [triNum_succ] at hmb_hi; dsimp [k] at hmb_hi; omega
      have hu_eq : u = triNum m + (u - triNum m) := by omega
      have hv_eq : v = triNum m + (v - triNum m) := by omega
      rw [hu_eq, hv_eq, hseq_block m ⟨u - triNum m, hu_lt⟩, hseq_block m ⟨v - triNum m, hv_lt⟩]
      let iu : Fin (B m).card := ⟨u - triNum m, by rw [(hB_spec m).2.1]; exact hu_lt⟩
      let iv : Fin (B m).card := ⟨v - triNum m, by rw [(hB_spec m).2.1]; exact hv_lt⟩
      have hiuv : iu.val ≤ iv.val := by dsimp [iu, iv]; omega
      have hsub_iv : iv.val - iu.val ≤ e := by dsimp [iu, iv]; omega
      have hdist := Finset.orderEmbOfFin_sub_le_mul_of_hasBoundedGaps (hB_spec m).2.2 hiuv
      exact le_trans hdist (Nat.mul_le_mul_right d hsub_iv)

/-- **Infinitary van der Waerden's theorem**: every finite coloring `c : ℕ → Fin r` has a
monochromatic color class containing arbitrarily long arithmetic progressions. -/
theorem vanDerWaerden_infinitary {r : ℕ} (c : ℕ → Fin r) :
    ∃ i : Fin r, {x : ℕ | c x = i}.IsAPSet :=
  let ⟨i, hi⟩ := brown_lemma c; ⟨i, hi.isAPSet⟩

/-- **Partition regularity of AP sets**: if `X` contains arbitrarily long arithmetic progressions
and is finitely colored by `f : ℕ → Fin r`, then some color class `X ∩ {x | f x = i}` is an
AP set. -/
theorem isPartitionRegular_isAPSet : Set.IsPartitionRegular {X : Set ℕ | X.IsAPSet} := by
  rintro X hX r f
  by_contra hall
  push Not at hall
  have hbound : ∀ i : Fin r, ∃ l : ℕ, ¬ (X ∩ {x | f x = i}).ContainsArithProgOfLength l := by
    intro i; have hi := hall i; rw [Set.mem_ofPred_eq, Set.isAPSet_iff] at hi; push Not at hi
    exact hi
  choose L hL using hbound
  let l := Finset.univ.sup L
  obtain ⟨a, step, hstep, hap⟩ := hX (Nat.vanDerWaerden r l)
  obtain ⟨i, a₀, step₀, hstep₀, hmono⟩ :=
    Nat.isArithProgRamsey_vanDerWaerden r l (fun k ↦ f (a + k.val * step))
  apply hL i
  refine ⟨a + a₀ * step, step₀ * step, Nat.mul_pos hstep₀ hstep, fun j hj ↦ ?_⟩
  obtain ⟨hk_lt, hck⟩ := hmono j (lt_of_lt_of_le hj (Finset.le_sup (f := L) (Finset.mem_univ i)))
  have heq : a + a₀ * step + j * (step₀ * step) = a + (a₀ + j * step₀) * step := by ring
  rw [heq]; exact ⟨hap (a₀ + j * step₀) hk_lt, hck⟩

/-! ### 6. Non-vacuity and non-tautology witnesses -/

/-- Positive non-vacuity witness for `Set.IsSyndetic`: `Set.univ` is syndetic. -/
theorem exists_isSyndetic : ∃ X : Set ℕ, X.IsSyndetic :=
  ⟨Set.univ, 1, Set.infinite_univ, fun x _ ↦ ⟨x + 1, trivial, by omega, by omega⟩⟩

/-- Negative non-tautology witness for `Set.IsSyndetic`: `∅` is not syndetic. -/
theorem exists_not_isSyndetic : ∃ X : Set ℕ, ¬ X.IsSyndetic :=
  ⟨∅, fun ⟨_, h⟩ ↦ h.1 Set.finite_empty⟩

/-- Positive non-vacuity witness for `Set.IsThick`: `Set.univ` is thick. -/
theorem exists_isThick : ∃ X : Set ℕ, X.IsThick :=
  ⟨Set.univ, fun _ ↦ ⟨0, fun _ _ ↦ trivial⟩⟩

/-- Negative non-tautology witness for `Set.IsThick`: the even numbers are not thick. -/
theorem exists_not_isThick : ∃ X : Set ℕ, ¬ X.IsThick := by
  refine ⟨{n : ℕ | Even n}, fun h ↦ ?_⟩
  obtain ⟨a, ha⟩ := h 2
  rcases (by simpa using ha 0 (by omega) : Even a) with ⟨k, hk⟩
  rcases ha 1 (by omega) with ⟨m, hm⟩
  omega

/-- Positive non-vacuity witness for `Set.IsPiecewiseSyndetic`: `Set.univ`. -/
theorem exists_isPiecewiseSyndetic : ∃ X : Set ℕ, X.IsPiecewiseSyndetic :=
  let ⟨X, hX⟩ := exists_isSyndetic; ⟨X, hX.isPiecewiseSyndetic⟩

/-- Negative non-tautology witness for `Set.IsPiecewiseSyndetic`: `∅`. -/
theorem exists_not_isPiecewiseSyndetic : ∃ X : Set ℕ, ¬ X.IsPiecewiseSyndetic :=
  ⟨∅, fun h ↦ h.infinite Set.finite_empty⟩

/-- Positive non-vacuity witness for `Set.IsAPSet`: `Set.univ`. -/
theorem exists_isAPSet : ∃ X : Set ℕ, X.IsAPSet :=
  let ⟨X, hX⟩ := exists_isPiecewiseSyndetic; ⟨X, hX.isAPSet⟩

/-- Negative non-tautology witness for `Set.IsAPSet`: `{0}`. -/
theorem exists_not_isAPSet : ∃ X : Set ℕ, ¬ X.IsAPSet := by
  refine ⟨{0}, fun h ↦ ?_⟩
  obtain ⟨a, d, hd, hap⟩ := h 2
  have h0 : a = 0 := by simpa using hap 0 (by omega)
  have h1 : a + d = 0 := by simpa using hap 1 (by omega)
  omega

/-- Positive non-vacuity witness for `Finset.HasBoundedGaps`: `{0, 1, 2}`. -/
theorem exists_hasBoundedGaps : ∃ H : Finset ℕ, 2 ≤ H.card ∧ H.HasBoundedGaps 1 :=
  ⟨Finset.Icc 0 2, by decide, Finset.hasBoundedGaps_Icc 0 2 le_rfl⟩

/-- Negative non-tautology witness for `Finset.HasBoundedGaps`: `{0, 3}`. -/
theorem exists_not_hasBoundedGaps : ∃ H : Finset ℕ, ¬ H.HasBoundedGaps 1 :=
  ⟨{0, 3}, fun h ↦ by
    have := (Finset.hasBoundedGaps_pair_iff (a := 0) (b := 3) (by omega)).mp h; omega⟩
