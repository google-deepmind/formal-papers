module

public import Mathlib.Data.Finset.Lattice.Fold
public import TauCeti.Data.EReal.Operations

/-!
# Galois Insertion of `ℝ≥0∞` and Upper-Extended Inclusion `WithTop ℝ` in `EReal`

This module establishes the order-theoretic adjunction between nonnegative truncation
`EReal.toENNReal` and the coercion `ENNReal.toEReal`, together with complete-lattice preservation
laws for both maps and binary/finite lattice preservation for `WithTop.toEReal`.

## Main declarations

* `EReal.galoisInsertionToENNReal`, `EReal.galoisInsertionToENNReal_def`,
  `EReal.galoisInsertionToENNReal_gc`, `EReal.galoisInsertionToENNReal_choice`: Galois insertion of
  `ℝ≥0∞` into `EReal`.
* `EReal.toENNReal_iSup`, `EReal.toENNReal_sSup`, `EReal.toENNReal_sSup_image`,
  `EReal.toENNReal_sup`, `EReal.toENNReal_iInf`, `EReal.toENNReal_sInf`,
  `EReal.toENNReal_sInf_image`, `EReal.toENNReal_inf`: unconditional preservation of arbitrary and
  binary suprema and infima by `EReal.toENNReal`.
* `EReal.coe_ennreal_sInf`, `EReal.coe_ennreal_sInf_image`, `EReal.coe_ennreal_iSup`,
  `EReal.coe_ennreal_sSup`, `EReal.coe_ennreal_sSup_image`, `EReal.coe_ennreal_sSup_empty_ne`,
  `EReal.coe_ennreal_sup`, `EReal.coe_ennreal_inf`: lattice preservation and empty-supremum
  non-preservation witness for the coercion `ℝ≥0∞ → EReal`.
* `WithTop.toERealOrderEmbedding`, `WithTop.toERealOrderEmbedding_def`,
  `WithTop.toERealOrderEmbedding_apply`: bundled order embedding `WithTop ℝ ↪o EReal`.
* `WithTop.range_toEReal`, `WithTop.range_toEReal_eq_Ioi`, `WithTop.toEReal_zero`,
  `WithTop.toEReal_one`, `WithTop.toEReal_sup`, `WithTop.toEReal_inf`,
  `WithTop.toEReal_finsetSup'`, `WithTop.toEReal_finsetSup'_eq_biSup`,
  `WithTop.toEReal_finsetInf`, `WithTop.toEReal_finsetInf_eq_biInf`: range, constants, and finite
  lattice preservation for `WithTop.toEReal`.

## References

* Ivan Y. Tyukin, Bogdan Grechuk, Evgeny M. Mirkes, Alexander N. Gorban, *When fractional quasi
  p-norms concentrate*, arXiv:2505.19635 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal

namespace EReal

/-- `EReal.toENNReal` and `ENNReal.toEReal` form a Galois insertion. -/
noncomputable def galoisInsertionToENNReal :
    GaloisInsertion EReal.toENNReal ENNReal.toEReal :=
  GaloisInsertion.monotoneIntro
    (fun _ _ h ↦ coe_ennreal_le_coe_ennreal_iff.2 h)
    (fun _ _ h ↦ toENNReal_le_toENNReal h)
    (fun _ ↦ toENNReal_le_iff.1 le_rfl)
    (fun _ ↦ toENNReal_coe)

/-- Explicit formula for `EReal.galoisInsertionToENNReal`. -/
theorem galoisInsertionToENNReal_def :
    galoisInsertionToENNReal =
      GaloisInsertion.monotoneIntro
        (fun _ _ h ↦ coe_ennreal_le_coe_ennreal_iff.2 h)
        (fun _ _ h ↦ toENNReal_le_toENNReal h)
        (fun _ ↦ toENNReal_le_iff.1 le_rfl)
        (fun _ ↦ toENNReal_coe) :=
  rfl

/-- Underlying Galois connection of `EReal.galoisInsertionToENNReal`. -/
theorem galoisInsertionToENNReal_gc :
    galoisInsertionToENNReal.gc = gc_toENNReal_coe :=
  rfl

/-- Choice component of `EReal.galoisInsertionToENNReal`. -/
@[simp, grind =]
theorem galoisInsertionToENNReal_choice (x : EReal) (hx : (x.toENNReal : EReal) ≤ x) :
    galoisInsertionToENNReal.choice x hx = x.toENNReal :=
  rfl

/-- `EReal.toENNReal` commutes with arbitrary indexed suprema. -/
theorem toENNReal_iSup {ι : Sort*} (f : ι → EReal) :
    (⨆ i, f i).toENNReal = ⨆ i, (f i).toENNReal :=
  gc_toENNReal_coe.l_iSup

/-- `EReal.toENNReal` carries set suprema to bounded indexed suprema. -/
theorem toENNReal_sSup (s : Set EReal) :
    (sSup s).toENNReal = ⨆ x ∈ s, x.toENNReal :=
  gc_toENNReal_coe.l_sSup

/-- `EReal.toENNReal` commutes with `sSup` via direct image. -/
theorem toENNReal_sSup_image (s : Set EReal) :
    (sSup s).toENNReal = sSup (EReal.toENNReal '' s) :=
  gc_toENNReal_coe.l_sSup_eq_sSup_image

/-- `EReal.toENNReal` preserves binary suprema. -/
theorem toENNReal_sup (x y : EReal) :
    (x ⊔ y).toENNReal = x.toENNReal ⊔ y.toENNReal :=
  gc_toENNReal_coe.l_sup

/-- `EReal.toENNReal` commutes with arbitrary indexed infima. -/
theorem toENNReal_iInf {ι : Sort*} (f : ι → EReal) :
    (⨅ i, f i).toENNReal = ⨅ i, (f i).toENNReal := by
  rcases le_or_gt 0 (⨅ i, f i) with h | h
  · apply coe_ennreal_injective
    rw [coe_toENNReal h, coe_ennreal_iInf]
    exact iInf_congr fun i ↦ (coe_toENNReal (h.trans (iInf_le f i))).symm
  · have hex : ∃ i, ¬ 0 ≤ f i := not_forall.1 fun hall ↦ h.not_ge (le_iInf hall)
    obtain ⟨i, hi⟩ := hex
    rw [toENNReal_of_nonpos h.le]
    symm
    exact le_antisymm
      ((iInf_le (fun j ↦ (f j).toENNReal) i).trans_eq (toENNReal_of_nonpos (le_of_not_ge hi)))
      zero_le

/-- `EReal.toENNReal` carries set infima to bounded indexed infima. -/
theorem toENNReal_sInf (s : Set EReal) :
    (sInf s).toENNReal = ⨅ x ∈ s, x.toENNReal := by
  simp only [sInf_eq_iInf, toENNReal_iInf]

/-- `EReal.toENNReal` commutes with `sInf` via direct image. -/
theorem toENNReal_sInf_image (s : Set EReal) :
    (sInf s).toENNReal = sInf (EReal.toENNReal '' s) := by
  rw [sInf_image, toENNReal_sInf]

/-- `EReal.toENNReal` preserves binary infima. -/
theorem toENNReal_inf (x y : EReal) :
    (x ⊓ y).toENNReal = x.toENNReal ⊓ y.toENNReal :=
  Monotone.map_inf (fun _ _ h ↦ toENNReal_le_toENNReal h) x y

/-- Coercion `ℝ≥0∞ → EReal` carries set infima to bounded indexed infima. -/
theorem coe_ennreal_sInf (s : Set ℝ≥0∞) :
    ((sInf s : ℝ≥0∞) : EReal) = ⨅ x ∈ s, (x : EReal) := by
  simp only [sInf_eq_iInf, coe_ennreal_iInf]

/-- Coercion `ℝ≥0∞ → EReal` commutes with `sInf` via direct image. -/
theorem coe_ennreal_sInf_image (s : Set ℝ≥0∞) :
    ((sInf s : ℝ≥0∞) : EReal) = sInf (((↑) : ℝ≥0∞ → EReal) '' s) := by
  rw [sInf_image, coe_ennreal_sInf]

/-- Coercion `ℝ≥0∞ → EReal` commutes with nonempty indexed suprema. -/
@[norm_cast]
theorem coe_ennreal_iSup {ι : Sort*} [Nonempty ι] (f : ι → ℝ≥0∞) :
    ((⨆ i, f i : ℝ≥0∞) : EReal) = ⨆ i, (f i : EReal) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 : (0 : EReal) ≤ ⨆ i, (f i : EReal) :=
    (coe_ennreal_nonneg (f i₀)).trans (le_iSup (fun i ↦ (f i : EReal)) i₀)
  rw [← coe_toENNReal h0, toENNReal_iSup]
  simp only [toENNReal_coe]

/-- Coercion `ℝ≥0∞ → EReal` carries nonempty set suprema to bounded indexed suprema. -/
theorem coe_ennreal_sSup {s : Set ℝ≥0∞} (hs : s.Nonempty) :
    ((sSup s : ℝ≥0∞) : EReal) = ⨆ x ∈ s, (x : EReal) := by
  have : Nonempty s := hs.to_subtype
  rw [sSup_eq_iSup', coe_ennreal_iSup, iSup_subtype'' s (fun x : ℝ≥0∞ ↦ (x : EReal))]

/-- Coercion `ℝ≥0∞ → EReal` commutes with `sSup` on nonempty sets via direct image. -/
theorem coe_ennreal_sSup_image {s : Set ℝ≥0∞} (hs : s.Nonempty) :
    ((sSup s : ℝ≥0∞) : EReal) = sSup (((↑) : ℝ≥0∞ → EReal) '' s) := by
  rw [sSup_image, coe_ennreal_sSup hs]

/-- Sharp boundary witness on the empty set: `((sSup ∅ : ℝ≥0∞) : EReal) = 0 ≠ ⊥ = ⨆ x ∈ ∅, x`,
showing that `s.Nonempty` cannot be omitted in `EReal.coe_ennreal_sSup`. -/
theorem coe_ennreal_sSup_empty_ne :
    ((sSup (∅ : Set ℝ≥0∞) : ℝ≥0∞) : EReal) ≠ ⨆ x ∈ (∅ : Set ℝ≥0∞), (x : EReal) := by
  simp

/-- Coercion `ℝ≥0∞ → EReal` preserves binary suprema. -/
@[simp, norm_cast]
theorem coe_ennreal_sup (x y : ℝ≥0∞) :
    ((x ⊔ y : ℝ≥0∞) : EReal) = (x : EReal) ⊔ (y : EReal) :=
  coe_ennreal_strictMono.monotone.map_sup x y

/-- Coercion `ℝ≥0∞ → EReal` preserves binary infima. -/
@[simp, norm_cast]
theorem coe_ennreal_inf (x y : ℝ≥0∞) :
    ((x ⊓ y : ℝ≥0∞) : EReal) = (x : EReal) ⊓ (y : EReal) :=
  coe_ennreal_strictMono.monotone.map_inf x y

end EReal

namespace WithTop

/-- Bundled order embedding of `WithTop ℝ` into `EReal` via `WithTop.toEReal`. -/
def toERealOrderEmbedding : WithTop ℝ ↪o EReal where
  toFun := WithTop.toEReal
  inj' := toEReal_injective
  map_rel_iff' := toEReal_le_toEReal_iff

/-- Explicit constructor characterization of `WithTop.toERealOrderEmbedding`. -/
theorem toERealOrderEmbedding_def :
    toERealOrderEmbedding =
      ⟨⟨WithTop.toEReal, toEReal_injective⟩, toEReal_le_toEReal_iff⟩ :=
  rfl

/-- Applying `WithTop.toERealOrderEmbedding` evaluates `WithTop.toEReal`. -/
@[simp, grind =]
theorem toERealOrderEmbedding_apply (x : WithTop ℝ) :
    toERealOrderEmbedding x = x.toEReal :=
  rfl

/-- The range of `WithTop.toEReal` consists of all extended reals different from `⊥`. -/
theorem range_toEReal : Set.range WithTop.toEReal = {x : EReal | x ≠ ⊥} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact toEReal_ne_bot y
  · intro hx
    induction x with
    | bot => exact (hx rfl).elim
    | coe r => exact ⟨(r : WithTop ℝ), toEReal_coe r⟩
    | top => exact ⟨⊤, toEReal_top⟩

/-- The range of `WithTop.toEReal` is the open upper ray `Set.Ioi ⊥`. -/
theorem range_toEReal_eq_Ioi : Set.range WithTop.toEReal = Set.Ioi ⊥ := by
  rw [range_toEReal]
  ext x
  exact bot_lt_iff_ne_bot.symm

/-- `WithTop.toEReal` maps `0` to `0`. -/
@[simp]
theorem toEReal_zero : (0 : WithTop ℝ).toEReal = 0 := by
  rw [← WithTop.coe_zero, toEReal_coe, EReal.coe_zero]

/-- `WithTop.toEReal` maps `1` to `1`. -/
@[simp]
theorem toEReal_one : (1 : WithTop ℝ).toEReal = 1 := by
  rw [← WithTop.coe_one, toEReal_coe, EReal.coe_one]

/-- `WithTop.toEReal` preserves binary suprema. -/
@[simp]
theorem toEReal_sup (x y : WithTop ℝ) :
    (x ⊔ y).toEReal = x.toEReal ⊔ y.toEReal :=
  toERealOrderEmbedding.monotone.map_sup x y

/-- `WithTop.toEReal` preserves binary infima. -/
@[simp]
theorem toEReal_inf (x y : WithTop ℝ) :
    (x ⊓ y).toEReal = x.toEReal ⊓ y.toEReal :=
  toERealOrderEmbedding.monotone.map_inf x y

/-- `WithTop.toEReal` commutes with nonempty finite suprema `Finset.sup'`. -/
theorem toEReal_finsetSup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → WithTop ℝ) :
    (s.sup' hs f).toEReal = s.sup' hs (fun i ↦ (f i).toEReal) :=
  Finset.apply_sup'_eq_sup'_comp hs WithTop.toEReal toEReal_sup

/-- `WithTop.toEReal` sends nonempty finite suprema `Finset.sup'` to bounded complete-lattice
suprema `⨆ i ∈ s, (f i).toEReal` in `EReal`. -/
theorem toEReal_finsetSup'_eq_biSup {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → WithTop ℝ) :
    (s.sup' hs f).toEReal = ⨆ i ∈ s, (f i).toEReal := by
  rw [toEReal_finsetSup', Finset.sup'_eq_sup, Finset.sup_eq_iSup]

/-- `WithTop.toEReal` commutes with finite infima `Finset.inf`. -/
theorem toEReal_finsetInf {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ) :
    (s.inf f).toEReal = s.inf (fun i ↦ (f i).toEReal) :=
  Finset.apply_inf_eq_inf_comp WithTop.toEReal toEReal_inf toEReal_top

/-- `WithTop.toEReal` sends finite infima `Finset.inf` to bounded complete-lattice infima
`⨅ i ∈ s, (f i).toEReal` in `EReal`. -/
theorem toEReal_finsetInf_eq_biInf {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ) :
    (s.inf f).toEReal = ⨅ i ∈ s, (f i).toEReal := by
  rw [toEReal_finsetInf, Finset.inf_eq_iInf]

end WithTop

end
