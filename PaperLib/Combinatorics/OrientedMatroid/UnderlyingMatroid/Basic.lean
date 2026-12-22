module

public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.OrientedMatroid.Chirotope

import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.GroupTheory.Perm.Fin

/-!
# Underlying Matroids and Elementary Operations on Chirotopes

This module constructs the underlying finite matroid `χ.toMatroid` of a Grassmann–Plücker
chirotope `χ : OrientedMatroid.Chirotope E r` and establishes invariance and minor-correspondence
theorems for negation, rank reindexing, reorientation, ground equivalences, single-element
deletion, and single-element contraction.

## Main declarations

- **Underlying matroid**: `OrientedMatroid.Chirotope.toMatroid`,
  `OrientedMatroid.Chirotope.toMatroid_ground`, `OrientedMatroid.Chirotope.toMatroid_finite`,
  `OrientedMatroid.Chirotope.toMatroid_isBase_iff`,
  `OrientedMatroid.Chirotope.toMatroid_isBase_range_iff`,
  `OrientedMatroid.Chirotope.toMatroid_eRank`, `OrientedMatroid.Chirotope.toMatroid_rank`,
  `OrientedMatroid.Chirotope.toMatroid_indep_iff`, `OrientedMatroid.Chirotope.neg_toMatroid`,
  `OrientedMatroid.Chirotope.castRank`, `OrientedMatroid.Chirotope.castRank_rfl`,
  `OrientedMatroid.Chirotope.castRank_toMatroid`,
  `OrientedMatroid.Chirotope.injective_of_ne_zero`,
  `OrientedMatroid.Chirotope.rank_le_card`,
  `OrientedMatroid.Chirotope.grassmannPlucker_nonpos`,
  `OrientedMatroid.Chirotope.grassmannPlucker_eq_of_zero`.
- **Chirotope operations**: `OrientedMatroid.Chirotope.reorient`,
  `OrientedMatroid.Chirotope.reorient_apply`, `OrientedMatroid.Chirotope.reorient_toMatroid`,
  `OrientedMatroid.Chirotope.mapEquiv`, `OrientedMatroid.Chirotope.mapEquiv_apply`,
  `OrientedMatroid.Chirotope.mapEquiv_toMatroid_eq`,
  `OrientedMatroid.Chirotope.mapEquiv_toMatroid_isIso`,
  `OrientedMatroid.Chirotope.deleteElem`, `OrientedMatroid.Chirotope.deleteElem_apply`,
  `OrientedMatroid.Chirotope.deleteElem_toMatroid_isIso`,
  `OrientedMatroid.Chirotope.contractElem`, `OrientedMatroid.Chirotope.contractElem_apply`,
  `OrientedMatroid.Chirotope.contractElem_toMatroid_isIso`.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrientedMatroid

open scoped Matroid

namespace Chirotope

section Helpers

private lemma comp_prependTwo {α β : Type*} {r : ℕ} (hr : 2 ≤ r) (f : α → β) (a b : α)
    (γ : Fin (r - 2) → α) :
    f ∘ prependTwo a b γ = prependTwo (f a) (f b) (f ∘ γ) := by
  ext i
  rcases lt_or_ge i.val 2 with hlt | hge
  · interval_cases hi : i.val
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]; simp [prependTwo_zero hr]
    · have hi1 : i = ⟨1, by omega⟩ := Fin.ext hi
      rw [hi1]; simp [prependTwo_one hr]
  · let k : Fin (r - 2) := ⟨i.val - 2, by omega⟩
    have hi2 : i = ⟨k.val + 2, by omega⟩ := Fin.ext (by simp [k]; omega)
    rw [hi2, Function.comp_apply, prependTwo_add_two hr, prependTwo_add_two hr]; rfl

private lemma prependTwo_swap01 {α : Type*} {r : ℕ} (hr : 2 ≤ r) (a b : α)
    (γ : Fin (r - 2) → α) :
    prependTwo a b γ = prependTwo b a γ ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  ext i
  rcases lt_or_ge i.val 2 with hlt | hge
  · interval_cases hi : i.val
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]; simp [prependTwo_zero hr, prependTwo_one hr, Equiv.swap_apply_left]
    · have hi1 : i = ⟨1, by omega⟩ := Fin.ext hi
      rw [hi1]; simp [prependTwo_zero hr, prependTwo_one hr, Equiv.swap_apply_right]
  · let k : Fin (r - 2) := ⟨i.val - 2, by omega⟩
    have hi2 : i = ⟨k.val + 2, by omega⟩ := Fin.ext (by simp [k]; omega)
    have hne0 : (⟨k.val + 2, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    have hne1 : (⟨k.val + 2, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [hi2, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1,
      prependTwo_add_two hr, prependTwo_add_two hr]

private lemma signType_eq_of_iff (x y : SignType) (h1 : 0 ≤ x ↔ 0 ≤ y) (h2 : x ≤ 0 ↔ y ≤ 0) :
    x = y := by
  revert x y h1 h2; decide

private lemma signType_nonpos_of_neg_nonneg {x : SignType} : 0 ≤ -x → x ≤ 0 := by
  revert x; decide

private lemma signType_neg_nonneg_of_nonpos {x : SignType} : x ≤ 0 → 0 ≤ -x := by
  revert x; decide

private lemma signType_nonpos_of_neg_one_mul_nonneg {x : SignType} : 0 ≤ -1 * x → x ≤ 0 := by
  revert x; decide

private lemma signType_neg_one_mul_nonneg_of_nonpos {x : SignType} : x ≤ 0 → 0 ≤ -1 * x := by
  revert x; decide

private lemma exists_perm_of_range_eq {E : Type*} {r : ℕ} {f g : Fin r → E}
    (hf : Function.Injective f) (hg : Function.Injective g) (hr : Set.range f = Set.range g) :
    ∃ σ : Equiv.Perm (Fin r), g = f ∘ σ := by
  let ef := Equiv.ofInjective f hf
  let eg := Equiv.ofInjective g hg
  let σ : Equiv.Perm (Fin r) := eg.trans ((Set.equivOfEq hr.symm).trans ef.symm)
  refine ⟨σ, funext fun i ↦ ?_⟩
  have hmem : g i ∈ Set.range f := hr ▸ ⟨i, rfl⟩
  exact (congr_arg Subtype.val (ef.apply_symm_apply ⟨g i, hmem⟩)).symm

end Helpers

section UnderlyingMatroid

variable {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}

/-- Any `r`-tuple on which `χ` is nonzero is injective. -/
theorem injective_of_ne_zero (χ : Chirotope E r) {f : Fin r → E} (hf : χ f ≠ 0) :
    Function.Injective f := by
  by_contra hnot
  exact hf (χ.toFun_eq_zero_of_not_injective hnot)

/-- Every chirotope of rank `r` on a finite type `E` satisfies `r ≤ Fintype.card E`. -/
theorem rank_le_card (χ : Chirotope E r) : r ≤ Fintype.card E := by
  obtain ⟨x, hx⟩ := χ.not_all_zero
  simpa using Fintype.card_le_of_injective x (χ.injective_of_ne_zero hx)

private lemma sign_units_ne_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SignType.sign (Equiv.Perm.sign σ : ℤ) ≠ 0 :=
  sign_ne_zero.mpr (Units.ne_zero _)

private lemma ne_zero_iff_of_range_eq (χ : Chirotope E r) {f g : Fin r → E}
    (hf : Function.Injective f) (hg : Function.Injective g) (hr : Set.range f = Set.range g) :
    χ f ≠ 0 ↔ χ g ≠ 0 := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_range_eq hf hg hr
  rw [χ.alternating σ f]
  exact ⟨mul_ne_zero (sign_units_ne_zero σ), right_ne_zero_of_mul⟩

/-- Nonpositive form of the 3-term Grassmann–Plücker sign condition. -/
theorem grassmannPlucker_nonpos (χ : Chirotope E r) (hr : 2 ≤ r) (a b c d : E)
    (γ : Fin (r - 2) → E)
    (h1 : χ (prependTwo a d γ) * χ (prependTwo b c γ) ≤ 0)
    (h2 : χ (prependTwo c d γ) * χ (prependTwo a b γ) ≤ 0) :
    χ (prependTwo a c γ) * χ (prependTwo b d γ) ≤ 0 := by
  by_contra hnot
  have hpos : 0 < χ (prependTwo a c γ) * χ (prependTwo b d γ) := lt_of_not_ge hnot
  have hne : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have ht1 : 0 ≤ χ (prependTwo a d γ) * χ (prependTwo c b γ) := by
    rw [prependTwo_swap01 hr c b γ, χ.apply_comp_swap hne, mul_neg]
    exact signType_neg_nonneg_of_nonpos h1
  have ht2 : χ (prependTwo a b γ) * χ (prependTwo c d γ) = 0 := by
    have hge := χ.grassmannPlucker hr a c b d γ ht1 (by simpa [mul_comm] using hpos.le)
    exact le_antisymm (by simpa [mul_comm] using h2) hge
  have ht2' : 0 ≤ χ (prependTwo d c γ) * χ (prependTwo a b γ) := by
    rw [prependTwo_swap01 hr d c γ, χ.apply_comp_swap hne, neg_mul,
      mul_comm (χ (prependTwo c d γ)), ht2, neg_zero]
  have ht1' : 0 ≤ χ (prependTwo b c γ) * χ (prependTwo d a γ) := by
    rw [prependTwo_swap01 hr d a γ, χ.apply_comp_swap hne, mul_neg, mul_comm (χ (prependTwo b c γ))]
    exact signType_neg_nonneg_of_nonpos h1
  have hcon := χ.grassmannPlucker hr d a b c γ ht2' ht1'
  rw [prependTwo_swap01 hr d b γ, χ.apply_comp_swap hne, neg_mul,
    mul_comm (χ (prependTwo b d γ))] at hcon
  exact absurd (signType_nonpos_of_neg_nonneg hcon) hnot

/-- Whenever the middle 3-term Grassmann–Plücker factor `χ (prependTwo a b γ)` vanishes, the two
remaining product terms are equal. -/
theorem grassmannPlucker_eq_of_zero (χ : Chirotope E r) (hr : 2 ≤ r) (a b c d : E)
    (γ : Fin (r - 2) → E) (hz : χ (prependTwo a b γ) = 0) :
    χ (prependTwo a d γ) * χ (prependTwo b c γ) = χ (prependTwo a c γ) * χ (prependTwo b d γ) := by
  have hne : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hba0 : χ (prependTwo b a γ) = 0 := by
    rw [prependTwo_swap01 hr b a γ, χ.apply_comp_swap hne, hz, neg_zero]
  have hcdab : χ (prependTwo c d γ) * χ (prependTwo a b γ) = 0 := by rw [hz, mul_zero]
  refine signType_eq_of_iff _ _ ⟨fun h1 ↦ χ.grassmannPlucker hr a b c d γ h1 (by rw [hcdab]),
    fun h3 ↦ by
      simpa [mul_comm] using χ.grassmannPlucker hr b a c d γ
        (by simpa [mul_comm] using h3) (by rw [hba0, mul_zero])⟩
    ⟨fun h1 ↦ by
      have h := χ.grassmannPlucker hr a d c b γ (by rw [hz, zero_mul]) (by
        rw [prependTwo_swap01 hr c b γ, χ.apply_comp_swap hne, neg_mul,
          mul_comm (χ (prependTwo b c γ))]
        exact signType_neg_nonneg_of_nonpos h1)
      rw [prependTwo_swap01 hr d b γ, χ.apply_comp_swap hne, mul_neg] at h
      exact signType_nonpos_of_neg_nonneg h,
    fun h3 ↦ by
      have h := χ.grassmannPlucker hr a c d b γ (by rw [hz, zero_mul]) (by
        rw [prependTwo_swap01 hr d b γ, χ.apply_comp_swap hne, neg_mul,
          mul_comm (χ (prependTwo b d γ))]
        exact signType_neg_nonneg_of_nonpos h3)
      rw [prependTwo_swap01 hr c b γ, χ.apply_comp_swap hne, mul_neg] at h
      exact signType_nonpos_of_neg_nonneg h⟩

/-- The underlying finite matroid of a rank-`r` chirotope `χ : Chirotope E r`, whose ground set is
`Set.univ : Set E` and whose bases are the images `Set.range f` of `r`-tuples `f : Fin r → E` with
`χ f ≠ 0`. -/
def toMatroid (χ : Chirotope E r) : Matroid E :=
  Matroid.ofIsBaseOfFinite Set.finite_univ
    (fun B ↦ ∃ f : Fin r → E, Set.range f = B ∧ χ f ≠ 0)
    (let ⟨x, hx⟩ := χ.not_all_zero; ⟨Set.range x, x, rfl, hx⟩)
    (by
      rintro B₁ B₂ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩ a ⟨⟨i₀, ha⟩, ha_not⟩
      have hfinj : Function.Injective f := χ.injective_of_ne_zero hf
      obtain ⟨k, hfk, _⟩ := χ.hasBasisExchange hf hg i₀
      refine ⟨g k, ⟨⟨k, rfl⟩, fun hmem ↦ ?_⟩, Function.update f i₀ (g k), ?_, hfk⟩
      · obtain ⟨j, hj⟩ := hmem
        have hj_ne : j ≠ i₀ := fun heq ↦ ha_not ⟨k, hj ▸ ha ▸ heq ▸ rfl⟩
        exact hfk (χ.toFun_eq_zero_of_not_injective fun hinj ↦ hj_ne (hinj (by
          rw [Function.update_of_ne hj_ne, Function.update_self, hj])))
      · ext y
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨j, rfl⟩
          by_cases hj : j = i₀
          · rw [hj, Function.update_self]; left; rfl
          · right; refine ⟨⟨j, (Function.update_of_ne hj (g k) f).symm⟩, ?_⟩
            rw [Function.update_of_ne hj, ← ha]
            exact fun heq ↦ hj (hfinj heq)
        · rintro (rfl | ⟨⟨j, rfl⟩, hne⟩)
          · exact ⟨i₀, Function.update_self i₀ (g k) f⟩
          · have hj : j ≠ i₀ := fun heq ↦ hne (heq ▸ ha)
            exact ⟨j, Function.update_of_ne hj (g k) f⟩)
    (fun _ _ ↦ Set.subset_univ _)

/-- The ground set of `χ.toMatroid` is `Set.univ`. -/
@[simp, grind =]
theorem toMatroid_ground (χ : Chirotope E r) : χ.toMatroid.E = Set.univ := rfl

/-- The underlying matroid `χ.toMatroid` has a finite ground set. -/
instance toMatroid_finite (χ : Chirotope E r) : χ.toMatroid.Finite :=
  ⟨Set.finite_univ⟩

/-- Base characterization of `χ.toMatroid`: `B` is a base iff `B = Set.range f` for some `f` with
`χ f ≠ 0`. -/
theorem toMatroid_isBase_iff (χ : Chirotope E r) {B : Set E} :
    χ.toMatroid.IsBase B ↔ ∃ f : Fin r → E, Set.range f = B ∧ χ f ≠ 0 := Iff.rfl

/-- For any injective `r`-tuple `f : Fin r → E`, `Set.range f` is a base of `χ.toMatroid` if and
only if `χ f ≠ 0`. -/
theorem toMatroid_isBase_range_iff (χ : Chirotope E r) {f : Fin r → E} (hf : Function.Injective f) :
    χ.toMatroid.IsBase (Set.range f) ↔ χ f ≠ 0 := by
  rw [toMatroid_isBase_iff]
  refine ⟨fun ⟨g, hr, hg⟩ ↦ ?_, fun h ↦ ⟨f, rfl, h⟩⟩
  exact (χ.ne_zero_iff_of_range_eq hf (χ.injective_of_ne_zero hg) hr.symm).mpr hg

/-- The extended rank `χ.toMatroid.eRank` equals `r`. -/
@[simp]
theorem toMatroid_eRank (χ : Chirotope E r) : χ.toMatroid.eRank = r := by
  obtain ⟨f, hf⟩ := χ.not_all_zero
  have hB : χ.toMatroid.IsBase (Set.range f) := χ.toMatroid_isBase_iff.mpr ⟨f, rfl, hf⟩
  rw [← hB.encard_eq_eRank, (χ.injective_of_ne_zero hf).encard_range, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]

/-- The natural-number rank `χ.toMatroid.rank` equals `r`. -/
@[simp]
theorem toMatroid_rank (χ : Chirotope E r) : χ.toMatroid.rank = r := by
  rw [Matroid.rank_def, χ.toMatroid_eRank, ENat.toNat_natCast]

/-- Independence characterization of `χ.toMatroid`: `I` is independent iff `I ⊆ Set.range f` for
some `f : Fin r → E` with `χ f ≠ 0`. -/
theorem toMatroid_indep_iff (χ : Chirotope E r) {I : Set E} :
    χ.toMatroid.Indep I ↔ ∃ f : Fin r → E, I ⊆ Set.range f ∧ χ f ≠ 0 := by
  rw [Matroid.indep_iff]
  simp_rw [toMatroid_isBase_iff]
  exact ⟨fun ⟨B, ⟨f, hrf, hf⟩, hIB⟩ ↦ ⟨f, hrf ▸ hIB, hf⟩,
    fun ⟨f, hIf, hf⟩ ↦ ⟨Set.range f, ⟨f, rfl, hf⟩, hIf⟩⟩

/-- Negating a chirotope preserves its underlying matroid. -/
@[simp]
theorem neg_toMatroid (χ : Chirotope E r) : (-χ).toMatroid = χ.toMatroid := by
  refine Matroid.ext_isBase rfl fun B _ ↦ ?_
  simp only [toMatroid_isBase_iff]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [show (-χ) f = -χ f from neg_apply χ f, ne_eq, ne_eq, SignType.neg_eq_zero_iff]

/-- Reindexing the rank parameter along a proof `r = s` yields an equal underlying matroid. -/
def castRank (χ : Chirotope E r) {s : ℕ} (h : r = s) : Chirotope E s := h ▸ χ

/-- Casting rank along `rfl` is the identity. -/
@[simp]
theorem castRank_rfl (χ : Chirotope E r) : χ.castRank rfl = χ := rfl

/-- Casting rank preserves the underlying matroid. -/
@[simp]
theorem castRank_toMatroid (χ : Chirotope E r) {s : ℕ} (h : r = s) :
    (χ.castRank h).toMatroid = χ.toMatroid := by
  subst h; rfl

end UnderlyingMatroid

/-! ### 2. Reorientation, Transport, and Single-Element Minors -/

section ReorientHelpers

private lemma ite_sign_mul_self (P : Prop) [Decidable P] :
    (if P then (-1 : SignType) else 1) * (if P then (-1 : SignType) else 1) = 1 := by
  split_ifs <;> decide

private lemma ite_sign_ne_zero (P : Prop) [Decidable P] :
    (if P then (-1 : SignType) else 1) ≠ 0 := by
  split_ifs <;> decide

private lemma prod_ite_sign_mul_self {E : Type*} {r : ℕ} (S : Set E) [DecidablePred (· ∈ S)]
    (x : Fin r → E) :
    (∏ i : Fin r, if x i ∈ S then (-1 : SignType) else 1) *
      (∏ i : Fin r, if x i ∈ S then (-1 : SignType) else 1) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ ite_sign_mul_self (x i ∈ S)

private lemma prod_ite_sign_update {E : Type*} {r : ℕ} (S : Set E) [DecidablePred (· ∈ S)]
    (x : Fin r → E) (i₀ : Fin r) (val : E) :
    (∏ i : Fin r, if Function.update x i₀ val i ∈ S then (-1 : SignType) else 1) =
      (∏ i : Fin r, if x i ∈ S then (-1 : SignType) else 1) *
        (if x i₀ ∈ S then (-1 : SignType) else 1) * (if val ∈ S then (-1 : SignType) else 1) := by
  let w : E → SignType := fun e ↦ if e ∈ S then -1 else 1
  have h1 : (∏ i : Fin r, w (Function.update x i₀ val i)) =
      w val * ∏ i ∈ Finset.univ.erase i₀, w (x i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ w (Function.update x i₀ val i))
      (Finset.mem_univ i₀), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : (∏ i : Fin r, w (x i)) =
      w (x i₀) * ∏ i ∈ Finset.univ.erase i₀, w (x i) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ w (x i)) (Finset.mem_univ i₀)).symm
  change (∏ i : Fin r, w (Function.update x i₀ val i)) =
    (∏ i : Fin r, w (x i)) * w (x i₀) * w val
  rw [h1, h2]
  have hs : w (x i₀) * w (x i₀) = 1 := ite_sign_mul_self (x i₀ ∈ S)
  calc
    w val * ∏ i ∈ Finset.univ.erase i₀, w (x i)
      = (w (x i₀) * w (x i₀)) * (w val * ∏ i ∈ Finset.univ.erase i₀, w (x i)) := by
        rw [hs, one_mul]
    _ = (w (x i₀) * ∏ i ∈ Finset.univ.erase i₀, w (x i)) * w (x i₀) * w val := by ac_rfl

private lemma prod_ite_sign_prependTwo {E : Type*} {r : ℕ} (hr : 2 ≤ r) (S : Set E)
    [DecidablePred (· ∈ S)] (a b : E) (γ : Fin (r - 2) → E) :
    (∏ i : Fin r, if prependTwo a b γ i ∈ S then (-1 : SignType) else 1) =
      (if a ∈ S then (-1 : SignType) else 1) * (if b ∈ S then (-1 : SignType) else 1) *
        ∏ k : Fin (r - 2), if γ k ∈ S then (-1 : SignType) else 1 := by
  let e : Fin 2 ⊕ Fin (r - 2) ≃ Fin r := finSumFinEquiv.trans (finCongr (by omega))
  rw [← e.prod_comp, Fintype.prod_sum_type, Fin.prod_univ_two]
  have h0 : e (Sum.inl 0) = ⟨0, by omega⟩ := rfl
  have h1 : e (Sum.inl 1) = ⟨1, by omega⟩ := rfl
  have h2 : ∀ k : Fin (r - 2), e (Sum.inr k) = ⟨k.val + 2, by omega⟩ := fun k ↦ by
    apply Fin.ext; simp [e, Fin.val_natAdd, Nat.add_comm]
  simp_rw [h0, h1, h2, prependTwo_zero hr, prependTwo_one hr, prependTwo_add_two hr]

end ReorientHelpers

section Operations

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] {r : ℕ}

/-- **Chirotope reorientation** `_₋S χ` on a subset `S : Set E`, multiplying each `r`-tuple
value `χ x` by `∏ i : Fin r, (if x i ∈ S then -1 else 1)`. -/
noncomputable def reorient (χ : Chirotope E r) (S : Set E) : Chirotope E r where
  toFun x := (∏ i : Fin r, @ite SignType (x i ∈ S) (Classical.propDecidable _) (-1) 1) * χ x
  not_all_zero := by
    classical
    obtain ⟨x, hx⟩ := χ.not_all_zero
    exact ⟨x, mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ite_sign_ne_zero _) hx⟩
  alternating σ x := by
    classical
    have hprod : (∏ i : Fin r, @ite SignType ((x ∘ σ) i ∈ S) (Classical.propDecidable _) (-1) 1) =
        ∏ i : Fin r, @ite SignType (x i ∈ S) (Classical.propDecidable _) (-1) 1 :=
      Equiv.prod_comp σ fun i ↦ @ite SignType (x i ∈ S) (Classical.propDecidable _) (-1) 1
    rw [hprod, χ.alternating σ x]
    ac_rfl
  grassmannPlucker_exchange x y i₀ hxy := by
    classical
    have hxy' : χ x * χ y ≠ 0 := fun h0 ↦ hxy (by
      calc
        ((∏ i : Fin r, @ite SignType (x i ∈ S) (Classical.propDecidable _) (-1) 1) * χ x) *
            ((∏ i : Fin r, @ite SignType (y i ∈ S) (Classical.propDecidable _) (-1) 1) * χ y)
          = (∏ i : Fin r, @ite SignType (x i ∈ S) (Classical.propDecidable _) (-1) 1) *
              (∏ i : Fin r, @ite SignType (y i ∈ S) (Classical.propDecidable _) (-1) 1) *
              (χ x * χ y) := by ac_rfl
        _ = 0 := by rw [h0, mul_zero])
    obtain ⟨k, hk⟩ := χ.grassmannPlucker_exchange x y i₀ hxy'
    refine ⟨k, ?_⟩
    have hcongr : ∀ z : Fin r → E,
        (∏ i : Fin r, @ite SignType (z i ∈ S) (Classical.propDecidable _) (-1) 1) =
          ∏ i : Fin r, if z i ∈ S then (-1 : SignType) else 1 := fun z ↦
      Finset.prod_congr rfl fun i _ ↦ by by_cases h : z i ∈ S <;> simp [h]
    rw [hcongr x, hcongr y, hcongr (Function.update x i₀ (y k)),
      hcongr (Function.update y k (x i₀)),
      prod_ite_sign_update S x i₀ (y k), prod_ite_sign_update S y k (x i₀)]
    set P := ∏ i : Fin r, if x i ∈ S then (-1 : SignType) else 1
    set Q := ∏ i : Fin r, if y i ∈ S then (-1 : SignType) else 1
    set sx := if x i₀ ∈ S then (-1 : SignType) else 1
    set sy := if y k ∈ S then (-1 : SignType) else 1
    have hP : P * P = 1 := prod_ite_sign_mul_self S x
    have hQ : Q * Q = 1 := prod_ite_sign_mul_self S y
    have hsx : sx * sx = 1 := ite_sign_mul_self _
    have hsy : sy * sy = 1 := ite_sign_mul_self _
    have hprod_eq :
        (P * χ x) * (Q * χ y) *
          ((P * sx * sy) * χ (Function.update x i₀ (y k))) *
          ((Q * sy * sx) * χ (Function.update y k (x i₀))) =
        χ x * χ y * χ (Function.update x i₀ (y k)) * χ (Function.update y k (x i₀)) := by
      calc
        (P * χ x) * (Q * χ y) *
            ((P * sx * sy) * χ (Function.update x i₀ (y k))) *
            ((Q * sy * sx) * χ (Function.update y k (x i₀)))
          = ((P * P) * (Q * Q) * (sx * sx) * (sy * sy)) *
              (χ x * χ y * χ (Function.update x i₀ (y k)) * χ (Function.update y k (x i₀))) := by
            ac_rfl
        _ = χ x * χ y * χ (Function.update x i₀ (y k)) * χ (Function.update y k (x i₀)) := by
            rw [hP, hQ, hsx, hsy, one_mul, one_mul, one_mul, one_mul]
    rwa [hprod_eq]
  grassmannPlucker hr a b c d γ h1 h2 := by
    classical
    have hcongr : ∀ z : Fin r → E,
        (∏ i : Fin r, @ite SignType (z i ∈ S) (Classical.propDecidable _) (-1) 1) =
          ∏ i : Fin r, if z i ∈ S then (-1 : SignType) else 1 := fun z ↦
      Finset.prod_congr rfl fun i _ ↦ by by_cases h : z i ∈ S <;> simp [h]
    rw [hcongr (prependTwo a d γ), hcongr (prependTwo b c γ),
      prod_ite_sign_prependTwo hr S, prod_ite_sign_prependTwo hr S] at h1
    rw [hcongr (prependTwo c d γ), hcongr (prependTwo a b γ),
      prod_ite_sign_prependTwo hr S, prod_ite_sign_prependTwo hr S] at h2
    rw [hcongr (prependTwo a c γ), hcongr (prependTwo b d γ),
      prod_ite_sign_prependTwo hr S, prod_ite_sign_prependTwo hr S]
    set wa := if a ∈ S then (-1 : SignType) else 1
    set wb := if b ∈ S then (-1 : SignType) else 1
    set wc := if c ∈ S then (-1 : SignType) else 1
    set wd := if d ∈ S then (-1 : SignType) else 1
    set G := ∏ k : Fin (r - 2), if γ k ∈ S then (-1 : SignType) else 1
    have hG : G * G = 1 := prod_ite_sign_mul_self S γ
    set F := wa * wb * wc * wd
    have hF1 : ((wa * wd * G) * χ (prependTwo a d γ)) * ((wb * wc * G) * χ (prependTwo b c γ)) =
        F * (χ (prependTwo a d γ) * χ (prependTwo b c γ)) := by
      calc
        ((wa * wd * G) * χ (prependTwo a d γ)) * ((wb * wc * G) * χ (prependTwo b c γ))
          = (G * G) * (wa * wb * wc * wd) *
              (χ (prependTwo a d γ) * χ (prependTwo b c γ)) := by ac_rfl
        _ = F * (χ (prependTwo a d γ) * χ (prependTwo b c γ)) := by rw [hG, one_mul]
    have hF2 : ((wc * wd * G) * χ (prependTwo c d γ)) * ((wa * wb * G) * χ (prependTwo a b γ)) =
        F * (χ (prependTwo c d γ) * χ (prependTwo a b γ)) := by
      calc
        ((wc * wd * G) * χ (prependTwo c d γ)) * ((wa * wb * G) * χ (prependTwo a b γ))
          = (G * G) * (wa * wb * wc * wd) *
              (χ (prependTwo c d γ) * χ (prependTwo a b γ)) := by ac_rfl
        _ = F * (χ (prependTwo c d γ) * χ (prependTwo a b γ)) := by rw [hG, one_mul]
    have hF3 : ((wa * wc * G) * χ (prependTwo a c γ)) * ((wb * wd * G) * χ (prependTwo b d γ)) =
        F * (χ (prependTwo a c γ) * χ (prependTwo b d γ)) := by
      calc
        ((wa * wc * G) * χ (prependTwo a c γ)) * ((wb * wd * G) * χ (prependTwo b d γ))
          = (G * G) * (wa * wb * wc * wd) *
              (χ (prependTwo a c γ) * χ (prependTwo b d γ)) := by ac_rfl
        _ = F * (χ (prependTwo a c γ) * χ (prependTwo b d γ)) := by rw [hG, one_mul]
    rw [hF1] at h1; rw [hF2] at h2; rw [hF3]
    have hF_ne : F ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
      (ite_sign_ne_zero _) (ite_sign_ne_zero _)) (ite_sign_ne_zero _)) (ite_sign_ne_zero _)
    rcases SignType.trichotomy F with hF | hF | hF
    · rw [hF] at h1 h2 ⊢
      exact signType_neg_one_mul_nonneg_of_nonpos (χ.grassmannPlucker_nonpos hr a b c d γ
        (signType_nonpos_of_neg_one_mul_nonneg h1) (signType_nonpos_of_neg_one_mul_nonneg h2))
    · exact absurd hF hF_ne
    · rw [hF, one_mul] at h1 h2 ⊢
      exact χ.grassmannPlucker hr a b c d γ h1 h2

/-- Evaluation of `χ.reorient S` on a tuple `x : Fin r → E`. -/
@[simp, grind =]
theorem reorient_apply (χ : Chirotope E r) (S : Set E) [DecidablePred (· ∈ S)] (x : Fin r → E) :
    (χ.reorient S) x = (∏ i : Fin r, if x i ∈ S then (-1 : SignType) else 1) * χ x := by
  change (∏ i : Fin r, @ite SignType (x i ∈ S) (Classical.propDecidable _) (-1) 1) * χ x = _
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl

/-- Reorienting a chirotope preserves its underlying matroid. -/
@[simp]
theorem reorient_toMatroid (χ : Chirotope E r) (S : Set E) :
    (χ.reorient S).toMatroid = χ.toMatroid := by
  classical
  refine Matroid.ext_isBase rfl fun B _ ↦ ?_
  simp only [toMatroid_isBase_iff, reorient_apply]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  have hprod : (∏ i : Fin r, if f i ∈ S then (-1 : SignType) else 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ ite_sign_ne_zero _
  exact ⟨right_ne_zero_of_mul, mul_ne_zero hprod⟩

/-- Transport a chirotope along a bijection `e : E ≃ F` of ground types. -/
def mapEquiv (χ : Chirotope E r) (e : E ≃ F) : Chirotope F r where
  toFun x := χ (e.symm ∘ x)
  not_all_zero := by
    obtain ⟨x, hx⟩ := χ.not_all_zero
    exact ⟨e ∘ x, by simpa [Function.comp_def] using hx⟩
  alternating σ x := χ.alternating σ (e.symm ∘ x)
  grassmannPlucker_exchange x y i₀ hxy := by
    obtain ⟨k, hk⟩ := χ.grassmannPlucker_exchange (e.symm ∘ x) (e.symm ∘ y) i₀ hxy
    refine ⟨k, ?_⟩
    have h1 : e.symm ∘ Function.update x i₀ (y k) =
        Function.update (e.symm ∘ x) i₀ (e.symm (y k)) :=
      Function.comp_update e.symm x i₀ (y k)
    have h2 : e.symm ∘ Function.update y k (x i₀) =
        Function.update (e.symm ∘ y) k (e.symm (x i₀)) :=
      Function.comp_update e.symm y k (x i₀)
    simpa [h1, h2] using hk
  grassmannPlucker hr a b c d γ h1 h2 := by
    simp only [comp_prependTwo hr e.symm] at h1 h2 ⊢
    exact χ.grassmannPlucker hr (e.symm a) (e.symm b) (e.symm c) (e.symm d) (e.symm ∘ γ) h1 h2

/-- Evaluation of `χ.mapEquiv e`. -/
@[simp, grind =]
theorem mapEquiv_apply (χ : Chirotope E r) (e : E ≃ F) (x : Fin r → F) :
    (χ.mapEquiv e) x = χ (e.symm ∘ x) := rfl

/-- Transporting a chirotope along `e : E ≃ F` commutes with taking the underlying matroid. -/
@[simp]
theorem mapEquiv_toMatroid_eq (χ : Chirotope E r) (e : E ≃ F) :
    (χ.mapEquiv e).toMatroid = χ.toMatroid.mapEquiv e := by
  refine Matroid.ext_isBase (by simp [Set.image_univ, e.range_eq_univ]) fun B _ ↦ ?_
  rw [toMatroid_isBase_iff, Matroid.mapEquiv_isBase_iff, toMatroid_isBase_iff]
  constructor
  · rintro ⟨f, hrf, hf⟩
    exact ⟨e.symm ∘ f, by rw [Set.range_comp, hrf], hf⟩
  · rintro ⟨g, hrg, hg⟩
    refine ⟨e ∘ g, ?_, ?_⟩
    · rw [Set.range_comp, hrg, Equiv.image_symm_eq_preimage, Set.image_preimage_eq _ e.surjective]
    · simpa [mapEquiv_apply, Function.comp_def] using hg

/-- The underlying matroid of `χ.mapEquiv e` is isomorphic to `χ.toMatroid`. -/
theorem mapEquiv_toMatroid_isIso (χ : Chirotope E r) (e : E ≃ F) :
    (χ.mapEquiv e).toMatroid.IsIso χ.toMatroid :=
  ⟨(Matroid.Iso.ofEquiv (χ.mapEquiv_toMatroid_eq e).symm).symm⟩

/-- Deleting a non-coloop element `e` from a chirotope `χ` restricts the ground type to
`{a : E // a ≠ e}` while preserving rank `r`. -/
def deleteElem (χ : Chirotope E r) {e : E} (he : ¬ χ.toMatroid.IsColoop e) :
    Chirotope {a : E // a ≠ e} r where
  toFun f := χ (Subtype.val ∘ f)
  not_all_zero := by
    rw [Matroid.isColoop_iff_forall_mem_isBase] at he
    push Not at he
    obtain ⟨B, hB, heB⟩ := he
    obtain ⟨x, rfl, hx⟩ := χ.toMatroid_isBase_iff.mp hB
    have hne : ∀ i : Fin r, x i ≠ e := fun i hi ↦ heB ⟨i, hi⟩
    exact ⟨fun i ↦ ⟨x i, hne i⟩, hx⟩
  alternating σ f := χ.alternating σ (Subtype.val ∘ f)
  grassmannPlucker_exchange f g i₀ hfg := by
    obtain ⟨k, hk⟩ := χ.grassmannPlucker_exchange (Subtype.val ∘ f) (Subtype.val ∘ g) i₀ hfg
    refine ⟨k, ?_⟩
    have h1 : Subtype.val ∘ Function.update f i₀ (g k) =
        Function.update (Subtype.val ∘ f) i₀ (g k).val :=
      Function.comp_update Subtype.val f i₀ (g k)
    have h2 : Subtype.val ∘ Function.update g k (f i₀) =
        Function.update (Subtype.val ∘ g) k (f i₀).val :=
      Function.comp_update Subtype.val g k (f i₀)
    simpa [h1, h2] using hk
  grassmannPlucker hr a b c d γ h1 h2 := by
    simp only [comp_prependTwo hr Subtype.val] at h1 h2 ⊢
    exact χ.grassmannPlucker hr a.val b.val c.val d.val (Subtype.val ∘ γ) h1 h2

/-- Evaluation of `χ.deleteElem he`. -/
@[simp, grind =]
theorem deleteElem_apply (χ : Chirotope E r) {e : E} (he : ¬ χ.toMatroid.IsColoop e)
    (f : Fin r → {a : E // a ≠ e}) : (χ.deleteElem he) f = χ (Subtype.val ∘ f) := rfl

/-- The underlying matroid of `χ.deleteElem he` is isomorphic to `χ.toMatroid ＼ {e}`. -/
theorem deleteElem_toMatroid_isIso (χ : Chirotope E r) {e : E} (he : ¬ χ.toMatroid.IsColoop e) :
    (χ.deleteElem he).toMatroid.IsIso (χ.toMatroid ＼ {e}) := by
  let g : (χ.deleteElem he).toMatroid.E ≃ (χ.toMatroid ＼ {e}).E :=
    { toFun := fun x ↦ ⟨x.val.val, Set.mem_univ _, x.val.property⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.2⟩, Set.mem_univ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨Matroid.Iso.ofForallIndep g fun I ↦ ?_⟩
  have himg : ((↑) '' (g '' I) : Set E) = Subtype.val '' ((↑) '' I : Set {a : E // a ≠ e}) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨x.val, ⟨x, hxI, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨g x, ⟨x, hxI, rfl⟩, rfl⟩
  have hnot : e ∉ Subtype.val '' ((↑) '' I : Set {a : E // a ≠ e}) := by
    rintro ⟨_, ⟨x, -, rfl⟩, hx⟩; exact x.val.property hx
  rw [Matroid.delete_indep_iff, himg, and_iff_left (Set.disjoint_singleton_right.mpr hnot),
    toMatroid_indep_iff, toMatroid_indep_iff]
  constructor
  · rintro ⟨f, hIf, hf⟩
    refine ⟨Subtype.val ∘ f, ?_, hf⟩
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hIf hx
    exact ⟨i, congr_arg Subtype.val hi⟩
  · rintro ⟨f, hIf, hf⟩
    have hind : (χ.toMatroid ＼ {e}).Indep (Subtype.val '' ((↑) '' I : Set {a : E // a ≠ e})) := by
      rw [Matroid.delete_indep_iff]
      exact ⟨χ.toMatroid_indep_iff.mpr ⟨f, hIf, hf⟩, Set.disjoint_singleton_right.mpr hnot⟩
    obtain ⟨B, hB_del, hIB⟩ := hind.exists_isBase_superset
    rw [Matroid.delete_isBase_iff, toMatroid_ground] at hB_del
    have hspan : χ.toMatroid.Spanning (Set.univ \ {e}) := by
      by_contra hnot_span
      exact he (Matroid.isColoop_iff_sdiff_not_spanning.mpr (by simpa using hnot_span))
    have hB : χ.toMatroid.IsBase B := hB_del.isBase_of_spanning hspan
    have hBe : e ∉ B := fun heB ↦ (hB_del.subset heB).2 rfl
    obtain ⟨x, rfl, hx⟩ := χ.toMatroid_isBase_iff.mp hB
    have hne : ∀ i : Fin r, x i ≠ e := fun i hi ↦ hBe ⟨i, hi⟩
    refine ⟨fun i ↦ ⟨x i, hne i⟩, fun a ha ↦ ?_, hx⟩
    obtain ⟨i, hi⟩ := hIB ⟨a, ha, rfl⟩
    exact ⟨i, Subtype.ext hi⟩

private lemma snoc_update {α : Type*} {r : ℕ} (f : Fin r → α) (e : α) (i₀ : Fin r) (val : α) :
    @Fin.snoc r (fun _ ↦ α) (Function.update f i₀ val) e =
      Function.update (@Fin.snoc r (fun _ ↦ α) f e) i₀.castSucc val := by
  ext i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_lt_last i₀).ne', Fin.snoc_last]
  | cast j =>
    rw [Fin.snoc_castSucc]
    by_cases hj : j = i₀
    · rw [hj, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne ((Fin.castSucc_injective r).ne hj),
        Fin.snoc_castSucc]

private lemma snoc_prependTwo {α : Type*} {r : ℕ} (hr : 2 ≤ r) (a b : α) (γ : Fin (r - 2) → α)
    (e : α) :
    @Fin.snoc r (fun _ ↦ α) (prependTwo a b γ) e =
      prependTwo a b (@Fin.snoc (r - 2) (fun _ ↦ α) γ e ∘
        Fin.cast (by omega : r + 1 - 2 = r - 2 + 1)) := by
  ext i
  cases i using Fin.lastCases with
  | last =>
    let k : Fin (r + 1 - 2) := ⟨r - 2, by omega⟩
    have hlast : (Fin.last r : Fin (r + 1)) = ⟨k.val + 2, by simp [k]; omega⟩ :=
      Fin.ext (by simp [k]; omega)
    rw [Fin.snoc_last, hlast, prependTwo_add_two (by omega : 2 ≤ r + 1)]
    have hc : k.cast (by omega : r + 1 - 2 = r - 2 + 1) = Fin.last (r - 2) := Fin.ext rfl
    rw [Function.comp_apply, hc, Fin.snoc_last]
  | cast j =>
    rw [Fin.snoc_castSucc]
    rcases lt_or_ge j.val 2 with hlt | hge
    · interval_cases hj : j.val
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        have hcj0 : j.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp [hj])
        rw [hcj0, hj0, prependTwo_zero hr, prependTwo_zero (by omega : 2 ≤ r + 1)]
      · have hj1 : j = ⟨1, by omega⟩ := Fin.ext hj
        have hcj1 : j.castSucc = ⟨1, by omega⟩ := Fin.ext (by simp [hj])
        rw [hcj1, hj1, prependTwo_one hr, prependTwo_one (by omega : 2 ≤ r + 1)]
    · have hjk : j.val - 2 < r - 2 := by omega
      have hjk' : j.val - 2 < r + 1 - 2 := by omega
      have hj2 : j = ⟨(⟨j.val - 2, hjk⟩ : Fin (r - 2)).val + 2, by simp; omega⟩ :=
        Fin.ext (by simp; omega)
      have hcj2 : j.castSucc =
          ⟨(⟨j.val - 2, hjk'⟩ : Fin (r + 1 - 2)).val + 2, by simp; omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hcj2, prependTwo_add_two (by omega : 2 ≤ r + 1)]
      conv_lhs => rw [hj2, prependTwo_add_two hr]
      have hc : (⟨j.val - 2, hjk'⟩ : Fin (r + 1 - 2)).cast (by omega : r + 1 - 2 = r - 2 + 1) =
          (⟨j.val - 2, hjk⟩ : Fin (r - 2)).castSucc := Fin.ext rfl
      rw [Function.comp_apply, hc, Fin.snoc_castSucc]

/-- Contracting a nonloop element `e` from a rank-`(r + 1)` chirotope `χ` restricts the ground
type to `{a : E // a ≠ e}` and reduces the rank to `r` via `f ↦ χ (Fin.snoc (Subtype.val ∘ f) e)`.
-/
def contractElem (χ : Chirotope E (r + 1)) {e : E} (he : χ.toMatroid.IsNonloop e) :
    Chirotope {a : E // a ≠ e} r where
  toFun f := χ (Fin.snoc (Subtype.val ∘ f) e)
  not_all_zero := by
    obtain ⟨B, hB, heB⟩ := he.exists_mem_isBase
    obtain ⟨x, rfl, hx⟩ := χ.toMatroid_isBase_iff.mp hB
    obtain ⟨i₀, hi₀⟩ := heB
    let τ := Equiv.swap i₀ (Fin.last r)
    let x' := x ∘ τ
    have hx' : χ x' ≠ 0 := by
      rw [χ.alternating τ x]; exact mul_ne_zero (sign_units_ne_zero τ) hx
    have hx'_inj : Function.Injective x' := χ.injective_of_ne_zero hx'
    have hx'_last : x' (Fin.last r) = e := by simp [x', τ, hi₀]
    have hne : ∀ i : Fin r, x' i.castSucc ≠ e := fun i hi ↦
      (Fin.castSucc_lt_last i).ne (hx'_inj (hi.trans hx'_last.symm))
    refine ⟨fun i ↦ ⟨x' i.castSucc, hne i⟩, ?_⟩
    have hsnoc :
        Fin.snoc (Subtype.val ∘ fun i : Fin r ↦ (⟨x' i.castSucc, hne i⟩ : {a // a ≠ e})) e =
          x' := by
      ext j; cases j using Fin.lastCases with
      | last => simp [hx'_last]
      | cast k => simp
    rwa [hsnoc]
  alternating σ f := by
    let emb : Fin r ↪ Fin (r + 1) := ⟨Fin.castSucc, Fin.castSucc_injective r⟩
    let σ' : Equiv.Perm (Fin (r + 1)) := σ.viaFintypeEmbedding emb
    have hcomp : Fin.snoc (Subtype.val ∘ (f ∘ σ)) e = Fin.snoc (Subtype.val ∘ f) e ∘ σ' := by
      ext i; cases i using Fin.lastCases with
      | last =>
        have hnot : Fin.last r ∉ Set.range emb := by
          rintro ⟨k, hk⟩; exact (Fin.castSucc_lt_last k).ne hk
        have heq := Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ emb hnot
        rw [Function.comp_apply, heq, Fin.snoc_last, Fin.snoc_last]
      | cast j =>
        rw [Fin.snoc_castSucc]
        change Subtype.val (f (σ j)) = @Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ f) e (σ' (emb j))
        have heq : σ' (emb j) = emb (σ j) :=
          Equiv.Perm.viaFintypeEmbedding_apply_image σ emb j
        have hcast2 : emb (σ j) = (σ j).castSucc := rfl
        rw [heq, hcast2, Fin.snoc_castSucc]; rfl
    rw [hcomp, χ.alternating σ', Equiv.Perm.viaFintypeEmbedding_sign]
  grassmannPlucker_exchange f g i₀ hfg := by
    obtain ⟨k, hk⟩ := χ.grassmannPlucker_exchange (Fin.snoc (Subtype.val ∘ f) e)
      (Fin.snoc (Subtype.val ∘ g) e) i₀.castSucc hfg
    have hk_ne : k ≠ Fin.last r := by
      rintro rfl
      have hrep : ¬ Function.Injective
          (Function.update (@Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ f) e) i₀.castSucc
            ((@Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ g) e) (Fin.last r))) := by
        intro hinj
        have hl : Function.update (@Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ f) e) i₀.castSucc
            ((@Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ g) e) (Fin.last r)) (Fin.last r) = e := by
          rw [Function.update_of_ne (Fin.castSucc_lt_last i₀).ne', Fin.snoc_last]
        have hi : Function.update (@Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ f) e) i₀.castSucc
            ((@Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ g) e) (Fin.last r)) i₀.castSucc = e := by
          rw [Function.update_self, Fin.snoc_last]
        exact (Fin.castSucc_lt_last i₀).ne (hinj (hi.trans hl.symm))
      rw [χ.toFun_eq_zero_of_not_injective hrep, mul_zero, zero_mul] at hk
      exact lt_irrefl _ hk
    let k' : Fin r := k.castLT (Fin.val_lt_last hk_ne)
    have hk_eq : k'.castSucc = k := Fin.ext rfl
    refine ⟨k', ?_⟩
    have h1 : @Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ Function.update f i₀ (g k')) e =
        Function.update (@Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ f) e) i₀.castSucc
          ((@Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ g) e) k) := by
      rw [Function.comp_update, snoc_update, ← hk_eq, Fin.snoc_castSucc]; rfl
    have h2 : @Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ Function.update g k' (f i₀)) e =
        Function.update (@Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ g) e) k
          ((@Fin.snoc r (fun _ ↦ E) (Subtype.val ∘ f) e) i₀.castSucc) := by
      rw [Function.comp_update, snoc_update, Fin.snoc_castSucc, hk_eq]; rfl
    simpa [h1, h2] using hk
  grassmannPlucker hr a b c d γ h1 h2 := by
    simp only [comp_prependTwo hr Subtype.val, snoc_prependTwo hr] at h1 h2 ⊢
    exact χ.grassmannPlucker (by omega) a.val b.val c.val d.val _ h1 h2

/-- Evaluation of `χ.contractElem he`. -/
@[simp, grind =]
theorem contractElem_apply (χ : Chirotope E (r + 1)) {e : E} (he : χ.toMatroid.IsNonloop e)
    (f : Fin r → {a : E // a ≠ e}) :
    (χ.contractElem he) f = χ (Fin.snoc (Subtype.val ∘ f) e) := rfl

/-- The underlying matroid of `χ.contractElem he` is isomorphic to `χ.toMatroid ／ {e}`. -/
theorem contractElem_toMatroid_isIso (χ : Chirotope E (r + 1)) {e : E}
    (he : χ.toMatroid.IsNonloop e) :
    (χ.contractElem he).toMatroid.IsIso (χ.toMatroid ／ {e}) := by
  let g : (χ.contractElem he).toMatroid.E ≃ (χ.toMatroid ／ {e}).E :=
    { toFun := fun x ↦ ⟨x.val.val, Set.mem_univ _, x.val.property⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.2⟩, Set.mem_univ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨Matroid.Iso.ofForallIndep g fun I ↦ ?_⟩
  have himg : ((↑) '' (g '' I) : Set E) = Subtype.val '' ((↑) '' I : Set {a : E // a ≠ e}) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨x.val, ⟨x, hxI, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨g x, ⟨x, hxI, rfl⟩, rfl⟩
  have hnot : e ∉ Subtype.val '' ((↑) '' I : Set {a : E // a ≠ e}) := by
    rintro ⟨_, ⟨x, -, rfl⟩, hx⟩; exact x.val.property hx
  rw [himg, he.contractElem_indep_iff, and_iff_right hnot, toMatroid_indep_iff, toMatroid_indep_iff]
  constructor
  · rintro ⟨f, hIf, hf⟩
    refine ⟨Fin.snoc (Subtype.val ∘ f) e, ?_, hf⟩
    rintro y (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨Fin.last r, Fin.snoc_last _ _⟩
    · obtain ⟨i, hi⟩ := hIf hx
      exact ⟨i.castSucc, by simp [Fin.snoc_castSucc, hi]⟩
  · rintro ⟨x, hIx, hx⟩
    obtain ⟨i₀, hi₀⟩ := hIx (Set.mem_insert e _)
    let τ := Equiv.swap i₀ (Fin.last r)
    let x' := x ∘ τ
    have hx' : χ x' ≠ 0 := by
      rw [χ.alternating τ x]; exact mul_ne_zero (sign_units_ne_zero τ) hx
    have hx'_inj : Function.Injective x' := χ.injective_of_ne_zero hx'
    have hx'_last : x' (Fin.last r) = e := by simp [x', τ, hi₀]
    have hne : ∀ i : Fin r, x' i.castSucc ≠ e := fun i hi ↦
      (Fin.castSucc_lt_last i).ne (hx'_inj (hi.trans hx'_last.symm))
    let f : Fin r → {a : E // a ≠ e} := fun i ↦ ⟨x' i.castSucc, hne i⟩
    have hsnoc : Fin.snoc (Subtype.val ∘ f) e = x' := by
      ext j; cases j using Fin.lastCases with
      | last => simp [hx'_last]
      | cast k => simp [f]
    refine ⟨f, fun a ha ↦ ?_, by rwa [contractElem_apply, hsnoc]⟩
    have ha_mem : (a : E) ∈ Set.range x' := by
      have ha1 := hIx (Set.mem_insert_of_mem e ⟨a, ha, rfl⟩)
      simpa [x', Set.range_comp, τ.range_eq_univ] using ha1
    obtain ⟨j, hj⟩ := ha_mem
    cases j using Fin.lastCases with
    | last => exact absurd (hj.symm.trans hx'_last) a.property
    | cast k => exact ⟨k, Subtype.ext hj⟩

end Operations

end Chirotope

end OrientedMatroid
