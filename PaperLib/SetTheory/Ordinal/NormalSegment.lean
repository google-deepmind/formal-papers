/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Normal Functions on Initial Ordinal Segments

This module develops Veblen's theory of normal functions defined on an initial segment `[1, κ)` of
the ordinals (`Ordinal.IsNormalOn`), together with fixed-point derivatives (`Ordinal.segDeriv`),
club-set enumerations (`Ordinal.segEnum`), and common-value intersections (`Ordinal.segInter`) for
hierarchies below a regular uncountable initial ordinal `κ = c.ord`, unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Ordinal.IsNormalOn`: normality of `f : Ordinal → Ordinal` on the segment `Set.Ico 1 κ`.
* `Ordinal.segVal`: value set `f '' Set.Ico 1 κ` on the segment `[1, κ)`.
* `Ordinal.segExtend`: extension of `f` to `Ordinal → Ordinal` fixing `0` and `[κ, ∞)`.
* `Ordinal.segDeriv`: fixed-point derivative enumerating fixed points of `f` in `[1, κ)`.
* `Ordinal.segEnum`: normal enumerator of a closed unbounded subset of `[1, κ)`.
* `Ordinal.segInter`: normal enumerator of a common-value intersection of normal functions.

## Main results

* `Ordinal.IsNormalOn.le_apply`, `Ordinal.IsNormalOn.sub_le_sub`,
  `Ordinal.IsNormalOn.apply_iSup_of_isSuccLimit`, `Ordinal.IsNormalOn.comp`,
  `Ordinal.IsNormalOn.ext_of_segVal_eq`: basic monotonicity, difference bounds, limit continuity,
  composition, and value-set extensionality on `[1, κ)`.
* `Ordinal.IsNormalOn.isNormal_segExtend`, `Ordinal.IsNormalOn.isNormalOn_segDeriv`,
  `Ordinal.IsNormalOn.mem_segVal_segDeriv_iff`, `Ordinal.IsNormalOn.segDeriv_one_eq_iSup`,
  `Ordinal.IsNormalOn.segDeriv_add_one_eq_iSup`: global extension and fixed-point derivative theory
  on `[1, c.ord)` for regular uncountable `c`.
* `Ordinal.isNormalOn_segEnum`, `Ordinal.isNormalOn_segInter`,
  `Ordinal.segInter_one_eq_iSup`, `Ordinal.segInter_add_one_eq_iSup`: club enumerations and
  common-value intersections of `< c` normal functions on `[1, c.ord)`.
* `Ordinal.isNormalOn_diag_one`, `Ordinal.not_isNormalOn_diag_of_one_lt`: diagonalization of a
  `c.ord`-length hierarchy of normal functions on `[1, c.ord)`.

## References

* O. Veblen, "Continuous Increasing Functions of Finite and Transfinite Ordinals",
  *Transactions of the American Mathematical Society* **9** (1908), 280–292,
  DOI `10.1090/s0002-9947-1908-1500814-9`.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003, Chapters 2 and 8,
  ISBN `978-3-540-44085-7`, DOI `10.1007/3-540-44761-x`.
* W. Sierpiński, *Cardinal and Ordinal Numbers*, Państwowe Wydawnictwo Naukowe, 1958.
* Heinz Bachmann, *A Translation of "Die Normalfunktionen und das Problem der ausgezeichneten
  Folgen von Ordnungszahlen" by Heinz Bachmann*, arXiv:1903.04609 (2019) (source licensed under
  CC BY 4.0).

## Tags

ordinal, normal function, Veblen derivative, closed unbounded set, regular cardinal
-/

public section

universe u v

open Cardinal Order Set

namespace Ordinal

variable {κ : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}} {x y a : Ordinal.{u}}

/-! ### Normal functions on `[1, κ)` -/

/-- A function `f : Ordinal → Ordinal` is normal on the segment `Set.Ico 1 κ` if it maps
`Set.Ico 1 κ` into itself, is strictly monotone on `Set.Ico 1 κ`, and equals the supremum of its
earlier values at every limit ordinal in `Set.Ico 1 κ`. -/
structure IsNormalOn (κ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : Prop where
  /-- Values on `[1, κ)` remain in `[1, κ)`. -/
  mapsTo : ∀ ⦃x⦄, 1 ≤ x → x < κ → 1 ≤ f x ∧ f x < κ
  /-- Strict monotonicity on `[1, κ)`. -/
  strictMonoOn : ∀ ⦃x y⦄, 1 ≤ x → x < y → y < κ → f x < f y
  /-- Continuity at limit ordinals in `[1, κ)`. -/
  limit_eq : ∀ ⦃x⦄, 1 ≤ x → x < κ → IsSuccLimit x → f x = ⨆ y : Set.Ico 1 x, f y.val

/-- Equivalence unfolding `Ordinal.IsNormalOn`. -/
lemma isNormalOn_iff (κ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) :
    IsNormalOn κ f ↔
      (∀ ⦃x⦄, 1 ≤ x → x < κ → 1 ≤ f x ∧ f x < κ) ∧
      (∀ ⦃x y⦄, 1 ≤ x → x < y → y < κ → f x < f y) ∧
      (∀ ⦃x⦄, 1 ≤ x → x < κ → IsSuccLimit x → f x = ⨆ y : Set.Ico 1 x, f y.val) :=
  ⟨fun h ↦ ⟨h.mapsTo, h.strictMonoOn, h.limit_eq⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsNormalOn

/-- Values of a normal function on `[1, κ)` are at least `1`. -/
lemma one_le (hf : IsNormalOn κ f) (hx₁ : 1 ≤ x) (hxκ : x < κ) : 1 ≤ f x :=
  (hf.mapsTo hx₁ hxκ).1

/-- Values of a normal function on `[1, κ)` lie strictly below `κ`. -/
lemma lt (hf : IsNormalOn κ f) (hx₁ : 1 ≤ x) (hxκ : x < κ) : f x < κ :=
  (hf.mapsTo hx₁ hxκ).2

/-- Monotonicity of a normal function on `[1, κ)`. -/
lemma monotoneOn (hf : IsNormalOn κ f) (hx₁ : 1 ≤ x) (hxy : x ≤ y) (hyκ : y < κ) :
    f x ≤ f y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hf.strictMonoOn hx₁ hlt hyκ).le

/-- Order reflection for strict inequality on `[1, κ)`. -/
lemma lt_iff (hf : IsNormalOn κ f) (hx₁ : 1 ≤ x) (hxκ : x < κ) (hy₁ : 1 ≤ y) (hyκ : y < κ) :
    f x < f y ↔ x < y :=
  ⟨fun h ↦ lt_of_not_ge fun hyx ↦ h.not_ge (hf.monotoneOn hy₁ hyx hxκ),
   fun h ↦ hf.strictMonoOn hx₁ h hyκ⟩

/-- Order reflection for weak inequality on `[1, κ)`. -/
lemma le_iff (hf : IsNormalOn κ f) (hx₁ : 1 ≤ x) (hxκ : x < κ) (hy₁ : 1 ≤ y) (hyκ : y < κ) :
    f x ≤ f y ↔ x ≤ y :=
  le_iff_le_iff_lt_iff_lt.2 (hf.lt_iff hy₁ hyκ hx₁ hxκ)

/-- Injectivity equivalence on `[1, κ)`. -/
lemma eq_iff (hf : IsNormalOn κ f) (hx₁ : 1 ≤ x) (hxκ : x < κ) (hy₁ : 1 ≤ y) (hyκ : y < κ) :
    f x = f y ↔ x = y :=
  ⟨fun h ↦ le_antisymm ((hf.le_iff hx₁ hxκ hy₁ hyκ).1 h.le)
    ((hf.le_iff hy₁ hyκ hx₁ hxκ).1 h.ge), congrArg f⟩

/-- Every ordinal `x ∈ [1, κ)` satisfies `x ≤ f x`. -/
lemma le_apply (hf : IsNormalOn κ f) (hx₁ : 1 ≤ x) (hxκ : x < κ) : x ≤ f x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases zero_or_succ_or_isSuccLimit x with rfl | ⟨w, rfl⟩ | hlim
    · exact absurd hx₁ (by simp)
    · rcases eq_or_ne w 0 with rfl | hw
      · simpa using hf.one_le hx₁ hxκ
      · have hw1 : 1 ≤ w := one_le_iff_ne_zero.2 hw
        have hwlt : w < succ w := lt_succ w
        have hlt : f w < f (succ w) := hf.strictMonoOn hw1 hwlt hxκ
        have ihw : w ≤ f w := ih w hwlt hw1 (hwlt.trans hxκ)
        rw [succ_eq_add_one, add_one_le_iff]
        exact ihw.trans_lt hlt
    · refine le_of_forall_lt fun z hz ↦ ?_
      have hz_lt : z < κ := hz.trans hxκ
      rcases lt_or_ge z 1 with hz1 | hz1
      · exact hz1.trans_le (hf.one_le hx₁ hxκ)
      · exact (ih z hz hz1 hz_lt).trans_lt (hf.strictMonoOn hz1 hz hxκ)

/-- A normal function on `[1, κ)` does not shrink differences: `y - x ≤ f y - f x`. -/
lemma sub_le_sub (hf : IsNormalOn κ f) (hx₁ : 1 ≤ x) (hxy : x < y) (hyκ : y < κ) :
    y - x ≤ f y - f x := by
  set d := y - x
  have hxy_eq : x + d = y := Ordinal.add_sub_cancel_of_le hxy.le
  have hxd : ∀ z ≤ d, f x + z ≤ f (x + z) := by
    intro z hz
    induction z using WellFoundedLT.induction with
    | ind z ih =>
      rcases zero_or_succ_or_isSuccLimit z with rfl | ⟨w, rfl⟩ | hz_lim
      · simp
      · rw [succ_eq_add_one] at hz ⊢
        have hw_lt : w < w + 1 := lt_add_one w
        have hxw_lt : x + w < x + (w + 1) := (add_lt_add_iff_left x).2 hw_lt
        have h1 : f x + w ≤ f (x + w) := ih w hw_lt (hw_lt.le.trans hz)
        have h2 : f (x + w) < f (x + (w + 1)) := by
          apply hf.strictMonoOn (hx₁.trans le_self_add) hxw_lt
          have hle : x + (w + 1) ≤ y := hxy_eq ▸ by gcongr
          exact hle.trans_lt hyκ
        rw [← add_assoc, add_one_le_iff]
        exact h1.trans_lt h2
      · rw [(isNormal_add_right (f x)).apply_of_isSuccLimit hz_lim]
        refine Ordinal.iSup_le fun (w : Set.Iio z) ↦ ?_
        have hle1 : x + w.val ≤ x + z := by gcongr; exact w.property.le
        have hle2 : x + z ≤ y := hxy_eq ▸ by gcongr
        exact (ih w.val w.property (w.property.le.trans hz)).trans
          (hf.monotoneOn (hx₁.trans le_self_add) hle1 (hle2.trans_lt hyκ))
  have hfin := hxd d le_rfl
  rw [hxy_eq] at hfin
  have hle : f x ≤ f y := hf.monotoneOn hx₁ hxy.le hyκ
  rwa [← Ordinal.add_sub_cancel_of_le hle, add_le_add_iff_left] at hfin

/-- Continuity along any strictly ascending sequence indexed by a linear order without top. -/
lemma apply_iSup_of_isSuccLimit (hf : IsNormalOn κ f) {ι : Type*} [Small.{u} ι]
    [Nonempty ι] [LinearOrder ι] [NoMaxOrder ι] {g : ι → Ordinal.{u}} (hg : StrictMono g)
    (hg1 : ∀ ν, 1 ≤ g ν) (hxκ : ⨆ ν, g ν < κ) :
    f (⨆ ν, g ν) = ⨆ ν, f (g ν) ∧ StrictMono (fun ν ↦ f (g ν)) := by
  set x := ⨆ ν, g ν
  have hg_lt : ∀ ν, g ν < x := fun ν ↦ by
    obtain ⟨μ, hμ⟩ := exists_gt ν
    exact (hg hμ).trans_le (Ordinal.le_iSup g μ)
  have hx1 : 1 ≤ x := (hg1 (Classical.arbitrary ι)).trans (Ordinal.le_iSup g _)
  have hx_lim : IsSuccLimit x := by
    refine ⟨not_isMin_iff.2 ⟨0, zero_lt_one.trans_le hx1⟩, fun a ha ↦ ?_⟩
    obtain ⟨ν, hν⟩ := Ordinal.lt_iSup_iff.1 ha.lt
    exact ha.2 hν (hg_lt ν)
  have hsm : StrictMono (fun ν ↦ f (g ν)) :=
    fun μ ν h ↦ hf.strictMonoOn (hg1 μ) (hg h) ((hg_lt ν).trans hxκ)
  refine ⟨le_antisymm ?_ ?_, hsm⟩
  · rw [hf.limit_eq hx1 hxκ hx_lim]
    refine Ordinal.iSup_le fun y ↦ ?_
    obtain ⟨ν, hν⟩ := Ordinal.lt_iSup_iff.1 y.property.2
    exact (hf.monotoneOn y.property.1 hν.le ((hg_lt ν).trans hxκ)).trans
      (Ordinal.le_iSup (fun ν ↦ f (g ν)) ν)
  · exact Ordinal.iSup_le fun ν ↦ hf.monotoneOn (hg1 ν) (Ordinal.le_iSup g ν) hxκ

/-- Composition of two normal functions on `[1, κ)` is normal on `[1, κ)`. -/
lemma comp (hg : IsNormalOn κ g) (hf : IsNormalOn κ f) : IsNormalOn κ (g ∘ f) where
  mapsTo _ hx₁ hxκ := hg.mapsTo (hf.one_le hx₁ hxκ) (hf.lt hx₁ hxκ)
  strictMonoOn _ _ hx₁ hxy hyκ :=
    hg.strictMonoOn (hf.one_le hx₁ (hxy.trans hyκ)) (hf.strictMonoOn hx₁ hxy hyκ)
      (hf.lt (hx₁.trans hxy.le) hyκ)
  limit_eq x _ hxκ hlim := by
    have h1x : 1 < x := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hlim)
    have hsm : StrictMono (fun y : Set.Ico 1 x ↦ f y.val) :=
      fun a b hab ↦ hf.strictMonoOn a.property.1 hab (b.property.2.trans hxκ)
    have h1 : ∀ y : Set.Ico 1 x, 1 ≤ f y.val :=
      fun y ↦ hf.one_le y.property.1 (y.property.2.trans hxκ)
    have hsup : ⨆ y : Set.Ico 1 x, f y.val = f x := (hf.limit_eq h1x.le hxκ hlim).symm
    have hnoMax : NoMaxOrder (Set.Ico 1 x) := ⟨fun y ↦ by
      have hsucc : y.val + 1 < x := hlim.add_one_lt y.property.2
      exact ⟨⟨y.val + 1, y.property.1.trans le_self_add, hsucc⟩, lt_add_one y.val⟩⟩
    have hne : Nonempty (Set.Ico 1 x) := ⟨⟨1, le_rfl, h1x⟩⟩
    have hfxκ : ⨆ y : Set.Ico 1 x, f y.val < κ := hsup ▸ hf.lt h1x.le hxκ
    simpa [Function.comp_apply, hsup] using (hg.apply_iSup_of_isSuccLimit hsm h1 hfxκ).1

/-- Any fixed point `y ∈ [1, κ)` of `f` exceeds `f 1` whenever `1 < f 1`. -/
lemma one_apply_lt_of_fp (hf : IsNormalOn κ f) (hf1 : 1 < f 1)
    (hy₁ : 1 ≤ y) (hyκ : y < κ) (hfp : f y = y) : f 1 < y := by
  have h1lt : f 1 < f (f 1) := hf.strictMonoOn le_rfl hf1 (hf.lt le_rfl (hy₁.trans_lt hyκ))
  have hle_y : f 1 ≤ y := by
    rw [← hfp]
    exact hf.monotoneOn le_rfl hy₁ hyκ
  refine hle_y.lt_of_ne fun heq ↦ ?_
  rw [heq, hfp] at h1lt
  exact h1lt.false

end IsNormalOn

/-- A globally normal function preserving `Set.Ico 1 κ` is normal on `[1, κ)`. -/
lemma isNormalOn_of_isNormal {f : Ordinal.{u} → Ordinal.{u}} (hf : Order.IsNormal f)
    (hf1 : 1 ≤ f 1) (hκ : ∀ x, 1 ≤ x → x < κ → f x < κ) : IsNormalOn κ f where
  mapsTo x hx₁ hxκ := ⟨hf1.trans (hf.monotone hx₁), hκ x hx₁ hxκ⟩
  strictMonoOn _ _ _ hxy _ := hf.strictMono hxy
  limit_eq x _ _ hlim := by
    have h1x : 1 < x := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hlim)
    rw [hf.apply_of_isSuccLimit hlim]
    refine le_antisymm ?_ ?_
    · refine Ordinal.iSup_le fun y ↦ ?_
      rcases lt_or_ge y.val 1 with hy1 | hy1
      · exact (hf.monotone hy1.le).trans (Ordinal.le_iSup (fun z : Set.Ico 1 x ↦ f z.val)
          ⟨1, le_rfl, h1x⟩)
      · exact Ordinal.le_iSup (fun z : Set.Ico 1 x ↦ f z.val) ⟨y.val, hy1, y.property⟩
    · exact Ordinal.iSup_le fun y ↦ Ordinal.le_iSup (fun z : Iio x ↦ f z.val) ⟨y.val, y.property.2⟩

/-- Left ordinal addition `(a + ·)` is normal on `[1, κ)` when it preserves `< κ`. -/
lemma isNormalOn_add_left (hκ : ∀ x, 1 ≤ x → x < κ → a + x < κ) :
    IsNormalOn κ (a + ·) :=
  isNormalOn_of_isNormal (isNormal_add_right a) le_add_self hκ

/-- Left ordinal multiplication `(a * ·)` is normal on `[1, κ)` when `0 < a` and it preserves
`< κ`. -/
lemma isNormalOn_mul_left (ha : 0 < a) (hκ : ∀ x, 1 ≤ x → x < κ → a * x < κ) :
    IsNormalOn κ (a * ·) :=
  isNormalOn_of_isNormal (isNormal_mul_right ha) (by simpa using one_le_iff_pos.2 ha) hκ

/-- Ordinal exponentiation `(a ^ ·)` is normal on `[1, κ)` when `1 < a` and it preserves `< κ`. -/
lemma isNormalOn_opow_left (ha : 1 < a) (hκ : ∀ x, 1 ≤ x → x < κ → a ^ x < κ) :
    IsNormalOn κ (a ^ ·) :=
  isNormalOn_of_isNormal (isNormal_opow ha) (by simpa using ha.le) hκ

/-- Left ordinal addition `(a + ·)` is normal on `[1, c.ord)` for any infinite cardinal `c` and
`a < c.ord`. -/
lemma isNormalOn_add_of_ord {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (ha : a < c.ord) :
    IsNormalOn c.ord (a + ·) :=
  isNormalOn_add_left fun _ _ hx ↦ isPrincipal_add_ord hc ha hx

/-- Left ordinal multiplication `(a * ·)` is normal on `[1, c.ord)` for any infinite cardinal `c`
and `0 < a < c.ord`. -/
lemma isNormalOn_mul_of_ord {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (ha0 : 0 < a) (ha : a < c.ord) :
    IsNormalOn c.ord (a * ·) :=
  isNormalOn_mul_left ha0 fun _ _ hx ↦ (isPrincipal_opow_ord hc).mul_of_opow ha hx

/-- Ordinal exponentiation `(a ^ ·)` is normal on `[1, c.ord)` for any infinite cardinal `c` and
`1 < a < c.ord`. -/
lemma isNormalOn_opow_of_ord {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (ha1 : 1 < a) (ha : a < c.ord) :
    IsNormalOn c.ord (a ^ ·) :=
  isNormalOn_opow_left ha1 fun _ _ hx ↦ isPrincipal_opow_ord hc ha hx

/-! ### Value sets and global extensions -/

/-- The value set `f '' Set.Ico 1 κ` of a function on `[1, κ)`. -/
@[expose] def segVal (κ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : Set Ordinal.{u} :=
  f '' Set.Ico 1 κ

/-- Definitional unfolding of `Ordinal.segVal`. -/
lemma segVal_def (κ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) :
    segVal κ f = f '' Set.Ico 1 κ :=
  rfl

/-- Membership characterization for `Ordinal.segVal`. -/
@[simp]
lemma mem_segVal_iff : y ∈ segVal κ f ↔ ∃ x, 1 ≤ x ∧ x < κ ∧ f x = y := by
  simp [segVal, Set.mem_image, Set.mem_Ico, and_assoc]

namespace IsNormalOn

/-- Every value in `segVal κ f` lies in `Set.Ico 1 κ`. -/
lemma segVal_subset_Ico (hf : IsNormalOn κ f) : segVal κ f ⊆ Set.Ico 1 κ := by
  rintro _ ⟨x, hx, rfl⟩
  exact hf.mapsTo hx.1 hx.2

/-- Inclusion of value sets yields pointwise dominance `f x ≤ g x` on `[1, κ)`. -/
lemma le_of_segVal_subset (hf : IsNormalOn κ f) (hg : IsNormalOn κ g)
    (hsub : segVal κ g ⊆ segVal κ f) (hx₁ : 1 ≤ x) (hxκ : x < κ) : f x ≤ g x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have hmem : g x ∈ segVal κ f := hsub ⟨x, ⟨hx₁, hxκ⟩, rfl⟩
    obtain ⟨z, hz₁, hzκ, hfz⟩ := mem_segVal_iff.1 hmem
    rw [← hfz, hf.le_iff hx₁ hxκ hz₁ hzκ]
    rcases zero_or_succ_or_isSuccLimit x with rfl | ⟨w, rfl⟩ | hlim
    · exact absurd hx₁ (by simp)
    · rcases eq_or_ne w 0 with rfl | hw
      · simpa using hz₁
      · have hw1 : 1 ≤ w := one_le_iff_ne_zero.2 hw
        have hwlt : w < succ w := lt_succ w
        have ihw : f w ≤ g w := ih w hwlt hw1 (hwlt.trans hxκ)
        have hlt : f w < f z := ihw.trans_lt (hfz.symm ▸ hg.strictMonoOn hw1 hwlt hxκ)
        have hwz : w < z := (hf.lt_iff hw1 (hwlt.trans hxκ) hz₁ hzκ).1 hlt
        rwa [succ_le_iff]
    · refine le_of_forall_lt fun y hy ↦ ?_
      rcases lt_or_ge y 1 with hy1 | hy1
      · exact hy1.trans_le hz₁
      · have hyκ : y < κ := hy.trans hxκ
        have ihy : f y ≤ g y := ih y hy hy1 hyκ
        have hlt : f y < f z := ihy.trans_lt (hfz.symm ▸ hg.strictMonoOn hy1 hy hxκ)
        exact (hf.lt_iff hy1 hyκ hz₁ hzκ).1 hlt

/-- Two normal functions on `[1, κ)` with identical value sets agree on `[1, κ)`. -/
lemma ext_of_segVal_eq (hf : IsNormalOn κ f) (hg : IsNormalOn κ g)
    (heq : segVal κ f = segVal κ g) (hx₁ : 1 ≤ x) (hxκ : x < κ) : f x = g x :=
  le_antisymm (hf.le_of_segVal_subset hg heq.symm.subset hx₁ hxκ)
    (hg.le_of_segVal_subset hf heq.subset hx₁ hxκ)

end IsNormalOn

/-- Global normal extension of `f : Ordinal → Ordinal` fixing `0` and `[κ, ∞)`. -/
@[expose] noncomputable def segExtend (κ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u})
    (x : Ordinal.{u}) : Ordinal.{u} :=
  if x = 0 then 0 else if x < κ then f x else x

/-- Definitional unfolding of `Ordinal.segExtend`. -/
lemma segExtend_def (κ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) (x : Ordinal.{u}) :
    segExtend κ f x = if x = 0 then 0 else if x < κ then f x else x :=
  rfl

/-- Evaluation of `Ordinal.segExtend` at `0`. -/
@[simp]
lemma segExtend_zero : segExtend κ f 0 = 0 := by
  simp [segExtend]

/-- Evaluation of `Ordinal.segExtend` on `Set.Ico 1 κ`. -/
lemma segExtend_of_Ico (hx₁ : 1 ≤ x) (hxκ : x < κ) : segExtend κ f x = f x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx₁).ne'
  simp [segExtend, hx0, hxκ]

/-- Evaluation of `Ordinal.segExtend` at or above `κ`. -/
lemma segExtend_of_le (hκx : κ ≤ x) (hκ1 : 1 ≤ κ) : segExtend κ f x = x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans_le (hκ1.trans hκx)).ne'
  simp [segExtend, hx0, hκx.not_gt]

/-- Extending a normal function on `[1, κ)` to fix `0` and `[κ, ∞)` produces a globally normal
function whenever `κ` is a limit ordinal. -/
lemma IsNormalOn.isNormal_segExtend (hf : IsNormalOn κ f) (hκ : IsSuccLimit κ) :
    Order.IsNormal (segExtend κ f) := by
  have h1κ : 1 < κ := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hκ)
  have hsm : StrictMono (segExtend κ f) := by
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [segExtend_zero]
      rcases lt_or_ge b κ with hbκ | hκb
      · have hb1 : 1 ≤ b := one_le_iff_pos.2 hab
        rw [segExtend_of_Ico hb1 hbκ]
        exact zero_lt_one.trans_le (hf.one_le hb1 hbκ)
      · rw [segExtend_of_le hκb h1κ.le]
        exact hab
    · have ha1 : 1 ≤ a := one_le_iff_ne_zero.2 ha0
      have hb1 : 1 ≤ b := ha1.trans hab.le
      rcases lt_or_ge a κ with haκ | hκa
      · rcases lt_or_ge b κ with hbκ | hκb
        · rw [segExtend_of_Ico ha1 haκ, segExtend_of_Ico hb1 hbκ]
          exact hf.strictMonoOn ha1 hab hbκ
        · rw [segExtend_of_Ico ha1 haκ, segExtend_of_le hκb h1κ.le]
          exact (hf.lt ha1 haκ).trans_le hκb
      · rw [segExtend_of_le hκa h1κ.le, segExtend_of_le (hκa.trans hab.le) h1κ.le]
        exact hab
  refine isNormal_iff.2 ⟨hsm, fun a ha b ih ↦ ?_⟩
  rcases lt_trichotomy a κ with haκ | haκ | hκa
  · have ha1 : 1 ≤ a := (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit ha)).le
    rw [segExtend_of_Ico ha1 haκ, hf.limit_eq ha1 haκ ha]
    refine Ordinal.iSup_le fun y ↦ ?_
    have hy := ih y.val y.property.2
    rwa [segExtend_of_Ico y.property.1 (y.property.2.trans haκ)] at hy
  · subst haκ
    rw [segExtend_of_le le_rfl h1κ.le]
    refine le_of_forall_lt fun z hz ↦ ?_
    rcases lt_or_ge z 1 with hz1 | hz1
    · have h1b : segExtend a f 1 ≤ b := ih 1 h1κ
      rw [segExtend_of_Ico le_rfl h1κ] at h1b
      exact hz1.trans_le ((hf.one_le le_rfl h1κ).trans h1b)
    · have hz1κ : z + 1 < a := hκ.add_one_lt hz
      have hzb : segExtend a f (z + 1) ≤ b := ih (z + 1) hz1κ
      rw [segExtend_of_Ico (hz1.trans le_self_add) hz1κ] at hzb
      exact ((lt_add_one z).trans_le (hf.le_apply (hz1.trans le_self_add) hz1κ)).trans_le hzb
  · rw [segExtend_of_le hκa.le h1κ.le]
    refine le_of_forall_lt fun z hz ↦ ?_
    rcases lt_or_ge z κ with hzκ | hκz
    · have hκb : segExtend κ f κ ≤ b := ih κ hκa
      rw [segExtend_of_le le_rfl h1κ.le] at hκb
      exact hzκ.trans_le hκb
    · have hz1b : segExtend κ f (z + 1) ≤ b := ih (z + 1) (ha.add_one_lt hz)
      rw [segExtend_of_le (hκz.trans le_self_add) h1κ.le] at hz1b
      exact (lt_add_one z).trans_le hz1b

private lemma segVal_dirSupClosed {κ : Ordinal.{u}} (hκ : IsSuccLimit κ)
    (hf : IsNormalOn κ f) {t : Set Ordinal.{u}} (ht : t ⊆ segVal κ f) (ht_ne : t.Nonempty)
    {b : Ordinal.{u}} (hb : b < κ) (hbd : ∀ y ∈ t, y ≤ b) : sSup t ∈ segVal κ f := by
  have hnorm := hf.isNormal_segExtend hκ
  have hrange : t ⊆ range (segExtend κ f) := by
    intro y hy
    obtain ⟨x, hx₁, hxκ, rfl⟩ := mem_segVal_iff.1 (ht hy)
    exact ⟨x, segExtend_of_Ico hx₁ hxκ⟩
  have hbdd : BddAbove t := ⟨b, hbd⟩
  have hlub : sSup t ∈ range (segExtend κ f) :=
    hnorm.dirSupClosed_range hrange ht_ne (.of_linearOrder _) (isLUB_csSup ht_ne hbdd)
  obtain ⟨x, hx⟩ := hlub
  have ⟨y₀, hy₀⟩ := ht_ne
  have hy₀_ge : 1 ≤ y₀ := (hf.segVal_subset_Ico (ht hy₀)).1
  have h1s : 1 ≤ sSup t := hy₀_ge.trans (le_csSup hbdd hy₀)
  have hs_lt : sSup t < κ := (csSup_le ht_ne hbd).trans_lt hb
  have hx₁ : 1 ≤ x := by
    by_contra! hx1
    have hx0 : x = 0 := lt_one_iff.1 hx1
    rw [hx0, segExtend_zero] at hx
    exact (zero_lt_one.trans_le h1s).ne hx
  have hxκ : x < κ := by
    by_contra! hκx
    have h1κ : 1 ≤ κ := (h1s.trans_lt hs_lt).le
    rw [segExtend_of_le hκx h1κ] at hx
    exact (hs_lt.trans_le hκx).ne hx.symm
  rw [segExtend_of_Ico hx₁ hxκ] at hx
  exact mem_segVal_iff.2 ⟨x, hx₁, hxκ, hx⟩

/-! ### Fixed-point derivatives on `[1, κ)` -/

/-- The fixed-point derivative enumerating the critical points of `f` on `[1, κ)`. -/
@[expose] noncomputable def segDeriv (κ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) :
    Ordinal.{u} → Ordinal.{u} :=
  deriv (segExtend κ f)

/-- Definitional unfolding of `Ordinal.segDeriv`. -/
lemma segDeriv_def (κ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) :
    segDeriv κ f = deriv (segExtend κ f) :=
  rfl

/-- `segDeriv` sends `0` to `0`. -/
@[simp]
lemma segDeriv_zero (κ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : segDeriv κ f 0 = 0 := by
  rw [segDeriv, deriv_zero_right]
  exact nfp_eq_self segExtend_zero

namespace IsNormalOn

/-- For an uncountable regular cardinal `c`, the derivative `segDeriv c.ord f` is normal on
`[1, c.ord)`. -/
lemma isNormalOn_segDeriv {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    (hf : IsNormalOn c.ord f) : IsNormalOn c.ord (segDeriv c.ord f) := by
  have hlt : ∀ b < c.ord, segExtend c.ord f b < c.ord := fun b hb ↦ by
    rcases eq_or_ne b 0 with rfl | hb0
    · simpa using hc.ord_pos
    · have hb1 : 1 ≤ b := one_le_iff_ne_zero.2 hb0
      rw [segExtend_of_Ico hb1 hb]
      exact hf.lt hb1 hb
  have hf1 : 1 ≤ segDeriv c.ord f 1 := by
    have hlt0 : segDeriv c.ord f 0 < segDeriv c.ord f 1 :=
      (isNormal_deriv _).strictMono zero_lt_one
    rw [segDeriv_zero] at hlt0
    exact one_le_iff_pos.2 hlt0
  exact isNormalOn_of_isNormal (isNormal_deriv _) hf1 fun x _ hxc ↦
    deriv_lt_ord hc hc₀ hlt hxc

/-- Every value `segDeriv c.ord f x` on `[1, c.ord)` is a fixed point of `f`. -/
lemma segDeriv_fp {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    (hf : IsNormalOn c.ord f) (hx₁ : 1 ≤ x) (hxc : x < c.ord) :
    f (segDeriv c.ord f x) = segDeriv c.ord f x := by
  have hlim : IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  have hnorm : Order.IsNormal (segExtend c.ord f) := hf.isNormal_segExtend hlim
  have hderiv := (hf.isNormalOn_segDeriv hc hc₀).mapsTo hx₁ hxc
  have hfp := deriv_fp hnorm x
  rw [segDeriv_def] at hderiv ⊢
  rwa [segExtend_of_Ico hderiv.1 hderiv.2] at hfp

/-- Membership in `segVal c.ord (segDeriv c.ord f)` characterizes fixed points of `f` in
`[1, c.ord)`. -/
lemma mem_segVal_segDeriv_iff {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    (hf : IsNormalOn c.ord f) :
    y ∈ segVal c.ord (segDeriv c.ord f) ↔ 1 ≤ y ∧ y < c.ord ∧ f y = y := by
  have hlim : IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  have hnorm : Order.IsNormal (segExtend c.ord f) := hf.isNormal_segExtend hlim
  have hdn := hf.isNormalOn_segDeriv hc hc₀
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(hdn.mapsTo hx.1 hx.2).1, (hdn.mapsTo hx.1 hx.2).2,
      hf.segDeriv_fp hc hc₀ hx.1 hx.2⟩
  · rintro ⟨hy₁, hyc, hfp⟩
    have hfp' : segExtend c.ord f y = y := by rwa [segExtend_of_Ico hy₁ hyc]
    obtain ⟨x, hx⟩ := (mem_range_deriv hnorm).2 hfp'
    have hx₁ : 1 ≤ x := by
      by_contra! hx1
      rw [lt_one_iff.1 hx1, deriv_zero_right, nfp_eq_self segExtend_zero] at hx
      exact (zero_lt_one.trans_le hy₁).ne hx
    have hxc : x < c.ord := by
      by_contra! hcx
      have hle : x ≤ deriv (segExtend c.ord f) x := (isNormal_deriv _).strictMono.le_apply
      exact (hyc.trans_le (hcx.trans hle)).ne hx.symm
    exact mem_segVal_iff.2 ⟨x, hx₁, hxc, hx⟩

/-- Values of `segDeriv c.ord f` belong to `segVal c.ord f`. -/
lemma segVal_segDeriv_subset {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    (hf : IsNormalOn c.ord f) :
    segVal c.ord (segDeriv c.ord f) ⊆ segVal c.ord f := by
  intro z hz
  obtain ⟨hz₁, hzc, hfp⟩ := (hf.mem_segVal_segDeriv_iff hc hc₀).1 hz
  exact mem_segVal_iff.2 ⟨z, hz₁, hzc, hfp⟩

/-- If `segVal c.ord g ⊆ segVal c.ord (segDeriv c.ord f)`, then every value of `g` is a fixed
point of `f`. -/
lemma segVal_segDeriv_subset_of_segVal_subset {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    (hf : IsNormalOn c.ord f) (hsub : segVal c.ord g ⊆ segVal c.ord (segDeriv c.ord f))
    (hx₁ : 1 ≤ x) (hxc : x < c.ord) : f (g x) = g x :=
  ((hf.mem_segVal_segDeriv_iff hc hc₀).1 (hsub ⟨x, ⟨hx₁, hxc⟩, rfl⟩)).2.2

private lemma segDeriv_iterate_strictMono {c : Cardinal.{u}}
    (hf : IsNormalOn c.ord f) {b : Ordinal.{u}} (hb₁ : 1 ≤ b) (hbc : b < c.ord)
    (hb_lt : b < f b) :
    StrictMono (fun n : ℕ ↦ f^[n] b) ∧
      ∀ n : ℕ, (segExtend c.ord f)^[n] b = f^[n] b := by
  have hico : ∀ n : ℕ, 1 ≤ f^[n] b ∧ f^[n] b < c.ord := fun n ↦ by
    induction n with
    | zero => exact ⟨hb₁, hbc⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact hf.mapsTo ih.1 ih.2
  have hsm : StrictMono (fun n : ℕ ↦ f^[n] b) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    induction n with
    | zero => simpa using hb_lt
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hf.strictMonoOn (hico _).1 ih (hico _).2
  have hext : ∀ n : ℕ, (segExtend c.ord f)^[n] b = f^[n] b := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact segExtend_of_Ico (hico n).1 (hico n).2
  exact ⟨hsm, hext⟩

/-- Veblen's limit formula for the first fixed point: `segDeriv c.ord f 1 = ⨆ n : ℕ, f^[n] 1`. -/
lemma segDeriv_one_eq_iSup {c : Cardinal.{u}} (hc : c.IsRegular)
    (hf : IsNormalOn c.ord f) (hlim : ∀ z ∈ segVal c.ord f, IsSuccLimit z) :
    segDeriv c.ord f 1 = ⨆ n : ℕ, f^[n] 1 ∧ StrictMono (fun n : ℕ ↦ f^[n] 1) := by
  have h1c : 1 < c.ord :=
    one_lt_omega0.trans_le (omega0_le_of_isSuccLimit (isSuccLimit_ord hc.aleph0_le))
  have hf1_lim : IsSuccLimit (f 1) := hlim _ ⟨1, ⟨le_rfl, h1c⟩, rfl⟩
  have h1_lt : 1 < f 1 := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hf1_lim)
  obtain ⟨hsm, hext⟩ := segDeriv_iterate_strictMono hf le_rfl h1c h1_lt
  refine ⟨?_, hsm⟩
  rw [segDeriv_def, show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, deriv_add_one,
    deriv_zero_right, nfp_eq_self segExtend_zero, zero_add, ← iSup_iterate_eq_nfp]
  simp_rw [hext]

/-- Veblen's limit formula for successor fixed points:
`segDeriv c.ord f (x + 1) = ⨆ n : ℕ, f^[n] (segDeriv c.ord f x + 1)`. -/
lemma segDeriv_add_one_eq_iSup {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    (hf : IsNormalOn c.ord f) (hlim : ∀ z ∈ segVal c.ord f, IsSuccLimit z)
    (hx₁ : 1 ≤ x) (hxc : x + 1 < c.ord) :
    segDeriv c.ord f (x + 1) = ⨆ n : ℕ, f^[n] (segDeriv c.ord f x + 1) ∧
      StrictMono (fun n : ℕ ↦ f^[n] (segDeriv c.ord f x + 1)) := by
  have hlim_c : IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  set a := segDeriv c.ord f x
  have ha_ico : 1 ≤ a ∧ a < c.ord :=
    (hf.isNormalOn_segDeriv hc hc₀).mapsTo hx₁ ((lt_add_one x).trans hxc)
  have ha1_ico : 1 ≤ a + 1 ∧ a + 1 < c.ord := ⟨le_add_self, hlim_c.add_one_lt ha_ico.2⟩
  have hfp : f a = a := hf.segDeriv_fp hc hc₀ hx₁ ((lt_add_one x).trans hxc)
  have hlt1 : a + 1 < f (a + 1) := by
    have hlt : a < f (a + 1) := by
      nth_rw 1 [← hfp]
      exact hf.strictMonoOn ha_ico.1 (lt_add_one a) ha1_ico.2
    have hlim_fa : IsSuccLimit (f (a + 1)) := hlim _ ⟨a + 1, ha1_ico, rfl⟩
    refine (add_one_le_of_lt hlt).lt_of_ne fun heq ↦ ?_
    rw [← succ_eq_add_one] at heq
    exact not_isSuccLimit_succ a (heq ▸ hlim_fa)
  obtain ⟨hsm, hext⟩ := segDeriv_iterate_strictMono hf ha1_ico.1 ha1_ico.2 hlt1
  refine ⟨?_, hsm⟩
  rw [segDeriv_def, deriv_add_one, ← iSup_iterate_eq_nfp]
  change (⨆ n : ℕ, (segExtend c.ord f)^[n] (a + 1)) = _
  simp only [hext]

end IsNormalOn

/-! ### Enumerating closed unbounded subsets and intersections on `[1, c.ord)` -/

/-- Normal enumerator of a set `S ⊆ Set.Ico 1 κ`, mapping `0 ↦ 0` and `[1, κ)` onto `S`. -/
@[expose] noncomputable def segEnum (κ : Ordinal.{u}) (S : Set Ordinal.{u}) :
    Ordinal.{u} → Ordinal.{u} :=
  enumOrd (insert 0 (S ∪ Set.Ici κ))

/-- Definitional unfolding of `Ordinal.segEnum`. -/
lemma segEnum_def (κ : Ordinal.{u}) (S : Set Ordinal.{u}) :
    segEnum κ S = enumOrd (insert 0 (S ∪ Set.Ici κ)) :=
  rfl

/-- `segEnum` sends `0` to `0`. -/
@[simp]
lemma segEnum_zero (κ : Ordinal.{u}) (S : Set Ordinal.{u}) : segEnum κ S 0 = 0 := by
  rw [segEnum, enumOrd_zero]
  exact le_antisymm (csInf_le' (Or.inl rfl)) bot_le

/-- For an infinite regular cardinal `c`, any set `S ⊆ Set.Ico 1 c.ord` that is cofinal in
`c.ord` and closed under bounded suprema `< c.ord` is the value set of the normal function
`segEnum c.ord S`. -/
lemma isNormalOn_segEnum {c : Cardinal.{u}} (hc : c.IsRegular) (S : Set Ordinal.{u})
    (hsub : S ⊆ Set.Ico 1 c.ord) (hcof : ∀ b < c.ord, ∃ y ∈ S, b ≤ y)
    (hclosed : ∀ t ⊆ S, t.Nonempty → (∃ b < c.ord, ∀ y ∈ t, y ≤ b) → sSup t ∈ S) :
    IsNormalOn c.ord (segEnum c.ord S) ∧ segVal c.ord (segEnum c.ord S) = S := by
  set S' : Set Ordinal.{u} := insert 0 (S ∪ Set.Ici c.ord)
  have hS'_unbdd : ¬ BddAbove S' := by
    rw [not_bddAbove_iff]
    intro a
    exact ⟨max a c.ord + 1, Or.inr (Or.inr ((le_max_right a c.ord).trans (lt_add_one _).le)),
      (le_max_left a c.ord).trans_lt (lt_add_one _)⟩
  have hS'_closed : ∀ t ⊆ S', t.Nonempty → BddAbove t → sSup t ∈ S' := by
    intro t ht ht_ne ht_bdd
    by_cases hκ : ∃ y ∈ t, c.ord ≤ y
    · obtain ⟨y, hy, hcy⟩ := hκ
      exact Or.inr (Or.inr (hcy.trans (le_csSup ht_bdd hy)))
    · push Not at hκ
      rcases (t \ {0}).eq_empty_or_nonempty with h0 | hne
      · have ht0 : t = {0} := by
          ext x
          refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
          · by_contra hx0
            exact Set.eq_empty_iff_forall_notMem.1 h0 x ⟨hx, hx0⟩
          · obtain ⟨y, hy⟩ := ht_ne
            have hy0 : y = 0 := by
              by_contra hyne
              exact Set.eq_empty_iff_forall_notMem.1 h0 y ⟨hy, hyne⟩
            rwa [hx, ← hy0]
        rw [ht0, csSup_singleton]
        exact Or.inl rfl
      · have ht0_sub : t \ {0} ⊆ S := by
          intro y ⟨hy, hy0⟩
          rcases ht hy with rfl | hyS | hyc
          · exact absurd rfl hy0
          · exact hyS
          · exact absurd hyc (hκ y hy).not_ge
        have hsup_eq : sSup t = sSup (t \ {0}) := by
          apply le_antisymm
          · refine csSup_le ht_ne fun y hy ↦ ?_
            rcases eq_or_ne y 0 with rfl | hy0
            · exact bot_le
            · exact le_csSup (ht_bdd.mono Set.sdiff_subset) ⟨hy, hy0⟩
          · exact csSup_le hne fun y hy ↦ le_csSup ht_bdd hy.1
        rw [hsup_eq]
        rcases lt_or_ge (sSup (t \ {0})) c.ord with hlt | hge
        · exact Or.inr (Or.inl (hclosed (t \ {0}) ht0_sub hne
            ⟨sSup (t \ {0}), hlt, fun y hy ↦ le_csSup (ht_bdd.mono Set.sdiff_subset) hy⟩))
        · exact Or.inr (Or.inr hge)
  have hnorm : Order.IsNormal (segEnum c.ord S) := isNormal_enumOrd hS'_closed hS'_unbdd
  have hmem_S : ∀ x, 1 ≤ x → x < c.ord → segEnum c.ord S x ∈ S := by
    intro x hx₁ hxc
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      rcases zero_or_succ_or_isSuccLimit x with rfl | ⟨w, rfl⟩ | hlim
      · exact absurd hx₁ (by simp)
      · rcases eq_or_ne w 0 with rfl | hw
        · obtain ⟨y, hy, _⟩ := hcof 0 hc.ord_pos
          have hy_lt : y < c.ord := (hsub hy).2
          have hmem : enumOrd S' (succ 0) ∈ S' := enumOrd_mem hS'_unbdd (succ 0)
          have hle : enumOrd S' (succ 0) ≤ y := by
            apply enumOrd_le_of_forall_lt (Or.inr (Or.inl hy))
            intro b hb
            rw [lt_succ_iff, nonpos_iff_eq_zero] at hb
            rw [hb, show enumOrd S' 0 = 0 from segEnum_zero c.ord S]
            exact zero_lt_one.trans_le (hsub hy).1
          have hpos : 0 < enumOrd S' (succ 0) := by
            calc (0 : Ordinal.{u}) = segEnum c.ord S 0 := (segEnum_zero c.ord S).symm
              _ < enumOrd S' (succ 0) := hnorm.strictMono (lt_succ (0 : Ordinal.{u}))
          rcases hmem with h0 | hS | hc_le
          · exact absurd h0 hpos.ne'
          · exact hS
          · exact absurd (hc_le.trans hle) hy_lt.not_ge
        · have hw1 : 1 ≤ w := one_le_iff_ne_zero.2 hw
          have hw_lt : w < succ w := lt_succ w
          have hSw : segEnum c.ord S w ∈ S := ih w hw_lt hw1 (hw_lt.trans hxc)
          have hwc : segEnum c.ord S w < c.ord := (hsub hSw).2
          have hsucc_lt : segEnum c.ord S w + 1 < c.ord :=
            (isSuccLimit_ord hc.aleph0_le).add_one_lt hwc
          obtain ⟨y, hy, hle_y⟩ := hcof (segEnum c.ord S w + 1) hsucc_lt
          have hy_lt : y < c.ord := (hsub hy).2
          have hle : segEnum c.ord S (succ w) ≤ y :=
            enumOrd_succ_le hS'_unbdd (Or.inr (Or.inl hy)) (lt_add_one _ |>.trans_le hle_y)
          have hpos : 0 < segEnum c.ord S (succ w) := by
            rw [← segEnum_zero c.ord S]
            exact hnorm.strictMono (zero_lt_one.trans_le hx₁)
          rcases enumOrd_mem hS'_unbdd (succ w) with h0 | hS | hc_le
          · exact absurd h0 hpos.ne'
          · exact hS
          · exact absurd (hc_le.trans hle) hy_lt.not_ge
      · have h1x : 1 < x := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hlim)
        rw [hnorm.apply_of_isSuccLimit hlim]
        have hsub_S : segEnum c.ord S '' Set.Ico 1 x ⊆ S := by
          rintro _ ⟨i, ⟨hi1, hix⟩, rfl⟩
          exact ih i hix hi1 (hix.trans hxc)
        have hne : (segEnum c.ord S '' Set.Ico 1 x).Nonempty := ⟨_, ⟨1, ⟨le_rfl, h1x⟩, rfl⟩⟩
        have hlt_ord : ⨆ i : Set.Ico 1 x, segEnum c.ord S i.val < c.ord := by
          have hcard : Cardinal.lift.{u} #(Set.Ico 1 x) <
              (Ordinal.lift.{u + 1} c.ord).cof := by
            rw [← Ordinal.lift_cof, hc.cof_ord, Cardinal.lift_id'.{u, u + 1}]
            refine (Cardinal.mk_subtype_mono (q := (· ∈ Set.Iio x)) (fun _ h ↦ h.2)).trans_lt ?_
            rw [cardinalMk_Iio, Cardinal.lift_lt, ← lt_ord]
            exact hxc
          exact lift_iSup_lt_of_lt_cof hcard fun i : Set.Ico 1 x ↦
            (hsub (ih i.val i.property.2 i.property.1 (i.property.2.trans hxc))).2
        have hsup_eq : ⨆ i : Set.Iio x, segEnum c.ord S i.val =
            sSup (segEnum c.ord S '' Set.Ico 1 x) := by
          refine le_antisymm (Ordinal.iSup_le fun i ↦ ?_) (csSup_le hne ?_)
          · rcases lt_or_ge i.val 1 with hi1 | hi1
            · rw [lt_one_iff.1 hi1, segEnum_zero]
              exact bot_le
            · refine le_csSup ⟨c.ord, ?_⟩ ⟨i.val, ⟨hi1, i.property⟩, rfl⟩
              rintro _ ⟨j, hj, rfl⟩
              exact (hsub (ih j hj.2 hj.1 (hj.2.trans hxc))).2.le
          · rintro _ ⟨i, hi, rfl⟩
            exact Ordinal.le_iSup (fun j : Set.Iio x ↦ segEnum c.ord S j.val) ⟨i, hi.2⟩
        rw [hsup_eq]
        have hbdd : ∃ b < c.ord, ∀ y ∈ segEnum c.ord S '' Set.Ico 1 x, y ≤ b := by
          refine ⟨⨆ i : Set.Ico 1 x, segEnum c.ord S i.val, hlt_ord, ?_⟩
          rintro _ ⟨i, hi, rfl⟩
          exact Ordinal.le_iSup (fun j : Set.Ico 1 x ↦ segEnum c.ord S j.val) ⟨i, hi⟩
        exact hclosed _ hsub_S hne hbdd
  have hf1 : 1 ≤ segEnum c.ord S 1 := (hsub (hmem_S 1 le_rfl (one_lt_omega0.trans_le
    (omega0_le_of_isSuccLimit (isSuccLimit_ord hc.aleph0_le))))).1
  refine ⟨isNormalOn_of_isNormal hnorm hf1 fun x hx₁ hxc ↦ (hsub (hmem_S x hx₁ hxc)).2, ?_⟩
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, ⟨hx₁, hxc⟩, rfl⟩
    exact hmem_S x hx₁ hxc
  · have hy' : y ∈ S' := Or.inr (Or.inl hy)
    obtain ⟨x, hx⟩ := enumOrd_surjective hS'_unbdd hy'
    have hx₁ : 1 ≤ x := by
      by_contra! hx1
      have hx0 : x = 0 := lt_one_iff.1 hx1
      subst hx0
      rw [show enumOrd S' 0 = 0 from segEnum_zero c.ord S] at hx
      exact (zero_lt_one.trans_le (hsub hy).1).ne hx
    have hxc : x < c.ord := by
      by_contra! hcx
      have hle : x ≤ segEnum c.ord S x := le_enumOrd_self hS'_unbdd
      exact ((hsub hy).2.trans_le (hcx.trans hle)).ne hx.symm
    exact mem_segVal_iff.2 ⟨x, hx₁, hxc, hx⟩

/-- Common-value enumerator of an indexed family of normal functions on `[1, κ)`. -/
@[expose] noncomputable def segInter (κ : Ordinal.{u}) {ι : Sort*}
    (φ : ι → Ordinal.{u} → Ordinal.{u}) : Ordinal.{u} → Ordinal.{u} :=
  segEnum κ (⋂ i, segVal κ (φ i))

/-- Definitional unfolding of `Ordinal.segInter`. -/
lemma segInter_def (κ : Ordinal.{u}) {ι : Sort*} (φ : ι → Ordinal.{u} → Ordinal.{u}) :
    segInter κ φ = segEnum κ (⋂ i, segVal κ (φ i)) :=
  rfl

/-- Intersection of fewer than `c` normal functions on `[1, c.ord)` (for an uncountable regular
cardinal `c`) yields a normal function `segInter c.ord φ` whose value set is the intersection. -/
lemma isNormalOn_segInter {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    {ι : Type v} [Nonempty ι] (hι : Cardinal.lift.{u} #ι < Cardinal.lift.{v} c)
    {φ : ι → Ordinal.{u} → Ordinal.{u}} (hφ : ∀ i, IsNormalOn c.ord (φ i)) :
    IsNormalOn c.ord (segInter c.ord φ) ∧
      segVal c.ord (segInter c.ord φ) = ⋂ i, segVal c.ord (φ i) := by
  set S := ⋂ i, segVal c.ord (φ i)
  have hlim : IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  have h1c : 1 < c.ord := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hlim)
  have i₀ : ι := Classical.arbitrary ι
  have hS_sub : S ⊆ Set.Ico 1 c.ord :=
    fun _ hy ↦ (hφ i₀).segVal_subset_Ico (Set.mem_iInter.1 hy i₀)
  have hS_closed : ∀ t ⊆ S, t.Nonempty → (∃ b < c.ord, ∀ y ∈ t, y ≤ b) → sSup t ∈ S := by
    intro t htS ht_ne ⟨b, hb_lt, hb_le⟩
    rw [Set.mem_iInter]
    intro i
    exact segVal_dirSupClosed hlim (hφ i) (htS.trans (Set.iInter_subset _ i)) ht_ne hb_lt hb_le
  have hS_cof : ∀ b < c.ord, ∃ y ∈ S, b ≤ y := by
    intro b hb
    have : Small.{u} ι := small_of_lift_mk_le_lift hι.le
    let step : Ordinal.{u} → Ordinal.{u} := fun z ↦ ⨆ i : ι, φ i z
    have hstep : ∀ z, 1 ≤ z → z < c.ord → 1 ≤ step z ∧ step z < c.ord ∧
        ∀ i : ι, φ i z ≤ step z := by
      intro z hz1 hzc
      have hcard : Cardinal.lift.{u} #ι < (Ordinal.lift.{v} c.ord).cof := by
        rwa [← Ordinal.lift_cof, hc.cof_ord]
      have hlt : step z < c.ord := lift_iSup_lt_of_lt_cof hcard fun i ↦ (hφ i).lt hz1 hzc
      have hge : 1 ≤ step z := ((hφ i₀).one_le hz1 hzc).trans (Ordinal.le_iSup (fun i ↦ φ i z) i₀)
      exact ⟨hge, hlt, fun i ↦ Ordinal.le_iSup (fun j ↦ φ j z) i⟩
    let g : ℕ → Ordinal.{u} := Nat.rec (max b 1) (fun _ ih ↦ step ih)
    have hg_bounds : ∀ n : ℕ, 1 ≤ g n ∧ g n < c.ord := by
      intro n
      induction n with
      | zero => exact ⟨le_max_right b 1, max_lt hb h1c⟩
      | succ n ih => exact ⟨(hstep _ ih.1 ih.2).1, (hstep _ ih.1 ih.2).2.1⟩
    set y := ⨆ n : ℕ, g n
    have hy_lt : y < c.ord := by
      have hcard : Cardinal.lift.{u} #(ℕ) < (Ordinal.lift.{0} c.ord).cof := by
        rw [← Ordinal.lift_cof, hc.cof_ord, Cardinal.mk_nat, Cardinal.lift_aleph0,
          Cardinal.lift_id']
        exact lt_of_le_of_ne hc.aleph0_le hc₀.symm
      exact lift_iSup_lt_of_lt_cof hcard fun n ↦ (hg_bounds n).2
    refine ⟨y, ?_, (le_max_left b 1).trans (Ordinal.le_iSup g 0)⟩
    rw [Set.mem_iInter]
    intro i
    have hy_eq : y = sSup (Set.range fun n : ℕ ↦ φ i (g n)) := by
      rw [sSup_range]
      refine le_antisymm ?_ ?_
      · refine Ordinal.iSup_le fun n ↦ ?_
        have hn := hg_bounds n
        exact ((hφ i).le_apply hn.1 hn.2).trans (Ordinal.le_iSup (fun m : ℕ ↦ φ i (g m)) n)
      · refine Ordinal.iSup_le fun n ↦ ?_
        have hn := hg_bounds n
        exact ((hstep _ hn.1 hn.2).2.2 i).trans (Ordinal.le_iSup g (n + 1))
    rw [hy_eq]
    refine segVal_dirSupClosed hlim (hφ i) ?_ (Set.range_nonempty _) (b := y) hy_lt ?_
    · rintro _ ⟨n, rfl⟩
      exact ⟨g n, hg_bounds n, rfl⟩
    · rintro _ ⟨n, rfl⟩
      have hn := hg_bounds n
      exact ((hstep _ hn.1 hn.2).2.2 i).trans (Ordinal.le_iSup g (n + 1))
  exact isNormalOn_segEnum hc S hS_sub hS_cof hS_closed

/-- Intersection of a family of length `lam < c.ord` (for a limit ordinal `lam` and uncountable
regular `c`) yields a normal function `segInter c.ord (fun μ : Set.Iio lam ↦ φ μ.1)`. -/
lemma isNormalOn_segInter_Iio {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    {lam : Ordinal.{u}} (hlam_lim : IsSuccLimit lam) (hlamc : lam < c.ord)
    {φ : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hφ : ∀ μ < lam, IsNormalOn c.ord (φ μ)) :
    IsNormalOn c.ord (segInter c.ord fun μ : Set.Iio lam ↦ φ μ.val) ∧
      segVal c.ord (segInter c.ord fun μ : Set.Iio lam ↦ φ μ.val) =
        ⋂ μ : Set.Iio lam, segVal c.ord (φ μ.val) := by
  have : Nonempty (Set.Iio lam) := ⟨⟨0, hlam_lim.bot_lt⟩⟩
  have hι : Cardinal.lift.{u} #(Set.Iio lam) < Cardinal.lift.{u + 1} c := by
    rwa [Cardinal.lift_id'.{u, u + 1}, cardinalMk_Iio, Cardinal.lift_lt, ← lt_ord]
  exact isNormalOn_segInter hc hc₀ hι (fun μ ↦ hφ μ.val μ.property)

private lemma segVal_subset_of_condI {κ : Ordinal.{u}} {lam : Ordinal.{u}}
    {φ : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hcond : ∀ μ, 1 ≤ μ → μ < lam →
      segVal κ (φ μ) ⊆ ⋂ ν < μ, segVal κ (segDeriv κ (φ ν)))
    {ν μ : Ordinal.{u}} (hνμ : ν < μ) (hμl : μ < lam) :
    segVal κ (φ μ) ⊆ segVal κ (segDeriv κ (φ ν)) := by
  have hμ1 : 1 ≤ μ := one_le_iff_pos.2 ((bot_le (a := ν)).trans_lt hνμ)
  intro z hz
  exact Set.mem_iInter.1 (Set.mem_iInter.1 (hcond μ hμ1 hμl hz) ν) hνμ

private lemma segInter_Iio_fp {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    {lam : Ordinal.{u}} (hlam_lim : IsSuccLimit lam)
    {φ : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hφ : ∀ μ < lam, IsNormalOn c.ord (φ μ))
    (hcond : ∀ μ, 1 ≤ μ → μ < lam →
      segVal c.ord (φ μ) ⊆ ⋂ ν < μ, segVal c.ord (segDeriv c.ord (φ ν)))
    (hψ_val : segVal c.ord (segInter c.ord fun μ : Set.Iio lam ↦ φ μ.val) =
      ⋂ μ : Set.Iio lam, segVal c.ord (φ μ.val))
    {z μ : Ordinal.{u}} (hz₁ : 1 ≤ z) (hzc : z < c.ord) (hμ : μ < lam) :
    φ μ (segInter c.ord (fun ν : Set.Iio lam ↦ φ ν.val) z) =
      segInter c.ord (fun ν : Set.Iio lam ↦ φ ν.val) z := by
  have hμ1 : μ + 1 < lam := hlam_lim.add_one_lt hμ
  have hmem : segInter c.ord (fun ν : Set.Iio lam ↦ φ ν.val) z ∈
      segVal c.ord (segInter c.ord fun ν : Set.Iio lam ↦ φ ν.val) :=
    ⟨z, ⟨hz₁, hzc⟩, rfl⟩
  rw [hψ_val] at hmem
  have hmem1 := Set.mem_iInter.1 hmem ⟨μ + 1, hμ1⟩
  have hmemd := segVal_subset_of_condI hcond (lt_add_one μ) hμ1 hmem1
  exact ((hφ μ hμ).mem_segVal_segDeriv_iff hc hc₀).1 hmemd |>.2.2

private lemma segInter_Iio_strictMono_comp {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    {lam π : Ordinal.{u}} (hπ_lim : IsSuccLimit π)
    {σ : Ordinal.{u} → Ordinal.{u}} (hσ_mono : ∀ ⦃a b⦄, a < b → b < π → σ a < σ b)
    (hσ_lt : ∀ ν < π, σ ν < lam)
    {φ : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hφ : ∀ μ < lam, IsNormalOn c.ord (φ μ))
    (hlim_val : ∀ μ < lam, ∀ z ∈ segVal c.ord (φ μ), IsSuccLimit z)
    (hcond : ∀ μ, 1 ≤ μ → μ < lam →
      segVal c.ord (φ μ) ⊆ ⋂ ν < μ, segVal c.ord (segDeriv c.ord (φ ν)))
    {a : Ordinal.{u}} (ha₁ : 1 ≤ a) (hac : a < c.ord) (ha_nlim : ¬ IsSuccLimit a) :
    StrictMono (fun ν : Set.Iio π ↦ φ (σ ν.val) a) := by
  have hmono : Monotone (fun ν : Set.Iio π ↦ φ (σ ν.val) a) := by
    intro x y hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hxμ := hσ_lt x.val x.property
      have hyμ := hσ_lt y.val y.property
      have hsub : segVal c.ord (φ (σ y.val)) ⊆ segVal c.ord (φ (σ x.val)) :=
        (segVal_subset_of_condI hcond (hσ_mono hlt y.property) hyμ).trans
          ((hφ (σ x.val) hxμ).segVal_segDeriv_subset hc hc₀)
      exact (hφ (σ x.val) hxμ).le_of_segVal_subset (hφ (σ y.val) hyμ) hsub ha₁ hac
  intro x y hxy
  have hsucc : x.val + 1 < π := hπ_lim.add_one_lt x.property
  have hx1_le_y : x.val + 1 ≤ y.val := add_one_le_of_lt hxy
  have hle1 : φ (σ (x.val + 1)) a ≤ φ (σ y.val) a :=
    hmono (show (⟨x.val + 1, hsucc⟩ : Set.Iio π) ≤ y from hx1_le_y)
  have hlt1 : φ (σ x.val) a < φ (σ (x.val + 1)) a := by
    have hxμ := hσ_lt x.val x.property
    have hx1μ := hσ_lt (x.val + 1) hsucc
    have hmem : φ (σ (x.val + 1)) a ∈ segVal c.ord (φ (σ (x.val + 1))) := ⟨a, ⟨ha₁, hac⟩, rfl⟩
    have hlim_x1 := hlim_val (σ (x.val + 1)) hx1μ _ hmem
    have hfp : φ (σ x.val) (φ (σ (x.val + 1)) a) = φ (σ (x.val + 1)) a := by
      have hmemd := segVal_subset_of_condI hcond (hσ_mono (lt_add_one x.val) hsucc) hx1μ hmem
      exact ((hφ (σ x.val) hxμ).mem_segVal_segDeriv_iff hc hc₀).1 hmemd |>.2.2
    have hle_x1 : φ (σ x.val) a ≤ φ (σ (x.val + 1)) a :=
      hmono (show x ≤ (⟨x.val + 1, hsucc⟩ : Set.Iio π) from (lt_add_one x.val).le)
    refine hle_x1.lt_of_ne fun heq ↦ ?_
    have hinj : a = φ (σ (x.val + 1)) a := by
      have hico := (hφ (σ (x.val + 1)) hx1μ).mapsTo ha₁ hac
      exact ((hφ (σ x.val) hxμ).eq_iff ha₁ hac hico.1 hico.2).1 (heq.trans hfp.symm)
    exact ha_nlim (hinj ▸ hlim_x1)
  exact hlt1.trans_le hle1

private lemma iSup_segInter_Iio_mem_segVal {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    {lam π : Ordinal.{u}}
    {σ : Ordinal.{u} → Ordinal.{u}} (hσ_mono : ∀ ⦃a b⦄, a < b → b < π → σ a < σ b)
    (hσ_lt : ∀ ν < π, σ ν < lam) (hσ_sup : ⨆ ν : Set.Iio π, σ ν.val = lam)
    {φ : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hφ : ∀ μ < lam, IsNormalOn c.ord (φ μ))
    (hcond : ∀ μ, 1 ≤ μ → μ < lam →
      segVal c.ord (φ μ) ⊆ ⋂ ν < μ, segVal c.ord (segDeriv c.ord (φ ν)))
    (hψ_val : segVal c.ord (segInter c.ord fun μ : Set.Iio lam ↦ φ μ.val) =
      ⋂ μ : Set.Iio lam, segVal c.ord (φ μ.val))
    {a b : Ordinal.{u}} (ha₁ : 1 ≤ a) (hac : a < c.ord) (hbc : b < c.ord)
    (hsm : StrictMono (fun ν : Set.Iio π ↦ φ (σ ν.val) a))
    (hle_b : ∀ ν : Set.Iio π, φ (σ ν.val) a ≤ b) :
    ⨆ ν : Set.Iio π, φ (σ ν.val) a ∈
      segVal c.ord (segInter c.ord fun μ : Set.Iio lam ↦ φ μ.val) := by
  have hlim_c : IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  set u := ⨆ ν : Set.Iio π, φ (σ ν.val) a
  rw [hψ_val, Set.mem_iInter]
  intro ⟨μ, hμ⟩
  have hlt_sup : μ < ⨆ ν : Set.Iio π, σ ν.val := hσ_sup.symm ▸ hμ
  obtain ⟨ν₀, hν₀⟩ := Ordinal.lt_iSup_iff.1 hlt_sup
  have hu_tail : u = sSup (Set.range fun ν : {ν : Set.Iio π // ν₀.val ≤ ν.val} ↦
      φ (σ ν.val.val) a) := by
    rw [sSup_range]
    refine le_antisymm (Ordinal.iSup_le fun ν ↦ ?_) (Ordinal.iSup_le fun ν ↦ ?_)
    · rcases le_total ν₀.val ν.val with hle | hle
      · exact Ordinal.le_iSup (fun w : {ν : Set.Iio π // ν₀.val ≤ ν.val} ↦
          φ (σ w.val.val) a) ⟨ν, hle⟩
      · exact (hsm.monotone (Subtype.mk_le_mk.2 hle)).trans
          (Ordinal.le_iSup (fun w : {ν : Set.Iio π // ν₀.val ≤ ν.val} ↦
            φ (σ w.val.val) a) ⟨ν₀, le_rfl⟩)
    · exact Ordinal.le_iSup (fun w : Set.Iio π ↦ φ (σ w.val) a) ν.val
  have : Nonempty {ν : Set.Iio π // ν₀.val ≤ ν.val} := ⟨⟨ν₀, le_rfl⟩⟩
  rw [hu_tail]
  refine segVal_dirSupClosed hlim_c (hφ μ hμ) ?_ (Set.range_nonempty _) hbc ?_
  · rintro _ ⟨ν, rfl⟩
    have hμ_lt : μ < σ ν.val.val := by
      rcases eq_or_lt_of_le ν.property with heq | hlt
      · exact heq ▸ hν₀
      · exact hν₀.trans (hσ_mono hlt ν.val.property)
    have hsub := (segVal_subset_of_condI hcond hμ_lt (hσ_lt ν.val.val ν.val.property)).trans
      ((hφ μ hμ).segVal_segDeriv_subset hc hc₀)
    exact hsub ⟨a, ⟨ha₁, hac⟩, rfl⟩
  · rintro _ ⟨ν, rfl⟩
    exact hle_b ν.val

/-- Veblen's successor limit formula for an intersection `ψ` of a derivative-descending family of
normal functions of length `lam < c.ord`. -/
lemma segInter_add_one_eq_iSup {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    {lam π : Ordinal.{u}} (hlam_lim : IsSuccLimit lam) (hlamc : lam < c.ord)
    (hπ_lim : IsSuccLimit π)
    {σ : Ordinal.{u} → Ordinal.{u}} (hσ_mono : ∀ ⦃a b⦄, a < b → b < π → σ a < σ b)
    (hσ_lt : ∀ ν < π, σ ν < lam) (hσ_sup : ⨆ ν : Set.Iio π, σ ν.val = lam)
    {φ : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hφ : ∀ μ < lam, IsNormalOn c.ord (φ μ))
    (hlim_val : ∀ μ < lam, ∀ z ∈ segVal c.ord (φ μ), IsSuccLimit z)
    (hcond : ∀ μ, 1 ≤ μ → μ < lam →
      segVal c.ord (φ μ) ⊆ ⋂ ν < μ, segVal c.ord (segDeriv c.ord (φ ν)))
    {x : Ordinal.{u}} (hx₁ : 1 ≤ x) (hxκ : x + 1 < c.ord) :
    let ψ := segInter c.ord fun μ : Set.Iio lam ↦ φ μ.val
    ψ (x + 1) = ⨆ ν : Set.Iio π, φ (σ ν.val) (ψ x + 1) ∧
      StrictMono (fun ν : Set.Iio π ↦ φ (σ ν.val) (ψ x + 1)) := by
  intro ψ
  obtain ⟨hψ_norm, hψ_val⟩ := isNormalOn_segInter_Iio hc hc₀ hlam_lim hlamc hφ
  have hlim_c : IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  have hψx_ico : 1 ≤ ψ x ∧ ψ x < c.ord := hψ_norm.mapsTo hx₁ ((lt_add_one x).trans hxκ)
  have hψx1_ico : 1 ≤ ψ x + 1 ∧ ψ x + 1 < c.ord := ⟨le_add_self, hlim_c.add_one_lt hψx_ico.2⟩
  have hψx1_fp : ∀ μ < lam, φ μ (ψ (x + 1)) = ψ (x + 1) := fun μ hμ ↦
    segInter_Iio_fp hc hc₀ hlam_lim hφ hcond hψ_val le_add_self hxκ hμ
  have hle_α : ∀ ν : Set.Iio π, ψ x + 1 ≤ φ (σ ν.val) (ψ x + 1) ∧
      φ (σ ν.val) (ψ x + 1) ≤ ψ (x + 1) := by
    intro ν
    have hμ := hσ_lt ν.val ν.property
    have hνnorm := hφ (σ ν.val) hμ
    refine ⟨hνnorm.le_apply hψx1_ico.1 hψx1_ico.2, ?_⟩
    have hlt_x : ψ x + 1 ≤ ψ (x + 1) :=
      add_one_le_of_lt (hψ_norm.strictMonoOn hx₁ (lt_add_one x) hxκ)
    rw [← hψx1_fp (σ ν.val) hμ]
    exact hνnorm.monotoneOn hψx1_ico.1 hlt_x (hψ_norm.lt le_add_self hxκ)
  have hsm : StrictMono (fun ν : Set.Iio π ↦ φ (σ ν.val) (ψ x + 1)) :=
    segInter_Iio_strictMono_comp hc hc₀ hπ_lim hσ_mono hσ_lt hφ hlim_val hcond
      hψx1_ico.1 hψx1_ico.2 (not_isSuccLimit_succ _)
  refine ⟨le_antisymm ?_ (Ordinal.iSup_le fun ν ↦ (hle_α ν).2), hsm⟩
  have hu_mem : ⨆ ν : Set.Iio π, φ (σ ν.val) (ψ x + 1) ∈ segVal c.ord ψ :=
    iSup_segInter_Iio_mem_segVal hc hc₀ hσ_mono hσ_lt hσ_sup hφ hcond hψ_val
      hψx1_ico.1 hψx1_ico.2 (hψ_norm.lt le_add_self hxκ) hsm (fun ν ↦ (hle_α ν).2)
  obtain ⟨z, hz₁, hzc, hz_eq⟩ := mem_segVal_iff.1 hu_mem
  have hxz : x < z := by
    have h0π : (0 : Ordinal.{u}) < π := hπ_lim.bot_lt
    have hle_u : ψ x + 1 ≤ ⨆ ν : Set.Iio π, φ (σ ν.val) (ψ x + 1) := (hle_α ⟨0, h0π⟩).1.trans
      (Ordinal.le_iSup (fun ν : Set.Iio π ↦ φ (σ ν.val) (ψ x + 1)) ⟨0, h0π⟩)
    have hlt_z : ψ x < ψ z := (lt_add_one _).trans_le (hle_u.trans_eq hz_eq.symm)
    exact (hψ_norm.lt_iff hx₁ ((lt_add_one x).trans hxκ) hz₁ hzc).1 hlt_z
  rw [← hz_eq]
  exact hψ_norm.monotoneOn le_add_self (add_one_le_of_lt hxz) hzc

/-- Veblen's initial limit formula for an intersection `ψ` of a derivative-descending family of
normal functions of length `lam < c.ord`. -/
lemma segInter_one_eq_iSup {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    {lam π : Ordinal.{u}} (hlam_lim : IsSuccLimit lam) (hlamc : lam < c.ord)
    (hπ_lim : IsSuccLimit π)
    {σ : Ordinal.{u} → Ordinal.{u}} (hσ_mono : ∀ ⦃a b⦄, a < b → b < π → σ a < σ b)
    (hσ_lt : ∀ ν < π, σ ν < lam) (hσ_sup : ⨆ ν : Set.Iio π, σ ν.val = lam)
    {φ : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hφ : ∀ μ < lam, IsNormalOn c.ord (φ μ))
    (hlim_val : ∀ μ < lam, ∀ z ∈ segVal c.ord (φ μ), IsSuccLimit z)
    (hcond : ∀ μ, 1 ≤ μ → μ < lam →
      segVal c.ord (φ μ) ⊆ ⋂ ν < μ, segVal c.ord (segDeriv c.ord (φ ν))) :
    let ψ := segInter c.ord fun μ : Set.Iio lam ↦ φ μ.val
    ψ 1 = ⨆ ν : Set.Iio π, φ (σ ν.val) 1 ∧
      StrictMono (fun ν : Set.Iio π ↦ φ (σ ν.val) 1) := by
  intro ψ
  obtain ⟨hψ_norm, hψ_val⟩ := isNormalOn_segInter_Iio hc hc₀ hlam_lim hlamc hφ
  have hlim_c : IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  have h1c : 1 < c.ord := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hlim_c)
  have hψ1_fp : ∀ μ < lam, φ μ (ψ 1) = ψ 1 := fun μ hμ ↦
    segInter_Iio_fp hc hc₀ hlam_lim hφ hcond hψ_val le_rfl h1c hμ
  have hle_α : ∀ ν : Set.Iio π, φ (σ ν.val) 1 ≤ ψ 1 := by
    intro ν
    have hμ := hσ_lt ν.val ν.property
    rw [← hψ1_fp (σ ν.val) hμ]
    exact (hφ (σ ν.val) hμ).monotoneOn le_rfl (hψ_norm.one_le le_rfl h1c) (hψ_norm.lt le_rfl h1c)
  have hsm : StrictMono (fun ν : Set.Iio π ↦ φ (σ ν.val) 1) :=
    segInter_Iio_strictMono_comp hc hc₀ hπ_lim hσ_mono hσ_lt hφ hlim_val hcond le_rfl h1c
      (by rw [← zero_add (1 : Ordinal.{u})]; exact not_isSuccLimit_succ (0 : Ordinal.{u}))
  refine ⟨le_antisymm ?_ (Ordinal.iSup_le hle_α), hsm⟩
  have hu_mem : ⨆ ν : Set.Iio π, φ (σ ν.val) 1 ∈ segVal c.ord ψ :=
    iSup_segInter_Iio_mem_segVal hc hc₀ hσ_mono hσ_lt hσ_sup hφ hcond hψ_val
      le_rfl h1c (hψ_norm.lt le_rfl h1c) hsm hle_α
  obtain ⟨z, hz₁, hzc, hz_eq⟩ := mem_segVal_iff.1 hu_mem
  rw [← hz_eq]
  exact hψ_norm.monotoneOn le_rfl hz₁ hzc

/-! ### Diagonalization of a `c.ord`-length family of normal functions -/

/-- Diagonalization `x ↦ φ x 1` of a coherent `c.ord`-length family of normal functions on
`[1, c.ord)` is again normal on `[1, c.ord)`. -/
lemma isNormalOn_diag_one {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    {φ : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hφ : ∀ μ < c.ord, IsNormalOn c.ord (φ μ))
    (hsub : ∀ μ, 1 ≤ μ → μ < c.ord →
      segVal c.ord (φ μ) ⊆ ⋂ ν < μ, segVal c.ord (segDeriv c.ord (φ ν)))
    (hlim : ∀ μ < c.ord, IsSuccLimit μ →
      segVal c.ord (φ μ) = ⋂ ν : Set.Iio μ, segVal c.ord (φ ν.val))
    (hlim_val : ∀ μ < c.ord, ∀ z ∈ segVal c.ord (φ μ), IsSuccLimit z) :
    IsNormalOn c.ord (fun x ↦ φ x 1) := by
  have hlim_c : IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  have h1c : 1 < c.ord := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hlim_c)
  have hsm : ∀ ⦃x y⦄, 1 ≤ x → x < y → y < c.ord → φ x 1 < φ y 1 := by
    intro x y _ hxy hyc
    have hy1 : 1 ≤ y := one_le_iff_pos.2 ((bot_le (a := x)).trans_lt hxy)
    have hxy_sub : φ y 1 ∈ segVal c.ord (segDeriv c.ord (φ x)) :=
      Set.mem_iInter.1 (Set.mem_iInter.1 (hsub y hy1 hyc ⟨1, ⟨le_rfl, h1c⟩, rfl⟩) x) hxy
    have hy1c := (hφ y hyc).mapsTo le_rfl h1c
    have hfp : φ x (φ y 1) = φ y 1 :=
      ((hφ x (hxy.trans hyc)).mem_segVal_segDeriv_iff hc hc₀).1 hxy_sub |>.2.2
    have hle : φ x 1 ≤ φ y 1 := by
      have hsub' : segVal c.ord (φ y) ⊆ segVal c.ord (φ x) := fun z hz ↦
        (hφ x (hxy.trans hyc)).segVal_segDeriv_subset hc hc₀
          (Set.mem_iInter.1 (Set.mem_iInter.1 (hsub y hy1 hyc hz) x) hxy)
      exact (hφ x (hxy.trans hyc)).le_of_segVal_subset (hφ y hyc) hsub' le_rfl h1c
    refine hle.lt_of_ne fun heq ↦ ?_
    have hinj : 1 = φ y 1 := ((hφ x (hxy.trans hyc)).eq_iff le_rfl h1c hy1c.1 hy1c.2).1
      (heq.trans hfp.symm)
    have hlim_y := hlim_val y hyc (φ y 1) ⟨1, ⟨le_rfl, h1c⟩, rfl⟩
    rw [← hinj, ← zero_add (1 : Ordinal.{u})] at hlim_y
    exact not_isSuccLimit_succ (0 : Ordinal.{u}) hlim_y
  refine ⟨fun x _ hxc ↦ (hφ x hxc).mapsTo le_rfl h1c, hsm, fun x _ hxc hxlim ↦ ?_⟩
  have hext : ∀ y, 1 ≤ y → y < c.ord → φ x y =
      segInter c.ord (fun ν : Set.Iio x ↦ φ ν.val) y := by
    obtain ⟨hnorm_i, hval_i⟩ := isNormalOn_segInter_Iio hc hc₀ hxlim hxc
      fun ν hν ↦ hφ ν (hν.trans hxc)
    have heq_val : segVal c.ord (φ x) =
        segVal c.ord (segInter c.ord fun ν : Set.Iio x ↦ φ ν.val) :=
      (hlim x hxc hxlim).trans hval_i.symm
    exact fun y hy₁ hyc ↦ (hφ x hxc).ext_of_segVal_eq hnorm_i heq_val hy₁ hyc
  rw [hext 1 le_rfl h1c]
  have h1x : 1 < x := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hxlim)
  have hsup : ⨆ ν : Set.Iio x, ν.val = x := hxlim.iSup_Iio
  have h3 := (segInter_one_eq_iSup hc hc₀ hxlim hxc hxlim (fun _ _ h _ ↦ h) (fun _ h ↦ h)
    hsup (fun μ hμ ↦ hφ μ (hμ.trans hxc)) (fun μ hμ ↦ hlim_val μ (hμ.trans hxc))
    (fun μ hμ1 hμx ↦ hsub μ hμ1 (hμx.trans hxc))).1
  rw [h3]
  refine le_antisymm (Ordinal.iSup_le fun ν ↦ ?_) (Ordinal.iSup_le fun y ↦ ?_)
  · rcases lt_or_ge ν.val 1 with hν1 | hν1
    · rw [lt_one_iff.1 hν1]
      have hsub01 : segVal c.ord (φ 1) ⊆ segVal c.ord (φ 0) := fun z hz ↦
        (hφ 0 hc.ord_pos).segVal_segDeriv_subset hc hc₀
          (Set.mem_iInter.1 (Set.mem_iInter.1 (hsub 1 le_rfl h1c hz) 0) zero_lt_one)
      have h01 : φ 0 1 ≤ φ 1 1 :=
        (hφ 0 hc.ord_pos).le_of_segVal_subset (hφ 1 h1c) hsub01 le_rfl h1c
      exact h01.trans (Ordinal.le_iSup (fun y : Set.Ico 1 x ↦ φ y.val 1) ⟨1, le_rfl, h1x⟩)
    · exact Ordinal.le_iSup (fun y : Set.Ico 1 x ↦ φ y.val 1) ⟨ν.val, hν1, ν.property⟩
  · exact Ordinal.le_iSup (fun ν : Set.Iio x ↦ φ ν.val 1) ⟨y.val, y.property.2⟩

/-- For any fixed `a` with `1 < a < c.ord`, the shifted slice `μ ↦ φ μ a` fails to be normal on
`[1, c.ord)` whenever the diagonal `x ↦ φ x 1` is normal on `[1, c.ord)`. -/
lemma not_isNormalOn_diag_of_one_lt {c : Cardinal.{u}} (hc : c.IsRegular) (hc₀ : c ≠ ℵ₀)
    {φ : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hdiag : IsNormalOn c.ord (fun x ↦ φ x 1))
    (hφ : ∀ μ < c.ord, IsNormalOn c.ord (φ μ))
    {a : Ordinal.{u}} (ha1 : 1 < a) (hac : a < c.ord) :
    ¬ IsNormalOn c.ord (fun μ ↦ φ μ a) := by
  intro hnorm
  have hlim_c : IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  have h1c : 1 < c.ord := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hlim_c)
  have hgt : ∀ μ, 1 ≤ μ → μ < c.ord → μ < φ μ a := fun μ hμ₁ hμc ↦
    (hdiag.le_apply hμ₁ hμc).trans_lt ((hφ μ hμc).strictMonoOn le_rfl ha1 hac)
  have hderiv := (hnorm.isNormalOn_segDeriv hc hc₀).mapsTo le_rfl h1c
  have hfp := hnorm.segDeriv_fp hc hc₀ le_rfl h1c
  exact (hgt _ hderiv.1 hderiv.2).ne hfp.symm

end Ordinal
