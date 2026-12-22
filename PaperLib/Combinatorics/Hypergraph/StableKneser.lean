module

public import PaperLib.Combinatorics.Hypergraph.EquitableDefect
public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Defs

/-!
# Almost-Stable and Stable Subhypergraphs and Shaebani's Almost-Stable Kneser Conjecture

This module develops `s`-stable and almost `s`-stable subsets on `Fin n` (`Set.IsSStable`,
`Finset.IsSStable`, `Set.IsAlmostSStable`, `Finset.IsAlmostSStable`), cyclic shift invariance on
`Fin n` (`Equiv.addRight`, `Set.isSStable_image_addRight`), bridges at `s = 2` to path/cycle
stability (`Finset.isAlmostSStable_two_iff_isLinearlyStable`,
`Finset.isSStable_two_iff_isCyclicallyStable`), the cardinality bound `r * s ≤ n` for `s`-stable
subsets (`Set.mul_le_of_isSStable`), the endpoint intersection lemma for almost `s`-stable subsets
that are not `s`-stable (`Set.exists_val_lt_sub_one_of_isAlmostSStable_of_not_isSStable`), the
spanning `s`-stable and almost-`s`-stable subhypergraphs (`Hypergraph.sStableSub`,
`Hypergraph.almostSStableSub`), the unconditional one-color extension bound on general Kneser
chromatic numbers (`Hypergraph.chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one`), and
Shaebani's open almost-stable Kneser conjecture (`Hypergraph.AlmostStableKneserConjectureAt`,
`Hypergraph.AlmostStableKneserConjecture`) together with unconditional `s = 1` and small-ground-set
cases and sharpness witnesses.

## Main declarations

- `Set.IsAlmostSStable`, `Finset.IsAlmostSStable`,
  `Finset.isAlmostSStable_two_iff_isLinearlyStable`:
  almost `s`-stable subsets on `Fin n` and equivalence at `s = 2` with `Finset.IsLinearlyStable`.
- `Set.IsSStable`, `Finset.IsSStable`, `Set.isSStable_image_addRight`,
  `Finset.isSStable_two_iff_isCyclicallyStable`, `Set.mul_le_of_isSStable`,
  `Set.exists_val_lt_sub_one_of_isAlmostSStable_of_not_isSStable`: `s`-stable subsets on `Fin n`,
  cyclic shift invariance, equivalence at `s = 2` with `Finset.IsCyclicallyStable`, the `r * s ≤ n`
  size threshold, and the endpoint intersection lemma.
- `Hypergraph.sStableSub`, `Hypergraph.almostSStableSub`,
  `Hypergraph.sStableSub_isSubhypergraph_almostSStableSub`,
  `Hypergraph.chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one`,
  `Hypergraph.chromaticNum_kneserHypergraph_almostSStableSub_le_add_one`: spanning `s`-stable and
  almost-`s`-stable subhypergraphs and the unconditional one-color Kneser chromatic extension bound.
- `Hypergraph.AlmostStableKneserConjectureAt`, `Hypergraph.AlmostStableKneserConjecture`,
  `Hypergraph.almostStableKneserConjectureAt_iff_chromaticNum`,
  `Hypergraph.almostStableKneserConjectureAt_iff_colorabilityDefect_le`,
  `Hypergraph.ceil_colorabilityDefect_div_le_chromaticNumber_almostSStableSub_one`,
  `Hypergraph.almostStableKneserConjectureAt_one`,
  `Hypergraph.almostStableKneserConjectureAt_of_le`,
  `Hypergraph.almostStableKneserConjectureAt_of_lt`: Shaebani's almost-stable Kneser conjecture,
  natural-number reformulations, and unconditional proofs for `s = 1` and whenever `n ≤ r`.
-/

@[expose] public section

open scoped Finset Function Hypergraph

/-! ### 1. Almost `s`-Stable and `s`-Stable Subsets on `Fin n` -/

namespace Set

section Stability

/-- A subset `e : Set (Fin n)` is *almost `s`-stable* if every pair of distinct elements
`x, y ∈ e` satisfies `s ≤ |x.val - y.val|` in `ℤ`. -/
def IsAlmostSStable {n : ℕ} (s : ℕ) (e : Set (Fin n)) : Prop :=
  ∀ x ∈ e, ∀ y ∈ e, x ≠ y → (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)|

theorem isAlmostSStable_def {n : ℕ} (s : ℕ) (e : Set (Fin n)) : e.IsAlmostSStable s =
    (∀ x ∈ e, ∀ y ∈ e, x ≠ y → (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)|) := rfl

@[grind =] theorem isAlmostSStable_iff {n s : ℕ} {e : Set (Fin n)} : e.IsAlmostSStable s ↔
    ∀ x ∈ e, ∀ y ∈ e, x ≠ y → (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)| := Iff.rfl

@[simp] theorem isAlmostSStable_empty {n : ℕ} (s : ℕ) : (∅ : Set (Fin n)).IsAlmostSStable s :=
  fun _ hx ↦ False.elim hx

@[simp] theorem isAlmostSStable_singleton {n : ℕ} (s : ℕ) (x : Fin n) :
    ({x} : Set (Fin n)).IsAlmostSStable s := by
  intro a ha b hb hab; rw [mem_singleton_iff] at ha hb; exact absurd (ha.trans hb.symm) hab

/-- Every subset of `Fin n` of natural cardinality at most `1` is vacuously almost `s`-stable. -/
theorem isAlmostSStable_of_ncard_le_one {n s : ℕ} {e : Set (Fin n)} (he : e.ncard ≤ 1) :
    e.IsAlmostSStable s := fun x hx y hy hne ↦ by
  have := (one_lt_ncard (toFinite e)).mpr ⟨x, hx, y, hy, hne⟩; omega

/-- Almost `s`-stability is downward closed under subset inclusion. -/
theorem IsAlmostSStable.subset {n s : ℕ} {e₁ e₂ : Set (Fin n)} (hsub : e₁ ⊆ e₂)
    (h : e₂.IsAlmostSStable s) : e₁.IsAlmostSStable s :=
  fun x hx y hy hne ↦ h x (hsub hx) y (hsub hy) hne

/-- Almost `s`-stability is antitone in the separation parameter `s`. -/
theorem IsAlmostSStable.anti_left {n s₁ s₂ : ℕ} {e : Set (Fin n)} (hs : s₁ ≤ s₂)
    (h : e.IsAlmostSStable s₂) : e.IsAlmostSStable s₁ :=
  fun x hx y hy hne ↦ (Nat.cast_le.mpr hs).trans (h x hx y hy hne)

@[simp] theorem isAlmostSStable_zero {n : ℕ} (e : Set (Fin n)) : e.IsAlmostSStable 0 :=
  fun _ _ _ _ _ ↦ by simp

@[simp] theorem isAlmostSStable_one {n : ℕ} (e : Set (Fin n)) : e.IsAlmostSStable 1 := by
  intro x _ y _ hne
  have hval : x.val ≠ y.val := fun h ↦ hne (Fin.ext h)
  rw [Nat.cast_one, le_abs]; omega

/-- A subset `e : Set (Fin n)` is almost `2`-stable iff it contains no consecutive pair
`{i, i + 1}`. -/
theorem isAlmostSStable_two_iff {n : ℕ} {e : Set (Fin n)} :
    e.IsAlmostSStable 2 ↔
      ∀ i : ℕ, (hi : i + 1 < n) → ¬ (⟨i, by omega⟩ ∈ e ∧ ⟨i + 1, hi⟩ ∈ e) := by
  constructor
  · intro h i hi ⟨h0, h1⟩
    have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := by simp [Fin.ext_iff]
    have habs := le_abs.mp (h _ h0 _ h1 hne)
    change (2 : ℤ) ≤ (i : ℤ) - ↑(i + 1) ∨ (2 : ℤ) ≤ -((i : ℤ) - ↑(i + 1)) at habs
    omega
  · intro h x hx y hy hne
    have hval : x.val ≠ y.val := fun hEq ↦ hne (Fin.ext hEq)
    by_contra hlt
    rw [Nat.cast_ofNat, le_abs, not_or] at hlt
    rcases (show y.val = x.val + 1 ∨ x.val = y.val + 1 by omega) with hyx | hxy
    · exact h x.val (hyx ▸ y.isLt) ⟨hx, by convert hy; omega⟩
    · exact h y.val (hxy ▸ x.isLt) ⟨hy, by convert hx; omega⟩

/-- A subset `e : Set (Fin n)` is *`s`-stable* if every pair of distinct elements `x, y ∈ e`
satisfies `s ≤ |x.val - y.val| ≤ n - s` in `ℤ`. -/
def IsSStable {n : ℕ} (s : ℕ) (e : Set (Fin n)) : Prop :=
  ∀ x ∈ e, ∀ y ∈ e, x ≠ y →
    (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)| ∧ |(x.val : ℤ) - (y.val : ℤ)| ≤ (n : ℤ) - (s : ℤ)

theorem isSStable_def {n : ℕ} (s : ℕ) (e : Set (Fin n)) : e.IsSStable s =
    (∀ x ∈ e, ∀ y ∈ e, x ≠ y → (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)| ∧
      |(x.val : ℤ) - (y.val : ℤ)| ≤ (n : ℤ) - (s : ℤ)) := rfl

@[grind =] theorem isSStable_iff {n s : ℕ} {e : Set (Fin n)} : e.IsSStable s ↔
    ∀ x ∈ e, ∀ y ∈ e, x ≠ y → (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)| ∧
      |(x.val : ℤ) - (y.val : ℤ)| ≤ (n : ℤ) - (s : ℤ) := Iff.rfl

/-- Every `s`-stable subset of `Fin n` is almost `s`-stable. -/
theorem IsSStable.isAlmostSStable {n s : ℕ} {e : Set (Fin n)} (h : e.IsSStable s) :
    e.IsAlmostSStable s := fun x hx y hy hne ↦ (h x hx y hy hne).1

@[simp] theorem isSStable_empty {n : ℕ} (s : ℕ) : (∅ : Set (Fin n)).IsSStable s :=
  fun _ hx ↦ False.elim hx

@[simp] theorem isSStable_singleton {n : ℕ} (s : ℕ) (x : Fin n) :
    ({x} : Set (Fin n)).IsSStable s := by
  intro a ha b hb hab; rw [mem_singleton_iff] at ha hb; exact absurd (ha.trans hb.symm) hab

/-- Every subset of `Fin n` of natural cardinality at most `1` is vacuously `s`-stable. -/
theorem isSStable_of_ncard_le_one {n s : ℕ} {e : Set (Fin n)} (he : e.ncard ≤ 1) :
    e.IsSStable s := fun x hx y hy hne ↦ by
  have := (one_lt_ncard (toFinite e)).mpr ⟨x, hx, y, hy, hne⟩; omega

/-- `s`-stability is downward closed under subset inclusion. -/
theorem IsSStable.subset {n s : ℕ} {e₁ e₂ : Set (Fin n)} (hsub : e₁ ⊆ e₂)
    (h : e₂.IsSStable s) : e₁.IsSStable s :=
  fun x hx y hy hne ↦ h x (hsub hx) y (hsub hy) hne

/-- `s`-stability is antitone in the separation parameter `s`. -/
theorem IsSStable.anti_left {n s₁ s₂ : ℕ} {e : Set (Fin n)} (hs : s₁ ≤ s₂)
    (h : e.IsSStable s₂) : e.IsSStable s₁ := fun x hx y hy hne ↦
  let ⟨hlo, hhi⟩ := h x hx y hy hne; ⟨(Nat.cast_le.mpr hs).trans hlo, by omega⟩

@[simp] theorem isSStable_zero {n : ℕ} (e : Set (Fin n)) : e.IsSStable 0 := by
  intro x _ y _ _
  have := x.isLt; have := y.isLt
  rw [Nat.cast_zero, sub_zero, le_abs, abs_le]; omega

@[simp] theorem isSStable_one {n : ℕ} (e : Set (Fin n)) : e.IsSStable 1 := by
  intro x _ y _ hne
  have : x.val ≠ y.val := fun h ↦ hne (Fin.ext h)
  have := x.isLt; have := y.isLt
  rw [Nat.cast_one, le_abs, abs_le]; omega

/-- For `2 ≤ n`, a subset `e : Set (Fin n)` is `2`-stable iff it is almost `2`-stable and does not
contain both endpoints `0` and `n - 1`. -/
theorem isSStable_two_iff {n : ℕ} (hn : 2 ≤ n) {e : Set (Fin n)} :
    e.IsSStable 2 ↔
      e.IsAlmostSStable 2 ∧ ¬ (⟨0, by omega⟩ ∈ e ∧ ⟨n - 1, by omega⟩ ∈ e) := by
  constructor
  · intro h
    refine ⟨h.isAlmostSStable, fun ⟨h0, hlast⟩ ↦ ?_⟩
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hhi := abs_le.mp (h _ h0 _ hlast hne).2
    change -((n : ℤ) - 2) ≤ (0 : ℤ) - ↑(n - 1) ∧ (0 : ℤ) - ↑(n - 1) ≤ (n : ℤ) - 2 at hhi
    omega
  · rintro ⟨halm, hend⟩ x hx y hy hne
    refine ⟨halm x hx y hy hne, ?_⟩
    have hxlt := x.isLt
    have hylt := y.isLt
    rw [Nat.cast_ofNat, abs_le]
    by_contra hgt
    rcases (show (x.val = 0 ∧ y.val = n - 1) ∨ (y.val = 0 ∧ x.val = n - 1) by omega) with
        ⟨hx0, hyl⟩ | ⟨hy0, hxl⟩
    · exact hend ⟨(Fin.ext hx0 : x = ⟨0, by omega⟩) ▸ hx,
        (Fin.ext hyl : y = ⟨n - 1, by omega⟩) ▸ hy⟩
    · exact hend ⟨(Fin.ext hy0 : y = ⟨0, by omega⟩) ▸ hy,
        (Fin.ext hxl : x = ⟨n - 1, by omega⟩) ▸ hx⟩

/-- When `n < 2 * s`, no subset `e : Set (Fin n)` with `2 ≤ e.ncard` is `s`-stable. -/
theorem not_isSStable_of_two_le_ncard_of_lt_two_mul {n s : ℕ} {e : Set (Fin n)}
    (hcard : 2 ≤ e.ncard) (hlt : n < 2 * s) : ¬ e.IsSStable s := by
  intro h
  obtain ⟨x, hx, y, hy, hne⟩ := (one_lt_ncard (toFinite e)).mp (by omega)
  obtain ⟨hlo, hhi⟩ := h x hx y hy hne
  omega

private lemma val_add_fin_eq_ite {n : ℕ} (a c : Fin n) :
    ((a + c).val : ℤ) =
      if a.val + c.val < n then (a.val : ℤ) + c.val else (a.val : ℤ) + c.val - n := by
  rw [Fin.val_add]
  split_ifs with hlt
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hlt2 : a.val + c.val - n < n := by have := a.isLt; have := c.isLt; omega
    have hsub : a.val + c.val = (a.val + c.val - n) + n := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    omega

private lemma isSStable_image_add_imp {n : ℕ} [NeZero n] (c : Fin n) {s : ℕ}
    {e : Set (Fin n)} (h : e.IsSStable s) : ((· + c) '' e).IsSStable s := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun hEq ↦ hne (congrArg (· + c) hEq)
  obtain ⟨hlo, hhi⟩ := h x hx y hy hxy
  rw [le_abs] at hlo
  rw [abs_le] at hhi
  simp only [val_add_fin_eq_ite]
  have hxlt := x.isLt
  have hylt := y.isLt
  split_ifs <;> · rw [le_abs, abs_le]; omega

/-- Cyclic shift invariance of `Set.IsSStable` under `(· + c)` image on `Fin n`. -/
@[simp]
theorem isSStable_image_add {n : ℕ} [NeZero n] (c : Fin n) (s : ℕ) (e : Set (Fin n)) :
    ((· + c) '' e).IsSStable s ↔ e.IsSStable s := by
  refine ⟨fun h ↦ ?_, isSStable_image_add_imp c⟩
  have himg : (· + -c) '' ((· + c) '' e) = e := by
    rw [image_image]; ext x; simp
  exact himg ▸ isSStable_image_add_imp (-c) h

/-- Cyclic shift invariance of `Set.IsSStable` under `(· + c)` preimage on `Fin n`. -/
@[simp]
theorem isSStable_preimage_add {n : ℕ} [NeZero n] (c : Fin n) (s : ℕ) (e : Set (Fin n)) :
    ((· + c) ⁻¹' e).IsSStable s ↔ e.IsSStable s := by
  have heq : (· + c) ⁻¹' e = (· + -c) '' e := by
    rw [← Equiv.coe_addRight c, ← Equiv.image_symm_eq_preimage, Equiv.addRight_symm,
      Equiv.coe_addRight]
  rw [heq, isSStable_image_add]

/-- Cyclic shift invariance of `Set.IsSStable` under image by `Equiv.addRight c`. -/
theorem isSStable_image_addRight {n : ℕ} [NeZero n] (c : Fin n) (s : ℕ) (e : Set (Fin n)) :
    (Equiv.addRight c '' e).IsSStable s ↔ e.IsSStable s := by
  rw [Equiv.coe_addRight, isSStable_image_add]

/-- Cyclic shift invariance of `Set.IsSStable` under preimage by `Equiv.addRight c`. -/
theorem isSStable_preimage_addRight {n : ℕ} [NeZero n] (c : Fin n) (s : ℕ)
    (e : Set (Fin n)) : (Equiv.addRight c ⁻¹' e).IsSStable s ↔ e.IsSStable s := by
  rw [Equiv.coe_addRight, isSStable_preimage_add]

/-- **Endpoint intersection lemma.** Every subset `e : Set (Fin n)` that is almost `s`-stable
but not `s`-stable meets both `{x | x.val < s - 1}` and `{y | n - (s - 1) ≤ y.val}`. -/
theorem exists_val_lt_sub_one_of_isAlmostSStable_of_not_isSStable {n s : ℕ} {e : Set (Fin n)}
    (halm : e.IsAlmostSStable s) (hnot : ¬ e.IsSStable s) :
    (∃ x ∈ e, x.val < s - 1) ∧ (∃ y ∈ e, n - (s - 1) ≤ y.val) := by
  have hs2 : 2 ≤ s := by
    by_contra hlt
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · exact hnot (isSStable_zero e)
    · exact hnot (isSStable_one e)
  rw [isSStable_iff] at hnot; push Not at hnot
  obtain ⟨u, hu, v, hv, huv, hfail⟩ := hnot
  have hlo := le_abs.mp (halm u hu v hv huv)
  have hgt := lt_abs.mp (hfail (halm u hu v hv huv))
  have := u.isLt; have := v.isLt
  rcases lt_or_gt_of_ne (fun h ↦ huv (Fin.ext h)) with huv_lt | hvu_lt
  · exact ⟨⟨u, hu, by omega⟩, ⟨v, hv, by omega⟩⟩
  · exact ⟨⟨v, hv, by omega⟩, ⟨u, hu, by omega⟩⟩

end Stability

end Set

namespace Finset

section Stability

/-- A finset `A : Finset (Fin n)` is *almost `s`-stable* if
`(A : Set (Fin n)).IsAlmostSStable s`. -/
def IsAlmostSStable {n : ℕ} (s : ℕ) (A : Finset (Fin n)) : Prop :=
  (A : Set (Fin n)).IsAlmostSStable s

theorem isAlmostSStable_def {n : ℕ} (s : ℕ) (A : Finset (Fin n)) :
    A.IsAlmostSStable s = (A : Set (Fin n)).IsAlmostSStable s := rfl

@[simp] theorem coe_isAlmostSStable {n s : ℕ} {A : Finset (Fin n)} :
    (A : Set (Fin n)).IsAlmostSStable s ↔ A.IsAlmostSStable s := Iff.rfl

@[grind =] theorem isAlmostSStable_iff {n s : ℕ} {A : Finset (Fin n)} :
    A.IsAlmostSStable s ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)| := Iff.rfl

/-- Decidability of `Finset.IsAlmostSStable`. -/
instance instDecidablePredIsAlmostSStable {n : ℕ} (s : ℕ) :
    DecidablePred (IsAlmostSStable (n := n) s) :=
  fun A ↦ inferInstanceAs
    (Decidable (∀ x ∈ A, ∀ y ∈ A, x ≠ y → (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)|))

@[simp] theorem isAlmostSStable_empty {n : ℕ} (s : ℕ) : (∅ : Finset (Fin n)).IsAlmostSStable s := by
  rw [← coe_isAlmostSStable, coe_empty]; exact Set.isAlmostSStable_empty s

@[simp] theorem isAlmostSStable_singleton {n : ℕ} (s : ℕ) (x : Fin n) :
    ({x} : Finset (Fin n)).IsAlmostSStable s := by
  rw [← coe_isAlmostSStable, coe_singleton]; exact Set.isAlmostSStable_singleton s x

@[simp] theorem isAlmostSStable_zero {n : ℕ} (A : Finset (Fin n)) : A.IsAlmostSStable 0 :=
  Set.isAlmostSStable_zero _

@[simp] theorem isAlmostSStable_one {n : ℕ} (A : Finset (Fin n)) : A.IsAlmostSStable 1 :=
  Set.isAlmostSStable_one _

/-- Downward subset monotonicity of `Finset.IsAlmostSStable`. -/
theorem IsAlmostSStable.subset {n s : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hB : B.IsAlmostSStable s) : A.IsAlmostSStable s :=
  Set.IsAlmostSStable.subset (coe_subset.mpr hAB) hB

/-- Parameter antitonicity of `Finset.IsAlmostSStable`. -/
theorem IsAlmostSStable.anti_left {n s₁ s₂ : ℕ} {A : Finset (Fin n)} (hs : s₁ ≤ s₂)
    (h : A.IsAlmostSStable s₂) : A.IsAlmostSStable s₁ :=
  Set.IsAlmostSStable.anti_left hs h

/-- **Bridge at `s = 2`:** `A : Finset (Fin n)` is almost `2`-stable if and only if `A` is
linearly stable (`SimpleGraph.pathGraph n`-independent). -/
theorem isAlmostSStable_two_iff_isLinearlyStable {n : ℕ} (A : Finset (Fin n)) :
    A.IsAlmostSStable 2 ↔ A.IsLinearlyStable := by
  rw [← coe_isAlmostSStable, Set.isAlmostSStable_two_iff, isLinearlyStable_iff]; simp

/-- A finset `A : Finset (Fin n)` is *`s`-stable* if `(A : Set (Fin n)).IsSStable s`. -/
def IsSStable {n : ℕ} (s : ℕ) (A : Finset (Fin n)) : Prop :=
  (A : Set (Fin n)).IsSStable s

/-- Definitional unfolding of `Finset.IsSStable`. -/
theorem isSStable_def {n : ℕ} (s : ℕ) (A : Finset (Fin n)) :
    A.IsSStable s = (A : Set (Fin n)).IsSStable s := rfl

@[simp] theorem coe_isSStable {n s : ℕ} {A : Finset (Fin n)} :
    (A : Set (Fin n)).IsSStable s ↔ A.IsSStable s := Iff.rfl

/-- Elementwise characterization of `Finset.IsSStable`. -/
@[grind =] theorem isSStable_iff {n s : ℕ} {A : Finset (Fin n)} :
    A.IsSStable s ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)| ∧
          |(x.val : ℤ) - (y.val : ℤ)| ≤ (n : ℤ) - (s : ℤ) := Iff.rfl

/-- Decidability of `Finset.IsSStable`. -/
instance instDecidablePredIsSStable {n : ℕ} (s : ℕ) :
    DecidablePred (IsSStable (n := n) s) :=
  fun A ↦ inferInstanceAs (Decidable (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)| ∧ |(x.val : ℤ) - (y.val : ℤ)| ≤ (n : ℤ) - (s : ℤ)))

/-- Every `s`-stable finset on `Fin n` is almost `s`-stable. -/
theorem IsSStable.isAlmostSStable {n s : ℕ} {A : Finset (Fin n)} (h : A.IsSStable s) :
    A.IsAlmostSStable s := Set.IsSStable.isAlmostSStable h

@[simp] theorem isSStable_empty {n : ℕ} (s : ℕ) : (∅ : Finset (Fin n)).IsSStable s := by
  rw [← coe_isSStable, coe_empty]; exact Set.isSStable_empty s

@[simp] theorem isSStable_singleton {n : ℕ} (s : ℕ) (x : Fin n) :
    ({x} : Finset (Fin n)).IsSStable s := by
  rw [← coe_isSStable, coe_singleton]; exact Set.isSStable_singleton s x

@[simp] theorem isSStable_zero {n : ℕ} (A : Finset (Fin n)) : A.IsSStable 0 := Set.isSStable_zero _

@[simp] theorem isSStable_one {n : ℕ} (A : Finset (Fin n)) : A.IsSStable 1 := Set.isSStable_one _

/-- Downward subset monotonicity of `Finset.IsSStable`. -/
theorem IsSStable.subset {n s : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hB : B.IsSStable s) : A.IsSStable s :=
  Set.IsSStable.subset (coe_subset.mpr hAB) hB

/-- Parameter antitonicity of `Finset.IsSStable`. -/
theorem IsSStable.anti_left {n s₁ s₂ : ℕ} {A : Finset (Fin n)} (hs : s₁ ≤ s₂)
    (h : A.IsSStable s₂) : A.IsSStable s₁ :=
  Set.IsSStable.anti_left hs h

/-- Cyclic rotation invariance of `Finset.IsSStable` under `Finset.map (Equiv.addRight c)`. -/
@[simp] theorem isSStable_map_addRight {n : ℕ} [NeZero n] (c : Fin n) (s : ℕ)
    (A : Finset (Fin n)) :
    (A.map (Equiv.addRight c).toEmbedding).IsSStable s ↔ A.IsSStable s := by
  rw [← coe_isSStable, coe_map]; exact Set.isSStable_image_addRight c s A

/-- **Bridge at `s = 2`:** for every `n : ℕ`, `A : Finset (Fin n)` is `2`-stable if and only if
`A` is cyclically stable (`SimpleGraph.cycleGraph n`-independent). -/
theorem isSStable_two_iff_isCyclicallyStable {n : ℕ} (A : Finset (Fin n)) :
    A.IsSStable 2 ↔ A.IsCyclicallyStable := by
  rcases le_or_gt n 1 with hn1 | hn2
  · refine ⟨fun _ ↦ isCyclicallyStable_of_le_one hn1 A, fun _ x _ y _ hne ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
    · exact x.elim0
    · exact absurd (Subsingleton.elim x y) hne
  · rw [← coe_isSStable, Set.isSStable_two_iff hn2, coe_isAlmostSStable,
      isAlmostSStable_two_iff_isLinearlyStable,
      isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints hn2]
    simp

/-- **Cardinality bound for `s`-stable finsets.** Every `s`-stable finset `A : Finset (Fin n)`
with `2 ≤ A.card` satisfies `A.card * s ≤ n`. -/
theorem mul_le_of_isSStable {n s : ℕ} {A : Finset (Fin n)} (h : A.IsSStable s)
    (hcard : 2 ≤ A.card) : A.card * s ≤ n := by
  let r := A.card
  let f : Fin r ↪o Fin n := A.orderEmbOfFin rfl
  have hstep : ∀ (k : ℕ) (hk : k < r), (f ⟨0, by omega⟩).val + k * s ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < r := by omega
      have hlt : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ :=
        f.strictMono (by change k < k + 1; omega)
      have hgap := le_abs.mp (h (f ⟨k, hk'⟩) (orderEmbOfFin_mem A rfl _)
        (f ⟨k + 1, hk⟩) (orderEmbOfFin_mem A rfl _) hlt.ne).1
      have hlt_val : (f ⟨k, hk'⟩).val < (f ⟨k + 1, hk⟩).val := hlt
      have hgap_nat : (f ⟨k, hk'⟩).val + s ≤ (f ⟨k + 1, hk⟩).val := by omega
      calc (f ⟨0, by omega⟩).val + (k + 1) * s
          = ((f ⟨0, by omega⟩).val + k * s) + s := by rw [Nat.succ_mul, add_assoc]
        _ ≤ (f ⟨k, hk'⟩).val + s := Nat.add_le_add_right (ih hk') s
        _ ≤ (f ⟨k + 1, hk⟩).val := hgap_nat
  have hlast_ge := hstep (r - 1) (by omega)
  have hlt_ends : f ⟨0, by omega⟩ < f ⟨r - 1, by omega⟩ :=
    f.strictMono (by change 0 < r - 1; omega)
  have hhi := abs_le.mp (h (f ⟨0, by omega⟩) (orderEmbOfFin_mem A rfl _)
    (f ⟨r - 1, by omega⟩) (orderEmbOfFin_mem A rfl _) hlt_ends.ne).2
  have hlt_ends_val : (f ⟨0, by omega⟩).val < (f ⟨r - 1, by omega⟩).val := hlt_ends
  have hhi_nat : (f ⟨r - 1, by omega⟩).val + s ≤ (f ⟨0, by omega⟩).val + n := by omega
  have hr_mul : r * s = (r - 1) * s + s := by
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left s (by omega))]
  have htot : (f ⟨0, by omega⟩).val + r * s ≤ (f ⟨0, by omega⟩).val + n := by
    calc (f ⟨0, by omega⟩).val + r * s
        = ((f ⟨0, by omega⟩).val + (r - 1) * s) + s := by rw [hr_mul, add_assoc]
      _ ≤ (f ⟨r - 1, by omega⟩).val + s := Nat.add_le_add_right hlast_ge s
      _ ≤ (f ⟨0, by omega⟩).val + n := hhi_nat
  exact Nat.le_of_add_le_add_left htot

end Stability

end Finset

namespace Set

/-- **Cardinality bound for `s`-stable subsets.** Every `s`-stable subset `e : Set (Fin n)` with
`2 ≤ e.ncard` satisfies `e.ncard * s ≤ n`. -/
theorem mul_le_of_isSStable {n s : ℕ} {e : Set (Fin n)} (h : e.IsSStable s)
    (hcard : 2 ≤ e.ncard) : e.ncard * s ≤ n := by
  let A : Finset (Fin n) := (toFinite e).toFinset
  have hcoe : (A : Set (Fin n)) = e := Finite.coe_toFinset (toFinite e)
  have hA : A.IsSStable s := Finset.coe_isSStable.mp (hcoe.symm ▸ h)
  have hAcard : A.card = e.ncard := (ncard_eq_toFinset_card e (toFinite e)).symm
  exact hAcard ▸ Finset.mul_le_of_isSStable hA (hAcard.symm ▸ hcard)

end Set

/-! ### 2. Stable and Almost-Stable Spanning Subhypergraphs -/

namespace Hypergraph

section StableSubhypergraphs

/-- The *`s`-stable spanning subhypergraph* `H.sStableSub s` of `H : Hypergraph (Fin n)`, keeping
vertex set `V(H)` and only those hyperedges in `E(H)` that are `s`-stable in `Fin n`. -/
def sStableSub {n : ℕ} (H : Hypergraph (Fin n)) (s : ℕ) : Hypergraph (Fin n) :=
  H.spanningSub {e : Set (Fin n) | e.IsSStable s}

/-- Definitional unfolding of `Hypergraph.sStableSub`. -/
theorem sStableSub_def {n : ℕ} (H : Hypergraph (Fin n)) (s : ℕ) :
    H.sStableSub s = H.spanningSub {e : Set (Fin n) | e.IsSStable s} := rfl

/-- The *almost-`s`-stable spanning subhypergraph* `H.almostSStableSub s` of
`H : Hypergraph (Fin n)`, keeping vertex set `V(H)` and only those hyperedges in `E(H)` that are
almost `s`-stable in `Fin n`. -/
def almostSStableSub {n : ℕ} (H : Hypergraph (Fin n)) (s : ℕ) : Hypergraph (Fin n) :=
  H.spanningSub {e : Set (Fin n) | e.IsAlmostSStable s}

/-- Definitional unfolding of `Hypergraph.almostSStableSub`. -/
theorem almostSStableSub_def {n : ℕ} (H : Hypergraph (Fin n)) (s : ℕ) :
    H.almostSStableSub s = H.spanningSub {e : Set (Fin n) | e.IsAlmostSStable s} := rfl

@[simp] theorem sStableSub_vertexSet {n : ℕ} (H : Hypergraph (Fin n)) (s : ℕ) :
    V(H.sStableSub s) = V(H) := by rw [sStableSub_def, spanningSub_vertexSet]

@[simp] theorem almostSStableSub_vertexSet {n : ℕ} (H : Hypergraph (Fin n)) (s : ℕ) :
    V(H.almostSStableSub s) = V(H) := by rw [almostSStableSub_def, spanningSub_vertexSet]

theorem sStableSub_edgeSet {n : ℕ} (H : Hypergraph (Fin n)) (s : ℕ) :
    E(H.sStableSub s) = {e ∈ E(H) | e.IsSStable s} := by
  ext e; rw [sStableSub_def, mem_spanningSub_edgeSet_iff]; exact and_comm

theorem almostSStableSub_edgeSet {n : ℕ} (H : Hypergraph (Fin n)) (s : ℕ) :
    E(H.almostSStableSub s) = {e ∈ E(H) | e.IsAlmostSStable s} := by
  ext e; rw [almostSStableSub_def, mem_spanningSub_edgeSet_iff]; exact and_comm

@[simp, grind =] theorem mem_sStableSub_edgeSet_iff {n s : ℕ} {H : Hypergraph (Fin n)}
    {e : Set (Fin n)} : e ∈ E(H.sStableSub s) ↔ e ∈ E(H) ∧ e.IsSStable s := by
  rw [sStableSub_edgeSet]; rfl

@[simp, grind =] theorem mem_almostSStableSub_edgeSet_iff {n s : ℕ} {H : Hypergraph (Fin n)}
    {e : Set (Fin n)} : e ∈ E(H.almostSStableSub s) ↔ e ∈ E(H) ∧ e.IsAlmostSStable s := by
  rw [almostSStableSub_edgeSet]; rfl

/-- `H.sStableSub s` is a spanning subhypergraph of `H`. -/
theorem isSubhypergraph_sStableSub {n : ℕ} (H : Hypergraph (Fin n)) (s : ℕ) :
    (H.sStableSub s).IsSubhypergraph H := by
  rw [sStableSub_def]; exact isSubhypergraph_spanningSub H _

/-- `H.almostSStableSub s` is a spanning subhypergraph of `H`. -/
theorem isSubhypergraph_almostSStableSub {n : ℕ} (H : Hypergraph (Fin n)) (s : ℕ) :
    (H.almostSStableSub s).IsSubhypergraph H := by
  rw [almostSStableSub_def]; exact isSubhypergraph_spanningSub H _

/-- `H.sStableSub s` is a spanning subhypergraph of `H.almostSStableSub s`. -/
theorem sStableSub_isSubhypergraph_almostSStableSub {n : ℕ} (H : Hypergraph (Fin n)) (s : ℕ) :
    (H.sStableSub s).IsSubhypergraph (H.almostSStableSub s) := by
  rw [isSubhypergraph_iff, sStableSub_vertexSet, almostSStableSub_vertexSet]
  exact ⟨Set.Subset.rfl, fun e he ↦ by
    rw [mem_sStableSub_edgeSet_iff] at he
    exact mem_almostSStableSub_edgeSet_iff.mpr ⟨he.1, he.2.isAlmostSStable⟩⟩

/-- Antitonicity of `Hypergraph.sStableSub` in `s`. -/
theorem sStableSub_isSubhypergraph_of_le {n s₁ s₂ : ℕ} (H : Hypergraph (Fin n)) (hs : s₁ ≤ s₂) :
    (H.sStableSub s₂).IsSubhypergraph (H.sStableSub s₁) := by
  rw [isSubhypergraph_iff, sStableSub_vertexSet, sStableSub_vertexSet]
  exact ⟨Set.Subset.rfl, fun e he ↦ by
    rw [mem_sStableSub_edgeSet_iff] at he ⊢; exact ⟨he.1, he.2.anti_left hs⟩⟩

/-- Antitonicity of `Hypergraph.almostSStableSub` in `s`. -/
theorem almostSStableSub_isSubhypergraph_of_le {n s₁ s₂ : ℕ} (H : Hypergraph (Fin n))
    (hs : s₁ ≤ s₂) : (H.almostSStableSub s₂).IsSubhypergraph (H.almostSStableSub s₁) := by
  rw [isSubhypergraph_iff, almostSStableSub_vertexSet, almostSStableSub_vertexSet]
  exact ⟨Set.Subset.rfl, fun e he ↦ by
    rw [mem_almostSStableSub_edgeSet_iff] at he ⊢; exact ⟨he.1, he.2.anti_left hs⟩⟩

/-- Nonemptiness of hyperedges is preserved under `Hypergraph.sStableSub`. -/
theorem HasNonemptyEdges.sStableSub {n : ℕ} {H : Hypergraph (Fin n)} (hne : H.HasNonemptyEdges)
    (s : ℕ) : (H.sStableSub s).HasNonemptyEdges :=
  hne.of_isSubhypergraph (isSubhypergraph_sStableSub H s)

/-- Nonemptiness of hyperedges is preserved under `Hypergraph.almostSStableSub`. -/
theorem HasNonemptyEdges.almostSStableSub {n : ℕ} {H : Hypergraph (Fin n)}
    (hne : H.HasNonemptyEdges) (s : ℕ) : (H.almostSStableSub s).HasNonemptyEdges :=
  hne.of_isSubhypergraph (isSubhypergraph_almostSStableSub H s)

@[simp] theorem sStableSub_zero {n : ℕ} (H : Hypergraph (Fin n)) : H.sStableSub 0 = H := by
  ext x <;> simp

@[simp] theorem almostSStableSub_zero {n : ℕ} (H : Hypergraph (Fin n)) :
    H.almostSStableSub 0 = H := by ext x <;> simp

/-- At `s = 1`, `H.sStableSub 1 = H`. -/
@[simp] theorem sStableSub_one {n : ℕ} (H : Hypergraph (Fin n)) : H.sStableSub 1 = H := by
  ext x <;> simp

/-- At `s = 1`, `H.almostSStableSub 1 = H`. -/
@[simp] theorem almostSStableSub_one {n : ℕ} (H : Hypergraph (Fin n)) :
    H.almostSStableSub 1 = H := by ext x <;> simp

/-- When `2 ≤ r` and `n < r * s`, the `s`-stable subhypergraph of `completeUniform (Fin n) r` has
no hyperedges. -/
theorem sStableSub_completeUniform_edgeSet_eq_empty_of_lt_mul {n r s : ℕ} (hr : 2 ≤ r)
    (hlt : n < r * s) : E((completeUniform (Fin n) r).sStableSub s) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  rw [mem_sStableSub_edgeSet_iff, mem_completeUniform_edgeSet_iff] at he
  have hle : r * s ≤ n := he.1.2 ▸ Set.mul_le_of_isSStable he.2 (he.1.2 ▸ hr)
  omega

/-- When `2 ≤ r` and `n < r * s`, the Kneser hypergraph of
`(completeUniform (Fin n) r).sStableSub s` has chromatic number `0`. -/
theorem chromaticNumber_kneserHypergraph_sStableSub_completeUniform_eq_zero {n r s : ℕ}
    (hr : 2 ≤ r) (hlt : n < r * s) :
    (((completeUniform (Fin n) r).sStableSub s).kneserHypergraph r).chromaticNumber = 0 :=
  (chromaticNumber_kneserHypergraph_eq_zero_iff (by omega)).mpr
    (sStableSub_completeUniform_edgeSet_eq_empty_of_lt_mul hr hlt)

end StableSubhypergraphs

/-! ### 3. Unconditional One-Color Extension Theorem -/

section OneColorExtension

/-- **Unconditional one-color extension bound (`ℕ∞` chromatic number).** For every hypergraph
`G : Hypergraph (Fin n)` and all integers `1 ≤ s ≤ r`, the general `r`-uniform Kneser chromatic
number of `G.almostSStableSub s` exceeds that of `G.sStableSub s` by at most `1`. -/
theorem chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one {n r s : ℕ}
    (G : Hypergraph (Fin n)) (hs : 1 ≤ s) (hsr : s ≤ r) :
    ((G.almostSStableSub s).kneserHypergraph r).chromaticNumber ≤
      ((G.sStableSub s).kneserHypergraph r).chromaticNumber + 1 := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp
  · have hr : 2 ≤ r := by omega
    have hEfin : E(G.sStableSub s).Finite := Set.toFinite _
    let t := ((G.sStableSub s).kneserHypergraph r).chromaticNum
    have hcast : ((G.sStableSub s).kneserHypergraph r).chromaticNumber = (t : ℕ∞) :=
      (cast_chromaticNum_kneserHypergraph hr hEfin).symm
    obtain ⟨c, hc⟩ := colorable_kneserHypergraph_chromaticNum hr hEfin
    suffices hcol : ((G.almostSStableSub s).kneserHypergraph r).Colorable (t + 1) by
      rw [hcast]
      exact hcol.chromaticNumber_le
    classical
    let c' : V((G.almostSStableSub s).kneserHypergraph r) → Fin (t + 1) := fun e ↦
      if hse : e.val.IsSStable s then
        (c ⟨e.val, mem_sStableSub_edgeSet_iff.mpr
          ⟨(mem_almostSStableSub_edgeSet_iff.mp e.property).1, hse⟩⟩).castSucc
      else Fin.last t
    rw [colorable_iff]
    refine ⟨c', fun F hF ↦ ?_⟩
    obtain ⟨hFE, hFfin, hFcard, hFdisj⟩ := mem_kneserHypergraph_edgeSet_iff.mp hF
    by_contra hmono; push Not at hmono
    obtain ⟨e₀, he₀F⟩ := (Set.ncard_pos hFfin).mp (by omega)
    let u₀ : V((G.almostSStableSub s).kneserHypergraph r) := ⟨e₀, hFE he₀F⟩
    by_cases hlast : c' u₀ = Fin.last t
    · have hnot_stable : ∀ b : ↥F, ¬ b.val.IsSStable s := fun b hsb ↦ by
        have hcb := (hmono ⟨b.val, hFE b.property⟩ b.property u₀ he₀F).trans hlast
        simp only [c', hsb, ↓reduceDIte] at hcb; exact Fin.castSucc_ne_last _ hcb
      choose pt hpt_mem hpt_lt using fun b : ↥F ↦
        (Set.exists_val_lt_sub_one_of_isAlmostSStable_of_not_isSStable
          (mem_almostSStableSub_edgeSet_iff.mp (hFE b.property)).2 (hnot_stable b)).1
      let φ : ↥F → Fin (s - 1) := fun b ↦ ⟨(pt b).val, hpt_lt b⟩
      have hφ_inj : Function.Injective φ := fun b₁ b₂ hEq ↦ by
        by_contra hbne
        exact Set.disjoint_left.mp (hFdisj b₁.property b₂.property (fun h ↦ hbne (Subtype.ext h)))
          (hpt_mem b₁) (Fin.ext (Fin.mk.inj hEq) ▸ hpt_mem b₂)
      let _ : Fintype ↥F := hFfin.fintype
      have hcard_le := Fintype.card_le_of_injective φ hφ_inj
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hFcard, Fintype.card_fin] at hcard_le
      omega
    · have hstable : ∀ e ∈ F, e ∈ E(G.sStableSub s) := fun e heF ↦ by
        have hce : c' ⟨e, hFE heF⟩ ≠ Fin.last t := fun hEq ↦
          hlast ((hmono u₀ he₀F ⟨e, hFE heF⟩ heF).trans hEq)
        have hse : e.IsSStable s := by
          by_contra hns; simp only [c', hns, ↓reduceDIte] at hce; exact hce rfl
        exact mem_sStableSub_edgeSet_iff.mpr
          ⟨(mem_almostSStableSub_edgeSet_iff.mp (hFE heF)).1, hse⟩
      obtain ⟨u, huF, v, hvF, hne_uv⟩ :=
        hc F (mem_kneserHypergraph_edgeSet_iff.mpr ⟨hstable, hFfin, hFcard, hFdisj⟩)
      have hcu : c' ⟨u.val, hFE huF⟩ = (c u).castSucc := by
        simp only [c', (mem_sStableSub_edgeSet_iff.mp u.property).2, ↓reduceDIte]
      have hcv : c' ⟨v.val, hFE hvF⟩ = (c v).castSucc := by
        simp only [c', (mem_sStableSub_edgeSet_iff.mp v.property).2, ↓reduceDIte]
      exact hne_uv (Fin.castSucc_inj.mp
        ((hcu.symm.trans (hmono ⟨u.val, hFE huF⟩ huF ⟨v.val, hFE hvF⟩ hvF)).trans hcv))

/-- **Unconditional one-color extension bound (`ℕ` chromatic number).** For `2 ≤ r` and
`1 ≤ s ≤ r`, the natural Kneser chromatic number of `G.almostSStableSub s` exceeds that of
`G.sStableSub s` by at most `1`. -/
theorem chromaticNum_kneserHypergraph_almostSStableSub_le_add_one {n r s : ℕ}
    (G : Hypergraph (Fin n)) (hr : 2 ≤ r) (hs : 1 ≤ s) (hsr : s ≤ r) :
    ((G.almostSStableSub s).kneserHypergraph r).chromaticNum ≤
      ((G.sStableSub s).kneserHypergraph r).chromaticNum + 1 := by
  have hle := chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one G hs hsr
  rw [← cast_chromaticNum_kneserHypergraph hr (Set.toFinite _),
    ← cast_chromaticNum_kneserHypergraph hr (Set.toFinite _),
    ← ENat.natCast_one, ← ENat.natCast_add] at hle
  exact Nat.cast_le.mp hle

end OneColorExtension

/-! ### 4. Shaebani's Open Almost-Stable Kneser Conjecture and Unconditional Cases -/

section AlmostStableKneserConjecture

/-- **Shaebani's Almost-Stable Kneser Conjecture at `(n, r, s)`.** Asserts that for every spanning
hypergraph `G : Hypergraph (Fin n)` (`V(G) = Set.univ`) with nonempty hyperedges, the `r`-uniform
Kneser hypergraph of `G.almostSStableSub s` has chromatic number at least
`⌈cd^r(G) / (r - 1)⌉`.

**Reference:** Saeed Shaebani, *"Concerning Two Conjectures of Frick and Jafari"*,
`arXiv:2206.00836v1` (2022). -/
def AlmostStableKneserConjectureAt (n r s : ℕ) : Prop :=
  ∀ G : Hypergraph (Fin n), V(G) = Set.univ → G.HasNonemptyEdges →
    (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      ((G.almostSStableSub s).kneserHypergraph r).chromaticNumber

theorem almostStableKneserConjectureAt_def (n r s : ℕ) : AlmostStableKneserConjectureAt n r s =
    (∀ G : Hypergraph (Fin n), V(G) = Set.univ → G.HasNonemptyEdges →
      (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
        ((G.almostSStableSub s).kneserHypergraph r).chromaticNumber) := rfl

@[grind =] theorem almostStableKneserConjectureAt_iff {n r s : ℕ} :
    AlmostStableKneserConjectureAt n r s ↔
      ∀ G : Hypergraph (Fin n), V(G) = Set.univ → G.HasNonemptyEdges →
        (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
          ((G.almostSStableSub s).kneserHypergraph r).chromaticNumber := Iff.rfl

/-- **Shaebani's Almost-Stable Kneser Conjecture.** Asserts that
`Hypergraph.AlmostStableKneserConjectureAt n r s` holds for all integers `n, r, s` with `2 ≤ n`,
`2 ≤ r`, `2 ≤ s`, and `s ≤ r`.

**Reference:** Saeed Shaebani, *"Concerning Two Conjectures of Frick and Jafari"*,
`arXiv:2206.00836v1` (2022). -/
def AlmostStableKneserConjecture : Prop :=
  ∀ n r s : ℕ, 2 ≤ n → 2 ≤ r → 2 ≤ s → s ≤ r → AlmostStableKneserConjectureAt n r s

theorem almostStableKneserConjecture_def : AlmostStableKneserConjecture =
    (∀ n r s : ℕ, 2 ≤ n → 2 ≤ r → 2 ≤ s → s ≤ r → AlmostStableKneserConjectureAt n r s) := rfl

@[grind =] theorem almostStableKneserConjecture_iff : AlmostStableKneserConjecture ↔
    ∀ n r s : ℕ, 2 ≤ n → 2 ≤ r → 2 ≤ s → s ≤ r → AlmostStableKneserConjectureAt n r s := Iff.rfl

/-- Equivalent `ℕ`-valued `chromaticNum` formulation of `AlmostStableKneserConjectureAt` when
`2 ≤ r`. -/
theorem almostStableKneserConjectureAt_iff_chromaticNum {n r s : ℕ} (hr : 2 ≤ r) :
    AlmostStableKneserConjectureAt n r s ↔
      ∀ G : Hypergraph (Fin n), V(G) = Set.univ → G.HasNonemptyEdges →
        ⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤
          ((G.almostSStableSub s).kneserHypergraph r).chromaticNum := by
  rw [almostStableKneserConjectureAt_iff]
  refine forall_congr' fun G ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← cast_chromaticNum_kneserHypergraph hr (Set.toFinite _), Nat.cast_le]

private lemma ceil_div_sub_one_le_iff {d r k : ℕ} (hr : 2 ≤ r) :
    ⌈(d : ℚ) / ((r : ℚ) - 1)⌉₊ ≤ k ↔ d ≤ (r - 1) * k := by
  have hrpos : (0 : ℚ) < (r : ℚ) - 1 := by exact_mod_cast (show 0 < (r : ℤ) - 1 by omega)
  rw [Nat.ceil_le, div_le_iff₀ hrpos]
  have hcast : (((r - 1) * k : ℕ) : ℚ) = (k : ℚ) * ((r : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
  rw [← hcast, Nat.cast_le]

/-- Division-free `ℕ` characterization of `AlmostStableKneserConjectureAt` when `2 ≤ r`:
`G.colorabilityDefect r ≤ (r - 1) * ((G.almostSStableSub s).kneserHypergraph r).chromaticNum`. -/
theorem almostStableKneserConjectureAt_iff_colorabilityDefect_le {n r s : ℕ} (hr : 2 ≤ r) :
    AlmostStableKneserConjectureAt n r s ↔
      ∀ G : Hypergraph (Fin n), V(G) = Set.univ → G.HasNonemptyEdges →
        G.colorabilityDefect r ≤
          (r - 1) * ((G.almostSStableSub s).kneserHypergraph r).chromaticNum := by
  rw [almostStableKneserConjectureAt_iff_chromaticNum hr]
  refine forall_congr' fun G ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact ceil_div_sub_one_le_iff hr

/-- Extending `AlmostStableKneserConjectureAt n r s` (`2 ≤ r`) from spanning hypergraphs
(`V(G) = Set.univ`) to arbitrary hypergraphs `G : Hypergraph (Fin n)` with nonempty hyperedges. -/
theorem AlmostStableKneserConjectureAt.le_chromaticNumber {n r s : ℕ}
    (h : AlmostStableKneserConjectureAt n r s) (hr : 2 ≤ r) (G : Hypergraph (Fin n))
    (hne : G.HasNonemptyEdges) :
    (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      ((G.almostSStableSub s).kneserHypergraph r).chromaticNumber := by
  let G' : Hypergraph (Fin n) := ⟨Set.univ, E(G), fun _ _ ↦ Set.subset_univ _⟩
  have hsub : G.IsSubhypergraph G' := ⟨Set.subset_univ _, Set.Subset.rfl⟩
  have hne' : G'.HasNonemptyEdges := hne
  have hcd : G.colorabilityDefect r ≤ G'.colorabilityDefect r :=
    hsub.colorabilityDefect_le (Set.toFinite _) hne'
  have hrpos : (0 : ℚ) ≤ (r : ℚ) - 1 := by exact_mod_cast (show (0 : ℤ) ≤ (r : ℤ) - 1 by omega)
  have hceil : ⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤
      ⌈(G'.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcd) hrpos)
  have hEeq : E(G'.almostSStableSub s) = E(G.almostSStableSub s) := by
    ext e; simp [G']
  have hKG : (G'.almostSStableSub s).kneserHypergraph r =
      (G.almostSStableSub s).kneserHypergraph r := by
    ext x <;> simp [hEeq]
  exact (Nat.cast_le.mpr hceil).trans (hKG ▸ h G' rfl hne')

/-- Conditional one-color deficit bound: if `AlmostStableKneserConjectureAt n r s` holds with
`2 ≤ r` and `1 ≤ s ≤ r`, then every `G : Hypergraph (Fin n)` with nonempty hyperedges satisfies
`⌈cd^r(G) / (r - 1)⌉₊ ≤ χ(KG^r(G.sStableSub s)) + 1`. -/
theorem AlmostStableKneserConjectureAt.ceil_colorabilityDefect_div_le_add_one {n r s : ℕ}
    (h : AlmostStableKneserConjectureAt n r s) (hr : 2 ≤ r) (hs : 1 ≤ s) (hsr : s ≤ r)
    (G : Hypergraph (Fin n)) (hne : G.HasNonemptyEdges) :
    ⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤
      ((G.sStableSub s).kneserHypergraph r).chromaticNum + 1 := by
  have h1 := h.le_chromaticNumber hr G hne
  rw [← cast_chromaticNum_kneserHypergraph hr (Set.toFinite _), Nat.cast_le] at h1
  exact h1.trans (chromaticNum_kneserHypergraph_almostSStableSub_le_add_one G hr hs hsr)

private lemma two_le_chromaticNumber_of_mem_edgeSet {V : Type*} {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) : (2 : ℕ∞) ≤ H.chromaticNumber := by
  rw [le_chromaticNumber_iff_colorable]
  intro k hk
  rcases k with _ | _ | k
  · have hbot := colorable_zero_iff.mp hk; simp [hbot] at he
  · have hemp := colorable_one_iff.mp hk; rw [hemp] at he; exact False.elim he
  · exact_mod_cast Nat.le_add_left 2 k

private lemma ceil_colorabilityDefect_div_le_of_order_le_of_defect_lt {n r s : ℕ}
    (G : Hypergraph (Fin n)) (hr : 2 ≤ r) (hord : G.order ≤ r) (hcd : G.colorabilityDefect r < r) :
    (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      ((G.almostSStableSub s).kneserHypergraph r).chromaticNumber := by
  by_cases h2 : ∀ e ∈ E(G), 2 ≤ e.ncard
  · have hcol : G.Colorable r :=
      (colorable_ncard_vertexSet_of_forall_two_le_ncard (Set.toFinite _) h2).mono hord
    simp [hcol.colorabilityDefect_eq_zero]
  · push Not at h2
    obtain ⟨e₀, he₀E, he₀lt⟩ := h2
    have he₀_mem : e₀ ∈ E(G.almostSStableSub s) :=
      mem_almostSStableSub_edgeSet_iff.mpr
        ⟨he₀E, Set.isAlmostSStable_of_ncard_le_one (by omega)⟩
    have h1_le : (1 : ℕ∞) ≤ ((G.almostSStableSub s).kneserHypergraph r).chromaticNumber :=
      Order.one_le_iff_ne_zero.mpr <| by
        rw [ne_eq, chromaticNumber_kneserHypergraph_eq_zero_iff (by omega)]
        exact Set.ne_empty_iff_nonempty.mpr ⟨e₀, he₀_mem⟩
    have hceil_le : ⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤ 1 :=
      (ceil_div_sub_one_le_iff hr).mpr (by omega)
    exact (Nat.cast_le (α := ℕ∞).mpr hceil_le).trans h1_le

/-- **Unconditional small-order Kneser bound.** For `2 ≤ r` and any `G : Hypergraph (Fin n)` with
`G.HasNonemptyEdges` and `G.order < r`, the almost-`s`-stable Kneser lower bound holds for every
`s : ℕ`. -/
theorem ceil_colorabilityDefect_div_le_chromaticNumber_almostSStableSub_of_order_lt {n r s : ℕ}
    (G : Hypergraph (Fin n)) (hne : G.HasNonemptyEdges) (hr : 2 ≤ r) (hord : G.order < r) :
    (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      ((G.almostSStableSub s).kneserHypergraph r).chromaticNumber :=
  ceil_colorabilityDefect_div_le_of_order_le_of_defect_lt G hr hord.le
    ((colorabilityDefect_le_order hne r).trans_lt hord)

/-- **Unconditional proof of `AlmostStableKneserConjectureAt n r s` whenever `2 ≤ r` and
`n ≤ r`.** This holds for every `s : ℕ`, including the diagonal regime `n = r` of Shaebani's
conjecture (`2 ≤ s ≤ r = n`). -/
theorem almostStableKneserConjectureAt_of_le {n r s : ℕ} (hr : 2 ≤ r) (hn : n ≤ r) :
    AlmostStableKneserConjectureAt n r s := by
  intro G hVG hne
  have hord_le : G.order ≤ n := by
    rw [order_def, hVG, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rcases lt_or_eq_of_le (hord_le.trans hn) with hlt | hord_eq
  · exact ceil_colorabilityDefect_div_le_chromaticNumber_almostSStableSub_of_order_lt G hne hr hlt
  · have hnr : n = r := by omega
    subst hnr
    rcases lt_or_eq_of_le (hord_eq ▸ colorabilityDefect_le_order hne n) with hcd_lt | hcd_eq
    · exact ceil_colorabilityDefect_div_le_of_order_le_of_defect_lt G hr hord_eq.le hcd_lt
    · have hsing : ∀ x : Fin n, ({x} : Set (Fin n)) ∈ E(G) := fun x ↦ by
        by_contra hxnot
        let S : Set (Fin n) := Set.univ \ {x}
        have hScard : S.ncard = n - 1 := by
          rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ x), Set.ncard_univ,
            Nat.card_eq_fintype_card, Fintype.card_fin]
        have hEdel : E(G.deleteVertices S) = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
          obtain ⟨heG, hdisj⟩ := mem_deleteVertices_edgeSet_iff.mp he
          obtain ⟨y, hye⟩ := hne e heG
          have he_eq : e = {x} := by
            ext z; simp only [Set.mem_singleton_iff]
            refine ⟨fun hze ↦ Classical.byContradiction fun hzx ↦
              Set.disjoint_left.mp hdisj hze ⟨Set.mem_univ z, hzx⟩, fun hzx ↦ ?_⟩
            have hyx : y = x := Classical.byContradiction fun hyx ↦
              Set.disjoint_left.mp hdisj hye ⟨Set.mem_univ y, hyx⟩
            exact hzx.symm ▸ hyx ▸ hye
          exact hxnot (he_eq ▸ heG)
        have hcol_del : (G.deleteVertices S).Colorable n :=
          (colorable_one_iff.mpr hEdel).mono (by omega)
        have hle := colorabilityDefect_le_ncard_of_colorable (hVG ▸ Set.subset_univ S) hcol_del
        omega
      let F : Set (Set (Fin n)) := (fun x : Fin n ↦ ({x} : Set (Fin n))) '' Set.univ
      have hF_sub : F ⊆ E(G.almostSStableSub s) := fun _ ⟨x, _, hx⟩ ↦
        hx ▸ mem_almostSStableSub_edgeSet_iff.mpr ⟨hsing x, Set.isAlmostSStable_singleton s x⟩
      have hF_card : F.ncard = n := by
        rw [Set.singleton_injective.injOn.ncard_image, Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      have hF_disj : F.Pairwise Disjoint := fun _ ⟨x, _, hx⟩ _ ⟨y, _, hy⟩ hne_set ↦
        hx ▸ hy ▸ Set.disjoint_singleton.mpr fun hxy ↦ hne_set (hx ▸ hy ▸ congrArg _ hxy)
      have hF_mem : F ∈ E((G.almostSStableSub s).kneserHypergraph n) :=
        mem_kneserHypergraph_edgeSet_iff.mpr ⟨hF_sub, Set.toFinite F, hF_card, hF_disj⟩
      have hceil_le : ⌈(G.colorabilityDefect n : ℚ) / ((n : ℚ) - 1)⌉₊ ≤ 2 :=
        (ceil_div_sub_one_le_iff hr).mpr (by omega)
      exact (Nat.cast_le (α := ℕ∞).mpr hceil_le).trans
        (two_le_chromaticNumber_of_mem_edgeSet hF_mem)

/-- **Unconditional base case `s = 1` of the almost-stable Kneser lower bound.** Since
`G.almostSStableSub 1 = G`, every `G : Hypergraph (Fin n)` with nonempty hyperedges and `2 ≤ r`
satisfies
`(⌈cd^r(G) / (r - 1)⌉₊ : ℕ∞) ≤ ((G.almostSStableSub 1).kneserHypergraph r).chromaticNumber`. -/
theorem ceil_colorabilityDefect_div_le_chromaticNumber_almostSStableSub_one {n r : ℕ}
    (G : Hypergraph (Fin n)) (hne : G.HasNonemptyEdges) (hr : 2 ≤ r) :
    (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      ((G.almostSStableSub 1).kneserHypergraph r).chromaticNumber := by
  rw [almostSStableSub_one]
  exact ceil_colorabilityDefect_div_le_chromaticNumber hr (Set.toFinite _) hne

/-- **Unconditional proof of `AlmostStableKneserConjectureAt n r 1` whenever `2 ≤ r`.** -/
theorem almostStableKneserConjectureAt_one {n r : ℕ} (hr : 2 ≤ r) :
    AlmostStableKneserConjectureAt n r 1 :=
  fun G _ hne ↦ ceil_colorabilityDefect_div_le_chromaticNumber_almostSStableSub_one G hne hr

/-- **Unconditional proof of `AlmostStableKneserConjectureAt n r s` whenever `2 ≤ r` and
`n < r`.** -/
theorem almostStableKneserConjectureAt_of_lt {n r s : ℕ} (hr : 2 ≤ r) (hn : n < r) :
    AlmostStableKneserConjectureAt n r s :=
  almostStableKneserConjectureAt_of_le hr hn.le

end AlmostStableKneserConjecture

/-! ### 5. Concrete Separation and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete separation witness on `Fin 3` at `s = 2`: `{0, 2}` is almost `2`-stable
(`|0 - 2| = 2 ≥ 2`) but not `2`-stable (`2 > 3 - 2 = 1`). -/
theorem exists_isAlmostSStable_and_not_isSStable :
    ∃ e : Set (Fin 3), e.IsAlmostSStable 2 ∧ ¬ e.IsSStable 2 := by
  refine ⟨({0, 2} : Finset (Fin 3)), ?_, ?_⟩
  · rw [Finset.coe_isAlmostSStable]; decide
  · rw [Finset.coe_isSStable]; decide

/-- For every `2 ≤ r`, on `G = completeUniform (Fin (2 * r - 1)) r` at `s = 2`, the `2`-stable
Kneser chromatic number is `0` while the almost-`2`-stable Kneser chromatic number is `1`,
showing that the `+ 1` term in `chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one` is
attained with equality for every `r ≥ 2`. -/
theorem chromaticNumber_almostSStableSub_completeUniform_two_mul_sub_one {r : ℕ} (hr : 2 ≤ r) :
    (((completeUniform (Fin (2 * r - 1)) r).sStableSub 2).kneserHypergraph r).chromaticNumber =
        0 ∧
      (((completeUniform (Fin (2 * r - 1)) r).almostSStableSub 2).kneserHypergraph
        r).chromaticNumber = 1 := by
  refine ⟨chromaticNumber_kneserHypergraph_sStableSub_completeUniform_eq_zero hr (by omega), ?_⟩
  rw [chromaticNumber_kneserHypergraph_eq_one_iff]
  constructor
  · let emb : Fin r → Fin (2 * r - 1) := fun i ↦ ⟨2 * i.val, by omega⟩
    let e₀ : Set (Fin (2 * r - 1)) := emb '' Set.univ
    have hinj : Function.Injective emb :=
      fun a b hEq ↦ Fin.ext (by have := Fin.mk.inj hEq; omega)
    have he₀_card : e₀.ncard = r := by
      rw [hinj.injOn.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have he₀_alm : e₀.IsAlmostSStable 2 := by
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hne
      have hab : a.val ≠ b.val := fun h ↦ hne (congrArg emb (Fin.ext h))
      rw [Nat.cast_ofNat, le_abs]
      change (2 : ℤ) ≤ ↑(2 * a.val) - ↑(2 * b.val) ∨ (2 : ℤ) ≤ -(↑(2 * a.val) - ↑(2 * b.val))
      omega
    exact ⟨e₀, mem_almostSStableSub_edgeSet_iff.mpr
      ⟨mem_completeUniform_edgeSet_iff.mpr ⟨Set.toFinite e₀, he₀_card⟩, he₀_alm⟩⟩
  · intro F hFE hFfin hFcard hFdisj
    classical
    let A_fin : Finset (Fin (2 * r - 1)) :=
      hFfin.toFinset.biUnion fun e ↦ (Set.toFinite e).toFinset
    have hdisj_fin : (hFfin.toFinset : Set (Set (Fin (2 * r - 1)))).Pairwise
        (Disjoint on fun e ↦ (Set.toFinite e).toFinset) := by
      intro e₁ he₁ e₂ he₂ hne
      rw [Function.onFun, ← Finset.disjoint_coe, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact hFdisj (hFfin.mem_toFinset.mp he₁) (hFfin.mem_toFinset.mp he₂) hne
    have hcard_each : ∀ e ∈ hFfin.toFinset, (Set.toFinite e).toFinset.card = r := fun e he ↦ by
      rw [← Set.ncard_eq_toFinset_card e (Set.toFinite e)]
      exact (mem_completeUniform_edgeSet_iff.mp
        (mem_almostSStableSub_edgeSet_iff.mp (hFE (hFfin.mem_toFinset.mp he))).1).2
    have hcard_F : hFfin.toFinset.card = r :=
      (Set.ncard_eq_toFinset_card F hFfin).symm.trans hFcard
    have hcard_tot : A_fin.card = r * r := by
      rw [Finset.card_biUnion hdisj_fin, Finset.sum_congr rfl hcard_each, Finset.sum_const,
        hcard_F, smul_eq_mul]
    have hle_univ : A_fin.card ≤ 2 * r - 1 := by
      simpa [Finset.card_univ, Fintype.card_fin] using A_fin.card_le_univ
    have hgt : 2 * r - 1 < r * r := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
      have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by ring
      omega
    omega

/-- **Sharpness of `s ≤ r` in `chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one`.**
When `n = 5`, `r = 2`, and `s = 3` (`r < s`), the `2`-uniform hypergraph `G` with hyperedges
`{0, 3}` and `{1, 4}` satisfies `((G.sStableSub 3).kneserHypergraph 2).chromaticNumber = 0` while
`((G.almostSStableSub 3).kneserHypergraph 2).chromaticNumber = 2`, refuting the `+ 1` bound when
`s ≤ r` is omitted. -/
theorem exists_not_chromaticNumber_almostSStableSub_le_add_one_of_lt :
    ∃ G : Hypergraph (Fin 5), G.HasNonemptyEdges ∧
      ((G.sStableSub 3).kneserHypergraph 2).chromaticNumber = 0 ∧
      ((G.almostSStableSub 3).kneserHypergraph 2).chromaticNumber = 2 ∧
      ¬ (((G.almostSStableSub 3).kneserHypergraph 2).chromaticNumber ≤
          ((G.sStableSub 3).kneserHypergraph 2).chromaticNumber + 1) := by
  let e₁ : Set (Fin 5) := (({0, 3} : Finset (Fin 5)) : Set (Fin 5))
  let e₂ : Set (Fin 5) := (({1, 4} : Finset (Fin 5)) : Set (Fin 5))
  let G : Hypergraph (Fin 5) := ⟨Set.univ, {e₁, e₂}, fun _ _ ↦ Set.subset_univ _⟩
  have he₁_alm : e₁.IsAlmostSStable 3 := by rw [Finset.coe_isAlmostSStable]; decide
  have he₂_alm : e₂.IsAlmostSStable 3 := by rw [Finset.coe_isAlmostSStable]; decide
  have he₁_ns : ¬ e₁.IsSStable 3 := by rw [Finset.coe_isSStable]; decide
  have he₂_ns : ¬ e₂.IsSStable 3 := by rw [Finset.coe_isSStable]; decide
  have hne : G.HasNonemptyEdges := fun _ h ↦
    h.elim (fun h1 ↦ h1 ▸ ⟨0, by simp [e₁]⟩) (fun h2 ↦ h2 ▸ ⟨1, by simp [e₂]⟩)
  have hstab_emp : E(G.sStableSub 3) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    obtain ⟨rfl | rfl, hs⟩ := mem_sStableSub_edgeSet_iff.mp he
    · exact he₁_ns hs
    · exact he₂_ns hs
  have hchi0 : ((G.sStableSub 3).kneserHypergraph 2).chromaticNumber = 0 :=
    (chromaticNumber_kneserHypergraph_eq_zero_iff (by omega)).mpr hstab_emp
  have halm_eq : E(G.almostSStableSub 3) = {e₁, e₂} := by
    ext e
    simp only [mem_almostSStableSub_edgeSet_iff, G, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (fun h1 ↦ h1 ▸ he₁_alm) (fun h2 ↦ h2 ▸ he₂_alm)⟩⟩
  have he₁_ne_e₂ : e₁ ≠ e₂ := fun hEq ↦ by
    have : (0 : Fin 5) ∈ e₂ := hEq ▸ (by simp [e₁] : (0 : Fin 5) ∈ e₁); simp [e₂] at this
  have hdisj : Disjoint e₁ e₂ := Finset.disjoint_coe.mpr (by decide)
  have hF_mem : ({e₁, e₂} : Set (Set (Fin 5))) ∈ E((G.almostSStableSub 3).kneserHypergraph 2) := by
    rw [mem_kneserHypergraph_edgeSet_iff, halm_eq]
    refine ⟨Set.Subset.rfl, Set.toFinite _, Set.ncard_pair he₁_ne_e₂, fun a ha b hb hab ↦ ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hab
  have hle2 : ((G.almostSStableSub 3).kneserHypergraph 2).chromaticNumber ≤ 2 := by
    have hcol2 := colorable_kneserHypergraph_ncard_edgeSet (H := G.almostSStableSub 3)
      (r := 2) (by omega) (Set.toFinite _)
    rw [halm_eq, Set.ncard_pair he₁_ne_e₂] at hcol2; exact hcol2.chromaticNumber_le
  have hchi2 : ((G.almostSStableSub 3).kneserHypergraph 2).chromaticNumber = 2 :=
    le_antisymm hle2 (two_le_chromaticNumber_of_mem_edgeSet hF_mem)
  exact ⟨G, hne, hchi0, hchi2, by rw [hchi0, hchi2]; decide⟩

end Witnesses

end Hypergraph
