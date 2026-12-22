module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Integer Sumsets: Affine Equivalence, Normalization, and Intervals

This module develops foundational tools for finite integer sumsets `h • A` in `ℤ`:

1. **Integer interval sumsets and general sumset lower bounds**:
   exact pointwise sumset and `h`-fold sumset formulas `Icc a b + Icc c d =
   Icc (a + c) (b + d)` and `h • Icc a b = Icc (h * a) (h * b)` for `a ≤ b`,
   exact cardinality `(#(h • Icc a b) : ℤ) = (h : ℤ) * (b - a) + 1`, and the elementary
   lower bounds `#X + #Y - 1 ≤ #(X + Y)` and `(∑ i, #(F i)) - (m - 1) ≤ #(∑ i, F i)` for
   nonempty finite subsets of `ℤ`.
2. **Reflections**:
   the reflection `PaperLib.Finset.reflectAt a A` sending `x ↦ a - x`, together with membership,
   cardinality, involution, nonemptiness, and `h`-fold sumset compatibility
   `reflectAt (h * a) (h • A) = h • reflectAt a A`.
3. **Rational affine equivalence**:
   the equivalence relation `PaperLib.Finset.IsAffineEquiv` on finite subsets of `ℤ` via rational
   maps `x ↦ l * x + μ` (`l ≠ 0`), invariance of `#(h • A)` for all `h : ℕ`, affine equivalence
   under reflection, transitivity on 1- and 2-element sets, and non-equivalence of `Icc 0 (k - 1)`
   and `insert k (Icc 0 (k - 2))` for `k ≥ 3`.
4. **Normalization**:
   the predicate `PaperLib.Finset.IsNormalized A` (`0 ∈ A`, `∀ x ∈ A, 0 ≤ x`,
   `A.gcd Int.natAbs = 1`), existence of a normalized representative whenever `2 ≤ #A`, stability
   under reflection at `max'`, and uniqueness of the normalized representative up to reflection at
   `max'`.

## Main declarations

* `PaperLib.Finset.Icc_add_Icc_int`, `PaperLib.Finset.nsmul_Icc_int`,
  `PaperLib.Finset.card_nsmul_Icc_int`, `PaperLib.Finset.nsmul_Icc_int_zero_right`: exact formulas
  for sumsets of integer intervals.
* `PaperLib.Finset.card_add_ge_of_nonempty`, `PaperLib.Finset.card_sum_fin_ge_of_nonempty`:
  general cardinality lower bounds for nonempty finite integer sumsets.
* `PaperLib.Finset.reflectAt`, `PaperLib.Finset.reflectAt_def`, `PaperLib.Finset.mem_reflectAt`,
  `PaperLib.Finset.card_reflectAt`, `PaperLib.Finset.reflectAt_add`,
  `PaperLib.Finset.reflectAt_nsmul`, `PaperLib.Finset.reflectAt_reflectAt`,
  `PaperLib.Finset.reflectAt_nonempty`: integer set reflection and sumset compatibility.
* `PaperLib.Finset.IsAffineEquiv`, `PaperLib.Finset.isAffineEquiv_def`,
  `PaperLib.Finset.isAffineEquiv_iff`, `PaperLib.Finset.IsAffineEquiv.refl`,
  `PaperLib.Finset.IsAffineEquiv.symm`, `PaperLib.Finset.IsAffineEquiv.trans`,
  `PaperLib.Finset.isAffineEquiv_equivalence`, `PaperLib.Finset.IsAffineEquiv.card_eq`,
  `PaperLib.Finset.IsAffineEquiv.nsmul`, `PaperLib.Finset.IsAffineEquiv.card_nsmul_eq`,
  `PaperLib.Finset.isAffineEquiv_reflectAt`, `PaperLib.Finset.card_eq_one_isAffineEquiv`,
  `PaperLib.Finset.card_eq_two_isAffineEquiv`,
  `PaperLib.Finset.Icc_not_isAffineEquiv_Icc_union_succ`: rational affine equivalence and its
  basic invariants.
* `PaperLib.Finset.IsNormalized`, `PaperLib.Finset.isNormalized_def`,
  `PaperLib.Finset.isNormalized_iff`, `PaperLib.Finset.IsNormalized.nonempty`,
  `PaperLib.Finset.IsNormalized.zero_mem`, `PaperLib.Finset.IsNormalized.nonneg`,
  `PaperLib.Finset.IsNormalized.gcd_eq_one`, `PaperLib.Finset.IsNormalized.min'_eq_zero`,
  `PaperLib.Finset.IsNormalized.two_le_card`, `PaperLib.Finset.IsNormalized.max'_pos`,
  `PaperLib.Finset.isNormalized_of_min'_eq_zero_gcd_eq_one`,
  `PaperLib.Finset.IsNormalized.reflectAt_max'`, `PaperLib.Finset.isNormalized_reflectAt_max'_iff`,
  `PaperLib.Finset.exists_isNormalized_isAffineEquiv`,
  `PaperLib.Finset.IsNormalized.eq_or_eq_reflectAt_of_isAffineEquiv`: normalization, existence, and
  uniqueness up to reflection.

## References

* Melvyn B. Nathanson, *Inverse problems for sumset sizes of finite sets of integers*,
  arXiv:2412.16154 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib.Finset

open _root_.Finset

/-! ### Integer Interval Sumsets and Lower Bounds -/

section Intervals

/-- Exact formula for the pointwise sumset of two nonempty discrete intervals in `ℤ`. -/
theorem Icc_add_Icc_int {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b + Icc c d = Icc (a + c) (b + d) := by
  ext z
  simp only [mem_add, mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, y, ⟨hcy, hyd⟩, rfl⟩
    omega
  · rintro ⟨hac, hbd⟩
    by_cases hbc : z ≤ b + c
    · exact ⟨z - c, ⟨by omega, by omega⟩, c, ⟨le_rfl, hcd⟩, by omega⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, z - b, ⟨by omega, by omega⟩, by omega⟩

/-- Exact formula for the `h`-fold pointwise sumset of a discrete interval `Finset.Icc a b`
in `ℤ` when `a ≤ b`. -/
theorem nsmul_Icc_int {a b : ℤ} (hab : a ≤ b) (h : ℕ) :
    h • Icc a b = Icc ((h : ℤ) * a) ((h : ℤ) * b) := by
  induction h with
  | zero =>
    rw [zero_nsmul, Nat.cast_zero, zero_mul, zero_mul]
    ext x
    simp [Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul, ih, Icc_add_Icc_int (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg k)) hab,
      Nat.cast_succ]
    congr 1 <;> ring

/-- Exact cardinality of the `h`-fold pointwise sumset of a nonempty integer interval
`Finset.Icc a b` (`a ≤ b`), cast to `ℤ`. -/
theorem card_nsmul_Icc_int {a b : ℤ} (hab : a ≤ b) (h : ℕ) :
    (#(h • Icc a b) : ℤ) = (h : ℤ) * (b - a) + 1 := by
  rw [nsmul_Icc_int hab h]
  have hle : (h : ℤ) * a ≤ (h : ℤ) * b + 1 := by nlinarith
  rw [Int.card_Icc_of_le _ _ hle]
  ring

/-- Exact `h`-fold pointwise sumset of the nonnegative integer interval `Finset.Icc 0 ℓ`. -/
theorem nsmul_Icc_int_zero_right {ℓ : ℕ} (h : ℕ) :
    h • Icc (0 : ℤ) ℓ = Icc 0 ((h : ℤ) * ℓ) := by
  rw [nsmul_Icc_int (Nat.cast_nonneg ℓ) h, mul_zero]

/-- Elementary sumset cardinality lower bound for nonempty finite sets of integers:
`#X + #Y - 1 ≤ #(X + Y)`. -/
theorem card_add_ge_of_nonempty {X Y : Finset ℤ} (hX : X.Nonempty) (hY : Y.Nonempty) :
    #X + #Y - 1 ≤ #(X + Y) := by
  let x₀ := X.min' hX
  let y₁ := Y.max' hY
  let S₁ := X.image (· + y₁)
  let S₂ := (Y.erase y₁).image (x₀ + ·)
  have hS₁_sub : S₁ ⊆ X + Y := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact add_mem_add hx (max'_mem Y hY)
  have hS₂_sub : S₂ ⊆ X + Y := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact add_mem_add (min'_mem X hX) (mem_of_mem_erase hy)
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz₁
    obtain ⟨y, hy, hxy⟩ := mem_image.mp hz₂
    have hx₀ : x₀ ≤ x := min'_le X x hx
    have hy₁ : y < y₁ := lt_of_le_of_ne (le_max' Y y (mem_of_mem_erase hy)) (ne_of_mem_erase hy)
    omega
  have hcard₁ : #S₁ = #X := card_image_of_injective X (fun a b h ↦ by omega)
  have hcard₂ : #S₂ = #Y - 1 := by
    rw [card_image_of_injective _ (fun a b h ↦ by omega), card_erase_of_mem (max'_mem Y hY)]
  have hunion : S₁ ∪ S₂ ⊆ X + Y := union_subset hS₁_sub hS₂_sub
  have hle := card_le_card hunion
  rw [card_union_of_disjoint hdisj, hcard₁, hcard₂] at hle
  have hY_pos : 1 ≤ #Y := hY.card_pos
  omega

private lemma sum_fin_nonempty {m : ℕ} (hm : 1 ≤ m) {F : Fin m → Finset ℤ}
    (hF : ∀ i, (F i).Nonempty) : (∑ i, F i).Nonempty := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_one]
    exact hF 0
  | succ k _ ih =>
    rw [Fin.sum_univ_castSucc]
    exact (ih (fun i ↦ hF i.castSucc)).add (hF (Fin.last k))

private lemma sum_card_ge_of_nonempty :
    ∀ (k : ℕ) (G : Fin k → Finset ℤ), (∀ i, (G i).Nonempty) → k ≤ ∑ i, #(G i)
  | 0, _, _ => Nat.zero_le _
  | k + 1, G, hG => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_card_ge_of_nonempty k (fun i ↦ G i.castSucc) (fun i ↦ hG i.castSucc)
    have hlast : 1 ≤ #(G (Fin.last k)) := (hG (Fin.last k)).card_pos
    omega

/-- Iterated sumset cardinality lower bound for `m ≥ 1` nonempty finite sets of integers:
`(∑ i, #(F i)) - (m - 1) ≤ #(∑ i, F i)`. -/
theorem card_sum_fin_ge_of_nonempty {m : ℕ} (hm : 1 ≤ m) {F : Fin m → Finset ℤ}
    (hF : ∀ i, (F i).Nonempty) : (∑ i, #(F i)) - (m - 1) ≤ #(∑ i, F i) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have ih' := ih (fun i ↦ hF i.castSucc)
    have hsum_ne : (∑ i : Fin k, F i.castSucc).Nonempty :=
      sum_fin_nonempty hk (fun i ↦ hF i.castSucc)
    have hadd := card_add_ge_of_nonempty hsum_ne (hF (Fin.last k))
    have hsum_pos : k ≤ ∑ i : Fin k, #(F i.castSucc) :=
      sum_card_ge_of_nonempty k (fun i ↦ F i.castSucc) (fun i ↦ hF i.castSucc)
    have hlast_pos : 1 ≤ #(F (Fin.last k)) := (hF (Fin.last k)).card_pos
    omega

end Intervals

/-! ### Reflections of Integer Finsets -/

section Reflection

/-- Reflection of a finite set `A : Finset ℤ` at an integer `a`: `a - A = {a - x | x ∈ A}`. -/
@[expose]
def reflectAt (a : ℤ) (A : Finset ℤ) : Finset ℤ :=
  A.image (fun x ↦ a - x)

/-- Definitional unfolding of `PaperLib.Finset.reflectAt`. -/
theorem reflectAt_def (a : ℤ) (A : Finset ℤ) :
    reflectAt a A = A.image (fun x ↦ a - x) :=
  rfl

/-- Membership characterization for `PaperLib.Finset.reflectAt`:
`x ∈ reflectAt a A ↔ a - x ∈ A`. -/
@[simp]
theorem mem_reflectAt {a x : ℤ} {A : Finset ℤ} : x ∈ reflectAt a A ↔ a - x ∈ A := by
  simp only [reflectAt_def, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨a - x, h, sub_sub_cancel a x⟩

/-- Reflection preserves cardinality. -/
@[simp]
theorem card_reflectAt (a : ℤ) (A : Finset ℤ) : #(reflectAt a A) = #A :=
  card_image_of_injective A (fun _ _ h ↦ by omega)

/-- Reflection distributes over pointwise addition of integer finsets. -/
theorem reflectAt_add (a b : ℤ) (A B : Finset ℤ) :
    reflectAt (a + b) (A + B) = reflectAt a A + reflectAt b B := by
  ext z
  simp only [mem_reflectAt, mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨a - x, by simpa using hx, b - y, by simpa using hy, by omega⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨a - u, hu, b - v, hv, by omega⟩

/-- Reflection commutes with `h`-fold pointwise addition:
`reflectAt (h * a) (h • A) = h • reflectAt a A`. -/
theorem reflectAt_nsmul (a : ℤ) (A : Finset ℤ) (h : ℕ) :
    reflectAt ((h : ℤ) * a) (h • A) = h • reflectAt a A := by
  induction h with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_nsmul, zero_nsmul]
    ext x
    simp [Finset.mem_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, succ_nsmul, succ_nsmul, reflectAt_add, ih]

/-- Reflecting twice at the same integer `a` returns the original finset `A`. -/
@[simp]
theorem reflectAt_reflectAt (a : ℤ) (A : Finset ℤ) : reflectAt a (reflectAt a A) = A := by
  ext x
  simp

/-- Reflection preserves nonemptiness. -/
theorem reflectAt_nonempty {a : ℤ} {A : Finset ℤ} (hA : A.Nonempty) :
    (reflectAt a A).Nonempty :=
  hA.image _

end Reflection

/-! ### Rational Affine Equivalence -/

section AffineEquiv

/-- Two finite sets of integers `A` and `B` are *affinely equivalent* if there exist `l ≠ 0` and
`μ` in `ℚ` such that `B` is the image of `A` under `x ↦ l * x + μ` inside `ℚ`. -/
@[expose]
def IsAffineEquiv (A B : Finset ℤ) : Prop :=
  ∃ l μ : ℚ, l ≠ 0 ∧ B.image (Int.cast : ℤ → ℚ) = A.image (fun x : ℤ ↦ l * x + μ)

/-- Definitional equality unfolding `PaperLib.Finset.IsAffineEquiv`. -/
theorem isAffineEquiv_def (A B : Finset ℤ) :
    IsAffineEquiv A B =
      (∃ l μ : ℚ, l ≠ 0 ∧ B.image (Int.cast : ℤ → ℚ) = A.image (fun x : ℤ ↦ l * x + μ)) :=
  rfl

/-- Logical characterization of `PaperLib.Finset.IsAffineEquiv`. -/
@[grind =]
theorem isAffineEquiv_iff {A B : Finset ℤ} :
    IsAffineEquiv A B ↔
      ∃ l μ : ℚ, l ≠ 0 ∧ B.image (Int.cast : ℤ → ℚ) = A.image (fun x : ℤ ↦ l * x + μ) :=
  Iff.rfl

/-- Rational affine equivalence is reflexive. -/
theorem IsAffineEquiv.refl (A : Finset ℤ) : IsAffineEquiv A A :=
  ⟨1, 0, one_ne_zero, by simp⟩

/-- Rational affine equivalence is symmetric. -/
theorem IsAffineEquiv.symm {A B : Finset ℤ} (h : IsAffineEquiv A B) : IsAffineEquiv B A := by
  obtain ⟨l, μ, hl, hBA⟩ := h
  refine ⟨l⁻¹, -l⁻¹ * μ, inv_ne_zero hl, ?_⟩
  have himg := congrArg (Finset.image (fun q : ℚ ↦ l⁻¹ * q + -l⁻¹ * μ)) hBA
  rw [image_image, image_image] at himg
  have hcomp :
      A.image ((fun q : ℚ ↦ l⁻¹ * q + -l⁻¹ * μ) ∘ fun x : ℤ ↦ l * x + μ) =
        A.image (Int.cast : ℤ → ℚ) := by
    refine image_congr fun x _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hl]
    ring
  rw [hcomp] at himg
  exact himg.symm

/-- Rational affine equivalence is transitive. -/
theorem IsAffineEquiv.trans {A B C : Finset ℤ}
    (hAB : IsAffineEquiv A B) (hBC : IsAffineEquiv B C) : IsAffineEquiv A C := by
  obtain ⟨l₁, μ₁, hl₁, hB⟩ := hAB
  obtain ⟨l₂, μ₂, hl₂, hC⟩ := hBC
  refine ⟨l₂ * l₁, l₂ * μ₁ + μ₂, mul_ne_zero hl₂ hl₁, ?_⟩
  have himg := congrArg (Finset.image (fun q : ℚ ↦ l₂ * q + μ₂)) hB
  rw [image_image, image_image] at himg
  have hB' : B.image ((fun q : ℚ ↦ l₂ * q + μ₂) ∘ (Int.cast : ℤ → ℚ)) =
      C.image (Int.cast : ℤ → ℚ) := by
    simpa [Function.comp_def] using hC.symm
  have hA' :
      A.image ((fun q : ℚ ↦ l₂ * q + μ₂) ∘ fun x : ℤ ↦ l₁ * x + μ₁) =
        A.image (fun x : ℤ ↦ (l₂ * l₁) * x + (l₂ * μ₁ + μ₂)) := by
    refine image_congr fun x _ ↦ ?_
    dsimp only [Function.comp_apply]
    ring
  rw [hB', hA'] at himg
  exact himg

/-- Rational affine equivalence is an `Equivalence` on `Finset ℤ`. -/
theorem isAffineEquiv_equivalence : Equivalence IsAffineEquiv :=
  ⟨IsAffineEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Affinely equivalent integer finsets have the same cardinality. -/
theorem IsAffineEquiv.card_eq {A B : Finset ℤ} (h : IsAffineEquiv A B) : #A = #B := by
  obtain ⟨l, μ, hl, hBA⟩ := h
  have hcard := congrArg Finset.card hBA
  have hinj_aff : Function.Injective (fun x : ℤ ↦ l * (x : ℚ) + μ) := by
    intro x y hxy
    have hmul : l * (x : ℚ) = l * (y : ℚ) := add_right_cancel hxy
    exact Int.cast_injective (mul_left_cancel₀ hl hmul)
  rw [card_image_of_injective B Int.cast_injective, card_image_of_injective A hinj_aff] at hcard
  exact hcard.symm

private lemma image_affine_add {A₁ A₂ B₁ B₂ : Finset ℤ} {l μ₁ μ₂ : ℚ}
    (h₁ : B₁.image (Int.cast : ℤ → ℚ) = A₁.image (fun x : ℤ ↦ l * x + μ₁))
    (h₂ : B₂.image (Int.cast : ℤ → ℚ) = A₂.image (fun x : ℤ ↦ l * x + μ₂)) :
    (B₁ + B₂).image (Int.cast : ℤ → ℚ) = (A₁ + A₂).image (fun x : ℤ ↦ l * x + (μ₁ + μ₂)) := by
  ext q
  simp only [mem_image, mem_add]
  constructor
  · rintro ⟨z, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, rfl⟩
    have hq₁ : (b₁ : ℚ) ∈ A₁.image (fun x : ℤ ↦ l * x + μ₁) := by
      rw [← h₁]
      exact mem_image_of_mem _ hb₁
    have hq₂ : (b₂ : ℚ) ∈ A₂.image (fun x : ℤ ↦ l * x + μ₂) := by
      rw [← h₂]
      exact mem_image_of_mem _ hb₂
    obtain ⟨a₁, ha₁, hqa₁⟩ := mem_image.mp hq₁
    obtain ⟨a₂, ha₂, hqa₂⟩ := mem_image.mp hq₂
    refine ⟨a₁ + a₂, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, ?_⟩
    push_cast
    linarith
  · rintro ⟨x, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, rfl⟩
    have hb₁_mem : l * (a₁ : ℚ) + μ₁ ∈ B₁.image (Int.cast : ℤ → ℚ) := by
      rw [h₁]
      exact mem_image_of_mem _ ha₁
    have hb₂_mem : l * (a₂ : ℚ) + μ₂ ∈ B₂.image (Int.cast : ℤ → ℚ) := by
      rw [h₂]
      exact mem_image_of_mem _ ha₂
    obtain ⟨b₁, hb₁, hqb₁⟩ := mem_image.mp hb₁_mem
    obtain ⟨b₂, hb₂, hqb₂⟩ := mem_image.mp hb₂_mem
    refine ⟨b₁ + b₂, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, ?_⟩
    push_cast
    linarith

/-- If `A` and `B` are affinely equivalent, then `h • A` and `h • B` are affinely equivalent
for every `h : ℕ`. -/
theorem IsAffineEquiv.nsmul {A B : Finset ℤ} (hAB : IsAffineEquiv A B) (h : ℕ) :
    IsAffineEquiv (h • A) (h • B) := by
  obtain ⟨l, μ, hl, hBA⟩ := hAB
  refine ⟨l, (h : ℚ) * μ, hl, ?_⟩
  induction h with
  | zero =>
    rw [zero_nsmul, zero_nsmul, Nat.cast_zero, zero_mul]
    ext q
    simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact image_affine_add ih hBA

/-- Affinely equivalent integer finsets have equal `h`-fold sumset cardinalities for all `h : ℕ`. -/
theorem IsAffineEquiv.card_nsmul_eq {A B : Finset ℤ} (hAB : IsAffineEquiv A B) (h : ℕ) :
    #(h • A) = #(h • B) :=
  (hAB.nsmul h).card_eq

/-- Every integer finset `A` is affinely equivalent to its reflection `reflectAt a A`. -/
theorem isAffineEquiv_reflectAt (a : ℤ) (A : Finset ℤ) : IsAffineEquiv A (reflectAt a A) := by
  refine ⟨-1, a, by norm_num, ?_⟩
  ext q
  simp only [mem_image, mem_reflectAt]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨a - y, hy, ?_⟩
    push_cast
    ring
  · rintro ⟨x, hx, rfl⟩
    refine ⟨a - x, by simpa using hx, ?_⟩
    push_cast
    ring

/-- Any two singleton subsets of `ℤ` are affinely equivalent. -/
theorem card_eq_one_isAffineEquiv {A B : Finset ℤ} (hA : #A = 1) (hB : #B = 1) :
    IsAffineEquiv A B := by
  rw [card_eq_one] at hA hB
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨v, rfl⟩ := hB
  refine ⟨1, v - u, one_ne_zero, ?_⟩
  simp

/-- Any two 2-element subsets of `ℤ` are affinely equivalent. -/
theorem card_eq_two_isAffineEquiv {A B : Finset ℤ} (hA : #A = 2) (hB : #B = 2) :
    IsAffineEquiv A B := by
  rw [card_eq_two] at hA hB
  obtain ⟨u₁, u₂, hu, rfl⟩ := hA
  obtain ⟨v₁, v₂, hv, rfl⟩ := hB
  have huq : ((u₂ - u₁ : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hu.symm
  have hvq : ((v₂ - v₁ : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hv.symm
  let l : ℚ := ((v₂ - v₁ : ℤ) : ℚ) / ((u₂ - u₁ : ℤ) : ℚ)
  let μ : ℚ := (v₁ : ℚ) - l * (u₁ : ℚ)
  refine ⟨l, μ, div_ne_zero hvq huq, ?_⟩
  have h1 : l * (u₁ : ℚ) + μ = (v₁ : ℚ) := by
    dsimp only [μ]
    ring
  have h2 : l * (u₂ : ℚ) + μ = (v₂ : ℚ) := by
    dsimp only [l, μ]
    have hcalc : ((v₂ - v₁ : ℤ) : ℚ) / ((u₂ - u₁ : ℤ) : ℚ) * (u₂ : ℚ) +
        ((v₁ : ℚ) - ((v₂ - v₁ : ℤ) : ℚ) / ((u₂ - u₁ : ℤ) : ℚ) * (u₁ : ℚ)) =
        (v₁ : ℚ) + ((v₂ - v₁ : ℤ) : ℚ) / ((u₂ - u₁ : ℤ) : ℚ) * ((u₂ - u₁ : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hcalc, div_mul_cancel₀ _ huq]
    push_cast
    ring
  simp only [image_insert, image_singleton, h1, h2]

private lemma two_nsmul_insert_Icc_int {k : ℕ} (hk : 3 ≤ k) :
    2 • insert (k : ℤ) (Icc (0 : ℤ) ((k : ℤ) - 2)) =
      insert (2 * (k : ℤ)) (Icc (0 : ℤ) (2 * (k : ℤ) - 2)) := by
  let S : Finset ℤ := Icc (0 : ℤ) ((k : ℤ) - 2)
  have hS_add : S + S = Icc (0 : ℤ) (2 * (k : ℤ) - 4) := by
    have hk2 : (0 : ℤ) ≤ (k : ℤ) - 2 := by omega
    rw [Icc_add_Icc_int hk2 hk2, zero_add]
    congr 1
    ring
  ext z
  rw [two_nsmul]
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    rcases mem_insert.mp hx with rfl | hxS <;> rcases mem_insert.mp hy with rfl | hyS
    · have h2k : (k : ℤ) + (k : ℤ) = 2 * (k : ℤ) := by ring
      rw [h2k]
      exact mem_insert_self (2 * (k : ℤ)) (Icc (0 : ℤ) (2 * (k : ℤ) - 2))
    · rw [mem_Icc] at hyS
      exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)
    · rw [mem_Icc] at hxS
      exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)
    · have hsum : x + y ∈ S + S := add_mem_add hxS hyS
      rw [hS_add, mem_Icc] at hsum
      exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro hz
    rcases mem_insert.mp hz with rfl | hzIcc
    · have h2k : 2 * (k : ℤ) = (k : ℤ) + (k : ℤ) := by ring
      rw [h2k]
      exact add_mem_add (mem_insert_self (k : ℤ) S) (mem_insert_self (k : ℤ) S)
    · rw [mem_Icc] at hzIcc
      by_cases hle : z ≤ 2 * (k : ℤ) - 4
      · have hzS : z ∈ S + S := by
          rw [hS_add, mem_Icc]
          omega
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hzS
        exact add_mem_add (mem_insert_of_mem hx) (mem_insert_of_mem hy)
      · have hy_mem : z - (k : ℤ) ∈ S := by
          rw [mem_Icc]
          omega
        have hz_eq : z = (k : ℤ) + (z - (k : ℤ)) := by ring
        rw [hz_eq]
        exact add_mem_add (mem_insert_self (k : ℤ) S) (mem_insert_of_mem hy_mem)

/-- For every `k ≥ 3`, the interval `[0, k - 1]` and `[0, k - 2] ∪ {k}` are not affinely
equivalent (both have cardinality `k`, while their 2-fold sumsets have sizes `2 * k - 1` and
`2 * k`). -/
theorem Icc_not_isAffineEquiv_Icc_union_succ {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsAffineEquiv (Icc (0 : ℤ) ((k : ℤ) - 1))
      (insert (k : ℤ) (Icc (0 : ℤ) ((k : ℤ) - 2))) := by
  intro heq
  have hcard2 := heq.card_nsmul_eq 2
  have h1 : #(2 • Icc (0 : ℤ) ((k : ℤ) - 1)) = 2 * k - 1 := by
    have h1z : (#(2 • Icc (0 : ℤ) ((k : ℤ) - 1)) : ℤ) = 2 * ((k : ℤ) - 1) + 1 := by
      simpa using card_nsmul_Icc_int (by omega : (0 : ℤ) ≤ (k : ℤ) - 1) 2
    omega
  have h2 : #(2 • insert (k : ℤ) (Icc (0 : ℤ) ((k : ℤ) - 2))) = 2 * k := by
    rw [two_nsmul_insert_Icc_int hk]
    have hnot : (2 * (k : ℤ)) ∉ Icc (0 : ℤ) (2 * (k : ℤ) - 2) := by
      rw [mem_Icc]
      omega
    rw [card_insert_of_notMem hnot, Int.card_Icc]
    omega
  rw [h1, h2] at hcard2
  omega

end AffineEquiv

/-! ### Normalization of Integer Finsets -/

section Normalization

/-- A finite set `A : Finset ℤ` is *normalized* if `0 ∈ A`, every element of `A` is nonnegative
(so `min(A) = 0`), and `gcd {|x| : x ∈ A} = 1`. -/
@[expose]
def IsNormalized (A : Finset ℤ) : Prop :=
  (0 : ℤ) ∈ A ∧ (∀ x ∈ A, 0 ≤ x) ∧ A.gcd Int.natAbs = 1

/-- Definitional equality unfolding `PaperLib.Finset.IsNormalized`. -/
theorem isNormalized_def (A : Finset ℤ) :
    IsNormalized A = ((0 : ℤ) ∈ A ∧ (∀ x ∈ A, 0 ≤ x) ∧ A.gcd Int.natAbs = 1) :=
  rfl

/-- Characterization of `PaperLib.Finset.IsNormalized`. -/
@[grind =]
theorem isNormalized_iff {A : Finset ℤ} :
    IsNormalized A ↔ (0 : ℤ) ∈ A ∧ (∀ x ∈ A, 0 ≤ x) ∧ A.gcd Int.natAbs = 1 :=
  Iff.rfl

/-- A normalized integer finset is nonempty. -/
theorem IsNormalized.nonempty {A : Finset ℤ} (hA : IsNormalized A) : A.Nonempty :=
  ⟨0, hA.1⟩

/-- Zero belongs to every normalized integer finset. -/
theorem IsNormalized.zero_mem {A : Finset ℤ} (hA : IsNormalized A) : (0 : ℤ) ∈ A :=
  hA.1

/-- Every element of a normalized integer finset is nonnegative. -/
theorem IsNormalized.nonneg {A : Finset ℤ} (hA : IsNormalized A) {x : ℤ} (hx : x ∈ A) :
    0 ≤ x :=
  hA.2.1 x hx

/-- The gcd of absolute values of a normalized integer finset equals `1`. -/
theorem IsNormalized.gcd_eq_one {A : Finset ℤ} (hA : IsNormalized A) : A.gcd Int.natAbs = 1 :=
  hA.2.2

/-- The minimum element of a normalized integer finset is `0`. -/
theorem IsNormalized.min'_eq_zero {A : Finset ℤ} (hA : IsNormalized A) :
    A.min' hA.nonempty = 0 :=
  le_antisymm (min'_le A 0 hA.zero_mem) (hA.nonneg (min'_mem A hA.nonempty))

/-- Every normalized integer finset has cardinality at least `2`. -/
theorem IsNormalized.two_le_card {A : Finset ℤ} (hA : IsNormalized A) : 2 ≤ #A := by
  have hne : A.gcd Int.natAbs ≠ 0 := by
    rw [hA.gcd_eq_one]
    exact one_ne_zero
  obtain ⟨x, hx, hnx⟩ := gcd_ne_zero_iff.mp hne
  have hx0 : x ≠ 0 := fun h ↦ hnx (by simp [h])
  have hsub : ({0, x} : Finset ℤ) ⊆ A := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact hA.zero_mem
    · rw [mem_singleton.mp hy']
      exact hx
  have hcard : #({0, x} : Finset ℤ) = 2 := card_pair hx0.symm
  rw [← hcard]
  exact card_le_card hsub

/-- Every normalized integer finset has a strictly positive maximum element. -/
theorem IsNormalized.max'_pos {A : Finset ℤ} (hA : IsNormalized A) :
    0 < A.max' hA.nonempty := by
  have hne : A.gcd Int.natAbs ≠ 0 := by
    rw [hA.gcd_eq_one]
    exact one_ne_zero
  obtain ⟨x, hx, hnx⟩ := gcd_ne_zero_iff.mp hne
  have hx0 : x ≠ 0 := fun h ↦ hnx (by simp [h])
  have hx_pos : 0 < x := lt_of_le_of_ne (hA.nonneg hx) hx0.symm
  exact lt_of_lt_of_le hx_pos (le_max' A x hx)

/-- Criterion for `PaperLib.Finset.IsNormalized` from `min' = 0` and `gcd Int.natAbs = 1`. -/
theorem isNormalized_of_min'_eq_zero_gcd_eq_one {A : Finset ℤ} (hA : A.Nonempty)
    (hmin : A.min' hA = 0) (hgcd : A.gcd Int.natAbs = 1) : IsNormalized A :=
  ⟨hmin ▸ min'_mem A hA, fun x hx ↦ hmin ▸ min'_le A x hx, hgcd⟩

private lemma gcd_reflectAt_max'_eq_one {A : Finset ℤ} (hA : A.Nonempty)
    (h0 : (0 : ℤ) ∈ A) (hnn : ∀ x ∈ A, 0 ≤ x) (hgcd : A.gcd Int.natAbs = 1) :
    (reflectAt (A.max' hA) A).gcd Int.natAbs = 1 := by
  let a := A.max' hA
  let d := (reflectAt a A).gcd Int.natAbs
  have ha_mem : a ∈ reflectAt a A := mem_reflectAt.mpr (by simpa using h0)
  have hd_a : d ∣ a.natAbs := gcd_dvd ha_mem
  have ha_nn : 0 ≤ a := hnn a (max'_mem A hA)
  have hd_a_int : (d : ℤ) ∣ a := by
    rw [← Int.natAbs_of_nonneg ha_nn]
    exact Int.natCast_dvd_natCast.mpr hd_a
  have hd_A : ∀ x ∈ A, d ∣ x.natAbs := by
    intro x hx
    have hax_mem : a - x ∈ reflectAt a A := mem_reflectAt.mpr (by simpa using hx)
    have hd_ax : d ∣ (a - x).natAbs := gcd_dvd hax_mem
    have hax_nn : 0 ≤ a - x := sub_nonneg.mpr (le_max' A x hx)
    have hd_ax_int : (d : ℤ) ∣ a - x := by
      rw [← Int.natAbs_of_nonneg hax_nn]
      exact Int.natCast_dvd_natCast.mpr hd_ax
    have hd_x_int : (d : ℤ) ∣ x := by
      have : x = a - (a - x) := by ring
      rw [this]
      exact dvd_sub hd_a_int hd_ax_int
    exact Int.natCast_dvd.mp hd_x_int
  have hd_gcd : d ∣ A.gcd Int.natAbs := dvd_gcd hd_A
  rw [hgcd] at hd_gcd
  exact Nat.dvd_one.mp hd_gcd

/-- If `A` is normalized, then its reflection `reflectAt (A.max' hA.nonempty) A` is also
normalized. -/
theorem IsNormalized.reflectAt_max' {A : Finset ℤ} (hA : IsNormalized A) :
    IsNormalized (reflectAt (A.max' hA.nonempty) A) := by
  let a := A.max' hA.nonempty
  refine ⟨mem_reflectAt.mpr (by simpa using max'_mem A hA.nonempty), ?_, ?_⟩
  · intro x hx
    rw [mem_reflectAt] at hx
    have hle : a - x ≤ a := le_max' A (a - x) hx
    omega
  · exact gcd_reflectAt_max'_eq_one hA.nonempty hA.zero_mem (fun x hx ↦ hA.nonneg hx)
      hA.gcd_eq_one

/-- When `A` is nonempty with minimum `0`, `reflectAt (A.max' hA) A` is normalized if and only
if `A` is normalized. -/
theorem isNormalized_reflectAt_max'_iff {A : Finset ℤ} (hA : A.Nonempty)
    (hmin : A.min' hA = 0) :
    IsNormalized (reflectAt (A.max' hA) A) ↔ IsNormalized A := by
  constructor
  · intro hR
    have h0 : (0 : ℤ) ∈ A := hmin ▸ min'_mem A hA
    have hnn : ∀ x ∈ A, 0 ≤ x := fun x hx ↦ hmin ▸ min'_le A x hx
    let a := A.max' hA
    have ha_refl_mem : a ∈ reflectAt a A := mem_reflectAt.mpr (by simpa using h0)
    have hmax_refl : (reflectAt a A).max' hR.nonempty = a := by
      refine le_antisymm ?_ (le_max' _ a ha_refl_mem)
      rw [max'_le_iff]
      intro y hy
      rw [mem_reflectAt] at hy
      have := hnn (a - y) hy
      omega
    have hR2 := hR.reflectAt_max'
    rwa [hmax_refl, reflectAt_reflectAt] at hR2
  · intro hnorm
    exact hnorm.reflectAt_max'

/-- Every finite set `A : Finset ℤ` with `2 ≤ #A` is affinely equivalent to a normalized finite
set `A' : Finset ℤ`. -/
theorem exists_isNormalized_isAffineEquiv {A : Finset ℤ} (hA : 2 ≤ #A) :
    ∃ A' : Finset ℤ, IsNormalized A' ∧ IsAffineEquiv A A' := by
  have hAne : A.Nonempty := _root_.Finset.card_pos.mp (by omega)
  let m := A.min' hAne
  let A₀ := A.image (fun x ↦ x - m)
  have h0_A₀ : (0 : ℤ) ∈ A₀ := mem_image.mpr ⟨m, min'_mem A hAne, sub_self m⟩
  have hnn_A₀ : ∀ y ∈ A₀, 0 ≤ y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact sub_nonneg.mpr (min'_le A x hx)
  have hx₁ : ∃ x ∈ A, x ≠ m := by
    by_contra hnot
    push Not at hnot
    have hsub : A ⊆ {m} := fun x hx ↦ mem_singleton.mpr (hnot x hx)
    have hle := card_le_card hsub
    rw [card_singleton] at hle
    omega
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := hx₁
  let d : ℕ := A₀.gcd Int.natAbs
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hall := (gcd_eq_zero_iff (s := A₀) (f := Int.natAbs)).mp hd0 (x₁ - m)
      (mem_image_of_mem _ hx₁_mem)
    exact hx₁_ne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hall))
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  have hd_dvd_int : ∀ y ∈ A₀, (d : ℤ) ∣ y := by
    intro y hy
    have hd_nat : d ∣ y.natAbs := gcd_dvd hy
    rw [← Int.natAbs_of_nonneg (hnn_A₀ y hy)]
    exact Int.natCast_dvd_natCast.mpr hd_nat
  let A' := A₀.image (fun y ↦ y / (d : ℤ))
  have h0_A' : (0 : ℤ) ∈ A' := mem_image.mpr ⟨0, h0_A₀, Int.zero_ediv _⟩
  have hnn_A' : ∀ z ∈ A', 0 ≤ z := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact Int.ediv_nonneg (hnn_A₀ y hy) (Int.natCast_nonneg d)
  have hgcd_A' : A'.gcd Int.natAbs = 1 := by
    let g := A'.gcd Int.natAbs
    have hdg : d * g ∣ A₀.gcd Int.natAbs := by
      refine dvd_gcd fun y hy ↦ ?_
      have hg_div : g ∣ (y / (d : ℤ)).natAbs := gcd_dvd (mem_image_of_mem _ hy)
      have hy_eq : y = (d : ℤ) * (y / (d : ℤ)) := (Int.mul_ediv_cancel' (hd_dvd_int y hy)).symm
      have hy_nat : y.natAbs = d * (y / (d : ℤ)).natAbs := by
        have h1 : (y.natAbs : ℤ) = (d : ℤ) * ((y / (d : ℤ)).natAbs : ℤ) := by
          rw [Int.natAbs_of_nonneg (hnn_A₀ y hy),
            Int.natAbs_of_nonneg (Int.ediv_nonneg (hnn_A₀ y hy) (Int.natCast_nonneg d))]
          exact hy_eq
        exact_mod_cast h1
      rw [hy_nat]
      exact Nat.mul_dvd_mul_left d hg_div
    have hmul_dvd : d * g ∣ d * 1 := by
      simpa [d] using hdg
    exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hd_pos hmul_dvd)
  refine ⟨A', ⟨h0_A', hnn_A', hgcd_A'⟩, ?_⟩
  have hd_rat_ne : ((d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
  have hpt : ∀ x ∈ A, (((x - m) / (d : ℤ) : ℤ) : ℚ) =
      ((d : ℕ) : ℚ)⁻¹ * (x : ℚ) + -(m : ℚ) * ((d : ℕ) : ℚ)⁻¹ := by
    intro x hxA
    have hy₀ : x - m ∈ A₀ := mem_image_of_mem _ hxA
    have hy_eq : ((d : ℕ) : ℤ) * ((x - m) / (d : ℤ)) = x - m :=
      Int.mul_ediv_cancel' (hd_dvd_int (x - m) hy₀)
    have hy_rat : ((d : ℕ) : ℚ) * (((x - m) / (d : ℤ) : ℤ) : ℚ) = (x : ℚ) - (m : ℚ) := by
      exact_mod_cast hy_eq
    apply mul_left_cancel₀ hd_rat_ne
    rw [hy_rat, mul_add, ← mul_assoc, mul_inv_cancel₀ hd_rat_ne, one_mul,
      ← mul_assoc, mul_comm ((d : ℕ) : ℚ) (-(m : ℚ)), mul_assoc, mul_inv_cancel₀ hd_rat_ne,
      mul_one]
    ring
  refine ⟨((d : ℕ) : ℚ)⁻¹, -(m : ℚ) * ((d : ℕ) : ℚ)⁻¹, inv_ne_zero hd_rat_ne, ?_⟩
  ext q
  simp only [A', A₀, mem_image]
  constructor
  · rintro ⟨z, ⟨y, ⟨x, hxA, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hxA, (hpt x hxA).symm⟩
  · rintro ⟨x, hxA, rfl⟩
    exact ⟨(x - m) / (d : ℤ), ⟨x - m, ⟨x, hxA, rfl⟩, rfl⟩, hpt x hxA⟩

private lemma eq_of_isNormalized_mul_image {A B : Finset ℤ} {l : ℚ}
    (hA : IsNormalized A) (hB : IsNormalized B) (hl : 0 < l)
    (himg : B.image (Int.cast : ℤ → ℚ) = A.image (fun x : ℤ ↦ l * x)) : B = A := by
  have hl_num_pos : 0 < l.num := Rat.num_pos.mpr hl
  have hl_den_ne_q : (l.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr l.den_nz
  have hl_mul : (l.den : ℚ) * l = (l.num : ℚ) := by
    calc (l.den : ℚ) * l = (l.den : ℚ) * ((l.num : ℚ) / (l.den : ℚ)) := by rw [l.num_div_den]
      _ = (l.num : ℚ) := mul_div_cancel₀ _ hl_den_ne_q
  have hden_dvd_A : l.den ∣ A.gcd Int.natAbs := by
    refine dvd_gcd fun x hx ↦ ?_
    have hq_mem : l * (x : ℚ) ∈ B.image (Int.cast : ℤ → ℚ) := by
      rw [himg]
      exact mem_image_of_mem _ hx
    obtain ⟨y, _, hy⟩ := mem_image.mp hq_mem
    have hrat : (l.den : ℚ) * (y : ℚ) = (l.num : ℚ) * (x : ℚ) := by
      rw [hy, ← mul_assoc, hl_mul]
    have hint : (l.den : ℤ) * y = l.num * x := by exact_mod_cast hrat
    have hdvd_int : (l.den : ℤ) ∣ l.num * x := ⟨y, hint.symm⟩
    have hdvd_nat : l.den ∣ l.num.natAbs * x.natAbs := by
      have h1 : (l.den : ℤ) ∣ ((l.num.natAbs * x.natAbs : ℕ) : ℤ) := by
        simpa [Int.natAbs_mul] using Int.dvd_natAbs.mpr hdvd_int
      exact Int.natCast_dvd_natCast.mp h1
    exact l.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  rw [hA.gcd_eq_one] at hden_dvd_A
  have hden_eq_one : l.den = 1 := Nat.dvd_one.mp hden_dvd_A
  have hl_int : l = (l.num : ℚ) := by
    calc l = (l.num : ℚ) / (l.den : ℚ) := l.num_div_den.symm
      _ = (l.num : ℚ) := by rw [hden_eq_one, Nat.cast_one, div_one]
  have hnum_dvd_B : l.num.natAbs ∣ B.gcd Int.natAbs := by
    refine dvd_gcd fun y hy ↦ ?_
    have hq_mem : (y : ℚ) ∈ A.image (fun x : ℤ ↦ l * x) := by
      rw [← himg]
      exact mem_image_of_mem _ hy
    obtain ⟨x, _, hx⟩ := mem_image.mp hq_mem
    have hrat : (y : ℚ) = (l.num : ℚ) * (x : ℚ) :=
      hx.symm.trans (congrArg (· * (x : ℚ)) hl_int)
    have hint : y = l.num * x := by exact_mod_cast hrat
    have hdvd_int : l.num ∣ y := ⟨x, hint⟩
    exact Int.natAbs_dvd_natAbs.mpr hdvd_int
  rw [hB.gcd_eq_one] at hnum_dvd_B
  have hnum_abs_one : l.num.natAbs = 1 := Nat.dvd_one.mp hnum_dvd_B
  have hnum_eq_one : l.num = 1 := by
    rw [← Int.natAbs_of_nonneg hl_num_pos.le, hnum_abs_one, Nat.cast_one]
  have hl_one : l = 1 := by
    rw [hl_int, hnum_eq_one, Int.cast_one]
  rw [hl_one] at himg
  have himg' : B.image (Int.cast : ℤ → ℚ) = A.image (Int.cast : ℤ → ℚ) := by
    simpa only [one_mul] using himg
  ext z
  simpa [Int.cast_inj] using _root_.Finset.ext_iff.mp himg' (z : ℚ)

/-- **Uniqueness of normalization up to reflection**: if `A` and `B` are both normalized and
affinely equivalent, then either `B = A` or `B = reflectAt (A.max' hA.nonempty) A`. -/
theorem IsNormalized.eq_or_eq_reflectAt_of_isAffineEquiv {A B : Finset ℤ}
    (hA : IsNormalized A) (hB : IsNormalized B) (hAB : IsAffineEquiv A B) :
    B = A ∨ B = reflectAt (A.max' hA.nonempty) A := by
  obtain ⟨l, μ, hl, himg⟩ := hAB
  rcases lt_or_gt_of_ne hl with hl_neg | hl_pos
  · right
    let a := A.max' hA.nonempty
    have hμ_ge : l * (a : ℚ) + μ ≥ 0 := by
      have hmem : l * (a : ℚ) + μ ∈ B.image (Int.cast : ℤ → ℚ) := by
        rw [himg]
        exact mem_image_of_mem _ (max'_mem A hA.nonempty)
      obtain ⟨y, hy, hy_eq⟩ := mem_image.mp hmem
      rw [← hy_eq]
      exact_mod_cast hB.nonneg hy
    have hμ_le : l * (a : ℚ) + μ ≤ 0 := by
      have h0_mem : (0 : ℚ) ∈ A.image (fun x : ℤ ↦ l * x + μ) := by
        rw [← himg]
        exact mem_image.mpr ⟨0, hB.zero_mem, Int.cast_zero⟩
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := mem_image.mp h0_mem
      have hx₀_le : (x₀ : ℚ) ≤ (a : ℚ) := by
        exact_mod_cast le_max' A x₀ hx₀
      have hmul : l * (a : ℚ) ≤ l * (x₀ : ℚ) := mul_le_mul_of_nonpos_left hx₀_le hl_neg.le
      linarith
    have hμ_eq : μ = -l * (a : ℚ) := by linarith
    have himg' : B.image (Int.cast : ℤ → ℚ) =
        (reflectAt a A).image (fun y : ℤ ↦ (-l) * y) := by
      rw [himg]
      ext q
      simp only [mem_image, mem_reflectAt]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨a - x, by simpa using hx, ?_⟩
        rw [hμ_eq]
        push_cast
        ring
      · rintro ⟨y, hy, rfl⟩
        refine ⟨a - y, hy, ?_⟩
        rw [hμ_eq]
        push_cast
        ring
    exact eq_of_isNormalized_mul_image hA.reflectAt_max' hB (neg_pos.mpr hl_neg) himg'
  · left
    have hμ_ge : 0 ≤ μ := by
      have hmem : μ ∈ B.image (Int.cast : ℤ → ℚ) := by
        rw [himg]
        exact mem_image.mpr ⟨0, hA.zero_mem, by simp⟩
      obtain ⟨y, hy, hy_eq⟩ := mem_image.mp hmem
      rw [← hy_eq]
      exact_mod_cast hB.nonneg hy
    have hμ_le : μ ≤ 0 := by
      have h0_mem : (0 : ℚ) ∈ A.image (fun x : ℤ ↦ l * x + μ) := by
        rw [← himg]
        exact mem_image.mpr ⟨0, hB.zero_mem, Int.cast_zero⟩
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := mem_image.mp h0_mem
      have hx₀_nn : (0 : ℚ) ≤ (x₀ : ℚ) := by
        exact_mod_cast hA.nonneg hx₀
      have hmul : 0 ≤ l * (x₀ : ℚ) := mul_nonneg hl_pos.le hx₀_nn
      linarith
    have hμ_eq : μ = 0 := le_antisymm hμ_le hμ_ge
    have himg' : B.image (Int.cast : ℤ → ℚ) = A.image (fun x : ℤ ↦ l * x) := by
      simpa [hμ_eq] using himg
    exact eq_of_isNormalized_mul_image hA hB hl_pos himg'

end Normalization

/-! ### Benchmark Sanity and Sharpness Witnesses -/

section Witnesses

/-- Benchmark positive sanity check: `{0, 2}` is affinely equivalent to `{1, 4}`. -/
private theorem isAffineEquiv_pair_witness :
    IsAffineEquiv ({0, 2} : Finset ℤ) ({1, 4} : Finset ℤ) :=
  card_eq_two_isAffineEquiv (by decide) (by decide)

/-- Benchmark positive sanity check: `{0, 1, 3}` is normalized. -/
private theorem isNormalized_witness : IsNormalized ({0, 1, 3} : Finset ℤ) := by
  refine ⟨by simp, fun x hx ↦ ?_, ?_⟩
  · simp only [mem_insert, mem_singleton] at hx
    omega
  · simp only [gcd_insert, gcd_singleton, normalize_eq]
    decide

/-- Benchmark negative sanity check: `{0, 2, 4}` is not normalized (`gcd = 2 ≠ 1`). -/
private theorem not_isNormalized_witness : ¬ IsNormalized ({0, 2, 4} : Finset ℤ) := by
  intro h
  have hgcd := h.gcd_eq_one
  simp only [gcd_insert, gcd_singleton, normalize_eq] at hgcd
  exact absurd hgcd (by decide)

/-- Sharpness witness for `PaperLib.Finset.isNormalized_reflectAt_max'_iff`: `{1, 2}` is
nonempty and its reflection `{0, 1}` at `max' = 2` is normalized, even though `{1, 2}` itself
is not normalized (`0 ∉ {1, 2}`). -/
private theorem not_isNormalized_reflectAt_max'_witness :
    ({1, 2} : Finset ℤ).Nonempty ∧
      IsNormalized (reflectAt (({1, 2} : Finset ℤ).max' (by simp)) ({1, 2} : Finset ℤ)) ∧
      ¬ IsNormalized ({1, 2} : Finset ℤ) := by
  refine ⟨by simp, ?_, ?_⟩
  · have hmax : ({1, 2} : Finset ℤ).max' (by simp) = 2 := by decide
    rw [hmax]
    refine ⟨by simp, fun x hx ↦ ?_, ?_⟩
    · simp only [mem_reflectAt, mem_insert, mem_singleton] at hx
      omega
    · simp only [reflectAt_def, image_insert, image_singleton, gcd_insert, gcd_singleton,
        normalize_eq]
      decide
  · intro h
    exact absurd h.zero_mem (by decide)

/-- Sharpness witness for `PaperLib.Finset.isNormalized_reflectAt_max'_iff` (even with `0 ∈ A`):
`{-1, 0, 1}` contains `0` and its reflection `{0, 1, 2}` at `max' = 1` is normalized, while
`{-1, 0, 1}` is not normalized (`-1 < 0`). -/
private theorem not_isNormalized_reflectAt_max'_zero_mem_witness :
    (0 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) ∧
      IsNormalized
        (reflectAt (({-1, 0, 1} : Finset ℤ).max' (by simp)) ({-1, 0, 1} : Finset ℤ)) ∧
      ¬ IsNormalized ({-1, 0, 1} : Finset ℤ) := by
  refine ⟨by simp, ?_, ?_⟩
  · have hmax : ({-1, 0, 1} : Finset ℤ).max' (by simp) = 1 := by decide
    rw [hmax]
    refine ⟨by simp, fun x hx ↦ ?_, ?_⟩
    · simp only [mem_reflectAt, mem_insert, mem_singleton] at hx
      omega
    · simp only [reflectAt_def, image_insert, image_singleton, gcd_insert, gcd_singleton,
        normalize_eq]
      decide
  · intro h
    have hneg := h.nonneg (by simp : (-1 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ))
    omega

end Witnesses

end PaperLib.Finset
