module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.PNat.Notation
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Van der Waerden Numbers, Brauer's Theorem, and the Gallai--Witt Theorem

This module develops the finitary and infinitary Ramsey theory of arithmetic progressions and
multi-dimensional homothetic configurations from the Hales--Jewett combinatorial-line theorem:

1. **Monochromatic arithmetic progressions and van der Waerden numbers**: On `Fin N`, we define
   positive-step monochromatic progressions (`Nat.HasMonoArithProg`), the progression-Ramsey
   predicate (`Nat.IsArithProgRamsey`), the `+ 1` shift bijection (`Nat.finEquivIccOne`) onto
   `{1, ..., N}`, and the multicolor and symmetric van der Waerden numbers
   (`Nat.multicolorVanDerWaerden`, `Nat.vanDerWaerden`).
2. **Finitary Hales--Jewett, finitary van der Waerden, and threshold monotonicity**: Bridging
   `Combinatorics.Line.exists_mono_in_high_dimension` to `Fin n → α`
   (`Combinatorics.Line.exists_fin_mono_line`) via coordinate-sum projections
   (`Combinatorics.Line.exists_sum_apply_eq_add_nsmul`), we prove finitary multicolor van der
   Waerden (`Nat.exists_isArithProgRamsey`), attainment, threshold equivalence, palette
   invariance, and length/color monotonicity.
3. **Brauer's theorem and the Gallai--Witt theorem**: By palette-size induction we prove finitary
   and infinitary Brauer's theorem (`Nat.exists_mono_arithProg_with_diff_iccOne`,
   `Nat.exists_fin_mono_arithProg_with_diff`, `Nat.exists_mono_arithProg_with_diff`), and from
   Hales--Jewett lines we derive both commutative-monoid (`Set.Finite`) and bounded-box
   (`Fin m → Fin N`) Gallai--Witt homothetic theorems.
4. **Exact small van der Waerden numbers and separation witnesses**: We evaluate degenerate
   regimes (`W(0, k) = 1`, `W(r, 0) = 0`, `W(r, 1) = 1`, `W(1, k) = k`), `W(2, 2) = 3`, and
   `W(2, 3) = 9` via `Nat.twoThreeLowerColoring` on `Fin 8` and symmetry-reduced case splits on
   `Fin 9`, alongside surjective separation witnesses.

## Main declarations

- `Nat.HasMonoArithProg`, `Nat.IsArithProgRamsey`, `Nat.finEquivIccOne`,
  `Nat.hasMonoArithProg_comp_finEquivIccOne_iff`, `Nat.isArithProgRamsey_iff_iccOne`,
  `Nat.multicolorVanDerWaerden`, `Nat.vanDerWaerden`: monochromatic arithmetic progressions, `+ 1`
  shift equivalence onto `{1, ..., N}`, progression-Ramsey predicate, and multicolor/symmetric van
  der Waerden numbers.
- `Combinatorics.Line.exists_fin_mono_line`, `Combinatorics.Line.exists_sum_apply_eq_add_nsmul`,
  `Nat.exists_isArithProgRamsey`, `Nat.isArithProgRamsey_multicolorVanDerWaerden`,
  `Nat.isArithProgRamsey_vanDerWaerden`, `Nat.multicolorVanDerWaerden_le_iff`,
  `Nat.vanDerWaerden_le_iff`, `Nat.multicolorVanDerWaerden_comp_equiv`,
  `Nat.multicolorVanDerWaerden_mono`, `Nat.vanDerWaerden_mono_right`,
  `Nat.vanDerWaerden_mono_left`: finitary Hales--Jewett and van der Waerden theorems, threshold
  equivalence, and monotonicity.
- `Nat.exists_mono_arithProg_with_diff_iccOne`, `Nat.exists_fin_mono_arithProg_with_diff`,
  `Nat.exists_mono_arithProg_with_diff`, `Combinatorics.exists_mono_homothetic_copy`,
  `Combinatorics.exists_mono_homothetic_copy_of_finite`,
  `Combinatorics.exists_fin_mono_homothetic_copy`,
  `Combinatorics.exists_fin_mono_homothetic_copy_of_finite`: finitary and infinitary Brauer's
  theorem and commutative-monoid / bounded-box Gallai--Witt theorems.
- `Nat.vanDerWaerden_zero_left`, `Nat.vanDerWaerden_zero_right`, `Nat.vanDerWaerden_one_right`,
  `Nat.vanDerWaerden_one_left`, `Nat.le_vanDerWaerden`, `Nat.vanDerWaerden_two_two`,
  `Nat.twoThreeLowerColoring`, `Nat.vanDerWaerden_two_three`: exact small van der Waerden numbers
  and extremal lower-bound colorings.
-/

@[expose] public section

open scoped Finset

/-! ### 1. Monochromatic arithmetic progressions and van der Waerden numbers -/

namespace Nat

section Definitions

variable {κ κ' : Type*}

/-- A coloring `c : Fin N → κ` of `{0, ..., N - 1}` admits a monochromatic positive-step
arithmetic progression for the target-length family `k : κ → ℕ` if there exist a color `i : κ` and
natural numbers `a, d` with `0 < d` such that for every `u < k i`, `a + u * d < N` and
`c ⟨a + u * d, _⟩ = i`. -/
def HasMonoArithProg (N : ℕ) (k : κ → ℕ) (c : Fin N → κ) : Prop :=
  ∃ (i : κ) (a d : ℕ), 0 < d ∧ ∀ u : ℕ, u < k i → ∃ h : a + u * d < N, c ⟨a + u * d, h⟩ = i

/-- Definitional equality for `Nat.HasMonoArithProg`. -/
theorem hasMonoArithProg_def (N : ℕ) (k : κ → ℕ) (c : Fin N → κ) :
    HasMonoArithProg N k c =
      (∃ (i : κ) (a d : ℕ), 0 < d ∧
        ∀ u : ℕ, u < k i → ∃ h : a + u * d < N, c ⟨a + u * d, h⟩ = i) := rfl

/-- Unfolding equivalence for `Nat.HasMonoArithProg`. -/
@[simp, grind =] theorem hasMonoArithProg_iff {N : ℕ} {k : κ → ℕ} {c : Fin N → κ} :
    HasMonoArithProg N k c ↔
      ∃ (i : κ) (a d : ℕ), 0 < d ∧
        ∀ u : ℕ, u < k i → ∃ h : a + u * d < N, c ⟨a + u * d, h⟩ = i := Iff.rfl

/-- Negation characterization of `Nat.HasMonoArithProg`: every color `i : κ` and positive-step
progression `(a, d)` admits an index `u < k i` that either leaves `Fin N` or avoids color `i`. -/
theorem not_hasMonoArithProg_iff {N : ℕ} {k : κ → ℕ} {c : Fin N → κ} :
    ¬ HasMonoArithProg N k c ↔
      ∀ (i : κ) (a d : ℕ), 0 < d →
        ∃ u : ℕ, u < k i ∧ ∀ h : a + u * d < N, c ⟨a + u * d, h⟩ ≠ i := by
  rw [hasMonoArithProg_iff]; push Not; rfl

/-- Characterization of `Nat.HasMonoArithProg` bundling the ambient bound `∀ u < k i, a + u * d < N`
separately from the monochromaticity condition. -/
theorem hasMonoArithProg_iff_forall_lt {N : ℕ} {k : κ → ℕ} {c : Fin N → κ} :
    HasMonoArithProg N k c ↔
      ∃ (i : κ) (a d : ℕ), 0 < d ∧
        ∃ h : (∀ u : ℕ, u < k i → a + u * d < N),
          ∀ (u : ℕ) (hu : u < k i), c ⟨a + u * d, h u hu⟩ = i :=
  ⟨fun ⟨i, a, d, hd, hu⟩ ↦ ⟨i, a, d, hd, fun u hlt ↦ (hu u hlt).choose,
    fun u hlt ↦ (hu u hlt).choose_spec⟩,
   fun ⟨i, a, d, hd, h, hc⟩ ↦ ⟨i, a, d, hd, fun u hlt ↦ ⟨h u hlt, hc u hlt⟩⟩⟩

/-- A zero-length target `k i = 0` vacuously witnesses `Nat.HasMonoArithProg` on any `Fin N`. -/
theorem HasMonoArithProg.of_zero {N : ℕ} {k : κ → ℕ} {c : Fin N → κ} {i : κ} (hi : k i = 0) :
    HasMonoArithProg N k c :=
  ⟨i, 0, 1, Nat.zero_lt_one, fun _ hu ↦ absurd (hi ▸ hu) (Nat.not_lt_zero _)⟩

/-- A single point `x : Fin N` witnesses `Nat.HasMonoArithProg` whenever `k (c x) ≤ 1`. -/
theorem HasMonoArithProg.of_one {N : ℕ} {k : κ → ℕ} {c : Fin N → κ} (x : Fin N)
    (hk : k (c x) ≤ 1) : HasMonoArithProg N k c := by
  refine ⟨c x, x.val, 1, Nat.zero_lt_one, fun u hu ↦ ?_⟩
  obtain rfl : u = 0 := by omega
  exact ⟨by simp, by simp⟩

/-- Constructor for `Nat.HasMonoArithProg` when `1 ≤ k i` from the terminal endpoint bound
`a + (k i - 1) * d < N`. -/
theorem HasMonoArithProg.of_last_lt {N : ℕ} {k : κ → ℕ} {c : Fin N → κ} {i : κ} {a d : ℕ}
    (hk : 1 ≤ k i) (hd : 0 < d) (hlast : a + (k i - 1) * d < N)
    (hc : ∀ (u : ℕ) (hu : u < k i),
      c ⟨a + u * d,
        lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a) hlast⟩ = i) :
    HasMonoArithProg N k c :=
  ⟨i, a, d, hd, fun u hu ↦ ⟨_, hc u hu⟩⟩

/-- Truncating target lengths preserves `Nat.HasMonoArithProg`. -/
theorem HasMonoArithProg.mono_length {N : ℕ} {k₁ k₂ : κ → ℕ} {c : Fin N → κ}
    (hk : ∀ i, k₁ i ≤ k₂ i) (h : HasMonoArithProg N k₂ c) : HasMonoArithProg N k₁ c := by
  rcases h with ⟨i, a, d, hd, hu⟩
  exact ⟨i, a, d, hd, fun u hlt ↦ hu u (lt_of_lt_of_le hlt (hk i))⟩

/-- Upward persistence of `Nat.HasMonoArithProg` along `Fin.castLE hMN : Fin M → Fin N`. -/
theorem HasMonoArithProg.of_castLE {M N : ℕ} {k : κ → ℕ} {c : Fin N → κ} (hMN : M ≤ N)
    (h : HasMonoArithProg M k (fun x ↦ c (Fin.castLE hMN x))) : HasMonoArithProg N k c := by
  rcases h with ⟨i, a, d, hd, hu⟩
  exact ⟨i, a, d, hd, fun u hlt ↦ let ⟨hM, hc⟩ := hu u hlt; ⟨lt_of_lt_of_le hM hMN, hc⟩⟩

/-- Pushforward of `Nat.HasMonoArithProg` along a palette map `f : κ → κ'` that does not increase
target lengths. -/
theorem HasMonoArithProg.map_color {N : ℕ} {k : κ → ℕ} {k' : κ' → ℕ} {c : Fin N → κ}
    (f : κ → κ') (hf : ∀ i, k' (f i) ≤ k i) (h : HasMonoArithProg N k c) :
    HasMonoArithProg N k' (f ∘ c) := by
  rcases h with ⟨i, a, d, hd, hu⟩
  refine ⟨f i, a, d, hd, fun u hlt ↦ ?_⟩
  obtain ⟨hN, hc⟩ := hu u (lt_of_lt_of_le hlt (hf i))
  exact ⟨hN, congrArg f hc⟩

/-- Equivalence invariance of `Nat.HasMonoArithProg` under reindexing the color palette. -/
theorem hasMonoArithProg_comp_equiv (e : κ ≃ κ') {N : ℕ} {k : κ' → ℕ} {c : Fin N → κ} :
    HasMonoArithProg N k (e ∘ c) ↔ HasMonoArithProg N (k ∘ e) c :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.map_color e.symm (fun _ ↦ by simp),
   fun h ↦ h.map_color e (fun _ ↦ le_rfl)⟩

/-- Order-reversal invariance of `Nat.HasMonoArithProg` under `Fin.rev : Fin N → Fin N`. -/
theorem hasMonoArithProg_comp_rev_iff {N : ℕ} {k : κ → ℕ} {c : Fin N → κ} :
    HasMonoArithProg N k (c ∘ Fin.rev) ↔ HasMonoArithProg N k c := by
  suffices himp : ∀ c' : Fin N → κ, HasMonoArithProg N k (c' ∘ Fin.rev) → HasMonoArithProg N k c' by
    refine ⟨himp c, fun h ↦ himp (c ∘ Fin.rev) ?_⟩
    have hrev : (c ∘ Fin.rev) ∘ Fin.rev = c := by ext x; simp
    rwa [hrev]
  rintro c' ⟨i, a, d, hd, hu⟩
  rcases Nat.eq_zero_or_pos (k i) with hki | hki
  · exact HasMonoArithProg.of_zero hki
  · set m := k i - 1
    obtain ⟨hm, _⟩ := hu m (by omega)
    refine ⟨i, N - 1 - (a + m * d), d, hd, fun u hlt ↦ ?_⟩
    obtain ⟨hv, hcv⟩ := hu (m - u) (by omega)
    have hmul : (m - u) * d + u * d = m * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have heq : N - 1 - (a + m * d) + u * d = N - (a + (m - u) * d + 1) := by omega
    have hltN : N - 1 - (a + m * d) + u * d < N := by omega
    have hfin : (⟨N - 1 - (a + m * d) + u * d, hltN⟩ : Fin N) =
        Fin.rev ⟨a + (m - u) * d, hv⟩ := by ext; simpa [Fin.val_rev] using heq
    exact ⟨hltN, by simpa [hfin] using hcv⟩

/-- The step-preserving `+ 1` shift equivalence between `Fin N` (`{0, ..., N - 1}`) and the closed
positive integer interval `{x : ℕ // 1 ≤ x ∧ x ≤ N}`. -/
def finEquivIccOne (N : ℕ) : Fin N ≃ {x : ℕ // 1 ≤ x ∧ x ≤ N} where
  toFun x := ⟨x.val + 1, Nat.succ_le_succ (Nat.zero_le x.val), Nat.succ_le_of_lt x.isLt⟩
  invFun y := ⟨y.val - 1, by omega⟩
  left_inv x := by ext; simp
  right_inv y := by ext; have := y.property.1; simp; omega

/-- Definitional formula for `Nat.finEquivIccOne`. -/
theorem finEquivIccOne_def (N : ℕ) (x : Fin N) :
    finEquivIccOne N x =
      ⟨x.val + 1, Nat.succ_le_succ (Nat.zero_le x.val), Nat.succ_le_of_lt x.isLt⟩ :=
  rfl

/-- Underlying natural-number value of `Nat.finEquivIccOne N x`. -/
@[simp, grind =] theorem coe_finEquivIccOne_apply {N : ℕ} (x : Fin N) :
    (finEquivIccOne N x : ℕ) = x.val + 1 := rfl

/-- Underlying natural-number value of `(Nat.finEquivIccOne N).symm y`. -/
@[simp, grind =] theorem val_finEquivIccOne_symm_apply {N : ℕ} (y : {x : ℕ // 1 ≤ x ∧ x ≤ N}) :
    ((finEquivIccOne N).symm y).val = y.val - 1 := rfl

/-- Pulling back a coloring `c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → κ` along `Nat.finEquivIccOne`
identifies positive-step monochromatic progressions in `Fin N` with those in `{1, ..., N}`. -/
theorem hasMonoArithProg_comp_finEquivIccOne_iff {N : ℕ} {k : κ → ℕ}
    {c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → κ} :
    HasMonoArithProg N k (c ∘ finEquivIccOne N) ↔
      ∃ (i : κ) (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
        ∀ u : ℕ, u < k i →
          ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ N, c ⟨a + u * d, h⟩ = i := by
  refine ⟨fun ⟨i, a, d, hd, hu⟩ ↦ ?_, fun ⟨i, a, d, ha, hd, hu⟩ ↦ ?_⟩
  · refine ⟨i, a + 1, d, by omega, hd, fun u hlt ↦ ?_⟩
    obtain ⟨hN, hc⟩ := hu u hlt
    have hmem : 1 ≤ a + 1 + u * d ∧ a + 1 + u * d ≤ N := ⟨by omega, by omega⟩
    have hsub : (⟨a + 1 + u * d, hmem⟩ : {x : ℕ // 1 ≤ x ∧ x ≤ N}) =
        finEquivIccOne N ⟨a + u * d, hN⟩ := by ext; simp [Nat.add_right_comm]
    exact ⟨hmem, by simpa [hsub] using hc⟩
  · refine ⟨i, a - 1, d, hd, fun u hlt ↦ ?_⟩
    obtain ⟨hmem, hc⟩ := hu u hlt
    have hN : a - 1 + u * d < N := by omega
    have hsub : finEquivIccOne N ⟨a - 1 + u * d, hN⟩ = ⟨a + u * d, hmem⟩ := by ext; simp; omega
    exact ⟨hN, by simpa [Function.comp_apply, hsub] using hc⟩

/-- The natural number `N` is *progression-Ramsey* for the target-length family `k : κ → ℕ` if
every coloring `c : Fin N → κ` admits a monochromatic positive-step arithmetic progression of
length `k i` in some color `i : κ`. -/
def IsArithProgRamsey (N : ℕ) (k : κ → ℕ) : Prop := ∀ c : Fin N → κ, HasMonoArithProg N k c

/-- Definitional equality for `Nat.IsArithProgRamsey`. -/
theorem isArithProgRamsey_def (N : ℕ) (k : κ → ℕ) :
    IsArithProgRamsey N k = ∀ c : Fin N → κ, HasMonoArithProg N k c := rfl

/-- Unfolding equivalence for `Nat.IsArithProgRamsey`. -/
@[simp, grind =] theorem isArithProgRamsey_iff {N : ℕ} {k : κ → ℕ} :
    IsArithProgRamsey N k ↔ ∀ c : Fin N → κ, HasMonoArithProg N k c := Iff.rfl

/-- Negation characterization of `Nat.IsArithProgRamsey`. -/
theorem not_isArithProgRamsey_iff {N : ℕ} {k : κ → ℕ} :
    ¬ IsArithProgRamsey N k ↔ ∃ c : Fin N → κ, ¬ HasMonoArithProg N k c := by
  rw [isArithProgRamsey_iff]; push Not; rfl

/-- Equivalent formulation of `Nat.IsArithProgRamsey` via colorings of `{1, ..., N}` under the
`+ 1` shift equivalence `Nat.finEquivIccOne`. -/
theorem isArithProgRamsey_iff_iccOne {N : ℕ} {k : κ → ℕ} :
    IsArithProgRamsey N k ↔
      ∀ c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → κ,
        ∃ (i : κ) (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
          ∀ u : ℕ, u < k i →
            ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ N, c ⟨a + u * d, h⟩ = i := by
  refine ⟨fun h c ↦ hasMonoArithProg_comp_finEquivIccOne_iff.mp (h (c ∘ finEquivIccOne N)),
    fun h c ↦ ?_⟩
  have h' := (hasMonoArithProg_comp_finEquivIccOne_iff (c := c ∘ (finEquivIccOne N).symm)).mpr
    (h (c ∘ (finEquivIccOne N).symm))
  have hcomp : (c ∘ (finEquivIccOne N).symm) ∘ finEquivIccOne N = c := by ext x; simp
  rwa [hcomp] at h'

/-- Upward persistence of `Nat.IsArithProgRamsey` in the ambient interval length `N`. -/
theorem IsArithProgRamsey.mono_left {M N : ℕ} {k : κ → ℕ} (hMN : M ≤ N)
    (hM : IsArithProgRamsey M k) : IsArithProgRamsey N k :=
  fun c ↦ (hM (fun x ↦ c (Fin.castLE hMN x))).of_castLE hMN

/-- Downward persistence of `Nat.IsArithProgRamsey` under decreasing target lengths. -/
theorem IsArithProgRamsey.mono_length {N : ℕ} {k₁ k₂ : κ → ℕ} (hk : ∀ i, k₁ i ≤ k₂ i)
    (h : IsArithProgRamsey N k₂) : IsArithProgRamsey N k₁ :=
  fun c ↦ (h c).mono_length hk

/-- Palette-equivalence invariance of `Nat.IsArithProgRamsey`. -/
theorem isArithProgRamsey_comp_equiv (e : κ ≃ κ') {N : ℕ} {k : κ' → ℕ} :
    IsArithProgRamsey N (k ∘ e) ↔ IsArithProgRamsey N k := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ (hasMonoArithProg_comp_equiv e).mp (h (e ∘ c))⟩
  have h' := (hasMonoArithProg_comp_equiv e).mpr (h (e.symm ∘ c))
  have hc : e ∘ (e.symm ∘ c) = c := by ext x; simp
  rwa [hc] at h'

/-- The *multicolor van der Waerden number* `W((kᵢ))` for a target-length family `k : κ → ℕ`,
defined as the minimum `N : ℕ` that is progression-Ramsey for `k`. -/
noncomputable def multicolorVanDerWaerden (k : κ → ℕ) : ℕ := sInf {N : ℕ | IsArithProgRamsey N k}

/-- Definitional equality for `Nat.multicolorVanDerWaerden`. -/
theorem multicolorVanDerWaerden_def (k : κ → ℕ) :
    multicolorVanDerWaerden k = sInf {N : ℕ | IsArithProgRamsey N k} := rfl

/-- The *symmetric `r`-color van der Waerden number* `W(r, k)`, defined as the multicolor van der
Waerden number over `Fin r` with constant target length `k`. -/
noncomputable def vanDerWaerden (r k : ℕ) : ℕ := multicolorVanDerWaerden (fun _ : Fin r ↦ k)

/-- Definitional equality for `Nat.vanDerWaerden`. -/
theorem vanDerWaerden_def (r k : ℕ) :
    vanDerWaerden r k = multicolorVanDerWaerden (fun _ : Fin r ↦ k) := rfl

end Definitions

end Nat

/-! ### 2. Finitary Hales--Jewett, finitary van der Waerden, and threshold monotonicity -/

namespace Combinatorics.Line

/-- Finitary **Hales--Jewett combinatorial-line theorem** on standard hypercubes `Fin n → α`: for
every finite alphabet `α` and finite color type `κ`, there exists `n : ℕ` such that every coloring
`C : (Fin n → α) → κ` admits a monochromatic combinatorial line `l : Line α (Fin n)`. -/
theorem exists_fin_mono_line (α : Type*) [Finite α] (κ : Type*) [Finite κ] :
    ∃ n : ℕ, ∀ C : (Fin n → α) → κ, ∃ l : Line α (Fin n), l.IsMono C := by
  obtain ⟨ι, hfin, hι⟩ := exists_mono_in_high_dimension α κ
  refine ⟨@Fintype.card ι hfin, fun C ↦ ?_⟩
  let e : ι ≃ Fin (@Fintype.card ι hfin) := @Fintype.equivFin ι hfin
  obtain ⟨l, i, hi⟩ := hι (fun v ↦ C (v ∘ e.symm))
  refine ⟨⟨l.idxFun ∘ e.symm, ?_⟩, i, fun x ↦ ?_⟩
  · obtain ⟨j, hj⟩ := l.proper
    exact ⟨e j, by simp [hj]⟩
  · simpa [Line.apply_def, Function.comp_def] using hi x

/-- Evaluating a coordinate-sum map `v ↦ ∑ j, f (v j)` into a commutative additive monoid `M`
along a combinatorial line `l : Line α (Fin n)` yields an affine-linear homothetic map
`x ↦ a + d • f x` with positive step `0 < d` and `d ≤ n`. -/
theorem exists_sum_apply_eq_add_nsmul {α M : Type*} [AddCommMonoid M] {n : ℕ}
    (l : Line α (Fin n)) (f : α → M) :
    ∃ (a : M) (d : ℕ), 0 < d ∧ d ≤ n ∧ ∀ x : α, ∑ j : Fin n, f (l x j) = a + d • f x := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter (fun j ↦ l.idxFun j = none)
  have hI_pos : 0 < #I := by
    obtain ⟨j₀, hj₀⟩ := l.proper
    exact Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hI_le : #I ≤ n := by simpa using Finset.card_le_univ I
  refine ⟨∑ j ∈ Iᶜ, ((l.idxFun j).map f).getD 0, #I, hI_pos, hI_le, fun x ↦ ?_⟩
  rw [← Finset.sum_add_sum_compl I, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj_ne : l.idxFun j ≠ none := by simpa [I] using hj
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hj_ne
    simp [← hy]
  · have hconst : ∀ j ∈ I, f (l x j) = f x := fun j hj ↦
      by rw [l.apply_none x j (Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]

end Combinatorics.Line

namespace Nat

section FinitaryVanDerWaerden

variable {κ κ' : Type*}

/-- **Finitary multicolor van der Waerden theorem**: for every finite color type `κ` and
target-length family `k : κ → ℕ`, there exists `N : ℕ` that is progression-Ramsey for `k`. -/
theorem exists_isArithProgRamsey [Finite κ] (k : κ → ℕ) : ∃ N : ℕ, IsArithProgRamsey N k := by
  obtain ⟨K, hK⟩ := (Set.finite_range k).bddAbove
  let B : ℕ := max K 2
  have hkB : ∀ i : κ, k i ≤ B := fun i ↦ le_trans (hK ⟨i, rfl⟩) (le_max_left K 2)
  obtain ⟨n, hn⟩ := Combinatorics.Line.exists_fin_mono_line (Fin B) κ
  refine ⟨n * (B - 1) + 1, fun c ↦ ?_⟩
  have hv_lt : ∀ v : Fin n → Fin B, ∑ j : Fin n, (v j).val < n * (B - 1) + 1 := by
    intro v
    have hle : ∑ j : Fin n, (v j).val ≤ ∑ _j : Fin n, (B - 1) :=
      Finset.sum_le_sum fun j _ ↦ Nat.le_sub_one_of_lt (v j).isLt
    have hconst : (∑ _j : Fin n, (B - 1)) = n * (B - 1) := by simp
    omega
  obtain ⟨l, i, hi⟩ := hn (fun v ↦ c ⟨∑ j : Fin n, (v j).val, hv_lt v⟩)
  obtain ⟨a, d, hd, _, hsum⟩ := Combinatorics.Line.exists_sum_apply_eq_add_nsmul l Fin.val
  refine ⟨i, a, d, hd, fun u hu ↦ ?_⟩
  let x : Fin B := ⟨u, lt_of_lt_of_le hu (hkB i)⟩
  have hx_eq : ∑ j : Fin n, (l x j).val = a + u * d := by
    simpa [nsmul_eq_mul, Nat.mul_comm] using hsum x
  have hltN : a + u * d < n * (B - 1) + 1 := hx_eq ▸ hv_lt (l x)
  have hfin : (⟨a + u * d, hltN⟩ : Fin (n * (B - 1) + 1)) =
      ⟨∑ j : Fin n, (l x j).val, hv_lt (l x)⟩ := by ext; exact hx_eq.symm
  exact ⟨hltN, by simpa [hfin] using hi x⟩

/-- Nonemptiness of the set of progression-Ramsey thresholds for any finite color palette. -/
theorem nonempty_setOf_isArithProgRamsey [Finite κ] (k : κ → ℕ) :
    {N : ℕ | IsArithProgRamsey N k}.Nonempty :=
  exists_isArithProgRamsey k

/-- Attainment of the multicolor van der Waerden threshold: `Nat.multicolorVanDerWaerden k` is
itself progression-Ramsey for `k`. -/
theorem isArithProgRamsey_multicolorVanDerWaerden [Finite κ] (k : κ → ℕ) :
    IsArithProgRamsey (multicolorVanDerWaerden k) k :=
  Nat.sInf_mem (nonempty_setOf_isArithProgRamsey k)

/-- Attainment of the symmetric van der Waerden threshold: `Nat.vanDerWaerden r k` is
progression-Ramsey for `r` colors and uniform length `k`. -/
theorem isArithProgRamsey_vanDerWaerden (r k : ℕ) :
    IsArithProgRamsey (vanDerWaerden r k) (fun _ : Fin r ↦ k) :=
  isArithProgRamsey_multicolorVanDerWaerden (fun _ : Fin r ↦ k)

/-- Every progression-Ramsey threshold upper-bounds `Nat.multicolorVanDerWaerden`. -/
theorem multicolorVanDerWaerden_le {k : κ → ℕ} {N : ℕ} (h : IsArithProgRamsey N k) :
    multicolorVanDerWaerden k ≤ N :=
  Nat.sInf_le h

/-- Threshold equivalence for multicolor van der Waerden numbers: `N` is progression-Ramsey for `k`
if and only if `Nat.multicolorVanDerWaerden k ≤ N`. -/
@[simp, grind =] theorem multicolorVanDerWaerden_le_iff [Finite κ] {k : κ → ℕ} {N : ℕ} :
    multicolorVanDerWaerden k ≤ N ↔ IsArithProgRamsey N k :=
  ⟨fun h ↦ (isArithProgRamsey_multicolorVanDerWaerden k).mono_left h, multicolorVanDerWaerden_le⟩

/-- Strict lower-bound characterization for multicolor van der Waerden numbers. -/
theorem lt_multicolorVanDerWaerden_iff [Finite κ] {k : κ → ℕ} {N : ℕ} :
    N < multicolorVanDerWaerden k ↔ ¬ IsArithProgRamsey N k := by
  rw [← not_le, multicolorVanDerWaerden_le_iff]

/-- Threshold equivalence for symmetric van der Waerden numbers. -/
@[simp, grind =] theorem vanDerWaerden_le_iff {r k N : ℕ} :
    vanDerWaerden r k ≤ N ↔ IsArithProgRamsey N (fun _ : Fin r ↦ k) :=
  multicolorVanDerWaerden_le_iff

/-- Strict lower-bound characterization for symmetric van der Waerden numbers. -/
theorem lt_vanDerWaerden_iff {r k N : ℕ} :
    N < vanDerWaerden r k ↔ ¬ IsArithProgRamsey N (fun _ : Fin r ↦ k) :=
  lt_multicolorVanDerWaerden_iff

/-- Reindexing the color palette by an equivalence preserves `Nat.multicolorVanDerWaerden`. -/
theorem multicolorVanDerWaerden_comp_equiv (e : κ ≃ κ') (k : κ' → ℕ) :
    multicolorVanDerWaerden (k ∘ e) = multicolorVanDerWaerden k := by
  have hset : {N : ℕ | IsArithProgRamsey N (k ∘ e)} = {N : ℕ | IsArithProgRamsey N k} :=
    Set.ext fun _ ↦ isArithProgRamsey_comp_equiv e
  rw [multicolorVanDerWaerden_def, multicolorVanDerWaerden_def, hset]

/-- Pointwise monotonicity of `Nat.multicolorVanDerWaerden` in the target progression lengths. -/
theorem multicolorVanDerWaerden_mono [Finite κ] {k m : κ → ℕ} (hkm : ∀ i, k i ≤ m i) :
    multicolorVanDerWaerden k ≤ multicolorVanDerWaerden m :=
  multicolorVanDerWaerden_le ((isArithProgRamsey_multicolorVanDerWaerden m).mono_length hkm)

/-- Monotonicity of `Nat.vanDerWaerden r k` in the progression length `k`. -/
theorem vanDerWaerden_mono_right (r : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    vanDerWaerden r k ≤ vanDerWaerden r k' :=
  multicolorVanDerWaerden_mono fun _ ↦ hk

/-- Monotonicity of `Nat.vanDerWaerden r k` in the number of colors for `1 ≤ r ≤ r'`. -/
theorem vanDerWaerden_mono_left {r r' : ℕ} (hr : 1 ≤ r) (hrr' : r ≤ r') (k : ℕ) :
    vanDerWaerden r k ≤ vanDerWaerden r' k := by
  rw [vanDerWaerden_le_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact fun _ ↦ HasMonoArithProg.of_zero (i := ⟨0, hr⟩) rfl
  · intro c
    obtain ⟨i', a, d, hd, hu⟩ :=
      isArithProgRamsey_vanDerWaerden r' k (fun x ↦ Fin.castLE hrr' (c x))
    obtain ⟨h0, hc0⟩ := hu 0 hk
    have ha : a < vanDerWaerden r' k := by simpa using h0
    have hc0' : Fin.castLE hrr' (c ⟨a, ha⟩) = i' := by simpa using hc0
    refine ⟨c ⟨a, ha⟩, a, d, hd, fun u hlt ↦ ?_⟩
    obtain ⟨hN, hcu⟩ := hu u hlt
    exact ⟨hN, Fin.castLE_injective hrr' (hcu.trans hc0'.symm)⟩

end FinitaryVanDerWaerden

end Nat

/-! ### 3. Brauer's theorem and the multi-dimensional Gallai--Witt theorem -/

namespace Nat

section Brauer

private lemma exists_brauer_fin_aux {k : ℕ} (hk : 2 ≤ k) :
    ∀ r : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → Fin r,
      ∃ (a d : ℕ) (i : Fin r), 1 ≤ a ∧ 1 ≤ d ∧ d ≤ N ∧ a + (k - 1) * d ≤ N ∧
        (∃ hd : 1 ≤ d ∧ d ≤ N, c ⟨d, hd⟩ = i) ∧
        ∀ u : ℕ, u < k →
          ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ N, c ⟨a + u * d, h⟩ = i := by
  intro r
  induction r with
  | zero => exact ⟨1, le_rfl, fun c ↦ Fin.elim0 (c ⟨1, le_rfl, le_rfl⟩)⟩
  | succ r ihr =>
    obtain ⟨Nr, hNr_pos, hNr⟩ := ihr
    let L : ℕ := (k - 1) * Nr + 1
    let N : ℕ := max (vanDerWaerden (r + 1) L) L
    refine ⟨N, le_trans (Nat.succ_pos _) (le_max_right _ _), fun c ↦ ?_⟩
    have hram : IsArithProgRamsey N (fun _ : Fin (r + 1) ↦ L) :=
      vanDerWaerden_le_iff.mp (le_max_left _ _)
    obtain ⟨i₀, a₀, d₀, ha₀, hd₀, hprog⟩ := isArithProgRamsey_iff_iccOne.mp hram c
    obtain ⟨hlast_mem, _⟩ := hprog ((k - 1) * Nr) (Nat.lt_succ_self _)
    have hNr_le : Nr ≤ (k - 1) * Nr := by
      simpa using Nat.mul_le_mul_right Nr (show 1 ≤ k - 1 by omega)
    have hNr_d₀ : Nr * d₀ ≤ N := by
      have h1 : Nr * d₀ ≤ (k - 1) * Nr * d₀ := Nat.mul_le_mul_right d₀ hNr_le
      omega
    have hz_mem : ∀ z : ℕ, 1 ≤ z → z ≤ Nr → 1 ≤ z * d₀ ∧ z * d₀ ≤ N := fun z hz1 hzNr ↦
      ⟨Nat.mul_pos hz1 hd₀, le_trans (Nat.mul_le_mul_right d₀ hzNr) hNr_d₀⟩
    classical
    by_cases hhit : ∃ z : {x : ℕ // 1 ≤ x ∧ x ≤ Nr},
        c ⟨z.val * d₀, hz_mem z.val z.property.1 z.property.2⟩ = i₀
    · obtain ⟨⟨z, hz1, hzNr⟩, hcz⟩ := hhit
      have hd_mem : 1 ≤ z * d₀ ∧ z * d₀ ≤ N := hz_mem z hz1 hzNr
      have hspan : a₀ + (k - 1) * (z * d₀) ≤ N := by
        have hmul : (k - 1) * (z * d₀) ≤ (k - 1) * Nr * d₀ := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_right d₀ (Nat.mul_le_mul_left (k - 1) hzNr)
        omega
      refine ⟨a₀, z * d₀, i₀, ha₀, hd_mem.1, hd_mem.2, hspan, ⟨hd_mem, hcz⟩, fun u hu ↦ ?_⟩
      have huz : u * z < L := by
        have huz_le : u * z ≤ (k - 1) * Nr := Nat.mul_le_mul (by omega) hzNr
        omega
      obtain ⟨hmem_uz, hc_uz⟩ := hprog (u * z) huz
      have heq : a₀ + u * (z * d₀) = a₀ + u * z * d₀ := by rw [Nat.mul_assoc]
      exact ⟨heq ▸ hmem_uz, by simpa [heq] using hc_uz⟩
    · push Not at hhit
      let eSub : {j : Fin (r + 1) // j ≠ i₀} ≃ Fin r := (finSuccAboveEquiv i₀).symm
      let c' : {x : ℕ // 1 ≤ x ∧ x ≤ Nr} → Fin r :=
        fun z ↦ eSub ⟨c ⟨z.val * d₀, hz_mem z.val z.property.1 z.property.2⟩, hhit z⟩
      obtain ⟨a₁, d₁, j₁, ha₁, hd₁, hd₁_le, hspan₁, ⟨hd₁_mem, hcd₁⟩, hprog₁⟩ := hNr c'
      let i₁ : {j : Fin (r + 1) // j ≠ i₀} := eSub.symm j₁
      have hd_mem : 1 ≤ d₁ * d₀ ∧ d₁ * d₀ ≤ N := hz_mem d₁ hd₁ hd₁_le
      have hspan : a₁ * d₀ + (k - 1) * (d₁ * d₀) ≤ N := by
        have hcalc : a₁ * d₀ + (k - 1) * (d₁ * d₀) = (a₁ + (k - 1) * d₁) * d₀ := by
          rw [Nat.add_mul, Nat.mul_assoc]
        exact hcalc ▸ le_trans (Nat.mul_le_mul_right d₀ hspan₁) hNr_d₀
      have hcd : c ⟨d₁ * d₀, hd_mem⟩ = i₁.val := by
        have hsub : eSub ⟨c ⟨d₁ * d₀, hd_mem⟩, hhit ⟨d₁, hd₁_mem⟩⟩ = eSub i₁ := by
          simpa [c', i₁] using hcd₁
        exact congrArg Subtype.val (eSub.injective hsub)
      refine ⟨a₁ * d₀, d₁ * d₀, i₁.val, Nat.mul_pos ha₁ hd₀, hd_mem.1, hd_mem.2, hspan,
        ⟨hd_mem, hcd⟩, fun u hu ↦ ?_⟩
      obtain ⟨hmem₁, hcu₁⟩ := hprog₁ u hu
      have hcalc : a₁ * d₀ + u * (d₁ * d₀) = (a₁ + u * d₁) * d₀ := by
        rw [Nat.add_mul, Nat.mul_assoc]
      have hmem : 1 ≤ a₁ * d₀ + u * (d₁ * d₀) ∧ a₁ * d₀ + u * (d₁ * d₀) ≤ N :=
        hcalc ▸ hz_mem (a₁ + u * d₁) hmem₁.1 hmem₁.2
      have hsub : eSub ⟨c ⟨(a₁ + u * d₁) * d₀, hz_mem _ hmem₁.1 hmem₁.2⟩,
          hhit ⟨a₁ + u * d₁, hmem₁⟩⟩ = eSub i₁ := by simpa [c', i₁] using hcu₁
      exact ⟨hmem, by simpa [hcalc] using congrArg Subtype.val (eSub.injective hsub)⟩

/-- **Finitary Brauer's theorem** on `{1, ..., N}`: for every finite color type `κ` and positive
progression length `1 ≤ k`, there exists `N ≥ 1` such that every coloring
`c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → κ` admits `a, d ≥ 1` and a color `i : κ` with `d ≤ N`,
`a + (k - 1) * d ≤ N`, `c ⟨d, _⟩ = i`, and `c ⟨a + u * d, _⟩ = i` for all `u < k`. -/
theorem exists_mono_arithProg_with_diff_iccOne {κ : Type*} [Finite κ] {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → κ,
      ∃ (a d : ℕ) (i : κ), 1 ≤ a ∧ 1 ≤ d ∧ d ≤ N ∧ a + (k - 1) * d ≤ N ∧
        (∃ hd : 1 ≤ d ∧ d ≤ N, c ⟨d, hd⟩ = i) ∧
        ∀ u : ℕ, u < k →
          ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ N, c ⟨a + u * d, h⟩ = i := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨1, le_rfl, fun c ↦ ?_⟩
    let one : {x : ℕ // 1 ≤ x ∧ x ≤ 1} := ⟨1, le_rfl, le_rfl⟩
    refine ⟨1, 1, c one, le_rfl, le_rfl, le_rfl, by simp, ⟨⟨le_rfl, le_rfl⟩, rfl⟩, fun u hu ↦ ?_⟩
    obtain rfl : u = 0 := by omega
    exact ⟨⟨le_rfl, le_rfl⟩, rfl⟩
  · obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    obtain ⟨N, hN, hbrauer⟩ := exists_brauer_fin_aux (Nat.succ_le_of_lt hk2) r
    refine ⟨N, hN, fun c ↦ ?_⟩
    obtain ⟨a, d, j, ha, hd, hdN, hspan, ⟨hd_mem, hcd⟩, hprog⟩ := hbrauer (e ∘ c)
    refine ⟨a, d, e.symm j, ha, hd, hdN, hspan,
      ⟨hd_mem, e.injective (by simpa using hcd)⟩, fun u hu ↦ ?_⟩
    obtain ⟨hmem, hcu⟩ := hprog u hu
    exact ⟨hmem, e.injective (by simpa using hcu)⟩

/-- **Finitary Brauer's theorem** for ambient colorings `c : ℕ → κ`, bounding both `d` and
`a + (k - 1) * d` uniformly by `N`. -/
theorem exists_fin_mono_arithProg_with_diff {κ : Type*} [Finite κ] {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : ℕ → κ,
      ∃ (a d : ℕ) (i : κ), 1 ≤ a ∧ 1 ≤ d ∧ d ≤ N ∧ a + (k - 1) * d ≤ N ∧
        c d = i ∧ ∀ u : ℕ, u < k → c (a + u * d) = i := by
  obtain ⟨N, hN, hbrauer⟩ := exists_mono_arithProg_with_diff_iccOne (κ := κ) hk
  refine ⟨N, hN, fun c ↦ ?_⟩
  obtain ⟨a, d, i, ha, hd, hdN, hspan, ⟨_, hcd⟩, hprog⟩ := hbrauer (fun x ↦ c x.val)
  exact ⟨a, d, i, ha, hd, hdN, hspan, hcd, fun u hu ↦ (hprog u hu).2⟩

/-- **Infinitary Brauer's theorem** on `ℕ+`: for every finite color type `κ`, every `1 ≤ k`, and
every coloring `c : ℕ+ → κ`, there exist `a, d : ℕ+` and a color `i : κ` such that `c d = i` and
`c ⟨a + u * d, _⟩ = i` for all `u < k`. -/
theorem exists_mono_arithProg_with_diff {κ : Type*} [Finite κ] {k : ℕ} (hk : 1 ≤ k)
    (c : ℕ+ → κ) :
    ∃ (a d : ℕ+) (i : κ), c d = i ∧
      ∀ u : ℕ, u < k → c ⟨(a : ℕ) + u * (d : ℕ), Nat.add_pos_left a.property _⟩ = i := by
  obtain ⟨N, _, hbrauer⟩ := exists_mono_arithProg_with_diff_iccOne (κ := κ) hk
  obtain ⟨a, d, i, ha, hd, _, _, ⟨_, hcd⟩, hprog⟩ := hbrauer (fun x ↦ c ⟨x.val, x.property.1⟩)
  exact ⟨⟨a, ha⟩, ⟨d, hd⟩, i, hcd, fun u hu ↦ (hprog u hu).2⟩

end Brauer

end Nat

namespace Combinatorics

section GallaiWitt

/-- **Gallai--Witt homothetic theorem** in commutative additive monoids for arbitrary `Set.Finite`
configurations: for every commutative additive monoid `M`, finite subset `F ⊆ M`, finite color type
`κ`, and coloring `c : M → κ`, there exist `a : M`, `d > 0`, and `i : κ` such that
`c (a + d • x) = i` for every `x ∈ F`. -/
theorem exists_mono_homothetic_copy_of_finite {M κ : Type*} [AddCommMonoid M] [Finite κ]
    {F : Set M} (hF : F.Finite) (c : M → κ) :
    ∃ (a : M) (d : ℕ) (i : κ), 0 < d ∧ ∀ x ∈ F, c (a + d • x) = i := by
  obtain ⟨d, hd, a, i, hmono⟩ := exists_mono_homothetic_copy hF.toFinset c
  refine ⟨a, d, i, hd, fun x hx ↦ ?_⟩
  rw [add_comm]
  exact hmono x (hF.mem_toFinset.mpr hx)

/-- **Finitary Gallai--Witt theorem** on bounded discrete boxes `Fin m → Fin N`: for every
dimension `m : ℕ`, finite configuration `F : Finset (Fin m → ℕ)`, and finite color type `κ`, there
exists `N ≥ 1` such that every coloring `c : (Fin m → Fin N) → κ` admits `a : Fin m → ℕ`, a
positive step `0 < d`, and a color `i : κ` with `a r + d * x r < N` for all `r : Fin m` and
`c (fun r ↦ ⟨a r + d * x r, _⟩) = i` for every `x ∈ F`. -/
theorem exists_fin_mono_homothetic_copy {κ : Type*} [Finite κ] (m : ℕ)
    (F : Finset (Fin m → ℕ)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : (Fin m → Fin N) → κ,
      ∃ (a : Fin m → ℕ) (d : ℕ) (i : κ), 0 < d ∧
        ∀ x ∈ F, ∃ h : (∀ r : Fin m, a r + d * x r < N),
          c (fun r ↦ ⟨a r + d * x r, h r⟩) = i := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨1, le_rfl, fun c ↦ ⟨0, 1, c (fun _ ↦ ⟨0, Nat.zero_lt_one⟩), Nat.zero_lt_one,
      fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩⟩
  · let B : ℕ := F.sup (fun x ↦ Finset.univ.sup x)
    have hB : ∀ x ∈ F, ∀ r : Fin m, x r ≤ B := fun x hx r ↦
      le_trans (Finset.le_sup (f := x) (Finset.mem_univ r))
        (Finset.le_sup (f := fun y : Fin m → ℕ ↦ Finset.univ.sup y) hx)
    obtain ⟨n, hn⟩ := Line.exists_fin_mono_line F κ
    let N : ℕ := n * B + 1
    refine ⟨N, Nat.succ_pos _, fun c ↦ ?_⟩
    have hv_lt : ∀ (v : Fin n → F) (r : Fin m), ∑ j : Fin n, (v j).val r < N := by
      intro v r
      have hle : ∑ j : Fin n, (v j).val r ≤ ∑ _j : Fin n, B :=
        Finset.sum_le_sum fun j _ ↦ hB (v j).val (v j).property r
      have hconst : (∑ _j : Fin n, B) = n * B := by simp
      omega
    obtain ⟨l, i, hi⟩ := hn (fun v ↦ c (fun r ↦ ⟨∑ j : Fin n, (v j).val r, hv_lt v r⟩))
    obtain ⟨a, d, hd, _, hsum⟩ :=
      Line.exists_sum_apply_eq_add_nsmul l (Subtype.val : F → Fin m → ℕ)
    refine ⟨a, d, i, hd, fun x hx ↦ ?_⟩
    let y : F := ⟨x, hx⟩
    have hcoord : ∀ r : Fin m, ∑ j : Fin n, (l y j).val r = a r + d * x r := fun r ↦ by
      simpa [y, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] using
        congrFun (hsum y) r
    have hltN : ∀ r : Fin m, a r + d * x r < N := fun r ↦ hcoord r ▸ hv_lt (l y) r
    have hpt : (fun r : Fin m ↦ (⟨a r + d * x r, hltN r⟩ : Fin N)) =
        (fun r : Fin m ↦ ⟨∑ j : Fin n, (l y j).val r, hv_lt (l y) r⟩) := by
      funext r; ext; exact (hcoord r).symm
    exact ⟨hltN, by simpa [hpt] using hi y⟩

/-- **Finitary Gallai--Witt theorem** on bounded discrete boxes `Fin m → Fin N` for arbitrary
`Set.Finite` configurations `F ⊆ (Fin m → ℕ)`. -/
theorem exists_fin_mono_homothetic_copy_of_finite {κ : Type*} [Finite κ] (m : ℕ)
    {F : Set (Fin m → ℕ)} (hF : F.Finite) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : (Fin m → Fin N) → κ,
      ∃ (a : Fin m → ℕ) (d : ℕ) (i : κ), 0 < d ∧
        ∀ x ∈ F, ∃ h : (∀ r : Fin m, a r + d * x r < N),
          c (fun r ↦ ⟨a r + d * x r, h r⟩) = i := by
  obtain ⟨N, hN, hbox⟩ := exists_fin_mono_homothetic_copy (κ := κ) m hF.toFinset
  refine ⟨N, hN, fun c ↦ ?_⟩
  obtain ⟨a, d, i, hd, hmono⟩ := hbox c
  exact ⟨a, d, i, hd, fun x hx ↦ hmono x (hF.mem_toFinset.mpr hx)⟩

end GallaiWitt

end Combinatorics

/-! ### 4. Exact small van der Waerden numbers and separation witnesses -/

namespace Nat

section SmallValues

/-- Over an empty color palette `κ`, `Nat.multicolorVanDerWaerden k = 1` for every `k : κ → ℕ`. -/
theorem multicolorVanDerWaerden_of_isEmpty {κ : Type*} [IsEmpty κ] (k : κ → ℕ) :
    multicolorVanDerWaerden k = 1 := by
  apply le_antisymm
  · exact multicolorVanDerWaerden_le_iff.mpr fun c ↦ isEmptyElim (c 0)
  · by_contra! hlt
    have h0 : multicolorVanDerWaerden k ≤ 0 := by omega
    obtain ⟨i, _⟩ := multicolorVanDerWaerden_le_iff.mp h0 Fin.elim0
    exact isEmptyElim i

/-- For a finite color palette `κ`, `Nat.multicolorVanDerWaerden k = 0` if and only if some color
has target progression length `0`. -/
theorem multicolorVanDerWaerden_eq_zero_iff {κ : Type*} [Finite κ] {k : κ → ℕ} :
    multicolorVanDerWaerden k = 0 ↔ ∃ i : κ, k i = 0 := by
  rw [← Nat.le_zero, multicolorVanDerWaerden_le_iff]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ _ ↦ HasMonoArithProg.of_zero hi⟩
  obtain ⟨i, _, _, _, hu⟩ := h Fin.elim0
  refine ⟨i, ?_⟩
  by_contra hpos
  obtain ⟨hlt, _⟩ := hu 0 (Nat.pos_of_ne_zero hpos)
  exact Nat.not_lt_zero _ hlt

/-- Over a unique color palette `κ`, `Nat.multicolorVanDerWaerden k = k default`. -/
theorem multicolorVanDerWaerden_of_unique {κ : Type*} [Unique κ] (k : κ → ℕ) :
    multicolorVanDerWaerden k = k default := by
  apply le_antisymm
  · rw [multicolorVanDerWaerden_le_iff]
    rcases Nat.eq_zero_or_pos (k default) with hk0 | hkpos
    · exact fun _ ↦ HasMonoArithProg.of_zero hk0
    · exact fun _ ↦ ⟨default, 0, 1, Nat.zero_lt_one,
        fun u hu ↦ ⟨by simpa using hu, Subsingleton.elim _ _⟩⟩
  · rcases Nat.eq_zero_or_pos (k default) with hk0 | hkpos
    · omega
    · by_contra! hlt
      obtain ⟨i, a, d, hd, hu⟩ := isArithProgRamsey_multicolorVanDerWaerden k (fun _ ↦ default)
      obtain rfl : i = default := Subsingleton.elim i default
      obtain ⟨hbound, _⟩ := hu (k default - 1) (by omega)
      have hmul : k default - 1 ≤ (k default - 1) * d := Nat.le_mul_of_pos_right _ hd
      omega

/-- Exact evaluation `W(0, k) = 1` for `0` colors and every target length `k : ℕ`. -/
@[simp] theorem vanDerWaerden_zero_left (k : ℕ) : vanDerWaerden 0 k = 1 :=
  multicolorVanDerWaerden_of_isEmpty (fun _ : Fin 0 ↦ k)

/-- Exact evaluation `W(r, 0) = 0` whenever `1 ≤ r`. -/
theorem vanDerWaerden_zero_right {r : ℕ} (hr : 1 ≤ r) : vanDerWaerden r 0 = 0 :=
  multicolorVanDerWaerden_eq_zero_iff.mpr ⟨⟨0, hr⟩, rfl⟩

/-- Necessary and sufficient condition for `Nat.vanDerWaerden r 0 = 0`. -/
theorem vanDerWaerden_zero_right_iff {r : ℕ} : vanDerWaerden r 0 = 0 ↔ 1 ≤ r := by
  rw [vanDerWaerden_def, multicolorVanDerWaerden_eq_zero_iff]
  exact ⟨fun ⟨i, _⟩ ↦ Nat.pos_of_ne_zero (Fin.pos i).ne', fun hr ↦ ⟨⟨0, hr⟩, rfl⟩⟩

/-- Exact evaluation `W(r, 1) = 1` for every `r : ℕ` (generalizing `1 ≤ r` to include `r = 0`). -/
@[simp] theorem vanDerWaerden_one_right (r : ℕ) : vanDerWaerden r 1 = 1 := by
  apply le_antisymm
  · exact vanDerWaerden_le_iff.mpr fun _ ↦ HasMonoArithProg.of_one 0 le_rfl
  · by_contra! hlt
    have h0 : vanDerWaerden r 1 ≤ 0 := by omega
    obtain ⟨_, a, _, _, hu⟩ := vanDerWaerden_le_iff.mp h0 Fin.elim0
    obtain ⟨ha, _⟩ := hu 0 Nat.zero_lt_one
    omega

/-- Exact evaluation `W(1, k) = k` for `1` color and every target length `k : ℕ`. -/
@[simp] theorem vanDerWaerden_one_left (k : ℕ) : vanDerWaerden 1 k = k :=
  multicolorVanDerWaerden_of_unique (fun _ : Fin 1 ↦ k)

/-- Trivial lower bound `k ≤ W(r, k)` whenever `1 ≤ r`. -/
theorem le_vanDerWaerden {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : k ≤ vanDerWaerden r k := by
  calc
    k = vanDerWaerden 1 k := (vanDerWaerden_one_left k).symm
    _ ≤ vanDerWaerden r k := vanDerWaerden_mono_left le_rfl hr k

/-- The identity coloring on `Fin 2` avoids monochromatic `2`-term arithmetic progressions. -/
theorem not_isArithProgRamsey_two_two : ¬ IsArithProgRamsey 2 (fun _ : Fin 2 ↦ 2) := by
  rw [not_isArithProgRamsey_iff]
  refine ⟨id, ?_⟩
  rintro ⟨i, a, d, hd, hu⟩
  obtain ⟨h0, hc0⟩ := hu 0 (show 0 < 2 by omega)
  obtain ⟨h1, hc1⟩ := hu 1 (show 1 < 2 by omega)
  have heq : a + 0 * d = a + 1 * d := congrArg Fin.val (hc0.trans hc1.symm)
  omega

/-- Every `2`-coloring of `Fin 3` admits a monochromatic `2`-term arithmetic progression by
pigeonhole on `{0, 1, 2}`. -/
theorem isArithProgRamsey_three_two : IsArithProgRamsey 3 (fun _ : Fin 2 ↦ 2) := by
  intro c
  have hpair : ∀ (i : Fin 2) (a d : ℕ), 0 < d → (ha : a < 3) → (had : a + d < 3) →
      c ⟨a, ha⟩ = i → c ⟨a + d, had⟩ = i → HasMonoArithProg 3 (fun _ : Fin 2 ↦ 2) c := by
    intro i a d hd ha had h0 h1
    refine ⟨i, a, d, hd, fun u hu ↦ ?_⟩
    have hu2 : u < 2 := hu
    rcases u with _ | _ | u
    · exact ⟨by simpa using ha, by simpa using h0⟩
    · exact ⟨by simpa using had, by simpa using h1⟩
    · omega
  by_cases h01 : c 0 = c 1
  · exact hpair (c 0) 0 1 Nat.zero_lt_one (by omega) (by omega) rfl h01.symm
  · by_cases h12 : c 1 = c 2
    · exact hpair (c 1) 1 1 Nat.zero_lt_one (by omega) (by omega) rfl h12.symm
    · have h02 : c 0 = c 2 := by
        have hc0 := (c 0).isLt; have hc1 := (c 1).isLt; have hc2 := (c 2).isLt
        have h01' : (c 0).val ≠ (c 1).val := fun h ↦ h01 (Fin.ext h)
        have h12' : (c 1).val ≠ (c 2).val := fun h ↦ h12 (Fin.ext h)
        ext; omega
      exact hpair (c 0) 0 2 (by omega) (by omega) (by omega) rfl h02.symm

/-- Exact evaluation `W(2, 2) = 3`. -/
@[simp] theorem vanDerWaerden_two_two : vanDerWaerden 2 2 = 3 := by
  apply le_antisymm
  · exact vanDerWaerden_le_iff.mpr isArithProgRamsey_three_two
  · have hgt : 2 < vanDerWaerden 2 2 := lt_vanDerWaerden_iff.mpr not_isArithProgRamsey_two_two
    omega

/-- The explicit `2`-coloring `(0, 0, 1, 1, 0, 0, 1, 1)` on `Fin 8`, given by `x ↦ (x / 2) % 2`,
which avoids monochromatic `3`-term arithmetic progressions. -/
def twoThreeLowerColoring (x : Fin 8) : Fin 2 := ⟨(x.val / 2) % 2, Nat.mod_lt _ (by omega)⟩

/-- Definitional formula for `Nat.twoThreeLowerColoring`. -/
theorem twoThreeLowerColoring_def (x : Fin 8) :
    twoThreeLowerColoring x = ⟨(x.val / 2) % 2, Nat.mod_lt _ (by omega)⟩ := rfl

/-- Underlying natural-number color value of `Nat.twoThreeLowerColoring x`. -/
@[simp, grind =] theorem val_twoThreeLowerColoring (x : Fin 8) :
    (twoThreeLowerColoring x).val = (x.val / 2) % 2 := rfl

/-- `Nat.twoThreeLowerColoring` avoids monochromatic `3`-term arithmetic progressions in `Fin 8`. -/
theorem not_hasMonoArithProg_twoThreeLowerColoring :
    ¬ HasMonoArithProg 8 (fun _ : Fin 2 ↦ 3) twoThreeLowerColoring := by
  rintro ⟨i, a, d, hd, hu⟩
  obtain ⟨h0, hc0⟩ := hu 0 (show 0 < 3 by omega)
  obtain ⟨h1, hc1⟩ := hu 1 (show 1 < 3 by omega)
  obtain ⟨h2, hc2⟩ := hu 2 (show 2 < 3 by omega)
  have hv0 : (a / 2) % 2 = i.val := by simpa using congrArg Fin.val hc0
  have hv1 : ((a + d) / 2) % 2 = i.val := by simpa using congrArg Fin.val hc1
  have hv2 : ((a + 2 * d) / 2) % 2 = i.val := by simpa using congrArg Fin.val hc2
  have ha2d : a + 2 * d < 8 := h2
  omega

/-- `Fin 8` is not progression-Ramsey for `2` colors and `3`-term progressions (`W(2, 3) > 8`). -/
theorem not_isArithProgRamsey_eight_two_three :
    ¬ IsArithProgRamsey 8 (fun _ : Fin 2 ↦ 3) :=
  not_isArithProgRamsey_iff.mpr ⟨twoThreeLowerColoring, not_hasMonoArithProg_twoThreeLowerColoring⟩

private lemma hasMonoArithProg_nine_of_triple {c : Fin 9 → Fin 2} (i : Fin 2) (a d : ℕ)
    (hd : 0 < d := by omega) (ha : a < 9 := by omega) (had : a + d < 9 := by omega)
    (ha2d : a + 2 * d < 9 := by omega) (h0 : c ⟨a, ha⟩ = i) (h1 : c ⟨a + d, had⟩ = i)
    (h2 : c ⟨a + 2 * d, ha2d⟩ = i) : HasMonoArithProg 9 (fun _ : Fin 2 ↦ 3) c := by
  refine ⟨i, a, d, hd, fun u hu ↦ ?_⟩
  have hu3 : u < 3 := hu
  rcases u with _ | _ | _ | u
  · exact ⟨by simpa using ha, by simpa using h0⟩
  · exact ⟨by simpa using had, by simpa using h1⟩
  · exact ⟨by simpa using ha2d, by simpa using h2⟩
  · omega

private lemma hasMonoArithProg_nine_of_mid_asym {c : Fin 9 → Fin 2}
    (hc4 : c 4 = 0) (hc3 : c 3 = 0) (hc5 : c 5 = 1) :
    HasMonoArithProg 9 (fun _ : Fin 2 ↦ 3) c := by
  obtain hc2 | hc2 : c 2 = 0 ∨ c 2 = 1 := by omega
  · exact hasMonoArithProg_nine_of_triple 0 2 1 (h0 := hc2) (h1 := hc3) (h2 := hc4)
  · obtain hc1 | hc1 : c 1 = 0 ∨ c 1 = 1 := by omega
    · obtain hc7 | hc7 : c 7 = 0 ∨ c 7 = 1 := by omega
      · exact hasMonoArithProg_nine_of_triple 0 1 3 (h0 := hc1) (h1 := hc4) (h2 := hc7)
      · obtain hc6 | hc6 : c 6 = 0 ∨ c 6 = 1 := by omega
        · obtain hc8 | hc8 : c 8 = 0 ∨ c 8 = 1 := by omega
          · exact hasMonoArithProg_nine_of_triple 0 4 2 (h0 := hc4) (h1 := hc6) (h2 := hc8)
          · exact hasMonoArithProg_nine_of_triple 1 2 3 (h0 := hc2) (h1 := hc5) (h2 := hc8)
        · exact hasMonoArithProg_nine_of_triple 1 5 1 (h0 := hc5) (h1 := hc6) (h2 := hc7)
    · obtain hc0 | hc0 : c 0 = 0 ∨ c 0 = 1 := by omega
      · obtain hc8 | hc8 : c 8 = 0 ∨ c 8 = 1 := by omega
        · exact hasMonoArithProg_nine_of_triple 0 0 4 (h0 := hc0) (h1 := hc4) (h2 := hc8)
        · exact hasMonoArithProg_nine_of_triple 1 2 3 (h0 := hc2) (h1 := hc5) (h2 := hc8)
      · exact hasMonoArithProg_nine_of_triple 1 0 1 (h0 := hc0) (h1 := hc1) (h2 := hc2)

private lemma hasMonoArithProg_nine_of_mid_zero {c : Fin 9 → Fin 2} (hc4 : c 4 = 0) :
    HasMonoArithProg 9 (fun _ : Fin 2 ↦ 3) c := by
  rcases (by omega : c 3 = 0 ∨ c 3 = 1) with hc3 | hc3 <;>
    rcases (by omega : c 5 = 0 ∨ c 5 = 1) with hc5 | hc5
  · exact hasMonoArithProg_nine_of_triple 0 3 1 (h0 := hc3) (h1 := hc4) (h2 := hc5)
  · exact hasMonoArithProg_nine_of_mid_asym hc4 hc3 hc5
  · rw [← hasMonoArithProg_comp_rev_iff]
    exact hasMonoArithProg_nine_of_mid_asym (c := c ∘ Fin.rev) hc4 hc5 hc3
  · obtain hc1 | hc1 : c 1 = 0 ∨ c 1 = 1 := by omega
    · obtain hc7 | hc7 : c 7 = 0 ∨ c 7 = 1 := by omega
      · exact hasMonoArithProg_nine_of_triple 0 1 3 (h0 := hc1) (h1 := hc4) (h2 := hc7)
      · exact hasMonoArithProg_nine_of_triple 1 3 2 (h0 := hc3) (h1 := hc5) (h2 := hc7)
    · exact hasMonoArithProg_nine_of_triple 1 1 2 (h0 := hc1) (h1 := hc3) (h2 := hc5)

/-- Every `2`-coloring of `Fin 9` admits a monochromatic `3`-term arithmetic progression. -/
theorem isArithProgRamsey_nine_two_three : IsArithProgRamsey 9 (fun _ : Fin 2 ↦ 3) := by
  intro c
  obtain hc4 | hc4 : c 4 = 0 ∨ c 4 = 1 := by omega
  · exact hasMonoArithProg_nine_of_mid_zero hc4
  · let swap01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hswap4 : (swap01 ∘ c) 4 = 0 := by simp [swap01, hc4]
    exact (hasMonoArithProg_comp_equiv swap01).mp (hasMonoArithProg_nine_of_mid_zero hswap4)

/-- Exact evaluation `W(2, 3) = 9`. -/
@[simp] theorem vanDerWaerden_two_three : vanDerWaerden 2 3 = 9 := by
  apply le_antisymm
  · exact vanDerWaerden_le_iff.mpr isArithProgRamsey_nine_two_three
  · have hgt : 8 < vanDerWaerden 2 3 :=
      lt_vanDerWaerden_iff.mpr not_isArithProgRamsey_eight_two_three
    omega

/-- Nontrivial positive witness for `Nat.HasMonoArithProg` on `Fin 8 → Fin 2`: a surjective
`2`-coloring of `Fin 8` admitting a monochromatic `3`-term arithmetic progression. -/
theorem exists_surjective_hasMonoArithProg_eight_two_three :
    ∃ c : Fin 8 → Fin 2, Function.Surjective c ∧ HasMonoArithProg 8 (fun _ : Fin 2 ↦ 3) c := by
  let c : Fin 8 → Fin 2 := fun x ↦ if x.val < 3 then 0 else 1
  refine ⟨c, ?_, 0, 0, 1, Nat.zero_lt_one, fun u hu ↦ ?_⟩
  · rintro ⟨_ | _ | n, hn⟩
    · exact ⟨0, by simp [c]⟩
    · exact ⟨3, by simp [c]⟩
    · omega
  · have hu3 : u < 3 := hu
    exact ⟨by omega, by simp [c, hu3]⟩

/-- Nontrivial negative witness for `Nat.HasMonoArithProg` on `Fin 8 → Fin 2`: a surjective
`2`-coloring of `Fin 8` avoiding monochromatic `3`-term arithmetic progressions. -/
theorem exists_surjective_not_hasMonoArithProg_eight_two_three :
    ∃ c : Fin 8 → Fin 2, Function.Surjective c ∧ ¬ HasMonoArithProg 8 (fun _ : Fin 2 ↦ 3) c := by
  refine ⟨twoThreeLowerColoring, ?_, not_hasMonoArithProg_twoThreeLowerColoring⟩
  rintro ⟨_ | _ | n, hn⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · omega

/-- Nontrivial positive witness for `Nat.IsArithProgRamsey` on `Fin 2` at target length `3`. -/
theorem exists_isArithProgRamsey_two_three :
    ∃ N : ℕ, 2 ≤ N ∧ IsArithProgRamsey N (fun _ : Fin 2 ↦ 3) :=
  ⟨9, by omega, isArithProgRamsey_nine_two_three⟩

/-- Nontrivial negative witness for `Nat.IsArithProgRamsey` on `Fin 2` at target length `3`. -/
theorem exists_not_isArithProgRamsey_two_three :
    ∃ N : ℕ, 2 ≤ N ∧ ¬ IsArithProgRamsey N (fun _ : Fin 2 ↦ 3) :=
  ⟨8, by omega, not_isArithProgRamsey_eight_two_three⟩

end SmallValues

end Nat
