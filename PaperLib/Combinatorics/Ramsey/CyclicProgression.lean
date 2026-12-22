module

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Chvátal's Four-Term Threshold and Cyclic van der Waerden Numbers

This module extends `PaperLib.Combinatorics.Ramsey.VanDerWaerden` with Chvátal's exact
evaluation `W(2, 4) = 35` and the Burkert--Johnson theory of cyclic van der Waerden numbers on
`ZMod M`:

1. **Chvátal's four-term van der Waerden theorem (`W(2, 4) = 35`)**: We construct the period-`11`
   quadratic-residue lower-bound coloring `Nat.twoFourLowerColoring` on `Fin 34`, prove it avoids
   monochromatic `4`-term arithmetic progressions (`Nat.not_isArithProgRamsey_thirtyFour_two_four`),
   establish the upper bound on `Fin 35` via color-swap symmetry, `Fin.rev` reflection, and
   unit-propagation (`Nat.isArithProgRamsey_thirtyFive_two_four`), and conclude
   `Nat.vanDerWaerden_two_four`.
2. **Nondegenerate cyclic progressions in `ZMod M`**: We define injective `k`-term progressions
   `ZMod.IsNondegArithProg`, monochromatic cyclic progressions `ZMod.HasMonoNondegArithProg`, and
   the cyclic progression-Ramsey predicate `ZMod.IsCyclicArithProgRamsey`, with `_def`/`_iff`
   APIs, order-reversal and translation symmetries, prime-modulus characterization for `k = 4`, and
   the pigeonhole obstruction `ZMod.not_isCyclicArithProgRamsey_of_lt`.
3. **Interval-to-cycle reduction and cyclic van der Waerden numbers**: Lifting `[N]` progressions
   into `ZMod M` for `N ≤ M` (`Nat.IsArithProgRamsey.isCyclicArithProgRamsey`), we define
   `Nat.multicolorCyclicVanDerWaerden` and `Nat.cyclicVanDerWaerden`, prove finiteness, attainment,
   threshold equivalence (`Nat.multicolorCyclicVanDerWaerden_le_iff`,
   `Nat.cyclicVanDerWaerden_le_iff_of_two_le`), monotonicity, and the universal interval bound
   `Nat.cyclicVanDerWaerden_le_vanDerWaerden`.
4. **Exact small evaluations and double oscillation at `k = 3`**: We evaluate degenerate regimes,
   `Nat.cyclicVanDerWaerden_two_two` (`W_c(2, 2) = 3`), the oscillation witnesses at `k = 3` across
   `M = 5, 6, 7, 8` (`ZMod.isCyclicArithProgRamsey_five_two_three`,
   `ZMod.not_isCyclicArithProgRamsey_six_two_three`,
   `ZMod.isCyclicArithProgRamsey_seven_two_three`,
   `ZMod.not_isCyclicArithProgRamsey_eight_two_three`), and `Nat.cyclicVanDerWaerden_two_three`
   (`W_c(2, 3) = 9`).

## Main declarations

- `Nat.twoFourLowerColoring`, `Nat.not_hasMonoArithProg_twoFourLowerColoring`,
  `Nat.not_isArithProgRamsey_thirtyFour_two_four`, `Nat.isArithProgRamsey_thirtyFive_two_four`,
  `Nat.vanDerWaerden_two_four`: Chvátal's exact theorem `W(2, 4) = 35`.
- `ZMod.IsNondegArithProg`, `ZMod.IsNondegArithProg.ne_zero`, `ZMod.isNondegArithProg_neg_right`,
  `ZMod.isNondegArithProg_four_iff_ne_zero`, `ZMod.HasMonoNondegArithProg`,
  `ZMod.IsCyclicArithProgRamsey`, `ZMod.not_isCyclicArithProgRamsey_of_lt`: nondegenerate cyclic
  arithmetic progressions and Ramsey predicates on `ZMod M`.
- `Nat.IsArithProgRamsey.isCyclicArithProgRamsey`, `Nat.multicolorCyclicVanDerWaerden`,
  `Nat.cyclicVanDerWaerden`, `Nat.exists_forall_ge_isCyclicArithProgRamsey`,
  `Nat.multicolorCyclicVanDerWaerden_le_iff`, `Nat.cyclicVanDerWaerden_le_iff_of_two_le`,
  `Nat.multicolorCyclicVanDerWaerden_le_multicolorVanDerWaerden`,
  `Nat.cyclicVanDerWaerden_le_vanDerWaerden`: interval-to-cycle reduction, threshold theory, and
  monotonicity.
- `Nat.cyclicVanDerWaerden_zero_left`, `Nat.cyclicVanDerWaerden_zero_right`,
  `Nat.cyclicVanDerWaerden_one_right`, `Nat.cyclicVanDerWaerden_one_left`,
  `Nat.cyclicVanDerWaerden_two_two`, `ZMod.isCyclicArithProgRamsey_five_two_three`,
  `ZMod.not_isCyclicArithProgRamsey_six_two_three`,
  `ZMod.isCyclicArithProgRamsey_seven_two_three`,
  `ZMod.not_isCyclicArithProgRamsey_eight_two_three`, `Nat.cyclicVanDerWaerden_two_three`: small
  exact evaluations and non-monotonic oscillation witnesses.

## References

* Keane Maverick, *Monochromatic 4-AP avoidance in 2-colorings of Z/pZ for primes p >= 5 and a
  computation of W_c(4,2)*, arXiv:2509.14595 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Chvátal's four-term van der Waerden threshold W(2, 4) = 35 -/

namespace Nat

section ChvatalTwoFour

/-- Explicit `2`-coloring of `Fin 34` avoiding monochromatic `4`-term arithmetic progressions:
`1` at `33` and at nonzero quadratic residues modulo `11` (`{1, 3, 4, 5, 9}`), and `0` elsewhere,
matching the period-`11` pattern `01011100010` repeated thrice with final bit `1`. -/
def twoFourLowerColoring (x : Fin 34) : Fin 2 :=
  ⟨if x.val = 33 ∨ x.val % 11 = 1 ∨ x.val % 11 = 3 ∨ x.val % 11 = 4 ∨
      x.val % 11 = 5 ∨ x.val % 11 = 9 then 1 else 0,
    by split_ifs <;> omega⟩

/-- Definitional formula for `Nat.twoFourLowerColoring`. -/
theorem twoFourLowerColoring_def (x : Fin 34) :
    twoFourLowerColoring x =
      ⟨if x.val = 33 ∨ x.val % 11 = 1 ∨ x.val % 11 = 3 ∨ x.val % 11 = 4 ∨
          x.val % 11 = 5 ∨ x.val % 11 = 9 then 1 else 0,
        by split_ifs <;> omega⟩ := rfl

/-- Underlying natural-number color value of `Nat.twoFourLowerColoring x`. -/
@[simp, grind =] theorem val_twoFourLowerColoring (x : Fin 34) :
    (twoFourLowerColoring x).val =
      if x.val = 33 ∨ x.val % 11 = 1 ∨ x.val % 11 = 3 ∨ x.val % 11 = 4 ∨
          x.val % 11 = 5 ∨ x.val % 11 = 9 then 1 else 0 := rfl

private def twoFourPattern (y : ZMod 11) : Fin 2 :=
  ⟨if y.val = 1 ∨ y.val = 3 ∨ y.val = 4 ∨ y.val = 5 ∨ y.val = 9 then 1 else 0,
    by split_ifs <;> omega⟩

private lemma twoFourLowerColoring_eq_pattern {x : Fin 34} (hx : x.val < 33) :
    twoFourLowerColoring x = twoFourPattern (x.val : ZMod 11) := by
  ext
  have hne : x.val ≠ 33 := by omega
  simp [twoFourPattern, ZMod.val_natCast, hne]

private lemma twoFourPattern_no_fourAP :
    ∀ u v : ZMod 11, v ≠ 0 →
      ¬ (twoFourPattern u = twoFourPattern (u + v) ∧
        twoFourPattern (u + v) = twoFourPattern (u + 2 * v) ∧
        twoFourPattern (u + 2 * v) = twoFourPattern (u + 3 * v)) := by decide

private lemma twoFourLowerColoring_end_ne :
    ∀ d0 : Fin 11, 0 < d0.val →
      twoFourLowerColoring ⟨33 - 3 * d0.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)⟩ ≠
        twoFourLowerColoring ⟨33 -
            2 * d0.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)⟩ := by
  decide

/-- `Nat.twoFourLowerColoring` avoids monochromatic `4`-term arithmetic progressions in `Fin 34`. -/
theorem not_hasMonoArithProg_twoFourLowerColoring :
    ¬ HasMonoArithProg 34 (fun _ : Fin 2 ↦ 4) twoFourLowerColoring := by
  rw [hasMonoArithProg_iff]
  rintro ⟨i, a, d, hd, hu⟩
  obtain ⟨ha, hc0⟩ := hu 0 (by omega)
  obtain ⟨had, hc1⟩ := hu 1 (by omega)
  obtain ⟨ha2d, hc2⟩ := hu 2 (by omega)
  obtain ⟨ha3d, hc3⟩ := hu 3 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at ha hc0
  simp only [Nat.one_mul] at had hc1
  have hd11 : d ≤ 11 := by omega
  rcases eq_or_lt_of_le hd11 with rfl | hd10
  · obtain rfl : a = 0 := by omega
    have h0 : twoFourLowerColoring 0 = 0 := by decide
    have h33 : twoFourLowerColoring 33 = 1 := by decide
    have h0eq : twoFourLowerColoring ⟨0, ha⟩ = 0 := h0
    have h33eq : twoFourLowerColoring ⟨0 + 3 * 11, ha3d⟩ = 1 := h33
    exact absurd (h0eq.symm.trans (hc0.trans hc3.symm) |>.trans h33eq) (by decide)
  · by_cases hlt33 : a + 3 * d < 33
    · have hv : (d : ZMod 11) ≠ 0 := by
        intro hzero
        have hdvd : 11 ∣ d := (CharP.cast_eq_zero_iff (ZMod 11) 11 d).mp hzero
        have : 11 ≤ d := Nat.le_of_dvd hd hdvd
        omega
      have hlt0 : a < 33 := by omega
      have hlt1 : a + d < 33 := by omega
      have hlt2 : a + 2 * d < 33 := by omega
      have hc0' : twoFourPattern (a : ZMod 11) = i :=
        (twoFourLowerColoring_eq_pattern (x := ⟨a, ha⟩) hlt0).symm.trans hc0
      have hc1' : twoFourPattern ((a + d : ℕ) : ZMod 11) = i :=
        (twoFourLowerColoring_eq_pattern (x := ⟨a + d, had⟩) hlt1).symm.trans hc1
      have hc2' : twoFourPattern ((a + 2 * d : ℕ) : ZMod 11) = i :=
        (twoFourLowerColoring_eq_pattern (x := ⟨a + 2 * d, ha2d⟩) hlt2).symm.trans hc2
      have hc3' : twoFourPattern ((a + 3 * d : ℕ) : ZMod 11) = i :=
        (twoFourLowerColoring_eq_pattern (x := ⟨a + 3 * d, ha3d⟩) hlt33).symm.trans hc3
      have h01 : twoFourPattern (a : ZMod 11) = twoFourPattern ((a : ZMod 11) + d) := by
        simpa [Nat.cast_add] using hc0'.trans hc1'.symm
      have h12 : twoFourPattern ((a : ZMod 11) + d) =
          twoFourPattern ((a : ZMod 11) + 2 * d) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc1'.trans hc2'.symm
      have h23 : twoFourPattern ((a : ZMod 11) + 2 * d) =
          twoFourPattern ((a : ZMod 11) + 3 * d) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc2'.trans hc3'.symm
      exact twoFourPattern_no_fourAP (a : ZMod 11) (d : ZMod 11) hv ⟨h01, h12, h23⟩
    · have heq33 : a + 3 * d = 33 := by omega
      have hfin0 : (⟨a, ha⟩ : Fin 34) =
          ⟨33 - 3 * (⟨d, by omega⟩ : Fin 11).val,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)⟩ := by ext; simp; omega
      have hfin1 : (⟨a + d, had⟩ : Fin 34) =
          ⟨33 - 2 * (⟨d, by omega⟩ : Fin 11).val,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)⟩ := by ext; simp; omega
      exact twoFourLowerColoring_end_ne ⟨d, by omega⟩ hd
        (by simpa [← hfin0, ← hfin1] using hc0.trans hc1.symm)

/-- `Fin 34` is not progression-Ramsey for `2` colors and `4`-term progressions (`W(2, 4) > 34`). -/
theorem not_isArithProgRamsey_thirtyFour_two_four :
    ¬ IsArithProgRamsey 34 (fun _ : Fin 2 ↦ 4) :=
  not_isArithProgRamsey_iff.mpr
    ⟨twoFourLowerColoring, not_hasMonoArithProg_twoFourLowerColoring⟩

private lemma hasMonoArithProg_thirtyFive_of_quad {c : Fin 35 → Fin 2} (i : Fin 2) (a d : ℕ)
    (h0 : c (Fin.ofNat 35 a) = i) (h1 : c (Fin.ofNat 35 (a + d)) = i)
    (h2 : c (Fin.ofNat 35 (a + 2 * d)) = i) (h3 : c (Fin.ofNat 35 (a + 3 * d)) = i)
    (hd : 0 < d := by omega) (ha3d : a + 3 * d < 35 := by omega) :
    HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c := by
  refine hasMonoArithProg_iff.mpr ⟨i, a, d, hd, fun u hu ↦ ?_⟩
  have hcast : ∀ k : ℕ, k < 35 → ∀ hk : k < 35, (⟨k, hk⟩ : Fin 35) = Fin.ofNat 35 k := by
    intro k hk _; ext; exact (Nat.mod_eq_of_lt hk).symm
  have hu4 : u < 4 := hu
  rcases u with _ | _ | _ | _ | u
  · exact ⟨by omega, by simpa [hcast a (by omega)] using h0⟩
  · exact ⟨by omega, by simpa [hcast (a + d) (by omega)] using h1⟩
  · exact ⟨by omega, by simpa [hcast (a + 2 * d) (by omega)] using h2⟩
  · exact ⟨by omega, by simpa [hcast (a + 3 * d) (by omega)] using h3⟩
  · omega

private lemma cq {c : Fin 35 → Fin 2} (h : ¬ HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c)
    (i : Fin 2) (a d : ℕ) (h0 : c (Fin.ofNat 35 a) = i) (h1 : c (Fin.ofNat 35 (a + d)) = i)
    (h2 : c (Fin.ofNat 35 (a + 2 * d)) = i) (h3 : c (Fin.ofNat 35 (a + 3 * d)) = i)
    (hd : 0 < d := by omega) (ha3d : a + 3 * d < 35 := by omega) : False :=
  h (hasMonoArithProg_thirtyFive_of_quad i a d h0 h1 h2 h3 hd ha3d)

private lemma f0 {c : Fin 35 → Fin 2} (h : ¬ HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c)
    (i j : Fin 2) (a d : ℕ) (h1 : c (Fin.ofNat 35 (a + d)) = i)
    (h2 : c (Fin.ofNat 35 (a + 2 * d)) = i) (h3 : c (Fin.ofNat 35 (a + 3 * d)) = i)
    (hd : 0 < d := by omega) (ha3d : a + 3 * d < 35 := by omega) (hij : i.val ≠ j.val := by omega) :
    c (Fin.ofNat 35 a) = j := by
  by_contra hne
  exact cq h i a d (by have := i.isLt; have := j.isLt; have :=
      (c (Fin.ofNat 35 a)).isLt; ext; omega)
    h1 h2 h3 hd ha3d

private lemma f1 {c : Fin 35 → Fin 2} (h : ¬ HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c)
    (i j : Fin 2) (a d : ℕ) (h0 : c (Fin.ofNat 35 a) = i)
    (h2 : c (Fin.ofNat 35 (a + 2 * d)) = i) (h3 : c (Fin.ofNat 35 (a + 3 * d)) = i)
    (hd : 0 < d := by omega) (ha3d : a + 3 * d < 35 := by omega) (hij : i.val ≠ j.val := by omega) :
    c (Fin.ofNat 35 (a + d)) = j := by
  by_contra hne
  exact cq h i a d h0
    (by have := i.isLt; have := j.isLt; have := (c (Fin.ofNat 35 (a + d))).isLt; ext; omega)
    h2 h3 hd ha3d

private lemma f2 {c : Fin 35 → Fin 2} (h : ¬ HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c)
    (i j : Fin 2) (a d : ℕ) (h0 : c (Fin.ofNat 35 a) = i)
    (h1 : c (Fin.ofNat 35 (a + d)) = i) (h3 : c (Fin.ofNat 35 (a + 3 * d)) = i)
    (hd : 0 < d := by omega) (ha3d : a + 3 * d < 35 := by omega) (hij : i.val ≠ j.val := by omega) :
    c (Fin.ofNat 35 (a + 2 * d)) = j := by
  by_contra hne
  exact cq h i a d h0 h1
    (by have := i.isLt; have := j.isLt; have := (c (Fin.ofNat 35 (a + 2 * d))).isLt; ext; omega)
    h3 hd ha3d

private lemma f3 {c : Fin 35 → Fin 2} (h : ¬ HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c)
    (i j : Fin 2) (a d : ℕ) (h0 : c (Fin.ofNat 35 a) = i)
    (h1 : c (Fin.ofNat 35 (a + d)) = i) (h2 : c (Fin.ofNat 35 (a + 2 * d)) = i)
    (hd : 0 < d := by omega) (ha3d : a + 3 * d < 35 := by omega) (hij : i.val ≠ j.val := by omega) :
    c (Fin.ofNat 35 (a + 3 * d)) = j := by
  by_contra hne
  exact cq h i a d h0 h1 h2
    (by have := i.isLt; have := j.isLt; have := (c (Fin.ofNat 35 (a + 3 * d))).isLt; ext; omega)
    hd ha3d

private lemma not_avoid_zero_zero {c : Fin 35 → Fin 2}
    (h : ¬ HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c)
    (h17 : c 17 = 0) (h16 : c 16 = 0) (h18 : c 18 = 0) : False := by
  have h15 := f0 h 0 1 15 1 h16 h17 h18; have h19 := f3 h 0 1 16 1 h16 h17 h18
  rcases (by omega : c 23 = 0 ∨ c 23 = 1) with h23 | h23
  · rcases (by omega : c 11 = 0 ∨ c 11 = 1) with h11 | h11
    · have h5 := f0 h 0 1 5 6 h11 h17 h23; have h29 := f3 h 0 1 11 6 h11 h17 h23
      rcases (by omega : c 8 = 0 ∨ c 8 = 1) with h8 | h8
      · have h14 := f2 h 0 1 8 3 h8 h11 h17; have h13 := f1 h 0 1 8 5 h8 h18 h23
        have h21 := f2 h 1 0 5 8 h5 h13 h29; have h12 := f0 h 1 0 12 1 h13 h14 h15
        have h24 := f2 h 1 0 14 5 h14 h19 h29; have h6 := f0 h 0 1 6 5 h11 h16 h21
        have h20 := f3 h 0 1 8 4 h8 h12 h16; have h27 := f3 h 0 1 18 3 h18 h21 h24
        exact cq h 1 6 7 h6 h13 h20 h27
      · have h22 := f2 h 1 0 8 7 h8 h15 h29; have h20 := f2 h 0 1 16 2 h16 h18 h22
        have h10 := f1 h 1 0 5 5 h5 h15 h20; have h4 := f0 h 0 1 4 6 h10 h16 h22
        have h14 := f1 h 0 1 10 4 h10 h18 h22; have h2 := f0 h 1 0 2 6 h8 h14 h20
        have h9 := f1 h 1 0 4 5 h4 h14 h19; exact cq h 0 2 7 h2 h9 h16 h23
    · have h7 := f0 h 1 0 7 4 h11 h15 h19
      rcases (by omega : c 9 = 0 ∨ c 9 = 1) with h9 | h9
      · have h2 := f0 h 0 1 2 7 h9 h16 h23; have h30 := f3 h 0 1 9 7 h9 h16 h23
        rcases (by omega : c 3 = 0 ∨ c 3 = 1) with h3 | h3
        · have h5 := f1 h 0 1 3 2 h3 h7 h9; have h8 := f2 h 1 0 2 3 h2 h5 h11
          have h13 := f2 h 0 1 3 5 h3 h8 h18; have h10 := f3 h 0 1 7 1 h7 h8 h9
          have h20 := f3 h 1 0 5 5 h5 h10 h15; have h12 := f2 h 1 0 10 1 h10 h11 h13
          exact cq h 0 8 4 h8 h12 h16 h20
        · have h27 := f3 h 1 0 3 8 h3 h11 h19; have h0 := f0 h 0 1 0 9 h9 h18 h27
          have h1 := f1 h 1 0 0 1 h0 h2 h3; have h25 := f3 h 0 1 1 8 h1 h9 h17
          have h20 := f1 h 1 0 15 5 h15 h25 h30; have h22 := f3 h 0 1 16 2 h16 h18 h20
          have h33 := f3 h 1 0 0 11 h0 h11 h22; have h28 := f3 h 1 0 19 3 h19 h22 h25
          exact cq h 0 18 5 h18 h23 h28 h33
      · have h13 := f2 h 1 0 9 2 h9 h11 h15; have h10 := f1 h 0 1 7 3 h7 h13 h16
        have h8 := f0 h 0 1 8 5 h13 h18 h23; exact cq h 1 8 1 h8 h9 h10 h11
  · have h11 := f0 h 1 0 11 4 h15 h19 h23; have h27 := f3 h 1 0 15 4 h15 h19 h23
    rcases (by omega : c 21 = 0 ∨ c 21 = 1) with h21 | h21
    · have h26 := f3 h 0 1 11 5 h11 h16 h21; have h24 := f2 h 0 1 18 3 h18 h21 h27
      have h25 := f2 h 1 0 23 1 h23 h24 h26; have h32 := f3 h 0 1 11 7 h11 h18 h25
      have h29 := f3 h 0 1 17 4 h17 h21 h25; exact cq h 1 23 3 h23 h26 h29 h32
    · have h25 := f3 h 1 0 19 2 h19 h21 h23; have h4 := f0 h 0 1 4 7 h11 h18 h25
      have h32 := f3 h 0 1 11 7 h11 h18 h25
      rcases (by omega : c 14 = 0 ∨ c 14 = 1) with h14 | h14
      · have h8 := f0 h 0 1 8 3 h11 h14 h17; have h20 := f3 h 0 1 11 3 h11 h14 h17
        have h12 := f0 h 0 1 12 2 h14 h16 h18; have h0 := f0 h 1 0 0 4 h4 h8 h12
        have h22 := f3 h 1 0 19 1 h19 h20 h21; have h33 := f3 h 0 1 0 11 h0 h11 h22
        have h26 := f3 h 0 1 14 4 h14 h18 h22; exact cq h 1 12 7 h12 h19 h26 h33
      · have h9 := f1 h 1 0 4 5 h4 h14 h19; have h5 := f0 h 1 0 5 9 h14 h23 h32
        have h0 := f0 h 0 1 0 9 h9 h18 h27; have h7 := f1 h 0 1 5 2 h5 h9 h11
        exact cq h 1 0 7 h0 h7 h14 h21

private lemma not_avoid_zero_one_zero {c : Fin 35 → Fin 2}
    (h : ¬ HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c)
    (h17 : c 17 = 0) (h16 : c 16 = 0) (h18 : c 18 = 1) (h15 : c 15 = 0) : False := by
  have h14 := f0 h 0 1 14 1 h15 h16 h17
  rcases (by omega : c 22 = 0 ∨ c 22 = 1) with h22 | h22
  · rcases (by omega : c 10 = 0 ∨ c 10 = 1) with h10 | h10
    · have h4 := f0 h 0 1 4 6 h10 h16 h22; have h28 := f3 h 0 1 10 6 h10 h16 h22
      rcases (by omega : c 7 = 0 ∨ c 7 = 1) with h7 | h7
      · have h13 := f2 h 0 1 7 3 h7 h10 h16; have h12 := f1 h 0 1 7 5 h7 h17 h22
        have h20 := f2 h 1 0 4 8 h4 h12 h28; have h11 := f0 h 1 0 11 1 h12 h13 h14
        have h23 := f2 h 1 0 13 5 h13 h18 h28; have h5 := f0 h 0 1 5 5 h10 h15 h20
        have h19 := f3 h 0 1 7 4 h7 h11 h15; have h26 := f3 h 0 1 17 3 h17 h20 h23
        exact cq h 1 5 7 h5 h12 h19 h26
      · have h21 := f2 h 1 0 7 7 h7 h14 h28; have h19 := f2 h 0 1 15 2 h15 h17 h21
        have h9 := f1 h 1 0 4 5 h4 h14 h19; have h3 := f0 h 0 1 3 6 h9 h15 h21
        have h13 := f1 h 0 1 9 4 h9 h17 h21; have h1 := f0 h 1 0 1 6 h7 h13 h19
        have h8 := f1 h 1 0 3 5 h3 h13 h18; exact cq h 0 1 7 h1 h8 h15 h22
    · have h6 := f0 h 1 0 6 4 h10 h14 h18
      rcases (by omega : c 8 = 0 ∨ c 8 = 1) with h8 | h8
      · have h1 := f0 h 0 1 1 7 h8 h15 h22; have h29 := f3 h 0 1 8 7 h8 h15 h22
        rcases (by omega : c 19 = 0 ∨ c 19 = 1) with h19 | h19
        · have h13 := f0 h 0 1 13 2 h15 h17 h19; have h21 := f3 h 0 1 15 2 h15 h17 h19
          have h25 := f3 h 0 1 16 3 h16 h19 h22; have h5 := f0 h 1 0 5 8 h13 h21 h29
          have h33 := f3 h 1 0 21 4 h21 h25 h29; have h7 := f2 h 0 1 5 1 h5 h6 h8
          have h24 := f2 h 0 1 6 9 h6 h15 h33; have h0 := f0 h 1 0 0 7 h7 h14 h21
          have h4 := f1 h 1 0 1 3 h1 h7 h10; have h28 := f3 h 1 0 7 7 h7 h14 h21
          have h27 := f3 h 1 0 18 3 h18 h21 h24; have h12 := f3 h 0 1 0 4 h0 h4 h8
          have h23 := f2 h 0 1 15 4 h15 h19 h27; have h34 := f3 h 0 1 16 6 h16 h22 h28
          exact cq h 1 1 11 h1 h12 h23 h34
        · have h28 := f3 h 1 0 1 9 h1 h10 h19; have h24 := f2 h 1 0 14 5 h14 h19 h29
          have h34 := f3 h 0 1 16 6 h16 h22 h28; have h26 := f2 h 0 1 22 2 h22 h24 h28
          exact cq h 1 10 8 h10 h18 h26 h34
      · have h12 := f2 h 1 0 8 2 h8 h10 h14; have h9 := f1 h 0 1 6 3 h6 h12 h15
        have h7 := f0 h 0 1 7 5 h12 h17 h22; exact cq h 1 7 1 h7 h8 h9 h10
  · have h10 := f0 h 1 0 10 4 h14 h18 h22; have h26 := f3 h 1 0 14 4 h14 h18 h22
    rcases (by omega : c 20 = 0 ∨ c 20 = 1) with h20 | h20
    · have h25 := f3 h 0 1 10 5 h10 h15 h20; have h23 := f2 h 0 1 17 3 h17 h20 h26
      have h24 := f2 h 1 0 22 1 h22 h23 h25; have h31 := f3 h 0 1 10 7 h10 h17 h24
      have h28 := f3 h 0 1 16 4 h16 h20 h24; exact cq h 1 22 3 h22 h25 h28 h31
    · have h24 := f3 h 1 0 18 2 h18 h20 h22; have h3 := f0 h 0 1 3 7 h10 h17 h24
      have h31 := f3 h 0 1 10 7 h10 h17 h24
      rcases (by omega : c 13 = 0 ∨ c 13 = 1) with h13 | h13
      · have h7 := f0 h 0 1 7 3 h10 h13 h16; have h19 := f3 h 0 1 10 3 h10 h13 h16
        have h11 := f0 h 0 1 11 2 h13 h15 h17; have h27 := f3 h 1 0 3 8 h3 h11 h19
        have h21 := f3 h 1 0 18 1 h18 h19 h20; have h9 := f0 h 0 1 9 4 h13 h17 h21
        have h33 := f3 h 0 1 15 6 h15 h21 h27; have h0 := f0 h 1 0 0 11 h11 h22 h33
        have h5 := f1 h 1 0 3 2 h3 h7 h9; exact cq h 0 0 5 h0 h5 h10 h15
      · have h8 := f1 h 1 0 3 5 h3 h13 h18; have h4 := f0 h 1 0 4 9 h13 h22 h31
        have h0 := f0 h 0 1 0 8 h8 h16 h24; have h6 := f1 h 0 1 4 2 h4 h8 h10
        have h12 := f2 h 0 1 4 4 h4 h8 h16; exact cq h 1 0 6 h0 h6 h12 h18

private lemma not_avoid_zero_one_one {c : Fin 35 → Fin 2}
    (h : ¬ HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c)
    (h17 : c 17 = 0) (h16 : c 16 = 0) (h18 : c 18 = 1) (h15 : c 15 = 1) : False := by
  rcases (by omega : c 12 = 0 ∨ c 12 = 1) with h12 | h12
  · rcases (by omega : c 24 = 0 ∨ c 24 = 1) with h24 | h24
    · have h20 := f2 h 0 1 12 4 h12 h16 h24
      rcases (by omega : c 10 = 0 ∨ c 10 = 1) with h10 | h10
      · have h3 := f0 h 0 1 3 7 h10 h17 h24; have h14 := f2 h 0 1 10 2 h10 h12 h16
        have h31 := f3 h 0 1 10 7 h10 h17 h24
        rcases (by omega : c 2 = 0 ∨ c 2 = 1) with h2 | h2
        · have h7 := f1 h 0 1 2 5 h2 h12 h17; have h11 := f2 h 1 0 3 4 h3 h7 h15
          have h23 := f2 h 1 0 7 8 h7 h15 h31; have h9 := f1 h 0 1 2 7 h2 h16 h23
          have h5 := f0 h 0 1 5 6 h11 h17 h23; exact cq h 1 3 2 h3 h5 h7 h9
        · have h8 := f1 h 1 0 2 6 h2 h14 h20; have h0 := f0 h 0 1 0 8 h8 h16 h24
          have h4 := f0 h 0 1 4 4 h8 h12 h16; have h6 := f0 h 0 1 6 2 h8 h10 h12
          exact cq h 1 0 2 h0 h2 h4 h6
      · have h5 := f0 h 1 0 5 5 h10 h15 h20; have h25 := f3 h 1 0 10 5 h10 h15 h20
        rcases (by omega : c 26 = 0 ∨ c 26 = 1) with h26 | h26
        · have h19 := f2 h 0 1 5 7 h5 h12 h26; have h23 := f0 h 0 1 23 1 h24 h25 h26
          have h27 := f3 h 0 1 24 1 h24 h25 h26; exact cq h 1 15 4 h15 h19 h23 h27
        · have h2 := f0 h 1 0 2 8 h10 h18 h26; have h34 := f3 h 1 0 10 8 h10 h18 h26
          have h7 := f1 h 0 1 2 5 h2 h12 h17
          rcases (by omega : c 1 = 0 ∨ c 1 = 1) with h1 | h1
          · have h9 := f1 h 0 1 1 8 h1 h17 h25; have h23 := f2 h 0 1 1 11 h1 h12 h34
            have h8 := f1 h 1 0 7 1 h7 h9 h10; have h31 := f3 h 1 0 7 8 h7 h15 h23
            have h29 := f3 h 1 0 20 3 h20 h23 h26; have h0 := f0 h 0 1 0 8 h8 h16 h24
            have h27 := f1 h 0 1 25 2 h25 h29 h31; exact cq h 1 0 9 h0 h9 h18 h27
          · have h4 := f1 h 1 0 1 3 h1 h7 h10; have h8 := f1 h 0 1 4 4 h4 h12 h16
            have h14 := f1 h 0 1 4 10 h4 h24 h34; exact cq h 1 8 6 h8 h14 h20 h26
    · have h21 := f2 h 1 0 15 3 h15 h18 h24
      rcases (by omega : c 22 = 0 ∨ c 22 = 1) with h22 | h22
      · have h7 := f0 h 0 1 7 5 h12 h17 h22; have h27 := f3 h 0 1 12 5 h12 h17 h22
        rcases (by omega : c 11 = 0 ∨ c 11 = 1) with h11 | h11
        · have h6 := f0 h 0 1 6 5 h11 h16 h21; have h26 := f3 h 0 1 11 5 h11 h16 h21
          have h33 := f3 h 1 0 6 9 h6 h15 h24; have h25 := f1 h 1 0 24 1 h24 h26 h27
          have h0 := f0 h 0 1 0 11 h11 h22 h33; have h9 := f0 h 0 1 9 8 h17 h25 h33
          exact cq h 1 0 9 h0 h9 h18 h27
        · have h3 := f0 h 1 0 3 4 h7 h11 h15; have h19 := f3 h 1 0 7 4 h7 h11 h15
          have h30 := f3 h 0 1 3 9 h3 h12 h21; have h25 := f3 h 0 1 16 3 h16 h19 h22
          have h20 := f1 h 0 1 19 1 h19 h21 h22; exact cq h 1 15 5 h15 h20 h25 h30
      · have h20 := f1 h 1 0 18 2 h18 h22 h24; have h8 := f0 h 0 1 8 4 h12 h16 h20
        have h29 := f3 h 1 0 8 7 h8 h15 h22; have h25 := f2 h 0 1 17 4 h17 h21 h29
        have h23 := f1 h 1 0 22 1 h22 h24 h25; have h14 := f0 h 0 1 14 3 h17 h20 h23
        have h26 := f3 h 0 1 17 3 h17 h20 h23; exact cq h 1 14 4 h14 h18 h22 h26
  · have h9 := f0 h 1 0 9 3 h12 h15 h18; have h21 := f3 h 1 0 12 3 h12 h15 h18
    have h13 := f1 h 0 1 9 4 h9 h17 h21; have h14 := f2 h 1 0 12 1 h12 h13 h15
    rcases (by omega : c 8 = 0 ∨ c 8 = 1) with h8 | h8
    · have h11 := f1 h 0 1 8 3 h8 h14 h17; have h10 := f0 h 1 0 10 1 h11 h12 h13
      have h7 := f0 h 0 1 7 1 h8 h9 h10; have h3 := f0 h 1 0 3 4 h7 h11 h15
      have h19 := f3 h 1 0 7 4 h7 h11 h15; have h24 := f3 h 0 1 3 7 h3 h10 h17
      have h4 := f0 h 0 1 4 5 h9 h14 h19; have h25 := f3 h 1 0 4 7 h4 h11 h18
      have h6 := f0 h 1 0 6 6 h12 h18 h24; have h30 := f3 h 1 0 12 6 h12 h18 h24
      have h0 := f0 h 0 1 0 3 h3 h6 h9; have h22 := f2 h 0 1 6 8 h6 h14 h30
      have h33 := f3 h 0 1 9 8 h9 h17 h25; exact cq h 1 0 11 h0 h11 h22 h33
    · have h23 := f3 h 1 0 8 5 h8 h13 h18; have h30 := f3 h 0 1 9 7 h9 h16 h23
      have h20 := f2 h 0 1 14 3 h14 h17 h23; have h24 := f2 h 1 0 12 6 h12 h18 h30
      have h25 := f2 h 1 0 15 5 h15 h20 h30; have h1 := f0 h 0 1 1 8 h9 h17 h25
      have h22 := f1 h 0 1 21 1 h21 h23 h24; exact cq h 1 1 7 h1 h8 h15 h22

private lemma not_avoid_one_one_zero {c : Fin 35 → Fin 2}
    (h : ¬ HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c)
    (h17 : c 17 = 0) (h16 : c 16 = 1) (h18 : c 18 = 1) (h14 : c 14 = 0) : False := by
  rcases (by omega : c 11 = 0 ∨ c 11 = 1) with h11 | h11
  · have h8 := f0 h 0 1 8 3 h11 h14 h17; have h20 := f3 h 0 1 11 3 h11 h14 h17
    have h12 := f1 h 1 0 8 4 h8 h16 h20; have h22 := f3 h 1 0 16 2 h16 h18 h20
    have h13 := f2 h 0 1 11 1 h11 h12 h14; have h27 := f3 h 0 1 12 5 h12 h17 h22
    have h3 := f0 h 1 0 3 5 h8 h13 h18; have h6 := f0 h 1 0 6 7 h13 h20 h27
    have h23 := f3 h 1 0 8 5 h8 h13 h18; have h34 := f3 h 1 0 13 7 h13 h20 h27
    have h1 := f0 h 0 1 1 11 h12 h23 h34; have h9 := f2 h 0 1 3 3 h3 h6 h12
    have h5 := f0 h 0 1 5 6 h11 h17 h23; exact cq h 1 1 4 h1 h5 h9 h13
  · rcases (by omega : c 25 = 0 ∨ c 25 = 1) with h25 | h25
    · rcases (by omega : c 23 = 0 ∨ c 23 = 1) with h23 | h23
      · have h20 := f2 h 0 1 14 3 h14 h17 h23; have h22 := f3 h 1 0 16 2 h16 h18 h20
        have h24 := f2 h 0 1 22 1 h22 h23 h25; have h12 := f0 h 1 0 12 4 h16 h20 h24
        have h28 := f3 h 1 0 16 4 h16 h20 h24; have h7 := f0 h 0 1 7 5 h12 h17 h22
        have h27 := f3 h 0 1 12 5 h12 h17 h22; have h19 := f0 h 0 1 19 3 h22 h25 h28
        have h3 := f0 h 1 0 3 8 h11 h19 h27; have h15 := f2 h 1 0 7 4 h7 h11 h19
        have h21 := f3 h 1 0 18 1 h18 h19 h20; have h9 := f1 h 0 1 3 6 h3 h15 h21
        have h13 := f1 h 0 1 12 1 h12 h14 h15; exact cq h 1 7 2 h7 h9 h11 h13
      · rcases (by omega : c 21 = 0 ∨ c 21 = 1) with h21 | h21
        · have h13 := f0 h 0 1 13 4 h17 h21 h25; have h28 := f3 h 1 0 13 5 h13 h18 h23
          have h7 := f0 h 0 1 7 7 h14 h21 h28; have h9 := f1 h 1 0 7 2 h7 h11 h13
          have h1 := f0 h 0 1 1 8 h9 h17 h25; have h33 := f3 h 0 1 9 8 h9 h17 h25
          have h6 := f1 h 1 0 1 5 h1 h11 h16; have h19 := f3 h 1 0 1 6 h1 h7 h13
          have h3 := f0 h 1 0 3 10 h13 h23 h33; have h0 := f0 h 0 1 0 3 h3 h6 h9
          have h22 := f1 h 0 1 19 3 h19 h25 h28; exact cq h 1 0 11 h0 h11 h22 h33
        · have h6 := f0 h 1 0 6 5 h11 h16 h21; have h26 := f3 h 1 0 11 5 h11 h16 h21
          rcases (by omega : c 9 = 0 ∨ c 9 = 1) with h9 | h9
          · have h1 := f0 h 0 1 1 8 h9 h17 h25; have h33 := f3 h 0 1 9 8 h9 h17 h25
            have h31 := f3 h 1 0 1 10 h1 h11 h21; have h28 := f2 h 1 0 18 5 h18 h23 h33
            have h27 := f2 h 0 1 25 1 h25 h26 h28; have h34 := f3 h 0 1 25 3 h25 h28 h31
            have h12 := f1 h 1 0 1 11 h1 h23 h34; have h15 := f0 h 1 0 15 6 h21 h27 h33
            exact cq h 0 6 3 h6 h9 h12 h15
          · have h2 := f0 h 1 0 2 7 h9 h16 h23; have h30 := f3 h 1 0 9 7 h9 h16 h23
            have h10 := f2 h 0 1 2 4 h2 h6 h14; have h22 := f2 h 0 1 6 8 h6 h14 h30
            have h4 := f0 h 1 0 4 6 h10 h16 h22; have h8 := f0 h 1 0 8 1 h9 h10 h11
            exact cq h 0 2 2 h2 h4 h6 h8
    · have h4 := f0 h 1 0 4 7 h11 h18 h25; have h32 := f3 h 1 0 11 7 h11 h18 h25
      rcases (by omega : c 20 = 0 ∨ c 20 = 1) with h20 | h20
      · have h23 := f3 h 0 1 14 3 h14 h17 h20; have h26 := f2 h 0 1 14 6 h14 h20 h32
        have h24 := f1 h 1 0 23 1 h23 h25 h26; have h34 := f3 h 0 1 4 10 h4 h14 h24
        have h28 := f2 h 0 1 20 4 h20 h24 h32; have h7 := f0 h 1 0 7 9 h16 h25 h34
        have h10 := f0 h 1 0 10 8 h18 h26 h34; have h13 := f0 h 1 0 13 5 h18 h23 h28
        exact cq h 0 4 3 h4 h7 h10 h13
      · have h22 := f3 h 1 0 16 2 h16 h18 h20; have h27 := f2 h 0 1 17 5 h17 h22 h32
        rcases (by omega : c 7 = 0 ∨ c 7 = 1) with h7 | h7
        · have h12 := f1 h 0 1 7 5 h7 h17 h22; have h8 := f0 h 1 0 8 4 h12 h16 h20
          have h24 := f3 h 1 0 12 4 h12 h16 h20; have h34 := f3 h 0 1 4 10 h4 h14 h24
          have h13 := f0 h 1 0 13 7 h20 h27 h34; have h10 := f2 h 0 1 4 3 h4 h7 h13
          have h31 := f3 h 0 1 4 9 h4 h13 h22; have h15 := f1 h 1 0 10 5 h10 h20 h25
          have h29 := f2 h 1 0 25 2 h25 h27 h31; exact cq h 0 8 7 h8 h15 h22 h29
        · have h34 := f3 h 1 0 7 9 h7 h16 h25; have h24 := f2 h 0 1 4 10 h4 h14 h34
          have h12 := f0 h 1 0 12 4 h16 h20 h24; have h26 := f2 h 1 0 24 1 h24 h25 h27
          have h30 := f2 h 0 1 22 4 h22 h26 h34; have h15 := f0 h 1 0 15 5 h20 h25 h30
          have h33 := f3 h 1 0 24 3 h24 h27 h30; have h13 := f1 h 0 1 12 1 h12 h14 h15
          have h19 := f1 h 0 1 12 7 h12 h26 h33; exact cq h 1 7 6 h7 h13 h19 h25

private lemma not_avoid_one_one_one {c : Fin 35 → Fin 2}
    (h : ¬ HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c)
    (h17 : c 17 = 0) (h16 : c 16 = 1) (h18 : c 18 = 1) (h14 : c 14 = 1) : False := by
  have h12 := f0 h 1 0 12 2 h14 h16 h18; have h20 := f3 h 1 0 14 2 h14 h16 h18
  rcases (by omega : c 23 = 0 ∨ c 23 = 1) with h23 | h23
  · have h26 := f3 h 0 1 17 3 h17 h20 h23; have h22 := f2 h 1 0 14 4 h14 h18 h26
    have h7 := f0 h 0 1 7 5 h12 h17 h22; have h27 := f3 h 0 1 12 5 h12 h17 h22
    have h21 := f1 h 0 1 20 1 h20 h22 h23; have h0 := f0 h 1 0 0 7 h7 h14 h21
    have h11 := f0 h 1 0 11 5 h16 h21 h26; have h24 := f2 h 1 0 18 3 h18 h21 h27
    have h33 := f3 h 0 1 0 11 h0 h11 h22; have h29 := f3 h 0 1 11 6 h11 h17 h23
    have h25 := f3 h 0 1 22 1 h22 h23 h24; exact cq h 1 21 4 h21 h25 h29 h33
  · rcases (by omega : c 22 = 0 ∨ c 22 = 1) with h22 | h22
    · have h7 := f0 h 0 1 7 5 h12 h17 h22; have h27 := f3 h 0 1 12 5 h12 h17 h22
      rcases (by omega : c 21 = 0 ∨ c 21 = 1) with h21 | h21
      · have h19 := f0 h 0 1 19 1 h20 h21 h22; have h15 := f0 h 1 0 15 4 h19 h23 h27
        have h31 := f3 h 1 0 19 4 h19 h23 h27
        rcases (by omega : c 1 = 0 ∨ c 1 = 1) with h1 | h1
        · have h8 := f1 h 0 1 1 7 h1 h15 h22; have h11 := f1 h 0 1 1 10 h1 h21 h31
          have h5 := f0 h 1 0 5 3 h8 h11 h14; have h13 := f1 h 1 0 8 5 h8 h18 h23
          have h9 := f2 h 0 1 1 4 h1 h5 h13; have h4 := f0 h 0 1 4 9 h13 h22 h31
          exact cq h 1 4 5 h4 h9 h14 h19
        · have h13 := f2 h 1 0 1 6 h1 h7 h19; have h4 := f0 h 0 1 4 9 h13 h22 h31
          have h9 := f0 h 0 1 9 4 h13 h17 h21; exact cq h 1 4 5 h4 h9 h14 h19
      · have h28 := f3 h 1 0 7 7 h7 h14 h21; have h24 := f2 h 1 0 18 3 h18 h21 h27
        have h25 := f2 h 1 0 21 2 h21 h23 h27; have h26 := f3 h 0 1 20 2 h20 h22 h24
        have h31 := f3 h 0 1 22 3 h22 h25 h28; exact cq h 1 16 5 h16 h21 h26 h31
    · have h10 := f0 h 1 0 10 4 h14 h18 h22; have h26 := f3 h 1 0 14 4 h14 h18 h22
      rcases (by omega : c 15 = 0 ∨ c 15 = 1) with h15 | h15
      · have h25 := f3 h 0 1 10 5 h10 h15 h20; have h19 := f1 h 1 0 16 3 h16 h22 h25
        have h24 := f2 h 1 0 22 1 h22 h23 h25; have h3 := f0 h 0 1 3 7 h10 h17 h24
        have h33 := f3 h 0 1 12 7 h12 h19 h26; have h13 := f0 h 0 1 13 2 h15 h17 h19
        exact cq h 1 3 10 h3 h13 h23 h33
      · have h13 := f0 h 1 0 13 1 h14 h15 h16; have h11 := f1 h 0 1 10 1 h10 h12 h13
        have h19 := f2 h 1 0 11 4 h11 h15 h23; have h5 := f0 h 0 1 5 7 h12 h19 h26
        have h33 := f3 h 0 1 12 7 h12 h19 h26; have h8 := f1 h 1 0 5 3 h5 h11 h14
        have h28 := f2 h 1 0 18 5 h18 h23 h33; have h1 := f0 h 0 1 1 9 h10 h19 h28
        have h6 := f0 h 0 1 6 2 h8 h10 h12; exact cq h 1 1 5 h1 h6 h11 h16

private lemma hasMonoArithProg_thirtyFive_mid_zero {c : Fin 35 → Fin 2} (hc17 : c 17 = 0) :
    HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) c := by
  by_contra h
  rcases (by omega : c 16 = 0 ∨ c 16 = 1) with hc16 | hc16 <;>
    rcases (by omega : c 18 = 0 ∨ c 18 = 1) with hc18 | hc18
  · exact not_avoid_zero_zero h hc17 hc16 hc18
  · rcases (by omega : c 15 = 0 ∨ c 15 = 1) with hc15 | hc15
    · exact not_avoid_zero_one_zero h hc17 hc16 hc18 hc15
    · exact not_avoid_zero_one_one h hc17 hc16 hc18 hc15
  · have hrev : ¬ HasMonoArithProg 35 (fun _ : Fin 2 ↦ 4) (c ∘ Fin.rev) := by
      rwa [hasMonoArithProg_comp_rev_iff]
    have hr17 : (c ∘ Fin.rev) 17 = 0 := by simpa using hc17
    have hr16 : (c ∘ Fin.rev) 16 = 0 := by simpa using hc18
    have hr18 : (c ∘ Fin.rev) 18 = 1 := by simpa using hc16
    rcases (by omega : (c ∘ Fin.rev) 15 = 0 ∨ (c ∘ Fin.rev) 15 = 1) with hr15 | hr15
    · exact not_avoid_zero_one_zero hrev hr17 hr16 hr18 hr15
    · exact not_avoid_zero_one_one hrev hr17 hr16 hr18 hr15
  · rcases (by omega : c 14 = 0 ∨ c 14 = 1) with hc14 | hc14
    · exact not_avoid_one_one_zero h hc17 hc16 hc18 hc14
    · exact not_avoid_one_one_one h hc17 hc16 hc18 hc14

/-- Every `2`-coloring of `Fin 35` admits a monochromatic `4`-term arithmetic progression. -/
theorem isArithProgRamsey_thirtyFive_two_four :
    IsArithProgRamsey 35 (fun _ : Fin 2 ↦ 4) := by
  intro c
  obtain hc17 | hc17 : c 17 = 0 ∨ c 17 = 1 := by omega
  · exact hasMonoArithProg_thirtyFive_mid_zero hc17
  · let swap01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hswap17 : (swap01 ∘ c) 17 = 0 := by simp [swap01, hc17]
    exact (hasMonoArithProg_comp_equiv swap01).mp
      (hasMonoArithProg_thirtyFive_mid_zero hswap17)

/-- **Chvátal's four-term van der Waerden theorem**: `W(2, 4) = 35`. -/
@[simp] theorem vanDerWaerden_two_four : vanDerWaerden 2 4 = 35 := by
  apply le_antisymm
  · exact vanDerWaerden_le_iff.mpr isArithProgRamsey_thirtyFive_two_four
  · have hgt : 34 < vanDerWaerden 2 4 :=
      lt_vanDerWaerden_iff.mpr not_isArithProgRamsey_thirtyFour_two_four
    omega

end ChvatalTwoFour

end Nat

/-! ### 2. Nondegenerate cyclic arithmetic progressions in ZMod M -/

namespace ZMod

section CyclicProgressions

variable {M : ℕ} {κ κ' : Type*}

/-- A `k`-term progression `(a + u • d)_{u : Fin k}` in `ZMod M` is *nondegenerate* if all `k`
terms `a + u • d` are pairwise distinct, i.e., `u ↦ a + (u.1 : ℕ) • d` is injective on
`Fin k`. -/
def IsNondegArithProg {M : ℕ} (k : ℕ) (a d : ZMod M) : Prop :=
  Function.Injective (fun u : Fin k ↦ a + (u.val : ℕ) • d)

/-- Definitional equality for `ZMod.IsNondegArithProg`. -/
theorem isNondegArithProg_def (k : ℕ) (a d : ZMod M) :
    IsNondegArithProg k a d = Function.Injective (fun u : Fin k ↦ a + (u.val : ℕ) • d) := rfl

/-- Unfolding equivalence for `ZMod.IsNondegArithProg`. -/
@[simp, grind =] theorem isNondegArithProg_iff {k : ℕ} {a d : ZMod M} :
    IsNondegArithProg k a d ↔ Function.Injective (fun u : Fin k ↦ a + (u.val : ℕ) • d) := Iff.rfl

/-- Characterization of `ZMod.IsNondegArithProg` via nonvanishing positive multiples of `d`:
`a + u • d` is injective on `Fin k` if and only if `u • d ≠ 0` for all `0 < u < k`. -/
theorem isNondegArithProg_iff_nsmul_ne_zero {k : ℕ} (a d : ZMod M) :
    IsNondegArithProg k a d ↔ ∀ u : ℕ, 0 < u → u < k → u • d ≠ 0 := by
  rw [isNondegArithProg_iff]
  refine ⟨fun hinj u hu hlt hzero ↦ ?_, fun hne u₁ u₂ heq ↦ ?_⟩
  · have h0u : (⟨0, Nat.lt_of_lt_of_le hu hlt.le⟩ : Fin k) = ⟨u, hlt⟩ := by
      apply hinj; simp [hzero]
    have h0eq : (0 : ℕ) = u := congrArg Fin.val h0u
    omega
  · have hsmul : u₁.val • d = u₂.val • d := add_left_cancel heq
    rcases lt_trichotomy u₁.val u₂.val with hlt | heqv | hgt
    · have hdiff : (u₂.val - u₁.val) • d = 0 := by
        have hadd : (u₂.val - u₁.val) • d + u₁.val • d = 0 + u₁.val • d := by
          rw [← add_nsmul, Nat.sub_add_cancel hlt.le, zero_add, hsmul]
        exact add_right_cancel hadd
      exact absurd hdiff (hne (u₂.val - u₁.val) (by omega) (by omega))
    · exact Fin.ext heqv
    · have hdiff : (u₁.val - u₂.val) • d = 0 := by
        have hadd : (u₁.val - u₂.val) • d + u₂.val • d = 0 + u₂.val • d := by
          rw [← add_nsmul, Nat.sub_add_cancel hgt.le, zero_add, hsmul]
        exact add_right_cancel hadd
      exact absurd hdiff (hne (u₁.val - u₂.val) (by omega) (by omega))

/-- Every `0`-term progression in `ZMod M` is vacuously nondegenerate. -/
theorem IsNondegArithProg.of_zero (a d : ZMod M) : IsNondegArithProg 0 a d := by
  rw [isNondegArithProg_iff]; intro u₁; exact Fin.elim0 u₁

/-- Every `1`-term progression in `ZMod M` is nondegenerate. -/
theorem IsNondegArithProg.of_one (a d : ZMod M) : IsNondegArithProg 1 a d := by
  rw [isNondegArithProg_iff]; intro u₁ u₂ _; exact Subsingleton.elim u₁ u₂

/-- Truncating the length of a nondegenerate progression in `ZMod M` preserves nondegeneracy. -/
theorem IsNondegArithProg.mono_length {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {a d : ZMod M}
    (h : IsNondegArithProg k₂ a d) : IsNondegArithProg k₁ a d := by
  rw [isNondegArithProg_iff] at h ⊢
  intro u₁ u₂ heq
  exact Fin.ext
    (by simpa using congrArg Fin.val (h (a₁ := Fin.castLE hk u₁) (a₂ := Fin.castLE hk u₂) heq))

/-- A nondegenerate progression of length `k ≥ 2` in `ZMod M` has nonzero common difference
`d ≠ 0`. -/
theorem IsNondegArithProg.ne_zero {k : ℕ} (hk : 2 ≤ k) {a d : ZMod M}
    (h : IsNondegArithProg k a d) : d ≠ 0 := by
  simpa using (isNondegArithProg_iff_nsmul_ne_zero a d).mp h 1 Nat.zero_lt_one (by omega)

/-- Shifting the base point preserves nondegeneracy of progressions in `ZMod M`. -/
theorem isNondegArithProg_add_left (k : ℕ) (t a d : ZMod M) :
    IsNondegArithProg k (t + a) d ↔ IsNondegArithProg k a d := by
  rw [isNondegArithProg_iff, isNondegArithProg_iff]
  refine ⟨fun h u₁ u₂ heq ↦ h ?_, fun h u₁ u₂ heq ↦ ?_⟩
  · dsimp only at heq ⊢; rw [add_assoc, add_assoc, heq]
  · dsimp only at heq; rw [add_assoc, add_assoc] at heq; exact h (add_left_cancel heq)

/-- Reversing a nondegenerate `k`-term progression (`1 ≤ k`) in `ZMod M` preserves
nondegeneracy: `IsNondegArithProg k (a + (k - 1) • d) (-d) ↔ IsNondegArithProg k a d`. -/
theorem isNondegArithProg_neg_right {k : ℕ} (hk : 1 ≤ k) (a d : ZMod M) :
    IsNondegArithProg k (a + (k - 1) • d) (-d) ↔ IsNondegArithProg k a d := by
  rw [isNondegArithProg_iff, isNondegArithProg_iff]
  have hpt : ∀ u : Fin k, a + (k - 1) • d + u.val • (-d) = a + (Fin.rev u).val • d := fun u ↦ by
    have hsum : (Fin.rev u).val + u.val = k - 1 := by simp [Fin.val_rev]; omega
    rw [smul_neg, add_assoc, ← hsum, add_nsmul, add_assoc, add_neg_cancel, add_zero]
  refine ⟨fun h u₁ u₂ heq ↦ ?_, fun h u₁ u₂ heq ↦ ?_⟩
  · dsimp only at heq
    have hrev : Fin.rev u₁ = Fin.rev u₂ := by
      apply h
      dsimp only
      rw [hpt (Fin.rev u₁), hpt (Fin.rev u₂), Fin.rev_rev, Fin.rev_rev]
      exact heq
    exact Fin.rev_involutive.injective hrev
  · dsimp only at heq
    rw [hpt u₁, hpt u₂] at heq
    exact Fin.rev_involutive.injective (h heq)

/-- Explicit characterization of nondegenerate `2`-term progressions in `ZMod M`. -/
theorem isNondegArithProg_two_iff (a d : ZMod M) :
    IsNondegArithProg 2 a d ↔ d ≠ 0 := by
  rw [isNondegArithProg_iff_nsmul_ne_zero]
  refine ⟨fun h ↦ by simpa using h 1 Nat.zero_lt_one (by omega), fun hd u hu hlt ↦ ?_⟩
  obtain rfl : u = 1 := by omega
  simpa using hd

/-- Explicit characterization of nondegenerate `3`-term progressions in `ZMod M`. -/
theorem isNondegArithProg_three_iff (a d : ZMod M) :
    IsNondegArithProg 3 a d ↔ d ≠ 0 ∧ 2 • d ≠ 0 := by
  rw [isNondegArithProg_iff_nsmul_ne_zero]
  refine ⟨fun h ↦ ⟨by simpa using h 1 Nat.zero_lt_one (by omega),
    h 2 (by omega) (by omega)⟩, fun ⟨h1, h2⟩ u hu hlt ↦ ?_⟩
  rcases (by omega : u = 1 ∨ u = 2) with rfl | rfl
  · simpa using h1
  · exact h2

/-- Over a prime modulus `p ≥ 4`, a `4`-term arithmetic progression `(a + u • d)` in `ZMod p`
is nondegenerate if and only if `d ≠ 0`. -/
theorem isNondegArithProg_four_iff_ne_zero {p : ℕ} [Fact p.Prime] (hp : 4 ≤ p)
    (a d : ZMod p) : IsNondegArithProg 4 a d ↔ d ≠ 0 := by
  refine ⟨fun h ↦ h.ne_zero (by omega), fun hd ↦ ?_⟩
  rw [isNondegArithProg_iff_nsmul_ne_zero]
  intro u hu hlt hzero
  have hnz : NeZero p := ⟨by omega⟩
  have hcast : ((u * d.val : ℕ) : ZMod p) = 0 := by
    simpa [Nat.cast_mul, nsmul_eq_mul, natCast_zmod_val] using hzero
  have hdvd : p ∣ u * d.val := (CharP.cast_eq_zero_iff (ZMod p) p (u * d.val)).mp hcast
  rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with hpu | hpd
  · have hle : p ≤ u := Nat.le_of_dvd hu hpu; omega
  · have hdpos : 0 < d.val :=
      Nat.pos_of_ne_zero fun h0 ↦ hd (by rw [← natCast_zmod_val d, h0]; simp)
    have hle : p ≤ d.val := Nat.le_of_dvd hdpos hpd
    have hdlt : d.val < p := val_lt d
    omega

/-- A coloring `c : ZMod M → κ` admits a *monochromatic nondegenerate arithmetic progression* for
the target-length family `k : κ → ℕ` if there exist `i : κ` and `a, d : ZMod M` such that
`ZMod.IsNondegArithProg (k i) a d` and `c (a + u • d) = i` for all `u : Fin (k i)`. -/
def HasMonoNondegArithProg (M : ℕ) (k : κ → ℕ) (c : ZMod M → κ) : Prop :=
  ∃ (i : κ) (a d : ZMod M), IsNondegArithProg (k i) a d ∧
    ∀ u : Fin (k i), c (a + (u.val : ℕ) • d) = i

/-- Definitional equality for `ZMod.HasMonoNondegArithProg`. -/
theorem hasMonoNondegArithProg_def (M : ℕ) (k : κ → ℕ) (c : ZMod M → κ) :
    HasMonoNondegArithProg M k c =
      (∃ (i : κ) (a d : ZMod M), IsNondegArithProg (k i) a d ∧
        ∀ u : Fin (k i), c (a + (u.val : ℕ) • d) = i) := rfl

/-- Unfolding equivalence for `ZMod.HasMonoNondegArithProg`. -/
@[simp, grind =] theorem hasMonoNondegArithProg_iff {M : ℕ} {k : κ → ℕ} {c : ZMod M → κ} :
    HasMonoNondegArithProg M k c ↔
      ∃ (i : κ) (a d : ZMod M), IsNondegArithProg (k i) a d ∧
        ∀ u : Fin (k i), c (a + (u.val : ℕ) • d) = i := Iff.rfl

/-- Negation characterization of `ZMod.HasMonoNondegArithProg`. -/
theorem not_hasMonoNondegArithProg_iff {M : ℕ} {k : κ → ℕ} {c : ZMod M → κ} :
    ¬ HasMonoNondegArithProg M k c ↔
      ∀ (i : κ) (a d : ZMod M), IsNondegArithProg (k i) a d →
        ∃ u : Fin (k i), c (a + (u.val : ℕ) • d) ≠ i := by
  rw [hasMonoNondegArithProg_iff]; push Not; rfl

/-- A zero-length target `k i = 0` vacuously witnesses `ZMod.HasMonoNondegArithProg`. -/
theorem HasMonoNondegArithProg.of_zero {M : ℕ} {k : κ → ℕ} {c : ZMod M → κ} {i : κ}
    (hi : k i = 0) : HasMonoNondegArithProg M k c := by
  refine ⟨i, 0, 0, by rw [hi]; exact IsNondegArithProg.of_zero 0 0, fun u ↦ ?_⟩
  have hfalse : False := by have := u.isLt; omega
  exact hfalse.elim

/-- A single point `x : ZMod M` witnesses `ZMod.HasMonoNondegArithProg` whenever `k (c x) ≤ 1`. -/
theorem HasMonoNondegArithProg.of_one {M : ℕ} {k : κ → ℕ} {c : ZMod M → κ} (x : ZMod M)
    (hk : k (c x) ≤ 1) : HasMonoNondegArithProg M k c := by
  refine ⟨c x, x, 0, (IsNondegArithProg.of_one x 0).mono_length hk, fun u ↦ ?_⟩
  have hu0 : u.val = 0 := by omega
  simp [hu0]

/-- Truncating target lengths preserves `ZMod.HasMonoNondegArithProg`. -/
theorem HasMonoNondegArithProg.mono_length {M : ℕ} {k₁ k₂ : κ → ℕ} {c : ZMod M → κ}
    (hk : ∀ i, k₁ i ≤ k₂ i) (h : HasMonoNondegArithProg M k₂ c) :
    HasMonoNondegArithProg M k₁ c := by
  rcases h with ⟨i, a, d, hnd, hc⟩
  exact ⟨i, a, d, hnd.mono_length (hk i), fun u ↦ hc (Fin.castLE (hk i) u)⟩

/-- Pushforward of `ZMod.HasMonoNondegArithProg` along a palette map `f : κ → κ'` that does not
increase target lengths. -/
theorem HasMonoNondegArithProg.map_color {M : ℕ} {k : κ → ℕ} {k' : κ' → ℕ} {c : ZMod M → κ}
    (f : κ → κ') (hf : ∀ i, k' (f i) ≤ k i) (h : HasMonoNondegArithProg M k c) :
    HasMonoNondegArithProg M k' (f ∘ c) := by
  rcases h with ⟨i, a, d, hnd, hc⟩
  exact ⟨f i, a, d, hnd.mono_length (hf i), fun u ↦ congrArg f (hc (Fin.castLE (hf i) u))⟩

/-- Equivalence invariance of `ZMod.HasMonoNondegArithProg` under reindexing the palette. -/
theorem hasMonoNondegArithProg_comp_equiv (e : κ ≃ κ') {M : ℕ} {k : κ' → ℕ} {c : ZMod M → κ} :
    HasMonoNondegArithProg M k (e ∘ c) ↔ HasMonoNondegArithProg M (k ∘ e) c :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.map_color e.symm (fun _ ↦ by simp),
   fun h ↦ h.map_color e (fun _ ↦ le_rfl)⟩

/-- Left-translation invariance of `ZMod.HasMonoNondegArithProg` on `ZMod M`. -/
theorem hasMonoNondegArithProg_comp_add_left {M : ℕ} {k : κ → ℕ} {c : ZMod M → κ}
    (t : ZMod M) :
    HasMonoNondegArithProg M k (fun x ↦ c (t + x)) ↔ HasMonoNondegArithProg M k c := by
  suffices himp : ∀ c' : ZMod M → κ, ∀ t' : ZMod M,
      HasMonoNondegArithProg M k (fun x ↦ c' (t' + x)) → HasMonoNondegArithProg M k c' by
    refine ⟨himp c t, fun h ↦ himp (fun x ↦ c (t + x)) (-t) ?_⟩
    simpa [← add_assoc] using h
  rintro c' t' ⟨i, a, d, hnd, hc⟩
  refine ⟨i, t' + a, d, (isNondegArithProg_add_left (k i) t' a d).mpr hnd, fun u ↦ ?_⟩
  simpa [add_assoc] using hc u

/-- Right-translation invariance of `ZMod.HasMonoNondegArithProg` on `ZMod M`. -/
theorem hasMonoNondegArithProg_comp_add_right {M : ℕ} {k : κ → ℕ} {c : ZMod M → κ}
    (t : ZMod M) :
    HasMonoNondegArithProg M k (fun x ↦ c (x + t)) ↔ HasMonoNondegArithProg M k c := by
  simpa [add_comm] using hasMonoNondegArithProg_comp_add_left (M := M) (k := k) (c := c) t

/-- Negation invariance of `ZMod.HasMonoNondegArithProg` under `x ↦ -x` on `ZMod M`. -/
theorem hasMonoNondegArithProg_comp_neg_iff {M : ℕ} {k : κ → ℕ} {c : ZMod M → κ} :
    HasMonoNondegArithProg M k (c ∘ Neg.neg) ↔ HasMonoNondegArithProg M k c := by
  suffices himp : ∀ c' : ZMod M → κ,
      HasMonoNondegArithProg M k (c' ∘ Neg.neg) → HasMonoNondegArithProg M k c' by
    refine ⟨himp c, fun h ↦ himp (c ∘ Neg.neg) ?_⟩
    have hneg : (c ∘ Neg.neg) ∘ Neg.neg = c := by ext x; simp
    rwa [hneg]
  rintro c' ⟨i, a, d, hnd, hc⟩
  refine ⟨i, -a, -d, ?_, fun u ↦ ?_⟩
  · rw [isNondegArithProg_iff] at hnd ⊢
    intro u₁ u₂ heq
    apply hnd; apply neg_injective
    simpa [smul_neg, neg_add_rev, add_comm] using heq
  · have hpt : -a + u.val • (-d) = -(a + u.val • d) := by rw [smul_neg, neg_add_rev, add_comm]
    simpa [Function.comp_apply, hpt, add_comm] using hc u

/-- The cyclic group `ZMod M` is *cyclic progression-Ramsey* for the target-length family
`k : κ → ℕ` if every coloring `c : ZMod M → κ` admits a monochromatic nondegenerate arithmetic
progression of length `k i` in some color `i : κ`. -/
def IsCyclicArithProgRamsey (M : ℕ) (k : κ → ℕ) : Prop :=
  ∀ c : ZMod M → κ, HasMonoNondegArithProg M k c

/-- Definitional equality for `ZMod.IsCyclicArithProgRamsey`. -/
theorem isCyclicArithProgRamsey_def (M : ℕ) (k : κ → ℕ) :
    IsCyclicArithProgRamsey M k = ∀ c : ZMod M → κ, HasMonoNondegArithProg M k c := rfl

/-- Unfolding equivalence for `ZMod.IsCyclicArithProgRamsey`. -/
@[simp, grind =] theorem isCyclicArithProgRamsey_iff {M : ℕ} {k : κ → ℕ} :
    IsCyclicArithProgRamsey M k ↔ ∀ c : ZMod M → κ, HasMonoNondegArithProg M k c := Iff.rfl

/-- Negation characterization of `ZMod.IsCyclicArithProgRamsey`. -/
theorem not_isCyclicArithProgRamsey_iff {M : ℕ} {k : κ → ℕ} :
    ¬ IsCyclicArithProgRamsey M k ↔ ∃ c : ZMod M → κ, ¬ HasMonoNondegArithProg M k c := by
  rw [isCyclicArithProgRamsey_iff]; push Not; rfl

/-- Downward persistence of `ZMod.IsCyclicArithProgRamsey` under decreasing target lengths. -/
theorem IsCyclicArithProgRamsey.mono_length {M : ℕ} {k₁ k₂ : κ → ℕ} (hk : ∀ i, k₁ i ≤ k₂ i)
    (h : IsCyclicArithProgRamsey M k₂) : IsCyclicArithProgRamsey M k₁ :=
  fun c ↦ (h c).mono_length hk

/-- Palette-equivalence invariance of `ZMod.IsCyclicArithProgRamsey`. -/
theorem isCyclicArithProgRamsey_comp_equiv (e : κ ≃ κ') {M : ℕ} {k : κ' → ℕ} :
    IsCyclicArithProgRamsey M (k ∘ e) ↔ IsCyclicArithProgRamsey M k := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ (hasMonoNondegArithProg_comp_equiv e).mp (h (e ∘ c))⟩
  have h' := (hasMonoNondegArithProg_comp_equiv e).mpr (h (e.symm ∘ c))
  have hc : e ∘ (e.symm ∘ c) = c := by ext x; simp
  rwa [hc] at h'

/-- **Pigeonhole obstruction**: if `κ` is nonempty, `1 ≤ M`, and `M < k i` for every `i : κ`,
then `ZMod M` cannot contain an injective `k i`-term progression, so
`¬ ZMod.IsCyclicArithProgRamsey M k`. -/
theorem not_isCyclicArithProgRamsey_of_lt [Nonempty κ] {M : ℕ} (hM : 1 ≤ M) {k : κ → ℕ}
    (hk : ∀ i, M < k i) : ¬ IsCyclicArithProgRamsey M k := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  rw [not_isCyclicArithProgRamsey_iff]
  refine ⟨fun _ ↦ i₀, fun ⟨i, a, d, hnd, _⟩ ↦ ?_⟩
  have hnz : NeZero M := ⟨by omega⟩
  have hcard : k i ≤ Fintype.card (ZMod M) := by
    simpa using Fintype.card_le_of_injective _ ((isNondegArithProg_iff).mp hnd)
  rw [card] at hcard
  exact absurd hcard (not_le_of_gt (hk i))

end CyclicProgressions

end ZMod

/-! ### 3. Interval-to-cycle reduction and cyclic van der Waerden numbers -/

namespace Nat

section CyclicNumbers

variable {κ κ' : Type*}

/-- **Interval-to-cycle reduction**: if `N ≤ M` and `Fin N` is progression-Ramsey for `k`, then
`ZMod M` is cyclic progression-Ramsey for `k`. -/
theorem IsArithProgRamsey.isCyclicArithProgRamsey {N M : ℕ} {κ : Type*} {k : κ → ℕ}
    (hNM : N ≤ M) (hN : IsArithProgRamsey N k) : ZMod.IsCyclicArithProgRamsey M k := by
  intro c
  obtain ⟨i, a, d, hd, hu⟩ := (isArithProgRamsey_iff.mp hN) (fun x : Fin N ↦ c (x.val : ZMod M))
  rcases Nat.eq_zero_or_pos (k i) with hki | hki
  · exact ZMod.HasMonoNondegArithProg.of_zero hki
  · refine ⟨i, (a : ZMod M), (d : ZMod M), ?_, ?_⟩
    · rw [ZMod.isNondegArithProg_iff]
      intro u₁ u₂ heq
      obtain ⟨h1, _⟩ := hu u₁.val u₁.isLt
      obtain ⟨h2, _⟩ := hu u₂.val u₂.isLt
      have heq_nat : ((a + u₁.val * d : ℕ) : ZMod M) = ((a + u₂.val * d : ℕ) : ZMod M) := by
        simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul] using heq
      have hval := congrArg ZMod.val heq_nat
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le h1 hNM),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le h2 hNM)] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hval))
    · intro u
      obtain ⟨_, hc⟩ := hu u.val u.isLt
      simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul] using hc

/-- The *multicolor cyclic van der Waerden number* `W_c((kᵢ))` for a target-length family
`k : κ → ℕ`, defined as the least positive integer `N ≥ 1` such that `ZMod M` is cyclic
progression-Ramsey for `k` for every `M ≥ N`. -/
noncomputable def multicolorCyclicVanDerWaerden (k : κ → ℕ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧ ∀ M : ℕ, N ≤ M → ZMod.IsCyclicArithProgRamsey M k}

/-- Definitional equality for `Nat.multicolorCyclicVanDerWaerden`. -/
theorem multicolorCyclicVanDerWaerden_def (k : κ → ℕ) :
    multicolorCyclicVanDerWaerden k =
      sInf {N : ℕ | 1 ≤ N ∧ ∀ M : ℕ, N ≤ M → ZMod.IsCyclicArithProgRamsey M k} := rfl

/-- The *symmetric `r`-color cyclic van der Waerden number* `W_c(r, k)`, defined as the
multicolor cyclic van der Waerden number over `Fin r` with constant target length `k`. -/
noncomputable def cyclicVanDerWaerden (r k : ℕ) : ℕ :=
  multicolorCyclicVanDerWaerden (fun _ : Fin r ↦ k)

/-- Definitional equality for `Nat.cyclicVanDerWaerden`. -/
theorem cyclicVanDerWaerden_def (r k : ℕ) :
    cyclicVanDerWaerden r k = multicolorCyclicVanDerWaerden (fun _ : Fin r ↦ k) := rfl

/-- **Finiteness of cyclic van der Waerden numbers**: for any finite color palette `κ` and
target-length family `k : κ → ℕ`, there exists `N ≥ 1` such that `ZMod M` is cyclic
progression-Ramsey for `k` for all `M ≥ N`. -/
theorem exists_forall_ge_isCyclicArithProgRamsey [Finite κ] (k : κ → ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ M : ℕ, N ≤ M → ZMod.IsCyclicArithProgRamsey M k := by
  obtain ⟨N₀, hN₀⟩ := exists_isArithProgRamsey k
  exact ⟨max N₀ 1, le_max_right _ _, fun _ hM ↦ hN₀.isCyclicArithProgRamsey
    (le_trans (le_max_left _ _) hM)⟩

/-- Nonemptiness of the tail-threshold set defining `Nat.multicolorCyclicVanDerWaerden`. -/
theorem nonempty_setOf_isCyclicArithProgRamsey [Finite κ] (k : κ → ℕ) :
    {N : ℕ | 1 ≤ N ∧ ∀ M : ℕ, N ≤ M → ZMod.IsCyclicArithProgRamsey M k}.Nonempty :=
  exists_forall_ge_isCyclicArithProgRamsey k

/-- Positivity of `Nat.multicolorCyclicVanDerWaerden` for any finite palette `κ`. -/
theorem one_le_multicolorCyclicVanDerWaerden [Finite κ] (k : κ → ℕ) :
    1 ≤ multicolorCyclicVanDerWaerden k :=
  (Nat.sInf_mem (nonempty_setOf_isCyclicArithProgRamsey k)).1

/-- Positivity of `Nat.cyclicVanDerWaerden r k`. -/
theorem one_le_cyclicVanDerWaerden (r k : ℕ) : 1 ≤ cyclicVanDerWaerden r k :=
  one_le_multicolorCyclicVanDerWaerden (fun _ : Fin r ↦ k)

/-- Attainment of the cyclic van der Waerden threshold: every `M ≥ W_c(k)` is cyclic
progression-Ramsey for `k`. -/
theorem isCyclicArithProgRamsey_of_multicolorCyclicVanDerWaerden_le [Finite κ] {k : κ → ℕ}
    {M : ℕ} (hM : multicolorCyclicVanDerWaerden k ≤ M) : ZMod.IsCyclicArithProgRamsey M k :=
  (Nat.sInf_mem (nonempty_setOf_isCyclicArithProgRamsey k)).2 M hM

/-- Attainment of the symmetric cyclic van der Waerden threshold: every `M ≥ W_c(r, k)` is cyclic
progression-Ramsey for `r` colors and uniform length `k`. -/
theorem isCyclicArithProgRamsey_of_cyclicVanDerWaerden_le {r k M : ℕ}
    (hM : cyclicVanDerWaerden r k ≤ M) : ZMod.IsCyclicArithProgRamsey M (fun _ : Fin r ↦ k) :=
  isCyclicArithProgRamsey_of_multicolorCyclicVanDerWaerden_le hM

/-- Every tail threshold `N ≥ 1` upper-bounds `Nat.multicolorCyclicVanDerWaerden`. -/
theorem multicolorCyclicVanDerWaerden_le {k : κ → ℕ} {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ M : ℕ, N ≤ M → ZMod.IsCyclicArithProgRamsey M k) :
    multicolorCyclicVanDerWaerden k ≤ N :=
  Nat.sInf_le ⟨hN, h⟩

/-- Threshold characterization for multicolor cyclic van der Waerden numbers on `1 ≤ N`. -/
theorem multicolorCyclicVanDerWaerden_le_iff [Finite κ] {k : κ → ℕ} {N : ℕ} (hN : 1 ≤ N) :
    multicolorCyclicVanDerWaerden k ≤ N ↔
      ∀ M : ℕ, N ≤ M → ZMod.IsCyclicArithProgRamsey M k :=
  ⟨fun h _ hM ↦ isCyclicArithProgRamsey_of_multicolorCyclicVanDerWaerden_le (le_trans h hM),
   multicolorCyclicVanDerWaerden_le hN⟩

/-- Strict lower-bound characterization for multicolor cyclic van der Waerden numbers on
`1 ≤ N`. -/
theorem lt_multicolorCyclicVanDerWaerden_iff [Finite κ] {k : κ → ℕ} {N : ℕ} (hN : 1 ≤ N) :
    N < multicolorCyclicVanDerWaerden k ↔
      ∃ M : ℕ, N ≤ M ∧ ¬ ZMod.IsCyclicArithProgRamsey M k := by
  rw [← not_le, multicolorCyclicVanDerWaerden_le_iff hN]; push Not; rfl

/-- Threshold characterization for symmetric cyclic van der Waerden numbers when `1 ≤ r` and
`2 ≤ k` (where `1 ≤ N` holds automatically because `M = 1` fails). -/
@[simp, grind =] theorem cyclicVanDerWaerden_le_iff_of_two_le {r k N : ℕ} (hr : 1 ≤ r)
    (hk : 2 ≤ k) :
    cyclicVanDerWaerden r k ≤ N ↔
      ∀ M : ℕ, N ≤ M → ZMod.IsCyclicArithProgRamsey M (fun _ : Fin r ↦ k) := by
  refine ⟨fun h _ hM ↦ isCyclicArithProgRamsey_of_cyclicVanDerWaerden_le (le_trans h hM),
    fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact absurd (h 1 (Nat.zero_le 1))
      (ZMod.not_isCyclicArithProgRamsey_of_lt le_rfl (fun _ ↦ hk))
  · exact multicolorCyclicVanDerWaerden_le hNpos h

/-- Strict lower-bound characterization for symmetric cyclic van der Waerden numbers when
`1 ≤ r` and `2 ≤ k`. -/
theorem lt_cyclicVanDerWaerden_iff_of_two_le {r k N : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    N < cyclicVanDerWaerden r k ↔
      ∃ M : ℕ, N ≤ M ∧ ¬ ZMod.IsCyclicArithProgRamsey M (fun _ : Fin r ↦ k) := by
  rw [← not_le, cyclicVanDerWaerden_le_iff_of_two_le hr hk]; push Not; rfl

/-- Reindexing the color palette by an equivalence preserves
`Nat.multicolorCyclicVanDerWaerden`. -/
theorem multicolorCyclicVanDerWaerden_comp_equiv (e : κ ≃ κ') (k : κ' → ℕ) :
    multicolorCyclicVanDerWaerden (k ∘ e) = multicolorCyclicVanDerWaerden k := by
  have hset :
      {N : ℕ | 1 ≤ N ∧ ∀ M : ℕ, N ≤ M → ZMod.IsCyclicArithProgRamsey M (k ∘ e)} =
        {N : ℕ | 1 ≤ N ∧ ∀ M : ℕ, N ≤ M → ZMod.IsCyclicArithProgRamsey M k} :=
    Set.ext fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun _ _ ↦ ZMod.isCyclicArithProgRamsey_comp_equiv e
  rw [multicolorCyclicVanDerWaerden_def, multicolorCyclicVanDerWaerden_def, hset]

/-- Pointwise monotonicity of `Nat.multicolorCyclicVanDerWaerden` in the progression lengths. -/
theorem multicolorCyclicVanDerWaerden_mono [Finite κ] {k m : κ → ℕ} (hkm : ∀ i, k i ≤ m i) :
    multicolorCyclicVanDerWaerden k ≤ multicolorCyclicVanDerWaerden m :=
  multicolorCyclicVanDerWaerden_le (one_le_multicolorCyclicVanDerWaerden m)
    fun _ hM ↦ (isCyclicArithProgRamsey_of_multicolorCyclicVanDerWaerden_le hM).mono_length hkm

/-- Monotonicity of `Nat.cyclicVanDerWaerden r k` in the progression length `k`. -/
theorem cyclicVanDerWaerden_mono_right (r : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    cyclicVanDerWaerden r k ≤ cyclicVanDerWaerden r k' :=
  multicolorCyclicVanDerWaerden_mono fun _ ↦ hk

/-- Monotonicity of `Nat.cyclicVanDerWaerden r k` in the number of colors for `1 ≤ r ≤ r'`. -/
theorem cyclicVanDerWaerden_mono_left {r r' : ℕ} (hr : 1 ≤ r) (hrr' : r ≤ r') (k : ℕ) :
    cyclicVanDerWaerden r k ≤ cyclicVanDerWaerden r' k := by
  refine multicolorCyclicVanDerWaerden_le (one_le_cyclicVanDerWaerden r' k) fun M hM c ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ZMod.HasMonoNondegArithProg.of_zero (i := ⟨0, hr⟩) rfl
  · obtain ⟨i', a, d, hnd, hc⟩ :=
      isCyclicArithProgRamsey_of_cyclicVanDerWaerden_le hM (fun x ↦ Fin.castLE hrr' (c x))
    have hc0 : Fin.castLE hrr' (c a) = i' := by simpa using hc ⟨0, hk⟩
    exact ⟨c a, a, d, hnd, fun u ↦ Fin.castLE_injective hrr' ((hc u).trans hc0.symm)⟩

/-- **Universal interval-to-cycle upper bound**: for any finite palette `κ` with positive target
lengths `∀ i, 1 ≤ k i`, `Nat.multicolorCyclicVanDerWaerden k ≤ Nat.multicolorVanDerWaerden k`. -/
theorem multicolorCyclicVanDerWaerden_le_multicolorVanDerWaerden [Finite κ] {k : κ → ℕ}
    (hk : ∀ i, 1 ≤ k i) : multicolorCyclicVanDerWaerden k ≤ multicolorVanDerWaerden k := by
  have h1 : 1 ≤ multicolorVanDerWaerden k := by
    by_contra! hlt
    have h0 : multicolorVanDerWaerden k = 0 := by omega
    obtain ⟨i, a, d, _, hu⟩ :=
      (isArithProgRamsey_iff.mp (h0 ▸ isArithProgRamsey_multicolorVanDerWaerden k)) Fin.elim0
    obtain ⟨hbound, _⟩ := hu 0 (hk i)
    exact Nat.not_lt_zero _ hbound
  exact multicolorCyclicVanDerWaerden_le h1 fun _ hM ↦
    (isArithProgRamsey_multicolorVanDerWaerden k).isCyclicArithProgRamsey hM

/-- **Universal interval-to-cycle upper bound** for symmetric cyclic van der Waerden numbers:
`Nat.cyclicVanDerWaerden r k ≤ Nat.vanDerWaerden r k` whenever `1 ≤ k`. -/
theorem cyclicVanDerWaerden_le_vanDerWaerden {r k : ℕ} (hk : 1 ≤ k) :
    cyclicVanDerWaerden r k ≤ vanDerWaerden r k :=
  multicolorCyclicVanDerWaerden_le_multicolorVanDerWaerden fun _ ↦ hk

end CyclicNumbers

end Nat

/-! ### 4. Exact small cyclic van der Waerden evaluations and oscillation witnesses -/

namespace Nat

section SmallCyclic

/-- Over an empty color palette `κ`, `Nat.multicolorCyclicVanDerWaerden k = 1`. -/
theorem multicolorCyclicVanDerWaerden_of_isEmpty {κ : Type*} [IsEmpty κ] (k : κ → ℕ) :
    multicolorCyclicVanDerWaerden k = 1 :=
  le_antisymm
    (multicolorCyclicVanDerWaerden_le le_rfl fun _ _ c ↦ isEmptyElim (c 0))
    (one_le_multicolorCyclicVanDerWaerden k)

/-- If some color in a finite palette `κ` has target progression length `0`, then
`Nat.multicolorCyclicVanDerWaerden k = 1`. -/
theorem multicolorCyclicVanDerWaerden_eq_one_of_zero {κ : Type*} [Finite κ] {k : κ → ℕ}
    (h0 : ∃ i : κ, k i = 0) : multicolorCyclicVanDerWaerden k = 1 := by
  obtain ⟨i, hi⟩ := h0
  exact le_antisymm
    (multicolorCyclicVanDerWaerden_le le_rfl fun _ _ _ ↦ ZMod.HasMonoNondegArithProg.of_zero hi)
    (one_le_multicolorCyclicVanDerWaerden k)

/-- Exact evaluation `W_c(0, k) = 1` for `0` colors and every target length `k : ℕ`. -/
@[simp] theorem cyclicVanDerWaerden_zero_left (k : ℕ) : cyclicVanDerWaerden 0 k = 1 :=
  multicolorCyclicVanDerWaerden_of_isEmpty (fun _ : Fin 0 ↦ k)

/-- Exact evaluation `W_c(r, 0) = 1` for every `r : ℕ`. -/
@[simp] theorem cyclicVanDerWaerden_zero_right (r : ℕ) : cyclicVanDerWaerden r 0 = 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact cyclicVanDerWaerden_zero_left 0
  · exact multicolorCyclicVanDerWaerden_eq_one_of_zero ⟨⟨0, hr⟩, rfl⟩

/-- Exact evaluation `W_c(r, 1) = 1` for every `r : ℕ`. -/
@[simp] theorem cyclicVanDerWaerden_one_right (r : ℕ) : cyclicVanDerWaerden r 1 = 1 :=
  le_antisymm
    (le_trans (cyclicVanDerWaerden_le_vanDerWaerden le_rfl) (by simp))
    (one_le_cyclicVanDerWaerden r 1)

/-- Exact evaluation `W_c(1, k) = k` for `1` color and every `1 ≤ k`. -/
theorem cyclicVanDerWaerden_one_left {k : ℕ} (hk : 1 ≤ k) : cyclicVanDerWaerden 1 k = k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact cyclicVanDerWaerden_one_right 1
  · refine le_antisymm
      (le_trans (cyclicVanDerWaerden_le_vanDerWaerden hk) (by simp)) ?_
    by_contra! hlt
    have hM := (cyclicVanDerWaerden_le_iff_of_two_le le_rfl hk2).mp
      (by omega : cyclicVanDerWaerden 1 k ≤ k - 1) (k - 1) le_rfl
    exact ZMod.not_isCyclicArithProgRamsey_of_lt (by omega : 1 ≤ k - 1)
      (fun _ ↦ by omega) hM

end SmallCyclic

end Nat

namespace ZMod

section SmallCyclicRamsey

private lemma hasMonoNondegArithProg_of_three {M : ℕ} {c : ZMod M → Fin 2} (i : Fin 2)
    (a d : ZMod M) (hnd : IsNondegArithProg 3 a d)
    (h0 : c a = i) (h1 : c (a + d) = i) (h2 : c (a + 2 • d) = i) :
    HasMonoNondegArithProg M (fun _ : Fin 2 ↦ 3) c := by
  refine hasMonoNondegArithProg_iff.mpr ⟨i, a, d, hnd, fun u ↦ ?_⟩
  rcases u with ⟨_ | _ | _ | u, hu⟩
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · omega

private lemma zmod_three_contra {M : ℕ} {c : ZMod M → Fin 2}
    (h : ¬ HasMonoNondegArithProg M (fun _ : Fin 2 ↦ 3) c)
    (i : Fin 2) (a d x₁ x₂ : ZMod M)
    (h0 : c a = i) (h1 : c x₁ = i) (h2 : c x₂ = i)
    (hd : d ≠ 0 := by decide) (hd2 : 2 • d ≠ 0 := by decide)
    (hx1 : a + d = x₁ := by decide) (hx2 : a + 2 • d = x₂ := by decide) : False := by
  subst hx1 hx2
  exact h (hasMonoNondegArithProg_of_three i a d
    ((isNondegArithProg_three_iff a d).mpr ⟨hd, hd2⟩) h0 h1 h2)

private lemma zmod_three_force1 {M : ℕ} {c : ZMod M → Fin 2}
    (h : ¬ HasMonoNondegArithProg M (fun _ : Fin 2 ↦ 3) c)
    (i j : Fin 2) (a d x₁ x₂ : ZMod M)
    (h0 : c a = i) (h2 : c x₂ = i)
    (hd : d ≠ 0 := by decide) (hd2 : 2 • d ≠ 0 := by decide)
    (hx1 : a + d = x₁ := by decide) (hx2 : a + 2 • d = x₂ := by decide)
    (hij : i.val ≠ j.val := by omega) : c x₁ = j := by
  by_contra hne
  have h1 : c x₁ = i := by
    have hi := i.isLt; have hj := j.isLt; have hc := (c x₁).isLt; ext; omega
  exact zmod_three_contra h i a d x₁ x₂ h0 h1 h2 hd hd2 hx1 hx2

private lemma zmod_three_force2 {M : ℕ} {c : ZMod M → Fin 2}
    (h : ¬ HasMonoNondegArithProg M (fun _ : Fin 2 ↦ 3) c)
    (i j : Fin 2) (a d x₁ x₂ : ZMod M)
    (h0 : c a = i) (h1 : c x₁ = i)
    (hd : d ≠ 0 := by decide) (hd2 : 2 • d ≠ 0 := by decide)
    (hx1 : a + d = x₁ := by decide) (hx2 : a + 2 • d = x₂ := by decide)
    (hij : i.val ≠ j.val := by omega) : c x₂ = j := by
  by_contra hne
  have h2 : c x₂ = i := by
    have hi := i.isLt; have hj := j.isLt; have hc := (c x₂).isLt; ext; omega
  exact zmod_three_contra h i a d x₁ x₂ h0 h1 h2 hd hd2 hx1 hx2

private lemma hasMonoNondegArithProg_five_of_zero_zero {c : ZMod 5 → Fin 2}
    (hc0 : c 0 = 0) (hc1 : c 1 = 0) :
    HasMonoNondegArithProg 5 (fun _ : Fin 2 ↦ 3) c := by
  by_contra h
  have hc2 : c 2 = 1 := zmod_three_force2 h 0 1 0 1 1 2 hc0 hc1
  have hc4 : c 4 = 1 := zmod_three_force2 h 0 1 1 4 0 4 hc1 hc0
  have hc3 : c 3 = 0 := zmod_three_force1 h 1 0 2 1 3 4 hc2 hc4
  exact zmod_three_contra h 0 1 2 3 0 hc1 hc3 hc0

private lemma hasMonoNondegArithProg_five_of_zero {c : ZMod 5 → Fin 2} (hc0 : c 0 = 0) :
    HasMonoNondegArithProg 5 (fun _ : Fin 2 ↦ 3) c := by
  rcases (by omega : c 1 = 0 ∨ c 1 = 1) with hc1 | hc1
  · exact hasMonoNondegArithProg_five_of_zero_zero hc0 hc1
  · rcases (by omega : c 4 = 0 ∨ c 4 = 1) with hc4 | hc4
    · rw [← hasMonoNondegArithProg_comp_neg_iff]
      exact hasMonoNondegArithProg_five_of_zero_zero (by simpa using hc0)
        (by simpa [show (-1 : ZMod 5) = 4 by decide] using hc4)
    · by_contra h
      have hc2 : c 2 = 0 := zmod_three_force2 h 1 0 1 3 4 2 hc1 hc4
      have hc3 : c 3 = 0 := zmod_three_force2 h 1 0 4 2 1 3 hc4 hc1
      exact zmod_three_contra h 0 3 2 0 2 hc3 hc0 hc2

/-- `ZMod 2` is not cyclic progression-Ramsey for `2` colors and `2`-term progressions. -/
theorem not_isCyclicArithProgRamsey_two_two :
    ¬ IsCyclicArithProgRamsey 2 (fun _ : Fin 2 ↦ 2) := by
  rw [not_isCyclicArithProgRamsey_iff]
  let c : ZMod 2 → Fin 2 := fun x ↦ ⟨x.val, x.val_lt⟩
  refine ⟨c, ?_⟩
  rw [not_hasMonoNondegArithProg_iff]
  rintro i a d hnd
  have hd : d ≠ 0 := hnd.ne_zero le_rfl
  have hd1 : d = 1 := by fin_cases d <;> first | exact absurd rfl hd | rfl
  subst hd1
  have hneq : c a ≠ c (a + 1) := by fin_cases a <;> decide
  by_cases ha : c a = i
  · exact ⟨1, fun h1 ↦ hneq (ha.trans (by simpa using h1.symm))⟩
  · exact ⟨0, fun h0 ↦ ha (by simpa using h0)⟩

/-- `ZMod 5` is cyclic progression-Ramsey for `2` colors and `3`-term progressions. -/
theorem isCyclicArithProgRamsey_five_two_three :
    IsCyclicArithProgRamsey 5 (fun _ : Fin 2 ↦ 3) := by
  intro c
  obtain hc0 | hc0 : c 0 = 0 ∨ c 0 = 1 := by omega
  · exact hasMonoNondegArithProg_five_of_zero hc0
  · let swap01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hswap0 : (swap01 ∘ c) 0 = 0 := by simp [swap01, hc0]
    exact (hasMonoNondegArithProg_comp_equiv swap01).mp
      (hasMonoNondegArithProg_five_of_zero hswap0)

/-- `ZMod 6` is not cyclic progression-Ramsey for `2` colors and `3`-term progressions,
witnessing non-monotonicity between `M = 5` and `M = 6`. -/
theorem not_isCyclicArithProgRamsey_six_two_three :
    ¬ IsCyclicArithProgRamsey 6 (fun _ : Fin 2 ↦ 3) := by
  rw [not_isCyclicArithProgRamsey_iff]
  let c : ZMod 6 → Fin 2 := fun x ↦ if x.val = 0 ∨ x.val = 1 ∨ x.val = 3 then 0 else 1
  refine ⟨c, ?_⟩
  rintro ⟨i, a, d, hnd, hc⟩
  obtain ⟨hd, hd2⟩ := (isNondegArithProg_three_iff a d).mp hnd
  have h01 : c a = c (a + d) := by simpa using (hc 0).trans (hc 1).symm
  have h12 : c (a + d) = c (a + 2 • d) := by simpa using (hc 1).trans (hc 2).symm
  have hcheck : ∀ a d : ZMod 6, d ≠ 0 → 2 • d ≠ 0 →
      ¬ (c a = c (a + d) ∧ c (a + d) = c (a + 2 • d)) := by decide
  exact hcheck a d hd hd2 ⟨h01, h12⟩

private lemma hasMonoNondegArithProg_seven_of_zero_zero {c : ZMod 7 → Fin 2}
    (hc0 : c 0 = 0) (hc1 : c 1 = 0) :
    HasMonoNondegArithProg 7 (fun _ : Fin 2 ↦ 3) c := by
  by_contra h
  have hc2 : c 2 = 1 := zmod_three_force2 h 0 1 0 1 1 2 hc0 hc1
  have hc6 : c 6 = 1 := zmod_three_force2 h 0 1 1 6 0 6 hc1 hc0
  rcases (by omega : c 3 = 0 ∨ c 3 = 1) with hc3 | hc3
  · have hc4 : c 4 = 1 := zmod_three_force2 h 0 1 3 4 0 4 hc3 hc0
    have hc5 : c 5 = 1 := zmod_three_force2 h 0 1 1 2 3 5 hc1 hc3
    exact zmod_three_contra h 1 4 1 5 6 hc4 hc5 hc6
  · exact zmod_three_contra h 1 3 3 6 2 hc3 hc6 hc2

private lemma hasMonoNondegArithProg_seven_of_zero_one_one {c : ZMod 7 → Fin 2}
    (hc0 : c 0 = 0) (hc1 : c 1 = 1) (hc6 : c 6 = 1) (hc2 : c 2 = 1) :
    HasMonoNondegArithProg 7 (fun _ : Fin 2 ↦ 3) c := by
  by_contra h
  have hc3 : c 3 = 0 := zmod_three_force2 h 1 0 1 1 2 3 hc1 hc2
  have hc5 : c 5 = 0 := zmod_three_force2 h 1 0 6 3 2 5 hc6 hc2
  exact zmod_three_contra h 0 3 2 5 0 hc3 hc5 hc0

private lemma hasMonoNondegArithProg_seven_of_zero {c : ZMod 7 → Fin 2} (hc0 : c 0 = 0) :
    HasMonoNondegArithProg 7 (fun _ : Fin 2 ↦ 3) c := by
  rcases (by omega : c 1 = 0 ∨ c 1 = 1) with hc1 | hc1
  · exact hasMonoNondegArithProg_seven_of_zero_zero hc0 hc1
  · rcases (by omega : c 6 = 0 ∨ c 6 = 1) with hc6 | hc6
    · rw [← hasMonoNondegArithProg_comp_neg_iff]
      exact hasMonoNondegArithProg_seven_of_zero_zero (by simpa using hc0)
        (by simpa [show (-1 : ZMod 7) = 6 by decide] using hc6)
    · rcases (by omega : c 2 = 0 ∨ c 2 = 1) with hc2 | hc2
      · rcases (by omega : c 5 = 0 ∨ c 5 = 1) with hc5 | hc5
        · by_contra h
          exact zmod_three_contra h 0 5 2 0 2 hc5 hc0 hc2
        · rw [← hasMonoNondegArithProg_comp_neg_iff]
          exact hasMonoNondegArithProg_seven_of_zero_one_one (by simpa using hc0)
            (by simpa [show (-1 : ZMod 7) = 6 by decide] using hc6)
            (by simpa [show (-6 : ZMod 7) = 1 by decide] using hc1)
            (by simpa [show (-2 : ZMod 7) = 5 by decide] using hc5)
      · exact hasMonoNondegArithProg_seven_of_zero_one_one hc0 hc1 hc6 hc2

/-- `ZMod 7` is cyclic progression-Ramsey for `2` colors and `3`-term progressions. -/
theorem isCyclicArithProgRamsey_seven_two_three :
    IsCyclicArithProgRamsey 7 (fun _ : Fin 2 ↦ 3) := by
  intro c
  obtain hc0 | hc0 : c 0 = 0 ∨ c 0 = 1 := by omega
  · exact hasMonoNondegArithProg_seven_of_zero hc0
  · let swap01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hswap0 : (swap01 ∘ c) 0 = 0 := by simp [swap01, hc0]
    exact (hasMonoNondegArithProg_comp_equiv swap01).mp
      (hasMonoNondegArithProg_seven_of_zero hswap0)

/-- `ZMod 8` is not cyclic progression-Ramsey for `2` colors and `3`-term progressions,
witnessed by the period-`4` coloring `x ↦ (x / 2) % 2` (`(0, 0, 1, 1, 0, 0, 1, 1)`). -/
theorem not_isCyclicArithProgRamsey_eight_two_three :
    ¬ IsCyclicArithProgRamsey 8 (fun _ : Fin 2 ↦ 3) := by
  rw [not_isCyclicArithProgRamsey_iff]
  let c : ZMod 8 → Fin 2 := fun x ↦ ⟨(x.val / 2) % 2, Nat.mod_lt _ (by omega)⟩
  refine ⟨c, ?_⟩
  rintro ⟨i, a, d, hnd, hc⟩
  obtain ⟨hd, hd2⟩ := (isNondegArithProg_three_iff a d).mp hnd
  have h01 : c a = c (a + d) := by simpa using (hc 0).trans (hc 1).symm
  have h12 : c (a + d) = c (a + 2 • d) := by simpa using (hc 1).trans (hc 2).symm
  have hcheck : ∀ a d : ZMod 8, d ≠ 0 → 2 • d ≠ 0 →
      ¬ (c a = c (a + d) ∧ c (a + d) = c (a + 2 • d)) := by decide
  exact hcheck a d hd hd2 ⟨h01, h12⟩

end SmallCyclicRamsey

end ZMod

namespace Nat

section SmallCyclicEvaluations

/-- Exact evaluation `W_c(2, 2) = 3`. -/
@[simp] theorem cyclicVanDerWaerden_two_two : cyclicVanDerWaerden 2 2 = 3 := by
  apply le_antisymm
  · exact le_trans (cyclicVanDerWaerden_le_vanDerWaerden (by omega)) (by simp)
  · have hgt : 2 < cyclicVanDerWaerden 2 2 :=
      (lt_cyclicVanDerWaerden_iff_of_two_le (by omega) le_rfl).mpr
        ⟨2, le_rfl, ZMod.not_isCyclicArithProgRamsey_two_two⟩
    omega

/-- Exact evaluation `W_c(2, 3) = 9`, forced by the `ZMod 8` period-`4` counterexample together
with `W_c(2, 3) ≤ W(2, 3) = 9`. -/
@[simp] theorem cyclicVanDerWaerden_two_three : cyclicVanDerWaerden 2 3 = 9 := by
  apply le_antisymm
  · exact le_trans (cyclicVanDerWaerden_le_vanDerWaerden (by omega)) (by simp)
  · have hgt : 8 < cyclicVanDerWaerden 2 3 :=
      (lt_cyclicVanDerWaerden_iff_of_two_le (by omega) (by omega)).mpr
        ⟨8, le_rfl, ZMod.not_isCyclicArithProgRamsey_eight_two_three⟩
    omega

/-- Nontrivial positive witness for `ZMod.HasMonoNondegArithProg` on `ZMod 8 → Fin 2`: a
surjective `2`-coloring of `ZMod 8` admitting a monochromatic nondegenerate `3`-term
progression. -/
theorem exists_surjective_hasMonoNondegArithProg_eight_two_three :
    ∃ c : ZMod 8 → Fin 2, Function.Surjective c ∧
      ZMod.HasMonoNondegArithProg 8 (fun _ : Fin 2 ↦ 3) c := by
  let c : ZMod 8 → Fin 2 := fun x ↦ if x.val < 3 then 0 else 1
  refine ⟨c, ?_, 0, 0, 1, ?_, fun u ↦ ?_⟩
  · rintro ⟨_ | _ | n, hn⟩
    · exact ⟨0, by simp [c]⟩
    · have h3 : (3 : ZMod 8).val = 3 := by decide
      exact ⟨3, by simp [c, h3]⟩
    · omega
  · exact (ZMod.isNondegArithProg_three_iff 0 1).mpr ⟨by decide, by decide⟩
  · fin_cases u <;> decide

/-- Nontrivial negative witness for `ZMod.HasMonoNondegArithProg` on `ZMod 8 → Fin 2`: a
surjective `2`-coloring of `ZMod 8` avoiding monochromatic nondegenerate `3`-term
progressions. -/
theorem exists_surjective_not_hasMonoNondegArithProg_eight_two_three :
    ∃ c : ZMod 8 → Fin 2, Function.Surjective c ∧
      ¬ ZMod.HasMonoNondegArithProg 8 (fun _ : Fin 2 ↦ 3) c := by
  let c : ZMod 8 → Fin 2 := fun x ↦ ⟨(x.val / 2) % 2, Nat.mod_lt _ (by omega)⟩
  refine ⟨c, ?_, fun ⟨i, a, d, hnd, hc⟩ ↦ ?_⟩
  · rintro ⟨_ | _ | n, hn⟩
    · exact ⟨0, by simp [c]⟩
    · have h2 : (2 : ZMod 8).val = 2 := by decide
      exact ⟨2, by simp [c, h2]⟩
    · omega
  · obtain ⟨hd, hd2⟩ := (ZMod.isNondegArithProg_three_iff a d).mp hnd
    have h01 : c a = c (a + d) := by simpa using (hc 0).trans (hc 1).symm
    have h12 : c (a + d) = c (a + 2 • d) := by simpa using (hc 1).trans (hc 2).symm
    have hcheck : ∀ a d : ZMod 8, d ≠ 0 → 2 • d ≠ 0 →
        ¬ (c a = c (a + d) ∧ c (a + d) = c (a + 2 • d)) := by decide
    exact hcheck a d hd hd2 ⟨h01, h12⟩

end SmallCyclicEvaluations

end Nat
