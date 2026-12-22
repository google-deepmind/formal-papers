module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Thue's Lemma and Least Nonnegative Modular Residues

This module formalizes Thue's pigeonhole congruence lemma and its least-nonnegative-residue
minimum formulation using `ZMod.val` on integer casts `((n : ℤ) : ZMod m).val`:

1. **Least nonnegative residue API**: characterization `PaperLib.ZMod.intCast_val_modEq` of
   `((n : ℤ) : ZMod m).val`, uniqueness `PaperLib.ZMod.val_intCast_eq_of_lt`, and coprime
   nonvanishing `PaperLib.ZMod.val_intCast_pos_of_coprime`.
2. **Pigeonhole congruence**: `PaperLib.Int.exists_thue_pigeonhole_congruence` establishes the
   box-counting bound `(m.sqrt + 1) * ((m - 1).sqrt + 1) > m` and produces nonzero `(x, y)`
   with `x.natAbs ≤ m.sqrt`, `y.natAbs ≤ (m - 1).sqrt`, and `a * x ≡ y [ZMOD m]`.
3. **Thue's lemma**: `PaperLib.Int.exists_thue_congruence`,
   `PaperLib.ZMod.exists_thue_val_intCast_lt_sqrt`, `PaperLib.ZMod.thue_min_val_intCast_lt_sqrt`,
   and `PaperLib.ZMod.thue_min_val_intCast_pos` establish
   `min_{1 ≤ |x| ≤ √m} ((a * x : ℤ) : ZMod m).val < √m` for every `m ≥ 2` and `a : ℤ`, with
   positive residue whenever `IsCoprime a m`.
4. **Sharpness checks**: `PaperLib.ZMod.thue_sharpness_noncoprime_four` and
   `PaperLib.ZMod.thue_sharpness_modulus_one` (with a local square-modulus sanity `example`).

## Main declarations

- `PaperLib.ZMod.intCast_val_modEq`, `PaperLib.ZMod.val_intCast_eq_of_lt`,
  `PaperLib.ZMod.val_intCast_pos_of_coprime`: least nonnegative residue characterization,
  uniqueness, and coprime positivity.
- `PaperLib.Int.exists_thue_pigeonhole_congruence`, `PaperLib.Int.exists_thue_congruence`:
  pigeonhole congruence modulo `m` and Thue's coprime integer congruence.
- `PaperLib.ZMod.thueSearchDomain`, `PaperLib.ZMod.thueSearchDomain_def`,
  `PaperLib.ZMod.mem_thueSearchDomain_natAbs_iff`, `PaperLib.ZMod.mem_thueSearchDomain_iff`,
  `PaperLib.ZMod.thueSearchDomain_nonempty`: finite search domain `{x : ℤ | 1 ≤ |x| ≤ √m}`.
- `PaperLib.ZMod.exists_thue_val_intCast_lt_sqrt`, `PaperLib.ZMod.thue_min_val_intCast_lt_sqrt`,
  `PaperLib.ZMod.thue_min_val_intCast_pos`: existential and minimum forms of Thue's inequality.
- `PaperLib.ZMod.thue_sharpness_noncoprime_four`, `PaperLib.ZMod.thue_sharpness_modulus_one`:
  hypothesis-sharpness checks.

## References

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, Oxford, 2008. doi:10.1093/oso/9780199219858.001.0001
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*,
  Springer-Verlag, New York, 1982. doi:10.1007/978-1-4757-1779-2
- T. M. Apostol, *Introduction to Analytic Number Theory*,
  Springer-Verlag, New York, 1976. doi:10.1007/978-3-662-28579-4
* Gennady Bachman, *An Unimaginative Proof of Fermat's Two Squares Theorem*, arXiv:2508.10234
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ZMod

/-! ### Least Nonnegative Residue API -/

/-- The integer cast of `((n : ℤ) : ZMod m).val` is congruent to `n` modulo `m`. -/
theorem intCast_val_modEq {m : ℕ} [NeZero m] (n : ℤ) :
    (((n : _root_.ZMod m).val : ℕ) : ℤ) ≡ n [ZMOD m] := by
  rw [_root_.ZMod.val_intCast]
  exact _root_.Int.mod_modEq n (m : ℤ)

/-- Uniqueness of the least nonnegative residue: if `r < m` and `(r : ℤ) ≡ n [ZMOD m]`, then
`((n : ℤ) : ZMod m).val = r`. -/
theorem val_intCast_eq_of_lt {m r : ℕ} [NeZero m] (hr : r < m) {n : ℤ}
    (hmod : (r : ℤ) ≡ n [ZMOD m]) : ((n : _root_.ZMod m).val) = r := by
  have h1 : (((n : _root_.ZMod m).val : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD m] :=
    (intCast_val_modEq n).trans hmod.symm
  have hdvd : (m : ℤ) ∣ (((n : _root_.ZMod m).val : ℤ) - (r : ℤ)) :=
    _root_.Int.modEq_iff_dvd.mp h1.symm
  have hlt : |(((n : _root_.ZMod m).val : ℤ) - (r : ℤ))| < m := by
    have hv := _root_.ZMod.val_lt (n : _root_.ZMod m)
    rw [abs_lt]
    omega
  have hzero := _root_.Int.eq_zero_of_abs_lt_dvd hdvd hlt
  omega

/-- If `a` is coprime to `m ≥ 2` and `x ≠ 0` satisfies `x.natAbs < m`, then the least nonnegative
residue of `a * x` modulo `m` is strictly positive. -/
theorem val_intCast_pos_of_coprime {m : ℕ} (hm : 2 ≤ m) {a x : ℤ} (ha : IsCoprime a m)
    (hx0 : x ≠ 0) (hxlt : x.natAbs < m) :
    0 < ((a * x : ℤ) : _root_.ZMod m).val := by
  have : NeZero m := ⟨by omega⟩
  rw [Nat.pos_iff_ne_zero]
  intro hzero
  have hdvd_ax : (m : ℤ) ∣ a * x := by
    rw [← _root_.ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := _root_.ZMod.natCast_zmod_val ((a * x : ℤ) : _root_.ZMod m)
    rw [hzero, Nat.cast_zero] at this
    exact this.symm
  have hdvd_x : (m : ℤ) ∣ x := ha.symm.dvd_of_dvd_mul_left hdvd_ax
  have hlt : |x| < m := by
    rw [← _root_.Int.natCast_natAbs]
    exact_mod_cast hxlt
  exact hx0 (_root_.Int.eq_zero_of_abs_lt_dvd hdvd_x hlt)

end PaperLib.ZMod

namespace PaperLib.Int

/-! ### Pigeonhole Congruence and Thue's Lemma -/

private lemma thue_box_card_gt (m : ℕ) (hm : 1 ≤ m) :
    m < (m.sqrt + 1) * ((m - 1).sqrt + 1) := by
  have h1 : m < (m.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' m
  have hle : (m - 1).sqrt ≤ m.sqrt := Nat.sqrt_le_sqrt (Nat.sub_le m 1)
  by_cases hsq : m.sqrt ^ 2 = m
  · have hpos : 0 < m.sqrt := Nat.sqrt_pos.mpr hm
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hm_eq : m = (r + 1) ^ 2 := by rw [← hsq, hr]
    have hsqrt_lt : (m - 1).sqrt < m.sqrt := Nat.sqrt_lt'.mpr (by omega)
    have hr_le : r ≤ (m - 1).sqrt := by
      rw [Nat.le_sqrt', hm_eq]
      have hle_sub : r ^ 2 + 1 ≤ (r + 1) ^ 2 := by nlinarith
      omega
    have hsucc_eq : (m - 1).sqrt + 1 = m.sqrt := by omega
    rw [hsucc_eq, hr, hm_eq]
    nlinarith
  · have hlt : m.sqrt ^ 2 < m := lt_of_le_of_ne (Nat.sqrt_le' m) hsq
    have hle_m1 : m.sqrt ^ 2 ≤ m - 1 := Nat.le_pred_of_lt hlt
    have hsqrt_ge : m.sqrt ≤ (m - 1).sqrt := Nat.le_sqrt'.mpr hle_m1
    have heq : (m - 1).sqrt = m.sqrt := le_antisymm hle hsqrt_ge
    rw [heq, ← pow_two]
    exact h1

/-- Pigeonhole step for Thue's lemma: for any `m ≥ 1` and `a : ℤ`, there exist `(x, y) ≠ (0, 0)`
with `x.natAbs ≤ m.sqrt`, `y.natAbs ≤ (m - 1).sqrt`, and `a * x ≡ y [ZMOD m]`. -/
theorem exists_thue_pigeonhole_congruence {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x.natAbs ≤ m.sqrt ∧ y.natAbs ≤ (m - 1).sqrt ∧
      a * x ≡ y [ZMOD m] := by
  have : NeZero m := ⟨by omega⟩
  let R₁ := m.sqrt
  let R₂ := (m - 1).sqrt
  let B : Finset (ℕ × ℕ) := Finset.Icc 0 R₁ ×ˢ Finset.Icc 0 R₂
  have hBcard : Fintype.card (_root_.ZMod m) < B.card := by
    rw [_root_.ZMod.card m, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    simpa only [Nat.sub_zero] using thue_box_card_gt m hm
  let f : ℕ × ℕ → _root_.ZMod m :=
    fun p ↦ ((a * (p.1 : ℤ) - (p.2 : ℤ) : ℤ) : _root_.ZMod m)
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hBcard (fun _ _ ↦ Finset.mem_univ _)
  have hp₁' : p₁.1 ≤ R₁ ∧ p₁.2 ≤ R₂ := by
    simpa [B, Finset.mem_product, Finset.mem_Icc] using hp₁
  have hp₂' : p₂.1 ≤ R₁ ∧ p₂.2 ≤ R₂ := by
    simpa [B, Finset.mem_product, Finset.mem_Icc] using hp₂
  refine ⟨(p₁.1 : ℤ) - (p₂.1 : ℤ), (p₁.2 : ℤ) - (p₂.2 : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra hzero
    push Not at hzero
    apply hne
    ext <;> omega
  · have : |(p₁.1 : ℤ) - (p₂.1 : ℤ)| ≤ R₁ := by rw [abs_le]; omega
    omega
  · have : |(p₁.2 : ℤ) - (p₂.2 : ℤ)| ≤ R₂ := by rw [abs_le]; omega
    omega
  · rw [_root_.Int.modEq_iff_dvd, ← _root_.ZMod.intCast_zmod_eq_zero_iff_dvd]
    calc
      (((p₁.2 : ℤ) - (p₂.2 : ℤ) - a * ((p₁.1 : ℤ) - (p₂.1 : ℤ)) : ℤ) : _root_.ZMod m)
          = f p₂ - f p₁ := by
        dsimp only [f]
        push_cast
        ring
      _ = 0 := sub_eq_zero.mpr hfeq.symm

/-- **Thue's Lemma**: for every modulus `m ≥ 2` and integer `a` coprime to `m`, there exist
nonzero integers `x, y` with `1 ≤ x.natAbs ≤ m.sqrt`, `1 ≤ y.natAbs ≤ (m - 1).sqrt` (in
particular `(y.natAbs : ℝ) < Real.sqrt m`), and `a * x ≡ y [ZMOD m]`. -/
theorem exists_thue_congruence {m : ℕ} (hm : 2 ≤ m) {a : ℤ} (ha : IsCoprime a m) :
    ∃ x y : ℤ, 1 ≤ x.natAbs ∧ x.natAbs ≤ m.sqrt ∧
      1 ≤ y.natAbs ∧ y.natAbs ≤ (m - 1).sqrt ∧ a * x ≡ y [ZMOD m] := by
  obtain ⟨x, y, hne, hx, hy, hmod⟩ := exists_thue_pigeonhole_congruence (m := m) (by omega) a
  have hxlt : x.natAbs < m := lt_of_le_of_lt hx (Nat.sqrt_lt_self (by omega))
  have hylt : y.natAbs < m := by
    have hs : (m - 1).sqrt ≤ m.sqrt := Nat.sqrt_le_sqrt (Nat.sub_le m 1)
    exact lt_of_le_of_lt (le_trans hy hs) (Nat.sqrt_lt_self (by omega))
  have hx0 : x ≠ 0 := by
    intro hxzero
    rw [hxzero, mul_zero] at hmod
    have hdvd : (m : ℤ) ∣ y := _root_.Int.modEq_zero_iff_dvd.mp hmod.symm
    have hya : |y| < m := by
      rw [← _root_.Int.natCast_natAbs]
      exact_mod_cast hylt
    have hy0 : y = 0 := _root_.Int.eq_zero_of_abs_lt_dvd hdvd hya
    rcases hne with h | h <;> contradiction
  have hy0 : y ≠ 0 := by
    intro hyzero
    rw [hyzero] at hmod
    have hdvd : (m : ℤ) ∣ a * x := _root_.Int.modEq_zero_iff_dvd.mp hmod
    have hdvd_x : (m : ℤ) ∣ x := ha.symm.dvd_of_dvd_mul_left hdvd
    have hxa : |x| < m := by
      rw [← _root_.Int.natCast_natAbs]
      exact_mod_cast hxlt
    exact hx0 (_root_.Int.eq_zero_of_abs_lt_dvd hdvd_x hxa)
  exact ⟨x, y, _root_.Int.natAbs_pos.mpr hx0, hx, _root_.Int.natAbs_pos.mpr hy0, hy, hmod⟩

end PaperLib.Int

namespace PaperLib.ZMod

/-! ### Least-Residue Minimum Formulation of Thue's Lemma -/

/-- The finite symmetric nonzero search domain `{x : ℤ | 1 ≤ |x| ≤ ⌊√m⌋}`. -/
@[expose]
def thueSearchDomain (m : ℕ) : Finset ℤ :=
  (Finset.Icc (-(m.sqrt : ℤ)) (m.sqrt : ℤ)).erase 0

/-- Definitional unfolding of `PaperLib.ZMod.thueSearchDomain`. -/
theorem thueSearchDomain_def (m : ℕ) :
    thueSearchDomain m = (Finset.Icc (-(m.sqrt : ℤ)) (m.sqrt : ℤ)).erase 0 := by
  unfold thueSearchDomain
  rfl

/-- Membership in `PaperLib.ZMod.thueSearchDomain m` in terms of `x.natAbs ≤ m.sqrt`. -/
@[simp]
theorem mem_thueSearchDomain_natAbs_iff {m : ℕ} {x : ℤ} :
    x ∈ thueSearchDomain m ↔ 1 ≤ x.natAbs ∧ x.natAbs ≤ m.sqrt := by
  rw [thueSearchDomain_def, Finset.mem_erase, Finset.mem_Icc]
  omega

/-- Membership in `PaperLib.ZMod.thueSearchDomain m` matches `1 ≤ |x|` and `(|x| : ℝ) ≤ √m`. -/
theorem mem_thueSearchDomain_iff {m : ℕ} {x : ℤ} :
    x ∈ thueSearchDomain m ↔ 1 ≤ x.natAbs ∧ (x.natAbs : ℝ) ≤ Real.sqrt m := by
  rw [mem_thueSearchDomain_natAbs_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    calc
      (x.natAbs : ℝ) ≤ (m.sqrt : ℝ) := by exact_mod_cast h
      _ ≤ Real.sqrt m := Real.nat_sqrt_le_real_sqrt
  · intro h
    have hsq : (x.natAbs : ℝ) ^ 2 ≤ (m : ℝ) :=
      (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp h
    have hsq_nat : x.natAbs ^ 2 ≤ m := by exact_mod_cast hsq
    exact Nat.le_sqrt'.mpr hsq_nat

/-- For `1 ≤ m`, `PaperLib.ZMod.thueSearchDomain m` is nonempty (containing `1`). -/
theorem thueSearchDomain_nonempty {m : ℕ} (hm : 1 ≤ m) :
    (thueSearchDomain m).Nonempty := by
  refine ⟨1, mem_thueSearchDomain_natAbs_iff.mpr ⟨le_rfl, ?_⟩⟩
  exact Nat.succ_le_of_lt (Nat.sqrt_pos.mpr hm)

private lemma natCast_sqrt_pred_lt_real_sqrt {m : ℕ} (hm : 1 ≤ m) :
    (((m - 1).sqrt : ℕ) : ℝ) < Real.sqrt m := by
  rw [Real.lt_sqrt (Nat.cast_nonneg _)]
  have hsq : (m - 1).sqrt ^ 2 ≤ m - 1 := Nat.sqrt_le' (m - 1)
  have hlt : (m - 1).sqrt ^ 2 < m := by omega
  exact_mod_cast hlt

/-- **Thue's Lemma (existential least-residue form)**: for every modulus `m ≥ 2` and integer `a`
coprime to `m`, there exists `x ∈ PaperLib.ZMod.thueSearchDomain m` (so `1 ≤ |x| ≤ √m`) such that
`1 ≤ ((a * x : ℤ) : ZMod m).val` and `(((a * x : ℤ) : ZMod m).val : ℝ) < Real.sqrt m`. -/
theorem exists_thue_val_intCast_lt_sqrt {m : ℕ} (hm : 2 ≤ m) {a : ℤ} (ha : IsCoprime a m) :
    ∃ x ∈ thueSearchDomain m,
      1 ≤ ((a * x : ℤ) : _root_.ZMod m).val ∧
      (((a * x : ℤ) : _root_.ZMod m).val : ℝ) < Real.sqrt m := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨x₀, y₀, hx1, hx2, hy1, hy2, hmod⟩ := PaperLib.Int.exists_thue_congruence hm ha
  have hsm : (m - 1).sqrt < m := by
    have hle : (m - 1).sqrt ≤ m.sqrt := Nat.sqrt_le_sqrt (Nat.sub_le m 1)
    exact lt_of_le_of_lt hle (Nat.sqrt_lt_self (by omega))
  have hy_lt : y₀.natAbs < m := lt_of_le_of_lt hy2 hsm
  have hy_real : (y₀.natAbs : ℝ) < Real.sqrt m :=
    lt_of_le_of_lt (by exact_mod_cast hy2) (natCast_sqrt_pred_lt_real_sqrt (by omega))
  by_cases hy0 : 0 ≤ y₀
  · have hmod' : (y₀.natAbs : ℤ) ≡ a * x₀ [ZMOD m] := by
      rw [_root_.Int.natAbs_of_nonneg hy0]
      exact hmod.symm
    refine ⟨x₀, mem_thueSearchDomain_natAbs_iff.mpr ⟨hx1, hx2⟩, ?_, ?_⟩
    · rw [val_intCast_eq_of_lt hy_lt hmod']
      exact hy1
    · rw [val_intCast_eq_of_lt hy_lt hmod']
      exact hy_real
  · have hmod' : (y₀.natAbs : ℤ) ≡ a * (-x₀) [ZMOD m] := by
      have hyabs : (y₀.natAbs : ℤ) = -y₀ := by omega
      rw [hyabs, mul_neg]
      exact hmod.neg.symm
    refine ⟨-x₀, mem_thueSearchDomain_natAbs_iff.mpr ⟨by simpa using hx1, by simpa using hx2⟩,
      ?_, ?_⟩
    · rw [val_intCast_eq_of_lt hy_lt hmod']
      exact hy1
    · rw [val_intCast_eq_of_lt hy_lt hmod']
      exact hy_real

/-- **Thue's Lemma (minimum least-residue inequality)**: for every integer `m ≥ 2` and every
integer `a : ℤ`, the minimum of `((a * x : ℤ) : ZMod m).val` over
`x ∈ PaperLib.ZMod.thueSearchDomain m` is strictly less than `Real.sqrt m`. -/
theorem thue_min_val_intCast_lt_sqrt {m : ℕ} (hm : 2 ≤ m) (a : ℤ) :
    (((thueSearchDomain m).inf' (thueSearchDomain_nonempty (by omega))
      fun x ↦ ((a * x : ℤ) : _root_.ZMod m).val : ℕ) : ℝ) < Real.sqrt m := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨x₀, y₀, hne, hx, hy, hmod⟩ :=
    PaperLib.Int.exists_thue_pigeonhole_congruence (m := m) (by omega) a
  have hsm : (m - 1).sqrt < m := by
    have hle : (m - 1).sqrt ≤ m.sqrt := Nat.sqrt_le_sqrt (Nat.sub_le m 1)
    exact lt_of_le_of_lt hle (Nat.sqrt_lt_self (by omega))
  have hy_lt : y₀.natAbs < m := lt_of_le_of_lt hy hsm
  have hy_real : (y₀.natAbs : ℝ) < Real.sqrt m :=
    lt_of_le_of_lt (by exact_mod_cast hy) (natCast_sqrt_pred_lt_real_sqrt (by omega))
  have hx0 : x₀ ≠ 0 := by
    intro hxzero
    rw [hxzero, mul_zero] at hmod
    have hdvd : (m : ℤ) ∣ y₀ := _root_.Int.modEq_zero_iff_dvd.mp hmod.symm
    have hya : |y₀| < m := by
      rw [← _root_.Int.natCast_natAbs]
      exact_mod_cast hy_lt
    have hy0 : y₀ = 0 := _root_.Int.eq_zero_of_abs_lt_dvd hdvd hya
    rcases hne with h | h <;> contradiction
  have hx1 : 1 ≤ x₀.natAbs := _root_.Int.natAbs_pos.mpr hx0
  have hmem : ∀ z ∈ thueSearchDomain m,
      ((thueSearchDomain m).inf' (thueSearchDomain_nonempty (by omega))
        fun x ↦ ((a * x : ℤ) : _root_.ZMod m).val) ≤ ((a * z : ℤ) : _root_.ZMod m).val :=
    fun z hz ↦ Finset.inf'_le (fun x ↦ ((a * x : ℤ) : _root_.ZMod m).val) hz
  by_cases hy0 : 0 ≤ y₀
  · have hval : ((a * x₀ : ℤ) : _root_.ZMod m).val = y₀.natAbs :=
      val_intCast_eq_of_lt hy_lt (by rw [_root_.Int.natAbs_of_nonneg hy0]; exact hmod.symm)
    have hinf := hmem x₀ (mem_thueSearchDomain_natAbs_iff.mpr ⟨hx1, hx⟩)
    rw [hval] at hinf
    exact lt_of_le_of_lt (by exact_mod_cast hinf) hy_real
  · have hmod' : (y₀.natAbs : ℤ) ≡ a * (-x₀) [ZMOD m] := by
      have hyabs : (y₀.natAbs : ℤ) = -y₀ := by omega
      rw [hyabs, mul_neg]
      exact hmod.neg.symm
    have hval : ((a * (-x₀) : ℤ) : _root_.ZMod m).val = y₀.natAbs :=
      val_intCast_eq_of_lt hy_lt hmod'
    have hinf := hmem (-x₀) (mem_thueSearchDomain_natAbs_iff.mpr ⟨by simpa using hx1,
      by simpa using hx⟩)
    rw [hval] at hinf
    exact lt_of_le_of_lt (by exact_mod_cast hinf) hy_real

/-- When `IsCoprime a m` (`m ≥ 2`), the minimum of `((a * x : ℤ) : ZMod m).val` over
`x ∈ PaperLib.ZMod.thueSearchDomain m` is at least `1`. -/
theorem thue_min_val_intCast_pos {m : ℕ} (hm : 2 ≤ m) {a : ℤ} (ha : IsCoprime a m) :
    1 ≤ (thueSearchDomain m).inf' (thueSearchDomain_nonempty (by omega))
      fun x ↦ ((a * x : ℤ) : _root_.ZMod m).val := by
  rw [Finset.le_inf'_iff]
  intro x hx
  rw [mem_thueSearchDomain_natAbs_iff] at hx
  have hx0 : x ≠ 0 := by omega
  have hsm : m.sqrt < m := Nat.sqrt_lt_self (by omega)
  exact val_intCast_pos_of_coprime hm ha hx0 (lt_of_le_of_lt hx.2 hsm)

/-! ### Square-Modulus Witness and Sharpness Counterexamples -/

/- Concrete square-modulus sanity check: for `m = 9` and `a = 4`, `x = -2` lies in
`PaperLib.ZMod.thueSearchDomain 9` and has `((4 * (-2) : ℤ) : ZMod 9).val = 1 < Real.sqrt 9`. -/
example :
    (-2 : ℤ) ∈ thueSearchDomain 9 ∧
      ((4 * (-2 : ℤ) : ℤ) : _root_.ZMod 9).val = 1 ∧
      (((4 * (-2 : ℤ) : ℤ) : _root_.ZMod 9).val : ℝ) < Real.sqrt 9 := by
  have hsqrt9 : Nat.sqrt 9 = 3 := Nat.eq_sqrt.mpr (by norm_num) |>.symm
  have hmem : (-2 : ℤ) ∈ thueSearchDomain 9 := by
    rw [mem_thueSearchDomain_natAbs_iff, hsqrt9]
    norm_num
  have hval : ((4 * (-2 : ℤ) : ℤ) : _root_.ZMod 9).val = 1 := by decide
  refine ⟨hmem, hval, ?_⟩
  rw [hval, Nat.cast_one, Real.lt_sqrt (by norm_num)]
  norm_num

/-- Sharpness of coprimality in `PaperLib.ZMod.exists_thue_val_intCast_lt_sqrt`: for `m = 4` and
`a = 2`, no `x ∈ PaperLib.ZMod.thueSearchDomain 4` satisfies
`1 ≤ ((2 * x : ℤ) : ZMod 4).val < 2`. -/
theorem thue_sharpness_noncoprime_four :
    ¬ ∃ x ∈ thueSearchDomain 4,
      1 ≤ ((2 * x : ℤ) : _root_.ZMod 4).val ∧ ((2 * x : ℤ) : _root_.ZMod 4).val < 2 := by
  rintro ⟨x, hx, h1, h2⟩
  have hsqrt4 : Nat.sqrt 4 = 2 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  rw [mem_thueSearchDomain_natAbs_iff, hsqrt4] at hx
  have hx_cases : x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx_cases with rfl | rfl | rfl | rfl <;> revert h1 h2 <;> decide

/-- Sharpness of `2 ≤ m` for positive residues: for `m = 1` and `a = 1`, no `x : ℤ` satisfies
`1 ≤ ((1 * x : ℤ) : ZMod 1).val`. -/
theorem thue_sharpness_modulus_one :
    ¬ ∃ x : ℤ, 1 ≤ ((1 * x : ℤ) : _root_.ZMod 1).val := by
  rintro ⟨x, hx⟩
  have h0 : ((1 * x : ℤ) : _root_.ZMod 1).val = 0 := Nat.lt_one_iff.mp (_root_.ZMod.val_lt _)
  omega

end PaperLib.ZMod
