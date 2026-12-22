module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap

/-!
# Continued Fraction Denominators and Ostrowski Numeration

This module develops continued-fraction complete quotients, unit-interval Gauss-map iterates,
partial quotients, continuant denominators, canonical bridges to `GenContFract.gaussMap`,
`GenContFract.gaussDigit`, `GenContFract.of`, and `Real.convergent`, Ostrowski level thresholds,
and the existence and uniqueness of Ostrowski numeration representations for irrational real
parameters.

## Main declarations

- `GenContFract.cfDen`, `GenContFract.cfNum`, `GenContFract.cfNum_succ_eq_cfDen_shift`: semiring
  continuant denominator and numerator recurrences and their index-shift identity.
- `Dynamics.cfIter`, `Dynamics.cfPartQuot`, `Dynamics.cfPartQuotNat`, `Dynamics.convDen`,
  `Dynamics.convDenPred`: complete quotients, integer and natural partial quotients, and continuant
  denominators of a real parameter `α`.
- `Dynamics.fract_cfIter`, `Dynamics.cfPartQuot_succ`, `Dynamics.cfPartQuotNat_succ`,
  `Dynamics.convDen_eq_cfDen_gaussDigit`, `Dynamics.genContFract_of_s_get?`,
  `Dynamics.genContFract_of_dens_eq_convDen`, `Dynamics.den_convergent_eq_convDen`: bridges to
  `GenContFract.gaussMap`, `GenContFract.gaussDigit`, `GenContFract.of`, and `Real.convergent`.
- `Dynamics.ostrowskiThreshold`, `Dynamics.ostrowskiThreshold_strictMono`,
  `Dynamics.add_one_le_ostrowskiThreshold`: Ostrowski level thresholds and strict monotonicity for
  irrational parameters.
- `Dynamics.IsOstrowskiRep`, `Dynamics.ostrowskiLevel`, `Dynamics.ostrowskiMul`,
  `Dynamics.ostrowskiRem`, `Dynamics.isOstrowskiRep_ostrowskiLevel`,
  `Dynamics.eq_of_isOstrowskiRep`, `Dynamics.existsUnique_isOstrowskiRep`,
  `Dynamics.exists_isOstrowskiRep_and_not_isOstrowskiRep`: Ostrowski numeration representations,
  explicit extractors, existence and uniqueness for positive integers, and non-vacuity witnesses.

## References

* Lorenz Frühwirth, Manuel Hauke, *On the metric upper density of Birkhoff sums for irrational
  rotations*, arXiv:2303.15992 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GenContFract

section ContinuantSeq

variable {R : Type*} [Semiring R]

/-- Unit-interval continuant denominator sequence `q_k(b)` associated with a partial-quotient
sequence `b : ℕ → R` over a semiring `R`, satisfying `q_0(b) = 1`, `q_1(b) = b 0`, and
`q_{k+2}(b) = b (k + 1) * q_{k+1}(b) + q_k(b)`. -/
def cfDen (b : ℕ → R) : ℕ → R
  | 0 => 1
  | 1 => b 0
  | k + 2 => b (k + 1) * cfDen b (k + 1) + cfDen b k

/-- Base value `q_0(b) = 1` of the continuant denominator sequence. -/
@[simp, grind =]
theorem cfDen_zero (b : ℕ → R) : cfDen b 0 = 1 :=
  rfl

/-- First value `q_1(b) = b 0` of the continuant denominator sequence. -/
@[simp, grind =]
theorem cfDen_one (b : ℕ → R) : cfDen b 1 = b 0 :=
  rfl

/-- Two-step recurrence for the continuant denominator sequence `cfDen b`. -/
@[simp, grind =]
theorem cfDen_add_two (b : ℕ → R) (k : ℕ) :
    cfDen b (k + 2) = b (k + 1) * cfDen b (k + 1) + cfDen b k :=
  rfl

/-- `cfDen b k` depends only on the first `k` entries `b 0, …, b (k - 1)`. -/
theorem cfDen_congr {b₁ b₂ : ℕ → R} {k : ℕ} (h : ∀ j < k, b₁ j = b₂ j) :
    cfDen b₁ k = cfDen b₂ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rfl
    · exact h 0 Nat.zero_lt_one
    · rw [cfDen_add_two, cfDen_add_two, h (k + 1) (by omega),
        ih (k + 1) (by omega) fun j hj ↦ h j (by omega),
        ih k (by omega) fun j hj ↦ h j (by omega)]

/-- Continuant numerator sequence `p_n(c)` associated with a partial-quotient sequence
`c : ℕ → R` over a semiring `R`, satisfying `p_0(c) = 0`, `p_1(c) = 1`, and
`p_{n+2}(c) = c (n + 1) * p_{n+1}(c) + p_n(c)`. -/
def cfNum (c : ℕ → R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => c (n + 1) * cfNum c (n + 1) + cfNum c n

/-- Base value `p_0(c) = 0` of the continuant numerator sequence. -/
@[simp, grind =]
theorem cfNum_zero (c : ℕ → R) : cfNum c 0 = 0 :=
  rfl

/-- First value `p_1(c) = 1` of the continuant numerator sequence. -/
@[simp, grind =]
theorem cfNum_one (c : ℕ → R) : cfNum c 1 = 1 :=
  rfl

/-- Two-step recurrence for the continuant numerator sequence `cfNum c`. -/
@[simp, grind =]
theorem cfNum_add_two (c : ℕ → R) (n : ℕ) :
    cfNum c (n + 2) = c (n + 1) * cfNum c (n + 1) + cfNum c n :=
  rfl

/-- Over any semiring `R`, the `(k + 1)`-st continuant numerator `cfNum c (k + 1)` equals the
`k`-th continuant denominator `cfDen` of the shifted sequence `j ↦ c (j + 1)`. -/
theorem cfNum_succ_eq_cfDen_shift (c : ℕ → R) (k : ℕ) :
    cfNum c (k + 1) = cfDen (fun j ↦ c (j + 1)) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rfl
    · simp
    · rw [cfNum_add_two, cfDen_add_two, ih (k + 1) (by omega), ih k (by omega)]

end ContinuantSeq

/-- When every entry of `b : ℕ → ℕ` is at least `1`, every continuant denominator `cfDen b k` is
at least `1`. -/
theorem one_le_cfDen {b : ℕ → ℕ} (hb : ∀ j, 1 ≤ b j) : ∀ k, 1 ≤ cfDen b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact le_rfl
    · exact hb 0
    · rw [cfDen_add_two]
      have hk := ih k (by omega)
      omega

end GenContFract

namespace Dynamics

/-- The `k`-th complete quotient `α_k` of `α : ℝ`, defined recursively by `α_0 = α` and
`α_{k+1} = (Int.fract α_k)⁻¹` (with `0⁻¹ = 0`). -/
noncomputable def cfIter (α : ℝ) : ℕ → ℝ
  | 0 => α
  | k + 1 => (Int.fract (cfIter α k))⁻¹

/-- Initial complete quotient `α_0 = α`. -/
@[simp, grind =]
theorem cfIter_zero (α : ℝ) : cfIter α 0 = α :=
  rfl

/-- Recurrence `α_{k+1} = (Int.fract α_k)⁻¹` for complete quotients. -/
@[simp, grind =]
theorem cfIter_succ (α : ℝ) (k : ℕ) : cfIter α (k + 1) = (Int.fract (cfIter α k))⁻¹ :=
  rfl

/-- The `k`-th integer continued-fraction partial quotient `a_k(α) = ⌊α_k⌋` of `α : ℝ`. -/
noncomputable def cfPartQuot (α : ℝ) (k : ℕ) : ℤ :=
  ⌊cfIter α k⌋

/-- Definitional formula for the `k`-th integer partial quotient `cfPartQuot α k`. -/
theorem cfPartQuot_def (α : ℝ) (k : ℕ) : cfPartQuot α k = ⌊cfIter α k⌋ :=
  rfl

/-- Initial integer partial quotient `a_0(α) = ⌊α⌋`. -/
@[simp, grind =]
theorem cfPartQuot_zero (α : ℝ) : cfPartQuot α 0 = ⌊α⌋ :=
  rfl

/-- The `k`-th nonnegative continued-fraction partial quotient `max(a_k(α), 0) ∈ ℕ` of `α : ℝ`. -/
noncomputable def cfPartQuotNat (α : ℝ) (k : ℕ) : ℕ :=
  (cfPartQuot α k).toNat

/-- Definitional formula for the `k`-th natural partial quotient `cfPartQuotNat α k`. -/
theorem cfPartQuotNat_def (α : ℝ) (k : ℕ) : cfPartQuotNat α k = (cfPartQuot α k).toNat :=
  rfl

/-- Initial natural partial quotient `cfPartQuotNat α 0 = ⌊α⌋.toNat`. -/
@[simp, grind =]
theorem cfPartQuotNat_zero (α : ℝ) : cfPartQuotNat α 0 = ⌊α⌋.toNat :=
  rfl

/-- Continuant denominator `q_k(α) ∈ ℕ` of `α : ℝ`, defined as the unit-interval continuant
denominator `GenContFract.cfDen` of the shifted partial-quotient sequence
`j ↦ cfPartQuotNat α (j + 1)`. -/
noncomputable def convDen (α : ℝ) (k : ℕ) : ℕ :=
  GenContFract.cfDen (fun j ↦ cfPartQuotNat α (j + 1)) k

/-- Definitional formula for the `k`-th continuant denominator `convDen α k`. -/
theorem convDen_def (α : ℝ) (k : ℕ) :
    convDen α k = GenContFract.cfDen (fun j ↦ cfPartQuotNat α (j + 1)) k :=
  rfl

/-- Base value `q_0(α) = 1` of the continuant denominator sequence of `α`. -/
@[simp, grind =]
theorem convDen_zero (α : ℝ) : convDen α 0 = 1 :=
  rfl

/-- First value `q_1(α) = a_1(α)` of the continuant denominator sequence of `α`. -/
@[simp, grind =]
theorem convDen_one (α : ℝ) : convDen α 1 = cfPartQuotNat α 1 :=
  rfl

/-- Two-step recurrence `q_{k+2}(α) = a_{k+2}(α) q_{k+1}(α) + q_k(α)` for `convDen α`. -/
@[simp, grind =]
theorem convDen_add_two (α : ℝ) (k : ℕ) :
    convDen α (k + 2) = cfPartQuotNat α (k + 2) * convDen α (k + 1) + convDen α k :=
  rfl

/-- Shifted continuant denominator `q_{k-1}(α) ∈ ℕ` of `α : ℝ`, with `q_{-1}(α) = 0` at `k = 0`. -/
noncomputable def convDenPred (α : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => convDen α k

/-- Base value `q_{-1}(α) = 0` of the shifted continuant denominator sequence. -/
@[simp, grind =]
theorem convDenPred_zero (α : ℝ) : convDenPred α 0 = 0 :=
  rfl

/-- Shift identity `convDenPred α (k + 1) = convDen α k`. -/
@[simp, grind =]
theorem convDenPred_succ (α : ℝ) (k : ℕ) : convDenPred α (k + 1) = convDen α k :=
  rfl

/-- Two-step continuant recurrence `q_{k+1}(α) = a_{k+1}(α) q_k(α) + q_{k-1}(α)` for all `α : ℝ`
and `k : ℕ`. -/
theorem convDen_succ_eq (α : ℝ) (k : ℕ) :
    convDen α (k + 1) = cfPartQuotNat α (k + 1) * convDen α k + convDenPred α k := by
  cases k with
  | zero => simp
  | succ k => rfl

/-- Shift identity `α_{k+1}(α) = α_k((Int.fract α)⁻¹)` for complete quotients. -/
theorem cfIter_succ_eq_cfIter_inv_fract (α : ℝ) (k : ℕ) :
    cfIter α (k + 1) = cfIter (Int.fract α)⁻¹ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cfIter_succ, ih, ← cfIter_succ]

/-- For every `α : ℝ` and `k : ℕ`, the fractional part `Int.fract (cfIter α k)` coincides with the
`k`-th Gauss-map iterate `GenContFract.gaussMap^[k] (Int.fract α)`. -/
@[simp, grind =]
theorem fract_cfIter (α : ℝ) (k : ℕ) :
    Int.fract (cfIter α k) = GenContFract.gaussMap^[k] (Int.fract α) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cfIter_succ, ih, Function.iterate_succ_apply', GenContFract.gaussMap_eq_fract_inv]

/-- For every `α : ℝ` and `k : ℕ`, the `(k + 1)`-st complete quotient equals
`(GenContFract.gaussMap^[k] (Int.fract α))⁻¹`. -/
theorem cfIter_succ_eq_inv_iterate_gaussMap (α : ℝ) (k : ℕ) :
    cfIter α (k + 1) = (GenContFract.gaussMap^[k] (Int.fract α))⁻¹ := by
  rw [cfIter_succ, fract_cfIter]

/-- For every `α : ℝ` and `k : ℕ`, the `(k + 1)`-st integer partial quotient `cfPartQuot α (k + 1)`
coincides with `GenContFract.gaussDigit (GenContFract.gaussMap^[k] (Int.fract α))`. -/
theorem cfPartQuot_succ (α : ℝ) (k : ℕ) :
    cfPartQuot α (k + 1) = GenContFract.gaussDigit (GenContFract.gaussMap^[k] (Int.fract α)) := by
  rw [cfPartQuot_def, cfIter_succ_eq_inv_iterate_gaussMap, ← GenContFract.gaussDigit_eq_floor_inv]

/-- For every `α : ℝ` and `k : ℕ`, the `(k + 1)`-st natural partial quotient agrees with the
nonnegative Gauss digit
`(GenContFract.gaussDigit (GenContFract.gaussMap^[k] (Int.fract α))).toNat`. -/
theorem cfPartQuotNat_succ (α : ℝ) (k : ℕ) :
    cfPartQuotNat α (k + 1) =
      (GenContFract.gaussDigit (GenContFract.gaussMap^[k] (Int.fract α))).toNat := by
  rw [cfPartQuotNat_def, cfPartQuot_succ]

/-- For every `α : ℝ` and `k : ℕ`, `convDen α k` coincides with the `k`-th unit-interval Gauss
continuant denominator of `Int.fract α`. -/
theorem convDen_eq_cfDen_gaussDigit (α : ℝ) (k : ℕ) :
    convDen α k = GenContFract.cfDen
      (fun j ↦ (GenContFract.gaussDigit (GenContFract.gaussMap^[j] (Int.fract α))).toNat) k := by
  rw [convDen_def]
  exact GenContFract.cfDen_congr fun j _ ↦ cfPartQuotNat_succ α j

/-- If `α : ℝ` is irrational, then every complete quotient `cfIter α k` is irrational. -/
theorem irrational_cfIter {α : ℝ} (hα : Irrational α) (k : ℕ) : Irrational (cfIter α k) := by
  induction k with
  | zero => exact hα
  | succ k ih =>
    rw [cfIter_succ, Int.fract]
    exact (ih.sub_intCast ⌊cfIter α k⌋).inv

/-- If `α : ℝ` is irrational, then `1 < cfIter α (k + 1)` for every `k : ℕ`. -/
theorem one_lt_cfIter_succ {α : ℝ} (hα : Irrational α) (k : ℕ) : 1 < cfIter α (k + 1) := by
  have hpos : 0 < Int.fract (cfIter α k) :=
    lt_of_le_of_ne (Int.fract_nonneg _) fun h ↦ by
      obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h.symm
      exact irrational_cfIter hα k ⟨m, by simpa using hm⟩
  rw [cfIter_succ, one_lt_inv₀ hpos]
  exact Int.fract_lt_one _

/-- If `α : ℝ` is irrational, then `1 ≤ cfPartQuot α (k + 1)` in `ℤ` for every `k : ℕ`. -/
theorem one_le_cfPartQuot_succ {α : ℝ} (hα : Irrational α) (k : ℕ) :
    1 ≤ cfPartQuot α (k + 1) := by
  rw [cfPartQuot_def, Int.le_floor]
  exact_mod_cast (one_lt_cfIter_succ hα k).le

/-- If `α : ℝ` is irrational, then `1 ≤ cfPartQuotNat α (k + 1)` for every `k : ℕ`. -/
theorem one_le_cfPartQuotNat_succ {α : ℝ} (hα : Irrational α) (k : ℕ) :
    1 ≤ cfPartQuotNat α (k + 1) := by
  have h := one_le_cfPartQuot_succ hα k
  rw [cfPartQuotNat_def]
  omega

/-- If `α : ℝ` is irrational, then every continuant denominator satisfies `1 ≤ convDen α k`. -/
theorem one_le_convDen {α : ℝ} (hα : Irrational α) (k : ℕ) : 1 ≤ convDen α k :=
  GenContFract.one_le_cfDen (fun j ↦ one_le_cfPartQuotNat_succ hα j) k

/-- If `α : ℝ` is irrational, then the `k`-th partial fraction of `GenContFract.of α` is
`(1, cfPartQuot α (k + 1))`. -/
theorem genContFract_of_s_get? {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (GenContFract.of α).s.get? k = some ⟨1, (cfPartQuot α (k + 1) : ℝ)⟩ := by
  induction k generalizing α with
  | zero =>
    have hne : Int.fract α ≠ 0 := fun h ↦ by
      obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h
      exact hα ⟨m, by simpa using hm⟩
    exact GenContFract.of_s_head hne
  | succ k ih =>
    have hα' : Irrational (Int.fract α)⁻¹ := (hα.sub_intCast ⌊α⌋).inv
    rw [GenContFract.of_s_succ, ih hα', cfPartQuot_def, cfPartQuot_def,
      cfIter_succ_eq_cfIter_inv_fract α (k + 1)]

/-- For irrational `α : ℝ` and every `k : ℕ`, the `k`-th convergent denominator
`(GenContFract.of α).dens k` equals `(convDen α k : ℝ)`. -/
theorem genContFract_of_dens_eq_convDen {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (GenContFract.of α).dens k = (convDen α k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · rw [GenContFract.first_den_eq (genContFract_of_s_get? hα 0), convDen_one,
        cfPartQuotNat_def, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by linarith [one_le_cfPartQuot_succ hα 0])]
    · rw [GenContFract.dens_recurrence (genContFract_of_s_get? hα (k + 1))
          (ih k (by omega)) (ih (k + 1) (by omega)),
        convDen_add_two]
      have hcast : ((cfPartQuotNat α (k + 2) : ℕ) : ℝ) = (cfPartQuot α (k + 2) : ℝ) := by
        rw [cfPartQuotNat_def, ← Int.cast_natCast,
          Int.toNat_of_nonneg (by linarith [one_le_cfPartQuot_succ hα (k + 1)])]
      dsimp only
      push_cast
      rw [hcast, one_mul]

/-- For irrational `α : ℝ` and every `k : ℕ`, the reduced denominator `(α.convergent k).den` of
the `k`-th rational convergent of `α` equals `convDen α k`. -/
theorem den_convergent_eq_convDen {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (α.convergent k).den = convDen α k := by
  have h := (Real.den_convergent α k).trans (genContFract_of_dens_eq_convDen hα k)
  exact_mod_cast h

/-- Ostrowski level threshold `S_k(α) = q_k(α) + q_{k-1}(α) ∈ ℕ` of `α : ℝ` at level `k : ℕ`. -/
noncomputable def ostrowskiThreshold (α : ℝ) (k : ℕ) : ℕ :=
  convDen α k + convDenPred α k

/-- Definitional formula for the Ostrowski level threshold `ostrowskiThreshold α k`. -/
theorem ostrowskiThreshold_def (α : ℝ) (k : ℕ) :
    ostrowskiThreshold α k = convDen α k + convDenPred α k :=
  rfl

/-- Base Ostrowski threshold `S_0(α) = 1`. -/
@[simp, grind =]
theorem ostrowskiThreshold_zero (α : ℝ) : ostrowskiThreshold α 0 = 1 := by
  simp [ostrowskiThreshold_def]

/-- Recurrence `S_{k+1}(α) = S_k(α) + a_{k+1}(α) q_k(α)` for Ostrowski thresholds. -/
@[simp, grind =]
theorem ostrowskiThreshold_succ (α : ℝ) (k : ℕ) :
    ostrowskiThreshold α (k + 1) =
      ostrowskiThreshold α k + cfPartQuotNat α (k + 1) * convDen α k := by
  rw [ostrowskiThreshold_def, convDen_succ_eq, convDenPred_succ, ostrowskiThreshold_def]
  omega

/-- If `α : ℝ` is irrational, then `S_k(α) < S_{k+1}(α)` for every `k : ℕ`. -/
theorem ostrowskiThreshold_lt_succ {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ostrowskiThreshold α k < ostrowskiThreshold α (k + 1) := by
  rw [ostrowskiThreshold_succ]
  have hpos := Nat.mul_pos (one_le_cfPartQuotNat_succ hα k) (one_le_convDen hα k)
  omega

/-- If `α : ℝ` is irrational, then the threshold sequence `k ↦ S_k(α)` is strictly increasing. -/
theorem ostrowskiThreshold_strictMono {α : ℝ} (hα : Irrational α) :
    StrictMono (ostrowskiThreshold α) :=
  strictMono_nat_of_lt_succ (ostrowskiThreshold_lt_succ hα)

/-- If `α : ℝ` is irrational, then `k + 1 ≤ S_k(α)` for every `k : ℕ`. -/
theorem add_one_le_ostrowskiThreshold {α : ℝ} (hα : Irrational α) :
    ∀ k : ℕ, k + 1 ≤ ostrowskiThreshold α k
  | 0 => by simp
  | k + 1 => by
    have ih := add_one_le_ostrowskiThreshold hα k
    have h := ostrowskiThreshold_lt_succ hα k
    omega

/-- A triple `(k, μ, r) ∈ ℕ³` is an Ostrowski numeration representation of `n : ℕ` with respect to
`α : ℝ` if `n = μ * q_k(α) + q_{k-1}(α) + r`, `1 ≤ μ ≤ a_{k+1}(α)`, and `r < q_k(α)`. -/
def IsOstrowskiRep (α : ℝ) (n k μ r : ℕ) : Prop :=
  n = μ * convDen α k + convDenPred α k + r ∧
    1 ≤ μ ∧ μ ≤ cfPartQuotNat α (k + 1) ∧ r < convDen α k

/-- Definitional equality for `IsOstrowskiRep`. -/
theorem isOstrowskiRep_def (α : ℝ) (n k μ r : ℕ) :
    IsOstrowskiRep α n k μ r =
      (n = μ * convDen α k + convDenPred α k + r ∧
        1 ≤ μ ∧ μ ≤ cfPartQuotNat α (k + 1) ∧ r < convDen α k) :=
  rfl

/-- Characterization of `IsOstrowskiRep` via decomposition equation and digit bounds. -/
@[simp, grind =]
theorem isOstrowskiRep_iff {α : ℝ} {n k μ r : ℕ} :
    IsOstrowskiRep α n k μ r ↔
      n = μ * convDen α k + convDenPred α k + r ∧
        1 ≤ μ ∧ μ ≤ cfPartQuotNat α (k + 1) ∧ r < convDen α k :=
  Iff.rfl

/-- For `α = √2`, the triple `(0, 1, 0)` is an Ostrowski numeration representation of `n = 1`. -/
theorem isOstrowskiRep_sqrt_two_one : IsOstrowskiRep (√2) 1 0 1 0 :=
  ⟨by simp, le_rfl, one_le_cfPartQuotNat_succ irrational_sqrt_two 0, by simp⟩

/-- Any `n : ℕ` admitting an Ostrowski representation at level `k` satisfies `S_k(α) ≤ n`. -/
theorem IsOstrowskiRep.ostrowskiThreshold_le {α : ℝ} {n k μ r : ℕ}
    (h : IsOstrowskiRep α n k μ r) : ostrowskiThreshold α k ≤ n := by
  rcases h with ⟨rfl, hμ1, -, -⟩
  rw [ostrowskiThreshold_def]
  have hq : convDen α k ≤ μ * convDen α k := by simpa using Nat.mul_le_mul_right _ hμ1
  omega

/-- Any `n : ℕ` admitting an Ostrowski representation at level `k` satisfies `n < S_{k+1}(α)`. -/
theorem IsOstrowskiRep.lt_ostrowskiThreshold_succ {α : ℝ} {n k μ r : ℕ}
    (h : IsOstrowskiRep α n k μ r) : n < ostrowskiThreshold α (k + 1) := by
  rcases h with ⟨rfl, -, hμ2, hr⟩
  rw [ostrowskiThreshold_succ, ostrowskiThreshold_def]
  have hq := Nat.mul_le_mul_right (convDen α k) hμ2
  omega

/-- In any Ostrowski representation `(k, μ, r)` of `n`, the multiplier satisfies
`μ = (n - q_{k-1}(α)) / q_k(α)`. -/
theorem IsOstrowskiRep.mul_eq {α : ℝ} {n k μ r : ℕ} (h : IsOstrowskiRep α n k μ r) :
    μ = (n - convDenPred α k) / convDen α k := by
  rcases h with ⟨rfl, -, -, hr⟩
  have hmul := Nat.mul_comm μ (convDen α k)
  have hsub : μ * convDen α k + convDenPred α k + r - convDenPred α k =
      r + convDen α k * μ := by omega
  rw [hsub, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr, zero_add]

/-- In any Ostrowski representation `(k, μ, r)` of `n`, the remainder satisfies
`r = (n - q_{k-1}(α)) % q_k(α)`. -/
theorem IsOstrowskiRep.rem_eq {α : ℝ} {n k μ r : ℕ} (h : IsOstrowskiRep α n k μ r) :
    r = (n - convDenPred α k) % convDen α k := by
  rcases h with ⟨rfl, -, -, hr⟩
  have hmul := Nat.mul_comm μ (convDen α k)
  have hsub : μ * convDen α k + convDenPred α k + r - convDenPred α k =
      r + convDen α k * μ := by omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Every `n : ℕ` with `S_k(α) ≤ n < S_{k+1}(α)` admits an Ostrowski numeration representation at
level `k` via Euclidean quotient and remainder modulo `q_k(α)`. -/
theorem isOstrowskiRep_of_mem_Ico {α : ℝ} {n k : ℕ} (hlo : ostrowskiThreshold α k ≤ n)
    (hhi : n < ostrowskiThreshold α (k + 1)) :
    IsOstrowskiRep α n k ((n - convDenPred α k) / convDen α k)
      ((n - convDenPred α k) % convDen α k) := by
  rw [ostrowskiThreshold_def] at hlo
  rw [ostrowskiThreshold_succ, ostrowskiThreshold_def] at hhi
  have hqk : 0 < convDen α k :=
    Nat.pos_of_mul_pos_left (by omega : 0 < cfPartQuotNat α (k + 1) * _)
  have hdiv := Nat.div_add_mod (n - convDenPred α k) (convDen α k)
  have hmod := Nat.mod_lt (n - convDenPred α k) hqk
  refine ⟨?_, (Nat.le_div_iff_mul_le hqk).mpr (by omega), ?_, hmod⟩
  · have hmul := mul_comm ((n - convDenPred α k) / convDen α k) (convDen α k)
    omega
  · rw [Nat.div_le_iff_le_mul_add_pred hqk]
    have hmul := mul_comm (cfPartQuotNat α (k + 1)) (convDen α k)
    omega

/-- A triple `(k, μ, r)` is an Ostrowski representation of `n` if and only if
`S_k(α) ≤ n < S_{k+1}(α)` and `(μ, r)` are the Euclidean quotient and remainder of
`n - q_{k-1}(α)` modulo `q_k(α)`. -/
theorem isOstrowskiRep_iff_mem_Ico {α : ℝ} {n k μ r : ℕ} :
    IsOstrowskiRep α n k μ r ↔
      ostrowskiThreshold α k ≤ n ∧ n < ostrowskiThreshold α (k + 1) ∧
        μ = (n - convDenPred α k) / convDen α k ∧
        r = (n - convDenPred α k) % convDen α k :=
  ⟨fun h ↦ ⟨h.ostrowskiThreshold_le, h.lt_ostrowskiThreshold_succ, h.mul_eq, h.rem_eq⟩,
    fun ⟨hlo, hhi, hμ, hr⟩ ↦ hμ ▸ hr ▸ isOstrowskiRep_of_mem_Ico hlo hhi⟩

/-- Bounded downward search up to `m : ℕ` for the Ostrowski level `k ≤ m` satisfying
`S_k(α) ≤ n < S_{k+1}(α)`. -/
noncomputable def ostrowskiLevelAux (α : ℝ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if n < ostrowskiThreshold α (m + 1) then ostrowskiLevelAux α n m else m + 1

/-- Base case `m = 0` of the bounded Ostrowski level search `ostrowskiLevelAux`. -/
@[simp, grind =]
theorem ostrowskiLevelAux_zero (α : ℝ) (n : ℕ) : ostrowskiLevelAux α n 0 = 0 :=
  rfl

/-- Recursive step `m + 1` of the bounded Ostrowski level search `ostrowskiLevelAux`. -/
@[simp, grind =]
theorem ostrowskiLevelAux_succ (α : ℝ) (n m : ℕ) :
    ostrowskiLevelAux α n (m + 1) =
      if n < ostrowskiThreshold α (m + 1) then ostrowskiLevelAux α n m else m + 1 :=
  rfl

/-- For `1 ≤ n` and every bound `m : ℕ`, the bounded search level satisfies
`S_{ostrowskiLevelAux α n m}(α) ≤ n`. -/
theorem ostrowskiThreshold_ostrowskiLevelAux_le {α : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ∀ m : ℕ, ostrowskiThreshold α (ostrowskiLevelAux α n m) ≤ n
  | 0 => by simpa [ostrowskiLevelAux_zero] using hn
  | m + 1 => by
    rw [ostrowskiLevelAux_succ]
    split_ifs with h
    · exact ostrowskiThreshold_ostrowskiLevelAux_le hn m
    · exact Nat.le_of_not_lt h

/-- If `n < S_{m+1}(α)`, then the bounded search level satisfies
`n < S_{ostrowskiLevelAux α n m + 1}(α)`. -/
theorem lt_ostrowskiThreshold_ostrowskiLevelAux_succ {α : ℝ} {n : ℕ} :
    ∀ {m : ℕ}, n < ostrowskiThreshold α (m + 1) →
      n < ostrowskiThreshold α (ostrowskiLevelAux α n m + 1)
  | 0, hlt => by simpa [ostrowskiLevelAux_zero] using hlt
  | m + 1, hlt => by
    rw [ostrowskiLevelAux_succ]
    split_ifs with h
    · exact lt_ostrowskiThreshold_ostrowskiLevelAux_succ h
    · exact hlt

/-- The Ostrowski numeration level `k_Ost(α, n) ∈ ℕ` of `n : ℕ` with respect to `α : ℝ`. -/
noncomputable def ostrowskiLevel (α : ℝ) (n : ℕ) : ℕ :=
  ostrowskiLevelAux α n n

/-- Definitional formula for `ostrowskiLevel α n`. -/
theorem ostrowskiLevel_def (α : ℝ) (n : ℕ) : ostrowskiLevel α n = ostrowskiLevelAux α n n :=
  rfl

/-- The Ostrowski level of `0` is `0`. -/
@[simp, grind =]
theorem ostrowskiLevel_zero (α : ℝ) : ostrowskiLevel α 0 = 0 :=
  rfl

/-- The Ostrowski numeration multiplier `c_Ost(α, n) ∈ ℕ` of `n : ℕ` with respect to `α : ℝ`. -/
noncomputable def ostrowskiMul (α : ℝ) (n : ℕ) : ℕ :=
  (n - convDenPred α (ostrowskiLevel α n)) / convDen α (ostrowskiLevel α n)

/-- Definitional formula for `ostrowskiMul α n`. -/
theorem ostrowskiMul_def (α : ℝ) (n : ℕ) :
    ostrowskiMul α n =
      (n - convDenPred α (ostrowskiLevel α n)) / convDen α (ostrowskiLevel α n) :=
  rfl

/-- The Ostrowski multiplier of `0` is `0`. -/
@[simp, grind =]
theorem ostrowskiMul_zero (α : ℝ) : ostrowskiMul α 0 = 0 := by
  simp [ostrowskiMul_def]

/-- The Ostrowski numeration remainder `r_Ost(α, n) ∈ ℕ` of `n : ℕ` with respect to `α : ℝ`. -/
noncomputable def ostrowskiRem (α : ℝ) (n : ℕ) : ℕ :=
  (n - convDenPred α (ostrowskiLevel α n)) % convDen α (ostrowskiLevel α n)

/-- Definitional formula for `ostrowskiRem α n`. -/
theorem ostrowskiRem_def (α : ℝ) (n : ℕ) :
    ostrowskiRem α n =
      (n - convDenPred α (ostrowskiLevel α n)) % convDen α (ostrowskiLevel α n) :=
  rfl

/-- The Ostrowski remainder of `0` is `0`. -/
@[simp, grind =]
theorem ostrowskiRem_zero (α : ℝ) : ostrowskiRem α 0 = 0 := by
  simp [ostrowskiRem_def]

/-- For irrational `α : ℝ` and every positive integer `1 ≤ n`, the triple
`(ostrowskiLevel α n, ostrowskiMul α n, ostrowskiRem α n)` is an Ostrowski numeration
representation of `n`. -/
theorem isOstrowskiRep_ostrowskiLevel {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    IsOstrowskiRep α n (ostrowskiLevel α n) (ostrowskiMul α n) (ostrowskiRem α n) := by
  have h1 := add_one_le_ostrowskiThreshold hα n
  have h2 := ostrowskiThreshold_lt_succ hα n
  rw [ostrowskiMul_def, ostrowskiRem_def, ostrowskiLevel_def]
  exact isOstrowskiRep_of_mem_Ico (ostrowskiThreshold_ostrowskiLevelAux_le hn n)
    (lt_ostrowskiThreshold_ostrowskiLevelAux_succ (by omega))

/-- For irrational `α : ℝ`, any two Ostrowski representations of the same integer `n : ℕ` are
equal. -/
theorem eq_of_isOstrowskiRep {α : ℝ} (hα : Irrational α) {n k₁ μ₁ r₁ k₂ μ₂ r₂ : ℕ}
    (h₁ : IsOstrowskiRep α n k₁ μ₁ r₁) (h₂ : IsOstrowskiRep α n k₂ μ₂ r₂) :
    (k₁, μ₁, r₁) = (k₂, μ₂, r₂) := by
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := (ostrowskiThreshold_strictMono hα).monotone (Nat.add_one_le_iff.mpr hlt)
      have hlo := h₂.ostrowskiThreshold_le
      have hhi := h₁.lt_ostrowskiThreshold_succ
      omega
    · have hm := (ostrowskiThreshold_strictMono hα).monotone (Nat.add_one_le_iff.mpr hgt)
      have hlo := h₁.ostrowskiThreshold_le
      have hhi := h₂.lt_ostrowskiThreshold_succ
      omega
  subst hk
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨rfl, h₁.mul_eq.trans h₂.mul_eq.symm, h₁.rem_eq.trans h₂.rem_eq.symm⟩

/-- For irrational `α : ℝ`, the level `k` of any Ostrowski representation of `n` equals
`ostrowskiLevel α n`. -/
theorem IsOstrowskiRep.level_eq {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (h : IsOstrowskiRep α n k μ r) : k = ostrowskiLevel α n := by
  have h0 := ostrowskiThreshold_zero α
  have hm := (ostrowskiThreshold_strictMono hα).monotone (Nat.zero_le k)
  have hlo := h.ostrowskiThreshold_le
  have hn : 1 ≤ n := by omega
  exact congrArg Prod.fst (eq_of_isOstrowskiRep hα h (isOstrowskiRep_ostrowskiLevel hα hn))

/-- For irrational `α : ℝ` and every positive integer `1 ≤ n`, there exists a unique triple
`(k, μ, r) ∈ ℕ³` forming an Ostrowski numeration representation of `n`. -/
theorem existsUnique_isOstrowskiRep {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    ∃! p : ℕ × ℕ × ℕ, IsOstrowskiRep α n p.1 p.2.1 p.2.2 :=
  ⟨(ostrowskiLevel α n, ostrowskiMul α n, ostrowskiRem α n), isOstrowskiRep_ostrowskiLevel hα hn,
    fun ⟨_, _, _⟩ h ↦ eq_of_isOstrowskiRep hα h (isOstrowskiRep_ostrowskiLevel hα hn)⟩

/-- The integer `0` admits no Ostrowski numeration representation for any `α : ℝ` and any
`k, μ, r : ℕ`. -/
theorem not_isOstrowskiRep_zero (α : ℝ) (k μ r : ℕ) : ¬ IsOstrowskiRep α 0 k μ r := by
  rintro ⟨heq, hμ, -, hr⟩
  have hpos : 0 < μ * convDen α k := Nat.mul_pos hμ (Nat.zero_lt_of_lt hr)
  omega

/-- Non-vacuity and non-tautology witness on `ℝ`: `IsOstrowskiRep (√2)` is satisfiable for positive
`n` and refutable at `n = 0`. -/
theorem exists_isOstrowskiRep_and_not_isOstrowskiRep :
    (∃ n k μ r : ℕ, IsOstrowskiRep (√2) n k μ r) ∧
      ∃ n k μ r : ℕ, ¬ IsOstrowskiRep (√2) n k μ r :=
  ⟨⟨1, 0, 1, 0, isOstrowskiRep_sqrt_two_one⟩, ⟨0, 0, 1, 0, not_isOstrowskiRep_zero (√2) 0 1 0⟩⟩

end Dynamics
