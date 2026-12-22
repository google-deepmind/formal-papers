module

public import PaperLib.Dynamics.ConformalIFS.NonAutonomous.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Lower Topological Pressure and Bowen Dimension for Non-Autonomous Conformal IFS

This module develops level-`len` partition sums, lower topological pressure, the Bowen dimension,
the subexponential alphabet growth condition, and concrete non-vacuity witnesses for non-autonomous
conformal iterated function systems (NCIFSs), following Rempe-Gillen and Urbański (2016) under
standard Lean axioms:

1. **Partition sums**: `Dynamics.ncifsPartition` over `SegWord I m len` in `ℝ≥0∞`, block splitting
   and product factorizations (`ncifsPartition_append_le`, `le_ncifsPartition_append`,
   `ncifsPartition_le_prod`, `le_ncifsPartition_prod`), and comparison between `X` and `V`.
2. **Lower topological pressure**: `Dynamics.ncifsLowerPressure` in `EReal`, equality between `X`
   and `V`, quantitative contraction gap `ncifsLowerPressure_le_add_mul_log`, antitonicity, and
   Rempe-Gillen–Urbański Lemma 2.6 strict monotonicity dichotomy.
3. **Bowen dimension and subexponential growth**: `Dynamics.ncifsBowenDim`, equivalence of the
   `≤ 0`, `< 0`, and `0 <` critical characterizations (`ncifsBowenDim_eq_sSup_pos`,
   `ncifsBowenDim_eq_sInf_lt_zero`), dimension bound `ncifsBowenDim_le_finrank`, and
   `Dynamics.IsSubexponentiallyBounded`.
4. **Non-vacuity witnesses**: middle-thirds Cantor pressure, Bowen dimension, subexponential growth,
   and exponential-alphabet / infinite-alphabet negative witnesses.

## Main declarations

- `Dynamics.ncifsPartition`, `ncifsPartition_def`, `ncifsPartition_zero`, `ncifsPartition_one`:
  partition sums on segment words in `ℝ≥0∞`.
- `Dynamics.IsNonAutonomousCIFS.ncifsPartition_pos`, `ncifsPartition_lt_top`,
  `ncifsPartition_X_le_V`, `ncifsPartition_V_le_mul_X`, `ncifsPartition_append_le`,
  `le_ncifsPartition_append`, `ncifsPartition_le_prod`, `le_ncifsPartition_prod`:
  positivity, finiteness, seed/ambient comparison, and block multiplicativity.
- `Dynamics.ncifsLowerPressure`, `ncifsLowerPressure_def`,
  `IsNonAutonomousCIFS.ncifsLowerPressure_X_eq_V`, `ncifsLowerPressure_le_add_mul_log`,
  `ncifsLowerPressure_antitone`, `ncifsLowerPressure_strict_dichotomy`:
  lower topological pressure and monotonicity dichotomy.
- `Dynamics.ncifsBowenDim`, `ncifsBowenDim_def`, `IsNonAutonomousCIFS.ncifsBowenDim_X_eq_V`,
  `ncifsLowerPressure_pos_of_lt_ncifsBowenDim`, `ncifsLowerPressure_neg_of_ncifsBowenDim_lt`,
  `ncifsBowenDim_eq_sSup_pos`, `ncifsBowenDim_eq_sInf_lt_zero`, `ncifsBowenDim_le_finrank`,
  `Dynamics.IsSubexponentiallyBounded`: Bowen dimension and subexponential growth condition.
- `Dynamics.ncifsLowerPressure_cantor`, `Dynamics.ncifsBowenDim_cantor`,
  `Dynamics.isSubexponentiallyBounded_cantor`, `Dynamics.not_isSubexponentiallyBounded_pow`,
  `Dynamics.not_isSubexponentiallyBounded_nat`: non-vacuity witnesses.

## References

* Yuto Nakajima, Hiroki Takahasi, *Hausdorff dimension of sets with restricted, slowly growing
  partial quotients in semi-regular continued fractions*, arXiv:2209.08318 (2022) (source
  licensed under CC0 1.0).
-/

public section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

universe u

/-! ### Section 1: Partition Sums on Segment Words -/

section PartitionDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ℕ → Type u}

/-- Partition sum `∑' w : SegWord I m len, ENNReal.ofReal (ncifsDerivSupNorm φ S w ^ t)` in `ℝ≥0∞`
over segment words starting at level `m` of length `len`. -/
noncomputable def ncifsPartition (φ : ∀ n, I n → E → E) (S : Set E) (m len : ℕ)
    (t : ℝ) : ℝ≥0∞ :=
  ∑' w : SegWord I m len, ENNReal.ofReal (ncifsDerivSupNorm φ S w ^ t)

/-- Definitional unfolding of `Dynamics.ncifsPartition`. -/
lemma ncifsPartition_def (φ : ∀ n, I n → E → E) (S : Set E) (m len : ℕ) (t : ℝ) :
    ncifsPartition φ S m len t =
      ∑' w : SegWord I m len, ENNReal.ofReal (ncifsDerivSupNorm φ S w ^ t) := by rfl

private lemma ennreal_tsum_mul_tsum {α : Type*} {β : Type*}
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 :=
  calc (∑' a, f a) * (∑' b, g b) = ∑' a, f a * (∑' b, g b) := ENNReal.tsum_mul_right.symm
    _ = ∑' a, ∑' b, f a * g b := by simp_rw [ENNReal.tsum_mul_left]
    _ = ∑' p : α × β, f p.1 * g p.2 := (tsum_prod (f := fun a b ↦ f a * g b)).symm

/-- At length `0`, `ncifsPartition φ S m 0 t = 1` whenever `E` is nontrivial and `S` is
nonempty. -/
@[simp]
theorem ncifsPartition_zero [Nontrivial E] (φ : ∀ n, I n → E → E) {S : Set E} (hS : S.Nonempty)
    (m : ℕ) (t : ℝ) : ncifsPartition φ S m 0 t = 1 := by
  rw [ncifsPartition_def, ← (segWordZeroEquiv I m).symm.tsum_eq
    (fun w : SegWord I m 0 ↦ ENNReal.ofReal (ncifsDerivSupNorm φ S w ^ t))]
  simp [ncifsDerivSupNorm_zero φ hS]

/-- At length `1`, `ncifsPartition φ S m 1 t` reduces to a single sum over `I m`. -/
theorem ncifsPartition_one (φ : ∀ n, I n → E → E) (S : Set E) (m : ℕ) (t : ℝ) :
    ncifsPartition φ S m 1 t =
      ∑' a : I m, ENNReal.ofReal (ncifsDerivSupNorm φ S ((SegWord.nil m).snoc a) ^ t) := by
  rw [ncifsPartition_def, ← (segWordOneEquiv I m).symm.tsum_eq
    (fun w : SegWord I m 1 ↦ ENNReal.ofReal (ncifsDerivSupNorm φ S w ^ t))]
  simp

private lemma ncifsPartition_split (φ : ∀ n, I n → E → E) (S : Set E) (m len₁ len₂ : ℕ)
    (t : ℝ) : ncifsPartition φ S m (len₁ + len₂) t =
      ∑' p : SegWord I m len₁ × SegWord I (m + len₁) len₂,
        ENNReal.ofReal (ncifsDerivSupNorm φ S (segWordAppend p.1 p.2) ^ t) := by
  rw [ncifsPartition_def, ← (segWordAddEquiv I m len₁ len₂).symm.tsum_eq
    (fun w : SegWord I m (len₁ + len₂) ↦ ENNReal.ofReal (ncifsDerivSupNorm φ S w ^ t))]
  simp

/-- At exponent `0`, `ncifsPartition φ S m len 0` equals the cardinality of `SegWord I m len`
when level alphabets are finite. -/
theorem ncifsPartition_zero_exponent [∀ n, Finite (I n)] (φ : ∀ n, I n → E → E) (S : Set E)
    (m len : ℕ) :
    ncifsPartition φ S m len 0 = (Nat.card (SegWord I m len) : ℝ≥0∞) := by
  let _ : Fintype (SegWord I m len) := Fintype.ofFinite _
  rw [ncifsPartition_def, tsum_fintype]
  simp [Real.rpow_zero, Nat.card_eq_fintype_card]

/-- At length `1` and exponent `0`, `ncifsPartition φ S m 1 0 = Nat.card (I m)` when `I m` is
finite. -/
theorem ncifsPartition_zero_exponent_one (φ : ∀ n, I n → E → E) (S : Set E)
    (m : ℕ) [Finite (I m)] :
    ncifsPartition φ S m 1 0 = (Nat.card (I m) : ℝ≥0∞) := by
  let _ : Fintype (I m) := Fintype.ofFinite _
  rw [ncifsPartition_one, tsum_fintype]
  simp [Real.rpow_zero, Nat.card_eq_fintype_card]

end PartitionDef

section PartitionNCIFS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {I : ℕ → Type u} {φ : ∀ n, I n → E → E} {X V : Set E}

/-- On a nontrivial space, every segment word has strictly positive derivative supremum norm over
`X`. -/
theorem IsNonAutonomousCIFS.ncifsDerivSupNorm_X_pos [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) {m len : ℕ} (w : SegWord I m len) :
    0 < ncifsDerivSupNorm φ X w := by
  obtain ⟨x₀, hx₀⟩ := h.nonempty_X
  exact (norm_pos_iff.mpr (conformalAt_iff_isConformalMap_fderiv.mp
    (h.segWordMap_conformalAt_V w (h.X_subset_V hx₀))).ne_zero).trans_le
    (h.le_ncifsDerivSupNorm_X w hx₀)

/-- Positivity of `ncifsPartition φ V m len t` for an NCIFS on a nontrivial space. -/
theorem IsNonAutonomousCIFS.ncifsPartition_pos [Nontrivial E] (h : IsNonAutonomousCIFS φ X V)
    (m len : ℕ) (t : ℝ) : 0 < ncifsPartition φ V m len t := by
  have _ : ∀ n, Nonempty (I n) := h.nonempty_index
  let w₀ : SegWord I m len := ⟨fun k ↦ Classical.arbitrary (I (m + k.val))⟩
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (h.ncifsDerivSupNorm_pos w₀) t)).trans_le
    (le_tsum (fun w : SegWord I m len ↦ ENNReal.ofReal (ncifsDerivSupNorm φ V w ^ t)) w₀)

/-- Positivity of `ncifsPartition φ X m len t` for an NCIFS on a nontrivial space. -/
theorem IsNonAutonomousCIFS.ncifsPartition_X_pos [Nontrivial E] (h : IsNonAutonomousCIFS φ X V)
    (m len : ℕ) (t : ℝ) : 0 < ncifsPartition φ X m len t := by
  have _ : ∀ n, Nonempty (I n) := h.nonempty_index
  let w₀ : SegWord I m len := ⟨fun k ↦ Classical.arbitrary (I (m + k.val))⟩
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (h.ncifsDerivSupNorm_X_pos w₀) t)).trans_le
    (le_tsum (fun w : SegWord I m len ↦ ENNReal.ofReal (ncifsDerivSupNorm φ X w ^ t)) w₀)

/-- Finiteness of `ncifsPartition φ S m len t` for every NCIFS since all level alphabets are
finite. -/
theorem IsNonAutonomousCIFS.ncifsPartition_lt_top (h : IsNonAutonomousCIFS φ X V)
    (S : Set E) (m len : ℕ) (t : ℝ) : ncifsPartition φ S m len t < ⊤ := by
  have _ : ∀ n, Finite (I n) := h.finite_index
  let _ : Fintype (SegWord I m len) := Fintype.ofFinite _
  rw [ncifsPartition_def, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Seed-vs-ambient monotonicity of partition sums for `t ≥ 0`:
`ncifsPartition φ X m len t ≤ ncifsPartition φ V m len t`. -/
theorem IsNonAutonomousCIFS.ncifsPartition_X_le_V (h : IsNonAutonomousCIFS φ X V)
    (m len : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ncifsPartition φ X m len t ≤ ncifsPartition φ V m len t :=
  tsum_le_tsum fun w ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (ncifsDerivSupNorm_nonneg φ X w) (h.ncifsDerivSupNorm_X_le_V w) ht)

/-- Ambient-vs-seed BDP comparison of partition sums for `t ≥ 0`. -/
theorem IsNonAutonomousCIFS.ncifsPartition_V_le_mul_X
    (h : IsNonAutonomousCIFS φ X V) {C : ℝ} (hC : 0 < C)
    (hbdp : ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (segWordMap φ w) y‖ ≤ C * ‖fderiv ℝ (segWordMap φ w) x‖)
    (m len : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ncifsPartition φ V m len t ≤ ENNReal.ofReal (C ^ t) * ncifsPartition φ X m len t := by
  rw [ncifsPartition_def, ncifsPartition_def, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC.le t),
    ← Real.mul_rpow hC.le (ncifsDerivSupNorm_nonneg φ X w)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (ncifsDerivSupNorm_nonneg φ V w)
    (h.ncifsDerivSupNorm_V_le_mul_X hC.le hbdp w) ht)

private lemma ofReal_bdp_mul_eq {C u v t : ℝ} (hC : 0 < C) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ENNReal.ofReal (C ^ (-t)) * (ENNReal.ofReal (u ^ t) * ENNReal.ofReal (v ^ t)) =
      ENNReal.ofReal ((C⁻¹ * u * v) ^ t) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu t),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC.le (-t)), ← Real.mul_rpow hu hv,
    Real.rpow_neg hC.le, ← Real.inv_rpow hC.le,
    ← Real.mul_rpow (inv_nonneg.mpr hC.le) (mul_nonneg hu hv), ← mul_assoc]

/-- Submultiplicativity of `ncifsPartition` over `V` for `t ≥ 0`:
`ncifsPartition φ V m (len₁ + len₂) t ≤
  ncifsPartition φ V m len₁ t * ncifsPartition φ V (m + len₁) len₂ t`. -/
theorem IsNonAutonomousCIFS.ncifsPartition_append_le (h : IsNonAutonomousCIFS φ X V)
    (m len₁ len₂ : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ncifsPartition φ V m (len₁ + len₂) t ≤
      ncifsPartition φ V m len₁ t * ncifsPartition φ V (m + len₁) len₂ t := by
  rw [ncifsPartition_split, ncifsPartition_def, ncifsPartition_def, ennreal_tsum_mul_tsum]
  refine tsum_le_tsum fun ⟨u, v⟩ ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (ncifsDerivSupNorm_nonneg φ V u) t),
    ← Real.mul_rpow (ncifsDerivSupNorm_nonneg φ V u) (ncifsDerivSupNorm_nonneg φ V v)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (ncifsDerivSupNorm_nonneg φ V _)
    (h.ncifsDerivSupNorm_append_le u v) ht)

/-- BDP supermultiplicativity of `ncifsPartition` over `V` for `t ≥ 0`:
`ENNReal.ofReal (C ^ (-t)) * (ncifsPartition φ V m len₁ t * ncifsPartition φ V (m + len₁) len₂ t) ≤
  ncifsPartition φ V m (len₁ + len₂) t`. -/
theorem IsNonAutonomousCIFS.le_ncifsPartition_append (h : IsNonAutonomousCIFS φ X V) {C : ℝ}
    (hC : 0 < C)
    (hbdp : ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (segWordMap φ w) y‖ ≤ C * ‖fderiv ℝ (segWordMap φ w) x‖)
    (m len₁ len₂ : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (C ^ (-t)) *
        (ncifsPartition φ V m len₁ t * ncifsPartition φ V (m + len₁) len₂ t) ≤
      ncifsPartition φ V m (len₁ + len₂) t := by
  rw [ncifsPartition_def, ncifsPartition_def, ennreal_tsum_mul_tsum, ← ENNReal.tsum_mul_left,
    ncifsPartition_split]
  refine tsum_le_tsum fun ⟨u, v⟩ ↦ ?_
  rw [ofReal_bdp_mul_eq hC (ncifsDerivSupNorm_nonneg φ V u) (ncifsDerivSupNorm_nonneg φ V v)]
  have hnn : 0 ≤ C⁻¹ * ncifsDerivSupNorm φ V u * ncifsDerivSupNorm φ V v := by
    have := ncifsDerivSupNorm_nonneg φ V u; have := ncifsDerivSupNorm_nonneg φ V v; positivity
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow hnn (h.le_ncifsDerivSupNorm_append hC hbdp u v) ht)

/-- Iterated block submultiplicativity of `ncifsPartition` over `V` for `t ≥ 0`:
`ncifsPartition φ V m (K * L₀) t ≤ ∏ k ∈ Finset.range K, ncifsPartition φ V (m + k * L₀) L₀ t`.
-/
theorem IsNonAutonomousCIFS.ncifsPartition_le_prod [Nontrivial E] (h : IsNonAutonomousCIFS φ X V)
    (m K L₀ : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ncifsPartition φ V m (K * L₀) t ≤
      ∏ k ∈ Finset.range K, ncifsPartition φ V (m + k * L₀) L₀ t := by
  induction K with
  | zero => simp [ncifsPartition_zero φ h.nonempty_V]
  | succ K ih =>
    rw [Nat.succ_mul, Finset.prod_range_succ]
    exact (h.ncifsPartition_append_le m (K * L₀) L₀ ht).trans
      (mul_le_mul_of_nonneg_right ih zero_le)

/-- Iterated block BDP supermultiplicativity of `ncifsPartition` over `V` for `t ≥ 0`. -/
theorem IsNonAutonomousCIFS.le_ncifsPartition_prod [Nontrivial E] (h : IsNonAutonomousCIFS φ X V)
    {C : ℝ} (hC : 1 ≤ C)
    (hbdp : ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (segWordMap φ w) y‖ ≤ C * ‖fderiv ℝ (segWordMap φ w) x‖)
    (m K L₀ : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (C ^ (-((K : ℝ) * t))) *
        (∏ k ∈ Finset.range K, ncifsPartition φ V (m + k * L₀) L₀ t) ≤
      ncifsPartition φ V m (K * L₀) t := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  induction K with
  | zero => simp [ncifsPartition_zero φ h.nonempty_V]
  | succ K ih =>
    rw [Nat.succ_mul, Finset.prod_range_succ]
    have hpow : C ^ (-(((K + 1 : ℕ) : ℝ) * t)) = C ^ (-t) * C ^ (-((K : ℝ) * t)) := by
      push_cast; rw [← Real.rpow_add hCpos]; congr 1; ring
    rw [hpow, ENNReal.ofReal_mul (Real.rpow_nonneg hCpos.le (-t))]
    calc ENNReal.ofReal (C ^ (-t)) * ENNReal.ofReal (C ^ (-((K : ℝ) * t))) *
          ((∏ k ∈ Finset.range K, ncifsPartition φ V (m + k * L₀) L₀ t) *
            ncifsPartition φ V (m + K * L₀) L₀ t)
        = ENNReal.ofReal (C ^ (-t)) *
            ((ENNReal.ofReal (C ^ (-((K : ℝ) * t))) *
              ∏ k ∈ Finset.range K, ncifsPartition φ V (m + k * L₀) L₀ t) *
              ncifsPartition φ V (m + K * L₀) L₀ t) := by ring
      _ ≤ ENNReal.ofReal (C ^ (-t)) *
            (ncifsPartition φ V m (K * L₀) t * ncifsPartition φ V (m + K * L₀) L₀ t) := by
          gcongr
      _ ≤ ncifsPartition φ V m (K * L₀ + L₀) t :=
          h.le_ncifsPartition_append hCpos hbdp m (K * L₀) L₀ ht

end PartitionNCIFS

/-! ### Section 2: Lower Topological Pressure and Monotonicity Dichotomy -/

section LowerPressureDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ℕ → Type u}

private noncomputable def ncifsPressureTerm (φ : ∀ n, I n → E → E) (S : Set E) (t : ℝ)
    (n : ℕ) : EReal :=
  if ncifsPartition φ S 0 n t = ⊤ then (⊤ : EReal)
  else if ncifsPartition φ S 0 n t = 0 then (⊥ : EReal)
  else ((Real.log (ncifsPartition φ S 0 n t).toReal / (n : ℝ) : ℝ) : EReal)

/-- Lower topological pressure `P_-(t) ∈ EReal` of a family `φ` on `S`, guarding `0` (`⊥`) and
`⊤` (`⊤`) against Mathlib totalizations. -/
noncomputable def ncifsLowerPressure (φ : ∀ n, I n → E → E) (S : Set E) (t : ℝ) : EReal :=
  Filter.liminf (fun n : ℕ ↦
    if ncifsPartition φ S 0 n t = ⊤ then (⊤ : EReal)
    else if ncifsPartition φ S 0 n t = 0 then (⊥ : EReal)
    else ((Real.log (ncifsPartition φ S 0 n t).toReal / (n : ℝ) : ℝ) : EReal)) Filter.atTop

/-- Definitional unfolding of `Dynamics.ncifsLowerPressure`. -/
lemma ncifsLowerPressure_def (φ : ∀ n, I n → E → E) (S : Set E) (t : ℝ) :
    ncifsLowerPressure φ S t = Filter.liminf (fun n : ℕ ↦
      if ncifsPartition φ S 0 n t = ⊤ then (⊤ : EReal)
      else if ncifsPartition φ S 0 n t = 0 then (⊥ : EReal)
      else ((Real.log (ncifsPartition φ S 0 n t).toReal / (n : ℝ) : ℝ) : EReal))
      Filter.atTop := by rfl

end LowerPressureDef

section LowerPressureNCIFS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {I : ℕ → Type u} {φ : ∀ n, I n → E → E} {X V : Set E}

private lemma ncifsLowerPressure_eq_liminf_log [Nontrivial E] (h : IsNonAutonomousCIFS φ X V)
    (t : ℝ) :
    ncifsLowerPressure φ X t =
      Filter.liminf (fun n : ℕ ↦
        ((Real.log (ncifsPartition φ X 0 n t).toReal / (n : ℝ) : ℝ) : EReal)) Filter.atTop ∧
    ncifsLowerPressure φ V t =
      Filter.liminf (fun n : ℕ ↦
        ((Real.log (ncifsPartition φ V 0 n t).toReal / (n : ℝ) : ℝ) : EReal)) Filter.atTop := by
  constructor <;> rw [ncifsLowerPressure_def] <;> refine Filter.liminf_congr (by
    filter_upwards [eventually_ge_atTop 1] with n _
    simp [(h.ncifsPartition_lt_top _ 0 n t).ne, (h.ncifsPartition_X_pos 0 n t).ne',
      (h.ncifsPartition_pos 0 n t).ne'])

private lemma rpow_X_V_abs_bound [Nontrivial E] (h : IsNonAutonomousCIFS φ X V)
    {C : ℝ} (hC : 1 ≤ C)
    (hbdp : ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (segWordMap φ w) y‖ ≤ C * ‖fderiv ℝ (segWordMap φ w) x‖)
    {m len : ℕ} (w : SegWord I m len) (t : ℝ) :
    ncifsDerivSupNorm φ X w ^ t ≤ C ^ |t| * ncifsDerivSupNorm φ V w ^ t ∧
    ncifsDerivSupNorm φ V w ^ t ≤ C ^ |t| * ncifsDerivSupNorm φ X w ^ t := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hXpos := h.ncifsDerivSupNorm_X_pos w
  have hVpos := h.ncifsDerivSupNorm_pos w
  have hXV := h.ncifsDerivSupNorm_X_le_V w
  have hVX := h.ncifsDerivSupNorm_V_le_mul_X hCpos.le hbdp w
  rcases le_or_gt 0 t with ht | ht
  · have hCpow : 1 ≤ C ^ t := Real.one_le_rpow hC ht
    rw [abs_of_nonneg ht]
    refine ⟨(Real.rpow_le_rpow hXpos.le hXV ht).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (ncifsDerivSupNorm_nonneg φ V w) t) hCpow),
      (Real.rpow_le_rpow (ncifsDerivSupNorm_nonneg φ V w) hVX ht).trans_eq
        (Real.mul_rpow hCpos.le hXpos.le)⟩
  · have hCpow : 1 ≤ C ^ (-t) := Real.one_le_rpow hC (neg_pos.mpr ht).le
    rw [abs_of_neg ht]
    refine ⟨?_, (Real.rpow_le_rpow_of_nonpos hXpos hXV ht.le).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hXpos.le t) hCpow)⟩
    have hmul : (C * ncifsDerivSupNorm φ X w) ^ t ≤ ncifsDerivSupNorm φ V w ^ t :=
      Real.rpow_le_rpow_of_nonpos hVpos hVX ht.le
    rw [Real.mul_rpow hCpos.le hXpos.le] at hmul
    have h1 := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hCpos.le (-t))
    rwa [← mul_assoc, ← Real.rpow_add hCpos, neg_add_cancel, Real.rpow_zero, one_mul] at h1

/-- Lower topological pressure is independent of choosing the seed `X` or ambient `V`:
`ncifsLowerPressure φ X t = ncifsLowerPressure φ V t`. -/
theorem IsNonAutonomousCIFS.ncifsLowerPressure_X_eq_V [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) (t : ℝ) :
    ncifsLowerPressure φ X t = ncifsLowerPressure φ V t := by
  obtain ⟨C, hC1, hbdp⟩ := h.bdp
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hA_pos : 0 < C ^ |t| := Real.rpow_pos_of_pos hCpos |t|
  have hpart_le : ∀ n : ℕ,
      ncifsPartition φ X 0 n t ≤ ENNReal.ofReal (C ^ |t|) * ncifsPartition φ V 0 n t ∧
      ncifsPartition φ V 0 n t ≤ ENNReal.ofReal (C ^ |t|) * ncifsPartition φ X 0 n t := fun n ↦ by
    constructor <;> rw [ncifsPartition_def, ncifsPartition_def, ← ENNReal.tsum_mul_left] <;>
      refine tsum_le_tsum fun w ↦ ?_ <;>
      rw [← ENNReal.ofReal_mul hA_pos.le] <;> refine ENNReal.ofReal_le_ofReal ?_
    · exact (rpow_X_V_abs_bound h hC1 hbdp w t).1
    · exact (rpow_X_V_abs_bound h hC1 hbdp w t).2
  have hlim_zero : Tendsto (fun n : ℕ ↦ ((Real.log (C ^ |t|) / (n : ℝ) : ℝ) : EReal))
      atTop (𝓝 (0 : EReal)) := by
    rw [← EReal.coe_zero]
    exact EReal.tendsto_coe.mpr (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hcmp : ∀ S₁ S₂ : Set E,
      (∀ n, 0 < ncifsPartition φ S₁ 0 n t) → (∀ n, ncifsPartition φ S₁ 0 n t < ⊤) →
      (∀ n, 0 < ncifsPartition φ S₂ 0 n t) → (∀ n, ncifsPartition φ S₂ 0 n t < ⊤) →
      (∀ n, ncifsPartition φ S₁ 0 n t ≤ ENNReal.ofReal (C ^ |t|) * ncifsPartition φ S₂ 0 n t) →
      Filter.liminf (fun n : ℕ ↦
        ((Real.log (ncifsPartition φ S₁ 0 n t).toReal / (n : ℝ) : ℝ) : EReal)) Filter.atTop ≤
      Filter.liminf (fun n : ℕ ↦
        ((Real.log (ncifsPartition φ S₂ 0 n t).toReal / (n : ℝ) : ℝ) : EReal))
        Filter.atTop := by
    intro S₁ S₂ hp1 hf1 hp2 hf2 hle
    have hpt : Filter.liminf (fun n : ℕ ↦
        ((Real.log (ncifsPartition φ S₁ 0 n t).toReal / (n : ℝ) : ℝ) : EReal)) Filter.atTop ≤
      Filter.liminf (fun n : ℕ ↦
        ((Real.log (C ^ |t|) / (n : ℝ) : ℝ) : EReal) +
        ((Real.log (ncifsPartition φ S₂ 0 n t).toReal / (n : ℝ) : ℝ) : EReal)) Filter.atTop := by
      refine Filter.liminf_le_liminf ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have htr1 := ENNReal.toReal_pos (hp1 n).ne' (hf1 n).ne
      have htr2 := ENNReal.toReal_pos (hp2 n).ne' (hf2 n).ne
      have hmono :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf2 n).ne) (hle n)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA_pos.le] at hmono
      calc Real.log (ncifsPartition φ S₁ 0 n t).toReal
          ≤ Real.log (C ^ |t| * (ncifsPartition φ S₂ 0 n t).toReal) := Real.log_le_log htr1 hmono
        _ = Real.log (C ^ |t|) + Real.log (ncifsPartition φ S₂ 0 n t).toReal :=
            Real.log_mul hA_pos.ne' htr2.ne'
    refine hpt.trans ((EReal.liminf_add_le (Or.inl (by simp [hlim_zero.limsup_eq]))
      (Or.inl (by simp [hlim_zero.limsup_eq]))).trans_eq ?_)
    simp [hlim_zero.limsup_eq]
  obtain ⟨hX_eq, hV_eq⟩ := ncifsLowerPressure_eq_liminf_log h t
  rw [hX_eq, hV_eq]
  exact le_antisymm
    (hcmp X V (fun n ↦ h.ncifsPartition_X_pos 0 n t) (fun n ↦ h.ncifsPartition_lt_top X 0 n t)
      (fun n ↦ h.ncifsPartition_pos 0 n t) (fun n ↦ h.ncifsPartition_lt_top V 0 n t)
      fun n ↦ (hpart_le n).1)
    (hcmp V X (fun n ↦ h.ncifsPartition_pos 0 n t) (fun n ↦ h.ncifsPartition_lt_top V 0 n t)
      (fun n ↦ h.ncifsPartition_X_pos 0 n t) (fun n ↦ h.ncifsPartition_lt_top X 0 n t)
      fun n ↦ (hpart_le n).2)

/-- Quantitative contraction gap for lower topological pressure over `X`:
for `t₁ ≤ t₂`, `ncifsLowerPressure φ X t₂ ≤ ncifsLowerPressure φ X t₁ + (t₂ - t₁) * log γ`. -/
theorem IsNonAutonomousCIFS.ncifsLowerPressure_le_add_mul_log [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {L : ℕ}
    (hcontr : ∀ (m len : ℕ), L ≤ len → ∀ (w : SegWord I m len),
      ncifsDerivSupNorm φ X w ≤ γ ^ len)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ncifsLowerPressure φ X t₂ ≤
      ncifsLowerPressure φ X t₁ + (((t₂ - t₁) * Real.log γ : ℝ) : EReal) := by
  have hpt : ∀ n : ℕ, L ≤ n → 1 ≤ n →
      Real.log (ncifsPartition φ X 0 n t₂).toReal / (n : ℝ) ≤
        (t₂ - t₁) * Real.log γ +
          Real.log (ncifsPartition φ X 0 n t₁).toReal / (n : ℝ) := fun n hnL hn1 ↦ by
    have hsum_le : ncifsPartition φ X 0 n t₂ ≤
        ENNReal.ofReal ((γ ^ (t₂ - t₁)) ^ n) * ncifsPartition φ X 0 n t₁ := by
      rw [ncifsPartition_def, ncifsPartition_def, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun w ↦ ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg hγ.1.le _) n)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrpow : ncifsDerivSupNorm φ X w ^ (t₂ - t₁) ≤ (γ ^ (t₂ - t₁)) ^ n :=
        (Real.rpow_le_rpow (ncifsDerivSupNorm_nonneg φ X w) (hcontr 0 n hnL w)
          (sub_nonneg.mpr ht)).trans_eq (by
          rw [← Real.rpow_natCast γ n, ← Real.rpow_mul hγ.1.le, mul_comm,
            Real.rpow_mul hγ.1.le, Real.rpow_natCast])
      calc ncifsDerivSupNorm φ X w ^ t₂
          = ncifsDerivSupNorm φ X w ^ (t₂ - t₁) * ncifsDerivSupNorm φ X w ^ t₁ := by
            rw [← Real.rpow_add (h.ncifsDerivSupNorm_X_pos w), sub_add_cancel]
        _ ≤ (γ ^ (t₂ - t₁)) ^ n * ncifsDerivSupNorm φ X w ^ t₁ :=
            mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (ncifsDerivSupNorm_nonneg φ X w) t₁)
    have hf1 := (h.ncifsPartition_lt_top X 0 n t₁).ne
    have hf2 := (h.ncifsPartition_lt_top X 0 n t₂).ne
    have hp1 := (h.ncifsPartition_X_pos 0 n t₁).ne'
    have hp2 := (h.ncifsPartition_X_pos 0 n t₂).ne'
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf1) hsum_le
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (Real.rpow_nonneg hγ.1.le _) n)] at htr
    have hlog := Real.log_le_log (ENNReal.toReal_pos hp2 hf2) htr
    rw [Real.log_mul (pow_pos (Real.rpow_pos_of_pos hγ.1 _) n).ne'
      (ENNReal.toReal_pos hp1 hf1).ne', Real.log_pow, Real.log_rpow hγ.1] at hlog
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [← div_le_div_iff_of_pos_right hn_pos, add_div] at hlog
    convert hlog using 1
    field_simp [hn_pos.ne']
  rw [(ncifsLowerPressure_eq_liminf_log h t₂).1, (ncifsLowerPressure_eq_liminf_log h t₁).1]
  have hle_lim : Filter.liminf (fun n : ℕ ↦
      ((Real.log (ncifsPartition φ X 0 n t₂).toReal / (n : ℝ) : ℝ) : EReal)) Filter.atTop ≤
      Filter.liminf (fun n : ℕ ↦ (((t₂ - t₁) * Real.log γ : ℝ) : EReal) +
        ((Real.log (ncifsPartition φ X 0 n t₁).toReal / (n : ℝ) : ℝ) : EReal))
        Filter.atTop := by
    refine Filter.liminf_le_liminf ?_
    filter_upwards [(eventually_ge_atTop L).and (eventually_ge_atTop 1)] with n ⟨hnL, hn1⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hpt n hnL hn1
  refine hle_lim.trans ((EReal.liminf_add_le
    (Or.inl (by rw [Filter.limsup_const]; exact EReal.coe_ne_bot _))
    (Or.inl (by rw [Filter.limsup_const]; exact EReal.coe_ne_top _))).trans_eq ?_)
  rw [Filter.limsup_const, add_comm]

/-- Quantitative contraction gap for lower topological pressure over `V`. -/
theorem IsNonAutonomousCIFS.ncifsLowerPressure_V_le_add_mul_log [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {L : ℕ}
    (hcontr : ∀ (m len : ℕ), L ≤ len → ∀ (w : SegWord I m len),
      ncifsDerivSupNorm φ X w ≤ γ ^ len)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ncifsLowerPressure φ V t₂ ≤
      ncifsLowerPressure φ V t₁ + (((t₂ - t₁) * Real.log γ : ℝ) : EReal) := by
  simpa [h.ncifsLowerPressure_X_eq_V] using
    h.ncifsLowerPressure_le_add_mul_log hγ hcontr ht

private lemma ereal_add_le_left_of_nonpos {a : EReal} {c : ℝ} (hc : c ≤ 0) :
    a + (c : EReal) ≤ a := by
  cases a using EReal.rec with
  | bot => simp
  | coe x => rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  | top => rw [EReal.top_add_coe]

/-- Lower topological pressure `t ↦ ncifsLowerPressure φ X t` is antitone on `ℝ`. -/
theorem IsNonAutonomousCIFS.ncifsLowerPressure_antitone [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ncifsLowerPressure φ X t₂ ≤ ncifsLowerPressure φ X t₁ := by
  obtain ⟨γ, hγ, L, hcontr⟩ := h.uniform_contraction
  have hc : (t₂ - t₁) * Real.log γ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (Real.log_neg hγ.1 hγ.2).le
  exact (h.ncifsLowerPressure_le_add_mul_log hγ hcontr ht).trans (ereal_add_le_left_of_nonpos hc)

/-- Lower topological pressure `t ↦ ncifsLowerPressure φ V t` is antitone on `ℝ`. -/
theorem IsNonAutonomousCIFS.ncifsLowerPressure_V_antitone [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ncifsLowerPressure φ V t₂ ≤ ncifsLowerPressure φ V t₁ := by
  simpa [h.ncifsLowerPressure_X_eq_V] using h.ncifsLowerPressure_antitone ht

/-- Strict monotonicity dichotomy (Rempe-Gillen–Urbański Lemma 2.6): for `t₁ < t₂`, either both
lower pressures are `⊤`, both are `⊥`, or `ncifsLowerPressure φ X t₂ < ncifsLowerPressure φ X t₁`.
-/
theorem IsNonAutonomousCIFS.ncifsLowerPressure_strict_dichotomy [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    (ncifsLowerPressure φ X t₁ = ⊤ ∧ ncifsLowerPressure φ X t₂ = ⊤) ∨
    (ncifsLowerPressure φ X t₁ = ⊥ ∧ ncifsLowerPressure φ X t₂ = ⊥) ∨
    ncifsLowerPressure φ X t₂ < ncifsLowerPressure φ X t₁ := by
  rcases eq_or_ne (ncifsLowerPressure φ X t₁) ⊤ with htop | hntop
  · rcases eq_or_ne (ncifsLowerPressure φ X t₂) ⊤ with htop2 | hntop2
    · exact Or.inl ⟨htop, htop2⟩
    · exact Or.inr (Or.inr (htop.symm ▸ lt_top_iff_ne_top.mpr hntop2))
  · rcases eq_or_ne (ncifsLowerPressure φ X t₁) ⊥ with hbot | hnbot
    · exact Or.inr (Or.inl ⟨hbot, le_bot_iff.mp ((h.ncifsLowerPressure_antitone ht.le).trans
        (le_of_eq hbot))⟩)
    · obtain ⟨γ, hγ, L, hcontr⟩ := h.uniform_contraction
      lift ncifsLowerPressure φ X t₁ to ℝ using ⟨hntop, hnbot⟩ with p hp
      have hgap : (t₂ - t₁) * Real.log γ < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr ht) (Real.log_neg hγ.1 hγ.2)
      refine Or.inr (Or.inr ((h.ncifsLowerPressure_le_add_mul_log hγ hcontr ht.le).trans_lt ?_))
      rw [← hp, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

/-- Strict monotonicity dichotomy for `ncifsLowerPressure φ V`. -/
theorem IsNonAutonomousCIFS.ncifsLowerPressure_V_strict_dichotomy [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    (ncifsLowerPressure φ V t₁ = ⊤ ∧ ncifsLowerPressure φ V t₂ = ⊤) ∨
    (ncifsLowerPressure φ V t₁ = ⊥ ∧ ncifsLowerPressure φ V t₂ = ⊥) ∨
    ncifsLowerPressure φ V t₂ < ncifsLowerPressure φ V t₁ := by
  simpa [h.ncifsLowerPressure_X_eq_V] using h.ncifsLowerPressure_strict_dichotomy ht

end LowerPressureNCIFS

/-! ### Section 3: Bowen Dimension and Subexponential Alphabet Growth -/

section BowenDimDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ℕ → Type u}

/-- The Bowen dimension `s(Φ) = inf { t ≥ 0 : P_-(t) ≤ 0 }` in `ℝ≥0∞`. -/
noncomputable def ncifsBowenDim (φ : ∀ n, I n → E → E) (S : Set E) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : ncifsLowerPressure φ S t ≤ 0), (t : ℝ≥0∞)

/-- Definitional unfolding of `Dynamics.ncifsBowenDim`. -/
lemma ncifsBowenDim_def (φ : ∀ n, I n → E → E) (S : Set E) :
    ncifsBowenDim φ S = ⨅ (t : ℝ≥0) (_ : ncifsLowerPressure φ S t ≤ 0), (t : ℝ≥0∞) := by rfl

/-- Subexponential alphabet growth condition: each level alphabet `I n` is finite and
`(log (Nat.card (I n)) : ℝ) / n → 0` as `n → ∞`. -/
def IsSubexponentiallyBounded (I : ℕ → Type u) : Prop :=
  (∀ n : ℕ, Finite (I n)) ∧
    Tendsto (fun n : ℕ ↦ Real.log (Nat.card (I n) : ℝ) / (n : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding of `Dynamics.IsSubexponentiallyBounded`. -/
lemma isSubexponentiallyBounded_def (I : ℕ → Type u) :
    IsSubexponentiallyBounded I =
      ((∀ n : ℕ, Finite (I n)) ∧
        Tendsto (fun n : ℕ ↦ Real.log (Nat.card (I n) : ℝ) / (n : ℝ)) atTop (𝓝 0)) := by rfl

/-- Logical characterization of `Dynamics.IsSubexponentiallyBounded`. -/
@[simp] lemma isSubexponentiallyBounded_iff (I : ℕ → Type u) :
    IsSubexponentiallyBounded I ↔
      (∀ n : ℕ, Finite (I n)) ∧
        Tendsto (fun n : ℕ ↦ Real.log (Nat.card (I n) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by rfl

end BowenDimDef

section BowenDimNCIFS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {I : ℕ → Type u} {φ : ∀ n, I n → E → E} {X V : Set E}

/-- For an NCIFS on a nontrivial space, `IsSubexponentiallyBounded I` reduces to the limit
condition on `Nat.card (I n)` since finiteness holds by definition. -/
theorem IsNonAutonomousCIFS.isSubexponentiallyBounded_iff (h : IsNonAutonomousCIFS φ X V) :
    IsSubexponentiallyBounded I ↔
      Tendsto (fun n : ℕ ↦ Real.log (Nat.card (I n) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  ⟨fun hI ↦ hI.2, fun htend ↦ ⟨h.finite_index, htend⟩⟩

/-- Equality of Bowen dimensions over `X` and `V`. -/
theorem IsNonAutonomousCIFS.ncifsBowenDim_X_eq_V [Nontrivial E] (h : IsNonAutonomousCIFS φ X V) :
    ncifsBowenDim φ X = ncifsBowenDim φ V := by
  simp_rw [ncifsBowenDim_def, h.ncifsLowerPressure_X_eq_V]

/-- Below the Bowen dimension, the lower topological pressure is strictly positive. -/
theorem IsNonAutonomousCIFS.ncifsLowerPressure_pos_of_lt_ncifsBowenDim
    (_h : IsNonAutonomousCIFS φ X V) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ncifsBowenDim φ X) :
    0 < ncifsLowerPressure φ X t := by
  by_contra hle; push Not at hle
  exact ht.not_ge (iInf₂_le t hle)

/-- Above the Bowen dimension, the lower topological pressure is strictly negative. -/
theorem IsNonAutonomousCIFS.ncifsLowerPressure_neg_of_ncifsBowenDim_lt [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) {t : ℝ≥0} (ht : ncifsBowenDim φ X < (t : ℝ≥0∞)) :
    ncifsLowerPressure φ X t < 0 := by
  rw [ncifsBowenDim_def, iInf_lt_iff] at ht
  rcases ht with ⟨r, hr⟩; rw [iInf_lt_iff] at hr
  rcases hr with ⟨hrP, hrt⟩
  rw [ENNReal.coe_lt_coe] at hrt
  rcases h.ncifsLowerPressure_strict_dichotomy (NNReal.coe_lt_coe.mpr hrt) with
    ⟨htop, _⟩ | ⟨_, hbot⟩ | hlt
  · exact absurd (htop ▸ hrP : (⊤ : EReal) ≤ 0) (not_le_of_gt (EReal.coe_lt_top 0))
  · rw [hbot]; exact EReal.bot_lt_coe 0
  · exact hlt.trans_le hrP

/-- Characterization of the Bowen dimension as the supremum of positive-pressure exponents. -/
theorem IsNonAutonomousCIFS.ncifsBowenDim_eq_sSup_pos [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) :
    ncifsBowenDim φ X = ⨆ (t : ℝ≥0) (_ : 0 < ncifsLowerPressure φ X t), (t : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup₂_le fun t ht ↦ le_iInf₂ fun r hr ↦ ?_)
  · by_contra hlt; push Not at hlt
    obtain ⟨t, ht_sup, ht_dim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    exact ht_sup.not_ge (le_iSup₂
      (f := fun (r : ℝ≥0) (_ : 0 < ncifsLowerPressure φ X r) ↦ (r : ℝ≥0∞))
      t (h.ncifsLowerPressure_pos_of_lt_ncifsBowenDim ht_dim))
  · rw [ENNReal.coe_le_coe]; by_contra hrt; push Not at hrt
    exact (ht.trans_le ((h.ncifsLowerPressure_antitone (NNReal.coe_lt_coe.mpr hrt).le).trans
      hr)).false

/-- Characterization of the Bowen dimension as the infimum of negative-pressure exponents. -/
theorem IsNonAutonomousCIFS.ncifsBowenDim_eq_sInf_lt_zero [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) :
    ncifsBowenDim φ X = ⨅ (t : ℝ≥0) (_ : ncifsLowerPressure φ X t < 0), (t : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun t ht ↦ iInf₂_le t ht.le) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨t, ht_dim, ht_inf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  exact ht_inf.not_ge (iInf₂_le t (h.ncifsLowerPressure_neg_of_ncifsBowenDim_lt ht_dim))

private lemma volume_image_le_of_lipschitzOnWith {g : E → E} {K : ℝ≥0} {s : Set E}
    (hg : LipschitzOnWith K g s) :
    volume (g '' s) ≤ (K : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) * volume s := by
  let d : ℕ := Module.finrank ℝ E
  let α_H : ℝ≥0 := Measure.addHaarScalarFactor (μH[d] : Measure E) (volume : Measure E)
  let α_inv : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure E) (μH[d] : Measure E)
  have hμH : ∀ A, μH[d] A = (α_H : ℝ≥0∞) * volume A := fun A ↦ by
    rw [Measure.isAddLeftInvariant_eq_smul (μH[d] : Measure E) volume, smul_apply,
      ENNReal.smul_def, smul_eq_mul]
  have hvol : ∀ A, volume A = (α_inv : ℝ≥0∞) * μH[d] A := fun A ↦ by
    rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure E) (μH[d] : Measure E),
      smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hα : (α_inv : ℝ≥0∞) * (α_H : ℝ≥0∞) = 1 := by
    have hV₁ : 0 < (volume (ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
    have htr := congr_arg ENNReal.toReal ((hvol (ball (0 : E) 1)).trans (congr_arg _ (hμH _)))
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ← mul_assoc] at htr
    rw [← ENNReal.coe_mul, show α_inv * α_H = 1 by ext; push_cast; nlinarith, ENNReal.coe_one]
  calc volume (g '' s) = (α_inv : ℝ≥0∞) * μH[d] (g '' s) := hvol _
    _ ≤ (α_inv : ℝ≥0∞) * ((K : ℝ≥0∞) ^ (d : ℝ) * μH[d] s) :=
        mul_le_mul_of_nonneg_left (hg.hausdorffMeasure_image_le (Nat.cast_nonneg d)) zero_le
    _ = (K : ℝ≥0∞) ^ (d : ℝ) * volume s := by
        rw [hμH, ← mul_assoc, mul_left_comm, mul_assoc, ← mul_assoc, mul_comm (α_H : ℝ≥0∞), hα,
          one_mul]

/-- The Bowen dimension of any NCIFS is at most `Module.finrank ℝ E`. -/
theorem IsNonAutonomousCIFS.ncifsBowenDim_le_finrank (h : IsNonAutonomousCIFS φ X V) :
    ncifsBowenDim φ X ≤ (Module.finrank ℝ E : ℝ≥0∞) := by
  let d : ℕ := Module.finrank ℝ E
  rcases subsingleton_or_nontrivial E with hsub | _
  · have hd0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    rw [hd0, Nat.cast_zero, ncifsBowenDim_def]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hP_bot : ∀ n : ℕ, ncifsPartition φ X 0 n (ε : ℝ) = 0 := fun n ↦ by
      have _ : ∀ k, Finite (I k) := h.finite_index
      let _ : Fintype (SegWord I 0 n) := Fintype.ofFinite _
      rw [ncifsPartition_def, tsum_fintype, Finset.sum_eq_zero]
      intro w _
      have hw0 : ncifsDerivSupNorm φ X w = 0 := by
        rw [ncifsDerivSupNorm_def]
        have hzero : ∀ x : X, ‖fderiv ℝ (segWordMap φ w) x‖ = 0 := fun x ↦ by
          rw [norm_eq_zero]; ext v; exact Subsingleton.elim _ _
        simp [hzero]
      simp [hw0, Real.zero_rpow (NNReal.coe_pos.mpr hε).ne']
    have hP_le : ncifsLowerPressure φ X (ε : ℝ) ≤ 0 := by
      rw [ncifsLowerPressure_def]
      have hterm : ∀ n : ℕ, (if ncifsPartition φ X 0 n (ε : ℝ) = ⊤ then (⊤ : EReal)
          else if ncifsPartition φ X 0 n (ε : ℝ) = 0 then (⊥ : EReal)
          else ((Real.log (ncifsPartition φ X 0 n (ε : ℝ)).toReal / (n : ℝ) : ℝ) : EReal)) =
          ⊥ := fun n ↦ by simp [hP_bot n]
      simp only [hterm, liminf_const]; exact bot_le
    exact (iInf₂_le ε hP_le).trans (by simp)
  · obtain ⟨x₀, hx₀⟩ := h.nonempty_interior_X
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    obtain ⟨D, hD1, hdist⟩ := h.exists_dist_bounds
    have hDpos : 0 < D := zero_lt_one.trans_le hD1
    obtain ⟨R, hVR⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).mp h.isBounded_V
    have hV_fin : volume V ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hVR)
    have hB_pos : 0 < (volume (ball x₀ r₀)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume x₀ hr₀).ne' measure_ball_lt_top.ne
    have hB_fin : volume (ball x₀ r₀) ≠ ⊤ := measure_ball_lt_top.ne
    let C_vol : ℝ := (D ^ d / (volume (ball x₀ r₀)).toReal) * (volume V).toReal + 1
    have hC_vol : 0 < C_vol := by positivity
    have hpart_le : ∀ n : ℕ, ncifsPartition φ V 0 n (d : ℝ) ≤ ENNReal.ofReal C_vol := fun n ↦ by
      have _ : ∀ k, Finite (I k) := h.finite_index
      let _ : Fintype (SegWord I 0 n) := Fintype.ofFinite _
      let U : SegWord I 0 n → Set E := fun w ↦ segWordMap φ w '' ball x₀ r₀
      have hUX : ∀ w, U w ⊆ segWordMap φ w '' X := fun w ↦
        image_mono (hball.trans interior_subset)
      have hUV : ∀ w, U w ⊆ V := fun w ↦
        (hUX w).trans ((h.segWordMap_mapsTo_X w).image_subset.trans h.X_subset_V)
      have hU_open : ∀ w, IsOpen (U w) := fun w ↦
        h.segWordMap_isOpen_image_of_subset_V w isOpen_ball
          (hball.trans (interior_subset.trans h.X_subset_V))
      have hterm : ∀ w : SegWord I 0 n,
          ncifsDerivSupNorm φ V w ^ d ≤
            (D ^ d / (volume (ball x₀ r₀)).toReal) * (volume (U w)).toReal := fun w ↦ by
        have hsn := h.ncifsDerivSupNorm_pos w
        have hlip : LipschitzOnWith (Real.toNNReal (D / ncifsDerivSupNorm φ V w))
            (Function.invFunOn (segWordMap φ w) V) (U w) :=
          LipschitzOnWith.of_dist_le_mul fun _ ⟨y₁, hy₁, h1⟩ _ ⟨y₂, hy₂, h2⟩ ↦ by
            subst h1 h2
            have hy₁X := interior_subset (hball hy₁); have hy₂X := interior_subset (hball hy₂)
            rw [(h.segWordMap_injOn_V w).leftInvOn_invFunOn (h.X_subset_V hy₁X),
              (h.segWordMap_injOn_V w).leftInvOn_invFunOn (h.X_subset_V hy₂X),
              Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hsn,
              show dist y₁ y₂ * ncifsDerivSupNorm φ V w =
                D * (D⁻¹ * ncifsDerivSupNorm φ V w * dist y₁ y₂) by field_simp [hDpos.ne']]
            exact mul_le_mul_of_nonneg_left (hdist 0 n w y₁ hy₁X y₂ hy₂X).1 hDpos.le
        have hU_fin : volume (U w) ≠ ⊤ := ne_top_of_le_ne_top hV_fin (measure_mono (hUV w))
        have hvol_rel := (ENNReal.toReal_le_toReal hB_fin
          (ENNReal.mul_ne_top (ENNReal.rpow_natCast _ _ ▸ ENNReal.pow_ne_top ENNReal.coe_ne_top)
            hU_fin)).mpr (((h.segWordMap_injOn_V w).invFunOn_image
              (hball.trans (interior_subset.trans h.X_subset_V))) ▸
                volume_image_le_of_lipschitzOnWith hlip)
        rw [ENNReal.toReal_mul, ENNReal.rpow_natCast, ENNReal.toReal_pow, ENNReal.coe_toReal,
          Real.coe_toNNReal _ (by positivity), div_pow] at hvol_rel
        have h1 : (volume (ball x₀ r₀)).toReal * ncifsDerivSupNorm φ V w ^ d ≤
            D ^ d * (volume (U w)).toReal := by
          dsimp only [d] at hvol_rel ⊢
          have := mul_le_mul_of_nonneg_right hvol_rel (pow_nonneg hsn.le (Module.finrank ℝ E))
          convert this using 1; field_simp [hsn.ne']
        have h2 := div_le_div_of_nonneg_right h1 hB_pos.le
        convert h2 using 1
        · field_simp [hB_pos.ne']
        · ring
      have hsum_vol : (∑ w : SegWord I 0 n, (volume (U w)).toReal) ≤ (volume V).toReal := by
        have hU_disj : Set.PairwiseDisjoint
            ((Finset.univ : Finset (SegWord I 0 n)) : Set (SegWord I 0 n)) U :=
          fun u _ v _ huv ↦ (h.segWordMap_osc_pairwise
            (SegWord.notPrefixComparable_of_ne huv)).mono (image_mono hball) (image_mono hball)
        rw [← ENNReal.toReal_sum fun w _ ↦ ne_top_of_le_ne_top hV_fin (measure_mono (hUV w)),
          ← measure_biUnion_finset hU_disj fun w _ ↦ (hU_open w).measurableSet]
        exact (ENNReal.toReal_le_toReal
          (ne_top_of_le_ne_top hV_fin (measure_mono (iUnion₂_subset fun w _ ↦ hUV w)))
          hV_fin).mpr (measure_mono (iUnion₂_subset fun w _ ↦ hUV w))
      rw [ncifsPartition_def, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg
        (fun w _ ↦ Real.rpow_nonneg (ncifsDerivSupNorm_nonneg _ _ _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∑ w : SegWord I 0 n, ncifsDerivSupNorm φ V w ^ (d : ℝ)
          = ∑ w : SegWord I 0 n, ncifsDerivSupNorm φ V w ^ d := by simp [Real.rpow_natCast]
        _ ≤ ∑ w : SegWord I 0 n, (D ^ d / (volume (ball x₀ r₀)).toReal) * (volume (U w)).toReal :=
            Finset.sum_le_sum fun w _ ↦ hterm w
        _ = (D ^ d / (volume (ball x₀ r₀)).toReal) *
              ∑ w : SegWord I 0 n, (volume (U w)).toReal := by
            rw [Finset.mul_sum]
        _ ≤ (D ^ d / (volume (ball x₀ r₀)).toReal) * (volume V).toReal :=
            mul_le_mul_of_nonneg_left hsum_vol (by positivity)
        _ ≤ C_vol := by dsimp [C_vol]; linarith
    have hP_le : ncifsLowerPressure φ V (d : ℝ) ≤ 0 := by
      rw [(ncifsLowerPressure_eq_liminf_log h (d : ℝ)).2]
      have hlim0 : Tendsto (fun n : ℕ ↦ ((Real.log C_vol / (n : ℝ) : ℝ) : EReal))
          atTop (𝓝 (0 : EReal)) := by
        rw [← EReal.coe_zero]
        exact EReal.tendsto_coe.mpr (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine (Filter.liminf_le_liminf ?_).trans_eq hlim0.liminf_eq
      filter_upwards [eventually_ge_atTop 1] with n hn1
      rw [EReal.coe_le_coe_iff]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpart_le n)
      rw [ENNReal.toReal_ofReal hC_vol.le] at htr
      exact Real.log_le_log (ENNReal.toReal_pos (h.ncifsPartition_pos 0 n d).ne'
        (h.ncifsPartition_lt_top V 0 n d).ne) htr
    rw [h.ncifsBowenDim_X_eq_V, ncifsBowenDim_def]
    exact iInf₂_le (d : ℝ≥0) (by simpa [d] using hP_le)

/-- The Bowen dimension `ncifsBowenDim φ V` is at most `Module.finrank ℝ E`. -/
theorem IsNonAutonomousCIFS.ncifsBowenDim_V_le_finrank [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) :
    ncifsBowenDim φ V ≤ (Module.finrank ℝ E : ℝ≥0∞) :=
  h.ncifsBowenDim_X_eq_V ▸ h.ncifsBowenDim_le_finrank

end BowenDimNCIFS

/-! ### Section 4: Non-Vacuity Witnesses -/

section NonVacuity

private lemma hasFDerivAt_cantor_word {m len : ℕ} (w : SegWord (fun _ ↦ Bool) m len) (x : ℝ) :
    HasFDerivAt (segWordMap (fun (_ : ℕ) (b : Bool) (y : ℝ) ↦ if b then y / 3 + 2 / 3 else y / 3)
      w) (((3⁻¹ : ℝ) ^ len) • ContinuousLinearMap.id ℝ ℝ) x := by
  let φ : ℕ → Bool → ℝ → ℝ := fun _ b y ↦ if b then y / 3 + 2 / 3 else y / 3
  let c : Bool → ℝ := fun b ↦ if b then 2 / 3 else 0
  let L : ℝ →L[ℝ] ℝ := (3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hφf : ∀ n b z, HasFDerivAt (φ n b) L z := fun n b z ↦
    (((hasFDerivAt_id z).const_smul (3⁻¹ : ℝ)).add_const (c b)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by cases b <;> simp [φ, c, div_eq_inv_mul])
  induction len generalizing m with
  | zero => simpa [segWordMap_zero'] using hasFDerivAt_id x
  | succ len ih =>
    have hcomp : segWordMap φ w = φ m (w 0) ∘ segWordMap φ w.tail :=
      funext (segWordMap_succ_left φ w)
    rw [hcomp]
    exact (show L.comp (((3⁻¹ : ℝ) ^ len) • ContinuousLinearMap.id ℝ ℝ) =
      ((3⁻¹ : ℝ) ^ (len + 1)) • ContinuousLinearMap.id ℝ ℝ by
        ext; simp [L, pow_succ']; ring) ▸
      (hφf m (w 0) (segWordMap φ w.tail x)).comp x (ih w.tail)

/-- Exact lower topological pressure of the middle-thirds Cantor NCIFS on `[0, 1]`. -/
theorem ncifsLowerPressure_cantor (t : ℝ) :
    ncifsLowerPressure
      (fun (_ : ℕ) (b : Bool) (x : ℝ) ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Icc (0 : ℝ) 1) t = ((Real.log 2 - t * Real.log 3 : ℝ) : EReal) := by
  let φ : ℕ → Bool → ℝ → ℝ := fun _ b x ↦ if b then x / 3 + 2 / 3 else x / 3
  have hpart : ∀ n : ℕ, ncifsPartition φ (Icc (0 : ℝ) 1) 0 n t =
      ENNReal.ofReal ((2 * (3⁻¹ : ℝ) ^ t) ^ n) := fun n ↦ by
    have hsn : ∀ w : SegWord (fun _ ↦ Bool) 0 n,
        ncifsDerivSupNorm φ (Icc (0 : ℝ) 1) w = (3⁻¹ : ℝ) ^ n := fun w ↦ by
      have _ : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
      have hf_eq : ∀ x : Icc (0 : ℝ) 1, fderiv ℝ (segWordMap φ w) x =
          ((3⁻¹ : ℝ) ^ n) • ContinuousLinearMap.id ℝ ℝ :=
        fun x ↦ (hasFDerivAt_cantor_word w x.val).fderiv
      rw [ncifsDerivSupNorm_def]
      simp_rw [hf_eq, norm_smul, ContinuousLinearMap.norm_id, mul_one]
      rw [Real.norm_of_nonneg (by positivity)]
      exact ciSup_const
    have hcard : Fintype.card (SegWord (fun _ ↦ Bool) 0 n) = 2 ^ n := by
      rw [Fintype.card_congr (SegWord.equivFun _ 0 n), Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_fin]
    rw [ncifsPartition_def, tsum_fintype]
    simp_rw [hsn, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
      Nat.cast_ofNat]
    congr 1; rw [mul_pow]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm (n : ℝ) t, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [(ncifsLowerPressure_eq_liminf_log isNonAutonomousCIFS_cantor t).1]
  have htend : Tendsto (fun n : ℕ ↦
      ((Real.log (ncifsPartition φ (Icc (0 : ℝ) 1) 0 n t).toReal / (n : ℝ) : ℝ) : EReal))
      atTop (𝓝 ((Real.log 2 - t * Real.log 3 : ℝ) : EReal)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [hpart n, ENNReal.toReal_ofReal (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) t).ne',
        Real.log_rpow (by norm_num), Real.log_inv]
      congr 1; field_simp [hn_pos.ne']; ring)
  exact htend.liminf_eq

/-- Exact Bowen dimension of the middle-thirds Cantor NCIFS on `[0, 1]`. -/
theorem ncifsBowenDim_cantor :
    ncifsBowenDim
      (fun (_ : ℕ) (b : Bool) (x : ℝ) ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Icc (0 : ℝ) 1) = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hiff : ∀ t : ℝ≥0,
      ncifsLowerPressure
        (fun (_ : ℕ) (b : Bool) (x : ℝ) ↦ if b then x / 3 + 2 / 3 else x / 3)
        (Icc (0 : ℝ) 1) t ≤ 0 ↔ Real.log 2 / Real.log 3 ≤ (t : ℝ) := fun t ↦ by
    rw [ncifsLowerPressure_cantor, ← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos,
      div_le_iff₀ hlog3]
  rw [ncifsBowenDim_def]
  refine le_antisymm ?_ (le_iInf₂ fun t ht ↦ ?_)
  · refine (iInf₂_le (Real.toNNReal (Real.log 2 / Real.log 3))
      ((hiff _).mpr (Real.coe_toNNReal _ (div_nonneg hlog2 hlog3.le)).ge)).trans_eq ?_
    conv_rhs => rw [← Real.coe_toNNReal (Real.log 2 / Real.log 3) (div_nonneg hlog2 hlog3.le)]
    rw [ENNReal.ofReal_coe_nnreal]
  · rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hiff t).mp ht)

/-- Positive non-vacuity witness: constant finite alphabets satisfy `IsSubexponentiallyBounded`. -/
theorem isSubexponentiallyBounded_cantor :
    IsSubexponentiallyBounded (fun _ : ℕ ↦ Bool) := by
  refine ⟨fun _ ↦ inferInstance, ?_⟩
  simpa [Nat.card_eq_fintype_card] using
    (tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_natCast_atTop_atTop

/-- Negative non-vacuity witness: exponentially growing alphabets `Fin (2 ^ (n + 1))` fail
`IsSubexponentiallyBounded`. -/
theorem not_isSubexponentiallyBounded_pow :
    ¬ IsSubexponentiallyBounded (fun n : ℕ ↦ Fin (2 ^ (n + 1))) := by
  intro ⟨_, htend⟩
  have heq : (fun n : ℕ ↦ Real.log (Nat.card (Fin (2 ^ (n + 1))) : ℝ) / (n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ ((n + 1 : ℝ) / (n : ℝ)) * Real.log 2 := by
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast; ring
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n : ℝ)) * Real.log 2)
      atTop (𝓝 (Real.log 2)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have ht1 : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine ht1.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0])
    simpa [one_mul] using hdiv.mul_const (Real.log 2)
  exact (Real.log_pos (by norm_num)).ne' (tendsto_nhds_unique (htend.congr' heq) hlim).symm

/-- Negative non-vacuity witness: infinite alphabets fail `IsSubexponentiallyBounded`. -/
theorem not_isSubexponentiallyBounded_nat :
    ¬ IsSubexponentiallyBounded (fun _ : ℕ ↦ ℕ) :=
  fun ⟨hfin, _⟩ ↦ have _ := hfin 0; _root_.not_finite ℕ

end NonVacuity

end Dynamics
