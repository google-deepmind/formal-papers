/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde

/-!
# Weighted Shifts on Köthe Sequence Spaces

Continuity, invertibility, inverse identities, and iterate seminorm formulas for bilateral and
unilateral weighted forward and backward shifts on Köthe sequence spaces $\lambda_p(A, \mathbb{Z})$
and $\lambda_p(A, \mathbb{N})$ ($p \in \{0\} \cup [1, \infty)$).

## Main declarations

- `KotheSeqSpace.kotheRatio`: the extended-real ratio $a / b \in [0, \infty]$ adopting the
  convention $0 / 0 = 1$ and $a / 0 = \infty$ for $a > 0$, with characterization lemmas
  `kotheRatio_zero_zero`, `kotheRatio_of_pos`, `kotheRatio_le_ofReal_iff`,
  `iSup_kotheRatio_mul_lt_top_iff`, `iSup_kotheRatio_div_lt_top_iff`.
- `KotheSeqSpace.BwDefined`, `KotheSeqSpace.BwInvertible`, `KotheSeqSpace.FwDefined`,
  `KotheSeqSpace.FwInvertible`, `KotheSeqSpace.UniFwDefined`, `KotheSeqSpace.UniBwDefined`:
  exact Köthe-matrix ratio conditions governing continuity and invertibility of bilateral and
  unilateral weighted shifts, with unconditional `*_def`/`*_iff` characterizations.
- `KotheSeqSpace.biBackwardShift_wellDefined_iff`, `KotheSeqSpace.biWeightedBackwardShiftCLM`,
  `KotheSeqSpace.biWeightedBackwardShiftCLE`: continuity and invertibility of bilateral weighted
  backward shifts $B_w(x)_j = w_{j+1} x_{j+1}$ on $\lambda_p(A, \mathbb{Z})$.
- `KotheSeqSpace.biForwardShift_wellDefined_iff`, `KotheSeqSpace.biWeightedForwardShiftCLM`,
  `KotheSeqSpace.biWeightedForwardShiftCLE`,
  `KotheSeqSpace.biWeightedForwardShiftCLE_symm_eq_biWeightedBackwardShiftCLE`,
  `KotheSeqSpace.biWeightedBackwardShiftCLE_symm_eq_biWeightedForwardShiftCLE`: bilateral weighted
  forward shifts $F_w(x)_j = w_{j-1} x_{j-1}$ and exact inverse identities $F_w^{-1} = B_{w'}$
  ($w'_j = w_{j-1}^{-1}$) and $B_w^{-1} = F_{w''}$ ($w''_j = w_{j+1}^{-1}$).
- `KotheSeqSpace.biWeightedForwardShiftCLM_pow_apply`,
  `KotheSeqSpace.biWeightedForwardShiftCLE_symm_pow_apply`,
  `KotheSeqSpace.biWeightedBackwardShiftCLM_pow_apply`,
  `KotheSeqSpace.biWeightedBackwardShiftCLE_symm_pow_apply`, and exact seminorm formulas on
  canonical unit vectors `single j 1`.
- `KotheSeqSpace.uniForwardShift_wellDefined_iff`, `KotheSeqSpace.uniWeightedForwardShiftCLM`,
  `KotheSeqSpace.uniBackwardShift_wellDefined_iff`, `KotheSeqSpace.uniWeightedBackwardShiftCLM`,
  and unilateral iterate formulas on `single j 1`.
- Specializations to `constOneMatrix ℤ` (`c₀(ℤ)`, `ℓᵖ(ℤ)`) and `rapidlyDecreasingMatrix` (`s(ℤ)`),
  including the polynomial iterate bounds
  `seminorm_rapidlyDecreasing_forwardShift_pow_le` and
  `seminorm_rapidlyDecreasing_forwardShift_symm_pow_le` for the unweighted forward shift on
  $s(\mathbb{Z})$, together with non-tautology witnesses `exists_not_bwDefined_constOne`,
  `exists_not_bwInvertible_constOne`, `exists_not_fwDefined_constOne`,
  `exists_not_fwInvertible_constOne`, `exists_not_uniFwDefined_constOne`, and
  `exists_not_uniBwDefined_constOne`.

## References

* Nilson C. Bernardes Jr., Félix Martínez-Giménez, Francisco Rodenas, *On Notions of Expansivity
  for Operators on Locally Convex Spaces*, arXiv:2509.12410 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal ZeroAtInfty

namespace KotheSeqSpace

/-! ### Extended-real Köthe ratio with `0 / 0 = 1` convention -/

section KotheRatio

/-- The Köthe ratio $a / b \in [0, \infty]$ with the convention $0 / 0 = 1$ (and $a / 0 = \infty$
for $a > 0$, $0 / b = 0$ for $b > 0$). -/
noncomputable def kotheRatio (a b : ℝ) : ℝ≥0∞ :=
  if a = 0 ∧ b = 0 then 1 else ENNReal.ofReal a / ENNReal.ofReal b

/-- Definitional unfolding of `KotheSeqSpace.kotheRatio`. -/
theorem kotheRatio_def (a b : ℝ) :
    kotheRatio a b = if a = 0 ∧ b = 0 then 1 else ENNReal.ofReal a / ENNReal.ofReal b := rfl

@[simp, grind =]
theorem kotheRatio_zero_zero : kotheRatio 0 0 = 1 := by simp [kotheRatio]

theorem kotheRatio_zero_of_pos {b : ℝ} (hb : 0 < b) : kotheRatio 0 b = 0 := by
  simp [kotheRatio, hb.ne']

theorem kotheRatio_of_pos_zero {a : ℝ} (ha : 0 < a) : kotheRatio a 0 = ⊤ := by
  simp [kotheRatio, ha.ne', ENNReal.div_zero (ENNReal.ofReal_pos.mpr ha).ne']

theorem kotheRatio_of_pos {a b : ℝ} (hb : 0 < b) :
    kotheRatio a b = ENNReal.ofReal (a / b) := by
  have hb0 : b ≠ 0 := hb.ne'
  simp only [kotheRatio, hb0, and_false, ite_false]
  rw [ENNReal.ofReal_div_of_pos hb]

/-- For `0 ≤ a`, `0 ≤ b`, and `1 ≤ C`, `kotheRatio a b ≤ ENNReal.ofReal C` iff `a ≤ C * b`. -/
theorem kotheRatio_le_ofReal_iff {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 1 ≤ C) :
    kotheRatio a b ≤ ENNReal.ofReal C ↔ a ≤ C * b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp [ENNReal.one_le_ofReal.mpr hC]
    · rw [kotheRatio_of_pos_zero ha_pos, mul_zero]
      exact ⟨fun h ↦ absurd h (not_le_of_gt (ENNReal.ofReal_lt_top)), fun h ↦ by linarith⟩
  · rw [kotheRatio_of_pos hb_pos, ENNReal.ofReal_le_ofReal_iff (by linarith),
      div_le_iff₀ hb_pos]

/-- Upper bound on `kotheRatio (a * c) b` from a linear domination `a * c ≤ C * b`. -/
theorem kotheRatio_mul_le_of_mul_le {a b c C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hle : a * c ≤ C * b) :
    kotheRatio (a * c) b ≤ ENNReal.ofReal (max C 1) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hac : a * c = 0 := le_antisymm (by simpa using hle) (mul_nonneg ha hc)
    rw [hac, kotheRatio_zero_zero]
    exact ENNReal.one_le_ofReal.mpr (le_max_right C 1)
  · rw [kotheRatio_of_pos hb_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hb_pos]
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hb_pos.le)

/-- Exact equivalence between finiteness of `⨆ i, kotheRatio (a i * c i) (b i)` and existence of
a uniform linear bound `∃ C ≥ 0, ∀ i, a i * c i ≤ C * b i`. -/
theorem iSup_kotheRatio_mul_lt_top_iff {ι : Type*} {a b c : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    (⨆ i : ι, kotheRatio (a i * c i) (b i)) < ⊤ ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, a i * c i ≤ C * b i := by
  constructor
  · intro hsup
    let S := ⨆ i : ι, kotheRatio (a i * c i) (b i)
    refine ⟨max S.toReal 1, by positivity, fun i ↦ ?_⟩
    have hi : kotheRatio (a i * c i) (b i) ≤ ENNReal.ofReal (max S.toReal 1) := by
      refine (le_iSup (fun j : ι ↦ kotheRatio (a j * c j) (b j)) i).trans ?_
      rw [← ENNReal.ofReal_toReal hsup.ne]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    exact (kotheRatio_le_ofReal_iff (mul_nonneg (ha i) (hc i)) (hb i) (le_max_right _ _)).mp hi
  · rintro ⟨C, _, hle⟩
    refine lt_of_le_of_lt (iSup_le fun i ↦
      kotheRatio_mul_le_of_mul_le (ha i) (hb i) (hc i) (hle i)) ENNReal.ofReal_lt_top

/-- Exact equivalence for inverse-weight ratios `kotheRatio (a i) (b i * c i)`. -/
theorem iSup_kotheRatio_div_lt_top_iff {ι : Type*} {a b c : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 < c i) :
    (⨆ i : ι, kotheRatio (a i) (b i * c i)) < ⊤ ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, a i ≤ C * (b i * c i) := by
  simpa only [mul_one] using
    iSup_kotheRatio_mul_lt_top_iff ha (fun i ↦ mul_nonneg (hb i) (hc i).le) (fun _ ↦ zero_le_one)

end KotheRatio

/-! ### Continuity and invertibility conditions for weighted shifts -/

section ShiftConditions

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Condition `(Bw-Defined)` for the bilateral weighted backward shift $B_w(x)_j = w_{j+1} x_{j+1}$
to map $\lambda_p(A, \mathbb{Z})$ continuously into itself: for every $k \in \mathbb{N}$ there
exists $m \in \mathbb{N}$ such that $A_{j+1, m} = 0 \implies A_{j, k} = 0$ and
$\sup_{j \in \mathbb{Z}} \frac{A_{j, k} |w_{j+1}|}{A_{j+1, m}} < \infty$ (with $0/0 = 1$). -/
def BwDefined (A : ℤ → ℕ → ℝ) (w : ℤ → 𝕜) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ,
    (∀ j : ℤ, A (j + 1) m = 0 → A j k = 0) ∧
    (⨆ j : ℤ, kotheRatio (A j k * ‖w (j + 1)‖) (A (j + 1) m)) < ⊤

/-- Definitional unfolding of `KotheSeqSpace.BwDefined`. -/
theorem bwDefined_def (A : ℤ → ℕ → ℝ) (w : ℤ → 𝕜) :
    BwDefined A w =
      (∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℤ, A (j + 1) m = 0 → A j k = 0) ∧
        (⨆ j : ℤ, kotheRatio (A j k * ‖w (j + 1)‖) (A (j + 1) m)) < ⊤) := rfl

/-- Characterization of `KotheSeqSpace.BwDefined`. -/
@[simp, grind =]
theorem bwDefined_iff {A : ℤ → ℕ → ℝ} {w : ℤ → 𝕜} :
    BwDefined A w ↔
      ∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℤ, A (j + 1) m = 0 → A j k = 0) ∧
        (⨆ j : ℤ, kotheRatio (A j k * ‖w (j + 1)‖) (A (j + 1) m)) < ⊤ := Iff.rfl

/-- Condition `(Bw-Invertible)` for the bilateral weighted backward shift $B_w$ on
$\lambda_p(A, \mathbb{Z})$ to have a continuous inverse $B_w^{-1}$: for every $k \in \mathbb{N}$
there exists $m \in \mathbb{N}$ such that $A_{j, m} = 0 \implies A_{j+1, k} = 0$ and
$\sup_{j \in \mathbb{Z}} \frac{A_{j+1, k}}{A_{j, m} |w_{j+1}|} < \infty$ (with $0/0 = 1$). -/
def BwInvertible (A : ℤ → ℕ → ℝ) (w : ℤ → 𝕜) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ,
    (∀ j : ℤ, A j m = 0 → A (j + 1) k = 0) ∧
    (⨆ j : ℤ, kotheRatio (A (j + 1) k) (A j m * ‖w (j + 1)‖)) < ⊤

/-- Definitional unfolding of `KotheSeqSpace.BwInvertible`. -/
theorem bwInvertible_def (A : ℤ → ℕ → ℝ) (w : ℤ → 𝕜) :
    BwInvertible A w =
      (∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℤ, A j m = 0 → A (j + 1) k = 0) ∧
        (⨆ j : ℤ, kotheRatio (A (j + 1) k) (A j m * ‖w (j + 1)‖)) < ⊤) := rfl

/-- Characterization of `KotheSeqSpace.BwInvertible`. -/
@[simp, grind =]
theorem bwInvertible_iff {A : ℤ → ℕ → ℝ} {w : ℤ → 𝕜} :
    BwInvertible A w ↔
      ∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℤ, A j m = 0 → A (j + 1) k = 0) ∧
        (⨆ j : ℤ, kotheRatio (A (j + 1) k) (A j m * ‖w (j + 1)‖)) < ⊤ := Iff.rfl

/-- Condition `(Fw-Defined)` for the bilateral weighted forward shift $F_w(x)_j = w_{j-1} x_{j-1}$
to map $\lambda_p(A, \mathbb{Z})$ continuously into itself: for every $k \in \mathbb{N}$ there
exists $m \in \mathbb{N}$ such that $A_{j, m} = 0 \implies A_{j+1, k} = 0$ and
$\sup_{j \in \mathbb{Z}} \frac{A_{j+1, k} |w_j|}{A_{j, m}} < \infty$ (with $0/0 = 1$). -/
def FwDefined (A : ℤ → ℕ → ℝ) (w : ℤ → 𝕜) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ,
    (∀ j : ℤ, A j m = 0 → A (j + 1) k = 0) ∧
    (⨆ j : ℤ, kotheRatio (A (j + 1) k * ‖w j‖) (A j m)) < ⊤

/-- Definitional unfolding of `KotheSeqSpace.FwDefined`. -/
theorem fwDefined_def (A : ℤ → ℕ → ℝ) (w : ℤ → 𝕜) :
    FwDefined A w =
      (∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℤ, A j m = 0 → A (j + 1) k = 0) ∧
        (⨆ j : ℤ, kotheRatio (A (j + 1) k * ‖w j‖) (A j m)) < ⊤) := rfl

/-- Characterization of `KotheSeqSpace.FwDefined`. -/
@[simp, grind =]
theorem fwDefined_iff {A : ℤ → ℕ → ℝ} {w : ℤ → 𝕜} :
    FwDefined A w ↔
      ∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℤ, A j m = 0 → A (j + 1) k = 0) ∧
        (⨆ j : ℤ, kotheRatio (A (j + 1) k * ‖w j‖) (A j m)) < ⊤ := Iff.rfl

/-- Condition `(Fw-Invertible)` for the bilateral weighted forward shift $F_w$ on
$\lambda_p(A, \mathbb{Z})$ to have a continuous inverse $F_w^{-1}$: for every $k \in \mathbb{N}$
there exists $m \in \mathbb{N}$ such that $A_{j+1, m} = 0 \implies A_{j, k} = 0$ and
$\sup_{j \in \mathbb{Z}} \frac{A_{j, k}}{A_{j+1, m} |w_j|} < \infty$ (with $0/0 = 1$). -/
def FwInvertible (A : ℤ → ℕ → ℝ) (w : ℤ → 𝕜) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ,
    (∀ j : ℤ, A (j + 1) m = 0 → A j k = 0) ∧
    (⨆ j : ℤ, kotheRatio (A j k) (A (j + 1) m * ‖w j‖)) < ⊤

/-- Definitional unfolding of `KotheSeqSpace.FwInvertible`. -/
theorem fwInvertible_def (A : ℤ → ℕ → ℝ) (w : ℤ → 𝕜) :
    FwInvertible A w =
      (∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℤ, A (j + 1) m = 0 → A j k = 0) ∧
        (⨆ j : ℤ, kotheRatio (A j k) (A (j + 1) m * ‖w j‖)) < ⊤) := rfl

/-- Characterization of `KotheSeqSpace.FwInvertible`. -/
@[simp, grind =]
theorem fwInvertible_iff {A : ℤ → ℕ → ℝ} {w : ℤ → 𝕜} :
    FwInvertible A w ↔
      ∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℤ, A (j + 1) m = 0 → A j k = 0) ∧
        (⨆ j : ℤ, kotheRatio (A j k) (A (j + 1) m * ‖w j‖)) < ⊤ := Iff.rfl

/-- Condition for the unilateral weighted forward shift $F_w$ on $\lambda_p(A, \mathbb{N})$ to be
a continuous operator. -/
def UniFwDefined (A : ℕ → ℕ → ℝ) (w : ℕ → 𝕜) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ,
    (∀ j : ℕ, A j m = 0 → A (j + 1) k = 0) ∧
    (⨆ j : ℕ, kotheRatio (A (j + 1) k * ‖w j‖) (A j m)) < ⊤

/-- Definitional unfolding of `KotheSeqSpace.UniFwDefined`. -/
theorem uniFwDefined_def (A : ℕ → ℕ → ℝ) (w : ℕ → 𝕜) :
    UniFwDefined A w =
      (∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℕ, A j m = 0 → A (j + 1) k = 0) ∧
        (⨆ j : ℕ, kotheRatio (A (j + 1) k * ‖w j‖) (A j m)) < ⊤) := rfl

/-- Characterization of `KotheSeqSpace.UniFwDefined`. -/
@[simp, grind =]
theorem uniFwDefined_iff {A : ℕ → ℕ → ℝ} {w : ℕ → 𝕜} :
    UniFwDefined A w ↔
      ∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℕ, A j m = 0 → A (j + 1) k = 0) ∧
        (⨆ j : ℕ, kotheRatio (A (j + 1) k * ‖w j‖) (A j m)) < ⊤ := Iff.rfl

/-- Condition for the unilateral weighted backward shift $B_w$ on $\lambda_p(A, \mathbb{N})$ to be
a continuous operator. -/
def UniBwDefined (A : ℕ → ℕ → ℝ) (w : ℕ → 𝕜) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ,
    (∀ j : ℕ, A (j + 1) m = 0 → A j k = 0) ∧
    (⨆ j : ℕ, kotheRatio (A j k * ‖w (j + 1)‖) (A (j + 1) m)) < ⊤

/-- Definitional unfolding of `KotheSeqSpace.UniBwDefined`. -/
theorem uniBwDefined_def (A : ℕ → ℕ → ℝ) (w : ℕ → 𝕜) :
    UniBwDefined A w =
      (∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℕ, A (j + 1) m = 0 → A j k = 0) ∧
        (⨆ j : ℕ, kotheRatio (A j k * ‖w (j + 1)‖) (A (j + 1) m)) < ⊤) := rfl

/-- Characterization of `KotheSeqSpace.UniBwDefined`. -/
@[simp, grind =]
theorem uniBwDefined_iff {A : ℕ → ℕ → ℝ} {w : ℕ → 𝕜} :
    UniBwDefined A w ↔
      ∀ k : ℕ, ∃ m : ℕ,
        (∀ j : ℕ, A (j + 1) m = 0 → A j k = 0) ∧
        (⨆ j : ℕ, kotheRatio (A j k * ‖w (j + 1)‖) (A (j + 1) m)) < ⊤ := Iff.rfl

/-- Linear-bound characterization of `BwDefined` when `∀ j, w j ≠ 0` and `A ≥ 0`. -/
theorem bwDefined_iff_exists_le {A : ℤ → ℕ → ℝ} {w : ℤ → 𝕜}
    (hA : ∀ j k, 0 ≤ A j k) (hw : ∀ j, w j ≠ 0) :
    BwDefined A w ↔ ∀ k : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℤ, A j k * ‖w (j + 1)‖ ≤ C * A (j + 1) m := by
  refine forall_congr' fun k ↦ exists_congr fun m ↦ ?_
  rw [iSup_kotheRatio_mul_lt_top_iff (fun j ↦ hA j k) (fun j ↦ hA (j + 1) m)
    (fun j ↦ norm_nonneg _)]
  refine ⟨fun h ↦ h.2, fun ⟨C, hC, hle⟩ ↦ ⟨fun j hj0 ↦ ?_, C, hC, hle⟩⟩
  have h0 : A j k * ‖w (j + 1)‖ = 0 :=
    le_antisymm (by simpa [hj0] using hle j) (mul_nonneg (hA j k) (norm_nonneg _))
  exact (mul_eq_zero.mp h0).resolve_right (norm_ne_zero_iff.mpr (hw (j + 1)))

/-- Linear-bound characterization of `FwDefined` when `∀ j, w j ≠ 0` and `A ≥ 0`. -/
theorem fwDefined_iff_exists_le {A : ℤ → ℕ → ℝ} {w : ℤ → 𝕜}
    (hA : ∀ j k, 0 ≤ A j k) (hw : ∀ j, w j ≠ 0) :
    FwDefined A w ↔ ∀ k : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℤ, A (j + 1) k * ‖w j‖ ≤ C * A j m := by
  refine forall_congr' fun k ↦ exists_congr fun m ↦ ?_
  rw [iSup_kotheRatio_mul_lt_top_iff (fun j ↦ hA (j + 1) k) (fun j ↦ hA j m)
    (fun j ↦ norm_nonneg _)]
  refine ⟨fun h ↦ h.2, fun ⟨C, hC, hle⟩ ↦ ⟨fun j hj0 ↦ ?_, C, hC, hle⟩⟩
  have h0 : A (j + 1) k * ‖w j‖ = 0 :=
    le_antisymm (by simpa [hj0] using hle j) (mul_nonneg (hA (j + 1) k) (norm_nonneg _))
  exact (mul_eq_zero.mp h0).resolve_right (norm_ne_zero_iff.mpr (hw j))

/-- `BwInvertible A w` is equivalent to `FwDefined A (fun j ↦ (w (j + 1))⁻¹)` for nonzero `w`. -/
theorem bwInvertible_iff_fwDefined_inv {A : ℤ → ℕ → ℝ} {w : ℤ → 𝕜}
    (hA : ∀ j k, 0 ≤ A j k) (hw : ∀ j, w j ≠ 0) :
    BwInvertible A w ↔ FwDefined A (fun j ↦ (w (j + 1))⁻¹) := by
  have hw' : ∀ j, (w (j + 1))⁻¹ ≠ 0 := fun j ↦ inv_ne_zero (hw (j + 1))
  rw [fwDefined_iff_exists_le hA hw']
  refine forall_congr' fun k ↦ exists_congr fun m ↦ ?_
  rw [iSup_kotheRatio_div_lt_top_iff (fun j ↦ hA (j + 1) k) (fun j ↦ hA j m)
    (fun j ↦ norm_pos_iff.mpr (hw (j + 1)))]
  constructor
  · rintro ⟨_, C, hC, hle⟩
    refine ⟨C, hC, fun j ↦ ?_⟩
    rw [norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr (hw (j + 1))), mul_assoc]
    exact hle j
  · rintro ⟨C, hC, hle⟩
    refine ⟨fun j hj0 ↦ ?_, C, hC, fun j ↦ ?_⟩
    · have h0 : A (j + 1) k * ‖(w (j + 1))⁻¹‖ = 0 :=
        le_antisymm (by simpa [hj0] using hle j) (mul_nonneg (hA (j + 1) k) (norm_nonneg _))
      exact (mul_eq_zero.mp h0).resolve_right (norm_ne_zero_iff.mpr (hw' j))
    · have hj := hle j
      rw [norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr (hw (j + 1))), mul_assoc] at hj
      exact hj

/-- `FwInvertible A w` is equivalent to `BwDefined A (fun j ↦ (w (j - 1))⁻¹)` for nonzero `w`. -/
theorem fwInvertible_iff_bwDefined_inv {A : ℤ → ℕ → ℝ} {w : ℤ → 𝕜}
    (hA : ∀ j k, 0 ≤ A j k) (hw : ∀ j, w j ≠ 0) :
    FwInvertible A w ↔ BwDefined A (fun j ↦ (w (j - 1))⁻¹) := by
  have hw' : ∀ j, (w (j - 1))⁻¹ ≠ 0 := fun j ↦ inv_ne_zero (hw (j - 1))
  rw [bwDefined_iff_exists_le hA hw']
  refine forall_congr' fun k ↦ exists_congr fun m ↦ ?_
  rw [iSup_kotheRatio_div_lt_top_iff (fun j ↦ hA j k) (fun j ↦ hA (j + 1) m)
    (fun j ↦ norm_pos_iff.mpr (hw j))]
  constructor
  · rintro ⟨_, C, hC, hle⟩
    refine ⟨C, hC, fun j ↦ ?_⟩
    rw [add_sub_cancel_right, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr (hw j)), mul_assoc]
    exact hle j
  · rintro ⟨C, hC, hle⟩
    refine ⟨fun j hj0 ↦ ?_, C, hC, fun j ↦ ?_⟩
    · have h0 : A j k * ‖(w (j + 1 - 1))⁻¹‖ = 0 :=
        le_antisymm (by simpa [hj0] using hle j) (mul_nonneg (hA j k) (norm_nonneg _))
      exact (mul_eq_zero.mp h0).resolve_right (norm_ne_zero_iff.mpr (hw' (j + 1)))
    · have hj := hle j
      rw [add_sub_cancel_right, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr (hw j)),
        mul_assoc] at hj
      exact hj

/-- Linear-bound characterization of `UniFwDefined` when `∀ j, w j ≠ 0` and `A ≥ 0`. -/
theorem uniFwDefined_iff_exists_le {A : ℕ → ℕ → ℝ} {w : ℕ → 𝕜}
    (hA : ∀ j k, 0 ≤ A j k) (hw : ∀ j, w j ≠ 0) :
    UniFwDefined A w ↔ ∀ k : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, A (j + 1) k * ‖w j‖ ≤ C * A j m := by
  refine forall_congr' fun k ↦ exists_congr fun m ↦ ?_
  rw [iSup_kotheRatio_mul_lt_top_iff (fun j ↦ hA (j + 1) k) (fun j ↦ hA j m)
    (fun j ↦ norm_nonneg _)]
  refine ⟨fun h ↦ h.2, fun ⟨C, hC, hle⟩ ↦ ⟨fun j hj0 ↦ ?_, C, hC, hle⟩⟩
  have h0 : A (j + 1) k * ‖w j‖ = 0 :=
    le_antisymm (by simpa [hj0] using hle j) (mul_nonneg (hA (j + 1) k) (norm_nonneg _))
  exact (mul_eq_zero.mp h0).resolve_right (norm_ne_zero_iff.mpr (hw j))

/-- Linear-bound characterization of `UniBwDefined` when `∀ j, w j ≠ 0` and `A ≥ 0`. -/
theorem uniBwDefined_iff_exists_le {A : ℕ → ℕ → ℝ} {w : ℕ → 𝕜}
    (hA : ∀ j k, 0 ≤ A j k) (hw : ∀ j, w j ≠ 0) :
    UniBwDefined A w ↔ ∀ k : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, A j k * ‖w (j + 1)‖ ≤ C * A (j + 1) m := by
  refine forall_congr' fun k ↦ exists_congr fun m ↦ ?_
  rw [iSup_kotheRatio_mul_lt_top_iff (fun j ↦ hA j k) (fun j ↦ hA (j + 1) m)
    (fun j ↦ norm_nonneg _)]
  refine ⟨fun h ↦ h.2, fun ⟨C, hC, hle⟩ ↦ ⟨fun j hj0 ↦ ?_, C, hC, hle⟩⟩
  have h0 : A j k * ‖w (j + 1)‖ = 0 :=
    le_antisymm (by simpa [hj0] using hle j) (mul_nonneg (hA j k) (norm_nonneg _))
  exact (mul_eq_zero.mp h0).resolve_right (norm_ne_zero_iff.mpr (hw (j + 1)))

end ShiftConditions

/-! ### Generic automatic continuity and seminorm-bound extraction on `KotheSeqSpace` -/

section GenericContinuity

variable {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} {p : ℝ}

/-- Every `𝕜`-linear self-map `T` of `KotheSeqSpace 𝕜 A p` whose coordinate maps `x ↦ T x j`
are continuous is continuous (via De Wilde's closed graph theorem on the Fréchet space
`KotheSeqSpace 𝕜 A p`). -/
theorem continuous_of_continuous_coord [ValidParams A p]
    (T : KotheSeqSpace 𝕜 A p →ₗ[𝕜] KotheSeqSpace 𝕜 A p)
    (hcoord : ∀ j : J, Continuous (fun x : KotheSeqSpace 𝕜 A p ↦ T x j)) :
    Continuous T := by
  have _ : FirstCountableTopology (KotheSeqSpace 𝕜 A p) :=
    (inferInstance : IsFrechetSpace 𝕜 (KotheSeqSpace 𝕜 A p)).firstCountableTopology
  have _ : BaireSpace (KotheSeqSpace 𝕜 A p) :=
    (inferInstance : IsFrechetSpace 𝕜 (KotheSeqSpace 𝕜 A p)).baireSpace
  have hwsR : WithSeminorms (fun k ↦ (seminorm 𝕜 A p k).restrictScalars ℝ) := by
    have h := withSeminorms 𝕜 A p
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at h ⊢
    exact h
  have _ : WebbedSpace ℝ (KotheSeqSpace 𝕜 A p) :=
    ⟨⟨CompletingWeb.ofCountableSeminorms hwsR⟩⟩
  refine (T.restrictScalars ℝ).continuous_of_isClosed_graph_webbed ?_
  have hgraph : ((T.restrictScalars ℝ).graph :
      Set (KotheSeqSpace 𝕜 A p × KotheSeqSpace 𝕜 A p)) =
      ⋂ j : J, { z | T z.1 j = z.2 j } := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearMap.coe_restrictScalars,
      Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h j ↦ by rw [h], fun h ↦ ext_of_forall fun j ↦ (h j).symm⟩
  rw [hgraph]
  exact isClosed_iInter fun j ↦
    isClosed_eq ((hcoord j).comp continuous_fst) ((coordCLM j).continuous.comp continuous_snd)

/-- Any continuous linear map `T : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p` satisfies a
single-index seminorm domination bound `seminorm k (T x) ≤ C * seminorm m x`. -/
theorem exists_seminorm_bound_of_continuous [ValidParams A p]
    (T : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) (k : ℕ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : KotheSeqSpace 𝕜 A p, seminorm 𝕜 A p k (T x) ≤ C * seminorm 𝕜 A p m x := by
  obtain ⟨s, C, hC⟩ :=
    (Seminorm.bound_of_continuous (withSeminorms 𝕜 A p)
      ((seminorm 𝕜 A p k).comp T.toLinearMap)
      (((withSeminorms 𝕜 A p).continuous_seminorm k).comp T.continuous))
  obtain ⟨m, hm⟩ := (isDirectedSeminormFamily (𝕜 := 𝕜) (A := A) (p := p)).exists_finset_sup_le s
  refine ⟨m, C, C.coe_nonneg, fun x ↦ ?_⟩
  have hx := hC.2 x
  simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, FunLike.coe_smul,
    NNReal.smul_def] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (hm x) C.coe_nonneg)

/-- Membership in `IsKotheSeq` for a weighted reindexed sequence `fun j ↦ c j * x (σ j)` along an
injective reindexing `σ : J → J` under a uniform matrix bound. -/
theorem isKotheSeq_comp_weighted [h : ValidParams A p] {σ : J → J}
    (hσ : Function.Injective σ) {c : J → 𝕜}
    (hbound : ∀ k : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : J, A j k * ‖c j‖ ≤ C * A (σ j) m)
    (x : KotheSeqSpace 𝕜 A p) : IsKotheSeq 𝕜 A p (fun j : J ↦ c j * x (σ j)) := by
  have hpoint : ∀ {k m : ℕ} {C : ℝ}, (∀ j, A j k * ‖c j‖ ≤ C * A (σ j) m) →
      ∀ j, ‖c j * x (σ j)‖ * A j k ≤ C * (‖x (σ j)‖ * A (σ j) m) := fun {k m C} hle j ↦ by
    calc ‖c j * x (σ j)‖ * A j k = ‖x (σ j)‖ * (A j k * ‖c j‖) := by rw [norm_mul]; ring
      _ ≤ ‖x (σ j)‖ * (C * A (σ j) m) := mul_le_mul_of_nonneg_left (hle j) (norm_nonneg _)
      _ = C * (‖x (σ j)‖ * A (σ j) m) := by ring
  rcases h.exponent_valid with rfl | hp1
  · rw [isKotheSeq_zero_iff]; intro k
    obtain ⟨m, C, _, hle⟩ := hbound k
    have ht : Tendsto (fun j : J ↦ C * (‖x (σ j)‖ * A (σ j) m)) cofinite (𝓝 0) := by
      have h1 := ((isKotheSeq_zero_iff.mp x.mem m).comp hσ.tendsto_cofinite).const_mul C
      simpa only [mul_zero, Function.comp_def] using h1
    refine squeeze_zero_norm (fun j ↦ ?_) ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k))]
    exact hpoint hle j
  · rw [isKotheSeq_of_one_le_iff hp1]; intro k
    obtain ⟨m, C, hC, hle⟩ := hbound k
    have hp_pos : 0 < p := by linarith
    have hsum : Summable (fun j : J ↦ (C * (‖x (σ j)‖ * A (σ j) m)) ^ p) := by
      have hcomp := ((isKotheSeq_of_one_le_iff hp1).mp x.mem m).comp_injective hσ
      refine (hcomp.mul_left (C ^ p)).congr fun j ↦ ?_
      exact (Real.mul_rpow hC (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg (σ j) m))).symm
    exact hsum.of_nonneg_of_le
      (fun j ↦ Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k)) _)
      (fun j ↦ Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k))
        (hpoint hle j) hp_pos.le)

/-- Generic seminorm bound for a weighted reindexed map `y j = c j * x (σ j)` along an injective
`σ : J → J`. -/
theorem seminorm_comp_weighted_le [h : ValidParams A p] {σ : J → J}
    (hσ : Function.Injective σ) {c : J → 𝕜} {k m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ j : J, A j k * ‖c j‖ ≤ C * A (σ j) m)
    {x y : KotheSeqSpace 𝕜 A p} (hy : ∀ j : J, y j = c j * x (σ j)) :
    seminorm 𝕜 A p k y ≤ C * seminorm 𝕜 A p m x := by
  have hpoint : ∀ j : J, ‖y j‖ * A j k ≤ C * (‖x (σ j)‖ * A (σ j) m) := fun j ↦ by
    rw [hy j, norm_mul]
    calc ‖c j‖ * ‖x (σ j)‖ * A j k = ‖x (σ j)‖ * (A j k * ‖c j‖) := by ring
      _ ≤ ‖x (σ j)‖ * (C * A (σ j) m) := mul_le_mul_of_nonneg_left (hle j) (norm_nonneg _)
      _ = C * (‖x (σ j)‖ * A (σ j) m) := by ring
  rcases h.exponent_valid with rfl | hp1
  · let _ : TopologicalSpace J := ⊥; have _ : DiscreteTopology J := ⟨rfl⟩
    rw [seminorm_zero_eq_norm_toC0]
    refine (ZeroAtInftyContinuousMap.norm_le (mul_nonneg hC (apply_nonneg _ _))).mpr fun j ↦ ?_
    rw [toC0_apply, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (h.isKotheMatrix.nonneg j k),
      mul_comm]
    exact (hpoint j).trans (mul_le_mul_of_nonneg_left (norm_coord_mul_le_seminorm m x (σ j)) hC)
  · have hp_pos : 0 < p := by linarith
    have hp0 : p ≠ 0 := by linarith
    rw [seminorm_eq_tsum hp1, seminorm_eq_tsum hp1]
    have hsum_x := (isKotheSeq_of_one_le_iff hp1).mp x.mem m
    have hsum_y := (isKotheSeq_of_one_le_iff hp1).mp y.mem k
    have hsum_comp : Summable (fun j : J ↦ (‖x (σ j)‖ * A (σ j) m) ^ p) :=
      hsum_x.comp_injective hσ
    have htsum_le : ∑' j : J, (‖y j‖ * A j k) ^ p ≤
        C ^ p * ∑' i : J, (‖x i‖ * A i m) ^ p := by
      calc ∑' j : J, (‖y j‖ * A j k) ^ p
          ≤ ∑' j : J, C ^ p * (‖x (σ j)‖ * A (σ j) m) ^ p := by
            refine hsum_y.tsum_le_tsum (fun j ↦ ?_) (hsum_comp.mul_left (C ^ p))
            rw [← Real.mul_rpow hC (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg (σ j) m))]
            exact Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k))
              (hpoint j) hp_pos.le
        _ = C ^ p * ∑' j : J, (‖x (σ j)‖ * A (σ j) m) ^ p := tsum_mul_left
        _ ≤ C ^ p * ∑' i : J, (‖x i‖ * A i m) ^ p :=
            mul_le_mul_of_nonneg_left (hsum_comp.tsum_le_tsum_of_inj σ hσ
              (fun i _ ↦ Real.rpow_nonneg
                (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg i m)) _)
              (fun _ ↦ le_rfl) hsum_x) (Real.rpow_nonneg hC p)
    calc (∑' j : J, (‖y j‖ * A j k) ^ p) ^ (1 / p)
        ≤ (C ^ p * ∑' i : J, (‖x i‖ * A i m) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (tsum_nonneg fun j ↦
              Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg j k)) _)
            htsum_le (by positivity)
      _ = C * (∑' i : J, (‖x i‖ * A i m) ^ p) ^ (1 / p) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hC p) (tsum_nonneg fun i ↦
              Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg i m)) _),
            ← Real.rpow_mul hC, mul_one_div_cancel hp0, Real.rpow_one]

/-- Continuous linear operator `x ↦ (fun j ↦ c j * x (σ j))` on `KotheSeqSpace 𝕜 A p` for an
injective reindexing `σ : J → J` and weights `c : J → 𝕜` satisfying the matrix bound. -/
noncomputable def weightedReindexCLM [ValidParams A p] {σ : J → J}
    (hσ : Function.Injective σ) (c : J → 𝕜)
    (hbound : ∀ k : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : J, A j k * ‖c j‖ ≤ C * A (σ j) m) :
    KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p :=
  let f : KotheSeqSpace 𝕜 A p →ₗ[𝕜] KotheSeqSpace 𝕜 A p :=
    { toFun := fun x ↦ ⟨fun j ↦ c j * x (σ j), isKotheSeq_comp_weighted hσ hbound x⟩
      map_add' := fun x y ↦ ext_of_forall fun j ↦ by simp [mul_add]
      map_smul' := fun s x ↦ ext_of_forall fun j ↦ by simp [mul_left_comm] }
  { __ := f
    cont := (withSeminorms 𝕜 A p).continuous_of_isBounded (withSeminorms 𝕜 A p) f fun k ↦ by
      obtain ⟨m, C, hC, hle⟩ := hbound k
      refine ⟨{m}, C.toNNReal, fun x ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, FunLike.coe_smul, NNReal.smul_def,
        Real.coe_toNNReal C hC]
      exact seminorm_comp_weighted_le hσ hC hle (fun _ ↦ rfl) }

end GenericContinuity

/-! ### Bilateral weighted backward and forward shifts on $\lambda_p(A, \mathbb{Z})$ -/

section BilateralShifts

variable {𝕜 : Type*} [RCLike 𝕜] {A : ℤ → ℕ → ℝ} {p : ℝ}

/-- Well-definedness characterization for the bilateral weighted backward shift
`B_w(x)_j = w (j + 1) * x (j + 1)` on `KotheSeqSpace 𝕜 A p` (for nonzero weights `w`). -/
theorem biBackwardShift_wellDefined_iff [h : ValidParams A p] {w : ℤ → 𝕜} (hw : ∀ j, w j ≠ 0) :
    (∀ x : KotheSeqSpace 𝕜 A p, IsKotheSeq 𝕜 A p (fun j ↦ w (j + 1) * x (j + 1))) ↔
      BwDefined A w := by
  rw [bwDefined_iff_exists_le h.isKotheMatrix.nonneg hw]
  constructor
  · intro hmem
    let T : KotheSeqSpace 𝕜 A p →ₗ[𝕜] KotheSeqSpace 𝕜 A p :=
      { toFun := fun x ↦ ⟨fun j ↦ w (j + 1) * x (j + 1), hmem x⟩
        map_add' := fun x y ↦ ext_of_forall fun j ↦ by simp [mul_add]
        map_smul' := fun c x ↦ ext_of_forall fun j ↦ by simp [mul_left_comm] }
    have hcont : Continuous T := continuous_of_continuous_coord T fun j ↦
      continuous_const.mul (coordCLM (𝕜 := 𝕜) (A := A) (p := p) (j + 1)).continuous
    let Tclm : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p := ⟨T, hcont⟩
    intro k
    obtain ⟨m, C, hC, hbd⟩ := exists_seminorm_bound_of_continuous Tclm k
    refine ⟨m, C, hC, fun j ↦ ?_⟩
    have hj := hbd (single (j + 1) (1 : 𝕜))
    have hTsingle : Tclm (single (j + 1) (1 : 𝕜)) = single j (w (j + 1)) := by
      classical
      refine ext_of_forall fun i ↦ ?_
      change w (i + 1) * single (A := A) (p := p) (j + 1) (1 : 𝕜) (i + 1) =
        single (A := A) (p := p) j (w (j + 1)) i
      rw [single_apply, single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i + 1 ≠ j + 1 := fun h1 ↦ hij (add_right_cancel h1)
        simp [hij, hij']
    rw [hTsingle, seminorm_single, seminorm_single, norm_one, one_mul, mul_comm] at hj
    exact hj
  · intro hbd x
    exact isKotheSeq_comp_weighted (σ := fun j : ℤ ↦ j + 1) (fun _ _ h ↦ add_right_cancel h) hbd x

/-- The bilateral weighted backward shift `B_w(x)_j = w (j + 1) * x (j + 1)` as a continuous
linear operator on `KotheSeqSpace 𝕜 A p` whenever `BwDefined A w` holds. -/
noncomputable def biWeightedBackwardShiftCLM [h : ValidParams A p] (w : ℤ → 𝕜)
    (hBw : BwDefined A w) : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p :=
  weightedReindexCLM (σ := fun j : ℤ ↦ j + 1) (fun _ _ h1 ↦ add_right_cancel h1)
    (fun j ↦ w (j + 1)) fun k ↦ by
      obtain ⟨m, _, hsup⟩ := hBw k
      exact ⟨m, (iSup_kotheRatio_mul_lt_top_iff (fun j ↦ h.isKotheMatrix.nonneg j k)
        (fun j ↦ h.isKotheMatrix.nonneg (j + 1) m) (fun j ↦ norm_nonneg _)).mp hsup⟩

@[simp, grind =]
theorem biWeightedBackwardShiftCLM_apply [ValidParams A p] (w : ℤ → 𝕜) (hBw : BwDefined A w)
    (x : KotheSeqSpace 𝕜 A p) (j : ℤ) :
    biWeightedBackwardShiftCLM (A := A) (p := p) w hBw x j = w (j + 1) * x (j + 1) := rfl

/-- Well-definedness characterization for the bilateral weighted forward shift
`F_w(x)_j = w (j - 1) * x (j - 1)` on `KotheSeqSpace 𝕜 A p` (for nonzero weights `w`). -/
theorem biForwardShift_wellDefined_iff [h : ValidParams A p] {w : ℤ → 𝕜} (hw : ∀ j, w j ≠ 0) :
    (∀ x : KotheSeqSpace 𝕜 A p, IsKotheSeq 𝕜 A p (fun j ↦ w (j - 1) * x (j - 1))) ↔
      FwDefined A w := by
  rw [fwDefined_iff_exists_le h.isKotheMatrix.nonneg hw]
  constructor
  · intro hmem
    let T : KotheSeqSpace 𝕜 A p →ₗ[𝕜] KotheSeqSpace 𝕜 A p :=
      { toFun := fun x ↦ ⟨fun j ↦ w (j - 1) * x (j - 1), hmem x⟩
        map_add' := fun x y ↦ ext_of_forall fun j ↦ by simp [mul_add]
        map_smul' := fun c x ↦ ext_of_forall fun j ↦ by simp [mul_left_comm] }
    have hcont : Continuous T := continuous_of_continuous_coord T fun j ↦
      continuous_const.mul (coordCLM (𝕜 := 𝕜) (A := A) (p := p) (j - 1)).continuous
    let Tclm : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p := ⟨T, hcont⟩
    intro k
    obtain ⟨m, C, hC, hbd⟩ := exists_seminorm_bound_of_continuous Tclm k
    refine ⟨m, C, hC, fun j ↦ ?_⟩
    have hj := hbd (single j (1 : 𝕜))
    have hTsingle : Tclm (single j (1 : 𝕜)) = single (j + 1) (w j) := by
      classical
      refine ext_of_forall fun i ↦ ?_
      change w (i - 1) * single (A := A) (p := p) j (1 : 𝕜) (i - 1) =
        single (A := A) (p := p) (j + 1) (w j) i
      rw [single_apply, single_apply]
      by_cases hij : i = j + 1
      · subst hij; simp
      · have hij' : i - 1 ≠ j := fun h1 ↦ hij (by omega)
        simp [hij, hij']
    rw [hTsingle, seminorm_single, seminorm_single, norm_one, one_mul, mul_comm] at hj
    exact hj
  · intro hbd x
    refine isKotheSeq_comp_weighted (σ := fun j : ℤ ↦ j - 1) (fun _ _ h ↦ sub_left_inj.mp h)
      (fun k ↦ ?_) x
    obtain ⟨m, C, hC, hle⟩ := hbd k
    exact ⟨m, C, hC, fun j ↦ by simpa only [sub_add_cancel] using hle (j - 1)⟩

/-- The bilateral weighted forward shift `F_w(x)_j = w (j - 1) * x (j - 1)` as a continuous
linear operator on `KotheSeqSpace 𝕜 A p` whenever `FwDefined A w` holds. -/
noncomputable def biWeightedForwardShiftCLM [h : ValidParams A p] (w : ℤ → 𝕜)
    (hFw : FwDefined A w) : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p :=
  weightedReindexCLM (σ := fun j : ℤ ↦ j - 1) (fun _ _ h1 ↦ sub_left_inj.mp h1)
    (fun j ↦ w (j - 1)) fun k ↦ by
      obtain ⟨m, _, hsup⟩ := hFw k
      obtain ⟨C, hC, hle⟩ :=
        (iSup_kotheRatio_mul_lt_top_iff (fun j ↦ h.isKotheMatrix.nonneg (j + 1) k)
          (fun j ↦ h.isKotheMatrix.nonneg j m) (fun j ↦ norm_nonneg _)).mp hsup
      exact ⟨m, C, hC, fun j ↦ by simpa only [sub_add_cancel] using hle (j - 1)⟩

@[simp, grind =]
theorem biWeightedForwardShiftCLM_apply [ValidParams A p] (w : ℤ → 𝕜) (hFw : FwDefined A w)
    (x : KotheSeqSpace 𝕜 A p) (j : ℤ) :
    biWeightedForwardShiftCLM (A := A) (p := p) w hFw x j = w (j - 1) * x (j - 1) := rfl

/-- The invertible bilateral weighted backward shift `B_w` as a continuous linear automorphism
`KotheSeqSpace 𝕜 A p ≃L[𝕜] KotheSeqSpace 𝕜 A p`. -/
noncomputable def biWeightedBackwardShiftCLE [h : ValidParams A p] (w : ℤ → 𝕜)
    (hw : ∀ j, w j ≠ 0) (hBw : BwDefined A w) (hInv : BwInvertible A w) :
    KotheSeqSpace 𝕜 A p ≃L[𝕜] KotheSeqSpace 𝕜 A p :=
  let hFwInv : FwDefined A (fun j ↦ (w (j + 1))⁻¹) :=
    (bwInvertible_iff_fwDefined_inv h.isKotheMatrix.nonneg hw).mp hInv
  let B := biWeightedBackwardShiftCLM (A := A) (p := p) w hBw
  let F := biWeightedForwardShiftCLM (A := A) (p := p) (fun j ↦ (w (j + 1))⁻¹) hFwInv
  ContinuousLinearEquiv.ofContinuousLinearMap B F
    (by
      ext x j
      simp only [F, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        biWeightedBackwardShiftCLM_apply, biWeightedForwardShiftCLM_apply,
        add_sub_cancel_right, mul_inv_cancel_left₀ (hw (j + 1))])
    (by
      ext x j
      simp only [F, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        biWeightedForwardShiftCLM_apply, biWeightedBackwardShiftCLM_apply,
        sub_add_cancel, inv_mul_cancel_left₀ (hw j)])

@[simp, grind =]
theorem biWeightedBackwardShiftCLE_apply [ValidParams A p] (w : ℤ → 𝕜) (hw : ∀ j, w j ≠ 0)
    (hBw : BwDefined A w) (hInv : BwInvertible A w) (x : KotheSeqSpace 𝕜 A p) (j : ℤ) :
    biWeightedBackwardShiftCLE (A := A) (p := p) w hw hBw hInv x j = w (j + 1) * x (j + 1) := rfl

@[simp, grind =]
theorem biWeightedBackwardShiftCLE_symm_apply [ValidParams A p] (w : ℤ → 𝕜) (hw : ∀ j, w j ≠ 0)
    (hBw : BwDefined A w) (hInv : BwInvertible A w) (x : KotheSeqSpace 𝕜 A p) (j : ℤ) :
    (biWeightedBackwardShiftCLE (A := A) (p := p) w hw hBw hInv).symm x j =
      (w j)⁻¹ * x (j - 1) := by
  change (w (j - 1 + 1))⁻¹ * x (j - 1) = _
  rw [sub_add_cancel]

/-- The invertible bilateral weighted forward shift `F_w` as a continuous linear automorphism
`KotheSeqSpace 𝕜 A p ≃L[𝕜] KotheSeqSpace 𝕜 A p`. -/
noncomputable def biWeightedForwardShiftCLE [h : ValidParams A p] (w : ℤ → 𝕜)
    (hw : ∀ j, w j ≠ 0) (hFw : FwDefined A w) (hInv : FwInvertible A w) :
    KotheSeqSpace 𝕜 A p ≃L[𝕜] KotheSeqSpace 𝕜 A p :=
  let hBwInv : BwDefined A (fun j ↦ (w (j - 1))⁻¹) :=
    (fwInvertible_iff_bwDefined_inv h.isKotheMatrix.nonneg hw).mp hInv
  let F := biWeightedForwardShiftCLM (A := A) (p := p) w hFw
  let B := biWeightedBackwardShiftCLM (A := A) (p := p) (fun j ↦ (w (j - 1))⁻¹) hBwInv
  ContinuousLinearEquiv.ofContinuousLinearMap F B
    (by
      ext x j
      simp only [F, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        biWeightedForwardShiftCLM_apply, biWeightedBackwardShiftCLM_apply,
        sub_add_cancel, mul_inv_cancel_left₀ (hw (j - 1))])
    (by
      ext x j
      simp only [F, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        biWeightedBackwardShiftCLM_apply, biWeightedForwardShiftCLM_apply,
        add_sub_cancel_right, inv_mul_cancel_left₀ (hw j)])

@[simp, grind =]
theorem biWeightedForwardShiftCLE_apply [ValidParams A p] (w : ℤ → 𝕜) (hw : ∀ j, w j ≠ 0)
    (hFw : FwDefined A w) (hInv : FwInvertible A w) (x : KotheSeqSpace 𝕜 A p) (j : ℤ) :
    biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv x j = w (j - 1) * x (j - 1) := rfl

@[simp, grind =]
theorem biWeightedForwardShiftCLE_symm_apply [ValidParams A p] (w : ℤ → 𝕜) (hw : ∀ j, w j ≠ 0)
    (hFw : FwDefined A w) (hInv : FwInvertible A w) (x : KotheSeqSpace 𝕜 A p) (j : ℤ) :
    (biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv).symm x j =
      (w j)⁻¹ * x (j + 1) := by
  change (w (j + 1 - 1))⁻¹ * x (j + 1) = _
  rw [add_sub_cancel_right]

/-- Exact inverse identity `F_w⁻¹ = B_{w'}` where `w'_j = (w (j - 1))⁻¹`. -/
theorem biWeightedForwardShiftCLE_symm_eq_biWeightedBackwardShiftCLE [ValidParams A p]
    (w : ℤ → 𝕜) (hw : ∀ j, w j ≠ 0) (hFw : FwDefined A w) (hInv : FwInvertible A w)
    (hBw' : BwDefined A (fun j ↦ (w (j - 1))⁻¹))
    (hInv' : BwInvertible A (fun j ↦ (w (j - 1))⁻¹)) :
    (biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv).symm =
      biWeightedBackwardShiftCLE (A := A) (p := p) (fun j ↦ (w (j - 1))⁻¹)
        (fun j ↦ inv_ne_zero (hw (j - 1))) hBw' hInv' := by
  ext x j
  simp only [biWeightedForwardShiftCLE_symm_apply, biWeightedBackwardShiftCLE_apply,
    add_sub_cancel_right]

/-- Exact inverse identity `B_w⁻¹ = F_{w'}` where `w'_j = (w (j + 1))⁻¹`. -/
theorem biWeightedBackwardShiftCLE_symm_eq_biWeightedForwardShiftCLE [ValidParams A p]
    (w : ℤ → 𝕜) (hw : ∀ j, w j ≠ 0) (hBw : BwDefined A w) (hInv : BwInvertible A w)
    (hFw' : FwDefined A (fun j ↦ (w (j + 1))⁻¹))
    (hInv' : FwInvertible A (fun j ↦ (w (j + 1))⁻¹)) :
    (biWeightedBackwardShiftCLE (A := A) (p := p) w hw hBw hInv).symm =
      biWeightedForwardShiftCLE (A := A) (p := p) (fun j ↦ (w (j + 1))⁻¹)
        (fun j ↦ inv_ne_zero (hw (j + 1))) hFw' hInv' := by
  ext x j
  simp only [biWeightedBackwardShiftCLE_symm_apply, biWeightedForwardShiftCLE_apply,
    sub_add_cancel]

/-- Exact coordinate formula for the `n`-th iterate of `biWeightedForwardShiftCLM`:
`(F_w^n x)_j = (∏ i ∈ Finset.range n, w (j - n + i)) * x (j - n)`. -/
theorem biWeightedForwardShiftCLM_pow_apply [ValidParams A p] (w : ℤ → 𝕜) (hFw : FwDefined A w)
    (n : ℕ) (x : KotheSeqSpace 𝕜 A p) (j : ℤ) :
    ((biWeightedForwardShiftCLM (A := A) (p := p) w hFw) ^ n) x j =
      (∏ i ∈ Finset.range n, w (j - (n : ℤ) + (i : ℤ))) * x (j - (n : ℤ)) := by
  induction n generalizing x j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, biWeightedForwardShiftCLM_apply, ih, Finset.prod_range_succ,
      Nat.cast_add, Nat.cast_one]
    have h1 : j - 1 - (n : ℤ) = j - ((n : ℤ) + 1) := by ring
    have h2 : j - ((n : ℤ) + 1) + (n : ℤ) = j - 1 := by ring
    rw [h1, h2]
    have hprod : ∏ i ∈ Finset.range n, w (j - 1 - (n : ℤ) + (i : ℤ)) =
        ∏ i ∈ Finset.range n, w (j - ((n : ℤ) + 1) + (i : ℤ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [h1]
    rw [← hprod]; ring

/-- Exact coordinate formula for the `n`-th iterate of `biWeightedBackwardShiftCLM`:
`(B_w^n x)_j = (∏ i ∈ Finset.range n, w (j + i + 1)) * x (j + n)`. -/
theorem biWeightedBackwardShiftCLM_pow_apply [ValidParams A p] (w : ℤ → 𝕜) (hBw : BwDefined A w)
    (n : ℕ) (x : KotheSeqSpace 𝕜 A p) (j : ℤ) :
    ((biWeightedBackwardShiftCLM (A := A) (p := p) w hBw) ^ n) x j =
      (∏ i ∈ Finset.range n, w (j + (i : ℤ) + 1)) * x (j + (n : ℤ)) := by
  induction n generalizing x j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, biWeightedBackwardShiftCLM_apply, ih, Finset.prod_range_succ',
      Nat.cast_add, Nat.cast_one]
    have h1 : j + 1 + (n : ℤ) = j + ((n : ℤ) + 1) := by ring
    rw [h1]
    have hprod : ∏ i ∈ Finset.range n, w (j + 1 + (i : ℤ) + 1) =
        ∏ i ∈ Finset.range n, w (j + ((i + 1 : ℕ) : ℤ) + 1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_; push_cast; ring_nf
    rw [hprod]; simp only [Nat.cast_zero, add_zero]; ring

/-- Exact coordinate formula for the `n`-th iterate of `F_w⁻¹`:
`((F_w⁻¹)^n x)_j = (∏ i ∈ Finset.range n, (w (j + i))⁻¹) * x (j + n)`. -/
theorem biWeightedForwardShiftCLE_symm_pow_apply [h : ValidParams A p] (w : ℤ → 𝕜)
    (hw : ∀ j, w j ≠ 0) (hFw : FwDefined A w) (hInv : FwInvertible A w)
    (n : ℕ) (x : KotheSeqSpace 𝕜 A p) (j : ℤ) :
    (((biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv).symm :
        KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) ^ n) x j =
      (∏ i ∈ Finset.range n, (w (j + (i : ℤ)))⁻¹) * x (j + (n : ℤ)) := by
  let hBwInv : BwDefined A (fun m ↦ (w (m - 1))⁻¹) :=
    (fwInvertible_iff_bwDefined_inv h.isKotheMatrix.nonneg hw).mp hInv
  have heq : ((biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv).symm :
      KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) =
      biWeightedBackwardShiftCLM (A := A) (p := p) (fun m ↦ (w (m - 1))⁻¹) hBwInv := by
    ext y i
    simp only [ContinuousLinearEquiv.coe_coe, biWeightedForwardShiftCLE_symm_apply,
      biWeightedBackwardShiftCLM_apply, add_sub_cancel_right]
  rw [heq, biWeightedBackwardShiftCLM_pow_apply]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [add_sub_cancel_right]

/-- Exact coordinate formula for the `n`-th iterate of `B_w⁻¹`:
`((B_w⁻¹)^n x)_j = (∏ i ∈ Finset.range n, (w (j - n + i + 1))⁻¹) * x (j - n)`. -/
theorem biWeightedBackwardShiftCLE_symm_pow_apply [h : ValidParams A p] (w : ℤ → 𝕜)
    (hw : ∀ j, w j ≠ 0) (hBw : BwDefined A w) (hInv : BwInvertible A w)
    (n : ℕ) (x : KotheSeqSpace 𝕜 A p) (j : ℤ) :
    (((biWeightedBackwardShiftCLE (A := A) (p := p) w hw hBw hInv).symm :
        KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) ^ n) x j =
      (∏ i ∈ Finset.range n, (w (j - (n : ℤ) + (i : ℤ) + 1))⁻¹) * x (j - (n : ℤ)) := by
  let hFwInv : FwDefined A (fun m ↦ (w (m + 1))⁻¹) :=
    (bwInvertible_iff_fwDefined_inv h.isKotheMatrix.nonneg hw).mp hInv
  have heq : ((biWeightedBackwardShiftCLE (A := A) (p := p) w hw hBw hInv).symm :
      KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) =
      biWeightedForwardShiftCLM (A := A) (p := p) (fun m ↦ (w (m + 1))⁻¹) hFwInv := by
    ext y i
    simp only [ContinuousLinearEquiv.coe_coe, biWeightedBackwardShiftCLE_symm_apply,
      biWeightedForwardShiftCLM_apply, sub_add_cancel]
  rw [heq, biWeightedForwardShiftCLM_pow_apply]

/-- Action of `F_w^n` on a canonical basis vector `single j 1`. -/
theorem biWeightedForwardShiftCLM_pow_single_one [ValidParams A p] (w : ℤ → 𝕜) (hFw : FwDefined A w)
    (n : ℕ) (j : ℤ) :
    ((biWeightedForwardShiftCLM (A := A) (p := p) w hFw) ^ n) (single j (1 : 𝕜)) =
      single (j + (n : ℤ)) (∏ i ∈ Finset.range n, w (j + (i : ℤ))) := by
  classical
  refine ext_of_forall fun m ↦ ?_
  rw [biWeightedForwardShiftCLM_pow_apply, single_apply, single_apply]
  by_cases hm : m = j + (n : ℤ)
  · subst hm; simp [add_sub_cancel_right]
  · have hm' : m - (n : ℤ) ≠ j := fun h1 ↦ hm (by omega)
    simp [hm, hm']

/-- Seminorm of `F_w^n (single j 1)`. -/
theorem seminorm_biWeightedForwardShiftCLM_pow_single_one [ValidParams A p] (w : ℤ → 𝕜)
    (hFw : FwDefined A w) (k n : ℕ) (j : ℤ) :
    seminorm 𝕜 A p k
        (((biWeightedForwardShiftCLM (A := A) (p := p) w hFw) ^ n) (single j (1 : 𝕜))) =
      (∏ i ∈ Finset.range n, ‖w (j + (i : ℤ))‖) * A (j + (n : ℤ)) k := by
  rw [biWeightedForwardShiftCLM_pow_single_one, seminorm_single, norm_prod]

/-- Action of `(F_w⁻¹)^n` on a canonical basis vector `single j 1`. -/
theorem biWeightedForwardShiftCLE_symm_pow_single_one [ValidParams A p] (w : ℤ → 𝕜)
    (hw : ∀ j, w j ≠ 0) (hFw : FwDefined A w) (hInv : FwInvertible A w) (n : ℕ) (j : ℤ) :
    (((biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv).symm :
        KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) ^ n) (single j (1 : 𝕜)) =
      single (j - (n : ℤ)) (∏ i ∈ Finset.range n, (w (j - (n : ℤ) + (i : ℤ)))⁻¹) := by
  classical
  refine ext_of_forall fun m ↦ ?_
  rw [biWeightedForwardShiftCLE_symm_pow_apply, single_apply, single_apply]
  by_cases hm : m = j - (n : ℤ)
  · subst hm; simp [sub_add_cancel]
  · have hm' : m + (n : ℤ) ≠ j := fun h1 ↦ hm (by omega)
    simp [hm, hm']

/-- Seminorm of `(F_w⁻¹)^n (single j 1)`. -/
theorem seminorm_biWeightedForwardShiftCLE_symm_pow_single_one [ValidParams A p] (w : ℤ → 𝕜)
    (hw : ∀ j, w j ≠ 0) (hFw : FwDefined A w) (hInv : FwInvertible A w) (k n : ℕ) (j : ℤ) :
    seminorm 𝕜 A p k
        ((((biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv).symm :
            KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) ^ n) (single j (1 : 𝕜))) =
      (∏ i ∈ Finset.range n, ‖w (j - (n : ℤ) + (i : ℤ))‖⁻¹) * A (j - (n : ℤ)) k := by
  rw [biWeightedForwardShiftCLE_symm_pow_single_one, seminorm_single, norm_prod]
  simp_rw [norm_inv]

/-- Action of `B_w^n` on a canonical basis vector `single j 1`. -/
theorem biWeightedBackwardShiftCLM_pow_single_one [ValidParams A p] (w : ℤ → 𝕜)
    (hBw : BwDefined A w) (n : ℕ) (j : ℤ) :
    ((biWeightedBackwardShiftCLM (A := A) (p := p) w hBw) ^ n) (single j (1 : 𝕜)) =
      single (j - (n : ℤ)) (∏ i ∈ Finset.range n, w (j - (n : ℤ) + (i : ℤ) + 1)) := by
  classical
  refine ext_of_forall fun m ↦ ?_
  rw [biWeightedBackwardShiftCLM_pow_apply, single_apply, single_apply]
  by_cases hm : m = j - (n : ℤ)
  · subst hm; simp [sub_add_cancel]
  · have hm' : m + (n : ℤ) ≠ j := fun h1 ↦ hm (by omega)
    simp [hm, hm']

/-- Seminorm of `B_w^n (single j 1)`. -/
theorem seminorm_biWeightedBackwardShiftCLM_pow_single_one [ValidParams A p] (w : ℤ → 𝕜)
    (hBw : BwDefined A w) (k n : ℕ) (j : ℤ) :
    seminorm 𝕜 A p k
        (((biWeightedBackwardShiftCLM (A := A) (p := p) w hBw) ^ n) (single j (1 : 𝕜))) =
      (∏ i ∈ Finset.range n, ‖w (j - (n : ℤ) + (i : ℤ) + 1)‖) * A (j - (n : ℤ)) k := by
  rw [biWeightedBackwardShiftCLM_pow_single_one, seminorm_single, norm_prod]

/-- Action of `(B_w⁻¹)^n` on a canonical basis vector `single j 1`. -/
theorem biWeightedBackwardShiftCLE_symm_pow_single_one [ValidParams A p] (w : ℤ → 𝕜)
    (hw : ∀ j, w j ≠ 0) (hBw : BwDefined A w) (hInv : BwInvertible A w) (n : ℕ) (j : ℤ) :
    (((biWeightedBackwardShiftCLE (A := A) (p := p) w hw hBw hInv).symm :
        KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) ^ n) (single j (1 : 𝕜)) =
      single (j + (n : ℤ)) (∏ i ∈ Finset.range n, (w (j + (i : ℤ) + 1))⁻¹) := by
  classical
  refine ext_of_forall fun m ↦ ?_
  rw [biWeightedBackwardShiftCLE_symm_pow_apply, single_apply, single_apply]
  by_cases hm : m = j + (n : ℤ)
  · subst hm; simp [add_sub_cancel_right]
  · have hm' : m - (n : ℤ) ≠ j := fun h1 ↦ hm (by omega)
    simp [hm, hm']

/-- Seminorm of `(B_w⁻¹)^n (single j 1)`. -/
theorem seminorm_biWeightedBackwardShiftCLE_symm_pow_single_one [ValidParams A p] (w : ℤ → 𝕜)
    (hw : ∀ j, w j ≠ 0) (hBw : BwDefined A w) (hInv : BwInvertible A w) (k n : ℕ) (j : ℤ) :
    seminorm 𝕜 A p k
        ((((biWeightedBackwardShiftCLE (A := A) (p := p) w hw hBw hInv).symm :
            KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) ^ n) (single j (1 : 𝕜))) =
      (∏ i ∈ Finset.range n, ‖w (j + (i : ℤ) + 1)‖⁻¹) * A (j + (n : ℤ)) k := by
  rw [biWeightedBackwardShiftCLE_symm_pow_single_one, seminorm_single, norm_prod]
  simp_rw [norm_inv]

end BilateralShifts

/-! ### Unilateral weighted shifts on $\lambda_p(A, \mathbb{N})$ -/

section UnilateralShifts

variable {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ} {p : ℝ}

/-- Coordinate function of the unilateral weighted forward shift: `0` at `0`, `w n * x n` at
`n + 1`. -/
def uniForwardFun (w : ℕ → 𝕜) (x : ℕ → 𝕜) : ℕ → 𝕜
  | 0 => 0
  | n + 1 => w n * x n

@[simp, grind =] theorem uniForwardFun_zero (w x : ℕ → 𝕜) : uniForwardFun w x 0 = 0 := rfl

@[simp, grind =] theorem uniForwardFun_succ (w x : ℕ → 𝕜) (n : ℕ) :
    uniForwardFun w x (n + 1) = w n * x n := rfl

/-- Membership helper for the unilateral weighted forward shift. -/
theorem isKotheSeq_uniForward [h : ValidParams A p] {w : ℕ → 𝕜}
    (hbound : ∀ k : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, A (j + 1) k * ‖w j‖ ≤ C * A j m)
    (x : KotheSeqSpace 𝕜 A p) : IsKotheSeq 𝕜 A p (uniForwardFun w x) := by
  have hpoint : ∀ {k m : ℕ} {C : ℝ}, (∀ j, A (j + 1) k * ‖w j‖ ≤ C * A j m) →
      ∀ n, ‖w n * x n‖ * A (n + 1) k ≤ C * (‖x n‖ * A n m) := fun {k m C} hle n ↦ by
    calc ‖w n * x n‖ * A (n + 1) k = ‖x n‖ * (A (n + 1) k * ‖w n‖) := by rw [norm_mul]; ring
      _ ≤ ‖x n‖ * (C * A n m) := mul_le_mul_of_nonneg_left (hle n) (norm_nonneg _)
      _ = C * (‖x n‖ * A n m) := by ring
  rcases h.exponent_valid with rfl | hp1
  · rw [isKotheSeq_zero_iff]; intro k
    obtain ⟨m, C, _, hle⟩ := hbound k
    rw [Nat.cofinite_eq_atTop, ← tendsto_add_atTop_iff_nat 1]
    have ht : Tendsto (fun n : ℕ ↦ C * (‖x n‖ * A n m)) atTop (𝓝 0) := by
      simpa only [mul_zero, Nat.cofinite_eq_atTop] using
        (isKotheSeq_zero_iff.mp x.mem m).const_mul C
    refine squeeze_zero_norm (fun n ↦ ?_) ht
    simp only [uniForwardFun_succ, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg (n + 1) k))]
    exact hpoint hle n
  · rw [isKotheSeq_of_one_le_iff hp1]; intro k
    obtain ⟨m, C, hC, hle⟩ := hbound k
    have hp_pos : 0 < p := by linarith
    rw [← summable_nat_add_iff 1]
    have hsum : Summable (fun n : ℕ ↦ (C * (‖x n‖ * A n m)) ^ p) := by
      refine (((isKotheSeq_of_one_le_iff hp1).mp x.mem m).mul_left (C ^ p)).congr fun n ↦ ?_
      exact (Real.mul_rpow hC (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg n m))).symm
    exact hsum.of_nonneg_of_le
      (fun n ↦ Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg (n + 1) k)) _)
      (fun n ↦ Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg (n + 1) k))
        (hpoint hle n) hp_pos.le)

/-- Well-definedness characterization for the unilateral weighted forward shift
`F_w(x)_0 = 0`, `F_w(x)_{j+1} = w_j x_j` on `KotheSeqSpace 𝕜 A p` (for nonzero weights `w`). -/
theorem uniForwardShift_wellDefined_iff [h : ValidParams A p] {w : ℕ → 𝕜} (hw : ∀ j, w j ≠ 0) :
    (∀ x : KotheSeqSpace 𝕜 A p, IsKotheSeq 𝕜 A p (uniForwardFun w x)) ↔ UniFwDefined A w := by
  rw [uniFwDefined_iff_exists_le h.isKotheMatrix.nonneg hw]
  constructor
  · intro hmem
    let T : KotheSeqSpace 𝕜 A p →ₗ[𝕜] KotheSeqSpace 𝕜 A p :=
      { toFun := fun x ↦ ⟨uniForwardFun w x, hmem x⟩
        map_add' := fun x y ↦ ext_of_forall fun j ↦ by
          cases j with
          | zero => simp
          | succ n => simp [mul_add]
        map_smul' := fun c x ↦ ext_of_forall fun j ↦ by
          cases j with
          | zero => simp
          | succ n => simp [mul_left_comm] }
    have hcont : Continuous T := continuous_of_continuous_coord T fun j ↦ by
      cases j with
      | zero => exact continuous_const
      | succ n => exact continuous_const.mul (coordCLM (𝕜 := 𝕜) (A := A) (p := p) n).continuous
    let Tclm : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p := ⟨T, hcont⟩
    intro k
    obtain ⟨m, C, hC, hbd⟩ := exists_seminorm_bound_of_continuous Tclm k
    refine ⟨m, C, hC, fun j ↦ ?_⟩
    have hj := hbd (single j (1 : 𝕜))
    have hTsingle : Tclm (single j (1 : 𝕜)) = single (j + 1) (w j) := by
      classical
      refine ext_of_forall fun i ↦ ?_
      cases i with
      | zero => simp [Tclm, T, single_apply]
      | succ n =>
        change w n * single (A := A) (p := p) j (1 : 𝕜) n =
          single (A := A) (p := p) (j + 1) (w j) (n + 1)
        rw [single_apply, single_apply]
        by_cases hnj : n = j
        · subst hnj; simp
        · simp [hnj]
    rw [hTsingle, seminorm_single, seminorm_single, norm_one, one_mul, mul_comm] at hj
    exact hj
  · intro hbd x
    exact isKotheSeq_uniForward hbd x

/-- The unilateral weighted forward shift `F_w` as a continuous linear operator on
`KotheSeqSpace 𝕜 A p` whenever `UniFwDefined A w` holds. -/
noncomputable def uniWeightedForwardShiftCLM [h : ValidParams A p] (w : ℕ → 𝕜)
    (hFw : UniFwDefined A w) : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p :=
  have hbound : ∀ k : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, A (j + 1) k * ‖w j‖ ≤ C * A j m := fun k ↦ by
    obtain ⟨m, _, hsup⟩ := hFw k
    exact ⟨m, (iSup_kotheRatio_mul_lt_top_iff (fun j ↦ h.isKotheMatrix.nonneg (j + 1) k)
      (fun j ↦ h.isKotheMatrix.nonneg j m) (fun j ↦ norm_nonneg _)).mp hsup⟩
  let f : KotheSeqSpace 𝕜 A p →ₗ[𝕜] KotheSeqSpace 𝕜 A p :=
    { toFun := fun x ↦ ⟨uniForwardFun w x, isKotheSeq_uniForward hbound x⟩
      map_add' := fun x y ↦ ext_of_forall fun j ↦ by
        cases j with
        | zero => simp
        | succ n => simp [mul_add]
      map_smul' := fun c x ↦ ext_of_forall fun j ↦ by
        cases j with
        | zero => simp
        | succ n => simp [mul_left_comm] }
  { __ := f
    cont := continuous_of_continuous_coord f fun j ↦ by
      cases j with
      | zero => exact continuous_const
      | succ n => exact continuous_const.mul (coordCLM (𝕜 := 𝕜) (A := A) (p := p) n).continuous }

@[simp, grind =]
theorem uniWeightedForwardShiftCLM_apply_zero [ValidParams A p] (w : ℕ → 𝕜)
    (hFw : UniFwDefined A w) (x : KotheSeqSpace 𝕜 A p) :
    uniWeightedForwardShiftCLM (A := A) (p := p) w hFw x 0 = 0 := rfl

@[simp, grind =]
theorem uniWeightedForwardShiftCLM_apply_succ [ValidParams A p] (w : ℕ → 𝕜)
    (hFw : UniFwDefined A w) (x : KotheSeqSpace 𝕜 A p) (j : ℕ) :
    uniWeightedForwardShiftCLM (A := A) (p := p) w hFw x (j + 1) = w j * x j := rfl

/-- Action of the `n`-th iterate of `uniWeightedForwardShiftCLM` on `single j 1`. -/
theorem uniWeightedForwardShiftCLM_pow_single_one [ValidParams A p] (w : ℕ → 𝕜)
    (hFw : UniFwDefined A w) (n j : ℕ) :
    ((uniWeightedForwardShiftCLM (A := A) (p := p) w hFw) ^ n) (single j (1 : 𝕜)) =
      single (j + n) (∏ i ∈ Finset.range n, w (j + i)) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Finset.prod_range_succ]
    refine ext_of_forall fun m ↦ ?_
    cases m with
    | zero => simp [single_apply]
    | succ r =>
      rw [uniWeightedForwardShiftCLM_apply_succ, single_apply, single_apply]
      by_cases hr : r = j + n
      · subst hr; simp [Nat.add_assoc, mul_comm]
      · have hr' : r + 1 ≠ j + (n + 1) := by omega
        simp [hr, hr']

/-- Seminorm of `F_w^n (single j 1)` for the unilateral weighted forward shift. -/
theorem seminorm_uniWeightedForwardShiftCLM_pow_single_one [ValidParams A p] (w : ℕ → 𝕜)
    (hFw : UniFwDefined A w) (k n j : ℕ) :
    seminorm 𝕜 A p k
        (((uniWeightedForwardShiftCLM (A := A) (p := p) w hFw) ^ n) (single j (1 : 𝕜))) =
      (∏ i ∈ Finset.range n, ‖w (j + i)‖) * A (j + n) k := by
  rw [uniWeightedForwardShiftCLM_pow_single_one, seminorm_single, norm_prod]

/-- Well-definedness characterization for the unilateral weighted backward shift
`B_w(x)_j = w (j + 1) * x (j + 1)` on `KotheSeqSpace 𝕜 A p` (for nonzero weights `w`). -/
theorem uniBackwardShift_wellDefined_iff [h : ValidParams A p] {w : ℕ → 𝕜} (hw : ∀ j, w j ≠ 0) :
    (∀ x : KotheSeqSpace 𝕜 A p, IsKotheSeq 𝕜 A p (fun j : ℕ ↦ w (j + 1) * x (j + 1))) ↔
      UniBwDefined A w := by
  rw [uniBwDefined_iff_exists_le h.isKotheMatrix.nonneg hw]
  constructor
  · intro hmem
    let T : KotheSeqSpace 𝕜 A p →ₗ[𝕜] KotheSeqSpace 𝕜 A p :=
      { toFun := fun x ↦ ⟨fun j ↦ w (j + 1) * x (j + 1), hmem x⟩
        map_add' := fun x y ↦ ext_of_forall fun j ↦ by simp [mul_add]
        map_smul' := fun c x ↦ ext_of_forall fun j ↦ by simp [mul_left_comm] }
    have hcont : Continuous T := continuous_of_continuous_coord T fun j ↦
      continuous_const.mul (coordCLM (𝕜 := 𝕜) (A := A) (p := p) (j + 1)).continuous
    let Tclm : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p := ⟨T, hcont⟩
    intro k
    obtain ⟨m, C, hC, hbd⟩ := exists_seminorm_bound_of_continuous Tclm k
    refine ⟨m, C, hC, fun j ↦ ?_⟩
    have hj := hbd (single (j + 1) (1 : 𝕜))
    have hTsingle : Tclm (single (j + 1) (1 : 𝕜)) = single j (w (j + 1)) := by
      classical
      refine ext_of_forall fun i ↦ ?_
      change w (i + 1) * single (A := A) (p := p) (j + 1) (1 : 𝕜) (i + 1) =
        single (A := A) (p := p) j (w (j + 1)) i
      rw [single_apply, single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hTsingle, seminorm_single, seminorm_single, norm_one, one_mul, mul_comm] at hj
    exact hj
  · intro hbd x
    exact isKotheSeq_comp_weighted (σ := fun j : ℕ ↦ j + 1) (fun _ _ h ↦ Nat.succ.inj h) hbd x

/-- The unilateral weighted backward shift `B_w` as a continuous linear operator on
`KotheSeqSpace 𝕜 A p` whenever `UniBwDefined A w` holds. -/
noncomputable def uniWeightedBackwardShiftCLM [h : ValidParams A p] (w : ℕ → 𝕜)
    (hBw : UniBwDefined A w) : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p :=
  weightedReindexCLM (σ := fun j : ℕ ↦ j + 1) (fun _ _ h1 ↦ Nat.succ.inj h1)
    (fun j ↦ w (j + 1)) fun k ↦ by
      obtain ⟨m, _, hsup⟩ := hBw k
      exact ⟨m, (iSup_kotheRatio_mul_lt_top_iff (fun j ↦ h.isKotheMatrix.nonneg j k)
        (fun j ↦ h.isKotheMatrix.nonneg (j + 1) m) (fun j ↦ norm_nonneg _)).mp hsup⟩

@[simp, grind =]
theorem uniWeightedBackwardShiftCLM_apply [ValidParams A p] (w : ℕ → 𝕜) (hBw : UniBwDefined A w)
    (x : KotheSeqSpace 𝕜 A p) (j : ℕ) :
    uniWeightedBackwardShiftCLM (A := A) (p := p) w hBw x j = w (j + 1) * x (j + 1) := rfl

/-- Coordinate formula for the `n`-th iterate of `uniWeightedBackwardShiftCLM`. -/
theorem uniWeightedBackwardShiftCLM_pow_apply [ValidParams A p] (w : ℕ → 𝕜)
    (hBw : UniBwDefined A w) (n : ℕ) (x : KotheSeqSpace 𝕜 A p) (j : ℕ) :
    ((uniWeightedBackwardShiftCLM (A := A) (p := p) w hBw) ^ n) x j =
      (∏ i ∈ Finset.range n, w (j + i + 1)) * x (j + n) := by
  induction n generalizing x j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, uniWeightedBackwardShiftCLM_apply, ih,
      Finset.prod_range_succ']
    have h1 : j + 1 + n = j + (n + 1) := by omega
    rw [h1]
    have hprod : ∏ i ∈ Finset.range n, w (j + 1 + i + 1) =
        ∏ i ∈ Finset.range n, w (j + (i + 1) + 1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; omega
    rw [hprod]; simp only [add_zero]; ring

/-- Every basis vector `single j 1` is annihilated by `uniWeightedBackwardShiftCLM ^ (j + 1)`. -/
theorem uniWeightedBackwardShiftCLM_pow_single_zero [ValidParams A p] (w : ℕ → 𝕜)
    (hBw : UniBwDefined A w) (j : ℕ) :
    ((uniWeightedBackwardShiftCLM (A := A) (p := p) w hBw) ^ (j + 1)) (single j (1 : 𝕜)) = 0 := by
  classical
  refine ext_of_forall fun m ↦ ?_
  rw [uniWeightedBackwardShiftCLM_pow_apply, coe_zero, single_apply_ne (by omega), mul_zero]

end UnilateralShifts

/-! ### Standard shift specializations on `constOneMatrix ℤ` and `rapidlyDecreasingMatrix` -/

section ShiftExamples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For `constOneMatrix ℤ`, `BwDefined` holds iff the weight norms `‖w j‖` are uniformly bounded. -/
theorem bwDefined_constOne_iff {w : ℤ → 𝕜} :
    BwDefined (constOneMatrix ℤ) w ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℤ, ‖w j‖ ≤ M := by
  constructor
  · intro h
    obtain ⟨m, _, hsup⟩ := h 0
    obtain ⟨C, hC, hle⟩ :=
      (iSup_kotheRatio_mul_lt_top_iff (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
        (fun _ ↦ norm_nonneg _)).mp hsup
    refine ⟨C, hC, fun j ↦ ?_⟩
    simpa only [constOneMatrix_apply, one_mul, mul_one, sub_add_cancel] using hle (j - 1)
  · rintro ⟨M, hM, hle⟩ k
    refine ⟨0, fun _ h ↦ absurd h one_ne_zero, ?_⟩
    simp only [constOneMatrix_apply]
    rw [iSup_kotheRatio_mul_lt_top_iff (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (fun _ ↦ norm_nonneg _)]
    exact ⟨M, hM, fun j ↦ by simpa only [one_mul, mul_one] using hle (j + 1)⟩

/-- For `constOneMatrix ℤ` and nonzero weights `w`, `BwInvertible` holds iff `‖w j‖` is uniformly
bounded away from zero. -/
theorem bwInvertible_constOne_iff {w : ℤ → 𝕜} (hw : ∀ j, w j ≠ 0) :
    BwInvertible (constOneMatrix ℤ) w ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℤ, δ ≤ ‖w j‖ := by
  constructor
  · intro h
    obtain ⟨m, _, hsup⟩ := h 0
    obtain ⟨C, hC, hle⟩ :=
      (iSup_kotheRatio_div_lt_top_iff (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
        (fun j ↦ norm_pos_iff.mpr (hw (j + 1)))).mp hsup
    have hCpos : 0 < C := by
      have h0 := hle 0
      simp only [one_mul] at h0
      have hw1 : 0 < ‖w 1‖ := norm_pos_iff.mpr (hw 1)
      by_contra hle0
      have hC0 : C = 0 := le_antisymm (not_lt.mp hle0) hC
      rw [hC0, zero_mul] at h0
      linarith
    refine ⟨C⁻¹, inv_pos.mpr hCpos, fun j ↦ ?_⟩
    have hj := hle (j - 1)
    simp only [one_mul, sub_add_cancel] at hj
    exact (inv_le_iff_one_le_mul₀' hCpos).mpr hj
  · rintro ⟨δ, hδ, hle⟩ k
    refine ⟨0, fun _ h ↦ absurd h one_ne_zero, ?_⟩
    simp only [constOneMatrix_apply]
    rw [iSup_kotheRatio_div_lt_top_iff (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (fun j ↦ norm_pos_iff.mpr (hw (j + 1)))]
    refine ⟨δ⁻¹, inv_nonneg.mpr hδ.le, fun j ↦ ?_⟩
    simp only [one_mul]
    rw [← div_eq_inv_mul, le_div_iff₀ hδ, one_mul]
    exact hle (j + 1)

/-- Intertwining of `biWeightedBackwardShiftCLE` on `KotheSeqSpace 𝕜 (constOneMatrix ℤ) 0` with
coordinate backward shift under `equivC0`. -/
theorem equivC0_biWeightedBackwardShiftCLE_apply (w : ℤ → 𝕜) (hw : ∀ j, w j ≠ 0)
    (hBw : BwDefined (constOneMatrix ℤ) w) (hInv : BwInvertible (constOneMatrix ℤ) w)
    (x : KotheSeqSpace 𝕜 (constOneMatrix ℤ) 0) (j : ℤ) :
    equivC0 (biWeightedBackwardShiftCLE w hw hBw hInv x) j = w (j + 1) * equivC0 x (j + 1) := by
  simp

/-- Intertwining of `biWeightedBackwardShiftCLE` on `KotheSeqSpace 𝕜 (constOneMatrix ℤ) p` with
coordinate backward shift under `equivLp`. -/
theorem equivLp_biWeightedBackwardShiftCLE_apply {p : ℝ} (hp : 1 ≤ p)
    [ValidParams (constOneMatrix ℤ) p] [Fact (1 ≤ ENNReal.ofReal p)] (w : ℤ → 𝕜)
    (hw : ∀ j, w j ≠ 0) (hBw : BwDefined (constOneMatrix ℤ) w)
    (hInv : BwInvertible (constOneMatrix ℤ) w) (x : KotheSeqSpace 𝕜 (constOneMatrix ℤ) p) (j : ℤ) :
    equivLp hp (biWeightedBackwardShiftCLE w hw hBw hInv x) j =
      w (j + 1) * equivLp hp x (j + 1) := by
  simp

/-- Key submultiplicative weight inequality for `rapidlyDecreasingMatrix`:
`(|(j + n : ℤ)| : ℝ) + 1 ≤ ((|n| : ℝ) + 1) * ((|j| : ℝ) + 1)` for all `j, n : ℤ`. -/
private lemma abs_add_one_le_mul (j n : ℤ) :
    (|(j + n : ℤ)| : ℝ) + 1 ≤ ((|(n : ℤ)| : ℝ) + 1) * ((|(j : ℤ)| : ℝ) + 1) := by
  have hj : (0 : ℝ) ≤ (|(j : ℤ)| : ℝ) := by exact_mod_cast abs_nonneg j
  have hn : (0 : ℝ) ≤ (|(n : ℤ)| : ℝ) := by exact_mod_cast abs_nonneg n
  have htri : (|(j + n : ℤ)| : ℝ) ≤ (|(j : ℤ)| : ℝ) + (|(n : ℤ)| : ℝ) := by
    exact_mod_cast abs_add_le j n
  nlinarith

/-- The unweighted forward shift `w = 1` satisfies `FwDefined` on `rapidlyDecreasingMatrix`. -/
theorem fwDefined_rapidlyDecreasing_one :
    FwDefined rapidlyDecreasingMatrix (fun _ : ℤ ↦ (1 : 𝕜)) := by
  rw [fwDefined_iff_exists_le isKotheMatrix_rapidlyDecreasing.nonneg (fun _ ↦ one_ne_zero)]
  intro k
  refine ⟨k, (2 : ℝ) ^ (k + 1), by positivity, fun j ↦ ?_⟩
  simp only [rapidlyDecreasingMatrix_apply, norm_one, mul_one]
  rw [← mul_pow]
  have hj0 : (0 : ℝ) ≤ (|(j + 1 : ℤ)| : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (|(j + 1 : ℤ)| : ℝ) := by exact_mod_cast abs_nonneg (j + 1)
    linarith
  refine pow_le_pow_left₀ hj0 ?_ (k + 1)
  have h1 := abs_add_one_le_mul j 1
  have h2 : (|(1 : ℤ)| : ℝ) = 1 := by norm_num
  rw [h2] at h1
  linarith

/-- The unweighted forward shift `w = 1` satisfies `FwInvertible` on `rapidlyDecreasingMatrix`. -/
theorem fwInvertible_rapidlyDecreasing_one :
    FwInvertible rapidlyDecreasingMatrix (fun _ : ℤ ↦ (1 : 𝕜)) := by
  rw [fwInvertible_iff_bwDefined_inv isKotheMatrix_rapidlyDecreasing.nonneg (fun _ ↦ one_ne_zero),
    bwDefined_iff_exists_le isKotheMatrix_rapidlyDecreasing.nonneg
      (fun _ ↦ inv_ne_zero one_ne_zero)]
  intro k
  refine ⟨k, (2 : ℝ) ^ (k + 1), by positivity, fun j ↦ ?_⟩
  simp only [rapidlyDecreasingMatrix_apply, inv_one, norm_one, mul_one]
  rw [← mul_pow]
  have hj0 : (0 : ℝ) ≤ (|j| : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
    linarith
  refine pow_le_pow_left₀ hj0 ?_ (k + 1)
  have h1 := abs_add_one_le_mul (j + 1) (-1)
  have h2 : (|(-1 : ℤ)| : ℝ) = 1 := by norm_num
  have h3 : (j + 1 : ℤ) + (-1 : ℤ) = j := by ring
  rw [h2, h3] at h1
  linarith

/-- Polynomial forward iterate bound for the unweighted forward shift on `s(ℤ)` (for any valid `p`):
`seminorm k ((F ^ n) x) ≤ ((n : ℝ) + 1) ^ (k + 1) * seminorm k x`. -/
theorem seminorm_rapidlyDecreasing_forwardShift_pow_le {p : ℝ}
    [ValidParams rapidlyDecreasingMatrix p] (k n : ℕ)
    (x : KotheSeqSpace 𝕜 rapidlyDecreasingMatrix p) :
    seminorm 𝕜 rapidlyDecreasingMatrix p k
        (((biWeightedForwardShiftCLM (A := rapidlyDecreasingMatrix) (p := p)
            (fun _ : ℤ ↦ (1 : 𝕜)) fwDefined_rapidlyDecreasing_one) ^ n) x) ≤
      ((n : ℝ) + 1) ^ (k + 1) * seminorm 𝕜 rapidlyDecreasingMatrix p k x := by
  refine seminorm_comp_weighted_le (σ := fun j : ℤ ↦ j - (n : ℤ))
    (fun _ _ h1 ↦ sub_left_inj.mp h1) (c := fun _ ↦ (1 : 𝕜)) (by positivity)
    (fun j ↦ ?_) (fun j ↦ ?_)
  · simp only [rapidlyDecreasingMatrix_apply, norm_one, mul_one, ← mul_pow]
    have hj0 : (0 : ℝ) ≤ (|j| : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      linarith
    refine pow_le_pow_left₀ hj0 ?_ (k + 1)
    have h1 := abs_add_one_le_mul (j - (n : ℤ)) (n : ℤ)
    have h2 : (|(n : ℤ)| : ℝ) = (n : ℝ) := by exact_mod_cast Int.abs_natCast n
    have h3 : (j - (n : ℤ)) + (n : ℤ) = j := sub_add_cancel j (n : ℤ)
    rw [h3] at h1
    simpa only [h2] using h1
  · rw [biWeightedForwardShiftCLM_pow_apply]
    simp

/-- Polynomial backward iterate bound for the unweighted forward shift on `s(ℤ)`:
`seminorm k (((F⁻¹) ^ n) x) ≤ ((n : ℝ) + 1) ^ (k + 1) * seminorm k x`. -/
theorem seminorm_rapidlyDecreasing_forwardShift_symm_pow_le {p : ℝ}
    [ValidParams rapidlyDecreasingMatrix p] (k n : ℕ)
    (x : KotheSeqSpace 𝕜 rapidlyDecreasingMatrix p) :
    seminorm 𝕜 rapidlyDecreasingMatrix p k
        ((((biWeightedForwardShiftCLE (A := rapidlyDecreasingMatrix) (p := p)
            (fun _ : ℤ ↦ (1 : 𝕜)) (fun _ ↦ one_ne_zero)
            fwDefined_rapidlyDecreasing_one fwInvertible_rapidlyDecreasing_one).symm :
            KotheSeqSpace 𝕜 rapidlyDecreasingMatrix p →L[𝕜]
              KotheSeqSpace 𝕜 rapidlyDecreasingMatrix p) ^ n) x) ≤
      ((n : ℝ) + 1) ^ (k + 1) * seminorm 𝕜 rapidlyDecreasingMatrix p k x := by
  refine seminorm_comp_weighted_le (σ := fun j : ℤ ↦ j + (n : ℤ))
    (fun _ _ h1 ↦ add_right_cancel h1) (c := fun _ ↦ (1 : 𝕜)) (by positivity)
    (fun j ↦ ?_) (fun j ↦ ?_)
  · simp only [rapidlyDecreasingMatrix_apply, norm_one, mul_one, ← mul_pow]
    have hj0 : (0 : ℝ) ≤ (|j| : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      linarith
    refine pow_le_pow_left₀ hj0 ?_ (k + 1)
    have h1 := abs_add_one_le_mul (j + (n : ℤ)) (-(n : ℤ))
    have h2 : |((-(n : ℤ) : ℤ) : ℝ)| = (n : ℝ) := by
      rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    have h3 : (j + (n : ℤ)) + (-(n : ℤ)) = j := add_neg_cancel_right j (n : ℤ)
    rw [h3, h2] at h1
    exact h1
  · rw [biWeightedForwardShiftCLE_symm_pow_apply]
    simp

/-- Non-tautology witness for `BwDefined`: the unbounded weight `w j = (j : 𝕜)` fails `BwDefined`
on the nontrivial Köthe matrix `constOneMatrix ℤ`. -/
theorem exists_not_bwDefined_constOne :
    ∃ w : ℤ → 𝕜, ¬ BwDefined (constOneMatrix ℤ) w := by
  refine ⟨fun j ↦ (j : 𝕜), fun h ↦ ?_⟩
  obtain ⟨M, _, hM⟩ := bwDefined_constOne_iff.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have h1 := hM (n : ℤ)
  rw [Int.cast_natCast, RCLike.norm_natCast] at h1
  linarith

/-- Non-tautology witness for `BwInvertible`: the nowhere-vanishing decaying weight
`w j = ((j.natAbs + 1 : ℕ) : 𝕜)⁻¹` fails `BwInvertible` on `constOneMatrix ℤ`. -/
theorem exists_not_bwInvertible_constOne :
    ∃ w : ℤ → 𝕜, ¬ BwInvertible (constOneMatrix ℤ) w := by
  refine ⟨fun j ↦ ((j.natAbs + 1 : ℕ) : 𝕜)⁻¹, fun h ↦ ?_⟩
  have hw : ∀ j : ℤ, ((j.natAbs + 1 : ℕ) : 𝕜)⁻¹ ≠ 0 :=
    fun j ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  obtain ⟨δ, hδ, hle⟩ := (bwInvertible_constOne_iff hw).mp h
  obtain ⟨n, hn⟩ := exists_nat_gt δ⁻¹
  have h1 := hle (n : ℤ)
  rw [Int.natAbs_natCast, norm_inv, RCLike.norm_natCast] at h1
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ δ⁻¹ := (le_inv_comm₀ hδ (by positivity)).mp h1
  push_cast at h2
  linarith

/-- Non-tautology witness for `FwDefined`: the unbounded weight `w j = (j : 𝕜)` fails `FwDefined`
on the nontrivial Köthe matrix `constOneMatrix ℤ`. -/
theorem exists_not_fwDefined_constOne :
    ∃ w : ℤ → 𝕜, ¬ FwDefined (constOneMatrix ℤ) w := by
  refine ⟨fun j ↦ (j : 𝕜), fun h ↦ ?_⟩
  obtain ⟨m, _, hsup⟩ := fwDefined_iff.mp h 0
  obtain ⟨C, _, hle⟩ :=
    (iSup_kotheRatio_mul_lt_top_iff (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (fun _ ↦ norm_nonneg _)).mp hsup
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h1 := hle (n : ℤ)
  simp only [one_mul, mul_one, Int.cast_natCast, RCLike.norm_natCast] at h1
  linarith

/-- Non-tautology witness for `FwInvertible`: the nowhere-vanishing decaying weight
`w j = ((j.natAbs + 1 : ℕ) : 𝕜)⁻¹` fails `FwInvertible` on `constOneMatrix ℤ`. -/
theorem exists_not_fwInvertible_constOne :
    ∃ w : ℤ → 𝕜, ¬ FwInvertible (constOneMatrix ℤ) w := by
  refine ⟨fun j ↦ ((j.natAbs + 1 : ℕ) : 𝕜)⁻¹, fun h ↦ ?_⟩
  have hw : ∀ j : ℤ, ((j.natAbs + 1 : ℕ) : 𝕜)⁻¹ ≠ 0 :=
    fun j ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hBw := (fwInvertible_iff_bwDefined_inv (isKotheMatrix_constOne ℤ).nonneg hw).mp h
  obtain ⟨M, _, hM⟩ := bwDefined_constOne_iff.mp hBw
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have h1 := hM ((n : ℤ) + 1)
  simp only [inv_inv, add_sub_cancel_right, Int.natAbs_natCast, RCLike.norm_natCast] at h1
  push_cast at h1
  linarith

/-- Non-tautology witness for `UniFwDefined`: the unbounded weight `w j = (j : 𝕜)` fails
`UniFwDefined` on the nontrivial Köthe matrix `constOneMatrix ℕ`. -/
theorem exists_not_uniFwDefined_constOne :
    ∃ w : ℕ → 𝕜, ¬ UniFwDefined (constOneMatrix ℕ) w := by
  refine ⟨fun j ↦ (j : 𝕜), fun h ↦ ?_⟩
  obtain ⟨m, _, hsup⟩ := uniFwDefined_iff.mp h 0
  obtain ⟨C, _, hle⟩ :=
    (iSup_kotheRatio_mul_lt_top_iff (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (fun _ ↦ norm_nonneg _)).mp hsup
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h1 := hle n
  simp only [one_mul, mul_one, RCLike.norm_natCast] at h1
  linarith

/-- Non-tautology witness for `UniBwDefined`: the unbounded weight `w j = (j : 𝕜)` fails
`UniBwDefined` on the nontrivial Köthe matrix `constOneMatrix ℕ`. -/
theorem exists_not_uniBwDefined_constOne :
    ∃ w : ℕ → 𝕜, ¬ UniBwDefined (constOneMatrix ℕ) w := by
  refine ⟨fun j ↦ (j : 𝕜), fun h ↦ ?_⟩
  obtain ⟨m, _, hsup⟩ := uniBwDefined_iff.mp h 0
  obtain ⟨C, _, hle⟩ :=
    (iSup_kotheRatio_mul_lt_top_iff (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (fun _ ↦ norm_nonneg _)).mp hsup
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h1 := hle n
  simp only [one_mul, mul_one, RCLike.norm_natCast] at h1
  push_cast at h1
  linarith

end ShiftExamples

end KotheSeqSpace
