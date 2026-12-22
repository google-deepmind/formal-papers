module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Polynomial.ExpPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Crossing Inequalities and Power-Polynomial Sign Patterns

Sign-change and weak-sign-change predicates on $(0, \infty)$ and $\mathbb{R}$, integral crossing
inequalities for functions sharing node patterns, convex-function two-crossing integral
inequalities on $\mathbb{R}$, single-crossing positivity (Karlin–Novikoff / Melbourne–Roşu–Tang–
Tkocz), and three-node power-polynomial interpolation with alternating sign patterns via
exponential-kernel determinants.

## Main declarations

- `Real.signChangeInterval`, `Real.signChangeInterval_def`, `Real.signChangeInterval_zero_dim`,
  `Real.signChangeInterval_succ_zero`, `Real.signChangeInterval_succ_last`,
  `Real.signChangeInterval_succ_succ_castSucc`, `Real.isOpen_signChangeInterval`,
  `Real.measurableSet_signChangeInterval`, `Real.signChangeInterval_subset_Ioi`,
  `Real.signChangeInterval_disjoint_range`, `Real.pairwise_disjoint_signChangeInterval`,
  `Real.exists_mem_signChangeInterval`: open subinterval partition of $(0, \infty) \setminus
  \mathrm{range}(x)$ into $k + 1$ intervals and its covering property.
- `Real.HasSignChangesAtOnIoi`, `Real.hasSignChangesAtOnIoi_def`, `Real.hasSignChangesAtOnIoi_iff`,
  `Real.HasWeakSignChangesAtOnIoi`, `Real.hasWeakSignChangesAtOnIoi_def`,
  `Real.hasWeakSignChangesAtOnIoi_iff`, `Real.HasSignChangesOnIoi`,
  `Real.hasSignChangesOnIoi_def`, `Real.hasSignChangesOnIoi_iff`,
  `Real.HasWeakSignChangesOnIoi`, `Real.hasWeakSignChangesOnIoi_def`,
  `Real.hasWeakSignChangesOnIoi_iff`, `Real.HasTwoSignChangesOnReal`,
  `Real.hasTwoSignChangesOnReal_def`, `Real.hasTwoSignChangesOnReal_iff`:
  strict and weak sign-change patterns on $(0, \infty)$ and two-node $(+, -, +)$ sign patterns on
  $\mathbb{R}$.
- `Real.ae_nonneg_mul_of_hasWeakSignChangesAtOnIoi`,
  `Real.ae_nonpos_mul_of_hasWeakSignChangesAtOnIoi`,
  `Real.ae_pos_mul_of_hasSignChangesAtOnIoi`, `Real.ae_neg_mul_of_hasSignChangesAtOnIoi`,
  `Real.integral_mul_nonneg_of_hasWeakSignChangesAtOnIoi`,
  `Real.integral_mul_nonpos_of_hasWeakSignChangesAtOnIoi`,
  `Real.integral_mul_pos_of_hasSignChangesAtOnIoi`,
  `Real.integral_mul_neg_of_hasSignChangesAtOnIoi`:
  almost-everywhere product sign and Lebesgue integral comparison on $(0, \infty)$.
- `Real.integral_mul_nonneg_of_convex_twoSignChanges`,
  `Real.integral_mul_pos_of_single_weakSignChange`,
  `Real.integral_mul_neg_of_single_weakSignChange`,
  `Real.not_hasWeakSignChangesOnIoi_le_one_of_integral_eq_zero`:
  whole-line convex crossing inequality, single-crossing first-moment positivity, and two-crossing
  necessity under vanishing zeroth and first moments.
- `Real.det_rpow_pos`, `Real.exists_power_poly_signChanges`,
  `Real.integral_rpow_sub_nonneg_of_three_signChanges`,
  `Real.integral_rpow_sub_nonpos_of_three_signChanges`:
  generalized power-Vandermonde determinant positivity, unique three-node power-polynomial
  interpolation with alternating sign patterns, and three-crossing moment comparison.
- `Real.signChanges_linear_witness`, `Real.twoSignChangesOnReal_quadratic_witness`,
  `Real.power_poly_signChanges_pos_witness`, `Real.power_poly_signChanges_neg_witness`:
  non-vacuity and sharpness witnesses.

## References

* James Melbourne, Michael Roysdon, Colin Tang, Tomasz Tkocz, *From simplex slicing to sharp
  reverse Hölder inequalities*, arXiv:2505.00944 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Set

namespace Real

/-! ### Half-line sign-change intervals and sign-pattern predicates -/

section SignChangePredicates

/-- The $j$-th open subinterval of $(0, \infty) \setminus \{x_0, \dots, x_{k-1}\}$:
- for $k = 0$, the whole half-line $(0, \infty)$;
- for $k > 0$ and $j = 0$, the initial interval $(0, x_0)$;
- for $0 < j < k$, the interior interval $(x_{j-1}, x_j)$;
- for $k > 0$ and $j = k$, the tail interval $(x_{k-1}, \infty)$. -/
def signChangeInterval (k : ℕ) (x : Fin k → ℝ) (j : Fin (k + 1)) : Set ℝ :=
  if hk : k = 0 then Ioi 0
  else if hj0 : j.val = 0 then Ioo 0 (x ⟨0, Nat.pos_of_ne_zero hk⟩)
  else if hjk : j.val < k then
    Ioo (x ⟨j.val - 1, by omega⟩) (x ⟨j.val, hjk⟩)
  else Ioi (x ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos⟩)

/-- Unfolding identity for `Real.signChangeInterval`. -/
theorem signChangeInterval_def (k : ℕ) (x : Fin k → ℝ) (j : Fin (k + 1)) :
    signChangeInterval k x j =
      if hk : k = 0 then Ioi 0
      else if hj0 : j.val = 0 then Ioo 0 (x ⟨0, Nat.pos_of_ne_zero hk⟩)
      else if hjk : j.val < k then
        Ioo (x ⟨j.val - 1, by omega⟩) (x ⟨j.val, hjk⟩)
      else Ioi (x ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos⟩) :=
  rfl

/-- For zero nodes (`k = 0`), the unique sign-change interval is `Set.Ioi 0`. -/
@[simp]
theorem signChangeInterval_zero_dim (x : Fin 0 → ℝ) (j : Fin 1) :
    signChangeInterval 0 x j = Ioi 0 := by
  simp [signChangeInterval_def]

/-- For `k + 1` nodes, the initial sign-change interval (`j = 0`) is `Set.Ioo 0 (x 0)`. -/
@[simp]
theorem signChangeInterval_succ_zero (k : ℕ) (x : Fin (k + 1) → ℝ) :
    signChangeInterval (k + 1) x 0 = Ioo 0 (x 0) := by
  simp [signChangeInterval_def]

/-- For `k + 1` nodes, the final sign-change interval (`j = Fin.last (k + 1)`) is
`Set.Ioi (x (Fin.last k))`. -/
@[simp]
theorem signChangeInterval_succ_last (k : ℕ) (x : Fin (k + 1) → ℝ) :
    signChangeInterval (k + 1) x (Fin.last (k + 1)) = Ioi (x (Fin.last k)) := by
  simp [signChangeInterval_def, Fin.last]

/-- For `k + 1` nodes and `j : Fin k`, the interior sign-change interval at index `j.castSucc.succ`
is `Set.Ioo (x j.castSucc) (x j.succ)`. -/
@[simp]
theorem signChangeInterval_succ_castSucc_succ (k : ℕ) (x : Fin (k + 1) → ℝ) (j : Fin k) :
    signChangeInterval (k + 1) x j.castSucc.succ = Ioo (x j.castSucc) (x j.succ) := by
  have hj0 : (j.castSucc.succ : Fin (k + 2)).val ≠ 0 := by simp
  have hjk : (j.castSucc.succ : Fin (k + 2)).val < k + 1 := by simp [j.isLt]
  rw [signChangeInterval_def, dite_eq_right (Nat.succ_ne_zero k), dite_eq_right hj0,
    dite_eq_left hjk]
  congr 2

/-- For `k + 1` nodes and `j : Fin k`, the interior sign-change interval at index `j.succ.castSucc`
is `Set.Ioo (x j.castSucc) (x j.succ)`. -/
theorem signChangeInterval_succ_succ_castSucc (k : ℕ) (x : Fin (k + 1) → ℝ) (j : Fin k) :
    signChangeInterval (k + 1) x j.succ.castSucc = Ioo (x j.castSucc) (x j.succ) := by
  rw [Fin.castSucc_succ, signChangeInterval_succ_castSucc_succ]

/-- Every sign-change interval `Real.signChangeInterval k x j` is open in `ℝ`. -/
theorem isOpen_signChangeInterval (k : ℕ) (x : Fin k → ℝ) (j : Fin (k + 1)) :
    IsOpen (signChangeInterval k x j) := by
  rw [signChangeInterval_def]
  split_ifs <;> [exact isOpen_Ioi; exact isOpen_Ioo; exact isOpen_Ioo; exact isOpen_Ioi]

/-- Every sign-change interval `Real.signChangeInterval k x j` is Borel measurable. -/
@[measurability]
theorem measurableSet_signChangeInterval (k : ℕ) (x : Fin k → ℝ) (j : Fin (k + 1)) :
    MeasurableSet (signChangeInterval k x j) :=
  (isOpen_signChangeInterval k x j).measurableSet

/-- When all nodes `x i` are strictly positive, every sign-change interval lies in `(0, ∞)`. -/
theorem signChangeInterval_subset_Ioi {k : ℕ} {x : Fin k → ℝ} (hx_pos : ∀ i, 0 < x i)
    (j : Fin (k + 1)) : signChangeInterval k x j ⊆ Ioi 0 := by
  rw [signChangeInterval_def]
  split_ifs
  · exact Subset.rfl
  · exact Ioo_subset_Ioi_self
  · exact fun _ ht ↦ lt_trans (hx_pos _) ht.1
  · exact fun _ ht ↦ lt_trans (hx_pos _) ht

/-- When `x` is strictly increasing, each `Real.signChangeInterval k x j` is disjoint from
`Set.range x`. -/
theorem signChangeInterval_disjoint_range {k : ℕ} {x : Fin k → ℝ} (hx_mono : StrictMono x)
    (j : Fin (k + 1)) : Disjoint (signChangeInterval k x j) (Set.range x) := by
  rw [Set.disjoint_left]
  rintro t ht ⟨i, rfl⟩
  rw [signChangeInterval_def] at ht
  split_ifs at ht with hk hj0 hjk
  · exact Fin.elim0 (hk ▸ i)
  · have hle : x ⟨0, Nat.pos_of_ne_zero hk⟩ ≤ x i :=
      hx_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
    linarith [ht.2]
  · rcases le_or_gt i.val (j.val - 1) with hi | hi
    · have hle : x i ≤ x ⟨j.val - 1, by omega⟩ := hx_mono.monotone (Fin.mk_le_mk.mpr hi)
      linarith [ht.1]
    · have hle : x ⟨j.val, hjk⟩ ≤ x i := hx_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [ht.2]
  · rw [mem_Ioi] at ht
    have hle : x i ≤ x ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos⟩ :=
      hx_mono.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith

private theorem disjoint_signChangeInterval_of_lt {k : ℕ} {x : Fin k → ℝ}
    (hx_mono : StrictMono x) {j₁ j₂ : Fin (k + 1)} (hlt : j₁ < j₂) :
    Disjoint (signChangeInterval k x j₁) (signChangeInterval k x j₂) := by
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rw [signChangeInterval_def] at ht₁ ht₂
  split_ifs at ht₁ with hk hj10 hj1k
  · subst hk; exact absurd hlt (by omega)
  · split_ifs at ht₂ with _ hj20
    · exact absurd (Fin.ext (by omega)) hlt.ne
    · have hle : x ⟨0, Nat.pos_of_ne_zero hk⟩ ≤ x ⟨j₂.val - 1, by omega⟩ :=
        hx_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [ht₁.2, ht₂.1]
    · rw [mem_Ioi] at ht₂
      have hle : x ⟨0, Nat.pos_of_ne_zero hk⟩ ≤
          x ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos⟩ :=
        hx_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [ht₁.2]
  · split_ifs at ht₂
    · exact absurd (by omega : False) False.elim
    · have hle : x ⟨j₁.val, hj1k⟩ ≤ x ⟨j₂.val - 1, by omega⟩ :=
        hx_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [ht₁.2, ht₂.1]
    · rw [mem_Ioi] at ht₂
      have hle : x ⟨j₁.val, hj1k⟩ ≤
          x ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos⟩ :=
        hx_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [ht₁.2]
  · exact absurd (by omega : False) False.elim

/-- When `x` is strictly increasing, the `k + 1` sign-change intervals are pairwise disjoint. -/
theorem pairwise_disjoint_signChangeInterval {k : ℕ} {x : Fin k → ℝ} (hx_mono : StrictMono x) :
    Pairwise (Disjoint on signChangeInterval k x) := by
  intro j₁ j₂ hj
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hlt
  · exact disjoint_signChangeInterval_of_lt hx_mono hlt
  · exact absurd rfl hj
  · exact (disjoint_signChangeInterval_of_lt hx_mono hlt).symm

/-- Fundamental covering lemma on `(0, ∞)`: if `x : Fin k → ℝ` is strictly increasing, then every
`t ∈ Set.Ioi (0 : ℝ)` outside `Set.range x` belongs to `Real.signChangeInterval k x j` for some
`j : Fin (k + 1)`. -/
theorem exists_mem_signChangeInterval {k : ℕ} {x : Fin k → ℝ} (hx_mono : StrictMono x)
    {t : ℝ} (ht_pos : t ∈ Ioi 0) (ht_range : t ∉ Set.range x) :
    ∃ j : Fin (k + 1), t ∈ signChangeInterval k x j := by
  classical
  have hne : ∀ i : Fin k, x i ≠ t := fun i hi ↦ ht_range ⟨i, hi⟩
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ x i < t
  let m : ℕ := S.card
  have hm_le : m ≤ k := by simpa [m] using Finset.card_filter_le (Finset.univ : Finset (Fin k)) _
  have hmem_iff : ∀ i : Fin k, i ∈ S ↔ i.val < m := by
    intro i
    have hdown : ∀ a b : Fin k, b.val ≤ a.val → a ∈ S → b ∈ S := by
      intro a b hba ha
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact lt_of_le_of_lt (hx_mono.monotone (Fin.mk_le_mk.mpr hba)) ha
    constructor
    · intro hi
      have hsub : Finset.univ.filter (fun b : Fin k ↦ b.val ≤ i.val) ⊆ S :=
        fun b hb ↦ hdown i b (Finset.mem_filter.mp hb).2 hi
      have hcard := Finset.card_le_card hsub
      have hfilt : (Finset.univ.filter (fun b : Fin k ↦ b.val ≤ i.val)).card = i.val + 1 := by
        have himg : Finset.univ.filter (fun b : Fin k ↦ b.val ≤ i.val) =
            (Finset.range (i.val + 1)).attach.image
              (fun r ↦ ⟨r.val, lt_of_lt_of_le (Finset.mem_range.mp r.property) i.isLt⟩) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hb; exact ⟨b.val, Nat.lt_succ_of_le hb, Fin.ext rfl⟩
          · rintro ⟨r, hr, h'⟩; obtain rfl := Fin.mk.inj h'; omega
        rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Finset.card_range]
      omega
    · intro hi
      by_contra hi_not
      have hsub : S ⊆ Finset.univ.filter (fun b : Fin k ↦ b.val < i.val) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hi_not (hdown b i (not_lt.mp hge) hb)
      have hcard := Finset.card_le_card hsub
      have hfilt : (Finset.univ.filter (fun b : Fin k ↦ b.val < i.val)).card = i.val := by
        have himg : Finset.univ.filter (fun b : Fin k ↦ b.val < i.val) =
            (Finset.range i.val).attach.image
              (fun r ↦ ⟨r.val, lt_trans (Finset.mem_range.mp r.property) i.isLt⟩) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hb; exact ⟨b.val, hb, Fin.ext rfl⟩
          · rintro ⟨r, hr, h'⟩; obtain rfl := Fin.mk.inj h'; exact hr
        rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Finset.card_range]
      omega
  refine ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, ?_⟩
  rw [signChangeInterval_def]
  split_ifs with hk hm0 hmk
  · exact ht_pos
  · have hm0' : m = 0 := hm0
    have h0_not : (⟨0, Nat.pos_of_ne_zero hk⟩ : Fin k) ∉ S := by
      rw [hmem_iff, hm0']; simp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h0_not
    exact ⟨ht_pos, lt_of_le_of_ne h0_not (hne _).symm⟩
  · have hmk' : m < k := hmk
    have hm0' : 0 < m := Nat.pos_of_ne_zero hm0
    have hm1_mem : (⟨m - 1, by omega⟩ : Fin k) ∈ S := by
      rw [hmem_iff]; simp only; omega
    have hm_not : (⟨m, hmk'⟩ : Fin k) ∉ S := by
      rw [hmem_iff]; simp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm1_mem hm_not
    exact ⟨hm1_mem, lt_of_le_of_ne hm_not (hne _).symm⟩
  · have hmk' : ¬ m < k := hmk
    have hk1_mem : (⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos⟩ : Fin k) ∈ S := by
      rw [hmem_iff]; simp only; omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk1_mem
    exact hk1_mem

/-- Exact partition identity: when `x` is strictly increasing with positive entries, the union of
`Real.signChangeInterval k x j` over `j : Fin (k + 1)` equals `Set.Ioi 0 \ Set.range x`. -/
theorem iUnion_signChangeInterval_eq_diff {k : ℕ} {x : Fin k → ℝ} (hx_mono : StrictMono x)
    (hx_pos : ∀ i, 0 < x i) :
    (⋃ j : Fin (k + 1), signChangeInterval k x j) = Ioi 0 \ Set.range x := by
  ext t
  simp only [mem_iUnion, Set.mem_sdiff]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨signChangeInterval_subset_Ioi hx_pos j hj,
      Set.disjoint_left.mp (signChangeInterval_disjoint_range hx_mono j) hj⟩
  · rintro ⟨ht_pos, ht_range⟩
    exact exists_mem_signChangeInterval hx_mono ht_pos ht_range

/-- Strict sign changes of `f : ℝ → ℝ` on `(0, ∞)` at prescribed nodes `x : Fin k → ℝ` with
initial sign `s₀ ∈ {1, -1}`: on the `j`-th interval `Real.signChangeInterval k x j`,
`((-1) ^ j * s₀) * f t > 0`. -/
def HasSignChangesAtOnIoi (f : ℝ → ℝ) (k : ℕ) (x : Fin k → ℝ) (s₀ : ℝ) : Prop :=
  (s₀ = 1 ∨ s₀ = -1) ∧ StrictMono x ∧ (∀ i, 0 < x i) ∧
    ∀ j : Fin (k + 1), ∀ t ∈ signChangeInterval k x j,
      0 < ((-1 : ℝ) ^ j.val * s₀) * f t

/-- Definitional equality for `Real.HasSignChangesAtOnIoi`. -/
theorem hasSignChangesAtOnIoi_def (f : ℝ → ℝ) (k : ℕ) (x : Fin k → ℝ) (s₀ : ℝ) :
    HasSignChangesAtOnIoi f k x s₀ =
      ((s₀ = 1 ∨ s₀ = -1) ∧ StrictMono x ∧ (∀ i, 0 < x i) ∧
        ∀ j : Fin (k + 1), ∀ t ∈ signChangeInterval k x j,
          0 < ((-1 : ℝ) ^ j.val * s₀) * f t) :=
  rfl

/-- Characterization of `Real.HasSignChangesAtOnIoi`. -/
@[simp, grind =]
theorem hasSignChangesAtOnIoi_iff (f : ℝ → ℝ) (k : ℕ) (x : Fin k → ℝ) (s₀ : ℝ) :
    HasSignChangesAtOnIoi f k x s₀ ↔
      (s₀ = 1 ∨ s₀ = -1) ∧ StrictMono x ∧ (∀ i, 0 < x i) ∧
        ∀ j : Fin (k + 1), ∀ t ∈ signChangeInterval k x j,
          0 < ((-1 : ℝ) ^ j.val * s₀) * f t :=
  Iff.rfl

/-- Weak sign changes of `f : ℝ → ℝ` on `(0, ∞)` at prescribed nodes `x : Fin k → ℝ` with
initial sign `s₀ ∈ {1, -1}`: on the `j`-th interval `Real.signChangeInterval k x j`,
`((-1) ^ j * s₀) * f t ≥ 0`. -/
def HasWeakSignChangesAtOnIoi (f : ℝ → ℝ) (k : ℕ) (x : Fin k → ℝ) (s₀ : ℝ) : Prop :=
  (s₀ = 1 ∨ s₀ = -1) ∧ StrictMono x ∧ (∀ i, 0 < x i) ∧
    ∀ j : Fin (k + 1), ∀ t ∈ signChangeInterval k x j,
      0 ≤ ((-1 : ℝ) ^ j.val * s₀) * f t

/-- Definitional equality for `Real.HasWeakSignChangesAtOnIoi`. -/
theorem hasWeakSignChangesAtOnIoi_def (f : ℝ → ℝ) (k : ℕ) (x : Fin k → ℝ) (s₀ : ℝ) :
    HasWeakSignChangesAtOnIoi f k x s₀ =
      ((s₀ = 1 ∨ s₀ = -1) ∧ StrictMono x ∧ (∀ i, 0 < x i) ∧
        ∀ j : Fin (k + 1), ∀ t ∈ signChangeInterval k x j,
          0 ≤ ((-1 : ℝ) ^ j.val * s₀) * f t) :=
  rfl

/-- Characterization of `Real.HasWeakSignChangesAtOnIoi`. -/
@[simp, grind =]
theorem hasWeakSignChangesAtOnIoi_iff (f : ℝ → ℝ) (k : ℕ) (x : Fin k → ℝ) (s₀ : ℝ) :
    HasWeakSignChangesAtOnIoi f k x s₀ ↔
      (s₀ = 1 ∨ s₀ = -1) ∧ StrictMono x ∧ (∀ i, 0 < x i) ∧
        ∀ j : Fin (k + 1), ∀ t ∈ signChangeInterval k x j,
          0 ≤ ((-1 : ℝ) ^ j.val * s₀) * f t :=
  Iff.rfl

/-- Strict sign changes of `f : ℝ → ℝ` on `(0, ∞)` with `k` nodes and initial sign `s₀`. -/
def HasSignChangesOnIoi (f : ℝ → ℝ) (k : ℕ) (s₀ : ℝ) : Prop :=
  ∃ x : Fin k → ℝ, HasSignChangesAtOnIoi f k x s₀

/-- Definitional equality for `Real.HasSignChangesOnIoi`. -/
theorem hasSignChangesOnIoi_def (f : ℝ → ℝ) (k : ℕ) (s₀ : ℝ) :
    HasSignChangesOnIoi f k s₀ = ∃ x : Fin k → ℝ, HasSignChangesAtOnIoi f k x s₀ :=
  rfl

/-- Characterization of `Real.HasSignChangesOnIoi`. -/
@[simp, grind =]
theorem hasSignChangesOnIoi_iff (f : ℝ → ℝ) (k : ℕ) (s₀ : ℝ) :
    HasSignChangesOnIoi f k s₀ ↔ ∃ x : Fin k → ℝ, HasSignChangesAtOnIoi f k x s₀ :=
  Iff.rfl

/-- Weak sign changes of `f : ℝ → ℝ` on `(0, ∞)` with `k` nodes and initial sign `s₀`. -/
def HasWeakSignChangesOnIoi (f : ℝ → ℝ) (k : ℕ) (s₀ : ℝ) : Prop :=
  ∃ x : Fin k → ℝ, HasWeakSignChangesAtOnIoi f k x s₀

/-- Definitional equality for `Real.HasWeakSignChangesOnIoi`. -/
theorem hasWeakSignChangesOnIoi_def (f : ℝ → ℝ) (k : ℕ) (s₀ : ℝ) :
    HasWeakSignChangesOnIoi f k s₀ = ∃ x : Fin k → ℝ, HasWeakSignChangesAtOnIoi f k x s₀ :=
  rfl

/-- Characterization of `Real.HasWeakSignChangesOnIoi`. -/
@[simp, grind =]
theorem hasWeakSignChangesOnIoi_iff (f : ℝ → ℝ) (k : ℕ) (s₀ : ℝ) :
    HasWeakSignChangesOnIoi f k s₀ ↔ ∃ x : Fin k → ℝ, HasWeakSignChangesAtOnIoi f k x s₀ :=
  Iff.rfl

/-- Whole-line two-node sign pattern `(+, -, +)` on `ℝ`: `x₁ < x₂`, `f ≥ 0` on `(-∞, x₁)`,
`f ≤ 0` on `(x₁, x₂)`, and `f ≥ 0` on `(x₂, ∞)`. -/
def HasTwoSignChangesOnReal (f : ℝ → ℝ) (x₁ x₂ : ℝ) : Prop :=
  x₁ < x₂ ∧ (∀ t < x₁, 0 ≤ f t) ∧ (∀ t ∈ Ioo x₁ x₂, f t ≤ 0) ∧ (∀ t > x₂, 0 ≤ f t)

/-- Definitional equality for `Real.HasTwoSignChangesOnReal`. -/
theorem hasTwoSignChangesOnReal_def (f : ℝ → ℝ) (x₁ x₂ : ℝ) :
    HasTwoSignChangesOnReal f x₁ x₂ =
      (x₁ < x₂ ∧ (∀ t < x₁, 0 ≤ f t) ∧ (∀ t ∈ Ioo x₁ x₂, f t ≤ 0) ∧ (∀ t > x₂, 0 ≤ f t)) :=
  rfl

/-- Characterization of `Real.HasTwoSignChangesOnReal`. -/
@[simp, grind =]
theorem hasTwoSignChangesOnReal_iff (f : ℝ → ℝ) (x₁ x₂ : ℝ) :
    HasTwoSignChangesOnReal f x₁ x₂ ↔
      x₁ < x₂ ∧ (∀ t < x₁, 0 ≤ f t) ∧ (∀ t ∈ Ioo x₁ x₂, f t ≤ 0) ∧ (∀ t > x₂, 0 ≤ f t) :=
  Iff.rfl

/-- Strict sign changes at nodes `x` imply weak sign changes at the same nodes `x`. -/
theorem HasSignChangesAtOnIoi.hasWeakSignChangesAtOnIoi {f : ℝ → ℝ} {k : ℕ}
    {x : Fin k → ℝ} {s₀ : ℝ} (h : HasSignChangesAtOnIoi f k x s₀) :
    HasWeakSignChangesAtOnIoi f k x s₀ :=
  ⟨h.1, h.2.1, h.2.2.1, fun j t ht ↦ (h.2.2.2 j t ht).le⟩

/-- Strict sign changes on `(0, ∞)` imply weak sign changes on `(0, ∞)`. -/
theorem HasSignChangesOnIoi.hasWeakSignChangesOnIoi {f : ℝ → ℝ} {k : ℕ} {s₀ : ℝ}
    (h : HasSignChangesOnIoi f k s₀) : HasWeakSignChangesOnIoi f k s₀ := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.hasWeakSignChangesAtOnIoi⟩

/-- Negating `f` flips the initial sign `s₀` in `Real.HasSignChangesAtOnIoi`. -/
theorem HasSignChangesAtOnIoi.neg {f : ℝ → ℝ} {k : ℕ} {x : Fin k → ℝ} {s₀ : ℝ}
    (h : HasSignChangesAtOnIoi f k x s₀) : HasSignChangesAtOnIoi (-f) k x (-s₀) := by
  refine ⟨h.1.elim (fun hs ↦ Or.inr (by simp [hs])) (fun hs ↦ Or.inl (by simp [hs])),
    h.2.1, h.2.2.1, fun j t ht ↦ ?_⟩
  simpa [mul_neg, neg_mul] using h.2.2.2 j t ht

/-- Negating `f` flips the initial sign `s₀` in `Real.HasWeakSignChangesAtOnIoi`. -/
theorem HasWeakSignChangesAtOnIoi.neg {f : ℝ → ℝ} {k : ℕ} {x : Fin k → ℝ} {s₀ : ℝ}
    (h : HasWeakSignChangesAtOnIoi f k x s₀) : HasWeakSignChangesAtOnIoi (-f) k x (-s₀) := by
  refine ⟨h.1.elim (fun hs ↦ Or.inr (by simp [hs])) (fun hs ↦ Or.inl (by simp [hs])),
    h.2.1, h.2.2.1, fun j t ht ↦ ?_⟩
  simpa [mul_neg, neg_mul] using h.2.2.2 j t ht

/-- Negating `f` flips the initial sign `s₀` in `Real.HasSignChangesOnIoi`. -/
theorem HasSignChangesOnIoi.neg {f : ℝ → ℝ} {k : ℕ} {s₀ : ℝ}
    (h : HasSignChangesOnIoi f k s₀) : HasSignChangesOnIoi (-f) k (-s₀) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.neg⟩

/-- Negating `f` flips the initial sign `s₀` in `Real.HasWeakSignChangesOnIoi`. -/
theorem HasWeakSignChangesOnIoi.neg {f : ℝ → ℝ} {k : ℕ} {s₀ : ℝ}
    (h : HasWeakSignChangesOnIoi f k s₀) : HasWeakSignChangesOnIoi (-f) k (-s₀) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.neg⟩

end SignChangePredicates

/-! ### Crossing integral inequalities on `(0, ∞)` and `ℝ` -/

section CrossingIntegrals

private theorem sign_sq_eq_one {s : ℝ} (hs : s = 1 ∨ s = -1) (j : ℕ) :
    ((-1 : ℝ) ^ j * s) * ((-1 : ℝ) ^ j * s) = 1 := by
  rcases hs with rfl | rfl <;> simp [← mul_pow]

/-- If `f` and `g` share the same weak sign-change nodes `x` and initial sign `s₁ = s₂` on
`(0, ∞)`, then `f * g ≥ 0` almost everywhere on `(0, ∞)`. -/
theorem ae_nonneg_mul_of_hasWeakSignChangesAtOnIoi {f g : ℝ → ℝ} {k : ℕ}
    {x : Fin k → ℝ} {s₁ s₂ : ℝ} (hf : HasWeakSignChangesAtOnIoi f k x s₁)
    (hg : HasWeakSignChangesAtOnIoi g k x s₂) (hs : s₁ = s₂) :
    0 ≤ᵐ[volume.restrict (Ioi 0)] fun t ↦ f t * g t := by
  subst hs
  have hnull : ∀ᵐ t ∂volume, t ∉ Set.range x := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact (Set.finite_range x).countable.measure_zero volume
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hnull] with t ht_range ht_pos
  obtain ⟨j, hj⟩ := exists_mem_signChangeInterval hf.2.1 ht_pos ht_range
  have hf_j := hf.2.2.2 j t hj
  have hg_j := hg.2.2.2 j t hj
  have hsq : ((-1 : ℝ) ^ j.val * s₁) * ((-1 : ℝ) ^ j.val * s₁) = 1 :=
    sign_sq_eq_one hf.1 j.val
  calc
    (0 : ℝ) ≤ (((-1 : ℝ) ^ j.val * s₁) * f t) * (((-1 : ℝ) ^ j.val * s₁) * g t) :=
      mul_nonneg hf_j hg_j
    _ = (((-1 : ℝ) ^ j.val * s₁) * ((-1 : ℝ) ^ j.val * s₁)) * (f t * g t) := by ring
    _ = f t * g t := by rw [hsq, one_mul]

/-- If `f` and `g` share the same weak sign-change nodes `x` with opposite initial signs
`s₁ = -s₂` on `(0, ∞)`, then `f * g ≤ 0` almost everywhere on `(0, ∞)`. -/
theorem ae_nonpos_mul_of_hasWeakSignChangesAtOnIoi {f g : ℝ → ℝ} {k : ℕ}
    {x : Fin k → ℝ} {s₁ s₂ : ℝ} (hf : HasWeakSignChangesAtOnIoi f k x s₁)
    (hg : HasWeakSignChangesAtOnIoi g k x s₂) (hs : s₁ = -s₂) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), f t * g t ≤ 0 := by
  have h := ae_nonneg_mul_of_hasWeakSignChangesAtOnIoi hf hg.neg hs
  exact h.mono fun t ht ↦ by simp only [Pi.zero_apply, Pi.neg_apply, mul_neg] at ht; linarith

/-- If `f` and `g` share the same strict sign-change nodes `x` and initial sign `s₁ = s₂` on
`(0, ∞)`, then `f * g > 0` almost everywhere on `(0, ∞)`. -/
theorem ae_pos_mul_of_hasSignChangesAtOnIoi {f g : ℝ → ℝ} {k : ℕ}
    {x : Fin k → ℝ} {s₁ s₂ : ℝ} (hf : HasSignChangesAtOnIoi f k x s₁)
    (hg : HasSignChangesAtOnIoi g k x s₂) (hs : s₁ = s₂) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < f t * g t := by
  subst hs
  have hnull : ∀ᵐ t ∂volume, t ∉ Set.range x := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact (Set.finite_range x).countable.measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hnull] with t ht_range ht_pos
  obtain ⟨j, hj⟩ := exists_mem_signChangeInterval hf.2.1 ht_pos ht_range
  have hf_j := hf.2.2.2 j t hj
  have hg_j := hg.2.2.2 j t hj
  have hsq : ((-1 : ℝ) ^ j.val * s₁) * ((-1 : ℝ) ^ j.val * s₁) = 1 :=
    sign_sq_eq_one hf.1 j.val
  calc
    (0 : ℝ) < (((-1 : ℝ) ^ j.val * s₁) * f t) * (((-1 : ℝ) ^ j.val * s₁) * g t) :=
      mul_pos hf_j hg_j
    _ = (((-1 : ℝ) ^ j.val * s₁) * ((-1 : ℝ) ^ j.val * s₁)) * (f t * g t) := by ring
    _ = f t * g t := by rw [hsq, one_mul]

/-- If `f` and `g` share the same strict sign-change nodes `x` with opposite initial signs
`s₁ = -s₂` on `(0, ∞)`, then `f * g < 0` almost everywhere on `(0, ∞)`. -/
theorem ae_neg_mul_of_hasSignChangesAtOnIoi {f g : ℝ → ℝ} {k : ℕ}
    {x : Fin k → ℝ} {s₁ s₂ : ℝ} (hf : HasSignChangesAtOnIoi f k x s₁)
    (hg : HasSignChangesAtOnIoi g k x s₂) (hs : s₁ = -s₂) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), f t * g t < 0 := by
  have h := ae_pos_mul_of_hasSignChangesAtOnIoi hf hg.neg hs
  exact h.mono fun t ht ↦ by simp only [Pi.neg_apply, mul_neg] at ht; linarith

private theorem setIntegral_Ioi_pos_of_ae_pos {h : ℝ → ℝ}
    (hInt : IntegrableOn h (Ioi 0)) (hpos : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < h t) :
    0 < ∫ t in Ioi 0, h t := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] h := hpos.mono fun _ ht ↦ ht.le
  have hge : 0 ≤ ∫ t in Ioi 0, h t := integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne hge (fun heq ↦ ?_)
  have hzero : h =ᵐ[volume.restrict (Ioi 0)] (0 : ℝ → ℝ) :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hInt).mp heq.symm
  have hempty : ∀ᵐ (_ : ℝ) ∂volume.restrict (Ioi 0), False :=
    (hpos.and hzero).mono fun _ ⟨h1, h2⟩ ↦ h1.ne' h2
  rw [ae_iff] at hempty
  have hmeas : (volume.restrict (Ioi (0 : ℝ))) univ = 0 := by
    convert hempty using 2
    ext y; simp
  rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hmeas
  exact ENNReal.top_ne_zero hmeas

/-- Crossing integral comparison on `(0, ∞)` (weak, matching initial signs): if `f` and `g` share
weak sign-change nodes `x` with `s₁ = s₂` and `f * g` is integrable on `(0, ∞)`, then
`0 ≤ ∫ t in Set.Ioi 0, f t * g t`. -/
theorem integral_mul_nonneg_of_hasWeakSignChangesAtOnIoi {f g : ℝ → ℝ} {k : ℕ}
    {x : Fin k → ℝ} {s₁ s₂ : ℝ}
    (hInt : IntegrableOn (fun t ↦ f t * g t) (Ioi 0))
    (hf : HasWeakSignChangesAtOnIoi f k x s₁)
    (hg : HasWeakSignChangesAtOnIoi g k x s₂) (hs : s₁ = s₂) :
    0 ≤ ∫ t in Ioi 0, f t * g t := by
  have hle := integral_mono_ae (integrable_zero ℝ ℝ (volume.restrict (Ioi 0))) hInt
    (ae_nonneg_mul_of_hasWeakSignChangesAtOnIoi hf hg hs)
  simpa using hle

/-- Crossing integral comparison on `(0, ∞)` (weak, opposite initial signs): if `f` and `g` share
weak sign-change nodes `x` with `s₁ = -s₂` and `f * g` is integrable on `(0, ∞)`, then
`∫ t in Set.Ioi 0, f t * g t ≤ 0`. -/
theorem integral_mul_nonpos_of_hasWeakSignChangesAtOnIoi {f g : ℝ → ℝ} {k : ℕ}
    {x : Fin k → ℝ} {s₁ s₂ : ℝ}
    (hInt : IntegrableOn (fun t ↦ f t * g t) (Ioi 0))
    (hf : HasWeakSignChangesAtOnIoi f k x s₁)
    (hg : HasWeakSignChangesAtOnIoi g k x s₂) (hs : s₁ = -s₂) :
    ∫ t in Ioi 0, f t * g t ≤ 0 := by
  have hInt_neg : IntegrableOn (fun t ↦ f t * (-g) t) (Ioi 0) := by
    simpa [mul_neg] using hInt.neg
  have h := integral_mul_nonneg_of_hasWeakSignChangesAtOnIoi hInt_neg hf hg.neg hs
  simpa [mul_neg, integral_neg] using h

/-- Crossing integral comparison on `(0, ∞)` (strict, matching initial signs): if `f` and `g` share
strict sign-change nodes `x` with `s₁ = s₂` and `f * g` is integrable on `(0, ∞)`, then
`0 < ∫ t in Set.Ioi 0, f t * g t`. -/
theorem integral_mul_pos_of_hasSignChangesAtOnIoi {f g : ℝ → ℝ} {k : ℕ}
    {x : Fin k → ℝ} {s₁ s₂ : ℝ}
    (hInt : IntegrableOn (fun t ↦ f t * g t) (Ioi 0))
    (hf : HasSignChangesAtOnIoi f k x s₁)
    (hg : HasSignChangesAtOnIoi g k x s₂) (hs : s₁ = s₂) :
    0 < ∫ t in Ioi 0, f t * g t :=
  setIntegral_Ioi_pos_of_ae_pos hInt (ae_pos_mul_of_hasSignChangesAtOnIoi hf hg hs)

/-- Crossing integral comparison on `(0, ∞)` (strict, opposite initial signs): if `f` and `g` share
strict sign-change nodes `x` with `s₁ = -s₂` and `f * g` is integrable on `(0, ∞)`, then
`∫ t in Set.Ioi 0, f t * g t < 0`. -/
theorem integral_mul_neg_of_hasSignChangesAtOnIoi {f g : ℝ → ℝ} {k : ℕ}
    {x : Fin k → ℝ} {s₁ s₂ : ℝ}
    (hInt : IntegrableOn (fun t ↦ f t * g t) (Ioi 0))
    (hf : HasSignChangesAtOnIoi f k x s₁)
    (hg : HasSignChangesAtOnIoi g k x s₂) (hs : s₁ = -s₂) :
    ∫ t in Ioi 0, f t * g t < 0 := by
  have hInt_neg : IntegrableOn (fun t ↦ f t * (-g) t) (Ioi 0) := by
    simpa [mul_neg] using hInt.neg
  have h := integral_mul_pos_of_hasSignChangesAtOnIoi hInt_neg hf hg.neg hs
  simpa [mul_neg, integral_neg] using h

/-- **Whole-line convex two-crossing inequality**: if `φ : ℝ → ℝ` is convex on `ℝ` and `h : ℝ → ℝ`
has vanishing zeroth and first moments (`∫ t, h t = 0`, `∫ t, t * h t = 0`) and two-node `(+, -, +)`
sign pattern `Real.HasTwoSignChangesOnReal h x₁ x₂`, then `0 ≤ ∫ t, φ t * h t`. -/
theorem integral_mul_nonneg_of_convex_twoSignChanges {φ h : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hconv : ConvexOn ℝ univ φ) (hInt0 : Integrable h)
    (hInt1 : Integrable (fun t ↦ t * h t)) (hIntφ : Integrable (fun t ↦ φ t * h t))
    (hz0 : ∫ t, h t = 0) (hz1 : ∫ t, t * h t = 0)
    (hh : HasTwoSignChangesOnReal h x₁ x₂) :
    0 ≤ ∫ t, φ t * h t := by
  rcases hh with ⟨hx12, hlt1, hmid, hgt2⟩
  have hdx_pos : 0 < x₂ - x₁ := sub_pos.mpr hx12
  let lam : ℝ := (φ x₂ - φ x₁) / (x₂ - x₁)
  let mu : ℝ := φ x₁ - lam * x₁
  have hpt : ∀ t : ℝ, 0 ≤ (φ t - (lam * t + mu)) * h t := by
    intro t
    have hlin : (x₂ - x₁) * (φ t - (lam * t + mu)) =
        (x₂ - x₁) * φ t - (x₂ - t) * φ x₁ - (t - x₁) * φ x₂ := by
      simp only [lam, mu]
      field_simp [hdx_pos.ne']
      ring
    rcases lt_trichotomy t x₁ with ht1 | ht1_eq | ht1
    · have hdt_pos : 0 < x₂ - t := by linarith
      have ha_nonneg : 0 ≤ (x₂ - x₁) / (x₂ - t) := div_nonneg hdx_pos.le hdt_pos.le
      have hb_nonneg : 0 ≤ (x₁ - t) / (x₂ - t) := div_nonneg (sub_pos.mpr ht1).le hdt_pos.le
      have hab : (x₂ - x₁) / (x₂ - t) + (x₁ - t) / (x₂ - t) = 1 := by
        field_simp [hdt_pos.ne']; ring
      have hcomb : ((x₂ - x₁) / (x₂ - t)) • t + ((x₁ - t) / (x₂ - t)) • x₂ = x₁ := by
        simp only [smul_eq_mul]; field_simp [hdt_pos.ne']; ring
      have hc := hconv.2 (mem_univ t) (mem_univ x₂) ha_nonneg hb_nonneg hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
      have hmul := mul_le_mul_of_nonneg_left hc hdt_pos.le
      have hmul_eq : (x₂ - t) * (((x₂ - x₁) / (x₂ - t)) * φ t + ((x₁ - t) / (x₂ - t)) * φ x₂) =
          (x₂ - x₁) * φ t + (x₁ - t) * φ x₂ := by
        field_simp [hdt_pos.ne']
      rw [hmul_eq] at hmul
      have hdiff_nonneg : 0 ≤ φ t - (lam * t + mu) := by nlinarith
      exact mul_nonneg hdiff_nonneg (hlt1 t ht1)
    · rw [ht1_eq]
      have hzero : φ x₁ - (lam * x₁ + mu) = 0 := by simp [mu]
      simp [hzero]
    · rcases lt_trichotomy t x₂ with ht2 | ht2_eq | ht2
      · have ha_nonneg : 0 ≤ (x₂ - t) / (x₂ - x₁) := div_nonneg (sub_pos.mpr ht2).le hdx_pos.le
        have hb_nonneg : 0 ≤ (t - x₁) / (x₂ - x₁) := div_nonneg (sub_pos.mpr ht1).le hdx_pos.le
        have hab : (x₂ - t) / (x₂ - x₁) + (t - x₁) / (x₂ - x₁) = 1 := by
          field_simp [hdx_pos.ne']; ring
        have hcomb : ((x₂ - t) / (x₂ - x₁)) • x₁ + ((t - x₁) / (x₂ - x₁)) • x₂ = t := by
          simp only [smul_eq_mul]; field_simp [hdx_pos.ne']; ring
        have hc := hconv.2 (mem_univ x₁) (mem_univ x₂) ha_nonneg hb_nonneg hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
        have hmul := mul_le_mul_of_nonneg_left hc hdx_pos.le
        have hmul_eq :
            (x₂ - x₁) * (((x₂ - t) / (x₂ - x₁)) * φ x₁ + ((t - x₁) / (x₂ - x₁)) * φ x₂) =
              (x₂ - t) * φ x₁ + (t - x₁) * φ x₂ := by
          field_simp [hdx_pos.ne']
        rw [hmul_eq] at hmul
        have hdiff_nonpos : φ t - (lam * t + mu) ≤ 0 := by nlinarith
        exact mul_nonneg_of_nonpos_of_nonpos hdiff_nonpos (hmid t ⟨ht1, ht2⟩)
      · rw [ht2_eq]
        have hzero : φ x₂ - (lam * x₂ + mu) = 0 := by
          simp only [lam, mu]; field_simp [hdx_pos.ne']; ring
        simp [hzero]
      · have hdt_pos : 0 < t - x₁ := by linarith
        have ha_nonneg : 0 ≤ (t - x₂) / (t - x₁) := div_nonneg (sub_pos.mpr ht2).le hdt_pos.le
        have hb_nonneg : 0 ≤ (x₂ - x₁) / (t - x₁) := div_nonneg hdx_pos.le hdt_pos.le
        have hab : (t - x₂) / (t - x₁) + (x₂ - x₁) / (t - x₁) = 1 := by
          field_simp [hdt_pos.ne']; ring
        have hcomb : ((t - x₂) / (t - x₁)) • x₁ + ((x₂ - x₁) / (t - x₁)) • t = x₂ := by
          simp only [smul_eq_mul]; field_simp [hdt_pos.ne']; ring
        have hc := hconv.2 (mem_univ x₁) (mem_univ t) ha_nonneg hb_nonneg hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
        have hmul := mul_le_mul_of_nonneg_left hc hdt_pos.le
        have hmul_eq :
            (t - x₁) * (((t - x₂) / (t - x₁)) * φ x₁ + ((x₂ - x₁) / (t - x₁)) * φ t) =
              (t - x₂) * φ x₁ + (x₂ - x₁) * φ t := by
          field_simp [hdt_pos.ne']
        rw [hmul_eq] at hmul
        have hdiff_nonneg : 0 ≤ φ t - (lam * t + mu) := by nlinarith
        exact mul_nonneg hdiff_nonneg (hgt2 t ht2)
  have heq_fun : (fun t ↦ (φ t - (lam * t + mu)) * h t) =
      fun t ↦ φ t * h t - (lam * (t * h t) + mu * h t) := by
    ext t; ring
  have hint_nonneg : 0 ≤ ∫ t, (φ t - (lam * t + mu)) * h t := integral_nonneg hpt
  have hInt_lin : Integrable (fun t ↦ lam * (t * h t) + mu * h t) :=
    (hInt1.const_mul lam).fun_add (hInt0.const_mul mu)
  rw [heq_fun, integral_sub hIntφ hInt_lin,
    integral_add (hInt1.const_mul lam) (hInt0.const_mul mu),
    integral_const_mul, integral_const_mul, hz1, hz0] at hint_nonneg
  linarith

/-- **Single-crossing positivity** (Lemma `lm:simple-crossings` in Melbourne–Roşu–Tang–Tkocz):
if `h : ℝ → ℝ` has `∫ t in Set.Ioi 0, h t = 0`, weak sign-change pattern `(0-, 0+)` with one node
(`Real.HasWeakSignChangesOnIoi h 1 (-1)`), and is not almost everywhere zero on `(0, ∞)`, then
`0 < ∫ t in Set.Ioi 0, h t * t`. -/
theorem integral_mul_pos_of_single_weakSignChange {h : ℝ → ℝ}
    (hInt0 : IntegrableOn h (Ioi 0))
    (hInt1 : IntegrableOn (fun t ↦ h t * t) (Ioi 0))
    (hz0 : ∫ t in Ioi 0, h t = 0)
    (hh : HasWeakSignChangesOnIoi h 1 (-1))
    (hne : ¬ (h =ᵐ[volume.restrict (Ioi 0)] 0)) :
    0 < ∫ t in Ioi 0, h t * t := by
  obtain ⟨x, _, _, _, hsign⟩ := hh
  let x₀ : ℝ := x 0
  have hle_left : ∀ t ∈ Ioo 0 x₀, h t ≤ 0 := fun t ht ↦ by
    have h0 := hsign 0 t (by simpa [x₀] using ht)
    norm_num at h0
    exact h0
  have hge_right : ∀ t ∈ Ioi x₀, 0 ≤ h t := fun t ht ↦ by
    have ht' : t ∈ signChangeInterval 1 x (Fin.last 1) := by
      rw [signChangeInterval_succ_last]
      simpa [x₀, Fin.last] using ht
    have h1 := hsign (Fin.last 1) t ht'
    norm_num [Fin.last] at h1
    exact h1
  let g : ℝ → ℝ := fun t ↦ h t * (t - x₀)
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t (ht : 0 < t) ↦ ?_
    rcases lt_trichotomy t x₀ with hlt | rfl | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (hle_left t ⟨ht, hlt⟩) (sub_nonpos.mpr hlt.le)
    · simp [g]
    · exact mul_nonneg (hge_right t hgt) (sub_nonneg.mpr hgt.le)
  have hg_eq : g = fun t ↦ h t * t - x₀ * h t := by ext t; simp [g]; ring
  have hg_int : IntegrableOn g (Ioi 0) := by
    rw [hg_eq]
    exact hInt1.sub (hInt0.const_mul x₀)
  have hg_integral : ∫ t in Ioi 0, g t = ∫ t in Ioi 0, h t * t := by
    rw [hg_eq, integral_sub hInt1 (hInt0.const_mul x₀), integral_const_mul, hz0, mul_zero, sub_zero]
  have hg_pos : 0 < ∫ t in Ioi 0, g t := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hg_nonneg) (fun heq ↦ ?_)
    have hg_zero : g =ᵐ[volume.restrict (Ioi 0)] (0 : ℝ → ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp heq.symm
    have hx₀_null : ∀ᵐ t ∂volume.restrict (Ioi 0), t ≠ x₀ := by
      rw [ae_iff]
      have hle : (volume.restrict (Ioi (0 : ℝ))) {x₀} ≤ volume ({x₀} : Set ℝ) :=
        Measure.restrict_le_self {x₀}
      rw [volume_singleton] at hle
      simp [nonpos_iff_eq_zero.mp hle]
    have hh_zero : h =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [hg_zero, hx₀_null] with t hgt hne_x
      simp only [Pi.zero_apply, g] at hgt ⊢
      exact (mul_eq_zero.mp hgt).resolve_right (sub_ne_zero.mpr hne_x)
    exact hne hh_zero
  rwa [hg_integral] at hg_pos

/-- Opposite-sign single-crossing negativity: if `h : ℝ → ℝ` has `∫ t in Set.Ioi 0, h t = 0`,
weak sign-change pattern `(0+, 0-)` with one node (`Real.HasWeakSignChangesOnIoi h 1 1`), and
is not almost everywhere zero on `(0, ∞)`, then `∫ t in Set.Ioi 0, h t * t < 0`. -/
theorem integral_mul_neg_of_single_weakSignChange {h : ℝ → ℝ}
    (hInt0 : IntegrableOn h (Ioi 0))
    (hInt1 : IntegrableOn (fun t ↦ h t * t) (Ioi 0))
    (hz0 : ∫ t in Ioi 0, h t = 0)
    (hh : HasWeakSignChangesOnIoi h 1 1)
    (hne : ¬ (h =ᵐ[volume.restrict (Ioi 0)] 0)) :
    ∫ t in Ioi 0, h t * t < 0 := by
  have hneg : ¬ (-h =ᵐ[volume.restrict (Ioi 0)] 0) := fun h0 ↦
    hne (h0.mono fun _ ht ↦ neg_eq_zero.mp ht)
  have hpos := integral_mul_pos_of_single_weakSignChange hInt0.neg
    (by simpa [neg_mul] using hInt1.neg) (by simp [integral_neg, hz0]) hh.neg hneg
  rw [show (∫ t in Ioi 0, (-h) t * t) = -(∫ t in Ioi 0, h t * t) by
    simp [neg_mul, integral_neg]] at hpos
  linarith

/-- Two-crossing contrapositive: if `h : ℝ → ℝ` has `∫ t in Set.Ioi 0, h t = 0` and
`∫ t in Set.Ioi 0, h t * t = 0`, and is not almost everywhere zero on `(0, ∞)`, then `h` cannot
have `k ≤ 1` weak sign changes on `(0, ∞)` for any initial sign `s₀`. -/
theorem not_hasWeakSignChangesOnIoi_le_one_of_integral_eq_zero {h : ℝ → ℝ}
    (hInt0 : IntegrableOn h (Ioi 0))
    (hInt1 : IntegrableOn (fun t ↦ h t * t) (Ioi 0))
    (hz0 : ∫ t in Ioi 0, h t = 0)
    (hz1 : ∫ t in Ioi 0, h t * t = 0)
    (hne : ¬ (h =ᵐ[volume.restrict (Ioi 0)] 0))
    {k : ℕ} (hk : k ≤ 1) (s₀ : ℝ) :
    ¬ HasWeakSignChangesOnIoi h k s₀ := by
  intro hh
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · obtain ⟨x, hs₀, _, _, hsign⟩ := hh
    have hae : ∀ᵐ t ∂volume.restrict (Ioi 0), t ∈ Ioi (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    rcases hs₀ with rfl | rfl
    · have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] h := hae.mono fun t ht ↦ by
        have h0 := hsign 0 t (by simpa using ht)
        simpa using h0
      exact hne ((integral_eq_zero_iff_of_nonneg_ae hnonneg hInt0).mp hz0)
    · have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (-h) := hae.mono fun t ht ↦ by
        have h0 := hsign 0 t (by simpa using ht)
        simpa using h0
      have hzero : -h =ᵐ[volume.restrict (Ioi 0)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg hInt0.neg).mp
          (by simp [integral_neg, hz0])
      exact hne (hzero.mono fun _ ht ↦ neg_eq_zero.mp ht)
  · rcases hh with ⟨x, hs₀, hx_mono, hx_pos, hsign⟩
    rcases hs₀ with rfl | rfl
    · have hlt := integral_mul_neg_of_single_weakSignChange hInt0 hInt1 hz0
        ⟨x, Or.inl rfl, hx_mono, hx_pos, hsign⟩ hne
      linarith
    · have hgt := integral_mul_pos_of_single_weakSignChange hInt0 hInt1 hz0
        ⟨x, Or.inr rfl, hx_mono, hx_pos, hsign⟩ hne
      linarith

end CrossingIntegrals

/-! ### Generalized Vandermonde determinants and power-polynomial sign patterns -/

section PowerPolynomialSignPatterns

/-- **Generalized power-Vandermonde determinant positivity**: for strictly increasing positive reals
$0 < u_0 < \dots < u_{n-1}$ and strictly increasing real exponents $b_0 < \dots < b_{n-1}$, the
matrix $(u_i^{b_j})_{i,j}$ has strictly positive determinant. -/
theorem det_rpow_pos {n : ℕ} {u b : Fin n → ℝ} (hu_mono : StrictMono u)
    (hu_pos : ∀ i, 0 < u i) (hb_mono : StrictMono b) :
    0 < (Matrix.of fun i j ↦ u i ^ b j).det := by
  have hlog : StrictMono (fun i ↦ Real.log (u i)) := fun i j hij ↦
    Real.log_lt_log (hu_pos i) (hu_mono hij)
  have hmat : (Matrix.of fun i j ↦ u i ^ b j) =
      Matrix.of fun i j ↦ Real.exp (Real.log (u i) * b j) := by
    ext i j
    exact Real.rpow_def_of_pos (hu_pos i) (b j)
  rw [hmat]
  exact PaperLib.Real.det_exp_mul_pos hlog hb_mono

private theorem strictMono_fin3 {a₀ a₁ a₂ : ℝ} (h01 : a₀ < a₁) (h12 : a₁ < a₂) :
    StrictMono ![a₀, a₁, a₂] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private theorem strictMono_fin4 {a₀ a₁ a₂ a₃ : ℝ}
    (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    StrictMono ![a₀, a₁, a₂, a₃] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private def insertNode (j : Fin 4) (t : ℝ) (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  @Fin.insertNth 3 (fun _ ↦ ℝ) j t x

private theorem insertNode_self (j : Fin 4) (t : ℝ) (x : Fin 3 → ℝ) :
    insertNode j t x j = t :=
  @Fin.insertNth_apply_same 3 (fun _ ↦ ℝ) j t x

private theorem insertNode_succAbove (j : Fin 4) (t : ℝ) (x : Fin 3 → ℝ) (r : Fin 3) :
    insertNode j t x (j.succAbove r) = x r :=
  @Fin.insertNth_apply_succAbove 3 (fun _ ↦ ℝ) j t x r

private theorem strictMono_insertNode_signChangeInterval {x : Fin 3 → ℝ}
    (hx_mono : StrictMono x) (hx_pos : ∀ i, 0 < x i) (j : Fin 4) {t : ℝ}
    (ht : t ∈ signChangeInterval 3 x j) :
    StrictMono (insertNode j t x) ∧ ∀ i, 0 < insertNode j t x i := by
  have h01 : x 0 < x 1 := hx_mono (by decide)
  have h12 : x 1 < x 2 := hx_mono (by decide)
  fin_cases j
  · have hj0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    rw [hj0, signChangeInterval_succ_zero, mem_Ioo] at ht
    have hvec : insertNode 0 t x = ![t, x 0, x 1, x 2] := by
      ext i; fin_cases i <;> rfl
    rw [hj0, hvec]
    refine ⟨strictMono_fin4 ht.2 h01 h12, fun a ↦ ?_⟩
    fin_cases a <;> simp <;> linarith [hx_pos 0, hx_pos 1, hx_pos 2, ht.1]
  · have hj1 : (⟨1, by omega⟩ : Fin 4) = (0 : Fin 2).succ.castSucc := rfl
    rw [hj1, signChangeInterval_succ_succ_castSucc] at ht
    simp only [mem_Ioo, Fin.castSucc_zero, Fin.succ_zero_eq_one] at ht
    have hvec : insertNode (0 : Fin 2).succ.castSucc t x = ![x 0, t, x 1, x 2] := by
      ext i; fin_cases i <;> rfl
    rw [hj1, hvec]
    refine ⟨strictMono_fin4 ht.1 ht.2 h12, fun a ↦ ?_⟩
    fin_cases a <;> simp <;> linarith [hx_pos 0, hx_pos 1, hx_pos 2, ht.1]
  · have hj2 : (⟨2, by omega⟩ : Fin 4) = (1 : Fin 2).succ.castSucc := rfl
    rw [hj2, signChangeInterval_succ_succ_castSucc] at ht
    simp only [mem_Ioo, Fin.castSucc_one, Fin.succ_one_eq_two] at ht
    have hvec : insertNode (1 : Fin 2).succ.castSucc t x = ![x 0, x 1, t, x 2] := by
      ext i; fin_cases i <;> rfl
    rw [hj2, hvec]
    refine ⟨strictMono_fin4 h01 ht.1 ht.2, fun a ↦ ?_⟩
    fin_cases a <;> simp <;> linarith [hx_pos 0, hx_pos 1, hx_pos 2, ht.1]
  · have hj3 : (⟨3, by omega⟩ : Fin 4) = Fin.last 3 := rfl
    rw [hj3, signChangeInterval_succ_last, mem_Ioi] at ht
    have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [hlast] at ht
    have hvec : insertNode (Fin.last 3) t x = ![x 0, x 1, x 2, t] := by
      ext i; fin_cases i <;> rfl
    rw [hj3, hvec]
    refine ⟨strictMono_fin4 h01 h12 ht, fun a ↦ ?_⟩
    fin_cases a <;> simp <;> linarith [hx_pos 0, hx_pos 1, hx_pos 2, ht]

private theorem det_perm_cols_rpow_pos {u : Fin 4 → ℝ} (hu_mono : StrictMono u)
    (hu_pos : ∀ i, 0 < u i) (expVec : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4))
    (hσ_mono : StrictMono (fun k ↦ expVec (σ k))) :
    0 < (Equiv.Perm.sign σ : ℝ) * (Matrix.of fun i k ↦ u i ^ expVec k).det := by
  let N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k ↦ u i ^ expVec k
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k ↦ u i ^ expVec (σ k)
  have hP_pos : 0 < P.det := det_rpow_pos hu_mono hu_pos hσ_mono
  have hPt : Pᵀ = (Nᵀ).submatrix σ id := by
    ext k i; simp [P, N]
  have hP_eq : P.det = (Equiv.Perm.sign σ : ℝ) * N.det := by
    rw [← Matrix.det_transpose P, hPt, Matrix.det_permute σ (Nᵀ), Matrix.det_transpose]
  calc
    (0 : ℝ) < P.det := hP_pos
    _ = (Equiv.Perm.sign σ : ℝ) * N.det := hP_eq

private theorem det_insertNode_eq {x : Fin 3 → ℝ} {α β γ p q : ℝ}
    (hzero : ∀ i : Fin 3, x i ^ p - (α + β * x i + γ * x i ^ q) = 0)
    (j : Fin 4) (t : ℝ) :
    (Matrix.of fun i k ↦ insertNode j t x i ^ (![p, 0, 1, q] k)).det =
      (-1 : ℝ) ^ j.val * (t ^ p - (α + β * t + γ * t ^ q)) *
        (Matrix.of fun i (s : Fin 3) ↦ x i ^ ((![0, 1, q] : Fin 3 → ℝ) s)).det := by
  let u : Fin 4 → ℝ := insertNode j t x
  let expVec : Fin 4 → ℝ := ![p, 0, 1, q]
  let b₃ : Fin 3 → ℝ := ![0, 1, q]
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i s ↦ x i ^ b₃ s
  let N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k ↦ u i ^ expVec k
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![-α, 1, 0, 0], ![-β, 0, 1, 0], ![-γ, 0, 0, 1]]
  have hU_det : U.det = 1 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, U]
  have hNU_det : (N * U).det = N.det := by
    rw [Matrix.det_mul, hU_det, mul_one]
  have hexp0 : expVec 0 = p := rfl
  have hexp1 : expVec 1 = 0 := rfl
  have hexp2 : expVec 2 = 1 := rfl
  have hexp3 : expVec 3 = q := rfl
  let g : ℝ → ℝ := fun s ↦ s ^ p - (α + β * s + γ * s ^ q)
  have hNU_col0 : ∀ i : Fin 4, (N * U) i 0 = g (u i) := fun i ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    have hU0 : U 0 0 = 1 := rfl
    have hU1 : U 1 0 = -α := rfl
    have hU2 : U 2 0 = -β := rfl
    have hU3 : U 3 0 = -γ := rfl
    simp only [N, Matrix.of_apply, hexp0, hexp1, hexp2, hexp3,
      Real.rpow_zero, Real.rpow_one, hU0, hU1, hU2, hU3, g]
    ring
  have hNU_col_succ : ∀ r s : Fin 3, (N * U) (j.succAbove r) s.succ = M₃ r s := by
    intro r s
    have hu_eq : u (j.succAbove r) = x r := insertNode_succAbove j t x r
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases s
    · have hU0 : U 0 1 = 0 := rfl
      have hU1 : U 1 1 = 1 := rfl
      have hU2 : U 2 1 = 0 := rfl
      have hU3 : U 3 1 = 0 := rfl
      have hb0 : b₃ 0 = 0 := rfl
      simp [N, M₃, hexp1, hb0, hU0, hU1, hU2, hU3]
    · have hU0 : U 0 2 = 0 := rfl
      have hU1 : U 1 2 = 0 := rfl
      have hU2 : U 2 2 = 1 := rfl
      have hU3 : U 3 2 = 0 := rfl
      have hb1 : b₃ 1 = 1 := rfl
      simp [N, M₃, hexp2, hb1, hU0, hU1, hU2, hU3, hu_eq]
    · have hU0 : U 0 3 = 0 := rfl
      have hU1 : U 1 3 = 0 := rfl
      have hU2 : U 2 3 = 0 := rfl
      have hU3 : U 3 3 = 1 := rfl
      have hb2 : b₃ 2 = q := rfl
      simp [N, M₃, hexp3, hb2, hU0, hU1, hU2, hU3, hu_eq]
  rw [← hNU_det, ← Matrix.det_transpose (N * U), Matrix.det_succ_row ((N * U)ᵀ) 0]
  refine (Finset.sum_eq_single j ?_ ?_).trans ?_
  · intro i _ hij
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
    have hcol : (N * U)ᵀ 0 (j.succAbove r) = 0 := by
      rw [Matrix.transpose_apply, hNU_col0]
      simpa [u, insertNode_succAbove, g] using hzero r
    rw [hcol, mul_zero, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj
  · have h0j : (N * U)ᵀ 0 j = g t := by
      rw [Matrix.transpose_apply, hNU_col0]
      simp [u, insertNode_self]
    have hsub : (((N * U)ᵀ).submatrix (0 : Fin 4).succAbove j.succAbove) = M₃ᵀ := by
      ext s r
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Fin.succAbove_zero,
        hNU_col_succ]
    rw [h0j, hsub, Matrix.det_transpose]
    simp only [Fin.val_zero, zero_add, g, M₃, b₃, mul_assoc]

/-- **Three-node power-polynomial interpolation and sign pattern** (Lemma `lm:power-functions` in
Melbourne–Roşu–Tang–Tkocz): given `q > 2`, `p ∉ {0, 1, q}`, and strictly increasing positive nodes
$0 < x_0 < x_1 < x_2$, there exist unique $\alpha, \beta, \gamma \in \mathbb{R}$ such that
$g(t) = t^p - (\alpha + \beta t + \gamma t^q)$ vanishes at $x_0, x_1, x_2$. Moreover, on
$(0, \infty)$, $g$ has strict sign changes at $x_0, x_1, x_2$ with pattern:
- $(+, -, +, -)$, i.e., `Real.HasSignChangesAtOnIoi g 3 x 1`, when $p < 0$ or $1 < p < q$;
- $(-, +, -, +)$, i.e., `Real.HasSignChangesAtOnIoi g 3 x (-1)`, when $0 < p < 1$ or $q < p$. -/
theorem exists_power_poly_signChanges {p q : ℝ} (hq : 2 < q)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hpq : p ≠ q)
    {x : Fin 3 → ℝ} (hx_mono : StrictMono x) (hx_pos : ∀ i, 0 < x i) :
    ∃ α β γ : ℝ,
      (∀ i : Fin 3, x i ^ p - (α + β * x i + γ * x i ^ q) = 0) ∧
      (∀ α' β' γ' : ℝ,
        (∀ i : Fin 3, x i ^ p - (α' + β' * x i + γ' * x i ^ q) = 0) →
        α' = α ∧ β' = β ∧ γ' = γ) ∧
      ((p < 0 ∨ (1 < p ∧ p < q)) →
        HasSignChangesAtOnIoi (fun t ↦ t ^ p - (α + β * t + γ * t ^ q)) 3 x 1) ∧
      (((0 < p ∧ p < 1) ∨ q < p) →
        HasSignChangesAtOnIoi (fun t ↦ t ^ p - (α + β * t + γ * t ^ q)) 3 x (-1)) := by
  let b₃ : Fin 3 → ℝ := ![0, 1, q]
  have hb₃_mono : StrictMono b₃ := strictMono_fin3 zero_lt_one (by linarith)
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ x i ^ b₃ j
  have hM₃_pos : 0 < M₃.det := det_rpow_pos hx_mono hx_pos hb₃_mono
  have hM₃_unit : IsUnit M₃.det := hM₃_pos.ne'.isUnit
  have hM₃_eq : (Matrix.of fun i (s : Fin 3) ↦ x i ^ ((![0, 1, q] : Fin 3 → ℝ) s)).det =
      M₃.det := rfl
  let rhs : Fin 3 → ℝ := fun i ↦ x i ^ p
  let c : Fin 3 → ℝ := M₃⁻¹ *ᵥ rhs
  let α : ℝ := c 0
  let β : ℝ := c 1
  let γ : ℝ := c 2
  have hc_vec : c = ![α, β, γ] := by
    ext i; fin_cases i <;> rfl
  have hmulVec_eq : ∀ a₀ a₁ a₂ : ℝ, ∀ i : Fin 3,
      (M₃ *ᵥ ![a₀, a₁, a₂]) i = a₀ + a₁ * x i + a₂ * x i ^ q := fun a₀ a₁ a₂ i ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hb0 : b₃ 0 = 0 := rfl
    have hb1 : b₃ 1 = 1 := rfl
    have hb2 : b₃ 2 = q := rfl
    have hv0 : (![a₀, a₁, a₂] : Fin 3 → ℝ) 0 = a₀ := rfl
    have hv1 : (![a₀, a₁, a₂] : Fin 3 → ℝ) 1 = a₁ := rfl
    have hv2 : (![a₀, a₁, a₂] : Fin 3 → ℝ) 2 = a₂ := rfl
    simp only [M₃, Matrix.of_apply, hb0, hb1, hb2, hv0, hv1, hv2, Real.rpow_zero, Real.rpow_one]
    ring
  have hsol : M₃ *ᵥ c = rhs := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₃ hM₃_unit, Matrix.one_mulVec]
  have hzero : ∀ i : Fin 3, x i ^ p - (α + β * x i + γ * x i ^ q) = 0 := fun i ↦ by
    have hi := congr_fun hsol i
    rw [hc_vec, hmulVec_eq] at hi
    simp only [rhs] at hi
    linarith
  have huniq : ∀ α' β' γ' : ℝ,
      (∀ i : Fin 3, x i ^ p - (α' + β' * x i + γ' * x i ^ q) = 0) →
      α' = α ∧ β' = β ∧ γ' = γ := by
    intro α' β' γ' hz'
    have hsol' : M₃ *ᵥ ![α', β', γ'] = rhs := by
      ext i
      rw [hmulVec_eq]
      exact (eq_of_sub_eq_zero (hz' i)).symm
    have hceq : ![α', β', γ'] = c := by
      calc
        ![α', β', γ'] = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![α', β', γ'] :=
          (Matrix.one_mulVec _).symm
        _ = (M₃⁻¹ * M₃) *ᵥ ![α', β', γ'] := by rw [Matrix.nonsing_inv_mul M₃ hM₃_unit]
        _ = M₃⁻¹ *ᵥ (M₃ *ᵥ ![α', β', γ']) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = c := by rw [hsol']
    rw [hc_vec] at hceq
    exact ⟨congr_fun hceq 0, congr_fun hceq 1, congr_fun hceq 2⟩
  let expVec : Fin 4 → ℝ := ![p, 0, 1, q]
  have hpos_pat : (p < 0 ∨ (1 < p ∧ p < q)) →
      HasSignChangesAtOnIoi (fun t ↦ t ^ p - (α + β * t + γ * t ^ q)) 3 x 1 := by
    rintro (hp_lt0 | ⟨hp_gt1, hp_ltq⟩)
    · refine ⟨Or.inl rfl, hx_mono, hx_pos, fun j t ht ↦ ?_⟩
      obtain ⟨hu_mono, hu_pos⟩ := strictMono_insertNode_signChangeInterval hx_mono hx_pos j ht
      have hb_mono : StrictMono expVec := strictMono_fin4 hp_lt0 zero_lt_one (by linarith)
      have hpos := det_perm_cols_rpow_pos hu_mono hu_pos expVec 1 (by simpa using hb_mono)
      rw [det_insertNode_eq hzero j t, hM₃_eq] at hpos
      simp only [map_one, Units.val_one, Int.cast_one, one_mul, mul_one] at hpos ⊢
      exact pos_of_mul_pos_left hpos hM₃_pos.le
    · refine ⟨Or.inl rfl, hx_mono, hx_pos, fun j t ht ↦ ?_⟩
      obtain ⟨hu_mono, hu_pos⟩ := strictMono_insertNode_signChangeInterval hx_mono hx_pos j ht
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
      have hb_mono : StrictMono (fun k ↦ expVec (σ k)) := by
        have hvec : (fun k ↦ expVec (σ k)) = ![0, 1, p, q] := by
          ext k; fin_cases k <;> rfl
        rw [hvec]
        exact strictMono_fin4 zero_lt_one hp_gt1 hp_ltq
      have hpos := det_perm_cols_rpow_pos hu_mono hu_pos expVec σ hb_mono
      have hsign : (Equiv.Perm.sign σ : ℝ) = 1 := by
        simp [σ]
      rw [det_insertNode_eq hzero j t, hM₃_eq, hsign, one_mul] at hpos
      simp only [mul_one]
      exact pos_of_mul_pos_left hpos hM₃_pos.le
  have hneg_pat : ((0 < p ∧ p < 1) ∨ q < p) →
      HasSignChangesAtOnIoi (fun t ↦ t ^ p - (α + β * t + γ * t ^ q)) 3 x (-1) := by
    rintro (⟨hp_gt0, hp_lt1⟩ | hp_gtq)
    · refine ⟨Or.inr rfl, hx_mono, hx_pos, fun j t ht ↦ ?_⟩
      obtain ⟨hu_mono, hu_pos⟩ := strictMono_insertNode_signChangeInterval hx_mono hx_pos j ht
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
      have hb_mono : StrictMono (fun k ↦ expVec (σ k)) := by
        have hvec : (fun k ↦ expVec (σ k)) = ![0, p, 1, q] := by
          ext k; fin_cases k <;> rfl
        rw [hvec]
        exact strictMono_fin4 hp_gt0 hp_lt1 (by linarith)
      have hpos := det_perm_cols_rpow_pos hu_mono hu_pos expVec σ hb_mono
      have hsign : (Equiv.Perm.sign σ : ℝ) = -1 := by
        simp [σ]
      rw [det_insertNode_eq hzero j t, hM₃_eq, hsign] at hpos
      have hlt : ((-1 : ℝ) ^ j.val * (-1)) * (t ^ p - (α + β * t + γ * t ^ q)) * M₃.det > 0 := by
        convert hpos using 1; ring
      exact pos_of_mul_pos_left hlt hM₃_pos.le
    · refine ⟨Or.inr rfl, hx_mono, hx_pos, fun j t ht ↦ ?_⟩
      obtain ⟨hu_mono, hu_pos⟩ := strictMono_insertNode_signChangeInterval hx_mono hx_pos j ht
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
      have hb_mono : StrictMono (fun k ↦ expVec (σ k)) := by
        have hvec : (fun k ↦ expVec (σ k)) = ![0, 1, q, p] := by
          ext k; fin_cases k <;> rfl
        rw [hvec]
        exact strictMono_fin4 zero_lt_one (by linarith) hp_gtq
      have hpos := det_perm_cols_rpow_pos hu_mono hu_pos expVec σ hb_mono
      have hsign : (Equiv.Perm.sign σ : ℝ) = -1 := by
        simp [σ]
      rw [det_insertNode_eq hzero j t, hM₃_eq, hsign] at hpos
      have hlt : ((-1 : ℝ) ^ j.val * (-1)) * (t ^ p - (α + β * t + γ * t ^ q)) * M₃.det > 0 := by
        convert hpos using 1; ring
      exact pos_of_mul_pos_left hlt hM₃_pos.le
  have htrich : HasSignChangesAtOnIoi (fun t ↦ t ^ p - (α + β * t + γ * t ^ q)) 3 x
      (if p < 0 ∨ (1 < p ∧ p < q) then 1 else -1) := by
    classical
    split_ifs with hcase
    · exact hpos_pat hcase
    · refine hneg_pat ?_
      rcases lt_trichotomy p 0 with hp_lt0 | rfl | hp_gt0
      · exact absurd (Or.inl hp_lt0) hcase
      · exact absurd rfl hp0
      · rcases lt_trichotomy p 1 with hp_lt1 | rfl | hp_gt1
        · exact Or.inl ⟨hp_gt0, hp_lt1⟩
        · exact absurd rfl hp1
        · rcases lt_trichotomy p q with hp_ltq | rfl | hp_gtq
          · exact absurd (Or.inr ⟨hp_gt1, hp_ltq⟩) hcase
          · exact absurd rfl hpq
          · exact Or.inr hp_gtq
  refine ⟨α, β, γ, hzero, huniq, fun h ↦ ?_, fun h ↦ ?_⟩
  · classical
    split_ifs at htrich
    exact htrich
  · classical
    have hnot : ¬ (p < 0 ∨ (1 < p ∧ p < q)) := by
      rcases h with ⟨_, _⟩ | _ <;> rintro (h' | ⟨_, _⟩) <;> linarith
    split_ifs at htrich
    exact htrich

/-- **Three-crossing power-moment comparison** (`(+, -, +, -)` pattern): if `h : ℝ → ℝ` has
vanishing `0`-th, `1`-st, and `q`-th moments on `(0, ∞)` with `q > 2`, `p ∉ {0, 1, q}`, and
`Real.HasWeakSignChangesAtOnIoi h 3 x 1`, then:
- `0 ≤ ∫ t in Set.Ioi 0, t ^ p * h t` when `p < 0` or `1 < p < q`;
- `∫ t in Set.Ioi 0, t ^ p * h t ≤ 0` when `0 < p < 1` or `q < p`. -/
theorem integral_rpow_sub_nonneg_of_three_signChanges {h : ℝ → ℝ} {p q : ℝ}
    {x : Fin 3 → ℝ} (hq : 2 < q) (hp : p ∉ ({0, 1, q} : Set ℝ))
    (hh : HasWeakSignChangesAtOnIoi h 3 x 1)
    (hInt0 : IntegrableOn h (Ioi 0))
    (hInt1 : IntegrableOn (fun t ↦ t * h t) (Ioi 0))
    (hIntq : IntegrableOn (fun t ↦ t ^ q * h t) (Ioi 0))
    (hIntp : IntegrableOn (fun t ↦ t ^ p * h t) (Ioi 0))
    (hz0 : ∫ t in Ioi 0, h t = 0)
    (hz1 : ∫ t in Ioi 0, t * h t = 0)
    (hzq : ∫ t in Ioi 0, t ^ q * h t = 0) :
    ((p < 0 ∨ (1 < p ∧ p < q)) → 0 ≤ ∫ t in Ioi 0, t ^ p * h t) ∧
      (((0 < p ∧ p < 1) ∨ q < p) → ∫ t in Ioi 0, t ^ p * h t ≤ 0) := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hp
  rcases hp with ⟨hp0, hp1, hpq⟩
  obtain ⟨α, β, γ, _, _, hpat_pos, hpat_neg⟩ :=
    exists_power_poly_signChanges hq hp0 hp1 hpq hh.2.1 hh.2.2.1
  let g : ℝ → ℝ := fun t ↦ t ^ p - (α + β * t + γ * t ^ q)
  have hprod_eq : (fun t ↦ g t * h t) =
      fun t ↦ t ^ p * h t - (α * h t + (β * (t * h t) + γ * (t ^ q * h t))) := by
    ext t; simp [g]; ring
  have hInt_tail : IntegrableOn (fun t ↦ β * (t * h t) + γ * (t ^ q * h t)) (Ioi 0) :=
    (hInt1.const_mul β).fun_add (hIntq.const_mul γ)
  have hInt_sum : IntegrableOn (fun t ↦ α * h t + (β * (t * h t) + γ * (t ^ q * h t))) (Ioi 0) :=
    (hInt0.const_mul α).fun_add hInt_tail
  have hInt_gh : IntegrableOn (fun t ↦ g t * h t) (Ioi 0) := by
    rw [hprod_eq]
    exact hIntp.sub hInt_sum
  have hint_gh : ∫ t in Ioi 0, g t * h t = ∫ t in Ioi 0, t ^ p * h t := by
    rw [hprod_eq, integral_sub hIntp hInt_sum,
      integral_add (hInt0.const_mul α) hInt_tail,
      integral_add (hInt1.const_mul β) (hIntq.const_mul γ),
      integral_const_mul, integral_const_mul, integral_const_mul, hz0, hz1, hzq]
    ring
  refine ⟨fun hp_range ↦ ?_, fun hp_range ↦ ?_⟩
  · have hg_weak := (hpat_pos hp_range).hasWeakSignChangesAtOnIoi
    have hle := integral_mul_nonneg_of_hasWeakSignChangesAtOnIoi hInt_gh hg_weak hh rfl
    rwa [hint_gh] at hle
  · have hg_weak := (hpat_neg hp_range).hasWeakSignChangesAtOnIoi
    have hle := integral_mul_nonpos_of_hasWeakSignChangesAtOnIoi hInt_gh hg_weak hh rfl
    rwa [hint_gh] at hle

/-- **Three-crossing power-moment comparison** (`(-, +, -, +)` pattern): if `h : ℝ → ℝ` has
vanishing `0`-th, `1`-st, and `q`-th moments on `(0, ∞)` with `q > 2`, `p ∉ {0, 1, q}`, and
`Real.HasWeakSignChangesAtOnIoi h 3 x (-1)`, then:
- `0 ≤ ∫ t in Set.Ioi 0, t ^ p * h t` when `0 < p < 1` or `q < p`;
- `∫ t in Set.Ioi 0, t ^ p * h t ≤ 0` when `p < 0` or `1 < p < q`. -/
theorem integral_rpow_sub_nonpos_of_three_signChanges {h : ℝ → ℝ} {p q : ℝ}
    {x : Fin 3 → ℝ} (hq : 2 < q) (hp : p ∉ ({0, 1, q} : Set ℝ))
    (hh : HasWeakSignChangesAtOnIoi h 3 x (-1))
    (hInt0 : IntegrableOn h (Ioi 0))
    (hInt1 : IntegrableOn (fun t ↦ t * h t) (Ioi 0))
    (hIntq : IntegrableOn (fun t ↦ t ^ q * h t) (Ioi 0))
    (hIntp : IntegrableOn (fun t ↦ t ^ p * h t) (Ioi 0))
    (hz0 : ∫ t in Ioi 0, h t = 0)
    (hz1 : ∫ t in Ioi 0, t * h t = 0)
    (hzq : ∫ t in Ioi 0, t ^ q * h t = 0) :
    (((0 < p ∧ p < 1) ∨ q < p) → 0 ≤ ∫ t in Ioi 0, t ^ p * h t) ∧
      ((p < 0 ∨ (1 < p ∧ p < q)) → ∫ t in Ioi 0, t ^ p * h t ≤ 0) := by
  have hh_pos : HasWeakSignChangesAtOnIoi (-h) 3 x 1 := by
    simpa using hh.neg
  have hmain := integral_rpow_sub_nonneg_of_three_signChanges hq hp hh_pos
    hInt0.neg (by simpa [mul_neg] using hInt1.neg)
    (by simpa [mul_neg] using hIntq.neg) (by simpa [mul_neg] using hIntp.neg)
    (by simp [integral_neg, hz0]) (by simp [mul_neg, integral_neg, hz1])
    (by simp [mul_neg, integral_neg, hzq])
  refine ⟨fun hp_range ↦ ?_, fun hp_range ↦ ?_⟩
  · have hle := hmain.2 hp_range
    simpa [mul_neg, integral_neg] using hle
  · have hge := hmain.1 hp_range
    simpa [mul_neg, integral_neg] using hge

end PowerPolynomialSignPatterns

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and negative witness for half-line sign changes: $t \mapsto t - 1$ has one strict
sign change at $x_0 = 1$ with pattern $(-, +)$, and has zero weak sign changes with neither
sign pattern on $(0, \infty)$. -/
theorem signChanges_linear_witness :
    let f : ℝ → ℝ := fun t ↦ t - 1
    let x : Fin 1 → ℝ := ![1]
    HasSignChangesAtOnIoi f 1 x (-1) ∧
      HasSignChangesOnIoi f 1 (-1) ∧
      ¬ HasWeakSignChangesOnIoi f 0 1 ∧
      ¬ HasWeakSignChangesOnIoi f 0 (-1) := by
  intro f x
  have hstrict : HasSignChangesAtOnIoi f 1 x (-1) := by
    refine ⟨Or.inr rfl, fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
      fun i ↦ by fin_cases i; simp [x], fun j t ht ↦ ?_⟩
    fin_cases j
    · have hj0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
      rw [hj0]
      rw [hj0, signChangeInterval_succ_zero, mem_Ioo] at ht
      have hx0 : x 0 = 1 := rfl
      rw [hx0] at ht
      norm_num [f]
      linarith [ht.2]
    · have hj1 : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := rfl
      rw [hj1, signChangeInterval_succ_last, mem_Ioi] at ht
      have hx0 : x (Fin.last 0) = 1 := rfl
      rw [hj1]
      rw [hx0] at ht
      have hpow : (-1 : ℝ) ^ (Fin.last 1 : Fin 2).val * (-1) = 1 := by norm_num
      rw [hpow, one_mul]
      dsimp only [f]
      linarith
  refine ⟨hstrict, ⟨x, hstrict⟩, ?_, ?_⟩
  · rintro ⟨_, _, _, _, h0⟩
    have hmem : (1 / 2 : ℝ) ∈ signChangeInterval 0 (fun i : Fin 0 ↦ Fin.elim0 i) 0 := by
      simp
    have hval := h0 0 (1 / 2) hmem
    norm_num [f] at hval
  · rintro ⟨_, _, _, _, h0⟩
    have hmem : (2 : ℝ) ∈ signChangeInterval 0 (fun i : Fin 0 ↦ Fin.elim0 i) 0 := by
      simp
    have hval := h0 0 2 hmem
    norm_num [f] at hval

/-- Positive witness for whole-line two-node sign pattern: $t \mapsto (t + 1)(t - 1)$ satisfies
`Real.HasTwoSignChangesOnReal` with nodes $-1 < 1$. -/
theorem twoSignChangesOnReal_quadratic_witness :
    HasTwoSignChangesOnReal (fun t ↦ (t + 1) * (t - 1)) (-1) 1 := by
  refine ⟨by norm_num, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith [ht.2])
  · exact mul_nonneg (by linarith) (by linarith)

/-- Concrete algebraic witness for three-node power-polynomial sign pattern $(+, -, +, -)$:
for $p = 2$, $q = 3$, and nodes $x = (1, 2, 3)$,
$t^2 - (-1 + \frac{11}{6} t + \frac{1}{6} t^3) = -\frac{1}{6}(t - 1)(t - 2)(t - 3)$
has strict sign changes at $(1, 2, 3)$ with initial sign $+1$. -/
theorem power_poly_signChanges_pos_witness :
    let g : ℝ → ℝ := fun t ↦ t ^ (2 : ℝ) - (-1 + (11 / 6 : ℝ) * t + (1 / 6 : ℝ) * t ^ (3 : ℝ))
    let x : Fin 3 → ℝ := ![1, 2, 3]
    HasSignChangesAtOnIoi g 3 x 1 := by
  intro g x
  have hfac : ∀ t : ℝ, 0 < t → g t = -(1 / 6 : ℝ) * (t - 1) * (t - 2) * (t - 3) := by
    intro t _
    have h2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := Real.rpow_natCast t 2
    have h3 : t ^ (3 : ℝ) = t ^ (3 : ℕ) := Real.rpow_natCast t 3
    simp only [g, h2, h3]
    ring
  have hx0 : x 0 = 1 := rfl
  refine ⟨Or.inl rfl, strictMono_fin3 (by norm_num) (by norm_num),
    fun i ↦ by fin_cases i <;> norm_num [x], fun j t ht ↦ ?_⟩
  have ht_pos : 0 < t :=
    signChangeInterval_subset_Ioi (fun i ↦ by fin_cases i <;> norm_num [x]) j ht
  rw [hfac t ht_pos]
  fin_cases j
  · have hj0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    rw [hj0, signChangeInterval_succ_zero, mem_Ioo, hx0] at ht
    have hpow : (-1 : ℝ) ^ (⟨0, by omega⟩ : Fin 4).val * 1 = 1 := by norm_num
    rw [hpow, one_mul]
    have h12 : 0 < (t - 1) * (t - 2) :=
      mul_pos_of_neg_of_neg (by linarith [ht.2]) (by linarith [ht.2])
    have h123 : (t - 1) * (t - 2) * (t - 3) < 0 :=
      mul_neg_of_pos_of_neg h12 (by linarith [ht.2])
    nlinarith
  · have hj1 : (⟨1, by omega⟩ : Fin 4) = (0 : Fin 2).succ.castSucc := rfl
    rw [hj1, signChangeInterval_succ_succ_castSucc, mem_Ioo] at ht
    have ha : x (0 : Fin 2).castSucc = 1 := rfl
    have hb : x (0 : Fin 2).succ = 2 := rfl
    rw [ha, hb] at ht
    have hpow : (-1 : ℝ) ^ (⟨1, by omega⟩ : Fin 4).val * 1 = -1 := by norm_num
    rw [hpow]
    have h12 : (t - 1) * (t - 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith [ht.1]) (by linarith [ht.2])
    have h123 : 0 < (t - 1) * (t - 2) * (t - 3) :=
      mul_pos_of_neg_of_neg h12 (by linarith [ht.2])
    nlinarith
  · have hj2 : (⟨2, by omega⟩ : Fin 4) = (1 : Fin 2).succ.castSucc := rfl
    rw [hj2, signChangeInterval_succ_succ_castSucc, mem_Ioo] at ht
    have ha : x (1 : Fin 2).castSucc = 2 := rfl
    have hb : x (1 : Fin 2).succ = 3 := rfl
    rw [ha, hb] at ht
    have hpow : (-1 : ℝ) ^ (⟨2, by omega⟩ : Fin 4).val * 1 = 1 := by norm_num
    rw [hpow, one_mul]
    have h12 : 0 < (t - 1) * (t - 2) :=
      mul_pos (by linarith [ht.1]) (by linarith [ht.1])
    have h123 : (t - 1) * (t - 2) * (t - 3) < 0 :=
      mul_neg_of_pos_of_neg h12 (by linarith [ht.2])
    nlinarith
  · have hj3 : (⟨3, by omega⟩ : Fin 4) = Fin.last 3 := rfl
    rw [hj3, signChangeInterval_succ_last, mem_Ioi] at ht
    have hl : x (Fin.last 2) = 3 := rfl
    rw [hl] at ht
    have hpow : (-1 : ℝ) ^ (⟨3, by omega⟩ : Fin 4).val * 1 = -1 := by norm_num
    rw [hpow]
    have h12 : 0 < (t - 1) * (t - 2) := mul_pos (by linarith) (by linarith)
    have h123 : 0 < (t - 1) * (t - 2) * (t - 3) := mul_pos h12 (by linarith)
    nlinarith

/-- Concrete algebraic witness for three-node power-polynomial sign pattern $(-, +, -, +)$:
for $p = 4$, $q = 3$, and nodes $x = (1, 2, 3)$,
$t^4 - (11 - \frac{85}{6} t + \frac{25}{6} t^3) = (t - 1)(t - 2)(t - 3)(t + \frac{11}{6})$
has strict sign changes at $(1, 2, 3)$ with initial sign $-1$. -/
theorem power_poly_signChanges_neg_witness :
    let g : ℝ → ℝ := fun t ↦ t ^ (4 : ℝ) - (11 - (85 / 6 : ℝ) * t + (25 / 6 : ℝ) * t ^ (3 : ℝ))
    let x : Fin 3 → ℝ := ![1, 2, 3]
    HasSignChangesAtOnIoi g 3 x (-1) := by
  intro g x
  have hfac : ∀ t : ℝ, 0 < t →
      g t = (t - 1) * (t - 2) * (t - 3) * (t + 11 / 6) := by
    intro t _
    have h4 : t ^ (4 : ℝ) = t ^ (4 : ℕ) := Real.rpow_natCast t 4
    have h3 : t ^ (3 : ℝ) = t ^ (3 : ℕ) := Real.rpow_natCast t 3
    simp only [g, h4, h3]
    ring
  have hx0 : x 0 = 1 := rfl
  refine ⟨Or.inr rfl, strictMono_fin3 (by norm_num) (by norm_num),
    fun i ↦ by fin_cases i <;> norm_num [x], fun j t ht ↦ ?_⟩
  have ht_pos : 0 < t :=
    signChangeInterval_subset_Ioi (fun i ↦ by fin_cases i <;> norm_num [x]) j ht
  rw [hfac t ht_pos]
  have hlin : 0 < t + 11 / 6 := by linarith
  fin_cases j
  · have hj0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    rw [hj0, signChangeInterval_succ_zero, mem_Ioo, hx0] at ht
    have hpow : (-1 : ℝ) ^ (⟨0, by omega⟩ : Fin 4).val * (-1) = -1 := by norm_num
    rw [hpow]
    have h12 : 0 < (t - 1) * (t - 2) :=
      mul_pos_of_neg_of_neg (by linarith [ht.2]) (by linarith [ht.2])
    have h123 : (t - 1) * (t - 2) * (t - 3) < 0 :=
      mul_neg_of_pos_of_neg h12 (by linarith [ht.2])
    nlinarith [mul_neg_of_neg_of_pos h123 hlin]
  · have hj1 : (⟨1, by omega⟩ : Fin 4) = (0 : Fin 2).succ.castSucc := rfl
    rw [hj1, signChangeInterval_succ_succ_castSucc, mem_Ioo] at ht
    have ha : x (0 : Fin 2).castSucc = 1 := rfl
    have hb : x (0 : Fin 2).succ = 2 := rfl
    rw [ha, hb] at ht
    have hpow : (-1 : ℝ) ^ (⟨1, by omega⟩ : Fin 4).val * (-1) = 1 := by norm_num
    rw [hpow, one_mul]
    have h12 : (t - 1) * (t - 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith [ht.1]) (by linarith [ht.2])
    have h123 : 0 < (t - 1) * (t - 2) * (t - 3) :=
      mul_pos_of_neg_of_neg h12 (by linarith [ht.2])
    exact mul_pos h123 hlin
  · have hj2 : (⟨2, by omega⟩ : Fin 4) = (1 : Fin 2).succ.castSucc := rfl
    rw [hj2, signChangeInterval_succ_succ_castSucc, mem_Ioo] at ht
    have ha : x (1 : Fin 2).castSucc = 2 := rfl
    have hb : x (1 : Fin 2).succ = 3 := rfl
    rw [ha, hb] at ht
    have hpow : (-1 : ℝ) ^ (⟨2, by omega⟩ : Fin 4).val * (-1) = -1 := by norm_num
    rw [hpow]
    have h12 : 0 < (t - 1) * (t - 2) :=
      mul_pos (by linarith [ht.1]) (by linarith [ht.1])
    have h123 : (t - 1) * (t - 2) * (t - 3) < 0 :=
      mul_neg_of_pos_of_neg h12 (by linarith [ht.2])
    nlinarith [mul_neg_of_neg_of_pos h123 hlin]
  · have hj3 : (⟨3, by omega⟩ : Fin 4) = Fin.last 3 := rfl
    rw [hj3, signChangeInterval_succ_last, mem_Ioi] at ht
    have hl : x (Fin.last 2) = 3 := rfl
    rw [hl] at ht
    have hpow : (-1 : ℝ) ^ (⟨3, by omega⟩ : Fin 4).val * (-1) = 1 := by norm_num
    rw [hpow, one_mul]
    have h12 : 0 < (t - 1) * (t - 2) := mul_pos (by linarith) (by linarith)
    have h123 : 0 < (t - 1) * (t - 2) * (t - 3) := mul_pos h12 (by linarith)
    exact mul_pos h123 hlin

end Witnesses

end Real
