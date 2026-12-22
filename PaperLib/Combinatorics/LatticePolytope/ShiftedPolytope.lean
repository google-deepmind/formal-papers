module

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Positivity

/-!
# Shifted Rational Polytopes and One-Dimensional Obstructions

Theory of shifted (inhomogeneous) rational polyhedra
$P_s(A, b, c) = \{ x \in \mathbb{Q}^\kappa : A x \le s b + c \}$ following Mulmuley and
Kahle–Michałek: `ENat`-valued cardinalities, exact bridge to homogeneous `ehrCount`, 1D shifted
polytopes and rational intervals, asymptotic interval reduction trichotomy, step-size dichotomy,
generalized Kahle–Michałek jump-and-drop obstruction (no slope or growth hypotheses), slope-$\ge 1$
drop-only obstruction, 1D rational Ehrhart quasi-polynomiality and Ehrhart–Macdonald reciprocity,
and Vergne's rescaling theorem for linear growth.

## Main declarations

- General shifted polyhedra: `shiftedPolytope`, `shiftedLatticeSet`, `shiftedCountENat`,
  `shiftedCount`, `convex_shiftedPolytope`, `latticeSet_eq_shiftedLatticeSet_of_pos`,
  `ehrCount_eq_shiftedCount_of_isBounded`.
- 1D shifted polytopes & intervals: `shiftedPolytope1D`, `shiftedLatticeSet1D`,
  `shiftedCountENat1D`, `shiftedCount1D`, `shiftedPolytope1DEquiv`, `shiftedLatticeSet1DEquiv`,
  `ratIccLatticeSet`, `ratIccCount`, `ehrCount_ratIcc`.
- Asymptotic reduction & obstructions: `shiftedPolytope1D_trichotomy`,
  `exists_eventually_empty_or_Icc_of_finite`, `abs_ratIccCount_sub_length_le_one`,
  `abs_ratIccCount_sub_linear_le`, `exists_Icc_and_slope_eq_of_linear_growth`,
  `ratIccCount_shift_normalize`, `ratIccCount_step_dichotomy`,
  `not_eventually_shiftedCountENat1D_of_jump_and_drop`,
  `not_eventually_shiftedCountENat1D_of_slope_ge_one`.
- 1D rational Ehrhart theory & Vergne rescaling: `ratIooLatticeSet`, `ratIccQuasiPoly`, `intModFin`,
  `ratIccConstituent`, `isQuasiPolynomialOfPeriod_ratIccCount`, `neg_ratIccQuasiPoly_neg_eq_ratIoo`,
  `abs_ratIccQuasiPoly_neg_le`, `constituent_eval_eq_ratIccQuasiPoly`,
  `abs_constituent_eval_neg_le`, `ehrCount_unitInterval_nat`, `vergne_rescaling_linear`,
  `vergne_rescaling_period`, `vergne_rescaling_mul_den`.
- Witnesses: `shiftedWitness1D_eq_Icc`, `not_eventually_shiftedCountENat1D_ex`,
  `not_eventually_shiftedCountENat1D_slope_one_ex`, `vergne_rescaling_witness`.
-/

@[expose] public section

open scoped BigOperators Pointwise Polynomial

namespace LatticePolytope

private lemma encard_eq_natCast_iff {α : Type*} {s : Set α} {n : ℕ} :
    s.encard = (n : ENat) ↔ s.Finite ∧ s.ncard = n :=
  ⟨fun h ↦ ⟨Set.encard_ne_top_iff.mp (h ▸ ENat.natCast_ne_top n),
      by rw [Set.ncard_def, h, ENat.toNat_natCast]⟩,
   fun ⟨hfin, hn⟩ ↦ by rw [← hn, hfin.encard_eq_coe]; rfl⟩

private lemma rat_le_of_ceil_toNat_le (q : ℚ) {s : ℕ} (h : ⌈q⌉.toNat ≤ s) : q ≤ (s : ℚ) :=
  (Int.le_ceil q).trans <| by exact_mod_cast (Int.self_le_toNat _).trans (Int.ofNat_le.mpr h)

private lemma mul_gt_of_ceil_toNat (a : ℚ) {b : ℚ} (hb : 0 < b) {s : ℕ}
    (h : ⌈a / b⌉.toNat + 1 ≤ s) : a < (s : ℚ) * b :=
  (div_lt_iff₀ hb).mp <| ((Int.le_ceil _).trans (by exact_mod_cast Int.self_le_toNat _)).trans_lt
    (by exact_mod_cast (by omega : ⌈a / b⌉.toNat < s) : (⌈a / b⌉.toNat : ℚ) < (s : ℚ))

private lemma rat_den_eq_one_iff_exists_int {q : ℚ} : q.den = 1 ↔ ∃ z : ℤ, (z : ℚ) = q :=
  ⟨fun h ↦ ⟨q.num, (Rat.den_eq_one_iff q).mp h⟩, fun ⟨z, hz⟩ ↦ by subst hz; simp⟩

/-! ### General shifted rational polyhedra -/

section ShiftedGeneral
variable {ι κ : Type*} [Fintype κ]

section Explicit
variable (A : Matrix ι κ ℚ) (b c : ι → ℚ) (s : ℕ)
/-- The $s$-th shifted rational polyhedron $\{x \in \mathbb{Q}^\kappa : A x \le s b + c\}$. -/
def shiftedPolytope : Set (κ → ℚ) := {x | ∀ i, ∑ j, A i j * x j ≤ (s : ℚ) * b i + c i}

theorem shiftedPolytope_def :
    shiftedPolytope A b c s = {x | ∀ i, ∑ j, A i j * x j ≤ (s : ℚ) * b i + c i} := rfl

/-- Every shifted rational polyhedron `shiftedPolytope A b c s` is convex over `ℚ`. -/
theorem convex_shiftedPolytope : Convex ℚ (shiftedPolytope A b c s) :=
    fun x hx y hy u v hu hv huv i ↦ by
  have hsum : ∑ j, A i j * ((u • x + v • y) j) = u * ∑ j, A i j * x j + v * ∑ j, A i j * y j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [add_le_add (mul_le_mul_of_nonneg_left (hx i) hu) (mul_le_mul_of_nonneg_left (hy i) hv),
    show u * ((s : ℚ) * b i + c i) + v * ((s : ℚ) * b i + c i) = (s : ℚ) * b i + c i by
      rw [← add_mul, huv, one_mul]]

/-- Integer lattice points in `shiftedPolytope A b c s`. -/
def shiftedLatticeSet : Set (κ → ℤ) := {z | (fun j ↦ (z j : ℚ)) ∈ shiftedPolytope A b c s}

theorem shiftedLatticeSet_def :
    shiftedLatticeSet A b c s = {z | (fun j ↦ (z j : ℚ)) ∈ shiftedPolytope A b c s} := rfl

/-- Extended natural cardinality (`ENat`) of `shiftedLatticeSet A b c s` (`⊤` when infinite). -/
noncomputable def shiftedCountENat : ENat := (shiftedLatticeSet A b c s).encard

theorem shiftedCountENat_def : shiftedCountENat A b c s = (shiftedLatticeSet A b c s).encard := rfl

/-- Natural cardinality (`Set.ncard`) of `shiftedLatticeSet A b c s` (`0` if infinite). -/
noncomputable def shiftedCount : ℕ := (shiftedLatticeSet A b c s).ncard

theorem shiftedCount_def : shiftedCount A b c s = (shiftedLatticeSet A b c s).ncard := rfl

/-- `shiftedCount A b c s` equals `(shiftedCountENat A b c s).toNat`. -/
theorem shiftedCount_eq_toNat_shiftedCountENat :
    shiftedCount A b c s = (shiftedCountENat A b c s).toNat := rfl
end Explicit
section Implicit
variable {A : Matrix ι κ ℚ} {b c : ι → ℚ} {s : ℕ}
@[simp, grind =] lemma mem_shiftedPolytope_iff {x : κ → ℚ} :
    x ∈ shiftedPolytope A b c s ↔ ∀ i, ∑ j, A i j * x j ≤ (s : ℚ) * b i + c i := Iff.rfl

@[simp, grind =] lemma mem_shiftedLatticeSet_iff {z : κ → ℤ} :
    z ∈ shiftedLatticeSet A b c s ↔ ∀ i, ∑ j, A i j * (z j : ℚ) ≤ (s : ℚ) * b i + c i := Iff.rfl

/-- On a finite `shiftedLatticeSet`, `shiftedCountENat` equals `(shiftedCount : ENat)`. -/
theorem shiftedCountENat_eq_coe_of_finite (hfin : (shiftedLatticeSet A b c s).Finite) :
    shiftedCountENat A b c s = (shiftedCount A b c s : ENat) := hfin.encard_eq_coe

/-- `shiftedCountENat A b c s = n` iff the lattice set is finite with `shiftedCount = n`. -/
theorem shiftedCountENat_eq_coe_iff {n : ℕ} : shiftedCountENat A b c s = (n : ENat) ↔
    (shiftedLatticeSet A b c s).Finite ∧ shiftedCount A b c s = n := encard_eq_natCast_iff

/-- `shiftedCountENat A b c s = ⊤` iff `shiftedLatticeSet A b c s` is infinite. -/
theorem shiftedCountENat_eq_top_iff :
    shiftedCountENat A b c s = ⊤ ↔ (shiftedLatticeSet A b c s).Infinite := Set.encard_eq_top_iff
end Implicit

/-- For `s > 0`, `{x | A x ≤ b}` has lattice set `shiftedLatticeSet A b 0 s`. -/
theorem latticeSet_eq_shiftedLatticeSet_of_pos (A : Matrix ι κ ℚ) (b : ι → ℚ) {s : ℕ} (hs : 0 < s) :
    latticeSet {x : κ → ℝ | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)} s =
      shiftedLatticeSet A b 0 s := by
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  ext z; rw [mem_latticeSet, mem_shiftedLatticeSet_iff]
  refine ⟨fun ⟨x, hx, hxz⟩ i ↦ ?_, fun hz ↦ ⟨fun j ↦ (z j : ℝ) / (s : ℝ), fun i ↦ ?_,
    funext fun j ↦ by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_div_cancel₀ _ hsR.ne'⟩⟩
  · have h1 : ∑ j, (A i j : ℝ) * (z j : ℝ) = (s : ℝ) * ∑ j, (A i j : ℝ) * x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← congrFun hxz j]; dsimp; ring
    rw [Pi.zero_apply, add_zero]
    exact_mod_cast (h1 ▸ mul_le_mul_of_nonneg_left (hx i) hsR.le :
      ∑ j, (A i j : ℝ) * (z j : ℝ) ≤ (s : ℝ) * (b i : ℝ))
  · have hri : ∑ j, (A i j : ℝ) * (z j : ℝ) ≤ (s : ℝ) * (b i : ℝ) := by
      exact_mod_cast (by simpa using hz i : ∑ j, A i j * (z j : ℚ) ≤ (s : ℚ) * b i)
    rw [show ∑ j, (A i j : ℝ) * ((z j : ℝ) / (s : ℝ)) = (∑ j, (A i j : ℝ) * (z j : ℝ)) / (s : ℝ)
      by rw [div_eq_mul_inv, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    exact (div_le_iff₀ hsR).mpr (by simpa [mul_comm] using hri)

/-- For `s > 0`, `ehrCount` of `{x | A x ≤ b}` equals `shiftedCount A b 0 s`. -/
theorem ehrCount_eq_shiftedCount_of_pos (A : Matrix ι κ ℚ) (b : ι → ℚ) {s : ℕ} (hs : 0 < s) :
    ehrCount {x : κ → ℝ | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)} s = shiftedCount A b 0 s := by
  rw [ehrCount_def, shiftedCount_def, latticeSet_eq_shiftedLatticeSet_of_pos A b hs]

/-- If `P = {x : κ → ℝ | A x ≤ b}` is nonempty and bounded, `shiftedLatticeSet A b 0 0 = {0}`. -/
theorem shiftedLatticeSet_zero_eq_singleton_of_isBounded {A : Matrix ι κ ℚ} {b : ι → ℚ}
    (hne : ({x : κ → ℝ | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)}).Nonempty)
    (hbdd : Bornology.IsBounded {x : κ → ℝ | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)}) :
    shiftedLatticeSet A b 0 0 = {0} := by
  ext z; simp only [mem_shiftedLatticeSet_iff, Nat.cast_zero, zero_mul, Pi.zero_apply, add_zero,
    Set.mem_singleton_iff]
  refine ⟨fun hz ↦ by_contra fun hne0 ↦ ?_, fun h i ↦ by simp [h]⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j, z j ≠ 0 := by by_contra hall; push Not at hall; exact hne0 (funext hall)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : κ → ℝ)).mp hbdd
  let t : ℝ := max R 0 + |x j₀| + 1; have ht : 0 ≤ t := by positivity
  let y : κ → ℝ := fun j ↦ x j + t * (z j : ℝ)
  have hmem : y ∈ {w : κ → ℝ | ∀ i, ∑ j, (A i j : ℝ) * w j ≤ (b i : ℝ)} := fun i ↦ by
    have hzi : ∑ j, (A i j : ℝ) * (z j : ℝ) ≤ 0 := by exact_mod_cast hz i
    have hsum : ∑ j, (A i j : ℝ) * y j =
        (∑ j, (A i j : ℝ) * x j) + t * ∑ j, (A i j : ℝ) * (z j : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [y]; ring
    nlinarith [hx i]
  have hcoord : |y j₀| ≤ R := by
    simpa [Real.dist_eq] using (dist_le_pi_dist y 0 j₀).trans (Metric.mem_closedBall.mp (hR hmem))
  have htri : t * |(z j₀ : ℝ)| - |x j₀| ≤ |y j₀| := by
    have h := abs_sub_abs_le_abs_sub (t * (z j₀ : ℝ)) (-x j₀)
    simp only [abs_neg, sub_neg_eq_add, add_comm (t * (z j₀ : ℝ))] at h
    rwa [abs_mul, abs_of_nonneg ht] at h
  have hge1 : (1 : ℝ) ≤ |(z j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hj₀
  linarith [le_mul_of_one_le_right ht hge1, le_max_left R 0]

/-- For nonempty bounded `P = {x | A x ≤ b}`, `latticeSet P s = shiftedLatticeSet A b 0 s` for all
`s : ℕ` (including `s = 0`). -/
theorem latticeSet_eq_shiftedLatticeSet_of_isBounded {A : Matrix ι κ ℚ} {b : ι → ℚ}
    (hne : ({x : κ → ℝ | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)}).Nonempty)
    (hbdd : Bornology.IsBounded {x : κ → ℝ | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)}) (s : ℕ) :
    latticeSet {x : κ → ℝ | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)} s =
      shiftedLatticeSet A b 0 s :=
  (Nat.eq_zero_or_pos s).elim
    (fun h ↦ by rw [h, latticeSet_zero_of_nonempty hne,
      shiftedLatticeSet_zero_eq_singleton_of_isBounded hne hbdd])
    (latticeSet_eq_shiftedLatticeSet_of_pos A b)

/-- For nonempty bounded `P = {x | A x ≤ b}`, `ehrCount P s = shiftedCount A b 0 s` for all `s`. -/
theorem ehrCount_eq_shiftedCount_of_isBounded {A : Matrix ι κ ℚ} {b : ι → ℚ}
    (hne : ({x : κ → ℝ | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)}).Nonempty)
    (hbdd : Bornology.IsBounded {x : κ → ℝ | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)}) (s : ℕ) :
    ehrCount {x : κ → ℝ | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)} s = shiftedCount A b 0 s := by
  rw [ehrCount_def, shiftedCount_def, latticeSet_eq_shiftedLatticeSet_of_isBounded hne hbdd s]
end ShiftedGeneral

/-! ### One-dimensional shifted rational polytopes and rational intervals -/

section Shifted1D
variable {n : ℕ}
section Explicit1D
variable (a b c : Fin n → ℚ) (s : ℕ)
/-- A 1D shifted rational polytope `{x : ℚ | ∀ i, a i * x ≤ s * b i + c i}`. -/
def shiftedPolytope1D : Set ℚ := {x : ℚ | ∀ i, a i * x ≤ (s : ℚ) * b i + c i}

theorem shiftedPolytope1D_def :
    shiftedPolytope1D a b c s = {x : ℚ | ∀ i, a i * x ≤ (s : ℚ) * b i + c i} := rfl

/-- Every one-dimensional shifted rational polytope is convex over `ℚ`. -/
theorem convex_shiftedPolytope1D : Convex ℚ (shiftedPolytope1D a b c s) :=
    fun x hx y hy u v hu hv huv i ↦ by
  simp only [smul_eq_mul]
  linarith [add_le_add (mul_le_mul_of_nonneg_left (hx i) hu) (mul_le_mul_of_nonneg_left (hy i) hv),
    show u * ((s : ℚ) * b i + c i) + v * ((s : ℚ) * b i + c i) = (s : ℚ) * b i + c i by
      rw [← add_mul, huv, one_mul],
    show a i * (u * x + v * y) = u * (a i * x) + v * (a i * y) by ring]

/-- Integer lattice points in `shiftedPolytope1D a b c s`. -/
def shiftedLatticeSet1D : Set ℤ := {z : ℤ | (z : ℚ) ∈ shiftedPolytope1D a b c s}

theorem shiftedLatticeSet1D_def :
    shiftedLatticeSet1D a b c s = {z : ℤ | (z : ℚ) ∈ shiftedPolytope1D a b c s} := rfl

/-- Extended natural cardinality (`ENat`) of `shiftedLatticeSet1D a b c s`. -/
noncomputable def shiftedCountENat1D : ENat := (shiftedLatticeSet1D a b c s).encard

theorem shiftedCountENat1D_def :
    shiftedCountENat1D a b c s = (shiftedLatticeSet1D a b c s).encard := rfl

/-- Natural cardinality (`Set.ncard`) of `shiftedLatticeSet1D a b c s`. -/
noncomputable def shiftedCount1D : ℕ := (shiftedLatticeSet1D a b c s).ncard

theorem shiftedCount1D_def : shiftedCount1D a b c s = (shiftedLatticeSet1D a b c s).ncard := rfl

/-- `shiftedCount1D a b c s` equals `(shiftedCountENat1D a b c s).toNat`. -/
theorem shiftedCount1D_eq_toNat_shiftedCountENat1D :
    shiftedCount1D a b c s = (shiftedCountENat1D a b c s).toNat := rfl
section UniqueBridge
variable {κ : Type*} [Fintype κ] [Unique κ]
/-- Explicit equivalence between `shiftedPolytope1D` and `shiftedPolytope` over `[Unique κ]`. -/
def shiftedPolytope1DEquiv :
    shiftedPolytope1D a b c s ≃ shiftedPolytope (Matrix.of fun i (_ : κ) ↦ a i) b c s where
  toFun x := ⟨fun _ ↦ x.val, fun i ↦ by simpa [Fintype.sum_unique] using x.property i⟩
  invFun v := ⟨v.val default, fun i ↦ by simpa [Fintype.sum_unique] using v.property i⟩
  left_inv _ := rfl
  right_inv v := Subtype.ext (funext fun j ↦ by rw [Unique.eq_default j])

@[simp] lemma shiftedPolytope1DEquiv_apply (x : shiftedPolytope1D a b c s) (j : κ) :
    (shiftedPolytope1DEquiv (κ := κ) a b c s x).val j = x.val := rfl

@[simp] lemma shiftedPolytope1DEquiv_symm_apply
    (v : shiftedPolytope (Matrix.of fun i (_ : κ) ↦ a i) b c s) :
    ((shiftedPolytope1DEquiv (κ := κ) a b c s).symm v).val = v.val default := rfl

/-- Explicit equivalence between `shiftedLatticeSet1D` and `shiftedLatticeSet` over `[Unique κ]`. -/
def shiftedLatticeSet1DEquiv :
    shiftedLatticeSet1D a b c s ≃ shiftedLatticeSet (Matrix.of fun i (_ : κ) ↦ a i) b c s where
  toFun z := ⟨fun _ ↦ z.val, fun i ↦ by simpa [Fintype.sum_unique] using z.property i⟩
  invFun v := ⟨v.val default, fun i ↦ by simpa [Fintype.sum_unique] using v.property i⟩
  left_inv _ := rfl
  right_inv v := Subtype.ext (funext fun j ↦ by rw [Unique.eq_default j])

@[simp] lemma shiftedLatticeSet1DEquiv_apply (z : shiftedLatticeSet1D a b c s) (j : κ) :
    (shiftedLatticeSet1DEquiv (κ := κ) a b c s z).val j = z.val := rfl

@[simp] lemma shiftedLatticeSet1DEquiv_symm_apply
    (v : shiftedLatticeSet (Matrix.of fun i (_ : κ) ↦ a i) b c s) :
    ((shiftedLatticeSet1DEquiv (κ := κ) a b c s).symm v).val = v.val default := rfl

/-- `shiftedCountENat1D` equals `shiftedCountENat` over any one-element type `κ`. -/
theorem shiftedCountENat1D_eq_unique :
    shiftedCountENat1D a b c s = shiftedCountENat (Matrix.of fun i (_ : κ) ↦ a i) b c s := by
  rw [shiftedCountENat1D_def, shiftedCountENat_def, ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  exact ENat.card_congr (shiftedLatticeSet1DEquiv (κ := κ) a b c s)

/-- `shiftedCount1D` equals `shiftedCount` over any one-element type `κ`. -/
theorem shiftedCount1D_eq_unique :
    shiftedCount1D a b c s = shiftedCount (Matrix.of fun i (_ : κ) ↦ a i) b c s := by
  rw [shiftedCount1D_eq_toNat_shiftedCountENat1D, shiftedCount_eq_toNat_shiftedCountENat,
    shiftedCountENat1D_eq_unique (κ := κ)]
end UniqueBridge
/-- `shiftedCountENat1D` equals `shiftedCountENat` specialized to `κ = Unit`. -/
theorem shiftedCountENat1D_eq_unit :
    shiftedCountENat1D a b c s = shiftedCountENat (Matrix.of fun i (_ : Unit) ↦ a i) b c s :=
  shiftedCountENat1D_eq_unique (κ := Unit) a b c s

/-- `shiftedCountENat1D` equals `shiftedCountENat` specialized to `κ = Fin 1`. -/
theorem shiftedCountENat1D_eq_finOne :
    shiftedCountENat1D a b c s = shiftedCountENat (Matrix.of fun i (_ : Fin 1) ↦ a i) b c s :=
  shiftedCountENat1D_eq_unique (κ := Fin 1) a b c s

/-- `shiftedCount1D` equals `shiftedCount` specialized to `κ = Unit`. -/
theorem shiftedCount1D_eq_unit :
    shiftedCount1D a b c s = shiftedCount (Matrix.of fun i (_ : Unit) ↦ a i) b c s :=
  shiftedCount1D_eq_unique (κ := Unit) a b c s

/-- `shiftedCount1D` equals `shiftedCount` specialized to `κ = Fin 1`. -/
theorem shiftedCount1D_eq_finOne :
    shiftedCount1D a b c s = shiftedCount (Matrix.of fun i (_ : Fin 1) ↦ a i) b c s :=
  shiftedCount1D_eq_unique (κ := Fin 1) a b c s
end Explicit1D
section Implicit1D
variable {a b c : Fin n → ℚ} {s : ℕ}
@[simp, grind =] lemma mem_shiftedPolytope1D_iff {x : ℚ} :
    x ∈ shiftedPolytope1D a b c s ↔ ∀ i, a i * x ≤ (s : ℚ) * b i + c i := Iff.rfl

@[simp, grind =] lemma mem_shiftedLatticeSet1D_iff {z : ℤ} :
    z ∈ shiftedLatticeSet1D a b c s ↔ ∀ i, a i * (z : ℚ) ≤ (s : ℚ) * b i + c i := Iff.rfl

/-- On a finite `shiftedLatticeSet1D`, `shiftedCountENat1D` equals `(shiftedCount1D : ENat)`. -/
theorem shiftedCountENat1D_eq_coe_of_finite (hfin : (shiftedLatticeSet1D a b c s).Finite) :
    shiftedCountENat1D a b c s = (shiftedCount1D a b c s : ENat) := hfin.encard_eq_coe

/-- `shiftedCountENat1D a b c s = m` iff the lattice set is finite with `shiftedCount1D = m`. -/
theorem shiftedCountENat1D_eq_coe_iff {m : ℕ} : shiftedCountENat1D a b c s = (m : ENat) ↔
    (shiftedLatticeSet1D a b c s).Finite ∧ shiftedCount1D a b c s = m := encard_eq_natCast_iff

/-- `shiftedCountENat1D a b c s = ⊤` iff `shiftedLatticeSet1D a b c s` is infinite. -/
theorem shiftedCountENat1D_eq_top_iff :
    shiftedCountENat1D a b c s = ⊤ ↔ (shiftedLatticeSet1D a b c s).Infinite := Set.encard_eq_top_iff
end Implicit1D

/-- Integer lattice points in the closed rational interval `[lo, hi]`. -/
def ratIccLatticeSet (lo hi : ℚ) : Set ℤ := {z : ℤ | lo ≤ (z : ℚ) ∧ (z : ℚ) ≤ hi}

theorem ratIccLatticeSet_def (lo hi : ℚ) :
    ratIccLatticeSet lo hi = {z : ℤ | lo ≤ (z : ℚ) ∧ (z : ℚ) ≤ hi} := rfl

@[simp, grind =] lemma mem_ratIccLatticeSet_iff {lo hi : ℚ} {z : ℤ} :
    z ∈ ratIccLatticeSet lo hi ↔ lo ≤ (z : ℚ) ∧ (z : ℚ) ≤ hi := Iff.rfl

/-- The lattice points in `[lo, hi]` equal the integer interval `Set.Icc ⌈lo⌉ ⌊hi⌋`. -/
theorem ratIccLatticeSet_eq_Icc (lo hi : ℚ) : ratIccLatticeSet lo hi = Set.Icc ⌈lo⌉ ⌊hi⌋ := by
  ext z; simp only [mem_ratIccLatticeSet_iff, Set.mem_Icc, Int.ceil_le, Int.le_floor]

/-- Every closed rational interval `[lo, hi]` contains finitely many integer lattice points. -/
theorem finite_ratIccLatticeSet (lo hi : ℚ) : (ratIccLatticeSet lo hi).Finite :=
  ratIccLatticeSet_eq_Icc lo hi ▸ Set.finite_Icc ⌈lo⌉ ⌊hi⌋

/-- Number of integer lattice points in the closed rational interval `[lo, hi]`. -/
noncomputable def ratIccCount (lo hi : ℚ) : ℕ := (ratIccLatticeSet lo hi).ncard

theorem ratIccCount_def (lo hi : ℚ) : ratIccCount lo hi = (ratIccLatticeSet lo hi).ncard := rfl

/-- Exact floor-ceiling formula `ratIccCount lo hi = (⌊hi⌋ - ⌈lo⌉ + 1).toNat`. -/
theorem ratIccCount_eq_toNat (lo hi : ℚ) : ratIccCount lo hi = (⌊hi⌋ - ⌈lo⌉ + 1).toNat := by
  rw [ratIccCount_def, ratIccLatticeSet_eq_Icc, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Int.card_Icc]; congr 1; ring

/-- Signed integer form `ratIccCount lo hi = max 0 (⌊hi⌋ - ⌈lo⌉ + 1)`. -/
theorem ratIccCount_intCast_eq (lo hi : ℚ) : (ratIccCount lo hi : ℤ) = max 0 (⌊hi⌋ - ⌈lo⌉ + 1) := by
  rw [ratIccCount_eq_toNat, Int.toNat_eq_max, max_comm]

/-- When `lo ≤ hi`, `⌈lo⌉ ≤ ⌊hi⌋ + 1` holds unconditionally, giving `⌊hi⌋ - ⌈lo⌉ + 1`. -/
theorem ratIccCount_intCast_of_le {lo hi : ℚ} (h : lo ≤ hi) :
    (ratIccCount lo hi : ℤ) = ⌊hi⌋ - ⌈lo⌉ + 1 := by
  have : ⌈lo⌉ ≤ ⌊hi⌋ + 1 := Int.ceil_le.mpr <| by
    exact_mod_cast (h.trans_lt (Int.lt_floor_add_one hi)).le
  rw [ratIccCount_intCast_eq, max_eq_right (by omega)]

/-- When `⌈lo⌉ ≤ ⌊hi⌋`, `(ratIccCount lo hi : ℤ) = ⌊hi⌋ - ⌈lo⌉ + 1`. -/
theorem ratIccCount_intCast_of_ceil_le_floor {lo hi : ℚ} (h : ⌈lo⌉ ≤ ⌊hi⌋) :
    (ratIccCount lo hi : ℤ) = ⌊hi⌋ - ⌈lo⌉ + 1 := by
  rw [ratIccCount_intCast_eq, max_eq_right (by omega)]

/-- Empty interval count: `hi < lo → ratIccCount lo hi = 0`. -/
theorem ratIccCount_eq_zero_of_lt {lo hi : ℚ} (h : hi < lo) : ratIccCount lo hi = 0 := by
  rw [ratIccCount_def, show ratIccLatticeSet lo hi = ∅ from Set.eq_empty_iff_forall_notMem.mpr
    fun z hz ↦ (hz.2.trans_lt h).not_ge hz.1, Set.ncard_empty]

/-- Monotonicity of `ratIccCount` under interval inclusion `[lo, hi] ⊆ [lo', hi']`. -/
theorem ratIccCount_mono {lo lo' hi hi' : ℚ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    ratIccCount lo hi ≤ ratIccCount lo' hi' :=
  Set.ncard_le_ncard (fun _ hz ↦ ⟨hlo.trans hz.1, hz.2.trans hhi⟩) (finite_ratIccLatticeSet lo' hi')

/-- Integer shift invariance: translating both endpoints by `k : ℤ` preserves `ratIccCount`. -/
theorem ratIccCount_add_intCast (lo hi : ℚ) (k : ℤ) :
    ratIccCount (lo + (k : ℚ)) (hi + (k : ℚ)) = ratIccCount lo hi := by
  rw [ratIccCount_eq_toNat, ratIccCount_eq_toNat, Int.floor_add_intCast, Int.ceil_add_intCast]
  congr 1; ring

/-- One-variable real Ehrhart bridge: for `lo ≤ hi` in `ℚ` and every `s : ℕ` (including `s = 0`),
`ehrCount {x : Fin 1 → ℝ | lo ≤ x 0 ∧ x 0 ≤ hi} s = ratIccCount (s * lo) (s * hi)`. -/
theorem ehrCount_ratIcc {lo hi : ℚ} (h : lo ≤ hi) (s : ℕ) :
    ehrCount {x : Fin 1 → ℝ | (lo : ℝ) ≤ x 0 ∧ x 0 ≤ (hi : ℝ)} s =
      ratIccCount ((s : ℚ) * lo) ((s : ℚ) * hi) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hne : ({x : Fin 1 → ℝ | (lo : ℝ) ≤ x 0 ∧ x 0 ≤ (hi : ℝ)}).Nonempty :=
      ⟨fun _ ↦ (lo : ℝ), le_rfl, Rat.cast_le.mpr h⟩
    rw [ehrCount_zero hne, Nat.cast_zero, zero_mul, zero_mul, ratIccCount_eq_toNat]; norm_num
  · have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    let e : latticeSet {x : Fin 1 → ℝ | (lo : ℝ) ≤ x 0 ∧ x 0 ≤ (hi : ℝ)} s ≃
        ratIccLatticeSet ((s : ℚ) * lo) ((s : ℚ) * hi) :=
      { toFun := fun z ↦ ⟨z.val 0, by
          rcases z.property with ⟨x, ⟨hx1, hx2⟩, hxz⟩; have h0 := congrFun hxz 0; dsimp at h0
          exact ⟨by exact_mod_cast (h0 ▸ mul_le_mul_of_nonneg_left hx1 hsR.le),
            by exact_mod_cast (h0 ▸ mul_le_mul_of_nonneg_left hx2 hsR.le)⟩⟩
        invFun := fun z ↦ ⟨fun _ ↦ z.val, ⟨fun _ ↦ (z.val : ℝ) / (s : ℝ),
          ⟨(le_div_iff₀ hsR).mpr (mul_comm (lo : ℝ) (s : ℝ) ▸ (by exact_mod_cast z.property.1)),
           (div_le_iff₀ hsR).mpr (mul_comm (hi : ℝ) (s : ℝ) ▸ (by exact_mod_cast z.property.2))⟩,
          funext fun j ↦ by rw [Fin.eq_zero j]; exact mul_div_cancel₀ _ hsR.ne'⟩⟩
        left_inv := fun z ↦ Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j])
        right_inv := fun _ ↦ rfl }
    rw [ehrCount_def, ratIccCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e

/-- Singleton interval count: `ratIccCount q q` is `1` if `q.den = 1` (`q ∈ ℤ`) else `0`. -/
theorem ratIccCount_self (q : ℚ) : ratIccCount q q = if q.den = 1 then 1 else 0 := by
  split_ifs with h
  · rw [← (Rat.den_eq_one_iff q).mp h, ratIccCount_eq_toNat, Int.floor_intCast, Int.ceil_intCast]
    norm_num
  · rw [ratIccCount_def, show ratIccLatticeSet q q = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      fun z hz ↦ h (rat_den_eq_one_iff_exists_int.mpr ⟨z, le_antisymm hz.2 hz.1⟩), Set.ncard_empty]

/-- `ratIccCount q q = 1` iff `q` is an integer. -/
theorem ratIccCount_self_eq_one_iff {q : ℚ} : ratIccCount q q = 1 ↔ ∃ z : ℤ, (z : ℚ) = q := by
  rw [ratIccCount_self, ← rat_den_eq_one_iff_exists_int]; split_ifs <;> simp_all

/-- Half-integer singleton count: `ratIccCount (s / 2) (s / 2)` is `1` iff `Even s`. -/
theorem ratIccCount_self_half (s : ℕ) :
    ratIccCount ((s : ℚ) / 2) ((s : ℚ) / 2) = if Even s then 1 else 0 := by
  have hiff : ((s : ℚ) / 2).den = 1 ↔ Even s := by
    rw [rat_den_eq_one_iff_exists_int]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.toNat, by
        have : 2 * z = (s : ℤ) := by exact_mod_cast (by linarith : (2 * z : ℚ) = (s : ℚ))
        omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [Int.cast_natCast, hk]; push_cast; ring⟩⟩
  rw [ratIccCount_self]; split_ifs <;> simp_all

private lemma shiftedCount1D_eq_zero_of_empty {a b c : Fin n → ℚ} {s : ℕ}
    (h : shiftedPolytope1D a b c s = ∅) : shiftedCount1D a b c s = 0 := by
  rw [shiftedCount1D_def, show shiftedLatticeSet1D a b c s = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have : (z : ℚ) ∈ shiftedPolytope1D a b c s := hz; rwa [h] at this, Set.ncard_empty]

private lemma shiftedLatticeSet1D_eq_ratIcc_of_Icc {a b c : Fin n → ℚ} {s : ℕ} {lo hi : ℚ}
    (h : shiftedPolytope1D a b c s = Set.Icc lo hi) :
    shiftedLatticeSet1D a b c s = ratIccLatticeSet lo hi := by
  ext z; rw [shiftedLatticeSet1D_def, Set.mem_ofPred_eq, h, Set.mem_Icc, mem_ratIccLatticeSet_iff]

private lemma shiftedCount1D_eq_ratIccCount_of_Icc {a b c : Fin n → ℚ} {s : ℕ} {lo hi : ℚ}
    (h : shiftedPolytope1D a b c s = Set.Icc lo hi) :
    shiftedCount1D a b c s = ratIccCount lo hi := by
  rw [shiftedCount1D_def, shiftedLatticeSet1D_eq_ratIcc_of_Icc h, ratIccCount_def]
end Shifted1D

/-! ### Asymptotic interval reduction and linear growth approximation -/

section AsymptoticReduction
private lemma exists_eventually_le_pair (m₁ d₁ m₂ d₂ : ℚ) :
    ∃ s₀ : ℕ, (∀ s ≥ s₀, (s : ℚ) * m₁ + d₁ ≤ (s : ℚ) * m₂ + d₂) ∨
      (∀ s ≥ s₀, (s : ℚ) * m₂ + d₂ ≤ (s : ℚ) * m₁ + d₁) := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact ⟨⌈(d₁ - d₂) / (m₂ - m₁)⌉.toNat, Or.inl fun s hs ↦ by
      linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp (rat_le_of_ceil_toNat_le _ hs)]⟩
  · exact (le_total d₁ d₂).elim (fun _ ↦ ⟨0, Or.inl fun _ _ ↦ by linarith⟩)
      (fun _ ↦ ⟨0, Or.inr fun _ _ ↦ by linarith⟩)
  · exact ⟨⌈(d₂ - d₁) / (m₁ - m₂)⌉.toNat, Or.inr fun s hs ↦ by
      linarith [(div_le_iff₀ (sub_pos.mpr hgt)).mp (rat_le_of_ceil_toNat_le _ hs)]⟩

private lemma exists_eventually_min_affine {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (m d : α → ℚ) :
    ∃ i₀ ∈ S, ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ i ∈ S, (s : ℚ) * m i₀ + d i₀ ≤ (s : ℚ) * m i + d i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a S _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨a, Finset.mem_singleton_self a, 0, fun _ _ i hi ↦ by rw [Finset.mem_singleton.mp hi]⟩
    · obtain ⟨i₀, hi₀, s₁, hs₁⟩ := ih hSne
      obtain ⟨s₂, hle | hge⟩ := exists_eventually_le_pair (m a) (d a) (m i₀) (d i₀)
      · exact ⟨a, Finset.mem_insert_self a S, max s₁ s₂, fun s hs i hi ↦
          (Finset.mem_insert.mp hi).elim (fun e ↦ e ▸ le_rfl) fun hiS ↦
            (hle s (le_of_max_le_right hs)).trans (hs₁ s (le_of_max_le_left hs) i hiS)⟩
      · exact ⟨i₀, Finset.mem_insert_of_mem hi₀, max s₁ s₂, fun s hs i hi ↦
          (Finset.mem_insert.mp hi).elim (fun e ↦ e ▸ hge s (le_of_max_le_right hs)) fun hiS ↦
            hs₁ s (le_of_max_le_left hs) i hiS⟩

private lemma shiftedPolytope1D_eq_Icc_of_pos_neg {n : ℕ} (a b c : Fin n → ℚ) {sZ : ℕ}
    (hsZ : ∀ s ≥ sZ, ∀ i : Fin n, a i = 0 → 0 ≤ (s : ℚ) * b i + c i)
    (hpos : (Finset.univ.filter fun i ↦ 0 < a i).Nonempty)
    (hneg : (Finset.univ.filter fun i ↦ a i < 0).Nonempty) :
    ∃ (bL bU cL cU : ℚ) (s₀ : ℕ),
      ∀ s ≥ s₀, shiftedPolytope1D a b c s = Set.Icc ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) := by
  obtain ⟨iU, hiU, sU, hsU⟩ :=
    exists_eventually_min_affine _ hpos (fun i ↦ b i / a i) (fun i ↦ c i / a i)
  obtain ⟨iL, hiL, sL, hsL⟩ :=
    exists_eventually_min_affine _ hneg (fun i ↦ -(b i / a i)) (fun i ↦ -(c i / a i))
  have hiU_pos : 0 < a iU := (Finset.mem_filter.mp hiU).2
  have hiL_neg : a iL < 0 := (Finset.mem_filter.mp hiL).2
  refine ⟨b iL / a iL, b iU / a iU, c iL / a iL, c iU / a iU, max (max sZ sU) sL, fun s hs ↦ ?_⟩
  have hdiv : ∀ {i : Fin n}, a i ≠ 0 →
      (s : ℚ) * (b i / a i) + c i / a i = ((s : ℚ) * b i + c i) / a i := fun hi ↦ by field_simp [hi]
  ext x; simp only [mem_shiftedPolytope1D_iff, Set.mem_Icc]
  refine ⟨fun hx ↦ ⟨(hdiv hiL_neg.ne).symm ▸ (div_le_iff_of_neg hiL_neg).mpr (by linarith [hx iL]),
    (hdiv hiU_pos.ne').symm ▸ (le_div_iff₀ hiU_pos).mpr (by linarith [hx iU])⟩,
    fun ⟨hxL, hxU⟩ i ↦ ?_⟩
  rcases lt_trichotomy (a i) 0 with hni | hzi | hpi
  · have hb := hsL s (le_of_max_le_right hs) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩)
    linarith [(div_le_iff_of_neg hni).mp (by rw [← hdiv hni.ne]; linarith :
      ((s : ℚ) * b i + c i) / a i ≤ x)]
  · rw [hzi, zero_mul]; exact hsZ s (le_trans (le_max_left sZ sU) (le_of_max_le_left hs)) i hzi
  · have hb := hsU s (le_trans (le_max_right sZ sU) (le_of_max_le_left hs)) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi⟩)
    linarith [(le_div_iff₀ hpi).mp (by rw [← hdiv hpi.ne']; exact hxU.trans hb :
      x ≤ ((s : ℚ) * b i + c i) / a i)]

private lemma infinite_of_all_nonpos {n : ℕ} (a b c : Fin n → ℚ) {s : ℕ}
    (hnonpos : ∀ i, a i ≤ 0) (hz : ∀ i, a i = 0 → 0 ≤ (s : ℚ) * b i + c i) :
    (shiftedLatticeSet1D a b c s).Infinite := by
  classical
  let f : Fin n → ℚ := fun i ↦ ((s : ℚ) * b i + c i) / a i
  let M : ℕ := Finset.univ.sup fun i ↦ if a i < 0 then ⌈f i⌉.toNat else 0
  refine (Set.Ici_infinite (M : ℤ)).mono fun z hzm i ↦ ?_
  rcases lt_or_eq_of_le (hnonpos i) with hni | hzi
  · have hle : f i ≤ (M : ℚ) := rat_le_of_ceil_toNat_le _ <| by
      simpa [hni] using Finset.le_sup (f := fun j ↦ if a j < 0 then ⌈f j⌉.toNat else 0)
        (Finset.mem_univ i)
    linarith [(div_le_iff_of_neg hni).mp (hle.trans (by exact_mod_cast hzm : (M : ℚ) ≤ (z : ℚ)))]
  · rw [hzi, zero_mul]; exact hz i hzi

/-- Asymptotic trichotomy for any 1D shifted rational polytope: for sufficiently large `s`,
`shiftedPolytope1D a b c s` is either (1) empty, (2) infinite in `ℤ`, or (3) a nonempty closed
rational interval `[s * bL + cL, s * bU + cU]` with `bL ≤ bU`. -/
theorem shiftedPolytope1D_trichotomy {n : ℕ} (a b c : Fin n → ℚ) :
    (∃ s₀ : ℕ, ∀ s ≥ s₀, shiftedPolytope1D a b c s = ∅) ∨
    (∃ s₀ : ℕ, ∀ s ≥ s₀, (shiftedLatticeSet1D a b c s).Infinite) ∨
    (∃ (bL bU cL cU : ℚ) (s₀ : ℕ), bL ≤ bU ∧
      ∀ s ≥ s₀, (s : ℚ) * bL + cL ≤ (s : ℚ) * bU + cU ∧
        shiftedPolytope1D a b c s = Set.Icc ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU)) := by
  classical
  by_cases hbad : ∃ i : Fin n, a i = 0 ∧ (b i < 0 ∨ (b i = 0 ∧ c i < 0))
  · left; obtain ⟨i, hai, hb | ⟨hbi, hci⟩⟩ := hbad
    · refine ⟨⌈c i / (-b i)⌉.toNat + 1, fun s hs ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
      linarith [show 0 ≤ (s : ℚ) * b i + c i by simpa [hai] using hx i,
        mul_gt_of_ceil_toNat (c i) (neg_pos.mpr hb) hs]
    · exact ⟨0, fun s _ ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        linarith [show 0 ≤ c i by simpa [hai, hbi] using hx i]⟩
  · push Not at hbad
    have hex : ∀ i : Fin n, ∃ si : ℕ, ∀ s ≥ si, a i = 0 → 0 ≤ (s : ℚ) * b i + c i := fun i ↦ by
      by_cases hai : a i = 0
      · rcases lt_or_eq_of_le (hbad i hai).1 with hbi | hbi
        · exact ⟨⌈(-c i) / b i⌉.toNat, fun s hs _ ↦ by
            linarith [(div_le_iff₀ hbi).mp (rat_le_of_ceil_toNat_le _ hs)]⟩
        · exact ⟨0, fun _ _ _ ↦ by have := (hbad i hai).2 hbi.symm; rw [← hbi]; linarith⟩
      · exact ⟨0, fun _ _ h ↦ absurd h hai⟩
    choose si hsi using hex; set sZ : ℕ := Finset.univ.sup si
    have hsZ : ∀ s ≥ sZ, ∀ i : Fin n, a i = 0 → 0 ≤ (s : ℚ) * b i + c i :=
      fun s hs i hai ↦ hsi i s ((Finset.le_sup (Finset.mem_univ i)).trans hs) hai
    by_cases hpos : (Finset.univ.filter fun i ↦ 0 < a i).Nonempty
    · by_cases hneg : (Finset.univ.filter fun i ↦ a i < 0).Nonempty
      · obtain ⟨bL, bU, cL, cU, s₀, hIcc⟩ := shiftedPolytope1D_eq_Icc_of_pos_neg a b c hsZ hpos hneg
        rcases lt_trichotomy bU bL with hlt | heq | hgt
        · exact Or.inl ⟨max s₀ (⌈(cU - cL) / (bL - bU)⌉.toNat + 1), fun s hs ↦ by
            rw [hIcc s (le_of_max_le_left hs)]
            exact Set.Icc_eq_empty_of_lt (by
              linarith [mul_gt_of_ceil_toNat (cU - cL) (sub_pos.mpr hlt) (le_of_max_le_right hs)])⟩
        · by_cases hcc : cL ≤ cU
          · exact Or.inr (Or.inr ⟨bL, bU, cL, cU, s₀, heq.symm.le,
              fun s hs ↦ ⟨by rw [heq]; linarith, hIcc s hs⟩⟩)
          · exact Or.inl ⟨s₀, fun s hs ↦ by
              rw [hIcc s hs]; exact Set.Icc_eq_empty_of_lt (by rw [heq]; linarith)⟩
        · exact Or.inr (Or.inr ⟨bL, bU, cL, cU, max s₀ ⌈(cL - cU) / (bU - bL)⌉.toNat, hgt.le,
            fun s hs ↦ ⟨by linarith [(div_le_iff₀ (sub_pos.mpr hgt)).mp <|
              rat_le_of_ceil_toNat_le _ (le_of_max_le_right hs)],
              hIcc s (le_of_max_le_left hs)⟩⟩)
      · refine Or.inr (Or.inl ⟨sZ, fun s hs ↦ ?_⟩)
        have hinf := infinite_of_all_nonpos (-a) b c
          (fun i ↦ neg_nonpos.mpr (not_lt.mp fun hlt ↦
            hneg ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩))
          (fun i hi ↦ hsZ s hs i (neg_eq_zero.mp hi))
        exact (hinf.image (neg_injective.injOn)).mono (by
          rintro _ ⟨z, hz, rfl⟩ i; simpa [mul_neg] using hz i)
    · exact Or.inr (Or.inl ⟨sZ, fun s hs ↦ infinite_of_all_nonpos a b c (fun i ↦ not_lt.mp fun h ↦
        hpos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩) (hsZ s hs)⟩)

/-- If `shiftedLatticeSet1D a b c s` is finite for all `s ≥ s₁`, then `shiftedPolytope1D a b c s`
is either eventually empty or eventually a nonempty closed interval `[s * bL + cL, s * bU + cU]`. -/
theorem exists_eventually_empty_or_Icc_of_finite {n : ℕ} {a b c : Fin n → ℚ} {s₁ : ℕ}
    (hfin : ∀ s ≥ s₁, (shiftedLatticeSet1D a b c s).Finite) :
    (∃ s₀ : ℕ, ∀ s ≥ s₀, shiftedPolytope1D a b c s = ∅) ∨
    (∃ (bL bU cL cU : ℚ) (s₀ : ℕ), bL ≤ bU ∧
      ∀ s ≥ s₀, (s : ℚ) * bL + cL ≤ (s : ℚ) * bU + cU ∧
        shiftedPolytope1D a b c s = Set.Icc ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU)) :=
  (shiftedPolytope1D_trichotomy a b c).elim Or.inl fun h ↦ h.elim
    (fun ⟨s₀, hinf⟩ ↦ absurd (hfin (max s₀ s₁) (le_max_right _ _))
      (hinf (max s₀ s₁) (le_max_left _ _))) Or.inr

/-- For `lo ≤ hi`, `ratIccCount lo hi` differs from the interval length `hi - lo` by at most `1`. -/
theorem abs_ratIccCount_sub_length_le_one {lo hi : ℚ} (h : lo ≤ hi) :
    |(ratIccCount lo hi : ℚ) - (hi - lo)| ≤ 1 := by
  rw [show (ratIccCount lo hi : ℚ) = (⌊hi⌋ : ℚ) - (⌈lo⌉ : ℚ) + 1 by
    exact_mod_cast ratIccCount_intCast_of_le h, abs_le]
  exact ⟨by linarith [Int.lt_floor_add_one hi, Int.ceil_lt_add_one lo],
    by linarith [Int.floor_le hi, Int.le_ceil lo]⟩

/-- Linear growth approximation: when `bL ≤ bU`, `ratIccCount (s * bL + cL) (s * bU + cU)` differs
from `(bU - bL) * s` by at most `|cU - cL| + 1` for every `s : ℕ`. -/
theorem abs_ratIccCount_sub_linear_le {bL bU : ℚ} (h : bL ≤ bU) (cL cU : ℚ) (s : ℕ) :
    |(ratIccCount ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) : ℚ) - (bU - bL) * (s : ℚ)| ≤
      |cU - cL| + 1 := by
  by_cases hle : (s : ℚ) * bL + cL ≤ (s : ℚ) * bU + cU
  · have h1 := abs_ratIccCount_sub_length_le_one hle
    rw [show ((ratIccCount ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) : ℚ) - (bU - bL) * (s : ℚ)) =
        ((ratIccCount ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) : ℚ) -
          (((s : ℚ) * bU + cU) - ((s : ℚ) * bL + cL))) + (cU - cL) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [ratIccCount_eq_zero_of_lt (not_le.mp hle), Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg s))]
    linarith [show cL - cU ≤ |cU - cL| by rw [abs_sub_comm]; exact le_abs_self _, not_le.mp hle]

/-- Exact slope identification: if `f : ℕ → ℕ` has linear growth `L > 0` with bounded error `M`
and eventually matches `shiftedCountENat1D a b c`, then `shiftedPolytope1D a b c` eventually
equals a nonempty closed interval `[s * bL + cL, s * bU + cU]` with `bU - bL = L`. -/
theorem exists_Icc_and_slope_eq_of_linear_growth {n : ℕ} {a b c : Fin n → ℚ} {f : ℕ → ℕ}
    {L M : ℚ} (hL : 0 < L) (hM : ∀ s : ℕ, |(f s : ℚ) - L * (s : ℚ)| ≤ M) {s₁ : ℕ}
    (hf : ∀ s ≥ s₁, shiftedCountENat1D a b c s = (f s : ENat)) :
    ∃ (bL bU cL cU : ℚ) (s₀ : ℕ), bU - bL = L ∧
      ∀ s ≥ s₀, (s : ℚ) * bL + cL ≤ (s : ℚ) * bU + cU ∧
        shiftedPolytope1D a b c s = Set.Icc ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) ∧
        ratIccCount ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) = f s := by
  have hfin : ∀ s ≥ s₁, (shiftedLatticeSet1D a b c s).Finite ∧ shiftedCount1D a b c s = f s :=
    fun s hs ↦ shiftedCountENat1D_eq_coe_iff.mp (hf s hs)
  rcases exists_eventually_empty_or_Icc_of_finite (fun s hs ↦ (hfin s hs).1) with
    ⟨s₀, hempty⟩ | ⟨bL, bU, cL, cU, s₀, hble, hIcc⟩
  · exfalso; let s : ℕ := max (max s₀ s₁) (⌈M / L⌉.toNat + 1)
    have hf0 : f s = 0 := by
      rw [← (hfin s (le_trans (le_max_right _ _) (le_max_left _ _))).2]
      exact shiftedCount1D_eq_zero_of_empty <|
        hempty s (le_trans (le_max_left _ _) (le_max_left _ _))
    have habs := (abs_le.mp (hM s)).1; rw [hf0, Nat.cast_zero] at habs
    linarith [mul_gt_of_ceil_toNat M hL (le_max_right (max s₀ s₁) _)]
  · have hcount : ∀ s ≥ max s₀ s₁, ratIccCount ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) = f s :=
      fun s hs ↦ by rw [← shiftedCount1D_eq_ratIccCount_of_Icc (hIcc s (le_of_max_le_left hs)).2,
        (hfin s (le_of_max_le_right hs)).2]
    have hslope : bU - bL = L := by_contra fun hne ↦ by
      have hdpos : 0 < |bU - bL - L| := abs_pos.mpr (sub_ne_zero.mpr hne)
      let B : ℚ := M + (|cU - cL| + 1); let s : ℕ := max (max s₀ s₁) (⌈B / |bU - bL - L|⌉.toNat + 1)
      have h2 := abs_ratIccCount_sub_linear_le hble cL cU s
      rw [hcount s (le_max_left _ _)] at h2
      have h3 : |(bU - bL - L) * (s : ℚ)| ≤ B := by
        rw [show (bU - bL - L) * (s : ℚ) =
            ((f s : ℚ) - L * (s : ℚ)) - ((f s : ℚ) - (bU - bL) * (s : ℚ)) by ring]
        exact (abs_sub _ _).trans (add_le_add (hM s) h2)
      rw [abs_mul, Nat.abs_cast] at h3
      linarith [mul_gt_of_ceil_toNat B hdpos (le_max_right (max s₀ s₁) _)]
    exact ⟨bL, bU, cL, cU, max s₀ s₁, hslope, fun s hs ↦
      ⟨(hIcc s (le_of_max_le_left hs)).1, (hIcc s (le_of_max_le_left hs)).2, hcount s hs⟩⟩
end AsymptoticReduction

/-! ### Step-size dichotomy and one-dimensional Kahle–Michałek obstructions -/

section Obstructions
/-- Shift-normalization: subtracting `⌊bL⌋` from both slopes preserves `ratIccCount` for all `s`. -/
theorem ratIccCount_shift_normalize (bL bU cL cU : ℚ) (s : ℕ) :
    ratIccCount ((s : ℚ) * (bL - (⌊bL⌋ : ℚ)) + cL) ((s : ℚ) * (bU - (⌊bL⌋ : ℚ)) + cU) =
      ratIccCount ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) := by
  rw [show (s : ℚ) * (bL - (⌊bL⌋ : ℚ)) + cL = ((s : ℚ) * bL + cL) + ((-(s : ℤ) * ⌊bL⌋ : ℤ) : ℚ)
        by push_cast; ring,
      show (s : ℚ) * (bU - (⌊bL⌋ : ℚ)) + cU = ((s : ℚ) * bU + cU) + ((-(s : ℤ) * ⌊bL⌋ : ℤ) : ℚ)
        by push_cast; ring, ratIccCount_add_intCast]

/-- Unit-bounded upward step: when `0 ≤ bL` and `bU ≤ 1`, `ratIccCount` rises by at most `1`. -/
theorem ratIccCount_succ_le_add_one {bL bU : ℚ} (hL : 0 ≤ bL) (hU : bU ≤ 1) (cL cU : ℚ) (s : ℕ) :
    ratIccCount (((s + 1 : ℕ) : ℚ) * bL + cL) (((s + 1 : ℕ) : ℚ) * bU + cU) ≤
      ratIccCount ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) + 1 := by
  have h1 : ⌈(s : ℚ) * bL + cL⌉ ≤ ⌈((s + 1 : ℕ) : ℚ) * bL + cL⌉ :=
    Int.ceil_mono (by push_cast; linarith)
  have h2 : ⌊((s + 1 : ℕ) : ℚ) * bU + cU⌋ ≤ ⌊(s : ℚ) * bU + cU⌋ + 1 := by
    rw [← Int.floor_add_one]; exact Int.floor_mono (by push_cast; linarith)
  rw [ratIccCount_eq_toNat, ratIccCount_eq_toNat]; omega

/-- Monotonicity step: when `bL ≤ 1` and `1 ≤ bU`, `ratIccCount` is nondecreasing. -/
theorem ratIccCount_le_succ {bL bU : ℚ} (hL : bL ≤ 1) (hU : 1 ≤ bU) (cL cU : ℚ) (s : ℕ) :
    ratIccCount ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) ≤
      ratIccCount (((s + 1 : ℕ) : ℚ) * bL + cL) (((s + 1 : ℕ) : ℚ) * bU + cU) := by
  have h1 : ⌈((s + 1 : ℕ) : ℚ) * bL + cL⌉ ≤ ⌈(s : ℚ) * bL + cL⌉ + 1 := by
    rw [← Int.ceil_add_one]; exact Int.ceil_mono (by push_cast; linarith)
  have h2 : ⌊(s : ℚ) * bU + cU⌋ + 1 ≤ ⌊((s + 1 : ℕ) : ℚ) * bU + cU⌋ := by
    rw [← Int.floor_add_one]; exact Int.floor_mono (by push_cast; linarith)
  rw [ratIccCount_eq_toNat, ratIccCount_eq_toNat]; omega

/-- Universal step-size dichotomy for any moving rational interval `[s * bL + cL, s * bU + cU]`:
either every step increases the count by at most `1`, or the count is nondecreasing. -/
theorem ratIccCount_step_dichotomy (bL bU cL cU : ℚ) :
    (∀ s : ℕ, ratIccCount (((s + 1 : ℕ) : ℚ) * bL + cL) (((s + 1 : ℕ) : ℚ) * bU + cU) ≤
        ratIccCount ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) + 1) ∨
    (∀ s : ℕ, ratIccCount ((s : ℚ) * bL + cL) ((s : ℚ) * bU + cU) ≤
        ratIccCount (((s + 1 : ℕ) : ℚ) * bL + cL) (((s + 1 : ℕ) : ℚ) * bU + cU)) :=
  (le_or_gt (bU - (⌊bL⌋ : ℚ)) 1).imp
    (fun hU s ↦ by
      rw [← ratIccCount_shift_normalize bL bU cL cU (s + 1),
        ← ratIccCount_shift_normalize bL bU cL cU s]
      exact ratIccCount_succ_le_add_one (sub_nonneg.mpr (Int.floor_le bL)) hU cL cU s)
    (fun hU s ↦ by
      rw [← ratIccCount_shift_normalize bL bU cL cU (s + 1),
        ← ratIccCount_shift_normalize bL bU cL cU s]
      exact ratIccCount_le_succ (by linarith [Int.lt_floor_add_one bL]) hU.le cL cU s)

/-- **Generalized Kahle–Michałek jump-and-drop obstruction**: if `f : ℕ → ℕ` has both infinitely
many upward jumps of size `≥ 2` and infinitely many strict drops, then `f` cannot eventually agree
with `shiftedCountENat1D a b c` for any 1D shifted rational polytope (no slope or linear-growth
hypothesis is needed). -/
theorem not_eventually_shiftedCountENat1D_of_jump_and_drop {f : ℕ → ℕ}
    (hjump : ∀ N : ℕ, ∃ s ≥ N, f s + 2 ≤ f (s + 1)) (hdrop : ∀ N : ℕ, ∃ s ≥ N, f (s + 1) < f s)
    {n : ℕ} (a b c : Fin n → ℚ) (s₁ : ℕ) :
    ¬ (∀ s ≥ s₁, shiftedCountENat1D a b c s = (f s : ENat)) := fun hf ↦ by
  have hfin : ∀ s ≥ s₁, (shiftedLatticeSet1D a b c s).Finite ∧ shiftedCount1D a b c s = f s :=
    fun s hs ↦ shiftedCountENat1D_eq_coe_iff.mp (hf s hs)
  rcases exists_eventually_empty_or_Icc_of_finite (fun s hs ↦ (hfin s hs).1) with
    ⟨s₀, hempty⟩ | ⟨bL, bU, cL, cU, s₀, _, hIcc⟩
  · obtain ⟨s, hs, hj⟩ := hjump (max s₀ s₁)
    have h0 : ∀ t ≥ max s₀ s₁, f t = 0 := fun t ht ↦ by
      rw [← (hfin t (le_trans (le_max_right _ _) ht)).2]
      exact shiftedCount1D_eq_zero_of_empty (hempty t (le_trans (le_max_left _ _) ht))
    have := h0 s hs; have := h0 (s + 1) (le_trans hs (Nat.le_succ s)); omega
  · have hcount : ∀ t ≥ max s₀ s₁, ratIccCount ((t : ℚ) * bL + cL) ((t : ℚ) * bU + cU) = f t :=
      fun t ht ↦ by rw [← shiftedCount1D_eq_ratIccCount_of_Icc
        (hIcc t (le_trans (le_max_left _ _) ht)).2, (hfin t (le_trans (le_max_right _ _) ht)).2]
    rcases ratIccCount_step_dichotomy bL bU cL cU with hstep | hmono
    · obtain ⟨s, hs, hj⟩ := hjump (max s₀ s₁)
      have := hstep s; rw [hcount s hs, hcount (s + 1) (le_trans hs (Nat.le_succ s))] at this; omega
    · obtain ⟨s, hs, hd⟩ := hdrop (max s₀ s₁)
      have := hmono s; rw [hcount s hs, hcount (s + 1) (le_trans hs (Nat.le_succ s))] at this; omega

/-- Global (`∀ s`) corollary of `not_eventually_shiftedCountENat1D_of_jump_and_drop`. -/
theorem not_shiftedCountENat1D_of_jump_and_drop {f : ℕ → ℕ}
    (hjump : ∀ N : ℕ, ∃ s ≥ N, f s + 2 ≤ f (s + 1)) (hdrop : ∀ N : ℕ, ∃ s ≥ N, f (s + 1) < f s)
    {n : ℕ} (a b c : Fin n → ℚ) : ¬ (∀ s : ℕ, shiftedCountENat1D a b c s = (f s : ENat)) :=
  fun h ↦ not_eventually_shiftedCountENat1D_of_jump_and_drop hjump hdrop a b c 0 fun s _ ↦ h s

/-- Finite-lattice-set (`shiftedCount1D`) corollary of the jump-and-drop obstruction. -/
theorem not_eventually_shiftedCount1D_of_jump_and_drop {f : ℕ → ℕ}
    (hjump : ∀ N : ℕ, ∃ s ≥ N, f s + 2 ≤ f (s + 1)) (hdrop : ∀ N : ℕ, ∃ s ≥ N, f (s + 1) < f s)
    {n : ℕ} (a b c : Fin n → ℚ) (s₁ : ℕ) (hfin : ∀ s ≥ s₁, (shiftedLatticeSet1D a b c s).Finite) :
    ¬ (∀ s ≥ s₁, shiftedCount1D a b c s = f s) :=
  fun h ↦ not_eventually_shiftedCountENat1D_of_jump_and_drop hjump hdrop a b c s₁ fun s hs ↦ by
    rw [shiftedCountENat1D_eq_coe_of_finite (hfin s hs), h s hs]

/-- **Slope-`≥ 1` drop-only obstruction**: if `f : ℕ → ℕ` has linear growth of slope `L ≥ 1` with
bounded error and infinitely many strict drops, then `f` cannot eventually agree with
`shiftedCountENat1D a b c` (no jump hypothesis is required). -/
theorem not_eventually_shiftedCountENat1D_of_slope_ge_one {f : ℕ → ℕ} {L M : ℚ}
    (hL : 1 ≤ L) (hM : ∀ s : ℕ, |(f s : ℚ) - L * (s : ℚ)| ≤ M)
    (hdrop : ∀ N : ℕ, ∃ s ≥ N, f (s + 1) < f s) {n : ℕ} (a b c : Fin n → ℚ) (s₁ : ℕ) :
    ¬ (∀ s ≥ s₁, shiftedCountENat1D a b c s = (f s : ENat)) := fun hf ↦ by
  obtain ⟨bL, bU, cL, cU, s₀, hslope, hIcc⟩ :=
    exists_Icc_and_slope_eq_of_linear_growth (lt_of_lt_of_le zero_lt_one hL) hM hf
  obtain ⟨s, hs, hd⟩ := hdrop s₀
  have hmono := ratIccCount_le_succ (by linarith [Int.lt_floor_add_one bL] : bL - (⌊bL⌋ : ℚ) ≤ 1)
    (by linarith [Int.floor_le bL] : 1 ≤ bU - (⌊bL⌋ : ℚ)) cL cU s
  rw [ratIccCount_shift_normalize bL bU cL cU s, ratIccCount_shift_normalize bL bU cL cU (s + 1),
    (hIcc s hs).2.2, (hIcc (s + 1) (le_trans hs (Nat.le_succ s))).2.2] at hmono; omega
end Obstructions

/-! ### 1D rational Ehrhart quasi-polynomiality and Ehrhart–Macdonald reciprocity -/

section QuasiPolyReciprocity
/-- Integer lattice points in the open rational interval `(lo, hi)`. -/
def ratIooLatticeSet (lo hi : ℚ) : Set ℤ := {z : ℤ | lo < (z : ℚ) ∧ (z : ℚ) < hi}

theorem ratIooLatticeSet_def (lo hi : ℚ) :
    ratIooLatticeSet lo hi = {z : ℤ | lo < (z : ℚ) ∧ (z : ℚ) < hi} := rfl

@[simp, grind =] lemma mem_ratIooLatticeSet_iff {lo hi : ℚ} {z : ℤ} :
    z ∈ ratIooLatticeSet lo hi ↔ lo < (z : ℚ) ∧ (z : ℚ) < hi := Iff.rfl

/-- The lattice points in `(lo, hi)` equal the integer interval `Set.Icc (⌊lo⌋ + 1) (⌈hi⌉ - 1)`. -/
theorem ratIooLatticeSet_eq_Icc (lo hi : ℚ) :
    ratIooLatticeSet lo hi = Set.Icc (⌊lo⌋ + 1) (⌈hi⌉ - 1) := by
  ext z; simp only [mem_ratIooLatticeSet_iff, Set.mem_Icc]
  exact and_congr (by rw [← Int.floor_lt]; omega) (by rw [← Int.lt_ceil]; omega)

/-- Every open rational interval `(lo, hi)` contains finitely many integer lattice points. -/
theorem finite_ratIooLatticeSet (lo hi : ℚ) : (ratIooLatticeSet lo hi).Finite := by
  rw [ratIooLatticeSet_eq_Icc]; exact Set.finite_Icc _ _

/-- When `lo < hi`, the number of integers in `(lo, hi)` equals `⌈hi⌉ - ⌊lo⌋ - 1`. -/
theorem ratIooLatticeSet_ncard_intCast {lo hi : ℚ} (h : lo < hi) :
    ((ratIooLatticeSet lo hi).ncard : ℤ) = ⌈hi⌉ - ⌊lo⌋ - 1 := by
  rw [ratIooLatticeSet_eq_Icc, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  have : ⌊lo⌋ < ⌈hi⌉ := by exact_mod_cast (Int.floor_le lo).trans_lt (h.trans_le (Int.le_ceil hi))
  rw [Int.toNat_of_nonneg (by omega)]; omega

/-- Integer-extended 1D rational Ehrhart quasi-polynomial `s ↦ ⌊s * hi⌋ - ⌈s * lo⌉ + 1`. -/
def ratIccQuasiPoly (lo hi : ℚ) (s : ℤ) : ℤ := ⌊(s : ℚ) * hi⌋ - ⌈(s : ℚ) * lo⌉ + 1

theorem ratIccQuasiPoly_def (lo hi : ℚ) (s : ℤ) :
    ratIccQuasiPoly lo hi s = ⌊(s : ℚ) * hi⌋ - ⌈(s : ℚ) * lo⌉ + 1 := rfl

/-- On nonnegative integers, `ratIccQuasiPoly lo hi s` matches `ratIccCount (s * lo) (s * hi)`. -/
theorem ratIccQuasiPoly_natCast {lo hi : ℚ} (h : lo ≤ hi) (s : ℕ) :
    ratIccQuasiPoly lo hi (s : ℤ) = (ratIccCount ((s : ℚ) * lo) ((s : ℚ) * hi) : ℤ) := by
  rw [ratIccQuasiPoly_def, Int.cast_natCast,
    ratIccCount_intCast_of_le (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s))]

/-- In dimension `0` (`lo = hi`), `ratIccQuasiPoly q q s` is `1` if `((s : ℚ) * q).den = 1`
(equivalently `s * q ∈ ℤ`) and `0` otherwise. -/
theorem ratIccQuasiPoly_self_eq_ite (q : ℚ) (s : ℤ) :
    ratIccQuasiPoly q q s = if ((s : ℚ) * q).den = 1 then 1 else 0 := by
  rw [ratIccQuasiPoly_def]; split_ifs with h
  · rw [← (Rat.den_eq_one_iff _).mp h, Int.floor_intCast, Int.ceil_intCast]; ring
  · have hlt : (⌊(s : ℚ) * q⌋ : ℚ) < (s : ℚ) * q :=
      lt_of_le_of_ne (Int.floor_le _) fun heq ↦ h (rat_den_eq_one_iff_exists_int.mpr ⟨_, heq⟩)
    have : ⌊(s : ℚ) * q⌋ < ⌈(s : ℚ) * q⌉ := by exact_mod_cast hlt.trans_le (Int.le_ceil _)
    have : ⌈(s : ℚ) * q⌉ ≤ ⌊(s : ℚ) * q⌋ + 1 :=
      Int.ceil_le.mpr (by exact_mod_cast (Int.lt_floor_add_one ((s : ℚ) * q)).le)
    omega

/-- `ratIccQuasiPoly q q s = 1` iff `(s : ℚ) * q` is an integer. -/
theorem ratIccQuasiPoly_self_eq_one_iff {q : ℚ} {s : ℤ} :
    ratIccQuasiPoly q q s = 1 ↔ (s : ℚ) * q ∈ Set.range ((↑) : ℤ → ℚ) := by
  rw [ratIccQuasiPoly_self_eq_ite, Set.mem_range, ← rat_den_eq_one_iff_exists_int]
  split_ifs <;> simp_all

/-- Dimension-0 evenness: `ratIccQuasiPoly q q (-s) = ratIccQuasiPoly q q s`. -/
theorem ratIccQuasiPoly_self_neg (q : ℚ) (s : ℤ) :
    ratIccQuasiPoly q q (-s) = ratIccQuasiPoly q q s := by
  simp only [ratIccQuasiPoly_def, Int.cast_neg, neg_mul, Int.floor_neg, Int.ceil_neg]; ring

/-- Reflection identity: `-ratIccQuasiPoly lo hi (-s) = ⌈s * hi⌉ - ⌊s * lo⌋ - 1`. -/
theorem neg_ratIccQuasiPoly_neg (lo hi : ℚ) (s : ℤ) :
    -ratIccQuasiPoly lo hi (-s) = ⌈(s : ℚ) * hi⌉ - ⌊(s : ℚ) * lo⌋ - 1 := by
  simp only [ratIccQuasiPoly_def, Int.cast_neg, neg_mul, Int.floor_neg, Int.ceil_neg]; ring

/-- **1D Ehrhart–Macdonald reciprocity**: for `lo < hi` and `s > 0`, `-ratIccQuasiPoly lo hi (-s)`
counts the strict interior lattice points in `(s * lo, s * hi)`. -/
theorem neg_ratIccQuasiPoly_neg_eq_ratIoo {lo hi : ℚ} (h : lo < hi) {s : ℤ} (hs : 0 < s) :
    -ratIccQuasiPoly lo hi (-s) = ((ratIooLatticeSet ((s : ℚ) * lo) ((s : ℚ) * hi)).ncard : ℤ) := by
  rw [neg_ratIccQuasiPoly_neg,
    ratIooLatticeSet_ncard_intCast (mul_lt_mul_of_pos_left h (by exact_mod_cast hs))]

/-- Dimension-1 reciprocity bounds: `0 ≤ -ratIccQuasiPoly lo hi (-s) ≤ ratIccQuasiPoly lo hi s`. -/
theorem neg_ratIccQuasiPoly_neg_bounds {lo hi : ℚ} (h : lo < hi) {s : ℤ} (hs : 0 < s) :
    0 ≤ -ratIccQuasiPoly lo hi (-s) ∧ -ratIccQuasiPoly lo hi (-s) ≤ ratIccQuasiPoly lo hi s := by
  rw [neg_ratIccQuasiPoly_neg_eq_ratIoo h hs, ratIccQuasiPoly_def,
    ← ratIccCount_intCast_of_le (mul_le_mul_of_nonneg_left h.le (by exact_mod_cast hs.le))]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr <|
    Set.ncard_le_ncard (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩) (finite_ratIccLatticeSet _ _)⟩

/-- Universal reciprocity magnitude bound: for `lo ≤ hi` and `0 ≤ s`,
`|ratIccQuasiPoly lo hi (-s)| ≤ ratIccQuasiPoly lo hi s`. -/
theorem abs_ratIccQuasiPoly_neg_le {lo hi : ℚ} (h : lo ≤ hi) {s : ℤ} (hs : 0 ≤ s) :
    |ratIccQuasiPoly lo hi (-s)| ≤ ratIccQuasiPoly lo hi s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [ratIccQuasiPoly_def]
  · rcases eq_or_lt_of_le h with rfl | hlt
    · rw [ratIccQuasiPoly_self_neg, abs_of_nonneg (by
        rw [ratIccQuasiPoly_self_eq_ite]; split_ifs <;> norm_num)]
    · obtain ⟨h0, hle⟩ := neg_ratIccQuasiPoly_neg_bounds hlt hpos
      rwa [abs_of_nonpos (by omega)]

/-- Canonical residue of `s : ℤ` modulo a positive natural `T` as an element of `Fin T`. -/
def intModFin (s : ℤ) {T : ℕ} (hT : 0 < T) : Fin T :=
  ⟨(s % (T : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (T : ℤ) := Nat.cast_pos.mpr hT
    have := Int.emod_nonneg s hpos.ne'; have := Int.emod_lt_of_pos s hpos; omega⟩

@[simp, grind =] lemma intModFin_val (s : ℤ) {T : ℕ} (hT : 0 < T) :
    (intModFin s hT).val = (s % (T : ℤ)).toNat := rfl

@[simp] lemma intModFin_natCast (s : ℕ) {T : ℕ} (hT : 0 < T) :
    intModFin (s : ℤ) hT = ⟨s % T, Nat.mod_lt s hT⟩ :=
  Fin.ext (by rw [intModFin_val, ← Int.natCast_emod, Int.toNat_natCast])

private lemma mul_eq_intCast_of_den_dvd {q : ℚ} {T : ℕ} (hdvd : q.den ∣ T) :
    ∃ K : ℤ, (K : ℚ) = (T : ℚ) * q :=
  ⟨((T / q.den : ℕ) : ℤ) * q.num, by
    have hnum : (q.den : ℚ) * q = (q.num : ℚ) := by
      conv_lhs => rhs; rw [← Rat.num_div_den q]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)
    rw [Int.cast_mul, Int.cast_natCast, ← hnum, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel hdvd]⟩

/-- Explicit constituent linear polynomial for residue `r : Fin T` of `[lo, hi]`. -/
noncomputable def ratIccConstituent (lo hi : ℚ) (T : ℕ) (r : Fin T) : ℚ[X] :=
  Polynomial.C (hi - lo) * Polynomial.X +
    Polynomial.C ((((⌊(r.val : ℚ) * hi⌋ : ℚ) - (r.val : ℚ) * hi) -
      ((⌈(r.val : ℚ) * lo⌉ : ℚ) - (r.val : ℚ) * lo)) + 1)

theorem ratIccConstituent_def (lo hi : ℚ) (T : ℕ) (r : Fin T) :
    ratIccConstituent lo hi T r = Polynomial.C (hi - lo) * Polynomial.X +
      Polynomial.C ((((⌊(r.val : ℚ) * hi⌋ : ℚ) - (r.val : ℚ) * hi) -
        ((⌈(r.val : ℚ) * lo⌉ : ℚ) - (r.val : ℚ) * lo)) + 1) := rfl

/-- When `0 < T` and `lo.den, hi.den ∣ T`, evaluating `ratIccConstituent` at `intModFin s hT`
recovers `ratIccQuasiPoly lo hi s` for every integer `s : ℤ`. -/
theorem eval_ratIccConstituent_int {lo hi : ℚ} {T : ℕ} (hT : 0 < T)
    (hlo : lo.den ∣ T) (hhi : hi.den ∣ T) (s : ℤ) :
    (ratIccConstituent lo hi T (intModFin s hT)).eval (s : ℚ) = (ratIccQuasiPoly lo hi s : ℚ) := by
  set r : ℤ := s % (T : ℤ); set m : ℤ := s / (T : ℤ)
  have hrQ : ((intModFin s hT).val : ℚ) = (r : ℚ) := by
    rw [intModFin_val]
    exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg s (Nat.cast_pos.mpr hT).ne')
  have hs_eq : (s : ℚ) = (m : ℚ) * (T : ℚ) + (r : ℚ) := by
    linarith [show (T : ℚ) * (m : ℚ) + (r : ℚ) = (s : ℚ) by
      exact_mod_cast Int.mul_ediv_add_emod s T]
  obtain ⟨Klo, hKlo⟩ := mul_eq_intCast_of_den_dvd hlo
  obtain ⟨Khi, hKhi⟩ := mul_eq_intCast_of_den_dvd hhi
  have hfloor : ⌊(s : ℚ) * hi⌋ = m * Khi + ⌊(r : ℚ) * hi⌋ := by
    rw [show (s : ℚ) * hi = ((m * Khi : ℤ) : ℚ) + (r : ℚ) * hi by
      push_cast; rw [hKhi, hs_eq]; ring, Int.floor_intCast_add]
  have hceil : ⌈(s : ℚ) * lo⌉ = m * Klo + ⌈(r : ℚ) * lo⌉ := by
    rw [show (s : ℚ) * lo = ((m * Klo : ℤ) : ℚ) + (r : ℚ) * lo by
      push_cast; rw [hKlo, hs_eq]; ring, Int.ceil_intCast_add]
  simp only [ratIccConstituent_def, ratIccQuasiPoly_def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, hrQ, hfloor, hceil]
  push_cast; rw [hKhi, hKlo, hs_eq]; ring

private lemma eval_ratIccConstituent_nat {lo hi : ℚ} (h : lo ≤ hi) {T : ℕ} (hT : 0 < T)
    (hlo : lo.den ∣ T) (hhi : hi.den ∣ T) (s : ℕ) :
    (ratIccCount ((s : ℚ) * lo) ((s : ℚ) * hi) : ℚ) =
      (ratIccConstituent lo hi T ⟨s % T, Nat.mod_lt s hT⟩).eval (s : ℚ) := by
  have hev := eval_ratIccConstituent_int hT hlo hhi (s : ℤ)
  rw [intModFin_natCast, ratIccQuasiPoly_natCast h s] at hev; simpa using hev.symm

/-- **1D rational Ehrhart quasi-polynomiality**: `s ↦ ratIccCount (s * lo) (s * hi)` is a
quasi-polynomial of period `Nat.lcm lo.den hi.den`. -/
theorem isQuasiPolynomialOfPeriod_ratIccCount {lo hi : ℚ} (h : lo ≤ hi) :
    IsQuasiPolynomialOfPeriod ℚ (Nat.lcm lo.den hi.den)
      (fun s : ℕ ↦ (ratIccCount ((s : ℚ) * lo) ((s : ℚ) * hi) : ℚ)) :=
  ⟨Nat.lcm_pos lo.den_pos hi.den_pos, ratIccConstituent lo hi _,
    eval_ratIccConstituent_nat h (Nat.lcm_pos lo.den_pos hi.den_pos)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)⟩

/-- Corollary: `s ↦ (ratIccCount (s * lo) (s * hi) : ℚ)` is a quasi-polynomial. -/
theorem isQuasiPolynomial_ratIccCount {lo hi : ℚ} (h : lo ≤ hi) :
    IsQuasiPolynomial ℚ (fun s : ℕ ↦ (ratIccCount ((s : ℚ) * lo) ((s : ℚ) * hi) : ℚ)) :=
  (isQuasiPolynomialOfPeriod_ratIccCount h).isQuasiPolynomial

/-- **Constituent-evaluation uniqueness bridge**: if `P : Fin T → ℚ[X]` (`T > 0`) eventually agrees
with `s ↦ ratIccCount (s * lo) (s * hi)` for `s ≥ N`, then evaluating `P` at `intModFin s hT`
recovers `ratIccQuasiPoly lo hi s` for every integer `s : ℤ`. -/
theorem constituent_eval_eq_ratIccQuasiPoly {lo hi : ℚ} (h : lo ≤ hi) {T N : ℕ} (hT : 0 < T)
    (P : Fin T → ℚ[X])
    (hP : ∀ s : ℕ, N ≤ s →
      (ratIccCount ((s : ℚ) * lo) ((s : ℚ) * hi) : ℚ) = (P ⟨s % T, Nat.mod_lt s hT⟩).eval (s : ℚ))
    (s : ℤ) : (P (intModFin s hT)).eval (s : ℚ) = (ratIccQuasiPoly lo hi s : ℚ) := by
  set T₀ := Nat.lcm lo.den hi.den; set M := T * T₀
  have hM : 0 < M := Nat.mul_pos hT (Nat.lcm_pos lo.den_pos hi.den_pos)
  let P_ext : Fin M → ℚ[X] := fun r ↦ P ⟨r.val % T, Nat.mod_lt _ hT⟩
  have hlo : lo.den ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) (dvd_mul_left T₀ T)
  have hhi : hi.den ∣ M := dvd_trans (Nat.dvd_lcm_right _ _) (dvd_mul_left T₀ T)
  have hPQ : P_ext = ratIccConstituent lo hi M :=
    EventuallyIsQuasiPolynomialOfPeriod.unique_constituents (N₂ := 0) hM P_ext _
      (fun n hn ↦ by
        rw [hP n hn]; congr 2; exact Fin.ext (Nat.mod_mod_of_dvd n (dvd_mul_right T T₀)).symm)
      (fun n _ ↦ eval_ratIccConstituent_nat h hM hlo hhi n)
  let rM : Fin M := intModFin s hM
  have hmod_eq : rM.val % T = (intModFin s hT).val := Int.natCast_inj.mp <| by
    rw [Int.natCast_emod,
      show (rM.val : ℤ) = s % (M : ℤ) from
        Int.toNat_of_nonneg (Int.emod_nonneg s (Nat.cast_pos.mpr hM).ne'),
      Int.emod_emod_of_dvd s (by exact_mod_cast dvd_mul_right T T₀)]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg s (Nat.cast_pos.mpr hT).ne')).symm
  rw [show intModFin s hT = ⟨rM.val % T, Nat.mod_lt _ hT⟩ from Fin.ext hmod_eq.symm,
    show P ⟨rM.val % T, Nat.mod_lt _ hT⟩ = ratIccConstituent lo hi M rM from congrFun hPQ rM]
  exact eval_ratIccConstituent_int hM hlo hhi s

/-- Negative-integer reciprocity bound for arbitrary constituent polynomials: if `P : Fin T → ℚ[X]`
eventually matches `ratIccCount (s * lo) (s * hi)` (`lo ≤ hi`), then for every `s : ℕ`,
`|(P (intModFin (-s) hT)).eval (-s)| ≤ ratIccCount (s * lo) (s * hi)`. -/
theorem abs_constituent_eval_neg_le {lo hi : ℚ} (h : lo ≤ hi) {T N : ℕ} (hT : 0 < T)
    (P : Fin T → ℚ[X])
    (hP : ∀ s : ℕ, N ≤ s →
      (ratIccCount ((s : ℚ) * lo) ((s : ℚ) * hi) : ℚ) = (P ⟨s % T, Nat.mod_lt s hT⟩).eval (s : ℚ))
    (s : ℕ) : |(P (intModFin (-(s : ℤ)) hT)).eval (-(s : ℚ))| ≤
      (ratIccCount ((s : ℚ) * lo) ((s : ℚ) * hi) : ℚ) := by
  have hev := constituent_eval_eq_ratIccQuasiPoly h hT P hP (-(s : ℤ))
  simp only [Int.cast_neg, Int.cast_natCast] at hev; rw [hev]
  exact_mod_cast (ratIccQuasiPoly_natCast h s ▸ abs_ratIccQuasiPoly_neg_le h (Int.natCast_nonneg s))
end QuasiPolyReciprocity

/-! ### Degree-$\le 1$ quasi-polynomial rescaling (Vergne's theorem for linear growth) -/

section VergneRescaling
/-- Exact Ehrhart count of the lattice interval `[0, N]`: `ehrCount [0, N] s = N * s + 1`. -/
theorem ehrCount_unitInterval_nat (N s : ℕ) :
    ehrCount {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (N : ℝ)} s = N * s + 1 := by
  have hbridge := ehrCount_ratIcc (lo := (0 : ℚ)) (hi := (N : ℚ)) (Nat.cast_nonneg N) s
  simp only [Rat.cast_zero, Rat.cast_natCast, mul_zero] at hbridge
  rw [hbridge, ratIccCount_eq_toNat, show (s : ℚ) * (N : ℚ) = ((N * s : ℕ) : ℚ) by
    push_cast; ring, Int.floor_natCast, Int.ceil_zero, sub_zero]; omega

/-- Direct linear-on-multiples Vergne rescaling along period `T`: if `f (m * T) = a * (m * T) + 1`
for all `m : ℕ` (`0 < T`), then `0 ≤ a`, `1 ≤ f T`, `a * T = (f T - 1 : ℕ)`, and
`f (T * s) = ehrCount [0, a * T] s` for all `s : ℕ`. -/
theorem vergne_rescaling_linear {f : ℕ → ℕ} {T : ℕ} (hT : 0 < T) {a : ℚ}
    (hf : ∀ m : ℕ, (f (m * T) : ℚ) = a * ((m * T : ℕ) : ℚ) + 1) :
    0 ≤ a ∧ 1 ≤ f T ∧ ((f T - 1 : ℕ) : ℚ) = a * (T : ℚ) ∧
      ∀ s : ℕ,
        f (T * s) = ehrCount {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ ((a * (T : ℚ) : ℚ) : ℝ)} s := by
  have ha_nn : 0 ≤ a := by_contra fun hneg ↦ by
    push Not at hneg; let m : ℕ := ⌈(1 : ℚ) / (-a * (T : ℚ))⌉.toNat + 1
    have := mul_gt_of_ceil_toNat 1 (mul_pos (neg_pos.mpr hneg) (Nat.cast_pos.mpr hT)) (le_refl m)
    have hm := hf m; rw [Nat.cast_mul] at hm; linarith [Nat.cast_nonneg (α := ℚ) (f (m * T))]
  have h1 : (f T : ℚ) = a * (T : ℚ) + 1 := by simpa using hf 1
  have hfT_ge : 1 ≤ f T := by
    exact_mod_cast (by rw [h1]; linarith [mul_nonneg ha_nn (Nat.cast_nonneg T)] : (1 : ℚ) ≤ f T)
  have hN : ((f T - 1 : ℕ) : ℚ) = a * (T : ℚ) := by rw [Nat.cast_sub hfT_ge, Nat.cast_one]; linarith
  refine ⟨ha_nn, hfT_ge, hN, fun s ↦ ?_⟩
  rw [show ((a * (T : ℚ) : ℚ) : ℝ) = ((f T - 1 : ℕ) : ℝ) by exact_mod_cast hN.symm,
    ehrCount_unitInterval_nat, mul_comm T s]
  exact_mod_cast (by rw [hf s, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hN, Nat.cast_one]; ring :
    (f (s * T) : ℚ) = (((f T - 1) * s + 1 : ℕ) : ℚ))

/-- **Vergne's rescaling along period `T`**: if `f 0 = 1` and `f` agrees with `P : Fin T → ℚ[X]`
with `(P 0).natDegree ≤ 1`, then `1 ≤ f T`, `(P 0).coeff 1 * T = f T - 1`, and
`f (T * s) = ehrCount [0, f T - 1] s` for all `s : ℕ`. -/
theorem vergne_rescaling_period {f : ℕ → ℕ} {T : ℕ} (hT : 0 < T) (P : Fin T → ℚ[X])
    (hP : ∀ s : ℕ, (f s : ℚ) = (P ⟨s % T, Nat.mod_lt s hT⟩).eval (s : ℚ))
    (hdeg : (P ⟨0, hT⟩).natDegree ≤ 1) (hf0 : f 0 = 1) :
    1 ≤ f T ∧ (P ⟨0, hT⟩).coeff 1 * (T : ℚ) = ((f T - 1 : ℕ) : ℚ) ∧
      ∀ s : ℕ, f (T * s) = ehrCount {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ ((f T - 1 : ℕ) : ℝ)} s := by
  set p := P ⟨0, hT⟩
  have hlin : ∀ x : ℚ, p.eval x = p.coeff 1 * x + p.coeff 0 := fun x ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]; simp [Finset.sum_range_succ]; ring
  have hc0 : p.coeff 0 = 1 := by
    have h0 := hP 0
    rw [show (⟨0 % T, Nat.mod_lt 0 hT⟩ : Fin T) = ⟨0, hT⟩ from Fin.ext (Nat.zero_mod T),
      hf0, Nat.cast_one, Nat.cast_zero, hlin 0, mul_zero, zero_add] at h0; exact h0.symm
  have hmult : ∀ m : ℕ, (f (m * T) : ℚ) = p.coeff 1 * ((m * T : ℕ) : ℚ) + 1 := fun m ↦ by
    have hm := hP (m * T)
    rwa [show (⟨(m * T) % T, Nat.mod_lt _ hT⟩ : Fin T) = ⟨0, hT⟩ from
      Fin.ext (Nat.mul_mod_left m T), hlin, hc0] at hm
  obtain ⟨_, hfT_ge, hN, hehr⟩ := vergne_rescaling_linear hT hmult
  refine ⟨hfT_ge, hN.symm, fun s ↦ ?_⟩
  have hR : ((p.coeff 1 * (T : ℚ) : ℚ) : ℝ) = ((f T - 1 : ℕ) : ℝ) := by exact_mod_cast hN.symm
  simpa [hR] using hehr s

/-- Vergne's rescaling with `k := T * a.den`: `0 < k`, `a * k ∈ ℕ`, and
`f (k * s) = ehrCount [0, a * k] s` for all `s : ℕ`. -/
theorem vergne_rescaling_mul_den {f : ℕ → ℕ} {T : ℕ} (hT : 0 < T) {a : ℚ}
    (hf : ∀ m : ℕ, (f (m * T) : ℚ) = a * ((m * T : ℕ) : ℚ) + 1) :
    let k : ℕ := T * a.den
    0 < k ∧ (∃ N : ℕ, (N : ℚ) = a * (k : ℚ)) ∧
      ∀ s : ℕ,
        f (k * s) = ehrCount {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ ((a * (k : ℚ) : ℚ) : ℝ)} s := by
  intro k; have hk : 0 < k := Nat.mul_pos hT a.den_pos
  obtain ⟨_, _, hN, hehr⟩ := vergne_rescaling_linear hk fun m ↦ by
    have := hf (m * a.den); rwa [show m * a.den * T = m * k by dsimp [k]; ring] at this
  exact ⟨hk, ⟨f k - 1, hN⟩, hehr⟩
end VergneRescaling

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses
/-- Coefficient vector representing `[1/5, s/3 + 1/5]` with `n = 2`. -/
def shiftedWitnessA : Fin 2 → ℚ := fun i ↦ if i = 0 then -1 else 1

theorem shiftedWitnessA_def : shiftedWitnessA = fun i ↦ if i = 0 then -1 else 1 := rfl

@[simp, grind =] lemma shiftedWitnessA_zero : shiftedWitnessA 0 = -1 := rfl

@[simp, grind =] lemma shiftedWitnessA_one : shiftedWitnessA 1 = 1 := rfl

/-- Dilation-slope vector representing `[1/5, s/3 + 1/5]` with `n = 2`. -/
def shiftedWitnessB : Fin 2 → ℚ := fun i ↦ if i = 0 then 0 else 1 / 3

theorem shiftedWitnessB_def : shiftedWitnessB = fun i ↦ if i = 0 then 0 else 1 / 3 := rfl

@[simp, grind =] lemma shiftedWitnessB_zero : shiftedWitnessB 0 = 0 := rfl

@[simp, grind =] lemma shiftedWitnessB_one : shiftedWitnessB 1 = 1 / 3 := rfl

/-- Constant-shift vector representing `[1/5, s/3 + 1/5]` with `n = 2`. -/
def shiftedWitnessC : Fin 2 → ℚ := fun i ↦ if i = 0 then -1 / 5 else 1 / 5

theorem shiftedWitnessC_def : shiftedWitnessC = fun i ↦ if i = 0 then -1 / 5 else 1 / 5 := rfl

@[simp, grind =] lemma shiftedWitnessC_zero : shiftedWitnessC 0 = -1 / 5 := rfl

@[simp, grind =] lemma shiftedWitnessC_one : shiftedWitnessC 1 = 1 / 5 := rfl

/-- Positive witness: `[1/5, s/3 + 1/5]` is represented as `shiftedPolytope1D` with `n = 2`. -/
theorem shiftedWitness1D_eq_Icc (s : ℕ) :
    shiftedPolytope1D shiftedWitnessA shiftedWitnessB shiftedWitnessC s =
      Set.Icc (1 / 5 : ℚ) ((s : ℚ) / 3 + 1 / 5) := by
  ext x; simp only [mem_shiftedPolytope1D_iff, Set.mem_Icc, Fin.forall_fin_two,
    shiftedWitnessA_zero, shiftedWitnessA_one, shiftedWitnessB_zero, shiftedWitnessB_one,
    shiftedWitnessC_zero, shiftedWitnessC_one]
  norm_num; intro _; rw [mul_one_div]

/-- Extended lattice-point count of `[1/5, s/3 + 1/5]` equals `ratIccCount`. -/
theorem shiftedWitness1D_countENat (s : ℕ) :
    shiftedCountENat1D shiftedWitnessA shiftedWitnessB shiftedWitnessC s =
      (ratIccCount (1 / 5 : ℚ) ((s : ℚ) / 3 + 1 / 5) : ENat) := by
  have hset := shiftedLatticeSet1D_eq_ratIcc_of_Icc (shiftedWitness1D_eq_Icc s)
  rw [shiftedCountENat1D_eq_coe_of_finite (hset ▸ finite_ratIccLatticeSet _ _),
    shiftedCount1D_eq_ratIccCount_of_Icc (shiftedWitness1D_eq_Icc s)]

/-- Concrete evaluation of the positive witness: `0` at `s = 0` and `1` at `s = 3`. -/
theorem shiftedWitness1D_values :
    shiftedCount1D shiftedWitnessA shiftedWitnessB shiftedWitnessC 0 = 0 ∧
      shiftedCount1D shiftedWitnessA shiftedWitnessB shiftedWitnessC 3 = 1 := by
  rw [shiftedCount1D_eq_ratIccCount_of_Icc (shiftedWitness1D_eq_Icc 0),
    shiftedCount1D_eq_ratIccCount_of_Icc (shiftedWitness1D_eq_Icc 3), ratIccCount_eq_toNat,
    ratIccCount_eq_toNat, show ⌈(1 / 5 : ℚ)⌉ = 1 from Int.ceil_eq_iff.mpr (by norm_num),
    show ⌊((0 : ℕ) : ℚ) / 3 + 1 / 5⌋ = 0 from Int.floor_eq_iff.mpr (by norm_num),
    show ⌊((3 : ℕ) : ℚ) / 3 + 1 / 5⌋ = 1 from Int.floor_eq_iff.mpr (by norm_num)]; norm_num

/-- Negative witness (`0 < L < 1`): `f s = s / 3 + (if Even s then 1 else 0)` has infinitely many
drops (`6m + 4`) and jumps of size `2` (`6m + 5`), so it has no 1D shifted representation. -/
theorem not_eventually_shiftedCountENat1D_ex {n : ℕ} (a b c : Fin n → ℚ) (s₁ : ℕ) :
    ¬ (∀ s ≥ s₁, shiftedCountENat1D a b c s = ((s / 3 + if Even s then 1 else 0 : ℕ) : ENat)) :=
  not_eventually_shiftedCountENat1D_of_jump_and_drop
    (fun N ↦ ⟨6 * N + 5, by omega, by
      simp only [show ¬ Even (6 * N + 5) by rw [Nat.even_iff]; omega, ↓reduceIte,
        show Even (6 * N + 5 + 1) from ⟨3 * N + 3, by omega⟩]; omega⟩)
    (fun N ↦ ⟨6 * N + 4, by omega, by
      simp only [show Even (6 * N + 4) from ⟨3 * N + 2, by omega⟩, ↓reduceIte,
        show ¬ Even (6 * N + 4 + 1) by rw [Nat.even_iff]; omega]; omega⟩) a b c s₁

/-- Negative witness (`L = 1`): `g s = s + (if Even s then 2 else 0)` has slope `1` and infinitely
many strict drops, illustrating `not_eventually_shiftedCountENat1D_of_slope_ge_one`. -/
theorem not_eventually_shiftedCountENat1D_slope_one_ex {n : ℕ} (a b c : Fin n → ℚ) (s₁ : ℕ) :
    ¬ (∀ s ≥ s₁, shiftedCountENat1D a b c s = ((s + if Even s then 2 else 0 : ℕ) : ENat)) :=
  not_eventually_shiftedCountENat1D_of_slope_ge_one (L := 1) (M := 2) le_rfl
    (fun s ↦ by split_ifs <;> simp)
    (fun N ↦ ⟨2 * N, by omega, by
      simp only [show Even (2 * N) from ⟨N, by omega⟩, ↓reduceIte,
        show ¬ Even (2 * N + 1) by rw [Nat.even_iff]; omega]; omega⟩) a b c s₁

/-- Although `f s = s / 3 + (if Even s then 1 else 0)` admits no 1D shifted rational polytope
representation, rescaling by period `6` yields the lattice Ehrhart polynomial of `[0, 2]`. -/
theorem vergne_rescaling_witness (s : ℕ) :
    (6 * s) / 3 + (if Even (6 * s) then 1 else 0) =
      ehrCount {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (2 : ℝ)} s := by
  rw [show ehrCount {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (2 : ℝ)} s = 2 * s + 1 by
    simpa using ehrCount_unitInterval_nat 2 s]
  simp only [show Even (6 * s) from ⟨3 * s, by omega⟩, ↓reduceIte]; omega
end Witnesses

end LatticePolytope
