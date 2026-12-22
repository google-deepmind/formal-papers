module

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Ternary Cylinders, Ahlfors Regularity, and Hausdorff Equivalence for the Cantor Measure

Cylindrical decomposition, gap separation, Ahlfors--David regularity, exact Hausdorff dimension,
and two-sided Hausdorff measure equivalence for the canonical Cantor--Lebesgue measure
`TauCeti.cantorStieltjesFunction.measure` on the middle-thirds Cantor set `cantorSet`.

## Main declarations

- `cantorDim`, `cantorDim_def`, `cantorDim_pos`, `cantorDim_lt_one`, `three_rpow_cantorDim`,
  `three_pow_rpow_cantorDim`, `three_rpow_nat_mul_cantorDim`, `inv_three_pow_rpow_cantorDim`
- `cantorWordVal`, `cantorCylinder`, `mem_cantorCylinder_iff_cantorSetEquivNatToBool`,
  `mem_cantorSet_inter_cantorCylinder_iff`, `inv_three_pow_le_abs_sub_of_mem_cantorCylinder`,
  `disjoint_cantorCylinder_of_ne`, `ediam_cantorCylinder`
- `cantorMeasure_inter_cantorSet`, `cantorMeasure_cantorCylinder`,
  `cantorMeasureReal_cantorCylinder`, `cantorMeasure_cantorCylinder_eq_rpow`,
  `cantorMeasure_cantorSet`, `cantorMeasure_range_ratCast`
- `cantorPrefix`, `cantorCylinder_subset_of_prefix`, `cantorCylinder_prefix_antitone`,
  `mem_cantorCylinder_cantorPrefix`, `cantorSet_subset_iUnion_cantorCylinder`,
  `cantorCylinder_cantorPrefix_subset_ball`, `cantorCylinder_cantorPrefix_subset_closedBall`,
  `exists_cantorCylinder_subset_ball`
- `le_cantorMeasure_ball`, `cantorMeasure_ball_le`, `le_cantorMeasure_closedBall`,
  `cantorMeasure_closedBall_le`, `cantorMeasureReal_ball_lower_bound`,
  `cantorMeasureReal_ball_upper_bound`, `cantorMeasureReal_closedBall_lower_bound`,
  `cantorMeasureReal_closedBall_upper_bound`, `isAhlforsRegularUpTo_cantorMeasure`,
  `isUnifLocAhlforsRegularOn_cantorMeasure`, `isAhlforsDavidRegularSet_cantorSet`
- `dimH_cantorSet`, `cantorMeasure_le_hausdorffMeasure`, `hausdorffMeasure_le_cantorMeasure`,
  `hausdorffMeasure_cantorSet_pos`, `hausdorffMeasure_cantorSet_lt_top`,
  `cantorMeasure_eq_zero_iff_hausdorffMeasure_eq_zero`,
  `hausdorffMeasure_cantorSet_diff_eq_zero_of_cantorMeasure_eq_one`,
  `hausdorffMeasure_eq_cantorSet_of_cantorMeasure_eq_one`
- `one_mem_cantorSet`, `half_notMem_cantorSet`
-/

@[expose] public section

open Filter Metric Real Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Cantor Hausdorff Dimension -/

section CantorDimension

/-- The Hausdorff dimension $\gamma = \log 2 / \log 3$ of the middle-thirds Cantor set. -/
noncomputable def cantorDim : ℝ := Real.log 2 / Real.log 3

/-- Definitional unfolding of `MeasureTheory.cantorDim`. -/
theorem cantorDim_def : cantorDim = Real.log 2 / Real.log 3 := rfl

/-- The Cantor dimension is strictly positive: $0 < \log 2 / \log 3$. -/
theorem cantorDim_pos : 0 < cantorDim :=
  div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num))

/-- The Cantor dimension is nonnegative. -/
theorem cantorDim_nonneg : 0 ≤ cantorDim := cantorDim_pos.le

/-- The Cantor dimension is strictly less than $1$: $\log 2 / \log 3 < 1$. -/
theorem cantorDim_lt_one : cantorDim < 1 :=
  (div_lt_one (Real.log_pos (by norm_num))).mpr (Real.log_lt_log two_pos (by norm_num))

/-- Scaling identity $3^\gamma = 2$. -/
@[simp, grind =] theorem three_rpow_cantorDim : (3 : ℝ) ^ cantorDim = 2 := by
  rw [cantorDim_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log two_pos]

/-- Power scaling identity $(3^n)^\gamma = 2^n$. -/
@[simp, grind =] theorem three_pow_rpow_cantorDim (n : ℕ) :
    ((3 : ℝ) ^ n) ^ cantorDim = (2 : ℝ) ^ n := by
  rw [← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), three_rpow_cantorDim, Real.rpow_natCast]

/-- Real-exponent scaling identity $3^{n \gamma} = 2^n$. -/
@[simp, grind =] theorem three_rpow_nat_mul_cantorDim (n : ℕ) :
    (3 : ℝ) ^ ((n : ℝ) * cantorDim) = (2 : ℝ) ^ n := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, three_pow_rpow_cantorDim]

/-- Inverse power scaling identity $(3^{-n})^\gamma = 2^{-n}$. -/
@[simp, grind =] theorem inv_three_pow_rpow_cantorDim (n : ℕ) :
    (((3 : ℝ) ^ n)⁻¹) ^ cantorDim = ((2 : ℝ) ^ n)⁻¹ := by
  rw [Real.inv_rpow (by positivity), three_pow_rpow_cantorDim]

end CantorDimension

/-! ### Finite Ternary Words, Cylinders, and Gap Separation -/

section CantorCylinders

/-- Left endpoint $\sum_{i=0}^{n-1} (2 w_i) / 3^{i+1}$ of the ternary cylinder indexed by
$w : \mathrm{Fin}\ n \to \mathrm{Bool}$. -/
noncomputable def cantorWordVal {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, (if w i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i.val + 1)

/-- Definitional unfolding of `MeasureTheory.cantorWordVal`. -/
theorem cantorWordVal_def {n : ℕ} (w : Fin n → Bool) :
    cantorWordVal w = ∑ i : Fin n, (if w i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i.val + 1) := rfl

@[simp, grind =] theorem cantorWordVal_zero (w : Fin 0 → Bool) : cantorWordVal w = 0 := by
  simp [cantorWordVal]

/-- Closed ternary cylinder $I_w = [\mathrm{val}(w), \mathrm{val}(w) + 3^{-n}]$ of level $n$. -/
noncomputable def cantorCylinder {n : ℕ} (w : Fin n → Bool) : Set ℝ :=
  Set.Icc (cantorWordVal w) (cantorWordVal w + ((3 : ℝ) ^ n)⁻¹)

/-- Definitional unfolding of `MeasureTheory.cantorCylinder`. -/
theorem cantorCylinder_def {n : ℕ} (w : Fin n → Bool) :
    cantorCylinder w = Set.Icc (cantorWordVal w) (cantorWordVal w + ((3 : ℝ) ^ n)⁻¹) := rfl

@[simp, grind =] theorem cantorCylinder_zero (w : Fin 0 → Bool) :
    cantorCylinder w = Set.Icc 0 1 := by simp [cantorCylinder]

private def extendWord {n : ℕ} (w : Fin n → Bool) (b : Bool) : ℕ → Bool :=
  fun k ↦ if h : k < n then w ⟨k, h⟩ else b

private lemma sum_ofDigitsTerm_eq_cantorWordVal {n : ℕ} {w : Fin n → Bool} {s : ℕ → Bool}
    (hs : ∀ i : Fin n, s i.val = w i) :
    ∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun k ↦ cond (s k) (2 : Fin 3) 0) i =
      cantorWordVal w := by
  rw [cantorWordVal_def]; simp_rw [← hs]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if s k then (2 : ℝ) else 0) / (3 : ℝ) ^ (k + 1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.ofDigitsTerm, div_eq_mul_inv]; cases s i <;> simp

private lemma cantorSetEquivNatToBool_symm_eq_cantorWordVal_add {n : ℕ} {w : Fin n → Bool}
    {s : ℕ → Bool} (hs : ∀ i : Fin n, s i.val = w i) :
    (cantorSetEquivNatToBool.symm s : ℝ) = cantorWordVal w +
      ((3 : ℝ) ^ n)⁻¹ * Real.ofDigits (fun i ↦ cond (s (i + n)) (2 : Fin 3) 0) := by
  change Real.ofDigits (fun k ↦ cond (s k) (2 : Fin 3) 0) = _
  rw [Real.ofDigits_eq_sum_add_ofDigits _ n, sum_ofDigitsTerm_eq_cantorWordVal hs, Nat.cast_ofNat]

private lemma cantorSetEquivNatToBool_symm_extendFalse {n : ℕ} (w : Fin n → Bool) :
    (cantorSetEquivNatToBool.symm (extendWord w false) : ℝ) = cantorWordVal w := by
  rw [cantorSetEquivNatToBool_symm_eq_cantorWordVal_add (w := w)
    (fun i ↦ by simp [extendWord, i.isLt])]
  have htail : (fun i : ℕ ↦ cond (extendWord w false (i + n)) (2 : Fin 3) 0) = fun _ ↦ 0 := by
    funext i; simp [extendWord]
  rw [htail, Real.ofDigits_const_zero, mul_zero, add_zero]

private lemma cantorSetEquivNatToBool_symm_extendTrue {n : ℕ} (w : Fin n → Bool) :
    (cantorSetEquivNatToBool.symm (extendWord w true) : ℝ) =
      cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ := by
  rw [cantorSetEquivNatToBool_symm_eq_cantorWordVal_add (w := w)
    (fun i ↦ by simp [extendWord, i.isLt])]
  have htail : (fun i : ℕ ↦ cond (extendWord w true (i + n)) (2 : Fin 3) 0) =
      fun _ ↦ Fin.last 2 := by funext i; simp [extendWord]
  rw [htail, Real.ofDigits_const_last_eq_one, mul_one]

private lemma cantorSetEquivNatToBool_symm_mem_cantorCylinder {n : ℕ} {w : Fin n → Bool}
    {s : ℕ → Bool} (hs : ∀ i : Fin n, s i.val = w i) :
    (cantorSetEquivNatToBool.symm s : ℝ) ∈ cantorCylinder w := by
  rw [cantorCylinder_def, Set.mem_Icc, cantorSetEquivNatToBool_symm_eq_cantorWordVal_add hs]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.ofDigits_nonneg _)),
    add_le_add_right (mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)) _⟩

private lemma extendWord_mem_cantorCylinder_of_prefix {m n : ℕ} {w₁ : Fin m → Bool}
    {w₂ : Fin n → Bool} (hmn : m ≤ n) (hp : ∀ i : Fin m, w₁ i = w₂ (Fin.castLE hmn i))
    (b : Bool) : (cantorSetEquivNatToBool.symm (extendWord w₂ b) : ℝ) ∈ cantorCylinder w₁ :=
  cantorSetEquivNatToBool_symm_mem_cantorCylinder fun i ↦ by
    simp only [extendWord, lt_of_lt_of_le i.isLt hmn, ↓reduceDIte]; exact (hp i).symm

/-- The left endpoint of a ternary cylinder belongs to `cantorSet`. -/
theorem cantorWordVal_mem_cantorSet {n : ℕ} (w : Fin n → Bool) :
    cantorWordVal w ∈ cantorSet :=
  cantorSetEquivNatToBool_symm_extendFalse w ▸ (cantorSetEquivNatToBool.symm _).property

/-- The right endpoint of a ternary cylinder belongs to `cantorSet`. -/
theorem cantorWordVal_add_inv_pow_mem_cantorSet {n : ℕ} (w : Fin n → Bool) :
    cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ ∈ cantorSet :=
  cantorSetEquivNatToBool_symm_extendTrue w ▸ (cantorSetEquivNatToBool.symm _).property

/-- Every ternary cylinder left endpoint is nonnegative. -/
theorem cantorWordVal_nonneg {n : ℕ} (w : Fin n → Bool) : 0 ≤ cantorWordVal w :=
  (cantorSet_subset_unitInterval (cantorWordVal_mem_cantorSet w)).1

/-- Every ternary cylinder right endpoint is at most $1$. -/
theorem cantorWordVal_add_inv_pow_le_one {n : ℕ} (w : Fin n → Bool) :
    cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ ≤ 1 :=
  (cantorSet_subset_unitInterval (cantorWordVal_add_inv_pow_mem_cantorSet w)).2

/-- Extending a finite word does not decrease its cylinder left endpoint. -/
theorem cantorWordVal_le_of_prefix {m n : ℕ} {w₁ : Fin m → Bool} {w₂ : Fin n → Bool}
    (hmn : m ≤ n) (hp : ∀ i : Fin m, w₁ i = w₂ (Fin.castLE hmn i)) :
    cantorWordVal w₁ ≤ cantorWordVal w₂ := by
  have h := extendWord_mem_cantorCylinder_of_prefix hmn hp false
  rw [cantorSetEquivNatToBool_symm_extendFalse] at h; exact h.1

/-- Extending a finite word does not increase its cylinder right endpoint. -/
theorem le_cantorWordVal_add_inv_pow_of_prefix {m n : ℕ} {w₁ : Fin m → Bool} {w₂ : Fin n → Bool}
    (hmn : m ≤ n) (hp : ∀ i : Fin m, w₁ i = w₂ (Fin.castLE hmn i)) :
    cantorWordVal w₂ + ((3 : ℝ) ^ n)⁻¹ ≤ cantorWordVal w₁ + ((3 : ℝ) ^ m)⁻¹ := by
  have h := extendWord_mem_cantorCylinder_of_prefix hmn hp true
  rw [cantorSetEquivNatToBool_symm_extendTrue] at h; exact h.2

/-- Every ternary cylinder is closed. -/
theorem isClosed_cantorCylinder {n : ℕ} (w : Fin n → Bool) : IsClosed (cantorCylinder w) :=
  isClosed_Icc

/-- Every ternary cylinder is compact. -/
theorem isCompact_cantorCylinder {n : ℕ} (w : Fin n → Bool) : IsCompact (cantorCylinder w) :=
  isCompact_Icc

/-- Every ternary cylinder is Borel measurable. -/
theorem measurableSet_cantorCylinder {n : ℕ} (w : Fin n → Bool) :
    MeasurableSet (cantorCylinder w) := measurableSet_Icc

/-- Every ternary cylinder is contained in $[0, 1]$. -/
theorem cantorCylinder_subset_Icc {n : ℕ} (w : Fin n → Bool) : cantorCylinder w ⊆ Set.Icc 0 1 :=
  Set.Icc_subset_Icc (cantorWordVal_nonneg w) (cantorWordVal_add_inv_pow_le_one w)

/-- The left endpoint belongs to its ternary cylinder. -/
theorem cantorWordVal_mem_cantorCylinder {n : ℕ} (w : Fin n → Bool) :
    cantorWordVal w ∈ cantorCylinder w := ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩

/-- The right endpoint belongs to its ternary cylinder. -/
theorem cantorWordVal_add_mem_cantorCylinder {n : ℕ} (w : Fin n → Bool) :
    cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ ∈ cantorCylinder w :=
  ⟨le_add_of_nonneg_right (by positivity), le_rfl⟩

/-- Any two points in the same level-$n$ ternary cylinder are within distance $3^{-n}$. -/
theorem abs_sub_le_inv_three_pow_of_mem_cantorCylinder {n : ℕ} {w : Fin n → Bool} {x y : ℝ}
    (hx : x ∈ cantorCylinder w) (hy : y ∈ cantorCylinder w) : |x - y| ≤ ((3 : ℝ) ^ n)⁻¹ := by
  rw [cantorCylinder_def, Set.mem_Icc] at hx hy
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The extended diameter of a level-$n$ ternary cylinder equals $3^{-n}$. -/
@[simp, grind =]
theorem ediam_cantorCylinder {n : ℕ} (w : Fin n → Bool) :
    Metric.ediam (cantorCylinder w) = ENNReal.ofReal (((3 : ℝ) ^ n)⁻¹) := by
  refine le_antisymm (Metric.ediam_le fun x hx y hy ↦ ?_) ?_
  · rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_inv_three_pow_of_mem_cantorCylinder hx hy)
  · have h := Metric.edist_le_ediam_of_mem (cantorWordVal_add_mem_cantorCylinder w)
      (cantorWordVal_mem_cantorCylinder w)
    rw [edist_dist, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)] at h
    exact h

/-- Gap separation for distinct level-$n$ ternary cylinders: points in distinct cylinders of level
$n$ are separated by at least $3^{-n}$. -/
theorem inv_three_pow_le_abs_sub_of_mem_cantorCylinder {n : ℕ} {w₁ w₂ : Fin n → Bool}
    (hne : w₁ ≠ w₂) {x y : ℝ} (hx : x ∈ cantorCylinder w₁) (hy : y ∈ cantorCylinder w₂) :
    ((3 : ℝ) ^ n)⁻¹ ≤ |x - y| := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < n, w₁ ⟨k, hk⟩ ≠ w₂ ⟨k, hk⟩ := by
    by_contra! hall; exact hne (funext fun i ↦ hall i.val i.isLt)
  set k := Nat.find hex
  obtain ⟨hk, hkne⟩ : ∃ hk : k < n, w₁ ⟨k, hk⟩ ≠ w₂ ⟨k, hk⟩ := Nat.find_spec hex
  have hmin : ∀ i < k, ∀ hi : i < n, w₁ ⟨i, hi⟩ = w₂ ⟨i, hi⟩ := fun i hik hi ↦ by
    by_contra hne'; exact Nat.find_min hex hik ⟨hi, hne'⟩
  have hgap : ∀ {u v : Fin n → Bool} {a b : ℝ},
      (∀ i < k, ∀ hi : i < n, u ⟨i, hi⟩ = v ⟨i, hi⟩) →
      u ⟨k, hk⟩ = false → v ⟨k, hk⟩ = true →
      a ∈ cantorCylinder u → b ∈ cantorCylinder v → ((3 : ℝ) ^ n)⁻¹ ≤ |a - b| := by
    intro u v a b hpre hu hv ha hb
    have hagree : ∀ i < k, cond (extendWord u true i) (2 : Fin 3) 0 =
        cond (extendWord v false i) (2 : Fin 3) 0 := fun i hik ↦ by
      simp [extendWord, hik.trans hk, hpre i hik (hik.trans hk)]
    have hof := Real.ofDigits_add_le_ofDigits (fun i hi ↦ (hagree i hi).le)
    have hku : cond (extendWord u true k) (2 : Fin 3) 0 = 0 := by simp [extendWord, hk, hu]
    have hkv : cond (extendWord v false k) (2 : Fin 3) 0 = 2 := by simp [extendWord, hk, hv]
    rw [show Real.ofDigits (fun i ↦ cond (extendWord u true i) (2 : Fin 3) 0) =
          cantorWordVal u + ((3 : ℝ) ^ n)⁻¹ from cantorSetEquivNatToBool_symm_extendTrue u,
      show Real.ofDigits (fun i ↦ cond (extendWord v false i) (2 : Fin 3) 0) =
          cantorWordVal v from cantorSetEquivNatToBool_symm_extendFalse v, hku, hkv] at hof
    norm_num at hof
    have hpow : ((3 : ℝ) ^ n)⁻¹ ≤ ((3 : ℝ) ^ (k + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk))
    have hba : ((3 : ℝ) ^ n)⁻¹ ≤ b - a := by linarith [ha.2, hb.1]
    exact hba.trans (by rw [abs_sub_comm]; exact le_abs_self (b - a))
  cases h₁ : w₁ ⟨k, hk⟩ <;> cases h₂ : w₂ ⟨k, hk⟩
  · exact absurd (h₁.trans h₂.symm) hkne
  · exact hgap hmin h₁ h₂ hx hy
  · rw [abs_sub_comm]; exact hgap (fun i hik hi ↦ (hmin i hik hi).symm) h₂ h₁ hy hx
  · exact absurd (h₁.trans h₂.symm) hkne

/-- Distinct level-$n$ ternary cylinders are disjoint. -/
theorem disjoint_cantorCylinder_of_ne {n : ℕ} {w₁ w₂ : Fin n → Bool} (hne : w₁ ≠ w₂) :
    Disjoint (cantorCylinder w₁) (cantorCylinder w₂) := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
  have h := inv_three_pow_le_abs_sub_of_mem_cantorCylinder hne hx₁ hx₂
  rw [sub_self, abs_zero] at h
  linarith [show (0 : ℝ) < ((3 : ℝ) ^ n)⁻¹ by positivity]

/-- A point of `cantorSet` lies in `cantorCylinder w` if and only if the first $n$ binary digits
of its canonical code `cantorSetEquivNatToBool` match `w`. -/
@[simp, grind =]
theorem mem_cantorCylinder_iff_cantorSetEquivNatToBool {n : ℕ} {w : Fin n → Bool} {x : ℝ}
    (hx : x ∈ cantorSet) :
    x ∈ cantorCylinder w ↔ ∀ i : Fin n, cantorSetEquivNatToBool ⟨x, hx⟩ i.val = w i := by
  constructor
  · intro hxw
    let w' : Fin n → Bool := fun i ↦ cantorSetEquivNatToBool ⟨x, hx⟩ i.val
    have hxw' : x ∈ cantorCylinder w' := by
      simpa using cantorSetEquivNatToBool_symm_mem_cantorCylinder (w := w')
        (s := cantorSetEquivNatToBool ⟨x, hx⟩) (fun _ ↦ rfl)
    by_contra hne
    exact Set.disjoint_left.mp
      (disjoint_cantorCylinder_of_ne (fun h ↦ hne fun i ↦ congrFun h i)) hxw' hxw
  · intro hmatch
    simpa using cantorSetEquivNatToBool_symm_mem_cantorCylinder (w := w)
      (s := cantorSetEquivNatToBool ⟨x, hx⟩) hmatch

/-- Exact coding characterization of `cantorSet ∩ cantorCylinder w`. -/
theorem mem_cantorSet_inter_cantorCylinder_iff {n : ℕ} {w : Fin n → Bool} {x : ℝ} :
    x ∈ cantorSet ∩ cantorCylinder w ↔
      ∃ s : ℕ → Bool, (∀ i : Fin n, s i.val = w i) ∧ (cantorSetEquivNatToBool.symm s : ℝ) = x :=
  ⟨fun ⟨hx, hxw⟩ ↦ ⟨cantorSetEquivNatToBool ⟨x, hx⟩,
      (mem_cantorCylinder_iff_cantorSetEquivNatToBool hx).mp hxw, by simp⟩,
    fun ⟨s, hs, h⟩ ↦ h ▸ ⟨(cantorSetEquivNatToBool.symm s).property,
      cantorSetEquivNatToBool_symm_mem_cantorCylinder hs⟩⟩

end CantorCylinders

/-! ### Cantor Measure of Cylinders, the Cantor Set, and Rationals -/

section CantorMeasureCylinders

/-- Intersecting any set with `cantorSet` preserves its Cantor measure, since the Cantor measure
is concentrated on `cantorSet`. -/
@[simp, grind =]
theorem cantorMeasure_inter_cantorSet (s : Set ℝ) :
    TauCeti.cantorStieltjesFunction.measure (cantorSet ∩ s) =
      TauCeti.cantorStieltjesFunction.measure s := by
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  have hsub : s ⊆ cantorSet ∩ s ∪ cantorSetᶜ := fun x hx ↦ by
    by_cases h : x ∈ cantorSet <;> simp [h, hx]
  calc TauCeti.cantorStieltjesFunction.measure s
      ≤ TauCeti.cantorStieltjesFunction.measure (cantorSet ∩ s) +
          TauCeti.cantorStieltjesFunction.measure cantorSetᶜ :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = TauCeti.cantorStieltjesFunction.measure (cantorSet ∩ s) := by
        rw [TauCeti.cantorStieltjesFunction_measure_compl_cantorSet, add_zero]

/-- The Cantor measure of a level-$n$ ternary cylinder equals $2^{-n}$. -/
@[simp, grind =]
theorem cantorMeasure_cantorCylinder {n : ℕ} (w : Fin n → Bool) :
    TauCeti.cantorStieltjesFunction.measure (cantorCylinder w) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [cantorCylinder_def, StieltjesFunction.measure_Icc, TauCeti.coe_cantorStieltjesFunction,
    TauCeti.continuous_cantorFunction.continuousWithinAt.leftLim_eq,
    ← cantorSetEquivNatToBool_symm_extendTrue w, ← cantorSetEquivNatToBool_symm_extendFalse w,
    TauCeti.cantorFunction_cantorSetEquivNatToBool_symm,
    TauCeti.cantorFunction_cantorSetEquivNatToBool_symm,
    Real.ofDigits_eq_sum_add_ofDigits (fun k ↦ cond (extendWord w true k) (1 : Fin 2) 0) n,
    Real.ofDigits_eq_sum_add_ofDigits (fun k ↦ cond (extendWord w false k) (1 : Fin 2) 0) n]
  have hsum : ∑ i ∈ Finset.range n,
        Real.ofDigitsTerm (fun k ↦ cond (extendWord w true k) (1 : Fin 2) 0) i =
      ∑ i ∈ Finset.range n,
        Real.ofDigitsTerm (fun k ↦ cond (extendWord w false k) (1 : Fin 2) 0) i :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp [Real.ofDigitsTerm, extendWord, Finset.mem_range.mp hi]
  have htrue : (fun i : ℕ ↦ cond (extendWord w true (i + n)) (1 : Fin 2) 0) =
      fun _ ↦ Fin.last 1 := by funext i; simp [extendWord]
  have hfalse : (fun i : ℕ ↦ cond (extendWord w false (i + n)) (1 : Fin 2) 0) = fun _ ↦ 0 := by
    funext i; simp [extendWord]
  rw [hsum, htrue, hfalse, Real.ofDigits_const_last_eq_one, Real.ofDigits_const_zero,
    mul_one, mul_zero, add_zero, add_sub_cancel_left, Nat.cast_ofNat,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- The real-valued Cantor measure of a level-$n$ ternary cylinder equals $2^{-n}$. -/
@[simp, grind =]
theorem cantorMeasureReal_cantorCylinder {n : ℕ} (w : Fin n → Bool) :
    TauCeti.cantorStieltjesFunction.measure.real (cantorCylinder w) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [measureReal_def, cantorMeasure_cantorCylinder]
  simp

/-- The Cantor measure of a level-$n$ cylinder equals $(3^{-n})^\gamma$. -/
theorem cantorMeasure_cantorCylinder_eq_rpow {n : ℕ} (w : Fin n → Bool) :
    TauCeti.cantorStieltjesFunction.measure (cantorCylinder w) =
      ENNReal.ofReal ((((3 : ℝ) ^ n)⁻¹) ^ cantorDim) := by
  rw [cantorMeasure_cantorCylinder, inv_three_pow_rpow_cantorDim,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- The Cantor set has Cantor measure $1$. -/
@[simp, grind =]
theorem cantorMeasure_cantorSet : TauCeti.cantorStieltjesFunction.measure cantorSet = 1 := by
  simpa using cantorMeasure_inter_cantorSet Set.univ

/-- The rational numbers have Cantor measure $0$, since the Cantor measure is atomless. -/
@[simp, grind =]
theorem cantorMeasure_range_ratCast :
    TauCeti.cantorStieltjesFunction.measure (Set.range ((↑) : ℚ → ℝ)) = 0 :=
  (Set.countable_range _).measure_zero _

end CantorMeasureCylinders

/-! ### Prefix Nesting and Point Cylinders -/

section CantorPrefixes

/-- The length-$n$ ternary prefix of a point $x \in \mathrm{cantorSet}$. -/
noncomputable def cantorPrefix {n : ℕ} {x : ℝ} (hx : x ∈ cantorSet) : Fin n → Bool :=
  fun i ↦ cantorSetEquivNatToBool ⟨x, hx⟩ i.val

/-- Definitional unfolding of `MeasureTheory.cantorPrefix`. -/
theorem cantorPrefix_def {n : ℕ} {x : ℝ} (hx : x ∈ cantorSet) :
    cantorPrefix (n := n) hx = fun i ↦ cantorSetEquivNatToBool ⟨x, hx⟩ i.val := rfl

@[simp, grind =]
theorem cantorPrefix_apply {n : ℕ} {x : ℝ} (hx : x ∈ cantorSet) (i : Fin n) :
    cantorPrefix hx i = cantorSetEquivNatToBool ⟨x, hx⟩ i.val := rfl

/-- If $w_1$ is a prefix of $w_2$, then the cylinder of $w_2$ is contained in that of $w_1$. -/
theorem cantorCylinder_subset_of_prefix {m n : ℕ} {w₁ : Fin m → Bool} {w₂ : Fin n → Bool}
    (hmn : m ≤ n) (hp : ∀ i : Fin m, w₁ i = w₂ (Fin.castLE hmn i)) :
    cantorCylinder w₂ ⊆ cantorCylinder w₁ :=
  Set.Icc_subset_Icc (cantorWordVal_le_of_prefix hmn hp)
    (le_cantorWordVal_add_inv_pow_of_prefix hmn hp)

/-- The sequence of cylinders around a point $x \in \mathrm{cantorSet}$ is antitone in the level. -/
theorem cantorCylinder_prefix_antitone {x : ℝ} (hx : x ∈ cantorSet) :
    Antitone (fun n : ℕ ↦ cantorCylinder (cantorPrefix (n := n) hx)) :=
  fun _ _ hmn ↦ cantorCylinder_subset_of_prefix hmn fun _ ↦ rfl

/-- Every point $x \in \mathrm{cantorSet}$ lies in its level-$n$ prefix cylinder. -/
theorem mem_cantorCylinder_cantorPrefix {x : ℝ} (hx : x ∈ cantorSet) (n : ℕ) :
    x ∈ cantorCylinder (cantorPrefix (n := n) hx) :=
  (mem_cantorCylinder_iff_cantorSetEquivNatToBool hx).mpr fun _ ↦ rfl

/-- The level-$n$ ternary cylinders cover `cantorSet`. -/
theorem cantorSet_subset_iUnion_cantorCylinder (n : ℕ) :
    cantorSet ⊆ ⋃ w : Fin n → Bool, cantorCylinder w := fun _ hx ↦
  Set.mem_iUnion.mpr ⟨cantorPrefix hx, mem_cantorCylinder_cantorPrefix hx n⟩

/-- If $3^{-n} < r$, the level-$n$ cylinder around $x \in \mathrm{cantorSet}$ lies in
$B(x, r)$. -/
theorem cantorCylinder_cantorPrefix_subset_ball {x : ℝ} (hx : x ∈ cantorSet) {n : ℕ} {r : ℝ}
    (hr : ((3 : ℝ) ^ n)⁻¹ < r) :
    cantorCylinder (cantorPrefix (n := n) hx) ⊆ Metric.ball x r := fun _ hy ↦
  Metric.mem_ball.mpr <| Real.dist_eq _ _ ▸
    (abs_sub_le_inv_three_pow_of_mem_cantorCylinder hy
      (mem_cantorCylinder_cantorPrefix hx n)).trans_lt hr

/-- If $3^{-n} \le r$, the level-$n$ cylinder around $x \in \mathrm{cantorSet}$ lies in
$\overline{B}(x, r)$. -/
theorem cantorCylinder_cantorPrefix_subset_closedBall {x : ℝ} (hx : x ∈ cantorSet) {n : ℕ} {r : ℝ}
    (hr : ((3 : ℝ) ^ n)⁻¹ ≤ r) :
    cantorCylinder (cantorPrefix (n := n) hx) ⊆ Metric.closedBall x r := fun _ hy ↦
  Metric.mem_closedBall.mpr <| Real.dist_eq _ _ ▸
    (abs_sub_le_inv_three_pow_of_mem_cantorCylinder hy (mem_cantorCylinder_cantorPrefix hx n)).trans
      hr

private lemma mem_cantorCylinder_cantorPrefix_of_abs_sub_lt {x y : ℝ} (hx : x ∈ cantorSet)
    (hy : y ∈ cantorSet) {n : ℕ} (hxy : |y - x| < ((3 : ℝ) ^ n)⁻¹) :
    y ∈ cantorCylinder (cantorPrefix (n := n) hx) := by
  by_contra hnot
  have hne : cantorPrefix (n := n) hy ≠ cantorPrefix (n := n) hx := fun heq ↦
    hnot (heq ▸ mem_cantorCylinder_cantorPrefix hy n)
  linarith [inv_three_pow_le_abs_sub_of_mem_cantorCylinder hne
    (mem_cantorCylinder_cantorPrefix hy n) (mem_cantorCylinder_cantorPrefix hx n)]

/-- If $r < 3^{-n}$, then $\mathrm{cantorSet} \cap \overline{B}(x, r)$ is contained in the
level-$n$ cylinder around $x$. -/
theorem cantorSet_inter_closedBall_subset_cantorCylinder {x : ℝ} (hx : x ∈ cantorSet) {n : ℕ}
    {r : ℝ} (hr : r < ((3 : ℝ) ^ n)⁻¹) :
    cantorSet ∩ Metric.closedBall x r ⊆ cantorCylinder (cantorPrefix (n := n) hx) :=
  fun _ ⟨hy, hyB⟩ ↦ mem_cantorCylinder_cantorPrefix_of_abs_sub_lt hx hy
    ((Real.dist_eq _ _ ▸ Metric.mem_closedBall.mp hyB).trans_lt hr)

/-- If $r \le 3^{-n}$, then $\mathrm{cantorSet} \cap B(x, r)$ is contained in the level-$n$
cylinder around $x$. -/
theorem cantorSet_inter_ball_subset_cantorCylinder {x : ℝ} (hx : x ∈ cantorSet) {n : ℕ} {r : ℝ}
    (hr : r ≤ ((3 : ℝ) ^ n)⁻¹) :
    cantorSet ∩ Metric.ball x r ⊆ cantorCylinder (cantorPrefix (n := n) hx) :=
  fun _ ⟨hy, hyB⟩ ↦ mem_cantorCylinder_cantorPrefix_of_abs_sub_lt hx hy
    ((Real.dist_eq _ _ ▸ Metric.mem_ball.mp hyB).trans_le hr)

end CantorPrefixes

/-! ### Ahlfors Regularity, Dimension, and Hausdorff Measure Equivalence -/

section AhlforsAndHausdorff

private lemma tendsto_inv_three_pow : Tendsto (fun k : ℕ ↦ ((3 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
  simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (by norm_num : (3 : ℝ)⁻¹ < 1)

private lemma exists_nat_inv_three_pow_succ_lt_and_le {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    ∃ n : ℕ, ((3 : ℝ) ^ (n + 1))⁻¹ < r ∧ r ≤ ((3 : ℝ) ^ n)⁻¹ := by
  classical
  have hex : ∃ k : ℕ, ((3 : ℝ) ^ k)⁻¹ < r :=
    ((tendsto_order.mp tendsto_inv_three_pow).2 r hr₀).exists
  set m := Nat.find hex with hm_eq
  have hm : ((3 : ℝ) ^ m)⁻¹ < r := Nat.find_spec hex
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun h0 ↦ by
    rw [h0, pow_zero, inv_one] at hm; linarith
  refine ⟨n, by rwa [hn] at hm, not_lt.mp (Nat.find_min hex (by rw [← hm_eq, hn]; omega))⟩

private lemma exists_nat_inv_three_pow_succ_le_and_lt {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃ n : ℕ, ((3 : ℝ) ^ (n + 1))⁻¹ ≤ r ∧ r < ((3 : ℝ) ^ n)⁻¹ := by
  classical
  have hex : ∃ k : ℕ, ((3 : ℝ) ^ k)⁻¹ ≤ r :=
    let ⟨k, hk⟩ := ((tendsto_order.mp tendsto_inv_three_pow).2 r hr₀).exists; ⟨k, hk.le⟩
  set m := Nat.find hex with hm_eq
  have hm : ((3 : ℝ) ^ m)⁻¹ ≤ r := Nat.find_spec hex
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun h0 ↦ by
    rw [h0, pow_zero, inv_one] at hm; linarith
  refine ⟨n, by rwa [hn] at hm, not_le.mp (Nat.find_min hex (by rw [← hm_eq, hn]; omega))⟩

/-- For every $x \in \mathrm{cantorSet}$ and $0 < r \le 1$, there exist $n \in \mathbb{N}$ and a
level-$(n+1)$ word $w : \mathrm{Fin}\ (n + 1) \to \mathrm{Bool}$ such that
$x \in I_w \subseteq B(x, r)$ and $3^{-(n+1)} < r \le 3^{-n}$. -/
theorem exists_cantorCylinder_subset_ball {x : ℝ} (hx : x ∈ cantorSet) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    ∃ (n : ℕ) (w : Fin (n + 1) → Bool),
      x ∈ cantorCylinder w ∧ cantorCylinder w ⊆ Metric.ball x r ∧
        ((3 : ℝ) ^ (n + 1))⁻¹ < r ∧ r ≤ ((3 : ℝ) ^ n)⁻¹ := by
  obtain ⟨n, hlt, hle⟩ := exists_nat_inv_three_pow_succ_lt_and_le hr₀ hr₁
  exact ⟨n, cantorPrefix (n := n + 1) hx, mem_cantorCylinder_cantorPrefix hx (n + 1),
    cantorCylinder_cantorPrefix_subset_ball hx hlt, hlt, hle⟩

/-- Lower Ahlfors bound on open balls: for $x \in \mathrm{cantorSet}$ and $0 < r \le 3$,
$\frac{1}{2} r^\gamma \le \mu(B(x, r))$. -/
theorem le_cantorMeasure_ball {x : ℝ} (hx : x ∈ cantorSet) {r : ℝ} (hr₀ : 0 < r) (hr₃ : r ≤ 3) :
    ENNReal.ofReal ((1 / 2 : ℝ) * r ^ cantorDim) ≤
      TauCeti.cantorStieltjesFunction.measure (Metric.ball x r) := by
  by_cases hr₁ : r ≤ 1
  · obtain ⟨n, hlt, hle⟩ := exists_nat_inv_three_pow_succ_lt_and_le hr₀ hr₁
    refine le_trans ?_ (measure_mono (cantorCylinder_cantorPrefix_subset_ball hx hlt))
    rw [cantorMeasure_cantorCylinder_eq_rpow, inv_three_pow_rpow_cantorDim, pow_succ', mul_inv]
    have hrpow : r ^ cantorDim ≤ ((2 : ℝ) ^ n)⁻¹ :=
      inv_three_pow_rpow_cantorDim n ▸ Real.rpow_le_rpow hr₀.le hle cantorDim_nonneg
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hr₁
    have hsub : cantorSet ⊆ Metric.ball x r := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq]
      have hxI := cantorSet_subset_unitInterval hx
      have hyI := cantorSet_subset_unitInterval hy
      exact (abs_sub_le_iff.mpr ⟨by linarith [hxI.1, hyI.2], by linarith [hxI.2, hyI.1]⟩).trans_lt
        hr₁
    refine le_trans ?_ (cantorMeasure_cantorSet ▸ measure_mono hsub)
    rw [← ENNReal.ofReal_one]
    have hrpow : r ^ cantorDim ≤ 2 :=
      three_rpow_cantorDim ▸ Real.rpow_le_rpow hr₀.le hr₃ cantorDim_nonneg
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Lower Ahlfors bound on closed balls: for $x \in \mathrm{cantorSet}$ and $0 < r \le 3$,
$\frac{1}{2} r^\gamma \le \mu(\overline{B}(x, r))$. -/
theorem le_cantorMeasure_closedBall {x : ℝ} (hx : x ∈ cantorSet) {r : ℝ} (hr₀ : 0 < r)
    (hr₃ : r ≤ 3) :
    ENNReal.ofReal ((1 / 2 : ℝ) * r ^ cantorDim) ≤
      TauCeti.cantorStieltjesFunction.measure (Metric.closedBall x r) :=
  (le_cantorMeasure_ball hx hr₀ hr₃).trans (measure_mono Metric.ball_subset_closedBall)

/-- Upper Ahlfors bound on closed balls: for $x \in \mathrm{cantorSet}$ and $0 < r$,
$\mu(\overline{B}(x, r)) \le 2 r^\gamma$. -/
theorem cantorMeasure_closedBall_le {x : ℝ} (hx : x ∈ cantorSet) {r : ℝ} (hr₀ : 0 < r) :
    TauCeti.cantorStieltjesFunction.measure (Metric.closedBall x r) ≤
      ENNReal.ofReal (2 * r ^ cantorDim) := by
  by_cases hr₁ : r < 1
  · obtain ⟨n, hle, hlt⟩ := exists_nat_inv_three_pow_succ_le_and_lt hr₀ hr₁
    have hmeas : TauCeti.cantorStieltjesFunction.measure (Metric.closedBall x r) ≤
        TauCeti.cantorStieltjesFunction.measure (cantorCylinder (cantorPrefix (n := n) hx)) := by
      rw [← cantorMeasure_inter_cantorSet]
      exact measure_mono (cantorSet_inter_closedBall_subset_cantorCylinder hx hlt)
    refine hmeas.trans ?_
    rw [cantorMeasure_cantorCylinder_eq_rpow, inv_three_pow_rpow_cantorDim]
    have hrpow : ((2 : ℝ) ^ (n + 1))⁻¹ ≤ r ^ cantorDim :=
      inv_three_pow_rpow_cantorDim (n + 1) ▸ Real.rpow_le_rpow (by positivity) hle cantorDim_nonneg
    rw [pow_succ', mul_inv] at hrpow
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hr₁
    exact ((measure_mono (Set.subset_univ _)).trans_eq (by simp :
      TauCeti.cantorStieltjesFunction.measure Set.univ = ENNReal.ofReal 1)).trans
      (ENNReal.ofReal_le_ofReal (by linarith [Real.one_le_rpow hr₁ cantorDim_nonneg]))

/-- Upper Ahlfors bound on open balls: for $x \in \mathrm{cantorSet}$ and $0 < r$,
$\mu(B(x, r)) \le 2 r^\gamma$. -/
theorem cantorMeasure_ball_le {x : ℝ} (hx : x ∈ cantorSet) {r : ℝ} (hr₀ : 0 < r) :
    TauCeti.cantorStieltjesFunction.measure (Metric.ball x r) ≤
      ENNReal.ofReal (2 * r ^ cantorDim) :=
  (measure_mono Metric.ball_subset_closedBall).trans (cantorMeasure_closedBall_le hx hr₀)

/-- Real-valued lower Ahlfors bound on open balls: for $x \in \mathrm{cantorSet}$ and
$0 < r \le 3$, $\frac{1}{2} r^\gamma \le \mu_{\mathbb{R}}(B(x, r))$. -/
theorem cantorMeasureReal_ball_lower_bound {x : ℝ} (hx : x ∈ cantorSet) {r : ℝ}
    (hr₀ : 0 < r) (hr₃ : r ≤ 3) :
    (1 / 2 : ℝ) * r ^ cantorDim ≤
      TauCeti.cantorStieltjesFunction.measure.real (Metric.ball x r) :=
  (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (le_cantorMeasure_ball hx hr₀ hr₃)

/-- Real-valued upper Ahlfors bound on open balls: for $x \in \mathrm{cantorSet}$ and
$0 < r$, $\mu_{\mathbb{R}}(B(x, r)) \le 2 r^\gamma$. -/
theorem cantorMeasureReal_ball_upper_bound {x : ℝ} (hx : x ∈ cantorSet) {r : ℝ} (hr₀ : 0 < r) :
    TauCeti.cantorStieltjesFunction.measure.real (Metric.ball x r) ≤ 2 * r ^ cantorDim :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (cantorMeasure_ball_le hx hr₀)

/-- Real-valued lower Ahlfors bound on closed balls: for $x \in \mathrm{cantorSet}$ and
$0 < r \le 3$, $\frac{1}{2} r^\gamma \le \mu_{\mathbb{R}}(\overline{B}(x, r))$. -/
theorem cantorMeasureReal_closedBall_lower_bound {x : ℝ} (hx : x ∈ cantorSet) {r : ℝ}
    (hr₀ : 0 < r) (hr₃ : r ≤ 3) :
    (1 / 2 : ℝ) * r ^ cantorDim ≤
      TauCeti.cantorStieltjesFunction.measure.real (Metric.closedBall x r) :=
  (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (le_cantorMeasure_closedBall hx hr₀ hr₃)

/-- Real-valued upper Ahlfors bound on closed balls: for $x \in \mathrm{cantorSet}$ and
$0 < r$, $\mu_{\mathbb{R}}(\overline{B}(x, r)) \le 2 r^\gamma$. -/
theorem cantorMeasureReal_closedBall_upper_bound {x : ℝ} (hx : x ∈ cantorSet) {r : ℝ}
    (hr₀ : 0 < r) :
    TauCeti.cantorStieltjesFunction.measure.real (Metric.closedBall x r) ≤ 2 * r ^ cantorDim :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (cantorMeasure_closedBall_le hx hr₀)

/-- The Cantor measure is Ahlfors $(\gamma, 1/2, 2)$-regular on `cantorSet` up to scale $2$. -/
theorem isAhlforsRegularUpTo_cantorMeasure :
    IsAhlforsRegularUpTo TauCeti.cantorStieltjesFunction.measure cantorDim (1 / 2) 2
      (ENNReal.ofReal 2) cantorSet := by
  refine ⟨cantorDim_nonneg, by norm_num, two_pos, ENNReal.ofReal_pos.mpr two_pos,
    fun x hx r hr hr2 ↦ ?_⟩
  have hr_lt2 : r < 2 := (ENNReal.ofReal_lt_ofReal_iff two_pos).mp hr2
  rw [cantorMeasure_inter_cantorSet]
  exact ⟨le_cantorMeasure_closedBall hx hr (by linarith), cantorMeasure_closedBall_le hx hr⟩

/-- The Cantor measure is uniformly locally Ahlfors $\gamma$-regular on `cantorSet`. -/
theorem isUnifLocAhlforsRegularOn_cantorMeasure :
    IsUnifLocAhlforsRegularOn TauCeti.cantorStieltjesFunction.measure cantorDim cantorSet :=
  isAhlforsRegularUpTo_cantorMeasure.isUnifLocAhlforsRegularOn

/-- The middle-thirds Cantor set is an Ahlfors--David $\gamma$-regular set. -/
theorem isAhlforsDavidRegularSet_cantorSet : IsAhlforsDavidRegularSet cantorDim cantorSet :=
  isUnifLocAhlforsRegularOn_cantorMeasure.isAhlforsDavidRegularSet

/-- The exact Hausdorff dimension of the middle-thirds Cantor set is $\gamma = \log 2 / \log 3$. -/
@[simp, grind =]
theorem dimH_cantorSet : dimH cantorSet = ENNReal.ofReal cantorDim :=
  isAhlforsRegularUpTo_cantorMeasure.dimH_eq ⟨0, zero_mem_cantorSet⟩
    (cantorMeasure_cantorSet ▸ ENNReal.one_ne_top)

/-- Lower Hausdorff bound on subsets of `cantorSet`:
$\mu(A) \le 2\,\mu_{\mathrm{H}}^\gamma(A)$. -/
theorem cantorMeasure_le_hausdorffMeasure {A : Set ℝ} (hA : A ⊆ cantorSet) :
    TauCeti.cantorStieltjesFunction.measure A ≤ ENNReal.ofReal 2 * μH[cantorDim] A :=
  isAhlforsRegularUpTo_cantorMeasure.measure_le_hausdorffMeasure hA

/-- Upper Hausdorff bound on subsets of `cantorSet`:
$\mu_{\mathrm{H}}^\gamma(A) \le (2 \cdot 10^\gamma)\,\mu(A)$. -/
theorem hausdorffMeasure_le_cantorMeasure {A : Set ℝ} (hA : A ⊆ cantorSet) :
    μH[cantorDim] A ≤
      ENNReal.ofReal (2 * 10 ^ cantorDim) * TauCeti.cantorStieltjesFunction.measure A := by
  have hc_eq : (10 : ℝ) ^ cantorDim / (1 / 2 : ℝ) = 2 * 10 ^ cantorDim := by ring
  have hc0 : ENNReal.ofReal (2 * 10 ^ cantorDim) ≠ 0 := by positivity
  have hct : ENNReal.ofReal (2 * 10 ^ cantorDim) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct),
    A.measure_eq_iInf_isOpen TauCeti.cantorStieltjesFunction.measure]
  refine le_iInf fun U ↦ le_iInf fun hAU ↦ le_iInf fun hU ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct), mul_comm, ← hc_eq,
    ← cantorMeasure_inter_cantorSet U]
  exact isAhlforsRegularUpTo_cantorMeasure.hausdorffMeasure_le_measure_inter_of_isOpen hA hU hAU

/-- The $\gamma$-dimensional Hausdorff measure of `cantorSet` is strictly positive. -/
theorem hausdorffMeasure_cantorSet_pos : 0 < μH[cantorDim] cantorSet :=
  isAhlforsRegularUpTo_cantorMeasure.hausdorffMeasure_pos ⟨0, zero_mem_cantorSet⟩

/-- The $\gamma$-dimensional Hausdorff measure of `cantorSet` is finite. -/
theorem hausdorffMeasure_cantorSet_lt_top : μH[cantorDim] cantorSet < ⊤ :=
  isAhlforsRegularUpTo_cantorMeasure.hausdorffMeasure_lt_top
    (cantorMeasure_cantorSet ▸ ENNReal.one_ne_top)

/-- On subsets of `cantorSet`, Cantor-null and $\mathcal{H}^\gamma$-null coincide. -/
theorem cantorMeasure_eq_zero_iff_hausdorffMeasure_eq_zero {A : Set ℝ} (hA : A ⊆ cantorSet) :
    TauCeti.cantorStieltjesFunction.measure A = 0 ↔ μH[cantorDim] A = 0 :=
  ⟨fun hμ ↦ le_antisymm ((hausdorffMeasure_le_cantorMeasure hA).trans (by simp [hμ])) zero_le,
    fun hH ↦ le_antisymm ((cantorMeasure_le_hausdorffMeasure hA).trans (by simp [hH])) zero_le⟩

/-- For any measurable set $A \subseteq \mathbb{R}$ of full Cantor measure ($\mu(A) = 1$),
the complement $\mathrm{cantorSet} \setminus A$ has $\gamma$-dimensional Hausdorff measure zero. -/
theorem hausdorffMeasure_cantorSet_diff_eq_zero_of_cantorMeasure_eq_one {A : Set ℝ}
    (hA : MeasurableSet A) (hμ : TauCeti.cantorStieltjesFunction.measure A = 1) :
    μH[cantorDim] (cantorSet \ A) = 0 := by
  have hdiff : cantorSet \ A = cantorSet \ (cantorSet ∩ A) := by ext x; simp
  have hμ_inter : TauCeti.cantorStieltjesFunction.measure (cantorSet ∩ A) = 1 := by
    rw [cantorMeasure_inter_cantorSet, hμ]
  have hdiff_μ : TauCeti.cantorStieltjesFunction.measure (cantorSet \ A) = 0 := by
    rw [hdiff, measure_sdiff Set.inter_subset_left
      (isClosed_cantorSet.measurableSet.inter hA).nullMeasurableSet
      (hμ_inter ▸ ENNReal.one_ne_top), cantorMeasure_cantorSet, hμ_inter, tsub_self]
  exact (cantorMeasure_eq_zero_iff_hausdorffMeasure_eq_zero Set.sdiff_subset).mp hdiff_μ

/-- Any subset $A \subseteq \mathrm{cantorSet}$ of full Cantor measure ($\mu(A) = 1$) has the same
$\gamma$-dimensional Hausdorff measure as `cantorSet`. -/
theorem hausdorffMeasure_eq_cantorSet_of_cantorMeasure_eq_one {A : Set ℝ} (hA : A ⊆ cantorSet)
    (hμ : TauCeti.cantorStieltjesFunction.measure A = 1) :
    μH[cantorDim] A = μH[cantorDim] cantorSet := by
  refine le_antisymm (measure_mono hA) ?_
  obtain ⟨B, hAB, hBm, hHB⟩ := exists_measurable_superset μH[cantorDim] A
  let B' : Set ℝ := cantorSet ∩ B
  have hAB' : A ⊆ B' := Set.subset_inter hA hAB
  have hB'K : B' ⊆ cantorSet := Set.inter_subset_left
  have hB'm : MeasurableSet B' := isClosed_cantorSet.measurableSet.inter hBm
  have hμB' : TauCeti.cantorStieltjesFunction.measure B' = 1 :=
    le_antisymm ((measure_mono hB'K).trans_eq cantorMeasure_cantorSet) (hμ ▸ measure_mono hAB')
  have hdiff_H : μH[cantorDim] (cantorSet \ B') = 0 :=
    hausdorffMeasure_cantorSet_diff_eq_zero_of_cantorMeasure_eq_one hB'm hμB'
  have hHB' : μH[cantorDim] B' = μH[cantorDim] A :=
    le_antisymm ((measure_mono Set.inter_subset_right).trans_eq hHB) (measure_mono hAB')
  calc μH[cantorDim] cantorSet
      ≤ μH[cantorDim] (B' ∪ (cantorSet \ B')) :=
        measure_mono fun x hx ↦ by by_cases h : x ∈ B' <;> simp [h, hx]
    _ ≤ μH[cantorDim] B' + μH[cantorDim] (cantorSet \ B') := measure_union_le _ _
    _ = μH[cantorDim] A := by rw [hHB', hdiff_H, add_zero]

end AhlforsAndHausdorff

/-! ### Concrete Witnesses -/

section Witnesses

/-- $1$ belongs to the middle-thirds Cantor set. -/
theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  simpa using cantorWordVal_add_inv_pow_mem_cantorSet (fun _ : Fin 0 ↦ false)

/-- $1/2$ does not belong to the middle-thirds Cantor set (it lies in the removed middle third). -/
theorem half_notMem_cantorSet : (1 / 2 : ℝ) ∉ cantorSet := fun hmem ↦ by
  rcases Set.mem_iInter.mp hmem 1 with ⟨x, hx, _⟩ | ⟨x, hx, _⟩ <;> linarith [hx.1, hx.2]

end Witnesses

end MeasureTheory
