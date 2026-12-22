module
public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.SubcubeCount

/-!
# Graham's Special Bijection and the Bollobás--Leader--Radcliffe Theorem

This module proves Graham's special-bijection lemma on binary supports and establishes the
Bollobás--Leader--Radcliffe subcube isoperimetric theorem showing that the initial binary segment
$S^*_{k, n}$ simultaneously maximizes $m_q(S)$ among all $k$-element subsets of $\{0, 1\}^n$ for
every dimension $q$.

## Main definitions

* `PaperLib.Nat.IsSpecialBijection`: special bijections between equal-size natural intervals
  `Finset.Ico i₀ (i₀ + s)` and `Finset.Ico j₀ (j₀ + s)`.

## Main results

* `PaperLib.Nat.exists_isSpecialBijection_zero`: Graham's existence theorem for special bijections
  from $[0, s)$ to $[j_0, j_0 + s)$ ($j_0 > 0$).
* `PaperLib.Nat.IsSpecialBijection.sum_comp_popcount_le`,
  `PaperLib.Nat.IsSpecialBijection.sum_comp_popcount_lt`,
  `PaperLib.Nat.IsSpecialBijection.sum_popcountChoose_add_pred_le`,
  `PaperLib.Nat.sum_range_popcountChoose_add_pred_le_sum_Ico`: popcount and binomial-popcount
  summation inequalities.
* `PaperLib.Subcube.containedSubcubeCount_le_sum_popcountChoose`,
  `PaperLib.Subcube.containedSubcubeCount_le_initialBinFinset`,
  `PaperLib.Subcube.maxContainedSubcubeCount_eq_sum_popcountChoose`,
  `PaperLib.Subcube.card_edgeFinset_filter_le_initialBinFinset`: Bollobás--Leader--Radcliffe
  optimality and Hart's $q = 1$ edge-isoperimetric specialization.

## References

* B. Bollobás and A. J. Radcliffe, *Isoperimetric Inequalities for Faces of the Cube and the Grid*,
  European J. Combin. 11(4), 323–333 (1990), DOI: 10.1016/s0195-6698(13)80134-5.
* B. Bollobás and I. Leader, *Compressions and isoperimetric inequalities*, J. Combin. Theory
  Ser. A 56(1), 47–62 (1991), DOI: 10.1016/0097-3165(91)90021-8.
* B. Bollobás and I. Leader, *Edge-isoperimetric inequalities in the grid*, Combinatorica 11(4),
  299–314 (1991), DOI: 10.1007/bf01275667.
* K. Engel, *An Erdös-Ko-Rado theorem for the subcubes of a cube*, Combinatorica 4(2–3),
  133–140 (1984), DOI: 10.1007/bf02579213.
* S. Jukna, *Extremal Combinatorics*, Springer (2011), DOI: 10.1007/978-3-642-17364-6.
* Hans Ulrich Simon, *A Note on the Subcubes of the $n$-Cube*, arXiv:2405.19066 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

section SpecialBijectionDef

/-- For `i₀ < j₀`, the size-`s` intervals `Finset.Ico i₀ (i₀ + s)` and `Finset.Ico j₀ (j₀ + s)`
are disjoint if and only if `i₀ + s ≤ j₀`. -/
theorem disjoint_Ico_add_iff {i₀ j₀ s : ℕ} (hij : i₀ < j₀) :
    Disjoint (Finset.Ico i₀ (i₀ + s)) (Finset.Ico j₀ (j₀ + s)) ↔ i₀ + s ≤ j₀ := by
  rw [Finset.disjoint_left]
  constructor
  · intro hdisj
    by_contra hgt
    have hmem₁ : j₀ ∈ Finset.Ico i₀ (i₀ + s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hmem₂ : j₀ ∈ Finset.Ico j₀ (j₀ + s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact hdisj hmem₁ hmem₂
  · intro hle x hx₁ hx₂
    rw [Finset.mem_Ico] at hx₁ hx₂
    omega

/-- A bijection `P` between two equal-size natural intervals `Finset.Ico i₀ (i₀ + s)` and
`Finset.Ico j₀ (j₀ + s)` is *special* if it is pointwise popcount-nondecreasing, and pointwise
strictly popcount-increasing whenever `i₀ + s ≤ j₀`. -/
def IsSpecialBijection {i₀ j₀ s : ℕ}
    (P : Finset.Ico i₀ (i₀ + s) ≃ Finset.Ico j₀ (j₀ + s)) : Prop :=
  (∀ x, x.val.popcount ≤ (P x).val.popcount) ∧
    (i₀ + s ≤ j₀ → ∀ x, x.val.popcount < (P x).val.popcount)

theorem isSpecialBijection_def {i₀ j₀ s : ℕ}
    (P : Finset.Ico i₀ (i₀ + s) ≃ Finset.Ico j₀ (j₀ + s)) :
    IsSpecialBijection P =
      ((∀ x, x.val.popcount ≤ (P x).val.popcount) ∧
        (i₀ + s ≤ j₀ → ∀ x, x.val.popcount < (P x).val.popcount)) := by rfl

@[grind =]
theorem isSpecialBijection_iff {i₀ j₀ s : ℕ}
    {P : Finset.Ico i₀ (i₀ + s) ≃ Finset.Ico j₀ (j₀ + s)} :
    IsSpecialBijection P ↔
      (∀ x, x.val.popcount ≤ (P x).val.popcount) ∧
        (i₀ + s ≤ j₀ → ∀ x, x.val.popcount < (P x).val.popcount) := by exact Iff.rfl

/-- Equivalent formulation of `IsSpecialBijection` for `i₀ < j₀` in terms of `Disjoint` on the
underlying intervals. -/
theorem isSpecialBijection_iff_disjoint {i₀ j₀ s : ℕ} (hij : i₀ < j₀)
    {P : Finset.Ico i₀ (i₀ + s) ≃ Finset.Ico j₀ (j₀ + s)} :
    IsSpecialBijection P ↔
      (∀ x, x.val.popcount ≤ (P x).val.popcount) ∧
        (Disjoint (Finset.Ico i₀ (i₀ + s)) (Finset.Ico j₀ (j₀ + s)) →
          ∀ x, x.val.popcount < (P x).val.popcount) := by
  rw [isSpecialBijection_iff, disjoint_Ico_add_iff hij]

/-- Positive non-vacuity witness on a nontrivial 2-element interval `Finset.Ico 0 2`: shifting by
`+ 2` yields a special bijection onto `Finset.Ico 2 4`. -/
theorem exists_isSpecialBijection_zero_two_two :
    Nontrivial (Finset.Ico 0 (0 + 2)) ∧
      ∃ P : Finset.Ico 0 (0 + 2) ≃ Finset.Ico 2 (2 + 2), IsSpecialBijection P := by
  refine ⟨⟨⟨0, by simp⟩, ⟨1, by simp⟩, by decide⟩, ?_⟩
  let P : Finset.Ico 0 (0 + 2) ≃ Finset.Ico 2 (2 + 2) :=
    { toFun := fun x ↦ ⟨2 + x.val, Finset.mem_Ico.mpr ⟨by omega, by
        have hx := (Finset.mem_Ico.mp x.property).2; omega⟩⟩
      invFun := fun y ↦ ⟨y.val - 2, Finset.mem_Ico.mpr ⟨by omega, by
        have hy := Finset.mem_Ico.mp y.property; omega⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        dsimp only
        omega
      right_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        have hy := (Finset.mem_Ico.mp y.property).1
        omega }
  refine ⟨P, ?_⟩
  rw [isSpecialBijection_iff]
  have hlt : ∀ x : Finset.Ico 0 (0 + 2), x.val.popcount < (P x).val.popcount := by
    intro x
    have hx : x.val < 2 ^ 1 := by
      have := (Finset.mem_Ico.mp x.property).2
      omega
    change x.val.popcount < (2 ^ 1 + x.val).popcount
    rw [popcount_two_pow_add hx]
    omega
  exact ⟨fun x ↦ (hlt x).le, fun _ ↦ hlt⟩

/-- Negative non-tautology witness on the nontrivial 2-element interval `Finset.Ico 0 2`: mapping
`0 ↦ 3` and `1 ↦ 2` fails `IsSpecialBijection` since `1.popcount = 2.popcount`. -/
theorem exists_not_isSpecialBijection_zero_two_two :
    Nontrivial (Finset.Ico 0 (0 + 2)) ∧
      ∃ P : Finset.Ico 0 (0 + 2) ≃ Finset.Ico 2 (2 + 2), ¬ IsSpecialBijection P := by
  refine ⟨⟨⟨0, by simp⟩, ⟨1, by simp⟩, by decide⟩, ?_⟩
  let P : Finset.Ico 0 (0 + 2) ≃ Finset.Ico 2 (2 + 2) :=
    { toFun := fun x ↦ ⟨3 - x.val, Finset.mem_Ico.mpr ⟨by
        have hx := (Finset.mem_Ico.mp x.property).2; omega, by omega⟩⟩
      invFun := fun y ↦ ⟨3 - y.val, Finset.mem_Ico.mpr ⟨by omega, by
        have hy := Finset.mem_Ico.mp y.property; omega⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        dsimp only
        have hx := (Finset.mem_Ico.mp x.property).2
        omega
      right_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        have hy := Finset.mem_Ico.mp y.property
        omega }
  refine ⟨P, ?_⟩
  rw [isSpecialBijection_iff]
  rintro ⟨_, hstrict⟩
  have h1 := hstrict (by omega) ⟨1, by simp⟩
  change (1 : ℕ).popcount < (2 : ℕ).popcount at h1
  have hp2 : (2 : ℕ).popcount = 1 := Nat.popcount_two_pow 1
  rw [Nat.popcount_one, hp2] at h1
  omega

/-- Sharpness of the `i₀ = 0` hypothesis in Graham's lemma: no special bijection exists between
the disjoint singleton intervals `Finset.Ico 1 2` and `Finset.Ico 2 3`. -/
theorem not_exists_isSpecialBijection_one_two_one :
    ¬ ∃ P : Finset.Ico 1 (1 + 1) ≃ Finset.Ico 2 (2 + 1), IsSpecialBijection P := by
  rintro ⟨P, hP⟩
  let x₁ : Finset.Ico 1 (1 + 1) := ⟨1, by simp⟩
  have hstrict := (isSpecialBijection_iff.mp hP).2 (by omega) x₁
  have hval : (P x₁).val = 2 := by
    have hmem := Finset.mem_Ico.mp (P x₁).property
    omega
  change (1 : ℕ).popcount < (P x₁).val.popcount at hstrict
  rw [hval, Nat.popcount_one, show (2 : ℕ).popcount = 1 from Nat.popcount_two_pow 1] at hstrict
  omega

end SpecialBijectionDef

section GrahamsLemma

private lemma graham_shift_case {m j₀ s : ℕ} (hs : s ≤ 2 ^ m) (hj : j₀ = 2 ^ m) :
    ∃ P : Finset.Ico 0 s ≃ Finset.Ico j₀ (j₀ + s),
      ∀ x, x.val.popcount < (P x).val.popcount := by
  subst hj
  let P : Finset.Ico 0 s ≃ Finset.Ico (2 ^ m) (2 ^ m + s) :=
    { toFun := fun x ↦ ⟨2 ^ m + x.val, Finset.mem_Ico.mpr ⟨by omega, by
        have hx := (Finset.mem_Ico.mp x.property).2; omega⟩⟩
      invFun := fun y ↦ ⟨y.val - 2 ^ m, Finset.mem_Ico.mpr ⟨by omega, by
        have hy := Finset.mem_Ico.mp y.property; omega⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        dsimp only
        omega
      right_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        have hy := (Finset.mem_Ico.mp y.property).1
        omega }
  refine ⟨P, fun x ↦ ?_⟩
  have hx : x.val < 2 ^ m := lt_of_lt_of_le (Finset.mem_Ico.mp x.property).2 hs
  change x.val.popcount < (2 ^ m + x.val).popcount
  rw [popcount_two_pow_add hx]
  omega

private lemma graham_upper_case {m j₀ s : ℕ} (hj : 2 ^ m < j₀) (hM : j₀ + s ≤ 2 * 2 ^ m)
    (P' : Finset.Ico 0 s ≃ Finset.Ico (j₀ - 2 ^ m) (j₀ - 2 ^ m + s))
    (hP' : ∀ x, x.val.popcount ≤ (P' x).val.popcount) :
    ∃ P : Finset.Ico 0 s ≃ Finset.Ico j₀ (j₀ + s),
      ∀ x, x.val.popcount < (P x).val.popcount := by
  let P : Finset.Ico 0 s ≃ Finset.Ico j₀ (j₀ + s) :=
    { toFun := fun x ↦ ⟨2 ^ m + (P' x).val, Finset.mem_Ico.mpr ⟨by
        have hp := (Finset.mem_Ico.mp (P' x).property).1; omega, by
        have hp := (Finset.mem_Ico.mp (P' x).property).2; omega⟩⟩
      invFun := fun y ↦ P'.symm ⟨y.val - 2 ^ m, Finset.mem_Ico.mpr ⟨by
        have hy := (Finset.mem_Ico.mp y.property).1; omega, by
        have hy := (Finset.mem_Ico.mp y.property).2; omega⟩⟩
      left_inv := fun x ↦ by
        have hsub : (⟨2 ^ m + (P' x).val - 2 ^ m, Finset.mem_Ico.mpr ⟨by
            have hp := (Finset.mem_Ico.mp (P' x).property).1; omega, by
            have hp := (Finset.mem_Ico.mp (P' x).property).2; omega⟩⟩ :
            Finset.Ico (j₀ - 2 ^ m) (j₀ - 2 ^ m + s)) = P' x := by
          apply Subtype.ext
          dsimp only
          omega
        exact (congrArg P'.symm hsub).trans (P'.symm_apply_apply x)
      right_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        have hy := (Finset.mem_Ico.mp y.property).1
        have heq : (P' (P'.symm ⟨y.val - 2 ^ m, Finset.mem_Ico.mpr ⟨by omega, by
            have hy2 := (Finset.mem_Ico.mp y.property).2; omega⟩⟩)).val = y.val - 2 ^ m :=
          congrArg Subtype.val (P'.apply_symm_apply _)
        omega }
  refine ⟨P, fun x ↦ ?_⟩
  have hp_lt : (P' x).val < 2 ^ m := by
    have hp := (Finset.mem_Ico.mp (P' x).property).2
    omega
  have hle := hP' x
  change x.val.popcount < (2 ^ m + (P' x).val).popcount
  rw [popcount_two_pow_add hp_lt]
  omega

private lemma graham_straddle_case {m j₀ s : ℕ} (hs_le : s ≤ j₀) (hj_lt : j₀ < 2 ^ m)
    (hM_gt : 2 ^ m < j₀ + s) (hM_le : j₀ + s ≤ 2 * 2 ^ m)
    (Q : Finset.Ico 0 (2 ^ m - j₀) ≃ Finset.Ico (2 ^ m - s) (2 ^ m - s + (2 ^ m - j₀)))
    (hQ : ∀ u, u.val.popcount < (Q u).val.popcount) :
    ∃ P : Finset.Ico 0 s ≃ Finset.Ico j₀ (j₀ + s),
      ∀ x, x.val.popcount < (P x).val.popcount := by
  let b : ℕ := j₀ + s - 2 ^ m
  have hw_mem : ∀ x : ℕ, b ≤ x → x < s →
      2 ^ m - 1 - x ∈ Finset.Ico (2 ^ m - s) (2 ^ m - s + (2 ^ m - j₀)) := fun x hbx hxs ↦
    Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hu_mem : ∀ y : ℕ, j₀ ≤ y → y < 2 ^ m →
      2 ^ m - 1 - y ∈ Finset.Ico 0 (2 ^ m - j₀) := fun y hyj hym ↦
    Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let fVal : Finset.Ico 0 s → ℕ := fun x ↦
    if hxb : x.val < b then
      2 ^ m + x.val
    else
      2 ^ m - 1 - (Q.symm ⟨2 ^ m - 1 - x.val,
        hw_mem x.val (Nat.le_of_not_lt hxb) (Finset.mem_Ico.mp x.property).2⟩).val
  have hfMem : ∀ x : Finset.Ico 0 s, fVal x ∈ Finset.Ico j₀ (j₀ + s) := by
    intro x
    have hxs := (Finset.mem_Ico.mp x.property).2
    dsimp only [fVal]
    split_ifs with hxb
    · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · have hq := (Finset.mem_Ico.mp (Q.symm ⟨2 ^ m - 1 - x.val,
        hw_mem x.val (Nat.le_of_not_lt hxb) hxs⟩).property).2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let gVal : Finset.Ico j₀ (j₀ + s) → ℕ := fun y ↦
    if hym : 2 ^ m ≤ y.val then
      y.val - 2 ^ m
    else
      2 ^ m - 1 - (Q ⟨2 ^ m - 1 - y.val,
        hu_mem y.val (Finset.mem_Ico.mp y.property).1 (Nat.lt_of_not_ge hym)⟩).val
  have hgMem : ∀ y : Finset.Ico j₀ (j₀ + s), gVal y ∈ Finset.Ico 0 s := by
    intro y
    have hy1 := (Finset.mem_Ico.mp y.property).1
    have hy2 := (Finset.mem_Ico.mp y.property).2
    dsimp only [gVal]
    split_ifs with hym
    · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · have hq := (Finset.mem_Ico.mp (Q ⟨2 ^ m - 1 - y.val,
        hu_mem y.val hy1 (Nat.lt_of_not_ge hym)⟩).property).1
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let P : Finset.Ico 0 s ≃ Finset.Ico j₀ (j₀ + s) :=
    { toFun := fun x ↦ ⟨fVal x, hfMem x⟩
      invFun := fun y ↦ ⟨gVal y, hgMem y⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hxs : x.val < s := (Finset.mem_Ico.mp x.property).2
        change gVal ⟨fVal x, hfMem x⟩ = x.val
        dsimp only [gVal]
        by_cases hxb : x.val < b
        · have hf_eq : fVal x = 2 ^ m + x.val := by simp [fVal, hxb]
          split_ifs with hym
          · omega
          · exfalso; omega
        · let w : Finset.Ico (2 ^ m - s) (2 ^ m - s + (2 ^ m - j₀)) :=
            ⟨2 ^ m - 1 - x.val, hw_mem x.val (Nat.le_of_not_lt hxb) hxs⟩
          have hf_eq : fVal x = 2 ^ m - 1 - (Q.symm w).val := by simp [fVal, hxb, w]
          split_ifs with hym
          · exfalso; omega
          · have hqu : (⟨2 ^ m - 1 - fVal x,
                hu_mem (fVal x) (Finset.mem_Ico.mp (hfMem x)).1 (Nat.lt_of_not_ge hym)⟩ :
                Finset.Ico 0 (2 ^ m - j₀)) = Q.symm w := by
              apply Subtype.ext
              dsimp only
              have hlt := (Finset.mem_Ico.mp (Q.symm w).property).2
              omega
            rw [hqu, Q.apply_symm_apply]
            change 2 ^ m - 1 - (2 ^ m - 1 - x.val) = x.val
            omega
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hy1 := (Finset.mem_Ico.mp y.property).1
        have hy2 := (Finset.mem_Ico.mp y.property).2
        change fVal ⟨gVal y, hgMem y⟩ = y.val
        dsimp only [fVal]
        by_cases hym : 2 ^ m ≤ y.val
        · have hg_eq : gVal y = y.val - 2 ^ m := by simp [gVal, hym]
          split_ifs with hgb
          · omega
          · exfalso; omega
        · let u : Finset.Ico 0 (2 ^ m - j₀) :=
            ⟨2 ^ m - 1 - y.val, hu_mem y.val hy1 (Nat.lt_of_not_ge hym)⟩
          have hg_eq : gVal y = 2 ^ m - 1 - (Q u).val := by simp [gVal, hym, u]
          have hqu2 := (Finset.mem_Ico.mp (Q u).property).2
          split_ifs with hgb
          · exfalso; omega
          · have hqw : (⟨2 ^ m - 1 - gVal y,
                hw_mem (gVal y) (Nat.le_of_not_lt hgb) (Finset.mem_Ico.mp (hgMem y)).2⟩ :
                Finset.Ico (2 ^ m - s) (2 ^ m - s + (2 ^ m - j₀))) = Q u := by
              apply Subtype.ext
              dsimp only
              omega
            rw [hqw, Q.symm_apply_apply]
            change 2 ^ m - 1 - (2 ^ m - 1 - y.val) = y.val
            omega }
  refine ⟨P, fun x ↦ ?_⟩
  have hxs : x.val < s := (Finset.mem_Ico.mp x.property).2
  change x.val.popcount < (fVal x).popcount
  dsimp only [fVal]
  split_ifs with hxb
  · have hxm : x.val < 2 ^ m := by omega
    rw [popcount_two_pow_add hxm]
    omega
  · let w : Finset.Ico (2 ^ m - s) (2 ^ m - s + (2 ^ m - j₀)) :=
      ⟨2 ^ m - 1 - x.val, hw_mem x.val (Nat.le_of_not_lt hxb) hxs⟩
    let u := Q.symm w
    have hqu : Q u = w := Q.apply_symm_apply w
    have hlt : u.val.popcount < w.val.popcount := by simpa [hqu] using hQ u
    have hx_comp : w.val.popcount + x.val.popcount = m :=
      Nat.popcount_two_pow_sub_one_sub (by omega : x.val < 2 ^ m)
    have hu_comp : (2 ^ m - 1 - u.val).popcount + u.val.popcount = m :=
      Nat.popcount_two_pow_sub_one_sub (by
        have := (Finset.mem_Ico.mp u.property).2
        omega : u.val < 2 ^ m)
    change x.val.popcount < (2 ^ m - 1 - u.val).popcount
    omega

private lemma graham_overlap_step {j₀ s : ℕ} (hj_lt : j₀ < s)
    (R : Finset.Ico 0 j₀ ≃ Finset.Ico s (s + j₀))
    (hR : ∀ u, u.val.popcount < (R u).val.popcount) :
    ∃ P : Finset.Ico 0 s ≃ Finset.Ico j₀ (j₀ + s),
      ∀ x, x.val.popcount ≤ (P x).val.popcount := by
  let fVal : Finset.Ico 0 s → ℕ := fun x ↦
    if hx : x.val < j₀ then (R ⟨x.val, Finset.mem_Ico.mpr ⟨by omega, hx⟩⟩).val else x.val
  have hfMem : ∀ x : Finset.Ico 0 s, fVal x ∈ Finset.Ico j₀ (j₀ + s) := by
    intro x
    have hxs := (Finset.mem_Ico.mp x.property).2
    dsimp only [fVal]
    split_ifs with hx
    · have hr := Finset.mem_Ico.mp (R ⟨x.val, Finset.mem_Ico.mpr ⟨by omega, hx⟩⟩).property
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let gVal : Finset.Ico j₀ (j₀ + s) → ℕ := fun y ↦
    if hy : s ≤ y.val then
      (R.symm ⟨y.val, Finset.mem_Ico.mpr ⟨hy, by
        have hy2 := (Finset.mem_Ico.mp y.property).2; omega⟩⟩).val
    else y.val
  have hgMem : ∀ y : Finset.Ico j₀ (j₀ + s), gVal y ∈ Finset.Ico 0 s := by
    intro y
    have hy2 := (Finset.mem_Ico.mp y.property).2
    dsimp only [gVal]
    split_ifs with hy
    · have hr := (Finset.mem_Ico.mp (R.symm ⟨y.val, Finset.mem_Ico.mpr ⟨hy, by omega⟩⟩).property).2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let P : Finset.Ico 0 s ≃ Finset.Ico j₀ (j₀ + s) :=
    { toFun := fun x ↦ ⟨fVal x, hfMem x⟩
      invFun := fun y ↦ ⟨gVal y, hgMem y⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hxs := (Finset.mem_Ico.mp x.property).2
        change gVal ⟨fVal x, hfMem x⟩ = x.val
        dsimp only [gVal]
        by_cases hx : x.val < j₀
        · let u : Finset.Ico 0 j₀ := ⟨x.val, Finset.mem_Ico.mpr ⟨by omega, hx⟩⟩
          have hf_eq : fVal x = (R u).val := by simp [fVal, hx, u]
          have hru1 := (Finset.mem_Ico.mp (R u).property).1
          split_ifs with hy
          · have hsub : (⟨fVal x, Finset.mem_Ico.mpr ⟨hy, by
                have hf2 := (Finset.mem_Ico.mp (hfMem x)).2; omega⟩⟩ :
                Finset.Ico s (s + j₀)) = R u := by
              apply Subtype.ext
              exact hf_eq
            rw [hsub, R.symm_apply_apply]
          · exfalso; omega
        · have hf_eq : fVal x = x.val := by simp [fVal, hx]
          split_ifs with hy
          · exfalso; omega
          · exact hf_eq
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hy1 := (Finset.mem_Ico.mp y.property).1
        have hy2 := (Finset.mem_Ico.mp y.property).2
        change fVal ⟨gVal y, hgMem y⟩ = y.val
        dsimp only [fVal]
        by_cases hy : s ≤ y.val
        · let v : Finset.Ico s (s + j₀) := ⟨y.val, Finset.mem_Ico.mpr ⟨hy, by omega⟩⟩
          have hg_eq : gVal y = (R.symm v).val := by simp [gVal, hy, v]
          have hrv2 := (Finset.mem_Ico.mp (R.symm v).property).2
          split_ifs with hx
          · have hsub : (⟨gVal y, Finset.mem_Ico.mpr ⟨by omega, hx⟩⟩ : Finset.Ico 0 j₀) =
                R.symm v := by
              apply Subtype.ext
              exact hg_eq
            rw [hsub, R.apply_symm_apply]
          · exfalso; omega
        · have hg_eq : gVal y = y.val := by simp [gVal, hy]
          split_ifs with hx
          · exfalso; omega
          · exact hg_eq }
  refine ⟨P, fun x ↦ ?_⟩
  change x.val.popcount ≤ (fVal x).popcount
  dsimp only [fVal]
  split_ifs with hx
  · exact (hR ⟨x.val, Finset.mem_Ico.mpr ⟨by omega, hx⟩⟩).le
  · exact le_rfl

private lemma graham_aux (M : ℕ) :
    (∀ j₀ s : ℕ, 0 < j₀ → s ≤ j₀ → j₀ + s = M →
      ∃ P : Finset.Ico 0 s ≃ Finset.Ico j₀ (j₀ + s),
        ∀ x, x.val.popcount < (P x).val.popcount) ∧
    (∀ j₀ s : ℕ, 0 < j₀ → j₀ + s = M →
      ∃ P : Finset.Ico 0 s ≃ Finset.Ico j₀ (j₀ + s),
        ∀ x, x.val.popcount ≤ (P x).val.popcount) := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    have hA : ∀ j₀ s : ℕ, 0 < j₀ → s ≤ j₀ → j₀ + s = M →
        ∃ P : Finset.Ico 0 s ≃ Finset.Ico j₀ (j₀ + s),
          ∀ x, x.val.popcount < (P x).val.popcount := by
      intro j₀ s hj₀ hs_le hM
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · refine ⟨{ toFun := fun x ↦ (Finset.notMem_empty x.val (by simpa using x.property)).elim
                  invFun := fun y ↦ (Finset.notMem_empty y.val (by
                    have hy := Finset.mem_Ico.mp y.property; omega)).elim
                  left_inv := fun x ↦ (Finset.notMem_empty x.val (by simpa using x.property)).elim
                  right_inv := fun y ↦ (Finset.notMem_empty y.val (by
                    have hy := Finset.mem_Ico.mp y.property; omega)).elim },
          fun x ↦ (Finset.notMem_empty x.val (by simpa using x.property)).elim⟩
      · have hM2 : 2 ≤ M := by omega
        let m : ℕ := Nat.log 2 (M - 1)
        have hm_low : 2 ^ m ≤ M - 1 := Nat.pow_log_le_self 2 (by omega)
        have hm_high : M - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (M - 1)
        have hm_gt : 2 ^ m < j₀ + s := by omega
        have hm_le : j₀ + s ≤ 2 * 2 ^ m := by
          rw [pow_succ'] at hm_high
          omega
        have hs_pow : s ≤ 2 ^ m := by omega
        rcases lt_trichotomy j₀ (2 ^ m) with hj_lt | hj_eq | hj_gt
        · have hM'' : (2 ^ m - s) + (2 ^ m - j₀) < M := by omega
          obtain ⟨Q, hQ⟩ := (ih _ hM'').1 (2 ^ m - s) (2 ^ m - j₀) (by omega) (by omega) rfl
          exact graham_straddle_case hs_le hj_lt hm_gt hm_le Q hQ
        · exact graham_shift_case hs_pow hj_eq
        · have hM' : (j₀ - 2 ^ m) + s < M := by
            have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
            omega
          obtain ⟨P', hP'⟩ := (ih _ hM').2 (j₀ - 2 ^ m) s (by omega) rfl
          exact graham_upper_case hj_gt hm_le P' hP'
    refine ⟨hA, fun j₀ s hj₀ hM ↦ ?_⟩
    by_cases hs_le : s ≤ j₀
    · obtain ⟨P, hP⟩ := hA j₀ s hj₀ hs_le hM
      exact ⟨P, fun x ↦ (hP x).le⟩
    · have hj_lt : j₀ < s := Nat.lt_of_not_ge hs_le
      obtain ⟨R, hR⟩ := hA s j₀ (by omega) (by omega) (by omega)
      exact graham_overlap_step hj_lt R hR

/-- Graham's lemma: for every `0 < j₀` and interval length `s`, there exists a special bijection
from the initial interval `Finset.Ico 0 (0 + s)` to `Finset.Ico j₀ (j₀ + s)`. -/
theorem exists_isSpecialBijection_zero {j₀ s : ℕ} (hj₀ : 0 < j₀) :
    ∃ P : Finset.Ico 0 (0 + s) ≃ Finset.Ico j₀ (j₀ + s), IsSpecialBijection P := by
  let hcast : Finset.Ico 0 (0 + s) ≃ Finset.Ico 0 s :=
    { toFun := fun x ↦ ⟨x.val, by simpa using x.property⟩
      invFun := fun x ↦ ⟨x.val, by simpa using x.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  by_cases hdisj : 0 + s ≤ j₀
  · obtain ⟨P₀, hP₀⟩ := (graham_aux (j₀ + s)).1 j₀ s hj₀ (by omega) rfl
    refine ⟨hcast.trans P₀, isSpecialBijection_iff.mpr ⟨?_, fun _ ↦ ?_⟩⟩
    · intro x
      exact (hP₀ (hcast x)).le
    · intro x
      exact hP₀ (hcast x)
  · obtain ⟨P₀, hP₀⟩ := (graham_aux (j₀ + s)).2 j₀ s hj₀ rfl
    refine ⟨hcast.trans P₀, isSpecialBijection_iff.mpr ⟨?_, fun h ↦ (hdisj h).elim⟩⟩
    intro x
    exact hP₀ (hcast x)

end GrahamsLemma

section SummationInequalities

private lemma sum_finset_equiv {R : Type*} [AddCommMonoid R] {A B : Finset ℕ}
    (P : A ≃ B) (f : ℕ → R) :
    ∑ x : A, f (P x).val = ∑ y ∈ B, f y := by
  rw [P.sum_comp (fun y : B ↦ f y.val), Finset.univ_eq_attach,
    ← Finset.sum_attach B f]

/-- If `P` is a special bijection from `Finset.Ico i₀ (i₀ + s)` to `Finset.Ico j₀ (j₀ + s)` and
`g : ℕ → R` is monotone into an ordered additive commutative monoid, then the sum of `g ∘ popcount`
over the first interval is at most that over the second. -/
theorem IsSpecialBijection.sum_comp_popcount_le {R : Type*} [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] {i₀ j₀ s : ℕ}
    {P : Finset.Ico i₀ (i₀ + s) ≃ Finset.Ico j₀ (j₀ + s)} (hP : IsSpecialBijection P)
    {g : ℕ → R} (hg : Monotone g) :
    ∑ i ∈ Finset.Ico i₀ (i₀ + s), g i.popcount ≤
      ∑ j ∈ Finset.Ico j₀ (j₀ + s), g j.popcount := by
  rw [← Finset.sum_attach (Finset.Ico i₀ (i₀ + s)) (fun i ↦ g i.popcount),
    ← Finset.univ_eq_attach, ← sum_finset_equiv P (fun j ↦ g j.popcount)]
  exact Finset.sum_le_sum fun x _ ↦ hg (hP.1 x)

/-- If `P` is a special bijection between non-overlapping non-empty intervals (`i₀ + s ≤ j₀`,
`0 < s`) and `g : ℕ → R` is strictly monotone, then the sum of `g ∘ popcount` strictly increases.
-/
theorem IsSpecialBijection.sum_comp_popcount_lt {R : Type*} [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {i₀ j₀ s : ℕ} (hs : 0 < s) (hdisj : i₀ + s ≤ j₀)
    {P : Finset.Ico i₀ (i₀ + s) ≃ Finset.Ico j₀ (j₀ + s)} (hP : IsSpecialBijection P)
    {g : ℕ → R} (hg : StrictMono g) :
    ∑ i ∈ Finset.Ico i₀ (i₀ + s), g i.popcount <
      ∑ j ∈ Finset.Ico j₀ (j₀ + s), g j.popcount := by
  rw [← Finset.sum_attach (Finset.Ico i₀ (i₀ + s)) (fun i ↦ g i.popcount),
    ← Finset.univ_eq_attach, ← sum_finset_equiv P (fun j ↦ g j.popcount)]
  have hne : (Finset.univ : Finset (Finset.Ico i₀ (i₀ + s))).Nonempty :=
    ⟨⟨i₀, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _⟩
  exact Finset.sum_lt_sum_of_nonempty hne fun x _ ↦ hg (hP.2 hdisj x)

/-- For non-overlapping intervals (`i₀ + s ≤ j₀`) admitting a special bijection `P` and any
`1 ≤ q`, `∑ i ∈ I, (popcountChoose q i + popcountChoose (q - 1) i) ≤ ∑ j ∈ J, popcountChoose q j`.
-/
theorem IsSpecialBijection.sum_popcountChoose_add_pred_le {i₀ j₀ s q : ℕ} (hq : 1 ≤ q)
    (hdisj : i₀ + s ≤ j₀)
    {P : Finset.Ico i₀ (i₀ + s) ≃ Finset.Ico j₀ (j₀ + s)} (hP : IsSpecialBijection P) :
    ∑ i ∈ Finset.Ico i₀ (i₀ + s), (popcountChoose q i + popcountChoose (q - 1) i) ≤
      ∑ j ∈ Finset.Ico j₀ (j₀ + s), popcountChoose q j := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [add_tsub_cancel_right]
  have hstep : ∀ i : ℕ,
      popcountChoose (q' + 1) i + popcountChoose q' i = (i.popcount + 1).choose (q' + 1) := by
    intro i
    rw [← choose_popcount_eq_popcountChoose, ← choose_popcount_eq_popcountChoose,
      add_comm, Nat.choose_succ_succ']
  simp_rw [hstep, ← choose_popcount_eq_popcountChoose]
  rw [← Finset.sum_attach (Finset.Ico i₀ (i₀ + s)) (fun i ↦ (i.popcount + 1).choose (q' + 1)),
    ← Finset.univ_eq_attach, ← sum_finset_equiv P (fun j ↦ j.popcount.choose (q' + 1))]
  refine Finset.sum_le_sum fun x _ ↦ Nat.choose_le_choose (q' + 1) ?_
  exact hP.2 hdisj x

/-- Combining Graham's lemma with `sum_popcountChoose_add_pred_le`: whenever `0 < j₀` and
`s ≤ j₀`, `∑ i ∈ range s, (popcountChoose q i + popcountChoose (q - 1) i) ≤ ∑ j ∈ Ico j₀ (j₀ + s),
popcountChoose q j` for every `1 ≤ q`. -/
theorem sum_range_popcountChoose_add_pred_le_sum_Ico {j₀ s q : ℕ} (hj₀ : 0 < j₀) (hs : s ≤ j₀)
    (hq : 1 ≤ q) :
    ∑ i ∈ Finset.range s, (popcountChoose q i + popcountChoose (q - 1) i) ≤
      ∑ j ∈ Finset.Ico j₀ (j₀ + s), popcountChoose q j := by
  obtain ⟨P, hP⟩ := exists_isSpecialBijection_zero (j₀ := j₀) (s := s) hj₀
  have h := hP.sum_popcountChoose_add_pred_le hq (by omega)
  rwa [zero_add, Nat.Ico_zero_eq_range] at h

end SummationInequalities

end PaperLib.Nat

open Subcube

namespace PaperLib.Subcube

/-- Every finite subset `S` of `Fin n → Bool` contains at most
`∑ j ∈ Finset.range S.card, Nat.popcountChoose q j` subcubes of dimension `q`. -/
theorem containedSubcubeCount_le_sum_popcountChoose {q n : ℕ} (S : Finset (Fin n → Bool)) :
    containedSubcubeCount q S ≤ ∑ j ∈ Finset.range S.card, Nat.popcountChoose q j := by
  suffices hall : ∀ k : ℕ, ∀ (q : ℕ) (S : Finset (Fin n → Bool)), S.card = k →
      containedSubcubeCount q S ≤ ∑ j ∈ Finset.range k, Nat.popcountChoose q j from
    hall S.card q S rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro q S hScard
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp [hScard]
    · have hq : 1 ≤ q := hq_pos
      rcases lt_trichotomy k 1 with hk0 | rfl | hk2
      · have h0 : k = 0 := by omega
        subst h0
        rw [Finset.card_eq_zero.mp hScard]
        simp
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hScard
        simp [Nat.ne_of_gt hq_pos]
      · obtain ⟨r, hfalse_ne, htrue_ne⟩ :=
          exists_coord_vertexSlice_nonempty (by omega : 2 ≤ S.card)
        let b : Bool :=
          if (vertexSlice S r true).card ≤ (vertexSlice S r false).card then true else false
        let S_small := vertexSlice S r b
        let S_big := vertexSlice S r (!b)
        have hsum_card : S_small.card + S_big.card = k := by
          simpa [S_small, S_big, hScard] using card_vertexSlice_add_not S r b
        have hsmall_pos : 0 < S_small.card := by
          dsimp only [S_small, b]
          split_ifs <;> [exact htrue_ne.card_pos; exact hfalse_ne.card_pos]
        have hbig_pos : 0 < S_big.card := by
          dsimp only [S_big, b]
          split_ifs <;> [exact hfalse_ne.card_pos; exact htrue_ne.card_pos]
        have hsmall_le_big : S_small.card ≤ S_big.card := by
          dsimp only [S_small, S_big, b]
          split_ifs with hle
          · simpa using hle
          · simp only [Bool.not_false]
            omega
        have hdecomp : containedSubcubeCount q S ≤
            containedSubcubeCount q S_big + containedSubcubeCount q S_small +
              containedSubcubeCount (q - 1) S_small :=
          containedSubcubeCount_le_three_term hq S r b
        have ih_big := ih S_big.card (by omega) q S_big rfl
        have ih_small := ih S_small.card (by omega) q S_small rfl
        have ih_pred := ih S_small.card (by omega) (q - 1) S_small rfl
        have hcomb :
            containedSubcubeCount q S_big + containedSubcubeCount q S_small +
              containedSubcubeCount (q - 1) S_small ≤
            (∑ j ∈ Finset.range S_big.card, Nat.popcountChoose q j) +
              ∑ i ∈ Finset.range S_small.card,
                (Nat.popcountChoose q i + Nat.popcountChoose (q - 1) i) := by
          rw [Finset.sum_add_distrib]
          omega
        have hgraham :
            ∑ i ∈ Finset.range S_small.card,
                (Nat.popcountChoose q i + Nat.popcountChoose (q - 1) i) ≤
              ∑ j ∈ Finset.Ico S_big.card (S_big.card + S_small.card),
                Nat.popcountChoose q j :=
          Nat.sum_range_popcountChoose_add_pred_le_sum_Ico hbig_pos hsmall_le_big hq
        have hsplit :
            (∑ j ∈ Finset.range S_big.card, Nat.popcountChoose q j) +
              (∑ j ∈ Finset.Ico S_big.card (S_big.card + S_small.card),
                Nat.popcountChoose q j) =
              ∑ j ∈ Finset.range k, Nat.popcountChoose q j := by
          rw [Finset.sum_range_add_sum_Ico _ (by omega : S_big.card ≤ S_big.card + S_small.card),
            add_comm S_big.card S_small.card, hsum_card]
        omega

/-- Optimality of the initial binary segment `initialBinFinset k n`: no $k$-element subset `S` of
`Fin n → Bool` contains more $q$-dimensional subcubes than `initialBinFinset k n`. -/
theorem containedSubcubeCount_le_initialBinFinset {q k n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S.card = k) :
    containedSubcubeCount q S ≤ containedSubcubeCount q (initialBinFinset k n) := by
  have hk : k ≤ 2 ^ n := by
    have hle : S.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ S
    simpa [hS] using hle
  rw [containedSubcubeCount_initialBinFinset hk, ← hS]
  exact containedSubcubeCount_le_sum_popcountChoose S

/-- For `k ≤ 2 ^ n`, the extremal subcube count `maxContainedSubcubeCount q k n` equals
`∑ j ∈ Finset.range k, Nat.popcountChoose q j`. -/
theorem maxContainedSubcubeCount_eq_sum_popcountChoose {q k n : ℕ} (hk : k ≤ 2 ^ n) :
    maxContainedSubcubeCount q k n = ∑ j ∈ Finset.range k, Nat.popcountChoose q j := by
  apply le_antisymm
  · obtain ⟨S, hScard, hSmax⟩ := exists_card_eq_and_containedSubcubeCount_eq_max (q := q) hk
    rw [← hSmax, ← hScard]
    exact containedSubcubeCount_le_sum_popcountChoose S
  · rw [← containedSubcubeCount_initialBinFinset hk]
    exact containedSubcubeCount_le_maxContainedSubcubeCount (card_initialBinFinset hk)

/-- For `k ≤ 2 ^ n`, `initialBinFinset k n` achieves the maximum $q$-dimensional subcube count
`maxContainedSubcubeCount q k n` among all $k$-element subsets of `Fin n → Bool`. -/
theorem containedSubcubeCount_initialBinFinset_eq_max {q k n : ℕ} (hk : k ≤ 2 ^ n) :
    containedSubcubeCount q (initialBinFinset k n) = maxContainedSubcubeCount q k n := by
  rw [containedSubcubeCount_initialBinFinset hk, maxContainedSubcubeCount_eq_sum_popcountChoose hk]

/-- Edge-isoperimetric optimality ($q = 1$): among all $k$-element subsets `S` of `Fin n → Bool`,
`initialBinFinset k n` maximizes the number of induced edges in `SimpleGraph.hypercubeGraph n`. -/
theorem card_edgeFinset_filter_le_initialBinFinset {k n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S.card = k) :
    ((SimpleGraph.hypercubeGraph n).edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)).card ≤
      ((SimpleGraph.hypercubeGraph n).edgeFinset.filter
        (fun e ↦ ∀ x ∈ e, x ∈ initialBinFinset k n)).card := by
  rw [← containedSubcubeCount_one_eq_card_edgeFinset_filter,
    ← containedSubcubeCount_one_eq_card_edgeFinset_filter]
  exact containedSubcubeCount_le_initialBinFinset hS

end PaperLib.Subcube
