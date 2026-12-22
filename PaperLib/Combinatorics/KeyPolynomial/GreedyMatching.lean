module

public import PaperLib.Combinatorics.KeyPolynomial.Basic

/-!
# Greedy Column Matching and Gale Order

This module develops left-to-right greedy column matching `greedyMatch V S` under the Gale
suffix-count condition `GaleSetLe V S`, used to construct and analyze the Assaf--Searles thread
bijection between Kohnert diagrams and quasi-key tableaux.

## Main declarations

- `KeyPolynomial.GaleSetLe`, `KeyPolynomial.galeSetLe_def`: the Gale suffix-count condition on
  finite subsets of `Fin n`.
- `KeyPolynomial.greedyMatchDebt`, `KeyPolynomial.greedyMatch`, `KeyPolynomial.greedyMatch_def`:
  running unmatched debt and left-to-right greedy matched subset.
- `KeyPolynomial.greedyMatchDebt_add_card_lt`, `KeyPolynomial.greedyMatchDebt_add_card`,
  `KeyPolynomial.greedyMatchDebt_eq_zero_iff_galeSetLe`: conservation laws and characterization of
  complete greedy matching by `GaleSetLe`.
- `KeyPolynomial.card_greedyMatch`, `KeyPolynomial.greedyMatch_orderEmb_ge`,
  `KeyPolynomial.greedyMatch_no_unmatched_between`: cardinality, order monotonicity, and the
  no-unmatched-element interval property.
- `KeyPolynomial.greedyMatchDebt_union`, `KeyPolynomial.greedyMatch_union`,
  `KeyPolynomial.galeSetLe_sdiff_greedyMatch`, `KeyPolynomial.greedyMatch_subset_eq`:
  disjoint-union additivity, order independence, and ambient-set restriction.
-/

@[expose] public section

namespace KeyPolynomial

section GreedyMatching

variable {n : ℕ}

/-- The Gale suffix-count condition between finite subsets `V, S ⊆ Fin n`: for every threshold `m`,
`S` contains at least as many elements `≥ m` as `V`. -/
def GaleSetLe (V S : Finset (Fin n)) : Prop :=
  ∀ m : Fin n, (V.filter (m ≤ ·)).card ≤ (S.filter (m ≤ ·)).card

/-- Defining equivalence for `GaleSetLe`. -/
theorem galeSetLe_def (V S : Finset (Fin n)) :
    GaleSetLe V S ↔ ∀ m : Fin n, (V.filter (m ≤ ·)).card ≤ (S.filter (m ≤ ·)).card := Iff.rfl

/-- Running unmatched debt just before scanning index `m` in the left-to-right greedy matching of
`V` into `S`. -/
def greedyMatchDebt (V S : Finset (Fin n)) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if hm : m < n then
      let d := greedyMatchDebt V S m + if (⟨m, hm⟩ : Fin n) ∈ V then 1 else 0
      if (⟨m, hm⟩ : Fin n) ∈ S ∧ 0 < d then d - 1 else d
    else greedyMatchDebt V S m

/-- Base value of `greedyMatchDebt` at index `0`. -/
@[simp]
theorem greedyMatchDebt_zero (V S : Finset (Fin n)) : greedyMatchDebt V S 0 = 0 := rfl

/-- One-step recurrence for `greedyMatchDebt` at an in-bounds index `m < n`. -/
theorem greedyMatchDebt_step {V S : Finset (Fin n)} {m : ℕ} (hm : m < n) :
    greedyMatchDebt V S (m + 1) =
      let d := greedyMatchDebt V S m + if (⟨m, hm⟩ : Fin n) ∈ V then 1 else 0
      if (⟨m, hm⟩ : Fin n) ∈ S ∧ 0 < d then d - 1 else d := by
  simp only [greedyMatchDebt, hm, dite_true]

/-- Step equation for `greedyMatchDebt` at an out-of-bounds index `n ≤ m`. -/
theorem greedyMatchDebt_step_of_le {V S : Finset (Fin n)} {m : ℕ} (hm : n ≤ m) :
    greedyMatchDebt V S (m + 1) = greedyMatchDebt V S m := by
  simp only [greedyMatchDebt, Nat.not_lt.mpr hm, dite_false]

/-- The left-to-right greedy matched subset of `S` for `V`: an element `x ∈ S` is matched iff the
running debt after adding `x ∈ V` is strictly positive. -/
def greedyMatch (V S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun x ↦ 0 < greedyMatchDebt V S x.val + if x ∈ V then 1 else 0

/-- Defining equation for `greedyMatch`. -/
theorem greedyMatch_def (V S : Finset (Fin n)) :
    greedyMatch V S = S.filter fun x ↦ 0 < greedyMatchDebt V S x.val + if x ∈ V then 1 else 0 := rfl

@[simp, grind =]
lemma mem_greedyMatch_iff {V S : Finset (Fin n)} {x : Fin n} :
    x ∈ greedyMatch V S ↔ x ∈ S ∧ 0 < greedyMatchDebt V S x.val + if x ∈ V then 1 else 0 := by
  simp [greedyMatch_def]

/-- The greedy matched set is a subset of `S`. -/
theorem greedyMatch_subset (V S : Finset (Fin n)) : greedyMatch V S ⊆ S :=
  Finset.filter_subset _ _

private lemma card_filter_lt_succ (A : Finset (Fin n)) {m : ℕ} (hm : m < n) :
    (A.filter fun x : Fin n ↦ x.val < m + 1).card =
      (A.filter fun x : Fin n ↦ x.val < m).card + if (⟨m, hm⟩ : Fin n) ∈ A then 1 else 0 := by
  by_cases hmem : (⟨m, hm⟩ : Fin n) ∈ A
  · have heq : (A.filter fun x : Fin n ↦ x.val < m + 1) =
        insert ⟨m, hm⟩ (A.filter fun x : Fin n ↦ x.val < m) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      exact ⟨fun ⟨hxA, hlt⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h ↦ Or.inr ⟨hxA, h⟩)
        Or.inl, fun h ↦ h.elim (fun he ↦ (Fin.ext he : x = ⟨m, hm⟩) ▸ ⟨hmem, Nat.lt_succ_self m⟩)
          fun ⟨hxA, hlt⟩ ↦ ⟨hxA, Nat.lt_succ_of_lt hlt⟩⟩
    have hnot : (⟨m, hm⟩ : Fin n) ∉ A.filter fun x : Fin n ↦ x.val < m := by simp
    simp only [heq, Finset.card_insert_of_notMem hnot, hmem, ite_true]
  · have heq : (A.filter fun x : Fin n ↦ x.val < m + 1) = A.filter fun x : Fin n ↦ x.val < m :=
      Finset.filter_congr fun x hx ↦ by
        have hne : x.val ≠ m := fun h ↦ hmem ((Fin.ext h : x = ⟨m, hm⟩) ▸ hx)
        omega
    simp only [heq, hmem, ite_false, Nat.add_zero]

/-- Prefix conservation law for `greedyMatchDebt`. -/
theorem greedyMatchDebt_add_card_lt (V S : Finset (Fin n)) {m : ℕ} (hm : m ≤ n) :
    greedyMatchDebt V S m + ((greedyMatch V S).filter fun x : Fin n ↦ x.val < m).card =
      (V.filter fun x : Fin n ↦ x.val < m).card := by
  induction m with
  | zero => simp [greedyMatchDebt]
  | succ m ih =>
    have hmn : m < n := Nat.lt_of_succ_le hm
    have hih := ih (Nat.le_of_lt hmn)
    rw [card_filter_lt_succ (greedyMatch V S) hmn, card_filter_lt_succ V hmn]
    simp only [greedyMatchDebt, hmn, dite_true, mem_greedyMatch_iff]
    set d := greedyMatchDebt V S m + if (⟨m, hmn⟩ : Fin n) ∈ V then 1 else 0
    by_cases hcond : (⟨m, hmn⟩ : Fin n) ∈ S ∧ 0 < d
    · simp only [hcond, and_self, ite_true]; omega
    · simp only [hcond, ite_false]; omega

/-- Total conservation law: `greedyMatchDebt V S n + (greedyMatch V S).card = V.card`. -/
theorem greedyMatchDebt_add_card (V S : Finset (Fin n)) :
    greedyMatchDebt V S n + (greedyMatch V S).card = V.card := by
  have h := greedyMatchDebt_add_card_lt V S le_rfl
  have h1 : ((greedyMatch V S).filter fun x : Fin n ↦ x.val < n) = greedyMatch V S :=
    Finset.filter_true_of_mem fun x _ ↦ x.isLt
  have h2 : (V.filter fun x : Fin n ↦ x.val < n) = V :=
    Finset.filter_true_of_mem fun x _ ↦ x.isLt
  simpa only [h1, h2] using h

/-- The left-to-right greedy matching terminates with zero debt iff `GaleSetLe V S` holds. -/
theorem greedyMatchDebt_eq_zero_iff_galeSetLe (V S : Finset (Fin n)) :
    greedyMatchDebt V S n = 0 ↔ GaleSetLe V S := by
  have hsplit_card : ∀ (A : Finset (Fin n)) (m : Fin n),
      (A.filter fun x : Fin n ↦ x.val < m.val).card + (A.filter (m ≤ ·)).card = A.card := by
    intro A m
    have hdisj : Disjoint (A.filter fun x : Fin n ↦ x.val < m.val) (A.filter (m ≤ ·)) :=
      Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ not_lt_of_ge (Fin.le_def.mp h2) h1
    have hunion : (A.filter fun x : Fin n ↦ x.val < m.val) ∪ (A.filter (m ≤ ·)) = A := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Fin.le_def]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
        (lt_or_ge x.val m.val).elim (fun h ↦ Or.inl ⟨hx, h⟩) fun h ↦ Or.inr ⟨hx, h⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  constructor
  · intro h0 m
    have htot := greedyMatchDebt_add_card V S
    have hpre := greedyMatchDebt_add_card_lt V S (le_of_lt m.isLt)
    have hV := hsplit_card V m
    have hM := hsplit_card (greedyMatch V S) m
    have hsub : ((greedyMatch V S).filter (m ≤ ·)).card ≤ (S.filter (m ≤ ·)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (greedyMatch_subset V S))
    omega
  · intro hgale
    by_contra hpos
    have hpos' : 0 < greedyMatchDebt V S n := Nat.pos_of_ne_zero hpos
    let Z : Finset ℕ := (Finset.range (n + 1)).filter fun m ↦ greedyMatchDebt V S m = 0
    have hZne : Z.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), rfl⟩⟩
    let m₀ : ℕ := Z.max' hZne
    have hm₀_mem : m₀ ∈ Z := Finset.max'_mem Z hZne
    have hm₀_le : m₀ ≤ n :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm₀_mem).1)
    have hm₀_zero : greedyMatchDebt V S m₀ = 0 := (Finset.mem_filter.mp hm₀_mem).2
    have hm₀_lt : m₀ < n := lt_of_le_of_ne hm₀_le fun heq ↦ by
      rw [heq] at hm₀_zero; exact hpos hm₀_zero
    have hgt_pos : ∀ k : ℕ, m₀ < k → k ≤ n → 0 < greedyMatchDebt V S k := by
      intro k hk1 hk2; by_contra h0
      exact not_le_of_gt hk1 (Finset.le_max' Z k (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk2), Nat.eq_zero_of_not_pos h0⟩))
    have hS_sub_M : S.filter (⟨m₀, hm₀_lt⟩ ≤ ·) ⊆
        (greedyMatch V S).filter (⟨m₀, hm₀_lt⟩ ≤ ·) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxm⟩
      refine Finset.mem_filter.mpr ⟨mem_greedyMatch_iff.mpr ⟨hxS, ?_⟩, hxm⟩
      rcases (Fin.le_def.mp hxm).eq_or_lt with hEq | hLt
      · by_contra hnot
        have hstep : greedyMatchDebt V S (m₀ + 1) = 0 := by
          simp only [greedyMatchDebt, hm₀_lt, dite_true]
          have hzero : greedyMatchDebt V S m₀ +
              (if (⟨m₀, hm₀_lt⟩ : Fin n) ∈ V then 1 else 0) = 0 := by
            have hx_eq : x = ⟨m₀, hm₀_lt⟩ := Fin.ext hEq.symm
            subst hx_eq; omega
          simp [hzero]
        exact Nat.ne_of_gt (hgt_pos (m₀ + 1) (Nat.lt_succ_self m₀) (Nat.succ_le_of_lt hm₀_lt)) hstep
      · have hdp := hgt_pos x.val hLt (le_of_lt x.isLt); omega
    have hcard_S_le_M := Finset.card_le_card hS_sub_M
    have htot := greedyMatchDebt_add_card V S
    have hpre := greedyMatchDebt_add_card_lt V S (le_of_lt hm₀_lt)
    have hV := hsplit_card V ⟨m₀, hm₀_lt⟩
    have hM := hsplit_card (greedyMatch V S) ⟨m₀, hm₀_lt⟩
    dsimp only at hV hM
    have hg := hgale ⟨m₀, hm₀_lt⟩
    omega

/-- Under `GaleSetLe V S`, `greedyMatch V S` has the same cardinality as `V`. -/
theorem card_greedyMatch {V S : Finset (Fin n)} (h : GaleSetLe V S) :
    (greedyMatch V S).card = V.card := by
  have htot := greedyMatchDebt_add_card V S
  have h0 := (greedyMatchDebt_eq_zero_iff_galeSetLe V S).mpr h
  omega

/-- Under `GaleSetLe V S`, the `j`-th element of `greedyMatch V S` is at least the `j`-th element
of `V`. -/
theorem greedyMatch_orderEmb_ge {V S : Finset (Fin n)} (h : GaleSetLe V S)
    (j : Fin V.card) :
    V.orderEmbOfFin rfl j ≤ (greedyMatch V S).orderEmbOfFin (card_greedyMatch h) j := by
  let x : Fin n := (greedyMatch V S).orderEmbOfFin (card_greedyMatch h) j
  have hpre : greedyMatchDebt V S (x.val + 1) +
      ((greedyMatch V S).filter fun y : Fin n ↦ y.val < x.val + 1).card =
      (V.filter fun y : Fin n ↦ y.val < x.val + 1).card :=
    greedyMatchDebt_add_card_lt V S (Nat.succ_le_of_lt x.isLt)
  have hM_ge : j.val + 1 ≤ ((greedyMatch V S).filter fun y : Fin n ↦ y.val < x.val + 1).card := by
    have hsub : (Finset.Iic j).image ((greedyMatch V S).orderEmbOfFin (card_greedyMatch h)) ⊆
        (greedyMatch V S).filter fun y : Fin n ↦ y.val < x.val + 1 := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem (greedyMatch V S) (card_greedyMatch h) r,
        Nat.lt_succ_of_le (Fin.le_def.mp
          (((greedyMatch V S).orderEmbOfFin (card_greedyMatch h)).monotone
            (Finset.mem_Iic.mp hr)))⟩
    simpa [Finset.card_image_of_injective _
        ((greedyMatch V S).orderEmbOfFin (card_greedyMatch h)).injective,
      Fin.card_Iic] using Finset.card_le_card hsub
  by_contra hlt
  have hgt : x < V.orderEmbOfFin rfl j := lt_of_not_ge hlt
  have hV_sub : (V.filter fun y : Fin n ↦ y.val < x.val + 1) ⊆
      (Finset.Iio j).image (V.orderEmbOfFin rfl) := by
    intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyV, hyx⟩
    have : y ∈ Set.range (V.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hyV
    rcases this with ⟨r, rfl⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_Iio.mpr ((V.orderEmbOfFin rfl).lt_iff_lt.mp
      (lt_of_le_of_lt (Fin.le_def.mpr (Nat.lt_succ_iff.mp hyx)) hgt)), rfl⟩
  have hcard := Finset.card_le_card hV_sub
  rw [Finset.card_image_of_injective _ (V.orderEmbOfFin rfl).injective, Fin.card_Iio] at hcard
  omega

/-- No unmatched element `y ∈ S \ greedyMatch V S` can lie in the half-open interval
`[V_j, M_j)` between the `j`-th source element and its greedy match. -/
theorem greedyMatch_no_unmatched_between {V S : Finset (Fin n)} (h : GaleSetLe V S)
    {y : Fin n} (hyS : y ∈ S) (hyM : y ∉ greedyMatch V S) (j : Fin V.card) :
    ¬ (V.orderEmbOfFin rfl j ≤ y ∧ y < (greedyMatch V S).orderEmbOfFin (card_greedyMatch h) j) := by
  rintro ⟨hVy, hyMj⟩
  have hd0 : greedyMatchDebt V S y.val + (if y ∈ V then 1 else 0) = 0 := by
    have hnot : ¬ 0 < greedyMatchDebt V S y.val + if y ∈ V then 1 else 0 :=
      fun hpos ↦ hyM (mem_greedyMatch_iff.mpr ⟨hyS, hpos⟩)
    omega
  have hd_succ : greedyMatchDebt V S (y.val + 1) = 0 := by
    simp only [greedyMatchDebt, y.isLt, dite_true]
    have hEq : (⟨y.val, y.isLt⟩ : Fin n) = y := Fin.eta y y.isLt
    rw [hEq, hd0]; simp
  have hpre : greedyMatchDebt V S (y.val + 1) +
      ((greedyMatch V S).filter fun z : Fin n ↦ z.val < y.val + 1).card =
      (V.filter fun z : Fin n ↦ z.val < y.val + 1).card :=
    greedyMatchDebt_add_card_lt V S (Nat.succ_le_of_lt y.isLt)
  rw [hd_succ, Nat.zero_add] at hpre
  have hV_ge : j.val + 1 ≤ (V.filter fun z : Fin n ↦ z.val < y.val + 1).card := by
    have hsub : (Finset.Iic j).image (V.orderEmbOfFin rfl) ⊆
        V.filter fun z : Fin n ↦ z.val < y.val + 1 := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem V rfl r, Nat.lt_succ_of_le (Fin.le_def.mp
          (((V.orderEmbOfFin rfl).monotone (Finset.mem_Iic.mp hr)).trans hVy))⟩
    simpa [Finset.card_image_of_injective _ (V.orderEmbOfFin rfl).injective,
      Fin.card_Iic] using Finset.card_le_card hsub
  have hM_le : ((greedyMatch V S).filter fun z : Fin n ↦ z.val < y.val + 1).card ≤ j.val := by
    have hsub : ((greedyMatch V S).filter fun z : Fin n ↦ z.val < y.val + 1) ⊆
        (Finset.Iio j).image ((greedyMatch V S).orderEmbOfFin (card_greedyMatch h)) := by
      intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzM, hzy⟩
      have : z ∈ Set.range ((greedyMatch V S).orderEmbOfFin (card_greedyMatch h)) := by
        rw [Finset.range_orderEmbOfFin]; exact hzM
      rcases this with ⟨r, rfl⟩
      exact Finset.mem_image.mpr ⟨r, Finset.mem_Iio.mpr
        (((greedyMatch V S).orderEmbOfFin (card_greedyMatch h)).lt_iff_lt.mp
          (lt_of_le_of_lt (Fin.le_def.mpr (Nat.lt_succ_iff.mp hzy)) hyMj)), rfl⟩
    simpa [Finset.card_image_of_injective _
        ((greedyMatch V S).orderEmbOfFin (card_greedyMatch h)).injective,
      Fin.card_Iio] using Finset.card_le_card hsub
  omega

/-- Debt additivity for disjoint unions. -/
theorem greedyMatchDebt_union {V W S : Finset (Fin n)} (hdisj : Disjoint V W) (m : ℕ) :
    greedyMatchDebt (V ∪ W) S m =
      greedyMatchDebt V S m + greedyMatchDebt W (S \ greedyMatch V S) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < n
    · simp only [greedyMatchDebt, hm, dite_true, ih, Finset.mem_union, Finset.mem_sdiff,
        mem_greedyMatch_iff]
      set x : Fin n := ⟨m, hm⟩
      set d1 := greedyMatchDebt V S m
      set d2 := greedyMatchDebt W (S \ greedyMatch V S) m
      by_cases hxV : x ∈ V
      · have hxW : x ∉ W := Finset.disjoint_left.mp hdisj hxV
        by_cases hxS : x ∈ S
        · simp [hxV, hxW, hxS]
        · simp [hxV, hxW, hxS]; omega
      · by_cases hxW : x ∈ W
        · by_cases hxS : x ∈ S
          · by_cases hd1 : 0 < d1
            · simp [hxV, hxW, hxS, hd1]; omega
            · simp [hxV, hxW, hxS, Nat.eq_zero_of_not_pos hd1]
          · simp [hxV, hxW, hxS]; omega
        · by_cases hxS : x ∈ S
          · by_cases hd1 : 0 < d1
            · simp [hxV, hxW, hxS, hd1]; omega
            · have hd10 := Nat.eq_zero_of_not_pos hd1
              by_cases hd2 : 0 < d2
              · simp [hxV, hxW, hxS, hd10, hd2]
              · simp [hxV, hxW, hxS, hd10, Nat.eq_zero_of_not_pos hd2]
          · simp [hxV, hxW, hxS]
    · simp only [greedyMatchDebt, hm, dite_false, ih]

/-- Order-independence of greedy matching for disjoint source sets. -/
theorem greedyMatch_union {V W S : Finset (Fin n)} (hdisj : Disjoint V W) :
    greedyMatch (V ∪ W) S = greedyMatch V S ∪ greedyMatch W (S \ greedyMatch V S) := by
  ext x
  simp only [mem_greedyMatch_iff, Finset.mem_union, Finset.mem_sdiff,
    greedyMatchDebt_union hdisj x.val]
  by_cases hxS : x ∈ S
  · by_cases hxV : x ∈ V
    · have hxW : x ∉ W := Finset.disjoint_left.mp hdisj hxV
      simp [hxS, hxV, hxW]
    · by_cases hxW : x ∈ W <;> simp [hxS, hxV, hxW] <;> omega
  · simp [hxS]

/-- Gale preservation after removing a greedy match. -/
theorem galeSetLe_sdiff_greedyMatch {V W S : Finset (Fin n)} (hdisj : Disjoint V W)
    (h : GaleSetLe (V ∪ W) S) :
    GaleSetLe W (S \ greedyMatch V S) := by
  rw [← greedyMatchDebt_eq_zero_iff_galeSetLe] at h ⊢
  rw [greedyMatchDebt_union hdisj n] at h
  omega

/-- Monotonicity of `GaleSetLe` in the left argument. -/
theorem galeSetLe_of_subset_left {V W S : Finset (Fin n)} (hsub : V ⊆ W) (h : GaleSetLe W S) :
    GaleSetLe V S :=
  fun m ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (h m)

/-- Monotonicity of `GaleSetLe` in the right argument. -/
theorem galeSetLe_of_subset_right {V S T : Finset (Fin n)} (hsub : S ⊆ T) (h : GaleSetLe V S) :
    GaleSetLe V T :=
  fun m ↦ (h m).trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

/-- Empty source set always satisfies `GaleSetLe ∅ S`. -/
theorem galeSetLe_empty (S : Finset (Fin n)) : GaleSetLe ∅ S := by intro m; simp

/-- `greedyMatch ∅ S = ∅`. -/
@[simp]
theorem greedyMatch_empty (S : Finset (Fin n)) : greedyMatch ∅ S = ∅ := by
  have h0 : ∀ m, greedyMatchDebt (∅ : Finset (Fin n)) S m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => by_cases hm : m < n <;> simp [greedyMatchDebt, hm, ih]
  ext x; simp [mem_greedyMatch_iff, h0]

/-- Restricting the ambient set `S` to any subset `T ⊆ S` that still contains `greedyMatch V S`
does not change the greedy matching. -/
theorem greedyMatch_subset_eq {V S T : Finset (Fin n)} (hMT : greedyMatch V S ⊆ T)
    (hTS : T ⊆ S) : greedyMatch V T = greedyMatch V S := by
  have hd : ∀ m, greedyMatchDebt V T m = greedyMatchDebt V S m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      by_cases hm : m < n
      · rw [greedyMatchDebt_step hm, greedyMatchDebt_step hm, ih]
        set x : Fin n := ⟨m, hm⟩
        set d := greedyMatchDebt V S m + if x ∈ V then 1 else 0
        by_cases hxT : x ∈ T
        · simp only [hxT, hTS hxT]
        · have hxM : x ∉ greedyMatch V S := fun h ↦ hxT (hMT h)
          by_cases hxS : x ∈ S
          · have hd0 : ¬ 0 < d := fun hp ↦ hxM (mem_greedyMatch_iff.mpr ⟨hxS, hp⟩)
            simp only [hxT, hxS, hd0, and_false, ite_false]
          · simp only [hxT, hxS, false_and, ite_false]
      · simp only [greedyMatchDebt, hm, dite_false, ih]
  ext x; simp only [mem_greedyMatch_iff, hd]
  exact ⟨fun ⟨hxT, hp⟩ ↦ ⟨hTS hxT, hp⟩, fun ⟨hxS, hp⟩ ↦
    ⟨hMT (mem_greedyMatch_iff.mpr ⟨hxS, hp⟩), hp⟩⟩

end GreedyMatching

end KeyPolynomial
