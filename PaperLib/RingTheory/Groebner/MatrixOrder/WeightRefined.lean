module

public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import PaperLib.RingTheory.MvPolynomial.RealWeightInitial
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.NumberTheory.Real.Irrational

/-!
# Real-Weight Refinements, Compatibility, and Weighted Degree Matrix Criteria

Real-weight refinements of monomial orders, weight compatibility for arbitrary real weight
vectors, and exact invertible-matrix characterizations of integer and real weighted degree
orderings:

1. `IsWeightedDegreeOrder` and `IsRealWeightedDegreeOrder` characterize positive integer and
   positive real weighted degree orderings, with sharp invertible-matrix criteria
   `isRealWeightedDegreeOrder_matrixMonomialLT_iff` (`∀ j, 0 < M ⊥ j`),
   `firstRow_pos_of_isWeightedDegreeOrder_matrixMonomialLT`, and
   `isWeightedDegreeOrder_matrixMonomialLT_iff` (`∃ c > 0, ∃ w : n → ℤ, ...`).
2. `MonomialOrder.weightRefined` refines any `MonomialOrder.{u, w} σ` on finite `σ` by a
   nonnegative real weight vector `w : σ → ℝ` via `MonomialOrder.ofGlobalMonomialOrderOnSyn`,
   preserving `m.syn` and `{u, w}`, bridging to `MonomialOrder.weightRefinement` on `ℕ`-weights,
   and identifying its polynomial leading data (`degree`, `leadingCoeff`, `leadingTerm`) with
   those of `MvPolynomial.realWeightInitialForm w f` under `m`.
3. `MonomialOrder.IsWeightCompatible` captures `Finsupp.weight w a < Finsupp.weight w b → a ≺[m] b`,
   characterizing compatibility via
   `∀ β ∈ f.support, Finsupp.weight w β ≤ Finsupp.weight w (m.degree f)`,
   identifying leading data of `realWeightInitialForm w f` with `f`, yielding exact equality
   `m.weightRefined w hw = m`, and specializing to the first row `M ⊥` of any matrix order.
4. Explicit `Fin 2` witnesses (`integerWeightWitnessMatrix`, `irrationalWeightCounterexampleMatrix`,
   and the identity matrix `1`) separate `IsWeightedDegreeOrder`, `IsRealWeightedDegreeOrder`, and
   `IsGlobalMonomialOrder`, alongside compatibility witnesses for `MonomialOrder.weightRefined`.

## Main declarations

- `IsWeightedDegreeOrder`, `isWeightedDegreeOrder_iff`, `IsRealWeightedDegreeOrder`,
  `isRealWeightedDegreeOrder_iff`, `IsWeightedDegreeOrder.toIsRealWeightedDegreeOrder`,
  `isRealWeightedDegreeOrder_matrixMonomialLT_iff`,
  `firstRow_pos_of_isWeightedDegreeOrder_matrixMonomialLT`,
  `isWeightedDegreeOrder_matrixMonomialLT_iff`
- `MonomialOrder.weightRefined`, `MonomialOrder.weightRefined_lt_iff`,
  `MonomialOrder.weightRefined_le_iff`, `MonomialOrder.weightRefined_congr`,
  `MonomialOrder.weightRefined_natCast_lt_iff`, `MonomialOrder.weightRefined_natCast_le_iff`,
  `MonomialOrder.weight_degree_weightRefined_le`,
  `MonomialOrder.weight_le_weight_degree_weightRefined`,
  `MonomialOrder.weight_degree_weightRefined`,
  `MonomialOrder.degree_weightRefined_of_forall_support_le`,
  `MonomialOrder.degree_weightRefined_of_isWeightedHomogeneous`,
  `MonomialOrder.degree_weightRefined_realWeightInitialForm`, `MonomialOrder.degree_weightRefined`,
  `MonomialOrder.leadingCoeff_weightRefined`, `MonomialOrder.leadingTerm_weightRefined`
- `MonomialOrder.IsWeightCompatible`, `MonomialOrder.isWeightCompatible_iff`,
  `MonomialOrder.IsWeightCompatible.nonneg`, `MonomialOrder.IsWeightCompatible.weight_le_degree`,
  `MonomialOrder.IsWeightCompatible.realWeightedDeg_eq_weight_degree`,
  `MonomialOrder.IsWeightCompatible.degree_realWeightInitialForm`,
  `MonomialOrder.IsWeightCompatible.leadingCoeff_realWeightInitialForm`,
  `MonomialOrder.IsWeightCompatible.leadingTerm_realWeightInitialForm`,
  `MonomialOrder.isWeightCompatible_iff_forall_weight_le_degree`,
  `MonomialOrder.isWeightCompatible_weightRefined`,
  `MonomialOrder.weightRefined_eq_self_of_isWeightCompatible`,
  `MonomialOrder.weightRefined_eq_self_iff_isWeightCompatible`,
  `MonomialOrder.isWeightCompatible_of_matrixMonomialLT`,
  `MonomialOrder.weightRefined_eq_self_of_matrixMonomialLT`
- `irrationalWeightCounterexampleMatrix`, `isUnit_det_irrationalWeightCounterexampleMatrix`,
  `firstRow_pos_irrationalWeightCounterexampleMatrix`,
  `isRealWeightedDegreeOrder_irrationalWeightCounterexampleMatrix`,
  `not_isWeightedDegreeOrder_irrationalWeightCounterexampleMatrix`,
  `integerWeightWitnessMatrix`, `isWeightedDegreeOrder_integerWeightWitnessMatrix`,
  `exists_nontrivial_weightedDegreeOrder_separation`,
  `exists_nontrivial_weightRefined_compatibility_separation`
-/

universe u w

open scoped MonomialOrder

public section

/-! ### 1. Weighted degree orderings and matrix criteria -/

section WeightedDegreeOrder

/-- A strict monomial relation `lt` on `σ →₀ ℕ` is a (positive integer) weighted degree ordering if
there exists a strictly positive weight vector `w : σ → ℤ` whose strict weight comparisons imply
`lt`. This predicate does not bundle `IsGlobalMonomialOrder lt`. -/
@[expose]
def IsWeightedDegreeOrder {σ : Type*} (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) : Prop :=
  ∃ w : σ → ℤ, (∀ i, 0 < w i) ∧ ∀ a b : σ →₀ ℕ, Finsupp.weight w a < Finsupp.weight w b → lt a b

/-- Equivalent characterization of `IsWeightedDegreeOrder`. -/
lemma isWeightedDegreeOrder_iff {σ : Type*} (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) :
    IsWeightedDegreeOrder lt ↔
      ∃ w : σ → ℤ, (∀ i, 0 < w i) ∧
        ∀ a b : σ →₀ ℕ, Finsupp.weight w a < Finsupp.weight w b → lt a b :=
  Iff.rfl

/-- A strict monomial relation `lt` on `σ →₀ ℕ` is a (positive real) weighted degree ordering if
there exists a strictly positive real weight vector `w : σ → ℝ` whose strict weight comparisons
imply `lt`. This predicate does not bundle `IsGlobalMonomialOrder lt`. -/
@[expose]
def IsRealWeightedDegreeOrder {σ : Type*} (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) : Prop :=
  ∃ w : σ → ℝ, (∀ i, 0 < w i) ∧ ∀ a b : σ →₀ ℕ, Finsupp.weight w a < Finsupp.weight w b → lt a b

/-- Equivalent characterization of `IsRealWeightedDegreeOrder`. -/
lemma isRealWeightedDegreeOrder_iff {σ : Type*} (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) :
    IsRealWeightedDegreeOrder lt ↔
      ∃ w : σ → ℝ, (∀ i, 0 < w i) ∧
        ∀ a b : σ →₀ ℕ, Finsupp.weight w a < Finsupp.weight w b → lt a b :=
  Iff.rfl

/-- Every integer weighted degree ordering is in particular a real weighted degree ordering. -/
theorem IsWeightedDegreeOrder.toIsRealWeightedDegreeOrder {σ : Type*}
    {lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} (h : IsWeightedDegreeOrder lt) :
    IsRealWeightedDegreeOrder lt := by
  obtain ⟨w, hw, hlt⟩ := h
  have hcast (a : σ →₀ ℕ) :
      Finsupp.weight (fun i ↦ (w i : ℝ)) a = (Finsupp.weight w a : ℝ) := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  exact ⟨fun i ↦ (w i : ℝ), fun i ↦ Int.cast_pos.2 (hw i), fun a b hab ↦
    hlt a b (Int.cast_lt.1 (by rwa [← hcast a, ← hcast b]))⟩

private lemma mulVec_eq_weight_row {n : Type*} [Fintype n] (M : Matrix n n ℝ) (i : n)
    (a : n →₀ ℕ) :
    M.mulVec (fun j ↦ (a j : ℝ)) i = Finsupp.weight (M i) a := by
  rw [Finsupp.weight_eq_sum]
  simp only [Matrix.mulVec, dotProduct, nsmul_eq_mul, mul_comm]

private lemma matrixMonomialLT_of_weight_row_bot_lt {n : Type*} [LinearOrder n] [Fintype n]
    [OrderBot n] {M : Matrix n n ℝ} {a b : n →₀ ℕ}
    (h : Finsupp.weight (M ⊥) a < Finsupp.weight (M ⊥) b) :
    matrixMonomialLT M a b := by
  refine (matrixMonomialLT_iff_exists_row M a b).2 ⟨⊥, fun k hk ↦ absurd hk not_lt_bot, ?_⟩
  rwa [mulVec_eq_weight_row, mulVec_eq_weight_row]

private lemma weight_row_bot_le_of_matrixMonomialLT {n : Type*} [LinearOrder n] [Fintype n]
    [OrderBot n] {M : Matrix n n ℝ} {a b : n →₀ ℕ} (h : matrixMonomialLT M a b) :
    Finsupp.weight (M ⊥) a ≤ Finsupp.weight (M ⊥) b := by
  obtain ⟨i, hi, hlt⟩ := (matrixMonomialLT_iff_exists_row M a b).1 h
  rw [← mulVec_eq_weight_row M ⊥ a, ← mulVec_eq_weight_row M ⊥ b]
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ i) with rfl | hbi
  · exact hlt.le
  · exact (hi ⊥ hbi).le

/-- An invertible real matrix `M` (`IsUnit M.det`) defines a real weighted degree ordering iff every
entry in its first row `M ⊥` is strictly positive. -/
theorem isRealWeightedDegreeOrder_matrixMonomialLT_iff {n : Type*} [LinearOrder n] [Fintype n]
    [OrderBot n] {M : Matrix n n ℝ} (hM : IsUnit M.det) :
    IsRealWeightedDegreeOrder (matrixMonomialLT M) ↔ ∀ j : n, 0 < M ⊥ j := by
  refine ⟨fun ⟨w, hw, hlt⟩ j ↦ ?_,
    fun hpos ↦ ⟨M ⊥, hpos, fun _ _ hab ↦ matrixMonomialLT_of_weight_row_bot_lt hab⟩⟩
  have hnonneg (k : n) : 0 ≤ M ⊥ k := by
    have h0 := weight_row_bot_le_of_matrixMonomialLT
      (hlt 0 (Finsupp.single k 1) (by simpa [Finsupp.weight_single] using hw k))
    simpa [Finsupp.weight_single] using h0
  have hne0 : ∃ k : n, M ⊥ k ≠ 0 := by
    by_contra! hzero
    exact hM.ne_zero (Matrix.det_eq_zero_of_row_eq_zero ⊥ hzero)
  obtain ⟨k, hk⟩ := hne0
  have hkpos : 0 < M ⊥ k := lt_of_le_of_ne (hnonneg k) hk.symm
  by_contra! hjle
  have hj0 : M ⊥ j = 0 := le_antisymm hjle (hnonneg j)
  obtain ⟨q, hq⟩ := Archimedean.arch (w k) (hw j)
  have hltw : Finsupp.weight w (Finsupp.single k 1) <
      Finsupp.weight w ((q + 1) • Finsupp.single j 1) := by
    simp only [Finsupp.weight_single, one_smul, map_nsmul]
    rw [succ_nsmul]
    exact lt_add_of_le_of_pos hq (hw j)
  have hleM := weight_row_bot_le_of_matrixMonomialLT (hlt _ _ hltw)
  simp only [Finsupp.weight_single, one_smul, map_nsmul, nsmul_eq_mul, hj0, mul_zero] at hleM
  exact not_le_of_gt hkpos hleM

/-- If an invertible matrix `M` defines an integer weighted degree ordering, every entry in its
first row `M ⊥` is strictly positive. -/
theorem firstRow_pos_of_isWeightedDegreeOrder_matrixMonomialLT {n : Type*} [LinearOrder n]
    [Fintype n] [OrderBot n] {M : Matrix n n ℝ} (hM : IsUnit M.det)
    (hw : IsWeightedDegreeOrder (matrixMonomialLT M)) (j : n) : 0 < M ⊥ j :=
  (isRealWeightedDegreeOrder_matrixMonomialLT_iff hM).1 hw.toIsRealWeightedDegreeOrder j

private lemma div_le_div_of_forall_nat_lt {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hv₂ : 0 < v₂)
    (h : ∀ p q : ℕ, 0 < q → (p : ℝ) * v₂ < (q : ℝ) * v₁ → (p : ℝ) * u₂ ≤ (q : ℝ) * u₁) :
    v₁ / v₂ ≤ u₁ / u₂ := by
  by_contra! hlt
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
  have hrpos : 0 < r := by
    rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero]
    exact (div_pos hu₁ hu₂).trans hr1
  have hnum : 0 < r.num := Rat.num_pos.2 hrpos
  have hden : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
  let p : ℕ := r.num.natAbs
  let q : ℕ := r.den
  have hrcast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [Rat.cast_def, ← Int.natAbs_of_nonneg hnum.le, Int.cast_natCast]
  have hpq1 : (q : ℝ) * u₁ < (p : ℝ) * u₂ := by
    rw [hrcast, div_lt_div_iff₀ hu₂ (Nat.cast_pos.2 hden)] at hr1
    linarith
  have hpq2 : (p : ℝ) * v₂ < (q : ℝ) * v₁ := by
    rw [hrcast, div_lt_div_iff₀ (Nat.cast_pos.2 hden) hv₂] at hr2
    linarith
  exact not_le_of_gt hpq1 (h p q hden hpq2)

/-- **Sharp matrix criterion for integer weighted degree orderings.** An invertible real matrix
`M` (`IsUnit M.det`) defines a positive-integer weighted degree ordering iff its first row `M ⊥`
is a positive real scalar multiple of a strictly positive integer weight vector `w : n → ℤ`. -/
theorem isWeightedDegreeOrder_matrixMonomialLT_iff {n : Type*} [LinearOrder n] [Fintype n]
    [OrderBot n] {M : Matrix n n ℝ} (hM : IsUnit M.det) :
    IsWeightedDegreeOrder (matrixMonomialLT M) ↔
      ∃ (c : ℝ) (w : n → ℤ), 0 < c ∧ (∀ j, 0 < w j) ∧ ∀ j, M ⊥ j = c * (w j : ℝ) := by
  refine ⟨fun hw ↦ ?_, fun ⟨c, w, hc, hw, hMeq⟩ ↦ ⟨w, hw, fun a b hab ↦ ?_⟩⟩
  · have hMpos : ∀ j, 0 < M ⊥ j := firstRow_pos_of_isWeightedDegreeOrder_matrixMonomialLT hM hw
    obtain ⟨w, hwpos, hlt⟩ := hw
    have hbound (j k : n) (p q : ℕ) (_ : 0 < q)
        (hpq : (p : ℝ) * (w k : ℝ) < (q : ℝ) * (w j : ℝ)) :
        (p : ℝ) * M ⊥ k ≤ (q : ℝ) * M ⊥ j := by
      have hw_lt : Finsupp.weight w (p • Finsupp.single k 1) <
          Finsupp.weight w (q • Finsupp.single j 1) := by
        simp only [map_nsmul, Finsupp.weight_single, one_smul, nsmul_eq_mul]
        exact Int.cast_lt (R := ℝ).1 (by push_cast; exact hpq)
      have hM_le := weight_row_bot_le_of_matrixMonomialLT (hlt _ _ hw_lt)
      simpa only [map_nsmul, Finsupp.weight_single, one_smul, nsmul_eq_mul] using hM_le
    refine ⟨M ⊥ ⊥ / (w ⊥ : ℝ), w, div_pos (hMpos ⊥) (Int.cast_pos.2 (hwpos ⊥)), hwpos,
      fun j ↦ ?_⟩
    have hle1 : (w j : ℝ) / (w ⊥ : ℝ) ≤ M ⊥ j / M ⊥ ⊥ :=
      div_le_div_of_forall_nat_lt (hMpos j) (hMpos ⊥) (Int.cast_pos.2 (hwpos ⊥)) (hbound j ⊥)
    have hle2 : (w ⊥ : ℝ) / (w j : ℝ) ≤ M ⊥ ⊥ / M ⊥ j :=
      div_le_div_of_forall_nat_lt (hMpos ⊥) (hMpos j) (Int.cast_pos.2 (hwpos j)) (hbound ⊥ j)
    have hle2' : M ⊥ j / M ⊥ ⊥ ≤ (w j : ℝ) / (w ⊥ : ℝ) := by
      rw [div_le_div_iff₀ (hMpos ⊥) (Int.cast_pos.2 (hwpos ⊥))]
      rw [div_le_div_iff₀ (Int.cast_pos.2 (hwpos j)) (hMpos j)] at hle2
      linarith
    have heq : M ⊥ j / M ⊥ ⊥ = (w j : ℝ) / (w ⊥ : ℝ) := le_antisymm hle2' hle1
    rw [div_mul_eq_mul_div, eq_div_iff (Int.cast_ne_zero.2 (hwpos ⊥).ne')]
    rw [div_eq_div_iff (hMpos ⊥).ne' (Int.cast_ne_zero.2 (hwpos ⊥).ne')] at heq
    linarith
  · have hmul (d : n →₀ ℕ) : Finsupp.weight (M ⊥) d = c * (Finsupp.weight w d : ℝ) := by
      simp only [Finsupp.weight_eq_sum, hMeq, nsmul_eq_mul, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    exact matrixMonomialLT_of_weight_row_bot_lt
      (by rw [hmul a, hmul b]; exact mul_lt_mul_of_pos_left (Int.cast_lt.2 hab) hc)

end WeightedDegreeOrder

/-! ### 2. Real weight refinement `MonomialOrder.weightRefined` and leading data -/

namespace MonomialOrder

section WeightRefined

/-- Strict monomial comparison for refining `m` by a real weight vector `w : σ → ℝ`, comparing
`Finsupp.weight w` first and breaking ties with `m`. -/
@[expose]
def weightRefinedLT {σ : Type u} (m : MonomialOrder.{u, w} σ) (w : σ → ℝ)
    (a b : σ →₀ ℕ) : Prop :=
  Finsupp.weight w a < Finsupp.weight w b ∨
    Finsupp.weight w a = Finsupp.weight w b ∧ a ≺[m] b

/-- For any nonnegative real weight vector `w : σ → ℝ`, `m.weightRefinedLT w` is a global monomial
order on `σ →₀ ℕ`. -/
theorem isGlobalMonomialOrder_weightRefinedLT {σ : Type u}
    (m : MonomialOrder.{u, w} σ) (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    IsGlobalMonomialOrder (weightRefinedLT m w) :=
  { irrefl := fun _ ha ↦ ha.elim (lt_irrefl _) fun ⟨_, h⟩ ↦ lt_irrefl _ h
    trans := fun _ _ _ hab hbc ↦ by
      rcases hab with hab | ⟨hab, hma⟩ <;> rcases hbc with hbc | ⟨hbc, hmb⟩
      · exact Or.inl (hab.trans hbc)
      · exact Or.inl (hab.trans_eq hbc)
      · exact Or.inl (hab.trans_lt hbc)
      · exact Or.inr ⟨hab.trans hbc, hma.trans hmb⟩
    trichotomous := fun a b hab hba ↦ by
      rcases lt_trichotomy (Finsupp.weight w a) (Finsupp.weight w b) with hlt | heq | hgt
      · exact absurd (Or.inl hlt) hab
      · rcases lt_trichotomy (m.toSyn a) (m.toSyn b) with hm | hm | hm
        · exact absurd (Or.inr ⟨heq, hm⟩) hab
        · exact m.toSyn.injective hm
        · exact absurd (Or.inr ⟨heq.symm, hm⟩) hba
      · exact absurd (Or.inl hgt) hba
    add_lt_add_right := fun {a b} hab c ↦ by
      rcases hab with hlt | ⟨heq, hm⟩
      · exact Or.inl (by rw [map_add, map_add]; exact add_lt_add_left hlt (Finsupp.weight w c))
      · refine Or.inr ⟨by rw [map_add, map_add, heq], ?_⟩
        rw [map_add, map_add]; exact add_lt_add_left hm (m.toSyn c)
    zero_lt := fun a ha ↦ by
      have h0 : 0 ≤ Finsupp.weight w a := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_nonneg fun i _ ↦ by
          rw [nsmul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (hw i)
      rcases lt_or_eq_of_le h0 with hlt | heq
      · exact Or.inl (by rwa [map_zero])
      · refine Or.inr ⟨by rw [map_zero, heq], ?_⟩
        rw [map_zero, m.toSyn_lt_iff_ne_zero, ne_eq, m.toSyn_eq_zero_iff]; exact ha }

/-- Refine a monomial order `m` on finite `σ` by a nonnegative real weight vector `w : σ → ℝ`,
comparing `Finsupp.weight w` first and breaking ties with `m`. Implemented via
`MonomialOrder.ofGlobalMonomialOrderOnSyn m`, preserving `m.syn` and universe `{u, w}`. -/
@[expose]
noncomputable def weightRefined {σ : Type u} [Finite σ] (m : MonomialOrder.{u, w} σ)
    (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) : MonomialOrder.{u, w} σ :=
  @ofGlobalMonomialOrderOnSyn σ _ m (weightRefinedLT m w)
    (isGlobalMonomialOrder_weightRefinedLT m w hw)

@[simp, grind =]
theorem weightRefined_lt_iff {σ : Type u} [Finite σ] (m : MonomialOrder.{u, w} σ)
    (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) {a b : σ →₀ ℕ} :
    a ≺[m.weightRefined w hw] b ↔
      Finsupp.weight w a < Finsupp.weight w b ∨
        Finsupp.weight w a = Finsupp.weight w b ∧ a ≺[m] b :=
  @ofGlobalMonomialOrderOnSyn_lt_iff _ _ m (weightRefinedLT m w)
    (isGlobalMonomialOrder_weightRefinedLT m w hw) a b

@[simp, grind =]
theorem weightRefined_le_iff {σ : Type u} [Finite σ] (m : MonomialOrder.{u, w} σ)
    (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) {a b : σ →₀ ℕ} :
    a ≼[m.weightRefined w hw] b ↔
      Finsupp.weight w a < Finsupp.weight w b ∨
        Finsupp.weight w a = Finsupp.weight w b ∧ a ≼[m] b := by
  rw [weightRefined, @ofGlobalMonomialOrderOnSyn_le_iff _ _ m (weightRefinedLT m w)
    (isGlobalMonomialOrder_weightRefinedLT m w hw)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | hlt | ⟨heq, hm⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hm.le⟩
  · rcases h with hlt | ⟨heq, hm⟩
    · exact Or.inr (Or.inl hlt)
    · rcases lt_or_eq_of_le hm with hmlt | hmeq
      · exact Or.inr (Or.inr ⟨heq, hmlt⟩)
      · exact Or.inl (m.toSyn.injective hmeq)

/-- Pointwise equal weight vectors produce equal `weightRefined` monomial orders. -/
theorem weightRefined_congr {σ : Type u} [Finite σ] (m : MonomialOrder.{u, w} σ)
    {w₁ w₂ : σ → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i)
    (h : ∀ i, w₁ i = w₂ i) :
    m.weightRefined w₁ hw₁ = m.weightRefined w₂ hw₂ := by
  obtain rfl : w₁ = w₂ := funext h
  rfl

/-- A weak comparison in `m.weightRefined w hw` never decreases `w`-weight. -/
theorem weight_le_of_weightRefined_le {σ : Type u} [Finite σ] (m : MonomialOrder.{u, w} σ)
    (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) {a b : σ →₀ ℕ}
    (h : a ≼[m.weightRefined w hw] b) : Finsupp.weight w a ≤ Finsupp.weight w b := by
  rcases (m.weightRefined_le_iff w hw).1 h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Strict weight inequality yields strict comparison in `m.weightRefined w hw`. -/
theorem weightRefined_lt_of_weight_lt {σ : Type u} [Finite σ] (m : MonomialOrder.{u, w} σ)
    (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) {a b : σ →₀ ℕ}
    (h : Finsupp.weight w a < Finsupp.weight w b) : a ≺[m.weightRefined w hw] b :=
  (m.weightRefined_lt_iff w hw).2 (Or.inl h)

/-- Equal-weight monomials are strictly compared in `m.weightRefined w hw` according to `m`. -/
theorem weightRefined_lt_iff_of_weight_eq {σ : Type u} [Finite σ] (m : MonomialOrder.{u, w} σ)
    (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) {a b : σ →₀ ℕ}
    (h : Finsupp.weight w a = Finsupp.weight w b) :
    a ≺[m.weightRefined w hw] b ↔ a ≺[m] b := by
  simp [weightRefined_lt_iff, h]

private lemma weight_natCast_apply {σ : Type*} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun i ↦ (w i : ℝ)) a = (Finsupp.weight w a : ℝ) := by
  simp [Finsupp.weight_apply, Finsupp.sum]

/-- On nonnegative integer weights cast to `ℝ`, strict comparison in `MonomialOrder.weightRefined`
coincides with `MonomialOrder.weightRefinement`. -/
theorem weightRefined_natCast_lt_iff {σ : Type u} [Finite σ] (m : MonomialOrder.{u, w} σ)
    (w : σ → ℕ) {a b : σ →₀ ℕ} :
    a ≺[m.weightRefined (fun i ↦ (w i : ℝ)) (fun i ↦ Nat.cast_nonneg (w i))] b ↔
      a ≺[m.weightRefinement w] b := by
  rw [weightRefined_lt_iff, weightRefinement_lt_iff, weight_natCast_apply, weight_natCast_apply,
    Nat.cast_lt, Nat.cast_inj]

/-- On nonnegative integer weights cast to `ℝ`, weak comparison in `MonomialOrder.weightRefined`
coincides with `MonomialOrder.weightRefinement`. -/
theorem weightRefined_natCast_le_iff {σ : Type u} [Finite σ] (m : MonomialOrder.{u, w} σ)
    (w : σ → ℕ) {a b : σ →₀ ℕ} :
    a ≼[m.weightRefined (fun i ↦ (w i : ℝ)) (fun i ↦ Nat.cast_nonneg (w i))] b ↔
      a ≼[m.weightRefinement w] b := by
  rw [weightRefined_le_iff, weightRefinement_le_iff, weight_natCast_apply, weight_natCast_apply,
    Nat.cast_lt, Nat.cast_inj]

section LeadingData

open MvPolynomial

variable {σ : Type u} [Finite σ] (m : MonomialOrder.{u, w} σ) (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i)
  {R : Type*} [CommSemiring R]

/-- Every exponent in `f.support` has `w`-weight at most that of `(m.weightRefined w hw).degree f`.
-/
theorem weight_le_weight_degree_weightRefined {f : MvPolynomial σ R} {a : σ →₀ ℕ}
    (ha : a ∈ f.support) :
    Finsupp.weight w a ≤ Finsupp.weight w ((m.weightRefined w hw).degree f) :=
  m.weight_le_of_weightRefined_le w hw ((m.weightRefined w hw).le_degree ha)

/-- For a nonzero polynomial `f`, the `w`-weight of `(m.weightRefined w hw).degree f` is at most
`MvPolynomial.realWeightedDeg w f`. -/
theorem weight_degree_weightRefined_le {f : MvPolynomial σ R} (hf : f ≠ 0) :
    Finsupp.weight w ((m.weightRefined w hw).degree f) ≤ MvPolynomial.realWeightedDeg w f :=
  MvPolynomial.le_realWeightedDeg w ((m.weightRefined w hw).degree_mem_support hf)

/-- The real-weighted degree `MvPolynomial.realWeightedDeg w f` is always at most the `w`-weight of
`(m.weightRefined w hw).degree f` (including at `f = 0`, where `-1 ≤ 0`). -/
theorem realWeightedDeg_le_weight_degree_weightRefined (f : MvPolynomial σ R) :
    MvPolynomial.realWeightedDeg w f ≤ Finsupp.weight w ((m.weightRefined w hw).degree f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · obtain ⟨d, hd, hdw⟩ := MvPolynomial.exists_mem_support_weight_eq_realWeightedDeg w hf
    exact hdw ▸ m.weight_le_weight_degree_weightRefined w hw hd

/-- For a nonzero polynomial `f`, the `w`-weight of `(m.weightRefined w hw).degree f` equals
`MvPolynomial.realWeightedDeg w f`. -/
theorem weight_degree_weightRefined {f : MvPolynomial σ R} (hf : f ≠ 0) :
    Finsupp.weight w ((m.weightRefined w hw).degree f) = MvPolynomial.realWeightedDeg w f :=
  le_antisymm (m.weight_degree_weightRefined_le w hw hf)
    (m.realWeightedDeg_le_weight_degree_weightRefined w hw f)

/-- If every support monomial of `f` has `w`-weight at most that of `m.degree f`, refining `m` by
`w` leaves the leading exponent of `f` unchanged. -/
theorem degree_weightRefined_of_forall_support_le {f : MvPolynomial σ R}
    (h : ∀ a ∈ f.support, Finsupp.weight w a ≤ Finsupp.weight w (m.degree f)) :
    (m.weightRefined w hw).degree f = m.degree f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  refine m.degree_eq_of_forall_lt (m.weightRefined w hw) f fun a ha hne ↦ ?_
  have hm : a ≺[m] m.degree f :=
    lt_of_le_of_ne (m.le_degree ha) (m.toSyn.injective.ne hne)
  rcases lt_or_eq_of_le (h a ha) with hlt | heq
  · exact (m.weightRefined_lt_iff w hw).2 (Or.inl hlt)
  · exact (m.weightRefined_lt_iff w hw).2 (Or.inr ⟨heq, hm⟩)

/-- Refining by `w` does not change the leading exponent of a `w`-homogeneous polynomial. -/
theorem degree_weightRefined_of_isWeightedHomogeneous {f : MvPolynomial σ R} {r : ℝ}
    (hf : f.IsWeightedHomogeneous w r) :
    (m.weightRefined w hw).degree f = m.degree f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  refine m.degree_weightRefined_of_forall_support_le w hw fun a ha ↦ ?_
  rw [hf (mem_support_iff.1 ha), hf (mem_support_iff.1 (m.degree_mem_support hf0))]

/-- Refining by `w` leaves the leading exponent of `MvPolynomial.realWeightInitialForm w f`
unchanged. -/
theorem degree_weightRefined_realWeightInitialForm (f : MvPolynomial σ R) :
    (m.weightRefined w hw).degree (MvPolynomial.realWeightInitialForm w f) =
      m.degree (MvPolynomial.realWeightInitialForm w f) :=
  m.degree_weightRefined_of_isWeightedHomogeneous w hw
    (MvPolynomial.isWeightedHomogeneous_realWeightInitialForm w f)

/-- The leading exponent of `f` under `m.weightRefined w hw` is the `m`-leading exponent of its
real-weighted initial form `MvPolynomial.realWeightInitialForm w f`. -/
theorem degree_weightRefined (f : MvPolynomial σ R) :
    (m.weightRefined w hw).degree f = m.degree (MvPolynomial.realWeightInitialForm w f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have h := (m.weightRefined w hw).degree_weightedHomogeneousComponent_weight_degree w f
  rw [m.weight_degree_weightRefined w hw hf, ← MvPolynomial.realWeightInitialForm_def] at h
  rw [← h, m.degree_weightRefined_realWeightInitialForm]

/-- The leading coefficient of `f` under `m.weightRefined w hw` is the `m`-leading coefficient of
`MvPolynomial.realWeightInitialForm w f`. -/
theorem leadingCoeff_weightRefined (f : MvPolynomial σ R) :
    (m.weightRefined w hw).leadingCoeff f =
      m.leadingCoeff (MvPolynomial.realWeightInitialForm w f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have h := (m.weightRefined w hw).leadingCoeff_weightedHomogeneousComponent_weight_degree w f
  rw [m.weight_degree_weightRefined w hw hf, ← MvPolynomial.realWeightInitialForm_def] at h
  rw [← h]
  exact m.leadingCoeff_eq_of_degree_eq (m.weightRefined w hw)
    (m.degree_weightRefined_realWeightInitialForm w hw f)

/-- The leading term of `f` under `m.weightRefined w hw` is the `m`-leading term of
`MvPolynomial.realWeightInitialForm w f`. -/
theorem leadingTerm_weightRefined (f : MvPolynomial σ R) :
    (m.weightRefined w hw).leadingTerm f =
      m.leadingTerm (MvPolynomial.realWeightInitialForm w f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have h := (m.weightRefined w hw).leadingTerm_weightedHomogeneousComponent_weight_degree w f
  rw [m.weight_degree_weightRefined w hw hf, ← MvPolynomial.realWeightInitialForm_def] at h
  rw [← h]
  exact m.leadingTerm_eq_of_degree_eq (m.weightRefined w hw)
    (m.degree_weightRefined_realWeightInitialForm w hw f)

end LeadingData

end WeightRefined

/-! ### 3. Weight compatibility `MonomialOrder.IsWeightCompatible` -/

section WeightCompatible

/-- A monomial order `m` on `σ →₀ ℕ` is compatible with a real weight vector `w : σ → ℝ` if
strict `w`-weight inequality implies strict comparison in `m`. -/
@[expose]
def IsWeightCompatible {σ : Type*} (m : MonomialOrder σ) (w : σ → ℝ) : Prop :=
  ∀ a b : σ →₀ ℕ, Finsupp.weight w a < Finsupp.weight w b → a ≺[m] b

/-- Equivalent characterization of `MonomialOrder.IsWeightCompatible`. -/
lemma isWeightCompatible_iff {σ : Type*} (m : MonomialOrder σ) (w : σ → ℝ) :
    m.IsWeightCompatible w ↔
      ∀ a b : σ →₀ ℕ, Finsupp.weight w a < Finsupp.weight w b → a ≺[m] b :=
  Iff.rfl

/-- Any weight vector compatible with a `MonomialOrder` is pointwise nonnegative. -/
theorem IsWeightCompatible.nonneg {σ : Type*} {m : MonomialOrder σ} {w : σ → ℝ}
    (hw : m.IsWeightCompatible w) (i : σ) : 0 ≤ w i := by
  by_contra! hi
  have hlt := hw (Finsupp.single i 1) 0 (by simpa [Finsupp.weight_single] using hi)
  exact absurd hlt (not_lt_of_ge (by simp))

/-- Zero weights are compatible with every monomial order. -/
theorem isWeightCompatible_zero {σ : Type*} (m : MonomialOrder σ) :
    m.IsWeightCompatible 0 := by
  intro a b hab
  simp [Finsupp.weight_apply] at hab

section PolynomialData

open MvPolynomial

variable {σ R : Type*} [CommSemiring R] {m : MonomialOrder σ} {w : σ → ℝ}

/-- Under weight compatibility, every exponent in `f.support` has `w`-weight at most that of
`m.degree f`. -/
theorem IsWeightCompatible.weight_le_degree (hw : m.IsWeightCompatible w)
    {f : MvPolynomial σ R} {β : σ →₀ ℕ} (hβ : β ∈ f.support) :
    Finsupp.weight w β ≤ Finsupp.weight w (m.degree f) :=
  le_of_not_gt fun hlt ↦ (m.le_degree hβ).not_gt (hw _ _ hlt)

/-- Under weight compatibility, `MvPolynomial.realWeightedDeg w f` is bounded above by the
`w`-weight of `m.degree f` (including at `f = 0`, where `-1 ≤ 0`). -/
theorem IsWeightCompatible.realWeightedDeg_le_weight_degree (hw : m.IsWeightCompatible w)
    (f : MvPolynomial σ R) :
    MvPolynomial.realWeightedDeg w f ≤ Finsupp.weight w (m.degree f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact (MvPolynomial.realWeightedDeg_le_iff w hf).2 fun _ hd ↦ hw.weight_le_degree hd

/-- Under weight compatibility, for any nonzero polynomial `f`, `MvPolynomial.realWeightedDeg w f`
equals the `w`-weight of `m.degree f`. -/
theorem IsWeightCompatible.realWeightedDeg_eq_weight_degree (hw : m.IsWeightCompatible w)
    {f : MvPolynomial σ R} (hf : f ≠ 0) :
    MvPolynomial.realWeightedDeg w f = Finsupp.weight w (m.degree f) :=
  le_antisymm (hw.realWeightedDeg_le_weight_degree f)
    (MvPolynomial.le_realWeightedDeg w (m.degree_mem_support hf))

/-- Under weight compatibility, `MvPolynomial.realWeightInitialForm w f` has the same `m`-leading
exponent as `f`. -/
theorem IsWeightCompatible.degree_realWeightInitialForm (hw : m.IsWeightCompatible w)
    (f : MvPolynomial σ R) :
    m.degree (MvPolynomial.realWeightInitialForm w f) = m.degree f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [MvPolynomial.realWeightInitialForm_def, hw.realWeightedDeg_eq_weight_degree hf]
  exact m.degree_weightedHomogeneousComponent_weight_degree w f

/-- Under weight compatibility, `MvPolynomial.realWeightInitialForm w f` has the same `m`-leading
coefficient as `f`. -/
theorem IsWeightCompatible.leadingCoeff_realWeightInitialForm (hw : m.IsWeightCompatible w)
    (f : MvPolynomial σ R) :
    m.leadingCoeff (MvPolynomial.realWeightInitialForm w f) = m.leadingCoeff f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [MvPolynomial.realWeightInitialForm_def, hw.realWeightedDeg_eq_weight_degree hf]
  exact m.leadingCoeff_weightedHomogeneousComponent_weight_degree w f

/-- Under weight compatibility, `MvPolynomial.realWeightInitialForm w f` has the same `m`-leading
term as `f`. -/
theorem IsWeightCompatible.leadingTerm_realWeightInitialForm (hw : m.IsWeightCompatible w)
    (f : MvPolynomial σ R) :
    m.leadingTerm (MvPolynomial.realWeightInitialForm w f) = m.leadingTerm f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [MvPolynomial.realWeightInitialForm_def, hw.realWeightedDeg_eq_weight_degree hf]
  exact m.leadingTerm_weightedHomogeneousComponent_weight_degree w f

end PolynomialData

/-- Over any nontrivial commutative semiring `R`, a monomial order `m` is compatible with `w` iff
for every `f : MvPolynomial σ R`, the `m`-leading exponent of `f` maximizes `Finsupp.weight w` on
`f.support`. -/
theorem isWeightCompatible_iff_forall_weight_le_degree {σ : Type*} (R : Type*) [CommSemiring R]
    [Nontrivial R] (m : MonomialOrder σ) (w : σ → ℝ) :
    m.IsWeightCompatible w ↔
      ∀ (f : MvPolynomial σ R), ∀ β ∈ f.support,
        Finsupp.weight w β ≤ Finsupp.weight w (m.degree f) := by
  refine ⟨fun hw _ _ hβ ↦ hw.weight_le_degree hβ, fun h a b hab ↦ ?_⟩
  classical
  have hne : a ≠ b := fun heq ↦ hab.ne (congrArg (Finsupp.weight w) heq)
  let f : MvPolynomial σ R := MvPolynomial.monomial a 1 + MvPolynomial.monomial b 1
  have ha : a ∈ f.support := by
    simp [f, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, hne]
  have hb : b ∈ f.support := by
    simp [f, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, hne.symm]
  have hf : f ≠ 0 := MvPolynomial.ne_zero_iff.2 ⟨a, MvPolynomial.mem_support_iff.1 ha⟩
  have hsupp : m.degree f = a ∨ m.degree f = b := by
    have hd := MvPolynomial.support_add (p := MvPolynomial.monomial a (1 : R))
      (q := MvPolynomial.monomial b 1) (m.degree_mem_support hf)
    rcases Finset.mem_union.1 hd with hda | hdb
    · exact Or.inl (Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hda))
    · exact Or.inr (Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hdb))
  have hdeg_b : m.degree f = b := by
    rcases hsupp with hda | hdb
    · exact absurd (by simpa [hda] using h f b hb) hab.not_ge
    · exact hdb
  exact lt_of_le_of_ne (hdeg_b ▸ m.le_degree ha) (m.toSyn.injective.ne hne)

/-- The real-weight refinement `m.weightRefined w hw` is always compatible with `w`. -/
theorem isWeightCompatible_weightRefined {σ : Type u} [Finite σ] (m : MonomialOrder.{u, w} σ)
    (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) : (m.weightRefined w hw).IsWeightCompatible w :=
  fun _ _ hab ↦ (m.weightRefined_lt_iff w hw).2 (Or.inl hab)

/-- If `m` is already compatible with `w`, refining `m` by `w` returns `m` identically (preserving
`m.syn` and universe `{u, w}`). -/
theorem weightRefined_eq_self_of_isWeightCompatible {σ : Type u} [Finite σ]
    (m : MonomialOrder.{u, w} σ) (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hcomp : m.IsWeightCompatible w) : m.weightRefined w hw = m := by
  refine @ofGlobalMonomialOrderOnSyn_eq_of_iff _ _ m (weightRefinedLT m w)
    (isGlobalMonomialOrder_weightRefinedLT m w hw) fun a b ↦ ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
  · rcases h with hlt | ⟨_, hm⟩
    · exact hcomp a b hlt
    · exact hm
  · have hle : Finsupp.weight w a ≤ Finsupp.weight w b :=
      le_of_not_gt fun hgt ↦ lt_asymm hab (hcomp b a hgt)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hab⟩

/-- `m.weightRefined w hw = m` holds if and only if `m` is compatible with `w`. -/
theorem weightRefined_eq_self_iff_isWeightCompatible {σ : Type u} [Finite σ]
    (m : MonomialOrder.{u, w} σ) (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    m.weightRefined w hw = m ↔ m.IsWeightCompatible w :=
  ⟨fun h ↦ h ▸ m.isWeightCompatible_weightRefined w hw,
    m.weightRefined_eq_self_of_isWeightCompatible w hw⟩

/-- Any monomial order `m` realizing `matrixMonomialLT M` is compatible with the first row
`M ⊥`. -/
theorem isWeightCompatible_of_matrixMonomialLT {n : Type*} [LinearOrder n] [Fintype n] [OrderBot n]
    (m : MonomialOrder n) (M : Matrix n n ℝ)
    (hm : ∀ a b : n →₀ ℕ, a ≺[m] b ↔ matrixMonomialLT M a b) :
    m.IsWeightCompatible (M ⊥) :=
  fun a b hab ↦ (hm a b).2 (matrixMonomialLT_of_weight_row_bot_lt hab)

/-- Refining a monomial order `m` realizing `matrixMonomialLT M` by the first row `M ⊥` leaves `m`
unchanged. -/
theorem weightRefined_eq_self_of_matrixMonomialLT {n : Type u} [LinearOrder n] [Fintype n]
    [OrderBot n] (m : MonomialOrder.{u, w} n) (M : Matrix n n ℝ) (hw : ∀ j, 0 ≤ M ⊥ j)
    (hm : ∀ a b : n →₀ ℕ, a ≺[m] b ↔ matrixMonomialLT M a b) :
    m.weightRefined (M ⊥) hw = m :=
  m.weightRefined_eq_self_of_isWeightCompatible (M ⊥) hw
    (m.isWeightCompatible_of_matrixMonomialLT M hm)

end WeightCompatible

end MonomialOrder

/-! ### 4. Irrational counterexample and separation witnesses on `Fin 2` -/

section Witnesses

/-- Upper-triangular matrix `((1, √2), (0, 1))` on `Fin 2`: invertible with positive first row,
hence defining a real weighted degree order that is not an integer weighted degree order. -/
@[expose]
noncomputable def irrationalWeightCounterexampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else Real.sqrt 2) else (if j = 0 then 0 else 1)

/-- `irrationalWeightCounterexampleMatrix` has unit determinant `1`. -/
theorem isUnit_det_irrationalWeightCounterexampleMatrix :
    IsUnit irrationalWeightCounterexampleMatrix.det := by
  rw [Matrix.det_fin_two]
  simp [irrationalWeightCounterexampleMatrix]

/-- Every entry in the first row `⊥` of `irrationalWeightCounterexampleMatrix` is strictly
positive. -/
theorem firstRow_pos_irrationalWeightCounterexampleMatrix (j : Fin 2) :
    0 < irrationalWeightCounterexampleMatrix ⊥ j := by
  have hbot : (⊥ : Fin 2) = 0 := rfl
  rw [hbot]
  fin_cases j <;> simp [irrationalWeightCounterexampleMatrix]

/-- `matrixMonomialLT irrationalWeightCounterexampleMatrix` is a real weighted degree ordering. -/
theorem isRealWeightedDegreeOrder_irrationalWeightCounterexampleMatrix :
    IsRealWeightedDegreeOrder (matrixMonomialLT irrationalWeightCounterexampleMatrix) :=
  (isRealWeightedDegreeOrder_matrixMonomialLT_iff
    isUnit_det_irrationalWeightCounterexampleMatrix).2
    firstRow_pos_irrationalWeightCounterexampleMatrix

/-- `matrixMonomialLT irrationalWeightCounterexampleMatrix` is a global monomial order. -/
theorem isGlobalMonomialOrder_irrationalWeightCounterexampleMatrix :
    IsGlobalMonomialOrder (matrixMonomialLT irrationalWeightCounterexampleMatrix) :=
  (isGlobalMonomialOrder_matrixMonomialLT_iff isUnit_det_irrationalWeightCounterexampleMatrix).2
    fun j ↦ ⟨0, fun k hk ↦ absurd hk (Fin.not_lt_zero k),
      firstRow_pos_irrationalWeightCounterexampleMatrix j⟩

/-- `irrationalWeightCounterexampleMatrix` has strictly positive first row and defines a real
weighted degree order, yet does not define an integer weighted degree order. -/
theorem not_isWeightedDegreeOrder_irrationalWeightCounterexampleMatrix :
    ¬ IsWeightedDegreeOrder (matrixMonomialLT irrationalWeightCounterexampleMatrix) := by
  rw [isWeightedDegreeOrder_matrixMonomialLT_iff isUnit_det_irrationalWeightCounterexampleMatrix]
  rintro ⟨c, w, -, hw, hMeq⟩
  have hbot : (⊥ : Fin 2) = 0 := rfl
  have h0 : (1 : ℝ) = c * (w 0 : ℝ) := by
    simpa [irrationalWeightCounterexampleMatrix, hbot] using hMeq 0
  have h1 : Real.sqrt 2 = c * (w 1 : ℝ) := by
    simpa [irrationalWeightCounterexampleMatrix, hbot] using hMeq 1
  have hw0 : (w 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hw 0).ne'
  have hrat : Real.sqrt 2 = (w 1 : ℝ) / (w 0 : ℝ) := by
    rw [eq_div_iff hw0, h1, mul_right_comm, ← h0, one_mul]
  exact irrational_sqrt_two.ne_rational (w 1) (w 0) hrat

/-- Upper-triangular integer matrix `((1, 2), (0, 1))` on `Fin 2` defining an integer weighted
degree ordering. -/
@[expose]
def integerWeightWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 0 else 1)

/-- `integerWeightWitnessMatrix` has unit determinant `1`. -/
theorem isUnit_det_integerWeightWitnessMatrix : IsUnit integerWeightWitnessMatrix.det := by
  rw [Matrix.det_fin_two]
  simp [integerWeightWitnessMatrix]

/-- `matrixMonomialLT integerWeightWitnessMatrix` is an integer weighted degree ordering on
`Fin 2`. -/
theorem isWeightedDegreeOrder_integerWeightWitnessMatrix :
    IsWeightedDegreeOrder (matrixMonomialLT integerWeightWitnessMatrix) := by
  rw [isWeightedDegreeOrder_matrixMonomialLT_iff isUnit_det_integerWeightWitnessMatrix]
  have hbot : (⊥ : Fin 2) = 0 := rfl
  refine ⟨1, fun j ↦ if j = 0 then 1 else 2, one_pos, fun j ↦ by fin_cases j <;> norm_num,
    fun j ↦ ?_⟩
  rw [hbot]
  fin_cases j <;> simp [integerWeightWitnessMatrix]

/-- The `2 × 2` identity matrix induces a global monomial order (`lex`) that is not a real
weighted degree order. -/
theorem not_isRealWeightedDegreeOrder_one_fin_two :
    ¬ IsRealWeightedDegreeOrder (matrixMonomialLT (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [isRealWeightedDegreeOrder_matrixMonomialLT_iff (by simp)]
  intro hpos
  have hbot : (⊥ : Fin 2) = 0 := rfl
  have h := hpos 1
  rw [hbot] at h
  simp at h

/-- On `Fin 2`, integer weighted degree orderings, real weighted degree orderings, and general
global matrix orderings form strictly nested classes. -/
theorem exists_nontrivial_weightedDegreeOrder_separation :
    Nontrivial (Fin 2) ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit M.det ∧ IsWeightedDegreeOrder (matrixMonomialLT M)) ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit M.det ∧ IsRealWeightedDegreeOrder (matrixMonomialLT M) ∧
        ¬ IsWeightedDegreeOrder (matrixMonomialLT M)) ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit M.det ∧ IsGlobalMonomialOrder (matrixMonomialLT M) ∧
        ¬ IsRealWeightedDegreeOrder (matrixMonomialLT M)) := by
  refine ⟨inferInstance,
    ⟨integerWeightWitnessMatrix, isUnit_det_integerWeightWitnessMatrix,
      isWeightedDegreeOrder_integerWeightWitnessMatrix⟩,
    ⟨irrationalWeightCounterexampleMatrix, isUnit_det_irrationalWeightCounterexampleMatrix,
      isRealWeightedDegreeOrder_irrationalWeightCounterexampleMatrix,
      not_isWeightedDegreeOrder_irrationalWeightCounterexampleMatrix⟩,
    ⟨1, by simp, (isGlobalMonomialOrder_matrixMonomialLT_iff (by simp)).2 fun j ↦
      ⟨j, fun k hk ↦ by simp [hk.ne], by simp⟩,
      not_isRealWeightedDegreeOrder_one_fin_two⟩⟩

/-- On `Fin 2`, `MonomialOrder.lex` admits both compatible (`weightRefined = m`) and incompatible
(`weightRefined ≠ m`) real-weight refinements. -/
theorem exists_nontrivial_weightRefined_compatibility_separation :
    Nontrivial (Fin 2) ∧
      (∃ (m : MonomialOrder.{0, 0} (Fin 2)) (w : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i),
        m.IsWeightCompatible w ∧ m.weightRefined w hw = m) ∧
      (∃ (m : MonomialOrder.{0, 0} (Fin 2)) (w : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i),
        ¬ m.IsWeightCompatible w ∧ (m.weightRefined w hw).IsWeightCompatible w ∧
        m.weightRefined w hw ≠ m) := by
  let lex₂ : MonomialOrder.{0, 0} (Fin 2) := MonomialOrder.lex
  let w₁ : Fin 2 → ℝ := fun _ ↦ 0
  have hw₁ : ∀ i, 0 ≤ w₁ i := fun _ ↦ le_rfl
  let w₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else Real.sqrt 2
  have hw₂ : ∀ i, 0 ≤ w₂ i := fun i ↦ by fin_cases i <;> positivity
  have hcomp₁ : lex₂.IsWeightCompatible w₁ := MonomialOrder.isWeightCompatible_zero lex₂
  have hncomp₂ : ¬ lex₂.IsWeightCompatible w₂ := by
    intro hc
    have hlt : Finsupp.weight w₂ (Finsupp.single 0 1) <
        Finsupp.weight w₂ (Finsupp.single 1 1) := by
      simp only [Finsupp.weight_single, one_smul, w₂, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hlex : (Finsupp.single (0 : Fin 2) 1) ≺[lex₂] (Finsupp.single 1 1) := hc _ _ hlt
    rw [MonomialOrder.lex_lt_iff] at hlex
    obtain ⟨i, hi, hlti⟩ := Finsupp.Lex.lt_iff.1 hlex
    fin_cases i
    · simp at hlti
    · have h0 := hi 0 Fin.zero_lt_one; simp at h0
  refine ⟨inferInstance,
    ⟨lex₂, w₁, hw₁, hcomp₁,
      MonomialOrder.weightRefined_eq_self_of_isWeightCompatible lex₂ w₁ hw₁ hcomp₁⟩,
    ⟨lex₂, w₂, hw₂, hncomp₂,
      MonomialOrder.isWeightCompatible_weightRefined lex₂ w₂ hw₂,
      fun heq ↦ hncomp₂ ((MonomialOrder.weightRefined_eq_self_iff_isWeightCompatible lex₂ w₂ hw₂).1
        heq)⟩⟩

end Witnesses

end
