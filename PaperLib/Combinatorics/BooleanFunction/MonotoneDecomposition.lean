module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity

import Mathlib.Algebra.BigOperators.Fin

/-!
# Poset Monotone Decomposition, Pivotal Coordinates, and Coordinate Restriction

This module develops finite poset monotone indicator decompositions, pivotal coordinate sets of
Boolean functions, coordinate-pinning restrictions, and concrete monotone and non-monotone
examples on Boolean hypercubes:

1. **Monotone and antitone indicator decompositions on finite preorders**: every nonnegative
   monotone real-valued function $f : \alpha \to \mathbb{R}$ on a finite preorder $\alpha$ is a
   positive conic combination $f = \sum_{i=1}^q c_i g_i$ of monotone $\{0, 1\}$-valued functions
   $g_i : \alpha \to \{0, 1\}$, and when $f \ne 0$ the leading term can be chosen as the support
   indicator $\mathbf{1}_{\{f \ne 0\}}$ weighted by the minimum positive value of $f$
   (`BooleanFunction.exists_monotone_indicator_decomp`). Order-duality yields the antitone version
   (`BooleanFunction.exists_antitone_indicator_decomp`), and Boolean-valued specializations
   (`BooleanFunction.exists_monotone_bool_decomp`,
   `BooleanFunction.exists_antitone_bool_decomp`) follow on finite Boolean hypercubes
   $\iota \to \mathrm{Bool}$.
2. **Pivotal coordinates and sensitivity bridges**: for $f : (\iota \to \mathrm{Bool}) \to
   \mathrm{Bool}$ on a finite type $\iota$, `BooleanFunction.pivotalCoords` collects the
   coordinates $j \in \iota$ where flipping $j$ can change the output at some configuration. Two
   configurations agreeing on `BooleanFunction.pivotalCoords` evaluate identically
   (`BooleanFunction.eq_of_eqOn_pivotalCoords`), and `BooleanFunction.pivotalCoords` is the union
   of `BooleanFunction.sensitiveCoords` across all inputs
   (`BooleanFunction.pivotalCoords_eq_biUnion_sensitiveCoords`). For monotone $f$, nonemptiness of
   `BooleanFunction.pivotalCoords` is equivalent to $f(\mathbf{true}) = \mathrm{true}$ and
   $f(\mathbf{false}) = \mathrm{false}$ (`BooleanFunction.Monotone.pivotalCoords_nonempty_iff`), and
   on a `Unique` index type the cardinality is $1$ or $0$
   (`BooleanFunction.Monotone.card_pivotalCoords_of_unique`).
3. **Coordinate restriction and examples**: pinning a subset $A \subseteq \iota$ to a fixed
   configuration $\eta$ via `BooleanFunction.restrictBoolFun` preserves monotonicity and
   anti-monotonicity and shrinks the pivotal set into $\mathrm{piv}(f) \setminus A$
   (`BooleanFunction.pivotalCoords_restrictBoolFun_subset`). Concrete examples on nontrivial index
   types and $\mathrm{Fin}\,2 \to \mathrm{Bool}$ include constants, dictatorships,
   `BooleanFunction.orBool`, and the non-monotone `BooleanFunction.parity` example whose endpoints
   agree despite having nonempty pivotal set.

## Main declarations

- `BooleanFunction.exists_monotone_indicator_decomp`,
  `BooleanFunction.exists_antitone_indicator_decomp`,
  `BooleanFunction.exists_monotone_bool_decomp`,
  `BooleanFunction.exists_monotone_bool_decomp_of_ne_zero`,
  `BooleanFunction.exists_antitone_bool_decomp`,
  `BooleanFunction.exists_antitone_bool_decomp_of_ne_zero`: conic $\{0, 1\}$-indicator and Boolean
  decompositions of nonnegative monotone and antitone functions.
- `BooleanFunction.pivotalCoords`, `BooleanFunction.pivotalCoords_def`,
  `BooleanFunction.mem_pivotalCoords_iff`, `BooleanFunction.mem_pivotalCoords_iff_of_monotone`,
  `BooleanFunction.eq_of_eqOn_pivotalCoords`, `BooleanFunction.pivotalCoords_const`,
  `BooleanFunction.pivotalCoords_eq_biUnion_sensitiveCoords`,
  `BooleanFunction.booleanSensitivity_le_card_pivotalCoords`: pivotal coordinate set and its
  evaluation and sensitivity API.
- `BooleanFunction.Monotone.pivotalCoords_nonempty_iff`,
  `BooleanFunction.Monotone.pivotalCoords_eq_empty_iff`,
  `BooleanFunction.Monotone.card_pivotalCoords_of_unique`: endpoint nonemptiness and unique-index
  cardinality characterizations for monotone Boolean functions.
- `BooleanFunction.restrictBoolFun`, `BooleanFunction.restrictBoolFun_def`,
  `BooleanFunction.restrictBoolFun_apply`, `BooleanFunction.Monotone.restrictBoolFun`,
  `BooleanFunction.Antitone.restrictBoolFun`,
  `BooleanFunction.pivotalCoords_restrictBoolFun_subset`: coordinate-pinning restriction and pivotal
  set shrinkage.
- `BooleanFunction.pivotalCoords_eval_coord`, `BooleanFunction.monotone_orBool`,
  `BooleanFunction.pivotalCoords_orBool`, `BooleanFunction.pivotalCoords_parity`,
  `BooleanFunction.exists_not_monotone_pivotalCoords_nonempty_eq_endpoints`: dictatorship,
  disjunction, and parity examples.

## References

* Krzysztof J. Szajowski, Małgorzata Średnicka, *Operation comfort vs. the importance of system
  components*, arXiv:2101.08205 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

/-! ### Poset Monotone and Antitone Indicator Decompositions -/

section MonotoneDecomp

private lemma exists_monotone_indicator_decomp_aux {α : Type*} [Fintype α] [Preorder α] :
    ∀ (n : ℕ) (f : α → ℝ), (Finset.univ.filter (fun x ↦ f x ≠ 0)).card = n →
      Monotone f → (∀ x, 0 ≤ f x) →
      ∃ (q : ℕ) (c : Fin q → ℝ) (g : Fin q → α → ℝ),
        (∀ i, 0 < c i) ∧
        (∀ i, Monotone (g i)) ∧
        (∀ i x, g i x = 0 ∨ g i x = 1) ∧
        f = ∑ i, c i • g i ∧
        (f ≠ 0 → ∃ hq : 0 < q,
          (∀ x, g ⟨0, hq⟩ x = if f x ≠ 0 then 1 else 0) ∧
          (∀ x, f x ≠ 0 → c ⟨0, hq⟩ ≤ f x) ∧
          (∃ x, f x = c ⟨0, hq⟩)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hcard hf_mono hf_nonneg
    by_cases hf0 : f = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        ?_, fun hne ↦ (hne hf0).elim⟩
      simp [hf0]
    · classical
      let supp : Finset α := Finset.univ.filter (fun x ↦ f x ≠ 0)
      have hsupp_ne : supp.Nonempty := by
        have hex : ∃ x, f x ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hf0 (funext hall)
        obtain ⟨x, hx⟩ := hex
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      let m : ℝ := supp.inf' hsupp_ne f
      obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := Finset.exists_mem_eq_inf' hsupp_ne f
      have hx₀_ne : f x₀ ≠ 0 := (Finset.mem_filter.mp hx₀_mem).2
      have hm_pos : 0 < m := by
        rw [show m = f x₀ from hx₀_eq]
        exact lt_of_le_of_ne (hf_nonneg x₀) hx₀_ne.symm
      have hm_le : ∀ x, f x ≠ 0 → m ≤ f x := fun x hx ↦
        Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      let g₀ : α → ℝ := fun x ↦ if f x ≠ 0 then 1 else 0
      have hg₀_val : ∀ x, g₀ x = 0 ∨ g₀ x = 1 := fun x ↦ by
        dsimp [g₀]
        split_ifs <;> simp
      have hg₀_mono : Monotone g₀ := by
        intro x y hxy
        dsimp [g₀]
        by_cases hx : f x = 0 <;> by_cases hy : f y = 0
        · simp [hx, hy]
        · simp [hx, hy]
        · have hle : f x ≤ f y := hf_mono hxy
          have hpos : 0 < f x := lt_of_le_of_ne (hf_nonneg x) (Ne.symm hx)
          linarith
        · simp [hx, hy]
      let f₁ : α → ℝ := f - m • g₀
      have hf₁_nonneg : ∀ x, 0 ≤ f₁ x := by
        intro x
        change 0 ≤ f x - m * g₀ x
        by_cases hx : f x = 0
        · simp [g₀, hx]
        · have hmx := hm_le x hx
          simp [g₀, hx, sub_nonneg.mpr hmx]
      have hf₁_mono : Monotone f₁ := by
        intro x y hxy
        change f x - m * g₀ x ≤ f y - m * g₀ y
        by_cases hx : f x = 0
        · have h0 : f x - m * g₀ x = 0 := by simp [g₀, hx]
          rw [h0]
          exact hf₁_nonneg y
        · have hy : f y ≠ 0 := by
            have hle : f x ≤ f y := hf_mono hxy
            have hpos : 0 < f x := lt_of_le_of_ne (hf_nonneg x) (Ne.symm hx)
            exact (hpos.trans_le hle).ne'
          simp only [g₀, hx, ne_eq, not_false_eq_true, ↓reduceIte, hy]
          linarith [hf_mono hxy]
      let supp₁ : Finset α := Finset.univ.filter (fun x ↦ f₁ x ≠ 0)
      have hsupp₁_ssub : supp₁ ⊂ supp := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x₀, hx₀_mem, ?_⟩
          simp only [supp₁, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          change f x₀ - m * g₀ x₀ = 0
          simp only [g₀, hx₀_ne, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
          exact sub_eq_zero.mpr hx₀_eq.symm
        · intro x hx
          simp only [supp₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hfx
          apply hx
          change f x - m * g₀ x = 0
          simp [g₀, hfx]
      have hlt : supp₁.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsupp₁_ssub
      obtain ⟨q₁, c₁, g₁, hc₁, hg₁_mono, hg₁_val, hf₁_sum, -⟩ :=
        ih supp₁.card hlt f₁ rfl hf₁_mono hf₁_nonneg
      refine ⟨q₁ + 1, Fin.cons m c₁, Fin.cons g₀ g₁, ?_, ?_, ?_, ?_, ?_⟩
      · exact Fin.cases hm_pos hc₁
      · exact Fin.cases hg₀_mono hg₁_mono
      · intro i x
        refine Fin.cases (hg₀_val x) (fun j ↦ hg₁_val j x) i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← hf₁_sum]
        ext x
        change f x = m * g₀ x + (f x - m * g₀ x)
        ring
      · intro _
        refine ⟨Nat.succ_pos q₁, fun x ↦ rfl, hm_le, ⟨x₀, hx₀_eq.symm⟩⟩

/-- Every nonnegative monotone real-valued function $f : \alpha \to \mathbb{R}$ on a finite
preorder decomposes as a positive conic combination $f = \sum_{i=0}^{q-1} c_i g_i$ of monotone
$\{0, 1\}$-valued functions $g_i : \alpha \to \mathbb{R}$. When $f \ne 0$, one has $q \ge 1$ and
the first term can be chosen as the support indicator $\mathbf{1}_{\{f \ne 0\}}$ with coefficient
equal to the minimum positive value of $f$. -/
theorem exists_monotone_indicator_decomp {α : Type*} [Finite α] [Preorder α]
    {f : α → ℝ} (hf_mono : Monotone f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    ∃ (q : ℕ) (c : Fin q → ℝ) (g : Fin q → α → ℝ),
      (∀ i, 0 < c i) ∧
      (∀ i, Monotone (g i)) ∧
      (∀ i x, g i x = 0 ∨ g i x = 1) ∧
      f = ∑ i, c i • g i ∧
      (f ≠ 0 → ∃ hq : 0 < q,
        (∀ x, g ⟨0, hq⟩ x = if f x ≠ 0 then 1 else 0) ∧
        (∀ x, f x ≠ 0 → c ⟨0, hq⟩ ≤ f x) ∧
        (∃ x, f x = c ⟨0, hq⟩)) := by
  classical
  have := Fintype.ofFinite α
  exact exists_monotone_indicator_decomp_aux _ f rfl hf_mono hf_nonneg

/-- Order-dual counterpart of `BooleanFunction.exists_monotone_indicator_decomp`: every nonnegative
antitone real-valued function $f : \alpha \to \mathbb{R}$ on a finite preorder decomposes as a
positive conic combination of antitone $\{0, 1\}$-valued functions, with leading term
$\mathbf{1}_{\{f \ne 0\}}$ weighted by the minimum positive value of $f$ whenever $f \ne 0$. -/
theorem exists_antitone_indicator_decomp {α : Type*} [Finite α] [Preorder α]
    {f : α → ℝ} (hf_anti : Antitone f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    ∃ (q : ℕ) (c : Fin q → ℝ) (g : Fin q → α → ℝ),
      (∀ i, 0 < c i) ∧
      (∀ i, Antitone (g i)) ∧
      (∀ i x, g i x = 0 ∨ g i x = 1) ∧
      f = ∑ i, c i • g i ∧
      (f ≠ 0 → ∃ hq : 0 < q,
        (∀ x, g ⟨0, hq⟩ x = if f x ≠ 0 then 1 else 0) ∧
        (∀ x, f x ≠ 0 → c ⟨0, hq⟩ ≤ f x) ∧
        (∃ x, f x = c ⟨0, hq⟩)) := by
  let fDual : αᵒᵈ → ℝ := f ∘ OrderDual.ofDual
  have hfDual_mono : Monotone fDual := fun _ _ h ↦ hf_anti h
  have hfDual_nonneg : ∀ x, 0 ≤ fDual x := fun x ↦ hf_nonneg (OrderDual.ofDual x)
  obtain ⟨q, c, g', hc, hg'_mono, hg'_val, hsum, hhead⟩ :=
    exists_monotone_indicator_decomp hfDual_mono hfDual_nonneg
  let g : Fin q → α → ℝ := fun i x ↦ g' i (OrderDual.toDual x)
  refine ⟨q, c, g, hc, ?_, fun i x ↦ hg'_val i (OrderDual.toDual x), ?_, ?_⟩
  · intro i x y hxy
    exact hg'_mono i hxy
  · ext x
    have hx := congr_fun hsum (OrderDual.toDual x)
    simpa [fDual, g] using hx
  · intro hne
    have hneDual : fDual ≠ 0 := fun h ↦ hne (funext fun x ↦ congr_fun h (OrderDual.toDual x))
    obtain ⟨hq, hg0, hmin, hex⟩ := hhead hneDual
    refine ⟨hq, fun x ↦ hg0 (OrderDual.toDual x), fun x hx ↦ hmin (OrderDual.toDual x) hx, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hex
    exact ⟨OrderDual.ofDual x₀, hx₀⟩

/-- Boolean hypercube specialization of `BooleanFunction.exists_monotone_indicator_decomp`: every
nonnegative monotone function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ on a finite index type
$\iota$ is a positive conic combination of indicators of monotone Boolean functions
$g_i : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
theorem exists_monotone_bool_decomp {ι : Type*} [Finite ι]
    {f : (ι → Bool) → ℝ} (hf_mono : Monotone f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    ∃ (q : ℕ) (c : Fin q → ℝ) (g : Fin q → (ι → Bool) → Bool),
      (∀ i, 0 < c i) ∧
      (∀ i, Monotone (g i)) ∧
      (∀ x, f x = ∑ i, c i * (if g i x then 1 else 0)) := by
  classical
  obtain ⟨q, c, g', hc, hg'_mono, hg'_val, hsum, -⟩ :=
    exists_monotone_indicator_decomp hf_mono hf_nonneg
  let g : Fin q → (ι → Bool) → Bool := fun i x ↦ decide (g' i x = 1)
  have hg_ind : ∀ i x, (if g i x then (1 : ℝ) else 0) = g' i x := by
    intro i x
    rcases hg'_val i x with h0 | h1
    · simp [g, h0]
    · simp [g, h1]
  refine ⟨q, c, g, hc, ?_, ?_⟩
  · intro i x y hxy
    dsimp [g]
    by_cases hx : g' i x = 1
    · have hy : g' i y = 1 := by
        rcases hg'_val i y with h0 | h1
        · linarith [hg'_mono i hxy, hx, h0]
        · exact h1
      simp [hx, hy]
    · simp [hx]
  · intro x
    have hx := congr_fun hsum x
    simpa [hg_ind] using hx

/-- Refined version of `BooleanFunction.exists_monotone_bool_decomp` for a nonzero nonnegative
monotone function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$: the decomposition has $q \ge 1$
and its leading Boolean function is the support predicate `fun x ↦ decide (f x ≠ 0)` weighted by
the minimum positive value of $f$. -/
theorem exists_monotone_bool_decomp_of_ne_zero {ι : Type*} [Finite ι]
    {f : (ι → Bool) → ℝ} (hf_mono : Monotone f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_ne : f ≠ 0) :
    ∃ (q : ℕ) (c : Fin q → ℝ) (g : Fin q → (ι → Bool) → Bool),
      0 < q ∧
      (∀ i, 0 < c i) ∧
      (∀ i, Monotone (g i)) ∧
      (∀ x, f x = ∑ i, c i * (if g i x then 1 else 0)) ∧
      (∀ hq : 0 < q,
        (∀ x, g ⟨0, hq⟩ x = decide (f x ≠ 0)) ∧
        (∀ x, f x ≠ 0 → c ⟨0, hq⟩ ≤ f x) ∧
        (∃ x, f x = c ⟨0, hq⟩)) := by
  classical
  obtain ⟨q, c, g', hc, hg'_mono, hg'_val, hsum, hhead⟩ :=
    exists_monotone_indicator_decomp hf_mono hf_nonneg
  obtain ⟨hq, hg0, hmin, hex⟩ := hhead hf_ne
  let g : Fin q → (ι → Bool) → Bool := fun i x ↦ decide (g' i x = 1)
  have hg_ind : ∀ i x, (if g i x then (1 : ℝ) else 0) = g' i x := by
    intro i x
    rcases hg'_val i x with h0 | h1
    · simp [g, h0]
    · simp [g, h1]
  refine ⟨q, c, g, hq, hc, ?_, ?_, ?_⟩
  · intro i x y hxy
    dsimp [g]
    by_cases hx : g' i x = 1
    · have hy : g' i y = 1 := by
        rcases hg'_val i y with h0 | h1
        · linarith [hg'_mono i hxy, hx, h0]
        · exact h1
      simp [hx, hy]
    · simp [hx]
  · intro x
    have hx := congr_fun hsum x
    simpa [hg_ind] using hx
  · intro hq'
    have hq_eq : (⟨0, hq'⟩ : Fin q) = ⟨0, hq⟩ := rfl
    refine ⟨fun x ↦ ?_, fun x hx ↦ hq_eq ▸ hmin x hx, hq_eq ▸ hex⟩
    have h0 := hg0 x
    dsimp [g]
    rw [hq_eq, h0]
    by_cases hx : f x ≠ 0 <;> simp [hx]

/-- Antitone Boolean hypercube counterpart of `BooleanFunction.exists_monotone_bool_decomp`. -/
theorem exists_antitone_bool_decomp {ι : Type*} [Finite ι]
    {f : (ι → Bool) → ℝ} (hf_anti : Antitone f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    ∃ (q : ℕ) (c : Fin q → ℝ) (g : Fin q → (ι → Bool) → Bool),
      (∀ i, 0 < c i) ∧
      (∀ i, Antitone (g i)) ∧
      (∀ x, f x = ∑ i, c i * (if g i x then 1 else 0)) := by
  classical
  obtain ⟨q, c, g', hc, hg'_anti, hg'_val, hsum, -⟩ :=
    exists_antitone_indicator_decomp hf_anti hf_nonneg
  let g : Fin q → (ι → Bool) → Bool := fun i x ↦ decide (g' i x = 1)
  have hg_ind : ∀ i x, (if g i x then (1 : ℝ) else 0) = g' i x := by
    intro i x
    rcases hg'_val i x with h0 | h1
    · simp [g, h0]
    · simp [g, h1]
  refine ⟨q, c, g, hc, ?_, ?_⟩
  · intro i x y hxy
    dsimp [g]
    by_cases hy : g' i y = 1
    · have hx : g' i x = 1 := by
        rcases hg'_val i x with h0 | h1
        · linarith [hg'_anti i hxy, hy, h0]
        · exact h1
      simp [hx, hy]
    · simp [hy]
  · intro x
    have hx := congr_fun hsum x
    simpa [hg_ind] using hx

/-- Refined version of `BooleanFunction.exists_antitone_bool_decomp` for a nonzero nonnegative
antitone function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$: the decomposition has $q \ge 1$
and its leading Boolean function is `fun x ↦ decide (f x ≠ 0)` weighted by the minimum positive
value of $f$. -/
theorem exists_antitone_bool_decomp_of_ne_zero {ι : Type*} [Finite ι]
    {f : (ι → Bool) → ℝ} (hf_anti : Antitone f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_ne : f ≠ 0) :
    ∃ (q : ℕ) (c : Fin q → ℝ) (g : Fin q → (ι → Bool) → Bool),
      0 < q ∧
      (∀ i, 0 < c i) ∧
      (∀ i, Antitone (g i)) ∧
      (∀ x, f x = ∑ i, c i * (if g i x then 1 else 0)) ∧
      (∀ hq : 0 < q,
        (∀ x, g ⟨0, hq⟩ x = decide (f x ≠ 0)) ∧
        (∀ x, f x ≠ 0 → c ⟨0, hq⟩ ≤ f x) ∧
        (∃ x, f x = c ⟨0, hq⟩)) := by
  classical
  obtain ⟨q, c, g', hc, hg'_anti, hg'_val, hsum, hhead⟩ :=
    exists_antitone_indicator_decomp hf_anti hf_nonneg
  obtain ⟨hq, hg0, hmin, hex⟩ := hhead hf_ne
  let g : Fin q → (ι → Bool) → Bool := fun i x ↦ decide (g' i x = 1)
  have hg_ind : ∀ i x, (if g i x then (1 : ℝ) else 0) = g' i x := by
    intro i x
    rcases hg'_val i x with h0 | h1
    · simp [g, h0]
    · simp [g, h1]
  refine ⟨q, c, g, hq, hc, ?_, ?_, ?_⟩
  · intro i x y hxy
    dsimp [g]
    by_cases hy : g' i y = 1
    · have hx : g' i x = 1 := by
        rcases hg'_val i x with h0 | h1
        · linarith [hg'_anti i hxy, hy, h0]
        · exact h1
      simp [hx, hy]
    · simp [hy]
  · intro x
    have hx := congr_fun hsum x
    simpa [hg_ind] using hx
  · intro hq'
    have hq_eq : (⟨0, hq'⟩ : Fin q) = ⟨0, hq⟩ := rfl
    refine ⟨fun x ↦ ?_, fun x hx ↦ hq_eq ▸ hmin x hx, hq_eq ▸ hex⟩
    have h0 := hg0 x
    dsimp [g]
    rw [hq_eq, h0]
    by_cases hx : f x ≠ 0 <;> simp [hx]

end MonotoneDecomp

/-! ### Pivotal Coordinates and Coordinate Restriction -/

section PivotalCoords

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite set of pivotal coordinates of a Boolean function $f : (\iota \to \mathrm{Bool}) \to
\mathrm{Bool}$, consisting of all coordinates $j \in \iota$ for which there exists an input
configuration $x : \iota \to \mathrm{Bool}$ where setting coordinate $j$ to `true` vs `false`
changes the value of $f$. -/
@[expose]
def pivotalCoords (f : (ι → Bool) → Bool) : Finset ι :=
  Finset.univ.filter (fun j ↦
    ∃ x : ι → Bool, f (Function.update x j true) ≠ f (Function.update x j false))

/-- Definitional unfolding of `BooleanFunction.pivotalCoords`. -/
lemma pivotalCoords_def (f : (ι → Bool) → Bool) :
    pivotalCoords f = Finset.univ.filter (fun j ↦
      ∃ x : ι → Bool, f (Function.update x j true) ≠ f (Function.update x j false)) :=
  rfl

/-- A coordinate $j \in \iota$ belongs to `BooleanFunction.pivotalCoords` of $f$ if and only if
some configuration $x$ witnesses
$f(x^{j \mapsto \mathrm{true}}) \ne f(x^{j \mapsto \mathrm{false}})$. -/
lemma mem_pivotalCoords_iff {f : (ι → Bool) → Bool} {j : ι} :
    j ∈ pivotalCoords f ↔
      ∃ x : ι → Bool, f (Function.update x j true) ≠ f (Function.update x j false) := by
  simp [pivotalCoords]

/-- For a monotone Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$, coordinate
$j$ is pivotal if and only if some configuration $x$ satisfies
$f(x^{j \mapsto \mathrm{true}}) = \mathrm{true}$ and
$f(x^{j \mapsto \mathrm{false}}) = \mathrm{false}$. -/
lemma mem_pivotalCoords_iff_of_monotone {f : (ι → Bool) → Bool} (hf : Monotone f) {j : ι} :
    j ∈ pivotalCoords f ↔ ∃ x : ι → Bool,
      f (Function.update x j true) = true ∧ f (Function.update x j false) = false := by
  rw [mem_pivotalCoords_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, ht, hf'⟩ ↦ ⟨x, by simp [ht, hf']⟩⟩
  have hle : Function.update x j false ≤ Function.update x j true := by
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have hfle := hf hle
  cases hft : f (Function.update x j true) <;> cases hff : f (Function.update x j false)
  · simp [hft, hff] at hx
  · rw [hft, hff] at hfle
    exact absurd hfle (by decide)
  · exact ⟨rfl, rfl⟩
  · simp [hft, hff] at hx

private lemma eq_of_notMem_pivotalCoords_on (f : (ι → Bool) → Bool) :
    ∀ (s : Finset ι) (x y : ι → Bool),
      (∀ j ∈ s, j ∉ pivotalCoords f) → (∀ j, j ∉ s → x j = y j) → f x = f y := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x y _ hxy
    congr 1
    exact funext fun j ↦ hxy j (Finset.notMem_empty j)
  | @insert a s ha ih =>
    intro x y hs hxy
    have ha_not : a ∉ pivotalCoords f := hs a (Finset.mem_insert_self a s)
    rw [mem_pivotalCoords_iff] at ha_not
    push Not at ha_not
    let x' : ι → Bool := Function.update x a (y a)
    have hfx : f x = f x' := by
      have hupd := ha_not x
      have hx_eq : Function.update x a (x a) = x := Function.update_eq_self a x
      cases hxa : x a <;> cases hya : y a
      · rw [← hx_eq, hxa]; dsimp [x']; rw [hya]
      · rw [← hx_eq, hxa]; dsimp [x']; rw [hya, hupd]
      · rw [← hx_eq, hxa]; dsimp [x']; rw [hya, hupd]
      · rw [← hx_eq, hxa]; dsimp [x']; rw [hya]
    have hfx' : f x' = f y := by
      refine ih x' y (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)) (fun j hj ↦ ?_)
      by_cases hja : j = a
      · subst hja; simp [x']
      · simp only [x', Function.update_of_ne hja]
        exact hxy j (by simp [Finset.mem_insert, hja, hj])
    exact hfx.trans hfx'

/-- A Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ depends only on its
pivotal coordinates: any two configurations agreeing on `BooleanFunction.pivotalCoords` of $f$ give
the same value of $f$. -/
theorem eq_of_eqOn_pivotalCoords {f : (ι → Bool) → Bool} {x y : ι → Bool}
    (h : ∀ j ∈ pivotalCoords f, x j = y j) :
    f x = f y := by
  refine eq_of_notMem_pivotalCoords_on f (Finset.univ.filter (fun j ↦ x j ≠ y j)) x y ?_ ?_
  · intro j hj hmem
    exact (Finset.mem_filter.mp hj).2 (h j hmem)
  · intro j hj
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)

/-- Every constant Boolean function has empty pivotal coordinate set. -/
@[simp]
lemma pivotalCoords_const (c : Bool) :
    pivotalCoords (fun _ : ι → Bool ↦ c) = ∅ := by
  ext j
  simp [mem_pivotalCoords_iff]

omit [Fintype ι] in
private lemma ne_flipCoord_iff_update_ne (f : (ι → Bool) → Bool) (x : ι → Bool) (j : ι) :
    f x ≠ f (flipCoord j x) ↔
      f (Function.update x j true) ≠ f (Function.update x j false) := by
  cases hxj : x j
  · have h1 : Function.update x j false = x := by
      rw [← hxj, Function.update_eq_self]
    have h2 : Function.update x j true = flipCoord j x := by
      simp [flipCoord_def, hxj]
    rw [h1, h2, ne_comm]
  · have h1 : Function.update x j true = x := by
      rw [← hxj, Function.update_eq_self]
    have h2 : Function.update x j false = flipCoord j x := by
      simp [flipCoord_def, hxj]
    rw [h1, h2]

/-- A coordinate $j \in \iota$ is pivotal for $f$ if and only if it belongs to
`BooleanFunction.sensitiveCoords` of $f$ at some configuration $x$. -/
lemma mem_pivotalCoords_iff_exists_mem_sensitiveCoords {f : (ι → Bool) → Bool} {j : ι} :
    j ∈ pivotalCoords f ↔ ∃ x : ι → Bool, j ∈ sensitiveCoords f x := by
  rw [mem_pivotalCoords_iff]
  exact exists_congr fun x ↦ (ne_flipCoord_iff_update_ne f x j).symm.trans
    mem_sensitiveCoords_iff.symm

/-- At every input $x$, the sensitive coordinates `BooleanFunction.sensitiveCoords` of $f$ are
contained in `BooleanFunction.pivotalCoords` of $f$. -/
lemma sensitiveCoords_subset_pivotalCoords (f : (ι → Bool) → Bool) (x : ι → Bool) :
    sensitiveCoords f x ⊆ pivotalCoords f :=
  fun _ hj ↦ mem_pivotalCoords_iff_exists_mem_sensitiveCoords.mpr ⟨x, hj⟩

/-- `BooleanFunction.pivotalCoords` of $f$ is the union of `BooleanFunction.sensitiveCoords` over
all configurations $x : \iota \to \mathrm{Bool}$. -/
lemma pivotalCoords_eq_biUnion_sensitiveCoords (f : (ι → Bool) → Bool) :
    pivotalCoords f = Finset.univ.biUnion (sensitiveCoords f) := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact mem_pivotalCoords_iff_exists_mem_sensitiveCoords

/-- The global Boolean sensitivity of $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ is bounded
above by the cardinality of `BooleanFunction.pivotalCoords` of $f$. -/
lemma booleanSensitivity_le_card_pivotalCoords (f : (ι → Bool) → Bool) :
    booleanSensitivity f ≤ (pivotalCoords f).card := by
  rw [booleanSensitivity_def]
  refine Finset.sup_le fun x _ ↦ ?_
  rw [pointwiseSensitivity_def]
  exact Finset.card_le_card (sensitiveCoords_subset_pivotalCoords f x)

/-- A monotone Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ has a nonempty
pivotal coordinate set if and only if $f$ takes value `true` at the all-`true` configuration and
`false` at the all-`false` configuration. -/
theorem Monotone.pivotalCoords_nonempty_iff {f : (ι → Bool) → Bool} (hf : Monotone f) :
    (pivotalCoords f).Nonempty ↔
      f (fun _ ↦ true) = true ∧ f (fun _ ↦ false) = false := by
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨ht, hf'⟩ ↦ ?_⟩
  · obtain ⟨x, hxt, hxf⟩ := (mem_pivotalCoords_iff_of_monotone hf).mp hj
    have htop : Function.update x j true ≤ fun _ : ι ↦ true := fun _ ↦ Bool.le_true _
    have hbot : (fun _ : ι ↦ false) ≤ Function.update x j false := fun _ ↦ Bool.false_le _
    have h1 := hf htop
    have h2 := hf hbot
    rw [hxt] at h1
    rw [hxf] at h2
    exact ⟨Bool.eq_true_of_true_le h1, Bool.eq_false_of_le_false h2⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have heq : f (fun _ ↦ true) = f (fun _ ↦ false) :=
      eq_of_eqOn_pivotalCoords (fun j hj ↦ absurd (hne ▸ hj) (Finset.notMem_empty j))
    rw [ht, hf'] at heq
    exact Bool.noConfusion heq

/-- A monotone Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ has empty
pivotal coordinate set (equivalently, is constant) if and only if its values at the all-`true`
and all-`false` configurations coincide. -/
theorem Monotone.pivotalCoords_eq_empty_iff {f : (ι → Bool) → Bool} (hf : Monotone f) :
    pivotalCoords f = ∅ ↔ f (fun _ ↦ true) = f (fun _ ↦ false) := by
  rw [← Finset.not_nonempty_iff_eq_empty, Monotone.pivotalCoords_nonempty_iff hf]
  have hle : f (fun _ ↦ false) ≤ f (fun _ ↦ true) := hf (fun _ ↦ Bool.false_le _)
  cases ht : f (fun _ ↦ true) <;> cases hfa : f (fun _ ↦ false)
  · simp
  · rw [ht, hfa] at hle
    exact absurd hle (by decide)
  · simp
  · simp

/-- On a `Unique` index type $\iota$, the number of pivotal coordinates of a monotone Boolean
function $f$ is $1$ if $f(\mathbf{true}) = \mathrm{true}$ and $f(\mathbf{false}) = \mathrm{false}$,
and $0$ otherwise. -/
theorem Monotone.card_pivotalCoords_of_unique [Unique ι] {f : (ι → Bool) → Bool}
    (hf : Monotone f) :
    (pivotalCoords f).card =
      if f (fun _ ↦ true) = true ∧ f (fun _ ↦ false) = false then 1 else 0 := by
  split_ifs with h
  · have hne : (pivotalCoords f).Nonempty := (Monotone.pivotalCoords_nonempty_iff hf).mpr h
    have hle : (pivotalCoords f).card ≤ 1 := by
      calc (pivotalCoords f).card
          ≤ (Finset.univ : Finset ι).card := Finset.card_le_univ _
        _ = 1 := by simp
    exact Nat.le_antisymm hle (Finset.card_pos.mpr hne)
  · have hempty : pivotalCoords f = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty, Monotone.pivotalCoords_nonempty_iff hf]
      exact h
    simp [hempty]

end PivotalCoords

section RestrictBoolFun

variable {ι : Type*} [DecidableEq ι]

/-- Coordinate-pinning restriction of $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$: pins the
coordinates in $A \subseteq \iota$ to the reference configuration $\eta$ and evaluates $f$ on the
resulting configuration. -/
@[expose]
def restrictBoolFun (f : (ι → Bool) → Bool) (A : Finset ι) (η x : ι → Bool) : Bool :=
  f (fun i ↦ if i ∈ A then η i else x i)

/-- Definitional unfolding of `BooleanFunction.restrictBoolFun`. -/
lemma restrictBoolFun_def (f : (ι → Bool) → Bool) (A : Finset ι) (η : ι → Bool) :
    restrictBoolFun f A η = fun x ↦ f (fun i ↦ if i ∈ A then η i else x i) :=
  rfl

/-- Pointwise evaluation of `BooleanFunction.restrictBoolFun`. -/
@[simp, grind =]
lemma restrictBoolFun_apply (f : (ι → Bool) → Bool) (A : Finset ι) (η x : ι → Bool) :
    restrictBoolFun f A η x = f (fun i ↦ if i ∈ A then η i else x i) :=
  rfl

/-- Pinning the empty coordinate set leaves a Boolean function unchanged. -/
@[simp]
lemma restrictBoolFun_empty (f : (ι → Bool) → Bool) (η : ι → Bool) :
    restrictBoolFun f ∅ η = f := by
  ext x
  simp

/-- Coordinate-pinning restriction preserves monotonicity of Boolean functions. -/
lemma Monotone.restrictBoolFun {f : (ι → Bool) → Bool} (hf : Monotone f)
    (A : Finset ι) (η : ι → Bool) :
    Monotone (BooleanFunction.restrictBoolFun f A η) := by
  intro x y hxy
  simp only [restrictBoolFun_apply]
  refine hf fun i ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hxy i

/-- Coordinate-pinning restriction preserves anti-monotonicity of Boolean functions. -/
lemma Antitone.restrictBoolFun {f : (ι → Bool) → Bool} (hf : Antitone f)
    (A : Finset ι) (η : ι → Bool) :
    Antitone (BooleanFunction.restrictBoolFun f A η) := by
  intro x y hxy
  simp only [restrictBoolFun_apply]
  refine hf fun i ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hxy i

/-- Every pivotal coordinate of the restricted function `BooleanFunction.restrictBoolFun` is a
pivotal coordinate of $f$ lying outside the pinned set $A$. -/
theorem pivotalCoords_restrictBoolFun_subset [Fintype ι]
    (f : (ι → Bool) → Bool) (A : Finset ι) (η : ι → Bool) :
    pivotalCoords (restrictBoolFun f A η) ⊆ pivotalCoords f \ A := by
  intro j hj
  rw [mem_pivotalCoords_iff] at hj
  obtain ⟨x, hx⟩ := hj
  have hj_notMem : j ∉ A := by
    intro hjA
    apply hx
    simp only [restrictBoolFun_apply]
    congr 1
    ext i
    by_cases hi : i = j
    · subst hi; simp [hjA]
    · simp [hi]
  refine Finset.mem_sdiff.mpr ⟨mem_pivotalCoords_iff.mpr ?_, hj_notMem⟩
  let y : ι → Bool := fun i ↦ if i ∈ A then η i else x i
  refine ⟨y, ?_⟩
  have hupd : ∀ b : Bool,
      (fun i ↦ if i ∈ A then η i else Function.update x j b i) = Function.update y j b := by
    intro b
    ext i
    by_cases hi : i = j
    · subst hi; simp [hj_notMem]
    · simp [y, hi]
  simpa only [restrictBoolFun_apply, hupd] using hx

end RestrictBoolFun

/-! ### Concrete Examples -/

section Examples

/-- Every coordinate projection (dictatorship) $x \mapsto x_i$ on $\iota \to \mathrm{Bool}$ is
monotone. -/
lemma monotone_eval_coord {ι : Type*} (i : ι) :
    Monotone (fun x : ι → Bool ↦ x i) :=
  fun _ _ h ↦ h i

/-- The pivotal coordinate set of the $i$-th dictatorship $x \mapsto x_i$ is the singleton $\{i\}$.
-/
@[simp]
lemma pivotalCoords_eval_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    pivotalCoords (fun x : ι → Bool ↦ x i) = {i} := by
  ext j
  rw [mem_pivotalCoords_iff, Finset.mem_singleton]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hji ↦ ?_⟩
  · by_contra hne
    simp [Ne.symm hne] at hx
  · subst hji
    exact ⟨fun _ ↦ false, by simp⟩

/-- The finite Boolean disjunction `BooleanFunction.orBool` is monotone. -/
lemma monotone_orBool {ι : Type*} [Fintype ι] :
    Monotone (orBool (ι := ι)) := by
  intro x y hxy
  cases hx : orBool x
  · exact Bool.false_le _
  · obtain ⟨i, hi⟩ := orBool_eq_true_iff.mp hx
    have hyi : y i = true := Bool.eq_true_of_true_le (hi ▸ hxy i)
    rw [orBool_eq_true_of_eq_true hyi]

/-- Every coordinate is pivotal for the finite Boolean disjunction `BooleanFunction.orBool`. -/
@[simp]
lemma pivotalCoords_orBool {ι : Type*} [Fintype ι] [DecidableEq ι] :
    pivotalCoords (orBool (ι := ι)) = Finset.univ := by
  ext j
  simp only [mem_pivotalCoords_iff, Finset.mem_univ, iff_true]
  refine ⟨fun _ ↦ false, ?_⟩
  have ht : orBool (Function.update (fun _ : ι ↦ false) j true) = true :=
    orBool_eq_true_of_eq_true (i := j) (by simp)
  have hf : orBool (Function.update (fun _ : ι ↦ false) j false) = false := by
    rw [orBool_eq_false_iff]
    intro i
    by_cases hi : i = j <;> simp [hi]
  rw [ht, hf]
  decide

/-- Every coordinate is pivotal for the global parity function `BooleanFunction.parity`. -/
@[simp]
lemma pivotalCoords_parity {ι : Type*} [Fintype ι] [DecidableEq ι] :
    pivotalCoords (parity (ι := ι)) = Finset.univ := by
  ext j
  simp only [Finset.mem_univ, iff_true]
  refine mem_pivotalCoords_iff_exists_mem_sensitiveCoords.mpr ⟨fun _ ↦ false, ?_⟩
  simp [mem_sensitiveCoords_iff, parity_flipCoord]

/-- On $\mathrm{Fin}\,2 \to \mathrm{Bool}$, there exists a monotone Boolean function with empty
pivotal coordinate set. -/
lemma exists_monotone_pivotalCoords_eq_empty :
    ∃ f : (Fin 2 → Bool) → Bool, Monotone f ∧ pivotalCoords f = ∅ :=
  ⟨fun _ ↦ false, monotone_const, pivotalCoords_const false⟩

/-- On any nontrivial finite index type $\iota$, `BooleanFunction.orBool` is monotone and has at
least two pivotal coordinates. -/
lemma exists_monotone_pivotalCoords_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] :
    ∃ f : (ι → Bool) → Bool, Monotone f ∧ 1 < (pivotalCoords f).card :=
  ⟨orBool, monotone_orBool, by
    rw [pivotalCoords_orBool, Finset.card_univ]
    exact Fintype.one_lt_card⟩

/-- Sharpness of `BooleanFunction.Monotone.pivotalCoords_nonempty_iff`: on
$\mathrm{Fin}\,2 \to \mathrm{Bool}$, `BooleanFunction.parity` is non-monotone, satisfies
`parity (fun _ ↦ true) = parity (fun _ ↦ false)`, and nevertheless has a nonempty pivotal
coordinate set. -/
theorem exists_not_monotone_pivotalCoords_nonempty_eq_endpoints :
    ∃ f : (Fin 2 → Bool) → Bool,
      ¬ Monotone f ∧ (pivotalCoords f).Nonempty ∧
        f (fun _ ↦ true) = f (fun _ ↦ false) := by
  refine ⟨parity (ι := Fin 2), ?_, ?_, ?_⟩
  · intro hmono
    have h1 : parity (fun k : Fin 2 ↦ decide (k = 0)) = true := by
      have hsupp : boolSupport (fun k : Fin 2 ↦ decide (k = 0)) = {0} := by
        ext k
        simp
      simp [parity_def, hsupp]
    have hle2 : (fun k : Fin 2 ↦ decide (k = 0)) ≤ (fun _ : Fin 2 ↦ true) := fun _ ↦ Bool.le_true _
    have hstep2 := hmono hle2
    have htrue : parity (fun _ : Fin 2 ↦ true) = false := by
      simp [parity_def]
    rw [h1, htrue] at hstep2
    exact (by decide : ¬ (true ≤ false)) hstep2
  · rw [pivotalCoords_parity]
    exact Finset.univ_nonempty
  · simp [parity_def]

end Examples

end BooleanFunction
