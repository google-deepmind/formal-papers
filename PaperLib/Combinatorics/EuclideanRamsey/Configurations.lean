module

public import PaperLib.Combinatorics.EuclideanRamsey.Compactness

import PaperLib.Combinatorics.EuclideanRamsey.Simplex

/-!
# Canonical Euclidean Ramsey Configurations: Segments, Regular Simplices, and Rectangles

Explicit constructions, congruence characterizations, exact cardinalities, affine independence,
and Ramseyness for line segments (`EuclideanGeometry.lineSegment`,
`EuclideanGeometry.IsLineSegment`), regular simplices (`EuclideanGeometry.regularSimplexPoint`,
`EuclideanGeometry.regularSimplex`, `EuclideanGeometry.IsRegularSimplex`), and rectangles
(`EuclideanGeometry.rectangle`, `EuclideanGeometry.IsRectangleOfSides`,
`EuclideanGeometry.IsRectangle`).

## Main declarations

- `EuclideanGeometry.lineSegment`, `EuclideanGeometry.IsLineSegment`: two-point segment
  configuration of length `x > 0`, concrete pair characterization, cardinality `2`, and
  Ramseyness.
- `EuclideanGeometry.regularSimplexPoint`, `EuclideanGeometry.regularSimplex`,
  `EuclideanGeometry.IsRegularSimplex`: explicit `n`-vertex regular simplex `S_n(x) ⊆ ℝ^{n - 1}`
  of side length `x > 0`, congruence uniqueness, cardinality `n`, affine independence, and
  Ramseyness (via the Frankl--Rödl simplex theorem `Set.isEuclideanRamsey_of_affineIndependent`).
- `EuclideanGeometry.rectangle`, `EuclideanGeometry.IsRectangleOfSides`,
  `EuclideanGeometry.IsRectangle`: planar rectangle configuration of positive side lengths `a, b`,
  congruence identification with `(lineSegment a).euclidProd (lineSegment b)`, coordinate-pair
  characterization, cardinality `4`, and Ramseyness (via the EGMRSS product theorem
  `Set.IsEuclideanRamsey.euclidProd`).

## References

* Gennian Ge, Yang Shu, Zixiang Xu, *All rectangles exhibit canonical Ramsey property*,
  arXiv:2508.02465 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace EuclideanGeometry

/-! ### 1. Line Segments -/

section LineSegments

/-- Canonical two-point configuration `{0, x e_0} ⊆ ℝ^1` representing a line segment of length
`x`. -/
noncomputable def lineSegment (x : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {0, EuclideanSpace.single 0 x}

/-- Definitional unfolding of `EuclideanGeometry.lineSegment`. -/
theorem lineSegment_def (x : ℝ) : lineSegment x = {0, EuclideanSpace.single 0 x} := by rfl

/-- A subset `L : Set E` of a pseudometric space is a **line segment of length `x`** if `0 < x`
and `L` is congruent to `lineSegment x`. -/
def IsLineSegment {E : Type*} [PseudoMetricSpace E] (x : ℝ) (L : Set E) : Prop :=
  0 < x ∧ L.AreCongruent (lineSegment x)

/-- Definitional unfolding of `EuclideanGeometry.IsLineSegment`. -/
theorem isLineSegment_def {E : Type*} [PseudoMetricSpace E] (x : ℝ) (L : Set E) :
    IsLineSegment x L = (0 < x ∧ L.AreCongruent (lineSegment x)) := by rfl

/-- Unfolding equivalence for `EuclideanGeometry.IsLineSegment`. -/
@[grind =] theorem isLineSegment_iff {E : Type*} [PseudoMetricSpace E] {x : ℝ} {L : Set E} :
    IsLineSegment x L ↔ 0 < x ∧ L.AreCongruent (lineSegment x) := by rfl

/-- For `x > 0`, `lineSegment x` satisfies `IsLineSegment x`. -/
theorem isLineSegment_lineSegment {x : ℝ} (hx : 0 < x) : IsLineSegment x (lineSegment x) :=
  ⟨hx, Set.AreCongruent.refl _⟩

/-- Every line segment `L` of length `x` is congruent to `lineSegment x`. -/
theorem IsLineSegment.areCongruent {E : Type*} [PseudoMetricSpace E] {x : ℝ} {L : Set E}
    (h : IsLineSegment x L) : L.AreCongruent (lineSegment x) := h.2

/-- Every line segment `L` is finite. -/
theorem IsLineSegment.finite {E : Type*} [PseudoMetricSpace E] {x : ℝ} {L : Set E}
    (h : IsLineSegment x L) : L.Finite := by
  rcases h.2 with ⟨e, _⟩
  have : Finite (lineSegment x) := ((Set.finite_singleton _).insert 0).to_subtype
  have : Finite L := Finite.of_equiv (lineSegment x) e.symm
  exact Set.toFinite L

/-- Every line segment `L` has exact cardinality `L.ncard = 2`. -/
theorem IsLineSegment.ncard_eq {E : Type*} [PseudoMetricSpace E] {x : ℝ} {L : Set E}
    (h : IsLineSegment x L) : L.ncard = 2 := by
  have hne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ EuclideanSpace.single 0 x := fun heq ↦
    h.1.ne (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq)
  rw [h.2.ncard_eq, lineSegment_def, Set.ncard_pair hne]

end LineSegments

/-! ### 2. Regular Simplices -/

section RegularSimplices

/-- A subset `S : Set E` of a pseudometric space is an **`n`-vertex regular simplex of side length
`x`** if `0 < x` and `S` is the range of an injective `n`-tuple `p : Fin n → E` with all
off-diagonal pairwise distances equal to `x`. -/
def IsRegularSimplex {E : Type*} [PseudoMetricSpace E] (n : ℕ) (x : ℝ) (S : Set E) : Prop :=
  0 < x ∧ ∃ p : Fin n → E,
    Function.Injective p ∧ Set.range p = S ∧ ∀ i j : Fin n, i ≠ j → dist (p i) (p j) = x

/-- Definitional unfolding of `EuclideanGeometry.IsRegularSimplex`. -/
theorem isRegularSimplex_def {E : Type*} [PseudoMetricSpace E]
    (n : ℕ) (x : ℝ) (S : Set E) :
    IsRegularSimplex n x S =
      (0 < x ∧ ∃ p : Fin n → E, Function.Injective p ∧ Set.range p = S ∧
        ∀ i j : Fin n, i ≠ j → dist (p i) (p j) = x) := by rfl

/-- Unfolding equivalence for `EuclideanGeometry.IsRegularSimplex`. -/
@[grind =] theorem isRegularSimplex_iff {E : Type*} [PseudoMetricSpace E]
    {n : ℕ} {x : ℝ} {S : Set E} :
    IsRegularSimplex n x S ↔
      0 < x ∧ ∃ p : Fin n → E, Function.Injective p ∧ Set.range p = S ∧
        ∀ i j : Fin n, i ≠ j → dist (p i) (p j) = x := by rfl

/-- Explicit `i`-th vertex (`i : Fin n`) of a canonical `n`-vertex regular simplex of side length
`x` in `ℝ^{n - 1}`. -/
noncomputable def regularSimplexPoint (n : ℕ) (x : ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  if h : i.val < n - 1 then
    (x / Real.sqrt 2) • EuclideanSpace.single ⟨i.val, h⟩ 1
  else
    (x / Real.sqrt 2) • (((1 + Real.sqrt n) / ((n - 1 : ℕ) : ℝ)) •
      ∑ k : Fin (n - 1), EuclideanSpace.single k 1)

/-- Definitional unfolding of `EuclideanGeometry.regularSimplexPoint`. -/
theorem regularSimplexPoint_def (n : ℕ) (x : ℝ) (i : Fin n) :
    regularSimplexPoint n x i =
      if h : i.val < n - 1 then
        (x / Real.sqrt 2) • EuclideanSpace.single ⟨i.val, h⟩ 1
      else
        (x / Real.sqrt 2) • (((1 + Real.sqrt n) / ((n - 1 : ℕ) : ℝ)) •
          ∑ k : Fin (n - 1), EuclideanSpace.single k 1) := by rfl

/-- Canonical point set `S_n(x) ⊆ ℝ^{n - 1}` of an `n`-vertex regular simplex of side length `x`,
with `S_0(x) = ∅` and `S_1(x) = {0}`. -/
noncomputable def regularSimplex (n : ℕ) (x : ℝ) : Set (EuclideanSpace ℝ (Fin (n - 1))) :=
  Set.range (regularSimplexPoint n x)

/-- Definitional unfolding of `EuclideanGeometry.regularSimplex`. -/
theorem regularSimplex_def (n : ℕ) (x : ℝ) :
    regularSimplex n x = Set.range (regularSimplexPoint n x) := by rfl

/-- The `0`-vertex regular simplex is empty. -/
@[simp, grind =] theorem regularSimplex_zero (x : ℝ) : regularSimplex 0 x = ∅ := by
  simp [regularSimplex_def]

/-- The `1`-vertex regular simplex in `ℝ^0` is `{0}`. -/
@[simp, grind =] theorem regularSimplex_one (x : ℝ) : regularSimplex 1 x = {0} := by
  have hv0 : ∀ w : EuclideanSpace ℝ (Fin (1 - 1)), w = 0 :=
    fun w ↦ PiLp.ext fun i ↦ Fin.elim0 i
  ext v
  simp only [regularSimplex_def, Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun _ ↦ hv0 v, fun _ ↦ ⟨0, (hv0 _).trans (hv0 v).symm⟩⟩

private lemma regularSimplex_apex_sq_identity {m : ℕ} (hm : 1 ≤ m) :
    let α : ℝ := (1 + Real.sqrt (m + 1)) / m
    (α - 1) ^ 2 + ((m : ℝ) - 1) * α ^ 2 = 2 := by
  intro α
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hsq : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hnum :
      (1 + Real.sqrt ((m : ℝ) + 1)) ^ 2 - 2 * (1 + Real.sqrt ((m : ℝ) + 1)) + (m : ℝ) =
        2 * (m : ℝ) := by linear_combination hsq
  calc (α - 1) ^ 2 + ((m : ℝ) - 1) * α ^ 2 = (m : ℝ) * α ^ 2 - 2 * α + 1 := by ring
    _ = ((1 + Real.sqrt ((m : ℝ) + 1)) ^ 2 - 2 * (1 + Real.sqrt ((m : ℝ) + 1)) + (m : ℝ)) /
          (m : ℝ) := by dsimp only [α]; field_simp
    _ = (2 * (m : ℝ)) / (m : ℝ) := by rw [hnum]
    _ = 2 := mul_div_cancel_right₀ 2 hm_ne

private lemma dist_regularSimplexPoint_of_ne {n : ℕ} {x : ℝ} (hx : 0 < x)
    {i j : Fin n} (hij : i ≠ j) :
    dist (regularSimplexPoint n x i) (regularSimplexPoint n x j) = x := by
  match n with
  | 0 => exact Fin.elim0 i
  | 1 => exact absurd (Subsingleton.elim i j) hij
  | m + 2 =>
    let u : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 1)) := fun k ↦
      if hk : k.val < m + 1 then EuclideanSpace.single ⟨k.val, hk⟩ 1
      else (((1 + Real.sqrt (m + 2 : ℕ)) / ((m + 1 : ℕ) : ℝ)) •
        ∑ l : Fin (m + 1), EuclideanSpace.single l 1)
    have hpt : ∀ k : Fin (m + 2),
        regularSimplexPoint (m + 2) x k = (x / Real.sqrt 2) • u k := fun k ↦ by
      rw [regularSimplexPoint_def]; dsimp only [u]
      split_ifs with h1 h2
      exacts [rfl, False.elim (h2 (by omega)), False.elim (h1 (by omega)), rfl]
    have hcast : ∀ k : Fin (m + 1), u k.castSucc = EuclideanSpace.single k 1 := fun k ↦ by
      dsimp only [u]; simp [k.isLt]
    have hsq_single : ∀ {a b : Fin (m + 1)}, a ≠ b →
        ‖(EuclideanSpace.single a 1 : EuclideanSpace ℝ (Fin (m + 1))) -
          EuclideanSpace.single b 1‖ ^ 2 = 2 := fun hab ↦ by
      rw [norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single, EuclideanSpace.inner_single_left]
      simp [hab.symm]; norm_num
    have hsq_apex : ∀ a : Fin (m + 1),
        ‖u (Fin.last (m + 1)) - EuclideanSpace.single a 1‖ ^ 2 = 2 := fun a ↦ by
      let α : ℝ := (1 + Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) / ((m + 1 : ℕ) : ℝ)
      let ones : EuclideanSpace ℝ (Fin (m + 1)) := ∑ l : Fin (m + 1), EuclideanSpace.single l 1
      have hu_last : u (Fin.last (m + 1)) = α • ones := by
        have h2 : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        simp [u, α, ones, h2]
      have hones_sq : ‖ones‖ ^ 2 = ((m + 1 : ℕ) : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have h1 : ∀ l : Fin (m + 1), ones l = 1 := fun l ↦ by simp [ones]
        simp [h1]
      have hinner : ⟪α • ones, EuclideanSpace.single a 1⟫ = α := by
        rw [real_inner_smul_left, EuclideanSpace.inner_single_right]; simp [ones]
      have hnorm_smul : ‖α • ones‖ ^ 2 = ((m + 1 : ℕ) : ℝ) * α ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hones_sq, mul_comm]
      rw [hu_last, norm_sub_sq_real, hnorm_smul, hinner, PiLp.norm_single, norm_one, one_pow]
      have hid := regularSimplex_apex_sq_identity (Nat.succ_pos m); dsimp only at hid; linarith
    have hu_dist : dist (u i) (u j) = Real.sqrt 2 := by
      have hsq : dist (u i) (u j) ^ 2 = 2 := by
        rw [dist_eq_norm]
        induction i using Fin.lastCases with
        | last => induction j using Fin.lastCases with
          | last => exact absurd rfl hij
          | cast j' => rw [hcast j']; exact hsq_apex j'
        | cast i' => induction j using Fin.lastCases with
          | last => rw [hcast i', norm_sub_rev]; exact hsq_apex i'
          | cast j' =>
            rw [hcast i', hcast j']
            exact hsq_single fun h ↦ hij (congrArg Fin.castSucc h)
      rw [← Real.sqrt_sq dist_nonneg, hsq]
    rw [hpt i, hpt j, dist_smul₀, hu_dist, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ x (Real.sqrt_ne_zero'.mpr zero_lt_two)]

/-- For every `n : ℕ` and `x > 0`, `regularSimplex n x` is an `n`-vertex regular simplex of side
length `x` in `ℝ^{n - 1}`. -/
theorem isRegularSimplex_regularSimplex {n : ℕ} {x : ℝ} (hx : 0 < x) :
    IsRegularSimplex n x (regularSimplex n x) := by
  refine ⟨hx, regularSimplexPoint n x, fun i j hij ↦ ?_, rfl,
    fun i j hij ↦ dist_regularSimplexPoint_of_ne hx hij⟩
  by_contra hne
  have hd := dist_regularSimplexPoint_of_ne hx hne
  rw [hij, dist_self] at hd; linarith

/-- Any two sets satisfying `IsRegularSimplex n x` are congruent. -/
theorem IsRegularSimplex.areCongruent {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂] {n : ℕ} {x : ℝ}
    {S₁ : Set E₁} {S₂ : Set E₂}
    (h₁ : IsRegularSimplex n x S₁) (h₂ : IsRegularSimplex n x S₂) : S₁.AreCongruent S₂ := by
  rcases h₁ with ⟨_, p₁, hp₁_inj, rfl, hp₁_dist⟩
  rcases h₂ with ⟨_, p₂, hp₂_inj, rfl, hp₂_dist⟩
  let e₁ := Equiv.ofInjective p₁ hp₁_inj
  let e₂ := Equiv.ofInjective p₂ hp₂_inj
  refine ⟨e₁.symm.trans e₂, congruent_iff_dist_eq.mpr fun u v ↦ ?_⟩
  obtain ⟨i, rfl⟩ := e₁.surjective u; obtain ⟨j, rfl⟩ := e₁.surjective v
  change dist (e₁ i).val (e₁ j).val = dist (e₂ (e₁.symm (e₁ i))).val (e₂ (e₁.symm (e₁ j))).val
  rw [e₁.symm_apply_apply, e₁.symm_apply_apply]
  by_cases hij : i = j
  · subst hij; simp
  · change dist (p₁ i) (p₁ j) = dist (p₂ i) (p₂ j); rw [hp₁_dist i j hij, hp₂_dist i j hij]

private lemma isRegularSimplex_of_areCongruent {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂] {n : ℕ} {x : ℝ}
    {S₁ : Set E₁} {S₂ : Set E₂} (hS : S₁.AreCongruent S₂)
    (h₁ : IsRegularSimplex n x S₁) : IsRegularSimplex n x S₂ := by
  rcases hS with ⟨e, he⟩; rcases h₁ with ⟨hx, p, hp_inj, rfl, hp_dist⟩
  let q : Fin n → E₂ := fun i ↦ (e ⟨p i, ⟨i, rfl⟩⟩).val
  have hq_inj : Function.Injective q :=
    fun i j hij ↦ hp_inj (Subtype.mk.inj (e.injective (Subtype.ext hij)))
  have hq_range : Set.range q = S₂ := by
    ext z; refine ⟨by rintro ⟨i, rfl⟩; exact (e ⟨p i, ⟨i, rfl⟩⟩).property, fun hz ↦ ?_⟩
    obtain ⟨i, hi⟩ := (e.symm ⟨z, hz⟩).property
    exact ⟨i, by simp [q, (Subtype.ext hi : (⟨p i, ⟨i, rfl⟩⟩ : Set.range p) = e.symm ⟨z, hz⟩)]⟩
  exact ⟨hx, q, hq_inj, hq_range, fun i j hij ↦
    (he.dist_eq ⟨p i, ⟨i, rfl⟩⟩ ⟨p j, ⟨j, rfl⟩⟩).symm.trans (hp_dist i j hij)⟩

/-- Congruence invariance of `EuclideanGeometry.IsRegularSimplex`. -/
theorem IsRegularSimplex.areCongruent_iff {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂] {n : ℕ} {x : ℝ}
    {S₁ : Set E₁} {S₂ : Set E₂} (hS : S₁.AreCongruent S₂) :
    IsRegularSimplex n x S₁ ↔ IsRegularSimplex n x S₂ :=
  ⟨isRegularSimplex_of_areCongruent hS, isRegularSimplex_of_areCongruent hS.symm⟩

/-- Every `n`-vertex regular simplex is finite. -/
theorem IsRegularSimplex.finite {E : Type*} [PseudoMetricSpace E]
    {n : ℕ} {x : ℝ} {S : Set E} (h : IsRegularSimplex n x S) : S.Finite := by
  rcases h with ⟨_, p, _, rfl, _⟩; exact Set.finite_range p

/-- Every `n`-vertex regular simplex has exact cardinality `S.ncard = n`. -/
theorem IsRegularSimplex.ncard_eq {E : Type*} [PseudoMetricSpace E]
    {n : ℕ} {x : ℝ} {S : Set E} (h : IsRegularSimplex n x S) : S.ncard = n := by
  rcases h with ⟨_, p, hp_inj, rfl, _⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective p hp_inj).symm, Nat.card_fin]

/-- The vertices of any regular simplex `S` in a real inner product space are affinely independent
over `ℝ`. -/
theorem IsRegularSimplex.affineIndependent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {x : ℝ} {S : Set E}
    (hS : IsRegularSimplex n x S) : AffineIndependent ℝ ((↑) : S → E) := by
  classical
  rcases hS with ⟨hx, p, _, rfl, hp_dist⟩
  have hpair : ∀ u v : Set.range p, u ≠ v → ‖(u : E) - v‖ ^ 2 = x ^ 2 := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ huv
    rw [← dist_eq_norm, hp_dist i j fun h ↦ huv (Subtype.ext (congrArg p h))]
  rw [affineIndependent_iff]; intro s w hw₀ hwp a ha
  have hlhs : ∑ u ∈ s, ∑ v ∈ s, w u * w v * ‖(u : E) - v‖ ^ 2 = 0 := by
    have hexp : ∀ u v : Set.range p, w u * w v * ‖(u : E) - v‖ ^ 2 =
        (w u * ‖(u : E)‖ ^ 2) * w v - 2 * ⟪w u • (u : E), w v • (v : E)⟫ +
          w u * (w v * ‖(v : E)‖ ^ 2) := fun u v ↦ by
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    have hinner_sum : ∑ u ∈ s, ∑ v ∈ s, ⟪w u • (u : E), w v • (v : E)⟫ =
        ⟪∑ u ∈ s, w u • (u : E), ∑ v ∈ s, w v • (v : E)⟫ := by
      rw [sum_inner]; simp_rw [inner_sum]
    rw [hw₀, hinner_sum, hwp, inner_zero_left]; ring
  have hrhs :
      ∑ u ∈ s, ∑ v ∈ s, w u * w v * ‖(u : E) - v‖ ^ 2 = -(x ^ 2 * ∑ u ∈ s, w u ^ 2) := by
    have hterm : ∀ u v : Set.range p, w u * w v * ‖(u : E) - v‖ ^ 2 =
        x ^ 2 * (w u * w v) - if u = v then x ^ 2 * w u ^ 2 else 0 := fun u v ↦ by
      by_cases huv : u = v <;> simp [huv, hpair u v] <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw₀]
    have hdiag : ∀ u ∈ s, (∑ v ∈ s, if u = v then x ^ 2 * w u ^ 2 else 0) = x ^ 2 * w u ^ 2 :=
      fun u hu ↦ by simp [hu]
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]; ring
  have hsq_sum : ∑ u ∈ s, w u ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : x ^ 2 * ∑ u ∈ s, w u ^ 2 = 0)).resolve_left
      (pow_ne_zero 2 hx.ne')
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ sq_nonneg (w u)).mp hsq_sum a ha)

/-- `IsLineSegment x L` is equivalent to `IsRegularSimplex 2 x L`. -/
theorem isLineSegment_iff_isRegularSimplex_two {E : Type*} [PseudoMetricSpace E]
    {x : ℝ} {L : Set E} :
    IsLineSegment x L ↔ IsRegularSimplex 2 x L := by
  have hseg : ∀ hx : 0 < x, IsRegularSimplex 2 x (lineSegment x) := fun hx ↦ by
    let p : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, EuclideanSpace.single 0 x]
    have hdist01 : dist (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 x) = x := by
      rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg hx.le]
    have hp_dist : ∀ i j : Fin 2, i ≠ j → dist (p i) (p j) = x := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdist01
      · rw [dist_comm]; exact hdist01
      · exact absurd rfl hij
    have hp_inj : Function.Injective p := fun i j hij ↦ by
      by_contra hne; have hd := hp_dist i j hne; rw [hij, dist_self] at hd; linarith
    have hp_range : Set.range p = lineSegment x := by
      ext z; simp only [Set.mem_range, Fin.exists_fin_two, p, lineSegment_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    exact ⟨hx, p, hp_inj, hp_range, hp_dist⟩
  exact ⟨fun ⟨hx, hcong⟩ ↦ (IsRegularSimplex.areCongruent_iff hcong).mpr (hseg hx),
    fun h ↦ ⟨h.1, h.areCongruent (hseg h.1)⟩⟩

private lemma isLineSegment_pair_of_dist {E : Type*} [PseudoMetricSpace E]
    {x : ℝ} (hx : 0 < x) {u₁ u₂ : E} (hu : dist u₁ u₂ = x) :
    IsLineSegment x ({u₁, u₂} : Set E) := by
  rw [isLineSegment_iff_isRegularSimplex_two]
  let p : Fin 2 → E := ![u₁, u₂]
  have hne : u₁ ≠ u₂ := fun h ↦ by rw [h, dist_self] at hu; linarith
  refine ⟨hx, p, fun i j hij ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [p, hne, hne.symm] at hij ⊢
  · ext z; simp only [Set.mem_range, Fin.exists_fin_two, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hu
    · rw [dist_comm]; exact hu
    · exact absurd rfl hij

/-- Concrete two-point characterization of `IsLineSegment x L` in a metric space: `0 < x` and
`L = {u, v}` for distinct points `u, v` with `dist u v = x`. -/
theorem isLineSegment_iff_exists_pair {E : Type*} [MetricSpace E] {x : ℝ} {L : Set E} :
    IsLineSegment x L ↔
      0 < x ∧ ∃ u v : E, u ≠ v ∧ L = {u, v} ∧ dist u v = x := by
  constructor
  · rw [isLineSegment_iff_isRegularSimplex_two]
    rintro ⟨hx, p, hp_inj, rfl, hp_dist⟩
    refine ⟨hx, p 0, p 1, fun h ↦ absurd (hp_inj h) (by decide), ?_, hp_dist 0 1 (by decide)⟩
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · rintro ⟨hx, u, v, _, rfl, hdist⟩; exact isLineSegment_pair_of_dist hx hdist

/-- Every regular simplex `S` in a pseudometric space is Euclidean Ramsey (via congruence to the
canonical simplex in `ℝ^{n - 1}` and the Frankl--Rödl simplex theorem). -/
theorem IsRegularSimplex.isEuclideanRamsey {E : Type*} [PseudoMetricSpace E]
    {n : ℕ} {x : ℝ} {S : Set E} (hS : IsRegularSimplex n x S) : S.IsEuclideanRamsey := by
  have hcan := isRegularSimplex_regularSimplex (n := n) hS.1
  have hram := Set.isEuclideanRamsey_of_affineIndependent hcan.finite hcan.affineIndependent
  exact hram.of_areCongruent (hcan.areCongruent hS)

/-- Every canonical regular simplex `regularSimplex n x` (`0 < x`) is Euclidean Ramsey. -/
theorem isEuclideanRamsey_regularSimplex {n : ℕ} {x : ℝ} (hx : 0 < x) :
    (regularSimplex n x).IsEuclideanRamsey :=
  (isRegularSimplex_regularSimplex hx).isEuclideanRamsey

/-- Every positive-length line segment `lineSegment x` (`0 < x`) is Euclidean Ramsey. -/
theorem isEuclideanRamsey_lineSegment {x : ℝ} (hx : 0 < x) :
    (lineSegment x).IsEuclideanRamsey :=
  (isLineSegment_iff_isRegularSimplex_two.mp (isLineSegment_lineSegment hx)).isEuclideanRamsey

/-- Every line segment `L` of length `x > 0` in a pseudometric space is Euclidean Ramsey. -/
theorem IsLineSegment.isEuclideanRamsey {E : Type*} [PseudoMetricSpace E] {x : ℝ} {L : Set E}
    (h : IsLineSegment x L) : L.IsEuclideanRamsey :=
  (isEuclideanRamsey_lineSegment h.1).of_areCongruent h.2.symm

end RegularSimplices

/-! ### 3. Rectangles -/

section Rectangles

/-- Canonical planar rectangle `{0, a e_0, b e_1, a e_0 + b e_1} ⊆ ℝ^2` with side lengths
`a` and `b`. -/
noncomputable def rectangle (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, EuclideanSpace.single 0 a, EuclideanSpace.single 1 b,
    EuclideanSpace.single 0 a + EuclideanSpace.single 1 b}

/-- Definitional unfolding of `EuclideanGeometry.rectangle`. -/
theorem rectangle_def (a b : ℝ) :
    rectangle a b =
      {0, EuclideanSpace.single 0 a, EuclideanSpace.single 1 b,
        EuclideanSpace.single 0 a + EuclideanSpace.single 1 b} := by rfl

private lemma mem_rectangle_iff {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectangle a b ↔ (p 0 = 0 ∨ p 0 = a) ∧ (p 1 = 0 ∨ p 1 = b) := by
  rw [rectangle_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, PiLp.ext_iff, Fin.forall_fin_two]
  simp; tauto

/-- A subset `T : Set E` of a pseudometric space is a **rectangle of sides `a` and `b`** if
`0 < a`, `0 < b`, and `T` is congruent to `rectangle a b`. -/
def IsRectangleOfSides {E : Type*} [PseudoMetricSpace E] (a b : ℝ) (T : Set E) : Prop :=
  0 < a ∧ 0 < b ∧ T.AreCongruent (rectangle a b)

/-- Definitional unfolding of `EuclideanGeometry.IsRectangleOfSides`. -/
theorem isRectangleOfSides_def {E : Type*} [PseudoMetricSpace E] (a b : ℝ) (T : Set E) :
    IsRectangleOfSides a b T = (0 < a ∧ 0 < b ∧ T.AreCongruent (rectangle a b)) := by rfl

/-- Unfolding equivalence for `EuclideanGeometry.IsRectangleOfSides`. -/
@[grind =] theorem isRectangleOfSides_iff {E : Type*} [PseudoMetricSpace E]
    {a b : ℝ} {T : Set E} :
    IsRectangleOfSides a b T ↔ 0 < a ∧ 0 < b ∧ T.AreCongruent (rectangle a b) := by rfl

/-- A subset `T : Set E` of a pseudometric space is a **rectangle** if it satisfies
`IsRectangleOfSides a b T` for some side lengths `a, b : ℝ`. -/
def IsRectangle {E : Type*} [PseudoMetricSpace E] (T : Set E) : Prop :=
  ∃ a b : ℝ, IsRectangleOfSides a b T

/-- Definitional unfolding of `EuclideanGeometry.IsRectangle`. -/
theorem isRectangle_def {E : Type*} [PseudoMetricSpace E] (T : Set E) :
    IsRectangle T = (∃ a b : ℝ, IsRectangleOfSides a b T) := by rfl

/-- Unfolding equivalence for `EuclideanGeometry.IsRectangle`. -/
@[grind =] theorem isRectangle_iff {E : Type*} [PseudoMetricSpace E] {T : Set E} :
    IsRectangle T ↔ ∃ a b : ℝ, IsRectangleOfSides a b T := by rfl

/-- The canonical rectangle `rectangle a b ⊆ ℝ^2` is congruent to the Euclidean `L²` product
`(lineSegment a).euclidProd (lineSegment b)`. -/
theorem areCongruent_rectangle_euclidProd (a b : ℝ) :
    (rectangle a b).AreCongruent ((lineSegment a).euclidProd (lineSegment b)) := by
  let f : EuclideanSpace ℝ (Fin 2) →
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun p ↦ WithLp.toLp 2 (EuclideanSpace.single 0 (p 0), EuclideanSpace.single 0 (p 1))
  let g : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![z.fst 0, z.snd 0]
  have hfg : ∀ z, f (g z) = z := fun z ↦ by
    apply (WithLp.equiv 2 _).injective; ext i <;> fin_cases i <;> simp [f, g]
  have hf_iso : Isometry f := by
    refine Isometry.of_dist_eq fun p q ↦ ?_
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
      WithLp.prod_norm_sq_eq_of_L2]
    have hf0 : (f p - f q).fst = EuclideanSpace.single (0 : Fin 1) (p 0 - q 0) :=
      PiLp.ext fun i ↦ by fin_cases i; simp [f, PiLp.sub_apply]
    have hf1 : (f p - f q).snd = EuclideanSpace.single (0 : Fin 1) (p 1 - q 1) :=
      PiLp.ext fun i ↦ by fin_cases i; simp [f, PiLp.sub_apply]
    rw [hf0, hf1, PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [PiLp.sub_apply]
  have hf_img : f '' rectangle a b = (lineSegment a).euclidProd (lineSegment b) := by
    ext z; refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun hz ↦ ⟨g z, ?_, hfg z⟩⟩
    · subst h; rw [mem_rectangle_iff] at hw
      rw [Set.mem_euclidProd_iff]
      simp only [f, WithLp.equiv_apply, lineSegment_def, Set.mem_insert_iff,
        Set.mem_singleton_iff, PiLp.ext_iff, Fin.forall_fin_one]
      simpa using hw
    · rw [Set.mem_euclidProd_iff] at hz; rw [mem_rectangle_iff]
      simpa [g, lineSegment_def, PiLp.ext_iff, Fin.forall_fin_one] using hz
  rw [← hf_img]; exact Set.AreCongruent.of_isometry hf_iso hf_iso.injective

/-- Swapping the side lengths of `rectangle a b` yields a congruent rectangle. -/
theorem areCongruent_rectangle_comm (a b : ℝ) :
    (rectangle a b).AreCongruent (rectangle b a) := by
  let σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p 1, p 0]
  have hσσ : ∀ p, σ (σ p) = p := fun p ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [σ]
  have hσ_iso : Isometry σ := by
    refine Isometry.of_dist_eq fun p q ↦ ?_
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [σ, PiLp.sub_apply]; ring
  have hσ_img : σ '' rectangle a b = rectangle b a := by
    ext z; refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun hz ↦ ⟨σ z, ?_, hσσ z⟩⟩
    · subst h; rw [mem_rectangle_iff] at hw ⊢; simpa [σ] using hw.symm
    · rw [mem_rectangle_iff] at hz ⊢; simpa [σ] using hz.symm
  rw [← hσ_img]; exact Set.AreCongruent.of_isometry hσ_iso hσ_iso.injective

/-- Swapping side lengths preserves `EuclideanGeometry.IsRectangleOfSides`. -/
theorem IsRectangleOfSides.symm {E : Type*} [PseudoMetricSpace E] {a b : ℝ} {T : Set E}
    (h : IsRectangleOfSides a b T) : IsRectangleOfSides b a T :=
  ⟨h.2.1, h.1, h.2.2.trans (areCongruent_rectangle_comm a b)⟩

/-- Every `IsRectangleOfSides a b T` configuration is finite. -/
theorem IsRectangleOfSides.finite {E : Type*} [PseudoMetricSpace E] {a b : ℝ} {T : Set E}
    (h : IsRectangleOfSides a b T) : T.Finite := by
  rcases h.2.2 with ⟨e, _⟩
  have : Finite (rectangle a b) :=
    ((((Set.finite_singleton _).insert _).insert _).insert 0).to_subtype
  have : Finite T := Finite.of_equiv (rectangle a b) e.symm
  exact Set.toFinite T

/-- Every `IsRectangleOfSides a b T` configuration has exact cardinality `4`. -/
theorem IsRectangleOfSides.ncard_eq {E : Type*} [PseudoMetricSpace E] {a b : ℝ} {T : Set E}
    (h : IsRectangleOfSides a b T) : T.ncard = 4 := by
  have ha : a ≠ 0 := h.1.ne'; have hb : b ≠ 0 := h.2.1.ne'
  rw [h.2.2.ncard_eq, rectangle_def]
  have h23 : (EuclideanSpace.single (1 : Fin 2) b) ≠
      EuclideanSpace.single 0 a + EuclideanSpace.single 1 b := fun heq ↦ ha.symm <| by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have h1_not : EuclideanSpace.single (0 : Fin 2) a ∉ ({EuclideanSpace.single 1 b,
      EuclideanSpace.single 0 a + EuclideanSpace.single 1 b} : Set _) := by
    rintro (heq | heq)
    · exact ha (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)
    · exact hb.symm (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq)
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ ({EuclideanSpace.single 0 a,
      EuclideanSpace.single 1 b,
      EuclideanSpace.single 0 a + EuclideanSpace.single 1 b} : Set _) := by
    rintro (heq | heq | heq)
    · exact ha.symm (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)
    · exact hb.symm (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq)
    · exact ha.symm (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)
  rw [Set.ncard_insert_of_notMem h0_not, Set.ncard_insert_of_notMem h1_not, Set.ncard_pair h23]

/-- Forgetful implication from `IsRectangleOfSides a b T` to `IsRectangle T`. -/
theorem IsRectangleOfSides.isRectangle {E : Type*} [PseudoMetricSpace E]
    {a b : ℝ} {T : Set E} (h : IsRectangleOfSides a b T) : IsRectangle T := ⟨a, b, h⟩

/-- Every rectangle is finite. -/
theorem IsRectangle.finite {E : Type*} [PseudoMetricSpace E] {T : Set E}
    (h : IsRectangle T) : T.Finite := let ⟨_, _, hab⟩ := h; hab.finite

/-- Every rectangle has exact cardinality `4`. -/
theorem IsRectangle.ncard_eq {E : Type*} [PseudoMetricSpace E] {T : Set E}
    (h : IsRectangle T) : T.ncard = 4 := let ⟨_, _, hab⟩ := h; hab.ncard_eq

/-- The Euclidean `L²` product of two pairs at distances `a > 0` and `b > 0` in arbitrary
pseudometric spaces is a rectangle of sides `a` and `b`. -/
theorem isRectangleOfSides_euclidProd_pairs {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u₁ u₂ : E₁} {v₁ v₂ : E₂}
    (hu : dist u₁ u₂ = a) (hv : dist v₁ v₂ = b) :
    IsRectangleOfSides a b (({u₁, u₂} : Set E₁).euclidProd ({v₁, v₂} : Set E₂)) :=
  ⟨ha, hb, ((isLineSegment_pair_of_dist ha hu).2.euclidProd
    (isLineSegment_pair_of_dist hb hv).2).trans (areCongruent_rectangle_euclidProd a b).symm⟩

/-- Concrete four-vertex characterization of `IsRectangleOfSides a b T` in a real inner product
space: `0 < a`, `0 < b`, and `T = {p₀, p₀ + u, p₀ + v, p₀ + u + v}` for orthogonal vectors `u, v`
with `‖u‖ = a` and `‖v‖ = b`. -/
theorem isRectangleOfSides_iff_exists_four {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : ℝ} {T : Set E} :
    IsRectangleOfSides a b T ↔
      0 < a ∧ 0 < b ∧ ∃ p₀ u v : E,
        ⟪u, v⟫ = 0 ∧ ‖u‖ = a ∧ ‖v‖ = b ∧ T = {p₀, p₀ + u, p₀ + v, p₀ + u + v} := by
  constructor
  · rintro ⟨ha, hb, hcong⟩
    obtain ⟨e, he⟩ := hcong.symm
    let p₀R : rectangle a b := ⟨0, Or.inl rfl⟩
    let p₁R : rectangle a b := ⟨EuclideanSpace.single 0 a, Or.inr (Or.inl rfl)⟩
    let p₂R : rectangle a b := ⟨EuclideanSpace.single 1 b, Or.inr (Or.inr (Or.inl rfl))⟩
    let p₃R : rectangle a b :=
      ⟨EuclideanSpace.single 0 a + EuclideanSpace.single 1 b, Or.inr (Or.inr (Or.inr rfl))⟩
    let x₀ : E := (e p₀R).val; let u : E := (e p₁R).val - x₀
    let v : E := (e p₂R).val - x₀; let w : E := (e p₃R).val - x₀
    have hdist_sq : ∀ p q : rectangle a b,
        ‖(e p).val - (e q).val‖ ^ 2 = (p.val 0 - q.val 0) ^ 2 + (p.val 1 - q.val 1) ^ 2 :=
            fun p q ↦ by
      rw [← dist_eq_norm, ← he.dist_eq p q, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp [PiLp.sub_apply]
    have hnorm_u : ‖u‖ = a :=
      (sq_eq_sq₀ (norm_nonneg u) ha.le).mp (by simpa [u, x₀, p₀R, p₁R] using hdist_sq p₁R p₀R)
    have hnorm_v : ‖v‖ = b :=
      (sq_eq_sq₀ (norm_nonneg v) hb.le).mp (by simpa [v, x₀, p₀R, p₂R] using hdist_sq p₂R p₀R)
    have h12_sq : ‖u - v‖ ^ 2 = a ^ 2 + b ^ 2 := by
      have h := hdist_sq p₁R p₂R
      rw [show (e p₁R).val - (e p₂R).val = u - v by simp [u, v, x₀]] at h; simpa [p₁R, p₂R] using h
    have horth : ⟪u, v⟫ = 0 := by
      have hsq := norm_sub_sq_real u v; rw [h12_sq, hnorm_u, hnorm_v] at hsq; linarith
    have hw_sq : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by simpa [w, x₀, p₀R, p₃R] using hdist_sq p₃R p₀R
    have hwu : ‖w - u‖ ^ 2 = b ^ 2 := by
      have h := hdist_sq p₃R p₁R
      rw [show (e p₃R).val - (e p₁R).val = w - u by simp [w, u, x₀]] at h; simpa [p₁R, p₃R] using h
    have hwv : ‖w - v‖ ^ 2 = a ^ 2 := by
      have h := hdist_sq p₃R p₂R
      rw [show (e p₃R).val - (e p₂R).val = w - v by simp [w, v, x₀]] at h; simpa [p₂R, p₃R] using h
    have hinner_u : ⟪w, u⟫ = a ^ 2 := by
      have hsq := norm_sub_sq_real w u; rw [hwu, hw_sq, hnorm_u] at hsq; linarith
    have hinner_v : ⟪w, v⟫ = b ^ 2 := by
      have hsq := norm_sub_sq_real w v; rw [hwv, hw_sq, hnorm_v] at hsq; linarith
    have hdiff_sq : ‖w - (u + v)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, horth, hinner_u, hinner_v,
        hw_sq, hnorm_u, hnorm_v]
      ring
    have hx₃_eq : (e p₃R).val = x₀ + u + v := by
      have hweq : w = u + v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
      calc (e p₃R).val = x₀ + w := by simp [w, x₀]
        _ = x₀ + u + v := by rw [hweq]; abel
    have hT_eq : T = {x₀, x₀ + u, x₀ + v, x₀ + u + v} := by
      rw [← hx₃_eq, show x₀ + u = (e p₁R).val by simp [u, x₀],
        show x₀ + v = (e p₂R).val by simp [v, x₀]]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hz ↦ ?_, ?_⟩
      · obtain ⟨⟨y, hy⟩, hyz⟩ := e.surjective ⟨z, hz⟩
        have hze : z = (e ⟨y, hy⟩).val := (congrArg Subtype.val hyz).symm
        rw [rectangle_def] at hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with hy | hy | hy | hy
        exacts [Or.inl (hze.trans (congrArg (fun t ↦ (e t).val) (Subtype.ext hy))),
          Or.inr (Or.inl (hze.trans (congrArg (fun t ↦ (e t).val) (Subtype.ext hy)))),
          Or.inr (Or.inr (Or.inl (hze.trans (congrArg (fun t ↦ (e t).val) (Subtype.ext hy))))),
          Or.inr (Or.inr (Or.inr (hze.trans (congrArg (fun t ↦ (e t).val) (Subtype.ext hy)))))]
      · rintro (rfl | rfl | rfl | rfl)
        exacts [(e p₀R).property, (e p₁R).property, (e p₂R).property, (e p₃R).property]
    exact ⟨ha, hb, x₀, u, v, horth, hnorm_u, hnorm_v, hT_eq⟩
  · rintro ⟨ha, hb, p₀, u, v, horth, hnorm_u, hnorm_v, rfl⟩
    refine ⟨ha, hb, ?_⟩
    let f : EuclideanSpace ℝ (Fin 2) → E := fun z ↦ p₀ + (z 0 / a) • u + (z 1 / b) • v
    have hf_iso : Isometry f := Isometry.of_dist_eq fun z₁ z₂ ↦ by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hdiff : f z₁ - f z₂ = ((z₁ 0 - z₂ 0) / a) • u + ((z₁ 1 - z₂ 1) / b) • v := by
        simp only [f]; module
      rw [hdiff, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs, hnorm_u, hnorm_v, div_pow, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne'), div_mul_cancel₀ _ (pow_ne_zero 2 hb.ne')]
      simp [PiLp.sub_apply]
    have hf_img : f '' rectangle a b = {p₀, p₀ + u, p₀ + v, p₀ + u + v} := by
      ext z; simp only [Set.mem_image, rectangle_def, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩
        exacts [Or.inl (by simp [f]), Or.inr (Or.inl (by simp [f, div_self ha.ne'])),
          Or.inr (Or.inr (Or.inl (by simp [f, div_self hb.ne']))),
          Or.inr (Or.inr (Or.inr (by simp [f, div_self ha.ne', div_self hb.ne'])))]
      · rintro (rfl | rfl | rfl | rfl)
        exacts [⟨0, Or.inl rfl, by simp [f]⟩,
          ⟨EuclideanSpace.single 0 a, Or.inr (Or.inl rfl), by simp [f, div_self ha.ne']⟩,
          ⟨EuclideanSpace.single 1 b, Or.inr (Or.inr (Or.inl rfl)), by simp [f, div_self hb.ne']⟩,
          ⟨EuclideanSpace.single 0 a + EuclideanSpace.single 1 b,
            Or.inr (Or.inr (Or.inr rfl)), by simp [f, div_self ha.ne', div_self hb.ne']⟩]
    rw [← hf_img]; exact (Set.AreCongruent.of_isometry hf_iso hf_iso.injective).symm

/-- Every rectangle of prescribed side lengths `a, b` is Euclidean Ramsey (by the EGMRSS Product
Theorem applied to two line segments). -/
theorem IsRectangleOfSides.isEuclideanRamsey {E : Type*} [PseudoMetricSpace E]
    {a b : ℝ} {T : Set E} (h : IsRectangleOfSides a b T) : T.IsEuclideanRamsey := by
  have hprod : ((lineSegment a).euclidProd (lineSegment b)).IsEuclideanRamsey :=
    (isEuclideanRamsey_lineSegment h.1).euclidProd (isEuclideanRamsey_lineSegment h.2.1)
  exact hprod.of_areCongruent (h.2.2.trans (areCongruent_rectangle_euclidProd a b)).symm

/-- Every rectangle is Euclidean Ramsey. -/
theorem IsRectangle.isEuclideanRamsey {E : Type*} [PseudoMetricSpace E]
    {T : Set E} (h : IsRectangle T) : T.IsEuclideanRamsey :=
  let ⟨_, _, hab⟩ := h; hab.isEuclideanRamsey

end Rectangles

end EuclideanGeometry
