module

public import PaperLib.Combinatorics.Discrepancy.Basic
public import PaperLib.Combinatorics.Discrepancy.SetSystem
public import Mathlib.Data.Matrix.Mul

import PaperLib.Combinatorics.Discrepancy.BeckSpencer
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Beck--Fiala Linear-Algebraic Rounding and Set-System Discrepancy

This module proves the linear-algebraic Beck--Fiala discrepancy rounding theorem (Beck and Fiala,
1981) under standard Lean axioms over arbitrary finite index types `[Fintype m]` and `[Fintype q]`,
and derives the classical $\ell_1$-unit-ball bound `Discrepancy.IsBeckFialaBound n m 2` as well as
the $(2d - 1)$ bounded-degree set-system discrepancy bound.

Given a matrix $F \in \mathbb{R}^{m \times q}$ whose columns each have $\ell_1$-norm at most
$d \ge 0$ (`∀ j : q, ∑ i : m, |F i j| ≤ d`) and an initial point $z \in [-1, 1]^q$, iterative
rank--nullity boundary freezing produces a sign vector $\chi \in \{-1, 1\}^q$ in at most $|q|$
steps satisfying
$\lVert F (\chi - z) \rVert_\infty \le 2d$ (and strictly $|(F(\chi - z))_i| < 2d$ whenever $d > 0$).

## Main declarations

- `Discrepancy.signedFloatingCoords`, `Discrepancy.signedBoundaryStep`: strictly fractional
  coordinates $\{j \in q \mid -1 < x_j < 1\}$ and step length to $\{-1, 1\}$.
- `Discrepancy.activeRows`, `Discrepancy.card_activeRows_lt_card`: rows $i \in m$ with
  $\sum_{j \in S} |F_{i,j}| > d$, satisfying $|\mathrm{activeRows}(F, d, S)| < |S|$ when
  $S \ne \emptyset$.
- `Discrepancy.exists_beckFiala_step`: single rank--nullity boundary-freezing step preserving
  $(F x)_i$ on all active rows while strictly shrinking `signedFloatingCoords`.
- `Discrepancy.beckFialaRoundStep`, `Discrepancy.beckFialaSteps`, `Discrepancy.beckFialaRound`:
  deterministic rounding step, exact step count ($\le |q|$), and well-founded rounding map.
- `Discrepancy.beckFialaRound_isSignVector`, `Discrepancy.beckFialaRound_abs_mulVec_sub_lt`,
  `Discrepancy.beckFialaRound_norm_mulVec_sub_le`,
  `Discrepancy.exists_isSignVector_norm_mulVec_sub_le_two_mul`,
  `Discrepancy.exists_isSignVector_norm_mulVec_le_two_mul`: full Beck--Fiala rounding theorems.
- `Discrepancy.IsBeckFialaSeq.hasDiscrepancyAtMost_two`, `Discrepancy.isBeckFialaBound_two`,
  `Discrepancy.hasSetDiscrepancyAtMost_two_mul_of_degree_le`,
  `Discrepancy.hasSetDiscrepancyAtMost_two_mul_sub_one_of_degree_le`: applications to classical
  $\ell_1$-unit-ball discrepancy and degree-bounded set systems.
- `Discrepancy.exists_beckFialaRound_two_by_three_witness`,
  `Discrepancy.not_exists_isSignVector_norm_mulVec_lt_one_unit`: non-vacuity and sharpness
  witnesses.

## References

* Dylan J. Altschuler, *Improved Algorithms for Beck--Fiala with Bounded Sets*, arXiv:2609.19714
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Discrepancy

open scoped Matrix

/-! ### Section 1: Signed Floating Coordinates and Boundary Steps -/

section SignedFloatingAndStep

variable {q : Type*}

/-- Finite set $\{j \in q \mid -1 < x_j < 1\}$ of strictly fractional coordinates of a vector
$x : q \to \mathbb{R}$ inside the signed hypercube $[-1, 1]^q$. -/
noncomputable def signedFloatingCoords [Fintype q] (x : q → ℝ) : Finset q :=
  have := Classical.decPred fun j : q ↦ -1 < x j ∧ x j < 1
  Finset.univ.filter fun j ↦ -1 < x j ∧ x j < 1

/-- Explicit `Finset.filter` formula for `Discrepancy.signedFloatingCoords`. -/
theorem signedFloatingCoords_def [Fintype q] (x : q → ℝ)
    [DecidablePred fun j : q ↦ -1 < x j ∧ x j < 1] :
    signedFloatingCoords x = Finset.univ.filter fun j ↦ -1 < x j ∧ x j < 1 := by
  dsimp [signedFloatingCoords]; congr!

/-- Membership characterization of `Discrepancy.signedFloatingCoords`. -/
@[simp, grind =]
theorem mem_signedFloatingCoords_iff [Fintype q] {x : q → ℝ} {j : q} :
    j ∈ signedFloatingCoords x ↔ -1 < x j ∧ x j < 1 := by
  classical
  rw [signedFloatingCoords_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Every non-floating coordinate of a point $x \in [-1, 1]^q$ equals $1$ or $-1$. -/
theorem eq_one_or_neg_one_of_notMem_signedFloatingCoords [Fintype q] {x : q → ℝ}
    (hx : x ∈ Set.Icc (-1 : q → ℝ) 1) {j : q} (hj : j ∉ signedFloatingCoords x) :
    x j = 1 ∨ x j = -1 := by
  rw [mem_signedFloatingCoords_iff, not_and_or, not_lt, not_lt] at hj
  rcases hj with hle | hge
  · exact Or.inr (le_antisymm hle (hx.1 j))
  · exact Or.inl (le_antisymm (hx.2 j) hge)

/-- A point $x \in [-1, 1]^q$ with no signed floating coordinates is a hypercube sign vector. -/
theorem isSignVector_of_signedFloatingCoords_eq_empty [Fintype q] {x : q → ℝ}
    (hx : x ∈ Set.Icc (-1 : q → ℝ) 1) (hempty : signedFloatingCoords x = ∅) :
    IsSignVector x := fun j ↦
  eq_one_or_neg_one_of_notMem_signedFloatingCoords hx (by simp [hempty])

/-- Every hypercube sign vector has empty `signedFloatingCoords`. -/
theorem signedFloatingCoords_eq_empty_of_isSignVector [Fintype q] {x : q → ℝ}
    (hx : IsSignVector x) : signedFloatingCoords x = ∅ := by
  ext j
  simp only [mem_signedFloatingCoords_iff, Finset.notMem_empty, iff_false]
  intro h
  rcases hx j with h1 | hm1 <;> linarith

/-- Step length from $u \in [-1, 1]$ along direction $\delta \in \mathbb{R}$ to the signed
hypercube boundary $\{-1, 1\}$: $(1 - u) / \delta$ if $\delta > 0$, $(-1 - u) / \delta$ if
$\delta < 0$, and $0$ if $\delta = 0$. -/
noncomputable def signedBoundaryStep (u δ : ℝ) : ℝ :=
  have := Classical.propDecidable (0 < δ)
  have := Classical.propDecidable (δ < 0)
  if 0 < δ then (1 - u) / δ else if δ < 0 then (-1 - u) / δ else 0

/-- Definitional formula for `Discrepancy.signedBoundaryStep`. -/
theorem signedBoundaryStep_def (u δ : ℝ) [Decidable (0 < δ)] [Decidable (δ < 0)] :
    signedBoundaryStep u δ =
      if 0 < δ then (1 - u) / δ else if δ < 0 then (-1 - u) / δ else 0 := by
  dsimp [signedBoundaryStep]; congr!

/-- For $\delta > 0$, `signedBoundaryStep u δ` equals $(1 - u) / \delta$. -/
theorem signedBoundaryStep_of_pos (u : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    signedBoundaryStep u δ = (1 - u) / δ := by
  classical
  simp [signedBoundaryStep_def, hδ]

/-- For $\delta < 0$, `signedBoundaryStep u δ` equals $(-1 - u) / \delta$. -/
theorem signedBoundaryStep_of_neg (u : ℝ) {δ : ℝ} (hδ : δ < 0) :
    signedBoundaryStep u δ = (-1 - u) / δ := by
  classical
  simp [signedBoundaryStep_def, not_lt_of_gt hδ, hδ]

/-- Along the zero direction $\delta = 0$, `Discrepancy.signedBoundaryStep u 0` vanishes. -/
@[simp, grind =]
theorem signedBoundaryStep_zero_right (u : ℝ) : signedBoundaryStep u 0 = 0 := by
  classical
  simp [signedBoundaryStep_def]

/-- For $u \in (-1, 1)$ and $\delta \ne 0$, `signedBoundaryStep u δ` is strictly positive. -/
theorem signedBoundaryStep_pos {u δ : ℝ} (hu1 : -1 < u) (hu2 : u < 1) (hδ : δ ≠ 0) :
    0 < signedBoundaryStep u δ := by
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · rw [signedBoundaryStep_of_neg u hneg]
    exact div_pos_of_neg_of_neg (by linarith) hneg
  · exact (hδ rfl).elim
  · rw [signedBoundaryStep_of_pos u hpos]
    exact div_pos (by linarith) hpos

/-- Moving from $u \in [-1, 1]$ along $\delta$ by
$0 \le t \le \mathrm{signedBoundaryStep}(u, \delta)$ remains in $[-1, 1]$. -/
theorem mem_Icc_neg_one_one_of_le_signedBoundaryStep {u δ t : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (ht0 : 0 ≤ t) (ht : t ≤ signedBoundaryStep u δ) :
    u + t * δ ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · rw [signedBoundaryStep_of_neg u hneg] at ht
    have hneg_pos : 0 < -δ := neg_pos.mpr hneg
    have ht' : t ≤ (1 + u) / (-δ) := by convert ht using 1; ring
    have hmul : t * (-δ) ≤ 1 + u := (le_div_iff₀ hneg_pos).mp ht'
    have hnonpos : t * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hneg.le
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · simpa using hu
  · rw [signedBoundaryStep_of_pos u hpos] at ht
    have hmul : t * δ ≤ 1 - u := (le_div_iff₀ hpos).mp ht
    have hnonneg : 0 ≤ t * δ := mul_nonneg ht0 hpos.le
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- At the full boundary step $t = \mathrm{signedBoundaryStep}(u, \delta)$ with $\delta \ne 0$,
$u + t \delta$ reaches $1$ or $-1$. -/
theorem eq_one_or_neg_one_of_eq_signedBoundaryStep (u : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    u + signedBoundaryStep u δ * δ = 1 ∨ u + signedBoundaryStep u δ * δ = -1 := by
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · rw [signedBoundaryStep_of_neg u hneg, div_mul_cancel₀ _ hneg.ne]
    exact Or.inr (by ring)
  · exact (hδ rfl).elim
  · rw [signedBoundaryStep_of_pos u hpos, div_mul_cancel₀ _ hpos.ne']
    exact Or.inl (by ring)

end SignedFloatingAndStep

/-! ### Section 2: Active Rows, Cardinality Bound, and Rank--Nullity Step -/

section ActiveRowsAndStep

/-- Finite set $\{i \in m \mid d < \sum_{j \in S} |F_{i,j}|\}$ of active rows of $F$ relative to
threshold $d$ and floating column subset $S$. -/
noncomputable def activeRows {m q : Type*} [Fintype m] (F : Matrix m q ℝ) (d : ℝ)
    (S : Finset q) : Finset m :=
  have := Classical.decPred fun i : m ↦ d < ∑ j ∈ S, |F i j|
  Finset.univ.filter fun i ↦ d < ∑ j ∈ S, |F i j|

/-- Explicit `Finset.filter` formula for `Discrepancy.activeRows`. -/
theorem activeRows_def {m q : Type*} [Fintype m] (F : Matrix m q ℝ) (d : ℝ) (S : Finset q)
    [DecidablePred fun i : m ↦ d < ∑ j ∈ S, |F i j|] :
    activeRows F d S = Finset.univ.filter fun i ↦ d < ∑ j ∈ S, |F i j| := by
  dsimp [activeRows]; congr!

/-- Membership characterization of `Discrepancy.activeRows`. -/
@[simp, grind =]
theorem mem_activeRows_iff {m q : Type*} [Fintype m] {F : Matrix m q ℝ} {d : ℝ}
    {S : Finset q} {i : m} :
    i ∈ activeRows F d S ↔ d < ∑ j ∈ S, |F i j| := by
  classical
  rw [activeRows_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- **Beck--Fiala active-row cardinality bound**: if $d \ge 0$, every column of $F$ has
$\ell_1$-norm at most $d$, and $S$ is nonempty, then $|\mathrm{activeRows}(F, d, S)| < |S|$. -/
theorem card_activeRows_lt_card {m q : Type*} [Fintype m] (F : Matrix m q ℝ) {d : ℝ}
    (hd : 0 ≤ d) (hF : ∀ j : q, ∑ i : m, |F i j| ≤ d) {S : Finset q} (hS : S.Nonempty) :
    (activeRows F d S).card < S.card := by
  by_cases hA : (activeRows F d S).Nonempty
  · have hlt_rows : ((activeRows F d S).card : ℝ) * d <
        ∑ i ∈ activeRows F d S, ∑ j ∈ S, |F i j| := by
      have hsum := Finset.sum_lt_sum_of_nonempty hA fun i hi ↦
        mem_activeRows_iff.mp hi
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum
    have hle_cols : (∑ i ∈ activeRows F d S, ∑ j ∈ S, |F i j|) ≤ (S.card : ℝ) * d := by
      calc
        ∑ i ∈ activeRows F d S, ∑ j ∈ S, |F i j|
          = ∑ j ∈ S, ∑ i ∈ activeRows F d S, |F i j| := Finset.sum_comm
        _ ≤ ∑ j ∈ S, ∑ i : m, |F i j| :=
            Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (F i j)
        _ ≤ ∑ _j ∈ S, d := Finset.sum_le_sum fun j _ ↦ hF j
        _ = (S.card : ℝ) * d := by simp [nsmul_eq_mul]
    have hmul_lt : ((activeRows F d S).card : ℝ) * d < (S.card : ℝ) * d :=
      hlt_rows.trans_le hle_cols
    by_contra! hle
    have hmul_le : (S.card : ℝ) * d ≤ ((activeRows F d S).card : ℝ) * d :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hd
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA, Finset.card_empty]
    exact hS.card_pos

/-- **Single Beck--Fiala rank--nullity rounding step**: if $d \ge 0$, every column of $F$ has
$\ell_1$-norm at most $d$, $x \in [-1, 1]^q$, and $\mathrm{signedFloatingCoords}(x)$ is nonempty,
then there exists $x' \in [-1, 1]^q$ agreeing with $x$ outside $\mathrm{signedFloatingCoords}(x)$,
strictly shrinking $\mathrm{signedFloatingCoords}$, and preserving $(Fx)_i$ on every active row
$i \in \mathrm{activeRows}(F, d, \mathrm{signedFloatingCoords}(x))$. -/
theorem exists_beckFiala_step {m q : Type*} [Fintype m] [Fintype q] (F : Matrix m q ℝ)
    {d : ℝ} (hd : 0 ≤ d) (hF : ∀ j : q, ∑ i : m, |F i j| ≤ d) {x : q → ℝ}
    (hx : x ∈ Set.Icc (-1 : q → ℝ) 1) (hxS : (signedFloatingCoords x).Nonempty) :
    ∃ x' : q → ℝ,
      x' ∈ Set.Icc (-1 : q → ℝ) 1 ∧
      (∀ j ∉ signedFloatingCoords x, x' j = x j) ∧
      signedFloatingCoords x' ⊂ signedFloatingCoords x ∧
      ∀ i ∈ activeRows F d (signedFloatingCoords x), (F *ᵥ x') i = (F *ᵥ x) i := by
  classical
  let S : Finset q := signedFloatingCoords x
  let A : Finset m := activeRows F d S
  let L : (S → ℝ) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun v i ↦ ∑ j : S, F i.val j.val * v j
      map_add' := fun u v ↦ by
        ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hfinrank : Module.finrank ℝ (A → ℝ) < Module.finrank ℝ (S → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe]
    exact card_activeRows_lt_card F hd hF hxS
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    (Submodule.ne_bot_iff (LinearMap.ker L)).mp (LinearMap.ker_ne_bot_of_finrank_lt hfinrank)
  rw [LinearMap.mem_ker] at hv_ker
  let vExt : q → ℝ := extendFromFinset S v
  have hexists_supp : ∃ j ∈ S, vExt j ≠ 0 := by
    by_contra! hall
    apply hv_ne
    ext ⟨j, hj⟩
    simpa [vExt, extendFromFinset_of_mem v hj] using hall j hj
  let T : Finset q := S.filter fun j ↦ vExt j ≠ 0
  have hT_ne : T.Nonempty := by
    obtain ⟨j, hjS, hvj⟩ := hexists_supp
    exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hvj⟩⟩
  let tStar : ℝ := T.inf' hT_ne fun j ↦ signedBoundaryStep (x j) (vExt j)
  have htStar_pos : 0 < tStar := by
    rw [Finset.lt_inf'_iff]
    intro j hjT
    obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hjT
    obtain ⟨hx1, hx2⟩ := mem_signedFloatingCoords_iff.mp hjS
    exact signedBoundaryStep_pos hx1 hx2 hvj
  let x' : q → ℝ := x + tStar • vExt
  have hx'_mem : x' ∈ Set.Icc (-1 : q → ℝ) 1 := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    · have hj_mem : x' j ∈ Set.Icc (-1 : ℝ) 1 := by
        by_cases hjT : j ∈ T
        · have ht_le : tStar ≤ signedBoundaryStep (x j) (vExt j) :=
            Finset.inf'_le (fun k ↦ signedBoundaryStep (x k) (vExt k)) hjT
          simpa [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            mem_Icc_neg_one_one_of_le_signedBoundaryStep ⟨hx.1 j, hx.2 j⟩ htStar_pos.le ht_le
        · have hvj : vExt j = 0 := by
            by_cases hjS : j ∈ S
            · exact not_not.mp fun hne ↦ hjT (Finset.mem_filter.mpr ⟨hjS, hne⟩)
            · exact extendFromFinset_of_notMem v hjS
          simpa [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvj] using ⟨hx.1 j, hx.2 j⟩
      first | exact hj_mem.1 | exact hj_mem.2
  have hx'_fixed : ∀ j ∉ S, x' j = x j := fun j hjS ↦ by
    simp [x', vExt, extendFromFinset_of_notMem v hjS]
  have hx'_sub : signedFloatingCoords x' ⊆ S := by
    intro j hj'
    by_contra hjS
    rw [mem_signedFloatingCoords_iff, hx'_fixed j hjS] at hj'
    exact hjS (mem_signedFloatingCoords_iff.mpr hj')
  obtain ⟨jStar, hjStarT, hjStar_eq⟩ :=
    Finset.exists_mem_eq_inf' hT_ne fun j ↦ signedBoundaryStep (x j) (vExt j)
  have hjStarS : jStar ∈ S := (Finset.mem_filter.mp hjStarT).1
  have hjStar_ne : vExt jStar ≠ 0 := (Finset.mem_filter.mp hjStarT).2
  have hjStar_notMem : jStar ∉ signedFloatingCoords x' := by
    rw [mem_signedFloatingCoords_iff]
    have hbd := eq_one_or_neg_one_of_eq_signedBoundaryStep (x jStar) hjStar_ne
    have hx'j : x' jStar =
        x jStar + signedBoundaryStep (x jStar) (vExt jStar) * vExt jStar := by
      dsimp [x', tStar]
      rw [hjStar_eq]
    rcases hbd with h1 | hm1 <;> rw [hx'j]
    · rw [h1]; simp
    · rw [hm1]; simp
  have hx'_ssub : signedFloatingCoords x' ⊂ S :=
    Finset.ssubset_iff_of_subset hx'_sub |>.mpr ⟨jStar, hjStarS, hjStar_notMem⟩
  have hmul : ∀ i ∈ A, (F *ᵥ x') i = (F *ᵥ x) i := by
    intro i hiA
    simp only [Matrix.mulVec, dotProduct, x', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : (∑ j : q, F i j * (x j + tStar * vExt j)) =
        (∑ j : q, F i j * x j) + tStar * ∑ j : q, F i j * vExt j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hker_i : (∑ j : S, F i j.val * v j) = 0 := congr_fun hv_ker ⟨i, hiA⟩
    rw [hsplit, sum_mul_extendFromFinset S (F i) v, hker_i, mul_zero, add_zero]
  exact ⟨x', hx'_mem, hx'_fixed, hx'_ssub, hmul⟩

end ActiveRowsAndStep

/-! ### Section 3: Deterministic Rounding Iteration and Main Beck--Fiala Theorems -/

section RoundingIteration

/-- Deterministic single Beck--Fiala rounding step. When $d \ge 0$, every column of $F$ has
$\ell_1$-norm at most $d$, $x \in [-1, 1]^q$, and $\mathrm{signedFloatingCoords}(x)$ is nonempty,
it selects a rank--nullity boundary-freezing iterate from `Discrepancy.exists_beckFiala_step`;
otherwise it snaps coordinates in $\mathrm{signedFloatingCoords}(x)$ to $1$ and non-floating
coordinates to $\{1, -1\}$. -/
noncomputable def beckFialaRoundStep {m q : Type*} [Fintype m] [Fintype q]
    (F : Matrix m q ℝ) (d : ℝ) (x : q → ℝ) : q → ℝ :=
  have := Classical.propDecidable
  if h : 0 ≤ d ∧ (∀ j : q, ∑ i : m, |F i j| ≤ d) ∧
      x ∈ Set.Icc (-1 : q → ℝ) 1 ∧ (signedFloatingCoords x).Nonempty then
    Classical.choose (exists_beckFiala_step F h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    fun j ↦ if j ∈ signedFloatingCoords x then 1 else if x j = 1 then 1 else -1

section StepProps

variable {m q : Type*} [Fintype m] [Fintype q]

/-- Under valid Beck--Fiala hypotheses and nonempty floating coordinates, `beckFialaRoundStep`
remains in $[-1, 1]^q$. -/
theorem beckFialaRoundStep_mem_Icc (F : Matrix m q ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hF : ∀ j : q, ∑ i : m, |F i j| ≤ d) {x : q → ℝ} (hx : x ∈ Set.Icc (-1 : q → ℝ) 1)
    (hxS : (signedFloatingCoords x).Nonempty) :
    beckFialaRoundStep F d x ∈ Set.Icc (-1 : q → ℝ) 1 := by
  classical
  rw [beckFialaRoundStep]
  split_ifs with h
  · exact (Classical.choose_spec (exists_beckFiala_step F h.1 h.2.1 h.2.2.1 h.2.2.2)).1
  · exact absurd ⟨hd, hF, hx, hxS⟩ h

/-- On any coordinate $x \in [-1, 1]^q$, `beckFialaRoundStep` leaves all non-floating coordinates
unchanged. -/
theorem beckFialaRoundStep_eq_of_notMem (F : Matrix m q ℝ) (d : ℝ) {x : q → ℝ}
    (hx : x ∈ Set.Icc (-1 : q → ℝ) 1) {j : q} (hj : j ∉ signedFloatingCoords x) :
    beckFialaRoundStep F d x j = x j := by
  classical
  rw [beckFialaRoundStep]
  split_ifs with h
  · exact (Classical.choose_spec (exists_beckFiala_step F h.1 h.2.1 h.2.2.1 h.2.2.2)).2.1 j hj
  · simp only [hj, ↓reduceIte]
    rcases eq_one_or_neg_one_of_notMem_signedFloatingCoords hx hj with h1 | hm1
    · simp [h1]
    · norm_num [hm1]

/-- Under valid Beck--Fiala hypotheses and nonempty floating coordinates, `beckFialaRoundStep`
strictly shrinks `signedFloatingCoords`. -/
theorem signedFloatingCoords_beckFialaRoundStep_ssubset (F : Matrix m q ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hF : ∀ j : q, ∑ i : m, |F i j| ≤ d) {x : q → ℝ} (hx : x ∈ Set.Icc (-1 : q → ℝ) 1)
    (hxS : (signedFloatingCoords x).Nonempty) :
    signedFloatingCoords (beckFialaRoundStep F d x) ⊂ signedFloatingCoords x := by
  classical
  rw [beckFialaRoundStep]
  split_ifs with h
  · exact (Classical.choose_spec (exists_beckFiala_step F h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2.1
  · exact absurd ⟨hd, hF, hx, hxS⟩ h

/-- Under valid Beck--Fiala hypotheses and nonempty floating coordinates, `beckFialaRoundStep`
preserves $(Fx)_i$ on every active row
$i \in \mathrm{activeRows}(F, d, \mathrm{signedFloatingCoords}(x))$. -/
theorem mulVec_beckFialaRoundStep_eq_of_mem_activeRows (F : Matrix m q ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hF : ∀ j : q, ∑ i : m, |F i j| ≤ d) {x : q → ℝ} (hx : x ∈ Set.Icc (-1 : q → ℝ) 1)
    (hxS : (signedFloatingCoords x).Nonempty) {i : m}
    (hi : i ∈ activeRows F d (signedFloatingCoords x)) :
    (F *ᵥ beckFialaRoundStep F d x) i = (F *ᵥ x) i := by
  classical
  rw [beckFialaRoundStep]
  split_ifs with h
  · exact (Classical.choose_spec (exists_beckFiala_step F h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2.2 i hi
  · exact absurd ⟨hd, hF, hx, hxS⟩ h

/-- Whenever `signedFloatingCoords x` is nonempty, `beckFialaRoundStep` strictly reduces its
cardinality. -/
theorem card_signedFloatingCoords_beckFialaRoundStep_lt (F : Matrix m q ℝ) (d : ℝ) {x : q → ℝ}
    (hxS : (signedFloatingCoords x).Nonempty) :
    (signedFloatingCoords (beckFialaRoundStep F d x)).card < (signedFloatingCoords x).card := by
  classical
  rw [beckFialaRoundStep]
  split_ifs with h
  · exact Finset.card_lt_card
      (Classical.choose_spec (exists_beckFiala_step F h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2.1
  · rw [signedFloatingCoords_eq_empty_of_isSignVector, Finset.card_empty]
    · exact hxS.card_pos
    · intro j; dsimp only; split_ifs <;> simp

/-- Any point $x \in [-1, 1]^q$ with empty floating coordinate set is fixed by
`beckFialaRoundStep`. -/
theorem beckFialaRoundStep_eq_self_of_not_nonempty (F : Matrix m q ℝ) (d : ℝ) {x : q → ℝ}
    (hx : x ∈ Set.Icc (-1 : q → ℝ) 1) (hxS : ¬ (signedFloatingCoords x).Nonempty) :
    beckFialaRoundStep F d x = x := by
  ext j
  exact beckFialaRoundStep_eq_of_notMem F d hx fun hj ↦ hxS ⟨j, hj⟩

end StepProps

/-- Number of rank--nullity boundary-freezing steps taken by `beckFialaRound` from $z$. -/
noncomputable def beckFialaSteps {m q : Type*} [Fintype m] [Fintype q]
    (F : Matrix m q ℝ) (d : ℝ) (z : q → ℝ) : ℕ :=
  have := Classical.propDecidable
  if h : (signedFloatingCoords z).Nonempty then
    have _hlt := card_signedFloatingCoords_beckFialaRoundStep_lt F d h
    1 + beckFialaSteps F d (beckFialaRoundStep F d z)
  else
    0
termination_by (signedFloatingCoords z).card

/-- Deterministic Beck--Fiala rounding map: iterates `beckFialaRoundStep` until all signed
floating coordinates are frozen, returning a hypercube sign vector $\chi \in \{-1, 1\}^q$. -/
noncomputable def beckFialaRound {m q : Type*} [Fintype m] [Fintype q]
    (F : Matrix m q ℝ) (d : ℝ) (z : q → ℝ) : q → ℝ :=
  have := Classical.propDecidable
  if h : (signedFloatingCoords z).Nonempty then
    have _hlt := card_signedFloatingCoords_beckFialaRoundStep_lt F d h
    beckFialaRound F d (beckFialaRoundStep F d z)
  else
    fun j ↦ if z j = 1 then 1 else -1
termination_by (signedFloatingCoords z).card

section RoundAPI

variable {m q : Type*} [Fintype m] [Fintype q]

/-- Base-case evaluation of `Discrepancy.beckFialaSteps` when no floating coordinates remain. -/
theorem beckFialaSteps_of_not_nonempty (F : Matrix m q ℝ) (d : ℝ) {z : q → ℝ}
    (hz : ¬ (signedFloatingCoords z).Nonempty) :
    beckFialaSteps F d z = 0 := by
  rw [beckFialaSteps]; split_ifs; rfl

/-- Recursive unfolding of `Discrepancy.beckFialaSteps` when floating coordinates remain. -/
theorem beckFialaSteps_of_nonempty (F : Matrix m q ℝ) (d : ℝ) {z : q → ℝ}
    (hz : (signedFloatingCoords z).Nonempty) :
    beckFialaSteps F d z = 1 + beckFialaSteps F d (beckFialaRoundStep F d z) := by
  rw [beckFialaSteps]; split_ifs; rfl

/-- `beckFialaSteps F d z` never exceeds the initial number of floating coordinates. -/
theorem beckFialaSteps_le_card_signedFloatingCoords (F : Matrix m q ℝ) (d : ℝ) (z : q → ℝ) :
    beckFialaSteps F d z ≤ (signedFloatingCoords z).card := by
  have hmain : ∀ k : ℕ, ∀ x : q → ℝ, (signedFloatingCoords x).card = k →
      beckFialaSteps F d x ≤ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hcard
      by_cases hx : (signedFloatingCoords x).Nonempty
      · rw [beckFialaSteps_of_nonempty F d hx]
        have hlt := card_signedFloatingCoords_beckFialaRoundStep_lt F d hx
        have hstep := ih (signedFloatingCoords (beckFialaRoundStep F d x)).card
          (hcard ▸ hlt) (beckFialaRoundStep F d x) rfl
        omega
      · rw [beckFialaSteps_of_not_nonempty F d hx]
        exact Nat.zero_le k
  exact hmain (signedFloatingCoords z).card z rfl

/-- **Step-count bound**: `beckFialaRound` terminates in at most `Fintype.card q` steps. -/
theorem beckFialaRound_steps_le (F : Matrix m q ℝ) (d : ℝ) (z : q → ℝ) :
    beckFialaSteps F d z ≤ Fintype.card q :=
  (beckFialaSteps_le_card_signedFloatingCoords F d z).trans
    (Finset.card_le_univ (signedFloatingCoords z))

/-- Base-case evaluation of `Discrepancy.beckFialaRound` when no floating coordinates remain. -/
theorem beckFialaRound_of_not_nonempty (F : Matrix m q ℝ) (d : ℝ) {z : q → ℝ}
    (hz : ¬ (signedFloatingCoords z).Nonempty) :
    beckFialaRound F d z = fun j ↦ if z j = 1 then 1 else -1 := by
  rw [beckFialaRound]; split_ifs; rfl

/-- Recursive unfolding of `Discrepancy.beckFialaRound` when floating coordinates remain. -/
theorem beckFialaRound_of_nonempty (F : Matrix m q ℝ) (d : ℝ) {z : q → ℝ}
    (hz : (signedFloatingCoords z).Nonempty) :
    beckFialaRound F d z = beckFialaRound F d (beckFialaRoundStep F d z) := by
  rw [beckFialaRound]; split_ifs; rfl

/-- Every hypercube sign vector is fixed by `Discrepancy.beckFialaRound`. -/
theorem beckFialaRound_of_isSignVector (F : Matrix m q ℝ) (d : ℝ) {z : q → ℝ}
    (hz : IsSignVector z) : beckFialaRound F d z = z := by
  have hnot : ¬ (signedFloatingCoords z).Nonempty := by
    simp [signedFloatingCoords_eq_empty_of_isSignVector hz]
  rw [beckFialaRound_of_not_nonempty F d hnot]
  ext j
  rcases hz j with h1 | hm1
  · simp [h1]
  · norm_num [hm1]

/-- `beckFialaRound F d z` always produces a hypercube sign vector in $\{-1, 1\}^q$. -/
theorem beckFialaRound_isSignVector (F : Matrix m q ℝ) (d : ℝ) (z : q → ℝ) :
    IsSignVector (beckFialaRound F d z) := by
  have hmain : ∀ k : ℕ, ∀ x : q → ℝ, (signedFloatingCoords x).card = k →
      IsSignVector (beckFialaRound F d x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hcard
      by_cases hx : (signedFloatingCoords x).Nonempty
      · rw [beckFialaRound_of_nonempty F d hx]
        exact ih (signedFloatingCoords (beckFialaRoundStep F d x)).card
          (hcard ▸ card_signedFloatingCoords_beckFialaRoundStep_lt F d hx)
          (beckFialaRoundStep F d x) rfl
      · rw [beckFialaRound_of_not_nonempty F d hx]
        intro j; dsimp only; split_ifs <;> simp
  exact hmain (signedFloatingCoords z).card z rfl

private lemma beckFialaRoundStep_mem_Icc_total (F : Matrix m q ℝ) (d : ℝ) (x : q → ℝ) :
    beckFialaRoundStep F d x ∈ Set.Icc (-1 : q → ℝ) 1 := by
  classical
  rw [beckFialaRoundStep]
  split_ifs with h
  · exact (Classical.choose_spec (exists_beckFiala_step F h.1 h.2.1 h.2.2.1 h.2.2.2)).1
  · refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only <;> split_ifs <;> norm_num

private lemma signedFloatingCoords_beckFialaRoundStep_subset (F : Matrix m q ℝ) (d : ℝ)
    {x : q → ℝ} (hx : x ∈ Set.Icc (-1 : q → ℝ) 1) :
    signedFloatingCoords (beckFialaRoundStep F d x) ⊆ signedFloatingCoords x := by
  intro j hj
  by_contra hnot
  rw [mem_signedFloatingCoords_iff, beckFialaRoundStep_eq_of_notMem F d hx hnot] at hj
  exact hnot (mem_signedFloatingCoords_iff.mpr hj)

/-- For every $z \in [-1, 1]^q$, `beckFialaRound F d z` coincides with iterating
`beckFialaRoundStep F d` for `beckFialaSteps F d z` steps (and in fact for any $k$ at least
`beckFialaSteps F d z`, in particular $k = |q|$). -/
theorem iterate_beckFialaRoundStep_eq_beckFialaRound (F : Matrix m q ℝ) (d : ℝ) {z : q → ℝ}
    (hz : z ∈ Set.Icc (-1 : q → ℝ) 1) :
    ∀ k : ℕ, beckFialaSteps F d z ≤ k →
      (beckFialaRoundStep F d)^[k] z = beckFialaRound F d z := by
  have hmain : ∀ n : ℕ, ∀ x : q → ℝ, (signedFloatingCoords x).card = n →
      x ∈ Set.Icc (-1 : q → ℝ) 1 → ∀ k : ℕ, beckFialaSteps F d x ≤ k →
      (beckFialaRoundStep F d)^[k] x = beckFialaRound F d x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hcard hx k hk
      by_cases hxS : (signedFloatingCoords x).Nonempty
      · rw [beckFialaSteps_of_nonempty F d hxS] at hk
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Function.iterate_succ_apply, beckFialaRound_of_nonempty F d hxS]
        exact ih (signedFloatingCoords (beckFialaRoundStep F d x)).card
          (hcard ▸ card_signedFloatingCoords_beckFialaRoundStep_lt F d hxS)
          (beckFialaRoundStep F d x) rfl
          (beckFialaRoundStep_mem_Icc_total F d x) k' (by omega)
      · rw [beckFialaRound_of_isSignVector F d
          (isSignVector_of_signedFloatingCoords_eq_empty hx
            (Finset.not_nonempty_iff_eq_empty.mp hxS))]
        induction k with
        | zero => rfl
        | succ k' ihk =>
          rw [beckFialaSteps_of_not_nonempty F d hxS] at ihk
          rw [Function.iterate_succ_apply', ihk (Nat.zero_le k'),
            beckFialaRoundStep_eq_self_of_not_nonempty F d hx hxS]
  exact hmain (signedFloatingCoords z).card z rfl hz

/-- For any $z \in [-1, 1]^q$, applying `Fintype.card q` iterations of `beckFialaRoundStep F d`
reaches `beckFialaRound F d z`. -/
theorem iterate_card_beckFialaRoundStep_eq_beckFialaRound (F : Matrix m q ℝ) (d : ℝ) {z : q → ℝ}
    (hz : z ∈ Set.Icc (-1 : q → ℝ) 1) :
    (beckFialaRoundStep F d)^[Fintype.card q] z = beckFialaRound F d z :=
  iterate_beckFialaRoundStep_eq_beckFialaRound F d hz (Fintype.card q)
    (beckFialaRound_steps_le F d z)

/-- For $z \in [-1, 1]^q$, `beckFialaRound F d z` preserves every coordinate outside
`signedFloatingCoords z`. -/
theorem beckFialaRound_eq_of_notMem_signedFloatingCoords (F : Matrix m q ℝ) (d : ℝ) {z : q → ℝ}
    (hz : z ∈ Set.Icc (-1 : q → ℝ) 1) {j : q} (hj : j ∉ signedFloatingCoords z) :
    beckFialaRound F d z j = z j := by
  have hmain : ∀ n : ℕ, ∀ x : q → ℝ, (signedFloatingCoords x).card = n →
      x ∈ Set.Icc (-1 : q → ℝ) 1 → j ∉ signedFloatingCoords x →
      beckFialaRound F d x j = x j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hcard hx hjx
      by_cases hxS : (signedFloatingCoords x).Nonempty
      · rw [beckFialaRound_of_nonempty F d hxS]
        have hjx' : j ∉ signedFloatingCoords (beckFialaRoundStep F d x) := fun hj' ↦
          hjx (signedFloatingCoords_beckFialaRoundStep_subset F d hx hj')
        have hstep := ih (signedFloatingCoords (beckFialaRoundStep F d x)).card
          (hcard ▸ card_signedFloatingCoords_beckFialaRoundStep_lt F d hxS)
          (beckFialaRoundStep F d x) rfl
          (beckFialaRoundStep_mem_Icc_total F d x) hjx'
        rw [hstep, beckFialaRoundStep_eq_of_notMem F d hx hjx]
      · rw [beckFialaRound_of_isSignVector F d
          (isSignVector_of_signedFloatingCoords_eq_empty hx
            (Finset.not_nonempty_iff_eq_empty.mp hxS))]
  exact hmain (signedFloatingCoords z).card z rfl hz hj

/-- **Strict coordinatewise Beck--Fiala discrepancy bound ($d > 0$)**: if $d > 0$, every column of
$F$ has $\ell_1$-norm at most $d$, and $z \in [-1, 1]^q$, then
$|(F (\mathrm{beckFialaRound}(F, d, z) - z))_i| < 2d$ for every row $i \in m$. -/
theorem beckFialaRound_abs_mulVec_sub_lt (F : Matrix m q ℝ) {d : ℝ} (hd : 0 < d)
    (hF : ∀ j : q, ∑ i : m, |F i j| ≤ d) {z : q → ℝ} (hz : z ∈ Set.Icc (-1 : q → ℝ) 1)
    (i : m) :
    |(F *ᵥ (beckFialaRound F d z - z)) i| < 2 * d := by
  have hmain : ∀ n : ℕ, ∀ x : q → ℝ, (signedFloatingCoords x).card = n →
      x ∈ Set.Icc (-1 : q → ℝ) 1 →
      |(F *ᵥ (beckFialaRound F d x - x)) i| < 2 * d := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hcard hx
      by_cases hxS : (signedFloatingCoords x).Nonempty
      · by_cases hi : i ∈ activeRows F d (signedFloatingCoords x)
        · let x' := beckFialaRoundStep F d x
          have hmul : (F *ᵥ x') i = (F *ᵥ x) i :=
            mulVec_beckFialaRoundStep_eq_of_mem_activeRows F hd.le hF hx hxS hi
          have hround : beckFialaRound F d x = beckFialaRound F d x' :=
            beckFialaRound_of_nonempty F d hxS
          have hrow_eq : (F *ᵥ (beckFialaRound F d x - x)) i =
              (F *ᵥ (beckFialaRound F d x' - x')) i := by
            simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
            have hmul_eq : (∑ j : q, F i j * x' j) = ∑ j : q, F i j * x j := by
              simpa only [Matrix.mulVec, dotProduct] using hmul
            have hsub1 : (∑ j : q, F i j * (beckFialaRound F d x j - x j)) =
                (∑ j : q, F i j * beckFialaRound F d x j) - ∑ j : q, F i j * x j := by
              simp only [mul_sub, Finset.sum_sub_distrib]
            have hsub2 : (∑ j : q, F i j * (beckFialaRound F d x' j - x' j)) =
                (∑ j : q, F i j * beckFialaRound F d x' j) - ∑ j : q, F i j * x' j := by
              simp only [mul_sub, Finset.sum_sub_distrib]
            rw [hsub1, hsub2, hround, hmul_eq]
          rw [hrow_eq]
          exact ih (signedFloatingCoords x').card
            (hcard ▸ card_signedFloatingCoords_beckFialaRoundStep_lt F d hxS)
            x' rfl (beckFialaRoundStep_mem_Icc F hd.le hF hx hxS)
        · have hrow_le : ∑ j ∈ signedFloatingCoords x, |F i j| ≤ d := by
            simpa only [mem_activeRows_iff, not_lt] using hi
          let χ := beckFialaRound F d x
          have hχ_sign : IsSignVector χ := beckFialaRound_isSignVector F d x
          have hsub_S : (F *ᵥ (χ - x)) i =
              ∑ j ∈ signedFloatingCoords x, F i j * (χ j - x j) := by
            simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjS ↦ ?_).symm
            dsimp only [χ]
            rw [beckFialaRound_eq_of_notMem_signedFloatingCoords F d hx hjS, sub_self, mul_zero]
          by_cases hzero : ∀ j ∈ signedFloatingCoords x, F i j = 0
          · have hsum0 : (F *ᵥ (χ - x)) i = 0 := by
              rw [hsub_S]
              exact Finset.sum_eq_zero fun j hjS ↦ by rw [hzero j hjS, zero_mul]
            rw [hsum0, abs_zero]
            linarith
          · push Not at hzero
            obtain ⟨j₀, hj₀S, hj₀_ne⟩ := hzero
            have hj₀_lt : |F i j₀ * (χ j₀ - x j₀)| < |F i j₀| * 2 := by
              have hxj₀ : -1 < x j₀ ∧ x j₀ < 1 := mem_signedFloatingCoords_iff.mp hj₀S
              have hdiff_lt : |χ j₀ - x j₀| < 2 := by
                rcases hχ_sign j₀ with h1 | hm1
                · rw [h1, abs_lt]; constructor <;> linarith
                · rw [hm1, abs_lt]; constructor <;> linarith
              rw [abs_mul]
              exact mul_lt_mul_of_pos_left hdiff_lt (abs_pos.mpr hj₀_ne)
            have hle_all : ∀ j ∈ signedFloatingCoords x,
                |F i j * (χ j - x j)| ≤ |F i j| * 2 := by
              intro j _
              have hχ_le : |χ j| ≤ 1 := (hχ_sign.abs_eq_one j).le
              have hx_le : |x j| ≤ 1 := abs_le.mpr ⟨hx.1 j, hx.2 j⟩
              have hdiff_le : |χ j - x j| ≤ 2 :=
                (abs_sub (χ j) (x j)).trans (by linarith)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg (F i j))
            have hsum_lt : (∑ j ∈ signedFloatingCoords x, |F i j * (χ j - x j)|) <
                ∑ j ∈ signedFloatingCoords x, |F i j| * 2 :=
              Finset.sum_lt_sum hle_all ⟨j₀, hj₀S, hj₀_lt⟩
            calc
              |(F *ᵥ (χ - x)) i|
                = |∑ j ∈ signedFloatingCoords x, F i j * (χ j - x j)| := by rw [hsub_S]
              _ ≤ ∑ j ∈ signedFloatingCoords x, |F i j * (χ j - x j)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ < ∑ j ∈ signedFloatingCoords x, |F i j| * 2 := hsum_lt
              _ = 2 * ∑ j ∈ signedFloatingCoords x, |F i j| := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ 2
              _ ≤ 2 * d := mul_le_mul_of_nonneg_left hrow_le zero_le_two
      · have hsign : IsSignVector x :=
          isSignVector_of_signedFloatingCoords_eq_empty hx
            (Finset.not_nonempty_iff_eq_empty.mp hxS)
        rw [beckFialaRound_of_isSignVector F d hsign, sub_self, Matrix.mulVec_zero,
          Pi.zero_apply, abs_zero]
        linarith
  exact hmain (signedFloatingCoords z).card z rfl hz

/-- **Beck--Fiala linear-algebraic rounding theorem**: for any matrix
$F \in \mathbb{R}^{m \times q}$ with column $\ell_1$-norms at most $d \ge 0$ and any
$z \in [-1, 1]^q$, $\lVert F (\mathrm{beckFialaRound}(F, d, z) - z) \rVert_\infty \le 2d$. -/
theorem beckFialaRound_norm_mulVec_sub_le (F : Matrix m q ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hF : ∀ j : q, ∑ i : m, |F i j| ≤ d) {z : q → ℝ} (hz : z ∈ Set.Icc (-1 : q → ℝ) 1) :
    ‖F *ᵥ (beckFialaRound F d z - z)‖ ≤ 2 * d := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hF0 : F = 0 := by
      ext i j
      have hsum : ∑ i' : m, |F i' j| ≤ 0 := hF j
      have hzero : ∀ i' ∈ (Finset.univ : Finset m), |F i' j| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ abs_nonneg (F i' j)).mp
          (le_antisymm hsum (Finset.sum_nonneg fun i' _ ↦ abs_nonneg (F i' j)))
      exact abs_eq_zero.mp (hzero i (Finset.mem_univ i))
    simp [hF0]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact (beckFialaRound_abs_mulVec_sub_lt F hd_pos hF hz i).le

/-- Existence form of the **Beck--Fiala rounding theorem**: for any $F \in \mathbb{R}^{m \times q}$
with column $\ell_1$-norms at most $d \ge 0$ and any $z \in [-1, 1]^q$, there exists a hypercube
sign vector $\chi \in \{-1, 1\}^q$ with $\lVert F (\chi - z) \rVert_\infty \le 2d$. -/
theorem exists_isSignVector_norm_mulVec_sub_le_two_mul (F : Matrix m q ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hF : ∀ j : q, ∑ i : m, |F i j| ≤ d) {z : q → ℝ} (hz : z ∈ Set.Icc (-1 : q → ℝ) 1) :
    ∃ χ : q → ℝ, IsSignVector χ ∧ ‖F *ᵥ (χ - z)‖ ≤ 2 * d :=
  ⟨beckFialaRound F d z, beckFialaRound_isSignVector F d z,
    beckFialaRound_norm_mulVec_sub_le F hd hF hz⟩

/-- **Zero-target Beck--Fiala discrepancy theorem**: for any $F \in \mathbb{R}^{m \times q}$ with
column $\ell_1$-norms at most $d \ge 0$, there exists a hypercube sign vector $\chi \in \{-1, 1\}^q$
with $\lVert F \chi \rVert_\infty \le 2d$. -/
theorem exists_isSignVector_norm_mulVec_le_two_mul (F : Matrix m q ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hF : ∀ j : q, ∑ i : m, |F i j| ≤ d) :
    ∃ χ : q → ℝ, IsSignVector χ ∧ ‖F *ᵥ χ‖ ≤ 2 * d := by
  have hz0 : (0 : q → ℝ) ∈ Set.Icc (-1 : q → ℝ) 1 := ⟨fun _ ↦ by norm_num, fun _ ↦ zero_le_one⟩
  simpa only [sub_zero] using exists_isSignVector_norm_mulVec_sub_le_two_mul F hd hF hz0

end RoundAPI

end RoundingIteration

/-! ### Section 4: Applications to $\ell_1$-Vector Balancing, Set Systems, and Witnesses -/

section ApplicationsAndWitnesses

/-- Unconditional Beck--Fiala discrepancy bound $2$ for any sequence in `TauCeti.l1Ball ι` over
an arbitrary finite coordinate type `[Fintype ι]`. -/
theorem IsBeckFialaSeq.hasDiscrepancyAtMost_two {n : ℕ} {ι : Type*} [Fintype ι]
    {v : Fin n → ι → ℝ} (hv : IsBeckFialaSeq v) : HasDiscrepancyAtMost v 2 := by
  let F : Matrix ι (Fin n) ℝ := Matrix.of fun i j ↦ v j i
  have hF : ∀ j : Fin n, ∑ i : ι, |F i j| ≤ 1 := fun j ↦
    (TauCeti.mem_l1Ball ι (v j)).mp (hv j)
  obtain ⟨χ, hχ, hnorm⟩ := exists_isSignVector_norm_mulVec_le_two_mul F zero_le_one hF
  refine hasDiscrepancyAtMost_iff.mpr ⟨χ, hχ, fun i ↦ ?_⟩
  have hi : ‖(F *ᵥ χ) i‖ ≤ 2 * 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).mp hnorm i
  rw [Real.norm_eq_abs, mul_one] at hi
  simpa only [Matrix.mulVec, dotProduct, F, Matrix.of_apply, mul_comm] using hi

/-- **Classical Beck--Fiala theorem on `TauCeti.l1Ball`**: $C = 2$ is an unconditional
`IsBeckFialaBound` for every horizon $n \in \mathbb{N}$ and dimension $m \in \mathbb{N}$. -/
theorem isBeckFialaBound_two (n m : ℕ) : IsBeckFialaBound n m 2 :=
  fun _ hv ↦ hv.hasDiscrepancyAtMost_two

/-- **Beck--Fiala degree-bounded set-system discrepancy ($2d$ bound)**: if $\mathcal{A}$ is a
finite family of finite subsets of a finite ground type $q$ in which every element $j \in q$ belongs
to at most $d$ sets of $\mathcal{A}$, then $\mathrm{disc}(\mathcal{A}) \le 2d$. -/
theorem hasSetDiscrepancyAtMost_two_mul_of_degree_le {q : Type*} [DecidableEq q]
    (𝒜 : Finset (Finset q)) {d : ℕ}
    (hdeg : ∀ j : q, (𝒜.filter fun A ↦ j ∈ A).card ≤ d) :
    HasSetDiscrepancyAtMost (𝒜 : Set (Finset q)) (2 * (d : ℝ)) := by
  let U : Finset q := 𝒜.biUnion id
  let F : Matrix 𝒜 U ℝ := Matrix.of fun A j ↦ if j.val ∈ A.val then 1 else 0
  have hF : ∀ j : U, ∑ A : 𝒜, |F A j| ≤ (d : ℝ) := by
    intro j
    have hsum : (∑ A : 𝒜, |F A j|) = ((𝒜.filter fun A ↦ j.val ∈ A).card : ℝ) := by
      dsimp only [F, Matrix.of_apply]
      rw [Finset.sum_coe_sort 𝒜 (fun A ↦ |if j.val ∈ A then (1 : ℝ) else 0|)]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      split_ifs <;> simp
    rw [hsum]
    exact_mod_cast hdeg j.val
  obtain ⟨χ₀, hχ₀, hnorm⟩ := exists_isSignVector_norm_mulVec_le_two_mul F (Nat.cast_nonneg d) hF
  let χ : q → ℝ := fun x ↦ if hx : x ∈ U then χ₀ ⟨x, hx⟩ else 1
  have hχ : IsSignVector χ := fun x ↦ by
    dsimp only [χ]; split_ifs with hx
    · exact hχ₀ ⟨x, hx⟩
    · exact Or.inl rfl
  refine hasSetDiscrepancyAtMost_iff.mpr ⟨χ, hχ, fun A hA ↦ ?_⟩
  have hA_bound := (pi_norm_le_iff_of_nonneg (by positivity)).mp hnorm ⟨A, hA⟩
  rw [Real.norm_eq_abs] at hA_bound
  have hsum_eq : (F *ᵥ χ₀) ⟨A, hA⟩ = ∑ x ∈ A, χ x := by
    simp only [Matrix.mulVec, dotProduct, F, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hU : ∀ x ∈ A, x ∈ U := fun x hx ↦ Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ ↦ i.val) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, hU x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
      fun i _ ↦ by simp [χ, i.property]
  exact hsum_eq ▸ hA_bound

/-- **Sharp Beck--Fiala set-system discrepancy ($2d - 1$ bound for $d \ge 1$)**: if every element
$j \in q$ belongs to at most $d \ge 1$ sets of $\mathcal{A}$, then
$\mathrm{disc}(\mathcal{A}) \le 2d - 1$. -/
theorem hasSetDiscrepancyAtMost_two_mul_sub_one_of_degree_le {q : Type*} [DecidableEq q]
    (𝒜 : Finset (Finset q)) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ j : q, (𝒜.filter fun A ↦ j ∈ A).card ≤ d) :
    HasSetDiscrepancyAtMost (𝒜 : Set (Finset q)) (2 * (d : ℝ) - 1) := by
  let U : Finset q := 𝒜.biUnion id
  let F : Matrix 𝒜 U ℝ := Matrix.of fun A j ↦ if j.val ∈ A.val then 1 else 0
  have hF : ∀ j : U, ∑ A : 𝒜, |F A j| ≤ (d : ℝ) := by
    intro j
    have hsum : (∑ A : 𝒜, |F A j|) = ((𝒜.filter fun A ↦ j.val ∈ A).card : ℝ) := by
      dsimp only [F, Matrix.of_apply]
      rw [Finset.sum_coe_sort 𝒜 (fun A ↦ |if j.val ∈ A then (1 : ℝ) else 0|)]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      split_ifs <;> simp
    rw [hsum]
    exact_mod_cast hdeg j.val
  let z0 : U → ℝ := 0
  have hz0 : z0 ∈ Set.Icc (-1 : U → ℝ) 1 := ⟨fun _ ↦ by norm_num, fun _ ↦ zero_le_one⟩
  let χ₀ := beckFialaRound F (d : ℝ) z0
  have hχ₀ : IsSignVector χ₀ := beckFialaRound_isSignVector F (d : ℝ) z0
  let χ : q → ℝ := fun x ↦ if hx : x ∈ U then χ₀ ⟨x, hx⟩ else 1
  have hχ : IsSignVector χ := fun x ↦ by
    dsimp only [χ]; split_ifs with hx
    · exact hχ₀ ⟨x, hx⟩
    · exact Or.inl rfl
  refine hasSetDiscrepancyAtMost_iff.mpr ⟨χ, hχ, fun A hA ↦ ?_⟩
  have hlt : |(F *ᵥ (χ₀ - z0)) ⟨A, hA⟩| < 2 * (d : ℝ) :=
    beckFialaRound_abs_mulVec_sub_lt F (by exact_mod_cast hd) hF hz0 ⟨A, hA⟩
  let b : q → ℤ := fun x ↦ if χ x = 1 then 1 else -1
  have hb_real : ∀ x : q, (b x : ℝ) = χ x := fun x ↦ by
    rcases hχ x with h1 | hm1
    · simp [b, h1]
    · norm_num [b, hm1]
  have hsum_eq : (F *ᵥ (χ₀ - z0)) ⟨A, hA⟩ = ((∑ x ∈ A, b x : ℤ) : ℝ) := by
    simp only [z0, sub_zero, Matrix.mulVec, dotProduct, F, Matrix.of_apply, ite_mul, one_mul,
      zero_mul]
    have hU : ∀ x ∈ A, x ∈ U := fun x hx ↦ Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
    rw [← Finset.sum_filter, Int.cast_sum]
    refine Finset.sum_bij (fun i _ ↦ i.val) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, hU x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
      fun i _ ↦ by rw [hb_real i.val]; simp [χ, i.property]
  rw [hsum_eq, ← Int.cast_abs] at hlt
  have hlt_int : |∑ x ∈ A, b x| < 2 * (d : ℤ) := by exact_mod_cast hlt
  have hle_int : |∑ x ∈ A, b x| ≤ 2 * (d : ℤ) - 1 := by omega
  have hcast : (((∑ x ∈ A, b x : ℤ) : ℝ)) = ∑ x ∈ A, χ x := by
    simp [Int.cast_sum, hb_real]
  rw [← hcast, ← Int.cast_abs]
  exact_mod_cast hle_int

/-- Non-vacuity witness on a $2 \times 3$ fractional matrix with nonzero target
$z = (1/2, -1/3, 1/4) \in [-1, 1]^3$ and column $\ell_1$-bound $d = 1$: `beckFialaRound F 1 z`
yields a sign vector $\chi$ in at most $3$ steps satisfying $\lVert F(\chi - z)\rVert_\infty \le 2$.
-/
theorem exists_beckFialaRound_two_by_three_witness :
    let F : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun r c ↦ if r.val = c.val then (1 / 2 : ℝ) else -1 / 4
    let z : Fin 3 → ℝ := ![1 / 2, -1 / 3, 1 / 4]
    IsSignVector (beckFialaRound F 1 z) ∧
      beckFialaSteps F 1 z ≤ 3 ∧
      ‖F *ᵥ (beckFialaRound F 1 z - z)‖ ≤ 2 := by
  intro F z
  have hF : ∀ j : Fin 3, ∑ i : Fin 2, |F i j| ≤ 1 := by
    intro j
    fin_cases j <;> simp [F, Fin.sum_univ_two] <;> norm_num
  have hz : z ∈ Set.Icc (-1 : Fin 3 → ℝ) 1 := by
    constructor <;> intro j <;> fin_cases j <;> simp [z] <;> norm_num
  refine ⟨beckFialaRound_isSignVector F 1 z,
    by simpa using beckFialaRound_steps_le F 1 z, ?_⟩
  simpa using beckFialaRound_norm_mulVec_sub_le F zero_le_one hF hz

/-- Sharpness witness at $d = 1$: for the $1 \times 1$ identity matrix $F = [1]$ (with column
$\ell_1$-norm $1$), no sign vector $\chi : \mathrm{Fin}\,1 \to \mathbb{R}$ achieves
$\lVert F \chi \rVert_\infty < 1$. -/
theorem not_exists_isSignVector_norm_mulVec_lt_one_unit :
    let F : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    ¬ ∃ χ : Fin 1 → ℝ, IsSignVector χ ∧ ‖F *ᵥ χ‖ < 1 := by
  intro F ⟨χ, hχ, hlt⟩
  have h0 : ‖(F *ᵥ χ) 0‖ ≤ ‖F *ᵥ χ‖ := norm_le_pi_norm (F *ᵥ χ) 0
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h0
  simp [F, hχ.abs_eq_one 0] at h0
  linarith

end ApplicationsAndWitnesses

end Discrepancy
