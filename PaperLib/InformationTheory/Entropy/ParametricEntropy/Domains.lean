module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probability Subsimplices, Open Triangles, and Simplex Contraction Operations

This module develops the geometric domains underlying the parametric fundamental equation of
information and $\alpha$-recursive information measures under standard Lean axioms: the open and
closed probability subsimplices $D_n$ and $\overline{D}_n$, the planar open and closed triangles
$D_2$ and $\overline{D}_2$, the open tetrahedron $D_3$, the open probability simplex
$\Gamma^\circ_n$, and the coordinate contraction, binary normalization, and second/third
coordinate-swap operations on $\Gamma^\circ_n$.

## Main definitions

- `PaperLib.InformationTheory.openSubsimplex`, `PaperLib.InformationTheory.closedSubsimplex`.
- `PaperLib.InformationTheory.openTriangle`, `PaperLib.InformationTheory.openTetrahedron`,
  `PaperLib.InformationTheory.closedTriangle`.
- `PaperLib.InformationTheory.openProbSimplex`.
- `PaperLib.InformationTheory.contractFirstTwo`, `PaperLib.InformationTheory.normalizeFirstTwo`,
  `PaperLib.InformationTheory.swapSecondThird`.
- `PaperLib.InformationTheory.openSubsimplexEquivOpenProbSimplex`.

## Main results

- `PaperLib.InformationTheory.openSubsimplex_def`,
  `PaperLib.InformationTheory.mem_openSubsimplex_iff`,
  `PaperLib.InformationTheory.nonempty_openSubsimplex`,
  `PaperLib.InformationTheory.zero_notMem_openSubsimplex`.
- `PaperLib.InformationTheory.closedSubsimplex_def`,
  `PaperLib.InformationTheory.mem_closedSubsimplex_iff`,
  `PaperLib.InformationTheory.openSubsimplex_subset_closedSubsimplex`,
  `PaperLib.InformationTheory.zero_mem_closedSubsimplex`,
  `PaperLib.InformationTheory.nonempty_closedSubsimplex`,
  `PaperLib.InformationTheory.one_notMem_closedSubsimplex`.
- `PaperLib.InformationTheory.openTriangle_def`,
  `PaperLib.InformationTheory.mem_openTriangle_iff`,
  `PaperLib.InformationTheory.swap_mem_openTriangle_iff`,
  `PaperLib.InformationTheory.div_one_sub_fst_mem_Ioo_of_mem_openTriangle`,
  `PaperLib.InformationTheory.div_one_sub_snd_mem_Ioo_of_mem_openTriangle`,
  `PaperLib.InformationTheory.smul_mem_openTriangle_of_mem_openTriangle`,
  `PaperLib.InformationTheory.half_pair_mem_openTriangle`,
  `PaperLib.InformationTheory.one_sub_smul_mem_openTriangle`,
  `PaperLib.InformationTheory.smul_one_sub_mem_openTriangle`,
  `PaperLib.InformationTheory.vecCons_mem_openSubsimplex_two_iff`,
  `PaperLib.InformationTheory.quarter_pair_mem_openTriangle`,
  `PaperLib.InformationTheory.nonempty_openTriangle`,
  `PaperLib.InformationTheory.zero_pair_notMem_openTriangle`.
- `PaperLib.InformationTheory.openTetrahedron_def`,
  `PaperLib.InformationTheory.mem_openTetrahedron_iff`,
  `PaperLib.InformationTheory.swap_first_second_mem_openTetrahedron`,
  `PaperLib.InformationTheory.rotate_mem_openTetrahedron`,
  `PaperLib.InformationTheory.div_one_sub_fst_mem_openTriangle_of_mem_openTetrahedron`,
  `PaperLib.InformationTheory.ray_mem_openTetrahedron`,
  `PaperLib.InformationTheory.half_fst_half_fst_snd_mem_openTetrahedron`,
  `PaperLib.InformationTheory.half_add_half_snd_half_fst_mem_openTetrahedron`,
  `PaperLib.InformationTheory.half_fst_half_snd_half_snd_mem_openTetrahedron`,
  `PaperLib.InformationTheory.vecCons_mem_openSubsimplex_three_iff`,
  `PaperLib.InformationTheory.quarter_triple_mem_openTetrahedron`,
  `PaperLib.InformationTheory.nonempty_openTetrahedron`,
  `PaperLib.InformationTheory.zero_triple_notMem_openTetrahedron`.
- `PaperLib.InformationTheory.closedTriangle_def`,
  `PaperLib.InformationTheory.mem_closedTriangle_iff`,
  `PaperLib.InformationTheory.openTriangle_subset_closedTriangle`,
  `PaperLib.InformationTheory.div_one_sub_fst_mem_Icc_of_mem_closedTriangle`,
  `PaperLib.InformationTheory.vecCons_mem_closedSubsimplex_two_iff`,
  `PaperLib.InformationTheory.zero_pair_mem_closedTriangle`,
  `PaperLib.InformationTheory.one_pair_notMem_closedTriangle`.
- `PaperLib.InformationTheory.openProbSimplex_def`,
  `PaperLib.InformationTheory.mem_openProbSimplex_iff`,
  `PaperLib.InformationTheory.uniform_mem_openProbSimplex`,
  `PaperLib.InformationTheory.nonempty_openProbSimplex`,
  `PaperLib.InformationTheory.zero_notMem_openProbSimplex`,
  `PaperLib.InformationTheory.vecCons_mem_openProbSimplex_two_iff`,
  `PaperLib.InformationTheory.vecCons_mem_openProbSimplex_three_iff`,
  `PaperLib.InformationTheory.openProbSimplex_eq_empty_of_le_one`.
- `PaperLib.InformationTheory.contractFirstTwo_def`,
  `PaperLib.InformationTheory.contractFirstTwo_zero`,
  `PaperLib.InformationTheory.contractFirstTwo_succ`,
  `PaperLib.InformationTheory.contractFirstTwo_vecCons_three`,
  `PaperLib.InformationTheory.sum_fin_succ_succ`,
  `PaperLib.InformationTheory.sum_contractFirstTwo`,
  `PaperLib.InformationTheory.contractFirstTwo_mem_openProbSimplex`.
- `PaperLib.InformationTheory.normalizeFirstTwo_def`,
  `PaperLib.InformationTheory.normalizeFirstTwo_zero`,
  `PaperLib.InformationTheory.normalizeFirstTwo_one`,
  `PaperLib.InformationTheory.normalizeFirstTwo_vecCons_three`,
  `PaperLib.InformationTheory.normalizeFirstTwo_mem_openProbSimplex`.
- `PaperLib.InformationTheory.swapSecondThird_def`,
  `PaperLib.InformationTheory.swapSecondThird_zero`,
  `PaperLib.InformationTheory.swapSecondThird_one`,
  `PaperLib.InformationTheory.swapSecondThird_two`,
  `PaperLib.InformationTheory.swapSecondThird_vecCons_three`,
  `PaperLib.InformationTheory.swapSecondThird_swapSecondThird`,
  `PaperLib.InformationTheory.swapSecondThird_mem_openProbSimplex`,
  `PaperLib.InformationTheory.comp_equiv_mem_openProbSimplex`,
  `PaperLib.InformationTheory.swap_mem_openProbSimplex_two`,
  `PaperLib.InformationTheory.openSubsimplexEquivOpenProbSimplex_apply_castSucc`,
  `PaperLib.InformationTheory.openSubsimplexEquivOpenProbSimplex_apply_last`,
  `PaperLib.InformationTheory.openSubsimplexEquivOpenProbSimplex_symm_apply`.

## References

- J. Aczél and Z. Daróczy, *On Measures of Information and their Characterizations*, Academic
  Press, 1975. `doi:10.1016/s0076-5392(08)x6157-0`
- Z. Daróczy, *Generalized information functions*, Information and Control (1970).
  `doi:10.1016/s0019-9958(70)80040-7`
- J. Havrda and F. Charvát, *Quantification method of classification processes. Concept of
  structural a-entropy*, Kybernetika (1967). `Zbl 0178.22401`
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, Wiley-Interscience, 2006.
  `ISBN 978-0-471-24195-9`
* Eszter Gselmann, *Hyperstability of a functional equation*, arXiv:1307.0631 (2013) (source
  licensed under CC BY 3.0).
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.InformationTheory

section Subsimplices

/-- The open $n$-dimensional probability subsimplex
$D_n = \{p \in \mathbb{R}^n \mid p_i \in (0, 1) \text{ for all } i,\; \sum_i p_i \in (0, 1)\}$. -/
def openSubsimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional unfolding of `openSubsimplex`. -/
lemma openSubsimplex_def (n : ℕ) :
    openSubsimplex n = {p | (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i ∈ Set.Ioo (0 : ℝ) 1} := by
  rfl

/-- Membership characterization for `openSubsimplex n`. -/
@[grind =]
lemma mem_openSubsimplex_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ openSubsimplex n ↔ (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i ∈ Set.Ioo (0 : ℝ) 1 := by
  rfl

/-- For every $n > 0$, the open subsimplex $D_n$ is nonempty (witnessed by the constant tuple
$p_i = (n + 1)^{-1}$). -/
theorem nonempty_openSubsimplex {n : ℕ} (hn : 0 < n) : (openSubsimplex n).Nonempty := by
  refine ⟨fun _ ↦ ((n : ℝ) + 1)⁻¹, ?_, ?_⟩
  · intro _
    have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    exact ⟨inv_pos.2 hpos, inv_lt_one_of_one_lt₀ hn1⟩
  · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine ⟨mul_pos hnpos (inv_pos.2 hpos), ?_⟩
    rw [← div_eq_mul_inv, div_lt_one hpos]
    linarith

/-- The zero tuple does not belong to `openSubsimplex n` for any $n \in \mathbb{N}$. -/
theorem zero_notMem_openSubsimplex (n : ℕ) : (0 : Fin n → ℝ) ∉ openSubsimplex n := by
  simp [mem_openSubsimplex_iff]

/-- The half-closed $n$-dimensional probability subsimplex
$\overline{D}_n = \{p \in \mathbb{R}^n \mid p_i \in [0, 1) \text{ for all } i,\;
\sum_i p_i \le 1\}$. -/
def closedSubsimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, p i ∈ Set.Ico (0 : ℝ) 1) ∧ ∑ i, p i ≤ 1}

/-- Definitional unfolding of `closedSubsimplex`. -/
lemma closedSubsimplex_def (n : ℕ) :
    closedSubsimplex n = {p | (∀ i, p i ∈ Set.Ico (0 : ℝ) 1) ∧ ∑ i, p i ≤ 1} := by
  rfl

/-- Membership characterization for `closedSubsimplex n`. -/
@[grind =]
lemma mem_closedSubsimplex_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ closedSubsimplex n ↔ (∀ i, p i ∈ Set.Ico (0 : ℝ) 1) ∧ ∑ i, p i ≤ 1 := by
  rfl

/-- The open subsimplex $D_n$ is contained in $\overline{D}_n$. -/
theorem openSubsimplex_subset_closedSubsimplex (n : ℕ) :
    openSubsimplex n ⊆ closedSubsimplex n := by
  intro _ ⟨h1, h2⟩
  exact ⟨fun i ↦ ⟨(h1 i).1.le, (h1 i).2⟩, h2.2.le⟩

/-- The zero tuple belongs to `closedSubsimplex n` for every $n \in \mathbb{N}$. -/
theorem zero_mem_closedSubsimplex (n : ℕ) : (0 : Fin n → ℝ) ∈ closedSubsimplex n := by
  simp [mem_closedSubsimplex_iff]

/-- The subsimplex $\overline{D}_n$ is nonempty for every $n \in \mathbb{N}$. -/
theorem nonempty_closedSubsimplex (n : ℕ) : (closedSubsimplex n).Nonempty := by
  exact ⟨0, zero_mem_closedSubsimplex n⟩

/-- For $n > 0$, the all-ones tuple does not belong to `closedSubsimplex n`. -/
theorem one_notMem_closedSubsimplex {n : ℕ} (hn : 0 < n) :
    (fun _ : Fin n ↦ (1 : ℝ)) ∉ closedSubsimplex n := by
  intro h
  exact lt_irrefl (1 : ℝ) (h.1 ⟨0, hn⟩).2

end Subsimplices

section OpenTriangle

/-- The open planar triangle $D_2 = \{(x, y) \in \mathbb{R}^2 \mid x > 0,\; y > 0,\; x + y < 1\}$.
-/
def openTriangle : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

/-- Definitional unfolding of `openTriangle`. -/
lemma openTriangle_def :
    openTriangle = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by
  rfl

/-- Membership characterization for `openTriangle`. -/
@[grind =]
lemma mem_openTriangle_iff {p : ℝ × ℝ} :
    p ∈ openTriangle ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 := by
  rfl

/-- The first coordinate of a point in `openTriangle` is positive. -/
lemma fst_pos_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : 0 < x := by
  exact h.1

/-- The second coordinate of a point in `openTriangle` is positive. -/
lemma snd_pos_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : 0 < y := by
  exact h.2.1

/-- The coordinate sum of a point in `openTriangle` is strictly less than $1$. -/
lemma add_lt_one_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : x + y < 1 := by
  exact h.2.2

/-- The first coordinate of a point in `openTriangle` is strictly less than $1$. -/
lemma fst_lt_one_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : x < 1 := by
  linarith [h.1, h.2.1, h.2.2]

/-- The second coordinate of a point in `openTriangle` is strictly less than $1$. -/
lemma snd_lt_one_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : y < 1 := by
  linarith [h.1, h.2.1, h.2.2]

/-- The coordinate sum of a point in `openTriangle` is positive. -/
lemma add_pos_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : 0 < x + y := by
  linarith [h.1, h.2.1]

/-- The first coordinate of a point in `openTriangle` lies in $(0, 1)$. -/
lemma fst_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    x ∈ Set.Ioo (0 : ℝ) 1 := by
  exact ⟨h.1, fst_lt_one_of_mem_openTriangle h⟩

/-- The second coordinate of a point in `openTriangle` lies in $(0, 1)$. -/
lemma snd_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    y ∈ Set.Ioo (0 : ℝ) 1 := by
  exact ⟨h.2.1, snd_lt_one_of_mem_openTriangle h⟩

/-- The coordinate sum of a point in `openTriangle` lies in $(0, 1)$. -/
lemma add_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    x + y ∈ Set.Ioo (0 : ℝ) 1 := by
  exact ⟨add_pos_of_mem_openTriangle h, h.2.2⟩

/-- For $(x, y) \in D_2$, $1 - x > 0$. -/
lemma one_sub_fst_pos_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : 0 < 1 - x := by
  linarith [fst_lt_one_of_mem_openTriangle h]

/-- For $(x, y) \in D_2$, $1 - y > 0$. -/
lemma one_sub_snd_pos_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : 0 < 1 - y := by
  linarith [snd_lt_one_of_mem_openTriangle h]

/-- For $(x, y) \in D_2$, $1 - x \ne 0$. -/
lemma one_sub_fst_ne_zero_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    1 - x ≠ 0 := by
  exact (one_sub_fst_pos_of_mem_openTriangle h).ne'

/-- For $(x, y) \in D_2$, $1 - y \ne 0$. -/
lemma one_sub_snd_ne_zero_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    1 - y ≠ 0 := by
  exact (one_sub_snd_pos_of_mem_openTriangle h).ne'

/-- For $(x, y) \in D_2$, the conditional ratio $y / (1 - x)$ is positive. -/
lemma div_one_sub_fst_pos_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    0 < y / (1 - x) := by
  exact div_pos h.2.1 (one_sub_fst_pos_of_mem_openTriangle h)

/-- For $(x, y) \in D_2$, the conditional ratio $y / (1 - x)$ is strictly less than $1$. -/
lemma div_one_sub_fst_lt_one_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    y / (1 - x) < 1 := by
  rw [div_lt_one (one_sub_fst_pos_of_mem_openTriangle h)]
  linarith [h.2.2]

/-- For $(x, y) \in D_2$, the conditional ratio $y / (1 - x)$ lies in $(0, 1)$. -/
theorem div_one_sub_fst_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    y / (1 - x) ∈ Set.Ioo (0 : ℝ) 1 := by
  exact ⟨div_one_sub_fst_pos_of_mem_openTriangle h, div_one_sub_fst_lt_one_of_mem_openTriangle h⟩

/-- The open triangle $D_2$ is closed under swapping coordinates. -/
lemma swap_mem_openTriangle_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    (y, x) ∈ openTriangle := by
  exact ⟨h.2.1, h.1, by linarith [h.2.2]⟩

/-- Coordinate swap preserves membership in `openTriangle`. -/
theorem swap_mem_openTriangle_iff {x y : ℝ} : (y, x) ∈ openTriangle ↔ (x, y) ∈ openTriangle := by
  exact ⟨swap_mem_openTriangle_of_mem_openTriangle, swap_mem_openTriangle_of_mem_openTriangle⟩

/-- For $(x, y) \in D_2$, the symmetric conditional ratio $x / (1 - y)$ lies in $(0, 1)$. -/
theorem div_one_sub_snd_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    x / (1 - y) ∈ Set.Ioo (0 : ℝ) 1 := by
  exact div_one_sub_fst_mem_Ioo_of_mem_openTriangle (swap_mem_openTriangle_of_mem_openTriangle h)

/-- Scaling a point $(x, y) \in D_2$ by $t \in (0, 1)$ stays inside $D_2$. -/
theorem smul_mem_openTriangle_of_mem_openTriangle {t x y : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (h : (x, y) ∈ openTriangle) : (t * x, t * y) ∈ openTriangle := by
  refine ⟨mul_pos ht.1 h.1, mul_pos ht.1 h.2.1, ?_⟩
  have hmul : t * (x + y) < t * 1 := mul_lt_mul_of_pos_left h.2.2 ht.1
  linarith [ht.2]

/-- For every $x \in (0, 1)$, the midpoint pair $(x / 2, (1 - x) / 2)$ lies in $D_2$. -/
theorem half_pair_mem_openTriangle {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (x / 2, (1 - x) / 2) ∈ openTriangle := by
  refine ⟨by linarith [hx.1], by linarith [hx.2], by linarith⟩

/-- For $s, u \in (0, 1)$, the pair $(1 - s, s u)$ lies in $D_2$. -/
theorem one_sub_smul_mem_openTriangle {s u : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : (1 - s, s * u) ∈ openTriangle := by
  refine ⟨by linarith [hs.2], mul_pos hs.1 hu.1, ?_⟩
  have hsu : s * u < s * 1 := mul_lt_mul_of_pos_left hu.2 hs.1
  linarith

/-- For $s, u \in (0, 1)$, the split pair $(s u, s (1 - u))$ lies in $D_2$. -/
theorem smul_one_sub_mem_openTriangle {s u : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : (s * u, s * (1 - u)) ∈ openTriangle := by
  refine ⟨mul_pos hs.1 hu.1, mul_pos hs.1 (by linarith [hu.2]), ?_⟩
  have hsum : s * u + s * (1 - u) = s := by ring
  linarith [hs.2]

/-- Two-element vector notation embeds `openTriangle` into `openSubsimplex 2`. -/
theorem vecCons_mem_openSubsimplex_two_iff {x y : ℝ} :
    ![x, y] ∈ openSubsimplex 2 ↔ (x, y) ∈ openTriangle := by
  rw [mem_openSubsimplex_iff, mem_openTriangle_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo]
  constructor
  · intro ⟨hi, hsum⟩
    have h0 := hi 0
    have h1 := hi 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨h0.1, h1.1, hsum.2⟩
  · intro ⟨hx, hy, hxy⟩
    refine ⟨fun i ↦ ?_, by linarith, hxy⟩
    fin_cases i
    · exact ⟨hx, by change x < 1; linarith⟩
    · exact ⟨hy, by change y < 1; linarith⟩

/-- The concrete point $(1/4, 1/4)$ belongs to `openTriangle`. -/
theorem quarter_pair_mem_openTriangle : ((1 : ℝ) / 4, (1 : ℝ) / 4) ∈ openTriangle := by
  norm_num [openTriangle_def]

/-- The open triangle $D_2$ is nonempty. -/
theorem nonempty_openTriangle : openTriangle.Nonempty := by
  exact ⟨((1 : ℝ) / 4, (1 : ℝ) / 4), quarter_pair_mem_openTriangle⟩

/-- The origin $(0, 0)$ does not belong to `openTriangle`. -/
theorem zero_pair_notMem_openTriangle : ((0 : ℝ), (0 : ℝ)) ∉ openTriangle := by
  simp [mem_openTriangle_iff]

end OpenTriangle

section OpenTetrahedron

/-- The open $3$-dimensional subsimplex (tetrahedron)
$D_3 = \{(x, y, z) \in \mathbb{R}^3 \mid x > 0,\; y > 0,\; z > 0,\; x + y + z < 1\}$. -/
def openTetrahedron : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 1}

/-- Definitional unfolding of `openTetrahedron`. -/
lemma openTetrahedron_def :
    openTetrahedron = {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 1} :=
  by rfl

/-- Membership characterization for `openTetrahedron`. -/
@[grind =]
lemma mem_openTetrahedron_iff {p : ℝ × ℝ × ℝ} :
    p ∈ openTetrahedron ↔ 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 1 := by
  rfl

/-- Swapping the first two coordinates preserves membership in `openTetrahedron`. -/
theorem swap_first_second_mem_openTetrahedron {x y z : ℝ} (h : (x, y, z) ∈ openTetrahedron) :
    (y, x, z) ∈ openTetrahedron := by
  exact ⟨h.2.1, h.1, h.2.2.1, by linarith [h.2.2.2]⟩

/-- Cyclically rotating coordinates $(x, y, z) \mapsto (y, z, x)$ preserves `openTetrahedron`. -/
theorem rotate_mem_openTetrahedron {x y z : ℝ} (h : (x, y, z) ∈ openTetrahedron) :
    (y, z, x) ∈ openTetrahedron := by
  exact ⟨h.2.1, h.2.2.1, h.1, by linarith [h.2.2.2]⟩

/-- Projecting $(x, y, z) \in D_3$ onto its first two coordinates yields $(x, y) \in D_2$. -/
lemma fst_snd_mem_openTriangle_of_mem_openTetrahedron {x y z : ℝ}
    (h : (x, y, z) ∈ openTetrahedron) : (x, y) ∈ openTriangle := by
  exact ⟨h.1, h.2.1, by linarith [h.2.2.1, h.2.2.2]⟩

/-- Projecting $(x, y, z) \in D_3$ onto its last two coordinates yields $(y, z) \in D_2$. -/
lemma snd_thd_mem_openTriangle_of_mem_openTetrahedron {x y z : ℝ}
    (h : (x, y, z) ∈ openTetrahedron) : (y, z) ∈ openTriangle := by
  exact ⟨h.2.1, h.2.2.1, by linarith [h.1, h.2.2.2]⟩

/-- Contracting the first two coordinates of $(x, y, z) \in D_3$ gives $(x + y, z) \in D_2$. -/
lemma add_fst_snd_mem_openTriangle_of_mem_openTetrahedron {x y z : ℝ}
    (h : (x, y, z) ∈ openTetrahedron) : (x + y, z) ∈ openTriangle := by
  exact ⟨by linarith [h.1, h.2.1], h.2.2.1, h.2.2.2⟩

/-- Contracting the last two coordinates of $(x, y, z) \in D_3$ gives $(x, y + z) \in D_2$. -/
lemma fst_add_snd_mem_openTriangle_of_mem_openTetrahedron {x y z : ℝ}
    (h : (x, y, z) ∈ openTetrahedron) : (x, y + z) ∈ openTriangle := by
  exact ⟨h.1, by linarith [h.2.1, h.2.2.1], by linarith [h.2.2.2]⟩

/-- Conditioning $(x, y, z) \in D_3$ on the complement of $x$ yields
$(y / (1 - x), z / (1 - x)) \in D_2$. -/
theorem div_one_sub_fst_mem_openTriangle_of_mem_openTetrahedron {x y z : ℝ}
    (h : (x, y, z) ∈ openTetrahedron) : (y / (1 - x), z / (1 - x)) ∈ openTriangle := by
  have hx1 : 0 < 1 - x := by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
  refine ⟨div_pos h.2.1 hx1, div_pos h.2.2.1 hx1, ?_⟩
  rw [← add_div, div_lt_one hx1]
  linarith [h.2.2.2]

/-- For $t \in (0, 1)$ and $(u, v) \in D_2$, the ray point $(1 - t, t u, t v)$ belongs to $D_3$. -/
theorem ray_mem_openTetrahedron {t u v : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (huv : (u, v) ∈ openTriangle) : (1 - t, t * u, t * v) ∈ openTetrahedron := by
  refine ⟨by linarith [ht.2], mul_pos ht.1 huv.1, mul_pos ht.1 huv.2.1, ?_⟩
  have hmul : t * (u + v) < t * 1 := mul_lt_mul_of_pos_left huv.2.2 ht.1
  linarith

/-- For $(x, y) \in D_2$, the midpoint triple $(x / 2, x / 2, y)$ belongs to $D_3$. -/
theorem half_fst_half_fst_snd_mem_openTetrahedron {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    (x / 2, x / 2, y) ∈ openTetrahedron := by
  rw [mem_openTetrahedron_iff]
  exact ⟨by linarith [h.1], by linarith [h.1], h.2.1, by linarith [h.2.2]⟩

/-- For $(x, y) \in D_2$, the midpoint triple $((x + y) / 2, y / 2, x / 2)$ belongs to $D_3$. -/
theorem half_add_half_snd_half_fst_mem_openTetrahedron {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    ((x + y) / 2, y / 2, x / 2) ∈ openTetrahedron := by
  rw [mem_openTetrahedron_iff]
  exact ⟨by linarith [h.1, h.2.1], by linarith [h.2.1], by linarith [h.1], by linarith [h.2.2]⟩

/-- For $(x, y) \in D_2$, the midpoint triple $(x / 2, y / 2, y / 2)$ belongs to $D_3$. -/
theorem half_fst_half_snd_half_snd_mem_openTetrahedron {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    (x / 2, y / 2, y / 2) ∈ openTetrahedron := by
  rw [mem_openTetrahedron_iff]
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.1], by linarith [h.1, h.2.2]⟩

/-- Three-element vector notation embeds `openTetrahedron` into `openSubsimplex 3`. -/
theorem vecCons_mem_openSubsimplex_three_iff {x y z : ℝ} :
    ![x, y, z] ∈ openSubsimplex 3 ↔ (x, y, z) ∈ openTetrahedron := by
  rw [mem_openSubsimplex_iff, mem_openTetrahedron_iff, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Set.mem_Ioo]
  constructor
  · intro ⟨hi, hsum⟩
    have h0 := hi 0
    have h1 := hi 1
    have h2 := hi 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    exact ⟨h0.1, h1.1, h2.1, hsum.2⟩
  · intro ⟨hx, hy, hz, hxyz⟩
    refine ⟨fun i ↦ ?_, by linarith, hxyz⟩
    fin_cases i
    · exact ⟨hx, by change x < 1; linarith⟩
    · exact ⟨hy, by change y < 1; linarith⟩
    · exact ⟨hz, by change z < 1; linarith⟩

/-- The concrete point $(1/4, 1/4, 1/4)$ belongs to `openTetrahedron`. -/
theorem quarter_triple_mem_openTetrahedron :
    ((1 : ℝ) / 4, (1 : ℝ) / 4, (1 : ℝ) / 4) ∈ openTetrahedron := by
  norm_num [openTetrahedron_def]

/-- The open tetrahedron $D_3$ is nonempty. -/
theorem nonempty_openTetrahedron : openTetrahedron.Nonempty := by
  exact ⟨((1 : ℝ) / 4, (1 : ℝ) / 4, (1 : ℝ) / 4), quarter_triple_mem_openTetrahedron⟩

/-- The origin $(0, 0, 0)$ does not belong to `openTetrahedron`. -/
theorem zero_triple_notMem_openTetrahedron : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ openTetrahedron := by
  simp [mem_openTetrahedron_iff]

end OpenTetrahedron

section ClosedTriangle

/-- The half-closed planar triangle
$\overline{D}_2 = \{(x, y) \in \mathbb{R}^2 \mid x, y \in [0, 1),\; x + y \le 1\}$. -/
def closedTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧ p.1 + p.2 ≤ 1}

/-- Definitional unfolding of `closedTriangle`. -/
lemma closedTriangle_def :
    closedTriangle = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧ p.1 + p.2 ≤ 1} := by
  rfl

/-- Membership characterization for `closedTriangle`. -/
@[grind =]
lemma mem_closedTriangle_iff {p : ℝ × ℝ} :
    p ∈ closedTriangle ↔ 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧ p.1 + p.2 ≤ 1 := by
  rfl

/-- The open triangle $D_2$ is contained in $\overline{D}_2$. -/
theorem openTriangle_subset_closedTriangle : openTriangle ⊆ closedTriangle := by
  intro _ h
  exact ⟨h.1.le, by linarith [h.2.1, h.2.2], h.2.1.le, by linarith [h.1, h.2.2], h.2.2.le⟩

/-- Swapping coordinates preserves membership in `closedTriangle`. -/
lemma swap_mem_closedTriangle_of_mem_closedTriangle {x y : ℝ} (h : (x, y) ∈ closedTriangle) :
    (y, x) ∈ closedTriangle := by
  exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, by linarith [h.2.2.2.2]⟩

/-- For every $x \in [0, 1)$, the boundary point $(x, 0)$ belongs to $\overline{D}_2$. -/
lemma mk_zero_mem_closedTriangle {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (x, 0) ∈ closedTriangle := by
  exact ⟨hx.1, hx.2, le_rfl, zero_lt_one, by linarith [hx.2]⟩

/-- For every $x \in (0, 1)$, the diagonal boundary point $(x, 1 - x)$ belongs to
$\overline{D}_2$. -/
lemma mk_one_sub_mem_closedTriangle {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (x, 1 - x) ∈ closedTriangle := by
  exact ⟨hx.1.le, hx.2, by linarith [hx.2], by linarith [hx.1], by linarith⟩

/-- For $(x, y) \in \overline{D}_2$, $1 - x > 0$. -/
lemma one_sub_fst_pos_of_mem_closedTriangle {x y : ℝ} (h : (x, y) ∈ closedTriangle) :
    0 < 1 - x := by
  linarith [h.2.1]

/-- For $(x, y) \in \overline{D}_2$, $1 - y > 0$. -/
lemma one_sub_snd_pos_of_mem_closedTriangle {x y : ℝ} (h : (x, y) ∈ closedTriangle) :
    0 < 1 - y := by
  linarith [h.2.2.2.1]

/-- For $(x, y) \in \overline{D}_2$, the ratio $y / (1 - x)$ lies in the closed unit interval
$[0, 1]$. -/
theorem div_one_sub_fst_mem_Icc_of_mem_closedTriangle {x y : ℝ} (h : (x, y) ∈ closedTriangle) :
    y / (1 - x) ∈ Set.Icc (0 : ℝ) 1 := by
  have hx1 : 0 < 1 - x := one_sub_fst_pos_of_mem_closedTriangle h
  refine ⟨div_nonneg h.2.2.1 hx1.le, ?_⟩
  rw [div_le_one hx1]
  linarith [h.2.2.2.2]

/-- Two-element vector notation embeds `closedTriangle` into `closedSubsimplex 2`. -/
theorem vecCons_mem_closedSubsimplex_two_iff {x y : ℝ} :
    ![x, y] ∈ closedSubsimplex 2 ↔ (x, y) ∈ closedTriangle := by
  rw [mem_closedSubsimplex_iff, mem_closedTriangle_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ico]
  constructor
  · intro ⟨hi, hsum⟩
    have h0 := hi 0
    have h1 := hi 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨h0.1, h0.2, h1.1, h1.2, hsum⟩
  · intro ⟨hx0, hx1, hy0, hy1, hxy⟩
    refine ⟨fun i ↦ ?_, hxy⟩
    fin_cases i
    · exact ⟨hx0, hx1⟩
    · exact ⟨hy0, hy1⟩

/-- The origin $(0, 0)$ belongs to `closedTriangle`. -/
theorem zero_pair_mem_closedTriangle : ((0 : ℝ), (0 : ℝ)) ∈ closedTriangle := by
  norm_num [closedTriangle_def]

/-- The point $(1, 1)$ does not belong to `closedTriangle`. -/
theorem one_pair_notMem_closedTriangle : ((1 : ℝ), (1 : ℝ)) ∉ closedTriangle := by
  simp [mem_closedTriangle_iff]

end ClosedTriangle

section OpenProbSimplex

/-- The open $n$-outcome probability simplex
$\Gamma^\circ_n = \{p \in \mathbb{R}^n \mid p_i \in (0, 1) \text{ for all } i,\;
\sum_i p_i = 1\}$. -/
def openProbSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i = 1}

/-- Definitional unfolding of `openProbSimplex`. -/
lemma openProbSimplex_def (n : ℕ) :
    openProbSimplex n = {p | (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i = 1} := by
  rfl

/-- Membership characterization for `openProbSimplex n`. -/
@[grind =]
lemma mem_openProbSimplex_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ openProbSimplex n ↔ (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i = 1 := by
  rfl

/-- For $n \ge 2$, the uniform distribution $i \mapsto n^{-1}$ belongs to $\Gamma^\circ_n$. -/
theorem uniform_mem_openProbSimplex {n : ℕ} (hn : 2 ≤ n) :
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) ∈ openProbSimplex n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  refine ⟨fun _ ↦ ⟨inv_pos.2 hn_pos, inv_lt_one_of_one_lt₀ hn_gt1⟩, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hn_pos.ne']

/-- For $n \ge 2$, the open probability simplex $\Gamma^\circ_n$ is nonempty. -/
theorem nonempty_openProbSimplex {n : ℕ} (hn : 2 ≤ n) : (openProbSimplex n).Nonempty := by
  exact ⟨fun _ ↦ (n : ℝ)⁻¹, uniform_mem_openProbSimplex hn⟩

/-- The zero tuple does not belong to `openProbSimplex n` for any $n \in \mathbb{N}$. -/
theorem zero_notMem_openProbSimplex (n : ℕ) : (0 : Fin n → ℝ) ∉ openProbSimplex n := by
  simp [mem_openProbSimplex_iff]

/-- The binary tuple `![1 - x, x]` lies in $\Gamma^\circ_2$ if and only if $x \in (0, 1)$. -/
theorem vecCons_mem_openProbSimplex_two_iff {x : ℝ} :
    ![1 - x, x] ∈ openProbSimplex 2 ↔ x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mem_openProbSimplex_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo]
  constructor
  · intro ⟨hi, _⟩
    simpa using hi 1
  · intro ⟨hx0, hx1⟩
    refine ⟨fun i ↦ ?_, by ring⟩
    fin_cases i
    · change 0 < 1 - x ∧ 1 - x < 1
      exact ⟨by linarith, by linarith⟩
    · change 0 < x ∧ x < 1
      exact ⟨hx0, hx1⟩

/-- The ternary tuple `![1 - x - y, y, x]` lies in $\Gamma^\circ_3$ if and only if
$(x, y) \in D_2$. -/
theorem vecCons_mem_openProbSimplex_three_iff {x y : ℝ} :
    ![1 - x - y, y, x] ∈ openProbSimplex 3 ↔ (x, y) ∈ openTriangle := by
  rw [mem_openProbSimplex_iff, mem_openTriangle_iff, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Set.mem_Ioo]
  constructor
  · intro ⟨hi, _⟩
    have h0 := hi 0
    have h1 := hi 1
    have h2 := hi 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    exact ⟨h2.1, h1.1, by linarith⟩
  · intro ⟨hx, hy, hxy⟩
    refine ⟨fun i ↦ ?_, by ring⟩
    fin_cases i
    · change 0 < 1 - x - y ∧ 1 - x - y < 1
      exact ⟨by linarith, by linarith⟩
    · change 0 < y ∧ y < 1
      exact ⟨hy, by linarith⟩
    · change 0 < x ∧ x < 1
      exact ⟨hx, by linarith⟩

/-- For $n \le 1$, the open probability simplex $\Gamma^\circ_n$ is empty. -/
theorem openProbSimplex_eq_empty_of_le_one {n : ℕ} (hn : n ≤ 1) : openProbSimplex n = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  match n with
  | 0 =>
    have hsum := hp.2
    simp at hsum
  | 1 =>
    have h0 := (hp.1 0).2
    have hsum := hp.2
    rw [Fin.sum_univ_one] at hsum
    linarith

end OpenProbSimplex

section SimplexOperations

/-- Contracts the first two coordinates of `p : Fin (m + 3) → ℝ` into `p 0 + p 1`, preserving all
subsequent coordinates. -/
def contractFirstTwo {m : ℕ} (p : Fin (m + 3) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons (p 0 + p 1) (fun i : Fin (m + 1) ↦ p i.succ.succ)

/-- Definitional unfolding of `contractFirstTwo`. -/
lemma contractFirstTwo_def {m : ℕ} (p : Fin (m + 3) → ℝ) :
    contractFirstTwo p = Fin.cons (p 0 + p 1) (fun i : Fin (m + 1) ↦ p i.succ.succ) := by
  rfl

/-- The zeroth coordinate of `contractFirstTwo p` is `p 0 + p 1`. -/
@[simp, grind =]
lemma contractFirstTwo_zero {m : ℕ} (p : Fin (m + 3) → ℝ) :
    contractFirstTwo p 0 = p 0 + p 1 := by
  rfl

/-- Each successor coordinate of `contractFirstTwo p` shifts the index by two. -/
@[simp, grind =]
lemma contractFirstTwo_succ {m : ℕ} (p : Fin (m + 3) → ℝ) (i : Fin (m + 1)) :
    contractFirstTwo p i.succ = p i.succ.succ := by
  rfl

/-- Contracting the first two coordinates of `![1 - x - y, y, x]` yields `![1 - x, x]`. -/
theorem contractFirstTwo_vecCons_three (x y : ℝ) :
    contractFirstTwo ![1 - x - y, y, x] = ![1 - x, x] := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, contractFirstTwo_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change contractFirstTwo ![1 - x - y, y, x] (Fin.succ 0) = ![1 - x, x] 1
    rw [contractFirstTwo_succ]
    rfl

/-- Splits a sum over `Fin (m + 2)` into its first two terms plus the tail sum over `Fin m`. -/
theorem sum_fin_succ_succ {m : ℕ} (p : Fin (m + 2) → ℝ) :
    ∑ i, p i = p 0 + p 1 + ∑ i : Fin m, p i.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  rfl

/-- Contracting the first two coordinates preserves the total coordinate sum. -/
theorem sum_contractFirstTwo {m : ℕ} (p : Fin (m + 3) → ℝ) :
    ∑ i, contractFirstTwo p i = ∑ i, p i := by
  rw [Fin.sum_univ_succ, contractFirstTwo_zero]
  simp only [contractFirstTwo_succ]
  rw [sum_fin_succ_succ p]

/-- For $p \in \Gamma^\circ_{m + 3}$, the sum $p_0 + p_1$ of its first two coordinates is positive.
-/
lemma add_first_two_pos_of_mem_openProbSimplex {m : ℕ} {p : Fin (m + 3) → ℝ}
    (hp : p ∈ openProbSimplex (m + 3)) : 0 < p 0 + p 1 := by
  exact add_pos (hp.1 0).1 (hp.1 1).1

/-- For $p \in \Gamma^\circ_{m + 3}$, the sum $p_0 + p_1$ of its first two coordinates is strictly
less than $1$. -/
lemma add_first_two_lt_one_of_mem_openProbSimplex {m : ℕ} {p : Fin (m + 3) → ℝ}
    (hp : p ∈ openProbSimplex (m + 3)) : p 0 + p 1 < 1 := by
  have hsum := sum_fin_succ_succ p
  rw [hp.2] at hsum
  have htail_pos : 0 < ∑ i : Fin (m + 1), p i.succ.succ :=
    Finset.sum_pos (fun i _ ↦ (hp.1 i.succ.succ).1) Finset.univ_nonempty
  linarith

/-- Contracting the first two coordinates maps $\Gamma^\circ_{m + 3}$ into $\Gamma^\circ_{m + 2}$.
-/
theorem contractFirstTwo_mem_openProbSimplex {m : ℕ} {p : Fin (m + 3) → ℝ}
    (hp : p ∈ openProbSimplex (m + 3)) :
    contractFirstTwo p ∈ openProbSimplex (m + 2) := by
  rw [mem_openProbSimplex_iff]
  refine ⟨fun i ↦ ?_, (sum_contractFirstTwo p).trans hp.2⟩
  refine Fin.cases ?_ ?_ i
  · exact ⟨add_first_two_pos_of_mem_openProbSimplex hp,
      add_first_two_lt_one_of_mem_openProbSimplex hp⟩
  · intro j
    simpa [contractFirstTwo_succ] using hp.1 j.succ.succ

/-- Normalizes the first two coordinates of `p : Fin (m + 3) → ℝ` into the binary distribution
`![p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)]`. -/
def normalizeFirstTwo {m : ℕ} (p : Fin (m + 3) → ℝ) : Fin 2 → ℝ :=
  ![p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)]

/-- Definitional unfolding of `normalizeFirstTwo`. -/
lemma normalizeFirstTwo_def {m : ℕ} (p : Fin (m + 3) → ℝ) :
    normalizeFirstTwo p = ![p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)] := by
  rfl

/-- The zeroth coordinate of `normalizeFirstTwo p` is `p 0 / (p 0 + p 1)`. -/
@[simp, grind =]
lemma normalizeFirstTwo_zero {m : ℕ} (p : Fin (m + 3) → ℝ) :
    normalizeFirstTwo p 0 = p 0 / (p 0 + p 1) := by
  rfl

/-- The first coordinate of `normalizeFirstTwo p` is `p 1 / (p 0 + p 1)`. -/
@[simp, grind =]
lemma normalizeFirstTwo_one {m : ℕ} (p : Fin (m + 3) → ℝ) :
    normalizeFirstTwo p 1 = p 1 / (p 0 + p 1) := by
  rfl

/-- Normalizing the first two coordinates of `![1 - x - y, y, x]` yields
`![1 - y / (1 - x), y / (1 - x)]` whenever $1 - x \ne 0$. -/
theorem normalizeFirstTwo_vecCons_three {x y : ℝ} (hx : 1 - x ≠ 0) :
    normalizeFirstTwo ![1 - x - y, y, x] = ![1 - y / (1 - x), y / (1 - x)] := by
  have hden : 1 - x - y + y = 1 - x := by ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, normalizeFirstTwo_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, hden]
    rw [sub_div, div_self hx]
  · simp only [Fin.mk_one, normalizeFirstTwo_one, Matrix.cons_val_zero, Matrix.cons_val_one, hden]

/-- Normalizing the first two coordinates maps $\Gamma^\circ_{m + 3}$ into $\Gamma^\circ_2$. -/
theorem normalizeFirstTwo_mem_openProbSimplex {m : ℕ} {p : Fin (m + 3) → ℝ}
    (hp : p ∈ openProbSimplex (m + 3)) :
    normalizeFirstTwo p ∈ openProbSimplex 2 := by
  have h0 : 0 < p 0 := (hp.1 0).1
  have h1 : 0 < p 1 := (hp.1 1).1
  have h01 : 0 < p 0 + p 1 := add_pos h0 h1
  rw [mem_openProbSimplex_iff, Fin.sum_univ_two]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, normalizeFirstTwo_zero, Set.mem_Ioo]
      exact ⟨div_pos h0 h01, (div_lt_one h01).2 (by linarith)⟩
    · simp only [Fin.mk_one, normalizeFirstTwo_one, Set.mem_Ioo]
      exact ⟨div_pos h1 h01, (div_lt_one h01).2 (by linarith)⟩
  · simp only [normalizeFirstTwo_zero, normalizeFirstTwo_one]
    rw [← add_div, div_self h01.ne']

/-- Swaps the second and third coordinates of a ternary vector `p : Fin 3 → ℝ`. -/
def swapSecondThird (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0, p 2, p 1]

/-- Definitional unfolding of `swapSecondThird`. -/
lemma swapSecondThird_def (p : Fin 3 → ℝ) :
    swapSecondThird p = ![p 0, p 2, p 1] := by
  rfl

/-- The zeroth coordinate of `swapSecondThird p` is `p 0`. -/
@[simp, grind =]
lemma swapSecondThird_zero (p : Fin 3 → ℝ) : swapSecondThird p 0 = p 0 := by
  rfl

/-- The first coordinate of `swapSecondThird p` is `p 2`. -/
@[simp, grind =]
lemma swapSecondThird_one (p : Fin 3 → ℝ) : swapSecondThird p 1 = p 2 := by
  rfl

/-- The second coordinate of `swapSecondThird p` is `p 1`. -/
@[simp, grind =]
lemma swapSecondThird_two (p : Fin 3 → ℝ) : swapSecondThird p 2 = p 1 := by
  rfl

/-- Swapping the second and third coordinates of `![1 - x - y, y, x]` yields
`![1 - y - x, x, y]`. -/
theorem swapSecondThird_vecCons_three (x y : ℝ) :
    swapSecondThird ![1 - x - y, y, x] = ![1 - y - x, x, y] := by
  ext i
  fin_cases i
  · simp [swapSecondThird_zero]; ring
  · rfl
  · rfl

/-- Swapping the second and third coordinates is an involution. -/
@[simp, grind =]
theorem swapSecondThird_swapSecondThird (p : Fin 3 → ℝ) :
    swapSecondThird (swapSecondThird p) = p := by
  ext i
  fin_cases i <;> rfl

/-- Swapping the second and third coordinates preserves membership in $\Gamma^\circ_3$. -/
theorem swapSecondThird_mem_openProbSimplex {p : Fin 3 → ℝ} (hp : p ∈ openProbSimplex 3) :
    swapSecondThird p ∈ openProbSimplex 3 := by
  rw [mem_openProbSimplex_iff, Fin.sum_univ_three]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hp.1 0
    · exact hp.1 2
    · exact hp.1 1
  · have hsum := hp.2
    rw [Fin.sum_univ_three] at hsum
    simp only [swapSecondThird_zero, swapSecondThird_one, swapSecondThird_two]
    linarith

/-- Permuting coordinates by any equivalence `e : Fin n ≃ Fin n` preserves membership in the open
probability simplex $\Gamma^\circ_n$. -/
theorem comp_equiv_mem_openProbSimplex {n : ℕ} (e : Fin n ≃ Fin n) {p : Fin n → ℝ}
    (hp : p ∈ openProbSimplex n) : p ∘ e ∈ openProbSimplex n := by
  obtain ⟨hmem, hsum⟩ := mem_openProbSimplex_iff.mp hp
  rw [mem_openProbSimplex_iff]
  refine ⟨fun i ↦ hmem (e i), ?_⟩
  simpa [Function.comp_apply] using
    (Fintype.sum_equiv e (fun i ↦ p (e i)) p (fun _ ↦ rfl)).trans hsum

/-- Swapping the two coordinates of a binary tuple preserves membership in $\Gamma^\circ_2$. -/
theorem swap_mem_openProbSimplex_two {p : Fin 2 → ℝ} (hp : p ∈ openProbSimplex 2) :
    ![p 1, p 0] ∈ openProbSimplex 2 := by
  have heq : ![p 1, p 0] = p ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i
    fin_cases i <;> rfl
  rw [heq]
  exact comp_equiv_mem_openProbSimplex (Equiv.swap (0 : Fin 2) 1) hp

/-- Canonical bijection $\Phi_{k + 1} : D_k \xrightarrow{\sim} \Gamma^\circ_{k + 1}$ sending
$(x_0, \dots, x_{k - 1}) \mapsto (x_0, \dots, x_{k - 1}, 1 - \sum_i x_i)$, with inverse
$(p_0, \dots, p_k) \mapsto (p_0, \dots, p_{k - 1})$, valid for every $k \in \mathbb{N}$ (both sides
being empty when $k = 0$). -/
def openSubsimplexEquivOpenProbSimplex (k : ℕ) :
    openSubsimplex k ≃ openProbSimplex (k + 1) where
  toFun x :=
    ⟨Fin.snoc x.val (1 - ∑ i : Fin k, x.val i), by
      obtain ⟨hmem, hsum⟩ := mem_openSubsimplex_iff.mp x.property
      rw [mem_openProbSimplex_iff]
      refine ⟨fun j ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [Fin.snoc_last]
          exact ⟨by linarith [hsum.2], by linarith [hsum.1]⟩
        · rw [Fin.snoc_castSucc]
          exact hmem i
      · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        simp only [Fin.snoc_castSucc]
        ring⟩
  invFun p :=
    ⟨fun i : Fin k ↦ p.val i.castSucc, by
      obtain ⟨hmem, hsum⟩ := mem_openProbSimplex_iff.mp p.property
      rw [mem_openSubsimplex_iff]
      have hsplit : (∑ i : Fin k, p.val i.castSucc) + p.val (Fin.last k) = 1 := by
        simpa [Fin.sum_univ_castSucc] using hsum
      have hlast := hmem (Fin.last k)
      exact ⟨fun i ↦ hmem i.castSucc, ⟨by linarith [hlast.2], by linarith [hlast.1]⟩⟩⟩
  left_inv x := by
    ext i
    simp [Fin.snoc_castSucc]
  right_inv p := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last]
      have hsum : (∑ i : Fin k, p.val i.castSucc) + p.val (Fin.last k) = 1 := by
        simpa [Fin.sum_univ_castSucc] using (mem_openProbSimplex_iff.mp p.property).2
      linarith
    · simp [Fin.snoc_castSucc]

/-- Evaluation of `openSubsimplexEquivOpenProbSimplex` on a cast-successor coordinate. -/
@[simp, grind =]
lemma openSubsimplexEquivOpenProbSimplex_apply_castSucc {k : ℕ} (x : openSubsimplex k)
    (i : Fin k) :
    (openSubsimplexEquivOpenProbSimplex k x).val i.castSucc = x.val i := by
  simp [openSubsimplexEquivOpenProbSimplex]

/-- Evaluation of `openSubsimplexEquivOpenProbSimplex` on the final coordinate. -/
@[simp, grind =]
lemma openSubsimplexEquivOpenProbSimplex_apply_last {k : ℕ} (x : openSubsimplex k) :
    (openSubsimplexEquivOpenProbSimplex k x).val (Fin.last k) = 1 - ∑ i : Fin k, x.val i := by
  simp [openSubsimplexEquivOpenProbSimplex]

/-- Evaluation of the inverse of `openSubsimplexEquivOpenProbSimplex`. -/
@[simp, grind =]
lemma openSubsimplexEquivOpenProbSimplex_symm_apply {k : ℕ} (p : openProbSimplex (k + 1))
    (i : Fin k) :
    ((openSubsimplexEquivOpenProbSimplex k).symm p).val i = p.val i.castSucc := by
  rfl

end SimplexOperations

end PaperLib.InformationTheory

end
