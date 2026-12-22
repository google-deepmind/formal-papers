module

public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.GroupAlgebra
public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Data.Int.MulPred
import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility

/-!
# Jucys–Murphy Elements, Cell Contents, and Frobenius's Transposition Formula

This module develops the commuting Jucys–Murphy elements in $R[\mathfrak{S}_n]$, content
polynomials and rectangular Young-diagram isolation, dominance monotonicity of total cell contents,
and Frobenius's character-ratio formula on transpositions:

1. `Equiv.Perm.jucysMurphy` ($J_k$), `Equiv.Perm.jucysMurphyProd` ($\Pi_n(\alpha)$), commutation of
   earlier transpositions with $J_k$, pairwise commutativity $J_k J_m = J_m J_k$, and $q = 1$ Hecke
   specialization `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv_one_additiveJucysMurphy`.
2. `YoungDiagram.contentPoly` ($E_\mu(\alpha)$), `YoungDiagram.rect` ($(d^r)$),
   `YoungDiagram.detColProfile` ($p_{r, d}$), `YoungDiagram.HasDetColProfile`, structural
   characterizations of $(d^r)$, and characteristic-zero isolation via $E_\mu(r^{-1})$ and
   $E_\mu(-d^{-1})$.
3. `YoungDiagram.contentSum` ($c(\mu)$), row-minus-column binomial and doubled row-sum identities,
   dominance monotonicity, `Equiv.Perm.transpositionPairs` ($\mathcal{T}_n$),
   `Equiv.Perm.transpositionSum` ($T_n \in Z(R[\mathfrak{S}_n])$), scalar action of $T_n$ by
   $c(\mu(\lambda))$ on $S^\lambda$, Frobenius's transposition character-ratio formula,
   `TauCeti.randomTranspositionMultiplier` ($\theta(\lambda)$), and $\mathfrak{S}_3$ evaluations.

## Main declarations

- `Equiv.Perm.jucysMurphy`, `Equiv.Perm.jucysMurphyProd`, `Equiv.Perm.commute_jucysMurphy`,
  `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv_one_additiveJucysMurphy`.
- `YoungDiagram.contentPoly`, `YoungDiagram.detColProfile`, `YoungDiagram.HasDetColProfile`,
  `YoungDiagram.eq_rect_of_contentPoly_ne_zero`.
- `YoungDiagram.contentSum`, `YoungDiagram.contentSum_ofPartition_le_of_dominates`,
  `Equiv.Perm.transpositionPairs`, `Equiv.Perm.transpositionSum`,
  `TauCeti.randomTranspositionMultiplier`, `TauCeti.asAlgebraHom_transpositionSum_spechtModule`,
  `TauCeti.choose_two_mul_spechtChar_swap`, `TauCeti.spechtChar_swap_div_finrank_spechtModule`,
  `TauCeti.one_div_add_mul_spechtChar_swap_div_eq_randomTranspositionMultiplier`.
-/

public section

/-! ### Jucys–Murphy elements and Hecke specialization -/

namespace Equiv.Perm

section Semiring

variable (R : Type*) [Semiring R] {n : ℕ}

/-- The $k$-th **Jucys–Murphy element** $J_k = \sum_{i < k} (i\, k) \in R[\mathfrak{S}_n]$ in the
monoid algebra of the symmetric group over a semiring `R`. -/
noncomputable def jucysMurphy (k : Fin n) : MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ i ∈ Finset.univ.filter (· < k), MonoidAlgebra.single (Equiv.swap i k) 1

/-- Explicit sum formula for `Equiv.Perm.jucysMurphy`. -/
theorem jucysMurphy_def (k : Fin n) :
    jucysMurphy R k =
      ∑ i ∈ Finset.univ.filter (· < k), MonoidAlgebra.single (Equiv.swap i k) 1 := (rfl)

/-- The zeroth Jucys–Murphy element $J_0 \in R[\mathfrak{S}_{n+1}]$ vanishes. -/
@[simp, grind =] theorem jucysMurphy_zero : jucysMurphy R (0 : Fin (n + 1)) = 0 := by
  simp [jucysMurphy_def]

/-- Any Jucys–Murphy element $J_k \in R[\mathfrak{S}_n]$ at index `k.val = 0` vanishes. -/
@[simp, grind =]
theorem jucysMurphy_eq_zero_of_val_eq_zero {k : Fin n} (hk : k.val = 0) :
    jucysMurphy R k = 0 := by
  rw [jucysMurphy_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hk] at hi
  omega

/-- Over any semiring `R`, for `i < k` and `m < k` in `Fin n`, the transposition `(i m)` in
$R[\mathfrak{S}_n]$ commutes with the $k$-th Jucys–Murphy element $J_k$. -/
theorem commute_single_swap_jucysMurphy {i m k : Fin n} (hi : i < k) (hm : m < k) :
    Commute (MonoidAlgebra.single (Equiv.swap i m) (1 : R)) (jucysMurphy R k) := by
  rw [Commute, SemiconjBy, jucysMurphy_def, Finset.mul_sum, Finset.sum_mul]
  let τ : Equiv.Perm (Fin n) := Equiv.swap i m
  have hτk : τ k = k := Equiv.swap_apply_of_ne_of_ne hi.ne' hm.ne'
  have hlt (j : Fin n) (hj : j < k) : τ j < k := by
    rcases eq_or_ne j i with rfl | hji
    · simpa [τ] using hm
    · rcases eq_or_ne j m with rfl | hjm
      · simpa [τ] using hi
      · simpa [τ, Equiv.swap_apply_of_ne_of_ne hji hjm] using hj
  refine Finset.sum_bij (fun j _ ↦ τ j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt j (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ τ.injective h)
    (fun j hj ↦ ⟨τ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt j (Finset.mem_filter.mp hj).2⟩,
      Equiv.swap_apply_self i m j⟩)
    (fun j _ ↦ ?_)
  simp only [MonoidAlgebra.single_mul_single, one_mul]
  exact congrArg (fun w ↦ MonoidAlgebra.single w (1 : R))
    (by rw [Equiv.mul_swap_eq_swap_mul]; simp only [τ, hτk])

/-- Multiplicative commutation equation `(i m) * J_k = J_k * (i m)` in $R[\mathfrak{S}_n]$ for
`i < k` and `m < k`. -/
theorem single_swap_mul_jucysMurphy {i m k : Fin n} (hi : i < k) (hm : m < k) :
    MonoidAlgebra.single (Equiv.swap i m) (1 : R) * jucysMurphy R k =
      jucysMurphy R k * MonoidAlgebra.single (Equiv.swap i m) (1 : R) :=
  commute_single_swap_jucysMurphy R hi hm

/-- Over any semiring `R`, the Jucys–Murphy elements $J_k$ and $J_m$ in $R[\mathfrak{S}_n]$
commute pairwise for all `k, m : Fin n`. -/
theorem commute_jucysMurphy (k m : Fin n) :
    Commute (jucysMurphy R k) (jucysMurphy R m) := by
  have hlt_comm {a b : Fin n} (hab : a < b) : Commute (jucysMurphy R a) (jucysMurphy R b) := by
    rw [jucysMurphy_def R a]
    exact Commute.sum_left _ _ _ fun i hi ↦
      commute_single_swap_jucysMurphy R ((Finset.mem_filter.mp hi).2.trans hab) hab
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · exact hlt_comm hkm
  · exact Commute.refl _
  · exact (hlt_comm hmk).symm

/-- Pairwise multiplication commutativity $J_k J_m = J_m J_k$ in $R[\mathfrak{S}_n]$ over any
semiring `R`. -/
theorem jucysMurphy_mul_jucysMurphy (k m : Fin n) :
    jucysMurphy R k * jucysMurphy R m = jucysMurphy R m * jucysMurphy R k :=
  commute_jucysMurphy R k m

end Semiring

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The **Jucys–Murphy generating product** $\Pi_n(\alpha) = \prod_{k=0}^{n-1} (1 + \alpha J_k)$
in $R[\mathfrak{S}_n]$ over a commutative semiring `R`. -/
noncomputable def jucysMurphyProd (n : ℕ) (α : R) : MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ((List.finRange n).map fun k ↦ 1 + α • jucysMurphy R k).prod

/-- Explicit ordered list-product formula for `Equiv.Perm.jucysMurphyProd`. -/
theorem jucysMurphyProd_def (n : ℕ) (α : R) :
    jucysMurphyProd R n α = ((List.finRange n).map fun k ↦ 1 + α • jucysMurphy R k).prod := (rfl)

/-- At $\alpha = 0$, the generating product $\Pi_n(0)$ equals $1 \in R[\mathfrak{S}_n]$. -/
@[simp, grind =] theorem jucysMurphyProd_zero (n : ℕ) : jucysMurphyProd R n 0 = 1 := by
  simp [jucysMurphyProd_def]

end CommSemiring

end Equiv.Perm

namespace TauCeti.TypeAHeckeAlgebra

/-- Over any commutative ring `R`, the canonical group-algebra specialization isomorphism of the
finite Type A Iwahori–Hecke algebra at parameter $q = 1 \in R^\times$ maps the $k$-th additive
Jucys–Murphy element to `Equiv.Perm.jucysMurphy R k`. -/
theorem groupAlgebraEquiv_one_additiveJucysMurphy {R : Type*} [CommRing R] {n : ℕ} (k : Fin n) :
    groupAlgebraEquiv (permCoxeterSystem n) (inv_one.symm : (1 : Rˣ) = (1 : Rˣ)⁻¹)
        (additiveJucysMurphy (1 : Rˣ) k) =
      Equiv.Perm.jucysMurphy R k := by
  rw [groupAlgebraEquiv_additiveJucysMurphy, Equiv.Perm.jucysMurphy_def]
  simp only [inv_one, Units.val_one]
  refine Finset.sum_bij (fun (j : Fin k.val) _ ↦ j.castLE (Nat.le_of_lt k.isLt))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

end TauCeti.TypeAHeckeAlgebra

/-! ### Rectangular Young diagrams and content-polynomial isolation -/

namespace YoungDiagram

/-- The **content polynomial** $E_\mu(\alpha) = \prod_{(i, j) \in \mu} (1 + (j - i)\alpha)$ of a
Young diagram `μ` evaluated at `α` in a commutative ring `R`. -/
def contentPoly (μ : YoungDiagram) {R : Type*} [CommRing R] (α : R) : R :=
  ∏ c ∈ μ.cells, (1 + (cellContent c : R) * α)

/-- Explicit cell-product formula for `YoungDiagram.contentPoly`. -/
theorem contentPoly_def (μ : YoungDiagram) {R : Type*} [CommRing R] (α : R) :
    μ.contentPoly α = ∏ c ∈ μ.cells, (1 + (cellContent c : R) * α) := (rfl)

/-- The content polynomial of the empty Young diagram `⊥` equals `1`. -/
@[simp, grind =] theorem contentPoly_bot {R : Type*} [CommRing R] (α : R) :
    (⊥ : YoungDiagram).contentPoly α = 1 := by simp [contentPoly_def]

/-- Evaluating the content polynomial of any Young diagram at `0` yields `1`. -/
@[simp, grind =] theorem contentPoly_zero (μ : YoungDiagram) {R : Type*} [CommRing R] :
    μ.contentPoly (0 : R) = 1 := by simp [contentPoly_def]

/-- The **determinant column profile** $p_{r, d} : \mathbb{N} \to \mathbb{N}$ taking value `r` for
`j < d` and `0` for `j ≥ d`. -/
def detColProfile (r d j : ℕ) : ℕ := if j < d then r else 0

/-- Explicit conditional formula for `YoungDiagram.detColProfile`. -/
theorem detColProfile_def (r d j : ℕ) : detColProfile r d j = if j < d then r else 0 := (rfl)

/-- For `j < d`, the determinant column profile `detColProfile r d j` equals `r`. -/
@[simp, grind =] theorem detColProfile_of_lt {r d j : ℕ} (hj : j < d) :
    detColProfile r d j = r := by simp [detColProfile_def, hj]

/-- For `d ≤ j`, the determinant column profile `detColProfile r d j` vanishes. -/
@[simp, grind =] theorem detColProfile_of_le {r d j : ℕ} (hj : d ≤ j) :
    detColProfile r d j = 0 := by rw [detColProfile_def, ite_eq_right (not_lt.mpr hj)]

/-- At width `d = 0`, the determinant column profile `detColProfile r 0 j` vanishes for all `j`. -/
@[grind =] theorem detColProfile_zero_right (r j : ℕ) : detColProfile r 0 j = 0 := by simp

/-- At height `r = 0`, the determinant column profile `detColProfile 0 d j` vanishes for all `j`. -/
@[simp, grind =] theorem detColProfile_zero_left (d j : ℕ) : detColProfile 0 d j = 0 := by
  simp [detColProfile_def]

/-- The first column of $(d^r)$ has height at most `r` (`0` when `d = 0`, `r` when `d > 0`). -/
theorem colLen_zero_rect_le (r d : ℕ) : (rect r d).colLen 0 ≤ r := by
  rw [colLen_rect]; split_ifs <;> omega

/-- Explicit double product formula for the content polynomial $E_{(d^r)}(\alpha)$ over any
commutative ring `R`. -/
theorem contentPoly_rect {R : Type*} [CommRing R] (r d : ℕ) (α : R) :
    (rect r d).contentPoly α =
      ∏ i ∈ Finset.range r, ∏ j ∈ Finset.range d, (1 + (((j : ℤ) - (i : ℤ) : R)) * α) := by
  rw [contentPoly_def, cells_rect, Finset.prod_product]; simp [cellContent_mk]

/-- Predicate asserting that a Young diagram `μ` has the determinant column profile $p_{r, d}$:
$\mu'_j = p_{r, d}(j)$ for every $j \in \mathbb{N}$. -/
def HasDetColProfile (r d : ℕ) (μ : YoungDiagram) : Prop := ∀ j, μ.colLen j = detColProfile r d j

/-- Characterization of `YoungDiagram.HasDetColProfile`. -/
@[simp, grind =] theorem hasDetColProfile_iff {r d : ℕ} {μ : YoungDiagram} :
    μ.HasDetColProfile r d ↔ ∀ j, μ.colLen j = detColProfile r d j := Iff.rfl

/-- Unconditionally, a Young diagram `μ` equals $(d^r)$ if and only if `μ` has the determinant
column profile at `(r, d)`. -/
theorem eq_rect_iff_hasDetColProfile {r d : ℕ} {μ : YoungDiagram} :
    μ = rect r d ↔ μ.HasDetColProfile r d := by
  refine ⟨fun h j ↦ h ▸ colLen_rect r d j, fun h ↦ ?_⟩
  ext ⟨i, j⟩; simp only [mem_cells, mem_iff_lt_colLen, h j, colLen_rect, detColProfile_def]

/-- When $\mu'_0 \le r$, `μ = rect r d` holds if and only if $\mu_i = d$ for every `i < r`. -/
theorem eq_rect_iff_forall_rowLen_eq {r d : ℕ} {μ : YoungDiagram} (hcol : μ.colLen 0 ≤ r) :
    μ = rect r d ↔ ∀ i < r, μ.rowLen i = d := by
  refine ⟨by rintro rfl i hi; simp [hi], fun hrow ↦ rowLen_injective (funext fun i ↦ ?_)⟩
  rw [rowLen_rect]; split_ifs with hi
  · exact hrow i hi
  · exact rowLen_eq_zero_iff.mpr (hcol.trans (not_lt.mp hi))

/-- Any Young diagram `μ` of size $r d$ with $\mu_0 \le d$ and $\mu'_0 \le r$ equals $(d^r)$. -/
theorem eq_rect_of_card_eq_of_rowLen_le_of_colLen_le {r d : ℕ} {μ : YoungDiagram}
    (hcard : μ.card = r * d) (hrow : μ.rowLen 0 ≤ d) (hcol : μ.colLen 0 ≤ r) :
    μ = rect r d :=
  YoungDiagram.ext (Finset.eq_of_subset_of_card_le (le_rect_iff.mpr ⟨hcol, hrow⟩)
    (by change (rect r d).card ≤ μ.card; rw [card_rect, hcard]))

/-- **Content-polynomial isolation of rectangular Young diagrams.** Over a field `K` of
characteristic zero, if `0 < r`, `0 < d`, `μ.card = r * d`, and both $E_\mu(r^{-1}) \ne 0$ and
$E_\mu(-d^{-1}) \ne 0$ in `K`, then `μ = rect r d`. -/
theorem eq_rect_of_contentPoly_ne_zero {K : Type*} [Field K] [CharZero K]
    {r d : ℕ} {μ : YoungDiagram} (hr : 0 < r) (hd : 0 < d) (hcard : μ.card = r * d)
    (hpos : μ.contentPoly (r : K)⁻¹ ≠ 0) (hneg : μ.contentPoly (-(d : K)⁻¹) ≠ 0) :
    μ = rect r d := by
  refine eq_rect_of_card_eq_of_rowLen_le_of_colLen_le hcard ?_ ?_
  · by_contra hgt
    refine hneg ((contentPoly_def μ (-(d : K)⁻¹)).trans (Finset.prod_eq_zero
      ((mem_cells (0, d)).mpr (mem_iff_lt_rowLen.mpr (by omega))) ?_))
    simp [cellContent_mk, mul_neg, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (d : K) ≠ 0)]
  · by_contra hgt
    refine hpos ((contentPoly_def μ (r : K)⁻¹).trans (Finset.prod_eq_zero
      ((mem_cells (r, 0)).mpr (mem_iff_lt_colLen.mpr (by omega))) ?_))
    simp [cellContent_mk, neg_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne' : (r : K) ≠ 0)]

/-- Contrapositive form of rectangular isolation: over a characteristic-zero field `K`, for `0 < r`,
`0 < d`, and any diagram `μ ≠ rect r d` of size $r d$, the product
$E_\mu(r^{-1}) \cdot E_\mu(-d^{-1})$ vanishes. -/
theorem contentPoly_inv_mul_contentPoly_neg_inv_eq_zero_of_ne_rect
    {K : Type*} [Field K] [CharZero K] {r d : ℕ} {μ : YoungDiagram}
    (hr : 0 < r) (hd : 0 < d) (hcard : μ.card = r * d) (hne : μ ≠ rect r d) :
    μ.contentPoly (r : K)⁻¹ * μ.contentPoly (-(d : K)⁻¹) = 0 := by
  by_contra hmul
  rcases mul_ne_zero_iff.mp hmul with ⟨hpos, hneg⟩
  exact hne (eq_rect_of_contentPoly_ne_zero hr hd hcard hpos hneg)

/-- Positive non-vacuity witness: the $2 \times 3$ rectangle `(3, 3)` satisfies
`HasDetColProfile 2 3`. -/
theorem hasDetColProfile_rect_two_three : (rect 2 3).HasDetColProfile 2 3 :=
  eq_rect_iff_hasDetColProfile.mp rfl

/-- Negative non-tautology witness: the hook diagram of `(2, 1)` does not satisfy
`HasDetColProfile 2 2`. -/
theorem not_hasDetColProfile_singletonSecondRow_one :
    ¬ (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).HasDetColProfile 2 2 := by
  intro h
  have h1 := hasDetColProfile_iff.mp h 1
  rw [colLen_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts,
    Multiset.insert_eq_cons, Multiset.filter_cons_of_pos _ (by omega),
    Multiset.filter_singleton, ite_eq_right (by omega),
    detColProfile_of_lt (by omega : 1 < 2)] at h1
  simp at h1

/-! ### Total cell content and dominance monotonicity -/

/-- The **total cell content** $c(\mu) = \sum_{(i, j) \in \mu} (j - i) \in \mathbb{Z}$ of a
Young diagram `μ`. -/
def contentSum (μ : YoungDiagram) : ℤ := ∑ c ∈ μ.cells, cellContent c

/-- Explicit cell-sum formula for `YoungDiagram.contentSum`. -/
theorem contentSum_def (μ : YoungDiagram) : μ.contentSum = ∑ c ∈ μ.cells, cellContent c := (rfl)

/-- The total cell content of the empty Young diagram `⊥` vanishes. -/
@[simp, grind =] theorem contentSum_bot : (⊥ : YoungDiagram).contentSum = 0 := by
  simp [contentSum_def]

/-- Total cell content expressed as transposed row weight minus row weight:
$c(\mu) = b(\mu^{\mathsf{T}}) - b(\mu)$. -/
theorem contentSum_eq_rowWeight_transpose_sub (μ : YoungDiagram) :
    μ.contentSum = (μ.transpose.rowWeight : ℤ) - μ.rowWeight := by
  rw [contentSum_def, sum_cellContent_cells]

/-- Transposing a Young diagram negates its total cell content: $c(\mu^{\mathsf{T}}) = -c(\mu)$. -/
@[simp, grind =] theorem contentSum_transpose (μ : YoungDiagram) :
    μ.transpose.contentSum = -μ.contentSum := by
  rw [contentSum_eq_rowWeight_transpose_sub, contentSum_eq_rowWeight_transpose_sub,
    transpose_transpose]; ring

/-- Row-minus-column binomial formula for total cell content:
$c(\mu) = \sum_{i=0}^{\mu'_0 - 1} \binom{\mu_i}{2} - \sum_{j=0}^{\mu_0 - 1} \binom{\mu'_j}{2}$. -/
theorem contentSum_eq_sum_choose_sub_sum_choose (μ : YoungDiagram) :
    μ.contentSum =
      ∑ i ∈ Finset.range (μ.colLen 0), ((μ.rowLen i).choose 2 : ℤ) -
        ∑ j ∈ Finset.range (μ.rowLen 0), ((μ.colLen j).choose 2 : ℤ) := by
  rw [contentSum_eq_rowWeight_transpose_sub,
    μ.transpose.rowWeight_eq_sum_range_rowLen_zero,
    μ.rowWeight_eq_sum_range_rowLen_zero]
  simp [rowLen_transpose, colLen_transpose]

/-- Doubled row-length formula for total cell content: for every row bound $N \ge \mu'_0$,
$2\, c(\mu) = \sum_{i=0}^{N-1} \mu_i (\mu_i - 1 - 2 i)$. -/
theorem two_mul_contentSum_eq_sum_range {μ : YoungDiagram} {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    2 * μ.contentSum =
      ∑ i ∈ Finset.range N, (μ.rowLen i : ℤ) * ((μ.rowLen i : ℤ) - 1 - 2 * (i : ℤ)) := by
  have htr : μ.transpose.rowLen 0 ≤ N := by simpa [rowLen_transpose] using hN
  rw [contentSum_eq_rowWeight_transpose_sub,
    μ.transpose.rowWeight_eq_sum_choose_colLen htr, μ.rowWeight_eq_sum_mul_rowLen hN]
  simp only [colLen_transpose, Nat.cast_sum, Nat.cast_mul, mul_sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Int.natCast_choose_two, Int.two_mul_mul_sub_one_ediv_two]
  ring

private lemma colLen_zero_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [μ.colLen_eq_card]
  exact Finset.card_le_card fun c hc ↦ (mem_cells c).mpr (μ.mem_col_iff.mp hc).1

private lemma sum_range_mul_sub_nonneg (N : ℕ) (C S : ℕ → ℤ)
    (hC : ∀ k, C (k + 1) ≤ C k) (hS0 : S 0 = 0) (hSN : S N = 0) (hS : ∀ k, 0 ≤ S k) :
    0 ≤ ∑ i ∈ Finset.range N, C i * (S (i + 1) - S i) := by
  have hpart := Finset.sum_range_by_parts C (fun i ↦ S (i + 1) - S i) N
  simp only [smul_eq_mul, Finset.sum_range_sub, hS0, sub_zero, hSN, mul_zero, zero_sub,
    ← Finset.sum_neg_distrib] at hpart
  rw [hpart]
  exact Finset.sum_nonneg fun k _ ↦ by
    have := mul_nonneg (sub_nonneg.mpr (hC k)) (hS (k + 1))
    linarith

/-- **Dominance monotonicity of total cell content on Young diagrams.** If $|\mu| = |\nu|$ and
$\sum_{i=0}^{k-1} \mu_i \le \sum_{i=0}^{k-1} \nu_i$ for every $k \in \mathbb{N}$, then
$c(\mu) \le c(\nu)$. -/
theorem contentSum_le_of_sum_rowLen_le {μ ν : YoungDiagram} (hcard : μ.card = ν.card)
    (hdom : ∀ k, ∑ i ∈ Finset.range k, μ.rowLen i ≤ ∑ i ∈ Finset.range k, ν.rowLen i) :
    μ.contentSum ≤ ν.contentSum := by
  have hμN : μ.colLen 0 ≤ μ.card := colLen_zero_le_card μ
  have hνN : ν.colLen 0 ≤ μ.card := (colLen_zero_le_card ν).trans_eq hcard.symm
  suffices h2 : 0 ≤ 2 * ν.contentSum - 2 * μ.contentSum by linarith
  rw [two_mul_contentSum_eq_sum_range hνN, two_mul_contentSum_eq_sum_range hμN,
    ← Finset.sum_sub_distrib]
  let C : ℕ → ℤ := fun i ↦ (ν.rowLen i : ℤ) + (μ.rowLen i : ℤ) - 1 - 2 * (i : ℤ)
  let S : ℕ → ℤ := fun k ↦ (∑ i ∈ Finset.range k, ν.rowLen i : ℕ) -
    (∑ i ∈ Finset.range k, μ.rowLen i : ℕ)
  have hterm : ∀ i ∈ Finset.range μ.card,
      (ν.rowLen i : ℤ) * ((ν.rowLen i : ℤ) - 1 - 2 * (i : ℤ)) -
          (μ.rowLen i : ℤ) * ((μ.rowLen i : ℤ) - 1 - 2 * (i : ℤ)) =
        C i * (S (i + 1) - S i) := fun i _ ↦ by
    simp only [C, S, Finset.sum_range_succ, Nat.cast_add]; ring
  rw [Finset.sum_congr rfl hterm]
  refine sum_range_mul_sub_nonneg μ.card C S (fun k ↦ ?_) (by simp [S]) ?_
    (fun k ↦ sub_nonneg.mpr (Nat.cast_le.mpr (hdom k)))
  · have hνk : (ν.rowLen (k + 1) : ℤ) ≤ ν.rowLen k :=
      Nat.cast_le.mpr (ν.rowLen_anti k (k + 1) (Nat.le_succ k))
    have hμk : (μ.rowLen (k + 1) : ℤ) ≤ μ.rowLen k :=
      Nat.cast_le.mpr (μ.rowLen_anti k (k + 1) (Nat.le_succ k))
    simp only [C, Nat.cast_add, Nat.cast_one]; linarith
  · dsimp only [S]
    rw [← card_eq_sum_range_rowLen ν hνN, ← card_eq_sum_range_rowLen μ hμN, hcard, sub_self]

/-- **Dominance monotonicity of total cell content on partitions.** If $\kappa$ dominates $\lambda$
for partitions $\lambda, \kappa \vdash n$, then $c(\mu(\lambda)) \le c(\mu(\kappa))$. -/
theorem contentSum_ofPartition_le_of_dominates {n : ℕ} {lam κ : n.Partition}
    (hdom : κ.Dominates lam) :
    (ofPartition lam).contentSum ≤ (ofPartition κ).contentSum := by
  refine contentSum_le_of_sum_rowLen_le (by simp) fun k ↦ ?_
  have hsum (ξ : n.Partition) : ∑ i ∈ Finset.range k, (ofPartition ξ).rowLen i =
      ((ξ.parts.sort (· ≥ ·)).take k).sum := by
    rw [sum_range_rowLen_eq_card_filter_fst, ← sum_take_rowLens_eq_card_filter_fst,
      rowLens_ofPartition_eq_sort_parts]
  rw [hsum lam, hsum κ]
  exact Nat.Partition.dominates_iff.mp hdom k

end YoungDiagram

/-! ### Transposition pairs and centrality of the transposition sum -/

namespace Equiv.Perm

/-- The finite set $\mathcal{T}_n = \{(u, v) \in [n] \times [n] \mid u < v\}$ of ordered
transposition pairs on `Fin n`. -/
def transpositionPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2

/-- Explicit filter formula for `Equiv.Perm.transpositionPairs`. -/
theorem transpositionPairs_def (n : ℕ) :
    transpositionPairs n = Finset.univ.filter fun p ↦ p.1 < p.2 := (rfl)

/-- Membership in `Equiv.Perm.transpositionPairs n` is equivalent to `p.1 < p.2`. -/
@[simp, grind =] theorem mem_transpositionPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ transpositionPairs n ↔ p.1 < p.2 := by simp [transpositionPairs_def]

/-- There are $\binom{n}{2}$ ordered transposition pairs on `Fin n`. -/
@[simp, grind =]
theorem card_transpositionPairs (n : ℕ) : (transpositionPairs n).card = n.choose 2 := by
  rw [transpositionPairs_def, ← Finset.univ_product_univ, Finset.card_product_filter_lt,
    Finset.card_univ, Fintype.card_fin]

/-- The **transposition sum** $T_n = \sum_{(u, v) \in \mathcal{T}_n} (u\, v) \in R[\mathfrak{S}_n]$
over a semiring `R`. -/
noncomputable def transpositionSum (R : Type*) [Semiring R] (n : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ p ∈ transpositionPairs n, MonoidAlgebra.single (Equiv.swap p.1 p.2) 1

/-- Explicit sum formula for `Equiv.Perm.transpositionSum`. -/
theorem transpositionSum_def (R : Type*) [Semiring R] (n : ℕ) :
    transpositionSum R n =
      ∑ p ∈ transpositionPairs n, MonoidAlgebra.single (Equiv.swap p.1 p.2) 1 := (rfl)

/-- Over any semiring `R`, the Jucys–Murphy elements sum to the transposition sum:
$\sum_{k \in [n]} J_k = T_n$. -/
theorem sum_jucysMurphy_eq_transpositionSum (R : Type*) [Semiring R] (n : ℕ) :
    ∑ k : Fin n, jucysMurphy R k = transpositionSum R n := by
  rw [transpositionSum_def, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [jucysMurphy_def]
  refine Finset.sum_bij (fun i _ ↦ (i, k))
    (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
    (fun ⟨u, v⟩ hp ↦ ?_) (fun _ _ ↦ rfl)
  rcases Finset.mem_filter.mp hp with ⟨huv, rfl⟩
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_transpositionPairs_iff.mp huv⟩, rfl⟩

private theorem commute_single_transpositionSum (R : Type*) [Semiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    Commute (MonoidAlgebra.single σ (1 : R)) (transpositionSum R n) := by
  rw [Commute, SemiconjBy, transpositionSum_def, Finset.mul_sum, Finset.sum_mul]
  let ordPair (g : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Fin n × Fin n :=
    (min (g p.1) (g p.2), max (g p.1) (g p.2))
  have hord_mem (g : Equiv.Perm (Fin n)) {p : Fin n × Fin n} (hp : p ∈ transpositionPairs n) :
      ordPair g p ∈ transpositionPairs n := by
    rw [mem_transpositionPairs_iff] at hp ⊢
    rcases lt_or_gt_of_ne (g.injective.ne hp.ne) with hlt | hgt
    · simp [ordPair, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
    · simp [ordPair, min_eq_right hgt.le, max_eq_left hgt.le, hgt]
  have hinv (g : Equiv.Perm (Fin n)) {p : Fin n × Fin n} (hp : p ∈ transpositionPairs n) :
      ordPair g.symm (ordPair g p) = p := by
    rw [mem_transpositionPairs_iff] at hp
    rcases le_total (g p.1) (g p.2) with hle | hge
    · simp [ordPair, min_eq_left hle, max_eq_right hle, min_eq_left hp.le, max_eq_right hp.le]
    · simp [ordPair, min_eq_right hge, max_eq_left hge, min_comm, max_comm,
        min_eq_left hp.le, max_eq_right hp.le]
  refine Finset.sum_bij (fun p _ ↦ ordPair σ p) (fun p hp ↦ hord_mem σ hp)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by rw [← hinv σ hp₁, ← hinv σ hp₂, heq])
    (fun q hq ↦ ⟨ordPair σ.symm q, hord_mem σ.symm hq, hinv σ.symm hq⟩)
    (fun p _ ↦ ?_)
  simp only [MonoidAlgebra.single_mul_single, one_mul]
  refine congrArg (fun w ↦ MonoidAlgebra.single w (1 : R)) ?_
  rw [Equiv.mul_swap_eq_swap_mul]; congr 1
  rcases le_total (σ p.1) (σ p.2) with hle | hge
  · simp [ordPair, min_eq_left hle, max_eq_right hle]
  · simp [ordPair, min_eq_right hge, max_eq_left hge, Equiv.swap_comm]

/-- Over any commutative semiring `R`, the transposition sum $T_n$ belongs to the center
$Z(R[\mathfrak{S}_n])$. -/
theorem transpositionSum_mem_center (R : Type*) [CommSemiring R] (n : ℕ) :
    transpositionSum R n ∈ Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin n))) := by
  rw [Subalgebra.mem_center_iff]
  intro a
  induction a using MonoidAlgebra.induction_on with
  | of g => simpa only [MonoidAlgebra.of_apply] using (commute_single_transpositionSum R g).eq
  | add x y ihx ihy => rw [add_mul, mul_add, ihx, ihy]
  | smul r x ih => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ih]

end Equiv.Perm

/-! ### Specht action of the transposition sum and Frobenius's character-ratio formula -/

namespace TauCeti

open YoungTableau

/-- The **random-transpositions Fourier multiplier**
$\theta(\lambda) = \frac{n + 2\, c(\mu(\lambda))}{n^2} \in \mathbb{Q}$ at a partition
$\lambda \vdash n$ for $n \ge 1$. -/
@[nolint unusedArguments]
def randomTranspositionMultiplier {n : ℕ} [NeZero n] (lam : n.Partition) : ℚ :=
  ((n : ℚ) + 2 * (YoungDiagram.ofPartition lam).contentSum) / (n : ℚ) ^ 2

/-- Explicit formula for `TauCeti.randomTranspositionMultiplier`. -/
theorem randomTranspositionMultiplier_def {n : ℕ} [NeZero n] (lam : n.Partition) :
    randomTranspositionMultiplier lam =
      ((n : ℚ) + 2 * (YoungDiagram.ofPartition lam).contentSum) / (n : ℚ) ^ 2 := (rfl)

section TranspositionEigenvalueHelpers

attribute [local instance] YoungTableau.decidablePredMemColSubgroup

private lemma col_swap_mul_mem_rowSubgroup_iff {μ : YoungDiagram} (t : YoungTableau μ)
    {u v : Fin μ.card} (huv : u ≠ v) (q : colSubgroup t) :
    Equiv.swap u v * (q : Equiv.Perm (Fin μ.card)) ∈ rowSubgroup t ↔
      (q = 1 ∧ rowIndex t u = rowIndex t v) ∨
        ((q : Equiv.Perm (Fin μ.card)) = Equiv.swap u v ∧ colIndex t u = colIndex t v) := by
  let g : Equiv.Perm (Fin μ.card) := q
  refine ⟨fun hrow ↦ ?_, ?_⟩
  · have hfix (z : Fin μ.card) (hzu : g z ≠ u) (hzv : g z ≠ v) : g z = z := by
      have hr := mem_rowSubgroup.mp hrow z
      simp only [g, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hzu hzv] at hr
      exact rowIndex_colIndex_injective t (Prod.ext hr (mem_colSubgroup.mp q.property z))
    rcases eq_or_ne (g.symm u) u with hau | hau
    · have hqu : g u = u := by simpa using congrArg g hau.symm
      have hqv : g v = v := by
        by_contra hqv
        exact hqv (hfix v (fun h ↦ huv (g.injective (hqu.trans h.symm))) hqv)
      have hq1 : q = 1 := Subtype.ext <| Equiv.ext fun z ↦ by
        rcases eq_or_ne z u with rfl | hzu; · exact hqu
        rcases eq_or_ne z v with rfl | hzv; · exact hqv
        exact hfix z (fun h ↦ hzu (g.injective (h.trans hqu.symm)))
          (fun h ↦ hzv (g.injective (h.trans hqv.symm)))
      have hr := mem_rowSubgroup.mp (by simpa [hq1] using hrow) u
      rw [Equiv.swap_apply_left] at hr; exact Or.inl ⟨hq1, hr.symm⟩
    · have hqu_ne_u : g u ≠ u := fun h ↦ hau (by simpa using congrArg g.symm h.symm)
      have hqu : g u = v := by by_contra hne; exact hqu_ne_u (hfix u hqu_ne_u hne)
      have ha_eq_v : g.symm u = v := by
        by_contra hav
        exact absurd (hfix v (fun h ↦ hav (g.injective ((g.apply_symm_apply u).trans h.symm)))
          (fun h ↦ huv (g.injective (hqu.trans h.symm))))
          (fun h ↦ huv (g.injective (hqu.trans h.symm)))
      have hqv : g v = u := by simpa [ha_eq_v] using g.apply_symm_apply u
      have hq_swap : g = Equiv.swap u v := Equiv.ext fun z ↦ by
        rcases eq_or_ne z u with rfl | hzu; · simpa using hqu
        rcases eq_or_ne z v with rfl | hzv; · simpa using hqv
        rw [Equiv.swap_apply_of_ne_of_ne hzu hzv]
        exact hfix z (fun h ↦ hzv (g.injective (h.trans hqv.symm)))
          (fun h ↦ hzu (g.injective (h.trans hqu.symm)))
      have hc : colIndex t (g u) = colIndex t u := mem_colSubgroup.mp q.property u
      rw [hq_swap, Equiv.swap_apply_left] at hc; exact Or.inr ⟨hq_swap, hc.symm⟩
  · rintro (⟨rfl, hrow⟩ | ⟨hq_swap, _⟩)
    · simpa using swap_mem_rowSubgroup hrow
    · rw [hq_swap, Equiv.swap_mul_self]; exact one_mem _

private lemma coeff_tabloid_swap_polytabloid {μ : YoungDiagram} (t : YoungTableau μ)
    {u v : Fin μ.card} (huv : u ≠ v) :
    ((permutationModule (R := ℚ) (shapePartition μ)).ρ (Equiv.swap u v)
      (polytabloid (R := ℚ) t)).coeff (tabloid t) =
      (if rowIndex t u = rowIndex t v then (1 : ℚ) else 0) -
        (if colIndex t u = colIndex t v then (1 : ℚ) else 0) := by
  classical
  rw [polytabloid_eq_sum, map_sum, MonoidAlgebra.coeff_sum, sum_apply]
  have hterm (q : colSubgroup t) :
      ((permutationModule (R := ℚ) (shapePartition μ)).ρ (Equiv.swap u v)
        (((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : ℚ) •
          MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • tabloid t) (1 : ℚ))).coeff
        (tabloid t) =
      (if q = 1 ∧ rowIndex t u = rowIndex t v then (1 : ℚ) else 0) -
        (if (q : Equiv.Perm (Fin μ.card)) = Equiv.swap u v ∧ colIndex t u = colIndex t v
          then (1 : ℚ) else 0) := by
    rw [map_smul, Representation.ofMulAction_single, smul_smul, MonoidAlgebra.coeff_smul,
      smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hmem : Equiv.swap u v * (q : Equiv.Perm (Fin μ.card)) ∈ rowSubgroup t
    · rw [ite_eq_left (smul_tabloid_eq_self_iff.mpr hmem).symm, mul_one]
      rcases (col_swap_mul_mem_rowSubgroup_iff t huv q).mp hmem with ⟨rfl, hr⟩ | ⟨hq_swap, hc⟩
      · simp [hr, show (1 : Equiv.Perm (Fin μ.card)) ≠ Equiv.swap u v from
          fun h ↦ huv (Equiv.swap_eq_refl_iff.mp h.symm)]
      · simp [hq_swap, hc, Equiv.Perm.sign_swap huv,
          show q ≠ 1 from fun h ↦ huv (Equiv.swap_eq_refl_iff.mp (h ▸ hq_swap).symm)]
    · have hnot := mt (col_swap_mul_mem_rowSubgroup_iff t huv q).mpr hmem
      push Not at hnot
      rw [ite_eq_right (fun h ↦ hmem (smul_tabloid_eq_self_iff.mp h.symm)), mul_zero,
        ite_eq_right (fun h ↦ hnot.1 h.1 h.2), ite_eq_right (fun h ↦ hnot.2 h.1 h.2), sub_self]
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · by_cases hr : rowIndex t u = rowIndex t v <;> simp [hr]
  · by_cases hc : colIndex t u = colIndex t v
    · let q₀ : colSubgroup t := ⟨Equiv.swap u v, swap_mem_colSubgroup hc⟩
      have hq (q : colSubgroup t) :
          ((q : Equiv.Perm (Fin μ.card)) = Equiv.swap u v ∧ colIndex t u = colIndex t v) ↔
            q = q₀ := by simp [q₀, Subtype.ext_iff, hc]
      simp_rw [hq]; simp [hc]
    · simp [hc]

private lemma card_transpositionPairs_fiber {n : ℕ} (f : Fin n → ℕ) {N : ℕ}
    (hN : ∀ a, f a < N) :
    ((Equiv.Perm.transpositionPairs n).filter fun p ↦ f p.1 = f p.2).card =
      ∑ i ∈ Finset.range N, ((Finset.univ.filter fun a : Fin n ↦ f a = i).card).choose 2 := by
  rw [Finset.card_eq_sum_card_fiberwise (fun p _ ↦ Finset.mem_range.mpr (hN p.1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let S : Finset (Fin n) := Finset.univ.filter fun a ↦ f a = i
  have heq : (((Equiv.Perm.transpositionPairs n).filter fun p ↦ f p.1 = f p.2).filter
      fun p ↦ f p.1 = i) = (S ×ˢ S).filter fun p ↦ p.1 < p.2 := by
    ext ⟨a, b⟩
    simp only [S, Equiv.Perm.mem_transpositionPairs_iff, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_product, true_and]
    exact ⟨fun ⟨⟨hlt, hab⟩, hai⟩ ↦ ⟨⟨hai, hab.symm.trans hai⟩, hlt⟩,
      fun ⟨⟨hai, hbi⟩, hlt⟩ ↦ ⟨⟨hlt, hai.trans hbi.symm⟩, hai⟩⟩
  rw [heq, Finset.card_product_filter_lt]

private lemma coeff_tabloid_transpositionSum_polytabloid {μ : YoungDiagram}
    (t : YoungTableau μ) :
    ((permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
      (Equiv.Perm.transpositionSum ℚ μ.card) (polytabloid (R := ℚ) t)).coeff (tabloid t) =
      (μ.contentSum : ℚ) := by
  classical
  rw [Equiv.Perm.transpositionSum_def, map_sum, LinearMap.sum_apply,
    MonoidAlgebra.coeff_sum, sum_apply]
  have hterm : ∀ p ∈ Equiv.Perm.transpositionPairs μ.card,
      (((permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
        (MonoidAlgebra.single (Equiv.swap p.1 p.2) 1)) (polytabloid (R := ℚ) t)).coeff
          (tabloid t) =
        (if rowIndex t p.1 = rowIndex t p.2 then (1 : ℚ) else 0) -
          (if colIndex t p.1 = colIndex t p.2 then (1 : ℚ) else 0) := fun p hp ↦ by
    rw [Representation.asAlgebraHom_single_one]
    exact coeff_tabloid_swap_polytabloid t (Equiv.Perm.mem_transpositionPairs_iff.mp hp).ne
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
    card_transpositionPairs_fiber (rowIndex t) (rowIndex_lt_colLen_zero t),
    card_transpositionPairs_fiber (colIndex t)
      (fun a ↦ (colIndex_lt_rowLen t a).trans_le (μ.rowLen_anti 0 _ (Nat.zero_le _)))]
  simp_rw [card_filter_rowIndex_eq t, card_filter_colIndex_eq t]
  rw [μ.contentSum_eq_sum_choose_sub_sum_choose]; push_cast; rfl

private noncomputable def centralIntertwiningMap {G V : Type*} [Monoid G] [AddCommGroup V]
    [Module ℚ V] (ρ : Representation ℚ G V) (z : MonoidAlgebra ℚ G)
    (hz : z ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ G)) :
    Representation.IntertwiningMap ρ ρ where
  toLinearMap := ρ.asAlgebraHom z
  isIntertwining' g := by
    rw [← Representation.asAlgebraHom_single_one, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hz]

end TranspositionEigenvalueHelpers

/-- On the diagram-indexed rational Specht representation $S^\mu$, the central transposition sum
$T_{|\mu|} \in \mathbb{Q}[\mathfrak{S}_{|\mu|}]$ acts as scalar multiplication by the total cell
content $c(\mu)$. -/
theorem asAlgebraHom_transpositionSum_spechtSubrepresentation (μ : YoungDiagram) :
    (spechtSubrepresentation (R := ℚ) μ).toRepresentation.asAlgebraHom
        (Equiv.Perm.transpositionSum ℚ μ.card) =
      (μ.contentSum : ℚ) • LinearMap.id := by
  let ρ := (spechtSubrepresentation (R := ℚ) μ).toRepresentation
  obtain ⟨κ, hκ⟩ := (algebraMap_intertwiningMap_spechtSubrepresentation_bijective μ).surjective
    (centralIntertwiningMap ρ (Equiv.Perm.transpositionSum ℚ μ.card)
      (Equiv.Perm.transpositionSum_mem_center ℚ μ.card))
  have hlin : ρ.asAlgebraHom (Equiv.Perm.transpositionSum ℚ μ.card) = κ • LinearMap.id :=
    LinearMap.ext fun v ↦ by
      have hv := DFunLike.congr_fun hκ v
      rw [Representation.IntertwiningMap.algebraMap_apply,
        Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.coe_one,
        id_eq] at hv
      exact hv.symm
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  let et : (spechtSubrepresentation (R := ℚ) μ).toSubmodule :=
    ⟨polytabloid (R := ℚ) t, polytabloid_mem_spechtSubrepresentation t⟩
  have happ := congrArg (fun x : (spechtSubrepresentation (R := ℚ) μ).toSubmodule ↦
    (x : (permutationModule (R := ℚ) (shapePartition μ)).V).coeff (tabloid t))
    (DFunLike.congr_fun hlin et)
  simp only [ρ, Subrepresentation.coe_toRepresentation_asAlgebraHom_apply, et,
    LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul,
    MonoidAlgebra.coeff_smul, smul_apply, polytabloid_coeff_tabloid, smul_eq_mul,
    mul_one] at happ
  rw [coeff_tabloid_transpositionSum_polytabloid t] at happ
  rw [hlin, ← happ]

/-- On the partition-indexed rational Specht module $S^\lambda$ ($\lambda \vdash n$), the central
transposition sum $T_n \in \mathbb{Q}[\mathfrak{S}_n]$ acts as scalar multiplication by
$c(\mu(\lambda))$. -/
theorem asAlgebraHom_transpositionSum_spechtModule {n : ℕ} (lam : n.Partition) :
    Representation.asAlgebraHom (spechtModule (R := ℚ) lam).ρ
        (Equiv.Perm.transpositionSum ℚ n) =
      ((YoungDiagram.ofPartition lam).contentSum : ℚ) • LinearMap.id := by
  let e : Fin n ≃ Fin (YoungDiagram.ofPartition lam).card :=
    finCongr (YoungDiagram.card_ofPartition lam).symm
  have hcomp (x : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :
      Representation.asAlgebraHom (spechtModule (R := ℚ) lam).ρ x =
        (spechtSubrepresentation (R := ℚ)
          (YoungDiagram.ofPartition lam)).toRepresentation.asAlgebraHom
          (MonoidAlgebra.mapDomainAlgHom ℚ ℚ e.permCongrHom.toMonoidHom x) := by
    induction x using MonoidAlgebra.induction_on with
    | of g => simp [MonoidAlgebra.of_apply, e]
    | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
    | smul r a iha => rw [map_smul, map_smul, map_smul, iha]
  have hmapT : MonoidAlgebra.mapDomainAlgHom ℚ ℚ e.permCongrHom.toMonoidHom
      (Equiv.Perm.transpositionSum ℚ n) =
      Equiv.Perm.transpositionSum ℚ (YoungDiagram.ofPartition lam).card := by
    rw [Equiv.Perm.transpositionSum_def, Equiv.Perm.transpositionSum_def, map_sum]
    refine Finset.sum_bij (fun p _ ↦ (e p.1, e p.2))
      (fun p hp ↦ by
        rw [Equiv.Perm.mem_transpositionPairs_iff] at hp ⊢
        change (e p.1).val < (e p.2).val; simpa [e] using hp)
      (fun _ _ _ _ h ↦ Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2))
      (fun q hq ↦ ⟨(e.symm q.1, e.symm q.2), by
        rw [Equiv.Perm.mem_transpositionPairs_iff] at hq ⊢
        change (e.symm q.1).val < (e.symm q.2).val; simpa [e] using hq, by simp⟩)
      (fun p _ ↦ ?_)
    simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
      MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]
    refine congrArg (fun w ↦ MonoidAlgebra.single w (1 : ℚ)) (Equiv.ext fun x ↦ ?_)
    rw [Equiv.permCongr_apply]
    rcases eq_or_ne x (e p.1) with rfl | hx1; · simp
    rcases eq_or_ne x (e p.2) with rfl | hx2; · simp
    rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx1 (by simpa using congrArg e h))
        (fun h ↦ hx2 (by simpa using congrArg e h)), e.apply_symm_apply]
  rw [hcomp, hmapT]
  exact asAlgebraHom_transpositionSum_spechtSubrepresentation (YoungDiagram.ofPartition lam)

/-- **Frobenius's transposition character identity (integer form).** For every partition
$\lambda \vdash n$ and distinct indices `u ≠ v` in `Fin n`,
$\binom{n}{2} \chi^\lambda((u\, v)) = f^\lambda \cdot c(\mu(\lambda))$ in $\mathbb{Z}$. -/
theorem choose_two_mul_spechtChar_swap {n : ℕ} (lam : n.Partition) {u v : Fin n} (huv : u ≠ v) :
    (n.choose 2 : ℤ) * spechtChar lam (Equiv.swap u v) =
      (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℤ) *
        (YoungDiagram.ofPartition lam).contentSum := by
  suffices hq : ((n.choose 2 : ℤ) * spechtChar lam (Equiv.swap u v) : ℚ) =
      ((Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℤ) *
        (YoungDiagram.ofPartition lam).contentSum : ℚ) by exact_mod_cast hq
  have htr := congrArg (LinearMap.trace ℚ (spechtModule (R := ℚ) lam))
    (asAlgebraHom_transpositionSum_spechtModule lam)
  rw [map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm,
    Equiv.Perm.transpositionSum_def, map_sum, map_sum] at htr
  have hterm : ∀ p ∈ Equiv.Perm.transpositionPairs n,
      LinearMap.trace ℚ (spechtModule (R := ℚ) lam)
        (Representation.asAlgebraHom (spechtModule (R := ℚ) lam).ρ
          (MonoidAlgebra.single (Equiv.swap p.1 p.2) (1 : ℚ))) =
        (spechtChar lam (Equiv.swap u v) : ℚ) := fun p hp ↦ by
    have hconj := Equiv.Perm.isConj_swap (Equiv.Perm.mem_transpositionPairs_iff.mp hp).ne huv
    rw [Representation.asAlgebraHom_single_one]
    change (spechtModule (R := ℚ) lam).character (Equiv.swap p.1 p.2) = _
    rw [← spechtChar_cast, spechtChar_eq_of_isConj lam hconj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Equiv.Perm.card_transpositionPairs,
    nsmul_eq_mul] at htr
  push_cast; exact htr

/-- **Frobenius's character-ratio formula on transpositions.** For every partition
$\lambda \vdash n$ and distinct indices `u ≠ v` in `Fin n`,
$\frac{\chi^\lambda((u\, v))}{f^\lambda} = \frac{c(\mu(\lambda))}{\binom{n}{2}}$ in $\mathbb{Q}$. -/
theorem spechtChar_swap_div_finrank_spechtModule {n : ℕ} (lam : n.Partition) {u v : Fin n}
    (huv : u ≠ v) :
    (spechtChar lam (Equiv.swap u v) : ℚ) /
        (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℚ) =
      ((YoungDiagram.ofPartition lam).contentSum : ℚ) / (n.choose 2 : ℚ) := by
  have hn2 : 2 ≤ n := by
    have := u.isLt; have := v.isLt; have := Fin.val_ne_of_ne huv; omega
  have hch_ne : (n.choose 2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn2).ne'
  have hdim_ne : (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos (R := ℚ) lam).ne'
  rw [div_eq_div_iff hdim_ne hch_ne]
  have hid := congrArg (Int.cast (R := ℚ)) (choose_two_mul_spechtChar_swap lam huv)
  push_cast at hid; linarith

/-- **Diaconis–Shahshahani random-transpositions Fourier multiplier identity.** For every partition
$\lambda \vdash n$ and distinct indices `u ≠ v` in `Fin n`,
$\frac{1}{n} + \frac{n - 1}{n}\, \frac{\chi^\lambda((u\, v))}{f^\lambda} = \theta(\lambda)$. -/
theorem one_div_add_mul_spechtChar_swap_div_eq_randomTranspositionMultiplier {n : ℕ}
    (lam : n.Partition) {u v : Fin n} (huv : u ≠ v) :
    have : NeZero n := ⟨u.pos.ne'⟩
    (1 : ℚ) / (n : ℚ) +
        ((n : ℚ) - 1) / (n : ℚ) *
          ((spechtChar lam (Equiv.swap u v) : ℚ) /
            (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℚ)) =
      randomTranspositionMultiplier lam := by
  have : NeZero n := ⟨u.pos.ne'⟩
  change (1 : ℚ) / (n : ℚ) + ((n : ℚ) - 1) / (n : ℚ) *
      ((spechtChar lam (Equiv.swap u v) : ℚ) / (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℚ)) =
    randomTranspositionMultiplier lam
  have hn2 : 2 ≤ n := by
    have := u.isLt; have := v.isLt; have := Fin.val_ne_of_ne huv; omega
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.pos.ne'
  have hn1_ne : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  rw [spechtChar_swap_div_finrank_spechtModule lam huv, randomTranspositionMultiplier_def,
    Nat.cast_choose_two]
  field_simp [hn_ne, hn1_ne]

end TauCeti

/-! ### Concrete separating evaluations on $\mathfrak{S}_3$ -/

namespace YoungDiagram

/-- Total cell content $c((3)) = 3$ for the trivial partition $(3) \vdash 3$. -/
@[simp, grind =]
theorem contentSum_ofPartition_indiscrete_three :
    (ofPartition (_root_.Nat.Partition.indiscrete 3)).contentSum = 3 := by
  have hrow0 : (ofPartition (_root_.Nat.Partition.indiscrete 3)).rowLen 0 = 3 := by
    rw [rowLen_ofPartition, _root_.Nat.Partition.indiscrete_parts (by omega),
      Multiset.sort_singleton]; rfl
  have h2 := two_mul_contentSum_eq_sum_range (colLen_ofPartition_indiscrete_le_one 3)
  rw [Finset.sum_range_one, hrow0] at h2; omega

/-- Total cell content $c((2, 1)) = 0$ for the standard hook partition $(2, 1) \vdash 3$. -/
@[simp, grind =]
theorem contentSum_ofPartition_singletonSecondRow_one :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).contentSum = 0 := by
  have hcol : (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).colLen 0 = 2 := by
    rw [colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]; simp
  have hrow0 : (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).rowLen 0 = 2 := by
    rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; rfl
  have h2 := two_mul_contentSum_eq_sum_range hcol.le
  rw [Finset.sum_range_succ, Finset.sum_range_one, hrow0,
    rowLen_ofPartition_singletonSecondRow_one 1] at h2; omega

/-- Total cell content $c((1, 1, 1)) = -3$ for the sign partition $(1, 1, 1) \vdash 3$. -/
@[simp, grind =]
theorem contentSum_ofPartition_ones_three :
    (ofPartition (TauCeti.Nat.Partition.ones 3)).contentSum = -3 := by
  rw [contentSum_eq_rowWeight_transpose_sub, rowWeight_ofPartition_ones]
  have htr : (ofPartition (TauCeti.Nat.Partition.ones 3)).transpose.colLen 0 ≤ 1 := by
    rw [colLen_transpose]; exact rowLen_ofPartition_ones_le_one 3 0
  rw [rowWeight_eq_zero_of_colLen_le_one htr]; decide

end YoungDiagram

namespace TauCeti

/-- Separating evaluations of normalized transposition character ratios $+1$, $0$, and $-1$ on the
three irreducible Specht representations $(3)$, $(2, 1)$, and $(1, 1, 1)$ of $\mathfrak{S}_3$. -/
theorem spechtChar_swap_ratio_s3 {u v : Fin 3} (huv : u ≠ v) :
    (spechtChar (_root_.Nat.Partition.indiscrete 3) (Equiv.swap u v) : ℚ) /
        (Module.finrank ℚ (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete 3)) : ℚ) = 1 ∧
      (spechtChar (Nat.Partition.singletonSecondRow 1) (Equiv.swap u v) : ℚ) /
        (Module.finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.singletonSecondRow 1)) : ℚ) = 0 ∧
      (spechtChar (Nat.Partition.ones 3) (Equiv.swap u v) : ℚ) /
        (Module.finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.ones 3)) : ℚ) = -1 := by
  refine ⟨by rw [spechtChar_swap_div_finrank_spechtModule _ huv,
    YoungDiagram.contentSum_ofPartition_indiscrete_three]; norm_num,
    by rw [spechtChar_swap_div_finrank_spechtModule _ huv,
    YoungDiagram.contentSum_ofPartition_singletonSecondRow_one]; norm_num,
    by rw [spechtChar_swap_div_finrank_spechtModule _ huv,
    YoungDiagram.contentSum_ofPartition_ones_three]; norm_num⟩

/-- Separating evaluations of the random-transpositions Fourier multipliers $\theta((3)) = 1$,
$\theta((2, 1)) = 1 / 3$, and $\theta((1, 1, 1)) = -1 / 3$ on $\mathfrak{S}_3$. -/
theorem randomTranspositionMultiplier_s3 :
    randomTranspositionMultiplier (_root_.Nat.Partition.indiscrete 3) = 1 ∧
      randomTranspositionMultiplier (Nat.Partition.singletonSecondRow 1) = 1 / 3 ∧
      randomTranspositionMultiplier (Nat.Partition.ones 3) = -1 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [randomTranspositionMultiplier_def]; simp; norm_num)

end TauCeti
