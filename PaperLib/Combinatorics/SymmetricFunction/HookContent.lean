module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.Combinatorics.Young.HookLength.BetaNumbers
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Principal Specialization and Stanley's $q$-Hook-Content Formula

Evaluating a Schur polynomial $s_\mu(x_0, \dots, x_{n-1})$ at the geometric progression
$(1, q, q^2, \dots, q^{n-1})$ yields a closed product over the cells of the Young diagram $\mu$,
governed by the hook lengths $h_\mu(u)$, the shifted contents $n + c(u) = n + j - i$, and the row
weight statistic $b(\mu) = \sum_{(i, j) \in \mu} i$:

1. **Row weight and $q$-integers**: `YoungDiagram.rowWeight` sums the 0-indexed row coordinates of
   the cells of $\mu$, admitting row-wise ($\sum_{i < n} i \, \mu_i$) and column-wise
   ($\sum_{j < m} \binom{\mu'_j}{2}$) characterizations and relating cell contents to transposition
   via $\sum_{u \in \mu} c(u) = b(\mu') - b(\mu)$, paired with characteristic-free $q$-integers
   `QAnalogue.qInt` ($[m]_q$).
2. **$q$-hook-beta product identities**: from the row beta-number partition
   `YoungDiagram.image_betaNumber_sub_hookLength_union_image_betaNumber`, both
   $(\prod_{u \in \mu} (1 - q^{h_\mu(u)})) \prod_{i < j < n} (1 - q^{\beta_i - \beta_j})$ and
   $(\prod_{u \in \mu} (1 - q^{n + c(u)})) \prod_{i < j < n} (1 - q^{j - i})$ equal
   $\prod_{i < n} \prod_{m=1}^{\beta_i} (1 - q^m)$.
3. **Stanley's $q$-hook-content formula**: combining Jacobi's bialternant identity with Vandermonde
   evaluation of alternants in $\mathbb{Z}[X]$, cancelling $(1 - X)^{|\mu|}$, lifting to
   $\mathbb{N}[X]$, and specializing to $R$ proves the cancellation-free identity
   $s_\mu(1, q, \dots, q^{n-1}) \prod_{u \in \mu} [h_\mu(u)]_q = q^{b(\mu)} \prod_{u \in \mu}
   [n + c(u)]_q$ over every commutative semiring $R$, alongside commutative-ring, field-quotient,
   partition-indexed `TauCeti.schurPoly`, and $q = 1$ `TauCeti.BoundedSSYT` specializations.
4. **Principal specializations of $e_k$ and $h_k$**: specializing to $(1^k)$ and $(k)$ yields the
   $q$-integer product formulas for `MvPolynomial.esymm` and `MvPolynomial.hsymm`, complemented by
   explicit evaluations and non-vacuity witnesses on the hook shape $(2, 1)$ in three variables.

## Main declarations

- `YoungDiagram.rowWeight`, `YoungDiagram.rowWeight_eq_sum_mul_rowLen`,
  `YoungDiagram.rowWeight_eq_sum_choose_colLen`, `YoungDiagram.sum_cellContent_cells`,
  `YoungDiagram.rowWeight_ofPartition_ones`, `YoungDiagram.rowWeight_ofPartition_indiscrete`,
  `YoungDiagram.rowWeight_ofPartition_singletonSecondRow`: row weight statistic $b(\mu)$, row/column
  characterizations, content-sum identity, and evaluations on standard partition shapes.
- `YoungDiagram.prod_one_sub_pow_hookLength_mul_prod_betaNumber_sub`,
  `YoungDiagram.prod_one_sub_pow_content_mul_prod_sub`: $q$-hook and shifted-content beta-number
  product identities.
- `TauCeti.eval_pow_alternant`,
  `TauCeti.eval_pow_diagramSchurPoly_mul_prod_one_sub_pow_hookLength`,
  `TauCeti.eval_pow_schurPoly_mul_prod_one_sub_pow_hookLength`,
  `TauCeti.eval_pow_diagramSchurPoly_mul_prod_qInt_hookLength`,
  `TauCeti.eval_pow_schurPoly_mul_prod_qInt_hookLength`,
  `TauCeti.eval_pow_diagramSchurPoly_eq_mul_prod_div`,
  `TauCeti.eval_pow_schurPoly_eq_mul_prod_div`,
  `TauCeti.eval_pow_diagramSchurPoly_eq_mul_prod_one_sub_pow_div`: Vandermonde evaluation of
  alternants and Stanley's $q$-hook-content formula across rings, semirings, and fields.
- `TauCeti.card_boundedSSYT_mul_prod_hookLength`,
  `TauCeti.eval_one_diagramSchurPoly_eq_prod_div`, `TauCeti.eval_one_schurPoly_eq_prod_div`:
  $q = 1$ hook-content enumeration of bounded semistandard Young tableaux.
- `TauCeti.eval_pow_esymm_mul_prod_qInt`, `TauCeti.eval_pow_esymm_eq_mul_prod_div`,
  `TauCeti.eval_pow_hsymm_mul_prod_qInt`, `TauCeti.eval_pow_hsymm_eq_prod_div`: principal
  specializations of elementary and complete homogeneous symmetric polynomials.
- `TauCeti.card_boundedSSYT_three_singletonSecondRow_one`,
  `TauCeti.eval_two_pow_diagramSchurPoly_three_singletonSecondRow_one`,
  `TauCeti.exists_qInt_hookLength_ne_zero_and_eq_zero_rat`: concrete evaluations and non-vacuity
  witnesses on the hook shape $(2, 1)$.

## References

* Stephan Pfannerer, *A Refinement of the Murnaghan-Nakayama Rule by Descents for Border Strip
  Tableaux*, arXiv:2105.13750 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### Row weight statistic on Young diagrams -/

namespace YoungDiagram

/-- The **row weight** $b(\mu) = \sum_{(i, j) \in \mu} i$ of a Young diagram `μ`: the sum of the
0-indexed row coordinates over all cells of `μ`. -/
def rowWeight (μ : YoungDiagram) : ℕ :=
  ∑ c ∈ μ.cells, c.1

/-- Explicit sum formula for `YoungDiagram.rowWeight` over `μ.cells`. -/
theorem rowWeight_def (μ : YoungDiagram) : μ.rowWeight = ∑ c ∈ μ.cells, c.1 :=
  (rfl)

/-- The empty Young diagram has row weight `0`. -/
@[simp, grind =]
theorem rowWeight_bot : (⊥ : YoungDiagram).rowWeight = 0 := by
  simp [rowWeight_def]

private theorem sum_cells_eq_sum_range_col {M : Type*} [AddCommMonoid M] (μ : YoungDiagram) {m : ℕ}
    (hm : μ.rowLen 0 ≤ m) (f : ℕ × ℕ → M) :
    ∑ c ∈ μ.cells, f c = ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (μ.colLen j), f (i, j) := by
  have hmaps : ∀ c ∈ μ.cells, c.2 ∈ Finset.range m := fun ⟨a, _⟩ hc ↦
    Finset.mem_range.mpr
      (((mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 a a.zero_le)).trans_le hm)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← _root_.YoungDiagram.col, _root_.YoungDiagram.col_eq_prod, Finset.sum_product]
  simp only [Finset.sum_singleton]

/-- Partitioning the cells of `μ` by rows expresses the row weight $b(\mu)$ as
$\sum_{i=0}^{n-1} i \, \mu_i$ for every row bound `n ≥ μ.colLen 0`. -/
theorem rowWeight_eq_sum_mul_rowLen {μ : YoungDiagram} {n : ℕ} (hn : μ.colLen 0 ≤ n) :
    μ.rowWeight = ∑ i ∈ Finset.range n, i * μ.rowLen i := by
  rw [rowWeight_def, sum_cells_eq_sum_range μ hn]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Nat.mul_comm]

/-- Row characterization of `YoungDiagram.rowWeight` summed up to `μ.colLen 0`. -/
theorem rowWeight_eq_sum_range_colLen_zero (μ : YoungDiagram) :
    μ.rowWeight = ∑ i ∈ Finset.range (μ.colLen 0), i * μ.rowLen i :=
  μ.rowWeight_eq_sum_mul_rowLen le_rfl

/-- Partitioning the cells of `μ` by columns expresses the row weight $b(\mu)$ as
$\sum_{j=0}^{m-1} \binom{\mu'_j}{2}$ for every column bound `m ≥ μ.rowLen 0`. -/
theorem rowWeight_eq_sum_choose_colLen {μ : YoungDiagram} {m : ℕ} (hm : μ.rowLen 0 ≤ m) :
    μ.rowWeight = ∑ j ∈ Finset.range m, (μ.colLen j).choose 2 := by
  rw [rowWeight_def, sum_cells_eq_sum_range_col μ hm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_range_id, Nat.choose_two_right]

/-- Column characterization of `YoungDiagram.rowWeight` summed up to `μ.rowLen 0`. -/
theorem rowWeight_eq_sum_range_rowLen_zero (μ : YoungDiagram) :
    μ.rowWeight = ∑ j ∈ Finset.range (μ.rowLen 0), (μ.colLen j).choose 2 :=
  μ.rowWeight_eq_sum_choose_colLen le_rfl

/-- Summing the column coordinates over `μ.cells` computes the row weight of `μ.transpose`. -/
theorem sum_cells_snd_eq_rowWeight_transpose (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, c.2 = μ.transpose.rowWeight := by
  rw [rowWeight_def]
  exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (by simp) (by simp)

/-- The sum of the cell contents $c(i, j) = j - i$ over `μ.cells` equals $b(\mu') - b(\mu)$. -/
theorem sum_cellContent_cells (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, cellContent c = (μ.transpose.rowWeight : ℤ) - μ.rowWeight := by
  simp only [cellContent_def, Finset.sum_sub_distrib]
  rw [← Nat.cast_sum, ← Nat.cast_sum, sum_cells_snd_eq_rowWeight_transpose, ← rowWeight_def]

/-- A Young diagram with at most one row has row weight `0`. -/
theorem rowWeight_eq_zero_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    μ.rowWeight = 0 := by
  rw [rowWeight_eq_sum_mul_rowLen h, Finset.sum_range_one, zero_mul]

/-- The single-column partition $(1^k)$ has row weight $\binom{k}{2}$. -/
@[simp, grind =]
theorem rowWeight_ofPartition_ones (k : ℕ) :
    (ofPartition (TauCeti.Nat.Partition.ones k)).rowWeight = k.choose 2 := by
  rw [rowWeight_eq_sum_choose_colLen (rowLen_ofPartition_ones_le_one k 0),
    Finset.sum_range_one, colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
    Multiset.card_replicate]

/-- The single-row partition $(k)$ has row weight `0`. -/
@[simp, grind =]
theorem rowWeight_ofPartition_indiscrete (k : ℕ) :
    (ofPartition (Nat.Partition.indiscrete k)).rowWeight = 0 :=
  rowWeight_eq_zero_of_colLen_le_one (colLen_ofPartition_indiscrete_le_one k)

/-- The two-row hook partition $(k + 1, 1)$ has row weight `1`. -/
@[simp, grind =]
theorem rowWeight_ofPartition_singletonSecondRow (k : ℕ) :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow k)).rowWeight = 1 := by
  have hcol : (ofPartition (TauCeti.Nat.Partition.singletonSecondRow k)).colLen 0 = 2 := by
    rw [colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]; simp
  rw [rowWeight_eq_sum_mul_rowLen hcol.le, Finset.sum_range_succ, Finset.sum_range_one,
    zero_mul, zero_add, one_mul, rowLen_ofPartition_singletonSecondRow_one]

/-! ### $q$-hook-beta product identities -/

section QHookBetaProduct

variable {R : Type*} [CommRing R] {μ : YoungDiagram} {n : ℕ}

/-- **$q$-hook product identity via beta-numbers.** For a Young diagram `μ` with at most `n` rows
(`μ.colLen 0 ≤ n`) and any `q` in a commutative ring `R`, the product of `1 - q ^ μ.hookLength c`
over `μ.cells` times `∏_{0 ≤ i < j < n} (1 - q ^ (βᵢ - βⱼ))` equals
`∏ i ∈ Finset.range n, ∏ m ∈ Finset.range (μ.betaNumber n i), (1 - q ^ (m + 1))`. -/
theorem prod_one_sub_pow_hookLength_mul_prod_betaNumber_sub (hμ : μ.colLen 0 ≤ n) (q : R) :
    (∏ c ∈ μ.cells, (1 - q ^ μ.hookLength c)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          (1 - q ^ (μ.betaNumber n i - μ.betaNumber n j))) =
      ∏ i ∈ Finset.range n, ∏ m ∈ Finset.range (μ.betaNumber n i), (1 - q ^ (m + 1)) := by
  rw [prod_cells_eq_prod_range μ hμ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  set L := μ.betaNumber n i
  have hrefl : ∏ m ∈ Finset.range L, (1 - q ^ (m + 1)) =
      ∏ m ∈ Finset.range L, (1 - q ^ (L - m)) := by
    rw [← Finset.prod_range_reflect (fun m ↦ 1 - q ^ (m + 1)) L]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm' : m < L := Finset.mem_range.mp hm
    exact congrArg (fun e ↦ 1 - q ^ e) (by omega)
  have hdisj : Disjoint
      ((Finset.range (μ.rowLen i)).image fun c ↦ L - μ.hookLength (i, c))
      ((Finset.Ico (i + 1) n).image (μ.betaNumber n)) := by
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    rintro m ⟨c, hc, rfl⟩ ⟨j, ⟨-, hj⟩, hmj⟩
    exact betaNumber_sub_hookLength_ne_betaNumber hc hj hmj.symm
  have hinj1 : Set.InjOn (fun c ↦ L - μ.hookLength (i, c)) ↑(Finset.range (μ.rowLen i)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hla := hookLength_le_betaNumber ((μ.colLen_anti 0 a a.zero_le).trans hμ) ha
    have hlb := hookLength_le_betaNumber ((μ.colLen_anti 0 b b.zero_le).trans hμ) hb
    have hEq : μ.hookLength (i, a) = μ.hookLength (i, b) := by dsimp only at hab; omega
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hEq (μ.hookLength_lt_hookLength_of_col_lt (mem_iff_lt_rowLen.mpr hb) hlt).ne'
    · rfl
    · exact absurd hEq (μ.hookLength_lt_hookLength_of_col_lt (mem_iff_lt_rowLen.mpr ha) hgt).ne
  have hinj2 : Set.InjOn (μ.betaNumber n) ↑(Finset.Ico (i + 1) n) := by
    refine (μ.injOn_betaNumber n).mono fun j hj ↦ ?_
    simp only [Finset.coe_Ico, Set.mem_Ico] at hj
    exact Set.mem_Iio.mpr hj.2
  rw [hrefl, ← image_betaNumber_sub_hookLength_union_image_betaNumber hμ,
    Finset.prod_union hdisj, Finset.prod_image hinj1, Finset.prod_image hinj2]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c hc ↦ ?_) rfl
  have hle := hookLength_le_betaNumber ((μ.colLen_anti 0 c c.zero_le).trans hμ)
    (Finset.mem_range.mp hc)
  exact congrArg (fun e ↦ 1 - q ^ e) (by omega)

/-- **$q$-shifted-content product identity via beta-numbers.** For a Young diagram `μ` with at most
`n` rows (`μ.colLen 0 ≤ n`) and any `q` in a commutative ring `R`, the product of
`1 - q ^ (n + c.2 - c.1)` over `μ.cells` times `∏_{0 ≤ i < j < n} (1 - q ^ (j - i))` equals
`∏ i ∈ Finset.range n, ∏ m ∈ Finset.range (μ.betaNumber n i), (1 - q ^ (m + 1))`. -/
theorem prod_one_sub_pow_content_mul_prod_sub (hμ : μ.colLen 0 ≤ n) (q : R) :
    (∏ c ∈ μ.cells, (1 - q ^ (n + c.2 - c.1))) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, (1 - q ^ (j - i))) =
      ∏ i ∈ Finset.range n, ∏ m ∈ Finset.range (μ.betaNumber n i), (1 - q ^ (m + 1)) := by
  rw [prod_cells_eq_prod_range μ hμ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < n := Finset.mem_range.mp hi
  have hlen : μ.betaNumber n i = (n - 1 - i) + μ.rowLen i := by rw [betaNumber_def, Nat.add_comm]
  rw [hlen, Finset.prod_range_add (fun m ↦ 1 - q ^ (m + 1)) (n - 1 - i) (μ.rowLen i), mul_comm]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ ↦
    congrArg (fun e ↦ 1 - q ^ e) (by omega))
  rw [Finset.prod_Ico_eq_prod_range]
  exact Finset.prod_congr (congrArg Finset.range (by omega)) fun m _ ↦
    congrArg (fun e ↦ 1 - q ^ e) (by omega)

end QHookBetaProduct

end YoungDiagram

/-! ### Characteristic-free $q$-integers and Stanley's $q$-hook-content formula -/

namespace TauCeti

open Finset MvPolynomial

open QAnalogue (qInt)

/-! ### Vandermonde evaluation of alternants and universal polynomial helpers -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Evaluating the alternant $a_\alpha(x_0, \dots, x_{n-1}) = \det(x_k^{\alpha_j})$ at the geometric
progression $x_k = q^k$ gives the Vandermonde product $\prod_{0 \le i < j < n} (q^{\alpha_j} -
q^{\alpha_i})$ in any commutative ring `R`. -/
theorem eval_pow_alternant {n : ℕ} (α : Fin n → ℕ) (q : R) :
    MvPolynomial.eval (fun k : Fin n ↦ q ^ (k : ℕ)) (alternant (Fin n) R α) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (q ^ α j - q ^ α i) := by
  rw [alternant_def, RingHom.map_det, ← Matrix.det_vandermonde (fun j : Fin n ↦ q ^ α j),
    ← Matrix.det_transpose]
  congr 1; ext k j; simp [Matrix.vandermonde, ← pow_mul, Nat.mul_comm]

private theorem sum_Ioi_fin_eq_sum_range_mul (n : ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f j = ∑ j ∈ Finset.range n, j * f j := by
  have h1 : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f j = ∑ j : Fin n, ∑ i ∈ Finset.Iio j, f j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
    · intro p hp
      simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
        true_and] using hp
  rw [h1, ← Fin.sum_univ_eq_sum_range (fun j ↦ j * f j) n]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private theorem eval_pow_alternant_of_antitone {n : ℕ} (β : ℕ → ℕ)
    (hβ : ∀ {i j : ℕ}, i < j → j < n → β j ≤ β i) (q : R) :
    MvPolynomial.eval (fun k : Fin n ↦ q ^ (k : ℕ)) (alternant (Fin n) R (fun k ↦ β k)) =
      q ^ (∑ j ∈ Finset.range n, j * β j) *
        ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, (1 - q ^ (β i - β j)) := by
  rw [eval_pow_alternant]
  have hfac : ∀ (i j : Fin n), j ∈ Finset.Ioi i →
      q ^ β j - q ^ β i = q ^ β j * (1 - q ^ (β i - β j)) := fun i j hj ↦ by
    have hle := hβ (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)) j.isLt
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hle]
  have hsplit : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (q ^ β j - q ^ β i)) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, q ^ β j) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - q ^ (β i - β j))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (hfac i)
  rw [hsplit]
  congr 1
  · simp_rw [Finset.prod_pow_eq_pow_sum]
    rw [← sum_Ioi_fin_eq_sum_range_mul]
  · rw [← Fin.prod_univ_eq_prod_range
      (fun i ↦ ∏ j ∈ Finset.Ico (i + 1) n, (1 - q ^ (β i - β j))) n]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hIco : Finset.Ico ((i : ℕ) + 1) n = Finset.Ioo (i : ℕ) n := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega
    rw [hIco, ← Fin.map_valEmbedding_Ioi, Finset.prod_map]; rfl

private theorem one_sub_X_pow_ne_zero {m : ℕ} (hm : 0 < m) :
    (1 - (Polynomial.X : Polynomial ℤ) ^ m) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h
  simp [hm.ne] at hc

private theorem map_eval_diagramSchurPoly {S T : Type*} [CommSemiring S] [CommSemiring T]
    {F : Type*} [FunLike F S T] [RingHomClass F S T] (f : F) (n : ℕ) (μ : YoungDiagram)
    (y : Fin n → S) :
    f (MvPolynomial.eval y (diagramSchurPoly n S μ)) =
      MvPolynomial.eval (fun k ↦ f (y k)) (diagramSchurPoly n T μ) := by
  rw [eval_diagramSchurPoly, eval_diagramSchurPoly, map_sum]
  refine Finset.sum_congr rfl fun tab _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun k _ ↦ map_pow f (y k) _

private theorem eval_X_pow_diagramSchurPoly_int {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    MvPolynomial.eval (fun k : Fin n ↦ (Polynomial.X : Polynomial ℤ) ^ (k : ℕ))
        (diagramSchurPoly n (Polynomial ℤ) μ) *
      ∏ c ∈ μ.cells, (1 - (Polynomial.X : Polynomial ℤ) ^ μ.hookLength c) =
      (Polynomial.X : Polynomial ℤ) ^ μ.rowWeight *
        ∏ c ∈ μ.cells, (1 - (Polynomial.X : Polynomial ℤ) ^ (n + c.2 - c.1)) := by
  set X : Polynomial ℤ := Polynomial.X
  set S := ∑ j ∈ Finset.range n, j * (n - 1 - j)
  set P := ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, (1 - X ^ (j - i))
  have hδ : MvPolynomial.eval (fun k : Fin n ↦ X ^ (k : ℕ))
      (alternant (Fin n) (Polynomial ℤ) (fun k ↦ n - 1 - (k : ℕ))) = X ^ S * P := by
    rw [eval_pow_alternant_of_antitone (fun k ↦ n - 1 - k) (fun hij _ ↦ by omega) X]
    refine congrArg (X ^ S * ·) (Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦
      congrArg (fun e ↦ 1 - X ^ e) ?_)
    obtain ⟨hij, hjn⟩ := Finset.mem_Ico.mp hj; omega
  have hβ : MvPolynomial.eval (fun k : Fin n ↦ X ^ (k : ℕ))
      (alternant (Fin n) (Polynomial ℤ) (fun k ↦ μ.betaNumber n k)) =
      X ^ μ.rowWeight * X ^ S *
        ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          (1 - X ^ (μ.betaNumber n i - μ.betaNumber n j)) := by
    rw [eval_pow_alternant_of_antitone (μ.betaNumber n)
      (fun hij hjn ↦ (μ.betaNumber_lt_betaNumber hij hjn).le) X]
    have hexp : ∑ j ∈ Finset.range n, j * μ.betaNumber n j = μ.rowWeight + S := by
      rw [μ.rowWeight_eq_sum_mul_rowLen hμ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [YoungDiagram.betaNumber_def, Nat.mul_add]
    rw [hexp, pow_add]
  have hD_ne : X ^ S * P ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ?_
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    obtain ⟨hij, -⟩ := Finset.mem_Ico.mp hj
    exact one_sub_X_pow_ne_zero (by omega)
  have hbialt := congrArg (MvPolynomial.eval (fun k : Fin n ↦ X ^ (k : ℕ)))
    (diagramSchurPoly_mul_alternant (R := Polynomial ℤ) n μ hμ)
  rw [map_mul, hδ, hβ] at hbialt
  refine mul_right_cancel₀ hD_ne ?_
  calc
    (MvPolynomial.eval (fun k : Fin n ↦ X ^ (k : ℕ)) (diagramSchurPoly n (Polynomial ℤ) μ) *
        ∏ c ∈ μ.cells, (1 - X ^ μ.hookLength c)) * (X ^ S * P)
      = (MvPolynomial.eval (fun k : Fin n ↦ X ^ (k : ℕ)) (diagramSchurPoly n (Polynomial ℤ) μ) *
          (X ^ S * P)) * ∏ c ∈ μ.cells, (1 - X ^ μ.hookLength c) := by ring
    _ = X ^ μ.rowWeight * X ^ S *
          ((∏ c ∈ μ.cells, (1 - X ^ μ.hookLength c)) *
            ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
              (1 - X ^ (μ.betaNumber n i - μ.betaNumber n j))) := by rw [hbialt]; ring
    _ = X ^ μ.rowWeight * X ^ S * ((∏ c ∈ μ.cells, (1 - X ^ (n + c.2 - c.1))) * P) := by
        rw [YoungDiagram.prod_one_sub_pow_hookLength_mul_prod_betaNumber_sub hμ X,
          YoungDiagram.prod_one_sub_pow_content_mul_prod_sub hμ X]
    _ = (X ^ μ.rowWeight * ∏ c ∈ μ.cells, (1 - X ^ (n + c.2 - c.1))) * (X ^ S * P) := by ring

/-- **Stanley's $q$-hook-content formula ($(1 - q^m)$-form).** For a Young diagram `μ` with at most
`n` rows (`μ.colLen 0 ≤ n`) and any element `q` of a commutative ring `R`,
$s_\mu(1, q, \dots, q^{n-1}) \prod_{u \in \mu} (1 - q^{h_\mu(u)}) =
q^{b(\mu)} \prod_{u \in \mu} (1 - q^{n + c(u)})$. -/
theorem eval_pow_diagramSchurPoly_mul_prod_one_sub_pow_hookLength {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (q : R) :
    MvPolynomial.eval (fun k : Fin n ↦ q ^ (k : ℕ)) (diagramSchurPoly n R μ) *
        ∏ c ∈ μ.cells, (1 - q ^ μ.hookLength c) =
      q ^ μ.rowWeight * ∏ c ∈ μ.cells, (1 - q ^ (n + c.2 - c.1)) := by
  have h := congrArg (Polynomial.aeval q : Polynomial ℤ →ₐ[ℤ] R)
    (eval_X_pow_diagramSchurPoly_int hμ)
  rw [map_mul, map_mul, map_eval_diagramSchurPoly] at h
  simpa using h

/-- **Stanley's $q$-hook-content formula for partitions ($(1 - q^m)$-form).** For a partition `lam`
with at most `n` parts (`lam.parts.card ≤ n`) and any `q` in a commutative ring `R`, evaluating
`schurPoly (Fin n) R lam` at `k ↦ q ^ k` satisfies the $(1 - q^m)$-hook-content identity on
`YoungDiagram.ofPartition lam`. -/
theorem eval_pow_schurPoly_mul_prod_one_sub_pow_hookLength {n m : ℕ} (lam : m.Partition)
    (hlam : lam.parts.card ≤ n) (q : R) :
    MvPolynomial.eval (fun k : Fin n ↦ q ^ (k : ℕ)) (schurPoly (Fin n) R lam) *
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          (1 - q ^ (YoungDiagram.ofPartition lam).hookLength c) =
      q ^ (YoungDiagram.ofPartition lam).rowWeight *
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells, (1 - q ^ (n + c.2 - c.1)) := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]
  exact eval_pow_diagramSchurPoly_mul_prod_one_sub_pow_hookLength
    ((YoungDiagram.colLen_zero_ofPartition lam).trans_le hlam) q

end CommRing

/-! ### Cancellation-free $q$-integer form over commutative semirings -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

private theorem eval_X_pow_diagramSchurPoly_qInt_nat {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    MvPolynomial.eval (fun k : Fin n ↦ (Polynomial.X : Polynomial ℕ) ^ (k : ℕ))
        (diagramSchurPoly n (Polynomial ℕ) μ) *
      ∏ c ∈ μ.cells, qInt (Polynomial.X : Polynomial ℕ) (μ.hookLength c) =
      (Polynomial.X : Polynomial ℕ) ^ μ.rowWeight *
        ∏ c ∈ μ.cells, qInt (Polynomial.X : Polynomial ℕ) (n + c.2 - c.1) := by
  set Xℤ : Polynomial ℤ := Polynomial.X
  have hfac : ∀ g : ℕ × ℕ → ℕ, ∏ c ∈ μ.cells, (1 - Xℤ ^ g c) =
      (1 - Xℤ) ^ μ.card * ∏ c ∈ μ.cells, qInt Xℤ (g c) := fun g ↦ by
    simp_rw [← QAnalogue.one_sub_mul_qInt Xℤ]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← _root_.YoungDiagram.card]
  have hZ := eval_X_pow_diagramSchurPoly_int hμ
  rw [hfac μ.hookLength, hfac (fun c ↦ n + c.2 - c.1)] at hZ
  have hpow_ne : (1 - Xℤ) ^ μ.card ≠ 0 :=
    pow_ne_zero _ (by simpa using one_sub_X_pow_ne_zero Nat.one_pos)
  have hZ_qInt : MvPolynomial.eval (fun k : Fin n ↦ Xℤ ^ (k : ℕ))
        (diagramSchurPoly n (Polynomial ℤ) μ) *
      ∏ c ∈ μ.cells, qInt Xℤ (μ.hookLength c) =
      Xℤ ^ μ.rowWeight * ∏ c ∈ μ.cells, qInt Xℤ (n + c.2 - c.1) := by
    refine mul_right_cancel₀ hpow_ne ?_
    calc
      (MvPolynomial.eval (fun k : Fin n ↦ Xℤ ^ (k : ℕ)) (diagramSchurPoly n (Polynomial ℤ) μ) *
          ∏ c ∈ μ.cells, qInt Xℤ (μ.hookLength c)) * (1 - Xℤ) ^ μ.card
        = MvPolynomial.eval (fun k : Fin n ↦ Xℤ ^ (k : ℕ)) (diagramSchurPoly n (Polynomial ℤ) μ) *
            ((1 - Xℤ) ^ μ.card * ∏ c ∈ μ.cells, qInt Xℤ (μ.hookLength c)) := by ring
      _ = Xℤ ^ μ.rowWeight * ((1 - Xℤ) ^ μ.card * ∏ c ∈ μ.cells, qInt Xℤ (n + c.2 - c.1)) := hZ
      _ = (Xℤ ^ μ.rowWeight * ∏ c ∈ μ.cells, qInt Xℤ (n + c.2 - c.1)) *
            (1 - Xℤ) ^ μ.card := by ring
  refine Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
  change (Polynomial.mapRingHom (Nat.castRingHom ℤ)) _ =
    (Polynomial.mapRingHom (Nat.castRingHom ℤ)) _
  rw [map_mul, map_mul, map_eval_diagramSchurPoly, map_pow, map_prod, map_prod]
  simpa [QAnalogue.map_qInt] using hZ_qInt

/-- **Stanley's $q$-hook-content formula ($q$-integer form).** For a Young diagram `μ` with at most
`n` rows (`μ.colLen 0 ≤ n`) and any element `q` of a commutative semiring `R`,
$s_\mu(1, q, \dots, q^{n-1}) \prod_{u \in \mu} [h_\mu(u)]_q =
q^{b(\mu)} \prod_{u \in \mu} [n + c(u)]_q$. -/
theorem eval_pow_diagramSchurPoly_mul_prod_qInt_hookLength {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (q : R) :
    MvPolynomial.eval (fun k : Fin n ↦ q ^ (k : ℕ)) (diagramSchurPoly n R μ) *
        ∏ c ∈ μ.cells, qInt q (μ.hookLength c) =
      q ^ μ.rowWeight * ∏ c ∈ μ.cells, qInt q (n + c.2 - c.1) := by
  let f : Polynomial ℕ →+* R := Polynomial.eval₂RingHom (Nat.castRingHom R) q
  have h := congrArg f (eval_X_pow_diagramSchurPoly_qInt_nat hμ)
  rw [map_mul, map_mul, map_eval_diagramSchurPoly, map_pow, map_prod, map_prod] at h
  simpa [f, QAnalogue.map_qInt] using h

/-- **Stanley's $q$-hook-content formula for partitions ($q$-integer form).** For a partition `lam`
with at most `n` parts (`lam.parts.card ≤ n`) and any `q` in a commutative semiring `R`, evaluating
`schurPoly (Fin n) R lam` at `k ↦ q ^ k` satisfies the cancellation-free $q$-integer hook-content
identity on `YoungDiagram.ofPartition lam`. -/
theorem eval_pow_schurPoly_mul_prod_qInt_hookLength {n m : ℕ} (lam : m.Partition)
    (hlam : lam.parts.card ≤ n) (q : R) :
    MvPolynomial.eval (fun k : Fin n ↦ q ^ (k : ℕ)) (schurPoly (Fin n) R lam) *
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          qInt q ((YoungDiagram.ofPartition lam).hookLength c) =
      q ^ (YoungDiagram.ofPartition lam).rowWeight *
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells, qInt q (n + c.2 - c.1) := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]
  exact eval_pow_diagramSchurPoly_mul_prod_qInt_hookLength
    ((YoungDiagram.colLen_zero_ofPartition lam).trans_le hlam) q

end CommSemiring

/-! ### Field quotient forms and $q = 1$ tableau enumeration -/

section Field

variable {K : Type*} [Field K]

/-- **Quotient form of Stanley's $q$-hook-content formula ($q$-integers).** Over a field `K`, for a
Young diagram `μ` with at most `n` rows (`μ.colLen 0 ≤ n`) and any `q : K` whose hook $q$-integers
`[h_μ(c)]_q` are nonzero for all `c ∈ μ.cells`,
$s_\mu(1, q, \dots, q^{n-1}) = q^{b(\mu)} \prod_{u \in \mu} \frac{[n + c(u)]_q}{[h_\mu(u)]_q}$. -/
theorem eval_pow_diagramSchurPoly_eq_mul_prod_div {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) {q : K} (hq : ∀ c ∈ μ.cells, qInt q (μ.hookLength c) ≠ 0) :
    MvPolynomial.eval (fun k : Fin n ↦ q ^ (k : ℕ)) (diagramSchurPoly n K μ) =
      q ^ μ.rowWeight * ∏ c ∈ μ.cells, (qInt q (n + c.2 - c.1) / qInt q (μ.hookLength c)) := by
  have hprod : ∏ c ∈ μ.cells, qInt q (μ.hookLength c) ≠ 0 := Finset.prod_ne_zero_iff.mpr hq
  rw [Finset.prod_div_distrib, ← mul_div_assoc, eq_div_iff hprod,
    eval_pow_diagramSchurPoly_mul_prod_qInt_hookLength hμ q]

/-- **Quotient form of Stanley's $q$-hook-content formula for partitions.** Over a field `K`, for a
partition `lam` with `lam.parts.card ≤ n` and any `q : K` with nonvanishing hook $q$-integers on
`YoungDiagram.ofPartition lam`, `schurPoly (Fin n) K lam` at `k ↦ q ^ k` equals
$q^{b(\lambda)} \prod_{u \in \lambda} \frac{[n + c(u)]_q}{[h_\lambda(u)]_q}$. -/
theorem eval_pow_schurPoly_eq_mul_prod_div {n m : ℕ} (lam : m.Partition)
    (hlam : lam.parts.card ≤ n) {q : K}
    (hq : ∀ c ∈ (YoungDiagram.ofPartition lam).cells,
      qInt q ((YoungDiagram.ofPartition lam).hookLength c) ≠ 0) :
    MvPolynomial.eval (fun k : Fin n ↦ q ^ (k : ℕ)) (schurPoly (Fin n) K lam) =
      q ^ (YoungDiagram.ofPartition lam).rowWeight *
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          (qInt q (n + c.2 - c.1) / qInt q ((YoungDiagram.ofPartition lam).hookLength c)) := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]
  exact eval_pow_diagramSchurPoly_eq_mul_prod_div
    ((YoungDiagram.colLen_zero_ofPartition lam).trans_le hlam) hq

/-- **Quotient form of Stanley's $q$-hook-content formula ($(1 - q^m)$-form).** Over a field `K`,
for `μ.colLen 0 ≤ n` and any `q : K` such that `1 - q ^ μ.hookLength c ≠ 0` for all `c ∈ μ.cells`,
$s_\mu(1, q, \dots, q^{n-1}) = q^{b(\mu)} \prod_{u \in \mu}
\frac{1 - q^{n + c(u)}}{1 - q^{h_\mu(u)}}$. -/
theorem eval_pow_diagramSchurPoly_eq_mul_prod_one_sub_pow_div {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) {q : K} (hq : ∀ c ∈ μ.cells, 1 - q ^ μ.hookLength c ≠ 0) :
    MvPolynomial.eval (fun k : Fin n ↦ q ^ (k : ℕ)) (diagramSchurPoly n K μ) =
      q ^ μ.rowWeight * ∏ c ∈ μ.cells, ((1 - q ^ (n + c.2 - c.1)) / (1 - q ^ μ.hookLength c)) := by
  have hprod : ∏ c ∈ μ.cells, (1 - q ^ μ.hookLength c) ≠ 0 := Finset.prod_ne_zero_iff.mpr hq
  rw [Finset.prod_div_distrib, ← mul_div_assoc, eq_div_iff hprod,
    eval_pow_diagramSchurPoly_mul_prod_one_sub_pow_hookLength hμ q]

end Field

/-- **Hook-content formula for bounded semistandard Young tableaux ($q = 1$).** For a Young diagram
`μ` with at most `n` rows (`μ.colLen 0 ≤ n`), the number of semistandard Young tableaux of shape `μ`
with entries in `{0, …, n - 1}` times `∏ c ∈ μ.cells, μ.hookLength c` equals
`∏ c ∈ μ.cells, (n + c.2 - c.1)`. -/
theorem card_boundedSSYT_mul_prod_hookLength {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    Nat.card (BoundedSSYT n μ) * ∏ c ∈ μ.cells, μ.hookLength c =
      ∏ c ∈ μ.cells, (n + c.2 - c.1) := by
  simpa using eval_pow_diagramSchurPoly_mul_prod_qInt_hookLength (R := ℕ) hμ 1

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

/-- **All-ones specialization of `TauCeti.diagramSchurPoly`.** Over a characteristic-zero field `K`,
for a Young diagram `μ` with `μ.colLen 0 ≤ n`, evaluating `diagramSchurPoly n K μ` at `1` gives
$\prod_{(i, j) \in \mu} \frac{n + j - i}{h_\mu(i, j)}$. -/
theorem eval_one_diagramSchurPoly_eq_prod_div {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    MvPolynomial.eval 1 (diagramSchurPoly n K μ) =
      ∏ c ∈ μ.cells, (((n : K) + c.2 - c.1) / μ.hookLength c) := by
  have h1 : (1 : Fin n → K) = fun k : Fin n ↦ (1 : K) ^ (k : ℕ) :=
    funext fun k ↦ (one_pow (k : ℕ)).symm
  rw [h1, eval_pow_diagramSchurPoly_eq_mul_prod_div hμ (fun c _ ↦ by
    rw [QAnalogue.qInt_one_left]
    exact Nat.cast_ne_zero.mpr (μ.hookLength_pos c).ne'), one_pow, one_mul]
  refine Finset.prod_congr rfl fun c hc ↦ ?_
  have hc' : c.1 < n := (YoungDiagram.lt_colLen_zero_of_mem hc).trans_le hμ
  rw [QAnalogue.qInt_one_left, QAnalogue.qInt_one_left,
    Nat.cast_sub (by omega : c.1 ≤ n + c.2), Nat.cast_add]

/-- **All-ones specialization of `TauCeti.schurPoly`.** Over a characteristic-zero field `K`, for a
partition `lam` with `lam.parts.card ≤ n`, evaluating `schurPoly (Fin n) K lam` at `1` gives
$\prod_{(i, j) \in \lambda} \frac{n + j - i}{h_\lambda(i, j)}$. -/
theorem eval_one_schurPoly_eq_prod_div {n m : ℕ} (lam : m.Partition) (hlam : lam.parts.card ≤ n) :
    MvPolynomial.eval 1 (schurPoly (Fin n) K lam) =
      ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
        (((n : K) + c.2 - c.1) / (YoungDiagram.ofPartition lam).hookLength c) := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]
  exact eval_one_diagramSchurPoly_eq_prod_div
    ((YoungDiagram.colLen_zero_ofPartition lam).trans_le hlam)

end CharZeroField

/-! ### Principal specializations of elementary and complete homogeneous symmetric polynomials -/

section EsymmHsymm

/-- **Principal specialization of elementary symmetric polynomials.** For any commutative semiring
`R`, `q : R`, and `k ≤ n`, evaluating $e_k(x_0, \dots, x_{n-1})$ at $x_i = q^i$ satisfies
$e_k(1, q, \dots, q^{n-1}) \prod_{m=0}^{k-1} [m + 1]_q = q^{\binom{k}{2}} \prod_{m=0}^{k-1}
[n - m]_q$. -/
theorem eval_pow_esymm_mul_prod_qInt {R : Type*} [CommSemiring R] {n k : ℕ} (hk : k ≤ n) (q : R) :
    MvPolynomial.eval (fun i : Fin n ↦ q ^ (i : ℕ)) (MvPolynomial.esymm (Fin n) R k) *
        ∏ m ∈ Finset.range k, qInt q (m + 1) =
      q ^ k.choose 2 * ∏ m ∈ Finset.range k, qInt q (n - m) := by
  set μ := YoungDiagram.ofPartition (Nat.Partition.ones k)
  have hcol : μ.colLen 0 = k := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts, Multiset.card_replicate]
  have hrow0 : μ.rowLen 0 ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one k 0
  have hschur : diagramSchurPoly n R μ = MvPolynomial.esymm (Fin n) R k := by
    rw [diagramSchurPoly_eq_esymm_of_rowLen_le_one hrow0, YoungDiagram.card_ofPartition]
  have hcells : μ.cells = Finset.range k ×ˢ {0} := by
    rw [YoungDiagram.cells_eq_of_rowLen_le_one hrow0, hcol]
  have hhook : ∏ c ∈ μ.cells, qInt q (μ.hookLength c) =
      ∏ m ∈ Finset.range k, qInt q (m + 1) := by
    rw [hcells, Finset.prod_product, ← Finset.prod_range_reflect (fun m ↦ qInt q (m + 1)) k]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.prod_singleton]
    have hi' : i < k := Finset.mem_range.mp hi
    have hri_pos : 0 < μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (hcol.symm ▸ hi'))
    have hri_le : μ.rowLen i ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one k i
    congr 1
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
    dsimp only; rw [hcol]; omega
  have hcont : ∏ c ∈ μ.cells, qInt q (n + c.2 - c.1) = ∏ m ∈ Finset.range k, qInt q (n - m) := by
    rw [hcells, Finset.prod_product]
    exact Finset.prod_congr rfl fun m _ ↦ by simp
  have hmain := eval_pow_diagramSchurPoly_mul_prod_qInt_hookLength (hcol.trans_le hk) q
  rwa [hschur, hhook, hcont, YoungDiagram.rowWeight_ofPartition_ones] at hmain

/-- **Quotient form of the principal specialization of `MvPolynomial.esymm`.** Over a field `K`, for
`k ≤ n` and `q : K` with `[m + 1]_q ≠ 0` for all `m < k`,
$e_k(1, q, \dots, q^{n-1}) = q^{\binom{k}{2}} \prod_{m=0}^{k-1} \frac{[n - m]_q}{[m + 1]_q}$. -/
theorem eval_pow_esymm_eq_mul_prod_div {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n) {q : K}
    (hq : ∀ m ∈ Finset.range k, qInt q (m + 1) ≠ 0) :
    MvPolynomial.eval (fun i : Fin n ↦ q ^ (i : ℕ)) (MvPolynomial.esymm (Fin n) K k) =
      q ^ k.choose 2 * ∏ m ∈ Finset.range k, (qInt q (n - m) / qInt q (m + 1)) := by
  have hprod : ∏ m ∈ Finset.range k, qInt q (m + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr hq
  rw [Finset.prod_div_distrib, ← mul_div_assoc, eq_div_iff hprod, eval_pow_esymm_mul_prod_qInt hk q]

/-- **Principal specialization of complete homogeneous symmetric polynomials.** For any commutative
semiring `R`, `q : R`, and `n, k : ℕ` with `1 ≤ n ∨ k = 0`, evaluating $h_k(x_0, \dots, x_{n-1})$
at $x_i = q^i$ satisfies
$h_k(1, q, \dots, q^{n-1}) \prod_{m=0}^{k-1} [m + 1]_q = \prod_{m=0}^{k-1} [n + m]_q$. -/
theorem eval_pow_hsymm_mul_prod_qInt {R : Type*} [CommSemiring R] {n k : ℕ}
    (hnk : 1 ≤ n ∨ k = 0) (q : R) :
    MvPolynomial.eval (fun i : Fin n ↦ q ^ (i : ℕ)) (MvPolynomial.hsymm (Fin n) R k) *
        ∏ m ∈ Finset.range k, qInt q (m + 1) =
      ∏ m ∈ Finset.range k, qInt q (n + m) := by
  rcases hnk with hn | rfl
  · set μ := YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete k)
    have hcol1 : μ.colLen 0 ≤ 1 := YoungDiagram.colLen_ofPartition_indiscrete_le_one k
    have hrow : μ.rowLen 0 = k := by
      rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol1, YoungDiagram.card_ofPartition]
    have hschur : diagramSchurPoly n R μ = MvPolynomial.hsymm (Fin n) R k := by
      rw [diagramSchurPoly_eq_hsymm_of_colLen_le_one hcol1, YoungDiagram.card_ofPartition]
    have hcells : μ.cells = {0} ×ˢ Finset.range k := by
      rw [YoungDiagram.cells_eq_of_colLen_le_one hcol1, hrow]
    have hhook : ∏ c ∈ μ.cells, qInt q (μ.hookLength c) =
        ∏ m ∈ Finset.range k, qInt q (m + 1) := by
      rw [hcells, Finset.prod_product, Finset.prod_singleton,
        ← Finset.prod_range_reflect (fun m ↦ qInt q (m + 1)) k]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj' : j < k := Finset.mem_range.mp hj
      rw [YoungDiagram.hookLength_eq_rowLen_sub_of_colLen_le_one hcol1 (hrow.symm ▸ hj'), hrow]
      exact congrArg (qInt q) (by omega)
    have hcont : ∏ c ∈ μ.cells, qInt q (n + c.2 - c.1) = ∏ m ∈ Finset.range k, qInt q (n + m) := by
      rw [hcells, Finset.prod_product, Finset.prod_singleton]
      exact Finset.prod_congr rfl fun m _ ↦ by simp
    have hmain := eval_pow_diagramSchurPoly_mul_prod_qInt_hookLength (hcol1.trans hn) q
    rwa [hschur, hhook, hcont, YoungDiagram.rowWeight_ofPartition_indiscrete, pow_zero,
      one_mul] at hmain
  · simp

/-- **Quotient form of the principal specialization of `MvPolynomial.hsymm`.** Over a field `K`, for
`1 ≤ n ∨ k = 0` and `q : K` with `[m + 1]_q ≠ 0` for all `m < k`,
$h_k(1, q, \dots, q^{n-1}) = \prod_{m=0}^{k-1} \frac{[n + m]_q}{[m + 1]_q}$. -/
theorem eval_pow_hsymm_eq_prod_div {K : Type*} [Field K] {n k : ℕ} (hnk : 1 ≤ n ∨ k = 0) {q : K}
    (hq : ∀ m ∈ Finset.range k, qInt q (m + 1) ≠ 0) :
    MvPolynomial.eval (fun i : Fin n ↦ q ^ (i : ℕ)) (MvPolynomial.hsymm (Fin n) K k) =
      ∏ m ∈ Finset.range k, (qInt q (n + m) / qInt q (m + 1)) := by
  have hprod : ∏ m ∈ Finset.range k, qInt q (m + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr hq
  rw [Finset.prod_div_distrib, eq_div_iff hprod, eval_pow_hsymm_mul_prod_qInt hnk q]

end EsymmHsymm

/-! ### Concrete evaluations and non-vacuity witnesses on the hook shape $(2, 1)$ -/

section HookShapeWitnesses

private theorem cells_ofPartition_singletonSecondRow_one :
    (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)).cells =
      {(0, 0), (0, 1), (1, 0)} := by
  set μ := YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)
  have hcol0 : μ.colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.singletonSecondRow_parts]; simp
  have hrow0 : μ.rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.sort_parts_singletonSecondRow]; rfl
  have hrow1 : μ.rowLen 1 = 1 := YoungDiagram.rowLen_ofPartition_singletonSecondRow_one 1
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  rcases i with _ | _ | i
  · rw [hrow0]; omega
  · rw [hrow1]; omega
  · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (by omega : μ.colLen 0 ≤ i + 2)]; omega

private theorem prod_cells_singletonSecondRow_one {M : Type*} [CommMonoid M] (g : ℕ × ℕ → M) :
    ∏ c ∈ (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)).cells, g c =
      g (0, 0) * (g (0, 1) * g (1, 0)) := by
  rw [cells_ofPartition_singletonSecondRow_one,
    Finset.prod_insert (by decide : ((0, 0) : ℕ × ℕ) ∉ ({(0, 1), (1, 0)} : Finset (ℕ × ℕ))),
    Finset.prod_insert (by decide : ((0, 1) : ℕ × ℕ) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
    Finset.prod_singleton]

private theorem hookLength_singletonSecondRow_one :
    (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)).hookLength (0, 0) = 3 ∧
      (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)).hookLength (0, 1) = 1 ∧
      (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)).hookLength (1, 0) = 1 := by
  set μ := YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)
  have hcol0 : μ.colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.singletonSecondRow_parts]; simp
  have hcol1 : μ.colLen 1 = 1 := by
    rw [YoungDiagram.colLen_ofPartition, Nat.Partition.singletonSecondRow_parts]; decide
  have hrow0 : μ.rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.sort_parts_singletonSecondRow]; rfl
  have hrow1 : μ.rowLen 1 = 1 := YoungDiagram.rowLen_ofPartition_singletonSecondRow_one 1
  simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    hcol0, hcol1, hrow0, hrow1]
  decide

/-- For the hook partition $(2, 1)$ (`Nat.Partition.singletonSecondRow 1`), there are `8`
semistandard Young tableaux with entries in `{0, 1, 2}`. -/
theorem card_boundedSSYT_three_singletonSecondRow_one :
    Nat.card (BoundedSSYT 3 (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1))) =
      8 := by
  have hcol : (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)).colLen 0 ≤ 3 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.singletonSecondRow_parts]; simp
  obtain ⟨hh00, hh01, hh10⟩ := hookLength_singletonSecondRow_one
  have hmul := card_boundedSSYT_mul_prod_hookLength hcol
  rw [prod_cells_singletonSecondRow_one, prod_cells_singletonSecondRow_one,
    hh00, hh01, hh10] at hmul
  dsimp only at hmul
  omega

/-- Principal specialization of the Schur polynomial of shape $(2, 1)$ in `3` variables at `q = 2`:
$s_{(2, 1)}(1, 2, 4) = 90$ over every commutative semiring `R`. -/
@[simp]
theorem eval_two_pow_diagramSchurPoly_three_singletonSecondRow_one {R : Type*} [CommSemiring R] :
    MvPolynomial.eval (fun k : Fin 3 ↦ (2 : R) ^ (k : ℕ))
      (diagramSchurPoly 3 R (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1))) =
      90 := by
  set μ := YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)
  have hcol : μ.colLen 0 ≤ 3 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.singletonSecondRow_parts]; simp
  obtain ⟨hh00, hh01, hh10⟩ := hookLength_singletonSecondRow_one
  have hnat := eval_pow_diagramSchurPoly_mul_prod_qInt_hookLength (R := ℕ) hcol 2
  rw [YoungDiagram.rowWeight_ofPartition_singletonSecondRow,
    prod_cells_singletonSecondRow_one, prod_cells_singletonSecondRow_one,
    hh00, hh01, hh10] at hnat
  dsimp only at hnat
  norm_num [QAnalogue.qInt_def, Finset.sum_range_succ] at hnat
  have h90 : MvPolynomial.eval (fun k : Fin 3 ↦ (2 : ℕ) ^ (k : ℕ)) (diagramSchurPoly 3 ℕ μ) =
      90 := by omega
  have hcast := congrArg (Nat.castRingHom R) h90
  rw [map_eval_diagramSchurPoly] at hcast
  simpa using hcast

/-- Active non-vacuity and non-tautology witness over `ℚ`: on the hook shape $(2, 1)$ in `3`
variables at `q = 2`, every hook $q$-integer is nonzero and $s_{(2, 1)}(1, 2, 4) = 90$, whereas on
the two-box row $(2)$ at `q = -1`, a hook $q$-integer vanishes so the denominator guard in
`TauCeti.eval_pow_diagramSchurPoly_eq_mul_prod_div` is non-redundant. -/
theorem exists_qInt_hookLength_ne_zero_and_eq_zero_rat :
    (let μ := YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1);
      μ.colLen 0 ≤ 3 ∧ (∀ c ∈ μ.cells, qInt (2 : ℚ) (μ.hookLength c) ≠ 0) ∧
        MvPolynomial.eval (fun k : Fin 3 ↦ (2 : ℚ) ^ (k : ℕ)) (diagramSchurPoly 3 ℚ μ) = 90) ∧
    (let ν := YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete 2);
      ν.colLen 0 ≤ 2 ∧ ¬ ∀ c ∈ ν.cells, qInt (-1 : ℚ) (ν.hookLength c) ≠ 0) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    obtain ⟨hh00, hh01, hh10⟩ := hookLength_singletonSecondRow_one
    refine ⟨?_, ?_, eval_two_pow_diagramSchurPoly_three_singletonSecondRow_one⟩
    · rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.singletonSecondRow_parts]; simp
    · rw [cells_ofPartition_singletonSecondRow_one]
      rintro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;>
        norm_num [hh00, hh01, hh10, QAnalogue.qInt_def, Finset.sum_range_succ]
  · dsimp only
    set ν := YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete 2)
    have hcol1 : ν.colLen 0 ≤ 1 := YoungDiagram.colLen_ofPartition_indiscrete_le_one 2
    have hrow : ν.rowLen 0 = 2 := by
      rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol1, YoungDiagram.card_ofPartition]
    refine ⟨hcol1.trans (by omega), fun hall ↦ ?_⟩
    have hmem : (0, 0) ∈ ν.cells := by
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow]; omega
    have hh0 : ν.hookLength (0, 0) = 2 := by
      rw [YoungDiagram.hookLength_eq_rowLen_sub_of_colLen_le_one hcol1 (by omega), hrow]
    have hzero : qInt (-1 : ℚ) (ν.hookLength (0, 0)) = 0 := by
      rw [hh0, QAnalogue.qInt_def]; norm_num [Finset.sum_range_succ]
    exact hall (0, 0) hmem hzero

end HookShapeWitnesses

end TauCeti
