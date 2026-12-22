module

public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.Rank.Closed
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Lebesgue Nullity of Polynomial Zero Loci, Determinantal Rank Loci, and Semialgebraic Pullbacks

This module develops three foundational results in real algebraic and semialgebraic geometry on
finite coordinate spaces `σ → ℝ` and matrix spaces `Matrix m n ℝ`:

1. **Lebesgue measure zero and open-set density of nonzero polynomial zero loci**
   (`MvPolynomial.ae_eval_ne_zero`, `MvPolynomial.volume_curried_setOf_eval_eq_zero`,
   `MvPolynomial.volume_matrix_setOf_eval_eq_zero`, `MvPolynomial.ae_matrix_eval_ne_zero`,
   `MvPolynomial.volume_inter_setOf_eval_eq_zero`,
   `MvPolynomial.isOpen_sdiff_setOf_eval_eq_zero`,
   `MvPolynomial.nonempty_sdiff_setOf_eval_eq_zero`):
   building on `MvPolynomial.volume_setOfPred_eval_eq_zero`, every nonzero polynomial
   `p : MvPolynomial σ ℝ` on a finite coordinate space (`[Fintype σ]`) is almost everywhere nonzero,
   and similarly on curried arrays `m → n → ℝ` and `Matrix m n ℝ` (`[Fintype m] [Fintype n]`) via
   `Function.uncurry`. Consequently, for any nonempty open subset `U ⊆ σ → ℝ` and any polynomial
   `p` taking at least one nonzero value, `U \ {p = 0}` is open and nonempty while `U ∩ {p = 0}`
   has zero Lebesgue measure.
2. **Unrestricted-index rank-minor characterizations and determinantal loci**
   (`Matrix.rank_lt_iff_forall_submatrix_det_eq_zero`,
   `Matrix.le_rank_iff_exists_submatrix_det_ne_zero`,
   `Matrix.rank_le_iff_forall_submatrix_det_eq_zero_of_fun`,
   `Matrix.zeroLocus_determinantalIdeal_eq_setOf_rank_lt`,
   `Matrix.isAlgebraicSet_setOf_rank_lt`, `Matrix.isSemialgebraic_setOf_rank_lt`,
   `Matrix.isSemialgebraic_setOf_le_rank`, `Matrix.isSemialgebraic_setOf_card_le_rank`):
   over any field `K` and finite index types `[Finite m] [Finite n]`, `A.rank < k` holds if and
   only if all `k × k` minors `(A.submatrix r c).det` (`r : Fin k → m`, `c : Fin k → n`) vanish;
   hence `{A : m × n → K | (Matrix.of (Function.curry A)).rank < k}` equals the zero locus of
   `MvPolynomial.determinantalIdeal K m n (Fin k)` and is an affine algebraic set, while over a
   linearly ordered field `{A : m × n → R | k ≤ (Matrix.of (Function.curry A)).rank}` (including the
   full-column-rank locus `k = Fintype.card n`) is semialgebraic.
3. **Semialgebraic preimages under piecewise-polynomial maps on finite semialgebraic covers**
   (`TauCeti.IsSemialgebraic.preimage_of_finite_cover`,
   `TauCeti.isSemialgebraicOn_of_finite_cover`,
   `TauCeti.isSemialgebraicMap_of_finite_cover`):
   over any linearly ordered commutative ring `R`, if `C : I → Set (σ → R)` (`[Finite I]`) is a
   finite semialgebraic cover of `Set.univ` on each piece of which `f : (σ → R) → (τ → R)` agrees
   with a polynomial map `x ↦ fun j ↦ eval x (P i j)`, then `f ⁻¹' S` is semialgebraic for every
   semialgebraic `S ⊆ τ → R`, without requiring projection closure (`HasSemialgebraicProjections`).
   In particular, continuous piecewise-linear (or piecewise-polynomial) maps pull back semialgebraic
   sets to semialgebraic sets.

## Main declarations

- `MvPolynomial.ae_eval_ne_zero`, `MvPolynomial.volume_curried_setOf_eval_eq_zero`,
  `MvPolynomial.volume_matrix_setOf_eval_eq_zero`, `MvPolynomial.ae_matrix_eval_ne_zero`:
  Lebesgue nullity on curried arrays and `Matrix m n ℝ`, and almost-everywhere nonvanishing of
  nonzero polynomial zero loci on `σ → ℝ` and `Matrix m n ℝ`.
- `MvPolynomial.volume_inter_setOf_eval_eq_zero`, `MvPolynomial.isOpen_sdiff_setOf_eval_eq_zero`,
  `MvPolynomial.nonempty_sdiff_setOf_eval_eq_zero`: open-set intersection nullity and open nonempty
  complement criterion when `∃ x, eval x p ≠ 0`.
- `Matrix.rank_lt_iff_forall_submatrix_det_eq_zero`,
  `Matrix.le_rank_iff_exists_submatrix_det_ne_zero`,
  `Matrix.rank_le_iff_forall_submatrix_det_eq_zero_of_fun`,
  `Matrix.zeroLocus_determinantalIdeal_eq_setOf_rank_lt`,
  `Matrix.isAlgebraicSet_setOf_rank_lt`, `Matrix.isSemialgebraic_setOf_rank_lt`,
  `Matrix.isSemialgebraic_setOf_le_rank`, `Matrix.isSemialgebraic_setOf_card_le_rank`:
  unrestricted-index minor characterizations of matrix rank and algebraicity/semialgebraicity of
  bounded-rank and lower-bounded-rank matrix loci.
- `TauCeti.IsSemialgebraic.preimage_of_finite_cover`,
  `TauCeti.isSemialgebraicOn_of_finite_cover`,
  `TauCeti.isSemialgebraicMap_of_finite_cover`: semialgebraic pullback and graph closure under
  piecewise-polynomial maps on finite semialgebraic covers.
- `MvPolynomial.volume_unitCircle_eq_zero`, `MvPolynomial.volume_setOf_eval_zero_fin_one_ne_zero`,
  `Matrix.isSemialgebraic_fullRank_fin_two`, `Matrix.mem_fullRank_fin_two_one`,
  `Matrix.notMem_fullRank_fin_two_zero`: non-vacuity and hypothesis-sharpness witnesses.
-/

@[expose] public section

open MeasureTheory Set

/-! ### Lebesgue measure zero of proper polynomial zero loci and open-set criterion -/

namespace MvPolynomial

section LebesgueZero

variable {σ m n : Type*}

/-- Almost everywhere with respect to product Lebesgue measure on `σ → ℝ` (`[Fintype σ]`), a
nonzero polynomial `p : MvPolynomial σ ℝ` evaluates to a nonzero real number. -/
theorem ae_eval_ne_zero [Fintype σ] {p : MvPolynomial σ ℝ} (hp : p ≠ 0) :
    ∀ᵐ x : σ → ℝ ∂volume, eval x p ≠ 0 := by
  rw [ae_iff]
  simpa only [Classical.not_not] using volume_setOfPred_eval_eq_zero p hp

private lemma measurePreserving_curry_volume [Fintype m] [Fintype n] :
    MeasurePreserving (MeasurableEquiv.curry m n ℝ) volume volume := by
  let e : (Σ _ : m, n) ≃ m × n := Equiv.sigmaEquivProd m n
  have h1 := (measurePreserving_piCongrLeft (fun _ : m × n ↦ (volume : Measure ℝ)) e).symm
    (MeasurableEquiv.piCongrLeft _ e)
  have h2 := TauCeti.measurePreserving_piCurry fun (_ : m) (_ : n) ↦ (volume : Measure ℝ)
  have hcomp := h2.comp h1
  simp only [volume_pi] at hcomp ⊢
  refine hcomp.congr (MeasurableEquiv.curry m n ℝ).measurable (ae_of_all _ fun f ↦ ?_)
  funext i j
  change (Equiv.piCongrLeft (fun _ : m × n ↦ ℝ) e).symm f ⟨i, j⟩ = f (i, j)
  rw [Equiv.piCongrLeft_symm_apply]
  rfl

/-- Curried array version of `MvPolynomial.volume_setOfPred_eval_eq_zero`: for any nonzero
polynomial `p : MvPolynomial (m × n) ℝ` (`[Fintype m] [Fintype n]`), the set of arrays
`A : m → n → ℝ` satisfying `eval (Function.uncurry A) p = 0` has product Lebesgue measure `0`. -/
theorem volume_curried_setOf_eval_eq_zero [Fintype m] [Fintype n]
    {p : MvPolynomial (m × n) ℝ} (hp : p ≠ 0) :
    volume {A : m → n → ℝ | eval (Function.uncurry A) p = 0} = 0 := by
  have hmp := measurePreserving_curry_volume (m := m) (n := n).symm (MeasurableEquiv.curry m n ℝ)
  have hpre : (MeasurableEquiv.curry m n ℝ).symm ⁻¹' {x : m × n → ℝ | eval x p = 0} =
      {A : m → n → ℝ | eval (Function.uncurry A) p = 0} := rfl
  rw [← hpre, hmp.measure_preimage_equiv]
  exact volume_setOfPred_eval_eq_zero p hp

/-- Matrix version of `MvPolynomial.volume_setOfPred_eval_eq_zero`: for any finite row and column
types `m` and `n` (`[Fintype m] [Fintype n]`) and any nonzero polynomial
`p : MvPolynomial (m × n) ℝ`, the zero locus
`{A : Matrix m n ℝ | eval (Function.uncurry A) p = 0}` has product Lebesgue measure `0`. -/
theorem volume_matrix_setOf_eval_eq_zero [Fintype m] [Fintype n]
    {p : MvPolynomial (m × n) ℝ} (hp : p ≠ 0) :
    volume {A : Matrix m n ℝ | eval (Function.uncurry A) p = 0} = 0 := by
  have hmp := (Matrix.volume_preserving_ofMeasurableEquiv m n ℝ).symm
    (Matrix.ofMeasurableEquiv m n ℝ)
  have hpre : (Matrix.ofMeasurableEquiv m n ℝ).symm ⁻¹'
      {A : m → n → ℝ | eval (Function.uncurry A) p = 0} =
      {A : Matrix m n ℝ | eval (Function.uncurry A) p = 0} := rfl
  rw [← hpre, hmp.measure_preimage_equiv]
  exact volume_curried_setOf_eval_eq_zero hp

/-- Almost everywhere with respect to product Lebesgue measure on `Matrix m n ℝ`
(`[Fintype m] [Fintype n]`), a nonzero polynomial `p : MvPolynomial (m × n) ℝ` in the matrix
entries evaluates to a nonzero real number. -/
theorem ae_matrix_eval_ne_zero [Fintype m] [Fintype n]
    {p : MvPolynomial (m × n) ℝ} (hp : p ≠ 0) :
    ∀ᵐ A : Matrix m n ℝ ∂volume, eval (Function.uncurry A) p ≠ 0 := by
  rw [ae_iff]
  simpa only [Classical.not_not] using volume_matrix_setOf_eval_eq_zero hp

/-- A polynomial taking a nonzero value at some point is nonzero. -/
theorem ne_zero_of_exists_eval_ne_zero {R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : ∃ x : σ → R, eval x p ≠ 0) : p ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := hp
  exact hx (map_zero _)

/-- **Open-set null-intersection criterion**: for any subset `U : Set (σ → ℝ)` (`[Fintype σ]`) and
any polynomial `p : MvPolynomial σ ℝ` satisfying `∃ x, eval x p ≠ 0`, the intersection
`U ∩ {x | eval x p = 0}` has Lebesgue measure `0`. -/
theorem volume_inter_setOf_eval_eq_zero [Fintype σ] (U : Set (σ → ℝ)) {p : MvPolynomial σ ℝ}
    (hp : ∃ x : σ → ℝ, eval x p ≠ 0) :
    volume (U ∩ {x : σ → ℝ | eval x p = 0}) = 0 :=
  measure_mono_null inter_subset_right
    (volume_setOfPred_eval_eq_zero p (ne_zero_of_exists_eval_ne_zero hp))

/-- Removing a polynomial zero locus from an open subset of `σ → ℝ` yields an open subset. -/
theorem isOpen_sdiff_setOf_eval_eq_zero {U : Set (σ → ℝ)} (hUo : IsOpen U)
    (p : MvPolynomial σ ℝ) :
    IsOpen (U \ {x : σ → ℝ | eval x p = 0}) :=
  hUo.sdiff (isClosed_singleton.preimage (continuous_eval p))

/-- **Open-set nonvanishing criterion**: if `U : Set (σ → ℝ)` (`[Finite σ]`) is open and nonempty
and `p : MvPolynomial σ ℝ` takes a nonzero value at some point of `σ → ℝ`, then `p` is nonzero at
some point of `U`, i.e. `(U \ {x | eval x p = 0}).Nonempty`. -/
theorem nonempty_sdiff_setOf_eval_eq_zero [Finite σ] {U : Set (σ → ℝ)} (hUo : IsOpen U)
    (hUne : U.Nonempty) {p : MvPolynomial σ ℝ} (hp : ∃ x : σ → ℝ, eval x p ≠ 0) :
    (U \ {x : σ → ℝ | eval x p = 0}).Nonempty := by
  let _ : Fintype σ := Fintype.ofFinite σ
  by_contra h
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
  exact hUo.measure_ne_zero volume hUne
    (measure_mono_null h (volume_setOfPred_eval_eq_zero p (ne_zero_of_exists_eval_ne_zero hp)))

end LebesgueZero

end MvPolynomial

/-! ### Minor rank bounds and determinantal rank varieties -/

namespace Matrix

section RankMinors

variable {k K R m n : Type*}

private lemma det_submatrix_eq_zero_of_not_injective_left {R l m n : Type*} [CommRing R]
    [Fintype l] [DecidableEq l] (A : Matrix m n R) {r : l → m} (hr : ¬ Function.Injective r)
    (c : l → n) :
    (A.submatrix r c).det = 0 := by
  rw [Function.Injective] at hr
  push Not at hr
  obtain ⟨i, j, hij, hne⟩ := hr
  exact det_zero_of_row_eq hne (funext fun p ↦ by simp [submatrix_apply, hij])

private lemma det_submatrix_eq_zero_of_not_injective_right {R l m n : Type*} [CommRing R]
    [Fintype l] [DecidableEq l] (A : Matrix m n R) (r : l → m) {c : l → n}
    (hc : ¬ Function.Injective c) :
    (A.submatrix r c).det = 0 := by
  rw [Function.Injective] at hc
  push Not at hc
  obtain ⟨i, j, hij, hne⟩ := hc
  exact det_zero_of_column_eq hne fun p ↦ by simp [submatrix_apply, hij]

/-- **Lower rank bound via unrestricted minors**: over a field `K` (`[Finite m] [Finite n]`), a
matrix `A : Matrix m n K` satisfies `k ≤ A.rank` if and only if some `k × k` submatrix
`A.submatrix r c` (`r : Fin k → m`, `c : Fin k → n`) has nonzero determinant. -/
theorem le_rank_iff_exists_submatrix_det_ne_zero [Field K] [Finite m] [Finite n]
    {A : Matrix m n K} {k : ℕ} :
    k ≤ A.rank ↔ ∃ (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det ≠ 0 := by
  rw [le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun ⟨r, c, h⟩ ↦ ⟨r, c, h⟩, fun ⟨r, c, h⟩ ↦ ?_⟩
  have hr : Function.Injective r := by
    by_contra hnr
    exact h (det_submatrix_eq_zero_of_not_injective_left A hnr c)
  have hc : Function.Injective c := by
    by_contra hnc
    exact h (det_submatrix_eq_zero_of_not_injective_right A r hnc)
  exact ⟨⟨r, hr⟩, ⟨c, hc⟩, h⟩

/-- **Strict upper rank bound via unrestricted minors**: over a field `K`
(`[Finite m] [Finite n]`), a matrix `A : Matrix m n K` satisfies `A.rank < k` if and only if
every `k × k` submatrix `A.submatrix r c` (`r : Fin k → m`, `c : Fin k → n`) has determinant `0`.
In particular, for `k = 0` the empty `0 × 0` minor equals `1 ≠ 0`, matching `¬ A.rank < 0`. -/
theorem rank_lt_iff_forall_submatrix_det_eq_zero [Field K] [Finite m] [Finite n]
    {A : Matrix m n K} {k : ℕ} :
    A.rank < k ↔ ∀ (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det = 0 := by
  rw [← not_le, le_rank_iff_exists_submatrix_det_ne_zero]
  push Not
  rfl

/-- Non-strict upper rank bound via unrestricted `(k + 1) × (k + 1)` minors. -/
theorem rank_le_iff_forall_submatrix_det_eq_zero_of_fun [Field K] [Finite m] [Finite n]
    {A : Matrix m n K} {k : ℕ} :
    A.rank ≤ k ↔ ∀ (r : Fin (k + 1) → m) (c : Fin (k + 1) → n), (A.submatrix r c).det = 0 := by
  rw [← Nat.lt_succ_iff, rank_lt_iff_forall_submatrix_det_eq_zero]

/-- **Determinantal ideal zero-locus identification**: over any `k`-algebra field `K`
(`[Field k] [Field K] [Algebra k K] [Finite m] [Finite n]`), the zero locus of the determinantal
ideal `MvPolynomial.determinantalIdeal k m n (Fin r)` in `m × n → K` is precisely the bounded-rank
locus `{A : m × n → K | (Matrix.of (Function.curry A)).rank < r}`. -/
theorem zeroLocus_determinantalIdeal_eq_setOf_rank_lt [Field k] [Field K] [Algebra k K]
    [Finite m] [Finite n] (r : ℕ) :
    MvPolynomial.zeroLocus K (MvPolynomial.determinantalIdeal k m n (Fin r)) =
      {A : m × n → K | (Matrix.of (Function.curry A)).rank < r} := by
  ext A
  have hcur : Function.uncurry (Matrix.of (Function.curry A)) = A := by
    funext ⟨i, j⟩
    rfl
  simpa only [hcur, Set.mem_ofPred_eq, Fintype.card_fin] using
    uncurry_mem_zeroLocus_determinantalIdeal_iff (k := k) (t := Fin r)
      (Y := Matrix.of (Function.curry A))

/-- **Bounded-rank locus is an affine algebraic set**: over any `k`-algebra field `K`
(`[Field k] [Field K] [Algebra k K] [Finite m] [Finite n]`), the set of `m × n` matrices of rank
strictly less than `r` (encoded in `m × n → K` via `Function.curry`) is an algebraic set over
`k`. -/
theorem isAlgebraicSet_setOf_rank_lt (k : Type*) {K m n : Type*} [Field k] [Field K]
    [Algebra k K] [Finite m] [Finite n] (r : ℕ) :
    MvPolynomial.IsAlgebraicSet k {A : m × n → K | (Matrix.of (Function.curry A)).rank < r} :=
  ⟨MvPolynomial.determinantalIdeal k m n (Fin r),
    (zeroLocus_determinantalIdeal_eq_setOf_rank_lt r).symm⟩

/-- Over any linearly ordered field `R` (`[Finite m] [Finite n]`), the bounded-rank locus
`{A : m × n → R | (Matrix.of (Function.curry A)).rank < k}` is semialgebraic. -/
theorem isSemialgebraic_setOf_rank_lt [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Finite m] [Finite n] (k : ℕ) :
    TauCeti.IsSemialgebraic {A : m × n → R | (Matrix.of (Function.curry A)).rank < k} :=
  (isAlgebraicSet_setOf_rank_lt R k).isSemialgebraic

/-- **Lower-bounded-rank locus is semialgebraic**: over any linearly ordered field `R`
(`[Finite m] [Finite n]`), the set `{A : m × n → R | k ≤ (Matrix.of (Function.curry A)).rank}` is
semialgebraic (in fact Zariski open, as the complement of the determinantal variety `rank < k`). -/
theorem isSemialgebraic_setOf_le_rank [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Finite m] [Finite n] (k : ℕ) :
    TauCeti.IsSemialgebraic {A : m × n → R | k ≤ (Matrix.of (Function.curry A)).rank} := by
  simpa only [compl_ofPred, not_lt] using (isSemialgebraic_setOf_rank_lt (R := R) k).compl

/-- **Full-column-rank locus is semialgebraic**: over any linearly ordered field `R`
(`[Finite m] [Fintype n]`), `{A : m × n → R | Fintype.card n ≤ (Matrix.of (Function.curry A)).rank}`
(equivalently `(Matrix.of (Function.curry A)).rank = Fintype.card n`) is semialgebraic. -/
theorem isSemialgebraic_setOf_card_le_rank [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Finite m] [Fintype n] :
    TauCeti.IsSemialgebraic
      {A : m × n → R | Fintype.card n ≤ (Matrix.of (Function.curry A)).rank} :=
  isSemialgebraic_setOf_le_rank (Fintype.card n)

end RankMinors

end Matrix

/-! ### Piecewise-polynomial and piecewise-linear pullbacks on finite semialgebraic covers -/

namespace TauCeti

section PiecewisePolynomial

variable {I σ τ R : Type*} [CommRing R] [LinearOrder R]

/-- **Piecewise-polynomial preimage closure**: if `C : I → Set (σ → R)` (`[Finite I]`) is a finite
family of semialgebraic sets covering `Set.univ` (`⋃ i, C i = Set.univ`), and
`f : (σ → R) → (τ → R)` agrees on each piece `C i` with the polynomial map
`fun x j ↦ MvPolynomial.eval x (P i j)`, then for every semialgebraic subset `S : Set (τ → R)` the
preimage `f ⁻¹' S` is semialgebraic.

Because each piece is a polynomial map, this requires no projection-closure hypothesis on `R` and
holds for arbitrary (possibly infinite) coordinate types `σ` and `τ`. In particular, any
piecewise-linear or piecewise-affine map over a finite polyhedral/semialgebraic cover pulls back
semialgebraic sets to semialgebraic sets. -/
theorem IsSemialgebraic.preimage_of_finite_cover [Finite I] {C : I → Set (σ → R)}
    (hC : ∀ i, IsSemialgebraic (C i)) (hcov : ⋃ i, C i = Set.univ)
    {f : (σ → R) → (τ → R)} (P : I → τ → MvPolynomial σ R)
    (hfP : ∀ i, ∀ x ∈ C i, f x = fun j ↦ MvPolynomial.eval x (P i j))
    {S : Set (τ → R)} (hS : IsSemialgebraic S) :
    IsSemialgebraic (f ⁻¹' S) := by
  have hdecomp : f ⁻¹' S = ⋃ i, C i ∩ (fun x j ↦ MvPolynomial.eval x (P i j)) ⁻¹' S := by
    ext x
    have hx : x ∈ ⋃ i, C i := hcov ▸ mem_univ x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    refine ⟨fun hxS ↦ ?_, fun ⟨i, hxi, hPi⟩ ↦ (hfP i x hxi).symm ▸ hPi⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact ⟨i, hxi, (hfP i x hxi) ▸ hxS⟩
  rw [hdecomp]
  exact IsSemialgebraic.iUnion fun i ↦ (hC i).inter (hS.preimage_eval (P i))

/-- A map agreeing piecewise on a finite semialgebraic cover of `D` (`D ⊆ ⋃ i, C i`) with
polynomial maps `P i` into a finite-dimensional target `[Finite τ]` is semialgebraic on `D`. -/
theorem isSemialgebraicOn_of_finite_cover [Finite I] [Finite τ] {D : Set (σ → R)}
    (hD : IsSemialgebraic D) {C : I → Set (σ → R)} (hC : ∀ i, IsSemialgebraic (C i))
    (hcov : D ⊆ ⋃ i, C i) {f : (σ → R) → (τ → R)} (P : I → τ → MvPolynomial σ R)
    (hfP : ∀ i, ∀ x ∈ D ∩ C i, f x = fun j ↦ MvPolynomial.eval x (P i j)) :
    IsSemialgebraicOn f D := by
  refine isSemialgebraicOn_def.mpr ⟨hD, ?_⟩
  have hgraph : Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' D.graphOn f =
      ⋃ i, Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' (D ∩ C i).graphOn f := by
    ext z
    simp only [mem_preimage_sumArrowEquivProdArrow_graphOn, mem_iUnion]
    refine ⟨fun ⟨hzD, hfz⟩ ↦ ?_, fun ⟨_, ⟨hzDC, hfz⟩⟩ ↦ ⟨hzDC.1, hfz⟩⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hcov hzD)
    exact ⟨i, ⟨hzD, hzi⟩, hfz⟩
  rw [hgraph]
  exact IsSemialgebraic.iUnion fun i ↦
    ((isSemialgebraicOn_eval (P i) (hD.inter (hC i))).congr fun x hx ↦ (hfP i x hx).symm).graph

/-- Global map specialization of `TauCeti.isSemialgebraicOn_of_finite_cover`: a map agreeing on a
finite semialgebraic cover `⋃ i, C i = Set.univ` with polynomial maps into `[Finite τ]` is a
semialgebraic map (`IsSemialgebraicMap f`). -/
theorem isSemialgebraicMap_of_finite_cover [Finite I] [Finite τ] {C : I → Set (σ → R)}
    (hC : ∀ i, IsSemialgebraic (C i)) (hcov : ⋃ i, C i = Set.univ)
    {f : (σ → R) → (τ → R)} (P : I → τ → MvPolynomial σ R)
    (hfP : ∀ i, ∀ x ∈ C i, f x = fun j ↦ MvPolynomial.eval x (P i j)) :
    IsSemialgebraicMap f :=
  isSemialgebraicOn_univ.mp <|
    isSemialgebraicOn_of_finite_cover isSemialgebraic_univ hC (hcov ▸ Subset.rfl) P
      fun i x hx ↦ hfP i x hx.2

end PiecewisePolynomial

end TauCeti

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness**: the unit circle `{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 - 1 = 0}` in the
plane has Lebesgue measure `0`. -/
theorem MvPolynomial.volume_unitCircle_eq_zero :
    volume {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 - 1 = 0} = 0 := by
  let p : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2 - 1
  have hp : p ≠ 0 := ne_zero_of_exists_eval_ne_zero ⟨0, by simp [p]⟩
  have hset : {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 - 1 = 0} = {x : Fin 2 → ℝ | eval x p = 0} := by
    ext x
    simp [p]
  rw [hset]
  exact volume_setOfPred_eval_eq_zero p hp

/-- **Hypothesis-sharpness witness (`hp : p ≠ 0`)**: for the zero polynomial
`0 : MvPolynomial (Fin 1) ℝ`, the zero locus `{x : Fin 1 → ℝ | eval x 0 = 0}` is `Set.univ`, which
has infinite Lebesgue measure `⊤`. -/
theorem MvPolynomial.volume_setOf_eval_zero_fin_one_eq_top :
    volume {x : Fin 1 → ℝ | eval x (0 : MvPolynomial (Fin 1) ℝ) = 0} = ⊤ := by
  have hset : {x : Fin 1 → ℝ | eval x (0 : MvPolynomial (Fin 1) ℝ) = 0} =
      MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Set.univ := by
    ext x
    simp
  rw [hset]
  exact ((volume_preserving_funUnique (Fin 1) ℝ).measure_preimage_equiv Set.univ).trans
    Real.volume_univ

/-- **Hypothesis-sharpness witness (`hp : p ≠ 0`)**: on `Fin 1 → ℝ`, dropping `p ≠ 0` makes
`volume {x | eval x p = 0} = 0` false. -/
theorem MvPolynomial.volume_setOf_eval_zero_fin_one_ne_zero :
    volume {x : Fin 1 → ℝ | eval x (0 : MvPolynomial (Fin 1) ℝ) = 0} ≠ 0 := by
  rw [volume_setOf_eval_zero_fin_one_eq_top]
  exact ENNReal.top_ne_zero

/-- **Full-rank `2 × 2` matrices witness**: the locus of full-rank `2 × 2` real matrices
`{A : Fin 2 × Fin 2 → ℝ | 2 ≤ (Matrix.of (Function.curry A)).rank}` is semialgebraic. -/
theorem Matrix.isSemialgebraic_fullRank_fin_two :
    TauCeti.IsSemialgebraic
      {A : Fin 2 × Fin 2 → ℝ | 2 ≤ (Matrix.of (Function.curry A)).rank} := by
  simpa using isSemialgebraic_setOf_card_le_rank (R := ℝ) (m := Fin 2) (n := Fin 2)

/-- Positive witness: the uncurried `2 × 2` identity matrix `Function.uncurry 1` belongs to the
full-rank `2 × 2` matrix locus. -/
theorem Matrix.mem_fullRank_fin_two_one :
    Function.uncurry (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
      {A : Fin 2 × Fin 2 → ℝ | 2 ≤ (Matrix.of (Function.curry A)).rank} := by
  have h1 : Matrix.of (Function.curry (Function.uncurry (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 1 := by
    ext i j
    rfl
  simp [h1]

/-- Negative witness: the uncurried `2 × 2` zero matrix `Function.uncurry 0` does not belong to the
full-rank `2 × 2` matrix locus. -/
theorem Matrix.notMem_fullRank_fin_two_zero :
    Function.uncurry (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉
      {A : Fin 2 × Fin 2 → ℝ | 2 ≤ (Matrix.of (Function.curry A)).rank} := by
  have h0 : Matrix.of (Function.curry (Function.uncurry (0 : Matrix (Fin 2) (Fin 2) ℝ))) = 0 := by
    ext i j
    rfl
  simp [h0]

end Witnesses
