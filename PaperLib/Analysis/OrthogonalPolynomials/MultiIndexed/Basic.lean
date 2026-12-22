module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multi-Indexed Orthogonal Polynomials: Multi-Indices and Wronskian Clearing

Shared algebraic and analytic foundation for two-sector multi-indexed orthogonal polynomial systems
(such as multi-indexed Laguerre and Jacobi polynomials): two-sector multi-indices and degree shifts,
exponential- and affine-power-twisted polynomial derivatives, polynomial Wronskian minor clearing
and sharp degree bounds, and block / last-column Laplace determinant expansions.

## Main declarations

* `Polynomial.MultiIndex`, `Polynomial.MultiIndex.IsPos`, `Polynomial.MultiIndex.IsNonempty`,
  `Polynomial.sectorEll`, `Polynomial.ellMultiIndex`, `Polynomial.card_mul_pred_div_two_le_sum`,
  `Polynomial.sectorEll_add_choose_two`, `Polynomial.two_mul_sectorEll_add`,
  `Polynomial.sectorEll_pos_of_pos_of_nonempty`, `Polynomial.one_le_ellMultiIndex`,
  `Polynomial.sectorEll_erase_add`, `Polynomial.sectorEll_insert_erase_add`,
  `Polynomial.sectorEll_insert_erase_lt`.
* `Polynomial.expDerivOp`, `Polynomial.expDerivOp_iterate_eq_sum`,
  `Polynomial.natDegree_expDerivOp_iterate_le`, `Polynomial.deriv_iterate_exp_mul_eval`.
* `Polynomial.affinePowDerivPoly`, `Polynomial.affinePowDerivPoly_eq_sum`,
  `Polynomial.natDegree_affinePowDerivPoly_le`, `Polynomial.deriv_iterate_rpow_affine_mul_eval`.
* `Polynomial.affinePowWronskianMinor`, `Polynomial.eval_affinePowWronskianMinor`,
  `Polynomial.eval_affinePowWronskianMinor_real`, `Polynomial.natDegree_affinePowWronskianMinor_le`,
  `Polynomial.natDegree_expWronskianMinor_le`.
* `Polynomial.blockLeftEmb`, `Polynomial.blockRightEmb`, `Polynomial.blockShufflePerm`,
  `Polynomial.sum_blockLeftEmb_add_blockRightEmb`, `Polynomial.det_block_laplace`,
  `Polynomial.det_snoc_col`.
-/

public section

noncomputable section

open Finset

namespace Polynomial

/-! ### Two-sector multi-indices and degree shifts -/

section MultiIndex

/-- A two-sector multi-index `D = (dI, dII)` recording finite sets of non-negative integer seed
degrees in the type-I and type-II sectors. Allowing `0` in `dI` or `dII` lets extra lower-degree
multi-indices inhabit the same carrier type. -/
@[ext]
structure MultiIndex where
  /-- Seed degrees in the type-I sector. -/
  dI : Finset ℕ
  /-- Seed degrees in the type-II sector. -/
  dII : Finset ℕ
  deriving DecidableEq

/-- The empty two-sector multi-index `(∅, ∅)`. -/
instance : EmptyCollection MultiIndex := ⟨⟨∅, ∅⟩⟩

instance : Nontrivial MultiIndex := ⟨⟨⟨∅, ∅⟩, ⟨{1}, ∅⟩, by simp⟩⟩

@[simp, grind =] theorem MultiIndex.dI_empty : (∅ : MultiIndex).dI = ∅ := (rfl)

@[simp, grind =] theorem MultiIndex.dII_empty : (∅ : MultiIndex).dII = ∅ := (rfl)

/-- A multi-index is positive if every seed degree in both sectors is strictly positive. -/
def MultiIndex.IsPos (D : MultiIndex) : Prop := (∀ d ∈ D.dI, 0 < d) ∧ (∀ d ∈ D.dII, 0 < d)

@[simp, grind =] theorem MultiIndex.isPos_iff (D : MultiIndex) :
    D.IsPos ↔ (∀ d ∈ D.dI, 0 < d) ∧ (∀ d ∈ D.dII, 0 < d) := (Iff.rfl)

theorem MultiIndex.isPos_empty : (∅ : MultiIndex).IsPos := by simp [MultiIndex.isPos_iff]

/-- Negative witness: `⟨{0}, ∅⟩` fails `MultiIndex.IsPos`. -/
theorem MultiIndex.not_isPos_zero_singleton : ¬ (⟨{0}, ∅⟩ : MultiIndex).IsPos := by
  simp [MultiIndex.isPos_iff]

/-- A multi-index is nonempty if at least one of its two sectors is nonempty. -/
def MultiIndex.IsNonempty (D : MultiIndex) : Prop := D.dI.Nonempty ∨ D.dII.Nonempty

@[simp, grind =] theorem MultiIndex.isNonempty_iff (D : MultiIndex) :
    D.IsNonempty ↔ D.dI.Nonempty ∨ D.dII.Nonempty := (Iff.rfl)

theorem MultiIndex.not_isNonempty_empty : ¬ (∅ : MultiIndex).IsNonempty := by
  simp [MultiIndex.isNonempty_iff]

/-- A multi-index is nonempty if and only if it is not equal to `∅`. -/
theorem MultiIndex.isNonempty_iff_ne_empty (D : MultiIndex) : D.IsNonempty ↔ D ≠ ∅ := by
  rw [MultiIndex.isNonempty_iff, ne_eq, MultiIndex.ext_iff]
  simp only [← Finset.ne_empty_iff_nonempty, dI_empty, dII_empty, ne_eq]; tauto

/-- The per-sector degree shift `∑ d ∈ S, d - |S|(|S| - 1) / 2` of a finite degree set `S`. -/
def sectorEll (S : Finset ℕ) : ℕ := (∑ d ∈ S, d) - S.card * (S.card - 1) / 2

/-- Definitional expansion of `Polynomial.sectorEll`. -/
theorem sectorEll_def (S : Finset ℕ) :
    sectorEll S = (∑ d ∈ S, d) - S.card * (S.card - 1) / 2 := (rfl)

@[simp, grind =] theorem sectorEll_empty : sectorEll ∅ = 0 := by simp [sectorEll_def]

@[simp, grind =] theorem sectorEll_singleton (d : ℕ) : sectorEll {d} = d := by simp [sectorEll_def]

/-- The total degree shift `ℓ_D = sectorEll D.dI + sectorEll D.dII + |D.dI| * |D.dII|`. -/
def ellMultiIndex (D : MultiIndex) : ℕ := sectorEll D.dI + sectorEll D.dII + D.dI.card * D.dII.card

/-- Definitional expansion of `Polynomial.ellMultiIndex`. -/
theorem ellMultiIndex_def (D : MultiIndex) :
    ellMultiIndex D = sectorEll D.dI + sectorEll D.dII + D.dI.card * D.dII.card := (rfl)

@[simp, grind =] theorem ellMultiIndex_empty : ellMultiIndex ∅ = 0 := by simp [ellMultiIndex_def]

private lemma sum_fin_val (n : ℕ) : ∑ i : Fin n, (i : ℕ) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n, Finset.sum_range_id]

private lemma two_mul_div_two_mul_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩

private lemma card_mul_pred_div_two_add_le_sum (S : Finset ℕ) (c : ℕ) (h0 : ∀ d ∈ S, c ≤ d) :
    S.card * (S.card - 1) / 2 + S.card * c ≤ ∑ d ∈ S, d := by
  let e := S.orderEmbOfFin rfl
  have hle : ∀ n (hn : n < S.card), n + c ≤ e ⟨n, hn⟩ := by
    intro n; induction n with
    | zero => intro hn; simpa using h0 _ (Finset.orderEmbOfFin_mem S rfl ⟨0, hn⟩)
    | succ k ih =>
      intro hn
      have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hn⟩ :=
        e.strictMono (show (⟨k, by omega⟩ : Fin S.card) < ⟨k + 1, hn⟩ from Nat.lt_succ_self k)
      have hih := ih (by omega); omega
  have hsum : ∑ i : Fin S.card, e i = ∑ d ∈ S, d := by
    rw [← Finset.sum_image (f := fun d : ℕ ↦ d) (g := e) (fun _ _ _ _ h ↦ e.injective h),
      Finset.image_orderEmbOfFin_univ]
  calc S.card * (S.card - 1) / 2 + S.card * c
      = (∑ i : Fin S.card, (i : ℕ)) + ∑ _i : Fin S.card, c := by
        rw [sum_fin_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = ∑ i : Fin S.card, ((i : ℕ) + c) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ i : Fin S.card, e i := Finset.sum_le_sum fun ⟨n, hn⟩ _ ↦ hle n hn
    _ = ∑ d ∈ S, d := hsum

/-- The sum of any finite set `S ⊆ ℕ` is at least `|S|(|S| - 1) / 2`, so `sectorEll` never
truncates. -/
theorem card_mul_pred_div_two_le_sum (S : Finset ℕ) :
    S.card * (S.card - 1) / 2 ≤ ∑ d ∈ S, d := by
  simpa using card_mul_pred_div_two_add_le_sum S 0 (fun _ _ ↦ Nat.zero_le _)

/-- Any injective family `u : Fin N → ℕ` has sum at least `N(N - 1) / 2`. -/
theorem card_mul_pred_div_two_le_sum_of_injective {N : ℕ} {u : Fin N → ℕ}
    (hu : Function.Injective u) : N * (N - 1) / 2 ≤ ∑ t : Fin N, u t := by
  have hcard : (Finset.univ.image u).card = N := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ d ∈ Finset.univ.image u, d = ∑ t : Fin N, u t :=
    Finset.sum_image (fun _ _ _ _ h ↦ hu h)
  simpa [hcard, hsum] using card_mul_pred_div_two_le_sum (Finset.univ.image u)

/-- Any injective family `j : Fin N → ℕ` bounded strictly above by `M + N` satisfies
`∑ t, j t ≤ M * N + N * (N - 1) / 2`. -/
theorem sum_le_of_injective_lt {M N : ℕ} {j : Fin N → ℕ}
    (hj : Function.Injective j) (hbound : ∀ t, j t < M + N) :
    ∑ t : Fin N, j t ≤ M * N + N * (N - 1) / 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  let u : Fin N → ℕ := fun t ↦ (M + N - 1) - j t
  have hu : Function.Injective u := fun a b hab ↦ by
    have := hbound a; have := hbound b; dsimp [u] at hab; exact hj (by omega)
  have hlow := card_mul_pred_div_two_le_sum_of_injective hu
  have hadd : (∑ t : Fin N, u t) + ∑ t : Fin N, j t = N * (M + N - 1) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ t : Fin N, u t + j t = M + N - 1 := fun t ↦ by
      have := hbound t; dsimp [u]; omega
    simp [hpt]
  have h2 := two_mul_div_two_mul_pred N
  have h2eq : 2 * (N * (M + N - 1)) = 2 * (M * N) + 2 * (N * (N - 1)) := by
    rw [show M + N - 1 = M + (N - 1) by omega]; ring
  omega

/-- Truncation-free additive identity for `Polynomial.sectorEll`. -/
theorem sectorEll_add_choose_two (S : Finset ℕ) :
    sectorEll S + S.card * (S.card - 1) / 2 = ∑ d ∈ S, d :=
  Nat.sub_add_cancel (card_mul_pred_div_two_le_sum S)

/-- Doubled truncation-free identity for `Polynomial.sectorEll` avoiding integer division. -/
theorem two_mul_sectorEll_add (S : Finset ℕ) :
    2 * sectorEll S + S.card * (S.card - 1) = 2 * ∑ d ∈ S, d := by
  have := sectorEll_add_choose_two S; have := two_mul_div_two_mul_pred S.card; omega

/-- If every element of `S` is strictly positive, then `S.card ≤ sectorEll S`. -/
theorem card_le_sectorEll_of_pos {S : Finset ℕ} (hS : ∀ d ∈ S, 0 < d) :
    S.card ≤ sectorEll S := by
  have h1 := card_mul_pred_div_two_add_le_sum S 1 hS
  have h2 := sectorEll_add_choose_two S; simp only [mul_one] at h1; omega

/-- A nonempty finite set of strictly positive integers has strictly positive `sectorEll`. -/
theorem sectorEll_pos_of_pos_of_nonempty {S : Finset ℕ} (hS : ∀ d ∈ S, 0 < d)
    (hne : S.Nonempty) : 0 < sectorEll S :=
  lt_of_lt_of_le hne.card_pos (card_le_sectorEll_of_pos hS)

/-- Every nonempty positive multi-index has total degree shift at least `1`. -/
theorem one_le_ellMultiIndex {D : MultiIndex} (hpos : D.IsPos) (hne : D.IsNonempty) :
    1 ≤ ellMultiIndex D := by
  rw [ellMultiIndex_def]
  rcases hne with hI | hII
  · have := sectorEll_pos_of_pos_of_nonempty hpos.1 hI; omega
  · have := sectorEll_pos_of_pos_of_nonempty hpos.2 hII; omega

/-- Erasing `d ∈ S` satisfies `sectorEll (S.erase d) + d = sectorEll S + (S.card - 1)`. -/
theorem sectorEll_erase_add {S : Finset ℕ} {d : ℕ} (hd : d ∈ S) :
    sectorEll (S.erase d) + d = sectorEll S + (S.card - 1) := by
  have hsum : d + ∑ x ∈ S.erase d, x = ∑ x ∈ S, x := Finset.add_sum_erase S id hd
  have h1 := two_mul_sectorEll_add (S.erase d); have h2 := two_mul_sectorEll_add S
  rw [Finset.card_erase_of_mem hd] at h1
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨d, hd⟩
  have hquad : (S.card - 1) * (S.card - 1 - 1) + 2 * (S.card - 1) = S.card * (S.card - 1) := by
    cases h : S.card with
    | zero => omega
    | succ m => cases m with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
  omega

/-- Inserting `ε ∉ S` satisfies `sectorEll (insert ε S) + S.card = sectorEll S + ε`. -/
theorem sectorEll_insert_add {S : Finset ℕ} {ε : ℕ} (hε : ε ∉ S) :
    sectorEll (insert ε S) + S.card = sectorEll S + ε := by
  have h := sectorEll_erase_add (Finset.mem_insert_self ε S)
  rw [Finset.erase_insert hε, Finset.card_insert_of_notMem hε, Nat.add_sub_cancel] at h; omega

/-- Replacing `d ∈ S` by `ε ∉ S` satisfies `sectorEll (insert ε (S.erase d)) + d = sectorEll S + ε`.
-/
theorem sectorEll_insert_erase_add {S : Finset ℕ} {d ε : ℕ} (hd : d ∈ S) (hε : ε ∉ S) :
    sectorEll (insert ε (S.erase d)) + d = sectorEll S + ε := by
  have h1 := sectorEll_insert_add (S := S.erase d) (fun h ↦ hε (Finset.mem_of_mem_erase h))
  have h2 := sectorEll_erase_add hd; rw [Finset.card_erase_of_mem hd] at h1; omega

/-- Replacing `d ∈ S` by a strictly smaller element `ε ∉ S` strictly decreases `sectorEll`. -/
theorem sectorEll_insert_erase_lt {S : Finset ℕ} {d ε : ℕ} (hd : d ∈ S) (hε : ε ∉ S)
    (hεd : ε < d) : sectorEll (insert ε (S.erase d)) < sectorEll S := by
  have := sectorEll_insert_erase_add hd hε; omega

/-- Non-vacuity witness: `⟨{1}, ∅⟩` is positive, nonempty, and satisfies `1 ≤ ellMultiIndex`. -/
theorem exists_multiIndex_isPos_and_one_le_ell :
    ∃ D : MultiIndex, D.IsPos ∧ D.IsNonempty ∧ 1 ≤ ellMultiIndex D :=
  ⟨⟨{1}, ∅⟩, by simp [MultiIndex.isPos_iff], Or.inl (Finset.singleton_nonempty 1),
    by simp [ellMultiIndex_def]⟩

/-- Negative witness for `MultiIndex.IsPos` and sharpness of positivity in `one_le_ellMultiIndex`.
-/
theorem exists_multiIndex_not_isPos :
    ∃ D : MultiIndex, ¬ D.IsPos ∧ D.IsNonempty ∧ ellMultiIndex D = 0 :=
  ⟨⟨{0}, ∅⟩, by simp [MultiIndex.isPos_iff], Or.inl (Finset.singleton_nonempty 0),
    by simp [ellMultiIndex_def]⟩

/-- Sharpness of nonemptiness in `one_le_ellMultiIndex`: `∅` satisfies `IsPos` with
`ellMultiIndex ∅ = 0`. -/
theorem exists_multiIndex_isPos_and_ell_zero :
    ∃ D : MultiIndex, D.IsPos ∧ ¬ D.IsNonempty ∧ ellMultiIndex D = 0 :=
  ⟨∅, MultiIndex.isPos_empty, MultiIndex.not_isNonempty_empty, ellMultiIndex_empty⟩

end MultiIndex

/-! ### Exponential-twisted polynomial derivatives -/

section ExpDerivOp

private lemma sum_range_shift_add {M : Type*} [AddCommMonoid M] (k : ℕ) (a b c : ℕ → M)
    (h0 : a 0 = c 0) (htop : b k = c (k + 1)) (hmid : ∀ r < k, a (r + 1) + b r = c (r + 1)) :
    (∑ r ∈ Finset.range (k + 1), a r) + (∑ r ∈ Finset.range (k + 1), b r) =
      ∑ r ∈ Finset.range (k + 2), c r := by
  rw [Finset.sum_range_succ' a k, Finset.sum_range_succ b k,
    Finset.sum_range_succ' c (k + 1), Finset.sum_range_succ (fun r ↦ c (r + 1)) k, h0, htop]
  have hm : (∑ r ∈ Finset.range k, a (r + 1)) + (∑ r ∈ Finset.range k, b r) =
      ∑ r ∈ Finset.range k, c (r + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r hr ↦ hmid r (Finset.mem_range.mp hr)
  calc (∑ r ∈ Finset.range k, a (r + 1)) + c 0 + ((∑ r ∈ Finset.range k, b r) + c (k + 1))
      = ((∑ r ∈ Finset.range k, a (r + 1)) + ∑ r ∈ Finset.range k, b r) + c (k + 1) + c 0 := by
        ac_rfl
    _ = (∑ r ∈ Finset.range k, c (r + 1)) + c (k + 1) + c 0 := by rw [hm]

/-- Exponential-twisted derivative `p ↦ p + p'` on `R[X]`, capturing `e^{-t}(d/dt)(e^t p(t))`. -/
def expDerivOp {R : Type*} [Semiring R] (p : R[X]) : R[X] := p + p.derivative

/-- Definitional expansion of `Polynomial.expDerivOp`. -/
theorem expDerivOp_def {R : Type*} [Semiring R] (p : R[X]) :
    expDerivOp p = p + p.derivative := (rfl)

@[simp, grind =] theorem expDerivOp_zero {R : Type*} [Semiring R] :
    expDerivOp (0 : R[X]) = 0 := by simp [expDerivOp_def]

@[simp, grind =] theorem expDerivOp_add {R : Type*} [Semiring R] (p q : R[X]) :
    expDerivOp (p + q) = expDerivOp p + expDerivOp q := by
  simp only [expDerivOp_def, derivative_add]; abel

@[simp, grind =] theorem expDerivOp_C {R : Type*} [Semiring R] (a : R) :
    expDerivOp (C a) = C a := by simp [expDerivOp_def]

theorem expDerivOp_C_mul {R : Type*} [Semiring R] (a : R) (p : R[X]) :
    expDerivOp (C a * p) = C a * expDerivOp p := by simp [expDerivOp_def, mul_add]

/-- Binomial Leibniz expansion of the `k`-th iterate of `Polynomial.expDerivOp`. -/
theorem expDerivOp_iterate_eq_sum {R : Type*} [Semiring R] (k : ℕ) (p : R[X]) :
    expDerivOp^[k] p =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : R[X]) * (derivative^[r] p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, expDerivOp_def, map_sum]
    have hderiv : ∀ r ∈ Finset.range (k + 1),
        derivative ((k.choose r : R[X]) * derivative^[r] p) =
          (k.choose r : R[X]) * derivative^[r + 1] p := fun r _ ↦ by
      rw [derivative_mul, derivative_natCast, zero_mul, zero_add, Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hderiv]
    refine sum_range_shift_add k _ _ _ (by simp) (by simp) fun r _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm]

/-- Applying `Polynomial.expDerivOp` does not increase `natDegree`. -/
theorem natDegree_expDerivOp_le {R : Type*} [Semiring R] (p : R[X]) :
    (expDerivOp p).natDegree ≤ p.natDegree := by
  rw [expDerivOp_def]
  exact le_trans (natDegree_add_le _ _)
    (max_le le_rfl (le_trans (natDegree_derivative_le p) (Nat.sub_le _ _)))

/-- Iterating `Polynomial.expDerivOp` does not increase `natDegree`. -/
theorem natDegree_expDerivOp_iterate_le {R : Type*} [Semiring R] (k : ℕ) (p : R[X]) :
    (expDerivOp^[k] p).natDegree ≤ p.natDegree := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact le_trans (natDegree_expDerivOp_le _) ih

/-- Analytic derivative bridge on `ℝ`: `d^k/dt^k (e^t p(t)) = e^t (expDerivOp^[k] p)(t)`. -/
theorem deriv_iterate_exp_mul_eval (k : ℕ) (p : ℝ[X]) (η : ℝ) :
    deriv^[k] (fun t ↦ Real.exp t * p.eval t) η = Real.exp η * (expDerivOp^[k] p).eval η := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hstep :
        deriv (fun t ↦ Real.exp t * p.eval t) = fun t ↦ Real.exp t * (expDerivOp p).eval t := by
      ext t
      rw [((Real.hasDerivAt_exp t).fun_mul (p.hasDerivAt t)).deriv, expDerivOp_def, eval_add,
        mul_add]
    rw [Function.iterate_succ_apply, hstep, ih, Function.iterate_succ_apply]

end ExpDerivOp

/-! ### Affine-power-twisted polynomial derivatives -/

section AffinePowDerivPoly

/-- The `k`-th affine-power-twisted polynomial derivative operator, satisfying
`d^k/dt^k ((s t + c)^a p(t)) = (s t + c)^{a - k} (affinePowDerivPoly s c a k p)(t)` for
`s t + c > 0`. -/
def affinePowDerivPoly {R : Type*} [Ring R] (s c a : R) : ℕ → R[X] → R[X]
  | 0, p => p
  | k + 1, p =>
    C (s * (a - k)) * affinePowDerivPoly s c a k p +
      (C s * X + C c) * (affinePowDerivPoly s c a k p).derivative

@[simp, grind =]
theorem affinePowDerivPoly_zero {R : Type*} [Ring R] (s c a : R) (p : R[X]) :
    affinePowDerivPoly s c a 0 p = p := (rfl)

/-- Step recurrence for `Polynomial.affinePowDerivPoly`. -/
theorem affinePowDerivPoly_succ {R : Type*} [Ring R] (s c a : R) (k : ℕ) (p : R[X]) :
    affinePowDerivPoly s c a (k + 1) p =
      C (s * (a - k)) * affinePowDerivPoly s c a k p +
        (C s * X + C c) * (affinePowDerivPoly s c a k p).derivative := (rfl)

@[simp, grind =]
theorem affinePowDerivPoly_poly_zero {R : Type*} [Ring R] (s c a : R) (k : ℕ) :
    affinePowDerivPoly s c a k 0 = 0 := by
  induction k with | zero => rfl | succ k ih => simp [affinePowDerivPoly_succ, ih]

private lemma natDegree_affine_le {R : Type*} [Semiring R] (s c : R) :
    (C s * X + C c).natDegree ≤ 1 :=
  le_trans (natDegree_add_le _ _)
    (max_le (le_trans (natDegree_C_mul_le _ _) natDegree_X_le) (by simp))

private lemma derivative_affine_pow {R : Type*} [CommRing R] (s c : R) (r : ℕ) :
    derivative ((C s * X + C c) ^ r) = (r : R[X]) * C s * (C s * X + C c) ^ (r - 1) := by
  cases r with
  | zero => simp
  | succ m =>
    rw [derivative_pow, Nat.add_sub_cancel, show derivative (C s * X + C c) = C s by simp]
    simp only [map_natCast]; ring

/-- Explicit Leibniz expansion of `Polynomial.affinePowDerivPoly` in powers of `C s * X + C c`
and iterated derivatives of `p`, with falling-factorial coefficients `descPochhammer`. -/
theorem affinePowDerivPoly_eq_sum {R : Type*} [CommRing R] (s c a : R) (k : ℕ) (p : R[X]) :
    affinePowDerivPoly s c a k p =
      ∑ r ∈ Finset.range (k + 1),
        C ((k.choose r : R) * s ^ (k - r) * (descPochhammer R (k - r)).eval a) *
          (C s * X + C c) ^ r * (derivative^[r] p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let cf : ℕ → ℕ → R := fun m r ↦
      (m.choose r : R) * s ^ (m - r) * (descPochhammer R (m - r)).eval a
    rw [affinePowDerivPoly_succ, ih, Finset.mul_sum, map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    have hterm : ∀ r ∈ Finset.range (k + 1),
        C (s * (a - k)) * (C (cf k r) * (C s * X + C c) ^ r * derivative^[r] p) +
          (C s * X + C c) * derivative (C (cf k r) * (C s * X + C c) ^ r * derivative^[r] p) =
        C ((k.choose r : R) * s ^ (k + 1 - r) * (descPochhammer R (k + 1 - r)).eval a) *
          (C s * X + C c) ^ r * derivative^[r] p +
        C (cf k r) * (C s * X + C c) ^ (r + 1) * derivative^[r + 1] p := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub : k + 1 - r = (k - r) + 1 := by omega
      have hpoch : (descPochhammer R (k + 1 - r)).eval a =
          (descPochhammer R (k - r)).eval a * (a - ((k : R) - (r : R))) := by
        rw [hsub, descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast,
          Nat.cast_sub hrk]
      rw [derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_affine_pow, ← Function.iterate_succ_apply' derivative r p]
      have hLr : (C s * X + C c) *
            (C (cf k r) * ((r : R[X]) * C s * (C s * X + C c) ^ (r - 1)) * derivative^[r] p) =
          C ((r : R) * s * cf k r) * (C s * X + C c) ^ r * derivative^[r] p := by
        cases r with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel, map_mul, map_natCast, pow_succ]; ring
      have hscalar : s * (a - (k : R)) * cf k r + (r : R) * s * cf k r =
          (k.choose r : R) * s ^ (k + 1 - r) * (descPochhammer R (k + 1 - r)).eval a := by
        rw [hpoch, hsub, pow_succ]; dsimp [cf]; ring
      rw [mul_add, ← add_assoc, hLr, ← hscalar]; simp only [map_add, map_mul, pow_succ]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    refine sum_range_shift_add k _ _ _ (by simp) (by simp [cf]) fun r _ ↦ ?_
    dsimp [cf]
    rw [Nat.succ_sub_succ k r, Nat.choose_succ_succ, Nat.cast_add]
    simp only [add_mul, map_add]; ring

/-- Applying `Polynomial.affinePowDerivPoly` does not increase `natDegree`. -/
theorem natDegree_affinePowDerivPoly_le {R : Type*} [Ring R] (s c a : R) (k : ℕ) (p : R[X]) :
    (affinePowDerivPoly s c a k p).natDegree ≤ p.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [affinePowDerivPoly_succ]
    set q := affinePowDerivPoly s c a k p
    refine le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_C_mul_le _ _) ih) ?_)
    by_cases hqd : q.derivative = 0
    · simp [hqd]
    · have hqpos : 1 ≤ q.natDegree := by
        by_contra h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega),
          derivative_C] at hqd
        exact hqd rfl
      calc ((C s * X + C c) * q.derivative).natDegree
          ≤ (C s * X + C c).natDegree + q.derivative.natDegree := natDegree_mul_le
        _ ≤ 1 + (q.natDegree - 1) :=
            Nat.add_le_add (natDegree_affine_le s c) (natDegree_derivative_le q)
        _ = q.natDegree := by omega
        _ ≤ p.natDegree := ih

/-- Analytic derivative bridge on `ℝ`: for `0 < s * η + c`,
`d^k/dt^k ((s t + c)^a p(t))|_{t = η} = (s η + c)^{a - k} (affinePowDerivPoly s c a k p)(η)`. -/
theorem deriv_iterate_rpow_affine_mul_eval (s c a : ℝ) (k : ℕ) (p : ℝ[X])
    {η : ℝ} (hη : 0 < s * η + c) :
    deriv^[k] (fun t ↦ (s * t + c) ^ a * p.eval t) η =
      (s * η + c) ^ (a - k) * (affinePowDerivPoly s c a k p).eval η := by
  induction k generalizing η with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hopen : IsOpen {t : ℝ | 0 < s * t + c} :=
      isOpen_lt continuous_const ((continuous_const.mul continuous_id).add continuous_const)
    have hev :
        deriv^[k] (fun t ↦ (s * t + c) ^ a * p.eval t) =ᶠ[nhds η]
          fun t ↦ (s * t + c) ^ (a - k) * (affinePowDerivPoly s c a k p).eval t :=
      Filter.eventually_of_mem (hopen.mem_nhds hη) fun t ht ↦ ih ht
    rw [hev.deriv_eq]
    set q := affinePowDerivPoly s c a k p
    have hlin : HasDerivAt (fun t : ℝ ↦ s * t + c) s η := by
      simpa using ((hasDerivAt_id η).const_mul s).add_const c
    have hprod := (hlin.rpow_const (p := a - (k : ℝ)) (Or.inl hη.ne')).fun_mul (q.hasDerivAt η)
    rw [hprod.deriv, affinePowDerivPoly_succ]
    have hexp : a - ((k + 1 : ℕ) : ℝ) = a - (k : ℝ) - 1 := by push_cast; ring
    have hpow : (s * η + c) ^ (a - (k : ℝ)) =
        (s * η + c) ^ (a - (k : ℝ) - 1) * (s * η + c) := by
      rw [← Real.rpow_add_one hη.ne']; ring_nf
    rw [hexp, hpow]; simp only [eval_add, eval_mul, eval_C, eval_X]; ring

end AffinePowDerivPoly

/-! ### Wronskian minor polynomial clearing and degree bounds -/

section WronskianMinors

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (η : R) : (∑ i ∈ s, f i).eval η = ∑ i ∈ s, (f i).eval η :=
  map_sum (evalRingHom η) f s

private lemma det_sum_rows {R : Type*} [CommRing R] {N : ℕ}
    (S : Fin N → Finset ℕ) (B : Fin N → ℕ → Fin N → R) :
    (Matrix.of fun t k ↦ ∑ m ∈ S t, B t m k).det =
      ∑ u ∈ Fintype.piFinset S, (Matrix.of fun t k ↦ B t (u t) k).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp_rw [Matrix.transpose_apply, Matrix.of_apply]
  have hstep :
      ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : R) * ∏ t : Fin N, ∑ m ∈ S t, B t m (σ t) =
        ∑ σ : Equiv.Perm (Fin N),
          ∑ u ∈ Fintype.piFinset S, (Equiv.Perm.sign σ : R) * ∏ t : Fin N, B t (u t) (σ t) :=
    Finset.sum_congr rfl fun σ _ ↦ by rw [Finset.prod_univ_sum, Finset.mul_sum]
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Matrix.det_transpose, Matrix.det_apply']; simp

private lemma det_row_scale {R : Type*} [CommRing R] {N : ℕ}
    (w : Fin N → R) (f : Fin N → Fin N → R) :
    (Matrix.of fun t k ↦ w t * f t k).det = (∏ t : Fin N, w t) * (Matrix.of f).det := by
  have h : (Matrix.of fun t k ↦ w t * f t k) = Matrix.diagonal w * Matrix.of f := by
    ext t k; simp [Matrix.diagonal_mul]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]

private lemma det_row_dep_eq_zero_of_not_injective {R : Type*} [CommRing R] {N : ℕ}
    {u : Fin N → ℕ} (hnot : ¬ Function.Injective u) (f : ℕ → Fin N → R) :
    (Matrix.of fun t k ↦ f (u t) k).det = 0 := by
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨t₁, t₂, heq, hne⟩ := hnot
  exact Matrix.det_zero_of_row_eq hne (by ext k; simp [heq])

private lemma derivative_iterate_zero {R : Type*} [Semiring R] (m : ℕ) :
    derivative^[m] (0 : R[X]) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_zero]

private lemma derivative_iterate_eq_zero_of_natDegree_lt {R : Type*} [Semiring R]
    (p : R[X]) {m : ℕ} (hm : p.natDegree < m) : derivative^[m] p = 0 := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, derivative_C, derivative_iterate_zero]
    · exact ih p.derivative (by have := natDegree_derivative_le p; omega)

private lemma natDegree_derivative_iterate_add_le {R : Type*} [Semiring R]
    (p : R[X]) {m : ℕ} (hne : derivative^[m] p ≠ 0) :
    (derivative^[m] p).natDegree + m ≤ p.natDegree := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hne ⊢
    have hstep := ih p.derivative hne
    have hpd : p.derivative ≠ 0 := fun h0 ↦ hne (by rw [h0, derivative_iterate_zero])
    have hppos : 1 ≤ p.natDegree := by
      by_contra h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega), derivative_C] at hpd
      exact hpd rfl
    have := natDegree_derivative_le p; omega

private lemma natDegree_derivWronskian_add_le {R : Type*} [CommRing R] {N : ℕ}
    (u : Fin N → ℕ) (r : Fin N → R[X])
    (hne : (Matrix.of fun t k ↦ derivative^[u t] (r k)).det ≠ 0) :
    (Matrix.of fun t k ↦ derivative^[u t] (r k)).det.natDegree + ∑ t : Fin N, u t ≤
      ∑ k : Fin N, (r k).natDegree := by
  rw [Matrix.det_apply'] at hne ⊢; simp_rw [Matrix.of_apply] at hne ⊢
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : Equiv.Perm (Fin N),
      (Equiv.Perm.sign σ : R[X]) * ∏ k : Fin N, derivative^[u (σ k)] (r k) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero fun σ _ ↦ hall σ)
  have hUle : ∑ t : Fin N, u t ≤ ∑ k : Fin N, (r k).natDegree := by
    have hpne : ∏ k : Fin N, derivative^[u (σ₀ k)] (r k) ≠ 0 := fun h ↦ by simp [h] at hσ₀
    calc ∑ t : Fin N, u t = ∑ k : Fin N, u (σ₀ k) := (Equiv.sum_comp σ₀ u).symm
      _ ≤ ∑ k : Fin N, (r k).natDegree := Finset.sum_le_sum fun k _ ↦ by
        by_contra hlt; push Not at hlt
        exact hpne (Finset.prod_eq_zero (Finset.mem_univ k)
          (derivative_iterate_eq_zero_of_natDegree_lt (r k) hlt))
  have hdeg_le :
      (∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : R[X]) * ∏ k : Fin N, derivative^[u (σ k)] (r k)).natDegree ≤
        (∑ k : Fin N, (r k).natDegree) - ∑ t : Fin N, u t := by
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
    by_cases hzero : ∏ k : Fin N, derivative^[u (σ k)] (r k) = 0
    · simp [hzero]
    · have hne_k : ∀ k : Fin N, derivative^[u (σ k)] (r k) ≠ 0 := fun k hk ↦
        hzero (Finset.prod_eq_zero (Finset.mem_univ k) hk)
      have hterm : (∏ k : Fin N, derivative^[u (σ k)] (r k)).natDegree + ∑ t : Fin N, u t ≤
          ∑ k : Fin N, (r k).natDegree := calc
        _ ≤ (∑ k : Fin N, (derivative^[u (σ k)] (r k)).natDegree) + ∑ k : Fin N, u (σ k) := by
            rw [Equiv.sum_comp σ u]; exact Nat.add_le_add_right (natDegree_prod_le _ _) _
        _ = ∑ k : Fin N, ((derivative^[u (σ k)] (r k)).natDegree + u (σ k)) :=
            (Finset.sum_add_distrib).symm
        _ ≤ ∑ k : Fin N, (r k).natDegree :=
            Finset.sum_le_sum fun k _ ↦ natDegree_derivative_iterate_add_le (r k) (hne_k k)
      rw [show ((Equiv.Perm.sign σ : ℤ) : R[X]) = C ((Equiv.Perm.sign σ : ℤ) : R) by simp]
      have := natDegree_C_mul_le ((Equiv.Perm.sign σ : ℤ) : R)
        (∏ k : Fin N, derivative^[u (σ k)] (r k))
      omega
  omega

/-- Cleared polynomial Wronskian minor associated to `N` affine-power-twisted polynomials
`(s x + c)^a r_k(x)` differentiated to orders `j_t < M + N`, expressed as an explicit sum over
injective derivative-order tuples `u : Fin N → ℕ`. -/
def affinePowWronskianMinor {R : Type*} [CommRing R] (s c a : R) (M : ℕ) {N : ℕ}
    (j : Fin N → ℕ) (r : Fin N → R[X]) : R[X] :=
  ∑ u ∈ (Fintype.piFinset fun t ↦ Finset.range (j t + 1)).filter (fun u ↦ Function.Injective u),
    (∏ t : Fin N,
        C ((j t).choose (u t) * s ^ (j t - u t) * (descPochhammer R (j t - u t)).eval a)) *
      (C s * X + C c) ^ (M * N + (∑ t : Fin N, u t) - ∑ t : Fin N, j t) *
      (Matrix.of fun t k ↦ derivative^[u t] (r k)).det

/-- Definitional expansion of `Polynomial.affinePowWronskianMinor`. -/
theorem affinePowWronskianMinor_def {R : Type*} [CommRing R] (s c a : R) (M : ℕ) {N : ℕ}
    (j : Fin N → ℕ) (r : Fin N → R[X]) :
    affinePowWronskianMinor s c a M j r =
      ∑ u ∈ (Fintype.piFinset fun t ↦ Finset.range (j t + 1)).filter
          (fun u ↦ Function.Injective u),
        (∏ t : Fin N,
            C ((j t).choose (u t) * s ^ (j t - u t) * (descPochhammer R (j t - u t)).eval a)) *
          (C s * X + C c) ^ (M * N + (∑ t : Fin N, u t) - ∑ t : Fin N, j t) *
          (Matrix.of fun t k ↦ derivative^[u t] (r k)).det := (rfl)

/-- Exact algebraic evaluation identity for `Polynomial.affinePowWronskianMinor` over any field `K`
at points `η` with `s * η + c ≠ 0`. -/
theorem eval_affinePowWronskianMinor {K : Type*} [Field K] (s c a : K) (M : ℕ) {N : ℕ}
    {j : Fin N → ℕ} (hj : Function.Injective j) (hbound : ∀ t, j t < M + N)
    (r : Fin N → K[X]) {η : K} (hη : s * η + c ≠ 0) :
    (affinePowWronskianMinor s c a M j r).eval η =
      (s * η + c) ^ ((M * N : ℤ) - ∑ t : Fin N, (j t : ℤ)) *
        (Matrix.of fun t k ↦ (affinePowDerivPoly s c a (j t) (r k)).eval η).det := by
  have hmat :
      (Matrix.of fun t k ↦ (affinePowDerivPoly s c a (j t) (r k)).eval η) =
        Matrix.of fun t k ↦ ∑ m ∈ Finset.range (j t + 1),
          (((j t).choose m : K) * s ^ (j t - m) * (descPochhammer K (j t - m)).eval a *
            (s * η + c) ^ m) * (derivative^[m] (r k)).eval η :=
    Matrix.ext fun t k ↦ by
      simp only [Matrix.of_apply, affinePowDerivPoly_eq_sum, eval_finset_sum, eval_mul, eval_C,
        eval_pow, eval_add, eval_X]
  rw [hmat, det_sum_rows, Finset.mul_sum, affinePowWronskianMinor_def, eval_finset_sum]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun u : Fin N → ℕ ↦ Function.Injective u)]
  have hnoninj :
      ∑ u ∈ (Fintype.piFinset fun t ↦ Finset.range (j t + 1)).filter
          (fun u ↦ ¬ Function.Injective u),
        (s * η + c) ^ ((M * N : ℤ) - ∑ t : Fin N, (j t : ℤ)) *
          (Matrix.of fun t k ↦ (((j t).choose (u t) : K) * s ^ (j t - u t) *
            (descPochhammer K (j t - u t)).eval a * (s * η + c) ^ (u t)) *
            (derivative^[u t] (r k)).eval η).det = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      rw [det_row_scale, det_row_dep_eq_zero_of_not_injective (Finset.mem_filter.mp hu).2
        (fun m k ↦ (derivative^[m] (r k)).eval η)]; simp
  rw [hnoninj, add_zero]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hinj : Function.Injective u := (Finset.mem_filter.mp hu).2
  rw [det_row_scale, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hle : ∑ t : Fin N, j t ≤ M * N + ∑ t : Fin N, u t := by
    have := sum_le_of_injective_lt hj hbound
    have := card_mul_pred_div_two_le_sum_of_injective hinj; omega
  have hzpow :
      (s * η + c) ^ ((M * N : ℤ) - ∑ t : Fin N, (j t : ℤ)) * (s * η + c) ^ (∑ t : Fin N, u t) =
        (s * η + c) ^ (M * N + (∑ t : Fin N, u t) - ∑ t : Fin N, j t) := by
    rw [← zpow_natCast _ (∑ t : Fin N, u t), ← zpow_add₀ hη,
      ← zpow_natCast _ (M * N + (∑ t : Fin N, u t) - ∑ t : Fin N, j t)]
    congr 1; rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum]; ring
  have hmap : ((Matrix.of fun t k ↦ derivative^[u t] (r k)).det).eval η =
      (Matrix.of fun t k ↦ (derivative^[u t] (r k)).eval η).det := by
    simpa [Matrix.map] using (evalRingHom η).map_det (Matrix.of fun t k ↦ derivative^[u t] (r k))
  simp only [eval_mul, eval_prod, eval_C, eval_pow, eval_add, eval_X, hmap]
  rw [← hzpow]; ring

/-- Real analytic evaluation identity for `Polynomial.affinePowWronskianMinor`: for `0 < s * η + c`,
multiplying the analytic Wronskian minor by `(s * η + c) ^ (M * N - a * N)` yields
`(affinePowWronskianMinor s c a M j r).eval η`. -/
theorem eval_affinePowWronskianMinor_real (s c a : ℝ) (M : ℕ) {N : ℕ}
    {j : Fin N → ℕ} (hj : Function.Injective j) (hbound : ∀ t, j t < M + N)
    (r : Fin N → ℝ[X]) {η : ℝ} (hη : 0 < s * η + c) :
    (affinePowWronskianMinor s c a M j r).eval η =
      (s * η + c) ^ ((M : ℝ) * N - a * N) *
        (Matrix.of fun t k ↦ deriv^[j t] (fun x ↦ (s * x + c) ^ a * (r k).eval x) η).det := by
  rw [eval_affinePowWronskianMinor s c a M hj hbound r hη.ne']
  have hmat :
      (Matrix.of fun t k ↦ deriv^[j t] (fun x ↦ (s * x + c) ^ a * (r k).eval x) η) =
        Matrix.of fun t k ↦
          (s * η + c) ^ (a - (j t : ℝ)) * (affinePowDerivPoly s c a (j t) (r k)).eval η :=
    Matrix.ext fun t k ↦ deriv_iterate_rpow_affine_mul_eval s c a (j t) (r k) hη
  rw [hmat, det_row_scale, ← Real.rpow_sum_of_pos hη, ← mul_assoc, ← Real.rpow_add hη]
  congr 1; rw [← Real.rpow_intCast]; congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]; ring

/-- Sharp degree bound for `Polynomial.affinePowWronskianMinor`: whenever `j : Fin N → ℕ` is
injective with `j t < M + N`, the cleared Wronskian minor has `natDegree` at most
`M * N + (∑ k, (r k).natDegree) - ∑ t, j t`. -/
theorem natDegree_affinePowWronskianMinor_le {R : Type*} [CommRing R] (s c a : R) (M : ℕ) {N : ℕ}
    {j : Fin N → ℕ} (hj : Function.Injective j) (hbound : ∀ t, j t < M + N)
    (r : Fin N → R[X]) :
    (affinePowWronskianMinor s c a M j r).natDegree ≤
      M * N + (∑ k : Fin N, (r k).natDegree) - ∑ t : Fin N, j t := by
  rw [affinePowWronskianMinor_def]
  refine natDegree_sum_le_of_forall_le _ _ fun u hu ↦ ?_
  have hinj : Function.Injective u := (Finset.mem_filter.mp hu).2
  set D := (Matrix.of fun t k ↦ derivative^[u t] (r k)).det
  by_cases hD : D = 0
  · simp [hD]
  · have hJle : ∑ t : Fin N, j t ≤ M * N + ∑ t : Fin N, u t := by
      have := sum_le_of_injective_lt hj hbound
      have := card_mul_pred_div_two_le_sum_of_injective hinj; omega
    have hDdeg : D.natDegree + ∑ t : Fin N, u t ≤ ∑ k : Fin N, (r k).natDegree :=
      natDegree_derivWronskian_add_le u r hD
    rw [← map_prod, mul_assoc]
    have hL := natDegree_affine_le s c
    have hpow := natDegree_pow_le (p := C s * X + C c) (n := M * N + (∑ t, u t) - ∑ t, j t)
    have hmul := natDegree_mul_le (p := (C s * X + C c) ^ (M * N + (∑ t, u t) - ∑ t, j t)) (q := D)
    have hcmul := natDegree_C_mul_le
      (∏ t : Fin N, (j t).choose (u t) * s ^ (j t - u t) * (descPochhammer R (j t - u t)).eval a)
      ((C s * X + C c) ^ (M * N + (∑ t, u t) - ∑ t, j t) * D)
    have : (M * N + (∑ t, u t) - ∑ t, j t) * (C s * X + C c).natDegree ≤
        M * N + (∑ t, u t) - ∑ t, j t := by nlinarith
    omega

/-- Degree bound for smooth exponential-twisted Wronskian minors: for any `M` polynomials
`q : Fin M → R[X]` and any row differentiation orders `i : Fin M → ℕ`, the determinant
`det (expDerivOp^[i t] (q k))` has `natDegree` at most `(∑ k, (q k).natDegree) - M * (M - 1) / 2`.
-/
theorem natDegree_expWronskianMinor_le {R : Type*} [CommRing R] {M : ℕ}
    (i : Fin M → ℕ) (q : Fin M → R[X]) :
    (Matrix.of fun t k ↦ expDerivOp^[i t] (q k)).det.natDegree ≤
      (∑ k : Fin M, (q k).natDegree) - M * (M - 1) / 2 := by
  have hmat :
      (Matrix.of fun t k ↦ expDerivOp^[i t] (q k)) =
        Matrix.of fun t k ↦
          ∑ m ∈ Finset.range (i t + 1), ((i t).choose m : R[X]) * derivative^[m] (q k) :=
    Matrix.ext fun t k ↦ expDerivOp_iterate_eq_sum (i t) (q k)
  rw [hmat, det_sum_rows]
  refine natDegree_sum_le_of_forall_le _ _ fun u _ ↦ ?_
  rw [det_row_scale]
  by_cases hinj : Function.Injective u
  · set D := (Matrix.of fun t k ↦ derivative^[u t] (q k)).det
    by_cases hD : D = 0
    · simp [hD]
    · have hDdeg : D.natDegree + ∑ t : Fin M, u t ≤ ∑ k : Fin M, (q k).natDegree :=
        natDegree_derivWronskian_add_le u q hD
      have hUlow := card_mul_pred_div_two_le_sum_of_injective hinj
      have hprodC : (∏ t : Fin M, ((i t).choose (u t) : R[X])) =
          C (∏ t : Fin M, ((i t).choose (u t) : R)) := by simp [map_prod]
      rw [hprodC]
      exact le_trans (natDegree_C_mul_le _ _) (by omega)
  · rw [det_row_dep_eq_zero_of_not_injective hinj (fun m k ↦ derivative^[m] (q k))]; simp

end WronskianMinors

/-! ### Block and last-column Laplace determinant expansions -/

section BlockLaplace

/-- Strictly increasing row-selection map `Fin M → Fin (M + N)` enumerating `S` when `S.card = M`
(and defaulting to `Fin.castAdd N` otherwise). -/
def blockLeftEmb {M N : ℕ} (S : Finset (Fin (M + N))) : Fin M → Fin (M + N) :=
  if h : S.card = M then S.orderEmbOfFin h else Fin.castAdd N

/-- Strictly increasing row-selection map `Fin N → Fin (M + N)` enumerating `Sᶜ` when `Sᶜ.card = N`
(and defaulting to `Fin.natAdd M` otherwise). -/
def blockRightEmb {M N : ℕ} (S : Finset (Fin (M + N))) : Fin N → Fin (M + N) :=
  if h : Sᶜ.card = N then Sᶜ.orderEmbOfFin h else Fin.natAdd M

/-- When `S.card = M`, `Polynomial.blockLeftEmb S` equals `S.orderEmbOfFin hS`. -/
theorem blockLeftEmb_of_card {M N : ℕ} {S : Finset (Fin (M + N))} (hS : S.card = M) :
    blockLeftEmb S = S.orderEmbOfFin hS := by simp [blockLeftEmb, hS]

/-- When `S.card = M`, `Polynomial.blockRightEmb S` equals `Sᶜ.orderEmbOfFin`. -/
theorem blockRightEmb_of_card {M N : ℕ} {S : Finset (Fin (M + N))} (hS : S.card = M) :
    blockRightEmb S = Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega) :=
  by simp [blockRightEmb, Finset.card_compl, hS]

theorem blockLeftEmb_strictMono {M N : ℕ} {S : Finset (Fin (M + N))} (hS : S.card = M) :
    StrictMono (blockLeftEmb S) := by
  rw [blockLeftEmb_of_card hS]; exact (S.orderEmbOfFin hS).strictMono

theorem blockRightEmb_strictMono {M N : ℕ} {S : Finset (Fin (M + N))} (hS : S.card = M) :
    StrictMono (blockRightEmb S) := by
  rw [blockRightEmb_of_card hS]; exact (Sᶜ.orderEmbOfFin _).strictMono

theorem blockLeftEmb_injective {M N : ℕ} {S : Finset (Fin (M + N))} (hS : S.card = M) :
    Function.Injective (blockLeftEmb S) := (blockLeftEmb_strictMono hS).injective

theorem blockRightEmb_injective {M N : ℕ} {S : Finset (Fin (M + N))} (hS : S.card = M) :
    Function.Injective (blockRightEmb S) := (blockRightEmb_strictMono hS).injective

theorem blockLeftEmb_mem {M N : ℕ} {S : Finset (Fin (M + N))} (hS : S.card = M) (i : Fin M) :
    blockLeftEmb S i ∈ S := by rw [blockLeftEmb_of_card hS]; exact Finset.orderEmbOfFin_mem S hS i

theorem blockRightEmb_mem_compl {M N : ℕ} {S : Finset (Fin (M + N))} (hS : S.card = M)
    (j : Fin N) : blockRightEmb S j ∈ Sᶜ := by
  rw [blockRightEmb_of_card hS]; exact Finset.orderEmbOfFin_mem Sᶜ _ j

private lemma blockShuffleFun_bijective {M N : ℕ} {S : Finset (Fin (M + N))} (hS : S.card = M) :
    Function.Bijective (Fin.addCases (blockLeftEmb S) (blockRightEmb S)) := by
  refine Finite.injective_iff_bijective.mp fun x y hxy ↦ ?_
  revert y hxy
  refine Fin.addCases ?_ ?_ x
  · intro i y; refine Fin.addCases ?_ ?_ y
    · intro i' h; simp only [Fin.addCases_left] at h
      exact congrArg (Fin.castAdd N) (blockLeftEmb_injective hS h)
    · intro j' h; simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ blockLeftEmb_mem hS i)
        (Finset.mem_compl.mp (blockRightEmb_mem_compl hS j'))
  · intro j y; refine Fin.addCases ?_ ?_ y
    · intro i' h; simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h.symm ▸ blockLeftEmb_mem hS i')
        (Finset.mem_compl.mp (blockRightEmb_mem_compl hS j))
    · intro j' h; simp only [Fin.addCases_right] at h
      exact congrArg (Fin.natAdd M) (blockRightEmb_injective hS h)

/-- Canonical `(M, N)`-unshuffle permutation on `Fin (M + N)` sending `Fin.castAdd N i` to
`blockLeftEmb S i` and `Fin.natAdd M j` to `blockRightEmb S j` when `S.card = M` (and `1`
otherwise). -/
def blockShufflePerm {M N : ℕ} (S : Finset (Fin (M + N))) : Equiv.Perm (Fin (M + N)) :=
  if h : S.card = M then
    Equiv.ofBijective (Fin.addCases (blockLeftEmb S) (blockRightEmb S))
      (blockShuffleFun_bijective h)
  else 1

theorem blockShufflePerm_castAdd {M N : ℕ} {S : Finset (Fin (M + N))} (hS : S.card = M)
    (i : Fin M) : blockShufflePerm S (Fin.castAdd N i) = blockLeftEmb S i := by
  simp [blockShufflePerm, hS]

theorem blockShufflePerm_natAdd {M N : ℕ} {S : Finset (Fin (M + N))} (hS : S.card = M)
    (j : Fin N) : blockShufflePerm S (Fin.natAdd M j) = blockRightEmb S j := by
  simp [blockShufflePerm, hS]

/-- The row indices selected by `blockLeftEmb S` and `blockRightEmb S` partition `Fin (M + N)`, so
their natural-number sums add to `(M + N) * (M + N - 1) / 2`. -/
theorem sum_blockLeftEmb_add_blockRightEmb {M N : ℕ} {S : Finset (Fin (M + N))}
    (hS : S.card = M) :
    (∑ i : Fin M, (blockLeftEmb S i : ℕ)) + (∑ j : Fin N, (blockRightEmb S j : ℕ)) =
      (M + N) * (M + N - 1) / 2 := by
  calc _ = (∑ i : Fin M, (blockShufflePerm S (Fin.castAdd N i) : ℕ)) +
            (∑ j : Fin N, (blockShufflePerm S (Fin.natAdd M j) : ℕ)) := by
          simp [blockShufflePerm_castAdd hS, blockShufflePerm_natAdd hS]
    _ = ∑ k : Fin (M + N), (blockShufflePerm S k : ℕ) :=
        (Fin.sum_univ_add (fun k : Fin (M + N) ↦ (blockShufflePerm S k : ℕ))).symm
    _ = ∑ k : Fin (M + N), (k : ℕ) :=
        Equiv.sum_comp (blockShufflePerm S) (fun k : Fin (M + N) ↦ (k : ℕ))
    _ = (M + N) * (M + N - 1) / 2 := sum_fin_val (M + N)

private def blockDiagPerm {M N : ℕ} (τ₁ : Equiv.Perm (Fin M)) (τ₂ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin (M + N)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ₁ τ₂)

private lemma blockDiagPerm_castAdd {M N : ℕ} (τ₁ : Equiv.Perm (Fin M))
    (τ₂ : Equiv.Perm (Fin N)) (i : Fin M) :
    blockDiagPerm τ₁ τ₂ (Fin.castAdd N i) = Fin.castAdd N (τ₁ i) := by
  change finSumFinEquiv (Equiv.Perm.sumCongr τ₁ τ₂ (finSumFinEquiv.symm (Fin.castAdd N i))) = _
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; simp

private lemma blockDiagPerm_natAdd {M N : ℕ} (τ₁ : Equiv.Perm (Fin M))
    (τ₂ : Equiv.Perm (Fin N)) (j : Fin N) :
    blockDiagPerm τ₁ τ₂ (Fin.natAdd M j) = Fin.natAdd M (τ₂ j) := by
  change finSumFinEquiv (Equiv.Perm.sumCongr τ₁ τ₂ (finSumFinEquiv.symm (Fin.natAdd M j))) = _
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; simp

private lemma sign_blockDiagPerm {M N : ℕ} (τ₁ : Equiv.Perm (Fin M)) (τ₂ : Equiv.Perm (Fin N)) :
    Equiv.Perm.sign (blockDiagPerm τ₁ τ₂) = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
  rw [blockDiagPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private lemma exists_blockDiagPerm_of_leftImg {M N : ℕ} {S : Finset (Fin (M + N))}
    (hS : S.card = M) {σ : Equiv.Perm (Fin (M + N))}
    (hleft : Finset.univ.image (fun i : Fin M ↦ σ (Fin.castAdd N i)) = S) :
    ∃ p : Equiv.Perm (Fin M) × Equiv.Perm (Fin N),
      blockShufflePerm S * blockDiagPerm p.1 p.2 = σ := by
  have himgL : Finset.univ.image (blockLeftEmb S) = S := by
    rw [blockLeftEmb_of_card hS, Finset.image_orderEmbOfFin_univ]
  have himgR : Finset.univ.image (blockRightEmb S) = Sᶜ := by
    rw [blockRightEmb_of_card hS, Finset.image_orderEmbOfFin_univ]
  let ρ : Equiv.Perm (Fin (M + N)) := (blockShufflePerm S)⁻¹ * σ
  have hL : ∀ i : Fin M, ∃ i' : Fin M, ρ (Fin.castAdd N i) = Fin.castAdd N i' := fun i ↦ by
    have hmem := hleft ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [← himgL, Finset.mem_image] at hmem; obtain ⟨i', _, hi'⟩ := hmem
    exact ⟨i', by
      change (blockShufflePerm S).symm (σ (Fin.castAdd N i)) = _
      rw [← hi', ← blockShufflePerm_castAdd hS i']; exact (blockShufflePerm S).symm_apply_apply _⟩
  have hR : ∀ j : Fin N, ∃ j' : Fin N, ρ (Fin.natAdd M j) = Fin.natAdd M j' := fun j ↦ by
    have hmem : σ (Fin.natAdd M j) ∈ Sᶜ := Finset.mem_compl.mpr <| by
      rw [← hleft, Finset.mem_image]; rintro ⟨i, _, hi⟩
      have hval := congrArg Fin.val (σ.injective hi)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
    rw [← himgR, Finset.mem_image] at hmem; obtain ⟨j', _, hj'⟩ := hmem
    exact ⟨j', by
      change (blockShufflePerm S).symm (σ (Fin.natAdd M j)) = _
      rw [← hj', ← blockShufflePerm_natAdd hS j']; exact (blockShufflePerm S).symm_apply_apply _⟩
  let f₁ := fun i ↦ Classical.choose (hL i)
  let f₂ := fun j ↦ Classical.choose (hR j)
  have hf₁ : ∀ i, ρ (Fin.castAdd N i) = Fin.castAdd N (f₁ i) := fun i ↦ Classical.choose_spec (hL i)
  have hf₂ : ∀ j, ρ (Fin.natAdd M j) = Fin.natAdd M (f₂ j) := fun j ↦ Classical.choose_spec (hR j)
  have hb₁ : Function.Bijective f₁ := Finite.injective_iff_bijective.mp fun a b hab ↦
    Fin.castAdd_injective M N (ρ.injective (by rw [hf₁ a, hf₁ b, hab]))
  have hb₂ : Function.Bijective f₂ := Finite.injective_iff_bijective.mp fun a b hab ↦
    Fin.natAdd_injective N M (ρ.injective (by rw [hf₂ a, hf₂ b, hab]))
  refine ⟨(Equiv.ofBijective f₁ hb₁, Equiv.ofBijective f₂ hb₂), ?_⟩
  have hρeq : blockDiagPerm (Equiv.ofBijective f₁ hb₁) (Equiv.ofBijective f₂ hb₂) = ρ := by
    ext k; refine Fin.addCases ?_ ?_ k
    · intro i; rw [blockDiagPerm_castAdd, Equiv.ofBijective_apply, hf₁ i]
    · intro j; rw [blockDiagPerm_natAdd, Equiv.ofBijective_apply, hf₂ j]
  rw [hρeq]; simp [ρ]

/-- Generalized block Laplace expansion of the determinant of an `(M + N) × (M + N)` matrix along
the first `M` columns and last `N` columns. -/
theorem det_block_laplace {R : Type*} [CommRing R] {M N : ℕ}
    (A : Matrix (Fin (M + N)) (Fin (M + N)) R) :
    A.det =
      ∑ S ∈ (Finset.univ : Finset (Fin (M + N))).powersetCard M,
        ((Equiv.Perm.sign (blockShufflePerm S) : ℤ) : R) *
          (A.submatrix (blockLeftEmb S) (Fin.castAdd N)).det *
          (A.submatrix (blockRightEmb S) (Fin.natAdd M)).det := by
  let leftImg : Equiv.Perm (Fin (M + N)) → Finset (Fin (M + N)) :=
    fun σ ↦ Finset.univ.image (fun i : Fin M ↦ σ (Fin.castAdd N i))
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (M + N)))),
      leftImg σ ∈ (Finset.univ : Finset (Fin (M + N))).powersetCard M := fun σ _ ↦ by
    rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
    change (Finset.univ.image (σ ∘ Fin.castAdd N)).card = M
    rw [Finset.card_image_of_injective _ (σ.injective.comp (Fin.castAdd_injective M N)),
      Finset.card_univ, Fintype.card_fin]
  rw [Matrix.det_apply', ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hSmem ↦ ?_
  have hS : S.card = M := (Finset.mem_powersetCard.mp hSmem).2
  let Φ : Equiv.Perm (Fin M) × Equiv.Perm (Fin N) → Equiv.Perm (Fin (M + N)) :=
    fun p ↦ blockShufflePerm S * blockDiagPerm p.1 p.2
  have himgL : Finset.univ.image (blockLeftEmb S) = S := by
    rw [blockLeftEmb_of_card hS, Finset.image_orderEmbOfFin_univ]
  have hΦ_mem : ∀ p : Equiv.Perm (Fin M) × Equiv.Perm (Fin N),
      Φ p ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (M + N)) ↦ leftImg σ = S) := by
    rintro ⟨τ₁, τ₂⟩; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; ext x
    simp only [leftImg, Finset.mem_image, Finset.mem_univ, true_and, Φ, Equiv.Perm.mul_apply,
      blockDiagPerm_castAdd, blockShufflePerm_castAdd hS]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ blockLeftEmb_mem hS (τ₁ i), fun hx ↦ ?_⟩
    rw [← himgL, Finset.mem_image] at hx; obtain ⟨j, _, rfl⟩ := hx; exact ⟨τ₁⁻¹ j, by simp⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨τ₁, τ₂⟩ ⟨τ₁', τ₂'⟩ h
    have hdiag := mul_left_cancel h
    refine Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun j ↦ ?_)
    · have := congrArg (fun σ : Equiv.Perm (Fin (M + N)) ↦ σ (Fin.castAdd N i)) hdiag
      simp only [blockDiagPerm_castAdd] at this; exact Fin.castAdd_injective M N this
    · have := congrArg (fun σ : Equiv.Perm (Fin (M + N)) ↦ σ (Fin.natAdd M j)) hdiag
      simp only [blockDiagPerm_natAdd] at this; exact Fin.natAdd_injective N M this
  have hsum_bij :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (M + N)) ↦ leftImg σ = S),
          (Equiv.Perm.sign σ : R) * ∏ k : Fin (M + N), A (σ k) k =
        ∑ p : Equiv.Perm (Fin M) × Equiv.Perm (Fin N),
          (Equiv.Perm.sign (Φ p) : R) * ∏ k : Fin (M + N), A (Φ p k) k := by
    symm
    refine Finset.sum_bij (fun p _ ↦ Φ p) (fun p _ ↦ hΦ_mem p)
      (fun _ _ _ _ h ↦ hΦ_inj h) (fun σ hσ ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨p, hp⟩ := exists_blockDiagPerm_of_leftImg hS (Finset.mem_filter.mp hσ).2
    exact ⟨p, Finset.mem_univ p, hp⟩
  rw [hsum_bij, Fintype.sum_prod_type]
  have hterm : ∀ (τ₁ : Equiv.Perm (Fin M)) (τ₂ : Equiv.Perm (Fin N)),
      (Equiv.Perm.sign (Φ (τ₁, τ₂)) : R) * ∏ k : Fin (M + N), A (Φ (τ₁, τ₂) k) k =
        ((Equiv.Perm.sign (blockShufflePerm S) : ℤ) : R) *
          (((Equiv.Perm.sign τ₁ : ℤ) : R) *
            ∏ i : Fin M, A (blockLeftEmb S (τ₁ i)) (Fin.castAdd N i)) *
          (((Equiv.Perm.sign τ₂ : ℤ) : R) *
            ∏ j : Fin N, A (blockRightEmb S (τ₂ j)) (Fin.natAdd M j)) := fun τ₁ τ₂ ↦ by
    have hsign : (Equiv.Perm.sign (Φ (τ₁, τ₂)) : R) =
        ((Equiv.Perm.sign (blockShufflePerm S) : ℤ) : R) *
          ((Equiv.Perm.sign τ₁ : ℤ) : R) * ((Equiv.Perm.sign τ₂ : ℤ) : R) := by
      dsimp [Φ]; rw [map_mul, sign_blockDiagPerm]
      simp only [Units.val_mul, Int.cast_mul, mul_assoc]
    have hprod : ∏ k : Fin (M + N), A (Φ (τ₁, τ₂) k) k =
        (∏ i : Fin M, A (blockLeftEmb S (τ₁ i)) (Fin.castAdd N i)) *
          (∏ j : Fin N, A (blockRightEmb S (τ₂ j)) (Fin.natAdd M j)) := by
      rw [Fin.prod_univ_add]
      simp only [Φ, Equiv.Perm.mul_apply, blockDiagPerm_castAdd, blockDiagPerm_natAdd,
        blockShufflePerm_castAdd hS, blockShufflePerm_natAdd hS]
    rw [hsign, hprod]; ring
  simp_rw [hterm]
  rw [Matrix.det_apply', Matrix.det_apply']
  simp_rw [Matrix.submatrix_apply, ← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]

/-- Last-column Laplace expansion of the determinant of an `(n + 1) × (n + 1)` matrix along column
`Fin.last n`. -/
theorem det_snoc_col {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.det =
      ∑ i : Fin (n + 1),
        (-1 : R) ^ ((i : ℕ) + n) * A i (Fin.last n) *
          (A.submatrix i.succAbove Fin.castSucc).det := by
  simpa [Fin.val_last, Fin.succAbove_last] using Matrix.det_succ_column A (Fin.last n)

end BlockLaplace

end Polynomial

end
