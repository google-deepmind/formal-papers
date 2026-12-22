module

public import PaperLib.RepresentationTheory.Symmetric.TensorStandard
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import PaperLib.Combinatorics.SymmetricFunction.HookContent
import PaperLib.Probability.RandomMatrix.CircularMorris
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Combinatorics.Young.HookLength.BetaNumbers
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Laguerre--Schur Selberg Integrals and Factorial-Hankel Determinants

Under standard Lean axioms, generalized rising and falling factorials on Young diagrams,
hook-partition specializations and $N \to 0$ replica limits, factorial-Hankel determinant
identities, complex 1D Laguerre moment integrals, and the $N$-dimensional Laguerre--Schur
Selberg integral evaluation.

## Main declarations

* Generalized rising and falling factorials (`YoungDiagram`): `YoungDiagram.diagramRisingFactorial`,
  `YoungDiagram.diagramFallingFactorial` (`_def`, `_bot`, `_eq_diagramRisingFactorial_transpose`),
  `YoungDiagram.diagramRisingFactorial_ofPartition_eq_prod_factorial`,
  `YoungDiagram.diagramFallingFactorial_ofPartition_eq_prod_factorial`,
  `YoungDiagram.diagramRisingFactorial_eq_zero_of_lt_colLen`,
  `YoungDiagram.eval_one_diagramSchurPoly_eq_finrank_mul_diagramRisingFactorial`,
  `YoungDiagram.diagramRisingFactorial_hookPartition`,
  `YoungDiagram.diagramFallingFactorial_hookPartition`,
  `YoungDiagram.X_sq_dvd_diagramRisingFactorial_of_mem_one_one`,
  `YoungDiagram.tendsto_diagramRisingFactorial_hookPartition_div`,
  `YoungDiagram.tendsto_diagramRisingFactorial_div_of_mem_one_one`.
* Factorial-Hankel determinants (`Matrix`):
  `Matrix.det_factorial_add_sub_eq_prod_factorial_mul_vandermonde`,
  `Matrix.det_partition_factorial_eq_mul_diagramRisingFactorial_sq`,
  `Matrix.factorial_mul_det_partition_factorial_eq`.
* Complex 1D Laguerre moments & $N$-dimensional Laguerre--Schur Selberg integrals
  (`ProbabilityTheory`): `ProbabilityTheory.integrableOn_Ioi_cexp_neg_mul_pow`,
  `ProbabilityTheory.integral_Ioi_cexp_neg_mul_pow`,
  `ProbabilityTheory.laguerreVandermondeIntegral` (`_def`, `_eq`),
  `ProbabilityTheory.laguerreSchurIntegral_eq`.
* Non-vacuity and sharpness witnesses (`N = 1, 2`):
  `ProbabilityTheory.laguerreVandermondeIntegral_witness_one`,
  `ProbabilityTheory.laguerreVandermondeIntegral_witness_two`,
  `ProbabilityTheory.laguerreSchurIntegral_witness_two_indiscrete`,
  `ProbabilityTheory.laguerreSchurIntegral_witness_two_ones`,
  `Matrix.det_partition_factorial_sharpness_one`,
  `Matrix.det_partition_factorial_witness_two_zero`.

## References

* Marcel Novaes, *Semiclassical approach to $S$ matrix energy correlations and time delay in
  chaotic systems*, arXiv:2202.08609 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators Nat Polynomial Topology

/-! ### Part 1: Generalized rising and falling factorials on Young diagrams -/

namespace YoungDiagram

section CommRing

variable {R : Type*} [CommRing R]

/-- The generalized rising factorial $[x]^\lambda = \prod_{(i, j) \in \lambda} (x + j - i)$
of a Young diagram `lam` evaluated at `x : R`. -/
@[expose]
def diagramRisingFactorial (x : R) (lam : YoungDiagram) : R :=
  ∏ c ∈ lam.cells, (x + c.2 - c.1)

/-- The generalized falling factorial $[x]_\lambda = \prod_{(i, j) \in \lambda} (x + i - j)$
of a Young diagram `lam` evaluated at `x : R`. -/
@[expose]
def diagramFallingFactorial (x : R) (lam : YoungDiagram) : R :=
  ∏ c ∈ lam.cells, (x + c.1 - c.2)

/-- Definitional expansion of `YoungDiagram.diagramRisingFactorial`. -/
theorem diagramRisingFactorial_def (x : R) (lam : YoungDiagram) :
    diagramRisingFactorial x lam = ∏ c ∈ lam.cells, (x + c.2 - c.1) := rfl

/-- Definitional expansion of `YoungDiagram.diagramFallingFactorial`. -/
theorem diagramFallingFactorial_def (x : R) (lam : YoungDiagram) :
    diagramFallingFactorial x lam = ∏ c ∈ lam.cells, (x + c.1 - c.2) := rfl

@[simp, grind =]
theorem diagramRisingFactorial_bot (x : R) :
    diagramRisingFactorial x (⊥ : YoungDiagram) = 1 := by
  simp [diagramRisingFactorial_def]

@[simp, grind =]
theorem diagramFallingFactorial_eq_diagramRisingFactorial_transpose (x : R) (lam : YoungDiagram) :
    diagramFallingFactorial x lam = diagramRisingFactorial x lam.transpose := by
  rw [diagramFallingFactorial_def, diagramRisingFactorial_def]
  exact Finset.prod_equiv (Equiv.prodComm ℕ ℕ) (by simp) (by simp)

/-- Ring homomorphisms commute with `YoungDiagram.diagramRisingFactorial`. -/
theorem map_diagramRisingFactorial {S : Type*} [CommRing S] (f : R →+* S) (x : R)
    (lam : YoungDiagram) :
    f (diagramRisingFactorial x lam) = diagramRisingFactorial (f x) lam := by
  simp only [diagramRisingFactorial_def, map_prod, map_sub, map_add, map_natCast]

/-- If `N < lam.colLen 0`, then `diagramRisingFactorial (N : R) lam = 0` because
cell `(N, 0)` belongs to `lam`. -/
theorem diagramRisingFactorial_eq_zero_of_lt_colLen {N : ℕ} {lam : YoungDiagram}
    (hcol : N < lam.colLen 0) :
    diagramRisingFactorial (N : R) lam = 0 := by
  rw [diagramRisingFactorial_def]
  refine Finset.prod_eq_zero (by simpa using mem_iff_lt_colLen.mpr hcol) ?_
  simp

end CommRing

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

private lemma prod_range_add_one_eq_div_factorial (A r : ℕ) :
    ∏ k ∈ Finset.range r, ((A + k + 1 : ℕ) : K) = (((A + r)! : ℕ) : K) / ((A ! : ℕ) : K) := by
  induction r with
  | zero =>
    have hA : ((A ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero A)
    simp [div_self hA]
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, ← Nat.add_assoc A r 1, Nat.factorial_succ (A + r), Nat.cast_mul]
    have hA : ((A ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero A)
    field_simp [hA]

private lemma prod_range_sub_eq_factorial_div {B r : ℕ} (hrB : r ≤ B) :
    ∏ k ∈ Finset.range r, ((B - k : ℕ) : K) = ((B ! : ℕ) : K) / (((B - r)! : ℕ) : K) := by
  induction r with
  | zero =>
    have hB : ((B ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
    simp [div_self hB]
  | succ r ih =>
    rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hrB)]
    have hsub : B - r = (B - (r + 1)) + 1 := by omega
    have hfac : ((B - r)! : ℕ) = (B - r) * (B - (r + 1))! := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]
    have hfacK : (((B - r)! : ℕ) : K) = ((B - r : ℕ) : K) * (((B - (r + 1))! : ℕ) : K) := by
      rw [hfac, Nat.cast_mul]
    have h1 : ((B - r : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (((B - (r + 1))! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfacK]
    field_simp [h1, h2]

/-- Factorial-quotient row formula for `YoungDiagram.diagramRisingFactorial` over a field `K` of
characteristic zero: for `lam.colLen 0 ≤ n` and `n ≤ N`,
`diagramRisingFactorial (N : K) lam =`
`∏ j : Fin n, ((N + lam.rowLen j - 1 - j)! : K) / ((N - 1 - j)! : K)`. -/
theorem diagramRisingFactorial_ofPartition_eq_prod_factorial (lam : YoungDiagram) {n N : ℕ}
    (hlam : lam.colLen 0 ≤ n) (hnN : n ≤ N) :
    diagramRisingFactorial (N : K) lam =
      ∏ j : Fin n, (((N + lam.rowLen j - 1 - j)! : K) / ((N - 1 - j)! : K)) := by
  rw [diagramRisingFactorial_def, prod_cells_eq_prod_range lam hlam,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hjN : (j : ℕ) < N := lt_of_lt_of_le j.isLt hnN
  have h1 : (N - 1 - (j : ℕ)) + lam.rowLen j = N + lam.rowLen j - 1 - (j : ℕ) := by omega
  rw [← h1, ← prod_range_add_one_eq_div_factorial]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp only
  have h2 : N + k = (N - 1 - (j : ℕ) + k + 1) + (j : ℕ) := by omega
  rw [← Nat.cast_add, h2, Nat.cast_add]
  ring

/-- Factorial-quotient row formula for `YoungDiagram.diagramFallingFactorial` over a field `K` of
characteristic zero: for `lam.colLen 0 ≤ n` and `lam.rowLen 0 ≤ M`,
`diagramFallingFactorial (M : K) lam =`
`∏ j : Fin n, ((M + j)! : K) / ((M + j - lam.rowLen j)! : K)`. -/
theorem diagramFallingFactorial_ofPartition_eq_prod_factorial (lam : YoungDiagram) {n M : ℕ}
    (hlam : lam.colLen 0 ≤ n) (hM : lam.rowLen 0 ≤ M) :
    diagramFallingFactorial (M : K) lam =
      ∏ j : Fin n, (((M + j)! : K) / ((M + j - lam.rowLen j)! : K)) := by
  rw [diagramFallingFactorial_def, prod_cells_eq_prod_range lam hlam,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hrle : lam.rowLen j ≤ M + (j : ℕ) :=
    (lam.rowLen_anti 0 j (Nat.zero_le j)).trans (hM.trans (Nat.le_add_right M j))
  rw [← prod_range_sub_eq_factorial_div hrle]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  dsimp only
  have hk' : k ≤ M + (j : ℕ) := (Finset.mem_range.mp hk).le.trans hrle
  rw [Nat.cast_sub hk', Nat.cast_add]

/-- All-ones specialization of `TauCeti.schurPoly (Fin N) K lam` in terms of the rational Specht
dimension and `YoungDiagram.diagramRisingFactorial`, valid for all `N : ℕ` (both
`lam.parts.card ≤ N` and `N < lam.parts.card`). -/
theorem eval_one_diagramSchurPoly_eq_finrank_mul_diagramRisingFactorial {m N : ℕ}
    (lam : m.Partition) :
    MvPolynomial.eval 1 (TauCeti.schurPoly (Fin N) K lam) =
      ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : K) / (m ! : K)) *
        diagramRisingFactorial (N : K) (ofPartition lam) := by
  by_cases hlam : lam.parts.card ≤ N
  · rw [TauCeti.eval_one_schurPoly_eq_prod_div lam hlam, Finset.prod_div_distrib]
    have hmul : ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : K) *
        ∏ c ∈ (ofPartition lam).cells,
          ((ofPartition lam).hookLength c : K)) = (m ! : K) := by
      exact_mod_cast TauCeti.finrank_spechtModule_mul_prod_hookLength lam
    have hhook0 : (∏ c ∈ (ofPartition lam).cells,
        ((ofPartition lam).hookLength c : K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun c _ ↦
        Nat.cast_ne_zero.mpr ((ofPartition lam).hookLength_pos c).ne'
    have hdiv : ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : K) / (m ! : K)) =
        (∏ c ∈ (ofPartition lam).cells,
          ((ofPartition lam).hookLength c : K))⁻¹ := by
      rw [div_eq_inv_mul, ← hmul]
      field_simp [hhook0]
    rw [← diagramRisingFactorial_def, hdiv, div_eq_mul_inv, mul_comm]
  · have hlt : N < lam.parts.card := not_le.mp hlam
    have hcol : N < (ofPartition lam).colLen 0 := by
      rwa [colLen_zero_ofPartition]
    rw [TauCeti.schurPoly_eq_zero_of_card_lt lam (by simpa using hlt), map_zero,
      diagramRisingFactorial_eq_zero_of_lt_colLen hcol, mul_zero]

end CharZeroField

section HookAndReplica

/-- Rising factorial of a hook partition `(n - k, 1^k)` (`k < n`):
`[x]^{(n - k, 1^k)} = ∏_{j < n} (x - k + j)`. -/
theorem diagramRisingFactorial_hookPartition {R : Type*} [CommRing R] (x : R)
    {n k : ℕ} (hk : k < n) :
    diagramRisingFactorial x (ofPartition (PaperLib.Nat.Partition.hookPartition n k)) =
      ∏ j ∈ Finset.range n, (x - k + j) := by
  set μ := ofPartition (PaperLib.Nat.Partition.hookPartition n k)
  have hcol : μ.colLen 0 = k + 1 := PaperLib.Nat.Partition.colLen_zero_ofPartition_hookPartition hk
  rw [diagramRisingFactorial_def, prod_cells_eq_prod_range μ hcol.le,
    Finset.prod_range_succ', PaperLib.Nat.Partition.rowLen_ofPartition_hookPartition_zero hk]
  have htail : (∏ r ∈ Finset.range k, ∏ c ∈ Finset.range (μ.rowLen (r + 1)),
      (x + (c : R) - ((r + 1 : ℕ) : R))) =
      ∏ r ∈ Finset.range k, (x - (k : R) + (r : R)) := by
    rw [← Finset.prod_range_reflect (fun r ↦ x - (k : R) + (r : R)) k]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hr' : r < k := Finset.mem_range.mp hr
    rw [PaperLib.Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hk (by omega),
      ite_eq_left (by omega : r + 1 ≤ k)]
    simp [Nat.cast_sub (by omega : r ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  have hhead : (∏ c ∈ Finset.range (n - k), (x + (c : R) - ((0 : ℕ) : R))) =
      ∏ c ∈ Finset.range (n - k), (x - (k : R) + ((k + c : ℕ) : R)) := by
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_zero, sub_zero]
    ring
  rw [htail, hhead, ← Finset.prod_range_add, Nat.add_sub_of_le hk.le]

/-- Falling factorial of a hook partition `(m - l, 1^l)` (`l < m`):
`[x]_{(m - l, 1^l)} = ∏_{j < m} (x + l - j)`. -/
theorem diagramFallingFactorial_hookPartition {R : Type*} [CommRing R] (x : R)
    {m l : ℕ} (hl : l < m) :
    diagramFallingFactorial x (ofPartition (PaperLib.Nat.Partition.hookPartition m l)) =
      ∏ j ∈ Finset.range m, (x + l - j) := by
  rw [diagramFallingFactorial_eq_diagramRisingFactorial_transpose,
    ← ofPartition_conjugate, PaperLib.Nat.Partition.conjugate_hookPartition hl,
    diagramRisingFactorial_hookPartition x (by omega : m - 1 - l < m),
    ← Finset.prod_range_reflect (fun j ↦ x + (l : R) - (j : R)) m]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' : j < m := Finset.mem_range.mp hj
  rw [Nat.cast_sub (by omega : l ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_sub (by omega : j ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  ring

private lemma diagramRisingFactorial_eq_sq_mul_of_mem_one_one {R : Type*} [CommRing R]
    (x : R) {lam : YoungDiagram} (h11 : (1, 1) ∈ lam) :
    diagramRisingFactorial x lam =
      x ^ 2 * ∏ c ∈ (lam.cells.erase (0, 0)).erase (1, 1), (x + c.2 - c.1) := by
  have h00 : (0, 0) ∈ lam :=
    lam.isLowerSet (Prod.mk_le_mk.mpr ⟨zero_le_one, zero_le_one⟩) h11
  have h00_mem : (0, 0) ∈ lam.cells := by simpa using h00
  have h11_mem : (1, 1) ∈ lam.cells.erase (0, 0) :=
    Finset.mem_erase.mpr ⟨by decide, by simpa using h11⟩
  rw [diagramRisingFactorial_def, ← Finset.mul_prod_erase lam.cells _ h00_mem,
    ← Finset.mul_prod_erase (lam.cells.erase (0, 0)) _ h11_mem]
  have hf00 : x + ((0, 0) : ℕ × ℕ).2 - ((0, 0) : ℕ × ℕ).1 = x := by simp
  have hf11 : x + ((1, 1) : ℕ × ℕ).2 - ((1, 1) : ℕ × ℕ).1 = x := by simp
  rw [hf00, hf11]
  ring

/-- If `(1, 1) ∈ lam`, then `X ^ 2` divides `diagramRisingFactorial Polynomial.X lam` in `R[X]`. -/
theorem X_sq_dvd_diagramRisingFactorial_of_mem_one_one {R : Type*} [CommRing R]
    {lam : YoungDiagram} (h11 : (1, 1) ∈ lam) :
    (Polynomial.X : R[X]) ^ 2 ∣ diagramRisingFactorial (Polynomial.X : R[X]) lam :=
  ⟨_, diagramRisingFactorial_eq_sq_mul_of_mem_one_one (Polynomial.X : R[X]) h11⟩

/-- Replica limit as `N → 0` for a hook partition `(n - k, 1^k)`:
`[N]^{(n - k, 1^k)} / N → (-1)^k (n - k - 1)! k!` as `N → 0` in `𝓝[≠] (0 : ℂ)`. -/
theorem tendsto_diagramRisingFactorial_hookPartition_div {n k : ℕ} (hk : k < n) :
    Filter.Tendsto
      (fun N : ℂ ↦
        diagramRisingFactorial N (ofPartition (PaperLib.Nat.Partition.hookPartition n k)) / N)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ)
      (nhds (((-1 : ℂ) ^ k) * (((n - k - 1)! * k ! : ℕ) : ℂ))) := by
  have hcont : Continuous (fun N : ℂ ↦
      ∏ j ∈ (Finset.range n).erase k, (N - (k : ℂ) + (j : ℂ))) := by
    fun_prop
  have heq : (fun N : ℂ ↦
      diagramRisingFactorial N (ofPartition (PaperLib.Nat.Partition.hookPartition n k)) / N)
      =ᶠ[nhdsWithin 0 {(0 : ℂ)}ᶜ]
      (fun N : ℂ ↦ ∏ j ∈ (Finset.range n).erase k, (N - (k : ℂ) + (j : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with N (hN : N ≠ 0)
    rw [diagramRisingFactorial_hookPartition N hk, ← Finset.mul_prod_erase (Finset.range n)
      (fun j : ℕ ↦ N - (k : ℂ) + (j : ℂ)) (Finset.mem_range.mpr hk)]
    simp only [sub_add_cancel, mul_div_cancel_left₀ _ hN]
  have hlim := (tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)).congr' heq.symm
  have hsplit : (Finset.range n).erase k = Finset.range k ∪ Finset.Ico (k + 1) n := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico (k + 1) n) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
  have h1 : (∏ j ∈ Finset.range k, ((0 : ℂ) - (k : ℂ) + (j : ℂ))) =
      (-1 : ℂ) ^ k * (k ! : ℂ) := by
    have hneg : (∏ j ∈ Finset.range k, ((0 : ℂ) - (k : ℂ) + (j : ℂ))) =
        ∏ j ∈ Finset.range k, (-((k - j : ℕ) : ℂ)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Nat.cast_sub (Finset.mem_range.mp hj).le]
      ring
    rw [hneg, Finset.prod_neg, Finset.card_range, ← Nat.cast_prod,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have h2 : (∏ j ∈ Finset.Ico (k + 1) n, ((0 : ℂ) - (k : ℂ) + (j : ℂ))) =
      ((n - k - 1)! : ℂ) := by
    rw [Finset.prod_Ico_eq_prod_range]
    have hcast : (∏ m ∈ Finset.range (n - (k + 1)),
          ((0 : ℂ) - (k : ℂ) + ((k + 1 + m : ℕ) : ℂ))) =
        (((∏ m ∈ Finset.range (n - (k + 1)), (m + 1)) : ℕ) : ℂ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      push_cast
      ring
    rw [hcast, Finset.prod_range_add_one_eq_factorial, show n - (k + 1) = n - k - 1 by omega]
  have hval : (∏ j ∈ (Finset.range n).erase k, ((0 : ℂ) - (k : ℂ) + (j : ℂ))) =
      ((-1 : ℂ) ^ k) * (((n - k - 1)! * k ! : ℕ) : ℂ) := by
    rw [hsplit, Finset.prod_union hdisj, h1, h2, Nat.cast_mul]
    ring
  exact hval ▸ hlim

/-- Replica limit as `N → 0` for any non-hook Young diagram (`(1, 1) ∈ lam`):
`[N]^\lambda / N → 0` as `N → 0` in `𝓝[≠] (0 : ℂ)`. -/
theorem tendsto_diagramRisingFactorial_div_of_mem_one_one {lam : YoungDiagram}
    (h11 : (1, 1) ∈ lam) :
    Filter.Tendsto (fun N : ℂ ↦ diagramRisingFactorial N lam / N)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
  have hcont : Continuous (fun N : ℂ ↦
      N * ∏ c ∈ (lam.cells.erase (0, 0)).erase (1, 1), (N + c.2 - c.1)) := by
    fun_prop
  have heq : (fun N : ℂ ↦ diagramRisingFactorial N lam / N) =ᶠ[nhdsWithin 0 {(0 : ℂ)}ᶜ]
      (fun N : ℂ ↦ N * ∏ c ∈ (lam.cells.erase (0, 0)).erase (1, 1), (N + c.2 - c.1)) := by
    filter_upwards [self_mem_nhdsWithin] with N (hN : N ≠ 0)
    rw [diagramRisingFactorial_eq_sq_mul_of_mem_one_one N h11, sq, mul_assoc,
      mul_div_cancel_left₀ _ hN]
  refine (tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)).congr' heq.symm |>.trans ?_
  simp

end HookAndReplica

end YoungDiagram

/-! ### Part 2: Factorial-Hankel determinant identities -/

namespace Matrix

private noncomputable def fallingShiftPoly (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∏ t ∈ Finset.range m, (Polynomial.X + Polynomial.C ((t + 1 : ℕ) : R))

private lemma monic_fallingShiftPoly (R : Type*) [CommRing R] (m : ℕ) :
    (fallingShiftPoly R m).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _

private lemma natDegree_fallingShiftPoly (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    (fallingShiftPoly R m).natDegree = m := by
  induction m with
  | zero => simp [fallingShiftPoly]
  | succ m ih =>
    rw [fallingShiftPoly, Finset.prod_range_succ, ← fallingShiftPoly,
      (monic_fallingShiftPoly R m).natDegree_mul (Polynomial.monic_X_add_C _),
      Polynomial.natDegree_X_add_C, ih]

private lemma coeff_fallingShiftPoly_self (R : Type*) [CommRing R] (m : ℕ) :
    (fallingShiftPoly R m).coeff m = 1 := by
  nontriviality R
  nth_rw 2 [← natDegree_fallingShiftPoly R m]
  exact (monic_fallingShiftPoly R m).leadingCoeff

private lemma coeff_fallingShiftPoly_of_lt (R : Type*) [CommRing R] {m r : ℕ} (hmr : m < r) :
    (fallingShiftPoly R m).coeff r = 0 := by
  nontriviality R
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_fallingShiftPoly R m).trans_lt hmr)

private lemma factorial_mul_eval_fallingShiftPoly (R : Type*) [CommRing R] (n m : ℕ) :
    ((n ! : ℕ) : R) * (fallingShiftPoly R m).eval (n : R) = (((n + m)! : ℕ) : R) := by
  induction m with
  | zero => simp [fallingShiftPoly]
  | succ m ih =>
    rw [fallingShiftPoly, Finset.prod_range_succ, Polynomial.eval_mul, ← fallingShiftPoly,
      ← mul_assoc, ih, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hnat : (n + m)! * (n + (m + 1)) = (n + (m + 1))! := by
      rw [← Nat.add_assoc n m 1, Nat.factorial_succ (n + m), mul_comm]
    rw [← Nat.cast_add, ← Nat.cast_mul, hnat]

private lemma finrank_spechtModule_partition_zero (nu : Nat.Partition 0) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) nu) = 1 := by
  have hmul := TauCeti.finrank_spechtModule_mul_prod_hookLength nu
  have hcells : (YoungDiagram.ofPartition nu).cells = ∅ :=
    Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition nu)
  rw [hcells, Finset.prod_empty, mul_one, Nat.factorial_zero] at hmul
  exact hmul

private lemma det_vandermonde_rev {R : Type*} [CommRing R] (N : ℕ) (x : Fin N → R) :
    (Matrix.of fun i j : Fin N ↦ x i ^ (N - 1 - (j : ℕ))).det =
      ∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l), (x j - x l) := by
  have hsub : Matrix.transpose (Matrix.of fun i j : Fin N ↦ x i ^ (N - 1 - (j : ℕ))) =
      (Matrix.transpose (Matrix.vandermonde x)).submatrix Fin.revPerm id := by
    ext j i
    have hrev : (Fin.revPerm j : ℕ) = N - 1 - (j : ℕ) := by
      rw [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, id_eq, hrev]
  have h1 : (Matrix.of fun i j : Fin N ↦ x i ^ (N - 1 - (j : ℕ))).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : R) *
        (Matrix.vandermonde x).det := by
    rw [← Matrix.det_transpose, hsub, Matrix.det_permute, Matrix.det_transpose]
  have h2 : (Matrix.vandermonde (x ∘ Fin.revPerm)).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : R) *
        (Matrix.vandermonde x).det := by
    have hsub2 : Matrix.vandermonde (x ∘ Fin.revPerm) =
        (Matrix.vandermonde x).submatrix Fin.revPerm id := by
      ext i j
      simp [Matrix.vandermonde_apply]
    rw [hsub2, Matrix.det_permute]
  rw [h1, ← h2, Matrix.det_vandermonde]
  simp_rw [show ∀ j : Fin N, Finset.univ.filter (fun l : Fin N ↦ j < l) = Finset.Ioi j by
    intro j; ext l; simp]
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij'
    (fun p _ ↦ ⟨Fin.revPerm p.2, Fin.revPerm p.1⟩)
    (fun p _ ↦ ⟨Fin.revPerm p.2, Fin.revPerm p.1⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp ⊢
      exact Fin.rev_lt_rev.mpr hp)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp ⊢
      exact Fin.rev_lt_rev.mpr hp)
    (fun p _ ↦ Sigma.ext (Fin.revPerm.symm_apply_apply p.1)
      (heq_of_eq (Fin.revPerm.symm_apply_apply p.2)))
    (fun p _ ↦ Sigma.ext (Fin.revPerm.symm_apply_apply p.1)
      (heq_of_eq (Fin.revPerm.symm_apply_apply p.2)))
    (fun _ _ ↦ rfl)

/-- Factorial-Hankel determinant identity over any commutative ring `R`:
`det ((a_j + N - 1 - k)!)_{j,k < N} = (∏_{j < N} a_j!) ∏_{0 ≤ j < l < N} (a_j - a_l)`. -/
theorem det_factorial_add_sub_eq_prod_factorial_mul_vandermonde
    {R : Type*} [CommRing R] (N : ℕ) (a : Fin N → ℕ) :
    (Matrix.of fun j k : Fin N ↦ (((a j + (N - 1 - (k : ℕ)))! : ℕ) : R)).det =
      (∏ j : Fin N, ((a j)! : R)) *
        ∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l), ((a j : R) - (a l : R)) := by
  let x : Fin N → R := fun j ↦ (a j : R)
  let W : Matrix (Fin N) (Fin N) R := Matrix.of fun j m : Fin N ↦ x j ^ (N - 1 - (m : ℕ))
  let U : Matrix (Fin N) (Fin N) R :=
    Matrix.of fun m k : Fin N ↦ (fallingShiftPoly R (N - 1 - (k : ℕ))).coeff (N - 1 - (m : ℕ))
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U fun i j
        (hij : OrderDual.toDual j < OrderDual.toDual i) ↦ by
      have hlt : i < j := hij
      have hjN : (j : ℕ) < N := j.isLt
      exact coeff_fallingShiftPoly_of_lt R (by omega)]
    exact Finset.prod_eq_one fun i _ ↦ coeff_fallingShiftPoly_self R (N - 1 - (i : ℕ))
  have hWU : (Matrix.of fun j k : Fin N ↦ (((a j + (N - 1 - (k : ℕ)))! : ℕ) : R)) =
      Matrix.diagonal (fun j ↦ ((a j)! : R)) * (W * U) := by
    ext j k
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_apply,
      ← factorial_mul_eval_fallingShiftPoly]
    congr 1
    have hsum : ∑ m : Fin N, W j m * U m k =
        ∑ r ∈ Finset.range N, (fallingShiftPoly R (N - 1 - (k : ℕ))).coeff r * x j ^ r := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun m ↦ ?_
      have hrev : (Fin.revPerm m : ℕ) = N - 1 - (m : ℕ) := by
        rw [Fin.revPerm_apply, Fin.val_rev]
        omega
      dsimp only [W, U]
      rw [Matrix.of_apply, Matrix.of_apply, hrev]
      ring
    rw [hsum]
    nontriviality R
    have hkN : (k : ℕ) < N := k.isLt
    have hdeg : (fallingShiftPoly R (N - 1 - (k : ℕ))).natDegree < N := by
      rw [natDegree_fallingShiftPoly]
      omega
    change Polynomial.eval (x j) (fallingShiftPoly R (N - 1 - (k : ℕ))) = _
    exact Polynomial.eval_eq_sum_range' hdeg (x j)
  rw [hWU, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hU_det, mul_one]
  exact congrArg _ (det_vandermonde_rev N x)

/-- Partition factorial-Hankel determinant identity over `ℂ`: for `nu : m.Partition` with
`nu.parts.card ≤ N`,
`det ((nu_j + 2N - 2 - j - k)!) = (∏_{j < N} (j!)^2) · (dim_ℚ S^nu / m!) · ([N]^nu)^2`. -/
theorem det_partition_factorial_eq_mul_diagramRisingFactorial_sq (N m : ℕ)
    (nu : m.Partition) (hnu : nu.parts.card ≤ N) :
    (Matrix.of fun j k : Fin N ↦
        (((YoungDiagram.ofPartition nu).rowLen j + 2 * N - 2 - (j : ℕ) - (k : ℕ))! : ℂ)).det =
      (∏ j ∈ Finset.range N, (((j ! ^ 2) : ℕ) : ℂ)) *
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) nu) : ℂ) / (m ! : ℂ)) *
        (YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition nu)) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hparts : nu.parts = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hnu)
    have hm0 : m = 0 := by simpa [hparts] using nu.parts_sum.symm
    subst hm0
    have hbot : YoungDiagram.ofPartition nu = ⊥ :=
      YoungDiagram.ext ((Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition nu)).trans
        YoungDiagram.cells_bot.symm)
    rw [finrank_spechtModule_partition_zero nu, hbot]
    simp
  · set lam := YoungDiagram.ofPartition nu
    have hlam : lam.colLen 0 ≤ N := (YoungDiagram.colLen_zero_ofPartition nu).trans_le hnu
    let a : Fin N → ℕ := fun j ↦ lam.rowLen j + N - 1 - (j : ℕ)
    have ha_eq : ∀ j : Fin N, a j = lam.betaNumber N j := fun j ↦ by
      have hjN : (j : ℕ) < N := j.isLt
      dsimp only [a]
      rw [YoungDiagram.betaNumber_def]
      omega
    have hentry : (Matrix.of fun j k : Fin N ↦
          (((lam.rowLen j + 2 * N - 2 - (j : ℕ) - (k : ℕ))! : ℕ) : ℂ)) =
        Matrix.of fun j k : Fin N ↦ (((a j + (N - 1 - (k : ℕ)))! : ℕ) : ℂ) := by
      ext j k
      have hjN : (j : ℕ) < N := j.isLt
      have hkN : (k : ℕ) < N := k.isLt
      simp only [Matrix.of_apply, a]
      congr 2
      omega
    rw [hentry, det_factorial_add_sub_eq_prod_factorial_mul_vandermonde (R := ℂ) N a]
    have hrise : YoungDiagram.diagramRisingFactorial (N : ℂ) lam =
        (∏ j : Fin N, ((a j)! : ℂ)) / (∏ j ∈ Finset.range N, (j ! : ℂ)) := by
      rw [YoungDiagram.diagramRisingFactorial_ofPartition_eq_prod_factorial
            (K := ℂ) lam hlam le_rfl,
        Finset.prod_div_distrib, ← Finset.prod_range_reflect (fun j ↦ ((j ! : ℕ) : ℂ)) N,
        ← Fin.prod_univ_eq_prod_range (fun j ↦ (((N - 1 - j)! : ℕ) : ℂ)) N]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hjN : (j : ℕ) < N := j.isLt
      have ha_j : N + lam.rowLen j - 1 - (j : ℕ) = a j := by dsimp only [a]; omega
      rw [ha_j]
    have hbeta : ((∏ c ∈ lam.cells, lam.hookLength c : ℕ) : ℂ) *
        (∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l),
          ((a j : ℂ) - (a l : ℂ))) =
        ∏ j : Fin N, ((a j)! : ℂ) := by
      have hnat := congrArg (Nat.cast (R := ℂ))
        (YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial lam hlam)
      simp only [Nat.cast_mul, Nat.cast_prod] at hnat
      have hprod1 : (∏ i ∈ Finset.range N, ((lam.betaNumber N i)! : ℂ)) =
          ∏ j : Fin N, ((a j)! : ℂ) := by
        rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ ((lam.betaNumber N i)! : ℂ)) N]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [ha_eq]
      have hprod2 : (∏ i ∈ Finset.range N,
            ∏ j ∈ Finset.Ico (i + 1) N, ((lam.betaNumber N i - lam.betaNumber N j : ℕ) : ℂ)) =
          ∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l),
            ((a j : ℂ) - (a l : ℂ)) := by
        rw [← Fin.prod_univ_eq_prod_range
          (fun i : ℕ ↦ ∏ j ∈ Finset.Ico (i + 1) N,
            ((lam.betaNumber N i - lam.betaNumber N j : ℕ) : ℂ)) N]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hIco : Finset.Ico ((j : ℕ) + 1) N = Finset.Ioo (j : ℕ) N := by
          ext l; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega
        rw [hIco, ← Fin.map_valEmbedding_Ioi, Finset.prod_map,
          show Finset.univ.filter (fun l : Fin N ↦ j < l) = Finset.Ioi j by ext l; simp]
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hlt : lam.betaNumber N l < lam.betaNumber N j :=
          lam.betaNumber_lt_betaNumber (Fin.lt_def.mp (Finset.mem_Ioi.mp hl)) l.isLt
        rw [Fin.valEmbedding_apply, Nat.cast_sub hlt.le, ha_eq, ha_eq]
      rw [hprod1, hprod2] at hnat
      simpa [Nat.cast_prod] using hnat
    have hspecht : ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) nu) : ℂ) *
        ((∏ c ∈ lam.cells, lam.hookLength c : ℕ) : ℂ)) = (m ! : ℂ) := by
      exact_mod_cast TauCeti.finrank_spechtModule_mul_prod_hookLength nu
    have hfac_prod : (∏ j ∈ Finset.range N, (j ! : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hhook_prod : ((∏ c ∈ lam.cells, lam.hookLength c : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr fun c _ ↦ Nat.cast_ne_zero.mpr (lam.hookLength_pos c).ne'
    have hm0 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsq_prod : (∏ j ∈ Finset.range N, (((j ! ^ 2) : ℕ) : ℂ)) =
        (∏ j ∈ Finset.range N, (j ! : ℂ)) ^ 2 := by
      simp_rw [Nat.cast_pow, Finset.prod_pow]
    have ha_prod : (∏ j : Fin N, ((a j)! : ℂ)) =
        (∏ j ∈ Finset.range N, (j ! : ℂ)) * YoungDiagram.diagramRisingFactorial (N : ℂ) lam := by
      rw [hrise, mul_div_cancel₀ _ hfac_prod]
    have hvand_prod : (∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l),
          ((a j : ℂ) - (a l : ℂ))) =
        (∏ j : Fin N, ((a j)! : ℂ)) / ((∏ c ∈ lam.cells, lam.hookLength c : ℕ) : ℂ) := by
      rw [eq_div_iff hhook_prod, mul_comm, hbeta]
    have hdiv_eq : ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) nu) : ℂ) / (m ! : ℂ)) =
        ((∏ c ∈ lam.cells, lam.hookLength c : ℕ) : ℂ)⁻¹ := by
      rw [div_eq_inv_mul, ← hspecht]
      field_simp [hhook_prod]
    rw [hvand_prod, ha_prod, hsq_prod, hdiv_eq]
    ring

private lemma factorial_mul_prod_range_factorial (N : ℕ) :
    (N ! : ℕ) * (∏ j ∈ Finset.range N, j !) = ∏ j ∈ Finset.range N, (j + 1)! := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc
      (N + 1)! * ((∏ j ∈ Finset.range N, j !) * N !)
        = (N + 1)! * ((N ! : ℕ) * ∏ j ∈ Finset.range N, j !) := by ring
      _ = (N + 1)! * ∏ j ∈ Finset.range N, (j + 1)! := by rw [ih]
      _ = (∏ j ∈ Finset.range N, (j + 1)!) * (N + 1)! := by ring

/-- `N!`-scaled partition factorial-Hankel determinant identity over `ℂ`:
`N! · det ((nu_j + 2N - 2 - j - k)!) = (∏_{j < N} (j + 1)! j!) · (dim_ℚ S^nu / m!) · ([N]^nu)^2`. -/
theorem factorial_mul_det_partition_factorial_eq (N m : ℕ)
    (nu : m.Partition) (hnu : nu.parts.card ≤ N) :
    (N ! : ℂ) *
        (Matrix.of fun j k : Fin N ↦
          (((YoungDiagram.ofPartition nu).rowLen j + 2 * N - 2 - (j : ℕ) - (k : ℕ))! : ℂ)).det =
      (∏ j ∈ Finset.range N, (((j + 1)! * j ! : ℕ) : ℂ)) *
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) nu) : ℂ) / (m ! : ℂ)) *
        (YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition nu)) ^ 2 := by
  rw [det_partition_factorial_eq_mul_diagramRisingFactorial_sq N m nu hnu]
  have hprod : (N ! : ℂ) * (∏ j ∈ Finset.range N, (((j ! ^ 2) : ℕ) : ℂ)) =
      ∏ j ∈ Finset.range N, (((j + 1)! * j ! : ℕ) : ℂ) := by
    exact_mod_cast (by
      simp_rw [sq, Finset.prod_mul_distrib (f := fun j ↦ j !) (g := fun j ↦ j !),
        ← mul_assoc, factorial_mul_prod_range_factorial]
      exact (Finset.prod_mul_distrib (s := Finset.range N)
        (f := fun j ↦ (j + 1)!) (g := fun j ↦ j !)).symm)
  linear_combination
    (((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) nu) : ℂ) / (m ! : ℂ)) *
      (YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition nu)) ^ 2) * hprod

end Matrix

/-! ### Part 3: Complex 1D Laguerre moments and $N$-dimensional Laguerre--Schur Selberg integrals -/

namespace ProbabilityTheory

open MeasureTheory Set

/-- Integrability of `x ↦ exp (-α * x) * x ^ k` on `(0, ∞)` for `0 < α.re`. -/
theorem integrableOn_Ioi_cexp_neg_mul_pow {α : ℂ} (hα : 0 < α.re) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-α * x) * (x : ℂ) ^ k) (Set.Ioi 0) volume := by
  have hgamma : Integrable (Set.indicator (Set.Ioi (0 : ℝ))
      (fun y : ℝ ↦ Real.exp (-y) * y ^ k)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    simpa [Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show (0 : ℝ) < (k + 1 : ℕ) by positivity)
  have hscaled : IntegrableOn (fun x : ℝ ↦ Real.exp (-α.re * x) * (α.re * x) ^ k)
      (Set.Ioi (0 : ℝ)) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have hcomp := (integrable_comp_mul_left_iff
      (Set.indicator (Set.Ioi (0 : ℝ)) (fun y : ℝ ↦ Real.exp (-y) * y ^ k)) hα.ne').mpr hgamma
    refine hcomp.congr (.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · have hax : 0 < α.re * x := mul_pos hα hx
      simp [Set.indicator, hx, hax]
    · have hax : ¬ (0 < α.re * x) := fun h ↦ hx ((mul_pos_iff_of_pos_left hα).mp h)
      simp [Set.indicator, hx, hax]
  have hreal : IntegrableOn (fun x : ℝ ↦ Real.exp (-α.re * x) * x ^ k)
      (Set.Ioi (0 : ℝ)) volume := by
    have hdiv := hscaled.const_mul ((α.re ^ k)⁻¹)
    refine hdiv.congr (.of_forall fun x ↦ ?_)
    have hne : α.re ^ k ≠ 0 := pow_ne_zero k hα.ne'
    dsimp only
    rw [mul_pow]
    field_simp [hne]
  refine hreal.mono' ?_ ?_
  · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.pow k)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    simp

/-- Complex 1D Laguerre moment integral: for `0 < α.re` and `k : ℕ`,
`∫ x in Ioi 0, exp (-α * x) * x ^ k = k! / α ^ (k + 1)`. -/
theorem integral_Ioi_cexp_neg_mul_pow {α : ℂ} (hα : 0 < α.re) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-α * x) * (x : ℂ) ^ k = (k ! : ℂ) / α ^ (k + 1) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hofReal : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := fun x ↦
    Complex.ofRealCLM.hasDerivAt (x := x)
  have hexp_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (-α * (t : ℂ)))
      (-α * Complex.exp (-α * (x : ℂ))) x := fun x ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ -α * (t : ℂ)) (-α) x := by
      simpa using (hofReal x).const_mul (-α)
    simpa [mul_comm] using hl.cexp
  induction k with
  | zero =>
    have htend : Filter.Tendsto (fun R : ℝ ↦
        ∫ x in (0 : ℝ)..R, Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ 0)
        Filter.atTop (nhds (∫ x in Set.Ioi (0 : ℝ),
          Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ 0)) :=
      intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_Ioi_cexp_neg_mul_pow hα 0)
        Filter.tendsto_id
    have hformula : (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ 0)
        =ᶠ[Filter.atTop] (fun R : ℝ ↦ α⁻¹ - α⁻¹ * Complex.exp (-α * (R : ℂ))) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R _hR
      let F : ℝ → ℂ := fun t ↦ -α⁻¹ * Complex.exp (-α * (t : ℂ))
      have hF : ∀ x ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt F (Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ 0) x := fun x _ ↦ by
        convert (hexp_deriv x).const_mul (-α⁻¹) using 1
        simp [hα0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (Continuous.intervalIntegrable (by fun_prop) 0 R)]
      simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      ring
    have hexp0 : Filter.Tendsto (fun R : ℝ ↦ Complex.exp (-α * (R : ℂ)))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun R : ℝ ↦ ‖Complex.exp (-α * (R : ℂ))‖) =
          fun R : ℝ ↦ Real.exp (-α.re * R) := funext fun R ↦ by
        rw [Complex.norm_exp]; simp
      rw [hnorm]
      exact Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    have hrhs : Filter.Tendsto (fun R : ℝ ↦ α⁻¹ - α⁻¹ * Complex.exp (-α * (R : ℂ)))
        Filter.atTop (nhds (((0 ! : ℕ) : ℂ) / α ^ (0 + 1))) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp0))
    exact tendsto_nhds_unique htend (hrhs.congr' hformula.symm)
  | succ k ih =>
    have htend : Filter.Tendsto (fun R : ℝ ↦
        ∫ x in (0 : ℝ)..R, Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ (k + 1))
        Filter.atTop (nhds (∫ x in Set.Ioi (0 : ℝ),
          Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ (k + 1))) :=
      intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_Ioi_cexp_neg_mul_pow hα (k + 1))
        Filter.tendsto_id
    have htend_prev : Filter.Tendsto (fun R : ℝ ↦
        ∫ x in (0 : ℝ)..R, Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ k)
        Filter.atTop (nhds ((k ! : ℂ) / α ^ (k + 1))) :=
      ih ▸ intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_Ioi_cexp_neg_mul_pow hα k)
        Filter.tendsto_id
    have hformula : (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ (k + 1))
        =ᶠ[Filter.atTop] (fun R : ℝ ↦
          -α⁻¹ * Complex.exp (-α * (R : ℂ)) * (R : ℂ) ^ (k + 1) +
            ((k + 1 : ℕ) : ℂ) / α *
              ∫ x in (0 : ℝ)..R, Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ k) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R _hR
      let G : ℝ → ℂ := fun t ↦ -α⁻¹ * Complex.exp (-α * (t : ℂ)) * (t : ℂ) ^ (k + 1)
      have hG : ∀ x ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt G (Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ (k + 1) -
            ((k + 1 : ℕ) : ℂ) / α * (Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ k)) x :=
        fun x _ ↦ by
          have hp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (k + 1))
              (((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k) x := by
            convert (hofReal x).pow (k + 1) using 1
            simp
          convert ((hexp_deriv x).const_mul (-α⁻¹)).mul hp using 1
          simp only [Nat.cast_add, Nat.cast_one]
          field_simp [hα0]
          ring
      have hint1 : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ (k + 1))
          volume 0 R :=
        Continuous.intervalIntegrable (by fun_prop) 0 R
      have hint2 : IntervalIntegrable (fun x : ℝ ↦
          ((k + 1 : ℕ) : ℂ) / α * (Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ k)) volume 0 R :=
        Continuous.intervalIntegrable (by fun_prop) 0 R
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hint1.sub hint2)
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hsub
      have hG0 : G 0 = 0 := by simp [G]
      rw [hG0, sub_zero] at hsub
      linear_combination hsub
    have hbd : Filter.Tendsto (fun R : ℝ ↦
        -α⁻¹ * Complex.exp (-α * (R : ℂ)) * (R : ℂ) ^ (k + 1)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun R : ℝ ↦ ‖-α⁻¹ * Complex.exp (-α * (R : ℂ)) * (R : ℂ) ^ (k + 1)‖)
          =ᶠ[Filter.atTop] (fun R : ℝ ↦
            ‖α⁻¹‖ * (R ^ (((k + 1 : ℕ) : ℝ)) * Real.exp (-α.re * R))) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hR, Real.rpow_natCast]
        simp [mul_comm, mul_left_comm]
      have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        (((k + 1 : ℕ) : ℝ)) α.re hα).const_mul ‖α⁻¹‖
      rw [mul_zero] at h0
      exact h0.congr' hnorm.symm
    have hrhs : Filter.Tendsto (fun R : ℝ ↦
        -α⁻¹ * Complex.exp (-α * (R : ℂ)) * (R : ℂ) ^ (k + 1) +
          ((k + 1 : ℕ) : ℂ) / α *
            ∫ x in (0 : ℝ)..R, Complex.exp (-α * (x : ℂ)) * (x : ℂ) ^ k)
        Filter.atTop (nhds (((k + 1)! : ℂ) / α ^ (k + 2))) := by
      have hlim : (0 : ℂ) + ((k + 1 : ℕ) : ℂ) / α * ((k ! : ℕ) / α ^ (k + 1)) =
          ((k + 1)! : ℂ) / α ^ (k + 2) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp [hα0]
        ring
      rw [← hlim]
      exact hbd.add (htend_prev.const_mul (((k + 1 : ℕ) : ℂ) / α))
    exact tendsto_nhds_unique htend (hrhs.congr' hformula.symm)

/-- The $N$-dimensional Laguerre--Vandermonde Selberg integral over $(0, \infty)^N$:
`∫_{x ∈ (0, ∞)^N} exp (-α ∑ j, x_j) (∏_{j < l} (x_l - x_j))^2 dx`. -/
@[expose]
def laguerreVandermondeIntegral (N : ℕ) (α : ℂ) : ℂ :=
  ∫ x : Fin N → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi 0),
    Complex.exp (-α * ∑ j : Fin N, x j) *
      ((∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l), (x l - x j)) ^ 2 : ℝ)

/-- Definitional expansion of `ProbabilityTheory.laguerreVandermondeIntegral`. -/
theorem laguerreVandermondeIntegral_def (N : ℕ) (α : ℂ) :
    laguerreVandermondeIntegral N α =
      ∫ x : Fin N → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi 0),
        Complex.exp (-α * ∑ j : Fin N, x j) *
          ((∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l),
            (x l - x j)) ^ 2 : ℝ) := rfl

/-- **Laguerre--Schur Selberg integral** over $(0, \infty)^N$: for `0 < α.re`,
`∫_{x ∈ (0, ∞)^N} exp (-α ∑ j, x_j) (∏_{j < l} (x_l - x_j))^2 s_nu(x) dx =`
`α^{-(N^2 + m)} (∏_{j < N} (j + 1)! j!) (dim_ℚ S^nu / m!) ([N]^nu)^2`. -/
theorem laguerreSchurIntegral_eq (N m : ℕ) (nu : m.Partition) {α : ℂ} (hα : 0 < α.re) :
    ∫ x : Fin N → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi 0),
        Complex.exp (-α * ∑ j : Fin N, x j) *
          ((∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l), (x l - x j)) ^ 2 : ℝ) *
          MvPolynomial.eval (fun j ↦ (x j : ℂ)) (TauCeti.schurPoly (Fin N) ℂ nu) =
      α ^ (-(N ^ 2 + m : ℤ)) *
        (∏ j ∈ Finset.range N, (((j + 1)! * j ! : ℕ) : ℂ)) *
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) nu) : ℂ) / (m ! : ℂ)) *
        (YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition nu)) ^ 2 := by
  by_cases hnu : nu.parts.card ≤ N
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hparts : nu.parts = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hnu)
      have hm0 : m = 0 := by simpa [hparts] using nu.parts_sum.symm
      subst hm0
      have hbot : YoungDiagram.ofPartition nu = ⊥ :=
        YoungDiagram.ext ((Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition nu)).trans
          YoungDiagram.cells_bot.symm)
      rw [Matrix.finrank_spechtModule_partition_zero nu, hbot]
      simp [measureReal_def, volume_pi_pi]
    · set lam := YoungDiagram.ofPartition nu
      have hlam : lam.colLen 0 ≤ N := (YoungDiagram.colLen_zero_ofPartition nu).trans_le hnu
      let f : Fin N → ℝ → ℂ :=
        fun j t ↦ Complex.exp (-(α / 2) * (t : ℂ)) * (t : ℂ) ^ (lam.rowLen j + N - 1 - (j : ℕ))
      let g : Fin N → ℝ → ℂ :=
        fun k t ↦ Complex.exp (-(α / 2) * (t : ℂ)) * (t : ℂ) ^ (N - 1 - (k : ℕ))
      have hintegrand : ∀ x : Fin N → ℝ,
          Complex.exp (-α * ∑ j : Fin N, x j) *
            ((∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l),
              (x l - x j)) ^ 2 : ℝ) *
            MvPolynomial.eval (fun j ↦ (x j : ℂ)) (TauCeti.schurPoly (Fin N) ℂ nu) =
          (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
            (Matrix.of fun i k : Fin N ↦ g k (x i)).det := fun x ↦ by
        let y : Fin N → ℂ := fun i ↦ (x i : ℂ)
        have hf_det : (Matrix.of fun i j : Fin N ↦ f j (x i)).det =
            (∏ i : Fin N, Complex.exp (-(α / 2) * y i)) *
              (Matrix.of fun i j : Fin N ↦ y i ^ (lam.betaNumber N j)).det := by
          have hmat : (Matrix.of fun i j : Fin N ↦ f j (x i)) =
              Matrix.of fun i j : Fin N ↦
                Complex.exp (-(α / 2) * y i) * y i ^ (lam.betaNumber N j) := by
            ext i j
            have hjN : (j : ℕ) < N := j.isLt
            simp only [Matrix.of_apply, f, y, YoungDiagram.betaNumber_def]
            congr 2
            omega
          rw [hmat]
          exact Matrix.det_mul_column (fun i ↦ Complex.exp (-(α / 2) * y i))
            (Matrix.of fun i j : Fin N ↦ y i ^ (lam.betaNumber N j))
        have hg_det : (Matrix.of fun i k : Fin N ↦ g k (x i)).det =
            (∏ i : Fin N, Complex.exp (-(α / 2) * y i)) *
              (Matrix.of fun i k : Fin N ↦ y i ^ (N - 1 - (k : ℕ))).det :=
          Matrix.det_mul_column (fun i ↦ Complex.exp (-(α / 2) * y i))
            (Matrix.of fun i k : Fin N ↦ y i ^ (N - 1 - (k : ℕ)))
        have heval_alt : ∀ e : Fin N → ℕ,
            MvPolynomial.eval y (TauCeti.alternant (Fin N) ℂ e) =
              (Matrix.of fun i j : Fin N ↦ y i ^ e j).det := fun e ↦ by
          rw [TauCeti.alternant_def, RingHom.map_det]
          congr 1
          ext i j
          simp
        have hbialt := congrArg (MvPolynomial.eval y)
          (TauCeti.diagramSchurPoly_mul_alternant (R := ℂ) N lam hlam)
        rw [map_mul (MvPolynomial.eval y), heval_alt, heval_alt] at hbialt
        have hschur_eq : MvPolynomial.eval y (TauCeti.schurPoly (Fin N) ℂ nu) =
            MvPolynomial.eval y (TauCeti.diagramSchurPoly N ℂ lam) := by
          simp [TauCeti.schurPoly_eq_rename, lam]
        have hexp_prod : (∏ i : Fin N, Complex.exp (-(α / 2) * y i)) *
            (∏ i : Fin N, Complex.exp (-(α / 2) * y i)) =
            Complex.exp (-α * ∑ j : Fin N, x j) := by
          rw [← Finset.prod_mul_distrib]
          have hpair : (∏ i : Fin N, Complex.exp (-(α / 2) * y i) *
              Complex.exp (-(α / 2) * y i)) =
              ∏ i : Fin N, Complex.exp (-α * y i) :=
            Finset.prod_congr rfl fun i _ ↦ by
              rw [← Complex.exp_add]; congr 1; ring
          rw [hpair, ← Complex.exp_sum, ← Finset.mul_sum]
          congr 1
          simp [y]
        have hvand_sq : (Matrix.of fun i k : Fin N ↦ y i ^ (N - 1 - (k : ℕ))).det *
            (Matrix.of fun i k : Fin N ↦ y i ^ (N - 1 - (k : ℕ))).det =
            ((∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l),
              (x l - x j)) ^ 2 : ℝ) := by
          rw [Matrix.det_vandermonde_rev N y, ← sq]
          push_cast
          rw [← Finset.prod_pow, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Finset.prod_pow, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          simp only [y]
          ring
        rw [hf_det, hg_det, hschur_eq]
        calc
          Complex.exp (-α * ∑ j : Fin N, x j) *
              ((∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l),
                (x l - x j)) ^ 2 : ℝ) *
              MvPolynomial.eval y (TauCeti.diagramSchurPoly N ℂ lam)
            = ((∏ i : Fin N, Complex.exp (-(α / 2) * y i)) *
                (∏ i : Fin N, Complex.exp (-(α / 2) * y i))) *
                ((MvPolynomial.eval y (TauCeti.diagramSchurPoly N ℂ lam) *
                  (Matrix.of fun i k : Fin N ↦ y i ^ (N - 1 - (k : ℕ))).det) *
                  (Matrix.of fun i k : Fin N ↦ y i ^ (N - 1 - (k : ℕ))).det) := by
                rw [hexp_prod, ← hvand_sq]; ring
          _ = ((∏ i : Fin N, Complex.exp (-(α / 2) * y i)) *
                (Matrix.of fun i j : Fin N ↦ y i ^ (lam.betaNumber N j)).det) *
                ((∏ i : Fin N, Complex.exp (-(α / 2) * y i)) *
                  (Matrix.of fun i k : Fin N ↦ y i ^ (N - 1 - (k : ℕ))).det) := by
                rw [hbialt]; ring
      let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
      have hvol_eq : (volume : Measure (Fin N → ℝ)).restrict
          (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioi (0 : ℝ)) =
          Measure.pi (fun _ : Fin N ↦ μ) :=
        Measure.restrict_pi_pi (μ := fun _ : Fin N ↦ (volume : Measure ℝ))
          (fun _ : Fin N ↦ Set.Ioi (0 : ℝ))
      have hfg_fun : ∀ j k : Fin N, (fun t : ℝ ↦ f j t * g k t) = fun t : ℝ ↦
          Complex.exp (-α * (t : ℂ)) *
            (t : ℂ) ^ (lam.rowLen j + 2 * N - 2 - (j : ℕ) - (k : ℕ)) := by
        intro j k
        have hjN : (j : ℕ) < N := j.isLt
        have hkN : (k : ℕ) < N := k.isLt
        ext t
        dsimp only [f, g]
        have hexp : Complex.exp (-(α / 2) * (t : ℂ)) * Complex.exp (-(α / 2) * (t : ℂ)) =
            Complex.exp (-α * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        have hpow_exp : (lam.rowLen j + N - 1 - (j : ℕ)) + (N - 1 - (k : ℕ)) =
            lam.rowLen j + 2 * N - 2 - (j : ℕ) - (k : ℕ) := by omega
        calc
          Complex.exp (-(α / 2) * (t : ℂ)) * (t : ℂ) ^ (lam.rowLen j + N - 1 - (j : ℕ)) *
              (Complex.exp (-(α / 2) * (t : ℂ)) * (t : ℂ) ^ (N - 1 - (k : ℕ)))
            = (Complex.exp (-(α / 2) * (t : ℂ)) * Complex.exp (-(α / 2) * (t : ℂ))) *
                ((t : ℂ) ^ (lam.rowLen j + N - 1 - (j : ℕ)) *
                  (t : ℂ) ^ (N - 1 - (k : ℕ))) := by ring
          _ = Complex.exp (-α * (t : ℂ)) *
                (t : ℂ) ^ (lam.rowLen j + 2 * N - 2 - (j : ℕ) - (k : ℕ)) := by
              rw [hexp, ← pow_add, hpow_exp]
      have hfg_int : ∀ j k : Fin N, Integrable (fun t : ℝ ↦ f j t * g k t) μ := fun j k ↦ by
        rw [hfg_fun j k]
        exact integrableOn_Ioi_cexp_neg_mul_pow hα _
      have handreief := integral_det_mul_det_measure_complex (μ := μ) hfg_int
      have hLHS_eq : (∫ x : Fin N → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi 0),
          Complex.exp (-α * ∑ j : Fin N, x j) *
            ((∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l), (x l - x j)) ^ 2 : ℝ) *
            MvPolynomial.eval (fun j ↦ (x j : ℂ)) (TauCeti.schurPoly (Fin N) ℂ nu)) =
          (N.factorial : ℂ) * (Matrix.of fun j k : Fin N ↦ ∫ t, f j t * g k t ∂μ).det := by
        rw [hvol_eq, ← handreief]
        exact integral_congr_ae (.of_forall hintegrand)
      rw [hLHS_eq]
      have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
      have hentry_int : ∀ j k : Fin N, ∫ t, f j t * g k t ∂μ =
          α ^ (-((lam.rowLen j + N - (j : ℕ) : ℕ) : ℤ)) *
            (((lam.rowLen j + 2 * N - 2 - (j : ℕ) - (k : ℕ))! : ℕ) : ℂ) *
            α ^ (-((N - 1 - (k : ℕ) : ℕ) : ℤ)) := fun j k ↦ by
        have hjN : (j : ℕ) < N := j.isLt
        have hkN : (k : ℕ) < N := k.isLt
        change ∫ t in Set.Ioi (0 : ℝ), f j t * g k t = _
        rw [hfg_fun j k, integral_Ioi_cexp_neg_mul_pow hα]
        have hexp_sum : ((lam.rowLen j + 2 * N - 2 - (j : ℕ) - (k : ℕ) + 1 : ℕ) : ℤ) =
            ((lam.rowLen j + N - (j : ℕ) : ℕ) : ℤ) + ((N - 1 - (k : ℕ) : ℕ) : ℤ) := by
          omega
        rw [div_eq_mul_inv, ← zpow_natCast α, ← zpow_neg, hexp_sum, neg_add, zpow_add₀ hα0]
        ring
      have hdet_factor : (Matrix.of fun j k : Fin N ↦ ∫ t, f j t * g k t ∂μ).det =
          α ^ (-(N ^ 2 + m : ℤ)) *
            (Matrix.of fun j k : Fin N ↦
              (((lam.rowLen j + 2 * N - 2 - (j : ℕ) - (k : ℕ))! : ℕ) : ℂ)).det := by
        let B : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j k : Fin N ↦
          (((lam.rowLen j + 2 * N - 2 - (j : ℕ) - (k : ℕ))! : ℕ) : ℂ)
        let B' : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j k : Fin N ↦
          α ^ (-((N - 1 - (k : ℕ) : ℕ) : ℤ)) * B j k
        have hmat : (Matrix.of fun j k : Fin N ↦ ∫ t, f j t * g k t ∂μ) =
            Matrix.of fun j k : Fin N ↦
              α ^ (-((lam.rowLen j + N - (j : ℕ) : ℕ) : ℤ)) * B' j k := by
          ext j k
          rw [Matrix.of_apply, Matrix.of_apply, hentry_int j k]
          change α ^ (-((lam.rowLen j + N - (j : ℕ) : ℕ) : ℤ)) * B j k *
              α ^ (-((N - 1 - (k : ℕ) : ℕ) : ℤ)) =
            α ^ (-((lam.rowLen j + N - (j : ℕ) : ℕ) : ℤ)) *
              (α ^ (-((N - 1 - (k : ℕ) : ℕ) : ℤ)) * B j k)
          rw [mul_assoc, mul_comm (B j k)]
        have hB' : B' = Matrix.of fun j k : Fin N ↦
            α ^ (-((N - 1 - (k : ℕ) : ℕ) : ℤ)) * B j k := rfl
        rw [hmat, Matrix.det_mul_column _ B', hB',
          Matrix.det_mul_row (fun k : Fin N ↦ α ^ (-((N - 1 - (k : ℕ) : ℕ) : ℤ))) B]
        have hprod_zpow : ∀ (s : Finset (Fin N)) (e : Fin N → ℕ),
            (∏ i ∈ s, α ^ (-(e i : ℤ))) = α ^ (-∑ i ∈ s, (e i : ℤ)) := by
          intro s e
          induction s using Finset.induction with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, neg_add, zpow_add₀ hα0]
        have hpow_row : (∏ j : Fin N, α ^ (-((lam.rowLen j + N - (j : ℕ) : ℕ) : ℤ))) =
            α ^ (-∑ j : Fin N, ((lam.rowLen j + N - (j : ℕ) : ℕ) : ℤ)) :=
          hprod_zpow Finset.univ (fun j ↦ lam.rowLen j + N - (j : ℕ))
        have hpow_col : (∏ k : Fin N, α ^ (-((N - 1 - (k : ℕ) : ℕ) : ℤ))) =
            α ^ (-∑ k : Fin N, ((N - 1 - (k : ℕ) : ℕ) : ℤ)) :=
          hprod_zpow Finset.univ (fun k ↦ N - 1 - (k : ℕ))
        have hsum_exp : (∑ j : Fin N, ((lam.rowLen j + N - (j : ℕ) : ℕ) : ℤ)) +
            (∑ k : Fin N, ((N - 1 - (k : ℕ) : ℕ) : ℤ)) = (N ^ 2 + m : ℤ) := by
          have hrow_nat : ∑ j : Fin N, (lam.rowLen j + N - (j : ℕ)) =
              m + ∑ j ∈ Finset.range N, (N - j) := by
            have h1 : ∑ j : Fin N, (lam.rowLen j + N - (j : ℕ)) =
                (∑ j : Fin N, lam.rowLen j) + ∑ j : Fin N, (N - (j : ℕ)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hjN : (j : ℕ) < N := j.isLt
              omega
            have h2 : ∑ j : Fin N, lam.rowLen j = m := by
              rw [Fin.sum_univ_eq_sum_range, ← YoungDiagram.card_eq_sum_range_rowLen lam hlam,
                YoungDiagram.card_ofPartition nu]
            rw [h1, h2, Fin.sum_univ_eq_sum_range]
          have hcol_nat : ∑ k : Fin N, (N - 1 - (k : ℕ)) = ∑ k ∈ Finset.range N, k := by
            rw [Fin.sum_univ_eq_sum_range, ← Finset.sum_range_reflect (fun k ↦ k) N]
          have htri : (∑ j ∈ Finset.range N, (N - j)) + ∑ k ∈ Finset.range N, k = N ^ 2 := by
            rw [← Finset.sum_add_distrib]
            have hconst : ∑ j ∈ Finset.range N, (N - j + j) = ∑ _j ∈ Finset.range N, N :=
              Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (Finset.mem_range.mp hj).le
            rw [hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, sq]
          have hnat_tot : (∑ j : Fin N, (lam.rowLen j + N - (j : ℕ))) +
              (∑ k : Fin N, (N - 1 - (k : ℕ))) = N ^ 2 + m := by
            omega
          exact_mod_cast hnat_tot
        calc
          (∏ j : Fin N, α ^ (-((lam.rowLen j + N - (j : ℕ) : ℕ) : ℤ))) *
              ((∏ k : Fin N, α ^ (-((N - 1 - (k : ℕ) : ℕ) : ℤ))) * B.det)
            = ((∏ j : Fin N, α ^ (-((lam.rowLen j + N - (j : ℕ) : ℕ) : ℤ))) *
                (∏ k : Fin N, α ^ (-((N - 1 - (k : ℕ) : ℕ) : ℤ)))) * B.det := by ring
          _ = α ^ (-(N ^ 2 + m : ℤ)) * B.det := by
              rw [hpow_row, hpow_col, ← zpow_add₀ hα0, ← neg_add, hsum_exp]
      rw [hdet_factor, ← mul_assoc, mul_comm (N.factorial : ℂ) (α ^ (-(N ^ 2 + m : ℤ))),
        mul_assoc (α ^ (-(N ^ 2 + m : ℤ))),
        Matrix.factorial_mul_det_partition_factorial_eq N m nu hnu]
      ring
  · have hlt : N < nu.parts.card := not_le.mp hnu
    have hcol : N < (YoungDiagram.ofPartition nu).colLen 0 := by
      rwa [YoungDiagram.colLen_zero_ofPartition]
    have hzero_int : (∫ x : Fin N → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi 0),
        Complex.exp (-α * ∑ j : Fin N, x j) *
          ((∏ j : Fin N, ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ j < l), (x l - x j)) ^ 2 : ℝ) *
          MvPolynomial.eval (fun j ↦ (x j : ℂ)) (TauCeti.schurPoly (Fin N) ℂ nu)) = 0 := by
      rw [TauCeti.schurPoly_eq_zero_of_card_lt nu (by simpa using hlt)]
      simp
    rw [hzero_int, YoungDiagram.diagramRisingFactorial_eq_zero_of_lt_colLen hcol]
    simp

/-- Evaluation of the $N$-dimensional Laguerre--Vandermonde Selberg integral for `0 < α.re`:
`laguerreVandermondeIntegral N α = α ^ (-(N ^ 2 : ℤ)) * ∏_{j < N} (j + 1)! j!`. -/
theorem laguerreVandermondeIntegral_eq (N : ℕ) {α : ℂ} (hα : 0 < α.re) :
    laguerreVandermondeIntegral N α =
      α ^ (-(N ^ 2 : ℤ)) * ∏ j ∈ Finset.range N, (((j + 1)! * j ! : ℕ) : ℂ) := by
  have h := laguerreSchurIntegral_eq N 0 (Nat.Partition.indiscrete 0) hα
  have hbot : YoungDiagram.ofPartition (Nat.Partition.indiscrete 0) = ⊥ :=
    YoungDiagram.ext ((Finset.card_eq_zero.mp
      (YoungDiagram.card_ofPartition (Nat.Partition.indiscrete 0))).trans
      YoungDiagram.cells_bot.symm)
  rw [Matrix.finrank_spechtModule_partition_zero (Nat.Partition.indiscrete 0), hbot] at h
  rw [laguerreVandermondeIntegral_def]
  simpa using h

/-! ### Part 4: Concrete `N = 1, 2` witnesses and sharpness checks -/

/-- Non-vacuity witness (`N = 1`): `laguerreVandermondeIntegral 1 α = α ^ (-1 : ℤ)`. -/
theorem laguerreVandermondeIntegral_witness_one {α : ℂ} (hα : 0 < α.re) :
    laguerreVandermondeIntegral 1 α = α ^ (-1 : ℤ) := by
  rw [laguerreVandermondeIntegral_eq 1 hα]
  simp

/-- Non-vacuity witness (`N = 2`): `laguerreVandermondeIntegral 2 α = 2 * α ^ (-4 : ℤ)`. -/
theorem laguerreVandermondeIntegral_witness_two {α : ℂ} (hα : 0 < α.re) :
    laguerreVandermondeIntegral 2 α = 2 * α ^ (-4 : ℤ) := by
  rw [laguerreVandermondeIntegral_eq 2 hα]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  norm_num
  ring

/-- Non-vacuity witness (`N = 2`, symmetric partition `nu = (2)`):
the Laguerre--Schur integral evaluates to `36 * α ^ (-6 : ℤ)`. -/
theorem laguerreSchurIntegral_witness_two_indiscrete {α : ℂ} (hα : 0 < α.re) :
    ∫ x : Fin 2 → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi 0),
        Complex.exp (-α * ∑ j : Fin 2, x j) *
          ((∏ j : Fin 2, ∏ l ∈ Finset.univ.filter (fun l : Fin 2 ↦ j < l), (x l - x j)) ^ 2 : ℝ) *
          MvPolynomial.eval (fun j ↦ (x j : ℂ))
            (TauCeti.schurPoly (Fin 2) ℂ (Nat.Partition.indiscrete 2)) =
      36 * α ^ (-6 : ℤ) := by
  rw [laguerreSchurIntegral_eq 2 2 (Nat.Partition.indiscrete 2) hα]
  have hhook : Nat.Partition.indiscrete 2 = PaperLib.Nat.Partition.hookPartition 2 0 :=
    (PaperLib.Nat.Partition.hookPartition_zero (by decide : 1 ≤ 2)).symm
  have hfin : Module.finrank ℚ
      (TauCeti.spechtModule (R := ℚ) (Nat.Partition.indiscrete 2)) = 1 := by
    rw [hhook,
      PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_hookPartition
        (by decide : 0 < 2)]
    simp
  have hrise : YoungDiagram.diagramRisingFactorial ((2 : ℕ) : ℂ)
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)) = 6 := by
    rw [hhook, YoungDiagram.diagramRisingFactorial_hookPartition ((2 : ℕ) : ℂ) (by decide : 0 < 2)]
    simp [Finset.prod_range_succ]
    norm_num
  rw [hfin, hrise]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  norm_num
  ring

/-- Non-vacuity witness (`N = 2`, antisymmetric partition `nu = (1, 1)`):
the Laguerre--Schur integral evaluates to `4 * α ^ (-6 : ℤ)`. -/
theorem laguerreSchurIntegral_witness_two_ones {α : ℂ} (hα : 0 < α.re) :
    ∫ x : Fin 2 → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi 0),
        Complex.exp (-α * ∑ j : Fin 2, x j) *
          ((∏ j : Fin 2, ∏ l ∈ Finset.univ.filter (fun l : Fin 2 ↦ j < l), (x l - x j)) ^ 2 : ℝ) *
          MvPolynomial.eval (fun j ↦ (x j : ℂ))
            (TauCeti.schurPoly (Fin 2) ℂ (PaperLib.Nat.Partition.hookPartition 2 1)) =
      4 * α ^ (-6 : ℤ) := by
  rw [laguerreSchurIntegral_eq 2 2 (PaperLib.Nat.Partition.hookPartition 2 1) hα]
  have hfin : Module.finrank ℚ
      (TauCeti.spechtModule (R := ℚ) (PaperLib.Nat.Partition.hookPartition 2 1)) = 1 := by
    rw [PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_hookPartition
      (by decide : 1 < 2)]
    norm_num
  have hrise : YoungDiagram.diagramRisingFactorial ((2 : ℕ) : ℂ)
      (YoungDiagram.ofPartition (PaperLib.Nat.Partition.hookPartition 2 1)) = 2 := by
    rw [YoungDiagram.diagramRisingFactorial_hookPartition ((2 : ℕ) : ℂ) (by decide : 1 < 2)]
    simp [Finset.prod_range_succ]
    norm_num
  rw [hfin, hrise]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  norm_num
  ring

end ProbabilityTheory

namespace Matrix

/-- Sharpness witness (`N = 1`, `nu = (1, 1)` where `nu.parts.card = 2 > 1 = N`):
the `1 × 1` factorial-Hankel determinant equals `1`, whereas `[1]^{(1, 1)} = 0` makes the
right-hand side of `Matrix.det_partition_factorial_eq_mul_diagramRisingFactorial_sq` vanish,
demonstrating that the row bound `nu.parts.card ≤ N` is essential. -/
theorem det_partition_factorial_sharpness_one :
    let nu : Nat.Partition 2 := PaperLib.Nat.Partition.hookPartition 2 1
    1 < nu.parts.card ∧
      (Matrix.of fun j k : Fin 1 ↦
          (((YoungDiagram.ofPartition nu).rowLen j + 2 * 1 - 2 - (j : ℕ) - (k : ℕ))! : ℂ)).det = 1 ∧
      YoungDiagram.diagramRisingFactorial (1 : ℂ) (YoungDiagram.ofPartition nu) = 0 := by
  intro nu
  have hcard : nu.parts.card = 2 := by
    rw [PaperLib.Nat.Partition.hookPartition_parts (by decide : 1 < 2)]
    simp
  have hrow0 : (YoungDiagram.ofPartition nu).rowLen 0 = 1 :=
    PaperLib.Nat.Partition.rowLen_ofPartition_hookPartition_zero (by decide : 1 < 2)
  refine ⟨by omega, ?_, ?_⟩
  · simp [Matrix.det_unique, hrow0]
  · rw [YoungDiagram.diagramRisingFactorial_hookPartition (1 : ℂ) (by decide : 1 < 2)]
    simp [Finset.prod_range_succ]

/-- Concrete `N = 2` witness for `Matrix.det_partition_factorial_eq_mul_diagramRisingFactorial_sq`
at the empty partition `nu = ∅`: the unnormalized determinant is `1` (matching `∏_{j < 2} (j!)^2`),
while `(2!) * det = 2` (matching `∏_{j < 2} (j + 1)! j!`). -/
theorem det_partition_factorial_witness_two_zero :
    let nu : Nat.Partition 0 := Nat.Partition.indiscrete 0
    (Matrix.of fun j k : Fin 2 ↦
        (((YoungDiagram.ofPartition nu).rowLen j + 2 * 2 - 2 - (j : ℕ) - (k : ℕ))! : ℂ)).det = 1 ∧
      (2 ! : ℂ) * (Matrix.of fun j k : Fin 2 ↦
        (((YoungDiagram.ofPartition nu).rowLen j +
          2 * 2 - 2 - (j : ℕ) - (k : ℕ))! : ℂ)).det = 2 := by
  intro nu
  have hdet := det_partition_factorial_eq_mul_diagramRisingFactorial_sq 2 0 nu (by simp)
  have hbot : YoungDiagram.ofPartition nu = ⊥ :=
    YoungDiagram.ext ((Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition nu)).trans
      YoungDiagram.cells_bot.symm)
  have hfin : Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) nu) = 1 :=
    finrank_spechtModule_partition_zero nu
  have h1 : (Matrix.of fun j k : Fin 2 ↦
      (((YoungDiagram.ofPartition nu).rowLen j + 2 * 2 - 2 - (j : ℕ) - (k : ℕ))! : ℂ)).det = 1 := by
    rw [hdet, hfin, hbot]
    simp [Finset.prod_range_succ]
  exact ⟨h1, by rw [h1]; norm_num⟩

end Matrix

end
