module

public import Mathlib.Algebra.Polynomial.Laurent
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.CoinversionFormula

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Completely Symmetric $q$-Supernomials and Schilling's $\mathrm{A}_1$ Multitableau Expansion

This module develops the algebraic and combinatorial theory of the completely symmetric
$q$-supernomial coefficients of Schilling and Warnaar (*Ramanujan J.* 2 (1998), 459–494) and
Schilling's $\mathrm{A}_1$ multitableau expansion and row-order invariance (Schilling, *MathPhys
Odyssey 2001*, Birkhäuser, 2002, 437–454; Macdonald, *Symmetric Functions and Hall Polynomials*,
2nd ed., 1995), proved under standard Lean axioms.

Given a partition $\mu \vdash d$ and a weak composition $w : \mathbb{N} \to \mathbb{N}$, the
completely symmetric $q$-supernomial coefficient and its modified counterpart are
$$S_{w, \mu}(q) = \sum_{\eta \vdash d} K_{\eta, w} K_{\eta, \mu}(q), \qquad
  \widetilde{S}_{w, \mu}(q) = \sum_{\eta \vdash d} K_{\eta, w} \widetilde{K}_{\eta, \mu}(q)
  = q^{n(\mu)} S_{w, \mu}(q^{-1}).$$

## Main declarations

- `SymmetricFunction.rowWeight_eq_sum_min_rowLen`,
  `SymmetricFunction.rowWeight_eq_sum_choose_colLen`: row-weight formulas via pairwise minima and
  conjugate columns.
- `SymmetricFunction.pairContent`, `SymmetricFunction.permContent`: two-part and permuted weak
  compositions.
- `SymmetricFunction.qSupernomial`, `SymmetricFunction.modifiedQSupernomial`,
  `SymmetricFunction.qSupernomialTwo`, `SymmetricFunction.modifiedQSupernomialTwo`:
  completely symmetric $q$-supernomials and their modified versions.
- `SymmetricFunction.eval₂_modifiedQSupernomial_unit`, `SymmetricFunction.eval₂_qSupernomial_unit`,
  `SymmetricFunction.toLaurent_modifiedQSupernomial`, `SymmetricFunction.toLaurent_qSupernomial`:
  unit, field, and Laurent reciprocity identities.
- `SymmetricFunction.diagramKostkaNumber_permContent`, `SymmetricFunction.qSupernomial_permContent`,
  `SymmetricFunction.modifiedQSupernomial_permContent`: content symmetry under finite permutations.
- `SymmetricFunction.OneRowMultitableau`, `SymmetricFunction.OneRowCountVec`,
  `SymmetricFunction.oneRowMultitableauEquiv`, `SymmetricFunction.schillingCellPairInv`,
  `SymmetricFunction.schillingPairInv`, `SymmetricFunction.schillingInv`,
  `SymmetricFunction.schillingCellInv`, `SymmetricFunction.schillingRowWeight`,
  `SymmetricFunction.schillingCoinv`, `SymmetricFunction.schillingMultitableauPoly`:
  Schilling's $\mathrm{A}_1$ multitableau inversion statistics and generating polynomials.
- `SymmetricFunction.schillingAdjSwap`, `SymmetricFunction.schillingMultitableauPoly_comp_perm`,
  `SymmetricFunction.schillingMultitableauPoly_eq_of_filter_ne_zero_eq`:
  row-order and zero-row invariance.
- `SymmetricFunction.rowLen_filter_eq_parts`,
  `SymmetricFunction.modifiedQSupernomial_pairContent_eq_schillingMultitableauPoly`,
  `SymmetricFunction.modifiedQSupernomial_pairContent_symm_eq_schillingMultitableauPoly`,
  `SymmetricFunction.qSupernomial_pairContent_eq_sum_coinv`,
  `SymmetricFunction.coeff_qSupernomial_pairContent_nonneg`:
  identification of two-part supernomials with $\mathrm{A}_1$ multitableaux and coefficient
  positivity.
- `SymmetricFunction.schillingInv_swap_counterexample`,
  `SymmetricFunction.schillingMultitableauPoly_perm_witness`:
  concrete order-vs-inversion benchmark and row-order invariance witness on $(1, 2)$ vs. $(2, 1)$.

## References

* Kenny Lau, Ken Ono, *Modularity of Point Counts for the Curves $X^a=Y^b$: New
  Rogers--Ramanujan Identities*, arXiv:2608.05480 (2026) (source licensed under CC0 1.0).
-/

public section

namespace SymmetricFunction

open scoped Polynomial

/-! ### Row-weight characterizations and content compositions -/

/-- Pairwise minimum characterization $n(Y) = \sum_{i < j} \min(Y_i, Y_j)$ across rows of $Y$. -/
theorem rowWeight_eq_sum_min_rowLen (Y : YoungDiagram) :
    Y.rowWeight = ∑ i : Fin (Y.colLen 0), ∑ j : Fin (Y.colLen 0),
      if i < j then min (Y.rowLen i) (Y.rowLen j) else 0 := by
  calc Y.rowWeight
      = ∑ j : Fin (Y.colLen 0), (j : ℕ) * Y.rowLen j :=
        Y.rowWeight_eq_sum_range_colLen_zero.trans
          (Fin.sum_univ_eq_sum_range (fun j ↦ j * Y.rowLen j) (Y.colLen 0)).symm
    _ = ∑ j : Fin (Y.colLen 0), ∑ i : Fin (Y.colLen 0),
          if i < j then min (Y.rowLen i) (Y.rowLen j) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hmin : ∀ i : Fin (Y.colLen 0), (if i < j then min (Y.rowLen i) (Y.rowLen j) else 0)
              = if i < j then Y.rowLen j else 0 := fun i ↦ by
            split_ifs with h; · exact min_eq_right (Y.rowLen_anti i j h.le)
            · rfl
          simp_rw [hmin, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            smul_eq_mul]; congr 1
          symm
          calc (Finset.univ.filter fun i : Fin (Y.colLen 0) ↦ i < j).card
              = (Finset.range (j : ℕ)).card :=
                Finset.card_bij (fun i _ ↦ (i : ℕ))
                  (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
                  (fun _ _ _ _ h ↦ Fin.ext h)
                  (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.isLt⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
            _ = (j : ℕ) := Finset.card_range (j : ℕ)
    _ = _ := Finset.sum_comm

/-- Conjugate column binomial characterization $n(Y) = \sum_{c < m} \binom{Y'_c}{2}$ for
$Y_0 \le m$. -/
theorem rowWeight_eq_sum_choose_colLen {Y : YoungDiagram} {m : ℕ} (hm : Y.rowLen 0 ≤ m) :
    Y.rowWeight = ∑ c ∈ Finset.range m, (Y.colLen c).choose 2 := Y.rowWeight_eq_sum_choose_colLen hm

/-- Two-part weak composition $(a, b, 0, 0, \dots) : \mathbb{N} \to \mathbb{N}$. -/
def pairContent (a b : ℕ) : ℕ → ℕ := fun i ↦ if i = 0 then a else if i = 1 then b else 0

/-- Explicit function formula for `pairContent`. -/
theorem pairContent_def (a b : ℕ) :
    pairContent a b = fun i ↦ if i = 0 then a else if i = 1 then b else 0 := by rfl

/-- Evaluation of `pairContent a b` at index `0`. -/
@[simp] theorem pairContent_zero (a b : ℕ) : pairContent a b 0 = a := by rfl

/-- Evaluation of `pairContent a b` at index `1`. -/
@[simp] theorem pairContent_one (a b : ℕ) : pairContent a b 1 = b := by rfl

/-- Evaluation of `pairContent a b` at any index `i ≥ 2`. -/
@[simp] theorem pairContent_of_two_le (a b : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    pairContent a b i = 0 := by simp only [pairContent]; split_ifs <;> omega

/-- Action of a permutation `σ : Equiv.Perm (Fin N)` on the first `N` coordinates of `w`. -/
def permContent {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : ℕ → ℕ) : ℕ → ℕ :=
  fun i ↦ if h : i < N then w (σ ⟨i, h⟩) else w i

/-- Explicit function formula for `permContent`. -/
theorem permContent_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : ℕ → ℕ) :
    permContent σ w = fun i ↦ if h : i < N then w (σ ⟨i, h⟩) else w i := by rfl

/-- Evaluation of `permContent σ w` below `N`. -/
@[simp] theorem permContent_lt {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : ℕ → ℕ) {i : ℕ}
    (hi : i < N) : permContent σ w i = w (σ ⟨i, hi⟩) := by simp only [permContent]; split_ifs; rfl

/-- Evaluation of `permContent σ w` at or above `N`. -/
@[simp] theorem permContent_ge {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : ℕ → ℕ) {i : ℕ}
    (hi : N ≤ i) : permContent σ w i = w i := by
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hi)

/-- Swapping the first two coordinates maps `pairContent a b` to `pairContent b a`. -/
theorem permContent_swap_pairContent (a b : ℕ) :
    permContent (Equiv.swap (0 : Fin 2) 1) (pairContent a b) = pairContent b a := by
  funext i; rcases i with _ | _ | i <;> simp [permContent, pairContent]

/-! ### Completely symmetric $q$-supernomials, vanishing, reciprocity, and content symmetry -/

/-- Completely symmetric $q$-supernomial
$S_{w, \mu}(q) = \sum_{\eta \vdash d} K_{\eta, w} K_{\eta, \mu}(q) \in \mathbb{Z}[q]$. -/
noncomputable def qSupernomial {d : ℕ} (w : ℕ → ℕ) (μ : d.Partition) : ℤ[X] :=
  ∑ η : d.Partition,
    (TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition η) w : ℤ) • TauCeti.kostkaFoulkes η μ

/-- Explicit sum formula for `qSupernomial`. -/
theorem qSupernomial_def {d : ℕ} (w : ℕ → ℕ) (μ : d.Partition) :
    qSupernomial w μ = ∑ η : d.Partition,
      (TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition η) w : ℤ) •
        TauCeti.kostkaFoulkes η μ := by rfl

/-- Modified completely symmetric $q$-supernomial
$\widetilde{S}_{w, \mu}(q) = \sum_{\eta \vdash d} K_{\eta, w} \widetilde{K}_{\eta, \mu}(q)$. -/
noncomputable def modifiedQSupernomial {d : ℕ} (w : ℕ → ℕ) (μ : d.Partition) : ℤ[X] :=
  ∑ η : d.Partition,
    (TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition η) w : ℤ) •
      TauCeti.modifiedKostkaFoulkes η μ

/-- Explicit sum formula for `modifiedQSupernomial`. -/
theorem modifiedQSupernomial_def {d : ℕ} (w : ℕ → ℕ) (μ : d.Partition) :
    modifiedQSupernomial w μ = ∑ η : d.Partition,
      (TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition η) w : ℤ) •
        TauCeti.modifiedKostkaFoulkes η μ := by rfl

/-- Two-part specialization $S_{(a, b), \mu}(q)$ of `qSupernomial`. -/
noncomputable def qSupernomialTwo {d : ℕ} (a b : ℕ) (μ : d.Partition) : ℤ[X] :=
  qSupernomial (pairContent a b) μ

/-- Explicit unfolding of `qSupernomialTwo`. -/
theorem qSupernomialTwo_def {d : ℕ} (a b : ℕ) (μ : d.Partition) :
    qSupernomialTwo a b μ = qSupernomial (pairContent a b) μ := by rfl

/-- Two-part specialization $\widetilde{S}_{(a, b), \mu}(q)$ of `modifiedQSupernomial`. -/
noncomputable def modifiedQSupernomialTwo {d : ℕ} (a b : ℕ) (μ : d.Partition) : ℤ[X] :=
  modifiedQSupernomial (pairContent a b) μ

/-- Explicit unfolding of `modifiedQSupernomialTwo`. -/
theorem modifiedQSupernomialTwo_def {d : ℕ} (a b : ℕ) (μ : d.Partition) :
    modifiedQSupernomialTwo a b μ = modifiedQSupernomial (pairContent a b) μ := by rfl

/-- Vanishing of `diagramKostkaNumber Y w` when `w` is supported below `N` and its sum differs
from `Y.card`. -/
theorem diagramKostkaNumber_eq_zero_of_sum_ne_card (Y : YoungDiagram) {w : ℕ → ℕ} {N : ℕ}
    (hw : ∀ i, N ≤ i → w i = 0) (hsum : ∑ i ∈ Finset.range N, w i ≠ Y.card) :
    TauCeti.diagramKostkaNumber Y w = 0 := by
  by_contra hne; obtain ⟨T, hTw⟩ := TauCeti.diagramKostkaNumber_ne_zero_iff.mp hne
  have hbound : ∀ c ∈ Y.cells, T c.1 c.2 < N := fun c hc ↦ by
    by_contra hge
    have hpos : 0 < SemistandardYoungTableau.content T (T c.1 c.2) := by
      rw [SemistandardYoungTableau.content_apply]
      exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
    have hzero : SemistandardYoungTableau.content T (T c.1 c.2) = 0 := by
      rw [congrFun hTw _]; exact hw _ (not_lt.mp hge)
    omega
  have hcard := SemistandardYoungTableau.sum_content_eq_card (T := T) (N := N) hbound
  exact hsum (by simpa [congrFun hTw] using hcard)

/-- Vanishing of `qSupernomial w μ` when `w` is supported below `N` and `∑_{i < N} w i ≠ d`. -/
theorem qSupernomial_eq_zero_of_sum_ne {d : ℕ} {w : ℕ → ℕ} (μ : d.Partition) {N : ℕ}
    (hw : ∀ i, N ≤ i → w i = 0) (hsum : ∑ i ∈ Finset.range N, w i ≠ d) :
    qSupernomial w μ = 0 := by
  exact Finset.sum_eq_zero fun η _ ↦ by
    simp [diagramKostkaNumber_eq_zero_of_sum_ne_card _ hw (by rwa [YoungDiagram.card_ofPartition])]

/-- Vanishing of `modifiedQSupernomial w μ` when `w` is supported below `N` and
`∑_{i < N} w i ≠ d`. -/
theorem modifiedQSupernomial_eq_zero_of_sum_ne {d : ℕ} {w : ℕ → ℕ} (μ : d.Partition) {N : ℕ}
    (hw : ∀ i, N ≤ i → w i = 0) (hsum : ∑ i ∈ Finset.range N, w i ≠ d) :
    modifiedQSupernomial w μ = 0 := by
  exact Finset.sum_eq_zero fun η _ ↦ by
    simp [diagramKostkaNumber_eq_zero_of_sum_ne_card _ hw (by rwa [YoungDiagram.card_ofPartition])]

/-- Vanishing of `qSupernomial (pairContent a b) μ` when `a + b ≠ d`. -/
theorem qSupernomial_pairContent_eq_zero_of_add_ne {d a b : ℕ} (μ : d.Partition)
    (hab : a + b ≠ d) : qSupernomial (pairContent a b) μ = 0 :=
  qSupernomial_eq_zero_of_sum_ne μ (N := 2) (fun _ hi ↦ pairContent_of_two_le a b hi)
    (by simpa [Finset.sum_range_succ] using hab)

/-- Vanishing of `modifiedQSupernomial (pairContent a b) μ` when `a + b ≠ d`. -/
theorem modifiedQSupernomial_pairContent_eq_zero_of_add_ne {d a b : ℕ} (μ : d.Partition)
    (hab : a + b ≠ d) : modifiedQSupernomial (pairContent a b) μ = 0 :=
  modifiedQSupernomial_eq_zero_of_sum_ne μ (N := 2) (fun _ hi ↦ pairContent_of_two_le a b hi)
    (by simpa [Finset.sum_range_succ] using hab)

/-- Vanishing of `qSupernomialTwo a b μ` when `a + b ≠ d`. -/
theorem qSupernomialTwo_eq_zero_of_add_ne {d a b : ℕ} (μ : d.Partition) (hab : a + b ≠ d) :
    qSupernomialTwo a b μ = 0 := by exact qSupernomial_pairContent_eq_zero_of_add_ne μ hab

/-- Vanishing of `modifiedQSupernomialTwo a b μ` when `a + b ≠ d`. -/
theorem modifiedQSupernomialTwo_eq_zero_of_add_ne {d a b : ℕ} (μ : d.Partition) (hab : a + b ≠ d) :
    modifiedQSupernomialTwo a b μ = 0 := by
  exact modifiedQSupernomial_pairContent_eq_zero_of_add_ne μ hab

/-- Degree bound $\deg S_{w, \mu}(q) \le n(\mu)$. -/
theorem natDegree_qSupernomial_le_rowWeight {d : ℕ} (w : ℕ → ℕ) (μ : d.Partition) :
    (qSupernomial w μ).natDegree ≤ (YoungDiagram.ofPartition μ).rowWeight := by
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun η _ ↦ by
    rw [zsmul_eq_mul, ← Polynomial.C_eq_intCast]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (TauCeti.natDegree_kostkaFoulkes_le_rowWeight η μ)

/-- Coefficient reciprocity $[q^j] \widetilde{S}_{w, \mu}(q) = [q^{n(\mu) - j}] S_{w, \mu}(q)$ for
$j \le n(\mu)$, and $0$ otherwise. -/
theorem coeff_modifiedQSupernomial {d : ℕ} (w : ℕ → ℕ) (μ : d.Partition) (j : ℕ) :
    (modifiedQSupernomial w μ).coeff j =
      if j ≤ (YoungDiagram.ofPartition μ).rowWeight then
        (qSupernomial w μ).coeff ((YoungDiagram.ofPartition μ).rowWeight - j) else 0 := by
  simp only [modifiedQSupernomial_def, qSupernomial_def, Polynomial.finsetSum_coeff, zsmul_eq_mul]
  by_cases hj : j ≤ (YoungDiagram.ofPartition μ).rowWeight <;> simp [hj]

/-- Degree bound $\deg \widetilde{S}_{w, \mu}(q) \le n(\mu)$. -/
theorem natDegree_modifiedQSupernomial_le_rowWeight {d : ℕ} (w : ℕ → ℕ) (μ : d.Partition) :
    (modifiedQSupernomial w μ).natDegree ≤ (YoungDiagram.ofPartition μ).rowWeight :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [coeff_modifiedQSupernomial, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hj)]

/-- Dual coefficient reciprocity expressing $S_{w, \mu}(q)$ via $\widetilde{S}_{w, \mu}(q)$. -/
theorem coeff_qSupernomial {d : ℕ} (w : ℕ → ℕ) (μ : d.Partition) (j : ℕ) :
    (qSupernomial w μ).coeff j =
      if j ≤ (YoungDiagram.ofPartition μ).rowWeight then
        (modifiedQSupernomial w μ).coeff ((YoungDiagram.ofPartition μ).rowWeight - j) else 0 := by
  by_cases hj : j ≤ (YoungDiagram.ofPartition μ).rowWeight
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), coeff_modifiedQSupernomial,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le _ _) h)]; congr 1; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_qSupernomial_le_rowWeight w μ).trans_lt (not_le.mp hj))

private theorem eval₂_reciprocity_unit {R : Type*} [CommRing R] {P Q : ℤ[X]} {n : ℕ}
    (hdeg : P.natDegree ≤ n) (hQ : ∀ j, Q.coeff j = if j ≤ n then P.coeff (n - j) else 0)
    (q : Rˣ) :
    Polynomial.eval₂ (Int.castRingHom R) (q : R) Q =
      (q : R) ^ n * Polynomial.eval₂ (Int.castRingHom R) ((q⁻¹ : Rˣ) : R) P := by
  have hdegQ : Q.natDegree < n + 1 := Nat.lt_succ_of_le <|
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      rw [hQ j, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj)]
  change Polynomial.eval₂RingHom (Int.castRingHom R) (q : R) Q =
    (q : R) ^ n * Polynomial.eval₂RingHom (Int.castRingHom R) ((q⁻¹ : Rˣ) : R) P
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' Q hdegQ]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)]
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_flip]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, hQ (n - k), ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le n k) h),
    Nat.sub_sub_self hkle]
  have hpow : (q : R) ^ (n - k) = (q : R) ^ n * ((q⁻¹ : Rˣ) : R) ^ k := by
    conv_rhs =>
      rw [← Nat.sub_add_cancel hkle, pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  rw [hpow]; ring

/-- Unit reciprocity $\widetilde{S}_{w, \mu}(q) = q^{n(\mu)} S_{w, \mu}(q^{-1})$ for
$q \in R^\times$. -/
theorem eval₂_modifiedQSupernomial_unit (R : Type*) [CommRing R] {d : ℕ} (w : ℕ → ℕ)
    (μ : d.Partition) (q : Rˣ) :
    Polynomial.eval₂ (Int.castRingHom R) (q : R) (modifiedQSupernomial w μ) =
      (q : R) ^ (YoungDiagram.ofPartition μ).rowWeight *
        Polynomial.eval₂ (Int.castRingHom R) ((q⁻¹ : Rˣ) : R) (qSupernomial w μ) :=
  eval₂_reciprocity_unit (natDegree_qSupernomial_le_rowWeight w μ)
    (coeff_modifiedQSupernomial w μ) q

/-- Dual unit reciprocity $S_{w, \mu}(q) = q^{n(\mu)} \widetilde{S}_{w, \mu}(q^{-1})$. -/
theorem eval₂_qSupernomial_unit (R : Type*) [CommRing R] {d : ℕ} (w : ℕ → ℕ)
    (μ : d.Partition) (q : Rˣ) :
    Polynomial.eval₂ (Int.castRingHom R) (q : R) (qSupernomial w μ) =
      (q : R) ^ (YoungDiagram.ofPartition μ).rowWeight *
        Polynomial.eval₂ (Int.castRingHom R) ((q⁻¹ : Rˣ) : R) (modifiedQSupernomial w μ) :=
  eval₂_reciprocity_unit (natDegree_modifiedQSupernomial_le_rowWeight w μ)
    (coeff_qSupernomial w μ) q

/-- Field reciprocity $\widetilde{S}_{w, \mu}(q) = q^{n(\mu)} S_{w, \mu}(q^{-1})$ for $q \ne 0$. -/
theorem eval₂_modifiedQSupernomial_field (F : Type*) [Field F] {d : ℕ} (w : ℕ → ℕ)
    (μ : d.Partition) {q : F} (hq : q ≠ 0) :
    Polynomial.eval₂ (Int.castRingHom F) q (modifiedQSupernomial w μ) =
      q ^ (YoungDiagram.ofPartition μ).rowWeight *
        Polynomial.eval₂ (Int.castRingHom F) q⁻¹ (qSupernomial w μ) := by
  simpa [Units.mk0] using eval₂_modifiedQSupernomial_unit F w μ (Units.mk0 q hq)

/-- Dual field reciprocity $S_{w, \mu}(q) = q^{n(\mu)} \widetilde{S}_{w, \mu}(q^{-1})$ for
$q \ne 0$. -/
theorem eval₂_qSupernomial_field (F : Type*) [Field F] {d : ℕ} (w : ℕ → ℕ)
    (μ : d.Partition) {q : F} (hq : q ≠ 0) :
    Polynomial.eval₂ (Int.castRingHom F) q (qSupernomial w μ) =
      q ^ (YoungDiagram.ofPartition μ).rowWeight *
        Polynomial.eval₂ (Int.castRingHom F) q⁻¹ (modifiedQSupernomial w μ) := by
  simpa [Units.mk0] using eval₂_qSupernomial_unit F w μ (Units.mk0 q hq)

private theorem eval₂_laurent_T_one (P : ℤ[X]) :
    Polynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T 1) P =
      Polynomial.toLaurent P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n a => rw [Polynomial.eval₂_monomial, Polynomial.toLaurent_C_mul_T]; simp

private noncomputable def laurentTUnit : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

/-- Laurent-polynomial reciprocity $\widetilde{S}_{w, \mu}(T) = T^{n(\mu)} S_{w, \mu}(T^{-1})$. -/
theorem toLaurent_modifiedQSupernomial {d : ℕ} (w : ℕ → ℕ) (μ : d.Partition) :
    Polynomial.toLaurent (modifiedQSupernomial w μ) =
      LaurentPolynomial.T ((YoungDiagram.ofPartition μ).rowWeight : ℤ) *
        Polynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T (-1))
          (qSupernomial w μ) := by
  have h := eval₂_modifiedQSupernomial_unit (LaurentPolynomial ℤ) w μ laurentTUnit
  change Polynomial.eval₂ _ (LaurentPolynomial.T 1) _ =
    (LaurentPolynomial.T 1) ^ (YoungDiagram.ofPartition μ).rowWeight *
      Polynomial.eval₂ _ (LaurentPolynomial.T (-1)) _ at h
  rwa [eval₂_laurent_T_one, LaurentPolynomial.T_pow, mul_one] at h

/-- Dual Laurent-polynomial reciprocity
$S_{w, \mu}(T) = T^{n(\mu)} \widetilde{S}_{w, \mu}(T^{-1})$. -/
theorem toLaurent_qSupernomial {d : ℕ} (w : ℕ → ℕ) (μ : d.Partition) :
    Polynomial.toLaurent (qSupernomial w μ) =
      LaurentPolynomial.T ((YoungDiagram.ofPartition μ).rowWeight : ℤ) *
        Polynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T (-1))
          (modifiedQSupernomial w μ) := by
  have h := eval₂_qSupernomial_unit (LaurentPolynomial ℤ) w μ laurentTUnit
  change Polynomial.eval₂ _ (LaurentPolynomial.T 1) _ =
    (LaurentPolynomial.T 1) ^ (YoungDiagram.ofPartition μ).rowWeight *
      Polynomial.eval₂ _ (LaurentPolynomial.T (-1)) _ at h
  rwa [eval₂_laurent_T_one, LaurentPolynomial.T_pow, mul_one] at h

private theorem diagramKostkaNumber_permContent_of_support (Y : YoungDiagram) {N : ℕ}
    (σ : Equiv.Perm (Fin N)) {w : ℕ → ℕ} (hw : ∀ i, N ≤ i → w i = 0) :
    TauCeti.diagramKostkaNumber Y (permContent σ w) = TauCeti.diagramKostkaNumber Y w := by
  let d₀ : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin N ↦ w i)
  let d₁ : Fin N →₀ ℕ := d₀.mapDomain σ.symm
  have hnot : ∀ {k : ℕ}, ¬ k < N → k ∉ Set.range (Fin.val : Fin N → ℕ) := by
    rintro k hk ⟨j, rfl⟩; exact hk j.isLt
  have hd₀ : ⇑(Finsupp.mapDomain Fin.val d₀) = w := funext fun k ↦ by
    by_cases hk : k < N
    · exact Finsupp.mapDomain_apply_of_injective Fin.val_injective d₀ ⟨k, hk⟩
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (hnot hk), hw k (not_lt.mp hk)]
  have hd₁ : ⇑(Finsupp.mapDomain Fin.val d₁) = permContent σ w := funext fun k ↦ by
    by_cases hk : k < N
    · rw [Finsupp.mapDomain_apply_of_injective Fin.val_injective d₁ ⟨k, hk⟩, permContent_lt σ w hk]
      simp [d₁, d₀, Finsupp.mapDomain_equiv_apply]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (hnot hk), permContent_ge σ w (not_lt.mp hk),
        hw k (not_lt.mp hk)]
  have hsym := congrArg (fun p : MvPolynomial (Fin N) ℤ ↦ p.coeff d₁)
    (TauCeti.isSymmetric_diagramSchurPoly N ℤ Y σ.symm)
  rw [MvPolynomial.coeff_rename_mapDomain σ.symm σ.symm.injective,
    TauCeti.coeff_diagramSchurPoly, TauCeti.coeff_diagramSchurPoly, hd₀, hd₁] at hsym
  exact Nat.cast_inj.mp hsym.symm

/-- **Content symmetry of Kostka numbers**: permuting the first `N` entries of `w` preserves
`TauCeti.diagramKostkaNumber Y w`. -/
theorem diagramKostkaNumber_permContent (Y : YoungDiagram) {N : ℕ} (σ : Equiv.Perm (Fin N))
    (w : ℕ → ℕ) :
    TauCeti.diagramKostkaNumber Y (permContent σ w) = TauCeti.diagramKostkaNumber Y w := by
  by_cases hfin : Set.Finite {i : ℕ | w i ≠ 0}
  · let M : ℕ := max N (hfin.toFinset.sup id + 1)
    have hNM : N ≤ M := le_max_left _ _
    have hwM : ∀ i, M ≤ i → w i = 0 := fun i hi ↦ by
      by_contra hne
      have hle : i ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hne)
      have hlt : hfin.toFinset.sup id < M := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
      omega
    let σ' : Equiv.Perm (Fin M) :=
      { toFun := fun i ↦ if h : (i : ℕ) < N then
          ⟨(σ ⟨i, h⟩ : ℕ), (σ ⟨i, h⟩).isLt.trans_le hNM⟩ else i
        invFun := fun i ↦ if h : (i : ℕ) < N then
          ⟨(σ.symm ⟨i, h⟩ : ℕ), (σ.symm ⟨i, h⟩).isLt.trans_le hNM⟩ else i
        left_inv := fun i ↦ by by_cases h : (i : ℕ) < N <;> [ext; skip] <;> simp [h, (σ _).isLt]
        right_inv := fun i ↦ by
          by_cases h : (i : ℕ) < N <;> [ext; skip] <;> simp [h, (σ.symm _).isLt] }
    have hperm : permContent σ' w = permContent σ w := funext fun i ↦ by
      by_cases hi : i < N
      · simp [permContent, σ', hi, hi.trans_le hNM]
      · by_cases hiM : i < M <;> simp [permContent, σ', hi, hiM]
    rw [← hperm]; exact diagramKostkaNumber_permContent_of_support Y σ' hwM
  · have hzero : ∀ {u : ℕ → ℕ}, ¬ Set.Finite {i : ℕ | u i ≠ 0} →
        TauCeti.diagramKostkaNumber Y u = 0 := fun hu ↦ by
      by_contra hne; obtain ⟨T, hTu⟩ := TauCeti.diagramKostkaNumber_ne_zero_iff.mp hne
      exact hu ((SemistandardYoungTableau.content T).support.finite_toSet.subset
        fun i hi ↦ Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr
          (by rw [congrFun hTu i]; exact hi)))
    have hfin' : ¬ Set.Finite {i : ℕ | permContent σ w i ≠ 0} := fun h ↦
      hfin (((Finset.range N).finite_toSet.union h).subset fun i hi ↦ by
        by_cases hiN : i < N
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hiN))
        · exact Or.inr (by simpa [permContent_ge σ w (not_lt.mp hiN)] using hi))
    rw [hzero hfin', hzero hfin]

/-- Content symmetry of $S_{w, \mu}(q)$ under any permutation of the first `N` entries of `w`. -/
theorem qSupernomial_permContent {d N : ℕ} (σ : Equiv.Perm (Fin N)) (w : ℕ → ℕ)
    (μ : d.Partition) : qSupernomial (permContent σ w) μ = qSupernomial w μ := by
  simp only [qSupernomial_def, diagramKostkaNumber_permContent]

/-- Content symmetry of $\widetilde{S}_{w, \mu}(q)$ under any permutation of the first `N` entries
of `w`. -/
theorem modifiedQSupernomial_permContent {d N : ℕ} (σ : Equiv.Perm (Fin N)) (w : ℕ → ℕ)
    (μ : d.Partition) : modifiedQSupernomial (permContent σ w) μ = modifiedQSupernomial w μ := by
  simp only [modifiedQSupernomial_def, diagramKostkaNumber_permContent]

/-- Two-part content symmetry $S_{(a, b), \mu}(q) = S_{(b, a), \mu}(q)$. -/
theorem qSupernomial_pairContent_comm {d : ℕ} (a b : ℕ) (μ : d.Partition) :
    qSupernomial (pairContent a b) μ = qSupernomial (pairContent b a) μ := by
  rw [← permContent_swap_pairContent a b, qSupernomial_permContent]

/-- Two-part content symmetry $\widetilde{S}_{(a, b), \mu}(q) = \widetilde{S}_{(b, a), \mu}(q)$. -/
theorem modifiedQSupernomial_pairContent_comm {d : ℕ} (a b : ℕ) (μ : d.Partition) :
    modifiedQSupernomial (pairContent a b) μ = modifiedQSupernomial (pairContent b a) μ := by
  rw [← permContent_swap_pairContent a b, modifiedQSupernomial_permContent]

/-- Two-part content symmetry for `qSupernomialTwo`. -/
theorem qSupernomialTwo_comm {d : ℕ} (a b : ℕ) (μ : d.Partition) :
    qSupernomialTwo a b μ = qSupernomialTwo b a μ := by exact qSupernomial_pairContent_comm a b μ

/-- Two-part content symmetry for `modifiedQSupernomialTwo`. -/
theorem modifiedQSupernomialTwo_comm {d : ℕ} (a b : ℕ) (μ : d.Partition) :
    modifiedQSupernomialTwo a b μ = modifiedQSupernomialTwo b a μ := by
  exact modifiedQSupernomial_pairContent_comm a b μ

/-! ### Schilling's $\mathrm{A}_1$ multitableau inversion expansion and row-order independence -/

/-- Tuple of one-row semistandard tableaux of row lengths `L` in `Fin 2` (`0` = `1`, `1` = `2`). -/
abbrev OneRowMultitableau {r : ℕ} (L : Fin r → ℕ) : Type :=
  {T : (p : Fin r) → Fin (L p) → Fin 2 // ∀ p, Monotone (T p)}

/-- Tuple of `0`-counts `u : Fin r → ℕ` bounded componentwise by `L`. -/
abbrev OneRowCountVec {r : ℕ} (L : Fin r → ℕ) : Type := {u : Fin r → ℕ // ∀ p, u p ≤ L p}

private theorem card_fin_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun c : Fin n ↦ (c : ℕ) < k).card = k := by
  calc (Finset.univ.filter fun c : Fin n ↦ (c : ℕ) < k).card
      = (Finset.range k).card :=
        Finset.card_bij (fun c _ ↦ (c : ℕ))
          (fun _ hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    _ = k := Finset.card_range k

private theorem monotone_fin2_iff_lt_card {n : ℕ} {t : Fin n → Fin 2} (ht : Monotone t)
    (c : Fin n) : t c = 0 ↔ (c : ℕ) < (Finset.univ.filter fun x : Fin n ↦ t x = 0).card := by
  constructor
  · intro hc0
    have hcard := Finset.card_le_card
      (s := Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < (c : ℕ) + 1)
      (t := Finset.univ.filter fun x : Fin n ↦ t x = 0) fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.le_zero_iff.mp (hc0 ▸ ht (Nat.le_of_lt_succ (Finset.mem_filter.mp hx).2))⟩
    rw [card_fin_lt n ((c : ℕ) + 1) c.isLt] at hcard; omega
  · intro hlt; by_contra hc1
    have hcard := Finset.card_le_card (s := Finset.univ.filter fun x : Fin n ↦ t x = 0)
      (t := Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < (c : ℕ)) fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra hge
          exact hc1 (Fin.le_zero_iff.mp ((Finset.mem_filter.mp hx).2 ▸ ht (not_lt.mp hge)))⟩
    rw [card_fin_lt n c c.isLt.le] at hcard; omega

/-- Canonical equivalence between one-row `{0, 1}`-multitableaux of row lengths `L` and bounded
`0`-count vectors `u ≤ L`. -/
def oneRowMultitableauEquiv {r : ℕ} (L : Fin r → ℕ) :
    OneRowMultitableau L ≃ OneRowCountVec L where
  toFun T := ⟨fun p ↦ (Finset.univ.filter fun c : Fin (L p) ↦ T.val p c = 0).card,
    fun p ↦ (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin (L p))⟩
  invFun u := ⟨fun p c ↦ if (c : ℕ) < u.val p then 0 else 1, fun p a b hab ↦ by
    dsimp only; split_ifs with ha hb hb
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hab) hb) ha
    · exact le_rfl⟩
  left_inv T := by
    ext p c; have h0 := monotone_fin2_iff_lt_card (T.property p) c
    by_cases hc : (c : ℕ) < (Finset.univ.filter fun x : Fin (L p) ↦ T.val p x = 0).card
    · simp [hc, h0.mpr hc]
    · have : T.val p c ≠ 0 := fun h ↦ hc (h0.mp h)
      have := (T.val p c).isLt; simp [hc, show (T.val p c : ℕ) = 1 by omega]
  right_inv u := by
    ext p; simp only [ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not]
    exact card_fin_lt (L p) (u.val p) (u.property p)

/-- Cell-level pairwise Schilling inversion count between two one-row `{0, 1}`-tableaux `t₁, t₂`. -/
def schillingCellPairInv {L₁ L₂ : ℕ} (t₁ : Fin L₁ → Fin 2) (t₂ : Fin L₂ → Fin 2) : ℕ :=
  ((Finset.range (min L₁ L₂)).filter fun c ↦
    ∃ (h₁ : c < L₁) (h₂ : c < L₂), t₁ ⟨c, h₁⟩ = 1 ∧ t₂ ⟨c, h₂⟩ = 0).card +
  ((Finset.range L₂).filter fun c ↦
    ∃ (h₁ : c + 1 < L₁) (h₂ : c < L₂), t₁ ⟨c + 1, h₁⟩ = 0 ∧ t₂ ⟨c, h₂⟩ = 1).card

/-- Explicit formula for `schillingCellPairInv`. -/
theorem schillingCellPairInv_def {L₁ L₂ : ℕ} (t₁ : Fin L₁ → Fin 2) (t₂ : Fin L₂ → Fin 2) :
    schillingCellPairInv t₁ t₂ =
      ((Finset.range (min L₁ L₂)).filter fun c ↦
        ∃ (h₁ : c < L₁) (h₂ : c < L₂), t₁ ⟨c, h₁⟩ = 1 ∧ t₂ ⟨c, h₂⟩ = 0).card +
      ((Finset.range L₂).filter fun c ↦
        ∃ (h₁ : c + 1 < L₁) (h₂ : c < L₂), t₁ ⟨c + 1, h₁⟩ = 0 ∧ t₂ ⟨c, h₂⟩ = 1).card := by rfl

/-- Closed-form pairwise Schilling inversion count in terms of row lengths `L₁, L₂` and
`0`-counts `u₁, u₂`. -/
def schillingPairInv (L₁ L₂ u₁ u₂ : ℕ) : ℕ :=
  if u₁ ≤ u₂ then min L₁ u₂ - u₁ else min (u₁ - 1) L₂ - u₂

/-- Explicit formula for `schillingPairInv`. -/
theorem schillingPairInv_def (L₁ L₂ u₁ u₂ : ℕ) :
    schillingPairInv L₁ L₂ u₁ u₂ =
      if u₁ ≤ u₂ then min L₁ u₂ - u₁ else min (u₁ - 1) L₂ - u₂ := by rfl

/-- Equivalence between `schillingCellPairInv` and `schillingPairInv` on monotone rows. -/
theorem schillingCellPairInv_eq_schillingPairInv {L₁ L₂ : ℕ} {t₁ : Fin L₁ → Fin 2}
    {t₂ : Fin L₂ → Fin 2} (ht₁ : Monotone t₁) (ht₂ : Monotone t₂) :
    schillingCellPairInv t₁ t₂ =
      schillingPairInv L₁ L₂
        (Finset.univ.filter fun c : Fin L₁ ↦ t₁ c = 0).card
        (Finset.univ.filter fun c : Fin L₂ ↦ t₂ c = 0).card := by
  set u₁ := (Finset.univ.filter fun c : Fin L₁ ↦ t₁ c = 0).card
  set u₂ := (Finset.univ.filter fun c : Fin L₂ ↦ t₂ c = 0).card
  have hu₁ : u₁ ≤ L₁ := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin L₁)
  have hu₂ : u₂ ≤ L₂ := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin L₂)
  have h1_one : ∀ c : Fin L₁, t₁ c = 1 ↔ u₁ ≤ (c : ℕ) := fun c ↦ by
    have h0 := monotone_fin2_iff_lt_card ht₁ c; have := (t₁ c).isLt
    exact ⟨fun h1 ↦ not_lt.mp fun hlt ↦ by have := h0.mpr hlt; omega,
      fun hge ↦ Fin.ext (by have : t₁ c ≠ 0 := fun h ↦ not_lt_of_ge hge (h0.mp h); omega)⟩
  have h2_one : ∀ c : Fin L₂, t₂ c = 1 ↔ u₂ ≤ (c : ℕ) := fun c ↦ by
    have h0 := monotone_fin2_iff_lt_card ht₂ c; have := (t₂ c).isLt
    exact ⟨fun h1 ↦ not_lt.mp fun hlt ↦ by have := h0.mpr hlt; omega,
      fun hge ↦ Fin.ext (by have : t₂ c ≠ 0 := fun h ↦ not_lt_of_ge hge (h0.mp h); omega)⟩
  have hsame : ((Finset.range (min L₁ L₂)).filter fun c ↦
      ∃ (h₁ : c < L₁) (h₂ : c < L₂), t₁ ⟨c, h₁⟩ = 1 ∧ t₂ ⟨c, h₂⟩ = 0) =
      Finset.Ico u₁ (min L₁ u₂) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    refine ⟨fun ⟨_, h₁, h₂, hc1, hc2⟩ ↦ ⟨(h1_one ⟨c, h₁⟩).mp hc1,
      lt_min h₁ ((monotone_fin2_iff_lt_card ht₂ ⟨c, h₂⟩).mp hc2)⟩, fun ⟨hge, hlt⟩ ↦ ?_⟩
    have h₁ : c < L₁ := lt_of_lt_of_le hlt (min_le_left _ _)
    have hcu₂ : c < u₂ := lt_of_lt_of_le hlt (min_le_right _ _)
    have h₂ : c < L₂ := lt_of_lt_of_le hcu₂ hu₂
    exact ⟨lt_min h₁ h₂, h₁, h₂, (h1_one ⟨c, h₁⟩).mpr hge,
      (monotone_fin2_iff_lt_card ht₂ ⟨c, h₂⟩).mpr hcu₂⟩
  have hadj : ((Finset.range L₂).filter fun c ↦
      ∃ (h₁ : c + 1 < L₁) (h₂ : c < L₂), t₁ ⟨c + 1, h₁⟩ = 0 ∧ t₂ ⟨c, h₂⟩ = 1) =
      Finset.Ico u₂ (min (u₁ - 1) L₂) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    refine ⟨fun ⟨_, h₁, h₂, hc1, hc2⟩ ↦ ⟨(h2_one ⟨c, h₂⟩).mp hc2,
      lt_min (by
        have hlt1 := (monotone_fin2_iff_lt_card ht₁ ⟨c + 1, h₁⟩).mp hc1
        dsimp at hlt1; omega) h₂⟩,
      fun ⟨hge, hlt⟩ ↦ ?_⟩
    have hcu₁ : c + 1 < u₁ := by have := lt_of_lt_of_le hlt (min_le_left _ _); omega
    have h₂ : c < L₂ := lt_of_lt_of_le hlt (min_le_right _ _)
    exact ⟨h₂, lt_of_lt_of_le hcu₁ hu₁, h₂,
      (monotone_fin2_iff_lt_card ht₁ ⟨c + 1, lt_of_lt_of_le hcu₁ hu₁⟩).mpr hcu₁,
      (h2_one ⟨c, h₂⟩).mpr hge⟩
  rw [schillingCellPairInv_def, hsame, hadj, Nat.card_Ico, Nat.card_Ico, schillingPairInv_def]
  split_ifs <;> omega

/-- Upper bound `schillingPairInv L₁ L₂ u₁ u₂ ≤ min L₁ L₂` for `u₁ ≤ L₁` and `u₂ ≤ L₂`. -/
theorem schillingPairInv_le_min {L₁ L₂ u₁ u₂ : ℕ} (hu₁ : u₁ ≤ L₁) (hu₂ : u₂ ≤ L₂) :
    schillingPairInv L₁ L₂ u₁ u₂ ≤ min L₁ L₂ := by rw [schillingPairInv_def]; split_ifs <;> omega

/-- Vanishing of `schillingPairInv` when the first row has length `0`. -/
@[simp] theorem schillingPairInv_zero_left (L₂ u₂ : ℕ) : schillingPairInv 0 L₂ 0 u₂ = 0 := by
  simp [schillingPairInv]

/-- Vanishing of `schillingPairInv` when the second row has length `0`. -/
@[simp] theorem schillingPairInv_zero_right (L₁ u₁ : ℕ) : schillingPairInv L₁ 0 u₁ 0 = 0 := by
  simp [schillingPairInv]

/-- Vanishing of `schillingPairInv` when both `0`-counts vanish. -/
@[simp] theorem schillingPairInv_zero_zero (L₁ L₂ : ℕ) : schillingPairInv L₁ L₂ 0 0 = 0 := by
  simp [schillingPairInv]

/-- Total Schilling inversion statistic on a `0`-count vector `u` with row lengths `L`. -/
def schillingInv {r : ℕ} (L u : Fin r → ℕ) : ℕ :=
  ∑ p₁ : Fin r, ∑ p₂ : Fin r,
    if p₁ < p₂ then schillingPairInv (L p₁) (L p₂) (u p₁) (u p₂) else 0

/-- Explicit sum formula for `schillingInv`. -/
theorem schillingInv_def {r : ℕ} (L u : Fin r → ℕ) :
    schillingInv L u = ∑ p₁ : Fin r, ∑ p₂ : Fin r,
      if p₁ < p₂ then schillingPairInv (L p₁) (L p₂) (u p₁) (u p₂) else 0 := by rfl

/-- Cell-level total Schilling inversion statistic on `T : OneRowMultitableau L`. -/
def schillingCellInv {r : ℕ} {L : Fin r → ℕ} (T : OneRowMultitableau L) : ℕ :=
  ∑ p₁ : Fin r, ∑ p₂ : Fin r, if p₁ < p₂ then schillingCellPairInv (T.val p₁) (T.val p₂) else 0

/-- Explicit sum formula for `schillingCellInv`. -/
theorem schillingCellInv_def {r : ℕ} {L : Fin r → ℕ} (T : OneRowMultitableau L) :
    schillingCellInv T =
      ∑ p₁ : Fin r, ∑ p₂ : Fin r,
        if p₁ < p₂ then schillingCellPairInv (T.val p₁) (T.val p₂) else 0 := by rfl

/-- Agreement of cell-level and `0`-count total Schilling inversion statistics. -/
@[simp] theorem schillingCellInv_eq_schillingInv {r : ℕ} {L : Fin r → ℕ}
    (T : OneRowMultitableau L) :
    schillingCellInv T = schillingInv L (oneRowMultitableauEquiv L T).val := by
  exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by
    split_ifs; · exact schillingCellPairInv_eq_schillingPairInv (T.property p₁) (T.property p₂)
    · rfl

/-- Row-weight normalizer $n(L) = \sum_{p_1 < p_2} \min(L_{p_1}, L_{p_2})$ on row lengths `L`. -/
def schillingRowWeight {r : ℕ} (L : Fin r → ℕ) : ℕ :=
  ∑ p₁ : Fin r, ∑ p₂ : Fin r, if p₁ < p₂ then min (L p₁) (L p₂) else 0

/-- Explicit sum formula for `schillingRowWeight`. -/
theorem schillingRowWeight_def {r : ℕ} (L : Fin r → ℕ) :
    schillingRowWeight L =
      ∑ p₁ : Fin r, ∑ p₂ : Fin r, if p₁ < p₂ then min (L p₁) (L p₂) else 0 := by rfl

/-- Complementary Schilling coinversion statistic $\mathrm{coinv}(T) = n(L) - \mathrm{inv}(T)$. -/
def schillingCoinv {r : ℕ} (L u : Fin r → ℕ) : ℕ := schillingRowWeight L - schillingInv L u

/-- Explicit unfolding of `schillingCoinv`. -/
theorem schillingCoinv_def {r : ℕ} (L u : Fin r → ℕ) :
    schillingCoinv L u = schillingRowWeight L - schillingInv L u := by rfl

/-- Upper bound `schillingInv L u ≤ schillingRowWeight L` for admissible `u ≤ L`. -/
theorem schillingInv_le_schillingRowWeight {r : ℕ} {L u : Fin r → ℕ} (hu : ∀ p, u p ≤ L p) :
    schillingInv L u ≤ schillingRowWeight L := by
  exact Finset.sum_le_sum fun p₁ _ ↦ Finset.sum_le_sum fun p₂ _ ↦ by
    split_ifs; · exact schillingPairInv_le_min (hu p₁) (hu p₂)
    · exact le_rfl

/-- Complementarity `schillingInv L u + schillingCoinv L u = schillingRowWeight L` for `u ≤ L`. -/
theorem schillingInv_add_schillingCoinv {r : ℕ} {L u : Fin r → ℕ} (hu : ∀ p, u p ≤ L p) :
    schillingInv L u + schillingCoinv L u = schillingRowWeight L := by
  have := schillingInv_le_schillingRowWeight hu; rw [schillingCoinv_def]; omega

/-- Permutation invariance of `schillingRowWeight`. -/
theorem schillingRowWeight_comp_perm {r : ℕ} (L : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    schillingRowWeight (L ∘ σ) = schillingRowWeight L := by
  have htwo : ∀ f : Fin r → ℕ, 2 * schillingRowWeight f =
      ∑ p₁ : Fin r, ∑ p₂ : Fin r, if p₁ ≠ p₂ then min (f p₁) (f p₂) else 0 := fun f ↦ by
    rw [two_mul, schillingRowWeight_def]; conv_lhs => rhs; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
    · simp [hlt, not_lt_of_gt hlt, hlt.ne]
    · simp
    · simp [hgt, not_lt_of_gt hgt, hgt.ne', min_comm]
  have heq : 2 * schillingRowWeight (L ∘ σ) = 2 * schillingRowWeight L := by
    rw [htwo, htwo, ← Equiv.sum_comp σ (fun x ↦ ∑ y : Fin r, if x ≠ y then min (L x) (L y) else 0)]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    simpa [Function.comp_apply, σ.injective.ne_iff] using
      Equiv.sum_comp σ (fun y ↦ if σ p₁ ≠ y then min (L (σ p₁)) (L y) else 0)
  omega

/-- Appending a zero-length row preserves `schillingRowWeight`. -/
@[simp] theorem schillingRowWeight_snoc_zero {r : ℕ} (L : Fin r → ℕ) :
    schillingRowWeight (Fin.snoc L 0) = schillingRowWeight L := by
  rw [schillingRowWeight_def, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun p₂ _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (Fin.le_last p₂)),
    add_zero, schillingRowWeight_def]
  exact Finset.sum_congr rfl fun p₁ _ ↦ by rw [Fin.sum_univ_castSucc]; simp [Fin.castSucc_lt_last]

/-- Finite set of bounded `0`-count vectors `u : Fin r → ℕ` (`u p ≤ L p`) with total weight `M`. -/
def schillingCountFinset {r : ℕ} (L : Fin r → ℕ) (M : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun p ↦ Finset.range (L p + 1)).filter fun u ↦ ∑ p, u p = M

/-- Explicit `Fintype.piFinset` formula for `schillingCountFinset`. -/
theorem schillingCountFinset_def {r : ℕ} (L : Fin r → ℕ) (M : ℕ) :
    schillingCountFinset L M =
      (Fintype.piFinset fun p ↦ Finset.range (L p + 1)).filter fun u ↦ ∑ p, u p = M := by rfl

/-- Membership characterization for `schillingCountFinset L M`. -/
@[simp] theorem mem_schillingCountFinset {r : ℕ} {L : Fin r → ℕ} {M : ℕ} {u : Fin r → ℕ} :
    u ∈ schillingCountFinset L M ↔ (∀ p, u p ≤ L p) ∧ ∑ p, u p = M := by
  simp [schillingCountFinset, Fintype.mem_piFinset]

/-- Schilling's $\mathrm{A}_1$ multitableau inversion generating polynomial for row lengths `L`
and weight `M`. -/
noncomputable def schillingMultitableauPoly {r : ℕ} (L : Fin r → ℕ) (M : ℕ) : ℤ[X] :=
  ∑ u ∈ schillingCountFinset L M, Polynomial.X ^ schillingInv L u

/-- Explicit unfolding of `schillingMultitableauPoly` over `Fintype.piFinset`. -/
theorem schillingMultitableauPoly_def {r : ℕ} (L : Fin r → ℕ) (M : ℕ) :
    schillingMultitableauPoly L M =
      ∑ u ∈ (Fintype.piFinset fun p ↦ Finset.range (L p + 1)).filter (fun u ↦ ∑ p, u p = M),
        Polynomial.X ^ schillingInv L u := by rfl

/-- Sum presentation of `schillingMultitableauPoly` over `schillingCountFinset`. -/
theorem schillingMultitableauPoly_eq_sum_schillingCountFinset {r : ℕ} (L : Fin r → ℕ) (M : ℕ) :
    schillingMultitableauPoly L M =
      ∑ u ∈ schillingCountFinset L M, Polynomial.X ^ schillingInv L u := by rfl

/-- Equivalent sum over concrete `OneRowMultitableau L` objects of total `0`-count `M`. -/
theorem schillingMultitableauPoly_eq_sum_oneRowMultitableau {r : ℕ} (L : Fin r → ℕ) (M : ℕ) :
    schillingMultitableauPoly L M =
      ∑ T ∈ Finset.univ.filter
          (fun T : OneRowMultitableau L ↦ ∑ p, (oneRowMultitableauEquiv L T).val p = M),
        Polynomial.X ^ schillingCellInv T := by
  exact (Finset.sum_bij (fun T _ ↦ (oneRowMultitableauEquiv L T).val)
    (fun T hT ↦ mem_schillingCountFinset.mpr
      ⟨(oneRowMultitableauEquiv L T).property, (Finset.mem_filter.mp hT).2⟩)
    (fun _ _ _ _ h ↦ (oneRowMultitableauEquiv L).injective (Subtype.ext h))
    (fun u hu ↦ let ⟨huL, hus⟩ := mem_schillingCountFinset.mp hu
      ⟨(oneRowMultitableauEquiv L).symm ⟨u, huL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hus⟩, by simp⟩)
    (fun T _ ↦ by rw [schillingCellInv_eq_schillingInv])).symm

/-- Vanishing of `schillingMultitableauPoly L M` when `∑ p, L p < M`. -/
theorem schillingMultitableauPoly_eq_zero_of_sum_lt {r : ℕ} (L : Fin r → ℕ) {M : ℕ}
    (hM : ∑ p, L p < M) : schillingMultitableauPoly L M = 0 := by
  exact Finset.sum_eq_zero fun u hu ↦ by
    rcases mem_schillingCountFinset.mp hu with ⟨huL, rfl⟩
    exact absurd (Finset.sum_le_sum fun p _ ↦ huL p) (not_le_of_gt hM)

/-- Adjacent-row swap involution on pairs of `0`-counts `(u₁, u₂)` bounded by `(L₁, L₂)`. -/
def schillingAdjSwap (L₁ L₂ : ℕ) (u : ℕ × ℕ) : ℕ × ℕ :=
  if u.1 ≤ L₂ ∧ u.2 ≤ L₁ then u else (u.2, u.1)

/-- Explicit formula for `schillingAdjSwap`. -/
theorem schillingAdjSwap_def (L₁ L₂ : ℕ) (u : ℕ × ℕ) :
    schillingAdjSwap L₁ L₂ u = if u.1 ≤ L₂ ∧ u.2 ≤ L₁ then u else (u.2, u.1) := by rfl

private theorem schillingAdjSwap_props {L₁ L₂ u₁ u₂ : ℕ} (hu₁ : u₁ ≤ L₁) (hu₂ : u₂ ≤ L₂) :
    ((schillingAdjSwap L₁ L₂ (u₁, u₂)).1 ≤ L₂ ∧ (schillingAdjSwap L₁ L₂ (u₁, u₂)).2 ≤ L₁) ∧
    schillingAdjSwap L₂ L₁ (schillingAdjSwap L₁ L₂ (u₁, u₂)) = (u₁, u₂) ∧
    (schillingAdjSwap L₁ L₂ (u₁, u₂)).1 + (schillingAdjSwap L₁ L₂ (u₁, u₂)).2 = u₁ + u₂ ∧
    schillingPairInv L₂ L₁ (schillingAdjSwap L₁ L₂ (u₁, u₂)).1
      (schillingAdjSwap L₁ L₂ (u₁, u₂)).2 = schillingPairInv L₁ L₂ u₁ u₂ := by
  unfold schillingAdjSwap schillingPairInv
  split_ifs <;> refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp_all <;> omega

private theorem schillingAdjSwap_pairInv_lr {L₁ L₂ u₁ u₂ Lₓ x : ℕ} (hu₁ : u₁ ≤ L₁)
    (hu₂ : u₂ ≤ L₂) (hx : x ≤ Lₓ) :
    (schillingPairInv Lₓ L₂ x (schillingAdjSwap L₁ L₂ (u₁, u₂)).1 +
      schillingPairInv Lₓ L₁ x (schillingAdjSwap L₁ L₂ (u₁, u₂)).2 =
      schillingPairInv Lₓ L₁ x u₁ + schillingPairInv Lₓ L₂ x u₂) ∧
    (schillingPairInv L₂ Lₓ (schillingAdjSwap L₁ L₂ (u₁, u₂)).1 x +
      schillingPairInv L₁ Lₓ (schillingAdjSwap L₁ L₂ (u₁, u₂)).2 x =
      schillingPairInv L₁ Lₓ u₁ x + schillingPairInv L₂ Lₓ u₂ x) := by
  unfold schillingAdjSwap schillingPairInv; constructor <;> split_ifs <;> omega

/-- Swapping two adjacent row lengths `k` and `k + 1` preserves `schillingMultitableauPoly`. -/
theorem schillingMultitableauPoly_swap_adj {r : ℕ} (L : Fin r → ℕ) (M : ℕ) {k : ℕ}
    (hk : k + 1 < r) :
    schillingMultitableauPoly (L ∘ Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) M =
      schillingMultitableauPoly L M := by
  let a : Fin r := ⟨k, Nat.lt_of_succ_lt hk⟩; let b : Fin r := ⟨k + 1, hk⟩
  have hab : a < b := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
  have hab_ne : a ≠ b := hab.ne
  let s : Equiv.Perm (Fin r) := Equiv.swap a b
  let Rset : Finset (Fin r) := (Finset.univ.erase b).erase a
  let act : (Fin r → ℕ) → (Fin r → ℕ) → (Fin r → ℕ) := fun L' u p ↦
    if p = a then (schillingAdjSwap (L' a) (L' b) (u a, u b)).1
    else if p = b then (schillingAdjSwap (L' a) (L' b) (u a, u b)).2 else u p
  have hsplit : ∀ g : Fin r → ℕ, ∑ p : Fin r, g p = g a + g b + ∑ p ∈ Rset, g p := fun g ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩)]; ring
  have hact_mem : ∀ (L' u : Fin r → ℕ), u ∈ schillingCountFinset L' M →
      act L' u ∈ schillingCountFinset (L' ∘ s) M := fun L' u hu ↦ by
    rcases mem_schillingCountFinset.mp hu with ⟨huL, hus⟩
    have hp := schillingAdjSwap_props (huL a) (huL b)
    refine mem_schillingCountFinset.mpr ⟨fun p ↦ ?_, ?_⟩
    · by_cases hpa : p = a
      · subst hpa; simp [act, s, hp.1.1]
      · by_cases hpb : p = b
        · subst hpb; simp [act, s, hab_ne.symm, hp.1.2]
        · simp [act, s, hpa, hpb, Equiv.swap_apply_of_ne_of_ne hpa hpb, huL p]
    · have hR : ∑ p ∈ Rset, act L' u p = ∑ p ∈ Rset, u p :=
        Finset.sum_congr rfl fun p hp' ↦ by
          simp [act, (Finset.mem_erase.mp hp').1,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hp').2).1]
      rw [hsplit (act L' u), hR, ← hus, hsplit u]
      simp only [act, ↓reduceIte, hab_ne.symm]; have := hp.2.2.1; omega
  have hact_inv : ∀ (L' u : Fin r → ℕ), (∀ p, u p ≤ L' p) →
      act (L' ∘ s) (act L' u) = u := fun L' u huL ↦ funext fun p ↦ by
    have hinv := (schillingAdjSwap_props (huL a) (huL b)).2.1
    by_cases hpa : p = a
    · subst hpa; simpa [act, s, hab_ne.symm, hab_ne] using congrArg Prod.fst hinv
    · by_cases hpb : p = b
      · subst hpb; simpa [act, s, hab_ne.symm, hab_ne] using congrArg Prod.snd hinv
      · simp [act, hpa, hpb]
  have hLss : (L ∘ s) ∘ s = L := funext fun x ↦ by simp [s]
  refine (Finset.sum_nbij (act L) (hact_mem L)
    (fun u₁ hu₁ u₂ hu₂ heq ↦ by
      rw [← hact_inv L u₁ (mem_schillingCountFinset.mp hu₁).1,
        ← hact_inv L u₂ (mem_schillingCountFinset.mp hu₂).1, heq])
    (fun v hv ↦ ⟨act (L ∘ s) v, by simpa [hLss] using hact_mem (L ∘ s) v hv,
      by simpa [hLss] using hact_inv (L ∘ s) v (mem_schillingCountFinset.mp hv).1⟩)
    fun u hu ↦ ?_).symm
  rcases mem_schillingCountFinset.mp hu with ⟨huL, _⟩; congr 1
  have hinv_expand : ∀ (L' v : Fin r → ℕ),
      schillingInv L' v = schillingPairInv (L' a) (L' b) (v a) (v b) +
        (∑ p₂ ∈ Rset, ((if a < p₂ then schillingPairInv (L' a) (L' p₂) (v a) (v p₂) else 0) +
          (if b < p₂ then schillingPairInv (L' b) (L' p₂) (v b) (v p₂) else 0))) +
        ∑ p₁ ∈ Rset, ((if p₁ < a then schillingPairInv (L' p₁) (L' a) (v p₁) (v a) else 0) +
          (if p₁ < b then schillingPairInv (L' p₁) (L' b) (v p₁) (v b) else 0) +
          ∑ p₂ ∈ Rset,
            if p₁ < p₂ then schillingPairInv (L' p₁) (L' p₂) (v p₁) (v p₂) else 0) :=
    fun L' v ↦ by
      rw [schillingInv_def, hsplit]
      simp_rw [hsplit (fun p₂ ↦ if _ < p₂ then _ else 0), Finset.sum_add_distrib]
      simp only [lt_irrefl, not_lt_of_gt hab, hab, ↓reduceIte, zero_add, add_zero]; ring
  rw [hinv_expand L u, hinv_expand (L ∘ s) (act L u),
    show (L ∘ s) a = L b by simp [s], show (L ∘ s) b = L a by simp [s],
    show act L u a = (schillingAdjSwap (L a) (L b) (u a, u b)).1 by simp [act],
    show act L u b = (schillingAdjSwap (L a) (L b) (u a, u b)).2 by simp [act, hab_ne.symm],
    (schillingAdjSwap_props (huL a) (huL b)).2.2.2]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
    have hp₂a : p₂ ≠ a := (Finset.mem_erase.mp hp₂).1
    have hp₂b : p₂ ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₂).2).1
    have hiff : a < p₂ ↔ b < p₂ := by
      have : (p₂ : ℕ) ≠ k := fun h ↦ hp₂a (Fin.ext h)
      have : (p₂ : ℕ) ≠ k + 1 := fun h ↦ hp₂b (Fin.ext h)
      change k < (p₂ : ℕ) ↔ k + 1 < (p₂ : ℕ); omega
    rw [show (L ∘ s) p₂ = L p₂ by simp [s, Equiv.swap_apply_of_ne_of_ne hp₂a hp₂b],
      show act L u p₂ = u p₂ by simp [act, hp₂a, hp₂b]]
    by_cases hap₂ : a < p₂
    · simp only [hap₂, hiff.mp hap₂, ↓reduceIte]
      exact (schillingAdjSwap_pairInv_lr (huL a) (huL b) (huL p₂)).2.symm
    · simp [hap₂, mt hiff.mpr hap₂]
  · refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
    have hp₁a : p₁ ≠ a := (Finset.mem_erase.mp hp₁).1
    have hp₁b : p₁ ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₁).2).1
    have hiff : p₁ < a ↔ p₁ < b := by
      have : (p₁ : ℕ) ≠ k := fun h ↦ hp₁a (Fin.ext h)
      have : (p₁ : ℕ) ≠ k + 1 := fun h ↦ hp₁b (Fin.ext h)
      change (p₁ : ℕ) < k ↔ (p₁ : ℕ) < k + 1; omega
    rw [show (L ∘ s) p₁ = L p₁ by simp [s, Equiv.swap_apply_of_ne_of_ne hp₁a hp₁b],
      show act L u p₁ = u p₁ by simp [act, hp₁a, hp₁b]]; congr 1
    · by_cases hp₁lt : p₁ < a
      · simp only [hp₁lt, hiff.mp hp₁lt, ↓reduceIte]
        exact (schillingAdjSwap_pairInv_lr (huL a) (huL b) (huL p₁)).1.symm
      · simp [hp₁lt, mt hiff.mpr hp₁lt]
    · refine Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
      have hp₂a : p₂ ≠ a := (Finset.mem_erase.mp hp₂).1
      have hp₂b : p₂ ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₂).2).1
      simp [s, act, hp₂a, hp₂b, Equiv.swap_apply_of_ne_of_ne hp₂a hp₂b]

/-- **Row-order independence of Schilling's multitableau polynomial**: for every permutation
`σ : Equiv.Perm (Fin r)`, `schillingMultitableauPoly (L ∘ σ) M = schillingMultitableauPoly L M`. -/
theorem schillingMultitableauPoly_comp_perm {r : ℕ} (L : Fin r → ℕ) (M : ℕ)
    (σ : Equiv.Perm (Fin r)) :
    schillingMultitableauPoly (L ∘ σ) M = schillingMultitableauPoly L M := by
  have hswap_gen : ∀ (i j : Fin r) (L' : Fin r → ℕ),
      schillingMultitableauPoly (L' ∘ Equiv.swap i j) M = schillingMultitableauPoly L' M := by
    suffices hlt : ∀ {d : ℕ} (i j : Fin r), (j : ℕ) - (i : ℕ) = d → i < j →
        ∀ L' : Fin r → ℕ,
          schillingMultitableauPoly (L' ∘ Equiv.swap i j) M = schillingMultitableauPoly L' M by
      intro i j L'; rcases lt_trichotomy i j with h | rfl | h
      · exact hlt i j rfl h L'
      · simp
      · rw [Equiv.swap_comm]; exact hlt j i rfl h L'
    intro d; induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i j hd hij L'
      have hsucc : (i : ℕ) + 1 < r := by have := j.isLt; omega
      let i' : Fin r := ⟨(i : ℕ) + 1, hsucc⟩
      have hii' : i ≠ i' := by intro h; have := congrArg Fin.val h; dsimp [i'] at this; omega
      by_cases heq : i' = j
      · simpa [i', heq] using schillingMultitableauPoly_swap_adj L' M hsucc
      · have hi'j : i' < j := lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) heq
        have hcomp : L' ∘ Equiv.swap i j =
            ((L' ∘ Equiv.swap i i') ∘ Equiv.swap i' j) ∘ Equiv.swap i i' := by
          funext x; simp only [Function.comp_apply]; congr 1
          by_cases hx1 : x = i
          · subst hx1
            rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hij.ne' hi'j.ne']
          · by_cases hx2 : x = j
            · subst hx2
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij.ne' hi'j.ne',
                Equiv.swap_apply_right, Equiv.swap_apply_right]
            · by_cases hx3 : x = i'
              · subst hx3
                rw [Equiv.swap_apply_of_ne_of_ne hii'.symm hi'j.ne, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne hii' hij.ne, Equiv.swap_apply_left]
              · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx3,
                  Equiv.swap_apply_of_ne_of_ne hx3 hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx3]
        rw [hcomp, schillingMultitableauPoly_swap_adj _ M hsucc,
          ih _ (by simp [i']; omega) i' j rfl hi'j _,
          schillingMultitableauPoly_swap_adj L' M hsucc]
  suffices ∀ (π : Equiv.Perm (Fin r)) (L' : Fin r → ℕ),
      schillingMultitableauPoly (L' ∘ π) M = schillingMultitableauPoly L' M from this σ L
  intro π; induction π using Equiv.Perm.swap_induction_on with
  | one => intro L'; rfl
  | swap_mul f x y _ ih =>
    intro L'; exact (ih (L' ∘ Equiv.swap x y)).trans (hswap_gen x y L')

/-- Appending a zero-length row preserves `schillingMultitableauPoly`. -/
@[simp] theorem schillingMultitableauPoly_snoc_zero {r : ℕ} (L : Fin r → ℕ) (M : ℕ) :
    schillingMultitableauPoly (Fin.snoc L 0) M = schillingMultitableauPoly L M := by
  refine Finset.sum_nbij (fun u : Fin (r + 1) → ℕ ↦ fun i : Fin r ↦ u i.castSucc)
    (fun u hu ↦ by
      rcases mem_schillingCountFinset.mp hu with ⟨huL, hus⟩
      have hulast : u (Fin.last r) = 0 := by simpa using huL (Fin.last r)
      refine mem_schillingCountFinset.mpr ⟨fun i ↦ by simpa using huL i.castSucc, ?_⟩
      rwa [Fin.sum_univ_castSucc, hulast, add_zero] at hus)
    (fun u₁ hu₁ u₂ hu₂ heq ↦ funext fun i ↦ Fin.lastCases (by
      have h1 : u₁ (Fin.last r) = 0 := by
        simpa using (mem_schillingCountFinset.mp hu₁).1 (Fin.last r)
      have h2 : u₂ (Fin.last r) = 0 := by
        simpa using (mem_schillingCountFinset.mp hu₂).1 (Fin.last r)
      rw [h1, h2]) (fun j ↦ congrFun heq j) i)
    (fun v hv ↦ by
      rcases mem_schillingCountFinset.mp hv with ⟨hvL, hvs⟩
      exact ⟨Fin.snoc v 0, mem_schillingCountFinset.mpr
        ⟨Fin.lastCases (by simp) (fun j ↦ by simpa using hvL j),
         by simpa [Fin.sum_univ_castSucc] using hvs⟩, by funext j; simp⟩)
    fun u hu ↦ ?_
  have hulast : u (Fin.last r) = 0 := by simpa using (mem_schillingCountFinset.mp hu).1 (Fin.last r)
  congr 1
  rw [schillingInv_def, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun p₂ _ ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (Fin.le_last p₂)), add_zero,
    schillingInv_def]
  exact Finset.sum_congr rfl fun p₁ _ ↦ by
    rw [Fin.sum_univ_castSucc]; simp [Fin.castSucc_lt_last, hulast]

private theorem multiset_nonzero_reduction {r : ℕ} (L : Fin r → ℕ) :
    ∃ (k : ℕ) (L' : Fin k → ℕ), Monotone L' ∧ (∀ i, L' i ≠ 0) ∧
      Multiset.map L' Finset.univ.val = (Multiset.map L Finset.univ.val).filter (· ≠ 0) ∧
      (∀ M, schillingMultitableauPoly L M = schillingMultitableauPoly L' M) ∧
      schillingRowWeight L = schillingRowWeight L' := by
  induction r with
  | zero =>
    refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp,
      fun M ↦ by congr; funext i; exact i.elim0, by congr; funext i; exact i.elim0⟩
  | succ r ih =>
    by_cases hzero : ∃ p : Fin (r + 1), L p = 0
    · rcases hzero with ⟨p, hp0⟩
      let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap p (Fin.last r)
      let L₁ : Fin r → ℕ := fun j ↦ (L ∘ σ) j.castSucc
      have hsnoc : L ∘ σ = Fin.snoc L₁ 0 :=
        funext fun i ↦ Fin.lastCases (by simp [σ, hp0]) (fun j ↦ by simp [L₁]) i
      obtain ⟨k, L', hmono, hne, hmult, hpoly, hrw⟩ := ih L₁
      refine ⟨k, L', hmono, hne, ?_, fun M ↦ ?_, ?_⟩
      · have hmap_perm : Multiset.map (L ∘ σ) Finset.univ.val =
            Multiset.map L Finset.univ.val := by
          rw [← Multiset.map_map]
          exact congrArg (Multiset.map L ·) (congrArg Finset.val (Finset.map_univ_equiv σ))
        have hfin : (Finset.univ : Finset (Fin (r + 1))) =
            insert (Fin.last r) (Finset.univ.map Fin.castSuccEmb) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
            Fin.coe_castSuccEmb, true_iff]
          exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, trivial, rfl⟩) i
        have huniv : (Finset.univ : Finset (Fin (r + 1))).val =
            Fin.last r ::ₘ Finset.univ.val.map Fin.castSucc := by
          rw [hfin, Finset.insert_val_of_notMem (by simp), Finset.map_val]; rfl
        rw [hmult, ← hmap_perm, hsnoc, huniv, Multiset.map_cons, Multiset.map_map]; simp [L₁]
      · rw [← schillingMultitableauPoly_comp_perm L M σ, hsnoc,
          schillingMultitableauPoly_snoc_zero, hpoly M]
      · rw [← schillingRowWeight_comp_perm L σ, hsnoc, schillingRowWeight_snoc_zero, hrw]
    · push Not at hzero; let σ := Tuple.sort L
      refine ⟨r + 1, L ∘ σ, Tuple.monotone_sort L, fun i ↦ hzero (σ i), ?_,
        fun M ↦ (schillingMultitableauPoly_comp_perm L M σ).symm,
        (schillingRowWeight_comp_perm L σ).symm⟩
      have hmap_perm : Multiset.map (L ∘ σ) Finset.univ.val = Multiset.map L Finset.univ.val := by
        rw [← Multiset.map_map]
        exact congrArg (Multiset.map L ·) (congrArg Finset.val (Finset.map_univ_equiv σ))
      rw [hmap_perm, Multiset.filter_eq_self.mpr]
      rintro x hx; rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩; exact hzero i

private theorem monotone_nonzero_unique {k₁ k₂ : ℕ} {L₁ : Fin k₁ → ℕ} {L₂ : Fin k₂ → ℕ}
    (hm₁ : Monotone L₁) (hm₂ : Monotone L₂)
    (heq : Multiset.map L₁ Finset.univ.val = Multiset.map L₂ Finset.univ.val) :
    ∃ e : k₁ = k₂, L₁ = L₂ ∘ Fin.cast e := by
  have hofFn : ∀ {k : ℕ} (f : Fin k → ℕ),
      (List.ofFn f : Multiset ℕ) = Multiset.map f Finset.univ.val := fun f ↦ by
    rw [List.ofFn_eq_map, ← Multiset.map_coe, Finset.val_univ_fin]
  have hperm : List.Perm (List.ofFn L₁) (List.ofFn L₂) := by
    rw [← Multiset.coe_eq_coe, hofFn, hofFn, heq]
  have hlist := hperm.eq_of_pairwise' (List.pairwise_ofFn.mpr fun _ _ h ↦ hm₁ h.le)
    (List.pairwise_ofFn.mpr fun _ _ h ↦ hm₂ h.le)
  have hk : k₁ = k₂ := by simpa using congrArg List.length hlist
  subst hk; exact ⟨rfl, List.ofFn_injective hlist⟩

/-- **Multiset & zero-row invariance**: any two row-length tuples `L₁, L₂` with the same multiset
of nonzero entries have identical `schillingMultitableauPoly`. -/
theorem schillingMultitableauPoly_eq_of_filter_ne_zero_eq {r₁ r₂ : ℕ} {L₁ : Fin r₁ → ℕ}
    {L₂ : Fin r₂ → ℕ}
    (hL : (Multiset.map L₁ Finset.univ.val).filter (· ≠ 0) =
      (Multiset.map L₂ Finset.univ.val).filter (· ≠ 0))
    (M : ℕ) : schillingMultitableauPoly L₁ M = schillingMultitableauPoly L₂ M := by
  obtain ⟨k₁, L₁', hm₁, _, hmult₁, hpoly₁, _⟩ := multiset_nonzero_reduction L₁
  obtain ⟨k₂, L₂', hm₂, _, hmult₂, hpoly₂, _⟩ := multiset_nonzero_reduction L₂
  obtain ⟨hk, hfun⟩ := monotone_nonzero_unique hm₁ hm₂ (hmult₁.trans (hL.trans hmult₂.symm))
  subst hk; rw [hpoly₁ M, hpoly₂ M, hfun]; rfl

/-- **Multiset & zero-row invariance of `schillingRowWeight`**. -/
theorem schillingRowWeight_eq_of_filter_ne_zero_eq {r₁ r₂ : ℕ} {L₁ : Fin r₁ → ℕ}
    {L₂ : Fin r₂ → ℕ}
    (hL : (Multiset.map L₁ Finset.univ.val).filter (· ≠ 0) =
      (Multiset.map L₂ Finset.univ.val).filter (· ≠ 0)) :
    schillingRowWeight L₁ = schillingRowWeight L₂ := by
  obtain ⟨k₁, L₁', hm₁, _, hmult₁, _, hrw₁⟩ := multiset_nonzero_reduction L₁
  obtain ⟨k₂, L₂', hm₂, _, hmult₂, _, hrw₂⟩ := multiset_nonzero_reduction L₂
  obtain ⟨hk, hfun⟩ := monotone_nonzero_unique hm₁ hm₂ (hmult₁.trans (hL.trans hmult₂.symm))
  subst hk; rw [hrw₁, hrw₂, hfun]; rfl

/-! ### Bridge between modified $q$-supernomials and Schilling's multitableau expansion -/

private def hlCoinvFilling_equiv_oneRow (Y : YoungDiagram) :
    TauCeti.HLCoinvFilling 2 Y ≃
      OneRowMultitableau (fun j : Fin (Y.colLen 0) ↦ Y.rowLen (Fin.rev j)) where
  toFun σ := ⟨fun j c ↦ ⟨1 - (σ.val (Fin.rev j) c : ℕ), by omega⟩,
    fun j a b hab ↦ Fin.mk_le_mk.mpr
      (Nat.sub_le_sub_left (Fin.le_iff_val_le_val.mp (σ.property (Fin.rev j) hab)) 1)⟩
  invFun T := ⟨fun j c ↦ ⟨1 - (T.val (Fin.rev j)
      (c.cast (congrArg Y.rowLen (congrArg Fin.val (Fin.rev_rev j).symm))) : ℕ), by omega⟩,
    fun j a b hab ↦ Fin.mk_le_mk.mpr (Nat.sub_le_sub_left
      (Fin.le_iff_val_le_val.mp (T.property (Fin.rev j) (Fin.mk_le_mk.mpr
          (Fin.le_iff_val_le_val.mp hab))))
      1)⟩
  left_inv σ := Subtype.ext <| funext fun j ↦ funext fun c ↦ Fin.ext (by
    dsimp only
    have heq : ∀ j' (hj : j' = j) c',
        (σ.val j' c' : ℕ) = (σ.val j (c'.cast (congrArg Y.rowLen (congrArg Fin.val hj))) : ℕ) := by
      rintro j' rfl c'; rfl
    rw [heq (Fin.rev (Fin.rev j)) (Fin.rev_rev j)]
    have hlt := (σ.val j c).isLt; simp; omega)
  right_inv T := Subtype.ext <| funext fun j ↦ funext fun c ↦ Fin.ext (by
    dsimp only
    have heq : ∀ j' (hj : j' = j) c',
        (T.val j' c' : ℕ) =
          (T.val j (c'.cast (congrArg (fun k : Fin (Y.colLen 0) ↦ Y.rowLen (Fin.rev k)) hj)) : ℕ) :=
      by rintro j' rfl c'; rfl
    rw [heq (Fin.rev (Fin.rev j)) (Fin.rev_rev j)]
    have hlt := (T.val j c).isLt; simp; omega)

private def hlCoinvFilling_row_count_equiv (Y : YoungDiagram) :
    TauCeti.HLCoinvFilling 2 Y ≃
      OneRowCountVec (fun j : Fin (Y.colLen 0) ↦ Y.rowLen (Fin.rev j)) :=
  (hlCoinvFilling_equiv_oneRow Y).trans
    (oneRowMultitableauEquiv (fun j : Fin (Y.colLen 0) ↦ Y.rowLen (Fin.rev j)))

private theorem hlInv_eq_schillingInv_rev (Y : YoungDiagram) (σ : TauCeti.HLCoinvFilling 2 Y) :
    TauCeti.hlInv σ =
      schillingInv (fun j : Fin (Y.colLen 0) ↦ Y.rowLen (Fin.rev j))
        (hlCoinvFilling_row_count_equiv Y σ).val := by
  let L : Fin (Y.colLen 0) → ℕ := fun j ↦ Y.rowLen (Fin.rev j)
  let T := hlCoinvFilling_equiv_oneRow Y σ
  change TauCeti.hlInv σ = schillingInv L (oneRowMultitableauEquiv L T).val
  rw [← schillingCellInv_eq_schillingInv T, TauCeti.hlInv_def, schillingCellInv_def,
    ← Equiv.sum_comp Fin.revPerm]
  conv_lhs => arg 2; ext j₂; rw [← Equiv.sum_comp Fin.revPerm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rw [Fin.revPerm_apply p₁, Fin.revPerm_apply p₂]; simp only [Fin.rev_lt_rev]
  by_cases hp : p₁ < p₂
  · simp only [hp, ↓reduceDIte, ↓reduceIte]
    have hleL : L p₁ ≤ L p₂ := Y.rowLen_anti _ _ (Fin.rev_le_rev.mpr hp.le)
    rw [schillingCellPairInv_def, min_eq_left hleL]
    let A := (Finset.range (L p₁)).filter fun c ↦
      ∃ (h₁ : c < L p₁) (h₂ : c < L p₂), T.val p₁ ⟨c, h₁⟩ = 1 ∧ T.val p₂ ⟨c, h₂⟩ = 0
    let B := (Finset.range (L p₂)).filter fun c ↦
      ∃ (h₁ : c + 1 < L p₁) (h₂ : c < L p₂), T.val p₁ ⟨c + 1, h₁⟩ = 0 ∧ T.val p₂ ⟨c, h₂⟩ = 1
    have hAB_disj : Disjoint A (B.image (· + 1)) := Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      rcases Finset.mem_image.mp hr2 with ⟨c, hc, rfl⟩
      rcases (Finset.mem_filter.mp hr1).2 with ⟨h₁, _, hT1, _⟩
      rcases (Finset.mem_filter.mp hc).2 with ⟨h₁', _, hT1', _⟩
      have : T.val p₁ ⟨c + 1, h₁⟩ = T.val p₁ ⟨c + 1, h₁'⟩ := rfl
      rw [this, hT1'] at hT1; exact absurd hT1 (by decide)
    rw [← Finset.card_image_of_injective B (fun _ _ h ↦ Nat.succ.inj h),
      ← Finset.card_union_of_disjoint hAB_disj]
    congr 1; ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image, A, B]
    have hTσ : ∀ (p : Fin (Y.colLen 0)) (c : Fin (L p)),
        (T.val p c = 0 ↔ σ.val (Fin.rev p) c = 1) ∧ (T.val p c = 1 ↔ σ.val (Fin.rev p) c = 0) :=
      fun p c ↦ by
        have hlt := (σ.val (Fin.rev p) c).isLt
        dsimp [T, hlCoinvFilling_equiv_oneRow]
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
    constructor
    · rintro ⟨hr, hnot⟩
      by_cases h1 : σ.val (Fin.rev p₁) ⟨r, hr⟩ = 0
      · have h2 : σ.val (Fin.rev p₂) ⟨r, hr.trans_le hleL⟩ = 1 := by
          by_contra h20
          have h20' : σ.val (Fin.rev p₂) ⟨r, hr.trans_le hleL⟩ = 0 :=
            Fin.ext (by have := (σ.val (Fin.rev p₂) ⟨r, hr.trans_le hleL⟩).isLt; omega)
          exact hnot ⟨hr, by simp [h1, h20'], fun _ ↦ by rw [h1]; exact Fin.zero_le _⟩
        exact Or.inl ⟨hr, hr, hr.trans_le hleL, (hTσ p₁ ⟨r, hr⟩).2.mpr h1,
          (hTσ p₂ ⟨r, hr.trans_le hleL⟩).1.mpr h2⟩
      · have h11 : σ.val (Fin.rev p₁) ⟨r, hr⟩ = 1 :=
          Fin.ext (by have := (σ.val (Fin.rev p₁) ⟨r, hr⟩).isLt; omega)
        have hle_any : σ.val (Fin.rev p₂) ⟨r, hr.trans_le hleL⟩ ≤ σ.val (Fin.rev p₁) ⟨r, hr⟩ := by
          rw [h11]; exact Fin.le_iff_val_le_val.mpr
            (by have := (σ.val (Fin.rev p₂) ⟨r, hr.trans_le hleL⟩).isLt; omega)
        have hr0 : 0 < r := by
          by_contra hr0'; exact hnot ⟨hr, hle_any, fun h ↦ absurd h hr0'⟩
        have hr' : r - 1 < L p₂ := (Nat.sub_lt hr0 Nat.one_pos).trans (hr.trans_le hleL)
        have h20 : σ.val (Fin.rev p₂) ⟨r - 1, hr'⟩ = 0 := by
          by_contra h21
          have h21' : σ.val (Fin.rev p₂) ⟨r - 1, hr'⟩ = 1 :=
            Fin.ext (by have := (σ.val (Fin.rev p₂) ⟨r - 1, hr'⟩).isLt; omega)
          exact hnot ⟨hr, hle_any, fun _ ↦ by simp [h11, h21']⟩
        refine Or.inr ⟨r - 1, ⟨hr', by rwa [Nat.sub_add_cancel hr0], hr',
          (hTσ p₁ ⟨r - 1 + 1, by rwa [Nat.sub_add_cancel hr0]⟩).1.mpr
            (by convert h11 using 2; exact Fin.ext (Nat.sub_add_cancel hr0)),
          (hTσ p₂ ⟨r - 1, hr'⟩).2.mpr h20⟩, Nat.sub_add_cancel hr0⟩
    · rintro (⟨hr, h₁, h₂, hT1, hT2⟩ | ⟨c, ⟨_, hc1, hc2, hT1, hT2⟩, rfl⟩)
      · refine ⟨hr, fun ⟨_, hle, _⟩ ↦ ?_⟩
        rw [(hTσ p₁ ⟨r, h₁⟩).2.mp hT1, (hTσ p₂ ⟨r, h₂⟩).1.mp hT2] at hle
        exact absurd hle (by decide)
      · refine ⟨hc1, fun ⟨_, _, hadj⟩ ↦ ?_⟩
        have hsub : σ.val (Fin.rev p₁) ⟨c + 1, hc1⟩ ≤ σ.val (Fin.rev p₂) ⟨c, hc2⟩ :=
          hadj (Nat.succ_pos c)
        rw [(hTσ p₁ ⟨c + 1, hc1⟩).1.mp hT1, (hTσ p₂ ⟨c, hc2⟩).2.mp hT2] at hsub
        exact absurd hsub (by decide)
  · simp [hp]

private theorem coeff_modifiedHL_pairContent {d : ℕ} (μ : d.Partition) (M : ℕ) :
    (TauCeti.modifiedHL ℤ[X] 2 (YoungDiagram.ofPartition μ) Polynomial.X).coeff
        (Finsupp.equivFunOnFinite.symm ![d - M, M]) =
      modifiedQSupernomial (pairContent (d - M) M) μ := by
  let Y := YoungDiagram.ofPartition μ
  let w : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d - M, M]
  let f : Fin 2 → ℕ := fun x ↦ (Fintype.equivFin (Fin 2) x : ℕ)
  let π : Equiv.Perm (Fin 2) := (Fintype.equivFin (Fin 2)).trans (finCongr (Fintype.card_fin 2))
  have hf_eq : ∀ x : Fin 2, f x = (π x : ℕ) := fun _ ↦ rfl
  have hf_inj : Function.Injective f := fun a b h ↦ π.injective (Fin.ext h)
  have hwmap : ⇑(Finsupp.mapDomain f w) = permContent π.symm (pairContent (d - M) M) :=
    funext fun i ↦ by
      by_cases hi : i < 2
      · have hπ : f (π.symm ⟨i, hi⟩) = i := by rw [hf_eq, Equiv.apply_symm_apply]
        rw [← hπ, Finsupp.mapDomain_apply_of_injective hf_inj, hπ, permContent_lt _ _ hi]
        rcases π.symm ⟨i, hi⟩ with ⟨_ | _ | k, hk⟩ <;> simp [w]; omega
      · rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, rfl⟩; exact hi (π x).isLt),
          permContent_ge _ _ (not_lt.mp hi), pairContent_of_two_le _ _ (by omega)]
  rw [TauCeti.modifiedHL_def, MvPolynomial.coeff_sum]
  suffices hcast : ∀ (n : ℕ) (_ : Y.card = n) (ν : n.Partition)
      (_ : YoungDiagram.ofPartition ν = Y),
      (∑ η : Y.card.Partition,
        (Polynomial.eval₂ (Int.castRingHom ℤ[X]) Polynomial.X
            (TauCeti.modifiedKostkaFoulkes η (TauCeti.shapePartition Y)) •
          TauCeti.schurPoly (Fin 2) ℤ[X] η).coeff w) =
      modifiedQSupernomial (pairContent (d - M) M) ν from
    hcast d (YoungDiagram.card_ofPartition μ) μ rfl
  rintro n rfl ν hν
  rw [show TauCeti.shapePartition Y = ν from YoungDiagram.ofPartition_injective (by simp [hν]),
    modifiedQSupernomial_def]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hschur : (TauCeti.schurPoly (Fin 2) ℤ η).coeff w =
      (TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition η) (pairContent (d - M) M) : ℤ) := by
    rw [TauCeti.coeff_schurPoly, hwmap, diagramKostkaNumber_permContent]
  have heval : Polynomial.eval₂ (Int.castRingHom ℤ[X]) Polynomial.X
      (TauCeti.modifiedKostkaFoulkes η ν) = TauCeti.modifiedKostkaFoulkes η ν := by
    rw [show Int.castRingHom ℤ[X] = Polynomial.C from
      RingHom.ext fun z ↦ (Polynomial.C_eq_intCast z).symm, Polynomial.eval₂_C_X]
  rw [heval, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
    ← TauCeti.map_schurPoly η (Polynomial.C : ℤ →+* ℤ[X]), MvPolynomial.coeff_map, hschur]
  ext k; simp [zsmul_eq_mul, mul_comm]

/-- The multiset of nonzero row lengths of `YoungDiagram.ofPartition μ` over `Fin (colLen 0)`
equals `μ.parts`. -/
theorem rowLen_filter_eq_parts {d : ℕ} (μ : d.Partition) :
    (Multiset.map (fun j : Fin ((YoungDiagram.ofPartition μ).colLen 0) ↦
      (YoungDiagram.ofPartition μ).rowLen j) Finset.univ.val).filter (· ≠ 0) = μ.parts := by
  let Y := YoungDiagram.ofPartition μ
  have hmap : Multiset.map (fun j : Fin (Y.colLen 0) ↦ Y.rowLen j) Finset.univ.val =
      Multiset.map Y.rowLen (Finset.range (Y.colLen 0)).val := by
    have heq : (Finset.univ : Finset (Fin (Y.colLen 0))).map Fin.valEmbedding =
        Finset.range (Y.colLen 0) := by
      ext i; simp only [Finset.mem_map, Finset.mem_univ, Fin.valEmbedding_apply, true_and,
        Finset.mem_range]; exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hi ↦ ⟨⟨i, hi⟩, rfl⟩⟩
    have hval : Finset.univ.val.map (Fin.val : Fin (Y.colLen 0) → ℕ) =
        (Finset.range (Y.colLen 0)).val := congrArg Finset.val heq
    rw [← hval, Multiset.map_map]; rfl
  rw [hmap, ← YoungDiagram.coe_rowLens,
    show Y.rowLens = μ.parts.sort (· ≥ ·) from YoungDiagram.rowLens_ofPartition_eq_sort_parts μ,
    Multiset.sort_eq, Multiset.filter_eq_self.mpr]
  exact fun x hx ↦ (μ.parts_pos hx).ne'

/-- **Schilling's multitableau expansion for $\widetilde{S}_{(d - M, M), \mu}(q)$**: for any
partition $\mu \vdash d$, any $M \le d$, and any row-length tuple $L$ whose nonzero multiset of
entries equals $\mu.\mathrm{parts}$,
$$\widetilde{S}_{(d - M, M), \mu}(q) = \sum_{u \le L,\, \sum u_p = M} q^{\mathrm{inv}(u)}.$$ -/
theorem modifiedQSupernomial_pairContent_eq_schillingMultitableauPoly {d r : ℕ} (μ : d.Partition)
    {M : ℕ} (hM : M ≤ d) {L : Fin r → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) = μ.parts) :
    modifiedQSupernomial (pairContent (d - M) M) μ = schillingMultitableauPoly L M := by
  let Y := YoungDiagram.ofPartition μ
  let Lrev : Fin (Y.colLen 0) → ℕ := fun j ↦ Y.rowLen (Fin.rev j)
  let w : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d - M, M]
  have hHL : (TauCeti.modifiedHL ℤ[X] 2 Y Polynomial.X).coeff w =
      schillingMultitableauPoly Lrev M := by
    rw [TauCeti.modifiedHL_eq_sum_inv ℤ[X] 2 Y Polynomial.X, MvPolynomial.coeff_sum]
    have hcoeff_prod : ∀ σ : TauCeti.HLCoinvFilling 2 Y,
        ((MvPolynomial.C ((Polynomial.X : ℤ[X]) ^ TauCeti.hlInv σ) *
          ∏ j : Fin (Y.colLen 0), ∏ c : Fin (Y.rowLen j),
            (MvPolynomial.X (σ.val j c) : MvPolynomial (Fin 2) ℤ[X])).coeff w) =
        if ∑ j : Fin (Y.colLen 0), (hlCoinvFilling_row_count_equiv Y σ).val j = M then
          (Polynomial.X : ℤ[X]) ^ TauCeti.hlInv σ else 0 := fun σ ↦ by
      let exp := ∑ j : Fin (Y.colLen 0), ∑ c : Fin (Y.rowLen j), Finsupp.single (σ.val j c) 1
      have hprod_mono : (∏ j : Fin (Y.colLen 0), ∏ c : Fin (Y.rowLen j),
          (MvPolynomial.X (σ.val j c) : MvPolynomial (Fin 2) ℤ[X])) =
          MvPolynomial.monomial exp 1 := by
        have hinner : ∀ j : Fin (Y.colLen 0),
            (∏ c : Fin (Y.rowLen j),
              (MvPolynomial.X (σ.val j c) : MvPolynomial (Fin 2) ℤ[X])) =
              MvPolynomial.monomial (∑ c : Fin (Y.rowLen j), Finsupp.single (σ.val j c) 1) 1 :=
          fun j ↦ (MvPolynomial.monomial_sum_one _ _).symm
        rw [Finset.prod_congr rfl (fun j _ ↦ hinner j), MvPolynomial.monomial_sum_one]
      rw [hprod_mono, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      have hexp_eval : ∀ k : Fin 2, exp k =
          ∑ j : Fin (Y.colLen 0), ∑ c : Fin (Y.rowLen j), if σ.val j c = k then 1 else 0 :=
        fun k ↦ by simp only [exp, sum_apply, Finsupp.single_apply, @eq_comm _ k]
      have hexp1 : exp 1 = ∑ j : Fin (Y.colLen 0), (hlCoinvFilling_row_count_equiv Y σ).val j := by
        rw [hexp_eval 1, ← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [hlCoinvFilling_row_count_equiv, hlCoinvFilling_equiv_oneRow, oneRowMultitableauEquiv]
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hlt := (σ.val (Fin.rev j) c).isLt
        dsimp [Fin.revPerm]
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; split_ifs <;> omega
      have hexp_tot : exp 0 + exp 1 = d := by
        have hsum_cells : exp 0 + exp 1 = ∑ j : Fin (Y.colLen 0), Y.rowLen j := by
          rw [hexp_eval 0, hexp_eval 1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ c : Fin (Y.rowLen j),
              (if σ.val j c = 0 then 1 else 0) + (if σ.val j c = 1 then 1 else 0) = 1 := fun c ↦ by
            have := (σ.val j c).isLt
            by_cases h : σ.val j c = 0
            · simp [h]
            · simp [show σ.val j c = 1 from Fin.ext (by omega)]
          simp_rw [h1, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
        have hcard : ∑ j : Fin (Y.colLen 0), Y.rowLen j = d := by
          rw [Fin.sum_univ_eq_sum_range, ← YoungDiagram.card_eq_sum_range_rowLen Y le_rfl]
          exact YoungDiagram.card_ofPartition μ
        omega
      have hdeg_eq : exp = w ↔
          ∑ j : Fin (Y.colLen 0), (hlCoinvFilling_row_count_equiv Y σ).val j = M :=
        ⟨fun heq ↦ by rw [← hexp1, heq]; simp [w],
          fun hM1 ↦ by
            rw [hexp1, hM1] at hexp_tot
            ext i; fin_cases i <;> simp [w, hexp1, hM1]; omega⟩
      split_ifs with h1 h2 h2
      · simp
      · exact absurd (hdeg_eq.mp h1.symm) h2
      · exact absurd (hdeg_eq.mpr h2).symm h1
      · simp
    simp_rw [hcoeff_prod]
    rw [← Finset.sum_filter, schillingMultitableauPoly_eq_sum_schillingCountFinset]
    exact Finset.sum_bij (fun σ _ ↦ (hlCoinvFilling_row_count_equiv Y σ).val)
      (fun σ hσ ↦ mem_schillingCountFinset.mpr
        ⟨(hlCoinvFilling_row_count_equiv Y σ).property, (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ _ _ h ↦ (hlCoinvFilling_row_count_equiv Y).injective (Subtype.ext h))
      (fun u hu ↦ let ⟨huL, hus⟩ := mem_schillingCountFinset.mp hu
        ⟨(hlCoinvFilling_row_count_equiv Y).symm ⟨u, huL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hus⟩, by simp⟩)
      fun σ _ ↦ by rw [hlInv_eq_schillingInv_rev]
  have hLrev : (Multiset.map Lrev Finset.univ.val).filter (· ≠ 0) = μ.parts := by
    have hmap : Multiset.map Lrev Finset.univ.val =
        Multiset.map (fun j : Fin (Y.colLen 0) ↦ Y.rowLen j) Finset.univ.val := by
      have h1 : (Finset.univ : Finset (Fin (Y.colLen 0))).val.map Fin.rev = Finset.univ.val :=
        congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm (n := Y.colLen 0)))
      calc Multiset.map Lrev Finset.univ.val
          = Multiset.map (fun j : Fin (Y.colLen 0) ↦ Y.rowLen j)
              (Multiset.map Fin.rev Finset.univ.val) := by rw [Multiset.map_map]; rfl
        _ = _ := by rw [h1]
    rw [hmap]; exact rowLen_filter_eq_parts μ
  rw [← coeff_modifiedHL_pairContent μ M, hHL]
  exact schillingMultitableauPoly_eq_of_filter_ne_zero_eq (hLrev.trans hL.symm) M

/-- Symmetric content variant $\widetilde{S}_{(M, d - M), \mu}(q) =
\mathrm{schillingMultitableauPoly}\,L\,M$. -/
theorem modifiedQSupernomial_pairContent_symm_eq_schillingMultitableauPoly {d r : ℕ}
    (μ : d.Partition) {M : ℕ} (hM : M ≤ d) {L : Fin r → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) = μ.parts) :
    modifiedQSupernomial (pairContent M (d - M)) μ = schillingMultitableauPoly L M := by
  rw [modifiedQSupernomial_pairContent_comm]
  exact modifiedQSupernomial_pairContent_eq_schillingMultitableauPoly μ hM hL

/-- Coinversion expansion $S_{(M, d - M), \mu}(q) =
\sum_{u \le L,\, \sum u_p = M} q^{\mathrm{coinv}(u)}$. -/
theorem qSupernomial_pairContent_eq_sum_coinv {d r : ℕ} (μ : d.Partition) {M : ℕ}
    (hM : M ≤ d) {L : Fin r → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) = μ.parts) :
    qSupernomial (pairContent M (d - M)) μ =
      ∑ u ∈ schillingCountFinset L M, Polynomial.X ^ schillingCoinv L u := by
  have hY : (YoungDiagram.ofPartition μ).rowWeight = schillingRowWeight L := by
    rw [rowWeight_eq_sum_min_rowLen, ← schillingRowWeight_def]
    exact schillingRowWeight_eq_of_filter_ne_zero_eq ((rowLen_filter_eq_parts μ).trans hL.symm)
  ext k
  rw [coeff_qSupernomial,
    modifiedQSupernomial_pairContent_symm_eq_schillingMultitableauPoly μ hM hL,
    schillingMultitableauPoly_eq_sum_schillingCountFinset, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]; rw [hY]
  by_cases hk : k ≤ schillingRowWeight L
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hadd := schillingInv_add_schillingCoinv (mem_schillingCountFinset.mp hu).1
    by_cases hke : k = schillingCoinv L u
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hke h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hke),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hke)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]; symm
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hadd := schillingInv_add_schillingCoinv (mem_schillingCountFinset.mp hu).1
    exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Nonnegativity of every coefficient of $S_{(M, d - M), \mu}(q)$ for $M \le d$. -/
theorem coeff_qSupernomial_pairContent_nonneg {d : ℕ} (μ : d.Partition) {M : ℕ} (hM : M ≤ d)
    (k : ℕ) : 0 ≤ (qSupernomial (pairContent M (d - M)) μ).coeff k := by
  rw [qSupernomial_pairContent_eq_sum_coinv μ hM (rowLen_filter_eq_parts μ),
    Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num

/-! ### Concrete order-vs-inversion benchmark and row-order invariance witness -/

/-- Co-permuting both `L = ![1, 2]` and `u = ![0, 1]` by `swap 0 1` changes `schillingInv` from
`1` to `0`, demonstrating why `schillingAdjSwap` (which fixes `(0, 1)`) is required. -/
theorem schillingInv_swap_counterexample :
    schillingInv ![1, 2] ![0, 1] = 1 ∧ schillingInv ![2, 1] ![1, 0] = 0 := by
  constructor <;>
    (rw [schillingInv_def, Fin.sum_univ_two]; simp [Fin.sum_univ_two, schillingPairInv_def])

/-- Concrete row-order invariance witness: both `![1, 2]` and `![2, 1]` evaluate to `1 + X` at
weight `M = 1`. -/
theorem schillingMultitableauPoly_perm_witness :
    schillingMultitableauPoly ![1, 2] 1 = 1 + Polynomial.X ∧
      schillingMultitableauPoly ![2, 1] 1 = 1 + Polynomial.X := by
  have h1 : schillingMultitableauPoly ![1, 2] 1 = 1 + Polynomial.X := by
    rw [schillingMultitableauPoly_eq_sum_schillingCountFinset]
    have hset : schillingCountFinset ![1, 2] 1 = {![1, 0], ![0, 1]} := by
      ext u
      simp only [mem_schillingCountFinset, Fin.forall_fin_two, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h0, h1⟩, hsum⟩
        have hu : u = ![u 0, u 1] := funext fun i ↦ by fin_cases i <;> rfl
        rw [hu]
        rcases (show u 0 = 1 ∧ u 1 = 0 ∨ u 0 = 0 ∧ u 1 = 1 by omega) with
          ⟨h0', h1'⟩ | ⟨h0', h1'⟩ <;> simp [h0', h1']
      · rintro (rfl | rfl) <;> simp
    rw [hset, Finset.sum_insert (by simp), Finset.sum_singleton]
    have hi0 : schillingInv ![1, 2] ![1, 0] = 0 := by
      rw [schillingInv_def, Fin.sum_univ_two]; simp [Fin.sum_univ_two, schillingPairInv_def]
    rw [hi0, schillingInv_swap_counterexample.1]; ring
  have hperm : (![1, 2] : Fin 2 → ℕ) ∘ Equiv.swap 0 1 = ![2, 1] := by
    funext i; fin_cases i <;> rfl
  refine ⟨h1, ?_⟩
  rw [← hperm, schillingMultitableauPoly_comp_perm, h1]

end SymmetricFunction
