module

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Projective Reed–Muller Codes and Reduced Homogeneous Monomial Bases

This module develops $q$-ary projective Reed–Muller codes $C_{n,k}^q = \mathrm{RM}_q^P(k, n)$ over
finite fields $F$ ($q = \lvert F\rvert$), following Lachaud (1988, 1990) and S{\o}rensen (1991):

1. **Canonical projective affine representatives and cell decomposition**
   (`ProjectiveReedMuller.stdRep`, `ProjectiveReedMuller.projCellEquiv`): every point
   $P \in \mathbb{P}^n(F)$ has a unique nonzero homogeneous representative $\mathrm{rep}(P) \in
   F^{n+1} \setminus \{0\}$ whose leftmost nonzero coordinate equals $1$. Grouping by the index
   $i \in \{0, \dots, n\}$ of this leftmost nonzero coordinate partitions $\mathbb{P}^n(F)$ into
   $n + 1$ affine cells $F^{n-i}$ of cardinalities $q^n, q^{n-1}, \dots, 1$, yielding
   $\lvert \mathbb{P}^n(F)\rvert = \sum_{i=0}^n q^i$ and a cell-by-cell factorization for sums of
   monomial evaluations.
2. **Projective Reed–Muller codes and reduced homogeneous bases**
   (`ProjectiveReedMuller.evalMap`, `ProjectiveReedMuller.code`,
   `ProjectiveReedMuller.reducedHomExponents`, `ProjectiveReedMuller.reducedBasis`): evaluating
   homogeneous polynomials of degree $k$ at $\mathrm{rep}(P)$ defines the linear code
   $C_{n,k}^q \le F^{\mathbb{P}^n(F)}$. For $k = 0$, $C_{n,0}^q = \mathrm{span}_F\{\mathbf{1}\}$
   has dimension $1$; for $k \ge 1$, the reduced homogeneous exponent tuples
   $\mathcal{E}_{n,k}^q = \{b \in \{0, \dots, q-1\}^{n+1} : 0 < \sum_j b_j \le k,\ \sum_j b_j
   \equiv k \pmod{q-1}\}$ index an explicit $F$-basis of $C_{n,k}^q$, giving
   $\dim_F C_{n,k}^q = \lvert \mathcal{E}_{n,k}^q\rvert$ (in particular $\binom{n+k}{k}$ when
   $k < q$) and strict dimension monotonicity $\dim_F C_{n,k}^q < \dim_F C_{n,k+1}^q$ for
   $1 \le k < n(q - 1)$.

## Main declarations

* `ProjectiveReedMuller.stdRep`, `ProjectiveReedMuller.stdRep_mk`,
  `ProjectiveReedMuller.mk_stdRep`, `ProjectiveReedMuller.stdRep_ne_zero`,
  `ProjectiveReedMuller.cellVec`, `ProjectiveReedMuller.projCellEquiv`,
  `ProjectiveReedMuller.card_projectivization_fin`,
  `ProjectiveReedMuller.card_projectivization_fin_eq_geom_sum`,
  `ProjectiveReedMuller.card_F_sub_one_mul_card_projectivization`,
  `ProjectiveReedMuller.sum_projectivization_eq`,
  `ProjectiveReedMuller.sum_monomial_stdRep_eq`: canonical affine representatives and projective
  cell decomposition.
* `ProjectiveReedMuller.evalMap`, `ProjectiveReedMuller.code`,
  `ProjectiveReedMuller.mem_code_iff`, `ProjectiveReedMuller.eval_mem_code_of_isHomogeneous`,
  `ProjectiveReedMuller.code_zero`, `ProjectiveReedMuller.finrank_code_zero`:
  projective Reed–Muller evaluation map and linear code.
* `ProjectiveReedMuller.reducedHomExponents`, `ProjectiveReedMuller.mem_reducedHomExponents_iff`,
  `ProjectiveReedMuller.projMonomialFun`, `ProjectiveReedMuller.reducedBasis`,
  `ProjectiveReedMuller.reducedBasis_apply`,
  `ProjectiveReedMuller.finrank_code_eq_card_reducedHomExponents`,
  `ProjectiveReedMuller.finrank_code_of_lt_card`, `ProjectiveReedMuller.finrank_code_lt_succ`:
  reduced homogeneous exponent tuples, monomial basis, and dimension formulas.

## References

* Nathan Kaplan, Jon-Lark Kim, *Hulls of Projective Reed-Muller Codes*, arXiv:2406.04757 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MvPolynomial Submodule
open scoped BigOperators

namespace ProjectiveReedMuller

/-! ### 1. Canonical affine representatives and cell decomposition of $\mathbb{P}^n(F)$ -/

section StdRep

variable {F : Type*} [Field F] {n : ℕ}

private def nonzeroSupport [DecidableEq F] (v : Fin (n + 1) → F) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j ↦ v j ≠ 0

private theorem nonzeroSupport_nonempty [DecidableEq F] {v : Fin (n + 1) → F} (hv : v ≠ 0) :
    (nonzeroSupport v).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hv
  ext j
  have hj : j ∉ nonzeroSupport v := by simp [h]
  simpa [nonzeroSupport] using hj

private def firstNonzeroIdx [DecidableEq F] (v : Fin (n + 1) → F) (hv : v ≠ 0) : Fin (n + 1) :=
  (nonzeroSupport v).min' (nonzeroSupport_nonempty hv)

private theorem firstNonzeroIdx_apply_ne_zero [DecidableEq F] {v : Fin (n + 1) → F} (hv : v ≠ 0) :
    v (firstNonzeroIdx v hv) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem (nonzeroSupport v) (nonzeroSupport_nonempty hv))).2

private theorem eq_zero_of_lt_firstNonzeroIdx [DecidableEq F] {v : Fin (n + 1) → F} (hv : v ≠ 0)
    {j : Fin (n + 1)} (hj : j < firstNonzeroIdx v hv) : v j = 0 := by
  by_contra hne
  have hmem : j ∈ nonzeroSupport v := by simp [nonzeroSupport, hne]
  exact not_lt_of_ge (Finset.min'_le _ _ hmem) hj

private theorem firstNonzeroIdx_smul [DecidableEq F] {v : Fin (n + 1) → F} (hv : v ≠ 0) (c : Fˣ) :
    firstNonzeroIdx (c • v) (smul_ne_zero c.ne_zero hv) = firstNonzeroIdx v hv := by
  have hsupp : nonzeroSupport (c • v) = nonzeroSupport v := by
    ext j
    simp [nonzeroSupport, Units.smul_def, smul_eq_mul, c.ne_zero]
  simp only [firstNonzeroIdx, hsupp]

private theorem normalizeFirstOne_smul [DecidableEq F] {v : Fin (n + 1) → F} (hv : v ≠ 0) (c : Fˣ) :
    ((c • v) (firstNonzeroIdx (c • v) (smul_ne_zero c.ne_zero hv)))⁻¹ • (c • v) =
      (v (firstNonzeroIdx v hv))⁻¹ • v := by
  ext j
  have hidx := firstNonzeroIdx_smul hv c
  rw [hidx]
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ c.ne_zero, one_mul]

/-- The canonical affine representative of a projective point
`P : Projectivization F (Fin (n + 1) → F)`, obtained by scaling any nonzero representative so
that its leftmost nonzero coordinate equals `1`. -/
def stdRep [DecidableEq F] (P : Projectivization F (Fin (n + 1) → F)) : Fin (n + 1) → F :=
  Projectivization.lift
    (fun v : {v : Fin (n + 1) → F // v ≠ 0} ↦ (v.val (firstNonzeroIdx v.val v.property))⁻¹ • v.val)
    (fun v w a ha ↦ by
      have hvw : a • w.val = v.val := ha.symm
      have ha0 : a ≠ 0 := by
        intro h0
        apply v.property
        rw [← hvw, h0, zero_smul]
      let c : Fˣ := Units.mk0 a ha0
      have hcw : c • w.val = v.val := hvw
      rcases v with ⟨v, hv⟩
      dsimp only at hcw
      subst hcw
      exact normalizeFirstOne_smul w.property c) P

private theorem stdRep_mk_private [DecidableEq F] (v : Fin (n + 1) → F) (hv : v ≠ 0) :
    stdRep (Projectivization.mk F v hv) = (v (firstNonzeroIdx v hv))⁻¹ • v :=
  rfl

private theorem firstNonzeroIdx_congr [DecidableEq F] {v w : Fin (n + 1) → F}
    (hv : v ≠ 0) (hw : w ≠ 0) (h : v = w) :
    firstNonzeroIdx v hv = firstNonzeroIdx w hw := by
  subst h
  rfl

/-- `stdRep P` is always nonzero. -/
theorem stdRep_ne_zero [DecidableEq F] (P : Projectivization F (Fin (n + 1) → F)) :
    stdRep P ≠ 0 := by
  induction P using Projectivization.ind with
  | h v hv =>
    rw [stdRep_mk_private]
    exact smul_ne_zero (inv_ne_zero (firstNonzeroIdx_apply_ne_zero hv)) hv

/-- `stdRep P` represents the projective point `P`. -/
@[simp]
theorem mk_stdRep [DecidableEq F] (P : Projectivization F (Fin (n + 1) → F)) :
    Projectivization.mk F (stdRep P) (stdRep_ne_zero P) = P := by
  induction P using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(v (firstNonzeroIdx v hv))⁻¹, ?_⟩
    exact (stdRep_mk_private v hv).symm

/-- If `v` has leftmost nonzero coordinate at `i` equal to `1`, then `stdRep [v] = v`. -/
theorem stdRep_mk_eq_of_first_one [DecidableEq F] {v : Fin (n + 1) → F} (hv : v ≠ 0)
    (i : Fin (n + 1)) (hzero : ∀ j < i, v j = 0) (hone : v i = 1) :
    stdRep (Projectivization.mk F v hv) = v := by
  have hidx : firstNonzeroIdx v hv = i := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by simp [nonzeroSupport, hone])
    · by_contra hlt
      push Not at hlt
      exact firstNonzeroIdx_apply_ne_zero hv (hzero _ hlt)
  rw [stdRep_mk_private, hidx, hone, inv_one, one_smul]

/-- The affine cell representative `(0, ..., 0, 1, α₀, ..., α_{n-i-1})` with `1` in position `i`. -/
def cellVec (i : Fin (n + 1)) (α : Fin (n - i) → F) : Fin (n + 1) → F :=
  fun j ↦ if h1 : j < i then 0 else if h2 : j = i then 1 else α ⟨j - (i + 1), by omega⟩

@[simp]
theorem cellVec_of_lt {i j : Fin (n + 1)} (α : Fin (n - i) → F) (hj : j < i) :
    cellVec i α j = 0 := by
  simp [cellVec, hj]

@[simp]
theorem cellVec_self (i : Fin (n + 1)) (α : Fin (n - i) → F) :
    cellVec i α i = 1 := by
  simp [cellVec]

@[simp]
theorem cellVec_of_gt {i : Fin (n + 1)} (α : Fin (n - i) → F) (t : Fin (n - i)) :
    cellVec i α ⟨i + 1 + t, by omega⟩ = α t := by
  have h1 : ¬ ((⟨i + 1 + t, by omega⟩ : Fin (n + 1)) < i) := by simp [Fin.lt_def]; omega
  have h2 : ¬ ((⟨i + 1 + t, by omega⟩ : Fin (n + 1)) = i) := by simp [Fin.ext_iff]; omega
  simp only [cellVec, h1, ↓reduceDIte, h2]
  congr 1
  ext
  simp

/-- Every cell vector `cellVec i α` is nonzero. -/
theorem cellVec_ne_zero (i : Fin (n + 1)) (α : Fin (n - i) → F) :
    cellVec i α ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

/-- `stdRep` recovers `cellVec i α` on the projective point `[cellVec i α]`. -/
@[simp]
theorem stdRep_mk_cellVec [DecidableEq F] (i : Fin (n + 1)) (α : Fin (n - i) → F) :
    stdRep (Projectivization.mk F (cellVec i α) (cellVec_ne_zero i α)) = cellVec i α :=
  stdRep_mk_eq_of_first_one (cellVec_ne_zero i α) i
    (fun _ hj ↦ cellVec_of_lt α hj) (cellVec_self i α)

end StdRep

/-- Canonical cell decomposition `⨆ i : Fin (n + 1), (Fin (n - i) → F) ≃ ℙ^n(F)`. -/
def projCellEquiv (F : Type*) [Field F] [DecidableEq F] (n : ℕ) :
    (Σ i : Fin (n + 1), (Fin (n - i) → F)) ≃ Projectivization F (Fin (n + 1) → F) where
  toFun p := Projectivization.mk F (cellVec p.1 p.2) (cellVec_ne_zero p.1 p.2)
  invFun P :=
    let i := firstNonzeroIdx (stdRep P) (stdRep_ne_zero P)
    ⟨i, fun t ↦ stdRep P ⟨i + 1 + t, by omega⟩⟩
  left_inv := by
    rintro ⟨i, α⟩
    dsimp only
    have hk : firstNonzeroIdx (stdRep (Projectivization.mk F (cellVec i α) (cellVec_ne_zero i α)))
        (stdRep_ne_zero _) = i := by
      rw [firstNonzeroIdx_congr (stdRep_ne_zero _) (cellVec_ne_zero i α) (stdRep_mk_cellVec i α)]
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp [nonzeroSupport])
      · by_contra hlt
        push Not at hlt
        exact firstNonzeroIdx_apply_ne_zero (cellVec_ne_zero i α) (cellVec_of_lt α hlt)
    rcases hp :
      (⟨firstNonzeroIdx (stdRep (Projectivization.mk F (cellVec i α) (cellVec_ne_zero i α)))
        (stdRep_ne_zero _),
        fun t ↦ stdRep (Projectivization.mk F (cellVec i α) (cellVec_ne_zero i α))
          ⟨(firstNonzeroIdx (stdRep (Projectivization.mk F (cellVec i α) (cellVec_ne_zero i α)))
            (stdRep_ne_zero _) : ℕ) + 1 + (t : ℕ), by omega⟩⟩ :
        Σ k : Fin (n + 1), Fin (n - k) → F) with ⟨k, β⟩
    have h1 := Sigma.mk.inj hp
    have hk' : k = i := h1.1.symm.trans hk
    subst hk'
    congr 1
    apply eq_of_heq
    refine h1.2.symm.trans (Function.hfunext (by rw [hk]) fun t₁ t₂ ht ↦ ?_)
    have hm : n - ↑(firstNonzeroIdx (stdRep (Projectivization.mk F (cellVec k α)
        (cellVec_ne_zero k α))) (stdRep_ne_zero _)) = n - ↑k := by rw [hk]
    have ht' : (t₁ : ℕ) = (t₂ : ℕ) := by
      generalize n - ↑(firstNonzeroIdx (stdRep (Projectivization.mk F (cellVec k α)
        (cellVec_ne_zero k α))) (stdRep_ne_zero _)) = l₁ at t₁ ht hm
      generalize n - ↑k = l₂ at t₂ ht hm
      subst hm
      cases ht
      rfl
    have hval : stdRep (Projectivization.mk F (cellVec k α) (cellVec_ne_zero k α))
        ⟨↑(firstNonzeroIdx (stdRep (Projectivization.mk F (cellVec k α) (cellVec_ne_zero k α)))
          (stdRep_ne_zero _)) + 1 + ↑t₁, by omega⟩ =
        cellVec k α ⟨↑k + 1 + ↑t₂, by omega⟩ := by
      have hk_val : (firstNonzeroIdx (stdRep (Projectivization.mk F (cellVec k α)
          (cellVec_ne_zero k α))) (stdRep_ne_zero _) : ℕ) = (k : ℕ) := congrArg Fin.val hk
      rw [congrFun (stdRep_mk_cellVec k α) _]
      congr 1; ext; dsimp; omega
    rw [hval, cellVec_of_gt]
  right_inv P := by
    induction P using Projectivization.ind with
    | h v hv =>
      dsimp only
      conv_rhs => rw [← mk_stdRep (Projectivization.mk F v hv)]
      congr 1
      ext j
      have hi_eq : firstNonzeroIdx (stdRep (Projectivization.mk F v hv)) (stdRep_ne_zero _) =
          firstNonzeroIdx v hv := by
        rw [firstNonzeroIdx_congr (stdRep_ne_zero _)
          (smul_ne_zero (inv_ne_zero (firstNonzeroIdx_apply_ne_zero hv)) hv)
          (stdRep_mk_private v hv)]
        exact firstNonzeroIdx_smul hv (Units.mk0 _ (inv_ne_zero (firstNonzeroIdx_apply_ne_zero hv)))
      set i := firstNonzeroIdx (stdRep (Projectivization.mk F v hv)) (stdRep_ne_zero _)
      by_cases h1 : j < i
      · have hj0 := eq_zero_of_lt_firstNonzeroIdx (stdRep_ne_zero _) h1
        rw [cellVec_of_lt _ h1, hj0]
      · by_cases h2 : j = i
        · subst h2
          rw [cellVec_self, hi_eq, stdRep_mk_private, Pi.smul_apply, smul_eq_mul,
            inv_mul_cancel₀ (firstNonzeroIdx_apply_ne_zero hv)]
        · have hgt : i < j := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
          have hfin : (⟨(i : ℕ) + 1 + ((j : ℕ) - ((i : ℕ) + 1)), by omega⟩ : Fin (n + 1)) = j := by
            ext; dsimp; omega
          have hval := cellVec_of_gt
            (fun t : Fin (n - i) ↦ stdRep (Projectivization.mk F v hv) ⟨i + 1 + t, by omega⟩)
            ⟨(j : ℕ) - ((i : ℕ) + 1), by omega⟩
          rw [hfin] at hval
          exact hval

/-- Number of points in `ℙ^n(F)` as `∑ i : Fin (n + 1), |F|^(n - i)`. -/
theorem card_projectivization_fin (F : Type*) [Field F] [Fintype F] (n : ℕ)
    [Fintype (Projectivization F (Fin (n + 1) → F))] :
    Fintype.card (Projectivization F (Fin (n + 1) → F)) =
      ∑ i : Fin (n + 1), Fintype.card F ^ (n - i) := by
  classical
  rw [Fintype.card_congr (projCellEquiv F n).symm, Fintype.card_sigma]
  simp

/-- Number of points in `ℙ^n(F)` as the geometric sum `∑ i ∈ Finset.range (n + 1), |F|^i`. -/
theorem card_projectivization_fin_eq_geom_sum
    (F : Type*) [Field F] [Fintype F] (n : ℕ)
    [Fintype (Projectivization F (Fin (n + 1) → F))] :
    Fintype.card (Projectivization F (Fin (n + 1) → F)) =
      ∑ i ∈ Finset.range (n + 1), Fintype.card F ^ i := by
  rw [card_projectivization_fin, Fin.sum_univ_eq_sum_range (fun i ↦ Fintype.card F ^ (n - i))]
  rw [← Finset.sum_range_reflect (fun i ↦ Fintype.card F ^ i) (n + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1

/-- Geometric identity `(q - 1) * |ℙ^n(F)| = q^(n + 1) - 1`. -/
theorem card_F_sub_one_mul_card_projectivization
    (F : Type*) [Field F] [Fintype F] (n : ℕ)
    [Fintype (Projectivization F (Fin (n + 1) → F))] :
    (Fintype.card F - 1) * Fintype.card (Projectivization F (Fin (n + 1) → F)) =
      Fintype.card F ^ (n + 1) - 1 := by
  rw [card_projectivization_fin_eq_geom_sum]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  zify [hq, Nat.one_le_pow (n + 1) (Fintype.card F) Fintype.card_pos]
  rw [mul_comm]
  exact geom_sum_mul (Fintype.card F : ℤ) (n + 1)

section CellSums

variable {F : Type*} [Field F]

/-- Cell decomposition of any sum over `P : Projectivization F (Fin (n + 1) → F)`. -/
theorem sum_projectivization_eq {M : Type*} [AddCommMonoid M] [Fintype F] [DecidableEq F] {n : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))]
    (φ : (Fin (n + 1) → F) → M) :
    ∑ P : Projectivization F (Fin (n + 1) → F), φ (stdRep P) =
      ∑ i : Fin (n + 1), ∑ α : Fin (n - i) → F, φ (cellVec i α) := by
  rw [← Equiv.sum_comp (projCellEquiv F n) (fun P ↦ φ (stdRep P)), Fintype.sum_sigma]
  simp [projCellEquiv]

/-- Exact factorization of the sum of a monomial `∏ j, stdRep P j ^ e j` over `ℙ^n(F)`. -/
theorem sum_monomial_stdRep_eq [Fintype F] [DecidableEq F] {n : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))] (e : Fin (n + 1) → ℕ) :
    ∑ P : Projectivization F (Fin (n + 1) → F), (∏ j : Fin (n + 1), stdRep P j ^ e j) =
      ∑ i : Fin (n + 1),
        (∏ j ∈ Finset.univ.filter (· < i), (0 : F) ^ e j) *
          ∏ t : Fin (n - i), (∑ α : F, α ^ e ⟨i + 1 + t, by omega⟩) := by
  rw [sum_projectivization_eq (φ := fun v ↦ ∏ j : Fin (n + 1), v j ^ e j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcell : ∀ α : Fin (n - i) → F,
      (∏ j : Fin (n + 1), cellVec i α j ^ e j) =
        (∏ j ∈ Finset.univ.filter (· < i), (0 : F) ^ e j) *
          ∏ t : Fin (n - i), α t ^ e ⟨i + 1 + t, by omega⟩ := by
    intro α
    have hsplit : (Finset.univ : Finset (Fin (n + 1))) =
        (Finset.univ.filter (· < i)) ∪ ({i} ∪ Finset.univ.filter (i < ·)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        Finset.mem_singleton, true_iff]
      omega
    have hdisj1 : Disjoint (Finset.univ.filter (· < i)) ({i} ∪ Finset.univ.filter (i < ·)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hj1 hj2
      omega
    have hdisj2 : Disjoint ({i} : Finset (Fin (n + 1))) (Finset.univ.filter (i < ·)) := by simp
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_singleton,
      cellVec_self, one_pow, one_mul]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [cellVec_of_lt α (Finset.mem_filter.mp hj).2]
    · refine Finset.prod_bij
        (fun (j : Fin (n + 1)) (hj : j ∈ Finset.univ.filter (i < ·)) ↦
          (⟨(j : ℕ) - ((i : ℕ) + 1), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
            omega⟩ : Fin (n - i)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 : i < j₁ := (Finset.mem_filter.mp hj₁).2
          have h2 : i < j₂ := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val h
          dsimp at hv
          ext; omega)
        (fun t _ ↦ ⟨⟨(i : ℕ) + 1 + (t : ℕ), by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def]; omega⟩,
          by ext; dsimp; omega⟩)
        (fun j hj ↦ by
          have hgt : i < j := (Finset.mem_filter.mp hj).2
          have hfin : (⟨(i : ℕ) + 1 + ((j : ℕ) - ((i : ℕ) + 1)), by omega⟩ : Fin (n + 1)) = j := by
            ext; dsimp; omega
          nth_rw 1 [← hfin]
          rw [cellVec_of_gt α ⟨(j : ℕ) - ((i : ℕ) + 1), by omega⟩]
          congr 2
          exact hfin.symm)
  simp_rw [hcell, ← Finset.mul_sum]
  congr 1
  exact (Fintype.prod_sum _).symm

end CellSums

/-! ### 2. Projective Reed–Muller evaluation map and code -/

section CodeDef

variable (F : Type*) [Field F] [DecidableEq F]

/-- The $F$-linear evaluation map from homogeneous polynomials of degree $k$ in $n + 1$ variables
to functions on $\mathbb{P}^n(F)$ via `stdRep`. -/
def evalMap (n k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F k →ₗ[F]
      (Projectivization F (Fin (n + 1) → F) → F) where
  toFun f P := MvPolynomial.eval (stdRep P) f.val
  map_add' f g := by ext P; simp
  map_smul' c f := by ext P; simp

/-- The **projective Reed–Muller code** $C_{n,k}^q = \mathrm{RM}_q^P(k, n)$ of order $k$ in
projective dimension $n$ over a finite field $F$. -/
def code (n k : ℕ) : TauCeti.LinearCode F (Projectivization F (Fin (n + 1) → F)) :=
  LinearMap.range (evalMap F n k)

/-- A codeword `c` lies in `code F n k` if and only if it is the evaluation of a homogeneous
polynomial of degree `k`. -/
theorem mem_code_iff {n k : ℕ} {c : Projectivization F (Fin (n + 1) → F) → F} :
    c ∈ code F n k ↔ ∃ f : MvPolynomial (Fin (n + 1)) F,
      f.IsHomogeneous k ∧ (fun P ↦ MvPolynomial.eval (stdRep P) f) = c := by
  simp only [code, LinearMap.mem_range, evalMap, LinearMap.coe_mk, AddHom.coe_mk,
    Subtype.exists, MvPolynomial.mem_homogeneousSubmodule]
  exact ⟨fun ⟨f, hf, h⟩ ↦ ⟨f, hf, h⟩, fun ⟨f, hf, h⟩ ↦ ⟨f, hf, h⟩⟩

/-- Evaluation of any homogeneous polynomial of degree `k` belongs to `code F n k`. -/
theorem eval_mem_code_of_isHomogeneous {n k : ℕ} {f : MvPolynomial (Fin (n + 1)) F}
    (hf : f.IsHomogeneous k) :
    (fun P ↦ MvPolynomial.eval (stdRep P) f) ∈ code F n k :=
  (mem_code_iff F).mpr ⟨f, hf, rfl⟩

/-- At order `k = 0`, `code F n 0 = Submodule.span F {1}`. -/
theorem code_zero (n : ℕ) :
    code F n 0 = Submodule.span F ({1} : Set (Projectivization F (Fin (n + 1) → F) → F)) := by
  apply le_antisymm
  · intro c hc
    obtain ⟨f, hf, rfl⟩ := (mem_code_iff F).mp hc
    have hfC : f = MvPolynomial.C (f.coeff 0) := by
      ext d
      rw [MvPolynomial.coeff_C]
      split_ifs with hd0
      · subst hd0; rfl
      · by_contra hne
        have hd_deg := hf hne
        apply hd0
        ext j
        by_contra hj
        have hj' : d j ≠ 0 := hj
        have hpos : 0 < ∑ x ∈ d.support, d x :=
          Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨j, Finsupp.mem_support_iff.mpr hj', Nat.pos_of_ne_zero hj'⟩
        change ∑ x ∈ d.support, d x • (1 : ℕ) = 0 at hd_deg
        simp only [smul_eq_mul, mul_one] at hd_deg
        omega
    have hev : (fun P ↦ MvPolynomial.eval (stdRep P) f) =
        f.coeff 0 • (1 : Projectivization F (Fin (n + 1) → F) → F) := by
      ext P; rw [hfC]; simp
    rw [hev]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    have hev1 : (fun P : Projectivization F (Fin (n + 1) → F) ↦
        MvPolynomial.eval (stdRep P) (1 : MvPolynomial (Fin (n + 1)) F)) = 1 := by
      ext P; simp
    rw [← hev1]
    exact eval_mem_code_of_isHomogeneous F (MvPolynomial.isHomogeneous_one _ _)

/-- At order `k = 0`, `code F n 0` has dimension `1`. -/
theorem finrank_code_zero (n : ℕ) :
    Module.finrank F (code F n 0) = 1 := by
  rw [code_zero]
  refine finrank_span_singleton ?_
  intro h
  have := congrFun h (Projectivization.mk F (cellVec 0 0) (cellVec_ne_zero 0 0))
  simp at this

end CodeDef

/-! ### 3. Reduced homogeneous exponent tuples, monomial basis, and dimension -/

section ReducedBasis

/-- The finite set $\mathcal{E}_{n,k}^q$ of $q$-reduced exponent tuples
$b \in \{0, \dots, q-1\}^{n+1}$ with $0 < \sum_j b_j \le k$ and
$\sum_j b_j \equiv k \pmod{q - 1}$. -/
def reducedHomExponents (q n k : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (TauCeti.reducedExponents q (n + 1)).filter fun b ↦
    0 < ∑ j, b j ∧ ∑ j, b j ≤ k ∧ (∑ j, b j) % (q - 1) = k % (q - 1)

/-- Membership characterization for `ProjectiveReedMuller.reducedHomExponents`. -/
@[simp, grind =]
theorem mem_reducedHomExponents_iff {q n k : ℕ} {b : Fin (n + 1) → ℕ} :
    b ∈ reducedHomExponents q n k ↔
      (∀ j, b j < q) ∧ 0 < ∑ j, b j ∧ ∑ j, b j ≤ k ∧ (∑ j, b j) % (q - 1) = k % (q - 1) := by
  simp [reducedHomExponents]

/-- Coordinatewise reduction of an exponent `a ∈ ℕ` into `{0, ..., q - 1}` preserving
`x^a = x^(reduceNatExp q a)` over `𝔽_q`. -/
def reduceNatExp (q a : ℕ) : ℕ :=
  if a = 0 then 0 else (a - 1) % (q - 1) + 1

theorem reduceNatExp_zero (q : ℕ) : reduceNatExp q 0 = 0 := by simp [reduceNatExp]

theorem reduceNatExp_pos {q a : ℕ} (ha : 0 < a) : 0 < reduceNatExp q a := by
  simp [reduceNatExp, ha.ne']

theorem reduceNatExp_lt {q : ℕ} (hq : 2 ≤ q) (a : ℕ) : reduceNatExp q a < q := by
  by_cases ha : a = 0
  · simp [reduceNatExp, ha]; omega
  · simp only [reduceNatExp, ha, ↓reduceIte]
    have := Nat.mod_lt (a - 1) (by omega : 0 < q - 1)
    omega

theorem reduceNatExp_le (q a : ℕ) : reduceNatExp q a ≤ a := by
  by_cases ha : a = 0
  · simp [reduceNatExp, ha]
  · simp only [reduceNatExp, ha, ↓reduceIte]
    have := Nat.mod_le (a - 1) (q - 1)
    omega

theorem reduceNatExp_modEq {q : ℕ} (a : ℕ) :
    reduceNatExp q a ≡ a [MOD q - 1] := by
  by_cases ha : a = 0
  · simp [reduceNatExp, ha]; rfl
  · simp only [reduceNatExp, ha, ↓reduceIte, Nat.ModEq]
    have h1 : (a - 1) % (q - 1) + 1 ≡ (a - 1) + 1 [MOD q - 1] :=
      Nat.ModEq.add_right 1 (Nat.mod_modEq (a - 1) (q - 1))
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha)] at h1

theorem pow_reduceNatExp {F : Type*} [Field F] [Fintype F] (x : F) (a : ℕ) :
    x ^ reduceNatExp (Fintype.card F) a = x ^ a := by
  by_cases ha : a = 0
  · simp [reduceNatExp, ha]
  · by_cases hx : x = 0
    · simp [hx, ha, (reduceNatExp_pos (q := Fintype.card F) (Nat.pos_of_ne_zero ha)).ne']
    · have hmod := reduceNatExp_modEq (q := Fintype.card F) a
      have hle := reduceNatExp_le (Fintype.card F) a
      obtain ⟨m, hm⟩ : (Fintype.card F - 1) ∣ (a - reduceNatExp (Fintype.card F) a) :=
        (Nat.modEq_iff_dvd' hle).mp hmod
      have ha_eq : a = reduceNatExp (Fintype.card F) a + (Fintype.card F - 1) * m := by omega
      conv_rhs => rw [ha_eq]
      rw [pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow, mul_one]

/-- Finite-field character sum $\sum_{\alpha \in F} \alpha^r$: equals `-1` if `r > 0` and
`(|F| - 1) ∣ r`, and `0` otherwise. -/
theorem sum_pow_field_eq_ite {F : Type*} [Field F] [Fintype F] (r : ℕ) :
    (∑ α : F, α ^ r) = if 0 < r ∧ (Fintype.card F - 1) ∣ r then (-1 : F) else 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hred_sum : (∑ α : F, α ^ r) = ∑ α : F, α ^ reduceNatExp (Fintype.card F) r :=
    Finset.sum_congr rfl fun α _ ↦ (pow_reduceNatExp α r).symm
  rw [hred_sum]
  split_ifs with hr
  · obtain ⟨hr_pos, hdvd⟩ := hr
    have hred_eq : reduceNatExp (Fintype.card F) r = Fintype.card F - 1 := by
      have hlt := reduceNatExp_lt hq r
      have hpos := reduceNatExp_pos (q := Fintype.card F) hr_pos
      have hmod := reduceNatExp_modEq (q := Fintype.card F) r
      have hdvd' : (Fintype.card F - 1) ∣ reduceNatExp (Fintype.card F) r :=
        Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd))
      obtain ⟨c, hc⟩ := hdvd'
      have hc_pos : 0 < c := by
        by_contra hc0
        have : c = 0 := by omega
        subst this; simp at hc; omega
      have hc_lt : c < 2 := by
        by_contra hc2
        have : 2 * (Fintype.card F - 1) ≤ (Fintype.card F - 1) * c := by nlinarith
        omega
      have : c = 1 := by omega
      subst this; omega
    rw [hred_eq]
    classical
    have hsplit : (∑ α : F, α ^ (Fintype.card F - 1)) =
        (0 : F) ^ (Fintype.card F - 1) +
          ∑ α ∈ Finset.univ.erase (0 : F), α ^ (Fintype.card F - 1) :=
      (Finset.add_sum_erase Finset.univ (fun α : F ↦ α ^ (Fintype.card F - 1))
        (Finset.mem_univ (0 : F))).symm
    rw [hsplit, zero_pow (by omega), zero_add]
    have hones : ∑ α ∈ Finset.univ.erase (0 : F), α ^ (Fintype.card F - 1) =
        ∑ _α ∈ Finset.univ.erase (0 : F), (1 : F) :=
      Finset.sum_congr rfl fun α hα ↦
        FiniteField.pow_card_sub_one_eq_one α (Finset.mem_erase.mp hα).1
    have hcard_zero : (Fintype.card F : F) = 0 := Nat.cast_card_eq_zero F
    rw [hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega),
      hcard_zero]
    simp
  · have hlt : reduceNatExp (Fintype.card F) r < Fintype.card F - 1 := by
      have hlt_q := reduceNatExp_lt hq r
      by_contra hge
      have heq : reduceNatExp (Fintype.card F) r = Fintype.card F - 1 := by omega
      apply hr
      refine ⟨?_, ?_⟩
      · by_contra hr0
        have : r = 0 := by omega
        subst this; simp [reduceNatExp] at heq; omega
      · have hmod := reduceNatExp_modEq (q := Fintype.card F) r
        rw [heq] at hmod
        exact Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans hmod.symm (Nat.mod_self _))
    exact FiniteField.sum_pow_lt_card_sub_one (K := F) (reduceNatExp (Fintype.card F) r) hlt

/-- Tuplewise exponent reduction `reduceExp q a j = reduceNatExp q (a j)`. -/
def reduceExp (q : ℕ) {m : ℕ} (a : Fin m → ℕ) : Fin m → ℕ :=
  fun j ↦ reduceNatExp q (a j)

theorem reduceExp_mem_reducedHomExponents {q n k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    {a : Fin (n + 1) → ℕ} (hsum : ∑ j, a j = k) :
    reduceExp q a ∈ reducedHomExponents q n k := by
  rw [mem_reducedHomExponents_iff]
  refine ⟨fun j ↦ reduceNatExp_lt hq (a j), ?_, ?_, ?_⟩
  · have hex : ∃ j, 0 < a j := by
      by_contra hall
      push Not at hall
      have : ∑ j, a j = 0 := Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hall j)
      omega
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j₀, Finset.mem_univ _, reduceNatExp_pos hj₀⟩
  · calc ∑ j, reduceNatExp q (a j) ≤ ∑ j, a j := Finset.sum_le_sum fun j _ ↦ reduceNatExp_le q _
      _ = k := hsum
  · rw [← hsum]
    exact Nat.ModEq.sum fun j _ ↦ reduceNatExp_modEq (q := q) (a j)

/-- Evaluation of an exponent tuple `b : Fin (n + 1) → ℕ` on `ℙ^n(F)`. -/
def projMonomialFun (F : Type*) [Field F] [DecidableEq F] {n : ℕ} (b : Fin (n + 1) → ℕ) :
    Projectivization F (Fin (n + 1) → F) → F :=
  fun P ↦ ∏ j : Fin (n + 1), stdRep P j ^ b j

theorem projMonomialFun_apply (F : Type*) [Field F] [DecidableEq F] {n : ℕ}
    (b : Fin (n + 1) → ℕ) (P : Projectivization F (Fin (n + 1) → F)) :
    projMonomialFun F b P = ∏ j : Fin (n + 1), stdRep P j ^ b j := by
  rw [projMonomialFun]

theorem projMonomialFun_reduceExp (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (a : Fin (n + 1) → ℕ) :
    projMonomialFun F (reduceExp (Fintype.card F) a) = projMonomialFun F a := by
  ext P
  simp only [projMonomialFun_apply, reduceExp, pow_reduceNatExp]

private def firstPosIdx {n : ℕ} (b : Fin (n + 1) → ℕ) (hb : 0 < ∑ j, b j) : Fin (n + 1) :=
  (Finset.univ.filter fun j ↦ 0 < b j).min' (by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∑ j, b j = 0 := Finset.sum_eq_zero fun j _ ↦ by
      have hj : j ∉ Finset.univ.filter fun j ↦ 0 < b j := by simp [hemp]
      simpa using hj
    omega)

private theorem firstPosIdx_pos {n : ℕ} {b : Fin (n + 1) → ℕ} (hb : 0 < ∑ j, b j) :
    0 < b (firstPosIdx b hb) := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun j ↦ 0 < b j) (by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∑ j, b j = 0 := Finset.sum_eq_zero fun j _ ↦ by
      have hj : j ∉ Finset.univ.filter fun j ↦ 0 < b j := by simp [hemp]
      simpa using hj
    omega)
  exact (Finset.mem_filter.mp hmem).2

/-- Every `b ∈ reducedHomExponents (Fintype.card F) n k` defines a codeword
`projMonomialFun F b ∈ code F n k`. -/
theorem projMonomialFun_mem_code {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} {b : Fin (n + 1) → ℕ} (hb : b ∈ reducedHomExponents (Fintype.card F) n k) :
    projMonomialFun F b ∈ code F n k := by
  obtain ⟨_, hpos, hle, hmod⟩ := (mem_reducedHomExponents_iff).mp hb
  have hdvd : (Fintype.card F - 1) ∣ (k - ∑ j, b j) :=
    (Nat.modEq_iff_dvd' hle).mp hmod
  obtain ⟨r, hr⟩ := hdvd
  let i₀ := firstPosIdx b hpos
  let a : Fin (n + 1) → ℕ := b + Pi.single i₀ (r * (Fintype.card F - 1))
  have ha_sum : ∑ j, a j = k := by
    simp only [a, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ↓reduceIte]
    have hmul : (Fintype.card F - 1) * r = r * (Fintype.card F - 1) := Nat.mul_comm _ _
    omega
  have ha_red : reduceExp (Fintype.card F) a = b := by
    ext j
    by_cases hj : j = i₀
    · subst hj
      have hb0 : 0 < b i₀ := firstPosIdx_pos hpos
      have hblt : b i₀ < Fintype.card F := ((mem_reducedHomExponents_iff).mp hb).1 i₀
      have hai : a i₀ = b i₀ + r * (Fintype.card F - 1) := by simp [a]
      have ha_pos : a i₀ ≠ 0 := by omega
      rw [reduceExp, reduceNatExp, ite_eq_right_iff.mpr fun h ↦ absurd h ha_pos, hai]
      have hsub : b i₀ + r * (Fintype.card F - 1) - 1 =
          (b i₀ - 1) + (Fintype.card F - 1) * r := by
        have hmul : r * (Fintype.card F - 1) = (Fintype.card F - 1) * r := Nat.mul_comm _ _
        omega
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have haj : a j = b j := by simp [a, hj]
      simp only [reduceExp, reduceNatExp, haj]
      split_ifs with h0
      · exact h0.symm
      · have hblt := ((mem_reducedHomExponents_iff).mp hb).1 j
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
  rw [← ha_red, projMonomialFun_reduceExp]
  have hhom :
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) (1 : F)).IsHomogeneous k := by
    intro d' hd'
    have hd_eq : d' = Finsupp.equivFunOnFinite.symm a :=
      Finset.mem_singleton.mp (Finset.mem_of_subset MvPolynomial.support_monomial_subset
        (Finsupp.mem_support_iff.mpr hd'))
    subst hd_eq
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using ha_sum
  have hev_eq : (fun P ↦ MvPolynomial.eval (stdRep P)
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) (1 : F))) = projMonomialFun F a := by
    ext P
    simp [projMonomialFun_apply, MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  rw [← hev_eq]
  exact eval_mem_code_of_isHomogeneous F hhom

/-- `projMonomialFun F b` for `b ∈ reducedHomExponents (Fintype.card F) n k` spans `code F n k`
for `1 ≤ k`. -/
theorem span_projMonomialFun_eq_code (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Submodule.span F ((projMonomialFun F) '' (reducedHomExponents (Fintype.card F) n k : Set _)) =
      code F n k := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact projMonomialFun_mem_code (Finset.mem_coe.mp hb)
  · intro c hc
    obtain ⟨f, hf, rfl⟩ := (mem_code_iff F).mp hc
    have hev_eq : (fun P ↦ MvPolynomial.eval (stdRep P) f) =
        ∑ d ∈ f.support, f.coeff d • projMonomialFun F d := by
      ext P
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, projMonomialFun_apply,
        MvPolynomial.eval_eq']
    rw [hev_eq]
    refine Submodule.sum_mem _ fun d hd ↦ Submodule.smul_mem _ _ ?_
    have hd_deg : ∑ j : Fin (n + 1), d j = k := by
      have h := hf (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul, mul_one] using h
    rw [← projMonomialFun_reduceExp F d]
    exact Submodule.subset_span ⟨reduceExp (Fintype.card F) d,
      Finset.mem_coe.mpr (reduceExp_mem_reducedHomExponents hq hk hd_deg), rfl⟩

/-- Cell evaluation of `projMonomialFun F b` on `cellVec i α`: zero if any `b j > 0` for `j < i`,
and equal to `TauCeti.monomialFun F (fun t ↦ b ⟨i + 1 + t, _⟩) α` if `b j = 0` for all `j < i`. -/
private theorem projMonomialFun_mk_cellVec {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (b : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (α : Fin (n - i) → F) :
    projMonomialFun F b (Projectivization.mk F (cellVec i α) (cellVec_ne_zero i α)) =
      if ∀ j < i, b j = 0 then
        TauCeti.monomialFun F (fun t : Fin (n - i) ↦ b ⟨i + 1 + t, by omega⟩) α
      else 0 := by
  simp only [projMonomialFun_apply, stdRep_mk_cellVec]
  split_ifs with hzero
  · rw [TauCeti.monomialFun_apply]
    have hsplit : (Finset.univ : Finset (Fin (n + 1))) =
        (Finset.univ.filter (· < i)) ∪ ({i} ∪ Finset.univ.filter (i < ·)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        Finset.mem_singleton, true_iff]
      omega
    have hdisj1 : Disjoint (Finset.univ.filter (· < i)) ({i} ∪ Finset.univ.filter (i < ·)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hj1 hj2
      omega
    have hdisj2 : Disjoint ({i} : Finset (Fin (n + 1))) (Finset.univ.filter (i < ·)) := by simp
    rw [hsplit, Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_singleton,
      cellVec_self, one_pow, one_mul]
    have hlt1 : ∏ j ∈ Finset.univ.filter (· < i), cellVec i α j ^ b j = 1 :=
      Finset.prod_eq_one fun j hj ↦ by rw [hzero j (Finset.mem_filter.mp hj).2, pow_zero]
    rw [hlt1, one_mul]
    refine Finset.prod_bij (fun j _ ↦ (⟨(j : ℕ) - ((i : ℕ) + 1), by
        have := (Finset.mem_filter.mp ‹j ∈ _›).2; omega⟩ : Fin (n - i)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have := congrArg Fin.val h; dsimp at this
        ext; omega)
      (fun t _ ↦ ⟨⟨i + 1 + t, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        omega, by ext; dsimp; omega⟩)
      (fun j hj ↦ ?_)
    have hgt := (Finset.mem_filter.mp hj).2
    have hfin : (⟨(i : ℕ) + 1 + ((j : ℕ) - ((i : ℕ) + 1)), by omega⟩ : Fin (n + 1)) = j := by
      ext; dsimp; omega
    have hval := cellVec_of_gt α (⟨(j : ℕ) - ((i : ℕ) + 1), by omega⟩ : Fin (n - i))
    rw [hfin] at hval ⊢
    rw [hval]
  · push Not at hzero
    obtain ⟨j₀, hj₀, hne⟩ := hzero
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [cellVec_of_lt α hj₀, zero_pow hne])

/-- Linear independence of `projMonomialFun F b` over
`b ∈ reducedHomExponents (Fintype.card F) n k`. -/
theorem linearIndependent_projMonomialFun_reducedHomExponents
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) :
    LinearIndependent F
      (fun b : {b // b ∈ reducedHomExponents (Fintype.card F) n k} ↦ projMonomialFun F b.val) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdown : ∀ (m : ℕ) (i : Fin (n + 1)), n + 1 - (i : ℕ) ≤ m →
      ∀ (b : {b // b ∈ reducedHomExponents (Fintype.card F) n k}),
        (∀ j < i, b.val j = 0) → c b = 0 := by
    intro m
    induction m with
    | zero =>
      intro i hi
      omega
    | succ m ih =>
      intro i hi b hb_zero
      by_cases hbi : b.val i = 0
      · by_cases hilast : (i : ℕ) + 1 < n + 1
        · let i' : Fin (n + 1) := ⟨(i : ℕ) + 1, hilast⟩
          refine ih i' (by dsimp [i']; omega) b fun j hj ↦ ?_
          by_cases hji : j < i
          · exact hb_zero j hji
          · have : j = i := by
              ext; have : (j : ℕ) < (i : ℕ) + 1 := hj; omega
            subst this; exact hbi
        · exfalso
          have hb_all_zero : b.val = 0 := by
            ext j
            by_cases hji : j < i
            · exact hb_zero j hji
            · have : j = i := by ext; omega
              subst this; exact hbi
          have hpos := ((mem_reducedHomExponents_iff).mp b.property).2.1
          simp [hb_all_zero] at hpos
      · have hcell_eq : ∀ α : Fin (n - i) → F,
            ∑ b' : {b // b ∈ reducedHomExponents (Fintype.card F) n k},
              c b' * (if ∀ j < i, b'.val j = 0 then
                TauCeti.monomialFun F (fun t : Fin (n - i) ↦ b'.val ⟨i + 1 + t, by omega⟩) α
              else 0) = 0 := by
          intro α
          have hpt := congrFun hc (Projectivization.mk F (cellVec i α) (cellVec_ne_zero i α))
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            projMonomialFun_mk_cellVec] at hpt
          exact hpt
        let tailOf (b' : {b // b ∈ reducedHomExponents (Fintype.card F) n k}) :
            {e // e ∈ TauCeti.reducedExponents (Fintype.card F) (n - i)} :=
          ⟨fun t : Fin (n - i) ↦ b'.val ⟨i + 1 + t, by omega⟩,
            TauCeti.mem_reducedExponents_iff.mpr fun t ↦
              ((mem_reducedHomExponents_iff).mp b'.property).1 _⟩
        have hsum_tail :
            ∑ e : {e // e ∈ TauCeti.reducedExponents (Fintype.card F) (n - i)},
              (∑ b' ∈ Finset.univ.filter (fun b' ↦ (∀ j < i, b'.val j = 0) ∧ b'.val i ≠ 0 ∧
                  tailOf b' = e), c b') • TauCeti.monomialFunBasis F (n - i) e = 0 := by
          ext α
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TauCeti.monomialFunBasis_apply,
            Pi.zero_apply]
          rw [← hcell_eq α]
          have hsplit_b : ∀ b' : {b // b ∈ reducedHomExponents (Fintype.card F) n k},
              c b' * (if ∀ j < i, b'.val j = 0 then
                TauCeti.monomialFun F (fun t : Fin (n - i) ↦ b'.val ⟨i + 1 + t, by omega⟩) α
              else 0) =
                if (∀ j < i, b'.val j = 0) ∧ b'.val i ≠ 0 then
                  c b' * TauCeti.monomialFun F (tailOf b').val α
                else 0 := by
            intro b'
            by_cases hlt : ∀ j < i, b'.val j = 0
            · by_cases hne : b'.val i ≠ 0
              · simp [hne, tailOf]
              · push Not at hne
                have hcb : c b' = 0 := by
                  by_cases hilast : (i : ℕ) + 1 < n + 1
                  · let i' : Fin (n + 1) := ⟨(i : ℕ) + 1, hilast⟩
                    refine ih i' (by dsimp [i']; omega) b' fun j hj ↦ ?_
                    by_cases hji : j < i
                    · exact hlt j hji
                    · have : j = i := by ext; have : (j : ℕ) < (i : ℕ) + 1 := hj; omega
                      subst this; exact hne
                  · exfalso
                    have hb_all_zero : b'.val = 0 := by
                      ext j
                      by_cases hji : j < i
                      · exact hlt j hji
                      · have : j = i := by ext; omega
                        subst this; exact hne
                    have hpos := ((mem_reducedHomExponents_iff).mp b'.property).2.1
                    simp [hb_all_zero] at hpos
                simp [hne, hcb]
            · simp [hlt]
          simp_rw [hsplit_b, ← Finset.sum_filter]
          rw [← Finset.sum_fiberwise_of_maps_to (g := tailOf)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun b' ↦ c b' * TauCeti.monomialFun F (tailOf b').val α)]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_mul, Finset.filter_filter]
          refine Finset.sum_congr ?_ fun b' hb' ↦ ?_
          · ext b'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          · rw [(Finset.mem_filter.mp hb').2.2]
        have hcoeff := Fintype.linearIndependent_iff.mp
          (TauCeti.monomialFunBasis F (n - i)).linearIndependent _ hsum_tail (tailOf b)
        have hb_mem_fiber : b ∈ Finset.univ.filter (fun b' ↦
            (∀ j < i, b'.val j = 0) ∧ b'.val i ≠ 0 ∧ tailOf b' = tailOf b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_zero, hbi, rfl⟩
        rw [Finset.sum_eq_single b] at hcoeff
        · exact hcoeff
        · intro b' hb' hb'_ne
          exfalso
          apply hb'_ne
          obtain ⟨_, hlt', hne', htail⟩ := Finset.mem_filter.mp hb'
          ext j
          by_cases hji : j < i
          · rw [hlt' j hji, hb_zero j hji]
          · by_cases hjeq : j = i
            · rw [hjeq]
              have htail_eq : ∀ t : Fin (n - i),
                  b'.val ⟨i + 1 + t, by omega⟩ = b.val ⟨i + 1 + t, by omega⟩ :=
                fun t ↦ congrFun (congrArg Subtype.val htail) t
              have hsum_gt : ∑ l ∈ Finset.univ.filter (i < ·), b'.val l =
                  ∑ l ∈ Finset.univ.filter (i < ·), b.val l := by
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                have hgt := (Finset.mem_filter.mp hl).2
                simp only [Fin.lt_def] at hgt
                let t : Fin (n - i) := ⟨(l : ℕ) - ((i : ℕ) + 1), by omega⟩
                have hfin : (⟨(i : ℕ) + 1 + (t : ℕ), by omega⟩ : Fin (n + 1)) = l := by
                  ext; dsimp [t]; omega
                rw [← hfin]
                exact htail_eq t
              have hsum_split : ∀ u : Fin (n + 1) → ℕ, (∀ l < i, u l = 0) →
                  ∑ l : Fin (n + 1), u l =
                    u i + ∑ l ∈ Finset.univ.filter (i < ·), u l := by
                intro u hu
                have hsp : (Finset.univ : Finset (Fin (n + 1))) =
                    (Finset.univ.filter (· < i)) ∪ ({i} ∪ Finset.univ.filter (i < ·)) := by
                  ext l
                  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
                    Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, true_iff]
                  omega
                have hd1 : Disjoint (Finset.univ.filter (· < i))
                    ({i} ∪ Finset.univ.filter (i < ·)) := by
                  rw [Finset.disjoint_left]
                  intro l h1 h2
                  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at h1 h2
                  omega
                have hd2 : Disjoint ({i} : Finset (Fin (n + 1))) (Finset.univ.filter (i < ·)) := by
                  simp
                conv_lhs => rw [hsp]
                rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
                have hz : ∑ l ∈ Finset.univ.filter (· < i), u l = 0 := by
                  refine Finset.sum_eq_zero fun l hl ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
                  exact hu l hl
                rw [hz, zero_add]
              have hmod1 := ((mem_reducedHomExponents_iff).mp b'.property).2.2.2
              have hmod2 := ((mem_reducedHomExponents_iff).mp b.property).2.2.2
              rw [hsum_split b'.val hlt', hsum_gt] at hmod1
              rw [hsum_split b.val hb_zero] at hmod2
              have hlt1 := ((mem_reducedHomExponents_iff).mp b'.property).1 i
              have hlt2 := ((mem_reducedHomExponents_iff).mp b.property).1 i
              have hpos1 : 0 < b'.val i := Nat.pos_of_ne_zero hne'
              have hpos2 : 0 < b.val i := Nat.pos_of_ne_zero hbi
              rcases le_total (b'.val i) (b.val i) with hle | hle
              · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' (by omega)).mp (hmod1.trans hmod2.symm)
                rcases d with _ | d
                · simp at hd; omega
                · simp only [Nat.mul_succ] at hd; omega
              · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' (by omega)).mp (hmod2.trans hmod1.symm)
                rcases d with _ | d
                · simp at hd; omega
                · simp only [Nat.mul_succ] at hd; omega
            · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hji) (Ne.symm hjeq)
              have hfin : (⟨(i : ℕ) + 1 + ((j : ℕ) - ((i : ℕ) + 1)), by omega⟩ : Fin (n + 1)) =
                  j := by
                ext; dsimp; omega
              rw [← hfin]
              exact congrFun (congrArg Subtype.val htail) ⟨(j : ℕ) - ((i : ℕ) + 1), by omega⟩
        · intro hnot
          exact absurd hb_mem_fiber hnot
  exact fun b ↦
    hdown (n + 1) ⟨0, by omega⟩ (by omega) b (fun j hj ↦ by exfalso; exact Fin.not_lt_zero j hj)

/-- The canonical $F$-basis of `code F n k` (`1 ≤ k`) indexed by `reducedHomExponents`. -/
def reducedBasis (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Module.Basis {b // b ∈ reducedHomExponents (Fintype.card F) n k} F (code F n k) :=
  Module.Basis.mk
    (v := fun b ↦ ⟨projMonomialFun F b.val, projMonomialFun_mem_code b.property⟩)
    ((linearIndependent_projMonomialFun_reducedHomExponents F n k).of_comp (code F n k).subtype)
    (by
      intro x _
      have hx' : (x : Projectivization F (Fin (n + 1) → F) → F) ∈ Submodule.span F
          ((projMonomialFun F) '' (reducedHomExponents (Fintype.card F) n k : Set _)) := by
        rw [span_projMonomialFun_eq_code F n hk]
        exact x.property
      have himg : Set.range (fun b : {b // b ∈ reducedHomExponents (Fintype.card F) n k} ↦
          projMonomialFun F b.val) =
          (projMonomialFun F) '' (reducedHomExponents (Fintype.card F) n k : Set _) := by
        ext y; simp
      rw [← himg, Finsupp.mem_span_range_iff_exists_finsupp] at hx'
      obtain ⟨c, hc⟩ := hx'
      have hx_eq : x =
          c.sum fun b a ↦ a • ⟨projMonomialFun F b.val, projMonomialFun_mem_code b.property⟩ := by
        ext P
        have hP := congrFun hc P
        simpa [Finsupp.sum] using hP.symm
      rw [hx_eq]
      exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))

@[simp]
theorem reducedBasis_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (b : {b // b ∈ reducedHomExponents (Fintype.card F) n k}) :
    (reducedBasis F n hk b : Projectivization F (Fin (n + 1) → F) →
        F) = projMonomialFun F b.val := by
  simp [reducedBasis]

/-- Dimension of `code F n k` (`1 ≤ k`) equals `#(reducedHomExponents (Fintype.card F) n k)`. -/
theorem finrank_code_eq_card_reducedHomExponents
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank F (code F n k) = #(reducedHomExponents (Fintype.card F) n k) := by
  rw [Module.finrank_eq_card_basis (reducedBasis F n hk), Fintype.card_coe]

/-- When `1 ≤ k < q`, `#(reducedHomExponents q n k) = Nat.choose (n + k) k`. -/
theorem card_reducedHomExponents_of_lt {q n k : ℕ} (hk1 : 1 ≤ k) (hkq : k < q) :
    #(reducedHomExponents q n k) = Nat.choose (n + k) k := by
  have hcount : ∀ m r : ℕ, r < q →
      #((TauCeti.reducedExponents q (m + 1)).filter fun b ↦ ∑ j, b j = r) =
        Nat.choose (m + r) r := by
    intro m
    induction m with
    | zero =>
      intro r hrq
      have h1 : ((TauCeti.reducedExponents q 1).filter fun b ↦ ∑ j, b j = r) = {fun _ ↦ r} := by
        ext b
        simp only [Finset.mem_filter, TauCeti.mem_reducedExponents_iff, Fin.sum_univ_one,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ funext fun i ↦ by fin_cases i; exact h,
          fun h ↦ ⟨fun _ ↦ by rw [h]; exact hrq, by rw [h]⟩⟩
      rw [h1, Finset.card_singleton, zero_add, Nat.choose_self]
    | succ m ih =>
      intro r hrq
      let s := (TauCeti.reducedExponents q (m + 1 + 1)).filter fun b ↦ ∑ j, b j = r
      have hfib : ∑ a ∈ Finset.range (r + 1), #(s.filter fun b ↦ b 0 = a) = #s := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext b
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, s,
            TauCeti.mem_reducedExponents_iff]
          constructor
          · rintro ⟨a, _, ⟨hlt, hsum⟩, ha⟩; exact ⟨hlt, hsum⟩
          · rintro ⟨hlt, hsum⟩
            have hb0 : b 0 ≤ ∑ j, b j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
            exact ⟨b 0, by omega, ⟨hlt, hsum⟩, rfl⟩
        · intro a₁ _ a₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro b hb1 hb2
          exact hne ((Finset.mem_filter.mp hb1).2.symm.trans (Finset.mem_filter.mp hb2).2)
      rw [← hfib]
      have hterm : ∀ a ∈ Finset.range (r + 1),
          #(s.filter fun b ↦ b 0 = a) = Nat.choose (m + (r - a)) (r - a) := by
        intro a ha
        have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [← ih (r - a) (by omega)]
        refine Finset.card_bij (fun b _ ↦ Fin.tail b)
          (fun b hb ↦ ?_)
          (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)
          (fun b' hb' ↦ ?_)
        · obtain ⟨hs, hb0⟩ := Finset.mem_filter.mp hb
          obtain ⟨hlt, hsum⟩ := Finset.mem_filter.mp hs
          rw [Fin.sum_univ_succ, hb0] at hsum
          refine Finset.mem_filter.mpr ⟨TauCeti.mem_reducedExponents_iff.mpr fun j ↦
            (TauCeti.mem_reducedExponents_iff.mp hlt) j.succ, ?_⟩
          simp only [Fin.tail]; omega
        · obtain ⟨_, hb0₁⟩ := Finset.mem_filter.mp hb₁
          obtain ⟨_, hb0₂⟩ := Finset.mem_filter.mp hb₂
          ext j
          refine Fin.cases ?_ (fun j' ↦ congrFun h j') j
          rw [hb0₁, hb0₂]
        · obtain ⟨hlt', hsum'⟩ := Finset.mem_filter.mp hb'
          let c : Fin (m + 1 + 1) → ℕ := Fin.cases a b'
          refine ⟨c, ?_, by ext j; simp [Fin.tail, c]⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
          · exact TauCeti.mem_reducedExponents_iff.mpr fun j ↦
              Fin.cases (by simp only [c, Fin.cases_zero]; omega)
                (fun j' ↦ by
                  simp only [c, Fin.cases_succ]
                  exact (TauCeti.mem_reducedExponents_iff.mp hlt') j') j
          · rw [Fin.sum_univ_succ]
            simp only [c, Fin.cases_zero, Fin.cases_succ]
            omega
      rw [Finset.sum_congr rfl hterm]
      have hrefl : ∑ t ∈ Finset.range (r + 1), Nat.choose (m + (r - t)) (r - t) =
          ∑ t ∈ Finset.range (r + 1), Nat.choose (m + t) t :=
        Finset.sum_range_reflect (fun t ↦ Nat.choose (m + t) t) (r + 1)
      rw [hrefl]
      clear hrefl hterm hfib s
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr (by omega)]
        have h1 : m + (r + 1) = (m + r) + 1 := by omega
        have h2 : m + 1 + (r + 1) = (m + 1 + r) + 1 := by omega
        have h3 : m + 1 + r = (m + r) + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ (m + r + 1) r, Nat.add_comm]
  have hq1 : 1 ≤ q - 1 := by omega
  have heq : reducedHomExponents q n k =
      (TauCeti.reducedExponents q (n + 1)).filter fun b ↦ ∑ j, b j = k := by
    ext b
    simp only [mem_reducedHomExponents_iff, Finset.mem_filter, TauCeti.mem_reducedExponents_iff]
    constructor
    · rintro ⟨hlt, hpos, hle, hmod⟩
      refine ⟨hlt, ?_⟩
      rcases (by omega : k < q - 1 ∨ k = q - 1) with hk_lt | hk_eq
      · have h1 : (∑ j, b j) % (q - 1) = ∑ j, b j := Nat.mod_eq_of_lt (by omega)
        have h2 : k % (q - 1) = k := Nat.mod_eq_of_lt hk_lt
        rw [h1, h2] at hmod
        exact hmod
      · rw [hk_eq, Nat.mod_self] at hmod
        rcases (by omega : ∑ j, b j < q - 1 ∨ ∑ j, b j = q - 1) with hs_lt | hs_eq
        · rw [Nat.mod_eq_of_lt hs_lt] at hmod
          omega
        · omega
    · rintro ⟨hlt, hsum⟩
      exact ⟨hlt, by omega, by omega, by rw [hsum]⟩
  rw [heq]
  exact hcount n k hkq

/-- Dimension formula `dim_F C_{n,k}^q = (n + k).choose k` when `1 ≤ k < |F|`. -/
theorem finrank_code_of_lt_card
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkq : k < Fintype.card F) :
    Module.finrank F (code F n k) = Nat.choose (n + k) k := by
  rw [finrank_code_eq_card_reducedHomExponents F n hk1, card_reducedHomExponents_of_lt hk1 hkq]

/-- Strict dimension monotonicity: `dim_F C_{n,k}^q < dim_F C_{n,k+1}^q` for `1 ≤ k < n(q - 1)`. -/
theorem finrank_code_lt_succ
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n * (Fintype.card F - 1)) :
    Module.finrank F (code F n k) < Module.finrank F (code F n (k + 1)) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F - 1 := by omega
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have : n = 0 := by omega
    subst this; simp at hkn
  rw [finrank_code_eq_card_reducedHomExponents F n hk1,
    finrank_code_eq_card_reducedHomExponents F n (by omega)]
  let supp : (Fin (n + 1) → ℕ) → Finset (Fin (n + 1)) :=
    fun b ↦ Finset.univ.filter fun j ↦ b j < Fintype.card F - 1
  have hsupp_ne : ∀ b ∈ reducedHomExponents (Fintype.card F) n k, (supp b).Nonempty := by
    intro b hb
    obtain ⟨_, _, hle, _⟩ := (mem_reducedHomExponents_iff).mp hb
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ j : Fin (n + 1), Fintype.card F - 1 ≤ b j := by
      intro j
      have hj : j ∉ supp b := by simp [hemp]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact hj
    have hsum_ge : (n + 1) * (Fintype.card F - 1) ≤ ∑ j : Fin (n + 1), b j := by
      calc (n + 1) * (Fintype.card F - 1)
          = ∑ _j : Fin (n + 1), (Fintype.card F - 1) := by simp
        _ ≤ ∑ j : Fin (n + 1), b j := Finset.sum_le_sum fun j _ ↦ hall j
    have hstep :
        n * (Fintype.card F - 1) + (Fintype.card F - 1) = (n + 1) * (Fintype.card F - 1) := by
      ring
    omega
  let φ : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) := fun b ↦
    if h : (supp b).Nonempty then
      let i₀ := (supp b).min' h
      fun j ↦ if j < i₀ then 0 else if j = i₀ then b i₀ + 1 else b j
    else b
  have hφ_spec : ∀ (b : Fin (n + 1) → ℕ) (hb : b ∈ reducedHomExponents (Fintype.card F) n k),
      ∃ i₀ : Fin (n + 1),
        (∀ j < i₀, b j = Fintype.card F - 1) ∧ b i₀ < Fintype.card F - 1 ∧
        (∀ j, φ b j = if j < i₀ then 0 else if j = i₀ then b i₀ + 1 else b j) ∧
        ∑ j : Fin (n + 1), φ b j + (Finset.univ.filter (· < i₀)).card * (Fintype.card F - 1) =
          (∑ j : Fin (n + 1), b j) + 1 := by
    intro b hb
    obtain ⟨hlt, _, _, _⟩ := (mem_reducedHomExponents_iff).mp hb
    have hne := hsupp_ne b hb
    let i₀ := (supp b).min' hne
    have hi₀_lt : b i₀ < Fintype.card F - 1 :=
      (Finset.mem_filter.mp (Finset.min'_mem (supp b) hne)).2
    have hlt_eq : ∀ j < i₀, b j = Fintype.card F - 1 := by
      intro j hj
      have hnot : j ∉ supp b := fun hm ↦ not_lt_of_ge (Finset.min'_le (supp b) j hm) hj
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hbj := hlt j
      omega
    have hφb : ∀ j, φ b j = if j < i₀ then 0 else if j = i₀ then b i₀ + 1 else b j := by
      intro j
      simp only [φ, hne, ↓reduceDIte, i₀]
    have hsplit : (Finset.univ : Finset (Fin (n + 1))) =
        (Finset.univ.filter (· < i₀)) ∪ ({i₀} ∪ Finset.univ.filter (i₀ < ·)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, true_iff]
      omega
    have hd1 : Disjoint (Finset.univ.filter (· < i₀)) ({i₀} ∪ Finset.univ.filter (i₀ < ·)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Fin.lt_def,
        Fin.ext_iff] at h1 h2
      omega
    have hd2 : Disjoint ({i₀} : Finset (Fin (n + 1))) (Finset.univ.filter (i₀ < ·)) := by simp
    have hsum_b : ∑ j : Fin (n + 1), b j =
        (Finset.univ.filter (· < i₀)).card * (Fintype.card F - 1) +
          b i₀ + ∑ j ∈ Finset.univ.filter (i₀ < ·), b j := by
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, ← add_assoc]
      congr 1
      have hconst : ∑ j ∈ Finset.univ.filter (· < i₀), b j =
          ∑ _j ∈ Finset.univ.filter (· < i₀), (Fintype.card F - 1) :=
        Finset.sum_congr rfl fun j hj ↦ hlt_eq j (Finset.mem_filter.mp hj).2
      rw [hconst, Finset.sum_const, smul_eq_mul]
    have hsum_φ : ∑ j : Fin (n + 1), φ b j =
        (b i₀ + 1) + ∑ j ∈ Finset.univ.filter (i₀ < ·), b j := by
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
      have hz : ∑ j ∈ Finset.univ.filter (· < i₀), φ b j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hltj : j < i₀ := (Finset.mem_filter.mp hj).2
        simp [hφb, hltj]
      have hself : φ b i₀ = b i₀ + 1 := by simp [hφb]
      have hgt : ∑ j ∈ Finset.univ.filter (i₀ < ·), φ b j =
          ∑ j ∈ Finset.univ.filter (i₀ < ·), b j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hgtj : i₀ < j := (Finset.mem_filter.mp hj).2
        have h1 : ¬(j < i₀) := not_lt_of_gt hgtj
        have h2 : j ≠ i₀ := ne_of_gt hgtj
        simp [hφb, h1, h2]
      rw [hz, zero_add, hself, hgt]
    exact ⟨i₀, hlt_eq, hi₀_lt, hφb, by omega⟩
  have hφ_mem : ∀ b ∈ reducedHomExponents (Fintype.card F) n k,
      φ b ∈ reducedHomExponents (Fintype.card F) n (k + 1) := by
    intro b hb
    obtain ⟨hlt, _, hle, hmod⟩ := (mem_reducedHomExponents_iff).mp hb
    obtain ⟨i₀, _, hi₀_lt, hφb, hsum_eq⟩ := hφ_spec b hb
    rw [mem_reducedHomExponents_iff]
    have hpos_φ : 0 < ∑ j : Fin (n + 1), φ b j := by
      have hle_i₀ : φ b i₀ ≤ ∑ j : Fin (n + 1), φ b j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      have hself_i₀ : φ b i₀ = b i₀ + 1 := by simp [hφb]
      rw [hself_i₀] at hle_i₀
      exact Nat.lt_of_lt_of_le (Nat.succ_pos (b i₀)) hle_i₀
    have hle_φ : ∑ j : Fin (n + 1), φ b j ≤ k + 1 :=
      (Nat.le.intro hsum_eq).trans (Nat.add_le_add_right hle 1)
    have hmod_φ : (∑ j : Fin (n + 1), φ b j) % (Fintype.card F - 1) =
        (k + 1) % (Fintype.card F - 1) := by
      have hmul : (∑ j : Fin (n + 1), φ b j +
          (Finset.univ.filter (· < i₀)).card * (Fintype.card F - 1)) % (Fintype.card F - 1) =
          (∑ j : Fin (n + 1), φ b j) % (Fintype.card F - 1) :=
        Nat.add_mul_mod_self_right _ _ _
      rw [← hmul, hsum_eq]
      exact Nat.ModEq.add_right 1 hmod
    refine ⟨fun j ↦ ?_, hpos_φ, hle_φ, hmod_φ⟩
    rw [hφb]
    split_ifs with h1 h2
    · omega
    · omega
    · exact hlt j
  have hφ_inj : Set.InjOn φ (reducedHomExponents (Fintype.card F) n k : Set _) := by
    intro b₁ hb₁ b₂ hb₂ hφeq
    obtain ⟨i₁, hlt₁, _, hφ₁, _⟩ := hφ_spec b₁ (Finset.mem_coe.mp hb₁)
    obtain ⟨i₂, hlt₂, _, hφ₂, _⟩ := hφ_spec b₂ (Finset.mem_coe.mp hb₂)
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have h := congrFun hφeq i₁
        simp [hφ₁, hφ₂, h12] at h
      · have h := congrFun hφeq i₂
        simp [hφ₁, hφ₂, h21] at h
    subst hi_eq
    ext j
    have hj := congrFun hφeq j
    rw [hφ₁, hφ₂] at hj
    by_cases hltj : j < i₁
    · rw [hlt₁ j hltj, hlt₂ j hltj]
    · by_cases heqj : j = i₁
      · subst heqj
        simp only [lt_self_iff_false, ↓reduceIte] at hj
        omega
      · simp only [hltj, heqj, ↓reduceIte] at hj
        exact hj
  have hex_tail : ∃ e : Fin n → ℕ, e ∈ TauCeti.reducedExponentsOfSum (Fintype.card F) n (k + 1) :=
    TauCeti.exists_mem_reducedExponentsOfSum (by omega) (by omega)
  obtain ⟨e, he⟩ := hex_tail
  obtain ⟨he_lt, he_sum⟩ := TauCeti.mem_reducedExponentsOfSum_iff.mp he
  let bstar : Fin (n + 1) → ℕ := Fin.cases 0 e
  have hbstar_sum : ∑ j : Fin (n + 1), bstar j = k + 1 := by
    rw [Fin.sum_univ_succ]
    simp [bstar, he_sum]
  have hbstar_mem : bstar ∈ reducedHomExponents (Fintype.card F) n (k + 1) := by
    rw [mem_reducedHomExponents_iff]
    refine ⟨fun j ↦ Fin.cases (by simp [bstar]; omega) (fun j' ↦ by simp [bstar, he_lt j']) j,
      by omega, by omega, by rw [hbstar_sum]⟩
  have hbstar_notMem : bstar ∉ (reducedHomExponents (Fintype.card F) n k).image φ := by
    rw [Finset.mem_image]
    rintro ⟨b, hb, hφb_eq⟩
    obtain ⟨_, _, hle, _⟩ := (mem_reducedHomExponents_iff).mp hb
    obtain ⟨i₀, _, _, hφb, hsum_eq⟩ := hφ_spec b hb
    have hi₀_ne : i₀ ≠ 0 := by
      intro h0
      subst h0
      have h := congrFun hφb_eq 0
      simp only [hφb, bstar, Fin.cases_zero, lt_self_iff_false, ↓reduceIte] at h
      omega
    have h0_mem : (0 : Fin (n + 1)) ∈ Finset.univ.filter (· < i₀) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_zero]
      have : (i₀ : ℕ) ≠ 0 := fun h ↦ hi₀_ne (Fin.ext h)
      omega
    have hcard_pos : 1 ≤ (Finset.univ.filter (· < i₀)).card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    have hmul_ge : Fintype.card F - 1 ≤
        (Finset.univ.filter (· < i₀)).card * (Fintype.card F - 1) :=
      Nat.le_mul_of_pos_left _ hcard_pos
    rw [hφb_eq, hbstar_sum] at hsum_eq
    omega
  rw [← Finset.card_image_of_injOn hφ_inj]
  exact Finset.card_lt_card ⟨Finset.image_subset_iff.mpr hφ_mem,
    Finset.not_subset.mpr ⟨bstar, hbstar_mem, hbstar_notMem⟩⟩

end ReducedBasis

end ProjectiveReedMuller
