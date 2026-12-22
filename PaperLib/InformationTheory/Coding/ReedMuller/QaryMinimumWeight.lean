module

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots

/-!
# Generalized $q$-ary Reed–Muller Minimum Weight

This module establishes the Kasami–Lin–Peterson exact minimum Hamming distance formula for
generalized $q$-ary Reed–Muller codes $\mathcal{R}_q(r, m)$ over an arbitrary finite field $F$
of cardinality $q = \lvert F\rvert$:
$$d_{\mathrm{H}}\bigl(\mathcal{R}_q(r, m)\bigr) = (R + 1)\, q^Q,$$
where $m(q - 1) - r = Q(q - 1) + R$ is the Euclidean division of $m(q - 1) - r$ by $q - 1$ with
$0 \le R < q - 1$ (for $0 \le r \le m(q - 1)$).

We first characterize membership in $\mathcal{R}_q(r, m)$ via the total degree of the unique
$q$-reduced multivariate polynomial representing a codeword
(`CodingTheory.ReedMuller.mem_reedMullerCode_iff_totalDegree_le`), prove the Kasami–Lin–Peterson
weight lower bound (`CodingTheory.ReedMuller.le_hammingNorm_of_mem_reedMullerCode`) by induction on
$m$ using `MvPolynomial.finSuccEquiv` and root counting, construct explicit minimum-weight
codewords (`CodingTheory.ReedMuller.exists_mem_reedMullerCode_hammingNorm_eq`), deduce the exact
minimum distance for both natural-number and integer degree orders
(`CodingTheory.ReedMuller.hammingMinDist_reedMullerCode`,
`CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_int`), and instantiate concrete ternary and
quaternary witnesses over $\mathbb{F}_3$ and $\mathbb{F}_4$.

## Main declarations

* `CodingTheory.ReedMuller.qaryRMMinDist`, `CodingTheory.ReedMuller.qaryRMMinDist_def`,
  `CodingTheory.ReedMuller.qaryRMMinDist_eq_of_divMod`, `CodingTheory.ReedMuller.qaryRMMinDist_two`,
  `CodingTheory.ReedMuller.qaryRMMinDist_pos`, `CodingTheory.ReedMuller.qaryRMMinDist_of_le`.
* `CodingTheory.ReedMuller.evalFuncLinearMap_reducedMvPolyEvalEquiv_symm`,
  `CodingTheory.ReedMuller.mem_reedMullerCode_iff_totalDegree_le`.
* `CodingTheory.ReedMuller.le_hammingNorm_of_mem_reedMullerCode`,
  `CodingTheory.ReedMuller.exists_mem_reedMullerCode_hammingNorm_eq`,
  `CodingTheory.ReedMuller.hammingMinDist_reedMullerCode`,
  `CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_of_divMod`,
  `CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_of_neg`,
  `CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_of_nonneg_le`,
  `CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_of_top`,
  `CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_int`.
* `CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_zmod_three_one_two`,
  `CodingTheory.ReedMuller.nontrivial_reedMullerCode_zmod_three_one_two`,
  `CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_zmod_three_two_two`,
  `CodingTheory.ReedMuller.nontrivial_reedMullerCode_zmod_three_two_two`,
  `CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_of_card_four`,
  `CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_galoisField_two_two`,
  `CodingTheory.ReedMuller.nontrivial_reedMullerCode_galoisField_two_two`.

## References

* Nishant Kumar, Palash Sarkar, Sudhan Majhi, *Construction of Spectrally-Null-Constrained
  Zero-Correlation Zone Sequences with Flexible Support*, arXiv:2111.06675 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MvPolynomial Submodule TauCeti
open scoped BigOperators

namespace CodingTheory.ReedMuller

/-! ### 1. Kasami–Lin–Peterson minimum distance formula -/

section MinDistFormula

/-- The Kasami–Lin–Peterson minimum Hamming distance formula for generalized $q$-ary
Reed–Muller codes $\mathcal{R}_q(r, m)$: writing $m(q - 1) - r = Q(q - 1) + R$ with
$0 \le R < q - 1$, this equals $(R + 1)\, q^Q$. -/
def qaryRMMinDist (q r m : ℕ) : ℕ :=
  ((m * (q - 1) - r) % (q - 1) + 1) * q ^ ((m * (q - 1) - r) / (q - 1))

/-- Definitional formula for `CodingTheory.ReedMuller.qaryRMMinDist`. -/
theorem qaryRMMinDist_def (q r m : ℕ) :
    qaryRMMinDist q r m =
      ((m * (q - 1) - r) % (q - 1) + 1) * q ^ ((m * (q - 1) - r) / (q - 1)) :=
  (rfl)

private lemma div_mod_eq_of_eq_mul_add {N b Q R : ℕ} (hR : R < b) (h : N = Q * b + R) :
    N / b = Q ∧ N % b = R :=
  (Nat.div_mod_unique (by omega : 0 < b)).mpr ⟨by linarith, hR⟩

/-- When $m(q - 1) - r = Q(q - 1) + R$ with $R < q - 1$, `qaryRMMinDist q r m` evaluates to
$(R + 1)\, q^Q$. -/
theorem qaryRMMinDist_eq_of_divMod {q r m Q R : ℕ} (hR : R < q - 1)
    (hdiv : m * (q - 1) - r = Q * (q - 1) + R) :
    qaryRMMinDist q r m = (R + 1) * q ^ Q := by
  obtain ⟨hQ_eq, hR_eq⟩ := div_mod_eq_of_eq_mul_add hR hdiv
  rw [qaryRMMinDist_def, hR_eq, hQ_eq]

/-- In the binary case $q = 2$ with $r \le m$, `qaryRMMinDist 2 r m` reduces to $2^{m - r}$. -/
@[simp]
theorem qaryRMMinDist_two {r m : ℕ} (hrm : r ≤ m) :
    qaryRMMinDist 2 r m = 2 ^ (m - r) := by
  have hsub : m * (2 - 1) - r = m - r := by omega
  rw [qaryRMMinDist_def, hsub, Nat.mod_one, Nat.div_one, zero_add, one_mul]

/-- For $1 \le q$, `qaryRMMinDist q r m` is always at least $1$. -/
theorem qaryRMMinDist_pos {q r m : ℕ} (hq : 1 ≤ q) :
    1 ≤ qaryRMMinDist q r m := by
  rw [qaryRMMinDist_def]
  exact one_mul 1 ▸ Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ hq)

/-- When $m(q - 1) \le r$, `qaryRMMinDist q r m` equals $1$. -/
theorem qaryRMMinDist_of_le {q r m : ℕ} (hrm : m * (q - 1) ≤ r) :
    qaryRMMinDist q r m = 1 := by
  have hsub : m * (q - 1) - r = 0 := Nat.sub_eq_zero_of_le hrm
  rw [qaryRMMinDist_def, hsub]
  simp

private lemma qaryRMMinDist_succ_le_mul {q r m d : ℕ} (hq : 2 ≤ q) (hd : d ≤ q - 1)
    (hdr : d ≤ r) (hrd : r - d ≤ m * (q - 1)) :
    qaryRMMinDist q r (m + 1) ≤ (q - d) * qaryRMMinDist q (r - d) m := by
  have hq1 : 0 < q - 1 := by omega
  have hmul : (m + 1) * (q - 1) = m * (q - 1) + (q - 1) := by ring
  let N := (m + 1) * (q - 1) - r
  let N' := m * (q - 1) - (r - d)
  let δ := q - 1 - d
  have hN_eq : N = N' + δ := by omega
  have hqd : q - d = δ + 1 := by omega
  let Q' := N' / (q - 1)
  let R' := N' % (q - 1)
  have hR' : R' < q - 1 := Nat.mod_lt N' hq1
  have hdiv' : N' = Q' * (q - 1) + R' := by
    rw [mul_comm Q' (q - 1)]
    exact (Nat.div_add_mod N' (q - 1)).symm
  have hmin' : qaryRMMinDist q (r - d) m = (R' + 1) * q ^ Q' :=
    qaryRMMinDist_eq_of_divMod hR' hdiv'
  rw [hmin', hqd]
  by_cases hsum : R' + δ < q - 1
  · have hdiv : N = Q' * (q - 1) + (R' + δ) := by omega
    rw [qaryRMMinDist_eq_of_divMod hsum hdiv]
    have hcoeff : R' + δ + 1 ≤ (δ + 1) * (R' + 1) := by nlinarith
    calc
      (R' + δ + 1) * q ^ Q' ≤ ((δ + 1) * (R' + 1)) * q ^ Q' :=
        Nat.mul_le_mul_right (q ^ Q') hcoeff
      _ = (δ + 1) * ((R' + 1) * q ^ Q') := by ring
  · have hge : q - 1 ≤ R' + δ := by omega
    let R := R' + δ - (q - 1)
    have hR : R < q - 1 := by omega
    have hR_add : R + (q - 1) = R' + δ := Nat.sub_add_cancel hge
    have hdiv : N = (Q' + 1) * (q - 1) + R := by
      have h1 : (Q' + 1) * (q - 1) = Q' * (q - 1) + (q - 1) := by ring
      omega
    rw [qaryRMMinDist_eq_of_divMod hR hdiv, pow_succ]
    have hcoeff : (R + 1) * q ≤ (δ + 1) * (R' + 1) := by
      have hR'_le : (R' : ℤ) ≤ (q : ℤ) - 1 := by omega
      have hδ_le : (δ : ℤ) ≤ (q : ℤ) - 1 := by omega
      zify [show 1 ≤ q by omega] at hR_add ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hR'_le) (sub_nonneg.mpr hδ_le)]
    calc
      (R + 1) * (q ^ Q' * q) = ((R + 1) * q) * q ^ Q' := by ring
      _ ≤ ((δ + 1) * (R' + 1)) * q ^ Q' := Nat.mul_le_mul_right (q ^ Q') hcoeff
      _ = (δ + 1) * ((R' + 1) * q ^ Q') := by ring

end MinDistFormula

noncomputable section

/-! ### 2. Reduced polynomial degree characterization -/

section ReducedDegree

/-- Evaluating the unique $q$-reduced polynomial representing `f` recovers `f`. -/
theorem evalFuncLinearMap_reducedMvPolyEvalEquiv_symm (F : Type*) [Field F] [Fintype F]
    (m : ℕ) (f : (Fin m → F) → F) :
    evalFuncLinearMap F m ((reducedMvPolyEvalEquiv F m).symm f).val = f := by
  ext x
  rw [evalFuncLinearMap_apply, eval_reducedMvPolyEvalEquiv_symm]

/-- A function `f : (Fin m → F) → F` belongs to `reedMullerCode F (r : ℤ) m` if and only if its
unique $q$-reduced multivariate polynomial representative has total degree at most `r`. -/
theorem mem_reedMullerCode_iff_totalDegree_le (F : Type*) [Field F] [Fintype F]
    (r m : ℕ) (f : (Fin m → F) → F) :
    f ∈ reedMullerCode F (r : ℤ) m ↔
      ((reducedMvPolyEvalEquiv F m).symm f).val.totalDegree ≤ r := by
  constructor
  · intro hf
    let b := reedMullerCodeBasis F (r : ℤ) m
    let Q : MvPolynomial (Fin m) F :=
      ∑ i : {i // i ∈ reducedExponentsLE (Fintype.card F) (r : ℤ) m},
        (b.repr ⟨f, hf⟩ i) • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i.val) 1
    have hQ_red : Q ∈ reducedMvPolySubmodule F m := by
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      rw [mem_reducedMvPolySubmodule_iff]
      intro d hd j
      have hd' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      subst hd'
      simpa using (mem_reducedExponentsLE_iff.mp i.property).1 j
    have hQ_eval : evalFuncLinearMap F m Q = f := by
      have hf_repr : (⟨f, hf⟩ : reedMullerCode F (r : ℤ) m) =
          ∑ i : {i // i ∈ reducedExponentsLE (Fintype.card F) (r : ℤ) m},
            (b.repr ⟨f, hf⟩ i) • b i :=
        (b.sum_repr ⟨f, hf⟩).symm
      have hf_fun : f =
          ∑ i : {i // i ∈ reducedExponentsLE (Fintype.card F) (r : ℤ) m},
            (b.repr ⟨f, hf⟩ i) • ((b i : reedMullerCode F (r : ℤ) m) : (Fin m → F) → F) := by
        simpa [Submodule.coe_subtype] using congrArg (reedMullerCode F (r : ℤ) m).subtype hf_repr
      have hterm :
          ∀ i : {i // i ∈ reducedExponentsLE (Fintype.card F) (r : ℤ) m},
            evalFuncLinearMap F m
                (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i.val) (1 : F)) =
              ((b i : reedMullerCode F (r : ℤ) m) : (Fin m → F) → F) := by
        intro i
        rw [evalFuncLinearMap_monomial_one, coe_reedMullerCodeBasis_apply]
        rfl
      rw [hf_fun]
      simp only [Q, map_sum, map_smul, hterm]
    have hsymm : (reducedMvPolyEvalEquiv F m).symm f = ⟨Q, hQ_red⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      ext x
      rw [reducedMvPolyEvalEquiv_apply, ← evalFuncLinearMap_apply]
      exact (congrFun hQ_eval x).symm
    rw [hsymm]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have hsum_eq :
        ((Finsupp.equivFunOnFinite.symm i.val : Fin m →₀ ℕ).sum fun _ ↦ id) =
          ∑ j : Fin m, i.val j := by
      rw [Finsupp.sum_fintype]
      · simp
      · intro _; rfl
    rw [hsum_eq]
    have hle := (mem_reducedExponentsLE_iff.mp i.property).2
    rw [← Nat.cast_sum] at hle
    exact Int.ofNat_le.mp hle
  · intro hdeg
    rw [← evalFuncLinearMap_reducedMvPolyEvalEquiv_symm F m f]
    exact eval_mem_reedMullerCode_of_totalDegree_le F hdeg

end ReducedDegree

/-! ### 3. Kasami–Lin–Peterson weight lower bound -/

section WeightLowerBound

private lemma hammingNorm_cons_ge_mul {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {m : ℕ}
    (c : (Fin (m + 1) → F) → F) (c' : (Fin m → F) → F) (k : ℕ)
    (hk : ∀ y : Fin m → F, c' y ≠ 0 →
      k ≤ #(Finset.univ.filter fun a : F ↦ c (Fin.cons a y) ≠ 0)) :
    k * hammingNorm c' ≤ hammingNorm c := by
  have hbij :
      #(Finset.univ.filter fun x : Fin (m + 1) → F ↦ c x ≠ 0) =
        #(Finset.univ.filter fun p : F × (Fin m → F) ↦ c (Fin.cons p.1 p.2) ≠ 0) := by
    refine (Finset.card_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ heq
      refine Prod.ext ?_ ?_
      · simpa using congrFun heq 0
      · ext j; simpa using congrFun heq j.succ
    · intro x hx
      refine ⟨(x 0, Fin.tail x), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hcons : Fin.cons (x 0) (Fin.tail x) = x := by
          ext j; refine Fin.cases (by simp) (fun i ↦ rfl) j
        rwa [hcons]
      · ext j; refine Fin.cases (by simp) (fun i ↦ rfl) j
  have hsum :
      #(Finset.univ.filter fun p : F × (Fin m → F) ↦ c (Fin.cons p.1 p.2) ≠ 0) =
        ∑ y : Fin m → F, #(Finset.univ.filter fun a : F ↦ c (Fin.cons a y) ≠ 0) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.card_filter]
  have hle_univ :
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → F ↦ c' y ≠ 0),
          #(Finset.univ.filter fun a : F ↦ c (Fin.cons a y) ≠ 0) ≤
        ∑ y : Fin m → F, #(Finset.univ.filter fun a : F ↦ c (Fin.cons a y) ≠ 0) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hle_filter :
      k * hammingNorm c' ≤
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → F ↦ c' y ≠ 0),
          #(Finset.univ.filter fun a : F ↦ c (Fin.cons a y) ≠ 0) := by
    calc
      k * hammingNorm c' =
          ∑ _y ∈ Finset.univ.filter (fun y : Fin m → F ↦ c' y ≠ 0), k := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, hammingNorm]
      _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin m → F ↦ c' y ≠ 0),
            #(Finset.univ.filter fun a : F ↦ c (Fin.cons a y) ≠ 0) :=
        Finset.sum_le_sum fun y hy ↦ hk y (Finset.mem_filter.mp hy).2
  conv_rhs => rw [hammingNorm, hbij, hsum]
  exact hle_filter.trans hle_univ

private lemma card_fiber_ne_zero_ge_of_univariate {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (U : Polynomial (MvPolynomial (Fin m) F)) (y : Fin m → F)
    (hy : MvPolynomial.eval y U.leadingCoeff ≠ 0) :
    Fintype.card F - U.natDegree ≤
      #(Finset.univ.filter fun a : F ↦ Polynomial.eval a (U.map (MvPolynomial.eval y)) ≠ 0) := by
  let d := U.natDegree
  let u := U.map (MvPolynomial.eval y)
  have hcoeff : u.coeff d ≠ 0 := by
    dsimp only [u, d]
    rw [Polynomial.coeff_map]
    exact hy
  have hu0 : u ≠ 0 := fun h ↦ hcoeff (by simp [h])
  have hudeg : u.natDegree = d :=
    le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero hcoeff)
  let Z : Finset F := Finset.univ.filter fun a : F ↦ u.eval a = 0
  have hZ_sub : Z.val ⊆ u.roots := by
    intro a ha
    have ha' : a ∈ Z := Finset.mem_def.mpr ha
    rw [Polynomial.mem_roots hu0, Polynomial.IsRoot]
    exact (Finset.mem_filter.mp ha').2
  have hZ_le : #Z ≤ d :=
    hudeg ▸ Polynomial.card_le_degree_of_subset_roots hZ_sub
  have hpart : #Z + #(Finset.univ.filter fun a : F ↦ u.eval a ≠ 0) = Fintype.card F := by
    dsimp only [Z]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have hsum :
        (∑ a : F, ((if u.eval a = 0 then 1 else 0) + (if u.eval a ≠ 0 then 1 else 0))) =
          ∑ _a : F, 1 :=
      Finset.sum_congr rfl fun a _ ↦ by by_cases ha : u.eval a = 0 <;> simp [ha]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  change Fintype.card F - d ≤ #(Finset.univ.filter fun a : F ↦ u.eval a ≠ 0)
  omega

/-- **Kasami–Lin–Peterson weight lower bound**: for $r \le m(\lvert F\rvert - 1)$, every nonzero
codeword $c \in \mathcal{R}_q(r, m)$ has Hamming weight at least
`qaryRMMinDist (Fintype.card F) r m`. -/
theorem le_hammingNorm_of_mem_reedMullerCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {r m : ℕ} (hrm : r ≤ m * (Fintype.card F - 1))
    {c : (Fin m → F) → F} (hc : c ∈ reedMullerCode F (r : ℤ) m) (hc0 : c ≠ 0) :
    qaryRMMinDist (Fintype.card F) r m ≤ hammingNorm c := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    rw [qaryRMMinDist_of_le (by simp)]
    exact Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hc0)
  | succ m ih =>
    let q := Fintype.card F
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    let P_sub := (reducedMvPolyEvalEquiv F (m + 1)).symm c
    let P : MvPolynomial (Fin (m + 1)) F := P_sub.val
    have hP_red : P ∈ reducedMvPolySubmodule F (m + 1) := P_sub.property
    have hP_deg : P.totalDegree ≤ r := (mem_reedMullerCode_iff_totalDegree_le F r (m + 1) c).mp hc
    have hP0 : P ≠ 0 := by
      intro h0
      apply hc0
      ext x
      rw [← eval_reducedMvPolyEvalEquiv_symm F (m + 1) c x]
      change MvPolynomial.eval x P = 0
      rw [h0, map_zero]
    let U : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.finSuccEquiv F m P
    have hU0 : U ≠ 0 := by
      intro h0
      apply hP0
      exact (MvPolynomial.finSuccEquiv F m).injective (by simp [U, h0])
    let d := U.natDegree
    let L : MvPolynomial (Fin m) F := U.leadingCoeff
    have hL0 : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hU0
    have hd_lt : d < q := by
      change (MvPolynomial.finSuccEquiv F m P).natDegree < Fintype.card F
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact mem_reducedMvPolySubmodule_iff_degreeOf_lt.mp hP_red 0
    have hd_le : d ≤ q - 1 := by omega
    have hL_red : L ∈ reducedMvPolySubmodule F m := by
      rw [mem_reducedMvPolySubmodule_iff]
      intro μ hμ j
      have hcons : Finsupp.cons d μ ∈ P.support :=
        MvPolynomial.mem_support_coeff_finSuccEquiv.mp hμ
      simpa using (mem_reducedMvPolySubmodule_iff.mp hP_red) (Finsupp.cons d μ) hcons j.succ
    have hL_deg_add : L.totalDegree + d ≤ r := by
      have h1 := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P d hL0
      exact h1.trans hP_deg
    have hdr : d ≤ r := by omega
    let c_L : (Fin m → F) → F := evalFuncLinearMap F m L
    have hcL_mem : c_L ∈ reedMullerCode F ((r - d : ℕ) : ℤ) m :=
      eval_mem_reedMullerCode_of_totalDegree_le F (by omega)
    have hcL0 : c_L ≠ 0 := by
      intro h0
      apply hL0
      have heq : reducedMvPolyEvalEquiv F m ⟨L, hL_red⟩ = 0 := by
        ext y
        rw [reducedMvPolyEvalEquiv_apply, ← evalFuncLinearMap_apply]
        exact congrFun h0 y
      have hsub : (⟨L, hL_red⟩ : reducedMvPolySubmodule F m) = 0 :=
        (reducedMvPolyEvalEquiv F m).injective (by simpa using heq)
      exact congrArg Subtype.val hsub
    have hfiber : (q - d) * hammingNorm c_L ≤ hammingNorm c := by
      refine hammingNorm_cons_ge_mul c c_L (q - d) fun y hy ↦ ?_
      have hy' : MvPolynomial.eval y U.leadingCoeff ≠ 0 := by
        change c_L y ≠ 0 at hy
        rwa [← evalFuncLinearMap_apply]
      have hcard := card_fiber_ne_zero_ge_of_univariate U y hy'
      refine hcard.trans (Finset.card_le_card fun a ha ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [← eval_reducedMvPolyEvalEquiv_symm F (m + 1) c (Fin.cons a y)]
      change MvPolynomial.eval (Fin.cons a y) P ≠ 0
      rwa [MvPolynomial.eval_eq_eval_mv_eval' y a P]
    by_cases hrem : m * (q - 1) < r - d
    · have hmul : (m + 1) * (q - 1) = m * (q - 1) + (q - 1) := by ring
      have hlt : (m + 1) * (q - 1) - r < q - 1 := by omega
      rw [qaryRMMinDist_def, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, pow_zero, mul_one]
      have h1 : (m + 1) * (q - 1) - r + 1 ≤ q - d := by omega
      have h2 : q - d ≤ (q - d) * hammingNorm c_L :=
        Nat.le_mul_of_pos_right (q - d) (hammingNorm_pos_iff.mpr hcL0)
      exact h1.trans (h2.trans hfiber)
    · have hrd : r - d ≤ m * (q - 1) := by omega
      have hih := ih hrd hcL_mem hcL0
      have harith := qaryRMMinDist_succ_le_mul hq2 hd_le hdr hrd
      exact harith.trans ((Nat.mul_le_mul_left (q - d) hih).trans hfiber)

end WeightLowerBound

/-! ### 4. Attainability and exact minimum Hamming distance -/

section ExactMinDist

private lemma totalDegree_sub_le {R σ : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add p (-q)).trans ?_
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    rw [← neg_one_smul R q]
    exact MvPolynomial.totalDegree_smul_le (-1 : R) q
  exact max_le_max le_rfl hneg

/-- **Attainability of the Kasami–Lin–Peterson bound**: for $r \le m(\lvert F\rvert - 1)$, there
exists a nonzero codeword $c \in \mathcal{R}_q(r, m)$ whose Hamming weight equals
`qaryRMMinDist (Fintype.card F) r m`. -/
theorem exists_mem_reedMullerCode_hammingNorm_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {r m : ℕ} (hrm : r ≤ m * (Fintype.card F - 1)) :
    ∃ c ∈ reedMullerCode F (r : ℤ) m, c ≠ 0 ∧
      hammingNorm c = qaryRMMinDist (Fintype.card F) r m := by
  classical
  let q := Fintype.card F
  have hrm_q : r ≤ m * (q - 1) := hrm
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 0 < q - 1 := by omega
  let Q := (m * (q - 1) - r) / (q - 1)
  let R := (m * (q - 1) - r) % (q - 1)
  have hR : R < q - 1 := Nat.mod_lt _ hq1
  have hdiv : m * (q - 1) - r = Q * (q - 1) + R := by
    rw [mul_comm Q (q - 1)]
    exact (Nat.div_add_mod (m * (q - 1) - r) (q - 1)).symm
  have hmin : qaryRMMinDist q r m = (R + 1) * q ^ Q :=
    qaryRMMinDist_eq_of_divMod hR hdiv
  have hQm : Q ≤ m := by
    have hmul : Q * (q - 1) ≤ m * (q - 1) := by omega
    exact Nat.le_of_mul_le_mul_right hmul hq1
  by_cases hQ_eq : Q = m
  · have hdiv_m : m * (q - 1) - r = m * (q - 1) + R := by simpa [hQ_eq] using hdiv
    have hR0 : R = 0 := by omega
    let c := evalFuncLinearMap F m (1 : MvPolynomial (Fin m) F)
    have hc_mem : c ∈ reedMullerCode F (r : ℤ) m :=
      eval_mem_reedMullerCode_of_totalDegree_le F (by simp)
    have hc_norm : hammingNorm c = (R + 1) * q ^ Q := by
      rw [hR0, hQ_eq, zero_add, one_mul, hammingNorm]
      have huniv :
          (Finset.univ.filter fun x : Fin m → F ↦ c x ≠ 0) =
            (Finset.univ : Finset (Fin m → F)) := by
        ext x
        simp [c]
      rw [huniv, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hc0 : c ≠ 0 := hammingNorm_pos_iff.mp (by rw [hc_norm]; positivity)
    exact ⟨c, hc_mem, hc0, hc_norm.trans hmin.symm⟩
  · have hQ_lt : Q < m := by omega
    have hS_le : q - 1 - R ≤ #(Finset.univ : Finset F) := by
      rw [Finset.card_univ]
      omega
    obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq hS_le
    let j₀ : Fin m := ⟨Q, hQ_lt⟩
    let J : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ Q < j.val
    have hJ_card : #J = m - Q - 1 := by
      let Jc : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ ¬ Q < j.val
      have hJc_eq : Jc = Finset.univ.image (Fin.castLE (by omega : Q + 1 ≤ m)) := by
        ext j
        simp only [Jc, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.val, by omega⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ Nat.lt_succ_iff.mp k.isLt⟩
      have hJc_card : #Jc = Q + 1 := by
        rw [hJc_eq, Finset.card_image_of_injective _ (Fin.castLE_injective _),
          Finset.card_univ, Fintype.card_fin]
      have hpart : #J + #Jc = m := by
        dsimp only [J, Jc]
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have hsum :
            (∑ j : Fin m, ((if Q < j.val then 1 else 0) + (if ¬ Q < j.val then 1 else 0))) =
              ∑ _j : Fin m, 1 :=
          Finset.sum_congr rfl fun j _ ↦ by by_cases hj : Q < j.val <;> simp [hj]
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    let P₁ : MvPolynomial (Fin m) F := ∏ a ∈ S, (MvPolynomial.X j₀ - MvPolynomial.C a)
    let P₂ : MvPolynomial (Fin m) F := ∏ j ∈ J, (1 - MvPolynomial.X j ^ (q - 1))
    let P : MvPolynomial (Fin m) F := P₁ * P₂
    have hP_deg : P.totalDegree ≤ r := by
      have hP₁ : P₁.totalDegree ≤ q - 1 - R := by
        refine (MvPolynomial.totalDegree_finsetProd S _).trans ?_
        calc
          ∑ a ∈ S, (MvPolynomial.X j₀ - MvPolynomial.C a : MvPolynomial (Fin m) F).totalDegree ≤
              ∑ _a ∈ S, 1 := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            refine (totalDegree_sub_le _ _).trans ?_
            simp
          _ = q - 1 - R := by rw [Finset.sum_const, smul_eq_mul, mul_one, hS_card]
      have hP₂ : P₂.totalDegree ≤ (m - Q - 1) * (q - 1) := by
        refine (MvPolynomial.totalDegree_finsetProd J _).trans ?_
        calc
          ∑ j ∈ J, (1 - MvPolynomial.X j ^ (q - 1) : MvPolynomial (Fin m) F).totalDegree ≤
              ∑ _j ∈ J, (q - 1) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            refine (totalDegree_sub_le _ _).trans ?_
            simp
          _ = (m - Q - 1) * (q - 1) := by rw [Finset.sum_const, smul_eq_mul, hJ_card]
      have hsum_deg : (q - 1 - R) + (m - Q - 1) * (q - 1) = r := by
        have h1 : (m - Q - 1) * (q - 1) + (q - 1) = (m - Q) * (q - 1) := by
          have : m - Q - 1 + 1 = m - Q := by omega
          calc
            (m - Q - 1) * (q - 1) + (q - 1) = (m - Q - 1 + 1) * (q - 1) := by ring
            _ = (m - Q) * (q - 1) := by rw [this]
        have h2 : Q * (q - 1) + (m - Q) * (q - 1) = m * (q - 1) := by
          calc
            Q * (q - 1) + (m - Q) * (q - 1) = (Q + (m - Q)) * (q - 1) := by ring
            _ = m * (q - 1) := by rw [Nat.add_sub_of_le hQm]
        omega
      exact (MvPolynomial.totalDegree_mul P₁ P₂).trans (by omega)
    let c := evalFuncLinearMap F m P
    have hc_mem : c ∈ reedMullerCode F (r : ℤ) m :=
      eval_mem_reedMullerCode_of_totalDegree_le F hP_deg
    let T : Fin m → Finset F := fun j ↦
      if j.val < Q then Finset.univ
      else if j.val = Q then Finset.univ \ S
      else {0}
    have hsupp_eq :
        (Finset.univ.filter fun x : Fin m → F ↦ c x ≠ 0) = Fintype.piFinset T := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, c,
        evalFuncLinearMap_apply, P, P₁, P₂, map_mul, map_prod, map_sub, map_one, map_pow,
        MvPolynomial.eval_X, MvPolynomial.eval_C, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
      constructor
      · rintro ⟨h1, h2⟩ j
        simp only [T]
        split_ifs with hlt heq
        · exact Finset.mem_univ _
        · rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, fun hxS ↦ h1 (x j) hxS ?_⟩
          have hj_eq : j = j₀ := Fin.ext heq
          rw [hj_eq, sub_self]
        · rw [Finset.mem_singleton]
          by_contra hx0
          have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
          exact h2 j hjJ (sub_eq_zero.mpr (FiniteField.pow_card_sub_one_eq_one (x j) hx0).symm)
      · intro hxT
        refine ⟨fun a ha ↦ ?_, fun j hjJ ↦ ?_⟩
        · have hj₀ := hxT j₀
          simp only [T, j₀, lt_irrefl, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, true_and]
            at hj₀
          exact sub_ne_zero.mpr fun heq ↦ hj₀ (heq ▸ ha)
        · have hgt : Q < j.val := (Finset.mem_filter.mp hjJ).2
          have hj := hxT j
          simp only [T, show ¬ j.val < Q by omega, show j.val ≠ Q by omega, ↓reduceIte,
            Finset.mem_singleton] at hj
          rw [hj, zero_pow (by omega), sub_zero]
          exact one_ne_zero
    have hc_norm : hammingNorm c = (R + 1) * q ^ Q := by
      rw [hammingNorm, hsupp_eq, Fintype.card_piFinset]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hTj₀ : #(T j₀) = R + 1 := by
        simp only [T, j₀, lt_irrefl, ↓reduceIte]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS_card]
        omega
      have herase :
          (∏ j ∈ Finset.univ.erase j₀, #(T j)) =
            ∏ j ∈ Finset.univ.erase j₀, if j.val < Q then q else 1 := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j.val ≠ Q := fun heq ↦ (Finset.ne_of_mem_erase hj) (Fin.ext heq)
        by_cases hlt : j.val < Q
        · simp [T, hlt]; rfl
        · simp [T, hlt, hne]
      rw [hTj₀, herase, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hflt :
          (Finset.univ.erase j₀).filter (fun j : Fin m ↦ j.val < Q) =
            Finset.univ.filter (fun j : Fin m ↦ j.val < Q) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by subst heq; exact lt_irrefl _ h, h⟩⟩
      have hflt_eq :
          Finset.univ.filter (fun j : Fin m ↦ j.val < Q) =
            Finset.univ.image (Fin.castLE hQm) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
      rw [hflt, hflt_eq, Finset.card_image_of_injective _ (Fin.castLE_injective hQm),
        Finset.card_univ, Fintype.card_fin]
    have hc0 : c ≠ 0 := hammingNorm_pos_iff.mp (by rw [hc_norm]; positivity)
    exact ⟨c, hc_mem, hc0, hc_norm.trans hmin.symm⟩

/-- **Minimum Hamming distance of generalized $q$-ary Reed–Muller codes**: for
$r \le m(\lvert F\rvert - 1)$, the minimum Hamming distance of `reedMullerCode F (r : ℤ) m` equals
`qaryRMMinDist (Fintype.card F) r m`. -/
theorem hammingMinDist_reedMullerCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {r m : ℕ} (hrm : r ≤ m * (Fintype.card F - 1)) :
    Set.hammingMinDist (reedMullerCode F (r : ℤ) m : Set ((Fin m → F) → F)) =
      qaryRMMinDist (Fintype.card F) r m := by
  obtain ⟨c, hc, hc0, hc_norm⟩ := exists_mem_reedMullerCode_hammingNorm_eq F hrm
  have hne_bot : (reedMullerCode F (r : ℤ) m).toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hmem' : c ∈ (reedMullerCode F (r : ℤ) m).toAddSubgroup := hc
    rw [hbot, AddSubgroup.mem_bot] at hmem'
    exact hc0 hmem'
  refine le_antisymm ?_ ?_
  · rw [← hc_norm]
    exact Set.hammingMinDist_le_hammingNorm (reedMullerCode F (r : ℤ) m).zero_mem hc hc0
  · exact (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun w hw hw0 ↦
      le_hammingNorm_of_mem_reedMullerCode F hrm hw hw0

/-- Explicit quotient-remainder form of `CodingTheory.ReedMuller.hammingMinDist_reedMullerCode`:
when $m(\lvert F\rvert - 1) - r = Q(\lvert F\rvert - 1) + R$ with $R < \lvert F\rvert - 1$,
the minimum Hamming distance of $\mathcal{R}_q(r, m)$ is $(R + 1)\, \lvert F\rvert^Q$. -/
theorem hammingMinDist_reedMullerCode_of_divMod (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {r m Q R : ℕ} (hrm : r ≤ m * (Fintype.card F - 1))
    (hR : R < Fintype.card F - 1)
    (hdiv : m * (Fintype.card F - 1) - r = Q * (Fintype.card F - 1) + R) :
    Set.hammingMinDist (reedMullerCode F (r : ℤ) m : Set ((Fin m → F) → F)) =
      (R + 1) * Fintype.card F ^ Q := by
  rw [hammingMinDist_reedMullerCode F hrm, qaryRMMinDist_eq_of_divMod hR hdiv]

/-- For negative integer degree order $r < 0$, $\mathcal{R}_q(r, m) = \{0\}$ has minimum Hamming
distance $0$. -/
theorem hammingMinDist_reedMullerCode_of_neg (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {r : ℤ} (hr : r < 0) (m : ℕ) :
    Set.hammingMinDist (reedMullerCode F r m : Set ((Fin m → F) → F)) = 0 := by
  rw [reedMullerCode_of_neg F hr m]
  exact Set.hammingMinDist_eq_zero_of_subsingleton (by simp)

/-- For $0 \le r \le m(\lvert F\rvert - 1)$ in $\mathbb{Z}$, the minimum Hamming distance of
`reedMullerCode F r m` equals `qaryRMMinDist (Fintype.card F) r.toNat m`. -/
theorem hammingMinDist_reedMullerCode_of_nonneg_le (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {r : ℤ} {m : ℕ} (hr₀ : 0 ≤ r)
    (hrm : r ≤ (m * (Fintype.card F - 1) : ℤ)) :
    Set.hammingMinDist (reedMullerCode F r m : Set ((Fin m → F) → F)) =
      qaryRMMinDist (Fintype.card F) r.toNat m := by
  have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr₀
  have hcard1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hrm' : r.toNat ≤ m * (Fintype.card F - 1) := by
    zify [hcard1]
    rwa [hr_eq]
  conv_lhs => rw [← hr_eq]
  exact hammingMinDist_reedMullerCode F hrm'

/-- For $m(\lvert F\rvert - 1) \le r$ in $\mathbb{Z}$, $\mathcal{R}_q(r, m)$ equals the full ambient
space and has minimum Hamming distance $1$. -/
theorem hammingMinDist_reedMullerCode_of_top (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {r : ℤ} {m : ℕ} (hrm : (m * (Fintype.card F - 1) : ℤ) ≤ r) :
    Set.hammingMinDist (reedMullerCode F r m : Set ((Fin m → F) → F)) = 1 := by
  rw [reedMullerCode_eq_top_of_le F hrm]
  let e₀ : (Fin m → F) → F := fun x ↦ if x = 0 then 1 else 0
  have he₀_mem : e₀ ∈ (⊤ : LinearCode F (Fin m → F)) := Submodule.mem_top
  have he₀_norm : hammingNorm e₀ = 1 := by
    rw [hammingNorm]
    have hflt : (Finset.univ.filter fun x : Fin m → F ↦ e₀ x ≠ 0) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e₀]
      split_ifs with hx <;> simp [hx]
    rw [hflt, Finset.card_singleton]
  have he₀_ne : e₀ ≠ 0 := hammingNorm_pos_iff.mp (by rw [he₀_norm]; omega)
  have hne_bot : (⊤ : LinearCode F (Fin m → F)).toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hmem' : e₀ ∈ (⊤ : LinearCode F (Fin m → F)).toAddSubgroup := he₀_mem
    rw [hbot, AddSubgroup.mem_bot] at hmem'
    exact he₀_ne hmem'
  refine le_antisymm ?_ ?_
  · rw [← he₀_norm]
    exact Set.hammingMinDist_le_hammingNorm (⊤ : LinearCode F (Fin m → F)).zero_mem he₀_mem he₀_ne
  · exact (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun w _ hw0 ↦
      Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hw0)

/-- Piecewise formula for the minimum Hamming distance of `reedMullerCode F r m` across all
integer orders `r : ℤ`. -/
theorem hammingMinDist_reedMullerCode_int (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (r : ℤ) (m : ℕ) :
    Set.hammingMinDist (reedMullerCode F r m : Set ((Fin m → F) → F)) =
      if r < 0 then 0
      else if r ≤ (m * (Fintype.card F - 1) : ℤ) then
        qaryRMMinDist (Fintype.card F) r.toNat m
      else 1 := by
  split_ifs with hneg hle
  · exact hammingMinDist_reedMullerCode_of_neg F hneg m
  · exact hammingMinDist_reedMullerCode_of_nonneg_le F (by omega) hle
  · exact hammingMinDist_reedMullerCode_of_top F (by omega)

end ExactMinDist

/-! ### 5. Concrete ternary and quaternary witnesses -/

section ConcreteWitnesses

/-- The first-order ternary Reed–Muller code $\mathcal{R}_3(1, 2)$ has minimum Hamming distance
$6$. -/
theorem hammingMinDist_reedMullerCode_zmod_three_one_two :
    Set.hammingMinDist
        (reedMullerCode (ZMod 3) 1 2 : Set ((Fin 2 → ZMod 3) → ZMod 3)) = 6 := by
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have h := hammingMinDist_reedMullerCode_of_divMod (ZMod 3) (r := 1) (m := 2) (Q := 1) (R := 1)
    (by omega) (by omega) (by omega)
  simpa [hcard] using h

/-- The first-order ternary Reed–Muller code $\mathcal{R}_3(1, 2)$ is `Nontrivial`. -/
theorem nontrivial_reedMullerCode_zmod_three_one_two :
    Nontrivial (reedMullerCode (ZMod 3) 1 2) := by
  have hpos : 0 < Set.hammingMinDist
      (reedMullerCode (ZMod 3) 1 2 : Set ((Fin 2 → ZMod 3) → ZMod 3)) := by
    rw [hammingMinDist_reedMullerCode_zmod_three_one_two]; omega
  exact Set.nontrivial_coe_sort.mpr (Set.hammingMinDist_pos_iff.mp hpos)

/-- The second-order ternary Reed–Muller code $\mathcal{R}_3(2, 2)$ has minimum Hamming distance
$3$. -/
theorem hammingMinDist_reedMullerCode_zmod_three_two_two :
    Set.hammingMinDist
        (reedMullerCode (ZMod 3) 2 2 : Set ((Fin 2 → ZMod 3) → ZMod 3)) = 3 := by
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have h := hammingMinDist_reedMullerCode_of_divMod (ZMod 3) (r := 2) (m := 2) (Q := 1) (R := 0)
    (by omega) (by omega) (by omega)
  simpa [hcard] using h

/-- The second-order ternary Reed–Muller code $\mathcal{R}_3(2, 2)$ is `Nontrivial`. -/
theorem nontrivial_reedMullerCode_zmod_three_two_two :
    Nontrivial (reedMullerCode (ZMod 3) 2 2) := by
  have hpos : 0 < Set.hammingMinDist
      (reedMullerCode (ZMod 3) 2 2 : Set ((Fin 2 → ZMod 3) → ZMod 3)) := by
    rw [hammingMinDist_reedMullerCode_zmod_three_two_two]; omega
  exact Set.nontrivial_coe_sort.mpr (Set.hammingMinDist_pos_iff.mp hpos)

/-- Any first-order quaternary Reed–Muller code $\mathcal{R}_4(1, 1)$ over a field $F$ of
cardinality $4$ has minimum Hamming distance $3$. -/
theorem hammingMinDist_reedMullerCode_of_card_four (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hF : Fintype.card F = 4) :
    Set.hammingMinDist (reedMullerCode F 1 1 : Set ((Fin 1 → F) → F)) = 3 := by
  have h := hammingMinDist_reedMullerCode_of_divMod F (r := 1) (m := 1) (Q := 0) (R := 2)
    (by omega) (by omega) (by omega)
  simpa [hF] using h

/-- The first-order quaternary Reed–Muller code $\mathcal{R}_4(1, 1)$ over `GaloisField 2 2` has
minimum Hamming distance $3$. -/
theorem hammingMinDist_reedMullerCode_galoisField_two_two :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
    Set.hammingMinDist
        (reedMullerCode (GaloisField 2 2) 1 1 :
          Set ((Fin 1 → GaloisField 2 2) → GaloisField 2 2)) = 3 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    simpa only [Nat.card_eq_fintype_card, Nat.reducePow] using GaloisField.card 2 2 (by decide)
  exact hammingMinDist_reedMullerCode_of_card_four (GaloisField 2 2) hcard

/-- The first-order quaternary Reed–Muller code $\mathcal{R}_4(1, 1)$ over `GaloisField 2 2` is
`Nontrivial`. -/
theorem nontrivial_reedMullerCode_galoisField_two_two :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    Nontrivial (reedMullerCode (GaloisField 2 2) 1 1) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  have hpos : 0 < Set.hammingMinDist
      (reedMullerCode (GaloisField 2 2) 1 1 :
        Set ((Fin 1 → GaloisField 2 2) → GaloisField 2 2)) := by
    rw [hammingMinDist_reedMullerCode_galoisField_two_two]; omega
  exact Set.nontrivial_coe_sort.mpr (Set.hammingMinDist_pos_iff.mp hpos)

end ConcreteWitnesses

end

end CodingTheory.ReedMuller
