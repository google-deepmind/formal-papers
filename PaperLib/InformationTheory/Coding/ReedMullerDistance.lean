module

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Minimum Distance of Generalized Reed–Muller Codes (Kasami–Lin–Peterson & Ore)

This module establishes the low-degree polynomial evaluation isomorphism, the canonical reduced
polynomial characterization of generalized Reed–Muller codewords, the Kasami–Lin–Peterson minimum
Hamming distance theorem (1968), and Ore's polynomial non-vanishing inequality over an arbitrary
finite field $F$ of cardinality $q = \lvert F\rvert$:

1. **Low-degree evaluation injectivity and dimension** ($r < q$): every multivariate polynomial
   $f \in F[X_0, \dots, X_{m - 1}]$ of total degree at most $r < q$ is already reduced
   (`ReedMuller.mem_reducedMvPolySubmodule_of_totalDegree_lt`), so polynomial evaluation
   restricts to an $F$-linear isomorphism from `MvPolynomial.restrictTotalDegree (Fin m) F r`
   onto `TauCeti.reedMullerCode F (r : ℤ) m` (`ReedMuller.restrictTotalDegreeEvalEquiv`),
   yielding $\dim_F \mathcal{R}_q(r, m) = \binom{m + r}{r}$
   (`ReedMuller.finrank_reedMullerCode_of_lt_card`).
2. **Canonical reduced polynomial representative**: for every $r \in \mathbb{N}$ and every word
   $c : (\mathrm{Fin}\, m \to F) \to F$, $c \in \mathcal{R}_q(r, m)$ holds if and only if its
   unique reduced interpolating polynomial `((TauCeti.reducedMvPolyEvalEquiv F m).symm c).1` has
   total degree at most $r$ (`ReedMuller.mem_reedMullerCode_iff_totalDegree_le` and
   `ReedMuller.mem_reedMullerCode_iff_exists_reducedMvPoly`).
3. **Kasami–Lin–Peterson minimum distance theorem**: for $\nu \le m(q - 1)$ written via
   Euclidean division as $\nu = t(q - 1) + s$ with $0 \le s < q - 1$, every nonzero reduced
   polynomial $f$ of total degree at most $\nu$ has evaluation Hamming weight at least
   `ReedMuller.minDistFormula q m t s` (`1` when $m \le t$, and $(q - s) q^{m - t - 1}$ when
   $t < m$), proved by induction on $m$ via `MvPolynomial.finSuccEquiv`. Explicit attainment by
   the standard product of hyperplane and affine indicators `ReedMuller.modelMinWeightPoly`
   establishes exact equality for `Set.hammingMinDist`
   (`ReedMuller.hammingMinDist_reedMullerCode`).
4. **Ore's inequality and classical binary specialization**: when $1 \le m$ and $\nu < q$, the
   minimum distance of $\mathcal{R}_q(\nu, m)$ simplifies to $(q - \nu) q^{m - 1}$
   (`ReedMuller.hammingMinDist_reedMullerCode_of_lt_card`), and every nonzero polynomial of total
   degree at most $\nu < q$ has at most $\nu q^{m - 1}$ zeros in $F^m$
   (`ReedMuller.card_eval_eq_zero_le_of_lt_card`). Over $\mathbb{F}_2$, the minimum distance of
   $\mathcal{R}_2(r, m)$ is $2^{m - r}$ for all $r \le m$
   (`ReedMuller.hammingMinDist_reedMullerCode_zmod_two`), accompanied by concrete witnesses over
   `ZMod 2` and `ZMod 3`.

## Main declarations

* `ReedMuller.mem_reducedMvPolySubmodule_of_totalDegree_lt`,
  `ReedMuller.restrictTotalDegree_le_reducedMvPolySubmodule`,
  `ReedMuller.map_restrictTotalDegree_evalFuncLinearMap`,
  `ReedMuller.injective_evalFuncLinearMap_restrictTotalDegree`,
  `ReedMuller.eq_of_eval_eq_of_totalDegree_lt`, `ReedMuller.restrictTotalDegreeEvalEquiv`,
  `ReedMuller.coe_restrictTotalDegreeEvalEquiv_apply`,
  `ReedMuller.finrank_reedMullerCode_of_lt_card`, `ReedMuller.card_reducedExponentsLE_of_lt`.
* `ReedMuller.evalFuncLinearMap_reducedMvPolyEvalEquiv_symm`,
  `ReedMuller.eq_reducedMvPolyEvalEquiv_symm_of_eval_eq`,
  `ReedMuller.mem_reedMullerCode_iff_totalDegree_le`,
  `ReedMuller.mem_reedMullerCode_iff_exists_reducedMvPoly`,
  `ReedMuller.mem_reedMullerCode_int_iff_totalDegree_le`,
  `ReedMuller.mem_reedMullerCode_iff_totalDegree_le_of_ne_zero`.
* `ReedMuller.minDistFormula`, `ReedMuller.minDistFormula_def`,
  `ReedMuller.minDistFormula_of_le`, `ReedMuller.minDistFormula_of_lt`,
  `ReedMuller.minDistFormula_pos`, `ReedMuller.le_hammingNorm_evalFuncLinearMap`,
  `ReedMuller.card_eval_eq_zero_le`, `ReedMuller.le_hammingNorm_of_mem_reedMullerCode`.
* `ReedMuller.modelMinWeightPoly`, `ReedMuller.modelMinWeightPoly_def`,
  `ReedMuller.modelMinWeightPoly_of_lt`, `ReedMuller.modelMinWeightPoly_of_le`,
  `ReedMuller.totalDegree_modelMinWeightPoly_le_of_lt`,
  `ReedMuller.totalDegree_modelMinWeightPoly_le_of_le`,
  `ReedMuller.eval_modelMinWeightPoly_mem_reedMullerCode`,
  `ReedMuller.hammingNorm_evalFuncLinearMap_modelMinWeightPoly`,
  `ReedMuller.hammingMinDist_reedMullerCode`,
  `ReedMuller.hammingMinDist_reedMullerCode_eq_div_mod`,
  `ReedMuller.hammingMinDist_reedMullerCode_of_ge`.
* `ReedMuller.le_hammingNorm_evalFuncLinearMap_of_lt_card`,
  `ReedMuller.card_eval_eq_zero_le_of_lt_card`,
  `ReedMuller.hammingMinDist_reedMullerCode_of_lt_card`,
  `ReedMuller.hammingMinDist_reedMullerCode_zmod_two`,
  `ReedMuller.finrank_reedMullerCode_zmod_two_one_three`,
  `ReedMuller.hammingMinDist_reedMullerCode_zmod_two_one_three`,
  `ReedMuller.finrank_reedMullerCode_zmod_three_one_two`,
  `ReedMuller.hammingMinDist_reedMullerCode_zmod_three_one_two`,
  `ReedMuller.hammingMinDist_reedMullerCode_zmod_three_three_two`.

## References

* Sudhir R. Ghorpade, Rati Ludhani, *On the Minimum Distance, Minimum Weight Codewords, and the
  Dimension of Projective Reed-Muller Codes*, arXiv:2309.10196 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace ReedMuller

open Finset MvPolynomial TauCeti
open scoped BigOperators

/-! ### 1. Low-degree evaluation injectivity and dimension (`r < Fintype.card F`) -/

section LowDegree

/-- Every multivariate polynomial `f : MvPolynomial (Fin m) F` of total degree at most `r` with
`r < Fintype.card F` has individual degree strictly less than `Fintype.card F` in each variable,
and therefore lies in `TauCeti.reducedMvPolySubmodule F m`. -/
theorem mem_reducedMvPolySubmodule_of_totalDegree_lt {F : Type*} [Field F] [Fintype F]
    {m r : ℕ} (hr : r < Fintype.card F) {f : MvPolynomial (Fin m) F} (hf : f.totalDegree ≤ r) :
    f ∈ reducedMvPolySubmodule F m := by
  rw [mem_reducedMvPolySubmodule_iff_degreeOf_lt]
  intro j
  exact ((MvPolynomial.degreeOf_le_totalDegree f j).trans hf).trans_lt hr

/-- When `r < Fintype.card F`, the total-degree-bounded polynomial submodule
`MvPolynomial.restrictTotalDegree (Fin m) F r` is contained in `reducedMvPolySubmodule F m`. -/
theorem restrictTotalDegree_le_reducedMvPolySubmodule (F : Type*) [Field F] [Fintype F]
    (m : ℕ) {r : ℕ} (hr : r < Fintype.card F) :
    MvPolynomial.restrictTotalDegree (Fin m) F r ≤ reducedMvPolySubmodule F m := by
  intro f hf
  rw [MvPolynomial.mem_restrictTotalDegree] at hf
  exact mem_reducedMvPolySubmodule_of_totalDegree_lt hr hf

/-- For every `r : ℕ`, the image of `MvPolynomial.restrictTotalDegree (Fin m) F r` under
`TauCeti.evalFuncLinearMap F m` is precisely `TauCeti.reedMullerCode F (r : ℤ) m`. -/
theorem map_restrictTotalDegree_evalFuncLinearMap (F : Type*) [Field F] [Fintype F] (m r : ℕ) :
    (MvPolynomial.restrictTotalDegree (Fin m) F r).map (evalFuncLinearMap F m) =
      reedMullerCode F (r : ℤ) m := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hf
    exact eval_mem_reedMullerCode_of_totalDegree_le F hf
  · rw [reedMullerCode_def, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [Finset.mem_coe, mem_reducedExponentsLE_iff, ← Nat.cast_sum, Int.ofNat_le] at hi
    let d : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm i
    refine ⟨MvPolynomial.monomial d 1, ?_, ?_⟩
    · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
      refine (MvPolynomial.totalDegree_monomial_le d (1 : F)).trans ?_
      have hsum : (d.sum fun _ e ↦ e) = ∑ j : Fin m, i j :=
        Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)
      exact hsum ▸ hi.2
    · simpa [d] using evalFuncLinearMap_monomial_one F d

/-- When `r < Fintype.card F`, polynomial evaluation `TauCeti.evalFuncLinearMap F m` is injective
on `MvPolynomial.restrictTotalDegree (Fin m) F r`. -/
theorem injective_evalFuncLinearMap_restrictTotalDegree (F : Type*) [Field F] [Fintype F]
    (m : ℕ) {r : ℕ} (hr : r < Fintype.card F) :
    Function.Injective
      ((evalFuncLinearMap F m).domRestrict (MvPolynomial.restrictTotalDegree (Fin m) F r)) := by
  intro f g hfg
  let f' : reducedMvPolySubmodule F m :=
    ⟨f.val, restrictTotalDegree_le_reducedMvPolySubmodule F m hr f.property⟩
  let g' : reducedMvPolySubmodule F m :=
    ⟨g.val, restrictTotalDegree_le_reducedMvPolySubmodule F m hr g.property⟩
  have heq : reducedMvPolyEvalEquiv F m f' = reducedMvPolyEvalEquiv F m g' := by
    ext x
    rw [reducedMvPolyEvalEquiv_apply, reducedMvPolyEvalEquiv_apply]
    have hx := congrFun hfg x
    simpa only [LinearMap.domRestrict_apply, evalFuncLinearMap_apply] using hx
  have hf'g' : f' = g' := (reducedMvPolyEvalEquiv F m).injective heq
  exact Subtype.ext (congrArg (Subtype.val : reducedMvPolySubmodule F m → _) hf'g')

/-- Two multivariate polynomials of total degree at most `r < Fintype.card F` with identical
evaluations on `Fin m → F` are equal. -/
theorem eq_of_eval_eq_of_totalDegree_lt {F : Type*} [Field F] [Fintype F]
    {m r : ℕ} (hr : r < Fintype.card F) {f g : MvPolynomial (Fin m) F}
    (hf : f.totalDegree ≤ r) (hg : g.totalDegree ≤ r)
    (heval : evalFuncLinearMap F m f = evalFuncLinearMap F m g) :
    f = g := by
  have hf_mem : f ∈ MvPolynomial.restrictTotalDegree (Fin m) F r := by
    rwa [MvPolynomial.mem_restrictTotalDegree]
  have hg_mem : g ∈ MvPolynomial.restrictTotalDegree (Fin m) F r := by
    rwa [MvPolynomial.mem_restrictTotalDegree]
  exact congrArg Subtype.val <|
    injective_evalFuncLinearMap_restrictTotalDegree F m hr
      (a₁ := ⟨f, hf_mem⟩) (a₂ := ⟨g, hg_mem⟩) heval

/-- When `r < Fintype.card F`, polynomial evaluation induces an $F$-linear isomorphism from
`MvPolynomial.restrictTotalDegree (Fin m) F r` onto `TauCeti.reedMullerCode F (r : ℤ) m`. -/
def restrictTotalDegreeEvalEquiv (F : Type*) [Field F] [Fintype F] (m : ℕ) {r : ℕ}
    (hr : r < Fintype.card F) :
    MvPolynomial.restrictTotalDegree (Fin m) F r ≃ₗ[F] reedMullerCode F (r : ℤ) m :=
  (LinearEquiv.ofInjective
    ((evalFuncLinearMap F m).domRestrict (MvPolynomial.restrictTotalDegree (Fin m) F r))
    (injective_evalFuncLinearMap_restrictTotalDegree F m hr)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [LinearMap.range_domRestrict, map_restrictTotalDegree_evalFuncLinearMap]))

@[simp]
theorem coe_restrictTotalDegreeEvalEquiv_apply (F : Type*) [Field F] [Fintype F] (m : ℕ)
    {r : ℕ} (hr : r < Fintype.card F) (f : MvPolynomial.restrictTotalDegree (Fin m) F r) :
    (restrictTotalDegreeEvalEquiv F m hr f : (Fin m → F) → F) = evalFuncLinearMap F m f.val :=
  (rfl)

/-- In the low-degree regime `r < Fintype.card F`, the dimension of the generalized Reed–Muller
code `TauCeti.reedMullerCode F (r : ℤ) m` equals `(m + r).choose r`. -/
theorem finrank_reedMullerCode_of_lt_card (F : Type*) [Field F] [Fintype F] (m : ℕ) {r : ℕ}
    (hr : r < Fintype.card F) :
    Module.finrank F (reedMullerCode F (r : ℤ) m) = (m + r).choose r := by
  rw [← (restrictTotalDegreeEvalEquiv F m hr).finrank_eq,
    TauCeti.finrank_restrictTotalDegree (Fin m) F r, Fintype.card_fin, add_comm r m,
    Nat.choose_symm_add]

/-- When `r < q`, every $m$-tuple of natural numbers with sum at most `r` is automatically
$q$-reduced, so `#(TauCeti.reducedExponentsLE q (r : ℤ) m) = (m + r).choose r`. -/
theorem card_reducedExponentsLE_of_lt {q m r : ℕ} (hr : r < q) :
    #(reducedExponentsLE q (r : ℤ) m) = (m + r).choose r := by
  have hdeg_eq : ∀ s : Fin m →₀ ℕ, s.degree = ∑ j : Fin m, s j := fun s ↦
    Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)
  let e : {s : Fin m →₀ ℕ // s.degree ≤ r} ≃ {i // i ∈ reducedExponentsLE q (r : ℤ) m} :=
    { toFun := fun s ↦ ⟨s.val, mem_reducedExponentsLE_iff.mpr ⟨fun j ↦ by
          have hj : s.val j ≤ ∑ k : Fin m, s.val k :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          have hs := s.property; rw [hdeg_eq] at hs; omega,
        by have hs := s.property; rw [hdeg_eq] at hs; rw [← Nat.cast_sum]; exact Int.ofNat_le.mpr
            hs⟩⟩
      invFun := fun i ↦ ⟨Finsupp.equivFunOnFinite.symm i.val, by
        rw [hdeg_eq]
        have hi := (mem_reducedExponentsLE_iff.mp i.property).2
        rw [← Nat.cast_sum, Int.ofNat_le] at hi
        exact hi⟩
      left_inv := fun s ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply s.val)
      right_inv := fun i ↦ Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply i.val) }
  have hcard : #(reducedExponentsLE q (r : ℤ) m) =
      Nat.card {s : Fin m →₀ ℕ // s.degree ≤ r} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e.symm]
  rw [hcard,
    ← Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictTotalDegree (Fin m) ℚ r),
    TauCeti.finrank_restrictTotalDegree (Fin m) ℚ r, Fintype.card_fin, add_comm r m,
    Nat.choose_symm_add]

end LowDegree

/-! ### 2. Canonical reduced polynomial representative of a Reed–Muller codeword -/

section CanonicalRepresentative

/-- Evaluating the canonical reduced representative `((reducedMvPolyEvalEquiv F m).symm c).1`
via `TauCeti.evalFuncLinearMap F m` recovers `c`. -/
theorem evalFuncLinearMap_reducedMvPolyEvalEquiv_symm (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (c : (Fin m → F) → F) :
    evalFuncLinearMap F m ((reducedMvPolyEvalEquiv F m).symm c).val = c := by
  ext x
  rw [evalFuncLinearMap_apply]
  exact eval_reducedMvPolyEvalEquiv_symm F m c x

/-- Uniqueness of the reduced polynomial representative: any `f ∈ reducedMvPolySubmodule F m`
whose evaluation equals `c` must coincide with `((reducedMvPolyEvalEquiv F m).symm c).1`. -/
theorem eq_reducedMvPolyEvalEquiv_symm_of_eval_eq {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {f : MvPolynomial (Fin m) F} (hf : f ∈ reducedMvPolySubmodule F m) {c : (Fin m → F) → F}
    (heval : evalFuncLinearMap F m f = c) :
    f = ((reducedMvPolyEvalEquiv F m).symm c).val := by
  have heq : reducedMvPolyEvalEquiv F m ⟨f, hf⟩ = c := by
    ext x
    rw [reducedMvPolyEvalEquiv_apply, ← evalFuncLinearMap_apply]
    exact congrFun heval x
  exact congrArg Subtype.val ((LinearEquiv.eq_symm_apply (reducedMvPolyEvalEquiv F m)).mpr heq)

/-- For every `r : ℕ`, a word `c : (Fin m → F) → F` belongs to
`TauCeti.reedMullerCode F (r : ℤ) m` if and only if its canonical reduced polynomial
representative has total degree at most `r`. -/
theorem mem_reedMullerCode_iff_totalDegree_le {F : Type*} [Field F] [Fintype F] {m r : ℕ}
    {c : (Fin m → F) → F} :
    c ∈ reedMullerCode F (r : ℤ) m ↔
      ((reducedMvPolyEvalEquiv F m).symm c).val.totalDegree ≤ r := by
  constructor
  · intro hc
    rw [reedMullerCode_def] at hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨i, hi, rfl⟩
      rw [Finset.mem_coe, mem_reducedExponentsLE_iff, ← Nat.cast_sum, Int.ofNat_le] at hi
      let d : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm i
      have hd_red : MvPolynomial.monomial d (1 : F) ∈ reducedMvPolySubmodule F m := by
        rw [mem_reducedMvPolySubmodule_iff]
        intro d' hd' j
        have hd'_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
        subst hd'_eq
        exact hi.1 j
      have hd_eval : evalFuncLinearMap F m (MvPolynomial.monomial d 1) = monomialFun F i := by
        simpa [d] using evalFuncLinearMap_monomial_one F d
      rw [← eq_reducedMvPolyEvalEquiv_symm_of_eval_eq hd_red hd_eval]
      refine (MvPolynomial.totalDegree_monomial_le d (1 : F)).trans ?_
      have hsum : (d.sum fun _ e ↦ e) = ∑ j : Fin m, i j :=
        Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)
      exact hsum ▸ hi.2
    · simp
    · intro x y _ _ hx hy
      rw [map_add, Submodule.coe_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le hx hy)
    · intro a x _ hx
      rw [map_smul, Submodule.coe_smul_of_tower]
      exact MvPolynomial.totalDegree_smul_le a _ |>.trans hx
  · intro hdeg
    have hmem := eval_mem_reedMullerCode_of_totalDegree_le F hdeg
    rwa [evalFuncLinearMap_reducedMvPolyEvalEquiv_symm] at hmem

/-- Existential reduced-polynomial characterization of `TauCeti.reedMullerCode F (r : ℤ) m` for
`r : ℕ`: codewords are precisely the evaluations of reduced polynomials of total degree at most
`r`. -/
theorem mem_reedMullerCode_iff_exists_reducedMvPoly {F : Type*} [Field F] [Fintype F] {m r : ℕ}
    {c : (Fin m → F) → F} :
    c ∈ reedMullerCode F (r : ℤ) m ↔
      ∃ f ∈ reducedMvPolySubmodule F m, f.totalDegree ≤ r ∧ evalFuncLinearMap F m f = c := by
  rw [mem_reedMullerCode_iff_totalDegree_le]
  exact ⟨fun hdeg ↦ ⟨((reducedMvPolyEvalEquiv F m).symm c).val,
      ((reducedMvPolyEvalEquiv F m).symm c).property, hdeg,
      evalFuncLinearMap_reducedMvPolyEvalEquiv_symm F m c⟩,
    fun ⟨f, hf_red, hf_deg, hf_eval⟩ ↦
      eq_reducedMvPolyEvalEquiv_symm_of_eval_eq hf_red hf_eval ▸ hf_deg⟩

/-- Integer-order canonical representative characterization for nonnegative orders `0 ≤ r`. -/
theorem mem_reedMullerCode_int_iff_totalDegree_le {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {r : ℤ} (hr : 0 ≤ r) {c : (Fin m → F) → F} :
    c ∈ reedMullerCode F r m ↔
      (((reducedMvPolyEvalEquiv F m).symm c).val.totalDegree : ℤ) ≤ r := by
  lift r to ℕ using hr
  rw [mem_reedMullerCode_iff_totalDegree_le, Int.ofNat_le]

/-- Integer-order canonical representative characterization for every nonzero word `c ≠ 0`
(valid for all `r : ℤ`, including negative orders). -/
theorem mem_reedMullerCode_iff_totalDegree_le_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {m : ℕ} {r : ℤ} {c : (Fin m → F) → F} (hc : c ≠ 0) :
    c ∈ reedMullerCode F r m ↔
      (((reducedMvPolyEvalEquiv F m).symm c).val.totalDegree : ℤ) ≤ r := by
  rcases lt_or_ge r 0 with hr_neg | hr_nonneg
  · rw [reedMullerCode_of_neg F hr_neg m, Submodule.mem_bot]
    refine ⟨fun h0 ↦ absurd h0 hc, fun hle ↦ ?_⟩
    have hnonneg : (0 : ℤ) ≤ (((reducedMvPolyEvalEquiv F m).symm c).val.totalDegree : ℤ) :=
      Nat.cast_nonneg _
    omega
  · exact mem_reedMullerCode_int_iff_totalDegree_le hr_nonneg

end CanonicalRepresentative

/-! ### 3. Kasami–Lin–Peterson minimum distance bound and exact formula -/

section KasamiLinPeterson

/-- The Kasami–Lin–Peterson minimum distance formula for the generalized $q$-ary Reed–Muller code
of order $\nu = t(q - 1) + s$ ($0 \le s < q - 1$) in $m$ variables: equal to `1` when `m ≤ t`,
and `(q - s) * q ^ (m - t - 1)` when `t < m`. -/
def minDistFormula (q m t s : ℕ) : ℕ :=
  if m ≤ t then 1 else (q - s) * q ^ (m - t - 1)

/-- Definitional formula for `ReedMuller.minDistFormula`. -/
theorem minDistFormula_def (q m t s : ℕ) :
    minDistFormula q m t s = if m ≤ t then 1 else (q - s) * q ^ (m - t - 1) :=
  (rfl)

@[simp]
theorem minDistFormula_of_le {q m t s : ℕ} (h : m ≤ t) :
    minDistFormula q m t s = 1 :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

@[simp]
theorem minDistFormula_of_lt {q m t s : ℕ} (h : t < m) :
    minDistFormula q m t s = (q - s) * q ^ (m - t - 1) :=
  ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt_of_ge hle)

/-- Whenever `s < q`, `ReedMuller.minDistFormula q m t s` is strictly positive. -/
theorem minDistFormula_pos {q m t s : ℕ} (hs : s < q) :
    0 < minDistFormula q m t s := by
  rw [minDistFormula_def]
  split_ifs with hmt
  · omega
  · exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

private lemma hammingNorm_evalFuncLinearMap_eq {F : Type*} [CommSemiring F] [Fintype F]
    [DecidableEq F] (m : ℕ) (f : MvPolynomial (Fin m) F) :
    hammingNorm (evalFuncLinearMap F m f) =
      #(Finset.univ.filter fun x : Fin m → F ↦ MvPolynomial.eval x f ≠ 0) := by
  simp only [hammingNorm, evalFuncLinearMap_apply]

private lemma one_le_hammingNorm_evalFuncLinearMap {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} {f : MvPolynomial (Fin m) F}
    (hf_red : f ∈ reducedMvPolySubmodule F m) (hf0 : f ≠ 0) :
    1 ≤ hammingNorm (evalFuncLinearMap F m f) := by
  refine Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr fun heval0 ↦ hf0 ?_)
  have heq : reducedMvPolyEvalEquiv F m ⟨f, hf_red⟩ = 0 := by
    ext x
    rw [reducedMvPolyEvalEquiv_apply, ← evalFuncLinearMap_apply]
    exact congrFun heval0 x
  exact congrArg Subtype.val ((reducedMvPolyEvalEquiv F m).injective
    (heq.trans (map_zero _).symm))

private lemma card_eval_ne_zero_univariate {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Q : Polynomial F} (hQ : Q ≠ 0) :
    Fintype.card F - Q.natDegree ≤
      #(Finset.univ.filter fun x₀ : F ↦ Q.eval x₀ ≠ 0) := by
  let Z : Finset F := Finset.univ.filter fun x₀ : F ↦ Q.eval x₀ = 0
  have hpart : #(Finset.univ.filter fun x₀ : F ↦ Q.eval x₀ ≠ 0) + #Z = Fintype.card F := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset F)) (fun x₀ : F ↦ Q.eval x₀ = 0)
    simpa [Z, add_comm] using hsum
  have hZ_sub : Z.val ≤ Q.roots := by
    rw [Multiset.le_iff_subset Z.nodup]
    intro x₀ hx₀
    have hx₀_mem : x₀ ∈ Z := hx₀
    rw [Polynomial.mem_roots hQ]
    exact (Finset.mem_filter.mp hx₀_mem).2
  have hZ_le : #Z ≤ Q.natDegree :=
    (Multiset.card_le_card hZ_sub).trans (Polynomial.card_roots' Q)
  omega

private lemma hammingNorm_eval_finSucc_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m' : ℕ} (f : MvPolynomial (Fin (m' + 1)) F) :
    hammingNorm (evalFuncLinearMap F m' (MvPolynomial.finSuccEquiv F m' f).leadingCoeff) *
        (Fintype.card F - (MvPolynomial.finSuccEquiv F m' f).natDegree) ≤
      hammingNorm (evalFuncLinearMap F (m' + 1) f) := by
  let P := MvPolynomial.finSuccEquiv F m' f
  let e := P.natDegree
  let g := P.leadingCoeff
  let Sg : Finset (Fin m' → F) := Finset.univ.filter fun x' ↦ MvPolynomial.eval x' g ≠ 0
  let T : (Fin m' → F) → Finset F :=
    fun x' ↦ Finset.univ.filter fun x₀ ↦ MvPolynomial.eval (Fin.cons x₀ x') f ≠ 0
  let emb : (Σ _ : Fin m' → F, F) ↪ (Fin (m' + 1) → F) :=
    { toFun := fun p ↦ Fin.cons p.2 p.1
      inj' := fun p₁ p₂ h ↦ by
        have h0 : p₁.2 = p₂.2 := by simpa using congrFun h 0
        have htail : p₁.1 = p₂.1 := by simpa using congrArg Fin.tail h
        cases p₁; cases p₂; cases h0; cases htail; rfl }
  have hsub : (Sg.sigma T).map emb ⊆
      Finset.univ.filter (fun x : Fin (m' + 1) → F ↦ MvPolynomial.eval x f ≠ 0) := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨⟨x', x₀⟩, hp, rfl⟩
    have hx₀ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
  have hcard_le : ∑ x' ∈ Sg, #(T x') ≤ hammingNorm (evalFuncLinearMap F (m' + 1) f) := by
    rw [hammingNorm_evalFuncLinearMap_eq, ← Finset.card_sigma, ← Finset.card_map emb]
    exact Finset.card_le_card hsub
  have hfiber : ∀ x' ∈ Sg, Fintype.card F - e ≤ #(T x') := by
    intro x' hx'
    have hg_ne : MvPolynomial.eval x' g ≠ 0 := (Finset.mem_filter.mp hx').2
    let Q : Polynomial F := P.map (MvPolynomial.eval x')
    have hQ_coeff : Q.coeff e ≠ 0 := by
      rw [Polynomial.coeff_map]
      exact hg_ne
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hQ_coeff (by simp [h0])
    have hT_eq : T x' = Finset.univ.filter (fun x₀ : F ↦ Q.eval x₀ ≠ 0) := by
      ext x₀
      simp [T, Q, P, MvPolynomial.eval_eq_eval_mv_eval']
    rw [hT_eq]
    have hdeg_le : Q.natDegree ≤ e := Polynomial.natDegree_map_le
    exact (Nat.sub_le_sub_left hdeg_le (Fintype.card F)).trans
      (card_eval_ne_zero_univariate hQ_ne)
  calc
    hammingNorm (evalFuncLinearMap F m' g) * (Fintype.card F - e)
      = #Sg * (Fintype.card F - e) := by rw [hammingNorm_evalFuncLinearMap_eq]
    _ = ∑ _x' ∈ Sg, (Fintype.card F - e) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x' ∈ Sg, #(T x') := Finset.sum_le_sum hfiber
    _ ≤ hammingNorm (evalFuncLinearMap F (m' + 1) f) := hcard_le

/-- **Kasami–Lin–Peterson polynomial non-vanishing lower bound**: let `q = Fintype.card F` and
write `ν ≤ m * (q - 1)` as `ν = t * (q - 1) + s` with `s < q - 1`. Every nonzero reduced
polynomial `f ∈ TauCeti.reducedMvPolySubmodule F m` of total degree at most `ν` satisfies
`ReedMuller.minDistFormula q m t s ≤ hammingNorm (TauCeti.evalFuncLinearMap F m f)`. -/
theorem le_hammingNorm_evalFuncLinearMap {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m ν t s : ℕ} (hν_le : ν ≤ m * (Fintype.card F - 1))
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {f : MvPolynomial (Fin m) F} (hf_red : f ∈ reducedMvPolySubmodule F m) (hf0 : f ≠ 0)
    (hf_deg : f.totalDegree ≤ ν) :
    minDistFormula (Fintype.card F) m t s ≤ hammingNorm (evalFuncLinearMap F m f) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  induction m generalizing ν t s with
  | zero =>
    rw [minDistFormula_of_le (Nat.zero_le t)]
    exact one_le_hammingNorm_evalFuncLinearMap hf_red hf0
  | succ m' ih =>
    by_cases hmt : m' + 1 ≤ t
    · rw [minDistFormula_of_le hmt]
      exact one_le_hammingNorm_evalFuncLinearMap hf_red hf0
    · have htm' : t ≤ m' := by omega
      rw [minDistFormula_of_lt (show t < m' + 1 by omega)]
      have hsub_exp : m' + 1 - t - 1 = m' - t := by omega
      rw [hsub_exp]
      let P := MvPolynomial.finSuccEquiv F m' f
      let e := P.natDegree
      let g := P.leadingCoeff
      have hP0 : P ≠ 0 :=
        (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.finSuccEquiv F m')).mpr hf0
      have hg0 : g ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      have he_lt : e < Fintype.card F := by
        change (MvPolynomial.finSuccEquiv F m' f).natDegree < Fintype.card F
        rw [MvPolynomial.natDegree_finSuccEquiv]
        exact (mem_reducedMvPolySubmodule_iff_degreeOf_lt.mp hf_red) 0
      have hg_red : g ∈ reducedMvPolySubmodule F m' := by
        rw [mem_reducedMvPolySubmodule_iff]
        intro d hd j
        have hd_cons : d.cons e ∈ f.support :=
          (MvPolynomial.mem_support_coeff_finSuccEquiv (f := f) (i := e) (m := d)).mp hd
        simpa using (mem_reducedMvPolySubmodule_iff.mp hf_red) (d.cons e) hd_cons j.succ
      have hg_deg_add : g.totalDegree + e ≤ f.totalDegree :=
        MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f e hg0
      have he_le_ν : e ≤ ν := by omega
      have hg_deg : g.totalDegree ≤ ν - e := by omega
      have hrec : hammingNorm (evalFuncLinearMap F m' g) * (Fintype.card F - e) ≤
          hammingNorm (evalFuncLinearMap F (m' + 1) f) :=
        hammingNorm_eval_finSucc_ge f
      rcases le_or_gt e s with he_le_s | hs_lt_e
      · rcases eq_or_lt_of_le htm' with rfl | ht_lt_m'
        · have hg_pos : 1 ≤ hammingNorm (evalFuncLinearMap F t g) :=
            one_le_hammingNorm_evalFuncLinearMap hg_red hg0
          calc
            (Fintype.card F - s) * Fintype.card F ^ (t - t)
              = Fintype.card F - s := by simp
            _ ≤ 1 * (Fintype.card F - e) := by omega
            _ ≤ hammingNorm (evalFuncLinearMap F t g) * (Fintype.card F - e) :=
              Nat.mul_le_mul_right _ hg_pos
            _ ≤ hammingNorm (evalFuncLinearMap F (t + 1) f) := hrec
        · have hν'_le : ν - e ≤ m' * (Fintype.card F - 1) := by
            have h1 : t + 1 ≤ m' := ht_lt_m'
            have h2 : (t + 1) * (Fintype.card F - 1) ≤ m' * (Fintype.card F - 1) :=
              Nat.mul_le_mul_right _ h1
            have h3 : (t + 1) * (Fintype.card F - 1) =
                t * (Fintype.card F - 1) + (Fintype.card F - 1) := Nat.succ_mul t _
            omega
          have hih := ih hν'_le (t := t) (s := s - e) (by omega) (by omega) hg_red hg0 hg_deg
          rw [minDistFormula_of_lt ht_lt_m'] at hih
          have hpow : Fintype.card F ^ (m' - t) =
              Fintype.card F * Fintype.card F ^ (m' - t - 1) := by
            conv_lhs => rw [show m' - t = (m' - t - 1) + 1 by omega, pow_succ']
          have hfactor : (Fintype.card F - s) * Fintype.card F ≤
              (Fintype.card F - (s - e)) * (Fintype.card F - e) := by
            zify [show s ≤ Fintype.card F by omega, show s - e ≤ Fintype.card F by omega,
              he_le_s, show e ≤ Fintype.card F by omega]
            nlinarith
          calc
            (Fintype.card F - s) * Fintype.card F ^ (m' - t)
              = ((Fintype.card F - s) * Fintype.card F) * Fintype.card F ^ (m' - t - 1) := by
                rw [hpow, mul_assoc]
            _ ≤ ((Fintype.card F - (s - e)) * (Fintype.card F - e)) *
                  Fintype.card F ^ (m' - t - 1) := Nat.mul_le_mul_right _ hfactor
            _ = (Fintype.card F - (s - e)) * Fintype.card F ^ (m' - t - 1) *
                  (Fintype.card F - e) := by ring
            _ ≤ hammingNorm (evalFuncLinearMap F m' g) * (Fintype.card F - e) :=
              Nat.mul_le_mul_right _ hih
            _ ≤ hammingNorm (evalFuncLinearMap F (m' + 1) f) := hrec
      · have ht_pos : 1 ≤ t := by
          by_contra ht0
          have ht_eq : t = 0 := by omega
          subst ht_eq
          omega
        let s' := Fintype.card F - 1 + s - e
        have hs'_lt : s' < Fintype.card F - 1 := by omega
        have hν'_eq : ν - e = (t - 1) * (Fintype.card F - 1) + s' := by
          have hmul : t * (Fintype.card F - 1) =
              (t - 1) * (Fintype.card F - 1) + (Fintype.card F - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel ht_pos, Nat.add_mul, one_mul]
          omega
        have ht'_lt : t - 1 < m' := by omega
        have hν'_le : ν - e ≤ m' * (Fintype.card F - 1) := by
          have h1 : (t - 1 + 1) * (Fintype.card F - 1) ≤ m' * (Fintype.card F - 1) :=
            Nat.mul_le_mul_right _ ht'_lt
          have h2 : (t - 1 + 1) * (Fintype.card F - 1) =
              (t - 1) * (Fintype.card F - 1) + (Fintype.card F - 1) := Nat.succ_mul _ _
          omega
        have hih := ih hν'_le (t := t - 1) (s := s') hν'_eq hs'_lt hg_red hg0 hg_deg
        rw [minDistFormula_of_lt ht'_lt] at hih
        have hexp_eq : m' - (t - 1) - 1 = m' - t := by omega
        have hqs' : Fintype.card F - s' = e - s + 1 := by omega
        rw [hexp_eq, hqs'] at hih
        have hfactor : Fintype.card F - s ≤ (e - s + 1) * (Fintype.card F - e) := by
          zify [show s ≤ Fintype.card F by omega, show s ≤ e by omega,
            show e ≤ Fintype.card F by omega]
          have he_q : (e : ℤ) ≤ (Fintype.card F : ℤ) - 1 := by omega
          nlinarith
        calc
          (Fintype.card F - s) * Fintype.card F ^ (m' - t)
            ≤ ((e - s + 1) * (Fintype.card F - e)) * Fintype.card F ^ (m' - t) :=
              Nat.mul_le_mul_right _ hfactor
          _ = (e - s + 1) * Fintype.card F ^ (m' - t) * (Fintype.card F - e) := by ring
          _ ≤ hammingNorm (evalFuncLinearMap F m' g) * (Fintype.card F - e) :=
            Nat.mul_le_mul_right _ hih
          _ ≤ hammingNorm (evalFuncLinearMap F (m' + 1) f) := hrec

/-- Zero-locus upper bound corresponding to `ReedMuller.le_hammingNorm_evalFuncLinearMap`: any
nonzero reduced polynomial `f` in `m` variables over `F` of total degree at most
`ν = t * (q - 1) + s` (`s < q - 1`, `ν ≤ m * (q - 1)`) has at most
`q ^ m - minDistFormula q m t s` zeros in `Fin m → F`. -/
theorem card_eval_eq_zero_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m ν t s : ℕ} (hν_le : ν ≤ m * (Fintype.card F - 1))
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {f : MvPolynomial (Fin m) F} (hf_red : f ∈ reducedMvPolySubmodule F m) (hf0 : f ≠ 0)
    (hf_deg : f.totalDegree ≤ ν) :
    #(Finset.univ.filter fun x : Fin m → F ↦ MvPolynomial.eval x f = 0) ≤
      Fintype.card F ^ m - minDistFormula (Fintype.card F) m t s := by
  have hwt := le_hammingNorm_evalFuncLinearMap hν_le hν_eq hs hf_red hf0 hf_deg
  have hpart :
      #(Finset.univ.filter fun x : Fin m → F ↦ MvPolynomial.eval x f = 0) +
        hammingNorm (evalFuncLinearMap F m f) =
      Fintype.card F ^ m := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → F))) (fun x : Fin m → F ↦ MvPolynomial.eval x f = 0)
    simpa [hammingNorm_evalFuncLinearMap_eq] using hsum
  omega

/-- Every nonzero codeword `c ∈ TauCeti.reedMullerCode F (ν : ℤ) m` with `ν ≤ m * (q - 1)`,
`ν = t * (q - 1) + s`, and `s < q - 1` has Hamming weight at least `minDistFormula q m t s`. -/
theorem le_hammingNorm_of_mem_reedMullerCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m ν t s : ℕ} (hν_le : ν ≤ m * (Fintype.card F - 1))
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {c : (Fin m → F) → F} (hc : c ∈ reedMullerCode F (ν : ℤ) m) (hc0 : c ≠ 0) :
    minDistFormula (Fintype.card F) m t s ≤ hammingNorm c := by
  let f := (reducedMvPolyEvalEquiv F m).symm c
  have hf_deg : f.val.totalDegree ≤ ν := mem_reedMullerCode_iff_totalDegree_le.mp hc
  have hf0 : f.val ≠ 0 := fun h0 ↦ hc0 <| by
    rw [← evalFuncLinearMap_reducedMvPolyEvalEquiv_symm F m c]
    exact (congrArg (evalFuncLinearMap F m) h0).trans (map_zero _)
  have hbound := le_hammingNorm_evalFuncLinearMap hν_le hν_eq hs f.property hf0 hf_deg
  rwa [evalFuncLinearMap_reducedMvPolyEvalEquiv_symm] at hbound

/-! ### 4. Explicit minimum-weight polynomial and exact `Set.hammingMinDist` -/

/-- Standard model minimum-weight polynomial in `m` variables over a finite field `F` ($q = |F|$):
when `t < m`, the product `(∏ i : Fin t, (1 - X_i ^ (q - 1))) * (∏ a ∈ A, (X_t - a))`, and when
`m ≤ t`, the point-indicator product `∏ i : Fin m, (1 - X_i ^ (q - 1))`. -/
def modelMinWeightPoly (F : Type*) [Field F] [Fintype F] (m t : ℕ) (A : Finset F) :
    MvPolynomial (Fin m) F :=
  if htm : t < m then
    (∏ i : Fin t,
        (1 - (MvPolynomial.X ⟨i.val, i.isLt.trans htm⟩ : MvPolynomial (Fin m) F) ^
          (Fintype.card F - 1))) *
      ∏ a ∈ A, (MvPolynomial.X ⟨t, htm⟩ - MvPolynomial.C a)
  else
    ∏ i : Fin m,
      (1 - (MvPolynomial.X i : MvPolynomial (Fin m) F) ^ (Fintype.card F - 1))

/-- Definitional formula for `ReedMuller.modelMinWeightPoly`. -/
theorem modelMinWeightPoly_def (F : Type*) [Field F] [Fintype F] (m t : ℕ) (A : Finset F) :
    modelMinWeightPoly F m t A =
      if htm : t < m then
        (∏ i : Fin t,
            (1 - (MvPolynomial.X ⟨i.val, i.isLt.trans htm⟩ : MvPolynomial (Fin m) F) ^
              (Fintype.card F - 1))) *
          ∏ a ∈ A, (MvPolynomial.X ⟨t, htm⟩ - MvPolynomial.C a)
      else
        ∏ i : Fin m,
          (1 - (MvPolynomial.X i : MvPolynomial (Fin m) F) ^ (Fintype.card F - 1)) :=
  (rfl)

@[simp]
theorem modelMinWeightPoly_of_lt (F : Type*) [Field F] [Fintype F] {m t : ℕ} (htm : t < m)
    (A : Finset F) :
    modelMinWeightPoly F m t A =
      (∏ i : Fin t,
          (1 - (MvPolynomial.X ⟨i.val, i.isLt.trans htm⟩ : MvPolynomial (Fin m) F) ^
            (Fintype.card F - 1))) *
        ∏ a ∈ A, (MvPolynomial.X ⟨t, htm⟩ - MvPolynomial.C a) := by
  rw [modelMinWeightPoly_def, dite_eq_left_of_eq_true (eq_true htm)]

@[simp]
theorem modelMinWeightPoly_of_le (F : Type*) [Field F] [Fintype F] {m t : ℕ} (hmt : m ≤ t)
    (A : Finset F) :
    modelMinWeightPoly F m t A =
      ∏ i : Fin m,
        (1 - (MvPolynomial.X i : MvPolynomial (Fin m) F) ^ (Fintype.card F - 1)) := by
  rw [modelMinWeightPoly_def, dite_eq_right_of_eq_false (eq_false (not_lt_of_ge hmt))]

private lemma totalDegree_finset_prod_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → MvPolynomial σ R) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_one_sub_X_pow_le {F : Type*} [Field F] {m : ℕ} (j : Fin m) (d : ℕ) :
    (1 - (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ d).totalDegree ≤ d := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  simp

private lemma totalDegree_X_sub_C_le {F : Type*} [Field F] {m : ℕ} (j : Fin m) (a : F) :
    ((MvPolynomial.X j : MvPolynomial (Fin m) F) - MvPolynomial.C a).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;> simp

/-- When `t < m`, `ReedMuller.modelMinWeightPoly F m t A` has total degree at most
`t * (Fintype.card F - 1) + #A`. -/
theorem totalDegree_modelMinWeightPoly_le_of_lt (F : Type*) [Field F] [Fintype F] {m t : ℕ}
    (htm : t < m) (A : Finset F) :
    (modelMinWeightPoly F m t A).totalDegree ≤ t * (Fintype.card F - 1) + #A := by
  rw [modelMinWeightPoly_of_lt F htm A]
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_finset_prod_le Finset.univ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ totalDegree_one_sub_X_pow_le _ _).trans ?_
    simp
  · refine (totalDegree_finset_prod_le A _).trans ?_
    refine (Finset.sum_le_sum fun a _ ↦ totalDegree_X_sub_C_le _ a).trans ?_
    simp

/-- When `m ≤ t`, `ReedMuller.modelMinWeightPoly F m t A` has total degree at most
`m * (Fintype.card F - 1)`. -/
theorem totalDegree_modelMinWeightPoly_le_of_le (F : Type*) [Field F] [Fintype F] {m t : ℕ}
    (hmt : m ≤ t) (A : Finset F) :
    (modelMinWeightPoly F m t A).totalDegree ≤ m * (Fintype.card F - 1) := by
  rw [modelMinWeightPoly_of_le F hmt A]
  refine (totalDegree_finset_prod_le Finset.univ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ totalDegree_one_sub_X_pow_le _ _).trans ?_
  simp

/-- When `ν = t * (q - 1) + #A`, the evaluation of `ReedMuller.modelMinWeightPoly F m t A`
belongs to `TauCeti.reedMullerCode F (ν : ℤ) m`. -/
theorem eval_modelMinWeightPoly_mem_reedMullerCode (F : Type*) [Field F] [Fintype F]
    {m ν t : ℕ} (A : Finset F) (hν_eq : ν = t * (Fintype.card F - 1) + #A) :
    evalFuncLinearMap F m (modelMinWeightPoly F m t A) ∈ reedMullerCode F (ν : ℤ) m := by
  refine eval_mem_reedMullerCode_of_totalDegree_le F ?_
  by_cases htm : t < m
  · exact (totalDegree_modelMinWeightPoly_le_of_lt F htm A).trans (le_of_eq hν_eq.symm)
  · have hmt : m ≤ t := le_of_not_gt htm
    have hmul : m * (Fintype.card F - 1) ≤ t * (Fintype.card F - 1) :=
      Nat.mul_le_mul_right _ hmt
    exact (totalDegree_modelMinWeightPoly_le_of_le F hmt A).trans (by omega)

private lemma one_sub_pow_card_sub_one_ne_zero_iff {F : Type*} [Field F] [Fintype F] (x : F) :
    1 - x ^ (Fintype.card F - 1) ≠ 0 ↔ x = 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (by omega), sub_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩
  · rw [FiniteField.pow_card_sub_one_eq_one x hx, sub_self]
    exact ⟨fun h ↦ absurd rfl h, fun h0 ↦ absurd h0 hx⟩

/-- Exact Hamming weight of the evaluation of `ReedMuller.modelMinWeightPoly F m t A`: for every
`m, t : ℕ` and every finite subset `A : Finset F`, its Hamming weight equals
`ReedMuller.minDistFormula (Fintype.card F) m t #A`. -/
theorem hammingNorm_evalFuncLinearMap_modelMinWeightPoly (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (m t : ℕ) (A : Finset F) :
    hammingNorm (evalFuncLinearMap F m (modelMinWeightPoly F m t A)) =
      minDistFormula (Fintype.card F) m t #A := by
  rw [hammingNorm_evalFuncLinearMap_eq]
  by_cases htm : t < m
  · rw [minDistFormula_of_lt htm]
    have hmem_iff : ∀ x : Fin m → F,
        MvPolynomial.eval x (modelMinWeightPoly F m t A) ≠ 0 ↔
          (∀ i : Fin t, x ⟨i.val, i.isLt.trans htm⟩ = 0) ∧ x ⟨t, htm⟩ ∈ Aᶜ := by
      intro x
      rw [modelMinWeightPoly_of_lt F htm A, map_mul, mul_ne_zero_iff, MvPolynomial.eval_prod,
        MvPolynomial.eval_prod, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff,
        Finset.mem_compl]
      refine and_congr ?_ ?_
      · refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
        · have hi := h i (Finset.mem_univ i)
          simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X] at hi
          exact (one_sub_pow_card_sub_one_ne_zero_iff _).mp hi
        · simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X]
          exact (one_sub_pow_card_sub_one_ne_zero_iff _).mpr (h i)
      · refine ⟨fun h ha ↦ h _ ha ?_, fun h a ha hsub ↦ h ?_⟩
        · simp
        · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hsub
          exact hsub ▸ ha
    let S := Finset.univ.filter fun x : Fin m → F ↦
      MvPolynomial.eval x (modelMinWeightPoly F m t A) ≠ 0
    change #S = (Fintype.card F - #A) * Fintype.card F ^ (m - t - 1)
    let e : ↥(Aᶜ) × (Fin (m - t - 1) → F) ≃ ↥S :=
      { toFun := fun ⟨u, z⟩ ↦
          ⟨fun j : Fin m ↦
            if hj_lt : j.val < t then 0
            else if hj_eq : j.val = t then u.val
            else z ⟨j.val - (t + 1), by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff _).mpr ⟨fun i ↦ by simp [i.isLt],
            by simp [u.property]⟩⟩⟩
        invFun := fun ⟨x, hx⟩ ↦
          let hx' := (hmem_iff x).mp (Finset.mem_filter.mp hx).2
          (⟨x ⟨t, htm⟩, hx'.2⟩, fun k : Fin (m - t - 1) ↦ x ⟨t + 1 + k.val, by omega⟩)
        left_inv := fun ⟨u, z⟩ ↦ by
          ext : 1
          · ext; simp
          · ext k
            have hnot_lt : ¬ t + 1 + k.val < t := by omega
            have hnot_eq : ¬ t + 1 + k.val = t := by omega
            have hsub : t + 1 + k.val - (t + 1) = k.val := by omega
            simp [hnot_lt, hnot_eq, hsub]
        right_inv := fun ⟨x, hx⟩ ↦ by
          have hx' := (hmem_iff x).mp (Finset.mem_filter.mp hx).2
          ext j
          change (if hj_lt : j.val < t then 0 else if hj_eq : j.val = t then x ⟨t, htm⟩
            else x ⟨t + 1 + (j.val - (t + 1)), _⟩) = x j
          split_ifs with hj_lt hj_eq
          · exact (hx'.1 ⟨j.val, hj_lt⟩).symm
          · congr 1; exact Fin.ext hj_eq.symm
          · congr 1; exact Fin.ext (by dsimp only; omega) }
    rw [← Fintype.card_coe, Fintype.card_congr e.symm, Fintype.card_prod, Fintype.card_coe,
      Finset.card_compl, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hmt : m ≤ t := le_of_not_gt htm
    rw [minDistFormula_of_le hmt]
    have hfilter : (Finset.univ.filter fun x : Fin m → F ↦
        MvPolynomial.eval x (modelMinWeightPoly F m t A) ≠ 0) = {(0 : Fin m → F)} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton, modelMinWeightPoly_of_le F hmt A]
      simp only [Finset.mem_univ, true_and, MvPolynomial.eval_prod, Finset.prod_ne_zero_iff,
        map_sub, map_one, map_pow, MvPolynomial.eval_X, one_sub_pow_card_sub_one_ne_zero_iff,
        forall_true_left]
      exact ⟨funext, fun h i ↦ congrFun h i⟩
    rw [hfilter, Finset.card_singleton]

/-- **Kasami–Lin–Peterson theorem (1968)**: for a finite field `F` of cardinality
`q = Fintype.card F` and parameters `ν ≤ m * (q - 1)` written as `ν = t * (q - 1) + s` with
`s < q - 1`, the minimum Hamming distance of the generalized Reed–Muller code
`TauCeti.reedMullerCode F (ν : ℤ) m` equals `ReedMuller.minDistFormula q m t s`. -/
theorem hammingMinDist_reedMullerCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m ν t s : ℕ} (hν_le : ν ≤ m * (Fintype.card F - 1))
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1) :
    (reedMullerCode F (ν : ℤ) m : Set ((Fin m → F) → F)).hammingMinDist =
      minDistFormula (Fintype.card F) m t s := by
  have hs_le : s ≤ #(Finset.univ : Finset F) := by
    rw [Finset.card_univ]; omega
  obtain ⟨A, -, hA_card⟩ := Finset.exists_subset_card_eq hs_le
  let c₀ := evalFuncLinearMap F m (modelMinWeightPoly F m t A)
  have hc₀_mem : c₀ ∈ reedMullerCode F (ν : ℤ) m :=
    eval_modelMinWeightPoly_mem_reedMullerCode F A (hA_card ▸ hν_eq)
  have hc₀_wt : hammingNorm c₀ = minDistFormula (Fintype.card F) m t s := by
    simpa [c₀, hA_card] using hammingNorm_evalFuncLinearMap_modelMinWeightPoly F m t A
  have hd_pos : 0 < minDistFormula (Fintype.card F) m t s :=
    minDistFormula_pos (by omega)
  have hc₀_ne : c₀ ≠ 0 := hammingNorm_pos_iff.mp (hc₀_wt.symm ▸ hd_pos)
  have hle : (reedMullerCode F (ν : ℤ) m : Set ((Fin m → F) → F)).hammingMinDist ≤
      minDistFormula (Fintype.card F) m t s :=
    hc₀_wt ▸ Set.hammingMinDist_le_hammingNorm (reedMullerCode F (ν : ℤ) m).zero_mem hc₀_mem
      hc₀_ne
  have hne_bot : (reedMullerCode F (ν : ℤ) m).toAddSubgroup ≠ ⊥ := by
    intro hbot
    exact hc₀_ne ((AddSubgroup.mem_bot.mp (hbot ▸ hc₀_mem)))
  have hge : minDistFormula (Fintype.card F) m t s ≤
      (reedMullerCode F (ν : ℤ) m : Set ((Fin m → F) → F)).hammingMinDist :=
    (Set.le_hammingMinDist_iff_hammingNorm (E := (reedMullerCode F (ν : ℤ) m).toAddSubgroup)
      hne_bot).mpr fun c hc hc0 ↦ le_hammingNorm_of_mem_reedMullerCode hν_le hν_eq hs hc hc0
  exact le_antisymm hle hge

/-- Quotient-remainder form of `ReedMuller.hammingMinDist_reedMullerCode` for any
`ν ≤ m * (Fintype.card F - 1)`. -/
theorem hammingMinDist_reedMullerCode_eq_div_mod (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {m ν : ℕ} (hν : ν ≤ m * (Fintype.card F - 1)) :
    (reedMullerCode F (ν : ℤ) m : Set ((Fin m → F) → F)).hammingMinDist =
      minDistFormula (Fintype.card F) m
        (ν / (Fintype.card F - 1)) (ν % (Fintype.card F - 1)) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hdiv :
      ν = (ν / (Fintype.card F - 1)) * (Fintype.card F - 1) +
        ν % (Fintype.card F - 1) := by
    have h := Nat.div_add_mod ν (Fintype.card F - 1)
    linarith [mul_comm (Fintype.card F - 1) (ν / (Fintype.card F - 1))]
  exact hammingMinDist_reedMullerCode F hν hdiv (Nat.mod_lt ν (by omega))

/-- In the saturated top-order regime `(m * (Fintype.card F - 1) : ℤ) ≤ r`, the generalized
Reed–Muller code `TauCeti.reedMullerCode F r m` equals `⊤` and has minimum Hamming
distance `1`. -/
theorem hammingMinDist_reedMullerCode_of_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {r : ℤ} (hr : (m * (Fintype.card F - 1) : ℤ) ≤ r) :
    (reedMullerCode F r m : Set ((Fin m → F) → F)).hammingMinDist = 1 := by
  have heq : reedMullerCode F r m = reedMullerCode F ((m * (Fintype.card F - 1) : ℕ) : ℤ) m := by
    rw [reedMullerCode_eq_top_of_le F hr, reedMullerCode_eq_top_of_le F]
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    simp [Nat.cast_sub hq]
  rw [heq]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [hammingMinDist_reedMullerCode F (le_refl _) (t := m) (s := 0) (by simp) (by omega),
    minDistFormula_of_le le_rfl]

end KasamiLinPeterson

/-! ### 5. Ore's inequality (`ν < Fintype.card F`) and binary specialization -/

section OreAndBinary

/-- **Ore's polynomial non-vanishing bound**: when `1 ≤ m` and `ν < Fintype.card F`, every nonzero
multivariate polynomial `f : MvPolynomial (Fin m) F` of total degree at most `ν` evaluates to a
nonzero function of Hamming weight at least `(Fintype.card F - ν) * Fintype.card F ^ (m - 1)`. -/
theorem le_hammingNorm_evalFuncLinearMap_of_lt_card {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m ν : ℕ} (hm : 1 ≤ m) (hν : ν < Fintype.card F)
    {f : MvPolynomial (Fin m) F} (hf0 : f ≠ 0) (hf_deg : f.totalDegree ≤ ν) :
    (Fintype.card F - ν) * Fintype.card F ^ (m - 1) ≤
      hammingNorm (evalFuncLinearMap F m f) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hf_red : f ∈ reducedMvPolySubmodule F m :=
    mem_reducedMvPolySubmodule_of_totalDegree_lt hν hf_deg
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hν) with hν_lt | rfl
  · have hν_le : ν ≤ m * (Fintype.card F - 1) := by
      have h1 : 1 * (Fintype.card F - 1) ≤ m * (Fintype.card F - 1) :=
        Nat.mul_le_mul_right _ hm
      omega
    have hbound := le_hammingNorm_evalFuncLinearMap hν_le (t := 0) (s := ν) (by simp) hν_lt
      hf_red hf0 hf_deg
    simpa [minDistFormula_of_lt (show 0 < m by omega)] using hbound
  · have hν_le : Fintype.card F - 1 ≤ m * (Fintype.card F - 1) := by
      simpa using Nat.mul_le_mul_right (Fintype.card F - 1) hm
    have hbound := le_hammingNorm_evalFuncLinearMap hν_le (t := 1) (s := 0) (by simp) (by omega)
      hf_red hf0 hf_deg
    have hsub1 : Fintype.card F - (Fintype.card F - 1) = 1 := by omega
    rw [hsub1, one_mul]
    rcases eq_or_lt_of_le hm with rfl | hm_gt
    · simpa using hbound
    · rw [minDistFormula_of_lt hm_gt, Nat.sub_zero] at hbound
      have hpow : Fintype.card F * Fintype.card F ^ (m - 1 - 1) = Fintype.card F ^ (m - 1) := by
        conv_rhs => rw [show m - 1 = (m - 1 - 1) + 1 by omega, pow_succ']
      rwa [hpow] at hbound

/-- **Ore–Schwartz–Zippel zero-locus bound**: when `1 ≤ m` and `ν < Fintype.card F`, every nonzero
polynomial `f : MvPolynomial (Fin m) F` of total degree at most `ν` vanishes at no more than
`ν * Fintype.card F ^ (m - 1)` points of `Fin m → F`. -/
theorem card_eval_eq_zero_le_of_lt_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m ν : ℕ} (hm : 1 ≤ m) (hν : ν < Fintype.card F)
    {f : MvPolynomial (Fin m) F} (hf0 : f ≠ 0) (hf_deg : f.totalDegree ≤ ν) :
    #(Finset.univ.filter fun x : Fin m → F ↦ MvPolynomial.eval x f = 0) ≤
      ν * Fintype.card F ^ (m - 1) := by
  have hwt := le_hammingNorm_evalFuncLinearMap_of_lt_card hm hν hf0 hf_deg
  have hpart :
      #(Finset.univ.filter fun x : Fin m → F ↦ MvPolynomial.eval x f = 0) +
        hammingNorm (evalFuncLinearMap F m f) =
      Fintype.card F ^ m := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → F))) (fun x : Fin m → F ↦ MvPolynomial.eval x f = 0)
    simpa [hammingNorm_evalFuncLinearMap_eq] using hsum
  have hpow : Fintype.card F ^ m =
      (Fintype.card F - ν) * Fintype.card F ^ (m - 1) + ν * Fintype.card F ^ (m - 1) := by
    rw [← add_mul, Nat.sub_add_cancel (le_of_lt hν)]
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

/-- **Ore's exact minimum distance formula**: when `1 ≤ m` and `ν < Fintype.card F`, the minimum
Hamming distance of `TauCeti.reedMullerCode F (ν : ℤ) m` equals
`(Fintype.card F - ν) * Fintype.card F ^ (m - 1)`. -/
theorem hammingMinDist_reedMullerCode_of_lt_card (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m ν : ℕ} (hm : 1 ≤ m) (hν : ν < Fintype.card F) :
    (reedMullerCode F (ν : ℤ) m : Set ((Fin m → F) → F)).hammingMinDist =
      (Fintype.card F - ν) * Fintype.card F ^ (m - 1) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hν) with hν_lt | rfl
  · have hν_le : ν ≤ m * (Fintype.card F - 1) := by
      have h1 : 1 * (Fintype.card F - 1) ≤ m * (Fintype.card F - 1) :=
        Nat.mul_le_mul_right _ hm
      omega
    rw [hammingMinDist_reedMullerCode F hν_le (t := 0) (s := ν) (by simp) hν_lt,
      minDistFormula_of_lt (show 0 < m by omega), Nat.sub_zero]
  · have hν_le : Fintype.card F - 1 ≤ m * (Fintype.card F - 1) := by
      simpa using Nat.mul_le_mul_right (Fintype.card F - 1) hm
    rw [hammingMinDist_reedMullerCode F hν_le (t := 1) (s := 0) (by simp) (by omega)]
    have hsub1 : Fintype.card F - (Fintype.card F - 1) = 1 := by omega
    rw [hsub1, one_mul]
    rcases eq_or_lt_of_le hm with rfl | hm_gt
    · simp
    · rw [minDistFormula_of_lt hm_gt, Nat.sub_zero]
      conv_rhs => rw [show m - 1 = (m - 1 - 1) + 1 by omega, pow_succ']

/-- **Classical binary Reed–Muller minimum distance**: for every `r ≤ m`, the binary Reed–Muller
code `TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m` has minimum Hamming distance `2 ^ (m - r)`. -/
theorem hammingMinDist_reedMullerCode_zmod_two {m r : ℕ} (hr : r ≤ m) :
    (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist =
      2 ^ (m - r) := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hr_le : r ≤ m * (Fintype.card (ZMod 2) - 1) := by simp [hcard, hr]
  rw [hammingMinDist_reedMullerCode (ZMod 2) hr_le (t := r) (s := 0) (by simp [hcard])
    (by simp [hcard]), hcard]
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  · rw [minDistFormula_of_lt hlt, Nat.sub_zero]
    conv_rhs => rw [show m - r = (m - r - 1) + 1 by omega, pow_succ']

end OreAndBinary

/-! ### 6. Concrete witnesses over `ZMod 2` and `ZMod 3` -/

section Witnesses

/-- Over $\mathbb{F}_2$ in $m = 3$ variables, the first-order binary Reed–Muller code
$\mathcal{R}_2(1, 3)$ (the $[8, 4, 4]_2$ extended Hamming code) has dimension $4$. -/
theorem finrank_reedMullerCode_zmod_two_one_three :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) 1 3) = 4 := by
  simpa using finrank_reedMullerCode_of_lt_card (ZMod 2) 3 (r := 1) (by decide)

/-- Over $\mathbb{F}_2$ in $m = 3$ variables, the first-order binary Reed–Muller code
$\mathcal{R}_2(1, 3)$ has minimum Hamming distance $4$. -/
theorem hammingMinDist_reedMullerCode_zmod_two_one_three :
    (reedMullerCode (ZMod 2) 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist = 4 := by
  simpa using hammingMinDist_reedMullerCode_zmod_two (m := 3) (r := 1) (by omega)

/-- Over $\mathbb{F}_3$ in $m = 2$ variables, the first-order ternary Reed–Muller code
$\mathcal{R}_3(1, 2)$ lies in the low-degree regime $r = 1 < 3$ and has dimension
$\binom{2 + 1}{1} = 3$. -/
theorem finrank_reedMullerCode_zmod_three_one_two :
    Module.finrank (ZMod 3) (reedMullerCode (ZMod 3) 1 2) = 3 := by
  simpa using finrank_reedMullerCode_of_lt_card (ZMod 3) 2 (r := 1) (by decide)

/-- Over $\mathbb{F}_3$ in $m = 2$ variables, Ore's formula gives minimum Hamming distance
$(3 - 1) \cdot 3^{2 - 1} = 6$ for the $[9, 3, 6]_3$ code $\mathcal{R}_3(1, 2)$. -/
theorem hammingMinDist_reedMullerCode_zmod_three_one_two :
    (reedMullerCode (ZMod 3) 1 2 : Set ((Fin 2 → ZMod 3) → ZMod 3)).hammingMinDist = 6 := by
  have h := hammingMinDist_reedMullerCode_of_lt_card (ZMod 3) (m := 2) (ν := 1) (by omega)
    (by decide)
  simpa [ZMod.card] using h

/-- Over $\mathbb{F}_3$ in $m = 2$ variables at order $\nu = 3 = 1 \cdot (3 - 1) + 1$
($t = 1, s = 1$), the Kasami–Lin–Peterson formula gives minimum Hamming distance
$(3 - 1) \cdot 3^{2 - 1 - 1} = 2$ for $\mathcal{R}_3(3, 2)$. -/
theorem hammingMinDist_reedMullerCode_zmod_three_three_two :
    (reedMullerCode (ZMod 3) 3 2 : Set ((Fin 2 → ZMod 3) → ZMod 3)).hammingMinDist = 2 := by
  have h := hammingMinDist_reedMullerCode (ZMod 3) (m := 2) (ν := 3) (t := 1) (s := 1)
    (by decide) (by decide) (by decide)
  simpa [ZMod.card] using h

end Witnesses

end ReedMuller
