module

public import PaperLib.Combinatorics.Matroid.UniformTutte
public import PaperLib.Combinatorics.StructuralDecomposition.TutteExcludedMinor
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Mul

/-!
# Univariate Tutte Polynomial Slices, Basis-Inclusion Monotonicity, and Excluded Restrictions

Develops the left and right univariate slices `PaperLib.Matroid.tuttePolyLeft` ($T_M(X, t) \in
R[X]$) and `PaperLib.Matroid.tuttePolyRight` ($T_M(t, Y) \in R[Y]$) of `Matroid.tuttePoly` over a
commutative ring $R$, their deletion-contraction recurrences, Whitney duality, coefficient
expansions, characteristic polynomial specialization, uniform-matroid closed forms, coefficient
nonnegativity, convexity on $[0, \infty)$, and Ma–Guan–Jin basis-inclusion monotonicity on
$[0, 1]$, together with isomorphic restrictions (`PaperLib.Matroid.HasIsoRestriction`),
$N$-freeness (`PaperLib.Matroid.RestrictionFree`), and isomorphic contractions
(`PaperLib.Matroid.HasIsoContraction`).

## Main definitions

- `PaperLib.Matroid.tuttePolyLeft`, `PaperLib.Matroid.tuttePolyRight`: left and right univariate
  slices of `Matroid.tuttePoly` over a commutative ring.
- `PaperLib.Matroid.HasIsoRestriction`, `PaperLib.Matroid.RestrictionFree`,
  `PaperLib.Matroid.HasIsoContraction`: isomorphic restrictions, $N$-freeness, and isomorphic
  contractions.

## Main results

- `PaperLib.Matroid.dual_tuttePolyLeft`, `PaperLib.Matroid.dual_tuttePolyRight`:
  deletion-contraction recurrences, direct-sum multiplicativity, and Whitney duality for univariate
  Tutte slices.
- `PaperLib.Matroid.coeff_tuttePolyLeft_eq_sum`, `PaperLib.Matroid.coeff_tuttePolyRight_eq_sum`,
  `PaperLib.Matroid.coeff_tuttePolyLeft_eq_zero_of_rank_lt`,
  `PaperLib.Matroid.coeff_tuttePolyRight_eq_zero_of_sub_lt`: coefficient formulas and degree bounds.
- `PaperLib.Matroid.charPoly_map_eq_tuttePolyLeft_comp`,
  `PaperLib.Matroid.coeff_tuttePolyLeft_zero_comp_one_sub_X`,
  `PaperLib.Matroid.alternating_coeff_charPoly_eq_sum`: characteristic polynomial specialization.
- `PaperLib.Matroid.unif_zero_tuttePolyLeft`, `PaperLib.Matroid.unif_tuttePolyLeft_of_le`,
  `PaperLib.Matroid.unif_self_tuttePolyLeft`, `PaperLib.Matroid.unif_tuttePolyLeft_eq`,
  `PaperLib.Matroid.unif_coeff_tuttePolyLeft_of_pos_of_le`,
  `PaperLib.Matroid.unif_coeff_tuttePolyLeft_zero`: closed-form univariate Tutte slices of uniform
  matroids.
- `PaperLib.Matroid.coeff_tuttePolyLeft_nonneg`, `PaperLib.Matroid.coeff_tuttePolyRight_nonneg`,
  `PaperLib.Matroid.convexOn_Ici_coeff_tuttePolyLeft`,
  `PaperLib.Matroid.coeff_tuttePolyLeft_le_convex_comb`,
  `PaperLib.Matroid.coeff_tuttePolyLeft_le_of_forall_isBase`,
  `PaperLib.Matroid.coeff_tuttePolyRight_le_of_forall_isBase`: positivity, convexity, and
  Ma–Guan–Jin basis-inclusion monotonicity.
- `PaperLib.Matroid.restrictionFree_iff_forall_delete_ncard_not_isIso`,
  `PaperLib.Matroid.dual_hasIsoRestriction_iff_hasIsoContraction`,
  `PaperLib.Matroid.dual_restrictionFree_iff_not_hasIsoContraction_dual`,
  `PaperLib.Matroid.IsBinary.restrictionFree_unif`,
  `PaperLib.Matroid.IsBinary.not_hasIsoContraction_unif`: deletion characterization, duality, and
  binary exclusion.

## References

- James Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  `doi:10.1093/acprof:oso/9780198566946.001.0001`.
- Richard P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
- W. T. Tutte, *A Contribution to the Theory of Chromatic Polynomials*, Canadian Journal of
  Mathematics 6 (1954), 80–91, `doi:10.4153/cjm-1954-010-9`.
- Thomas H. Brylawski, *A Decomposition for Combinatorial Geometries*, Transactions of the
  American Mathematical Society 171 (1972), 235–282, `doi:10.1090/s0002-9947-1972-0309764-6`.
- Henry H. Crapo, *A higher invariant for matroids*, Journal of Combinatorial Theory 2 (1967),
  406–417, `doi:10.1016/s0021-9800(67)80051-6`.
* Yuxin Liu, Weihua Yang, Xiaxia Guan, *Upper bounding the coefficients of Tutte polynomials
  with a variable fixed*, arXiv:2610.34985 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open _root_.Matroid

namespace PaperLib.Matroid

/-! ### 1. Univariate Tutte Polynomial Slices and Structural Recurrences -/

section TutteSlices

variable {α β : Type*} {M N : Matroid α} {e : α}

/-- The left univariate Tutte slice $T_M(X, t) \in R[X]$ of a matroid `M`, evaluating the first
variable of `M.tuttePoly` at `Polynomial.X` and the second variable at `Polynomial.C t`. -/
noncomputable def tuttePolyLeft (M : Matroid α) {R : Type*} [CommRing R] (t : R) : Polynomial R :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C t] M.tuttePoly

/-- The right univariate Tutte slice $T_M(t, Y) \in R[Y]$ of a matroid `M`, evaluating the first
variable of `M.tuttePoly` at `Polynomial.C t` and the second variable at `Polynomial.X`. -/
noncomputable def tuttePolyRight (M : Matroid α) {R : Type*} [CommRing R] (t : R) : Polynomial R :=
  MvPolynomial.aeval ![Polynomial.C t, Polynomial.X] M.tuttePoly

/-- Unfolded definition of `PaperLib.Matroid.tuttePolyLeft`. -/
theorem tuttePolyLeft_def (M : Matroid α) {R : Type*} [CommRing R] (t : R) :
    tuttePolyLeft M t = MvPolynomial.aeval ![Polynomial.X, Polynomial.C t] M.tuttePoly := by rfl

/-- Unfolded definition of `PaperLib.Matroid.tuttePolyRight`. -/
theorem tuttePolyRight_def (M : Matroid α) {R : Type*} [CommRing R] (t : R) :
    tuttePolyRight M t = MvPolynomial.aeval ![Polynomial.C t, Polynomial.X] M.tuttePoly := by rfl

private lemma ringHom_aeval_fin2 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (v : Fin 2 → A) (w : Fin 2 → B) (hw : ∀ i, f (v i) = w i) (p : MvPolynomial (Fin 2) ℤ) :
    f (MvPolynomial.aeval v p) = MvPolynomial.aeval w p := by
  have hEq : f.comp (MvPolynomial.aeval v).toRingHom = (MvPolynomial.aeval w).toRingHom :=
    MvPolynomial.ringHom_ext (fun (c : ℤ) ↦ by simp) fun i ↦ by simpa using hw i
  exact RingHom.congr_fun hEq p

/-- Evaluating `tuttePolyLeft M t` at `x : R` recovers `MvPolynomial.aeval ![x, t] M.tuttePoly`. -/
@[simp, grind =] theorem eval_tuttePolyLeft (M : Matroid α) {R : Type*} [CommRing R] (t x : R) :
    (tuttePolyLeft M t).eval x = MvPolynomial.aeval ![x, t] M.tuttePoly :=
  ringHom_aeval_fin2 (Polynomial.evalRingHom x) _ _ (fun i ↦ by fin_cases i <;> simp) M.tuttePoly

/-- Evaluating `tuttePolyRight M t` at `y : R` recovers `MvPolynomial.aeval ![t, y] M.tuttePoly`. -/
@[simp, grind =] theorem eval_tuttePolyRight (M : Matroid α) {R : Type*} [CommRing R] (t y : R) :
    (tuttePolyRight M t).eval y = MvPolynomial.aeval ![t, y] M.tuttePoly :=
  ringHom_aeval_fin2 (Polynomial.evalRingHom y) _ _ (fun i ↦ by fin_cases i <;> simp) M.tuttePoly

/-- Mapping `tuttePolyLeft M t` along `φ : R →+* S` gives `tuttePolyLeft M (φ t)`. -/
theorem map_tuttePolyLeft (M : Matroid α) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : R) : (tuttePolyLeft M t).map φ = tuttePolyLeft M (φ t) :=
  ringHom_aeval_fin2 (Polynomial.mapRingHom φ) _ _ (fun i ↦ by fin_cases i <;> simp) M.tuttePoly

/-- Mapping `tuttePolyRight M t` along `φ : R →+* S` gives `tuttePolyRight M (φ t)`. -/
theorem map_tuttePolyRight (M : Matroid α) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : R) : (tuttePolyRight M t).map φ = tuttePolyRight M (φ t) :=
  ringHom_aeval_fin2 (Polynomial.mapRingHom φ) _ _ (fun i ↦ by fin_cases i <;> simp) M.tuttePoly

/-- The left Tutte slice of the empty matroid is `1`. -/
@[simp, grind =] theorem emptyOn_tuttePolyLeft {R : Type*} [CommRing R] (t : R) :
    tuttePolyLeft (emptyOn α) t = 1 := by rw [tuttePolyLeft_def, emptyOn_tuttePoly, map_one]

/-- The right Tutte slice of the empty matroid is `1`. -/
@[simp, grind =] theorem emptyOn_tuttePolyRight {R : Type*} [CommRing R] (t : R) :
    tuttePolyRight (emptyOn α) t = 1 := by rw [tuttePolyRight_def, emptyOn_tuttePoly, map_one]

/-- Bundled matroid isomorphisms preserve left Tutte slices. -/
theorem Iso.tuttePolyLeft_eq {N : Matroid β} (f : M.Iso N) {R : Type*} [CommRing R] (t : R) :
    tuttePolyLeft M t = tuttePolyLeft N t := by
  rw [tuttePolyLeft_def, tuttePolyLeft_def, f.tuttePoly_eq]

/-- Bundled matroid isomorphisms preserve right Tutte slices. -/
theorem Iso.tuttePolyRight_eq {N : Matroid β} (f : M.Iso N) {R : Type*} [CommRing R] (t : R) :
    tuttePolyRight M t = tuttePolyRight N t := by
  rw [tuttePolyRight_def, tuttePolyRight_def, f.tuttePoly_eq]

/-- Isomorphic matroids have identical left Tutte slices. -/
theorem IsIso.tuttePolyLeft_eq {N : Matroid β} (h : M.IsIso N) {R : Type*} [CommRing R] (t : R) :
    tuttePolyLeft M t = tuttePolyLeft N t :=
  let ⟨f⟩ := (isIso_def M N).mp h; Iso.tuttePolyLeft_eq f t

/-- Isomorphic matroids have identical right Tutte slices. -/
theorem IsIso.tuttePolyRight_eq {N : Matroid β} (h : M.IsIso N) {R : Type*} [CommRing R] (t : R) :
    tuttePolyRight M t = tuttePolyRight N t :=
  let ⟨f⟩ := (isIso_def M N).mp h; Iso.tuttePolyRight_eq f t

section FiniteRecurrences

variable {R : Type*} [CommRing R]

/-- Loop recurrence for `tuttePolyLeft`: `T_M(X, t) = C t * T_{M \setminus \{e\}}(X, t)`. -/
theorem IsLoop.tuttePolyLeft_eq [M.Finite] (he : M.IsLoop e) (t : R) :
    tuttePolyLeft M t = Polynomial.C t * tuttePolyLeft (M ＼ {e}) t := by
  rw [tuttePolyLeft_def, tuttePolyLeft_def, he.tuttePoly_eq, map_mul, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Coloop recurrence for `tuttePolyLeft`: `T_M(X, t) = X * T_{M / \{e\}}(X, t)`. -/
theorem IsColoop.tuttePolyLeft_eq [M.Finite] (he : M.IsColoop e) (t : R) :
    tuttePolyLeft M t = Polynomial.X * tuttePolyLeft (M ／ {e}) t := by
  rw [tuttePolyLeft_def, tuttePolyLeft_def, he.tuttePoly_eq, map_mul, MvPolynomial.aeval_X,
    Matrix.cons_val_zero]

/-- Coloop deletion recurrence for `tuttePolyLeft`:
`T_M(X, t) = X * T_{M \setminus \{e\}}(X, t)`. -/
theorem IsColoop.tuttePolyLeft_eq_deleteElem [M.Finite] (he : M.IsColoop e) (t : R) :
    tuttePolyLeft M t = Polynomial.X * tuttePolyLeft (M ＼ {e}) t := by
  rw [tuttePolyLeft_def, tuttePolyLeft_def, he.tuttePoly_eq_deleteElem, map_mul,
    MvPolynomial.aeval_X, Matrix.cons_val_zero]

/-- Deletion-contraction recurrence for `tuttePolyLeft` at an ordinary element `e ∈ M.E`. -/
theorem tuttePolyLeft_eq_add_of_not_isLoop_of_not_isColoop [M.Finite] (he : e ∈ M.E)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) (t : R) :
    tuttePolyLeft M t = tuttePolyLeft (M ＼ {e}) t + tuttePolyLeft (M ／ {e}) t := by
  rw [tuttePolyLeft_def, tuttePolyLeft_def, tuttePolyLeft_def,
    tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc, map_add]

/-- Loop recurrence for `tuttePolyRight`: `T_M(t, Y) = Y * T_{M \setminus \{e\}}(t, Y)`. -/
theorem IsLoop.tuttePolyRight_eq [M.Finite] (he : M.IsLoop e) (t : R) :
    tuttePolyRight M t = Polynomial.X * tuttePolyRight (M ＼ {e}) t := by
  rw [tuttePolyRight_def, tuttePolyRight_def, he.tuttePoly_eq, map_mul, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Coloop recurrence for `tuttePolyRight`: `T_M(t, Y) = C t * T_{M / \{e\}}(t, Y)`. -/
theorem IsColoop.tuttePolyRight_eq [M.Finite] (he : M.IsColoop e) (t : R) :
    tuttePolyRight M t = Polynomial.C t * tuttePolyRight (M ／ {e}) t := by
  rw [tuttePolyRight_def, tuttePolyRight_def, he.tuttePoly_eq, map_mul, MvPolynomial.aeval_X,
    Matrix.cons_val_zero]

/-- Coloop deletion recurrence for `tuttePolyRight`:
`T_M(t, Y) = C t * T_{M \setminus \{e\}}(t, Y)`. -/
theorem IsColoop.tuttePolyRight_eq_deleteElem [M.Finite] (he : M.IsColoop e) (t : R) :
    tuttePolyRight M t = Polynomial.C t * tuttePolyRight (M ＼ {e}) t := by
  rw [tuttePolyRight_def, tuttePolyRight_def, he.tuttePoly_eq_deleteElem, map_mul,
    MvPolynomial.aeval_X, Matrix.cons_val_zero]

/-- Deletion-contraction recurrence for `tuttePolyRight` at an ordinary element `e ∈ M.E`. -/
theorem tuttePolyRight_eq_add_of_not_isLoop_of_not_isColoop [M.Finite] (he : e ∈ M.E)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) (t : R) :
    tuttePolyRight M t = tuttePolyRight (M ＼ {e}) t + tuttePolyRight (M ／ {e}) t := by
  rw [tuttePolyRight_def, tuttePolyRight_def, tuttePolyRight_def,
    tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc, map_add]

/-- Direct-sum multiplicativity of `tuttePolyLeft`. -/
@[simp, grind =] theorem disjointSum_tuttePolyLeft [M.Finite] [N.Finite] (h : Disjoint M.E N.E)
    (t : R) : tuttePolyLeft (M.disjointSum N h) t = tuttePolyLeft M t * tuttePolyLeft N t := by
  rw [tuttePolyLeft_def, tuttePolyLeft_def, tuttePolyLeft_def, disjointSum_tuttePoly, map_mul]

/-- Direct-sum multiplicativity of `tuttePolyRight`. -/
@[simp, grind =] theorem disjointSum_tuttePolyRight [M.Finite] [N.Finite] (h : Disjoint M.E N.E)
    (t : R) : tuttePolyRight (M.disjointSum N h) t = tuttePolyRight M t * tuttePolyRight N t := by
  rw [tuttePolyRight_def, tuttePolyRight_def, tuttePolyRight_def, disjointSum_tuttePoly, map_mul]

/-- Whitney duality interchanges `tuttePolyLeft` and `tuttePolyRight`:
`T_{M^*}(X, t) = T_M(t, X)`. -/
theorem dual_tuttePolyLeft [M.Finite] (t : R) : tuttePolyLeft M✶ t = tuttePolyRight M t := by
  rw [tuttePolyLeft_def, tuttePolyRight_def, dual_tuttePoly, MvPolynomial.aeval_rename]
  exact congr_arg (fun w ↦ MvPolynomial.aeval w M.tuttePoly) (by ext i; fin_cases i <;> simp)

/-- Whitney duality interchanges `tuttePolyRight` and `tuttePolyLeft`:
`T_{M^*}(t, Y) = T_M(Y, t)`. -/
theorem dual_tuttePolyRight [M.Finite] (t : R) : tuttePolyRight M✶ t = tuttePolyLeft M t := by
  have h := dual_tuttePolyLeft (M := M✶) t; rw [dual_dual] at h; exact h.symm

end FiniteRecurrences

end TutteSlices

/-! ### 2. Coefficient Formulas, Degree Bounds, and Characteristic Polynomial Specialization -/

section CoeffAndCharPoly

variable {α : Type*} {M : Matroid α}

private lemma tuttePoly_coeff_eq_zero_of_rank_lt [M.Finite] {m : Fin 2 →₀ ℕ} (hm : M.rank < m 0) :
    M.tuttePoly.coeff m = 0 := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n →
      ∀ m : Fin 2 →₀ ℕ, M.rank < m 0 → M.tuttePoly.coeff m = 0 from
    this M.E.ncard M le_rfl m hm
  intro n; induction n with
  | zero =>
    intro M _ h0 m hm
    have hE : M.E = ∅ := (ncard_eq_zero M.ground_finite).mp (by omega)
    have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
    rw [ground_eq_empty_iff.mp hE, emptyOn_tuttePoly, MvPolynomial.coeff_one]
    split_ifs with h
    · exact (hm0 h).elim
    · rfl
  | succ n ih =>
    intro M _ hle m hm
    rcases eq_or_lt_of_le hle with hcard | hlt
    · obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := M.E) (by omega)
      have hdel_lt : (M ＼ {e}).E.ncard ≤ n := by
        have h := ncard_sdiff_singleton_add_one he M.ground_finite; rw [delete_ground]; omega
      have hcon_lt : (M ／ {e}).E.ncard ≤ n := by
        have h := ncard_sdiff_singleton_add_one he M.ground_finite; rw [contract_ground]; omega
      by_cases hl : M.IsLoop e
      · rw [hl.tuttePoly_eq, MvPolynomial.coeff_X_mul']
        split_ifs with h1
        · refine ih (M ＼ {e}) hdel_lt _ ?_
          rw [deleteElem_rank_eq_of_not_isColoop hl.not_isColoop]; simpa using hm
        · rfl
      · by_cases hc : M.IsColoop e
        · rw [hc.tuttePoly_eq, MvPolynomial.coeff_X_mul']
          split_ifs with h0
          · refine ih (M ／ {e}) hcon_lt _ ?_
            have hrk := hc.isNonloop.contractElem_rank_add_one_eq
            rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · rfl
        · have hnl : M.IsNonloop e := isNonloop_of_not_isLoop he hl
          have hrk_del := deleteElem_rank_eq_of_not_isColoop hc
          have hrk_con := hnl.contractElem_rank_add_one_eq
          rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc, AddMonoidAlgebra.coeff_add,
            add_apply, ih (M ＼ {e}) hdel_lt m (by omega),
            ih (M ／ {e}) hcon_lt m (by omega), add_zero]
    · exact ih M (Nat.lt_succ_iff.mp hlt) m hm

private lemma dual_tuttePoly_coeff [M.Finite] (m : Fin 2 →₀ ℕ) :
    M✶.tuttePoly.coeff m =
      M.tuttePoly.coeff (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 0)) := by
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 (m 1) + Finsupp.single 1 (m 0)
  have hd : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) d = m := by ext i; fin_cases i <;> simp [d]
  conv_lhs =>
    rw [dual_tuttePoly, ← hd,
      MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]

private lemma tuttePoly_coeff_eq_zero_of_sub_lt [M.Finite] {m : Fin 2 →₀ ℕ}
    (hm : M.E.ncard - M.rank < m 1) : M.tuttePoly.coeff m = 0 := by
  have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by ext i; fin_cases i <;> simp
  have hdual_rk : M✶.rank = M.E.ncard - M.rank := by have h := M.rank_add_dual_rank; omega
  have hswap := dual_tuttePoly_coeff (M := M) (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 0))
  simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at hswap
  rw [hm_eq, ← hswap]; exact tuttePoly_coeff_eq_zero_of_rank_lt (by simp [hdual_rk, hm])

section RingSlices

variable {R : Type*} [CommRing R]

/-- Explicit coefficient expansion of the left Tutte slice `tuttePolyLeft M t`:
`[X^k] T_M(X, t) = ∑ j ≤ |E(M)|, t_{k, j}(M) t^j`. -/
theorem coeff_tuttePolyLeft_eq_sum [M.Finite] (t : R) (k : ℕ) :
    (tuttePolyLeft M t).coeff k =
      ∑ j ∈ Finset.range (M.E.ncard + 1),
        (M.tuttePoly.coeff (Finsupp.single 0 k + Finsupp.single 1 j) : R) * t ^ j := by
  rw [tuttePolyLeft_def]
  let p := M.tuttePoly
  have haeval : MvPolynomial.aeval ![Polynomial.X, Polynomial.C t] p =
      ∑ m ∈ p.support, Polynomial.C ((p.coeff m : R) * t ^ m 1) * Polynomial.X ^ m 0 := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial, eq_intCast,
      Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← map_pow,
      map_mul, map_intCast]; ring
  rw [haeval, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ p.support,
      (Polynomial.C ((p.coeff m : R) * t ^ m 1) * Polynomial.X ^ m 0).coeff k =
        if m 0 = k then (p.coeff m : R) * t ^ m 1 else 0 := fun m _ ↦ by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
    rcases eq_or_ne (m 0) k with rfl | hmk
    · simp
    · simp [hmk, hmk.symm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  let f : ℕ → Fin 2 →₀ ℕ := fun j ↦ Finsupp.single 0 k + Finsupp.single 1 j
  have hf_inj : Function.Injective f := fun _ _ h ↦ by simpa [f] using DFunLike.congr_fun h 1
  have hsub : p.support.filter (fun m ↦ m 0 = k) ⊆
      (Finset.range (M.E.ncard + 1)).image f := fun m hm ↦ by
    obtain ⟨hmem, rfl⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_image.mpr ⟨m 1, Finset.mem_range.mpr ?_, by ext i; fin_cases i <;> simp [f]⟩
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hmem (tuttePoly_coeff_eq_zero_of_sub_lt (by omega))
  rw [Finset.sum_subset hsub fun m hmS hmnot ↦ by
      rcases Finset.mem_image.mp hmS with ⟨j, _, rfl⟩
      have hnot_supp : f j ∉ p.support := fun hs ↦
        hmnot (Finset.mem_filter.mpr ⟨hs, by simp [f]⟩)
      rw [MvPolynomial.notMem_support_iff.mp hnot_supp, Int.cast_zero, zero_mul],
    Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [f, p]

/-- Explicit coefficient expansion of the right Tutte slice `tuttePolyRight M t`:
`[Y^k] T_M(t, Y) = ∑ i ≤ |E(M)|, t_{i, k}(M) t^i`. -/
theorem coeff_tuttePolyRight_eq_sum [M.Finite] (t : R) (k : ℕ) :
    (tuttePolyRight M t).coeff k =
      ∑ i ∈ Finset.range (M.E.ncard + 1),
        (M.tuttePoly.coeff (Finsupp.single 0 i + Finsupp.single 1 k) : R) * t ^ i := by
  rw [← dual_tuttePolyLeft, coeff_tuttePolyLeft_eq_sum, dual_ground]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dual_tuttePoly_coeff]; simp

/-- Every coefficient of `tuttePolyLeft M t` above `M.rank` vanishes. -/
theorem coeff_tuttePolyLeft_eq_zero_of_rank_lt [M.Finite] (t : R) {k : ℕ} (hk : M.rank < k) :
    (tuttePolyLeft M t).coeff k = 0 := by
  rw [coeff_tuttePolyLeft_eq_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [tuttePoly_coeff_eq_zero_of_rank_lt (by simp [hk]), Int.cast_zero, zero_mul]

/-- Every coefficient of `tuttePolyRight M t` above `M.E.ncard - M.rank` vanishes. -/
theorem coeff_tuttePolyRight_eq_zero_of_sub_lt [M.Finite] (t : R) {k : ℕ}
    (hk : M.E.ncard - M.rank < k) : (tuttePolyRight M t).coeff k = 0 := by
  rw [← dual_tuttePolyLeft]
  exact coeff_tuttePolyLeft_eq_zero_of_rank_lt t (by have := M.rank_add_dual_rank; omega)

end RingSlices

/-- Over any commutative ring `R`, mapping `M.charPoly` to `Polynomial R` equals
`(-1) ^ M.rank * (tuttePolyLeft M 0).comp (1 - X)`. -/
theorem charPoly_map_eq_tuttePolyLeft_comp (R : Type*) [CommRing R] [M.Finite] :
    M.charPoly.map (algebraMap ℤ R) =
      (-1 : Polynomial R) ^ M.rank * (tuttePolyLeft M (0 : R)).comp (1 - Polynomial.X) := by
  rw [charPoly_eq_aeval_tuttePoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
    Polynomial.map_one, tuttePolyLeft_def]
  congr 1
  exact (ringHom_aeval_fin2 (Polynomial.mapRingHom (algebraMap ℤ R)) _
    ![1 - Polynomial.X, (0 : Polynomial R)] (fun i ↦ by fin_cases i <;> simp) M.tuttePoly).trans
    (ringHom_aeval_fin2 (Polynomial.compRingHom (1 - Polynomial.X)) _
      ![1 - Polynomial.X, (0 : Polynomial R)] (fun i ↦ by fin_cases i <;> simp) M.tuttePoly).symm

private lemma coeff_one_sub_X_pow {R : Type*} [CommRing R] (i k : ℕ) :
    ((1 - Polynomial.X : Polynomial R) ^ i).coeff k = (-1 : R) ^ k * (i.choose k : R) := by
  rw [show (1 - Polynomial.X : Polynomial R) = -Polynomial.X + 1 by ring, add_pow]
  simp only [one_pow, mul_one]; rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (i + 1),
      ((-Polynomial.X : Polynomial R) ^ j * (i.choose j : Polynomial R)).coeff k =
        if j = k then (-1 : R) ^ k * (i.choose k : R) else 0 := fun j _ ↦ by
    rw [show (-Polynomial.X : Polynomial R) = Polynomial.C (-1) * Polynomial.X by simp,
      mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_right_comm, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
    rcases eq_or_ne j k with rfl | hjk
    · simp
    · simp [hjk, hjk.symm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range] at hk; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Binomial coefficient expansion of `(tuttePolyLeft M 0).comp (1 - X)` at degree `k`. -/
theorem coeff_tuttePolyLeft_zero_comp_one_sub_X {R : Type*} [CommRing R] [M.Finite] (k : ℕ) :
    ((tuttePolyLeft M (0 : R)).comp (1 - Polynomial.X)).coeff k =
      (-1 : R) ^ k *
        ∑ i ∈ Finset.Icc k M.rank, (tuttePolyLeft M (0 : R)).coeff i * (i.choose k : R) := by
  let p : Polynomial R := tuttePolyLeft M (0 : R)
  have hp_eq :
      p = ∑ i ∈ Finset.range (M.rank + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    ext m; rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole, Finset.sum_ite_eq,
      Finset.mem_range]
    split_ifs with hm
    · rfl
    · exact coeff_tuttePolyLeft_eq_zero_of_rank_lt (0 : R) (by omega)
  change (p.comp (1 - Polynomial.X)).coeff k =
    (-1 : R) ^ k * ∑ i ∈ Finset.Icc k M.rank, p.coeff i * (i.choose k : R)
  conv_lhs => rw [hp_eq]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp]
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (M.rank + 1),
      (Polynomial.C (p.coeff i) * (1 - Polynomial.X) ^ i).coeff k =
        (-1 : R) ^ k * (p.coeff i * (i.choose k : R)) := fun i _ ↦ by
    rw [Polynomial.coeff_C_mul, coeff_one_sub_X_pow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
  rcases le_or_gt k M.rank with _ | hkr
  · have hsub : Finset.Icc k M.rank ⊆ Finset.range (M.rank + 1) := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    refine (Finset.sum_subset hsub fun i hi hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hnot; rw [Finset.mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Unsigned expansion of the alternating coefficients `(-1) ^ (M.rank + k) * M.charPoly.coeff k`
in terms of the nonnegative coefficients of `tuttePolyLeft M (0 : ℤ)`. -/
theorem alternating_coeff_charPoly_eq_sum [M.Finite] (k : ℕ) :
    (-1 : ℤ) ^ (M.rank + k) * M.charPoly.coeff k =
      ∑ i ∈ Finset.Icc k M.rank, (tuttePolyLeft M (0 : ℤ)).coeff i * (i.choose k : ℤ) := by
  have hmap := charPoly_map_eq_tuttePolyLeft_comp (M := M) ℤ
  rw [show algebraMap ℤ ℤ = RingHom.id ℤ from rfl, Polynomial.map_id] at hmap
  have hneg : (-1 : Polynomial ℤ) ^ M.rank = Polynomial.C ((-1 : ℤ) ^ M.rank) := by
    rw [← Polynomial.C_1, ← map_neg, ← map_pow]
  rw [hmap, hneg, Polynomial.coeff_C_mul, coeff_tuttePolyLeft_zero_comp_one_sub_X, ← mul_assoc,
    ← mul_assoc, ← pow_add, ← pow_add,
    show M.rank + k + M.rank + k = 2 * (M.rank + k) by omega, pow_mul]
  norm_num

end CoeffAndCharPoly

/-! ### 3. Closed-Form Univariate Tutte Slices of Uniform Matroids -/

section UniformSlices

variable {R : Type*} [CommRing R]

/-- The left Tutte slice of `unif 0 n` is `C t ^ n`. -/
@[simp, grind =] theorem unif_zero_tuttePolyLeft (n : ℕ) (t : R) :
    tuttePolyLeft (unif 0 n) t = Polynomial.C t ^ n := by
  rw [tuttePolyLeft_def, unif_zero_tuttePoly]; simp

/-- For `n ≤ r`, the left Tutte slice of `unif r n` is `X ^ n`. -/
theorem unif_tuttePolyLeft_of_le {r n : ℕ} (hn : n ≤ r) (t : R) :
    tuttePolyLeft (unif r n) t = Polynomial.X ^ n := by
  rw [tuttePolyLeft_def, unif_tuttePoly_of_le hn]; simp

/-- The left Tutte slice of the free matroid `unif n n` is `X ^ n`. -/
@[simp, grind =] theorem unif_self_tuttePolyLeft (n : ℕ) (t : R) :
    tuttePolyLeft (unif n n) t = Polynomial.X ^ n := unif_tuttePolyLeft_of_le le_rfl t

/-- Closed-form left Tutte slice of `unif r n` for `0 < r < n`. -/
theorem unif_tuttePolyLeft_eq {r n : ℕ} (hr : 0 < r) (hrn : r < n) (t : R) :
    tuttePolyLeft (unif r n) t =
      ∑ i ∈ Finset.Icc 1 r, ((n - i - 1).choose (r - i) : Polynomial R) * Polynomial.X ^ i +
        Polynomial.C (∑ j ∈ Finset.Icc 1 (n - r), ((n - j - 1).choose (r - 1) : R) * t ^ j) := by
  rw [tuttePolyLeft_def, unif_tuttePoly_eq hr hrn, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨_, hir⟩ := Finset.mem_Icc.mp hi
    have hsymm := Nat.choose_symm (by omega : n - r - 1 ≤ n - i - 1)
    rw [show (n - i - 1) - (n - r - 1) = r - i by omega] at hsymm; simp [hsymm]
  · simp

/-- Positive-degree coefficient `[X^k] T_{U_{r,n}}(X, t) = C(n - k - 1, r - k)` for `0 < r < n`
and `1 ≤ k ≤ r`. -/
theorem unif_coeff_tuttePolyLeft_of_pos_of_le {r n k : ℕ} (hr : 0 < r) (hrn : r < n)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ r) (t : R) :
    (tuttePolyLeft (unif r n) t).coeff k = ((n - k - 1).choose (r - k) : R) := by
  rw [unif_tuttePolyLeft_eq hr hrn, Polynomial.coeff_add,
    Polynomial.coeff_C_of_ne_zero (by omega : k ≠ 0), add_zero, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.Icc 1 r,
      (((n - i - 1).choose (r - i) : Polynomial R) * Polynomial.X ^ i).coeff k =
        if i = k then ((n - k - 1).choose (r - k) : R) else 0 := fun i _ ↦ by
    rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
    rcases eq_or_ne i k with rfl | hik
    · simp
    · simp [hik, hik.symm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩]

/-- Constant coefficient `[X^0] T_{U_{r,n}}(X, t)` of `unif r n` for `0 < r < n`. -/
theorem unif_coeff_tuttePolyLeft_zero {r n : ℕ} (hr : 0 < r) (hrn : r < n) (t : R) :
    (tuttePolyLeft (unif r n) t).coeff 0 =
      ∑ j ∈ Finset.Icc 1 (n - r), ((n - j - 1).choose (r - 1) : R) * t ^ j := by
  rw [unif_tuttePolyLeft_eq hr hrn, Polynomial.coeff_add, Polynomial.coeff_C_zero,
    Polynomial.finsetSum_coeff]
  have hzero : ∑ i ∈ Finset.Icc 1 r,
      (((n - i - 1).choose (r - i) : Polynomial R) * Polynomial.X ^ i).coeff 0 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi1 := (Finset.mem_Icc.mp hi).1
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h0i
      · omega
      · exact mul_zero _
  rw [hzero, zero_add]

end UniformSlices

/-! ### 4. Positivity, Convexity, and Ma–Guan–Jin Basis-Inclusion Monotonicity -/

section PositivityConvexityAndMonotonicity

variable {α : Type*} {M : Matroid α}

/-- Over any partially ordered commutative ring `R` and any `t ≥ 0`, every coefficient of
`tuttePolyLeft M t` is nonnegative. -/
theorem coeff_tuttePolyLeft_nonneg {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    [M.Finite] {t : R} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ (tuttePolyLeft M t).coeff k := by
  rw [coeff_tuttePolyLeft_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Int.cast_nonneg (tuttePoly_coeff_nonneg _)) (pow_nonneg ht j)

/-- Over any partially ordered commutative ring `R` and any `t ≥ 0`, every coefficient of
`tuttePolyRight M t` is nonnegative. -/
theorem coeff_tuttePolyRight_nonneg {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    [M.Finite] {t : R} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ (tuttePolyRight M t).coeff k := by
  rw [← dual_tuttePolyLeft]; exact coeff_tuttePolyLeft_nonneg ht k

/-- Over `ℝ`, the `k`-th coefficient `t ↦ (tuttePolyLeft M t).coeff k` is convex on `[0, ∞)`. -/
theorem convexOn_Ici_coeff_tuttePolyLeft [M.Finite] (k : ℕ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ (tuttePolyLeft M t).coeff k) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, coeff_tuttePolyLeft_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hc : 0 ≤ (M.tuttePoly.coeff (Finsupp.single 0 k + Finsupp.single 1 j) : ℝ) :=
    Int.cast_nonneg (tuttePoly_coeff_nonneg _)
  have hpow : (a * x + b * y) ^ j ≤ a * x ^ j + b * y ^ j := (convexOn_pow j).2 hx hy ha hb hab
  calc (M.tuttePoly.coeff (Finsupp.single 0 k + Finsupp.single 1 j) : ℝ) * (a * x + b * y) ^ j
      ≤ (M.tuttePoly.coeff (Finsupp.single 0 k + Finsupp.single 1 j) : ℝ) *
          (a * x ^ j + b * y ^ j) := mul_le_mul_of_nonneg_left hpow hc
    _ = a * ((M.tuttePoly.coeff (Finsupp.single 0 k + Finsupp.single 1 j) : ℝ) * x ^ j) +
          b * ((M.tuttePoly.coeff (Finsupp.single 0 k + Finsupp.single 1 j) : ℝ) * y ^ j) := by ring

/-- Over `ℝ`, the `k`-th coefficient `t ↦ (tuttePolyRight M t).coeff k` is convex on `[0, ∞)`. -/
theorem convexOn_Ici_coeff_tuttePolyRight [M.Finite] (k : ℕ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ (tuttePolyRight M t).coeff k) := by
  have hEq : (fun t : ℝ ↦ (tuttePolyRight M t).coeff k) =
      fun t : ℝ ↦ (tuttePolyLeft M✶ t).coeff k := funext fun t ↦ by rw [dual_tuttePolyLeft]
  rw [hEq]; exact convexOn_Ici_coeff_tuttePolyLeft k

/-- Linear upper bound on `[0, 1]` for `(tuttePolyLeft M t).coeff k` over `ℝ`. -/
theorem coeff_tuttePolyLeft_le_convex_comb [M.Finite] {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (k : ℕ) :
    (tuttePolyLeft M t).coeff k ≤
      (1 - t) * (tuttePolyLeft M (0 : ℝ)).coeff k + t * (tuttePolyLeft M (1 : ℝ)).coeff k := by
  have h := (convexOn_Ici_coeff_tuttePolyLeft (M := M) k).2 (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr zero_le_one) (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using h

/-- Linear upper bound on `[0, 1]` for `(tuttePolyRight M t).coeff k` over `ℝ`. -/
theorem coeff_tuttePolyRight_le_convex_comb [M.Finite] {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (k : ℕ) :
    (tuttePolyRight M t).coeff k ≤
      (1 - t) * (tuttePolyRight M (0 : ℝ)).coeff k + t * (tuttePolyRight M (1 : ℝ)).coeff k := by
  rw [← dual_tuttePolyLeft, ← dual_tuttePolyLeft, ← dual_tuttePolyLeft]
  exact coeff_tuttePolyLeft_le_convex_comb ht₀ ht₁ k

private lemma not_isLoop_of_forall_isBase {M₁ M₂ : Matroid α}
    (hB : ∀ ⦃B : Set α⦄, M₁.IsBase B → M₂.IsBase B) {e : α} (he : e ∈ M₁.E)
    (hl₁ : ¬ M₁.IsLoop e) : ¬ M₂.IsLoop e := fun hl₂ ↦
  let ⟨_, hB₁, heB⟩ := (isNonloop_of_not_isLoop he hl₁).exists_mem_isBase
  hl₂.not_isNonloop ((hB hB₁).indep.isNonloop_of_mem heB)

private lemma not_isColoop_of_forall_isBase {M₁ M₂ : Matroid α}
    (hB : ∀ ⦃B : Set α⦄, M₁.IsBase B → M₂.IsBase B) {e : α} (hc₁ : ¬ M₁.IsColoop e) :
    ¬ M₂.IsColoop e :=
  fun hc₂ ↦ hc₁ (isColoop_iff_forall_mem_isBase.mpr fun _ hB₁ ↦
    isColoop_iff_forall_mem_isBase.mp hc₂ (hB hB₁))

private lemma deleteElem_forall_isBase {M₁ M₂ : Matroid α} (hE : M₁.E = M₂.E)
    (hB : ∀ ⦃B : Set α⦄, M₁.IsBase B → M₂.IsBase B) {e : α} (he₁ : e ∈ M₁.E)
    (hc₁ : ¬ M₁.IsColoop e) :
    ∀ ⦃B : Set α⦄, (M₁ ＼ {e}).IsBase B → (M₂ ＼ {e}).IsBase B := by
  have hc₂ : ¬ M₂.IsColoop e := not_isColoop_of_forall_isBase hB hc₁
  have hco₁ : M₁.Coindep {e} := by
    rw [coindep_def, indep_singleton]
    exact isNonloop_of_not_isLoop (by rwa [dual_ground]) (mt dual_isLoop_iff_isColoop.mp hc₁)
  have hco₂ : M₂.Coindep {e} := by
    rw [coindep_def, indep_singleton]
    exact isNonloop_of_not_isLoop (by rw [dual_ground, ← hE]; exact he₁)
      (mt dual_isLoop_iff_isColoop.mp hc₂)
  intro B hBdel; obtain ⟨hBM₁, hdisj⟩ := hco₁.delete_isBase_iff.mp hBdel
  exact hco₂.delete_isBase_iff.mpr ⟨hB hBM₁, hdisj⟩

private lemma contractElem_forall_isBase {M₁ M₂ : Matroid α} (hE : M₁.E = M₂.E)
    (hB : ∀ ⦃B : Set α⦄, M₁.IsBase B → M₂.IsBase B) {e : α} (he₁ : e ∈ M₁.E)
    (hl₁ : ¬ M₁.IsLoop e) :
    ∀ ⦃B : Set α⦄, (M₁ ／ {e}).IsBase B → (M₂ ／ {e}).IsBase B := by
  have hl₂ : ¬ M₂.IsLoop e := not_isLoop_of_forall_isBase hB he₁ hl₁
  have hi₁ : M₁.Indep {e} := indep_singleton.mpr (isNonloop_of_not_isLoop he₁ hl₁)
  have hi₂ : M₂.Indep {e} := indep_singleton.mpr (isNonloop_of_not_isLoop (hE ▸ he₁) hl₂)
  intro B hBcon; obtain ⟨hBM₁, hdisj⟩ := hi₁.contract_isBase_iff.mp hBcon
  exact hi₂.contract_isBase_iff.mpr ⟨hB hBM₁, hdisj⟩

/-- **Ma–Guan–Jin Basis-Inclusion Monotonicity (Left Slice)**: if two finite matroids `M₁, M₂` share
the same ground set `M₁.E = M₂.E` and every base of `M₁` is a base of `M₂`, then for every element
`t` with `0 ≤ t ≤ 1` in any partially ordered commutative ring `R`, `[X^k] T_{M₁}(X, t) ≤
[X^k] T_{M₂}(X, t)` for all `k : ℕ`. -/
theorem coeff_tuttePolyLeft_le_of_forall_isBase {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {M₁ M₂ : Matroid α} [M₁.Finite] (hE : M₁.E = M₂.E)
    (hB : ∀ ⦃B : Set α⦄, M₁.IsBase B → M₂.IsBase B) {t : R} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (k : ℕ) : (tuttePolyLeft M₁ t).coeff k ≤ (tuttePolyLeft M₂ t).coeff k := by
  suffices ∀ (n : ℕ) (M₁ M₂ : Matroid α) [M₁.Finite], M₁.E.ncard ≤ n → M₁.E = M₂.E →
      (∀ ⦃B : Set α⦄, M₁.IsBase B → M₂.IsBase B) →
      ∀ k : ℕ, (tuttePolyLeft M₁ t).coeff k ≤ (tuttePolyLeft M₂ t).coeff k from
    this M₁.E.ncard M₁ M₂ le_rfl hE hB k
  intro n; induction n with
  | zero =>
    intro M₁ M₂ _ h0 hE _ k
    have hE₁ : M₁.E = ∅ := (ncard_eq_zero M₁.ground_finite).mp (by omega)
    have hE₂ : M₂.E = ∅ := hE ▸ hE₁
    rw [ground_eq_empty_iff.mp hE₁, ground_eq_empty_iff.mp hE₂]
  | succ n ih =>
    intro M₁ M₂ _ hle hE hB k
    have : M₂.Finite := ⟨hE ▸ M₁.ground_finite⟩
    rcases eq_or_lt_of_le hle with hcard | hlt
    · by_cases hord : ∃ e ∈ M₁.E, ¬ M₁.IsLoop e ∧ ¬ M₁.IsColoop e
      · obtain ⟨e, he₁, hl₁, hc₁⟩ := hord
        have hdel_lt : (M₁ ＼ {e}).E.ncard ≤ n := by
          have h := ncard_sdiff_singleton_add_one he₁ M₁.ground_finite; rw [delete_ground]; omega
        have hcon_lt : (M₁ ／ {e}).E.ncard ≤ n := by
          have h := ncard_sdiff_singleton_add_one he₁ M₁.ground_finite; rw [contract_ground]; omega
        have hE_del : (M₁ ＼ {e}).E = (M₂ ＼ {e}).E := by rw [delete_ground, delete_ground, hE]
        have hE_con : (M₁ ／ {e}).E = (M₂ ／ {e}).E := by rw [contract_ground, contract_ground, hE]
        have hl₂ : ¬ M₂.IsLoop e := not_isLoop_of_forall_isBase hB he₁ hl₁
        have hc₂ : ¬ M₂.IsColoop e := not_isColoop_of_forall_isBase hB hc₁
        rw [tuttePolyLeft_eq_add_of_not_isLoop_of_not_isColoop he₁ hl₁ hc₁ t,
          tuttePolyLeft_eq_add_of_not_isLoop_of_not_isColoop (hE ▸ he₁) hl₂ hc₂ t,
          Polynomial.coeff_add, Polynomial.coeff_add]
        exact add_le_add
          (ih (M₁ ＼ {e}) (M₂ ＼ {e}) hdel_lt hE_del (deleteElem_forall_isBase hE hB he₁ hc₁) k)
          (ih (M₁ ／ {e}) (M₂ ／ {e}) hcon_lt hE_con (contractElem_forall_isBase hE hB he₁ hl₁) k)
      · by_cases hloop : ∃ e ∈ M₁.E, M₁.IsLoop e
        · obtain ⟨e, he₁, hl₁⟩ := hloop
          have hdel_lt : (M₁ ＼ {e}).E.ncard ≤ n := by
            have h := ncard_sdiff_singleton_add_one he₁ M₁.ground_finite; rw [delete_ground]; omega
          have hE_del : (M₁ ＼ {e}).E = (M₂ ＼ {e}).E := by rw [delete_ground, delete_ground, hE]
          have hc₂ : ¬ M₂.IsColoop e := not_isColoop_of_forall_isBase hB hl₁.not_isColoop
          have hih := ih (M₁ ＼ {e}) (M₂ ＼ {e}) hdel_lt hE_del
            (deleteElem_forall_isBase hE hB he₁ hl₁.not_isColoop) k
          rw [IsLoop.tuttePolyLeft_eq hl₁ t, Polynomial.coeff_C_mul]
          by_cases hl₂ : M₂.IsLoop e
          · rw [IsLoop.tuttePolyLeft_eq hl₂ t, Polynomial.coeff_C_mul]
            exact mul_le_mul_of_nonneg_left hih ht₀
          · rw [tuttePolyLeft_eq_add_of_not_isLoop_of_not_isColoop (hE ▸ he₁) hl₂ hc₂ t,
              Polynomial.coeff_add]
            have ha : 0 ≤ (tuttePolyLeft (M₁ ＼ {e}) t).coeff k := coeff_tuttePolyLeft_nonneg ht₀ k
            have hta : t * (tuttePolyLeft (M₁ ＼ {e}) t).coeff k ≤
                (tuttePolyLeft (M₁ ＼ {e}) t).coeff k := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right ht₁ ha
            exact (hta.trans hih).trans
              (le_add_of_nonneg_right (coeff_tuttePolyLeft_nonneg ht₀ k))
        · push Not at hord hloop
          obtain ⟨B₀, hB₀⟩ := M₁.exists_isBase
          have hB₀_eq : B₀ = M₁.E := Subset.antisymm hB₀.subset_ground fun e he₁ ↦
            isColoop_iff_forall_mem_isBase.mp (hord e he₁ (hloop e he₁)) hB₀
          have hBM₁ : M₁.IsBase M₁.E := hB₀_eq ▸ hB₀
          have hBM₂ : M₂.IsBase M₂.E := hE ▸ hB hBM₁
          have hEq : M₁ = M₂ := ext_indep hE fun I hI ↦
            ⟨fun _ ↦ hBM₂.indep.subset (hE ▸ hI), fun _ ↦ hBM₁.indep.subset hI⟩
          rw [hEq]
    · exact ih M₁ M₂ (Nat.lt_succ_iff.mp hlt) hE hB k

/-- **Ma–Guan–Jin Basis-Inclusion Monotonicity (Right Slice)**: if `M₁.E = M₂.E` and every base of
`M₁` is a base of `M₂`, then for every `0 ≤ t ≤ 1` in any partially ordered commutative ring `R`,
`[Y^k] T_{M₁}(t, Y) ≤ [Y^k] T_{M₂}(t, Y)` for all `k : ℕ`. -/
theorem coeff_tuttePolyRight_le_of_forall_isBase {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {M₁ M₂ : Matroid α} [M₁.Finite] (hE : M₁.E = M₂.E)
    (hB : ∀ ⦃B : Set α⦄, M₁.IsBase B → M₂.IsBase B) {t : R} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (k : ℕ) : (tuttePolyRight M₁ t).coeff k ≤ (tuttePolyRight M₂ t).coeff k := by
  have : M₂.Finite := ⟨hE ▸ M₁.ground_finite⟩
  rw [← dual_tuttePolyLeft, ← dual_tuttePolyLeft]
  refine coeff_tuttePolyLeft_le_of_forall_isBase (by rw [dual_ground, dual_ground, hE])
    (fun B hB₁ ↦ ?_) ht₀ ht₁ k
  have hBE₁ : B ⊆ M₁.E := dual_ground (M := M₁) ▸ hB₁.subset_ground
  rw [dual_isBase_iff (hE ▸ hBE₁), ← hE]; exact hB ((dual_isBase_iff hBE₁).mp hB₁)

/-- Non-vacuity and sharpness witness for `coeff_tuttePolyLeft_le_of_forall_isBase`: on `Fin 2`,
`M₁ = (freeOn {0}).disjointSum (loopyOn {1}) _` and `M₂ = unif 1 2` satisfy `M₁.E = M₂.E`,
`M₁ ≠ M₂`, and `∀ B, M₁.IsBase B → M₂.IsBase B`, whereas monotonicity fails at both `t = 2 > 1` and
`t = -1 < 0`. -/
theorem exists_strict_isBase_subset_coeff_tuttePolyLeft_sharpness :
    ∃ M₁ M₂ : Matroid (Fin 2),
      M₁.Finite ∧ M₁.E = M₂.E ∧ M₁ ≠ M₂ ∧ (∀ ⦃B⦄, M₁.IsBase B → M₂.IsBase B) ∧
        (tuttePolyLeft M₂ (2 : ℤ)).coeff 1 < (tuttePolyLeft M₁ (2 : ℤ)).coeff 1 ∧
        (tuttePolyLeft M₂ (-1 : ℤ)).coeff 0 < (tuttePolyLeft M₁ (-1 : ℤ)).coeff 0 := by
  have hdisj : Disjoint (freeOn {(0 : Fin 2)}).E (loopyOn {(1 : Fin 2)}).E := by simp
  let M₁ : Matroid (Fin 2) := (freeOn {(0 : Fin 2)}).disjointSum (loopyOn {(1 : Fin 2)}) hdisj
  have hM₁E : M₁.E = univ := by ext x; fin_cases x <;> simp [M₁, disjointSum_ground_eq]
  have hF_fin : (freeOn {(0 : Fin 2)}).Finite := ⟨finite_singleton _⟩
  have hL_fin : (loopyOn {(1 : Fin 2)}).Finite := ⟨finite_singleton _⟩
  have hM₁_fin : M₁.Finite := ⟨hM₁E ▸ finite_univ⟩
  have hBinc : ∀ ⦃B : Set (Fin 2)⦄, M₁.IsBase B → (unif 1 2).IsBase B := fun B hB ↦ by
    obtain ⟨hB0, hB1, _⟩ := disjointSum_isBase_iff.mp hB
    rw [freeOn_isBase_iff] at hB0; rw [loopyOn_isBase_iff] at hB1
    have hBeq : B = {(0 : Fin 2)} := by
      ext x; fin_cases x
      · simpa using congr_arg ((0 : Fin 2) ∈ ·) hB0
      · simpa using congr_arg ((1 : Fin 2) ∈ ·) hB1
    rw [hBeq, unif_isBase_iff (by omega), encard_singleton, Nat.cast_one]
  have hne : M₁ ≠ unif 1 2 := fun hEq ↦ by
    have h1 : (unif 1 2).Indep {(1 : Fin 2)} := by simp
    rw [← hEq, disjointSum_indep_iff] at h1; simp at h1
  have hF_slice : ∀ t : ℤ, tuttePolyLeft (freeOn {(0 : Fin 2)}) t = Polynomial.X := fun t ↦ by
    have hc : (freeOn {(0 : Fin 2)}).IsColoop 0 := by
      rw [← dual_isLoop_iff_isColoop, freeOn_dual_eq, loopyOn_isLoop_iff]; exact mem_singleton 0
    have hempty : freeOn {(0 : Fin 2)} ＼ {(0 : Fin 2)} = emptyOn (Fin 2) :=
      ground_eq_empty_iff.mp (by simp)
    rw [IsColoop.tuttePolyLeft_eq_deleteElem hc t, hempty, emptyOn_tuttePolyLeft, mul_one]
  have hL_slice : ∀ t : ℤ, tuttePolyLeft (loopyOn {(1 : Fin 2)}) t = Polynomial.C t := fun t ↦ by
    have hl : (loopyOn {(1 : Fin 2)}).IsLoop 1 := loopyOn_isLoop_iff.mpr (mem_singleton 1)
    have hempty : loopyOn {(1 : Fin 2)} ＼ {(1 : Fin 2)} = emptyOn (Fin 2) :=
      ground_eq_empty_iff.mp (by simp)
    rw [IsLoop.tuttePolyLeft_eq hl t, hempty, emptyOn_tuttePolyLeft, mul_one]
  have hM₁_slice : ∀ t : ℤ, tuttePolyLeft M₁ t = Polynomial.C t * Polynomial.X := fun t ↦ by
    rw [disjointSum_tuttePolyLeft hdisj t, hF_slice t, hL_slice t, mul_comm]
  refine ⟨M₁, unif 1 2, hM₁_fin, hM₁E, hne, hBinc, ?_, ?_⟩
  · rw [hM₁_slice 2, unif_coeff_tuttePolyLeft_of_pos_of_le (by omega) (by omega) le_rfl le_rfl 2,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one]; norm_num
  · rw [hM₁_slice (-1), unif_coeff_tuttePolyLeft_zero (by omega) (by omega) (-1),
      Polynomial.coeff_C_mul, Polynomial.coeff_X_zero]; simp

end PositivityConvexityAndMonotonicity

/-! ### 5. Isomorphic Restrictions, Contractions, and Restriction-Free Matroids -/

section RestrictionsAndContractions

variable {α β γ : Type*} {M : Matroid α} {N : Matroid β} {P : Matroid γ}

/-- A matroid `M` has an **isomorphic restriction** to `N` (`HasIsoRestriction M N`) if there
exists `R ⊆ M.E` such that `(M ↾ R).IsIso N`. -/
def HasIsoRestriction (M : Matroid α) (N : Matroid β) : Prop :=
  ∃ R : Set α, R ⊆ M.E ∧ (M ↾ R).IsIso N

/-- A matroid `M` is **$N$-free** (`RestrictionFree M N`) if `M` has no restriction isomorphic to
`N`. -/
def RestrictionFree (M : Matroid α) (N : Matroid β) : Prop := ¬ HasIsoRestriction M N

/-- A matroid `M` has an **isomorphic contraction** to `N` (`HasIsoContraction M N`) if there
exists `C ⊆ M.E` such that `(M ／ C).IsIso N`. -/
def HasIsoContraction (M : Matroid α) (N : Matroid β) : Prop :=
  ∃ C : Set α, C ⊆ M.E ∧ (M ／ C).IsIso N

/-- Unfolded definition of `PaperLib.Matroid.HasIsoRestriction`. -/
theorem hasIsoRestriction_def (M : Matroid α) (N : Matroid β) :
    HasIsoRestriction M N ↔ ∃ R : Set α, R ⊆ M.E ∧ (M ↾ R).IsIso N := Iff.rfl

/-- Unfolded definition of `PaperLib.Matroid.RestrictionFree`. -/
theorem restrictionFree_def (M : Matroid α) (N : Matroid β) :
    RestrictionFree M N ↔ ¬ HasIsoRestriction M N := Iff.rfl

/-- Unfolded definition of `PaperLib.Matroid.HasIsoContraction`. -/
theorem hasIsoContraction_def (M : Matroid α) (N : Matroid β) :
    HasIsoContraction M N ↔ ∃ C : Set α, C ⊆ M.E ∧ (M ／ C).IsIso N := Iff.rfl

/-- Characterization of `PaperLib.Matroid.HasIsoRestriction`. -/
theorem hasIsoRestriction_iff :
    HasIsoRestriction M N ↔ ∃ R : Set α, R ⊆ M.E ∧ (M ↾ R).IsIso N := Iff.rfl

/-- Universal restriction characterization of `PaperLib.Matroid.RestrictionFree`. -/
theorem restrictionFree_iff :
    RestrictionFree M N ↔ ∀ R ⊆ M.E, ¬ (M ↾ R).IsIso N := by
  rw [restrictionFree_def, hasIsoRestriction_def]; push Not; rfl

/-- Characterization of `PaperLib.Matroid.HasIsoContraction`. -/
theorem hasIsoContraction_iff :
    HasIsoContraction M N ↔ ∃ C : Set α, C ⊆ M.E ∧ (M ／ C).IsIso N := Iff.rfl

/-- Reflexivity of `PaperLib.Matroid.HasIsoRestriction`. -/
@[refl] theorem hasIsoRestriction_refl (M : Matroid α) : HasIsoRestriction M M :=
  ⟨M.E, Subset.rfl, by rw [restrict_ground_eq_self]⟩

/-- Reflexivity of `PaperLib.Matroid.HasIsoContraction`. -/
@[refl] theorem hasIsoContraction_refl (M : Matroid α) : HasIsoContraction M M :=
  ⟨∅, empty_subset M.E, by rw [contract_empty]⟩

/-- No matroid `M` is `M`-free. -/
theorem not_restrictionFree_self (M : Matroid α) : ¬ RestrictionFree M M :=
  fun h ↦ (restrictionFree_def M M).mp h (hasIsoRestriction_refl M)

/-- Every ordinary restriction `M' ≤r M` is an isomorphic restriction of `M`. -/
theorem IsRestriction.hasIsoRestriction {M' : Matroid α} (h : M' ≤r M) :
    HasIsoRestriction M M' :=
  let ⟨R, hR, hEq⟩ := h.exists_eq_restrict; ⟨R, hR, hEq ▸ isIso_refl _⟩

/-- Isomorphic matroids are isomorphic restrictions of each other. -/
theorem IsIso.hasIsoRestriction (h : M.IsIso N) : HasIsoRestriction M N :=
  ⟨M.E, Subset.rfl, by rwa [restrict_ground_eq_self]⟩

/-- Isomorphic matroids are isomorphic contractions of each other. -/
theorem IsIso.hasIsoContraction (h : M.IsIso N) : HasIsoContraction M N :=
  ⟨∅, empty_subset M.E, by rwa [contract_empty]⟩

/-- Transitivity of `PaperLib.Matroid.HasIsoRestriction`. -/
@[trans] theorem HasIsoRestriction.trans (hMN : HasIsoRestriction M N)
    (hNP : HasIsoRestriction N P) : HasIsoRestriction M P := by
  obtain ⟨R₁, hR₁, hIso₁⟩ := hMN; obtain ⟨e₁⟩ := (isIso_def _ _).mp hIso₁
  obtain ⟨R₂, hR₂, hIso₂⟩ := hNP
  have hsub : e₁.symm.image R₂ ⊆ R₁ := by
    simpa only [restrict_ground_eq] using e₁.symm.image_subset_ground R₂
  refine ⟨e₁.symm.image R₂, hsub.trans hR₁, ?_⟩
  rw [← M.restrict_restrict_eq hsub]; exact (IsIso.symm ⟨e₁.symm.restrict hR₂⟩).trans hIso₂

/-- Transitivity of `PaperLib.Matroid.HasIsoContraction`. -/
@[trans] theorem HasIsoContraction.trans (hMN : HasIsoContraction M N)
    (hNP : HasIsoContraction N P) : HasIsoContraction M P := by
  obtain ⟨C₁, hC₁, hIso₁⟩ := hMN; obtain ⟨e₁⟩ := (isIso_def _ _).mp hIso₁
  obtain ⟨C₂, hC₂, hIso₂⟩ := hNP
  have hsub : e₁.symm.image C₂ ⊆ M.E \ C₁ := by
    simpa only [contract_ground] using e₁.symm.image_subset_ground C₂
  refine ⟨C₁ ∪ e₁.symm.image C₂, union_subset hC₁ (hsub.trans sdiff_subset), ?_⟩
  rw [← M.contract_contract C₁ (e₁.symm.image C₂)]
  exact (IsIso.symm ⟨e₁.symm.contract hC₂⟩).trans hIso₂

/-- Left isomorphism invariance of `HasIsoRestriction` for bundled isomorphisms. -/
theorem Iso.hasIsoRestriction_iff_left (e : M.Iso N) :
    HasIsoRestriction M P ↔ HasIsoRestriction N P :=
  ⟨(IsIso.hasIsoRestriction ⟨e.symm⟩).trans, (IsIso.hasIsoRestriction ⟨e⟩).trans⟩

/-- Left isomorphism invariance of `HasIsoRestriction`. -/
theorem IsIso.hasIsoRestriction_iff_left (h : M.IsIso N) :
    HasIsoRestriction M P ↔ HasIsoRestriction N P :=
  let ⟨e⟩ := (isIso_def M N).mp h; Iso.hasIsoRestriction_iff_left e

/-- Right isomorphism invariance of `HasIsoRestriction` for bundled isomorphisms. -/
theorem Iso.hasIsoRestriction_iff_right (e : N.Iso P) :
    HasIsoRestriction M N ↔ HasIsoRestriction M P :=
  ⟨fun h ↦ h.trans (IsIso.hasIsoRestriction ⟨e⟩),
    fun h ↦ h.trans (IsIso.hasIsoRestriction ⟨e.symm⟩)⟩

/-- Right isomorphism invariance of `HasIsoRestriction`. -/
theorem IsIso.hasIsoRestriction_iff_right (h : N.IsIso P) :
    HasIsoRestriction M N ↔ HasIsoRestriction M P :=
  let ⟨e⟩ := (isIso_def N P).mp h; Iso.hasIsoRestriction_iff_right e

/-- Left isomorphism invariance of `RestrictionFree` for bundled isomorphisms. -/
theorem Iso.restrictionFree_iff_left (e : M.Iso N) :
    RestrictionFree M P ↔ RestrictionFree N P := by
  rw [restrictionFree_def, restrictionFree_def, Iso.hasIsoRestriction_iff_left e]

/-- Left isomorphism invariance of `RestrictionFree`. -/
theorem IsIso.restrictionFree_iff_left (h : M.IsIso N) :
    RestrictionFree M P ↔ RestrictionFree N P :=
  let ⟨e⟩ := (isIso_def M N).mp h; Iso.restrictionFree_iff_left e

/-- Right isomorphism invariance of `RestrictionFree` for bundled isomorphisms. -/
theorem Iso.restrictionFree_iff_right (e : N.Iso P) :
    RestrictionFree M N ↔ RestrictionFree M P := by
  rw [restrictionFree_def, restrictionFree_def, Iso.hasIsoRestriction_iff_right e]

/-- Right isomorphism invariance of `RestrictionFree`. -/
theorem IsIso.restrictionFree_iff_right (h : N.IsIso P) :
    RestrictionFree M N ↔ RestrictionFree M P :=
  let ⟨e⟩ := (isIso_def N P).mp h; Iso.restrictionFree_iff_right e

/-- Left isomorphism invariance of `HasIsoContraction` for bundled isomorphisms. -/
theorem Iso.hasIsoContraction_iff_left (e : M.Iso N) :
    HasIsoContraction M P ↔ HasIsoContraction N P :=
  ⟨(IsIso.hasIsoContraction ⟨e.symm⟩).trans, (IsIso.hasIsoContraction ⟨e⟩).trans⟩

/-- Left isomorphism invariance of `HasIsoContraction`. -/
theorem IsIso.hasIsoContraction_iff_left (h : M.IsIso N) :
    HasIsoContraction M P ↔ HasIsoContraction N P :=
  let ⟨e⟩ := (isIso_def M N).mp h; Iso.hasIsoContraction_iff_left e

/-- Right isomorphism invariance of `HasIsoContraction` for bundled isomorphisms. -/
theorem Iso.hasIsoContraction_iff_right (e : N.Iso P) :
    HasIsoContraction M N ↔ HasIsoContraction M P :=
  ⟨fun h ↦ h.trans (IsIso.hasIsoContraction ⟨e⟩),
    fun h ↦ h.trans (IsIso.hasIsoContraction ⟨e.symm⟩)⟩

/-- Right isomorphism invariance of `HasIsoContraction`. -/
theorem IsIso.hasIsoContraction_iff_right (h : N.IsIso P) :
    HasIsoContraction M N ↔ HasIsoContraction M P :=
  let ⟨e⟩ := (isIso_def N P).mp h; Iso.hasIsoContraction_iff_right e

/-- Every isomorphic restriction of `M` is an isomorphic minor of `M`. -/
theorem HasIsoRestriction.hasIsoMinor (h : HasIsoRestriction M N) : M.HasIsoMinor N := by
  obtain ⟨R, hR, hIso⟩ := h
  refine ⟨M ↾ R, ⟨∅, M.E \ R, ?_⟩, hIso⟩
  rw [contract_empty, delete_eq_restrict, sdiff_sdiff_cancel_left hR]

/-- Every isomorphic contraction of `M` is an isomorphic minor of `M`. -/
theorem HasIsoContraction.hasIsoMinor (h : HasIsoContraction M N) : M.HasIsoMinor N :=
  let ⟨C, _, hIso⟩ := h; ⟨M ／ C, ⟨C, ∅, by simp⟩, hIso⟩

/-- Restriction permanence of `RestrictionFree`: if `M' ≤r M` and `M` is `N`-free, then `M'` is
`N`-free. -/
theorem RestrictionFree.of_isRestriction {M' : Matroid α} (hM : RestrictionFree M N)
    (hM' : M' ≤r M) : RestrictionFree M' N :=
  fun h ↦ (restrictionFree_def M N).mp hM ((IsRestriction.hasIsoRestriction hM').trans h)

/-- Deletion permanence of `RestrictionFree`: deleting any set `D` preserves `N`-freeness. -/
theorem RestrictionFree.delete (hM : RestrictionFree M N) (D : Set α) :
    RestrictionFree (M ＼ D) N := hM.of_isRestriction (delete_isRestriction M D)

/-- **Finite deletion characterization of $N$-freeness**: a finite matroid `M` is `N`-free if and
only if deleting any subset `D ⊆ M.E` of cardinality `M.E.ncard - N.E.ncard` (when
`N.E.ncard ≤ M.E.ncard`) never produces a matroid isomorphic to `N`. -/
theorem restrictionFree_iff_forall_delete_ncard_not_isIso [M.Finite] :
    RestrictionFree M N ↔
      ∀ D ⊆ M.E, N.E.ncard ≤ M.E.ncard → D.ncard = M.E.ncard - N.E.ncard → ¬ (M ＼ D).IsIso N := by
  refine ⟨fun hM D _ _ _ hIso ↦ not_restrictionFree_self N
    ((IsIso.restrictionFree_iff_left hIso).mp (hM.delete D)), fun h ⟨R, hR, hIso⟩ ↦ ?_⟩
  obtain ⟨e⟩ := (isIso_def _ _).mp hIso
  have hRcard : R.ncard = N.E.ncard := by
    have himg := e.ncard_image (X := (M ↾ R).E) Subset.rfl
    rw [e.image_ground, restrict_ground_eq] at himg; exact himg.symm
  have hle : N.E.ncard ≤ M.E.ncard := hRcard ▸ ncard_le_ncard hR M.ground_finite
  have hDcard : (M.E \ R).ncard = M.E.ncard - N.E.ncard := by
    rw [ncard_sdiff' hR M.ground_finite, hRcard]
  have hdel : M ＼ (M.E \ R) = M ↾ R := by rw [delete_eq_restrict, sdiff_sdiff_cancel_left hR]
  exact h (M.E \ R) sdiff_subset hle hDcard (hdel ▸ hIso)

/-- **Unconditional Whitney duality between restrictions and contractions**: `M✶` has a restriction
isomorphic to `N✶` if and only if `M` has a contraction isomorphic to `N`. -/
theorem dual_hasIsoRestriction_iff_hasIsoContraction :
    HasIsoRestriction M✶ N✶ ↔ HasIsoContraction M N := by
  constructor
  · rintro ⟨R, hR, hIso⟩
    rw [dual_ground] at hR; obtain ⟨e⟩ := (isIso_def _ _).mp hIso
    refine ⟨M.E \ R, sdiff_subset, ?_⟩
    have hEq : (M ／ (M.E \ R)) = (M✶ ↾ R)✶ := by
      rw [← dual_dual (M ／ (M.E \ R)), dual_contract, delete_eq_restrict, dual_ground,
        sdiff_sdiff_cancel_left hR]
    rw [hEq, ← dual_dual N]; exact ⟨e.dual⟩
  · rintro ⟨C, _, hIso⟩
    obtain ⟨e⟩ := (isIso_def _ _).mp hIso
    refine ⟨M.E \ C, sdiff_subset, ?_⟩
    have hEq : M✶ ↾ (M.E \ C) = (M ／ C)✶ := by rw [dual_contract, delete_eq_restrict, dual_ground]
    rw [hEq]; exact ⟨e.dual⟩

/-- **Unconditional Whitney duality for $N$-freeness**: `M✶` is `N`-free if and only if `M` has no
contraction isomorphic to `N✶`. -/
theorem dual_restrictionFree_iff_not_hasIsoContraction_dual :
    RestrictionFree M✶ N ↔ ¬ HasIsoContraction M N✶ := by
  rw [restrictionFree_def, ← dual_hasIsoRestriction_iff_hasIsoContraction, dual_dual]

private lemma unif_hasIsoMinor_unif_two_four_of_three_le {g : ℕ} (hg : 3 ≤ g) :
    (unif (g - 1) (g + 1)).HasIsoMinor (unif 2 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg; clear hg
  induction k with
  | zero => exact hasIsoMinor_refl (unif 2 4)
  | succ k ih =>
    have hstep : (unif ((k + 2) + 1) ((k + 4) + 1)).HasIsoMinor (unif (k + 2) (k + 4)) :=
      ⟨(unif ((k + 2) + 1) ((k + 4) + 1)) ／ {0}, ⟨{0}, ∅, by simp⟩,
        unif_contractElem_isIso (k + 2) (k + 4) 0⟩
    exact hstep.trans ih

private lemma unif_two_hasIsoMinor_unif_two_four {m : ℕ} (hm : 4 ≤ m) :
    (unif 2 m).HasIsoMinor (unif 2 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero => exact hasIsoMinor_refl (unif 2 4)
  | succ k ih =>
    have hstep : (unif 2 ((k + 4) + 1)).HasIsoMinor (unif 2 (k + 4)) :=
      ⟨(unif 2 ((k + 4) + 1)) ＼ {0}, ⟨∅, {0}, by simp⟩, unif_deleteElem_isIso 2 (k + 4) 0⟩
    exact hstep.trans ih

/-- Every binary matroid `M` is `U_{g - 1, g + 1}`-free for every `g ≥ 3`. -/
theorem IsBinary.restrictionFree_unif {M : Matroid α} (hM : M.IsBinary) {g : ℕ} (hg : 3 ≤ g) :
    RestrictionFree M (unif (g - 1) (g + 1)) :=
  (restrictionFree_def _ _).mpr fun h ↦
    hM.not_hasIsoMinor_unif_two_four (h.hasIsoMinor.trans
      (unif_hasIsoMinor_unif_two_four_of_three_le hg))

/-- No binary matroid `M` has a contraction isomorphic to `U_{2, m}` for any `m ≥ 4`. -/
theorem IsBinary.not_hasIsoContraction_unif {M : Matroid α} (hM : M.IsBinary) {m : ℕ}
    (hm : 4 ≤ m) : ¬ HasIsoContraction M (unif 2 m) := fun h ↦
  hM.not_hasIsoMinor_unif_two_four (h.hasIsoMinor.trans (unif_two_hasIsoMinor_unif_two_four hm))

/-- Positive witness for `RestrictionFree`: the free matroid `unif 4 4` is `unif 2 4`-free. -/
theorem unif_four_four_restrictionFree_unif_two_four :
    RestrictionFree (unif 4 4) (unif 2 4) := by
  rw [restrictionFree_iff]; intro R hR hIso
  obtain ⟨e⟩ := (isIso_def _ _).mp hIso
  have hRcard : R.ncard = 4 := by
    have himg := e.ncard_image (X := ((unif 4 4) ↾ R).E) Subset.rfl
    rw [e.image_ground, restrict_ground_eq, unif_ground] at himg
    simpa using himg.symm
  have hRuniv : R = univ := eq_of_subset_of_ncard_le hR (by simp [hRcard]) finite_univ
  subst hRuniv
  have hrk := e.rank_eq
  rw [← unif_ground 4 4, restrict_ground_eq_self, unif_rank_eq, unif_rank_eq] at hrk
  omega

/-- Negative separation witness for `RestrictionFree`: `unif 2 4` is not `unif 2 4`-free. -/
theorem not_restrictionFree_unif_two_four : ¬ RestrictionFree (unif 2 4) (unif 2 4) :=
  not_restrictionFree_self (unif 2 4)

end RestrictionsAndContractions

end PaperLib.Matroid
