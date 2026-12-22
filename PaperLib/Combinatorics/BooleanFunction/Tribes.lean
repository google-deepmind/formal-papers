module

public import PaperLib.Combinatorics.BooleanFunction.GotsmanLinial
public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import PaperLib.Combinatorics.SimpleGraph.CayleyInducedSubgraph

import PaperLib.RingTheory.MvPolynomial.GridInterpolation

/-!
# Multilinear Uniqueness, Disjoint-Block Tribes, and CFGS Hypercube Subgraphs

This module develops Boolean function analysis under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with three textbook results:

1. **Uniqueness and exact degree of `PaperLib.BooleanFunction.multilinearExtension`**:
   coordinate-degree bounds `degreeOf ≤ 1`, multilinear uniqueness over any field, total-degree
   minimality, and the exact bridge
   `(multilinearExtension (bitVal ℝ ∘ f)).totalDegree = PaperLib.BooleanFunction.realDegree f`,
   combining directly with `PaperLib.BooleanFunction.realDegree_le_booleanSensitivity_sq`
   (Huang 2019).
2. **Exact polynomial degree and sensitivity of disjoint-block tribes `blockTribes`**: for any
   family `P : Fin r → Finset (Fin n)` of pairwise disjoint nonempty coordinate blocks covering
   `Fin n`, the monotone DNF `blockTribes P` has explicit multilinear extension
   `1 - ∏ t, (1 - ∏ j ∈ P t, X j)`, top multilinear coefficient `(-1) ^ (r + 1)`, and full
   polynomial degree `n`; at the indicator of any block `P t₀` its pointwise sensitivity equals
   `(P t₀).card`; and when every block has uniform width `w ≥ 1` (`r ≥ 1`), its global sensitivity
   equals `max w r`. Specializing to `r = w = s ≥ 1` establishes quadratic tightness
   `degree = s ^ 2 = sensitivity ^ 2` of Huang's Sensitivity Theorem.
3. **Chung–Füredi–Graham–Seymour (1988) balanced modulo-`r_n` tribes and induced hypercube bound**:
   for every `1 ≤ n`, `cfgsTribes n` has sensitivity at most `⌈√n⌉` and top multilinear coefficient
   `(-1) ^ (cfgsNumTribes n + 1)`. Applying the Gotsman–Linial (1992) parity twist yields a subset
   `S ⊆ Fin n → Bool` of exact cardinality `2 ^ (n - 1) + 1` such that the induced subgraphs of
   `hypercubeGraph n` on both `S` and `Sᶜ` have maximum degree at most `⌈√n⌉`.

## Main definitions

- `PaperLib.BooleanFunction.blockTribes`: monotone DNF `⋁_{t : Fin r} ⋀_{j ∈ P t} z_j` associated
  to a family of coordinate blocks `P : Fin r → Finset (Fin n)`.
- `PaperLib.BooleanFunction.cfgsNumTribes`, `PaperLib.BooleanFunction.cfgsTribePart`,
  `PaperLib.BooleanFunction.cfgsTribes`: the Chung–Füredi–Graham–Seymour (1988) balanced
  modulo-`r_n` tribes partition and Boolean function on `BitString n`.

## Main results

- `PaperLib.BooleanFunction.degreeOf_indicatorPoly_le_one`,
  `PaperLib.BooleanFunction.degreeOf_multilinearExtension_le_one`,
  `PaperLib.BooleanFunction.eq_multilinearExtension_of_degreeOf_le_one_of_eval_eq`,
  `PaperLib.BooleanFunction.totalDegree_multilinearExtension_le_of_eval_eq`,
  `PaperLib.BooleanFunction.totalDegree_multilinearExtension_eq_totalDegree`,
  `PaperLib.BooleanFunction.totalDegree_multilinearExtension_eq_degree`,
  `PaperLib.BooleanFunction.totalDegree_multilinearExtension_le_sensitivity_sq`: multilinear
  uniqueness, degree minimality, `QueryComplexity.degree` equality, and Huang's quadratic bound.
- `PaperLib.BooleanFunction.sensitivity_blockTribes_le`,
  `PaperLib.BooleanFunction.multilinearExtension_blockTribes`,
  `PaperLib.BooleanFunction.topCoeff_multilinearExtension_blockTribes`,
  `PaperLib.BooleanFunction.degree_blockTribes`,
  `PaperLib.BooleanFunction.sensitivityAt_blockTribes_block`,
  `PaperLib.BooleanFunction.sensitivity_blockTribes_of_card_eq`,
  `PaperLib.BooleanFunction.degree_and_sensitivity_uniformBlockTribes`: exact multilinear
  representation, top coefficient, full degree, and sensitivity of disjoint-block and uniform
  tribes functions.
- `PaperLib.BooleanFunction.sensitivity_cfgsTribes_le`,
  `PaperLib.BooleanFunction.multilinearExtension_cfgsTribes`,
  `PaperLib.BooleanFunction.topCoeff_multilinearExtension_cfgsTribes`,
  `PaperLib.BooleanFunction.degree_cfgsTribes`,
  `PaperLib.SimpleGraph.exists_card_gt_half_maxDegree_induce_hypercubeGraph_le`: CFGS balanced
  tribes and tight induced hypercube subgraph upper bound.

## References

* F. R. K. Chung, Z. Füredi, R. L. Graham, and P. Seymour, *On induced subgraphs of the cube*,
  J. Combin. Theory Ser. A 49 (1988), no. 1, 180–187, doi:10.1016/0097-3165(88)90034-9.
* C. Gotsman and N. Linial, *The equivalence of two problems on the cube*,
  J. Combin. Theory Ser. A 61 (1992), no. 1, 142–146, doi:10.1016/0097-3165(92)90060-8.
* N. Nisan and M. Szegedy, *On the degree of Boolean functions as real polynomials*,
  Comput. Complexity 4 (1994), no. 4, 301–313, doi:10.1007/BF01263419.
* H. Buhrman and R. de Wolf, *Complexity measures and decision tree complexity: a survey*,
  Theoret. Comput. Sci. 288 (2002), no. 1, 21–43, doi:10.1016/S0304-3975(01)00144-X.
* H. Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Ann. of Math. (2) 190 (2019), no. 3, 949–955.
-/

public section

namespace PaperLib.BooleanFunction.Tribes

open _root_.MvPolynomial
open _root_.BooleanFunction (sensitiveCoords pointwiseSensitivity booleanSensitivity
  mem_sensitiveCoords_iff pointwiseSensitivity_le_booleanSensitivity flipCoord parity
  parity_flipCoord)

/-- `n`-bit Boolean strings `Fin n → Bool`. -/
abbrev BitString (n : ℕ) := Fin n → Bool

/-- Boolean functions on `n`-bit inputs. -/
abbrev BoolFun (n : ℕ) := (Fin n → Bool) → Bool

/-- Embed `Bool` into `{0, 1}` in any type with `0` and `1`. -/
@[expose]
def bitVal (R : Type*) [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Embed `Bool` into `{1, -1} ⊆ ℝ`, mapping `false ↦ 1` and `true ↦ -1`. -/
@[expose]
def signVal (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Multilinear Lagrange indicator polynomial `∏ i, (if a i then X i else 1 - X i)`. -/
@[expose]
noncomputable def indicatorPoly {ι R : Type*} [CommRing R] [Fintype ι] (a : ι → Bool) :
    MvPolynomial ι R :=
  ∏ i : ι, if a i then X i else 1 - X i

/-- Multilinear extension `∑ a, C (g a) * indicatorPoly a` of `g : (ι → Bool) → R`. -/
@[expose]
noncomputable def multilinearExtension {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → R) : MvPolynomial ι R :=
  ∑ a : ι → Bool, C (g a) * indicatorPoly a

/-- Minimum total degree of a multivariate polynomial over `K` agreeing with `g` on `{0, 1}^ι`. -/
@[expose]
noncomputable def polyTotalDegree {ι K : Type*} [Field K] [Fintype ι]
    (g : (ι → Bool) → K) : ℕ :=
  sInf {d : ℕ | ∃ p : MvPolynomial ι K,
    p.totalDegree ≤ d ∧ ∀ z : ι → Bool, p.eval (fun i ↦ bitVal K (z i)) = g z}

private lemma bitVal_true {R : Type*} [Zero R] [One R] : bitVal R true = 1 := rfl

private lemma bitVal_false {R : Type*} [Zero R] [One R] : bitVal R false = 0 := rfl

private lemma bitVal_pow {R : Type*} [MonoidWithZero R] (b : Bool) {k : ℕ} (hk : k ≠ 0) :
    bitVal R b ^ k = bitVal R b := by
  cases b
  · simp [bitVal, zero_pow hk]
  · simp [bitVal]

private lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> simp [signVal]

private lemma eval_indicatorPoly {ι R : Type*} [CommRing R] [Fintype ι]
    (a z : ι → Bool) :
    (indicatorPoly a : MvPolynomial ι R).eval (fun i ↦ bitVal R (z i)) =
      if z = a then 1 else 0 := by
  classical
  simp only [indicatorPoly, map_prod]
  by_cases hza : z = a
  · subst hza
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    cases hz : z i <;> simp [hz, bitVal]
  · rw [ite_eq_right hza]
    have hex : ∃ i, z i ≠ a i := by
      by_contra hall
      push Not at hall
      exact hza (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hzi : z i <;> cases hai : a i <;> simp_all [bitVal]

private lemma eval_multilinearExtension {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → R) (z : ι → Bool) :
    (multilinearExtension g).eval (fun i ↦ bitVal R (z i)) = g z := by
  classical
  simp only [multilinearExtension, map_sum, map_mul, eval_C, eval_indicatorPoly]
  rw [Finset.sum_eq_single z]
  · simp
  · intro a _ haz
    simp [Ne.symm haz]
  · intro h
    exact absurd (Finset.mem_univ z) h

private lemma totalDegree_X_le_one {ι R : Type*} [CommRing R] (i : ι) :
    (X i : MvPolynomial ι R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (X i : MvPolynomial ι R) 0, totalDegree_zero]
    exact Nat.zero_le 1
  · exact (totalDegree_X (R := R) i).le

private lemma totalDegree_indicatorPoly_le {ι R : Type*} [CommRing R] [Fintype ι]
    (a : ι → Bool) : (indicatorPoly a : MvPolynomial ι R).totalDegree ≤ Fintype.card ι := by
  refine (totalDegree_finsetProd Finset.univ _).trans ?_
  calc ∑ i : ι, (if a i then (X i : MvPolynomial ι R) else 1 - X i).totalDegree
      ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ ↦ by
        cases a i
        · simp only [Bool.false_eq_true, ↓reduceIte, sub_eq_add_neg]
          exact (totalDegree_add _ _).trans (max_le (by simp)
            ((totalDegree_neg _).trans_le (totalDegree_X_le_one i)))
        · simpa using totalDegree_X_le_one (R := R) i
    _ = Fintype.card ι := by simp

private lemma totalDegree_multilinearExtension_le {ι R : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (g : (ι → Bool) → R) :
    (multilinearExtension g).totalDegree ≤ Fintype.card ι := by
  refine totalDegree_finsetSum_le fun a _ ↦ ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_indicatorPoly_le a

private lemma prod_signVal_eq_signVal_parity {ι : Type*} [Fintype ι]
    (a : ι → Bool) : (∏ j : ι, signVal (a j)) = signVal (parity a) := by
  classical
  have hprod : (∏ j : ι, signVal (a j)) =
      (-1 : ℝ) ^ (_root_.BooleanFunction.boolSupport a).card := by
    have hsplit : (∏ j : ι, signVal (a j)) =
        ∏ j ∈ _root_.BooleanFunction.boolSupport a, (-1 : ℝ) := by
      rw [← Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have htrue : a j = true := by simpa [_root_.BooleanFunction.boolSupport] using hj
        simp [signVal, htrue]
      · have hfalse : a j = false := by
          by_contra hne
          exact hj (by simpa [_root_.BooleanFunction.boolSupport] using
            Bool.eq_true_of_not_eq_false hne)
        simp [signVal, hfalse]
    rw [hsplit, Finset.prod_const]
  rw [hprod, _root_.BooleanFunction.parity_def]
  rcases Nat.mod_two_eq_zero_or_one (_root_.BooleanFunction.boolSupport a).card with h0 | h1
  · simp [signVal, h0, Even.neg_one_pow (Nat.even_iff.mpr h0)]
  · simp [signVal, h1, Odd.neg_one_pow (Nat.odd_iff.mpr h1)]

/-! ### 1. Multilinear Uniqueness, Degree Bridge, and Huang's Sensitivity Bound -/

section MultilinearUniqueness

private lemma degreeOf_X_le_ite {ι R : Type*} [CommSemiring R] [DecidableEq ι] (j i : ι) :
    (X j : MvPolynomial ι R).degreeOf i ≤ if i = j then 1 else 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (X j : MvPolynomial ι R) 0, degreeOf_zero]
    exact Nat.zero_le _
  · rw [degreeOf_X]

private lemma degreeOf_affine_X_le {ι R : Type*} [CommRing R] [DecidableEq ι]
    (a b : R) (j i : ι) :
    (C a + C b * X j).degreeOf i ≤ if i = j then 1 else 0 := by
  refine (degreeOf_add_le i _ _).trans (max_le (by simp) ?_)
  exact (degreeOf_C_mul_le (X j) i b).trans (degreeOf_X_le_ite j i)

private lemma degreeOf_prod_X_le_one {ι R : Type*} [CommRing R] (s : Finset ι) (i : ι) :
    (∏ j ∈ s, (X j : MvPolynomial ι R)).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_prod_le i s _).trans ?_
  refine (Finset.sum_le_sum fun j _ ↦ degreeOf_X_le_ite (R := R) j i).trans ?_
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj)
      (fun h ↦ absurd hi h)]
    simp
  · rw [Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun (h : i = j) ↦ absurd (h.symm ▸ hj) hi]
    exact Nat.zero_le 1

/-- Every coordinate degree of `PaperLib.BooleanFunction.indicatorPoly` is at most `1`. -/
theorem degreeOf_indicatorPoly_le_one {ι R : Type*} [CommRing R] [Fintype ι]
    (a : ι → Bool) (i : ι) :
    (indicatorPoly a : MvPolynomial ι R).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_prod_le i Finset.univ _).trans ?_
  refine (Finset.sum_le_sum (g := fun j : ι ↦ if i = j then 1 else 0) fun j _ ↦ ?_).trans (by simp)
  cases ha : a j
  · simpa [ha, sub_eq_add_neg] using degreeOf_affine_X_le (1 : R) (-1) j i
  · simpa [ha] using degreeOf_X_le_ite (R := R) j i

/-- Every coordinate degree of `PaperLib.BooleanFunction.multilinearExtension` is at most `1`. -/
theorem degreeOf_multilinearExtension_le_one {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → R) (i : ι) :
    (multilinearExtension g).degreeOf i ≤ 1 := by
  refine (degreeOf_sum_le i Finset.univ _).trans (Finset.sup_le fun a _ ↦ ?_)
  exact (degreeOf_C_mul_le _ i _).trans (degreeOf_indicatorPoly_le_one a i)

/-- **Multilinear Uniqueness on `{0, 1}^ι`**: over any field `K` of characteristic not `2` (or any
field `K`, since `0 ≠ 1`), if `p : MvPolynomial ι K` satisfies `∀ i, p.degreeOf i ≤ 1` and agrees
with `g` at every Boolean point `bitPoint z`, then `p = multilinearExtension g`. -/
theorem eq_multilinearExtension_of_degreeOf_le_one_of_eval_eq {ι K : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] {p : MvPolynomial ι K} {g : (ι → Bool) → K}
    (hp : ∀ i : ι, p.degreeOf i ≤ 1)
    (heval : ∀ z : ι → Bool, p.eval (fun i ↦ bitVal K (z i)) = g z) :
    p = multilinearExtension g := by
  classical
  let S : ι → Finset K := fun _ ↦ ({0, 1} : Finset K)
  have hcard : ∀ i : ι, (S i).card = 2 := fun _ ↦ Finset.card_pair zero_ne_one
  refine PaperLib.MvPolynomial.eq_of_degreeOf_lt_card_of_eval_eq (S := S)
    (fun i ↦ by rw [hcard i]; exact Nat.lt_succ_of_le (hp i))
    (fun i ↦ by rw [hcard i]; exact Nat.lt_succ_of_le (degreeOf_multilinearExtension_le_one g i))
    fun u hu ↦ ?_
  let z : ι → Bool := fun i ↦ decide (u i = 1)
  have huz : u = fun i ↦ bitVal K (z i) := funext fun i ↦ by
    have hi := hu i
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1
    · simp [z, h0, zero_ne_one, bitVal]
    · simp [z, h1, bitVal]
  rw [huz, heval z, eval_multilinearExtension]

private lemma card_support_le_totalDegree {ι R : Type*} [CommSemiring R] {p : MvPolynomial ι R}
    {m : ι →₀ ℕ} (hm : m ∈ p.support) : m.support.card ≤ p.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun _ hi ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

/-- **Total-Degree Minimality of the Multilinear Extension**: over any field `K`, if
`p : MvPolynomial ι K` agrees with `g` on `{0, 1}^ι`, then
`(multilinearExtension g).totalDegree ≤ p.totalDegree`. -/
theorem totalDegree_multilinearExtension_le_of_eval_eq {ι K : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] {p : MvPolynomial ι K} {g : (ι → Bool) → K}
    (heval : ∀ z : ι → Bool, p.eval (fun i ↦ bitVal K (z i)) = g z) :
    (multilinearExtension g).totalDegree ≤ p.totalDegree := by
  let q : MvPolynomial ι K := ∑ m ∈ p.support, C (p.coeff m) * ∏ i ∈ m.support, X i
  have hq_deg : ∀ i : ι, q.degreeOf i ≤ 1 := fun i ↦
    (degreeOf_sum_le i p.support _).trans (Finset.sup_le fun m _ ↦
      (degreeOf_C_mul_le _ i _).trans (degreeOf_prod_X_le_one m.support i))
  have hq_eval : ∀ z : ι → Bool, q.eval (fun i ↦ bitVal K (z i)) = g z := fun z ↦ by
    rw [← heval z]
    conv_rhs => rw [p.as_sum]
    simp only [q, map_sum, map_mul, eval_C, map_prod, eval_X, eval_monomial, Finsupp.prod]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (p.coeff m * ·)
      (Finset.prod_congr rfl fun i hi ↦ (bitVal_pow (z i) (Finsupp.mem_support_iff.mp hi)).symm)
  rw [← eq_multilinearExtension_of_degreeOf_le_one_of_eval_eq hq_deg hq_eval]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd m.support _).trans ?_
  calc (∑ i ∈ m.support, (X i : MvPolynomial ι K).totalDegree)
      ≤ ∑ _i ∈ m.support, 1 := Finset.sum_le_sum fun i _ ↦ (totalDegree_X (R := K) i).le
    _ = m.support.card := by simp
    _ ≤ p.totalDegree := card_support_le_totalDegree hm

/-- Over any field `K`, the polynomial total degree `(multilinearExtension g).totalDegree`
coincides with `PaperLib.BooleanFunction.polyTotalDegree g`. -/
theorem totalDegree_multilinearExtension_eq_totalDegree {ι K : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → K) :
    (multilinearExtension g).totalDegree = polyTotalDegree g := by
  have hmem : (multilinearExtension g).totalDegree ∈
      {d : ℕ | ∃ p : MvPolynomial ι K,
        p.totalDegree ≤ d ∧ ∀ z : ι → Bool, p.eval (fun i ↦ bitVal K (z i)) = g z} :=
    ⟨multilinearExtension g, le_rfl, eval_multilinearExtension g⟩
  apply le_antisymm
  · obtain ⟨p, hp, hev⟩ := Nat.sInf_mem ⟨_, hmem⟩
    exact (totalDegree_multilinearExtension_le_of_eval_eq hev).trans hp
  · exact Nat.sInf_le hmem

/-- For every Boolean function `f : BoolFun n`, the total degree of its real multilinear
extension coincides with `PaperLib.BooleanFunction.realDegree f`. -/
theorem totalDegree_multilinearExtension_eq_degree {n : ℕ} (f : BoolFun n) :
    (multilinearExtension (fun x ↦ bitVal ℝ (f x))).totalDegree = realDegree f := by
  have hml : PaperLib.MvPolynomial.IsMultilinear (multilinearExtension (fun x ↦ bitVal ℝ (f x))) :=
    fun m hm i ↦ (degreeOf_le_iff.mp (degreeOf_multilinearExtension_le_one _ i)) m hm
  have hev : ∀ z : Fin n → Bool,
      _root_.BooleanFunction.evalBool (multilinearExtension (fun x ↦ bitVal ℝ (f x))) z =
        (f z).toReal := fun z ↦ by
    have hpt : (fun i : Fin n ↦ (z i).toReal) = (fun i : Fin n ↦ bitVal ℝ (z i)) :=
      funext fun i ↦ by cases z i <;> simp [bitVal]
    change (multilinearExtension (fun x ↦ bitVal ℝ (f x))).eval (fun i ↦ (z i).toReal) = _
    rw [hpt, eval_multilinearExtension]
    cases f z <;> simp [bitVal]
  exact (realDegree_eq_totalDegree_of_isMultilinear hml hev).symm

/-- **Huang's Sensitivity Theorem (Multilinear Extension Form on `Fin n`)**: for every Boolean
function `f : BoolFun n`,
`(multilinearExtension (fun x ↦ bitVal ℝ (f x))).totalDegree ≤ booleanSensitivity f ^ 2`, directly
from `PaperLib.BooleanFunction.realDegree_le_booleanSensitivity_sq`. -/
theorem totalDegree_multilinearExtension_le_sensitivity_sq {n : ℕ} (f : BoolFun n) :
    (multilinearExtension (fun x ↦ bitVal ℝ (f x))).totalDegree ≤
      booleanSensitivity f ^ 2 := by
  rw [totalDegree_multilinearExtension_eq_degree]
  exact realDegree_le_booleanSensitivity_sq f

end MultilinearUniqueness

/-! ### 2. General Disjoint-Block Tribes: Sensitivity and Top Multilinear Coefficient -/

section BlockTribes

private lemma coeff_sum_single_prod_affine {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∏ j ∈ s, (C (a j) + C (b j) * X j)).coeff (∑ j ∈ s, Finsupp.single j 1) = ∏ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    set P := ∏ j ∈ s, (C (a j) + C (b j) * X j)
    have hdeg_i : P.degreeOf i = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_prod_le i s _).trans ?_)
      rw [Finset.sum_eq_zero fun j hj ↦ ?_]
      have hij : i ≠ j := (ne_of_mem_of_not_mem hj hi).symm
      exact Nat.eq_zero_of_le_zero ((degreeOf_affine_X_le (a j) (b j) j i).trans_eq (by simp [hij]))
    have hadd : ∀ (p q : MvPolynomial ι ℝ) (m : ι →₀ ℕ),
        (p + q).coeff m = p.coeff m + q.coeff m := fun p q m ↦ by
      simp
    rw [Finset.prod_insert hi, Finset.sum_insert hi, add_mul, hadd, coeff_C_mul]
    have hzero : P.coeff (Finsupp.single i 1 + ∑ j ∈ s, Finsupp.single j 1) = 0 := by
      refine notMem_support_iff.mp (notMem_support_of_degreeOf_lt i ?_)
      rw [hdeg_i, add_apply, Finsupp.single_eq_same]
      omega
    have hmulX : (C (b i) * X i * P).coeff
        (Finsupp.single i 1 + ∑ j ∈ s, Finsupp.single j 1) = b i * ∏ j ∈ s, b j := by
      rw [mul_assoc, coeff_C_mul, coeff_X_mul, ih]
    rw [hzero, mul_zero, zero_add, hmulX, Finset.prod_insert hi]

/-- The disjoint-block monotone DNF (generalized tribes function) associated to a family of
coordinate blocks `P : Fin r → Finset (Fin n)`, returning `true` on `z : BitString n` iff at least
one block `P t` is identically `true`. -/
def blockTribes {n r : ℕ} (P : Fin r → Finset (Fin n)) : BoolFun n :=
  fun z ↦ decide (∃ t : Fin r, ∀ j ∈ P t, z j = true)

/-- `blockTribes P z = true` iff some block `P t` is all-`true`. -/
theorem blockTribes_eq_true_iff {n r : ℕ} {P : Fin r → Finset (Fin n)} {z : BitString n} :
    blockTribes P z = true ↔ ∃ t : Fin r, ∀ j ∈ P t, z j = true :=
  decide_eq_true_iff

/-- If every block `P t` has cardinality at most `k` and there are `r ≤ k` blocks, then
`blockTribes P` has global Boolean sensitivity at most `k`. -/
theorem sensitivity_blockTribes_le {n r k : ℕ} (P : Fin r → Finset (Fin n))
    (hcard : ∀ t : Fin r, (P t).card ≤ k) (hrk : r ≤ k) :
    booleanSensitivity (blockTribes P) ≤ k := by
  refine Finset.sup_le fun z _ ↦ ?_
  by_cases hfz : blockTribes P z = true
  · obtain ⟨t₀, ht₀⟩ := blockTribes_eq_true_iff.mp hfz
    refine (Finset.card_le_card (t := P t₀) fun i hi ↦ ?_).trans (hcard t₀)
    by_contra hnot
    have hflip : blockTribes P (Function.update z i (!z i)) = true :=
      blockTribes_eq_true_iff.mpr ⟨t₀, fun j hj ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hnot), ht₀ j hj]⟩
    exact (mem_sensitiveCoords_iff.mp hi) (hfz.trans hflip.symm)
  · have hfz_f : blockTribes P z = false := Bool.eq_false_iff.mpr hfz
    have hex : ∀ i ∈ sensitiveCoords (blockTribes P) z,
        ∃ t : Fin r, i ∈ P t ∧ z i = false ∧ ∀ j ∈ P t, j ≠ i → z j = true := by
      intro i hi
      have hne : blockTribes P (Function.update z i (!z i)) ≠ blockTribes P z :=
        (mem_sensitiveCoords_iff.mp hi).symm
      rw [hfz_f] at hne
      obtain ⟨t, ht⟩ := blockTribes_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hne)
      have hiP : i ∈ P t := by
        by_contra hnot
        exact hfz (blockTribes_eq_true_iff.mpr ⟨t, fun j hj ↦ by
          have := ht j hj
          rwa [Function.update_of_ne (ne_of_mem_of_not_mem hj hnot)] at this⟩)
      refine ⟨t, hiP, ?_, fun j hj hji ↦ ?_⟩
      · have h := ht i hiP
        rw [Function.update_self] at h
        simpa using h
      · have h := ht j hj
        rwa [Function.update_of_ne hji] at h
    choose tribeFn htribe using hex
    have hinj : ∀ i₁ (h₁ : i₁ ∈ sensitiveCoords (blockTribes P) z)
        i₂ (h₂ : i₂ ∈ sensitiveCoords (blockTribes P) z),
        tribeFn i₁ h₁ = tribeFn i₂ h₂ → i₁ = i₂ := by
      intro i₁ h₁ i₂ h₂ heq
      by_contra hne
      have hi₁_mem : i₁ ∈ P (tribeFn i₂ h₂) := heq ▸ (htribe i₁ h₁).1
      have htrue := (htribe i₂ h₂).2.2 i₁ hi₁_mem hne
      exact Bool.false_ne_true ((htribe i₁ h₁).2.1.symm.trans htrue)
    calc pointwiseSensitivity (blockTribes P) z
        = ((sensitiveCoords (blockTribes P) z).attach.image fun x ↦
            tribeFn x.val x.property).card :=
          (Finset.card_attach (s := sensitiveCoords (blockTribes P) z)).symm.trans
            (Finset.card_image_of_injOn fun x _ y _ hxy ↦
              Subtype.ext (hinj x.val x.property y.val y.property hxy)).symm
      _ ≤ Fintype.card (Fin r) := Finset.card_le_univ _
      _ = r := Fintype.card_fin r
      _ ≤ k := hrk

private noncomputable def blockTribesPoly {n r : ℕ}
    (P : Fin r → Finset (Fin n)) : MvPolynomial (Fin n) ℝ :=
  1 - ∏ t : Fin r, (1 - ∏ j ∈ P t, X j)

/-- Explicit real multilinear extension `1 - ∏ t, (1 - ∏ j ∈ P t, X j)` of `blockTribes P` for any
pairwise disjoint block family `P : Fin r → Finset (Fin n)`. -/
theorem multilinearExtension_blockTribes {n r : ℕ} (P : Fin r → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂)) :
    multilinearExtension (fun z ↦ bitVal ℝ (blockTribes P z)) =
      1 - ∏ t : Fin r, (1 - ∏ j ∈ P t, X j) := by
  change _ = blockTribesPoly P
  symm
  refine eq_multilinearExtension_of_degreeOf_le_one_of_eval_eq (fun i ↦ ?_) fun z ↦ ?_
  · dsimp only [blockTribesPoly]
    have hneg_deg : ∀ q : MvPolynomial (Fin n) ℝ, (-q).degreeOf i ≤ q.degreeOf i := fun q ↦ by
      rw [show -q = C (-1) * q by simp]
      exact degreeOf_C_mul_le q i (-1)
    rw [sub_eq_add_neg]
    refine (degreeOf_add_le i _ _).trans (max_le (by simp) ?_)
    refine (hneg_deg _).trans ((degreeOf_prod_le i Finset.univ _).trans ?_)
    have hfac : ∀ t : Fin r,
        (1 - ∏ j ∈ P t, (X j : MvPolynomial (Fin n) ℝ)).degreeOf i ≤
          if i ∈ P t then 1 else 0 := fun t ↦ by
      rw [sub_eq_add_neg]
      refine (degreeOf_add_le i _ _).trans (max_le (by simp) ?_)
      refine (hneg_deg _).trans ?_
      by_cases hi : i ∈ P t
      · simpa [hi] using degreeOf_prod_X_le_one (R := ℝ) (P t) i
      · simp only [hi, ↓reduceIte]
        refine (degreeOf_prod_le i (P t) _).trans ?_
        rw [Finset.sum_eq_zero fun j hj ↦ by
          rw [degreeOf_X]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hj) hi]
    refine (Finset.sum_le_sum fun t _ ↦ hfac t).trans ?_
    by_cases hex : ∃ t : Fin r, i ∈ P t
    · obtain ⟨t₀, ht₀⟩ := hex
      rw [Finset.sum_eq_single t₀ (fun t _ ht ↦ ?_) (fun h ↦ absurd (Finset.mem_univ t₀) h)]
      · simp [ht₀]
      · simp [Finset.disjoint_left.mp (hdisj t₀ t ht.symm) ht₀]
    · push Not at hex
      rw [Finset.sum_eq_zero fun t _ ↦ by simp [hex t]]
      exact Nat.zero_le 1
  · simp only [blockTribesPoly, map_sub, map_one, map_prod, eval_X]
    by_cases hfz : blockTribes P z = true
    · obtain ⟨t₀, ht₀⟩ := blockTribes_eq_true_iff.mp hfz
      have hprod0 : (∏ t : Fin r, (1 - ∏ j ∈ P t, bitVal ℝ (z j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t₀)
          (by rw [Finset.prod_eq_one fun j hj ↦ by simp [ht₀ j hj, bitVal], sub_self])
      rw [hfz, bitVal_true, hprod0, sub_zero]
    · have hfz_f : blockTribes P z = false := Bool.eq_false_iff.mpr hfz
      rw [blockTribes_eq_true_iff] at hfz
      push Not at hfz
      have hprod1 : (∏ t : Fin r, (1 - ∏ j ∈ P t, bitVal ℝ (z j))) = 1 :=
        Finset.prod_eq_one fun t _ ↦ by
          obtain ⟨j₀, hj₀P, hj₀ne⟩ := hfz t
          rw [Finset.prod_eq_zero hj₀P (by simp [Bool.eq_false_iff.mpr hj₀ne, bitVal]), sub_zero]
      rw [hfz_f, bitVal_false, hprod1, sub_self]

private lemma topCoeff_blockTribesPoly {n r : ℕ} (hr : 1 ≤ r) (P : Fin r → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂))
    (hne : ∀ t : Fin r, (P t).Nonempty)
    (hcov : Finset.univ.biUnion P = Finset.univ) :
    (blockTribesPoly P).coeff (∑ j : Fin n, Finsupp.single j 1) = (-1 : ℝ) ^ (r + 1) := by
  have hfac_deg : ∀ (t : Fin r) (i : Fin n), i ∉ P t →
      (1 - ∏ j ∈ P t, (X j : MvPolynomial (Fin n) ℝ)).degreeOf i = 0 := fun t i hi ↦ by
    refine Nat.eq_zero_of_le_zero ?_
    rw [sub_eq_add_neg]
    refine (degreeOf_add_le i _ _).trans (max_le (by simp) ?_)
    rw [show -(∏ j ∈ P t, (X j : MvPolynomial (Fin n) ℝ)) = C (-1) * ∏ j ∈ P t, X j by simp]
    refine (degreeOf_C_mul_le _ i (-1)).trans ((degreeOf_prod_le i (P t) _).trans ?_)
    rw [Finset.sum_eq_zero fun j hj ↦ by
      rw [degreeOf_X]; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hj) hi]
  have hprod_coeff : ∀ A : Finset (Fin r),
      (∏ t ∈ A, (1 - ∏ j ∈ P t, (X j : MvPolynomial (Fin n) ℝ))).coeff
        (∑ t ∈ A, ∑ j ∈ P t, Finsupp.single j 1) = (-1 : ℝ) ^ A.card := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert t₀ A ht₀ ih =>
      set R := ∏ t ∈ A, (1 - ∏ j ∈ P t, (X j : MvPolynomial (Fin n) ℝ))
      set m₀ := ∑ j ∈ P t₀, Finsupp.single j 1
      set mA := ∑ t ∈ A, ∑ j ∈ P t, Finsupp.single j 1
      obtain ⟨j₀, hj₀⟩ := hne t₀
      have hR_deg_j₀ : R.degreeOf j₀ = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_prod_le j₀ A _).trans
          (by rw [Finset.sum_eq_zero fun t ht ↦ hfac_deg t j₀
            (Finset.disjoint_left.mp (hdisj t₀ t (ne_of_mem_of_not_mem ht ht₀).symm) hj₀)]))
      have hsub_c : ∀ (p q : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ),
          (p - q).coeff m = p.coeff m - q.coeff m := fun p q m ↦ by simp
      rw [Finset.prod_insert ht₀, Finset.sum_insert ht₀, sub_mul, one_mul, hsub_c]
      have hR0 : R.coeff (m₀ + mA) = 0 := by
        refine notMem_support_iff.mp (notMem_support_of_degreeOf_lt j₀ ?_)
        rw [hR_deg_j₀, add_apply]
        have hm₀_j₀ : m₀ j₀ = 1 := by
          simp only [m₀, sum_apply]
          rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ Finsupp.single_eq_of_ne hj.symm)
            (fun h ↦ absurd hj₀ h), Finsupp.single_eq_same]
        omega
      have hQ_supp : ∀ m ∈ (∏ j ∈ P t₀, (X j : MvPolynomial (Fin n) ℝ)).support,
          m.support ⊆ P t₀ := fun m hm i hi ↦ by
        by_contra hnot
        have hdeg0 : (∏ j ∈ P t₀, (X j : MvPolynomial (Fin n) ℝ)).degreeOf i = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_prod_le i (P t₀) _).trans
            (by rw [Finset.sum_eq_zero fun j hj ↦ by
              rw [degreeOf_X]; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hj) hnot]))
        exact Finsupp.mem_support_iff.mp hi
          (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support i hm).trans hdeg0.le))
      have hR_supp : ∀ m ∈ R.support, Disjoint m.support (P t₀) := fun m hm ↦
        Finset.disjoint_right.mpr fun i hi hmi ↦ by
          have hdeg0 : R.degreeOf i = 0 :=
            Nat.eq_zero_of_le_zero ((degreeOf_prod_le i A _).trans
              (by rw [Finset.sum_eq_zero fun t ht ↦ hfac_deg t i
                (Finset.disjoint_left.mp (hdisj t₀ t (ne_of_mem_of_not_mem ht ht₀).symm) hi)]))
          exact Finsupp.mem_support_iff.mp hmi
            (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support i hm).trans hdeg0.le))
      have hmul_coeff : ((∏ j ∈ P t₀, X j) * R).coeff (m₀ + mA) =
          (∏ j ∈ P t₀, (X j : MvPolynomial (Fin n) ℝ)).coeff m₀ * R.coeff mA := by
        rw [coeff_mul]
        have hmem_anti : (m₀, mA) ∈ Finset.antidiagonal (m₀ + mA) :=
          Finset.mem_antidiagonal.mpr rfl
        rw [Finset.sum_eq_single (m₀, mA) (fun pq hpq hne_pq ↦ ?_) (fun h ↦ absurd hmem_anti h)]
        have hpq_eq : pq.1 + pq.2 = m₀ + mA := Finset.mem_antidiagonal.mp hpq
        by_contra hprod_ne
        have hp_mem := mem_support_iff.mpr (left_ne_zero_of_mul hprod_ne)
        have hq_mem := mem_support_iff.mpr (right_ne_zero_of_mul hprod_ne)
        have hp_eq : pq.1 = m₀ := by
          ext i
          have hsum_i := congrFun (congrArg DFunLike.coe hpq_eq) i
          simp only [FunLike.coe_add, Pi.add_apply] at hsum_i
          by_cases hi : i ∈ P t₀
          · have hq_i : pq.2 i = 0 := Finsupp.notMem_support_iff.mp
              (Finset.disjoint_right.mp (hR_supp pq.2 hq_mem) hi)
            have hmA_i : mA i = 0 := by
              simp only [mA, sum_apply]
              exact Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun j hj ↦
                Finsupp.single_eq_of_ne fun hij ↦ Finset.disjoint_left.mp
                  (hdisj t₀ t (ne_of_mem_of_not_mem ht ht₀).symm) hi (hij ▸ hj)
            omega
          · have hp_i : pq.1 i = 0 :=
              Finsupp.notMem_support_iff.mp fun h ↦ hi (hQ_supp pq.1 hp_mem h)
            have hm₀_i : m₀ i = 0 := by
              simp only [m₀, sum_apply]
              exact Finset.sum_eq_zero fun j hj ↦
                Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hj hi).symm
            omega
        exact hne_pq (Prod.ext hp_eq (add_left_cancel (hp_eq ▸ hpq_eq)))
      have hQ_coeff : (∏ j ∈ P t₀, (X j : MvPolynomial (Fin n) ℝ)).coeff m₀ = 1 := by
        simpa using coeff_sum_single_prod_affine (P t₀) (fun _ ↦ 0) (fun _ ↦ 1)
      rw [hR0, zero_sub, hmul_coeff, hQ_coeff, one_mul, ih,
        Finset.card_insert_of_notMem ht₀, pow_succ]
      ring
  have hsum_univ : (∑ t : Fin r, ∑ j ∈ P t, Finsupp.single j (1 : ℕ)) =
      ∑ j : Fin n, Finsupp.single j 1 := by
    rw [← Finset.sum_biUnion (fun t₁ _ t₂ _ h ↦ hdisj t₁ t₂ h), hcov]
  obtain ⟨j₁, -⟩ := hne ⟨0, hr⟩
  have hm_ne : (∑ j : Fin n, Finsupp.single j (1 : ℕ)) ≠ 0 := fun h0 ↦ by
    have := congrFun (congrArg DFunLike.coe h0) j₁; simp at this
  have hone0 : (1 : MvPolynomial (Fin n) ℝ).coeff (∑ j : Fin n, Finsupp.single j 1) = 0 := by
    rw [coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne
  have hsub_c : ∀ (p q : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ),
      (p - q).coeff m = p.coeff m - q.coeff m := fun p q m ↦ by simp
  rw [blockTribesPoly, hsub_c,
    hone0, zero_sub, ← hsum_univ, hprod_coeff Finset.univ,
    Finset.card_univ, Fintype.card_fin, pow_add, pow_one]
  ring

/-- For `1 ≤ r` and any partition `P : Fin r → Finset (Fin n)` of `Fin n` into `r` pairwise
disjoint nonempty blocks, the top multilinear coefficient of `blockTribes P` is `(-1) ^ (r + 1)`. -/
theorem topCoeff_multilinearExtension_blockTribes {n r : ℕ} (hr : 1 ≤ r)
    (P : Fin r → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂))
    (hne : ∀ t : Fin r, (P t).Nonempty)
    (hcov : Finset.univ.biUnion P = Finset.univ) :
    (multilinearExtension (fun z ↦ bitVal ℝ (blockTribes P z))).coeff
        (∑ j : Fin n, Finsupp.single j 1) = (-1 : ℝ) ^ (r + 1) := by
  rw [multilinearExtension_blockTribes P hdisj]
  exact topCoeff_blockTribesPoly hr P hdisj hne hcov

/-- For `1 ≤ r` and any partition `P : Fin r → Finset (Fin n)` of `Fin n` into `r` pairwise
disjoint nonempty blocks, `blockTribes P` has full polynomial degree `n`. -/
theorem degree_blockTribes {n r : ℕ} (hr : 1 ≤ r) (P : Fin r → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂))
    (hne : ∀ t : Fin r, (P t).Nonempty)
    (hcov : Finset.univ.biUnion P = Finset.univ) :
    realDegree (blockTribes P) = n := by
  rw [← totalDegree_multilinearExtension_eq_degree]
  refine le_antisymm ((totalDegree_multilinearExtension_le _).trans_eq (Fintype.card_fin _)) ?_
  have hmem : (∑ j : Fin n, Finsupp.single j (1 : ℕ)) ∈
      (multilinearExtension (fun z ↦ bitVal ℝ (blockTribes P z))).support :=
    mem_support_iff.mpr
      (by rw [topCoeff_multilinearExtension_blockTribes hr P hdisj hne hcov]; positivity)
  have hsupp : (∑ j : Fin n, Finsupp.single j (1 : ℕ)).support = Finset.univ := by
    ext j; simp
  calc n = (∑ j : Fin n, Finsupp.single j (1 : ℕ)).support.card := by simp [hsupp]
    _ ≤ _ := card_support_le_totalDegree hmem

/-- For any family `P : Fin r → Finset (Fin n)` of pairwise disjoint nonempty blocks, the pointwise
sensitivity of `blockTribes P` at the indicator `fun k ↦ decide (k ∈ P t₀)` of block `t₀` equals
`(P t₀).card`. -/
theorem sensitivityAt_blockTribes_block {n r : ℕ} (P : Fin r → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂))
    (hne : ∀ t : Fin r, (P t).Nonempty) (t₀ : Fin r) :
    pointwiseSensitivity (blockTribes P) (fun k ↦ decide (k ∈ P t₀)) = (P t₀).card := by
  set x₀ : BitString n := fun k ↦ decide (k ∈ P t₀)
  have hx₀_true : blockTribes P x₀ = true :=
    blockTribes_eq_true_iff.mpr ⟨t₀, fun j hj ↦ decide_eq_true hj⟩
  have hsens_eq : sensitiveCoords (blockTribes P) x₀ = P t₀ := by
    ext k
    rw [mem_sensitiveCoords_iff]
    change blockTribes P x₀ ≠ blockTribes P (Function.update x₀ k (!x₀ k)) ↔ k ∈ P t₀
    rw [hx₀_true]
    refine ⟨fun hflip ↦ ?_, fun hkP hflip ↦ ?_⟩
    · by_contra hnk
      refine hflip (blockTribes_eq_true_iff.mpr ⟨t₀, fun j hj ↦ ?_⟩).symm
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hnk)]
      exact decide_eq_true hj
    · obtain ⟨t, ht⟩ := blockTribes_eq_true_iff.mp hflip.symm
      by_cases htt : t = t₀
      · subst htt
        have hv := ht k hkP
        rw [Function.update_self] at hv
        simp [x₀, hkP] at hv
      · obtain ⟨j, hjP⟩ := hne t
        have hjt₀ : j ∉ P t₀ := Finset.disjoint_left.mp (hdisj t t₀ htt) hjP
        have hjk : j ≠ k := ne_of_mem_of_not_mem hkP hjt₀ |>.symm
        have hv := ht j hjP
        rw [Function.update_of_ne hjk] at hv
        simp [x₀, hjt₀] at hv
  exact congrArg Finset.card hsens_eq

private lemma sensitivityAt_blockTribes_transversal {n r : ℕ} (P : Fin r → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂))
    (hne : ∀ t : Fin r, (P t).Nonempty) :
    ∃ x₁ : BitString n, pointwiseSensitivity (blockTribes P) x₁ = r := by
  choose rep hrep using hne
  have hrep_inj : Function.Injective rep := fun t₁ t₂ h ↦ by
    by_contra hne_t
    exact Finset.disjoint_left.mp (hdisj t₁ t₂ hne_t) (hrep t₁) (h ▸ hrep t₂)
  let S : Finset (Fin n) := Finset.univ.map ⟨rep, hrep_inj⟩
  let x₁ : BitString n := fun k ↦ decide (k ∉ S)
  have hx₁_false : blockTribes P x₁ = false :=
    Bool.eq_false_iff.mpr fun h ↦ by
      obtain ⟨t, ht⟩ := blockTribes_eq_true_iff.mp h
      have hv := ht (rep t) (hrep t)
      have hmem : rep t ∈ S := Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩
      simp [x₁, hmem] at hv
  have hsens_eq : sensitiveCoords (blockTribes P) x₁ = S := by
    ext k
    rw [mem_sensitiveCoords_iff]
    change blockTribes P x₁ ≠ blockTribes P (Function.update x₁ k (!x₁ k)) ↔ k ∈ S
    rw [hx₁_false]
    refine ⟨fun hflip ↦ ?_, fun hkS ↦ ?_⟩
    · obtain ⟨t, ht⟩ := blockTribes_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hflip.symm)
      have hmem : rep t ∈ S := Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩
      have heq : rep t = k := by
        by_contra hne_k
        have hv := ht (rep t) (hrep t)
        rw [Function.update_of_ne hne_k] at hv
        simp [x₁, hmem] at hv
      exact heq ▸ hmem
    · obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hkS
      have ht : blockTribes P (Function.update x₁ (rep t) (!x₁ (rep t))) = true :=
        blockTribes_eq_true_iff.mpr ⟨t, fun j hj ↦ by
          by_cases hjr : j = rep t
          · rw [hjr, Function.update_self]
            have hmem : rep t ∈ S := Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩
            simp [x₁, hmem]
          · rw [Function.update_of_ne hjr]
            have hnotS : j ∉ S := fun hjS ↦ by
              obtain ⟨t', -, rfl⟩ := Finset.mem_map.mp hjS
              have htt' : t' ≠ t := fun h ↦ hjr (congrArg rep h)
              exact Finset.disjoint_left.mp (hdisj t' t htt') (hrep t') hj
            exact decide_eq_true hnotS⟩
      change false ≠ blockTribes P (Function.update x₁ (rep t) (!x₁ (rep t)))
      rw [ht]
      decide
  exact ⟨x₁, (congrArg Finset.card hsens_eq).trans (by simp [S])⟩

/-- For `1 ≤ w`, `1 ≤ r`, and any family `P : Fin r → Finset (Fin n)` of `r` pairwise disjoint
blocks each of exact width `w`, `blockTribes P` has exact global sensitivity `max w r`. -/
theorem sensitivity_blockTribes_of_card_eq {n r w : ℕ} (hw : 1 ≤ w) (hr : 1 ≤ r)
    (P : Fin r → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂))
    (hcard : ∀ t : Fin r, (P t).card = w) :
    booleanSensitivity (blockTribes P) = max w r := by
  have hne : ∀ t : Fin r, (P t).Nonempty :=
    fun t ↦ Finset.card_pos.mp (by rw [hcard t]; exact hw)
  refine le_antisymm
    (sensitivity_blockTribes_le P (fun t ↦ (hcard t).trans_le (le_max_left w r))
      (le_max_right w r))
    (max_le ?_ ?_)
  · have h0 := sensitivityAt_blockTribes_block P hdisj hne ⟨0, hr⟩
    rw [hcard ⟨0, hr⟩] at h0
    exact h0.symm.le.trans (pointwiseSensitivity_le_booleanSensitivity _ _)
  · obtain ⟨x₁, hx₁⟩ := sensitivityAt_blockTribes_transversal P hdisj hne
    exact hx₁.symm.le.trans (pointwiseSensitivity_le_booleanSensitivity _ _)

/-- **Exact Degree and Sensitivity of Uniform Width-`w`, `s`-Tribe DNF**: for `1 ≤ w` and `1 ≤ s`,
the standard partition of `Fin (s * w)` into `s` disjoint blocks of width `w` via `finProdFinEquiv`
gives a Boolean function of exact polynomial degree `s * w`, exact global sensitivity `max w s`,
and pointwise sensitivity `w` on tribe `0`. At `w = s ≥ 1`, `degree = s ^ 2 = sensitivity ^ 2`,
establishing quadratic tightness of Huang's Sensitivity Theorem. -/
theorem degree_and_sensitivity_uniformBlockTribes {w s : ℕ} (hw : 1 ≤ w) (hs : 1 ≤ s) :
    let P : Fin s → Finset (Fin (s * w)) := fun j ↦
      Finset.univ.map ⟨fun i : Fin w ↦ finProdFinEquiv (j, i), fun _ _ h ↦ by simpa using h⟩
    realDegree (blockTribes P) = s * w ∧
    booleanSensitivity (blockTribes P) = max w s ∧
    pointwiseSensitivity (blockTribes P) (fun k ↦ decide (k ∈ P ⟨0, hs⟩)) = w := by
  intro P
  have hmem : ∀ (j : Fin s) (k : Fin (s * w)), k ∈ P j ↔ (finProdFinEquiv.symm k).1 = j :=
    fun j k ↦ by
      simp only [P, Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨?_, fun h ↦ ⟨(finProdFinEquiv.symm k).2, h ▸ finProdFinEquiv.apply_symm_apply k⟩⟩
      rintro ⟨i, rfl⟩
      exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
  have hcard : ∀ j : Fin s, (P j).card = w := fun j ↦ by simp [P]
  have hdisj : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) :=
    fun j₁ j₂ h ↦ Finset.disjoint_left.mpr fun k h₁ h₂ ↦
      h (((hmem j₁ k).mp h₁).symm.trans ((hmem j₂ k).mp h₂))
  have hne : ∀ j : Fin s, (P j).Nonempty :=
    fun j ↦ Finset.card_pos.mp (by rw [hcard j]; exact hw)
  have hcov : Finset.univ.biUnion P = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun k ↦
      Finset.mem_biUnion.mpr ⟨(finProdFinEquiv.symm k).1, Finset.mem_univ _, (hmem _ k).mpr rfl⟩
  exact ⟨degree_blockTribes hs P hdisj hne hcov,
    sensitivity_blockTribes_of_card_eq hw hs P hdisj hcard,
    (sensitivityAt_blockTribes_block P hdisj hne ⟨0, hs⟩).trans (hcard ⟨0, hs⟩)⟩

end BlockTribes

/-! ### 4. Chung–Füredi–Graham–Seymour (1988) Balanced Modulo-`r_n` Tribes -/

section CFGSTribes

/-- Number of tribes `r_n := ⌈n / ⌈√n⌉⌉` in the Chung–Füredi–Graham–Seymour balanced tribes
partition on `BitString n`. -/
noncomputable def cfgsNumTribes (n : ℕ) : ℕ :=
  (n + Nat.ceil (Real.sqrt (n : ℝ)) - 1) / Nat.ceil (Real.sqrt (n : ℝ))

/-- The `t`-th modulo-`r_n` tribe part `{j : Fin n | j.val % cfgsNumTribes n = t.val}` of the
Chung–Füredi–Graham–Seymour partition. -/
noncomputable def cfgsTribePart (n : ℕ) (t : Fin (cfgsNumTribes n)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.val % cfgsNumTribes n = t.val

/-- Membership in `cfgsTribePart n t` holds iff `j.val % cfgsNumTribes n = t.val`. -/
@[simp, grind =]
theorem mem_cfgsTribePart_iff {n : ℕ} {t : Fin (cfgsNumTribes n)} {j : Fin n} :
    j ∈ cfgsTribePart n t ↔ j.val % cfgsNumTribes n = t.val := by
  simp [cfgsTribePart]

/-- The Chung–Füredi–Graham–Seymour (1988) balanced tribes function on `BitString n`, returning
`true` iff at least one residue class `cfgsTribePart n t` is identically `true`. -/
noncomputable def cfgsTribes (n : ℕ) : BoolFun n :=
  fun z ↦ decide (∃ t : Fin (cfgsNumTribes n), ∀ j ∈ cfgsTribePart n t, z j = true)

/-- `cfgsTribes n z = true` iff some tribe part `cfgsTribePart n t` is all-`true`. -/
theorem cfgsTribes_eq_true_iff {n : ℕ} {z : BitString n} :
    cfgsTribes n z = true ↔
      ∃ t : Fin (cfgsNumTribes n), ∀ j ∈ cfgsTribePart n t, z j = true :=
  decide_eq_true_iff

private lemma cfgs_params_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Nat.ceil (Real.sqrt (n : ℝ)) ∧
    n ≤ Nat.ceil (Real.sqrt (n : ℝ)) * Nat.ceil (Real.sqrt (n : ℝ)) ∧
    1 ≤ cfgsNumTribes n ∧
    cfgsNumTribes n ≤ Nat.ceil (Real.sqrt (n : ℝ)) ∧
    cfgsNumTribes n ≤ n ∧
    n ≤ cfgsNumTribes n * Nat.ceil (Real.sqrt (n : ℝ)) := by
  set k := Nat.ceil (Real.sqrt (n : ℝ))
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr <| by
    rw [ne_eq, Nat.ceil_eq_zero]
    exact not_le.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hn_le_kk : n ≤ k * k := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2
    rw [Real.sq_sqrt (Nat.cast_nonneg n), sq] at hsq
    exact_mod_cast hsq
  have hr_eq : cfgsNumTribes n = (n + k - 1) / k := rfl
  have hr_pos : 1 ≤ cfgsNumTribes n := by
    rw [hr_eq, Nat.le_div_iff_mul_le (by omega)]; omega
  have hr_le_k : cfgsNumTribes n ≤ k := by
    rw [hr_eq]
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
    calc n + k - 1 < n + k := by omega
      _ ≤ k * k + k := Nat.add_le_add_right hn_le_kk k
      _ = (k + 1) * k := by ring
  have hr_le_n : cfgsNumTribes n ≤ n := by
    rw [hr_eq]
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
    have hnk : n ≤ n * k := by simpa using Nat.mul_le_mul_left n hk_pos
    calc n + k - 1 < n + k := by omega
      _ ≤ n * k + k := Nat.add_le_add_right hnk k
      _ = (n + 1) * k := by ring
  have hn_le_rk : n ≤ cfgsNumTribes n * k := by
    have hdiv : k * cfgsNumTribes n + (n + k - 1) % k = n + k - 1 := by
      rw [hr_eq]; exact Nat.div_add_mod (n + k - 1) k
    have hmod : (n + k - 1) % k < k := Nat.mod_lt (n + k - 1) (by omega)
    rw [mul_comm]
    omega
  exact ⟨hk_pos, hn_le_kk, hr_pos, hr_le_k, hr_le_n, hn_le_rk⟩

private lemma cfgsTribePart_props {n : ℕ} (hn : 1 ≤ n) :
    (∀ t₁ t₂ : Fin (cfgsNumTribes n), t₁ ≠ t₂ →
      Disjoint (cfgsTribePart n t₁) (cfgsTribePart n t₂)) ∧
    (∀ t : Fin (cfgsNumTribes n), (cfgsTribePart n t).Nonempty) ∧
    (∀ t : Fin (cfgsNumTribes n), (cfgsTribePart n t).card ≤ Nat.ceil (Real.sqrt (n : ℝ))) ∧
    Finset.univ.biUnion (cfgsTribePart n) = Finset.univ := by
  obtain ⟨_hk1, -, _hr1, -, hr_le_n, hn_le_rk⟩ := cfgs_params_bounds hn
  set k := Nat.ceil (Real.sqrt (n : ℝ))
  set r := cfgsNumTribes n
  refine ⟨fun t₁ t₂ hne ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      hne (Fin.ext ((mem_cfgsTribePart_iff.mp hj₁).symm.trans (mem_cfgsTribePart_iff.mp hj₂))),
    fun t ↦ ⟨⟨t.val, lt_of_lt_of_le t.isLt hr_le_n⟩,
      by rw [mem_cfgsTribePart_iff, Nat.mod_eq_of_lt t.isLt]⟩,
    fun t ↦ ?_,
    Finset.eq_univ_iff_forall.mpr fun j ↦ Finset.mem_biUnion.mpr
      ⟨⟨j.val % r, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, mem_cfgsTribePart_iff.mpr rfl⟩⟩
  let qMap : {j : Fin n // j ∈ cfgsTribePart n t} → Fin k := fun j ↦
    ⟨j.val.val / r, (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [mul_comm]; exact lt_of_lt_of_le j.val.isLt hn_le_rk)⟩
  have hq_inj : Function.Injective qMap := fun j₁ j₂ hq ↦ by
    apply Subtype.ext; apply Fin.ext
    rw [← Nat.div_add_mod j₁.val.val r, ← Nat.div_add_mod j₂.val.val r,
      show j₁.val.val / r = j₂.val.val / r from congrArg Fin.val hq,
      mem_cfgsTribePart_iff.mp j₁.property, mem_cfgsTribePart_iff.mp j₂.property]
  rw [← Fintype.card_coe]
  exact (Fintype.card_le_of_injective qMap hq_inj).trans_eq (Fintype.card_fin k)

/-- For `1 ≤ n`, `cfgsTribes n` has Boolean sensitivity at most `⌈√n⌉`. -/
theorem sensitivity_cfgsTribes_le {n : ℕ} (hn : 1 ≤ n) :
    booleanSensitivity (cfgsTribes n) ≤ Nat.ceil (Real.sqrt (n : ℝ)) := by
  obtain ⟨-, -, hcard, -⟩ := cfgsTribePart_props hn
  obtain ⟨-, -, -, hr_le_k, -, -⟩ := cfgs_params_bounds hn
  exact sensitivity_blockTribes_le (cfgsTribePart n) hcard hr_le_k

/-- Explicit real multilinear extension of `cfgsTribes n` for `1 ≤ n`. -/
theorem multilinearExtension_cfgsTribes {n : ℕ} (hn : 1 ≤ n) :
    multilinearExtension (fun z ↦ bitVal ℝ (cfgsTribes n z)) =
      1 - ∏ t : Fin (cfgsNumTribes n), (1 - ∏ j ∈ cfgsTribePart n t, X j) :=
  multilinearExtension_blockTribes (cfgsTribePart n) (cfgsTribePart_props hn).1

/-- For `1 ≤ n`, the top multilinear coefficient of `cfgsTribes n` equals
`(-1) ^ (cfgsNumTribes n + 1)`. -/
theorem topCoeff_multilinearExtension_cfgsTribes {n : ℕ} (hn : 1 ≤ n) :
    (multilinearExtension (fun z ↦ bitVal ℝ (cfgsTribes n z))).coeff
        (∑ j : Fin n, Finsupp.single j 1) = (-1 : ℝ) ^ (cfgsNumTribes n + 1) := by
  obtain ⟨hdisj, hne, -, hcov⟩ := cfgsTribePart_props hn
  obtain ⟨-, -, hr1, -, -, -⟩ := cfgs_params_bounds hn
  exact topCoeff_multilinearExtension_blockTribes hr1 (cfgsTribePart n) hdisj hne hcov

/-- For `1 ≤ n`, `cfgsTribes n` has full polynomial degree `n`. -/
theorem degree_cfgsTribes {n : ℕ} (hn : 1 ≤ n) :
    realDegree (cfgsTribes n) = n := by
  obtain ⟨hdisj, hne, -, hcov⟩ := cfgsTribePart_props hn
  obtain ⟨-, -, hr1, -, -, -⟩ := cfgs_params_bounds hn
  exact degree_blockTribes hr1 (cfgsTribePart n) hdisj hne hcov

/-! ### 5. Gotsman–Linial Parity-Twist Top-Coefficient Identity -/

private lemma topCoeff_indicatorPoly {n : ℕ} (a : BitString n) :
    (indicatorPoly a : MvPolynomial (Fin n) ℝ).coeff (∑ i : Fin n, Finsupp.single i 1) =
      (-1 : ℝ) ^ n * signVal (parity a) := by
  have hrew : (indicatorPoly a : MvPolynomial (Fin n) ℝ) =
      ∏ j : Fin n, (C (if a j then (0 : ℝ) else 1) + C (if a j then (1 : ℝ) else -1) * X j) :=
    Finset.prod_congr rfl fun j _ ↦ by cases a j <;> simp [sub_eq_add_neg]
  rw [hrew, coeff_sum_single_prod_affine]
  have hfac : ∀ j : Fin n, (if a j then (1 : ℝ) else -1) = (-1 : ℝ) * signVal (a j) :=
    fun j ↦ by cases a j <;> simp [signVal]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact prod_signVal_eq_signVal_parity a

private lemma sum_signVal_parity {n : ℕ} (hn : 1 ≤ n) :
    (∑ a : BitString n, signVal (parity a)) = 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e : BitString n ≃ BitString n :=
    Function.Involutive.toPerm (fun a ↦ Function.update a i₀ (!a i₀)) fun a ↦ by
      ext j; by_cases hj : j = i₀ <;> simp [hj]
  have hflip : (∑ a : BitString n, signVal (parity a)) =
      -(∑ a : BitString n, signVal (parity a)) := by
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change signVal (parity (flipCoord i₀ a)) = -signVal (parity a)
    rw [parity_flipCoord, signVal_not]
  linarith

theorem two_mul_sign_mul_topCoeff_multilinearExtension {n : ℕ} (hn : 1 ≤ n)
    (f : BoolFun n) :
    2 * (-1 : ℝ) ^ n *
        (multilinearExtension (fun z ↦ bitVal ℝ (f z))).coeff (∑ i : Fin n, Finsupp.single i 1) =
      2 * ((Finset.univ.filter fun z : BitString n ↦ (f z ^^ parity z) = true).card : ℝ) -
        (2 ^ n : ℝ) := by
  rw [multilinearExtension, coeff_sum]
  simp_rw [coeff_C_mul, topCoeff_indicatorPoly]
  rw [Finset.mul_sum]
  have hterm : ∀ a : BitString n,
      2 * (-1 : ℝ) ^ n * (bitVal ℝ (f a) * ((-1 : ℝ) ^ n * signVal (parity a))) =
        signVal (parity a) + (2 * bitVal ℝ (f a ^^ parity a) - 1) := fun a ↦ by
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hcalc :
        2 * (-1 : ℝ) ^ n * (bitVal ℝ (f a) * ((-1 : ℝ) ^ n * signVal (parity a))) =
          2 * bitVal ℝ (f a) * signVal (parity a) := by
      calc 2 * (-1 : ℝ) ^ n * (bitVal ℝ (f a) * ((-1 : ℝ) ^ n * signVal (parity a)))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (2 * bitVal ℝ (f a) * signVal (parity a)) := by ring
        _ = 2 * bitVal ℝ (f a) * signVal (parity a) := by rw [hsq, one_mul]
    rw [hcalc]
    cases f a <;> cases parity a <;> norm_num [bitVal, signVal]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, sum_signVal_parity hn, zero_add, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have hsum_tw : (∑ a : BitString n, bitVal ℝ (f a ^^ parity a)) =
      ((Finset.univ.filter fun z : BitString n ↦ (f z ^^ parity z) = true).card : ℝ) := by
    have hbv : ∀ a : BitString n, bitVal ℝ (f a ^^ parity a) =
        if (f a ^^ parity a) = true then (1 : ℝ) else 0 :=
      fun a ↦ by cases (f a ^^ parity a) <;> simp [bitVal]
    simp_rw [hbv]
    rw [Finset.sum_boole]
  rw [hsum_tw, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  simp

end CFGSTribes

end PaperLib.BooleanFunction.Tribes

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.BooleanFunction.Tribes
open _root_.BooleanFunction (sensitiveCoords pointwiseSensitivity booleanSensitivity
  mem_sensitiveCoords_iff pointwiseSensitivity_le_booleanSensitivity flipCoord parity
  parity_flipCoord)

private lemma update_not_inj {n : ℕ} (x : BitString n) :
    Function.Injective (fun i : Fin n ↦ Function.update x i (!x i)) := by
  intro i₁ i₂ h
  by_contra hne
  have hval := congrFun h i₁
  simp only [Function.update_self, Function.update_of_ne hne] at hval
  exact Bool.not_ne_self (x i₁) hval

private lemma degree_induce_hypercube_eq {n : ℕ} (S : Finset (BitString n))
    (u : (S : Set (BitString n))) :
    ((hypercubeGraph n).induce (S : Set (BitString n))).degree u =
      ((hypercubeGraph n).neighborFinset u.val ∩ S).card := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : (S : Set (BitString n))) _ ↦ w.val) ?_
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro w hw
    exact Finset.mem_inter.mpr
      ⟨(mem_neighborFinset _ u.val w.val).mpr ((mem_neighborFinset _ u w).mp hw), w.property⟩
  · intro x hx
    obtain ⟨hadj, hxS⟩ := Finset.mem_inter.mp hx
    exact ⟨⟨x, hxS⟩, (mem_neighborFinset _ u ⟨x, hxS⟩).mpr
      ((mem_neighborFinset _ u.val x).mp hadj), rfl⟩

private lemma card_neighbor_inter_parityFiber {n : ℕ} (f : BoolFun n) (b : Bool)
    {x : BitString n} (hx : (f x ^^ parity x) = b) :
    ((hypercubeGraph n).neighborFinset x ∩
        Finset.univ.filter (fun z : BitString n ↦ (f z ^^ parity z) = b)).card =
      pointwiseSensitivity f x := by
  change _ = (sensitiveCoords f x).card
  rw [← Finset.card_image_of_injective _ (update_not_inj x)]
  congr 1
  ext y
  simp only [Finset.mem_inter, mem_neighborFinset, hypercubeGraph_adj_iff_exists_update_not,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_sensitiveCoords_iff]
  have hxor : ∀ i : Fin n,
      (f (Function.update x i (!x i)) ^^ parity (Function.update x i (!x i))) = b ↔
        f x ≠ f (flipCoord i x) := fun i ↦ by
    have hp : parity (Function.update x i (!x i)) = !parity x := parity_flipCoord i x
    rw [hp, ← hx]
    change (f (flipCoord i x) ^^ !parity x) = (f x ^^ parity x) ↔ f x ≠ f (flipCoord i x)
    cases f (flipCoord i x) <;> cases f x <;> cases parity x <;> decide
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i, rfl⟩, hyb⟩
    exact ⟨i, (hxor i).mp hyb, rfl⟩
  · rintro ⟨i, hsens, rfl⟩
    exact ⟨⟨i, rfl⟩, (hxor i).mpr hsens⟩

/-- **Chung–Füredi–Graham–Seymour (1988) Induced Hypercube Upper Bound**: for every `1 ≤ n`, there
exists a subset `S ⊆ Fin n → Bool` of exact cardinality `2 ^ (n - 1) + 1` such that the induced
subgraphs of `hypercubeGraph n` on both `S` and `Sᶜ` have maximum degree at most `⌈√n⌉`. -/
theorem exists_card_gt_half_maxDegree_induce_hypercubeGraph_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Finset (Fin n → Bool),
      S.card = 2 ^ (n - 1) + 1 ∧
      ((hypercubeGraph n).induce (S : Set (Fin n → Bool))).maxDegree ≤
        Nat.ceil (Real.sqrt (n : ℝ)) ∧
      ((hypercubeGraph n).induce ((Sᶜ : Finset (Fin n → Bool)) : Set (Fin n → Bool))).maxDegree ≤
        Nat.ceil (Real.sqrt (n : ℝ)) := by
  set f := cfgsTribes n
  set k := Nat.ceil (Real.sqrt (n : ℝ))
  set T : Finset (BitString n) := Finset.univ.filter fun z ↦ (f z ^^ parity z) = true
  have hTc_eq : Tᶜ = Finset.univ.filter fun z : BitString n ↦ (f z ^^ parity z) = false := by
    ext z; simp [T]
  have hsens : booleanSensitivity f ≤ k := sensitivity_cfgsTribes_le hn
  have hmax_T : ((hypercubeGraph n).induce (T : Set (BitString n))).maxDegree ≤ k := by
    refine maxDegree_le_of_forall_degree_le _ k fun u ↦ ?_
    rw [degree_induce_hypercube_eq,
      card_neighbor_inter_parityFiber f true (Finset.mem_filter.mp u.property).2]
    exact (pointwiseSensitivity_le_booleanSensitivity f u.val).trans hsens
  have hmax_Tc : ((hypercubeGraph n).induce
      ((Tᶜ : Finset (BitString n)) : Set (BitString n))).maxDegree ≤ k := by
    refine maxDegree_le_of_forall_degree_le _ k fun u ↦ ?_
    have hu_f : (f u.val ^^ parity u.val) = false :=
      Bool.eq_false_iff.mpr fun h ↦
        (Finset.mem_compl.mp u.property) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hdeg_eq : ((hypercubeGraph n).induce ((Tᶜ : Finset (BitString n)) :
        Set (BitString n))).degree u =
          ((hypercubeGraph n).neighborFinset u.val ∩ Tᶜ).card :=
      degree_induce_hypercube_eq Tᶜ u
    have hcard_eq : ((hypercubeGraph n).neighborFinset (u.val : BitString n) ∩ Tᶜ).card =
        pointwiseSensitivity f u.val := by
      simpa only [hTc_eq] using card_neighbor_inter_parityFiber f false hu_f
    rw [hdeg_eq, hcard_eq]
    exact (pointwiseSensitivity_le_booleanSensitivity f u.val).trans hsens
  have hid := two_mul_sign_mul_topCoeff_multilinearExtension hn f
  rw [topCoeff_multilinearExtension_cfgsTribes hn] at hid
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (cfgsNumTribes n + 1) = 1 ∨
      (-1 : ℝ) ^ n * (-1 : ℝ) ^ (cfgsNumTribes n + 1) = -1 := by
    rw [← pow_add]
    exact neg_one_pow_eq_or ℝ (n + (cfgsNumTribes n + 1))
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rcases n with _ | m
    · omega
    · simp [Nat.pow_succ']
  rcases hpow with hpos | hneg
  · have hT_card : T.card = 2 ^ (n - 1) + 1 := by
      have hnat : (2 * T.card : ℝ) = ((2 ^ n + 2 : ℕ) : ℝ) := by push_cast; linarith
      have hnat' : 2 * T.card = 2 ^ n + 2 := by exact_mod_cast hnat
      omega
    exact ⟨T, hT_card, hmax_T, hmax_Tc⟩
  · have hsum : T.card + Tᶜ.card = 2 ^ n := by
      rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hTc_card : Tᶜ.card = 2 ^ (n - 1) + 1 := by
      have hnat : (2 * T.card + 2 : ℝ) = ((2 ^ n : ℕ) : ℝ) := by push_cast; linarith
      have hnat' : 2 * T.card + 2 = 2 ^ n := by exact_mod_cast hnat
      omega
    refine ⟨Tᶜ, hTc_card, hmax_Tc, ?_⟩
    exact (compl_compl T).symm ▸ hmax_T

end PaperLib.SimpleGraph
