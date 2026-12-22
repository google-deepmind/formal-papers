module

public import PaperLib.Combinatorics.Enumerative.GaussianBinomial.Basic
public import PaperLib.Combinatorics.Polymatroid.Monotonicity
public import PaperLib.Algebra.Polynomial.LefschetzPolynomial
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import PaperLib.RingTheory.HabiroRing.QMultinomial
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sylvester Unimodality of Gaussian $q$-Binomials and Positivity Conjectures

This module proves Sylvester's unimodality theorem for the universal Gaussian $q$-binomial
polynomials $\binom{n}{k}_X \in \mathbb{Z}[X]$ and $q$-multinomial polynomials in Lean under
standard Lean axioms via Proctor's $\mathfrak{sl}_2(\mathbb{Q})$ representation on $k$-element
subsets of $\mathrm{Fin}\, n$, and formulates four canonical open positivity and unimodality
conjectures on Gaussian $q$-binomial coefficients together with unconditional structural
reductions, base cases, concrete positive instances, and hypothesis-sharpness counterexamples.

## Main declarations

- `QAnalogue.subsetShiftWeight`, `QAnalogue.choose_two_le_sum_val_of_card_eq`,
  `QAnalogue.sum_pow_subsetShiftWeight_eq_qBinom`,
  `QAnalogue.sum_pow_subsetShiftWeight_eq_polyQBinom`,
  `QAnalogue.coeff_polyQBinom_eq_card_powersetCard_filter`: shifted subset-sum weight on
  $k$-element subsets of $\mathrm{Fin}\, n$ and the subset-sum generating-function interpretation
  of $\binom{n}{k}_q$ and $\binom{n}{k}_X$.
- `QAnalogue.ProctorBasis`, `QAnalogue.ProctorSpace`, `QAnalogue.proctorWeightSubspace`,
  `QAnalogue.proctorX`, `QAnalogue.proctorY`, `QAnalogue.proctorH`, `QAnalogue.proctorXRestrict`,
  `QAnalogue.proctor_commutator_HX`, `QAnalogue.proctor_commutator_HY`,
  `QAnalogue.proctor_commutator_XY`, `QAnalogue.injective_proctorXRestrict`,
  `QAnalogue.coeff_polyQBinom_le_succ_of_two_mul_lt`,
  `QAnalogue.coeff_polyQBinom_succ_le_of_le_two_mul_add_one`: Proctor's
  $\mathfrak{sl}_2(\mathbb{Q})$ representation, commutation relations, strict-half injectivity, and
  adjacent coefficient inequalities for $\binom{n}{k}_X$.
- `QAnalogue.isLefschetzAt_polyQBinom`, `QAnalogue.isModeOfFin_half_coeff_polyQBinom`,
  `QAnalogue.isUnimodalFin_coeff_polyQBinom`, `QAnalogue.isLefschetzAt_polyQMultinom`:
  Sylvester's unimodality and Lefschetz theorems for Gaussian $q$-binomial and $q$-multinomial
  polynomials.
- `QAnalogue.BergeronGaussianConjecture`, `QAnalogue.ZanelloGaussianUnimodalConjecture`,
  `QAnalogue.BetaGaussianConjectureAt`, `QAnalogue.BetaGaussianConjecture`,
  `QAnalogue.AmdeberhanCallanProductConjecture`: canonical open positivity and unimodality
  conjectures on Gaussian $q$-binomial polynomials.
- `QAnalogue.isPalindromicAt_polyQBinom_sub_of_mul_eq`,
  `QAnalogue.ZanelloGaussianUnimodalConjecture.bergeronGaussianConjecture`,
  `QAnalogue.polyQBinom_beta_one_eq`, `QAnalogue.polyQBinom_product_zero_eq`,
  `QAnalogue.betaGaussianConjectureAt_one`,
  `QAnalogue.BergeronGaussianConjecture.betaGaussianConjectureAt_of_ne`,
  `QAnalogue.amdeberhanCallanProductConjecture_zero_left`,
  `QAnalogue.isLefschetzAt_polyQBinom_sub_one_two_three_six`,
  `QAnalogue.not_coeffLe_polyQBinom_unbalanced_witness`,
  `QAnalogue.not_coeffLe_polyQBinom_reversed_witness`,
  `QAnalogue.not_coeffLe_polyQBinom_product_reversed_witness`,
  `QAnalogue.not_coeffLe_polyQBinom_product_order_witness`: unconditional palindromicity,
  conjecture implications, boundary base cases, `(1, 2, 3, 6)` verification, and sharpness
  witnesses.

## References

* Tewodros Amdeberhan, David Callan, *Gaussian inequality*, arXiv:2304.03395 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace QAnalogue

/-! ### 1. Subset-Sum Generating Function for Gaussian $q$-Binomials -/

section SubsetSumGF

private lemma choose_two_succ_eq (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_le_sum_nat :
    ∀ (k : ℕ) {T : Finset ℕ}, T.card = k → k.choose 2 ≤ ∑ x ∈ T, x
  | 0, _, _ => by simp
  | k + 1, T, hT => by
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m := T.max' hne
    have hm : m ∈ T := Finset.max'_mem T hne
    have hcard_er : (T.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm]
      omega
    have hsub : T.erase m ⊆ Finset.range m := by
      intro x hx
      rw [Finset.mem_range]
      exact lt_of_le_of_ne (T.le_max' x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    have hkm : k ≤ m := by
      have hc := Finset.card_le_card hsub
      rwa [hcard_er, Finset.card_range] at hc
    have hih := choose_two_le_sum_nat k hcard_er
    have hsplit := (Finset.add_sum_erase T (fun x ↦ x) hm).symm
    rw [choose_two_succ_eq, hsplit]
    omega

/-- Any $k$-element subset $S \subseteq \mathrm{Fin}\, n$ has coordinate sum at least
$\binom{k}{2} = 0 + 1 + \dots + (k - 1)$. -/
theorem choose_two_le_sum_val_of_card_eq {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k) :
    k.choose 2 ≤ ∑ x ∈ S, (x : ℕ) := by
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hcard : (S.map emb).card = k := by rw [Finset.card_map, hS]
  have hle := choose_two_le_sum_nat k hcard
  rwa [Finset.sum_map] at hle

/-- The shifted subset-sum weight $\bigl(\sum_{x \in S} x\bigr) - \binom{k}{2}$ of a subset
$S \subseteq \mathrm{Fin}\, n$ at target cardinality $k$. -/
def subsetShiftWeight {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : ℕ :=
  (∑ x ∈ S, (x : ℕ)) - k.choose 2

/-- Explicit unfolding of `QAnalogue.subsetShiftWeight`. -/
lemma subsetShiftWeight_def {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    subsetShiftWeight k S = (∑ x ∈ S, (x : ℕ)) - k.choose 2 := rfl

/-- The shifted subset-sum weight of the empty subset at $k = 0$ vanishes. -/
@[simp, grind =]
lemma subsetShiftWeight_empty (n : ℕ) : subsetShiftWeight 0 (∅ : Finset (Fin n)) = 0 := by
  simp [subsetShiftWeight_def]

private lemma univ_fin_succ_eq_insert_last (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb) := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
  exact Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) x

private lemma last_notMem_map_castSuccEmb (n : ℕ) :
    Fin.last n ∉ (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
  intro i h
  have hv := congrArg Fin.val h
  rw [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at hv
  exact i.isLt.ne hv

private lemma subsetShiftWeight_map_castSuccEmb {n : ℕ} (k : ℕ) (T : Finset (Fin n)) :
    subsetShiftWeight k (T.map Fin.castSuccEmb) = subsetShiftWeight k T := by
  simp only [subsetShiftWeight_def, Finset.sum_map, Fin.castSuccEmb_apply, Fin.val_castSucc]

private lemma subsetShiftWeight_insert_last_map_castSuccEmb {n k : ℕ} (hk : k ≤ n)
    {T : Finset (Fin n)} (hT : T.card = k) :
    subsetShiftWeight (k + 1) (insert (Fin.last n) (T.map Fin.castSuccEmb)) =
      (n - k) + subsetShiftWeight k T := by
  have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := fun hmem ↦
    last_notMem_map_castSuccEmb n (Finset.map_subset_map.mpr (Finset.subset_univ T) hmem)
  have hsum :
      ∑ x ∈ insert (Fin.last n) (T.map Fin.castSuccEmb), (x : ℕ) =
        n + ∑ x ∈ T, (x : ℕ) := by
    rw [Finset.sum_insert hnot, Fin.val_last, Finset.sum_map]
    simp only [Fin.castSuccEmb_apply, Fin.val_castSucc]
  have hlb := choose_two_le_sum_val_of_card_eq hT
  rw [subsetShiftWeight_def, subsetShiftWeight_def, hsum, choose_two_succ_eq]
  omega

/-- Subset-sum generating function for Gaussian $q$-binomial coefficients over any semiring `A`:
for all $n, k \in \mathbb{N}$ and $q \in A$,
$\sum_{S \in \binom{\mathrm{Fin}\, n}{k}} q^{\sum_{x \in S} x - \binom{k}{2}} = \binom{n}{k}_q$. -/
theorem sum_pow_subsetShiftWeight_eq_qBinom {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, q ^ subsetShiftWeight k S =
      qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, qBinom_zero_left_succ]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_or_ge n k with hlt | hk
      · have hemp : (Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1) = ∅ := by
          rw [Finset.powersetCard_eq_empty, Finset.card_univ, Fintype.card_fin]
          omega
        rw [hemp, Finset.sum_empty, qBinom_eq_zero_of_lt q (by omega)]
      · let U : Finset (Fin (n + 1)) := (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb
        have hlast : Fin.last n ∉ U := last_notMem_map_castSuccEmb n
        have hdisj : Disjoint (U.powersetCard (k + 1))
            ((U.powersetCard k).image (insert (Fin.last n))) := by
          rw [Finset.disjoint_left]
          intro S hS1 hS2
          obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
          have hsub := (Finset.mem_powersetCard.mp hS1).1
          exact hlast (hsub (Finset.mem_insert_self _ _))
        have hinj :
            Set.InjOn (insert (Fin.last n)) (U.powersetCard k : Set (Finset (Fin (n + 1)))) := by
          intro S₁ hS₁ S₂ hS₂ heq
          have hn₁ : Fin.last n ∉ S₁ := fun h ↦
            hlast ((Finset.mem_powersetCard.mp hS₁).1 h)
          have hn₂ : Fin.last n ∉ S₂ := fun h ↦
            hlast ((Finset.mem_powersetCard.mp hS₂).1 h)
          have her := congrArg (fun S : Finset (Fin (n + 1)) ↦ S.erase (Fin.last n)) heq
          rwa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] at her
        rw [univ_fin_succ_eq_insert_last n, Finset.powersetCard_succ_insert hlast k,
          Finset.sum_union hdisj, Finset.sum_image hinj]
        have hright :
            ∑ T ∈ U.powersetCard k, q ^ subsetShiftWeight (k + 1) (insert (Fin.last n) T) =
              q ^ (n - k) * qBinom q n k := by
          rw [Finset.powersetCard_map, Finset.sum_map]
          calc
            ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                q ^ subsetShiftWeight (k + 1)
                  (insert (Fin.last n) ((Finset.mapEmbedding Fin.castSuccEmb).toEmbedding T))
              = ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                  q ^ (n - k) * q ^ subsetShiftWeight k T := by
                refine Finset.sum_congr rfl fun T hT ↦ ?_
                have hcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
                change q ^ subsetShiftWeight (k + 1)
                    (insert (Fin.last n) (T.map Fin.castSuccEmb)) = _
                rw [subsetShiftWeight_insert_last_map_castSuccEmb hk hcard, pow_add]
            _ = q ^ (n - k) * qBinom q n k := by
                rw [← Finset.mul_sum, ih k]
        have hleft :
            ∑ S ∈ U.powersetCard (k + 1), q ^ subsetShiftWeight (k + 1) S =
              qBinom q n (k + 1) := by
          rw [Finset.powersetCard_map, Finset.sum_map]
          calc
            ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
                q ^ subsetShiftWeight (k + 1)
                  ((Finset.mapEmbedding Fin.castSuccEmb).toEmbedding T)
              = ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
                  q ^ subsetShiftWeight (k + 1) T := by
                refine Finset.sum_congr rfl fun T _ ↦ ?_
                change q ^ subsetShiftWeight (k + 1) (T.map Fin.castSuccEmb) = _
                rw [subsetShiftWeight_map_castSuccEmb]
            _ = qBinom q n (k + 1) := ih (k + 1)
        rw [hleft, hright, qBinom_succ_succ']

/-- Subset-sum generating function for universal Gaussian $q$-binomial polynomials over any
semiring `R`: $\sum_{S \in \binom{\mathrm{Fin}\, n}{k}} X^{\sum_{x \in S} x - \binom{k}{2}} =
\binom{n}{k}_X$ in $R[X]$. -/
theorem sum_pow_subsetShiftWeight_eq_polyQBinom (R : Type*) [Semiring R] (n k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (Polynomial.X : R[X]) ^ subsetShiftWeight k S =
      polyQBinom R n k :=
  sum_pow_subsetShiftWeight_eq_qBinom (Polynomial.X : R[X]) n k

/-- Combinatorial coefficient formula for Gaussian $q$-binomial polynomials: for all
$n, k, j \in \mathbb{N}$, $[X^j] \binom{n}{k}_X$ counts the $k$-element subsets
$S \subseteq \mathrm{Fin}\, n$ satisfying $\bigl(\sum_{x \in S} x\bigr) - \binom{k}{2} = j$. -/
theorem coeff_polyQBinom_eq_card_powersetCard_filter (n k j : ℕ) :
    (polyQBinom ℤ n k).coeff j =
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter
        fun S : Finset (Fin n) ↦ (∑ x ∈ S, (x : ℕ)) - k.choose 2 = j).card := by
  rw [← sum_pow_subsetShiftWeight_eq_polyQBinom ℤ n k, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, subsetShiftWeight_def]
  rw [Finset.sum_boole]
  refine congrArg Nat.cast (congrArg Finset.card ?_)
  ext S
  simp only [Finset.mem_filter, eq_comm]

/-- For every $k$-element subset $S \subseteq \mathrm{Fin}\, n$, its shifted subset-sum weight is
at most $k(n - k)$. -/
theorem subsetShiftWeight_le_mul_of_mem_powersetCard {n k : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
    subsetShiftWeight k S ≤ k * (n - k) := by
  have hk : k ≤ n := by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    have hle := Finset.card_le_card hsub
    rwa [hcard, Finset.card_univ, Fintype.card_fin] at hle
  by_contra hgt
  have hlt : (polyQBinom ℤ n k).natDegree < subsetShiftWeight k S := by
    rw [natDegree_polyQBinom ℤ hk]
    omega
  have hzero : (polyQBinom ℤ n k).coeff (subsetShiftWeight k S) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  rw [coeff_polyQBinom_eq_card_powersetCard_filter] at hzero
  have hpos : 0 < (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      fun T : Finset (Fin n) ↦ (∑ x ∈ T, (x : ℕ)) - k.choose 2 = subsetShiftWeight k S).card :=
    Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, rfl⟩⟩
  omega

end SubsetSumGF

/-! ### 2. Proctor's $\mathfrak{sl}_2(\mathbb{Q})$ Representation and Strict-Half Injectivity -/

section ProctorSl2

/-- Basis index type of $k$-element subsets of $\mathrm{Fin}\, n$. -/
abbrev ProctorBasis (n k : ℕ) : Type :=
  {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k}

/-- Rational vector space $\mathbb{Q}^{\binom{\mathrm{Fin}\, n}{k}}$ carrying Proctor's
$\mathfrak{sl}_2(\mathbb{Q})$ representation. -/
abbrev ProctorSpace (n k : ℕ) : Type :=
  ProctorBasis n k → ℚ

/-- Adjacent pairs $(x, x + 1)$ in $\mathrm{Fin}\, n \times \mathrm{Fin}\, n$. -/
def proctorAdjPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ (p.1 : ℕ) + 1 = (p.2 : ℕ)

/-- Explicit unfolding of `QAnalogue.proctorAdjPairs`. -/
lemma proctorAdjPairs_def (n : ℕ) :
    proctorAdjPairs n = Finset.univ.filter fun p : Fin n × Fin n ↦ (p.1 : ℕ) + 1 = (p.2 : ℕ) :=
  rfl

private lemma mem_adjPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ proctorAdjPairs n ↔ (p.1 : ℕ) + 1 = (p.2 : ℕ) := by
  simp [proctorAdjPairs]

private lemma fst_ne_snd_of_mem_adjPairs {n : ℕ} {p : Fin n × Fin n}
    (hp : p ∈ proctorAdjPairs n) : p.1 ≠ p.2 := by
  have h := mem_adjPairs_iff.mp hp
  intro heq
  have hv := congrArg Fin.val heq
  omega

/-- Replace element `u` by `v` in a subset `S : Finset (Fin n)`. -/
def proctorSwapFinset {n : ℕ} (S : Finset (Fin n)) (u v : Fin n) : Finset (Fin n) :=
  insert v (S.erase u)

/-- Explicit unfolding of `QAnalogue.proctorSwapFinset`. -/
lemma proctorSwapFinset_def {n : ℕ} (S : Finset (Fin n)) (u v : Fin n) :
    proctorSwapFinset S u v = insert v (S.erase u) := rfl

private lemma swapFinset_mem_powersetCard {n k : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k) {u v : Fin n}
    (hu : u ∈ S) (hv : v ∉ S) :
    proctorSwapFinset S u v ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
  rw [Finset.mem_powersetCard] at hS ⊢
  refine ⟨Finset.subset_univ _, ?_⟩
  have hve : v ∉ S.erase u := fun h ↦ hv (Finset.mem_of_mem_erase h)
  rw [proctorSwapFinset, Finset.card_insert_of_notMem hve, Finset.card_erase_of_mem hu]
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u, hu⟩
  omega

private lemma swapFinset_invol {n : ℕ} {S : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ S) (hv : v ∉ S) :
    proctorSwapFinset (proctorSwapFinset S u v) v u = S := by
  have hve : v ∉ S.erase u := fun h ↦ hv (Finset.mem_of_mem_erase h)
  rw [proctorSwapFinset, proctorSwapFinset, Finset.erase_insert hve, Finset.insert_erase hu]

/-- Extension of `f : ProctorSpace n k` by zero to arbitrary subsets `S : Finset (Fin n)`. -/
def proctorExtFn {n k : ℕ} (f : ProctorSpace n k) (S : Finset (Fin n)) : ℚ :=
  if h : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k then f ⟨S, h⟩ else 0

/-- Explicit unfolding of `QAnalogue.proctorExtFn`. -/
lemma proctorExtFn_def {n k : ℕ} (f : ProctorSpace n k) (S : Finset (Fin n)) :
    proctorExtFn f S =
      if h : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k then f ⟨S, h⟩ else 0 := rfl

private lemma extFn_coe {n k : ℕ} (f : ProctorSpace n k) (T : ProctorBasis n k) :
    proctorExtFn f T.val = f T := by
  simp [proctorExtFn, T.property]

private lemma extFn_add {n k : ℕ} (f g : ProctorSpace n k) (S : Finset (Fin n)) :
    proctorExtFn (f + g) S = proctorExtFn f S + proctorExtFn g S := by
  dsimp only [proctorExtFn, Pi.add_apply]; split_ifs <;> simp

private lemma extFn_smul {n k : ℕ} (r : ℚ) (f : ProctorSpace n k) (S : Finset (Fin n)) :
    proctorExtFn (r • f) S = r * proctorExtFn f S := by
  dsimp only [proctorExtFn, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Weighted adjacent-swap linear endomorphism on `ProctorSpace n k`. -/
def proctorSwapStep (n k : ℕ) (u v : Fin n × Fin n → Fin n)
    (wt : Fin n × Fin n → ℚ) : ProctorSpace n k →ₗ[ℚ] ProctorSpace n k where
  toFun f T := ∑ p ∈ proctorAdjPairs n,
    if u p ∈ T.val ∧
        v p ∉ T.val then wt p * proctorExtFn f (proctorSwapFinset T.val (u p) (v p)) else 0
  map_add' f g := by
    ext T; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · rw [extFn_add, mul_add]
    · simp
  map_smul' r f := by
    ext T; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · rw [extFn_smul, mul_left_comm]
    · simp

/-- Raising weight $n - (x + 1)$ associated to an adjacent pair $(x, x + 1)$. -/
def proctorCX (n : ℕ) (p : Fin n × Fin n) : ℚ := ((n - (p.2 : ℕ) : ℕ) : ℚ)

/-- Explicit unfolding of `QAnalogue.proctorCX`. -/
lemma proctorCX_def (n : ℕ) (p : Fin n × Fin n) :
    proctorCX n p = ((n - (p.2 : ℕ) : ℕ) : ℚ) := rfl

/-- Lowering weight $x + 1$ associated to an adjacent pair $(x, x + 1)$. -/
def proctorCY {n : ℕ} (p : Fin n × Fin n) : ℚ := ((p.2 : ℕ) : ℚ)

/-- Explicit unfolding of `QAnalogue.proctorCY`. -/
lemma proctorCY_def {n : ℕ} (p : Fin n × Fin n) :
    proctorCY p = ((p.2 : ℕ) : ℚ) := rfl

/-- Proctor's $\mathfrak{sl}_2(\mathbb{Q})$ raising operator $X$ on `ProctorSpace n k`, increasing
shifted subset-sum weight by $1$. -/
def proctorX (n k : ℕ) : ProctorSpace n k →ₗ[ℚ] ProctorSpace n k :=
  proctorSwapStep n k Prod.snd Prod.fst (proctorCX n)

/-- Explicit unfolding of `QAnalogue.proctorX`. -/
lemma proctorX_def (n k : ℕ) :
    proctorX n k = proctorSwapStep n k Prod.snd Prod.fst (proctorCX n) := rfl

/-- Pointwise evaluation formula for `QAnalogue.proctorX`. -/
lemma proctorX_apply (n k : ℕ) (f : ProctorSpace n k) (T : ProctorBasis n k) :
    proctorX n k f T = ∑ p ∈ proctorAdjPairs n,
      if p.2 ∈ T.val ∧ p.1 ∉ T.val then
        proctorCX n p * proctorExtFn f (proctorSwapFinset T.val p.2 p.1)
      else 0 := rfl

/-- Proctor's $\mathfrak{sl}_2(\mathbb{Q})$ lowering operator $Y$ on `ProctorSpace n k`,
decreasing shifted subset-sum weight by $1$. -/
def proctorY (n k : ℕ) : ProctorSpace n k →ₗ[ℚ] ProctorSpace n k :=
  proctorSwapStep n k Prod.fst Prod.snd proctorCY

/-- Explicit unfolding of `QAnalogue.proctorY`. -/
lemma proctorY_def (n k : ℕ) :
    proctorY n k = proctorSwapStep n k Prod.fst Prod.snd proctorCY := rfl

/-- Pointwise evaluation formula for `QAnalogue.proctorY`. -/
lemma proctorY_apply (n k : ℕ) (f : ProctorSpace n k) (T : ProctorBasis n k) :
    proctorY n k f T = ∑ p ∈ proctorAdjPairs n,
      if p.1 ∈ T.val ∧ p.2 ∉ T.val then
        proctorCY p * proctorExtFn f (proctorSwapFinset T.val p.1 p.2)
      else 0 := rfl

/-- Proctor's Cartan weight operator $H$ on `ProctorSpace n k`, scaling functions supported in
weight $j$ by $2 j - k(n - k)$. -/
def proctorH (n k : ℕ) : ProctorSpace n k →ₗ[ℚ] ProctorSpace n k where
  toFun f T := (2 * (subsetShiftWeight k T.val : ℚ) - ((k * (n - k) : ℕ) : ℚ)) * f T
  map_add' _ _ := by ext; simp only [Pi.add_apply, mul_add]
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm]

/-- Pointwise evaluation formula for `QAnalogue.proctorH`. -/
lemma proctorH_def (n k : ℕ) (f : ProctorSpace n k) (T : ProctorBasis n k) :
    proctorH n k f T =
      (2 * (subsetShiftWeight k T.val : ℚ) - ((k * (n - k) : ℕ) : ℚ)) * f T := rfl

private lemma subsetShiftWeight_swap_down {n k : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k)
    {p : Fin n × Fin n} (hp : p ∈ proctorAdjPairs n) (hp2 : p.2 ∈ S) (hp1 : p.1 ∉ S) :
    subsetShiftWeight k S = subsetShiftWeight k (proctorSwapFinset S p.2 p.1) + 1 := by
  have hp_eq := mem_adjPairs_iff.mp hp
  have hswap := swapFinset_mem_powersetCard hS hp2 hp1
  have hlb' := choose_two_le_sum_val_of_card_eq (Finset.mem_powersetCard.mp hswap).2
  have hp1e : p.1 ∉ S.erase p.2 := fun h ↦ hp1 (Finset.mem_of_mem_erase h)
  have hsum' : ∑ x ∈ proctorSwapFinset S p.2 p.1, (x : ℕ) =
      (p.1 : ℕ) + ∑ x ∈ S.erase p.2, (x : ℕ) :=
    Finset.sum_insert hp1e
  have hsumS := (Finset.add_sum_erase S (fun x : Fin n ↦ (x : ℕ)) hp2).symm
  rw [subsetShiftWeight_def, subsetShiftWeight_def, hsumS, hsum']
  omega

private lemma subsetShiftWeight_swap_up {n k : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k)
    {q : Fin n × Fin n} (hq : q ∈ proctorAdjPairs n) (hq1 : q.1 ∈ S) (hq2 : q.2 ∉ S) :
    subsetShiftWeight k (proctorSwapFinset S q.1 q.2) = subsetShiftWeight k S + 1 := by
  have hswap := swapFinset_mem_powersetCard hS hq1 hq2
  have hne := fst_ne_snd_of_mem_adjPairs hq
  have hq1_out : q.1 ∉ proctorSwapFinset S q.1 q.2 := by simp [proctorSwapFinset, hne]
  have hdown := subsetShiftWeight_swap_down hswap hq (Finset.mem_insert_self _ _) hq1_out
  rwa [swapFinset_invol hq1 hq2] at hdown

private def termXY {n k : ℕ} (f : ProctorSpace n k) (T : ProctorBasis n k)
    (p q : Fin n × Fin n) : ℚ :=
  if (p.2 ∈ T.val ∧ p.1 ∉ T.val) ∧
      q.1 ∈ proctorSwapFinset T.val p.2 p.1 ∧ q.2 ∉ proctorSwapFinset T.val p.2 p.1 then
    proctorCX n p * proctorCY q *
      proctorExtFn f (proctorSwapFinset (proctorSwapFinset T.val p.2 p.1) q.1 q.2)
  else 0

private def termYX {n k : ℕ} (f : ProctorSpace n k) (T : ProctorBasis n k)
    (p q : Fin n × Fin n) : ℚ :=
  if (q.1 ∈ T.val ∧ q.2 ∉ T.val) ∧
      p.2 ∈ proctorSwapFinset T.val q.1 q.2 ∧ p.1 ∉ proctorSwapFinset T.val q.1 q.2 then
    proctorCX n p * proctorCY q *
      proctorExtFn f (proctorSwapFinset (proctorSwapFinset T.val q.1 q.2) p.2 p.1)
  else 0

private lemma proctorX_proctorY_apply {n k : ℕ} (f : ProctorSpace n k) (T : ProctorBasis n k) :
    proctorX n k (proctorY n k f) T =
      ∑ p ∈ proctorAdjPairs n, ∑ q ∈ proctorAdjPairs n, termXY f T p q := by
  change ∑ p ∈ proctorAdjPairs n, _ = _
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.2 ∈ T.val ∧ p.1 ∉ T.val
  · have hmem := swapFinset_mem_powersetCard T.property hp.1 hp.2
    rw [ite_eq_left hp]
    have hext : proctorExtFn (proctorY n k f) (proctorSwapFinset T.val p.2 p.1) =
        proctorY n k f ⟨proctorSwapFinset T.val p.2 p.1, hmem⟩ := dite_eq_left hmem
    rw [hext]
    change proctorCX n p * ∑ q ∈ proctorAdjPairs n, _ = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [termXY]
    by_cases hq : q.1 ∈ proctorSwapFinset T.val p.2 p.1 ∧ q.2 ∉ proctorSwapFinset T.val p.2 p.1
    · rw [ite_eq_left hq, ite_eq_left ⟨hp, hq⟩]; ring
    · rw [ite_eq_right hq, ite_eq_right (fun h ↦ hq h.2), mul_zero]
  · rw [ite_eq_right hp]
    symm
    exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun h ↦ hp h.1

private lemma proctorY_proctorX_apply {n k : ℕ} (f : ProctorSpace n k) (T : ProctorBasis n k) :
    proctorY n k (proctorX n k f) T =
      ∑ p ∈ proctorAdjPairs n, ∑ q ∈ proctorAdjPairs n, termYX f T p q := by
  rw [Finset.sum_comm]
  change ∑ q ∈ proctorAdjPairs n, _ = _
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q.1 ∈ T.val ∧ q.2 ∉ T.val
  · have hmem := swapFinset_mem_powersetCard T.property hq.1 hq.2
    rw [ite_eq_left hq]
    have hext : proctorExtFn (proctorX n k f) (proctorSwapFinset T.val q.1 q.2) =
        proctorX n k f ⟨proctorSwapFinset T.val q.1 q.2, hmem⟩ := dite_eq_left hmem
    rw [hext]
    change proctorCY q * ∑ p ∈ proctorAdjPairs n, _ = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [termYX]
    by_cases hp : p.2 ∈ proctorSwapFinset T.val q.1 q.2 ∧ p.1 ∉ proctorSwapFinset T.val q.1 q.2
    · rw [ite_eq_left hp, ite_eq_left ⟨hq, hp⟩]; ring
    · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp h.2), mul_zero]
  · rw [ite_eq_right hq]
    symm
    exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun h ↦ hq h.1

private lemma termXY_eq_termYX_of_ne {n k : ℕ} (f : ProctorSpace n k) (T : ProctorBasis n k)
    {p q : Fin n × Fin n} (hp : p ∈ proctorAdjPairs n) (hq : q ∈ proctorAdjPairs n)
    (hne : p ≠ q) : termXY f T p q = termYX f T p q := by
  have hp_eq := mem_adjPairs_iff.mp hp
  have hq_eq := mem_adjPairs_iff.mp hq
  have hp_ne := fst_ne_snd_of_mem_adjPairs hp
  have hq_ne := fst_ne_snd_of_mem_adjPairs hq
  have h11 : p.1 ≠ q.1 := fun h1 ↦ hne <| by
    have hv := congrArg Fin.val h1; ext <;> omega
  have h22 : p.2 ≠ q.2 := fun h2 ↦ hne <| by
    have hv := congrArg Fin.val h2; ext <;> omega
  have hc1 :
      ((p.2 ∈ T.val ∧ p.1 ∉ T.val) ∧
          q.1 ∈ proctorSwapFinset T.val p.2 p.1 ∧ q.2 ∉ proctorSwapFinset T.val p.2 p.1) ↔
        p.2 ∈ T.val ∧ p.1 ∉ T.val ∧ q.1 ∈ T.val ∧ q.2 ∉ T.val ∧ p.2 ≠ q.1 ∧ p.1 ≠ q.2 := by
    simp only [proctorSwapFinset, Finset.mem_insert, Finset.mem_erase]; grind
  have hc2 :
      ((q.1 ∈ T.val ∧ q.2 ∉ T.val) ∧
          p.2 ∈ proctorSwapFinset T.val q.1 q.2 ∧ p.1 ∉ proctorSwapFinset T.val q.1 q.2) ↔
        p.2 ∈ T.val ∧ p.1 ∉ T.val ∧ q.1 ∈ T.val ∧ q.2 ∉ T.val ∧ p.2 ≠ q.1 ∧ p.1 ≠ q.2 := by
    simp only [proctorSwapFinset, Finset.mem_insert, Finset.mem_erase]; grind
  dsimp only [termXY, termYX]
  by_cases hcond : p.2 ∈ T.val ∧ p.1 ∉ T.val ∧ q.1 ∈ T.val ∧ q.2 ∉ T.val ∧ p.2 ≠ q.1 ∧ p.1 ≠ q.2
  · rw [ite_eq_left (hc1.mpr hcond), ite_eq_left (hc2.mpr hcond)]
    have hcomm : proctorSwapFinset (proctorSwapFinset T.val p.2 p.1) q.1 q.2 =
        proctorSwapFinset (proctorSwapFinset T.val q.1 q.2) p.2 p.1 := by
      ext z; simp only [proctorSwapFinset, Finset.mem_insert, Finset.mem_erase]; grind
    rw [hcomm]
  · rw [ite_eq_right (mt hc1.mp hcond), ite_eq_right (mt hc2.mp hcond)]

private lemma termXY_sub_termYX_diag {n k : ℕ} (f : ProctorSpace n k) (T : ProctorBasis n k)
    {p : Fin n × Fin n} (hp : p ∈ proctorAdjPairs n) :
    termXY f T p p - termYX f T p p =
      ((if p.2 ∈ T.val then (1 : ℚ) else 0) - (if p.1 ∈ T.val then (1 : ℚ) else 0)) *
        (proctorCX n p * proctorCY p) * f T := by
  have hp_ne := fst_ne_snd_of_mem_adjPairs hp
  dsimp only [termXY, termYX]
  by_cases hp2 : p.2 ∈ T.val <;> by_cases hp1 : p.1 ∈ T.val
  · simp [hp2, hp1]
  · have hc : p.1 ∈ proctorSwapFinset T.val p.2 p.1 ∧ p.2 ∉ proctorSwapFinset T.val p.2 p.1 := by
      simp [proctorSwapFinset, hp_ne.symm]
    simp only [hp2, hp1, not_false_eq_true, and_self, false_and, ↓reduceIte, hc,
      swapFinset_invol hp2 hp1, extFn_coe]
    ring
  · have hc : p.2 ∈ proctorSwapFinset T.val p.1 p.2 ∧ p.1 ∉ proctorSwapFinset T.val p.1 p.2 := by
      simp [proctorSwapFinset, hp_ne]
    simp only [hp2, hp1, not_false_eq_true, and_self, false_and, ↓reduceIte, hc,
      swapFinset_invol hp1 hp2, extFn_coe]
    ring
  · simp [hp2, hp1]

private lemma sum_adjPairs_snd {n : ℕ} (S : Finset (Fin n)) :
    ∑ p ∈ proctorAdjPairs n, (if p.2 ∈ S then (1 : ℚ) else 0) * (proctorCX n p * proctorCY p) =
      ∑ x ∈ S, ((n : ℚ) - (x : ℕ)) * (x : ℕ) := by
  have h1 :
      ∑ p ∈ proctorAdjPairs n,
          (if p.2 ∈ S then (1 : ℚ) else 0) * (proctorCX n p * proctorCY p) =
        ∑ p ∈ (proctorAdjPairs n).filter (fun p ↦ p.2 ∈ S), proctorCX n p * proctorCY p := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
  have hbij :
      ∑ p ∈ (proctorAdjPairs n).filter (fun p ↦ p.2 ∈ S), proctorCX n p * proctorCY p =
        ∑ x ∈ S.filter (fun x : Fin n ↦ 0 < (x : ℕ)), ((n : ℚ) - (x : ℕ)) * (x : ℕ) := by
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpa, hpS⟩ := Finset.mem_filter.mp hp
      have hp_eq := mem_adjPairs_iff.mp hpa
      exact Finset.mem_filter.mpr ⟨hpS, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := mem_adjPairs_iff.mp (Finset.mem_filter.mp hp₁).1
      have h2 := mem_adjPairs_iff.mp (Finset.mem_filter.mp hp₂).1
      have hv := congrArg Fin.val heq; ext <;> omega
    · intro x hx
      obtain ⟨hxS, hxpos⟩ := Finset.mem_filter.mp hx
      exact ⟨(⟨(x : ℕ) - 1, by omega⟩, x),
        Finset.mem_filter.mpr ⟨mem_adjPairs_iff.mpr (by dsimp only; omega), hxS⟩, rfl⟩
    · intro p _; simp only [proctorCX, proctorCY, Nat.cast_sub p.2.isLt.le]
  have h2 : ∑ x ∈ S.filter (fun x : Fin n ↦ 0 < (x : ℕ)), ((n : ℚ) - (x : ℕ)) * (x : ℕ) =
      ∑ x ∈ S, ((n : ℚ) - (x : ℕ)) * (x : ℕ) := by
    refine Finset.sum_subset (Finset.filter_subset _ S) fun x hxS hnot ↦ ?_
    have hnpos : ¬ 0 < (x : ℕ) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hxS, h⟩)
    have hx0 : (x : ℕ) = 0 := by omega
    simp [hx0]
  rw [h1, hbij, h2]

private lemma sum_adjPairs_fst {n : ℕ} (S : Finset (Fin n)) :
    ∑ p ∈ proctorAdjPairs n, (if p.1 ∈ S then (1 : ℚ) else 0) * (proctorCX n p * proctorCY p) =
      ∑ x ∈ S, ((n : ℚ) - 1 - (x : ℕ)) * ((x : ℕ) + 1) := by
  have h1 :
      ∑ p ∈ proctorAdjPairs n,
          (if p.1 ∈ S then (1 : ℚ) else 0) * (proctorCX n p * proctorCY p) =
        ∑ p ∈ (proctorAdjPairs n).filter (fun p ↦ p.1 ∈ S), proctorCX n p * proctorCY p := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
  have hbij :
      ∑ p ∈ (proctorAdjPairs n).filter (fun p ↦ p.1 ∈ S), proctorCX n p * proctorCY p =
        ∑ x ∈ S.filter (fun x : Fin n ↦ (x : ℕ) + 1 < n),
          ((n : ℚ) - 1 - (x : ℕ)) * ((x : ℕ) + 1) := by
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpa, hpS⟩ := Finset.mem_filter.mp hp
      have hp_eq := mem_adjPairs_iff.mp hpa; have hlt := p.2.isLt
      exact Finset.mem_filter.mpr ⟨hpS, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := mem_adjPairs_iff.mp (Finset.mem_filter.mp hp₁).1
      have h2 := mem_adjPairs_iff.mp (Finset.mem_filter.mp hp₂).1
      have hv := congrArg Fin.val heq; ext <;> omega
    · intro x hx
      obtain ⟨hxS, hxlt⟩ := Finset.mem_filter.mp hx
      exact ⟨(x, ⟨(x : ℕ) + 1, hxlt⟩),
        Finset.mem_filter.mpr ⟨mem_adjPairs_iff.mpr rfl, hxS⟩, rfl⟩
    · intro p hp
      have hp_eq := mem_adjPairs_iff.mp (Finset.mem_filter.mp hp).1
      dsimp only [proctorCX, proctorCY]; rw [Nat.cast_sub p.2.isLt.le, ← hp_eq]; push_cast; ring
  have h2 : ∑ x ∈ S.filter (fun x : Fin n ↦ (x : ℕ) + 1 < n),
        ((n : ℚ) - 1 - (x : ℕ)) * ((x : ℕ) + 1) =
      ∑ x ∈ S, ((n : ℚ) - 1 - (x : ℕ)) * ((x : ℕ) + 1) := by
    refine Finset.sum_subset (Finset.filter_subset _ S) fun x hxS hnot ↦ ?_
    have hnlt : ¬ (x : ℕ) + 1 < n := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hxS, h⟩)
    have hlt := x.isLt
    have hcast : (n : ℚ) = (x : ℕ) + 1 := by exact_mod_cast (by omega : n = (x : ℕ) + 1)
    rw [hcast]; ring
  rw [h1, hbij, h2]

private lemma two_mul_choose_two_rat (k : ℕ) :
    2 * (k.choose 2 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [choose_two_succ_eq, Nat.cast_add, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

/-- Proctor $\mathfrak{sl}_2(\mathbb{Q})$ commutator relation $[X, Y] = H$ on
`ProctorSpace n k` for $k \le n$. -/
theorem proctor_commutator_XY {n k : ℕ} (hk : k ≤ n) :
    proctorX n k ∘ₗ proctorY n k - proctorY n k ∘ₗ proctorX n k = proctorH n k := by
  refine LinearMap.ext fun f ↦ funext fun T ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
  rw [proctorX_proctorY_apply, proctorY_proctorX_apply, ← Finset.sum_sub_distrib]
  have hdiag : ∑ p ∈ proctorAdjPairs n,
      (∑ q ∈ proctorAdjPairs n, termXY f T p q - ∑ q ∈ proctorAdjPairs n, termYX f T p q) =
      ∑ p ∈ proctorAdjPairs n, (termXY f T p p - termYX f T p p) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hp]
    have hzero :
        ∑ q ∈ (proctorAdjPairs n).erase p, (termXY f T p q - termYX f T p q) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        rw [termXY_eq_termYX_of_ne f T hp (Finset.mem_of_mem_erase hq)
          (Finset.ne_of_mem_erase hq).symm, sub_self]
    rw [hzero, add_zero]
  rw [hdiag, show ∑ p ∈ proctorAdjPairs n, (termXY f T p p - termYX f T p p) =
      (∑ p ∈ proctorAdjPairs n,
        ((if p.2 ∈ T.val then (1 : ℚ) else 0) - (if p.1 ∈ T.val then (1 : ℚ) else 0)) *
          (proctorCX n p * proctorCY p)) * f T from by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p hp ↦ termXY_sub_termYX_diag f T hp]
  have hcoeff : ∑ p ∈ proctorAdjPairs n,
      ((if p.2 ∈ T.val then (1 : ℚ) else 0) - (if p.1 ∈ T.val then (1 : ℚ) else 0)) *
        (proctorCX n p * proctorCY p) =
      2 * (subsetShiftWeight k T.val : ℚ) - ((k * (n - k) : ℕ) : ℚ) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [sum_adjPairs_snd, sum_adjPairs_fst, ← Finset.sum_sub_distrib]
    have hpt : ∑ x ∈ T.val,
        (((n : ℚ) - (x : ℕ)) * (x : ℕ) - ((n : ℚ) - 1 - (x : ℕ)) * ((x : ℕ) + 1)) =
        ∑ x ∈ T.val, (2 * ((x : ℕ) : ℚ) - ((n : ℚ) - 1)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcard : T.val.card = k := (Finset.mem_powersetCard.mp T.property).2
    have hsum_cast : (∑ x ∈ T.val, ((x : ℕ) : ℚ)) =
        (k.choose 2 : ℚ) + (subsetShiftWeight k T.val : ℚ) := by
      rw [← Nat.cast_sum, subsetShiftWeight_def,
        Nat.cast_sub (choose_two_le_sum_val_of_card_eq hcard)]; ring
    rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul,
      hsum_cast, mul_add, two_mul_choose_two_rat, Nat.cast_mul, Nat.cast_sub hk]
    ring
  rw [hcoeff]; rfl

/-- Proctor $\mathfrak{sl}_2(\mathbb{Q})$ commutator relation $[H, X] = 2 X$ on
`ProctorSpace n k`. -/
theorem proctor_commutator_HX (n k : ℕ) :
    proctorH n k ∘ₗ proctorX n k - proctorX n k ∘ₗ proctorH n k = (2 : ℚ) • proctorX n k := by
  refine LinearMap.ext fun f ↦ funext fun T ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, proctorH_def, proctorX_apply, proctorX_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hpT : p.2 ∈ T.val ∧ p.1 ∉ T.val
  · have hmem := swapFinset_mem_powersetCard T.property hpT.1 hpT.2
    have hwt := subsetShiftWeight_swap_down T.property hp hpT.1 hpT.2
    rw [ite_eq_left hpT, ite_eq_left hpT]
    dsimp only [proctorExtFn]
    rw [dite_eq_left hmem, dite_eq_left hmem]
    change (2 * (subsetShiftWeight k T.val : ℚ) - ((k * (n - k) : ℕ) : ℚ)) *
        (proctorCX n p * f ⟨proctorSwapFinset T.val p.2 p.1, hmem⟩) -
      proctorCX n p * proctorH n k f ⟨proctorSwapFinset T.val p.2 p.1, hmem⟩ =
      2 * (proctorCX n p * f ⟨proctorSwapFinset T.val p.2 p.1, hmem⟩)
    rw [proctorH_def, hwt, Nat.cast_add, Nat.cast_one]
    ring
  · simp [hpT]

/-- Proctor $\mathfrak{sl}_2(\mathbb{Q})$ commutator relation $[H, Y] = -2 Y$ on
`ProctorSpace n k`. -/
theorem proctor_commutator_HY (n k : ℕ) :
    proctorH n k ∘ₗ proctorY n k - proctorY n k ∘ₗ proctorH n k = (-2 : ℚ) • proctorY n k := by
  refine LinearMap.ext fun f ↦ funext fun T ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, proctorH_def, proctorY_apply, proctorY_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  by_cases hqT : q.1 ∈ T.val ∧ q.2 ∉ T.val
  · have hmem := swapFinset_mem_powersetCard T.property hqT.1 hqT.2
    have hwt := subsetShiftWeight_swap_up T.property hq hqT.1 hqT.2
    rw [ite_eq_left hqT, ite_eq_left hqT]
    dsimp only [proctorExtFn]
    rw [dite_eq_left hmem, dite_eq_left hmem]
    change (2 * (subsetShiftWeight k T.val : ℚ) - ((k * (n - k) : ℕ) : ℚ)) *
        (proctorCY q * f ⟨proctorSwapFinset T.val q.1 q.2, hmem⟩) -
      proctorCY q * proctorH n k f ⟨proctorSwapFinset T.val q.1 q.2, hmem⟩ =
      (-2 : ℚ) * (proctorCY q * f ⟨proctorSwapFinset T.val q.1 q.2, hmem⟩)
    rw [proctorH_def, hwt, Nat.cast_add, Nat.cast_one]
    ring
  · simp [hqT]

private lemma proctorH_iterate_proctorY {n k : ℕ} {f : ProctorSpace n k} {μ : ℚ}
    (hf : proctorH n k f = μ • f) :
    ∀ r : ℕ, proctorH n k ((proctorY n k)^[r] f) = (μ - 2 * (r : ℚ)) • (proctorY n k)^[r] f
  | 0 => by simpa using hf
  | r + 1 => by
    have hcomm :=
      congrArg (fun L : ProctorSpace n k →ₗ[ℚ] ProctorSpace n k ↦ L ((proctorY n k)^[r] f))
        (proctor_commutator_HY n k)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hcomm
    have hHY : proctorH n k ((proctorY n k)^[r + 1] f) =
        (-2 : ℚ) • ((proctorY n k)^[r + 1] f) +
          proctorY n k (proctorH n k ((proctorY n k)^[r] f)) := by
      rw [Function.iterate_succ_apply']
      exact sub_eq_iff_eq_add.mp hcomm
    rw [hHY, proctorH_iterate_proctorY hf r, map_smul,
      ← Function.iterate_succ_apply' (proctorY n k), ← add_smul, Nat.cast_add, Nat.cast_one]
    congr 1; ring

private lemma proctorX_iterate_succ_proctorY_of_eq_zero {n k : ℕ} (hk : k ≤ n)
    {f : ProctorSpace n k} {μ : ℚ} (hH : proctorH n k f = μ • f) (hX : proctorX n k f = 0) :
    ∀ r : ℕ, proctorX n k ((proctorY n k)^[r + 1] f) =
      (((r + 1 : ℕ) : ℚ) * (μ - (r : ℚ))) • (proctorY n k)^[r] f
  | 0 => by
    have hcomm :=
      congrArg (fun L : ProctorSpace n k →ₗ[ℚ] ProctorSpace n k ↦ L f) (proctor_commutator_XY hk)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hcomm
    rw [hX, map_zero, sub_zero, hH] at hcomm
    simpa using hcomm
  | r + 1 => by
    have hstep := Function.iterate_succ_apply' (proctorY n k) (r + 1) f
    have hcomm :=
      congrArg (fun L : ProctorSpace n k →ₗ[ℚ] ProctorSpace n k ↦ L ((proctorY n k)^[r + 1] f))
        (proctor_commutator_XY hk)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hcomm
    have hXY := eq_add_of_sub_eq' hcomm
    rw [hstep, hXY, proctorX_iterate_succ_proctorY_of_eq_zero hk hH hX r, map_smul,
      proctorH_iterate_proctorY hH (r + 1), ← Function.iterate_succ_apply' (proctorY n k) r f,
      ← add_smul]
    congr 1; push_cast; ring

/-- The weight-$j$ subspace $V_j \subseteq \mathbb{Q}^{\binom{\mathrm{Fin}\, n}{k}}$ spanned by
subsets of shifted weight $j$. -/
def proctorWeightSubspace (n k j : ℕ) : Submodule ℚ (ProctorSpace n k) where
  carrier := {f | ∀ S : ProctorBasis n k, subsetShiftWeight k S.val ≠ j → f S = 0}
  add_mem' {f g} hf hg S hS := by simp [hf S hS, hg S hS]
  zero_mem' _ _ := rfl
  smul_mem' _ {f} hf S hS := by simp [hf S hS]

/-- Explicit unfolding of `QAnalogue.proctorWeightSubspace`. -/
lemma proctorWeightSubspace_def (n k j : ℕ) :
    (proctorWeightSubspace n k j : Set (ProctorSpace n k)) =
      {f | ∀ S : ProctorBasis n k, subsetShiftWeight k S.val ≠ j → f S = 0} := rfl

/-- Membership characterization for `QAnalogue.proctorWeightSubspace`. -/
@[simp, grind =]
lemma mem_proctorWeightSubspace_iff {n k j : ℕ} {f : ProctorSpace n k} :
    f ∈ proctorWeightSubspace n k j ↔
      ∀ S : ProctorBasis n k, subsetShiftWeight k S.val ≠ j → f S = 0 := Iff.rfl

private lemma proctorH_eq_smul_of_mem_weightSubspace {n k j : ℕ} {f : ProctorSpace n k}
    (hf : f ∈ proctorWeightSubspace n k j) :
    proctorH n k f = (2 * (j : ℚ) - ((k * (n - k) : ℕ) : ℚ)) • f := by
  ext T
  by_cases hT : subsetShiftWeight k T.val = j
  · change (2 * (subsetShiftWeight k T.val : ℚ) - ((k * (n - k) : ℕ) : ℚ)) * f T = _; rw [hT]; rfl
  · change (2 * (subsetShiftWeight k T.val : ℚ) - ((k * (n - k) : ℕ) : ℚ)) * f T = _; simp [hf T hT]

/-- The raising operator `proctorX` maps weight subspace $V_j$ into $V_{j + 1}$. -/
theorem proctorX_mem_weightSubspace {n k j : ℕ} {f : ProctorSpace n k}
    (hf : f ∈ proctorWeightSubspace n k j) :
    proctorX n k f ∈ proctorWeightSubspace n k (j + 1) := fun T hT ↦ by
  change ∑ p ∈ proctorAdjPairs n, _ = 0
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  split_ifs with hpT
  · have hmem := swapFinset_mem_powersetCard T.property hpT.1 hpT.2
    have hwt := subsetShiftWeight_swap_down T.property hp hpT.1 hpT.2
    have hne : subsetShiftWeight k (proctorSwapFinset T.val p.2 p.1) ≠ j := by omega
    simp [proctorExtFn, hmem, hf ⟨proctorSwapFinset T.val p.2 p.1, hmem⟩ hne]
  · rfl

private lemma proctorY_apply_eq_zero {n k m : ℕ} {f : ProctorSpace n k}
    (hf : f ∈ proctorWeightSubspace n k m) {T : ProctorBasis n k}
    (hT : subsetShiftWeight k T.val + 1 ≠ m) :
    proctorY n k f T = 0 := by
  change ∑ q ∈ proctorAdjPairs n, _ = 0
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  split_ifs with hqT
  · have hmem := swapFinset_mem_powersetCard T.property hqT.1 hqT.2
    have hwt := subsetShiftWeight_swap_up T.property hq hqT.1 hqT.2
    have hne : subsetShiftWeight k (proctorSwapFinset T.val q.1 q.2) ≠ m := by omega
    simp [proctorExtFn, hmem, hf ⟨proctorSwapFinset T.val q.1 q.2, hmem⟩ hne]
  · rfl

/-- The lowering operator `proctorY` maps weight subspace $V_{j + 1}$ into $V_j$. -/
theorem proctorY_mem_weightSubspace {n k j : ℕ} {f : ProctorSpace n k}
    (hf : f ∈ proctorWeightSubspace n k (j + 1)) :
    proctorY n k f ∈ proctorWeightSubspace n k j :=
  fun _ hT ↦ proctorY_apply_eq_zero hf (by omega)

/-- The lowering operator `proctorY` annihilates weight subspace $V_0$. -/
theorem proctorY_eq_zero_of_mem_weightSubspace_zero {n k : ℕ} {f : ProctorSpace n k}
    (hf : f ∈ proctorWeightSubspace n k 0) :
    proctorY n k f = 0 :=
  funext fun _ ↦ proctorY_apply_eq_zero hf (Nat.succ_ne_zero _)

private lemma iterate_proctorY_eq_zero_of_mem_weightSubspace {n k : ℕ} :
    ∀ (j : ℕ) {f : ProctorSpace n k},
      f ∈ proctorWeightSubspace n k j → (proctorY n k)^[j + 1] f = 0
  | 0, _, hf => proctorY_eq_zero_of_mem_weightSubspace_zero hf
  | j + 1, _, hf => by
    rw [Function.iterate_succ_apply]
    exact iterate_proctorY_eq_zero_of_mem_weightSubspace j (proctorY_mem_weightSubspace hf)

private lemma eq_zero_of_proctorX_eq_zero_of_two_mul_lt {n k j : ℕ} (hk : k ≤ n)
    (hj : 2 * j < k * (n - k)) {f : ProctorSpace n k} (hf : f ∈ proctorWeightSubspace n k j)
    (hXf : proctorX n k f = 0) : f = 0 := by
  set μ : ℚ := 2 * (j : ℚ) - ((k * (n - k) : ℕ) : ℚ)
  have hμ_neg : μ < 0 := by
    dsimp only [μ]
    have hlt : (2 * (j : ℚ)) < ((k * (n - k) : ℕ) : ℚ) := by exact_mod_cast hj
    linarith
  have hH : proctorH n k f = μ • f := proctorH_eq_smul_of_mem_weightSubspace hf
  have hdesc : ∀ m : ℕ, (proctorY n k)^[m] f = 0 → f = 0 := by
    intro m; induction m with
    | zero => exact id
    | succ r ih =>
      intro hr1
      have hrel := proctorX_iterate_succ_proctorY_of_eq_zero hk hH hXf r
      rw [hr1, map_zero] at hrel
      have hc_neg : (((r + 1 : ℕ) : ℚ) * (μ - (r : ℚ))) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by have := Nat.cast_nonneg (α := ℚ) r; linarith)
      exact ih ((smul_eq_zero.mp hrel.symm).resolve_left hc_neg.ne)
  exact hdesc (j + 1) (iterate_proctorY_eq_zero_of_mem_weightSubspace j hf)

/-- Restriction of Proctor's raising operator $X$ to a linear map $V_j \to V_{j + 1}$. -/
def proctorXRestrict (n k j : ℕ) :
    proctorWeightSubspace n k j →ₗ[ℚ] proctorWeightSubspace n k (j + 1) where
  toFun v := ⟨proctorX n k v.val, proctorX_mem_weightSubspace v.property⟩
  map_add' u v := Subtype.ext <| map_add (proctorX n k) u.val v.val
  map_smul' r v := Subtype.ext <| map_smul (proctorX n k) r v.val

/-- Explicit unfolding of `QAnalogue.proctorXRestrict`. -/
lemma proctorXRestrict_def (n k j : ℕ) (v : proctorWeightSubspace n k j) :
    (proctorXRestrict n k j v : ProctorSpace n k) = proctorX n k v.val := rfl

/-- Injectivity of the restricted raising map $X|_{V_j} : V_j \to V_{j + 1}$ below the middle
weight $2 j < k(n - k)$. -/
theorem injective_proctorXRestrict {n k j : ℕ} (hk : k ≤ n) (hj : 2 * j < k * (n - k)) :
    Function.Injective (proctorXRestrict n k j) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  exact Subtype.ext <| eq_zero_of_proctorX_eq_zero_of_two_mul_lt hk hj v.property
    (congrArg Subtype.val (LinearMap.mem_ker.mp hv))

private def weightFiberEquiv (n k m : ℕ) :
    ({S : ProctorBasis n k // subsetShiftWeight k S.val = m} → ℚ) ≃ₗ[ℚ]
      proctorWeightSubspace n k m where
  toFun g := ⟨fun S ↦ if h : subsetShiftWeight k S.val = m then g ⟨S, h⟩ else 0,
    fun _ hS ↦ dite_eq_right hS⟩
  map_add' _ _ := by ext; dsimp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext; dsimp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp
  invFun v x := v.val x.val
  left_inv g := by ext ⟨S, hS⟩; exact dite_eq_left hS
  right_inv v := by
    ext S; dsimp only
    by_cases hS : subsetShiftWeight k S.val = m
    · exact dite_eq_left hS
    · exact (dite_eq_right hS).trans (v.property S hS).symm

private lemma finrank_weightSubspace (n k m : ℕ) :
    Module.finrank ℚ (proctorWeightSubspace n k m) =
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter
        fun S : Finset (Fin n) ↦ (∑ x ∈ S, (x : ℕ)) - k.choose 2 = m).card := by
  rw [← (weightFiberEquiv n k m).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype]
  refine Finset.card_bij (fun S _ ↦ S.val)
    (fun S hS ↦ Finset.mem_filter.mpr ⟨S.property, (Finset.mem_filter.mp hS).2⟩)
    (fun _ _ _ _ ↦ Subtype.ext) fun S hS ↦ ?_
  obtain ⟨hpow, hm⟩ := Finset.mem_filter.mp hS
  exact ⟨⟨S, hpow⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩

/-- Proctor's $\mathfrak{sl}_2(\mathbb{Q})$ strict-half monotonicity: for $k \le n$ and
$2 j < k (n - k)$, the coefficients of $\binom{n}{k}_X \in \mathbb{Z}[X]$ satisfy
$[X^j] \binom{n}{k}_X \le [X^{j + 1}] \binom{n}{k}_X$. -/
theorem coeff_polyQBinom_le_succ_of_two_mul_lt {n k j : ℕ} (hk : k ≤ n)
    (hj : 2 * j < k * (n - k)) :
    (polyQBinom ℤ n k).coeff j ≤ (polyQBinom ℤ n k).coeff (j + 1) := by
  have hle_finrank :
      Module.finrank ℚ (proctorWeightSubspace n k j) ≤
        Module.finrank ℚ (proctorWeightSubspace n k (j + 1)) :=
    LinearMap.finrank_le_finrank_of_injective (injective_proctorXRestrict hk hj)
  rw [finrank_weightSubspace, finrank_weightSubspace] at hle_finrank
  rw [coeff_polyQBinom_eq_card_powersetCard_filter n k j,
    coeff_polyQBinom_eq_card_powersetCard_filter n k (j + 1)]
  exact_mod_cast hle_finrank

end ProctorSl2

/-! ### 3. Palindromicity, Positivity, Lefschetz Property, and Sylvester Unimodality -/

section SylvesterUnimodality

/-- Upper-half downward monotonicity for $\binom{n}{k}_X \in \mathbb{Z}[X]$: whenever
$k(n - k) \le 2 j + 1$, $[X^{j + 1}] \binom{n}{k}_X \le [X^j] \binom{n}{k}_X$. -/
theorem coeff_polyQBinom_succ_le_of_le_two_mul_add_one {n k j : ℕ}
    (hj : k * (n - k) ≤ 2 * j + 1) :
    (polyQBinom ℤ n k).coeff (j + 1) ≤ (polyQBinom ℤ n k).coeff j := by
  rcases lt_or_ge n k with hlt | hk
  · rw [polyQBinom_def, qBinom_eq_zero_of_lt _ hlt]
    simp
  · set d := k * (n - k)
    rcases le_or_gt (j + 1) d with hjd | hgt
    · have hpal := isPalindromicAt_polyQBinom ℤ hk
      rcases eq_or_lt_of_le hj with heq | hstrict
      · have hsub : d - (j + 1) = j := by omega
        rw [← hpal.coeff_sub hjd, hsub]
      · have h1 : (polyQBinom ℤ n k).coeff (j + 1) = (polyQBinom ℤ n k).coeff (d - (j + 1)) :=
          (hpal.coeff_sub hjd).symm
        have h2 : (polyQBinom ℤ n k).coeff j = (polyQBinom ℤ n k).coeff (d - (j + 1) + 1) := by
          have hsub : d - (j + 1) + 1 = d - j := by omega
          rw [hsub]
          exact (hpal.coeff_sub (by omega)).symm
        rw [h1, h2]
        exact coeff_polyQBinom_le_succ_of_two_mul_lt hk (by omega)
    · have hzero : (polyQBinom ℤ n k).coeff (j + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_polyQBinom ℤ hk).trans_lt hgt)
      rw [hzero]
      exact polyQBinom_coeff_nonneg n k j

/-- **Sylvester's Unimodality Theorem (Lefschetz form)**: for $k \le n$, the Gaussian $q$-binomial
polynomial $\binom{n}{k}_X \in \mathbb{Z}[X]$ is Lefschetz at formal degree $k(n - k)$. -/
theorem isLefschetzAt_polyQBinom {n k : ℕ} (hk : k ≤ n) :
    PaperLib.Polynomial.IsLefschetzAt (k * (n - k)) (polyQBinom ℤ n k) := by
  set d := k * (n - k)
  rw [PaperLib.Polynomial.isLefschetzAt_iff_isModeOfFin_half]
  refine ⟨isPalindromicAt_polyQBinom ℤ hk, polyQBinom_coeff_nonneg n k, ?_⟩
  refine IsModeOfFin.of_adjacent (fun i hi hik ↦ ?_) (fun j hj hmj ↦ ?_)
  · simp only [Fin.lt_def] at hik
    exact coeff_polyQBinom_le_succ_of_two_mul_lt hk (by omega)
  · simp only [Fin.le_iff_val_le_val] at hmj
    exact coeff_polyQBinom_succ_le_of_le_two_mul_add_one (by omega)

/-- The central index $\lfloor k(n - k) / 2 \rfloor$ is a mode of the coefficient sequence of
$\binom{n}{k}_X \in \mathbb{Z}[X]$ on $\mathrm{Fin}\, (k(n - k) + 1)$ for $k \le n$. -/
theorem isModeOfFin_half_coeff_polyQBinom {n k : ℕ} (hk : k ≤ n) :
    IsModeOfFin (fun j : Fin (k * (n - k) + 1) ↦ (polyQBinom ℤ n k).coeff j)
      ⟨k * (n - k) / 2, Nat.lt_succ_of_le (Nat.div_le_self (k * (n - k)) 2)⟩ :=
  (isLefschetzAt_polyQBinom hk).isModeOfFin_half

/-- **Sylvester's Unimodality Theorem**: for $k \le n$, the finite coefficient sequence
$j \mapsto [X^j] \binom{n}{k}_X$ on $\mathrm{Fin}\, (k(n - k) + 1)$ is unimodal. -/
theorem isUnimodalFin_coeff_polyQBinom {n k : ℕ} (hk : k ≤ n) :
    IsUnimodalFin (fun j : Fin (k * (n - k) + 1) ↦ (polyQBinom ℤ n k).coeff j) :=
  (isLefschetzAt_polyQBinom hk).isUnimodalFin

private lemma choose_two_add (a b : ℕ) :
    Nat.choose (a + b) 2 = a * b + Nat.choose a 2 + Nat.choose b 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, choose_two_succ_eq, choose_two_succ_eq, ih, Nat.mul_succ]
    omega

/-- **Sylvester–Andrews–Stanley Theorem for $q$-Multinomials**: for any list $l$ of natural
numbers, the universal polynomial $q$-multinomial coefficient $\binom{\sum l}{l}_X \in
\mathbb{Z}[X]$ is Lefschetz at formal degree $\binom{\sum l}{2} - \sum_{k \in l} \binom{k}{2}$. -/
theorem isLefschetzAt_polyQMultinom (l : List ℕ) :
    PaperLib.Polynomial.IsLefschetzAt
      (Nat.choose l.sum 2 - (l.map fun k ↦ Nat.choose k 2).sum)
      (polyQMultinom ℤ l) := by
  induction l with
  | nil =>
    simp only [polyQMultinom_nil, List.sum_nil, List.map_nil]
    exact PaperLib.Polynomial.IsLefschetzAt.one_zero
  | cons a l ih =>
    have hle : (l.map fun k ↦ Nat.choose k 2).sum ≤ Nat.choose l.sum 2 := by
      clear ih
      induction l with
      | nil => simp
      | cons b t iht =>
        simp only [List.map_cons, List.sum_cons, choose_two_add]
        omega
    have hbin : PaperLib.Polynomial.IsLefschetzAt (a * l.sum) (polyQBinom ℤ (a + l.sum) a) := by
      simpa [Nat.add_sub_cancel_left] using isLefschetzAt_polyQBinom (Nat.le_add_right a l.sum)
    have hdeg :
        a * l.sum + (Nat.choose l.sum 2 - (l.map fun k ↦ Nat.choose k 2).sum) =
          Nat.choose (a + l.sum) 2 -
            (Nat.choose a 2 + (l.map fun k ↦ Nat.choose k 2).sum) := by
      rw [choose_two_add]
      omega
    rw [polyQMultinom_cons, List.sum_cons, List.map_cons, List.sum_cons, ← hdeg]
    exact hbin.mul ih

/-- Sharpness of the strict-half bound $2 j < k(n - k)$ in
`QAnalogue.coeff_polyQBinom_le_succ_of_two_mul_lt`: at $(n, k, j) = (4, 2, 2)$ where
$2 j = 4 = k(n - k)$, $[X^2]\binom{4}{2}_X = 2 \not\le 1 = [X^3]\binom{4}{2}_X$. -/
theorem not_coeff_polyQBinom_four_two_two_le_three :
    ¬ (polyQBinom ℤ 4 2).coeff 2 ≤ (polyQBinom ℤ 4 2).coeff 3 := by
  rw [polyQBinom_four_two_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    show (2 : ℤ[X]) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  norm_num

end SylvesterUnimodality

/-! ### 4. Canonical Open Positivity and Unimodality Conjectures -/

section OpenConjectures

/-- **Bergeron's Gaussian Positivity Conjecture**
(F. Bergeron, *A $q$-analog of Foulkes' Conjecture*, Electron. J. Combin. **24** (2017), no. 1,
#P1.30): for positive integers $0 < a \le b < c \le d$ with $a d = b c$, the difference
$\binom{b + c}{b}_X - \binom{a + d}{a}_X \in \mathbb{Z}[X]$ has nonnegative coefficients, i.e.,
$\binom{a + d}{a}_X \le_{\mathrm{coeff}} \binom{b + c}{b}_X$. -/
def BergeronGaussianConjecture : Prop :=
  ∀ ⦃a b c d : ℕ⦄, 0 < a → a ≤ b → b < c → c ≤ d → a * d = b * c →
    (polyQBinom ℤ (a + d) a).CoeffLe (polyQBinom ℤ (b + c) b)

/-- Definitional equality for `QAnalogue.BergeronGaussianConjecture`. -/
lemma bergeronGaussianConjecture_def :
    BergeronGaussianConjecture =
      (∀ ⦃a b c d : ℕ⦄, 0 < a → a ≤ b → b < c → c ≤ d → a * d = b * c →
        (polyQBinom ℤ (a + d) a).CoeffLe (polyQBinom ℤ (b + c) b)) :=
  rfl

/-- Unfolding equivalence characterizing `QAnalogue.BergeronGaussianConjecture`. -/
@[simp, grind =]
lemma bergeronGaussianConjecture_iff :
    BergeronGaussianConjecture ↔
      ∀ ⦃a b c d : ℕ⦄, 0 < a → a ≤ b → b < c → c ≤ d → a * d = b * c →
        (polyQBinom ℤ (a + d) a).CoeffLe (polyQBinom ℤ (b + c) b) :=
  Iff.rfl

/-- **Zanello's Gaussian Unimodality Conjecture**
(F. Zanello, *On Bergeron's positivity problem for $q$-binomial coefficients*, Electron. J.
Combin. **25** (2018), no. 2, #P2.17): for positive integers $0 < a \le b < c \le d$ with
$a d = b c$, the difference $\binom{b + c}{b}_X - \binom{a + d}{a}_X \in \mathbb{Z}[X]$ is
Lefschetz (palindromic, coefficientwise nonnegative, and unimodal) at formal degree $a d$. -/
def ZanelloGaussianUnimodalConjecture : Prop :=
  ∀ ⦃a b c d : ℕ⦄, 0 < a → a ≤ b → b < c → c ≤ d → a * d = b * c →
    PaperLib.Polynomial.IsLefschetzAt (a * d) (polyQBinom ℤ (b + c) b - polyQBinom ℤ (a + d) a)

/-- Definitional equality for `QAnalogue.ZanelloGaussianUnimodalConjecture`. -/
lemma zanelloGaussianUnimodalConjecture_def :
    ZanelloGaussianUnimodalConjecture =
      (∀ ⦃a b c d : ℕ⦄, 0 < a → a ≤ b → b < c → c ≤ d → a * d = b * c →
        PaperLib.Polynomial.IsLefschetzAt (a * d)
          (polyQBinom ℤ (b + c) b - polyQBinom ℤ (a + d) a)) :=
  rfl

/-- Unfolding equivalence characterizing `QAnalogue.ZanelloGaussianUnimodalConjecture`. -/
@[simp, grind =]
lemma zanelloGaussianUnimodalConjecture_iff :
    ZanelloGaussianUnimodalConjecture ↔
      ∀ ⦃a b c d : ℕ⦄, 0 < a → a ≤ b → b < c → c ≤ d → a * d = b * c →
        PaperLib.Polynomial.IsLefschetzAt (a * d)
          (polyQBinom ℤ (b + c) b - polyQBinom ℤ (a + d) a) :=
  Iff.rfl

/-- **Parameterized $\beta$-Gaussian Positivity Conjecture at $\beta \in \mathbb{N}$**
(T. Amdeberhan and D. Callan, *Gaussian inequality* (2023)): for all integers
$0 < a < b$, $\binom{a + \beta b}{a}_X \le_{\mathrm{coeff}} \binom{b + \beta a}{b}_X$. -/
def BetaGaussianConjectureAt (β : ℕ) : Prop :=
  ∀ ⦃a b : ℕ⦄, 0 < a → a < b →
    (polyQBinom ℤ (a + β * b) a).CoeffLe (polyQBinom ℤ (b + β * a) b)

/-- Definitional equality for `QAnalogue.BetaGaussianConjectureAt`. -/
lemma betaGaussianConjectureAt_def (β : ℕ) :
    BetaGaussianConjectureAt β =
      (∀ ⦃a b : ℕ⦄, 0 < a → a < b →
        (polyQBinom ℤ (a + β * b) a).CoeffLe (polyQBinom ℤ (b + β * a) b)) :=
  rfl

/-- Unfolding equivalence characterizing `QAnalogue.BetaGaussianConjectureAt`. -/
@[simp, grind =]
lemma betaGaussianConjectureAt_iff {β : ℕ} :
    BetaGaussianConjectureAt β ↔
      ∀ ⦃a b : ℕ⦄, 0 < a → a < b →
        (polyQBinom ℤ (a + β * b) a).CoeffLe (polyQBinom ℤ (b + β * a) b) :=
  Iff.rfl

/-- **Global $\beta$-Gaussian Positivity Conjecture**
(T. Amdeberhan and D. Callan, *Gaussian inequality* (2023)):
`BetaGaussianConjectureAt β` holds for every integer $\beta \ge 1$. -/
def BetaGaussianConjecture : Prop :=
  ∀ β : ℕ, 1 ≤ β → BetaGaussianConjectureAt β

/-- Definitional equality for `QAnalogue.BetaGaussianConjecture`. -/
lemma betaGaussianConjecture_def :
    BetaGaussianConjecture = (∀ β : ℕ, 1 ≤ β → BetaGaussianConjectureAt β) :=
  rfl

/-- Unfolding equivalence characterizing `QAnalogue.BetaGaussianConjecture`. -/
@[simp, grind =]
lemma betaGaussianConjecture_iff :
    BetaGaussianConjecture ↔ ∀ β : ℕ, 1 ≤ β → BetaGaussianConjectureAt β :=
  Iff.rfl

/-- **Amdeberhan–Callan Product Positivity Conjecture**
(T. Amdeberhan and D. Callan, *Gaussian inequality* (2023)): for integers
$0 \le k \le a < b$,
$\binom{b}{k}_X \binom{a + b}{a - k}_X \le_{\mathrm{coeff}}
\binom{a}{k}_X \binom{a + b}{b - k}_X$ in $\mathbb{Z}[X]$. -/
def AmdeberhanCallanProductConjecture : Prop :=
  ∀ ⦃k a b : ℕ⦄, k ≤ a → a < b →
    (polyQBinom ℤ b k * polyQBinom ℤ (a + b) (a - k)).CoeffLe
      (polyQBinom ℤ a k * polyQBinom ℤ (a + b) (b - k))

/-- Definitional equality for `QAnalogue.AmdeberhanCallanProductConjecture`. -/
lemma amdeberhanCallanProductConjecture_def :
    AmdeberhanCallanProductConjecture =
      (∀ ⦃k a b : ℕ⦄, k ≤ a → a < b →
        (polyQBinom ℤ b k * polyQBinom ℤ (a + b) (a - k)).CoeffLe
          (polyQBinom ℤ a k * polyQBinom ℤ (a + b) (b - k))) :=
  rfl

/-- Unfolding equivalence characterizing `QAnalogue.AmdeberhanCallanProductConjecture`. -/
@[simp, grind =]
lemma amdeberhanCallanProductConjecture_iff :
    AmdeberhanCallanProductConjecture ↔
      ∀ ⦃k a b : ℕ⦄, k ≤ a → a < b →
        (polyQBinom ℤ b k * polyQBinom ℤ (a + b) (a - k)).CoeffLe
          (polyQBinom ℤ a k * polyQBinom ℤ (a + b) (b - k)) :=
  Iff.rfl

end OpenConjectures

/-! ### 5. Unconditional Reductions, Base Cases, and Hypothesis-Sharpness Witnesses -/

section ConjectureReductions

/-- Whenever $a d = b c$, the difference $\binom{b + c}{b}_X - \binom{a + d}{a}_X \in \mathbb{Z}[X]$
is unconditionally palindromic at formal degree $a d$. -/
theorem isPalindromicAt_polyQBinom_sub_of_mul_eq {a b c d : ℕ} (h : a * d = b * c) :
    PaperLib.Polynomial.IsPalindromicAt (a * d)
      (polyQBinom ℤ (b + c) b - polyQBinom ℤ (a + d) a) := by
  have hb : PaperLib.Polynomial.IsPalindromicAt (a * d) (polyQBinom ℤ (b + c) b) := by
    have hp := isPalindromicAt_polyQBinom ℤ (Nat.le_add_right b c)
    rwa [Nat.add_sub_cancel_left, ← h] at hp
  have ha : PaperLib.Polynomial.IsPalindromicAt (a * d) (polyQBinom ℤ (a + d) a) := by
    have hp := isPalindromicAt_polyQBinom ℤ (Nat.le_add_right a d)
    rwa [Nat.add_sub_cancel_left] at hp
  exact hb.sub ha

/-- Zanello's unimodality conjecture implies Bergeron's positivity conjecture. -/
theorem ZanelloGaussianUnimodalConjecture.bergeronGaussianConjecture
    (h : ZanelloGaussianUnimodalConjecture) :
    BergeronGaussianConjecture := by
  intro a b c d ha hab hbc hcd hmul
  rw [Polynomial.coeffLe_iff]
  intro k
  have hnn := (h ha hab hbc hcd hmul).coeff_nonneg k
  rw [Polynomial.coeff_sub] at hnn
  exact sub_nonneg.mp hnn

/-- Diagonal boundary case $a = b$ and $c = d$ of `BergeronGaussianConjecture`:
$\binom{a + c}{a}_X \le_{\mathrm{coeff}} \binom{a + c}{a}_X$. -/
theorem bergeronGaussianConjecture_self (a c : ℕ) :
    (polyQBinom ℤ (a + c) a).CoeffLe (polyQBinom ℤ (a + c) a) :=
  Polynomial.CoeffLe.refl _

private lemma polyQBinom_add_swap (R : Type*) [Semiring R] (a b : ℕ) :
    polyQBinom R (b + a) b = polyQBinom R (a + b) a := by
  rw [add_comm b a, polyQBinom_def, polyQBinom_def]
  simpa [Nat.add_sub_cancel_left] using qBinom_sub_self (Polynomial.X : R[X]) (Nat.le_add_right a b)

/-- Exact polynomial equality at $\beta = 1$:
$\binom{b + 1 \cdot a}{b}_X = \binom{a + 1 \cdot b}{a}_X$ in $\mathbb{Z}[X]$. -/
theorem polyQBinom_beta_one_eq (a b : ℕ) :
    polyQBinom ℤ (b + 1 * a) b = polyQBinom ℤ (a + 1 * b) a := by
  rw [one_mul, one_mul, polyQBinom_add_swap]

/-- Exact polynomial equality at $k = 0$:
$\binom{b}{0}_X \binom{a + b}{a - 0}_X = \binom{a}{0}_X \binom{a + b}{b - 0}_X$ in
$\mathbb{Z}[X]$. -/
theorem polyQBinom_product_zero_eq (a b : ℕ) :
    polyQBinom ℤ b 0 * polyQBinom ℤ (a + b) (a - 0) =
      polyQBinom ℤ a 0 * polyQBinom ℤ (a + b) (b - 0) := by
  rw [Nat.sub_zero, Nat.sub_zero, polyQBinom_zero_right, polyQBinom_zero_right, one_mul, one_mul]
  nth_rw 2 [add_comm a b]
  rw [polyQBinom_add_swap]

/-- Unconditional verification of `BetaGaussianConjectureAt 1`: by symmetry of Gaussian
$q$-binomials, $\binom{a + b}{a}_X = \binom{b + a}{b}_X$. -/
theorem betaGaussianConjectureAt_one : BetaGaussianConjectureAt 1 := by
  intro a b _ _
  rw [polyQBinom_beta_one_eq]

/-- Bergeron's conjecture implies every non-diagonal instance $b \ne \beta a$ of
`BetaGaussianConjectureAt β` for $\beta \ge 1$. -/
theorem BergeronGaussianConjecture.betaGaussianConjectureAt_of_ne
    (hB : BergeronGaussianConjecture) {β a b : ℕ} (hβ : 1 ≤ β) (ha : 0 < a) (hab : a < b)
    (hne : b ≠ β * a) :
    (polyQBinom ℤ (a + β * b) a).CoeffLe (polyQBinom ℤ (b + β * a) b) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ2
  · exact betaGaussianConjectureAt_one ha hab
  · rcases lt_trichotomy b (β * a) with hlt | heq | hgt
    · exact hB ha hab.le hlt (Nat.mul_le_mul_left β hab.le) (by ring)
    · exact absurd heq hne
    · have hle1 : a ≤ β * a := by simpa using Nat.mul_le_mul_right a hβ
      have hle2 : b ≤ β * b := by simpa using Nat.mul_le_mul_right b hβ
      have hstep := hB ha hle1 hgt hle2 (by ring)
      rwa [polyQBinom_add_swap ℤ b (β * a)] at hstep

/-- Boundary case $k = 0$ of `AmdeberhanCallanProductConjecture`:
$\binom{b}{0}_X \binom{a + b}{a}_X \le_{\mathrm{coeff}} \binom{a}{0}_X \binom{a + b}{b}_X$. -/
theorem amdeberhanCallanProductConjecture_zero_left {a b : ℕ} :
    (polyQBinom ℤ b 0 * polyQBinom ℤ (a + b) a).CoeffLe
      (polyQBinom ℤ a 0 * polyQBinom ℤ (a + b) b) := by
  have heq := polyQBinom_product_zero_eq a b
  simp only [Nat.sub_zero] at heq
  rw [heq]

/-- Unconditional verification of Zanello's unimodality conjecture at its smallest nontrivial
quadruple $(a, b, c, d) = (1, 2, 3, 6)$ ($1 \cdot 6 = 2 \cdot 3$):
$\binom{5}{2}_X - \binom{7}{1}_X = X^2 + X^3 + X^4$ is Lefschetz at degree $6$. -/
theorem isLefschetzAt_polyQBinom_sub_one_two_three_six :
    PaperLib.Polynomial.IsLefschetzAt (1 * 6)
      (polyQBinom ℤ (2 + 3) 2 - polyQBinom ℤ (1 + 6) 1) := by
  have hsub :
      polyQBinom ℤ (2 + 3) 2 - polyQBinom ℤ (1 + 6) 1 = PaperLib.Polynomial.symmInterval ℤ 6 2 := by
    have hIcc : Finset.Icc 2 (6 - 2) = ({2, 3, 4} : Finset ℕ) := by decide
    rw [PaperLib.Polynomial.symmInterval_def, hIcc, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    change polyQBinom ℤ 5 2 - polyQBinom ℤ 7 1 = _
    rw [polyQBinom_def ℤ 5 2, qBinom_succ_succ, ← polyQBinom_def ℤ 4 2, polyQBinom_four_two_eq]
    simp only [polyQBinom_def, qBinom_one_right, qInt_def, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ring
  rw [hsub, one_mul]
  exact PaperLib.Polynomial.isLefschetzAt_symmInterval (by decide)

/-- Unconditional verification of Bergeron's positivity conjecture at $(a, b, c, d) = (1, 2, 3, 6)$:
$\binom{1 + 6}{1}_X \le_{\mathrm{coeff}} \binom{2 + 3}{2}_X$. -/
theorem coeffLe_polyQBinom_one_two_three_six :
    (polyQBinom ℤ (1 + 6) 1).CoeffLe (polyQBinom ℤ (2 + 3) 2) := by
  rw [Polynomial.coeffLe_iff]
  intro k
  have hnn := isLefschetzAt_polyQBinom_sub_one_two_three_six.coeff_nonneg k
  rw [Polynomial.coeff_sub] at hnn
  exact sub_nonneg.mp hnn

private lemma eval_one_le_of_coeffLe {p q : ℤ[X]} (h : p.CoeffLe q) :
    p.eval 1 ≤ q.eval 1 := by
  let N := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : q.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  rw [Polynomial.eval_eq_sum_range' hp, Polynomial.eval_eq_sum_range' hq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa using Polynomial.coeffLe_iff.mp h i

/-- Explicit difference $\binom{1 + 2}{1}_X - \binom{1 + 3}{1}_X = -X^3$ at $(1, 1, 2, 3)$, where
$0 < 1 \le 1 < 2 \le 3$ holds and only $a d = b c$ fails. -/
theorem polyQBinom_three_one_sub_four_one :
    polyQBinom ℤ (1 + 2) 1 - polyQBinom ℤ (1 + 3) 1 = -(Polynomial.X ^ 3) := by
  simp only [polyQBinom_def, qBinom_one_right, qInt_def, Finset.sum_range_succ,
    Finset.sum_range_zero]
  ring

/-- Hypothesis-sharpness witness for `BergeronGaussianConjecture`: dropping $a d = b c$ at
$(a, b, c, d) = (1, 1, 2, 3)$ (while keeping $0 < 1 \le 1 < 2 \le 3$) fails because
$[X^3]\bigl(\binom{3}{1}_X - \binom{4}{1}_X\bigr) = -1 < 0$. -/
theorem not_coeffLe_polyQBinom_unbalanced_witness :
    ¬ (polyQBinom ℤ (1 + 3) 1).CoeffLe (polyQBinom ℤ (1 + 2) 1) := by
  intro h
  have h3 := Polynomial.coeffLe_iff.mp h 3
  have hsub : (polyQBinom ℤ (1 + 2) 1 - polyQBinom ℤ (1 + 3) 1).coeff 3 = -1 := by
    rw [polyQBinom_three_one_sub_four_one, Polynomial.coeff_neg, Polynomial.coeff_X_pow]
    simp
  rw [Polynomial.coeff_sub] at hsub
  omega

/-- Explicit difference $\binom{1 + 4}{1}_X - \binom{2 + 2}{2}_X = -X^2$ at $(2, 1, 4, 2)$, where
$a d = 4 = b c$ holds and $a > b$. -/
theorem polyQBinom_five_one_sub_four_two :
    polyQBinom ℤ (1 + 4) 1 - polyQBinom ℤ (2 + 2) 2 = -(Polynomial.X ^ 2) := by
  rw [show (2 + 2 : ℕ) = 4 from rfl, polyQBinom_four_two_eq]
  simp only [polyQBinom_def, qBinom_one_right, qInt_def, Finset.sum_range_succ,
    Finset.sum_range_zero]
  ring

/-- Hypothesis-sharpness witness for `BergeronGaussianConjecture` and `BetaGaussianConjectureAt 2`:
reversing $a \le b$ at $(a, b, c, d) = (2, 1, 4, 2)$ ($a d = 4 = b c$, $\beta = 2$) fails because
$[X^2]\bigl(\binom{5}{1}_X - \binom{4}{2}_X\bigr) = -1 < 0$. -/
theorem not_coeffLe_polyQBinom_reversed_witness :
    ¬ (polyQBinom ℤ (2 + 2) 2).CoeffLe (polyQBinom ℤ (1 + 4) 1) := by
  intro h
  have h2 := Polynomial.coeffLe_iff.mp h 2
  have hsub : (polyQBinom ℤ (1 + 4) 1 - polyQBinom ℤ (2 + 2) 2).coeff 2 = -1 := by
    rw [polyQBinom_five_one_sub_four_two, Polynomial.coeff_neg, Polynomial.coeff_X_pow]
    simp
  rw [Polynomial.coeff_sub] at hsub
  omega

/-- Explicit difference $\binom{2}{1}_X \binom{3}{0}_X - \binom{1}{1}_X \binom{3}{1}_X = -X^2$ at
$(k, a, b) = (1, 2, 1)$. -/
theorem polyQBinom_product_reversed_eq :
    polyQBinom ℤ 2 1 * polyQBinom ℤ (2 + 1) (1 - 1) -
        polyQBinom ℤ 1 1 * polyQBinom ℤ (2 + 1) (2 - 1) =
      -(Polynomial.X ^ 2) := by
  simp only [Nat.sub_self, show (2 - 1 : ℕ) = 1 from rfl, polyQBinom_def, qBinom_zero_right,
    qBinom_one_right, qBinom_self, qInt_def, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Hypothesis-sharpness witness for `AmdeberhanCallanProductConjecture` at $(k, a, b) = (1, 2, 1)$
(where $a > b$ and $k \le b$ fails): $\binom{1}{1}_X \binom{3}{1}_X \not\le_{\mathrm{coeff}}
\binom{2}{1}_X \binom{3}{0}_X$. -/
theorem not_coeffLe_polyQBinom_product_reversed_witness :
    ¬ (polyQBinom ℤ 1 1 * polyQBinom ℤ (2 + 1) (2 - 1)).CoeffLe
        (polyQBinom ℤ 2 1 * polyQBinom ℤ (2 + 1) (1 - 1)) := by
  intro h
  have h2 := Polynomial.coeffLe_iff.mp h 2
  have hsub :
      (polyQBinom ℤ 2 1 * polyQBinom ℤ (2 + 1) (1 - 1) -
          polyQBinom ℤ 1 1 * polyQBinom ℤ (2 + 1) (2 - 1)).coeff 2 = -1 := by
    rw [polyQBinom_product_reversed_eq, Polynomial.coeff_neg, Polynomial.coeff_X_pow]
    simp
  rw [Polynomial.coeff_sub] at hsub
  omega

/-- Hypothesis-sharpness witness isolating $a < b$ in `AmdeberhanCallanProductConjecture`: at
$(k, a, b) = (1, 3, 2)$, both $k \le a$ and $k \le b$ hold and only $a < b$ fails, while at $X = 1$,
$\binom{2}{1}\binom{5}{2} = 20 \not\le 15 = \binom{3}{1}\binom{5}{1}$. -/
theorem not_coeffLe_polyQBinom_product_order_witness :
    ¬ (polyQBinom ℤ 2 1 * polyQBinom ℤ (3 + 2) (3 - 1)).CoeffLe
        (polyQBinom ℤ 3 1 * polyQBinom ℤ (3 + 2) (2 - 1)) := by
  intro h
  have hev := eval_one_le_of_coeffLe h
  simp only [Polynomial.eval_mul, polyQBinom_eval_one] at hev
  exact absurd hev (by decide)

end ConjectureReductions

end QAnalogue
