module

public import PaperLib.Combinatorics.Design.AffineBlocking.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.Nullstellensatz

/-!
# The Jamison–Brouwer–Schrijver Theorem on `1`-Blocking Sets

Exact determination of the minimum cardinality `a_1(n, F) = n * (#F - 1) + 1` of an affine
hyperplane (`1`-blocking) set in `Fin n → F` over an arbitrary finite field `F` in positive
dimension `1 ≤ n`, originally proved independently by Jamison (1977) and Brouwer and Schrijver
(1978), formalized here via the Combinatorial Nullstellensatz.

## Main definitions

- `PaperLib.AffineBlocking.coordAxesSet`: the union of the `n` coordinate axes in `Fin n → K`
  (vectors with at most one nonzero coordinate).
- `PaperLib.AffineBlocking.coordAxesFinset`: finite-set realization of the coordinate-axes union
  in `Fin n → F`.

## Main results

- `PaperLib.AffineBlocking.mem_coordAxesSet_iff_eq_zero_or_exists_single`,
  `PaperLib.AffineBlocking.mem_coordAxesSet_iff_exists_single`: decompositions of
  `PaperLib.AffineBlocking.coordAxesSet` into `0` and coordinate-axis vectors.
- `PaperLib.AffineBlocking.isBlockingSet_one_coordAxesSet`,
  `PaperLib.AffineBlocking.isBlockingSet_one_coordAxesFinset`,
  `PaperLib.AffineBlocking.card_coordAxesFinset`,
  `PaperLib.AffineBlocking.card_erase_zero_coordAxesFinset`,
  `PaperLib.AffineBlocking.affineBlockingNumber_one_le`: the coordinate-axes construction is a
  `1`-blocking set of cardinality `n * (#F - 1) + 1`, yielding `a_1(n, F) ≤ n * (#F - 1) + 1`.
- `PaperLib.AffineBlocking.mul_card_sub_one_le_of_forall_ne_zero_exists_dot_eq_one`:
  Combinatorial Nullstellensatz lower bound `n * (#F - 1) ≤ S.card` for any finite set `S`
  blocking all affine hyperplanes missing the origin, attained with equality by
  `(coordAxesFinset n F).erase 0`.
- `PaperLib.AffineBlocking.IsBlockingSet.mul_card_sub_one_add_one_le`,
  `PaperLib.AffineBlocking.card_le_of_isBlockingSet_one`,
  `PaperLib.AffineBlocking.mul_card_sub_one_add_one_le_affineBlockingNumber_one`: sharp lower
  bound `n * (#F - 1) + 1 ≤ B.card` for every finite `1`-blocking set `B` in `Fin n → F` when
  `1 ≤ n`.
- `PaperLib.AffineBlocking.affineBlockingNumber_one`,
  `PaperLib.AffineBlocking.affineBlockingNumberPrimePow_one`,
  `PaperLib.AffineBlocking.affineBlockingNumberPrimePow_one_prime`,
  `PaperLib.AffineBlocking.coordAxesFinset_card_eq_affineBlockingNumber_one`: the
  **Jamison–Brouwer–Schrijver Theorem** over arbitrary finite fields, prime powers, and prime
  fields, together with extremality of `coordAxesFinset`.
- `PaperLib.AffineBlocking.affineBlockingNumber_one_one`,
  `PaperLib.AffineBlocking.affineBlockingNumber_one_two`,
  `PaperLib.AffineBlocking.affineBlockingNumberPrimePow_one_two`,
  `PaperLib.AffineBlocking.affineBlockingNumberPrimePow_one_two_prime`: specializations to
  dimensions `1` and `2` (`a_1(2, F) = 2 * #F - 1`, `a_1(2, q) = 2 * q - 1`,
  `a_1(2, p) = 2 * p - 1`).
- `PaperLib.AffineBlocking.isBlockingSet_one_empty_zero`,
  `PaperLib.AffineBlocking.affineBlockingNumber_one_zero`,
  `PaperLib.AffineBlocking.affineBlockingNumberPrimePow_one_zero`: dimension-`0` sharpness
  checks showing necessity of `1 ≤ n` in `PaperLib.AffineBlocking.affineBlockingNumber_one`.

## References

- R. E. Jamison, *Covering finite fields with cosets of subspaces*, J. Combin. Theory Ser. A,
  1977, `doi:10.1016/0097-3165(77)90001-2`.
- A. E. Brouwer and A. Schrijver, *The blocking number of an affine space*, J. Combin. Theory
  Ser. A, 1978, `doi:10.1016/0097-3165(78)90013-4`.
- N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput., 1999,
  `doi:10.1017/s0963548398003411`.
- A. A. Bruen, *Polynomial multiplicities over finite fields and intersection sets*, J. Combin.
  Theory Ser. A, 1992, `doi:10.1016/0097-3165(92)90035-s`.
- S. Ball, *Finite Geometry and Combinatorial Applications*, Cambridge Univ. Press, 2015,
  `doi:10.1017/cbo9781316257449`.
- J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, Oxford Univ. Press, 1998,
  `doi:10.1093/oso/9780198502951.001.0001`.
* Benedek Kovács, *A superlinear improvement on line-free sets in $\mathbb{F}_p^3$*,
  arXiv:2605.23437 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.AffineBlocking

/-! ### 1. Coordinate-axes `1`-blocking set and upper bound -/

section CoordAxesSet

/-- The union of the `n` coordinate axes in `Fin n → K`, consisting of all vectors with at most
one nonzero coordinate. -/
@[expose]
def coordAxesSet (n : ℕ) (K : Type*) [Zero K] : Set (Fin n → K) :=
  {x : Fin n → K | ∀ i j : Fin n, i ≠ j → x i = 0 ∨ x j = 0}

/-- Definitional unfolding of `PaperLib.AffineBlocking.coordAxesSet`. -/
theorem coordAxesSet_def (n : ℕ) (K : Type*) [Zero K] :
    coordAxesSet n K = {x : Fin n → K | ∀ i j : Fin n, i ≠ j → x i = 0 ∨ x j = 0} :=
  rfl

/-- Membership characterization for `PaperLib.AffineBlocking.coordAxesSet`. -/
@[grind =]
theorem mem_coordAxesSet_iff {n : ℕ} {K : Type*} [Zero K] {x : Fin n → K} :
    x ∈ coordAxesSet n K ↔ ∀ i j : Fin n, i ≠ j → x i = 0 ∨ x j = 0 :=
  Iff.rfl

/-- The origin belongs to `coordAxesSet n K` in every dimension `n`. -/
theorem zero_mem_coordAxesSet (n : ℕ) (K : Type*) [Zero K] :
    (0 : Fin n → K) ∈ coordAxesSet n K := by
  simp [mem_coordAxesSet_iff]

/-- Every coordinate-axis vector `Pi.single i c` belongs to `coordAxesSet n K`. -/
theorem single_mem_coordAxesSet {n : ℕ} {K : Type*} [Zero K] (i : Fin n) (c : K) :
    Pi.single i c ∈ coordAxesSet n K := by
  rw [mem_coordAxesSet_iff]
  intro j k hjk
  by_cases hji : j = i
  · right
    have hki : k ≠ i := fun hk ↦ hjk (hji.trans hk.symm)
    exact Pi.single_eq_of_ne (M := fun _ ↦ K) hki c
  · left
    exact Pi.single_eq_of_ne (M := fun _ ↦ K) hji c

/-- `coordAxesSet n K` is closed under scalar multiplication over any `MulZeroClass`. -/
theorem smul_mem_coordAxesSet {n : ℕ} {K : Type*} [MulZeroClass K] (c : K) {x : Fin n → K}
    (hx : x ∈ coordAxesSet n K) :
    c • x ∈ coordAxesSet n K := by
  rw [mem_coordAxesSet_iff] at hx ⊢
  intro i j hij
  rcases hx i j hij with hi | hj
  · exact Or.inl (by simp [hi])
  · exact Or.inr (by simp [hj])

/-- In dimension `0`, `coordAxesSet 0 K` is the entire space `Set.univ`. -/
@[simp]
theorem coordAxesSet_zero (K : Type*) [Zero K] :
    coordAxesSet 0 K = Set.univ := by
  ext x
  simp only [mem_coordAxesSet_iff, Set.mem_univ, iff_true]
  intro i
  exact Fin.elim0 i

/-- In dimension `1`, `coordAxesSet 1 K` is the entire space `Set.univ`. -/
@[simp]
theorem coordAxesSet_one (K : Type*) [Zero K] :
    coordAxesSet 1 K = Set.univ := by
  ext x
  simp only [mem_coordAxesSet_iff, Set.mem_univ, iff_true]
  intro i j hij
  exact absurd (Subsingleton.elim i j) hij

/-- Decomposition of `coordAxesSet n K` into `{0}` and nonzero coordinate-axis vectors, valid in
every dimension `n : ℕ`. -/
theorem mem_coordAxesSet_iff_eq_zero_or_exists_single {n : ℕ} {K : Type*} [Zero K]
    {x : Fin n → K} :
    x ∈ coordAxesSet n K ↔
      x = 0 ∨ ∃ i : Fin n, ∃ c : K, c ≠ 0 ∧ x = Pi.single i c := by
  constructor
  · intro hx
    classical
    by_cases hne : ∃ i : Fin n, x i ≠ 0
    · obtain ⟨i, hi⟩ := hne
      refine Or.inr ⟨i, x i, hi, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji
        simp
      · have hij : i ≠ j := Ne.symm hji
        rcases hx i j hij with hi0 | hj0
        · exact absurd hi0 hi
        · rw [hj0, Pi.single_eq_of_ne (M := fun _ ↦ K) hji]
    · push Not at hne
      left
      ext i
      exact hne i
  · rintro (rfl | ⟨i, c, _, rfl⟩)
    · exact zero_mem_coordAxesSet n K
    · exact single_mem_coordAxesSet i c

/-- When `1 ≤ n`, `x ∈ coordAxesSet n K` if and only if `x = Pi.single i c` for some coordinate
`i : Fin n` and scalar `c : K`. -/
theorem mem_coordAxesSet_iff_exists_single {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Zero K]
    {x : Fin n → K} :
    x ∈ coordAxesSet n K ↔ ∃ i : Fin n, ∃ c : K, x = Pi.single i c := by
  rw [mem_coordAxesSet_iff_eq_zero_or_exists_single]
  constructor
  · rintro (rfl | ⟨i, c, _, rfl⟩)
    · refine ⟨⟨0, hn⟩, 0, ?_⟩
      simp
    · exact ⟨i, c, rfl⟩
  · rintro ⟨i, c, rfl⟩
    classical
    by_cases hc : c = 0
    · subst hc
      left
      simp
    · exact Or.inr ⟨i, c, hc, rfl⟩

/-- When `1 ≤ n`, `coordAxesSet n K` equals the union of the `n` coordinate lines
`Set.range (Pi.single i)`. -/
theorem coordAxesSet_eq_iUnion {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Zero K] :
    coordAxesSet n K = ⋃ i : Fin n, Set.range (Pi.single i) := by
  ext x
  rw [mem_coordAxesSet_iff_exists_single hn, Set.mem_iUnion]
  refine ⟨fun ⟨i, c, hx⟩ ↦ ⟨i, c, hx.symm⟩, fun ⟨i, c, hx⟩ ↦ ⟨i, c, hx.symm⟩⟩

/-- Over any field `K` and in any dimension `n : ℕ`, the coordinate-axes set `coordAxesSet n K` is
a `1`-blocking set in `Fin n → K`. -/
theorem isBlockingSet_one_coordAxesSet {n : ℕ} {K : Type*} [Field K] :
    IsBlockingSet K 1 (coordAxesSet n K) := by
  rw [isBlockingSet_one_fin_iff]
  intro a ha c
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  refine ⟨Pi.single i₀ (c / a i₀), single_mem_coordAxesSet i₀ (c / a i₀), ?_⟩
  rw [Finset.sum_eq_single i₀]
  · simp [mul_div_cancel₀ c hi₀]
  · intro j _ hj
    simp [Pi.single_eq_of_ne (M := fun _ ↦ K) hj]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

end CoordAxesSet

section CoordAxesFinset

/-- Finite set of points on the union of the `n` coordinate axes in `Fin n → F`. -/
@[expose]
noncomputable def coordAxesFinset (n : ℕ) (F : Type*) [Zero F] [Fintype F] :
    Finset (Fin n → F) :=
  let inst := Classical.decPred (· ∈ coordAxesSet n F)
  @Finset.filter (Fin n → F) (· ∈ coordAxesSet n F) inst Finset.univ

/-- Definitional unfolding of `PaperLib.AffineBlocking.coordAxesFinset`. -/
theorem coordAxesFinset_def (n : ℕ) (F : Type*) [Zero F] [Fintype F] :
    coordAxesFinset n F =
      let inst := Classical.decPred (· ∈ coordAxesSet n F)
      @Finset.filter (Fin n → F) (· ∈ coordAxesSet n F) inst Finset.univ :=
  rfl

/-- Membership characterization for `PaperLib.AffineBlocking.coordAxesFinset`. -/
@[simp, grind =]
theorem mem_coordAxesFinset_iff {n : ℕ} {F : Type*} [Zero F] [Fintype F] {x : Fin n → F} :
    x ∈ coordAxesFinset n F ↔ x ∈ coordAxesSet n F := by
  simp [coordAxesFinset_def]

/-- Coercion of `coordAxesFinset n F` to `Set (Fin n → F)` recovers `coordAxesSet n F`. -/
@[simp]
theorem coe_coordAxesFinset (n : ℕ) (F : Type*) [Zero F] [Fintype F] :
    (coordAxesFinset n F : Set (Fin n → F)) = coordAxesSet n F := by
  ext x
  exact mem_coordAxesFinset_iff

/-- The origin belongs to `coordAxesFinset n F` in every dimension `n`. -/
theorem zero_mem_coordAxesFinset (n : ℕ) (F : Type*) [Zero F] [Fintype F] :
    (0 : Fin n → F) ∈ coordAxesFinset n F :=
  mem_coordAxesFinset_iff.mpr (zero_mem_coordAxesSet n F)

/-- Every coordinate-axis vector `Pi.single i c` belongs to `coordAxesFinset n F`. -/
theorem single_mem_coordAxesFinset {n : ℕ} {F : Type*} [Zero F] [Fintype F] (i : Fin n) (c : F) :
    Pi.single i c ∈ coordAxesFinset n F :=
  mem_coordAxesFinset_iff.mpr (single_mem_coordAxesSet i c)

private noncomputable def puncturedAxis {n : ℕ} (F : Type*) [Zero F] [Fintype F] (i : Fin n) :
    Finset (Fin n → F) := by
  classical
  exact (Finset.univ.erase (0 : F)).image (Pi.single (M := fun _ ↦ F) i)

private lemma mem_puncturedAxis_iff {n : ℕ} {F : Type*} [Zero F] [Fintype F] {i : Fin n}
    {x : Fin n → F} :
    x ∈ puncturedAxis F i ↔ ∃ c : F, c ≠ 0 ∧ x = Pi.single i c := by
  classical
  simp only [puncturedAxis, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨c, hc, hx⟩ ↦ ⟨c, hc, hx.symm⟩, fun ⟨c, hc, hx⟩ ↦ ⟨c, hc, hx.symm⟩⟩

private lemma card_puncturedAxis {n : ℕ} (F : Type*) [Zero F] [Fintype F] (i : Fin n) :
    (puncturedAxis F i).card = Fintype.card F - 1 := by
  classical
  have hinj : Function.Injective (Pi.single (M := fun _ : Fin n ↦ F) i) := fun x y h ↦ by
    simpa using congrFun h i
  change ((Finset.univ.erase (0 : F)).image (Pi.single (M := fun _ ↦ F) i)).card =
    Fintype.card F - 1
  rw [Finset.card_image_of_injective _ hinj,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]

private lemma pairwiseDisjoint_puncturedAxis {n : ℕ} (F : Type*) [Zero F] [Fintype F] :
    (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (puncturedAxis F) := by
  classical
  intro i _ j _ hij
  change Disjoint (puncturedAxis F i) (puncturedAxis F j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  obtain ⟨c, hc, rfl⟩ := mem_puncturedAxis_iff.mp hxi
  obtain ⟨d, _, hxj_eq⟩ := mem_puncturedAxis_iff.mp hxj
  have hval := congrFun hxj_eq i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (M := fun _ ↦ F) hij] at hval
  exact hc hval

/-- For any finite type `F` with a distinguished `0` and any `n : ℕ`, the union of the `n`
coordinate axes in `Fin n → F` has cardinality `n * (Fintype.card F - 1) + 1`. -/
@[simp]
theorem card_coordAxesFinset (n : ℕ) (F : Type*) [Zero F] [Fintype F] :
    (coordAxesFinset n F).card = n * (Fintype.card F - 1) + 1 := by
  classical
  let U : Finset (Fin n → F) := Finset.univ.biUnion (puncturedAxis F)
  have h0_notMem : (0 : Fin n → F) ∉ U := by
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_puncturedAxis_iff]
    rintro ⟨i, c, hc, h0eq⟩
    have hval := congrFun h0eq i
    simp only [Pi.zero_apply, Pi.single_eq_same] at hval
    exact hc hval.symm
  have hEq : coordAxesFinset n F = insert (0 : Fin n → F) U := by
    ext x
    rw [mem_coordAxesFinset_iff, mem_coordAxesSet_iff_eq_zero_or_exists_single, Finset.mem_insert]
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_puncturedAxis_iff]
  have hcardU : U.card = n * (Fintype.card F - 1) := by
    rw [Finset.card_biUnion (pairwiseDisjoint_puncturedAxis F)]
    simp [card_puncturedAxis]
  rw [hEq, Finset.card_insert_of_notMem h0_notMem, hcardU, add_comm]

/-- Puncturing the origin from `coordAxesFinset n F` leaves a set of cardinality
`n * (Fintype.card F - 1)` blocking all affine hyperplanes missing `0`. -/
theorem card_erase_zero_coordAxesFinset {n : ℕ} {F : Type*} [Zero F] [Fintype F] [DecidableEq F] :
    ((coordAxesFinset n F).erase 0).card = n * (Fintype.card F - 1) := by
  rw [Finset.card_erase_of_mem (zero_mem_coordAxesFinset n F), card_coordAxesFinset,
    Nat.add_sub_cancel]

/-- Over a finite field `F`, `coordAxesFinset n F` is a finite `1`-blocking set in `Fin n → F`. -/
theorem isBlockingSet_one_coordAxesFinset (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    IsBlockingSet F 1 (coordAxesFinset n F : Set (Fin n → F)) := by
  rw [coe_coordAxesFinset]
  exact isBlockingSet_one_coordAxesSet

/-- Coordinate-axes upper bound on `a_1(n, F)`: in every dimension `n : ℕ`, the `1`-blocking
number of `Fin n → F` is at most `n * (Fintype.card F - 1) + 1`. -/
theorem affineBlockingNumber_one_le (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    affineBlockingNumber 1 n F ≤ n * (Fintype.card F - 1) + 1 := by
  rw [← card_coordAxesFinset n F]
  exact (isBlockingSet_one_coordAxesFinset n F).affineBlockingNumber_le

end CoordAxesFinset

/-! ### 2. Combinatorial Nullstellensatz lower bound -/

section NullstellensatzLowerBound

private lemma totalDegree_finset_prod_le {α σ R : Type*} [CommSemiring R]
    (s : Finset α) (f : α → MvPolynomial σ R) (k : ℕ)
    (hf : ∀ a ∈ s, (f a).totalDegree ≤ k) :
    (∏ a ∈ s, f a).totalDegree ≤ s.card * k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_one_mul]
    have hfa : (f a).totalDegree ≤ k := hf a (Finset.mem_insert_self a s)
    have hfs : (∏ x ∈ s, f x).totalDegree ≤ s.card * k :=
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    calc
      (f a * ∏ x ∈ s, f x).totalDegree ≤
          (f a).totalDegree + (∏ x ∈ s, f x).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ s.card * k + k := by omega

private lemma totalDegree_finset_sum_le {α σ R : Type*} [CommSemiring R]
    (s : Finset α) (f : α → MvPolynomial σ R) (k : ℕ)
    (hf : ∀ a ∈ s, (f a).totalDegree ≤ k) :
    (∑ a ∈ s, f a).totalDegree ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

private lemma totalDegree_monomial_le_degree {σ R : Type*} [CommSemiring R]
    (d : σ →₀ ℕ) (c : R) :
    (MvPolynomial.monomial d c).totalDegree ≤ d.degree := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.totalDegree_monomial d hc, Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply]

private lemma totalDegree_one_sub_linearForm_le {n : ℕ} {R : Type*} [CommRing R] (u : Fin n → R) :
    (1 - ∑ i : Fin n, MvPolynomial.C (u i) * MvPolynomial.X i :
      MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine totalDegree_finset_sum_le Finset.univ _ 1 fun i _ ↦ ?_
  calc
    (MvPolynomial.C (u i) * MvPolynomial.X i).totalDegree ≤
        (MvPolynomial.C (u i) : MvPolynomial (Fin n) R).totalDegree +
          (MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + 1 := by
      refine add_le_add (by simp) ?_
      rw [MvPolynomial.X]
      exact (totalDegree_monomial_le_degree (Finsupp.single i 1) (1 : R)).trans
        (by rw [Finsupp.degree_single])
    _ = 1 := zero_add 1

private lemma totalDegree_one_sub_X_pow_le {n m : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    (1 - MvPolynomial.X i ^ m : MvPolynomial (Fin n) R).totalDegree ≤ m := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
  rw [MvPolynomial.X_pow_eq_monomial]
  exact (totalDegree_monomial_le_degree (Finsupp.single i m) (1 : R)).trans
    (by rw [Finsupp.degree_single])

private lemma finsupp_sum_apply {α σ : Type*} (s : Finset α) (f : α → σ →₀ ℕ) (j : σ) :
    (∑ x ∈ s, f x) j = ∑ x ∈ s, f x j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma coeff_prod_one_sub_X_pow_eq_zero_of_notMem {n m : ℕ} {R : Type*} [CommRing R]
    {s : Finset (Fin n)} {u : Fin n →₀ ℕ} {j : Fin n} (hj : j ∉ s) (huj : u j ≠ 0) :
    (∏ i ∈ s, (1 - MvPolynomial.X i ^ m : MvPolynomial (Fin n) R)).coeff u = 0 := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    have hu0 : u ≠ (0 : Fin n →₀ ℕ) := fun h0 ↦ huj (by simp [h0])
    rw [Finset.prod_empty, MvPolynomial.coeff_one, ite_eq_right hu0]
  | @insert a s ha ih =>
    have hja : j ≠ a := fun hEq ↦ hj (hEq ▸ Finset.mem_insert_self a s)
    have hjs : j ∉ s := fun hmem ↦ hj (Finset.mem_insert_of_mem hmem)
    rw [Finset.prod_insert ha, sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, sub_apply,
      ih hjs huj, zero_sub, neg_eq_zero, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = Finsupp.single a m
    · have hp2j : p.2 j ≠ 0 := by
        intro hp20
        apply huj
        rw [← hp, add_apply, hp1, Finsupp.single_eq_of_ne hja, zero_add, hp20]
      rw [ih hjs hp2j, mul_zero]
    · have hc1 :
          (MvPolynomial.monomial (Finsupp.single a m) (1 : R)).coeff p.1 = 0 := by
        rw [MvPolynomial.coeff_monomial]
        exact ite_eq_right hp1
      rw [hc1, zero_mul]

private lemma coeff_prod_one_sub_X_pow {n m : ℕ} (hm : 1 ≤ m) {R : Type*} [CommRing R]
    (s : Finset (Fin n)) :
    (∏ i ∈ s, (1 - MvPolynomial.X i ^ m : MvPolynomial (Fin n) R)).coeff
        (∑ i ∈ s, Finsupp.single i m) = (-1 : R) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let ts : Fin n →₀ ℕ := ∑ i ∈ s, Finsupp.single i m
    have hts_a : ts a = 0 := by
      rw [show ts = ∑ i ∈ s, Finsupp.single i m from rfl, finsupp_sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hai : a ≠ i := fun hEq ↦ ha (hEq ▸ hi)
      exact Finsupp.single_eq_of_ne hai
    have hsum :
        (∑ i ∈ insert a s, Finsupp.single i m) = Finsupp.single a m + ts :=
      Finset.sum_insert ha
    have hta : (Finsupp.single a m + ts) a ≠ 0 := by
      rw [add_apply, Finsupp.single_eq_same, hts_a, add_zero]
      omega
    rw [hsum, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, sub_mul, one_mul,
      AddMonoidAlgebra.coeff_sub, sub_apply,
      coeff_prod_one_sub_X_pow_eq_zero_of_notMem ha hta, zero_sub,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul, one_mul, ih, pow_succ']
    ring

/-- **Punctured hyperplane blocking bound (Alon–Brouwer–Schrijver).**
Over a finite field `F`, any finite set `S : Finset (Fin n → F)` that meets every affine hyperplane
`{x | ∑ i, a i * x i = 1}` missing the origin (`a ≠ 0`) has cardinality at least
`n * (Fintype.card F - 1)`. -/
theorem mul_card_sub_one_le_of_forall_ne_zero_exists_dot_eq_one {n : ℕ} {F : Type*}
    [Field F] [Fintype F] {S : Finset (Fin n → F)}
    (hS : ∀ a : Fin n → F, a ≠ 0 → ∃ x ∈ S, ∑ i, a i * x i = 1) :
    n * (Fintype.card F - 1) ≤ S.card := by
  by_contra! hlt
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hm : 1 ≤ q - 1 := by omega
  let t : Fin n →₀ ℕ := ∑ i : Fin n, Finsupp.single i (q - 1)
  have ht_apply : ∀ i : Fin n, t i = q - 1 := fun i ↦ by
    rw [show t = ∑ j : Fin n, Finsupp.single j (q - 1) from rfl,
      finsupp_sum_apply, Finset.sum_eq_single i]
    · exact Finsupp.single_eq_same
    · intro j _ hji
      exact Finsupp.single_eq_of_ne hji.symm
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  have ht_deg : t.degree = n * (q - 1) := by
    rw [show t = ∑ i : Fin n, Finsupp.single i (q - 1) from rfl, map_sum]
    simp only [Finsupp.degree_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  let Q : MvPolynomial (Fin n) F :=
    ∏ u ∈ S, (1 - ∑ i : Fin n, MvPolynomial.C (u i) * MvPolynomial.X i)
  let R : MvPolynomial (Fin n) F :=
    ∏ i : Fin n, (1 - MvPolynomial.X i ^ (q - 1))
  have hQ_deg : Q.totalDegree ≤ S.card := by
    simpa using totalDegree_finset_prod_le S _ 1 fun u _ ↦ totalDegree_one_sub_linearForm_le u
  have hR_deg : R.totalDegree ≤ n * (q - 1) := by
    simpa using totalDegree_finset_prod_le Finset.univ _ (q - 1) fun i _ ↦
      totalDegree_one_sub_X_pow_le i
  have hQ_coeff : Q.coeff t = 0 := by
    by_contra hne
    have hle : t.degree ≤ Q.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    omega
  have hR_coeff : R.coeff t = (-1 : F) ^ n :=
    (coeff_prod_one_sub_X_pow hm (Finset.univ : Finset (Fin n))).trans (by simp)
  have hQR_coeff : (Q - R).coeff t ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, hQ_coeff, hR_coeff, zero_sub, neg_ne_zero]
    exact pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)
  have hQR_deg : (Q - R).totalDegree = t.degree := by
    apply le_antisymm
    · rw [ht_deg]
      exact (MvPolynomial.totalDegree_sub Q R).trans (max_le (by omega) hR_deg)
    · exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hQR_coeff)
  have ht_grid : ∀ i : Fin n, t i < (Finset.univ : Finset F).card := fun i ↦ by
    rw [ht_apply i, Finset.card_univ]
    omega
  have heval_zero : ∀ b : Fin n → F, (∀ i, b i ∈ (Finset.univ : Finset F)) →
      MvPolynomial.eval b (Q - R) = 0 := by
    intro b _
    rw [map_sub]
    classical
    by_cases hb : b = 0
    · subst hb
      have hQ0 : MvPolynomial.eval (0 : Fin n → F) Q = 1 := by
        simp [Q, map_prod]
      have hR0 : MvPolynomial.eval (0 : Fin n → F) R = 1 := by
        simp [R, map_prod, zero_pow (by omega : q - 1 ≠ 0)]
      rw [hQ0, hR0, sub_self]
    · obtain ⟨u, huS, hub⟩ := hS b hb
      have hQb : MvPolynomial.eval b Q = 0 := by
        rw [show Q = _ from rfl, map_prod]
        refine Finset.prod_eq_zero huS ?_
        simp only [map_sub, map_one, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        have hcomm : (∑ i : Fin n, u i * b i) = ∑ i : Fin n, b i * u i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (b i)
        rw [hcomm, hub, sub_self]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb
      have hi₀' : b i₀ ≠ 0 := hi₀
      have hRb : MvPolynomial.eval b R = 0 := by
        rw [show R = _ from rfl, map_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X]
        rw [show q = Fintype.card F from rfl, FiniteField.pow_card_sub_one_eq_one (b i₀) hi₀',
          sub_self]
      rw [hQb, hRb, sub_self]
  obtain ⟨b, hb_mem, hb_ne⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
      (Q - R) t hQR_coeff hQR_deg (fun _ ↦ (Finset.univ : Finset F)) ht_grid
  exact hb_ne (heval_zero b hb_mem)

/-- **Jamison–Brouwer–Schrijver lower bound.**
In positive dimension `1 ≤ n` over a finite field `F`, every finite `1`-blocking set
`B : Finset (Fin n → F)` has cardinality at least `n * (Fintype.card F - 1) + 1`. -/
theorem IsBlockingSet.mul_card_sub_one_add_one_le {n : ℕ} (hn : 1 ≤ n) {F : Type*}
    [Field F] [Fintype F] {B : Finset (Fin n → F)}
    (hB : IsBlockingSet F 1 (B : Set (Fin n → F))) :
    n * (Fintype.card F - 1) + 1 ≤ B.card := by
  classical
  have hd : 1 ≤ Module.finrank F (Fin n → F) := by simpa using hn
  obtain ⟨x₀, hx₀⟩ := Finset.coe_nonempty.mp (hB.nonempty hd)
  let B₀ : Finset (Fin n → F) := B.image (· + -x₀)
  have hB₀ : IsBlockingSet F 1 (B₀ : Set (Fin n → F)) := by
    rw [Finset.coe_image]
    exact (isBlockingSet_image_add_right_iff (-x₀)).mpr hB
  have hB₀_card : B₀.card = B.card :=
    Finset.card_image_of_injective B fun _ _ h ↦ add_right_cancel h
  have h0_mem : (0 : Fin n → F) ∈ B₀ :=
    Finset.mem_image.mpr ⟨x₀, hx₀, add_neg_cancel x₀⟩
  let B' : Finset (Fin n → F) := B₀.erase 0
  have hB'_card : B'.card + 1 = B.card := by
    rw [← hB₀_card]
    exact Finset.card_erase_add_one h0_mem
  have hB'_dot : ∀ a : Fin n → F, a ≠ 0 → ∃ u ∈ B', ∑ i, a i * u i = 1 := by
    intro a ha
    obtain ⟨u, hu_mem, hua⟩ := (isBlockingSet_one_fin_iff.mp hB₀) a ha 1
    have hu_ne : u ≠ 0 := by
      rintro rfl
      simp at hua
    exact ⟨u, Finset.mem_erase.mpr ⟨hu_ne, hu_mem⟩, hua⟩
  have hle := mul_card_sub_one_le_of_forall_ne_zero_exists_dot_eq_one hB'_dot
  omega

/-- Standalone non-dot form of the Jamison–Brouwer–Schrijver lower bound: for `1 ≤ n`, every finite
`1`-blocking set `B : Finset (Fin n → F)` satisfies `n * (Fintype.card F - 1) + 1 ≤ B.card`. -/
theorem card_le_of_isBlockingSet_one {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] [Fintype F]
    {B : Finset (Fin n → F)} (hB : IsBlockingSet F 1 (B : Set (Fin n → F))) :
    n * (Fintype.card F - 1) + 1 ≤ B.card :=
  hB.mul_card_sub_one_add_one_le hn

/-- Lower bound `n * (#F - 1) + 1 ≤ a_1(n, F)` on the `1`-blocking number in positive dimension
`1 ≤ n`. -/
theorem mul_card_sub_one_add_one_le_affineBlockingNumber_one {n : ℕ} (hn : 1 ≤ n)
    (F : Type*) [Field F] [Fintype F] :
    n * (Fintype.card F - 1) + 1 ≤ affineBlockingNumber 1 n F :=
  le_affineBlockingNumber_iff.mpr fun _ hB ↦ hB.mul_card_sub_one_add_one_le hn

end NullstellensatzLowerBound

/-! ### 3. The Jamison–Brouwer–Schrijver theorem and specializations -/

section MainTheorems

/-- **Jamison (1977) — Brouwer–Schrijver (1978) Theorem.**
For every `1 ≤ n` and every finite field `F`, the minimum cardinality of a `1`-blocking set
(affine hyperplane blocking set) in `Fin n → F` is `n * (Fintype.card F - 1) + 1`. -/
theorem affineBlockingNumber_one {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] [Fintype F] :
    affineBlockingNumber 1 n F = n * (Fintype.card F - 1) + 1 :=
  le_antisymm (affineBlockingNumber_one_le n F)
    (mul_card_sub_one_add_one_le_affineBlockingNumber_one hn F)

/-- Extremality of `coordAxesFinset`: for `1 ≤ n`, the union of the `n` coordinate axes achieves
the minimum cardinality `affineBlockingNumber 1 n F` among all `1`-blocking sets in `Fin n → F`. -/
theorem coordAxesFinset_card_eq_affineBlockingNumber_one {n : ℕ} (hn : 1 ≤ n)
    (F : Type*) [Field F] [Fintype F] :
    (coordAxesFinset n F).card = affineBlockingNumber 1 n F := by
  rw [card_coordAxesFinset, affineBlockingNumber_one hn F]

/-- **Jamison–Brouwer–Schrijver Theorem (prime-power form).**
For every `1 ≤ n` and every prime power `q`, `a_1(n, q) = n * (q - 1) + 1`. -/
theorem affineBlockingNumberPrimePow_one {n q : ℕ} (hn : 1 ≤ n) (hq : IsPrimePow q) :
    affineBlockingNumberPrimePow 1 n q = n * (q - 1) + 1 := by
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  rw [affineBlockingNumberPrimePow_eq_of_card_eq 1 n (GaloisField p k) hcard,
    affineBlockingNumber_one hn (GaloisField p k), hcard]

/-- **Jamison–Brouwer–Schrijver Theorem (prime-field form).**
For every `1 ≤ n` and every prime `p`, `a_1(n, p) = n * (p - 1) + 1`. -/
theorem affineBlockingNumberPrimePow_one_prime {n : ℕ} (hn : 1 ≤ n) (p : ℕ) [Fact p.Prime] :
    affineBlockingNumberPrimePow 1 n p = n * (p - 1) + 1 :=
  affineBlockingNumberPrimePow_one hn (Fact.out : p.Prime).isPrimePow

/-- In dimension `1`, `affineBlockingNumber 1 1 F = Fintype.card F`. -/
theorem affineBlockingNumber_one_one (F : Type*) [Field F] [Fintype F] :
    affineBlockingNumber 1 1 F = Fintype.card F := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [affineBlockingNumber_one le_rfl F]
  omega

/-- Planar Jamison–Brouwer–Schrijver theorem: in the affine plane `Fin 2 → F` over a finite field
`F`, the minimum cardinality of a `1`-blocking set (line-blocking set) is
`2 * Fintype.card F - 1`. -/
@[simp]
theorem affineBlockingNumber_one_two (F : Type*) [Field F] [Fintype F] :
    affineBlockingNumber 1 2 F = 2 * Fintype.card F - 1 := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [affineBlockingNumber_one (by decide : 1 ≤ 2) F]
  omega

/-- Planar Jamison–Brouwer–Schrijver theorem for prime powers: for every prime power `q`,
`a_1(2, q) = 2 * q - 1`. -/
theorem affineBlockingNumberPrimePow_one_two {q : ℕ} (hq : IsPrimePow q) :
    affineBlockingNumberPrimePow 1 2 q = 2 * q - 1 := by
  have hq_gt : 1 < q := hq.one_lt
  rw [affineBlockingNumberPrimePow_one (by decide : 1 ≤ 2) hq]
  omega

/-- Planar Jamison–Brouwer–Schrijver theorem over prime fields: for every prime `p`,
`a_1(2, p) = 2 * p - 1`. -/
theorem affineBlockingNumberPrimePow_one_two_prime (p : ℕ) [Fact p.Prime] :
    affineBlockingNumberPrimePow 1 2 p = 2 * p - 1 :=
  affineBlockingNumberPrimePow_one_two (Fact.out : p.Prime).isPrimePow

/-! ### 4. Dimension-`0` sharpness checks -/

/-- In dimension `0`, no codimension-`1` affine subspace exists in `Fin 0 → K`, so the empty set is
vacuously a `1`-blocking set. -/
theorem isBlockingSet_one_empty_zero (K : Type*) [Field K] :
    IsBlockingSet K 1 (∅ : Set (Fin 0 → K)) := by
  rw [isBlockingSet_iff]
  intro L hL
  have hle := hL.le_finrank
  rw [Module.finrank_fin_fun] at hle
  omega

/-- Sharpness of `1 ≤ n` in `PaperLib.AffineBlocking.affineBlockingNumber_one`: in dimension `0`,
the empty set blocks all (nonexistent) codimension-`1` affine subspaces, so
`affineBlockingNumber 1 0 F = 0` whereas `0 * (Fintype.card F - 1) + 1 = 1`. -/
@[simp]
theorem affineBlockingNumber_one_zero (F : Type*) [Field F] [Fintype F] :
    affineBlockingNumber 1 0 F = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [affineBlockingNumber_le_iff]
  refine ⟨∅, ?_, by simp⟩
  rw [Finset.coe_empty]
  exact isBlockingSet_one_empty_zero F

/-- In dimension `0`, `affineBlockingNumberPrimePow 1 0 q = 0` for every natural number `q`. -/
theorem affineBlockingNumberPrimePow_one_zero (q : ℕ) :
    affineBlockingNumberPrimePow 1 0 q = 0 := by
  by_cases hq : IsPrimePow q
  · rw [isPrimePow_nat_iff] at hq
    obtain ⟨p, k, hp, hk, rfl⟩ := hq
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
    have hcard : Fintype.card (GaloisField p k) = p ^ k := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
    rw [affineBlockingNumberPrimePow_eq_of_card_eq 1 0 (GaloisField p k) hcard,
      affineBlockingNumber_one_zero]
  · exact affineBlockingNumberPrimePow_of_not_isPrimePow 1 0 hq

end MainTheorems

end PaperLib.AffineBlocking
