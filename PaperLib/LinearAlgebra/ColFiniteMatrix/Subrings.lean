module

public import PaperLib.LinearAlgebra.ColFiniteMatrix.Ring
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-!
# Row-and-Column-Finite Subrings, Finitely Supported Ideals, and Matrix Units

Row-and-column-finite subring $M_{\mathrm{rcf}}(I, R)$, finitely supported non-unital subring and
two-sided ideal $M_\infty(I, R)$, elementary matrix units $e_{i, j}(a)$, Peirce decomposition
characterizations, and commutator normalizer identities in `Matrix.ColFinite I R`:

* `Matrix.rowColFiniteSubring`, `Matrix.finSupportNonUnitalSubring`,
  `Matrix.finSupportTwoSidedIdeal`, `Matrix.finSupport_lt_rowColFinite_lt_top_nat_int`.
* `Matrix.ColFinite.single`, `Matrix.ColFinite.eq_sum_single_of_mem_finSupport`,
  `Matrix.ColFinite.eq_single_one_mul_add_mul_single_one_iff`.
* `Matrix.ColFinite.commutator_mem_finSupport_of_mem_rowColFinite`,
  `Matrix.ColFinite.commutator_finSupport_subset_rowColFinite_iff`.

## Main declarations

* `Matrix.rowColFiniteSubring`, `Matrix.finSupportNonUnitalSubring`,
  `Matrix.finSupportTwoSidedIdeal`, `Matrix.finSupport_lt_rowColFinite_lt_top_nat_int`.
* `Matrix.ColFinite.single`, `Matrix.ColFinite.singleAddMonoidHom`,
  `Matrix.ColFinite.eq_sum_single_of_mem_finSupport`,
  `Matrix.ColFinite.eq_single_one_mul_add_mul_single_one_iff`.
* `Matrix.ColFinite.commutator_mem_finSupport_of_mem_rowColFinite`,
  `Matrix.ColFinite.image_commutator_finSupport_subset_finSupport`,
  `Matrix.ColFinite.commutator_finSupport_subset_rowColFinite_iff`.

## References

* O. Bezushchak, *Derivations of rings of infinite matrices*, arXiv:2310.11509 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace Matrix

section Subrings

variable (I : Type u) (R : Type v) [Ring R]

variable {I R} in
/-- Product of two row-finite column-finite matrices is row-finite. -/
theorem ColFinite.mul_isRowFinite_of_isRowFinite
    {A B : ColFinite I R} (hA : A.toMatrix.IsRowFinite) (hB : B.toMatrix.IsRowFinite) :
    (A * B).toMatrix.IsRowFinite := by
  classical
  intro i
  let S : Finset I := (hA i).toFinset
  let U : Finset I := S.biUnion fun k ↦ (hB k).toFinset
  refine U.finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe]
  by_contra hjU
  apply hj
  rw [ColFinite.toMatrix_apply, ColFinite.mul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  by_cases hkS : k ∈ S
  · have hbkj : B k j = 0 := by
      by_contra hne
      exact hjU (Finset.mem_biUnion.mpr ⟨k, hkS, (hB k).mem_toFinset.mpr hne⟩)
    simp [hbkj]
  · have haik : A i k = 0 := by
      by_contra hne; exact hkS ((hA i).mem_toFinset.mpr hne)
    simp [haik]

/-- The unital subring $M_{rcf}(I, R) < M(I, R)$ of `(I × I)`-matrices over `R` having finitely
many nonzero entries in each row and in each column. -/
noncomputable def rowColFiniteSubring : Subring (ColFinite I R) where
  carrier := {A : ColFinite I R | A.toMatrix.IsRowColFinite}
  mul_mem' {A B} hA hB :=
    ⟨(A * B).toMatrix_isColFinite, ColFinite.mul_isRowFinite_of_isRowFinite hA.2 hB.2⟩
  one_mem' := ⟨(1 : ColFinite I R).toMatrix_isColFinite, fun i ↦ by
    refine (Set.finite_singleton i).subset fun j hj ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hij; exact hj (by simpa using ColFinite.one_apply_ne (Ne.symm hij))⟩
  add_mem' {A B} hA hB := ⟨(A + B).toMatrix_isColFinite, hA.2.add hB.2⟩
  zero_mem' := by change (0 : Matrix I I R).IsRowColFinite; exact isRowColFinite_zero
  neg_mem' {A} hA := ⟨(-A).toMatrix_isColFinite, hA.2.neg⟩

theorem rowColFiniteSubring_def :
    (rowColFiniteSubring I R : Set (ColFinite I R)) =
      {A : ColFinite I R | A.toMatrix.IsRowColFinite} := rfl

@[simp, grind =]
theorem mem_rowColFiniteSubring_iff {A : ColFinite I R} :
    A ∈ rowColFiniteSubring I R ↔ A.toMatrix.IsRowFinite :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨A.toMatrix_isColFinite, h⟩⟩

variable {I R} in
/-- Left multiplication by any column-finite matrix preserves finite total support. -/
theorem ColFinite.mul_isFinSupport_of_right
    (A B : ColFinite I R) (hB : B.toMatrix.IsFinSupport) :
    (A * B).toMatrix.IsFinSupport := by
  classical
  let S : Finset (I × I) := hB.toFinset
  let U : Finset (I × I) := S.biUnion fun kj ↦
    (A.col_finite kj.1).toFinset.map ⟨fun i ↦ (i, kj.2), fun a b h ↦ (Prod.mk.inj h).1⟩
  refine U.finite_toSet.subset fun p hp ↦ ?_
  rcases p with ⟨i, j⟩
  rw [Finset.mem_coe]
  by_contra hijU
  apply hp
  rw [ColFinite.toMatrix_apply, ColFinite.mul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  by_cases hkS : (k, j) ∈ S
  · have haik : A i k = 0 := by
      by_contra hne
      refine hijU (Finset.mem_biUnion.mpr ⟨(k, j), hkS, ?_⟩)
      exact Finset.mem_map.mpr ⟨i, (A.col_finite k).mem_toFinset.mpr hne, rfl⟩
    simp [haik]
  · have hbkj : B k j = 0 := by
      by_contra hne; exact hkS (hB.mem_toFinset.mpr hne)
    simp [hbkj]

variable {I R} in
/-- Right multiplication of a finitely supported matrix by a row-finite matrix preserves finite
total support. -/
theorem ColFinite.mul_isFinSupport_of_left_of_isRowFinite
    (A B : ColFinite I R) (hA : A.toMatrix.IsFinSupport) (hB : B.toMatrix.IsRowFinite) :
    (A * B).toMatrix.IsFinSupport := by
  classical
  let S : Finset (I × I) := hA.toFinset
  let U : Finset (I × I) := S.biUnion fun ik ↦
    (hB ik.2).toFinset.map ⟨fun j ↦ (ik.1, j), fun a b h ↦ (Prod.mk.inj h).2⟩
  refine U.finite_toSet.subset fun p hp ↦ ?_
  rcases p with ⟨i, j⟩
  rw [Finset.mem_coe]
  by_contra hijU
  apply hp
  rw [ColFinite.toMatrix_apply, ColFinite.mul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  by_cases hkS : (i, k) ∈ S
  · have hbkj : B k j = 0 := by
      by_contra hne
      refine hijU (Finset.mem_biUnion.mpr ⟨(i, k), hkS, ?_⟩)
      exact Finset.mem_map.mpr ⟨j, (hB k).mem_toFinset.mpr hne, rfl⟩
    simp [hbkj]
  · have haik : A i k = 0 := by
      by_contra hne; exact hkS (hA.mem_toFinset.mpr hne)
    simp [haik]

/-- The non-unital subring $M_\infty(I, R) < M(I, R)$ of `(I × I)`-matrices over `R` having
finitely many nonzero entries in total. -/
noncomputable def finSupportNonUnitalSubring : NonUnitalSubring (ColFinite I R) where
  carrier := {A : ColFinite I R | A.toMatrix.IsFinSupport}
  mul_mem' {A B} _ hB := ColFinite.mul_isFinSupport_of_right A B hB
  add_mem' {A B} hA hB := by change (A.toMatrix + B.toMatrix).IsFinSupport; exact hA.add hB
  zero_mem' := by change (0 : Matrix I I R).IsFinSupport; exact isFinSupport_zero
  neg_mem' {A} hA := by change (-A.toMatrix).IsFinSupport; exact hA.neg

theorem finSupportNonUnitalSubring_def :
    (finSupportNonUnitalSubring I R : Set (ColFinite I R)) =
      {A : ColFinite I R | A.toMatrix.IsFinSupport} := rfl

@[simp, grind =]
theorem mem_finSupportNonUnitalSubring_iff {A : ColFinite I R} :
    A ∈ finSupportNonUnitalSubring I R ↔ A.toMatrix.IsFinSupport := Iff.rfl

variable {I R} in
theorem mem_rowColFiniteSubring_of_mem_finSupport {A : ColFinite I R}
    (hA : A ∈ finSupportNonUnitalSubring I R) : A ∈ rowColFiniteSubring I R :=
  (mem_rowColFiniteSubring_iff I R).mpr hA.isRowFinite

variable {I R} in
theorem ColFinite.diagonal_mem_rowColFiniteSubring (d : I → R) :
    ColFinite.diagonal d ∈ rowColFiniteSubring I R := by
  rw [mem_rowColFiniteSubring_iff]
  intro i
  refine (Set.finite_singleton i).subset fun j hj ↦ ?_
  rw [Set.mem_singleton_iff]
  by_contra hij; exact hj (ColFinite.diagonal_apply_ne d (Ne.symm hij))

/-- $M_\infty(I, R)$ realized as a two-sided ideal of the ring $M_{rcf}(I, R)$. -/
noncomputable def finSupportTwoSidedIdeal : TwoSidedIdeal (rowColFiniteSubring I R) :=
  TwoSidedIdeal.mk'
    {A : rowColFiniteSubring I R | (A : ColFinite I R) ∈ finSupportNonUnitalSubring I R}
    (finSupportNonUnitalSubring I R).zero_mem
    (fun {_ _} hx hy ↦ (finSupportNonUnitalSubring I R).add_mem hx hy)
    (fun {_} hx ↦ (finSupportNonUnitalSubring I R).neg_mem hx)
    (fun {x y} hy ↦ ColFinite.mul_isFinSupport_of_right x.val y.val hy)
    (fun {x y} hx ↦ ColFinite.mul_isFinSupport_of_left_of_isRowFinite x.val y.val hx y.property.2)

theorem finSupportTwoSidedIdeal_def :
    (finSupportTwoSidedIdeal I R : Set (rowColFiniteSubring I R)) =
      {A : rowColFiniteSubring I R | (A : ColFinite I R) ∈ finSupportNonUnitalSubring I R} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

@[simp, grind =]
theorem mem_finSupportTwoSidedIdeal_iff {A : rowColFiniteSubring I R} :
    A ∈ finSupportTwoSidedIdeal I R ↔ (A : ColFinite I R) ∈ finSupportNonUnitalSubring I R := by
  simp [finSupportTwoSidedIdeal]

/-- Strict chain witness: over `(ℕ, ℤ)`, $M_\infty(\mathbb{N}, \mathbb{Z})$ is strictly contained in
$M_{rcf}(\mathbb{N}, \mathbb{Z})$, which is strictly contained in $M(\mathbb{N}, \mathbb{Z})$. -/
theorem finSupport_lt_rowColFinite_lt_top_nat_int :
    finSupportNonUnitalSubring ℕ ℤ < (rowColFiniteSubring ℕ ℤ).toNonUnitalSubring ∧
      rowColFiniteSubring ℕ ℤ < ⊤ := by
  constructor
  · refine lt_of_le_of_ne (fun A hA ↦ mem_rowColFiniteSubring_of_mem_finSupport hA) ?_
    intro h_eq
    have h1 : (1 : ColFinite ℕ ℤ) ∈ (rowColFiniteSubring ℕ ℤ).toNonUnitalSubring :=
      (rowColFiniteSubring ℕ ℤ).one_mem_toNonUnitalSubring
    rw [← h_eq, mem_finSupportNonUnitalSubring_iff] at h1
    have h_inf : (Set.range fun n : ℕ ↦ (n, n)).Infinite :=
      Set.infinite_range_of_injective fun a b hab ↦ (Prod.mk.inj hab).1
    refine h_inf (h1.subset ?_)
    rintro _ ⟨n, rfl⟩; simp
  · rw [lt_top_iff_ne_top]
    intro h_eq
    let A : ColFinite ℕ ℤ := ColFinite.ofMatrix (fun i _ ↦ if i = 0 then 1 else 0) (fun _ ↦
      (Set.finite_singleton 0).subset fun i hi ↦ by
        rw [Set.mem_singleton_iff]; by_contra hi0; exact hi (by simp [hi0]))
    have hA : A ∈ rowColFiniteSubring ℕ ℤ := h_eq ▸ Subring.mem_top A
    rw [mem_rowColFiniteSubring_iff] at hA
    refine Set.infinite_univ (α := ℕ) ((hA 0).subset fun j _ ↦ ?_)
    change A.toMatrix 0 j ≠ 0
    have hA0 : A 0 j = 1 := ColFinite.ofMatrix_apply (fun i _ ↦ if i = 0 then 1 else 0) _ 0 j
    rw [ColFinite.toMatrix_apply, hA0]
    exact one_ne_zero

end Subrings

namespace ColFinite

section MatrixUnits

variable {I : Type u} {R : Type v} [Ring R]

/-- The elementary `(I × I)`-matrix $e_{ij}(a)$ in $M(I, R)$ having entry `a` at `(i, j)` and `0`
elsewhere. -/
noncomputable def single (i j : I) (a : R) : ColFinite I R :=
  ⟨Matrix.of fun p q ↦ @ite R (p = i ∧ q = j) (Classical.propDecidable _) a 0, fun _ ↦ by
    refine (Set.finite_singleton i).subset fun p hp ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hpi; exact hp (by simp [Matrix.of_apply, hpi])⟩

theorem single_def (i j : I) (a : R) (p q : I) :
    single i j a p q = @ite R (p = i ∧ q = j) (Classical.propDecidable _) a 0 := rfl

@[simp]
theorem single_apply_same (i j : I) (a : R) : single i j a i j = a := by
  classical rw [single_def]; simp

theorem single_apply_of_ne {i j p q : I} (a : R) (h : p ≠ i ∨ q ≠ j) :
    single i j a p q = 0 := by
  classical
  rw [single_def]
  rcases h with hpi | hqj <;> simp [*]

@[simp]
theorem single_zero (i j : I) : single i j (0 : R) = 0 := by
  ext p q; classical rw [single_def, zero_apply]; simp

theorem single_add (i j : I) (a b : R) : single i j (a + b) = single i j a + single i j b := by
  ext p q
  classical
  by_cases hpq : p = i ∧ q = j
  · rcases hpq with ⟨rfl, rfl⟩; simp
  · rw [not_and_or] at hpq; simp [single_apply_of_ne _ hpq]

theorem single_neg (i j : I) (a : R) : single i j (-a) = -single i j a := by
  ext p q
  classical
  by_cases hpq : p = i ∧ q = j
  · rcases hpq with ⟨rfl, rfl⟩; simp
  · rw [not_and_or] at hpq; simp [single_apply_of_ne _ hpq]

theorem single_sub (i j : I) (a b : R) : single i j (a - b) = single i j a - single i j b := by
  rw [sub_eq_add_neg, single_add, single_neg, ← sub_eq_add_neg]

/-- Additive homomorphism `a ↦ e_{ij}(a)` from `R` into `ColFinite I R`. -/
noncomputable def singleAddMonoidHom (i j : I) : R →+ ColFinite I R where
  toFun := single i j
  map_zero' := single_zero i j
  map_add' := single_add i j

@[simp]
theorem singleAddMonoidHom_apply (i j : I) (a : R) : singleAddMonoidHom i j a = single i j a := rfl

theorem single_injective (i j : I) : Function.Injective (single i j : R → ColFinite I R) := by
  intro a b hab
  have h := congrFun (congrFun (congrArg DFunLike.coe hab) i) j
  simpa using h

theorem single_mul_apply (i j : I) (a : R) (A : ColFinite I R) (p q : I) :
    (single i j a * A) p q =
      @ite R (p = i) (Classical.propDecidable _) (a * A j q) 0 := by
  classical
  rw [mul_apply]
  split_ifs with hpi
  · subst hpi
    calc
      (∑ᶠ k : I, single p j a p k * A k q) = single p j a p j * A j q := by
        refine finsum_eq_single _ j fun k hkj ↦ ?_
        rw [single_apply_of_ne a (Or.inr hkj), zero_mul]
      _ = a * A j q := by rw [single_apply_same]
  · refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
    rw [single_apply_of_ne a (Or.inl hpi), zero_mul]

theorem mul_single_apply (A : ColFinite I R) (i j : I) (a : R) (p q : I) :
    (A * single i j a) p q =
      @ite R (q = j) (Classical.propDecidable _) (A p i * a) 0 := by
  classical
  rw [mul_apply]
  split_ifs with hqj
  · subst hqj
    calc
      (∑ᶠ k : I, A p k * single i q a k q) = A p i * single i q a i q := by
        refine finsum_eq_single _ i fun k hki ↦ ?_
        rw [single_apply_of_ne a (Or.inl hki), mul_zero]
      _ = A p i * a := by rw [single_apply_same]
  · refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
    rw [single_apply_of_ne a (Or.inr hqj), mul_zero]

@[simp]
theorem single_mul_single_same (i j l : I) (a b : R) :
    single i j a * single j l b = single i l (a * b) := by
  classical
  ext p q
  rw [single_mul_apply]
  split_ifs with hpi
  · subst hpi
    by_cases hql : q = l
    · subst hql; simp
    · rw [single_apply_of_ne b (Or.inr hql), single_apply_of_ne (a * b) (Or.inr hql), mul_zero]
  · rw [single_apply_of_ne (a * b) (Or.inl hpi)]

theorem single_mul_single_of_ne {i j k l : I} (hjk : j ≠ k) (a b : R) :
    single i j a * single k l b = 0 := by
  classical
  ext p q
  rw [single_mul_apply, zero_apply]
  split_ifs with hpi
  · rw [single_apply_of_ne b (Or.inl hjk), mul_zero]
  · rfl

@[simp]
theorem single_one_mul_mul_single_one (i j : I) (A : ColFinite I R) :
    single i i 1 * A * single j j 1 = single i j (A i j) := by
  classical
  ext p q
  rw [mul_single_apply, single_mul_apply]
  split_ifs with hqj hpi
  · subst hpi hqj; simp
  · rw [zero_mul, single_apply_of_ne _ (Or.inl hpi)]
  · rw [single_apply_of_ne _ (Or.inr hqj)]

theorem diagonal_mul_apply (d : I → R) (A : ColFinite I R) (i j : I) :
    (diagonal d * A) i j = d i * A i j := by
  rw [mul_apply]
  calc
    (∑ᶠ k : I, diagonal d i k * A k j) = diagonal d i i * A i j := by
      refine finsum_eq_single _ i fun k hki ↦ ?_
      rw [diagonal_apply_ne d (Ne.symm hki), zero_mul]
    _ = d i * A i j := by rw [diagonal_apply_same]

theorem mul_diagonal_apply (A : ColFinite I R) (d : I → R) (i j : I) :
    (A * diagonal d) i j = A i j * d j := by
  rw [mul_apply]
  calc
    (∑ᶠ k : I, A i k * diagonal d k j) = A i j * diagonal d j j := by
      refine finsum_eq_single _ j fun k hkj ↦ ?_
      rw [diagonal_apply_ne d hkj, mul_zero]
    _ = A i j * d j := by rw [diagonal_apply_same]

@[simp]
theorem diagonal_mul_single (d : I → R) (i j : I) (a : R) :
    diagonal d * single i j a = single i j (d i * a) := by
  classical
  ext p q
  rw [diagonal_mul_apply]
  by_cases hpq : p = i ∧ q = j
  · rcases hpq with ⟨rfl, rfl⟩; simp
  · rw [not_and_or] at hpq; simp [single_apply_of_ne _ hpq]

@[simp]
theorem single_mul_diagonal (i j : I) (a : R) (d : I → R) :
    single i j a * diagonal d = single i j (a * d j) := by
  classical
  ext p q
  rw [mul_diagonal_apply]
  by_cases hpq : p = i ∧ q = j
  · rcases hpq with ⟨rfl, rfl⟩; simp
  · rw [not_and_or] at hpq; simp [single_apply_of_ne _ hpq]

theorem single_mem_finSupportNonUnitalSubring (i j : I) (a : R) :
    single i j a ∈ finSupportNonUnitalSubring I R := by
  rw [mem_finSupportNonUnitalSubring_iff]
  refine (Set.finite_singleton (i, j)).subset fun p hp ↦ ?_
  rcases p with ⟨p, q⟩
  rw [Set.mem_singleton_iff]
  by_contra hpq
  have hpq' : p ≠ i ∨ q ≠ j := by
    rw [← not_and_or]; exact fun h ↦ hpq (Prod.ext h.1 h.2)
  exact hp (single_apply_of_ne a hpq')

theorem single_mem_rowColFiniteSubring (i j : I) (a : R) :
    single i j a ∈ rowColFiniteSubring I R :=
  mem_rowColFiniteSubring_of_mem_finSupport (single_mem_finSupportNonUnitalSubring i j a)

/-- Evaluation of a finite sum of column-finite matrices at entry `(i, j)`. -/
@[simp]
theorem sum_apply {α : Type*} (s : Finset α) (f : α → ColFinite I R) (i j : I) :
    (∑ x ∈ s, f x) i j = ∑ x ∈ s, f x i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [Finset.sum_insert has, ih]

/-- Every matrix in $M_\infty(I, R)$ decomposes as a finite sum of elementary matrices
$e_{ij}(A_{ij})$ over a finite subset of `I × I`. -/
theorem eq_sum_single_of_mem_finSupport {A : ColFinite I R}
    (hA : A ∈ finSupportNonUnitalSubring I R) :
    ∃ s : Finset (I × I), A = ∑ p ∈ s, single p.1 p.2 (A p.1 p.2) := by
  classical
  refine ⟨hA.toFinset, ext fun i j ↦ ?_⟩
  rw [sum_apply]
  by_cases hij : (i, j) ∈ hA.toFinset
  · rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hpij
      have hp' : i ≠ p.1 ∨ j ≠ p.2 := by
        rw [← not_and_or]; exact fun h ↦ hpij (Prod.ext h.1.symm h.2.symm)
      exact single_apply_of_ne _ hp'
    · intro hnot; exact False.elim (hnot hij)
  · rw [Finset.sum_eq_zero]
    · by_contra hne; exact hij (hA.mem_toFinset.mpr hne)
    · rintro ⟨pi, pj⟩ hp
      have hp' : i ≠ pi ∨ j ≠ pj := by
        rw [← not_and_or]; rintro ⟨rfl, rfl⟩; exact hij hp
      exact single_apply_of_ne _ hp'

/-- A column-finite matrix $A \in M(I, R)$ satisfies $A = e_{kk}(1_R) A + A e_{kk}(1_R)$ if and
only if its $(i, j)$-entry vanishes whenever $(i \neq k \wedge j \neq k)$ or $i = j = k$. -/
theorem eq_single_one_mul_add_mul_single_one_iff (A : ColFinite I R) (k : I) :
    A = single k k 1 * A + A * single k k 1 ↔
      ∀ i j : I, ((i ≠ k ∧ j ≠ k) ∨ (i = k ∧ j = k)) → A i j = 0 := by
  classical
  constructor
  · intro hA i j hij
    have hij_eq := congrFun (congrFun (congrArg DFunLike.coe hA) i) j
    rw [add_apply, single_mul_apply, mul_single_apply] at hij_eq
    rcases hij with ⟨hik, hjk⟩ | ⟨hi, hj⟩
    · simpa [hik, hjk] using hij_eq
    · rw [hi, hj] at hij_eq ⊢
      simp only [↓reduceIte, one_mul, mul_one] at hij_eq
      have hkk : A k k + A k k = A k k + 0 := by rw [← hij_eq, add_zero]
      exact add_left_cancel hkk
  · intro h
    ext i j
    rw [add_apply, single_mul_apply, mul_single_apply]
    rcases eq_or_ne i k with rfl | hik
    · rcases eq_or_ne j i with rfl | hji
      · have h0 : A j j = 0 := h j j (Or.inr ⟨rfl, rfl⟩); simp [h0]
      · simp [hji]
    · rcases eq_or_ne j k with rfl | hjk
      · simp [hik]
      · have h0 : A i j = 0 := h i j (Or.inl ⟨hik, hjk⟩); simp [hik, hjk, h0]

/-- If $v \in M_{rcf}(I, R)$, then the commutator $[v, x] = v x - x v$ lies in $M_\infty(I, R)$
for every $x \in M_\infty(I, R)$. -/
theorem commutator_mem_finSupport_of_mem_rowColFinite {v : ColFinite I R}
    (hv : v ∈ rowColFiniteSubring I R) {x : ColFinite I R}
    (hx : x ∈ finSupportNonUnitalSubring I R) :
    v * x - x * v ∈ finSupportNonUnitalSubring I R :=
  (finSupportNonUnitalSubring I R).sub_mem
    (mul_isFinSupport_of_right v x hx)
    (mul_isFinSupport_of_left_of_isRowFinite x v hx
      ((mem_rowColFiniteSubring_iff I R).mp hv))

/-- Set-inclusion form of commutator ideal invariance: for $v \in M_{rcf}(I, R)$,
$[v, M_\infty(I, R)] \subseteq M_\infty(I, R)$. -/
theorem image_commutator_finSupport_subset_finSupport {v : ColFinite I R}
    (hv : v ∈ rowColFiniteSubring I R) :
    (fun x ↦ v * x - x * v) '' (finSupportNonUnitalSubring I R : Set (ColFinite I R)) ⊆
      (finSupportNonUnitalSubring I R : Set (ColFinite I R)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact commutator_mem_finSupport_of_mem_rowColFinite hv hx

/-- For $v \in M(I, R)$, $[v, M_\infty(I, R)] \subseteq M_{rcf}(I, R)$ if and only if
$v \in M_{rcf}(I, R)$. -/
theorem commutator_finSupport_subset_rowColFinite_iff (v : ColFinite I R) :
    (fun x ↦ v * x - x * v) '' (finSupportNonUnitalSubring I R : Set (ColFinite I R)) ⊆
        (rowColFiniteSubring I R : Set (ColFinite I R)) ↔
      v ∈ rowColFiniteSubring I R := by
  classical
  constructor
  · intro h
    rw [mem_rowColFiniteSubring_iff]
    intro k
    have hk : v * single k k 1 - single k k 1 * v ∈ rowColFiniteSubring I R :=
      h ⟨single k k 1, single_mem_finSupportNonUnitalSubring k k 1, rfl⟩
    rw [mem_rowColFiniteSubring_iff] at hk
    refine ((Set.finite_singleton k).union (hk k)).subset fun j hj ↦ ?_
    by_cases hjk : j = k
    · exact Or.inl hjk
    · refine Or.inr ?_
      change ((v * single k k 1 - single k k 1 * v : ColFinite I R)) k j ≠ 0
      rw [sub_apply, mul_single_apply, single_mul_apply]
      simpa [hjk] using hj
  · intro hv
    exact (image_commutator_finSupport_subset_finSupport hv).trans fun _ hx ↦
      mem_rowColFiniteSubring_of_mem_finSupport hx

end MatrixUnits

end ColFinite

end Matrix
