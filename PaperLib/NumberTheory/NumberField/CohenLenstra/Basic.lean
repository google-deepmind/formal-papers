module

public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.GroupTheory.FiniteAbelian.CyclicCochainCard

/-!
# Finite Abelian $p$-Groups, Automorphism Bounds, and Cohen--Lenstra Weights

Canonical partition-indexed representatives for isomorphism classes of finite additive abelian
$p$-groups, a universal lower bound on their automorphism group orders, the Cohen--Lenstra
normalizing constant $\eta_\infty(p) = \prod_{k \ge 1} (1 - p^{-k})$, unnormalized and normalized
Cohen--Lenstra weights, and $L^s$-summability for every real exponent $s > 0$.

## Main declarations

* **Partition-indexed finite abelian $p$-groups**: `PaperLib.AddCommGroup.partitionAbelianPGroup`,
  `PaperLib.AddCommGroup.isAddPGroup_partitionAbelianPGroup`,
  `PaperLib.AddCommGroup.natCard_partitionAbelianPGroup`,
  `PaperLib.AddCommGroup.ulmInvariant_partitionAbelianPGroup`,
  `PaperLib.AddCommGroup.nonempty_addEquiv_partitionAbelianPGroup_iff`,
  `PaperLib.AddCommGroup.existsUnique_partition_nonempty_addEquiv`.
* **Complete families of representatives**: `PaperLib.AddCommGroup.IsFiniteAbelianPGroupReps`,
  `PaperLib.AddCommGroup.isFiniteAbelianPGroupReps_iff`,
  `PaperLib.AddCommGroup.isFiniteAbelianPGroupReps_partitionAbelianPGroup`,
  `PaperLib.AddCommGroup.equivSigmaPartition`,
  `PaperLib.AddCommGroup.nonempty_addEquiv_equivSigmaPartition`,
  `PaperLib.AddCommGroup.natCard_eq_pow_equivSigmaPartition`.
* **Universal automorphism order lower bound**: `PaperLib.AddCommGroup.natCard_addAut_pos`,
  `PaperLib.AddCommGroup.pred_mul_natCard_le_prime_mul_natCard_addAut`,
  `PaperLib.AddCommGroup.one_sub_inv_mul_natCard_le_natCard_addAut`.
* **Cohen--Lenstra constant, weights, and $L^s$-summability**:
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraConst`,
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraConst_def`,
  `PaperLib.NumberTheory.CohenLenstra.hasProd_cohenLenstraConst`,
  `PaperLib.NumberTheory.CohenLenstra.hasProd_inv_cohenLenstraConst`,
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraConst_pos`,
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraConst_le_one`,
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraWeight`,
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraWeight_def`,
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraWeight_of_subsingleton`,
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraWeight_pos`,
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraWeight_congr`,
  `PaperLib.NumberTheory.CohenLenstra.summable_inv_natCard_addAut_rpow`,
  `PaperLib.NumberTheory.CohenLenstra.summable_natCard_addAut_rpow_neg`,
  `PaperLib.NumberTheory.CohenLenstra.summable_cohenLenstraWeight_rpow`.
* **Sharpness and non-vacuity witnesses**:
  `PaperLib.AddCommGroup.not_isFiniteAbelianPGroupReps_const_zmod`,
  `PaperLib.AddCommGroup.nontrivial_not_isFiniteAbelianPGroupReps_zmod_two`,
  `PaperLib.AddCommGroup.pred_mul_natCard_eq_prime_mul_natCard_addAut_zmod_two`,
  `PaperLib.NumberTheory.CohenLenstra.not_summable_cohenLenstraWeight_rpow_zero`.

## References

* H. Cohen and H. W. Lenstra Jr., *Heuristics on class groups of number fields*, Number Theory,
  Noordwijkerhout 1983, Lecture Notes in Math. 1068, Springer, 1984, pp. 33--62,
  DOI: 10.1007/BFb0099440.
* P. Hall, *A partition formula connected with Abelian groups*, Comment. Math. Helv. 11 (1938),
  126--129, DOI: 10.1007/BF01199694.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995,
  DOI: 10.1093/oso/9780198534891.001.0001.
* Alex Bartel, Adam Morgan, *On the notion of reasonable functions in Cohen--Lenstra type
  heuristics*, arXiv:2610.29880 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib.AddCommGroup

open _root_.AddCommGroup

/-! ### 1. Partition-indexed canonical finite abelian $p$-groups -/

section PartitionGroup

/-- The canonical finite additive abelian $p$-group attached to a partition $\lambda \vdash n$:
sorting the parts of $\lambda$ in nonincreasing order $\lambda_0 \ge \lambda_1 \ge \cdots \ge
\lambda_{r-1}$, it is the direct product $\prod_{i=0}^{r-1} \mathbb{Z}/p^{\lambda_i}\mathbb{Z}$. -/
abbrev partitionAbelianPGroup (p : ℕ) {n : ℕ} (lam : n.Partition) : Type :=
  ∀ i : Fin (lam.parts.sort (· ≥ ·)).length, ZMod (p ^ ((lam.parts.sort (· ≥ ·)).get i))

private lemma neZero_pow_part {p n : ℕ} (hp : p.Prime) (lam : n.Partition)
    (i : Fin (lam.parts.sort (· ≥ ·)).length) :
    NeZero (p ^ ((lam.parts.sort (· ≥ ·)).get i)) :=
  ⟨pow_ne_zero _ hp.ne_zero⟩

private def uliftAddEquiv (A : Type*) [AddCommGroup A] : ULift.{u} A ≃+ A where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma sum_fin_list_get (l : List ℕ) :
    (∑ i : Fin l.length, l.get i) = l.sum := by
  induction l with
  | nil => simp
  | cons a t _ =>
    change (∑ i : Fin (t.length + 1), (a :: t).get i) = a + t.sum
    rw [Fin.sum_univ_succ]
    simp

/-- Every canonical partition-indexed group `partitionAbelianPGroup p lam` for prime $p$ and
$\lambda \vdash n$ has order $p^n$. -/
theorem natCard_partitionAbelianPGroup {p n : ℕ} (hp : p.Prime) (lam : n.Partition) :
    Nat.card (partitionAbelianPGroup p lam) = p ^ n := by
  have : ∀ i : Fin (lam.parts.sort (· ≥ ·)).length,
      NeZero (p ^ ((lam.parts.sort (· ≥ ·)).get i)) := neZero_pow_part hp lam
  rw [Nat.card_pi]
  simp only [Nat.card_zmod, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [sum_fin_list_get, ← Multiset.sum_coe, Multiset.sort_eq, lam.parts_sum]

/-- Every canonical partition-indexed group `partitionAbelianPGroup p lam` for prime $p$ is a
finite abelian $p$-group. -/
theorem isAddPGroup_partitionAbelianPGroup {p n : ℕ} (hp : p.Prime) (lam : n.Partition) :
    IsAddPGroup p (partitionAbelianPGroup p lam) :=
  IsAddPGroup.of_card (natCard_partitionAbelianPGroup hp lam)

private lemma sum_fin_list_indicator (l : List ℕ) (m : ℕ) :
    (∑ i : Fin l.length, if l.get i = m then 1 else 0) = l.count m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (∑ i : Fin (t.length + 1), if (a :: t).get i = m then 1 else 0) = (a :: t).count m
    rw [Fin.sum_univ_succ]
    simp only [List.count_cons, beq_iff_eq]
    have h0 : (a :: t).get (0 : Fin (t.length + 1)) = a := rfl
    have hs : ∀ x : Fin t.length, (a :: t).get x.succ = t.get x := fun _ ↦ rfl
    simp_rw [h0, hs, ih]
    split_ifs <;> omega

/-- The $k$-th Ulm invariant of `partitionAbelianPGroup p lam` at a prime $q$ equals the
multiplicity of $k + 1$ in $\lambda$ when $q = p$, and $0$ when $q \neq p$. -/
theorem ulmInvariant_partitionAbelianPGroup_prime {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lam : n.Partition) (k : ℕ) :
    ulmInvariant (partitionAbelianPGroup p lam) q k =
      if q = p then lam.parts.count (k + 1) else 0 := by
  have : ∀ i : Fin (lam.parts.sort (· ≥ ·)).length,
      NeZero (p ^ ((lam.parts.sort (· ≥ ·)).get i)) := neZero_pow_part hp lam
  rw [ulmInvariant_pi _ hq k]
  simp_rw [ulmInvariant_zmod_prime_pow hq hp]
  by_cases hqp : q = p
  · subst hqp
    simp only [true_and, ↓reduceIte]
    rw [sum_fin_list_indicator, ← Multiset.coe_count, Multiset.sort_eq]
  · simp [hqp]

/-- The $k$-th Ulm invariant of `partitionAbelianPGroup p lam` at the prime $p$ equals the
multiplicity of $k + 1$ in $\lambda$. -/
theorem ulmInvariant_partitionAbelianPGroup {p n : ℕ} (hp : p.Prime) (lam : n.Partition) (k : ℕ) :
    ulmInvariant (partitionAbelianPGroup p lam) p k = lam.parts.count (k + 1) := by
  simpa using ulmInvariant_partitionAbelianPGroup_prime hp hp lam k

/-- Two canonical partition-indexed $p$-groups are additively isomorphic if and only if they have
the same total size and the same partition. -/
theorem nonempty_addEquiv_partitionAbelianPGroup_iff {p n m : ℕ} (hp : p.Prime)
    {lam : n.Partition} {mu : m.Partition} :
    Nonempty (partitionAbelianPGroup p lam ≃+ partitionAbelianPGroup p mu) ↔
      (⟨n, lam⟩ : Σ k : ℕ, k.Partition) = ⟨m, mu⟩ := by
  have : ∀ i : Fin (lam.parts.sort (· ≥ ·)).length,
      NeZero (p ^ ((lam.parts.sort (· ≥ ·)).get i)) := neZero_pow_part hp lam
  have : ∀ j : Fin (mu.parts.sort (· ≥ ·)).length,
      NeZero (p ^ ((mu.parts.sort (· ≥ ·)).get j)) := neZero_pow_part hp mu
  constructor
  · intro h
    have hcard : p ^ n = p ^ m := by
      obtain ⟨e⟩ := h
      rw [← natCard_partitionAbelianPGroup hp lam, ← natCard_partitionAbelianPGroup hp mu,
        Nat.card_congr e.toEquiv]
    have hnm : n = m := Nat.pow_right_injective hp.two_le hcard
    subst hnm
    congr 1
    ext r
    rcases r with _ | k
    · have h0l : 0 ∉ lam.parts := fun hmem ↦ (lam.parts_pos hmem).ne' rfl
      have h0m : 0 ∉ mu.parts := fun hmem ↦ (mu.parts_pos hmem).ne' rfl
      rw [Multiset.count_eq_zero.mpr h0l, Multiset.count_eq_zero.mpr h0m]
    · have hulm := (nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq.mp h) p k hp
      rwa [ulmInvariant_partitionAbelianPGroup hp lam k,
        ulmInvariant_partitionAbelianPGroup hp mu k] at hulm
  · intro heq
    have hnm : n = m := congr_arg Sigma.fst heq
    subst hnm
    have hlm : lam = mu := eq_of_heq (Sigma.mk.inj heq).2
    subst hlm
    exact ⟨AddEquiv.refl _⟩

/-- **Partition classification of finite abelian $p$-groups**: every finite additive abelian
$p$-group $A$ is additively isomorphic to `partitionAbelianPGroup p s.2` for a unique pair
`s = ⟨n, λ⟩` with $\lambda \vdash n$. -/
theorem existsUnique_partition_nonempty_addEquiv {p : ℕ} (hp : p.Prime)
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    ∃! s : Σ n : ℕ, n.Partition, Nonempty (A ≃+ partitionAbelianPGroup p s.2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hcard⟩ := (IsAddPGroup.iff_card (p := p) (G := A)).mp hA
  let N := n
  have hfac : (Nat.card A).factorization p = n := by
    rw [hcard, hp.factorization_pow]; simp
  let parts : Multiset ℕ :=
    (Finset.range N).val.bind fun k ↦ Multiset.replicate (ulmInvariant A p k) (k + 1)
  have hpos : ∀ {i}, i ∈ parts → 0 < i := by
    intro i hi
    simp only [parts, Multiset.mem_bind, Multiset.mem_replicate] at hi
    rcases hi with ⟨k, _, _, rfl⟩
    exact Nat.succ_pos k
  have hsum : parts.sum = n := by
    simp only [parts, Multiset.sum_bind, Multiset.sum_replicate, smul_eq_mul]
    change ∑ k ∈ Finset.range N, ulmInvariant A p k * (k + 1) = n
    have h := sum_succ_mul_ulmInvariant_eq_factorization (G := A) hp (N := N) (by rw [hfac])
    rw [hfac] at h
    simpa [mul_comm] using h
  let lam : n.Partition := ⟨parts, hpos, hsum⟩
  have hcount (k : ℕ) : lam.parts.count (k + 1) = ulmInvariant A p k := by
    change parts.count (k + 1) = ulmInvariant A p k
    simp only [parts, Multiset.count_bind]
    change ∑ j ∈ Finset.range N, (Multiset.replicate (ulmInvariant A p j) (j + 1)).count (k + 1) =
      ulmInvariant A p k
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rw [Multiset.count_replicate, ite_eq_right_iff.mpr (by omega)]
      · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
    · rw [Finset.sum_eq_zero]
      · symm
        exact ulmInvariant_eq_zero_of_le_factorization hp (by omega)
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Multiset.count_replicate, ite_eq_right_iff.mpr (by omega)]
  have : ∀ i : Fin (lam.parts.sort (· ≥ ·)).length,
      NeZero (p ^ ((lam.parts.sort (· ≥ ·)).get i)) := neZero_pow_part hp lam
  have hiso : Nonempty (A ≃+ partitionAbelianPGroup p lam) := by
    rw [nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq]
    intro q k hq
    rw [ulmInvariant_partitionAbelianPGroup_prime hp hq lam k]
    by_cases hqp : q = p
    · subst hqp; simp [hcount k]
    · simp only [hqp, ↓reduceIte]
      have hfacq : (Nat.card A).factorization q = 0 := by
        rw [hcard, hp.factorization_pow, Finsupp.single_eq_of_ne hqp]
      exact ulmInvariant_eq_zero_of_le_factorization hq (by omega)
  refine ⟨⟨n, lam⟩, hiso, ?_⟩
  rintro ⟨m, mu⟩ hmu
  have hboth : Nonempty (partitionAbelianPGroup p mu ≃+ partitionAbelianPGroup p lam) := by
    obtain ⟨e1⟩ := hmu
    obtain ⟨e2⟩ := hiso
    exact ⟨e1.symm.trans e2⟩
  exact (nonempty_addEquiv_partitionAbelianPGroup_iff hp).mp hboth

/-! ### 2. Complete systems of finite abelian $p$-group representatives -/

/-- A family `G : X → Type u` of additive abelian groups is a *complete system of representatives*
for finite abelian $p$-groups in universe `u` if every `G x` is a finite abelian $p$-group,
distinct indices give non-isomorphic groups, and every finite abelian $p$-group in `Type u` is
additively isomorphic to some `G x`. -/
def IsFiniteAbelianPGroupReps (p : ℕ) {X : Type*} (G : X → Type u)
    [∀ x, AddCommGroup (G x)] : Prop :=
  (∀ x, Finite (G x)) ∧
  (∀ x, IsAddPGroup p (G x)) ∧
  (∀ ⦃x y : X⦄, Nonempty (G x ≃+ G y) → x = y) ∧
  (∀ (A : Type u) [AddCommGroup A] [Finite A], IsAddPGroup p A → ∃ x : X, Nonempty (G x ≃+ A))

/-- Definitional unfolding of `IsFiniteAbelianPGroupReps`. -/
theorem isFiniteAbelianPGroupReps_def {p : ℕ} {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] :
    IsFiniteAbelianPGroupReps p G =
      ((∀ x, Finite (G x)) ∧
      (∀ x, IsAddPGroup p (G x)) ∧
      (∀ ⦃x y : X⦄, Nonempty (G x ≃+ G y) → x = y) ∧
      (∀ (A : Type u) [AddCommGroup A] [Finite A],
        IsAddPGroup p A → ∃ x : X, Nonempty (G x ≃+ A))) := by
  rfl

/-- Unfolding characterization of `IsFiniteAbelianPGroupReps`. -/
theorem isFiniteAbelianPGroupReps_iff {p : ℕ} {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] :
    IsFiniteAbelianPGroupReps p G ↔
      (∀ x, Finite (G x)) ∧
      (∀ x, IsAddPGroup p (G x)) ∧
      (∀ ⦃x y : X⦄, Nonempty (G x ≃+ G y) → x = y) ∧
      (∀ (A : Type u) [AddCommGroup A] [Finite A],
        IsAddPGroup p A → ∃ x : X, Nonempty (G x ≃+ A)) := by
  exact Iff.rfl

/-- Every group in a complete system of finite abelian $p$-group representatives is finite. -/
theorem IsFiniteAbelianPGroupReps.finite {p : ℕ} {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) (x : X) :
    Finite (G x) := by
  exact hG.1 x

/-- Every group in a complete system of finite abelian $p$-group representatives is an additive
$p$-group. -/
theorem IsFiniteAbelianPGroupReps.isAddPGroup {p : ℕ} {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) (x : X) :
    IsAddPGroup p (G x) := by
  exact hG.2.1 x

/-- Distinct indices in a complete system of representatives yield non-isomorphic groups. -/
theorem IsFiniteAbelianPGroupReps.injective {p : ℕ} {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) ⦃x y : X⦄
    (h : Nonempty (G x ≃+ G y)) : x = y := by
  exact hG.2.2.1 h

/-- Every finite additive abelian $p$-group in `Type u` is isomorphic to some representative in the
family. -/
theorem IsFiniteAbelianPGroupReps.surjective {p : ℕ} {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G)
    (A : Type u) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    ∃ x : X, Nonempty (G x ≃+ A) := by
  exact hG.2.2.2 A hA

/-- The universe-lifted canonical family `fun s ↦ ULift.{u} (partitionAbelianPGroup p s.2)`
indexed by `Σ n : ℕ, n.Partition` is a complete system of representatives for finite abelian
$p$-groups in `Type u`. -/
theorem isFiniteAbelianPGroupReps_partitionAbelianPGroup {p : ℕ} (hp : p.Prime) :
    IsFiniteAbelianPGroupReps p
      (fun s : Σ n : ℕ, n.Partition ↦ ULift.{u} (partitionAbelianPGroup p s.2)) := by
  have hfin : ∀ s : Σ n : ℕ, n.Partition, Finite (ULift.{u} (partitionAbelianPGroup p s.2)) := by
    intro s
    have : ∀ i : Fin (s.2.parts.sort (· ≥ ·)).length,
        NeZero (p ^ ((s.2.parts.sort (· ≥ ·)).get i)) := neZero_pow_part hp s.2
    infer_instance
  refine ⟨hfin, ?_, ?_, ?_⟩
  · intro s
    exact (isAddPGroup_partitionAbelianPGroup hp s.2).of_equiv (uliftAddEquiv _).symm
  · intro s t ⟨e⟩
    have h0 : Nonempty (partitionAbelianPGroup p s.2 ≃+ partitionAbelianPGroup p t.2) :=
      ⟨(uliftAddEquiv _).symm.trans (e.trans (uliftAddEquiv _))⟩
    exact (nonempty_addEquiv_partitionAbelianPGroup_iff hp).mp h0
  · intro A _ _ hA
    obtain ⟨s, ⟨e⟩, _⟩ := existsUnique_partition_nonempty_addEquiv hp A hA
    exact ⟨s, ⟨(uliftAddEquiv _).trans e.symm⟩⟩

/-- Non-tautology witness for `IsFiniteAbelianPGroupReps`: for every natural number $p$, the
constant family indexed by `Bool` assigning `ZMod p` to both indices violates the
distinct-representatives requirement. -/
theorem not_isFiniteAbelianPGroupReps_const_zmod (p : ℕ) :
    ¬ IsFiniteAbelianPGroupReps p (fun _ : Bool ↦ ZMod p) := by
  intro hG
  exact Bool.false_ne_true (hG.injective ⟨AddEquiv.refl (ZMod p)⟩)

/-- Concrete nontrivial non-tautology witness for `IsFiniteAbelianPGroupReps` at $p = 2$: both the
index type `Bool` and the value group `ZMod 2` are nontrivial, yet the constant family
`fun _ : Bool ↦ ZMod 2` is not a complete system of finite abelian $2$-group representatives. -/
theorem nontrivial_not_isFiniteAbelianPGroupReps_zmod_two :
    Nontrivial Bool ∧ Nontrivial (ZMod 2) ∧
      ¬ IsFiniteAbelianPGroupReps 2 (fun _ : Bool ↦ ZMod 2) :=
  ⟨inferInstance, inferInstance, not_isFiniteAbelianPGroupReps_const_zmod 2⟩

/-- Canonical bijection between any complete system of representatives `G : X → Type u` of finite
abelian $p$-groups and `Σ n : ℕ, n.Partition`, matching each $x \in X$ with the unique partition
whose canonical $p$-group is isomorphic to `G x`. -/
noncomputable def equivSigmaPartition {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) :
    X ≃ Σ n : ℕ, n.Partition :=
  let toFun : X → Σ n : ℕ, n.Partition := fun x ↦
    have : Finite (G x) := hG.finite x
    (existsUnique_partition_nonempty_addEquiv hp (G x) (hG.isAddPGroup x)).choose
  have hto : ∀ x : X, Nonempty (G x ≃+ partitionAbelianPGroup p (toFun x).2) := fun x ↦ by
    have : Finite (G x) := hG.finite x
    exact (existsUnique_partition_nonempty_addEquiv hp (G x) (hG.isAddPGroup x)).choose_spec.1
  let invFun : (Σ n : ℕ, n.Partition) → X := fun s ↦
    have : Finite (ULift.{u} (partitionAbelianPGroup p s.2)) :=
      (isFiniteAbelianPGroupReps_partitionAbelianPGroup.{u} hp).finite s
    have hP : IsAddPGroup p (ULift.{u} (partitionAbelianPGroup p s.2)) :=
      (isFiniteAbelianPGroupReps_partitionAbelianPGroup.{u} hp).isAddPGroup s
    (hG.surjective (ULift.{u} (partitionAbelianPGroup p s.2)) hP).choose
  have hinv : ∀ s : Σ n : ℕ, n.Partition,
      Nonempty (G (invFun s) ≃+ partitionAbelianPGroup p s.2) := fun s ↦ by
    have : Finite (ULift.{u} (partitionAbelianPGroup p s.2)) :=
      (isFiniteAbelianPGroupReps_partitionAbelianPGroup.{u} hp).finite s
    have hP : IsAddPGroup p (ULift.{u} (partitionAbelianPGroup p s.2)) :=
      (isFiniteAbelianPGroupReps_partitionAbelianPGroup.{u} hp).isAddPGroup s
    obtain ⟨e⟩ := (hG.surjective (ULift.{u} (partitionAbelianPGroup p s.2)) hP).choose_spec
    exact ⟨e.trans (uliftAddEquiv _)⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      obtain ⟨e1⟩ := hinv (toFun x)
      obtain ⟨e2⟩ := hto x
      exact hG.injective ⟨e1.trans e2.symm⟩
    right_inv := fun s ↦ by
      obtain ⟨e1⟩ := hto (invFun s)
      obtain ⟨e2⟩ := hinv s
      exact (nonempty_addEquiv_partitionAbelianPGroup_iff hp).mp ⟨e1.symm.trans e2⟩ }

/-- Each representative `G x` is additively isomorphic to the canonical $p$-group of
`equivSigmaPartition hp hG x`. -/
theorem nonempty_addEquiv_equivSigmaPartition {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) (x : X) :
    Nonempty (G x ≃+ partitionAbelianPGroup p (equivSigmaPartition hp hG x).2) := by
  have : Finite (G x) := hG.finite x
  exact (existsUnique_partition_nonempty_addEquiv hp (G x) (hG.isAddPGroup x)).choose_spec.1

/-- The order of `G x` equals $p^n$, where $n$ is the size of the partition
`equivSigmaPartition hp hG x`. -/
theorem natCard_eq_pow_equivSigmaPartition {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) (x : X) :
    Nat.card (G x) = p ^ (equivSigmaPartition hp hG x).1 := by
  obtain ⟨e⟩ := nonempty_addEquiv_equivSigmaPartition hp hG x
  rw [Nat.card_congr e.toEquiv, natCard_partitionAbelianPGroup hp]

end PartitionGroup

/-! ### 3. Universal lower bound on $|\mathrm{Aut}(A)|$ for finite abelian $p$-groups -/

section AutLowerBound

/-- Every finite additive abelian group has at least one automorphism (the identity). -/
theorem natCard_addAut_pos (A : Type*) [AddCommGroup A] [Finite A] :
    0 < Nat.card (A ≃+ A) := by
  have : Nonempty (A ≃+ A) := ⟨AddEquiv.refl A⟩
  exact Nat.card_pos

private lemma natCard_addEquiv_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : Nat.card (A ≃+ A) = Nat.card (B ≃+ B) := by
  refine Nat.card_congr
    { toFun := fun φ ↦ e.symm.trans (φ.trans e)
      invFun := fun ψ ↦ e.trans (ψ.trans e.symm)
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext y; simp }

private lemma natCard_hom_pi_zmod_le {p h₀ : ℕ} (hp : p.Prime) {ι : Type*} [Finite ι]
    (e : ι → ℕ) (hle : ∀ i, e i ≤ h₀) :
    Nat.card ((∀ i, ZMod (p ^ e i)) →+ ZMod (p ^ h₀)) =
      Nat.card (∀ i, ZMod (p ^ e i)) := by
  classical
  let _ := Fintype.ofFinite ι
  have : NeZero (p ^ h₀) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : ∀ i, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
  let eqv : ((∀ i, ZMod (p ^ e i)) →+ ZMod (p ^ h₀)) ≃
      (∀ i, ZMod (p ^ e i) →+ ZMod (p ^ h₀)) :=
    { toFun := fun φ i ↦ φ.comp (AddMonoidHom.single (fun j ↦ ZMod (p ^ e j)) i)
      invFun := fun ψ ↦
        { toFun := fun f ↦ ∑ i : ι, ψ i (f i)
          map_zero' := by simp
          map_add' := fun f g ↦ by simp [Finset.sum_add_distrib] }
      left_inv := fun φ ↦ AddMonoidHom.ext fun f ↦ by
        have hf : f = ∑ i : ι, AddMonoidHom.single (fun j ↦ ZMod (p ^ e j)) i (f i) := by
          funext j
          simp [AddMonoidHom.single_apply]
        conv_rhs => rw [hf]
        rw [map_sum]
        rfl
      right_inv := fun ψ ↦ by
        funext i
        ext z
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp [AddMonoidHom.single_apply]
        · intro j _ hji
          simp [AddMonoidHom.single_apply, Pi.single_eq_of_ne hji]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem }
  rw [Nat.card_congr eqv, Nat.card_pi, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ZMod.natCard_addMonoidHom, Nat.card_zmod]
  exact Nat.gcd_eq_left (Nat.pow_dvd_pow p (hle i))

private lemma aut_lower_bound_prod_zmod {p h₀ : ℕ} (hp : p.Prime) (hh₀ : 0 < h₀)
    {H : Type*} [AddCommGroup H] [Finite H]
    (hhom : Nat.card (H →+ ZMod (p ^ h₀)) = Nat.card H) :
    (p - 1) * Nat.card (ZMod (p ^ h₀) × H) ≤
      p * Nat.card ((ZMod (p ^ h₀) × H) ≃+ (ZMod (p ^ h₀) × H)) := by
  classical
  have : NeZero (p ^ h₀) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let inj : (ZMod (p ^ h₀))ˣ × (H →+ ZMod (p ^ h₀)) →
      ((ZMod (p ^ h₀) × H) ≃+ (ZMod (p ^ h₀) × H)) := fun ⟨u, φ⟩ ↦
    { toFun := fun ⟨x, y⟩ ↦ ((u : ZMod (p ^ h₀)) * x + φ y, y)
      invFun := fun ⟨x, y⟩ ↦ (((u⁻¹ : (ZMod (p ^ h₀))ˣ) : ZMod (p ^ h₀)) * (x - φ y), y)
      left_inv := fun ⟨x, y⟩ ↦ by
        ext
        · dsimp only
          rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, one_mul]
        · rfl
      right_inv := fun ⟨x, y⟩ ↦ by
        ext
        · dsimp only
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
            sub_add_cancel]
        · rfl
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
        ext
        · change (u : ZMod (p ^ h₀)) * (x₁ + x₂) + φ (y₁ + y₂) =
            ((u : ZMod (p ^ h₀)) * x₁ + φ y₁) + ((u : ZMod (p ^ h₀)) * x₂ + φ y₂)
          rw [map_add]
          ring
        · rfl }
  have hinj : Function.Injective inj := by
    rintro ⟨u₁, φ₁⟩ ⟨u₂, φ₂⟩ h
    have h1 : (u₁ : ZMod (p ^ h₀)) = (u₂ : ZMod (p ^ h₀)) := by
      have := congr_arg (fun f ↦ (f (1, 0)).1) h
      simpa [inj] using this
    have hφ : φ₁ = φ₂ := by
      ext y
      have := congr_arg (fun f ↦ (f (0, y)).1) h
      simpa [inj] using this
    exact Prod.ext (Units.ext h1) hφ
  have hle_card : Nat.card ((ZMod (p ^ h₀))ˣ × (H →+ ZMod (p ^ h₀))) ≤
      Nat.card ((ZMod (p ^ h₀) × H) ≃+ (ZMod (p ^ h₀) × H)) :=
    Nat.card_le_card_of_injective inj hinj
  have hunits : Nat.card (ZMod (p ^ h₀))ˣ = p ^ (h₀ - 1) * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hh₀]
  have hmul : p * (p ^ (h₀ - 1) * (p - 1)) = (p - 1) * p ^ h₀ := by
    rcases Nat.exists_eq_succ_of_ne_zero hh₀.ne' with ⟨k, rfl⟩
    simp only [Nat.succ_sub_one, pow_succ]
    ring
  calc (p - 1) * Nat.card (ZMod (p ^ h₀) × H)
      = (p - 1) * (p ^ h₀ * Nat.card H) := by rw [Nat.card_prod, Nat.card_zmod]
    _ = ((p - 1) * p ^ h₀) * Nat.card H := by ring
    _ = (p * (p ^ (h₀ - 1) * (p - 1))) * Nat.card H := by rw [hmul]
    _ = p * (Nat.card (ZMod (p ^ h₀))ˣ * Nat.card (H →+ ZMod (p ^ h₀))) := by
        rw [hunits, hhom]; ring
    _ = p * Nat.card ((ZMod (p ^ h₀))ˣ × (H →+ ZMod (p ^ h₀))) := by rw [Nat.card_prod]
    _ ≤ p * Nat.card ((ZMod (p ^ h₀) × H) ≃+ (ZMod (p ^ h₀) × H)) :=
        Nat.mul_le_mul_left p hle_card

private lemma pred_mul_natCard_le_prime_mul_natCard_addAut_list {p : ℕ} (hp : p.Prime)
    (l : List ℕ) (hpos : ∀ m ∈ l, 0 < m) (hpair : l.Pairwise (· ≥ ·)) :
    (p - 1) * Nat.card (∀ i : Fin l.length, ZMod (p ^ l.get i)) ≤
      p * Nat.card ((∀ i : Fin l.length, ZMod (p ^ l.get i)) ≃+
        (∀ i : Fin l.length, ZMod (p ^ l.get i))) := by
  cases l with
  | nil =>
    have : Unique (∀ i : Fin ([] : List ℕ).length, ZMod (p ^ ([] : List ℕ).get i)) :=
      { default := fun i ↦ Fin.elim0 i
        uniq := fun _ ↦ funext fun i ↦ Fin.elim0 i }
    have h1 : Nat.card (∀ i : Fin ([] : List ℕ).length, ZMod (p ^ ([] : List ℕ).get i)) = 1 :=
      Nat.card_unique
    have h2 : 1 ≤ Nat.card ((∀ i : Fin ([] : List ℕ).length, ZMod (p ^ ([] : List ℕ).get i)) ≃+
        (∀ i : Fin ([] : List ℕ).length, ZMod (p ^ ([] : List ℕ).get i))) :=
      natCard_addAut_pos _
    rw [h1, mul_one]
    exact le_trans (Nat.sub_le p 1) (Nat.le_mul_of_pos_right p h2)
  | cons h₀ tail =>
    have hh₀ : 0 < h₀ := hpos h₀ List.mem_cons_self
    have htail_le : ∀ j : Fin tail.length, tail.get j ≤ h₀ := fun j ↦
      (List.pairwise_cons.mp hpair).1 (tail.get j) (List.get_mem tail j)
    let H := ∀ j : Fin tail.length, ZMod (p ^ tail.get j)
    have : NeZero (p ^ h₀) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : ∀ j : Fin tail.length, NeZero (p ^ tail.get j) :=
      fun j ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
    let consEquiv : (∀ i : Fin (h₀ :: tail).length, ZMod (p ^ (h₀ :: tail).get i)) ≃+
        ZMod (p ^ h₀) × H :=
      { toFun := fun y ↦ (y ⟨0, Nat.succ_pos _⟩, fun j ↦ y j.succ)
        invFun := fun ⟨x, z⟩ i ↦ Fin.cases x z i
        left_inv := fun y ↦ by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        right_inv := fun ⟨x, z⟩ ↦ by
          ext <;> rfl
        map_add' := fun _ _ ↦ rfl }
    rw [Nat.card_congr consEquiv.toEquiv, natCard_addEquiv_congr consEquiv]
    exact aut_lower_bound_prod_zmod hp hh₀ (natCard_hom_pi_zmod_le hp tail.get htail_le)

/-- **Universal automorphism lower bound for finite abelian $p$-groups**: for every prime $p$ and
every finite additive abelian $p$-group $A$, $(p - 1)\,|A| \le p\,|\mathrm{Aut}(A)|$. -/
theorem pred_mul_natCard_le_prime_mul_natCard_addAut {p : ℕ} (hp : p.Prime)
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    (p - 1) * Nat.card A ≤ p * Nat.card (A ≃+ A) := by
  obtain ⟨⟨n, lam⟩, ⟨e⟩, _⟩ := existsUnique_partition_nonempty_addEquiv hp A hA
  rw [Nat.card_congr e.toEquiv, natCard_addEquiv_congr e]
  exact pred_mul_natCard_le_prime_mul_natCard_addAut_list hp (lam.parts.sort (· ≥ ·))
    (fun m hm ↦ lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hm))
    (Multiset.pairwise_sort lam.parts (· ≥ ·))

/-- Real-valued form of the universal automorphism lower bound:
$(1 - 1/p)\,|A| \le |\mathrm{Aut}(A)|$ for every finite additive abelian $p$-group $A$. -/
theorem one_sub_inv_mul_natCard_le_natCard_addAut {p : ℕ} (hp : p.Prime)
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    ((p - 1 : ℝ) / (p : ℝ)) * (Nat.card A : ℝ) ≤ (Nat.card (A ≃+ A) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hnat : ((p - 1 : ℕ) : ℝ) * (Nat.card A : ℝ) ≤ (p : ℝ) * (Nat.card (A ≃+ A) : ℝ) := by
    exact_mod_cast pred_mul_natCard_le_prime_mul_natCard_addAut hp A hA
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hnat
  rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]
  linarith

/-- Sharpness witness for `pred_mul_natCard_le_prime_mul_natCard_addAut`: at $p = 2$ and
$A = \mathbb{Z}/2\mathbb{Z}$, equality holds with $(2 - 1)\,|\mathbb{Z}/2\mathbb{Z}| = 2 =
2\,|\mathrm{Aut}(\mathbb{Z}/2\mathbb{Z})|$ on a nontrivial group. -/
theorem pred_mul_natCard_eq_prime_mul_natCard_addAut_zmod_two :
    Nontrivial (ZMod 2) ∧
      (2 - 1) * Nat.card (ZMod 2) = 2 * Nat.card (ZMod 2 ≃+ ZMod 2) := by
  have hnt : Nontrivial (ZMod 2) := inferInstance
  have hcard : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have : Unique (ZMod 2 ≃+ ZMod 2) :=
    { default := AddEquiv.refl (ZMod 2)
      uniq := fun g ↦ AddEquiv.ext fun x ↦ by
        have h1 : g 1 = 1 := by
          have hne : g 1 ≠ 0 := fun h0 ↦
            one_ne_zero (g.injective (h0.trans (map_zero g).symm))
          have hlt : (g 1).val < 2 := ZMod.val_lt (g 1)
          have hval_ne : (g 1).val ≠ 0 := fun hv ↦ hne ((ZMod.val_eq_zero (g 1)).mp hv)
          have hval : (g 1).val = 1 := by omega
          rw [← ZMod.natCast_zmod_val (g 1), hval, Nat.cast_one]
        have hxlt : x.val < 2 := ZMod.val_lt x
        have hx01 : x.val = 0 ∨ x.val = 1 := by omega
        rcases hx01 with hv | hv
        · have hx0 : x = 0 := (ZMod.val_eq_zero x).mp hv
          subst hx0; exact map_zero g
        · have hx1 : x = 1 := by rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_one]
          subst hx1; exact h1 }
  have haut : Nat.card (ZMod 2 ≃+ ZMod 2) = 1 := Nat.card_unique
  exact ⟨hnt, by rw [hcard, haut]⟩

end AutLowerBound

end PaperLib.AddCommGroup

/-! ### 4. Cohen--Lenstra normalizing constant, weights, and $L^s$-summability -/

namespace PaperLib.NumberTheory.CohenLenstra

open PaperLib.AddCommGroup

/-- The Cohen--Lenstra normalizing constant $\eta_\infty(p) := \prod_{k=0}^\infty (1 - p^{-(k+1)})$
for a natural number $p$ (meaningful for prime $p$, where $0 < \eta_\infty(p) \le 1$). -/
noncomputable def cohenLenstraConst (p : ℕ) : ℝ :=
  ∏' k : ℕ, (1 - ((p : ℝ) ^ (k + 1))⁻¹)

/-- Definitional unfolding of `cohenLenstraConst`. -/
theorem cohenLenstraConst_def (p : ℕ) :
    cohenLenstraConst p = ∏' k : ℕ, (1 - ((p : ℝ) ^ (k + 1))⁻¹) := by
  rfl

private lemma inv_prime_abs_lt_one {p : ℕ} (hp : p.Prime) : |(p : ℝ)⁻¹| < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [abs_of_pos (inv_pos.mpr (by linarith))]
  exact inv_lt_one_of_one_lt₀ hp1

/-- For every prime $p$, the reciprocal Euler product $\prod_{k=0}^\infty (1 - p^{-(k+1)})^{-1}$
converges to the partition generating series $\sum_{n=0}^\infty p(n)\,p^{-n}$. -/
theorem hasProd_inv_one_sub_pow_pos {p : ℕ} (hp : p.Prime) :
    HasProd (fun k : ℕ ↦ (1 - ((p : ℝ) ^ (k + 1))⁻¹)⁻¹)
      (∑' n : ℕ, (Fintype.card n.Partition : ℝ) * ((p : ℝ)⁻¹) ^ n) := by
  have h := Combinatorics.hasProd_real_weightedPartitionCount
    Combinatorics.hasPolyWeightGrowth_const_one (inv_prime_abs_lt_one hp)
  simpa only [Combinatorics.weightedPartitionCount_const_one, pow_one, inv_pow] using h

/-- For every prime $p$, the infinite product $\prod_{k=0}^\infty (1 - p^{-(k+1)})$ converges to
`cohenLenstraConst p`. -/
theorem hasProd_cohenLenstraConst {p : ℕ} (hp : p.Prime) :
    HasProd (fun k : ℕ ↦ 1 - ((p : ℝ) ^ (k + 1))⁻¹) (cohenLenstraConst p) := by
  have hprod := hasProd_inv_one_sub_pow_pos hp
  have hpos : 0 < ∑' n : ℕ, (Fintype.card n.Partition : ℝ) * ((p : ℝ)⁻¹) ^ n := by
    simpa only [Combinatorics.weightedPartitionCount_const_one] using
      Combinatorics.tsum_real_weightedPartitionCount_pos
        Combinatorics.hasPolyWeightGrowth_const_one (inv_prime_abs_lt_one hp)
  have hinv : HasProd (fun k : ℕ ↦ 1 - ((p : ℝ) ^ (k + 1))⁻¹)
      (∑' n : ℕ, (Fintype.card n.Partition : ℝ) * ((p : ℝ)⁻¹) ^ n)⁻¹ := by
    simpa only [inv_inv] using hprod.inv₀ hpos.ne'
  rw [cohenLenstraConst_def, hinv.tprod_eq]
  exact hinv

/-- For every prime $p$, the reciprocal of `cohenLenstraConst p` is the Euler partition product
$\prod_{k=0}^\infty (1 - p^{-(k+1)})^{-1}$. -/
theorem hasProd_inv_cohenLenstraConst {p : ℕ} (hp : p.Prime) :
    HasProd (fun k : ℕ ↦ (1 - ((p : ℝ) ^ (k + 1))⁻¹)⁻¹) (cohenLenstraConst p)⁻¹ := by
  have hpos : 0 < ∑' n : ℕ, (Fintype.card n.Partition : ℝ) * ((p : ℝ)⁻¹) ^ n := by
    simpa only [Combinatorics.weightedPartitionCount_const_one] using
      Combinatorics.tsum_real_weightedPartitionCount_pos
        Combinatorics.hasPolyWeightGrowth_const_one (inv_prime_abs_lt_one hp)
  have hprod := hasProd_inv_one_sub_pow_pos hp
  have hinv : HasProd (fun k : ℕ ↦ 1 - ((p : ℝ) ^ (k + 1))⁻¹)
      (∑' n : ℕ, (Fintype.card n.Partition : ℝ) * ((p : ℝ)⁻¹) ^ n)⁻¹ := by
    simpa only [inv_inv] using hprod.inv₀ hpos.ne'
  have hconst : cohenLenstraConst p =
      (∑' n : ℕ, (Fintype.card n.Partition : ℝ) * ((p : ℝ)⁻¹) ^ n)⁻¹ := by
    rw [cohenLenstraConst_def, hinv.tprod_eq]
  rw [hconst, inv_inv]
  exact hprod

/-- For every prime $p$, the Cohen--Lenstra normalizing constant is strictly positive. -/
theorem cohenLenstraConst_pos {p : ℕ} (hp : p.Prime) : 0 < cohenLenstraConst p := by
  have hpos : 0 < ∑' n : ℕ, (Fintype.card n.Partition : ℝ) * ((p : ℝ)⁻¹) ^ n := by
    simpa only [Combinatorics.weightedPartitionCount_const_one] using
      Combinatorics.tsum_real_weightedPartitionCount_pos
        Combinatorics.hasPolyWeightGrowth_const_one (inv_prime_abs_lt_one hp)
  have hinv : HasProd (fun k : ℕ ↦ 1 - ((p : ℝ) ^ (k + 1))⁻¹)
      (∑' n : ℕ, (Fintype.card n.Partition : ℝ) * ((p : ℝ)⁻¹) ^ n)⁻¹ := by
    simpa only [inv_inv] using (hasProd_inv_one_sub_pow_pos hp).inv₀ hpos.ne'
  rw [cohenLenstraConst_def, hinv.tprod_eq]
  exact inv_pos.mpr hpos

/-- For every prime $p$, the Cohen--Lenstra normalizing constant satisfies
$\eta_\infty(p) \le 1$. -/
theorem cohenLenstraConst_le_one {p : ℕ} (hp : p.Prime) : cohenLenstraConst p ≤ 1 := by
  have htend := (hasProd_cohenLenstraConst hp).tendsto_prod_nat
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ]
    have hlt : ((p : ℝ) ^ (N + 1))⁻¹ < 1 := by
      rw [← inv_pow]
      exact pow_lt_one₀ (by positivity) (by
        have := inv_prime_abs_lt_one hp
        rwa [abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hp.pos))] at this) (Nat.succ_ne_zero N)
    have hle1 : 1 - ((p : ℝ) ^ (N + 1))⁻¹ ≤ 1 := by
      have : (0 : ℝ) ≤ ((p : ℝ) ^ (N + 1))⁻¹ := by positivity
      linarith
    calc (∏ k ∈ Finset.range N, (1 - ((p : ℝ) ^ (k + 1))⁻¹)) * (1 - ((p : ℝ) ^ (N + 1))⁻¹)
        ≤ 1 * 1 := mul_le_mul ih hle1 (by linarith) zero_le_one
      _ = 1 := one_mul 1

/-- The normalized Cohen--Lenstra weight $\eta_\infty(p)\,|\mathrm{Aut}(A)|^{-1}$ of a finite
additive abelian group $A$ (`[Finite A]` guards against `Nat.card = 0` on infinite automorphism
groups). -/
noncomputable def cohenLenstraWeight (p : ℕ) (A : Type*) [AddCommGroup A] [Finite A] : ℝ :=
  let _ : Fintype (A ≃+ A) :=
    @Fintype.ofFinite (A ≃+ A) (Finite.of_injective DFunLike.coe DFunLike.coe_injective)
  cohenLenstraConst p * (Fintype.card (A ≃+ A) : ℝ)⁻¹

/-- Definitional unfolding of `cohenLenstraWeight`. -/
theorem cohenLenstraWeight_def (p : ℕ) (A : Type*) [AddCommGroup A] [Finite A] :
    cohenLenstraWeight p A = cohenLenstraConst p * (Nat.card (A ≃+ A) : ℝ)⁻¹ := by
  let _ : Fintype (A ≃+ A) :=
    @Fintype.ofFinite (A ≃+ A) (Finite.of_injective DFunLike.coe DFunLike.coe_injective)
  simp only [cohenLenstraWeight, Nat.card_eq_fintype_card]

/-- On any subsingleton (trivial) additive abelian group, the Cohen--Lenstra weight equals the
normalizing constant $\eta_\infty(p)$. -/
@[simp, grind =]
theorem cohenLenstraWeight_of_subsingleton (p : ℕ) (A : Type*) [AddCommGroup A] [Subsingleton A] :
    cohenLenstraWeight p A = cohenLenstraConst p := by
  have : Unique (A ≃+ A) :=
    { default := AddEquiv.refl A
      uniq := fun e ↦ AddEquiv.ext fun x ↦ Subsingleton.elim _ _ }
  rw [cohenLenstraWeight_def, Nat.card_unique, Nat.cast_one, inv_one, mul_one]

/-- For every prime $p$ and finite additive abelian group $A$, `cohenLenstraWeight p A > 0`. -/
theorem cohenLenstraWeight_pos {p : ℕ} (hp : p.Prime) (A : Type*) [AddCommGroup A] [Finite A] :
    0 < cohenLenstraWeight p A := by
  rw [cohenLenstraWeight_def]
  exact mul_pos (cohenLenstraConst_pos hp) (inv_pos.mpr (Nat.cast_pos.mpr (natCard_addAut_pos A)))

/-- The Cohen--Lenstra weight is invariant under additive group isomorphisms. -/
theorem cohenLenstraWeight_congr {p : ℕ} {A B : Type*} [AddCommGroup A] [Finite A]
    [AddCommGroup B] [Finite B] (e : A ≃+ B) :
    cohenLenstraWeight p A = cohenLenstraWeight p B := by
  have heqv : (A ≃+ A) ≃ (B ≃+ B) :=
    { toFun := fun φ ↦ e.symm.trans (φ.trans e)
      invFun := fun ψ ↦ e.trans (ψ.trans e.symm)
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext y; simp }
  simp only [cohenLenstraWeight_def, Nat.card_congr heqv]

/-- For every prime $p$, every complete system of finite abelian $p$-group representatives
`G : X → Type u`, and every real exponent $s > 0$, the series
$\sum_{x \in X} |\mathrm{Aut}(G_x)|^{-s}$ converges. -/
theorem summable_inv_natCard_addAut_rpow {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) {s : ℝ} (hs : 0 < s) :
    Summable (fun x : X ↦ ((Nat.card (G x ≃+ G x) : ℝ)⁻¹) ^ s) := by
  let e := equivSigmaPartition hp hG
  rw [← e.symm.summable_iff]
  change Summable (fun w : Σ n : ℕ, n.Partition ↦
    ((Nat.card (G (e.symm w) ≃+ G (e.symm w)) : ℝ)⁻¹) ^ s)
  have hnonneg : ∀ w : Σ n : ℕ, n.Partition,
      0 ≤ ((Nat.card (G (e.symm w) ≃+ G (e.symm w)) : ℝ)⁻¹) ^ s :=
    fun _ ↦ Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) s
  rw [summable_sigma_of_nonneg hnonneg]
  refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  set C : ℝ := ((p : ℝ) / ((p : ℝ) - 1)) ^ s
  set q : ℝ := ((p : ℝ)⁻¹) ^ s
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (inv_pos.mpr hp_pos) s
  have hq_lt_one : q < 1 :=
    Real.rpow_lt_one (inv_nonneg.mpr hp_pos.le) (inv_lt_one_of_one_lt₀ hp1) hs
  have hq_abs : |q| < 1 := by rwa [abs_of_pos hq_pos]
  have hdom : Summable (fun n : ℕ ↦ C * ((Fintype.card n.Partition : ℝ) * q ^ n)) := by
    have hbase := Combinatorics.summable_real_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one hq_abs
    simpa only [Combinatorics.weightedPartitionCount_const_one] using hbase.mul_left C
  refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ hnonneg _) (fun n ↦ ?_) hdom
  rw [tsum_fintype]
  calc ∑ lam : n.Partition, ((Nat.card (G (e.symm ⟨n, lam⟩) ≃+ G (e.symm ⟨n, lam⟩)) : ℝ)⁻¹) ^ s
      ≤ ∑ _lam : n.Partition, C * q ^ n := by
        refine Finset.sum_le_sum fun lam _ ↦ ?_
        have : Finite (G (e.symm ⟨n, lam⟩)) := hG.finite (e.symm ⟨n, lam⟩)
        have hbound := one_sub_inv_mul_natCard_le_natCard_addAut hp (G (e.symm ⟨n, lam⟩))
          (hG.isAddPGroup (e.symm ⟨n, lam⟩))
        have hcard_eq : Nat.card (G (e.symm ⟨n, lam⟩)) = p ^ n := by
          have := natCard_eq_pow_equivSigmaPartition hp hG (e.symm ⟨n, lam⟩)
          simpa [e] using this
        rw [hcard_eq, Nat.cast_pow] at hbound
        have hpos_lhs : 0 < (((p : ℝ) - 1) / (p : ℝ)) * (p : ℝ) ^ n := by positivity
        have hinv_le : (Nat.card (G (e.symm ⟨n, lam⟩) ≃+ G (e.symm ⟨n, lam⟩)) : ℝ)⁻¹ ≤
            ((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ)⁻¹) ^ n := by
          have h1 := inv_anti₀ hpos_lhs hbound
          rw [mul_inv, inv_div, ← inv_pow] at h1
          exact h1
        calc ((Nat.card (G (e.symm ⟨n, lam⟩) ≃+ G (e.symm ⟨n, lam⟩)) : ℝ)⁻¹) ^ s
            ≤ (((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ)⁻¹) ^ n) ^ s :=
              Real.rpow_le_rpow (inv_nonneg.mpr (Nat.cast_nonneg _)) hinv_le hs.le
          _ = C * (((p : ℝ)⁻¹) ^ n) ^ s :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = C * q ^ n := by
              congr 1
              rw [← Real.rpow_natCast ((p : ℝ)⁻¹) n, ← Real.rpow_mul (inv_nonneg.mpr hp_pos.le),
                mul_comm, Real.rpow_mul (inv_nonneg.mpr hp_pos.le), Real.rpow_natCast]
    _ = (Fintype.card n.Partition : ℝ) * (C * q ^ n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = C * ((Fintype.card n.Partition : ℝ) * q ^ n) := by ring

/-- Negative-exponent form of `summable_inv_natCard_addAut_rpow`: for every $s > 0$,
$\sum_{x \in X} |\mathrm{Aut}(G_x)|^{-s}$ is summable. -/
theorem summable_natCard_addAut_rpow_neg {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) {s : ℝ} (hs : 0 < s) :
    Summable (fun x : X ↦ (Nat.card (G x ≃+ G x) : ℝ) ^ (-s)) := by
  have h := summable_inv_natCard_addAut_rpow hp hG hs
  refine h.congr fun x ↦ ?_
  rw [Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]

/-- For every prime $p$, every complete system of finite abelian $p$-group representatives
`G : X → Type u`, and every real exponent $s > 0$, the $s$-th powers of the normalized
Cohen--Lenstra weights are summable. -/
theorem summable_cohenLenstraWeight_rpow {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) {s : ℝ} (hs : 0 < s) :
    Summable (fun x : X ↦ (have := hG.finite x; cohenLenstraWeight p (G x)) ^ s) := by
  have h := (summable_inv_natCard_addAut_rpow hp hG hs).mul_left ((cohenLenstraConst p) ^ s)
  refine h.congr fun x ↦ ?_
  have : Finite (G x) := hG.finite x
  rw [cohenLenstraWeight_def, Real.mul_rpow (cohenLenstraConst_pos hp).le
    (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- Sharpness witness for the exponent hypothesis $s > 0$ in `summable_cohenLenstraWeight_rpow`:
at $s = 0$ every term equals $1$ on an infinite index set, so the series diverges. -/
theorem not_summable_cohenLenstraWeight_rpow_zero {p : ℕ} (hp : p.Prime) {X : Type*}
    {G : X → Type u} [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) :
    ¬ Summable (fun x : X ↦ (have := hG.finite x; cohenLenstraWeight p (G x)) ^ (0 : ℝ)) := by
  have hinf : Infinite X := by
    let e := equivSigmaPartition hp hG
    have hsig : Infinite (Σ n : ℕ, n.Partition) :=
      Infinite.of_injective (fun n : ℕ ↦ (⟨n, Nat.Partition.indiscrete n⟩ : Σ k : ℕ, k.Partition))
        (fun a b h ↦ congr_arg Sigma.fst h)
    exact (Equiv.infinite_iff e).mpr hsig
  intro hsum
  simp only [Real.rpow_zero] at hsum
  have htend : Filter.Tendsto (fun _ : X ↦ (1 : ℝ)) Filter.cofinite (nhds 0) :=
    hsum.tendsto_cofinite_zero
  have hconst : Filter.Tendsto (fun _ : X ↦ (1 : ℝ)) Filter.cofinite (nhds 1) :=
    tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hconst htend)

end PaperLib.NumberTheory.CohenLenstra
