module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Partition

/-!
# Cycle Indices of Finite Group Actions

This module develops the cycle monomial $M_\sigma(y) = \prod_{k=1}^p y_k^{j_k(\sigma)}$ of a
permutation $\sigma \in \mathrm{Sym}(\alpha)$ on a finite set $\alpha$ of cardinality $p$
(including fixed points as $1$-cycles), the unnormalized cycle index
$\widetilde{Z}(G, \alpha) \in \mathbb{N}[y_1, y_2, \dots]$, the normalized cycle index
$Z(G, \alpha) = \frac{1}{|G|} \widetilde{Z}(G, \alpha) \in \mathbb{Q}[y_1, y_2, \dots]$,
and the Pólya polynomial substitution $Z(G, \alpha; f(x)) = Z(G, \alpha)(f(x), f(x^2), \dots)$.

## Main declarations

- `Equiv.Perm.cycleExponents`, `Equiv.Perm.cycleMonomial`: cycle-length exponent finsupp and cycle
  monomial of a permutation, with `cycleMonomial_eq_monomial`, `cycleMonomial_eq_prod_parts`,
  `cycleMonomial_eq_iff_isConj`, `sum_cycleExponents`, evaluation, conjugacy, and transport APIs.
- `MulAction.unnormalizedCycleIndex`, `MulAction.cycleIndex`: unnormalized ($\mathbb{N}$-valued)
  and normalized ($\mathbb{Q}$-valued) cycle index polynomials of a finite group action, with
  scaling relations and evaluation formulas.
- `MulAction.unnormalizedCycleIndexSubst`, `MulAction.cycleIndexSubst`: Pólya substitution of a
  univariate polynomial $f(x^k)$ for $y_k$, with evaluation at $x$ and $1$ and scaling identities.
- `MulAction.unnormalizedCycleIndex_congr`, `MulAction.cycleIndex_congr`,
  `MulAction.cycleIndexSubst_congr`, `MulAction.cycleIndex_eq_of_bijective_mulActionHom`:
  invariance under equivariant bijections and group-action isomorphisms.
- `MulAction.unnormalizedCycleIndex_powersetCard_compl`,
  `MulAction.cycleIndex_powersetCard_compl`, `MulAction.cycleIndexSubst_powersetCard_compl`:
  complement invariance on $r$-element and $(|\alpha| - r)$-element subsets for $r \le |\alpha|$.
- Concrete benchmarks and hypothesis-sharpness witnesses on `Equiv.Perm (Fin 2)` and
  `Equiv.Perm (Fin 3)`.

## References

* Arjun Maniyar, *Enumeration of $n$-plexes*, arXiv:2601.04258 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace Equiv.Perm

section CycleMonomial

private theorem mem_Icc_of_mem_parts_partition {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) {k : ℕ} (hk : k ∈ σ.partition.parts) : k ∈ Finset.Icc 1 (Fintype.card α) :=
  Finset.mem_Icc.mpr ⟨σ.partition.parts_pos hk,
    (Multiset.le_sum_of_mem hk).trans_eq σ.partition.parts_sum⟩

private theorem prod_attach_Icc_pow_count {M : Type*} [CommMonoid M] (n : ℕ) (m : Multiset ℕ)
    (hm : ∀ k ∈ m, k ∈ Finset.Icc 1 n) (f : ∀ k : ℕ, 0 < k → M) :
    ∏ k ∈ (Finset.Icc 1 n).attach, (f k.val (Finset.mem_Icc.mp k.property).1) ^ (m.count k.val) =
      (m.map fun k ↦ if hk : 0 < k then f k hk else 1).prod := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha : a ∈ Finset.Icc 1 n := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ k ∈ m, k ∈ Finset.Icc 1 n := fun k hk ↦ hm k (Multiset.mem_cons_of_mem hk)
    have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
    simp only [Multiset.count_cons, pow_add, Finset.prod_mul_distrib, ih hm', Multiset.map_cons,
      Multiset.prod_cons, dite_eq_left ha0]
    have hsingle :
        ∏ k ∈ (Finset.Icc 1 n).attach,
          (f k.val (Finset.mem_Icc.mp k.property).1) ^ (if k.val = a then 1 else 0) = f a ha0 := by
      rw [Finset.prod_eq_single ⟨a, ha⟩]
      · simp
      · intro k _ hk
        have hne : k.val ≠ a := fun heq ↦ hk (Subtype.ext heq)
        simp [hne]
      · intro hnot
        exact (hnot (Finset.mem_attach _ _)).elim
    rw [hsingle, mul_comm]

private theorem sum_Icc_mul_count_eq {M : Type*} [AddCommMonoid M] (n : ℕ) (m : Multiset ℕ)
    (hm : ∀ k ∈ m, k ∈ Finset.Icc 1 n) (g : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 n, m.count k • g k = (m.map g).sum := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha : a ∈ Finset.Icc 1 n := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ k ∈ m, k ∈ Finset.Icc 1 n := fun k hk ↦ hm k (Multiset.mem_cons_of_mem hk)
    simp only [Multiset.count_cons, add_smul, Finset.sum_add_distrib, ih hm', Multiset.map_cons,
      Multiset.sum_cons]
    have hsingle : ∑ k ∈ Finset.Icc 1 n, (if k = a then 1 else 0) • g k = g a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hnot
        exact (hnot ha).elim
    rw [hsingle, add_comm]

/-- The exponent vector $k \mapsto j_k(\sigma)$ of a permutation $\sigma$, sending each positive
integer $k$ to the number of $k$-cycles of $\sigma$ (with fixed points counted as $1$-cycles). -/
noncomputable def cycleExponents {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    ℕ+ →₀ ℕ :=
  Finsupp.onFinset
    ((Finset.Icc 1 (Fintype.card α)).attach.image fun k ↦
      Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1)
    (fun k ↦ σ.partition.parts.count (k : ℕ))
    (fun k hk ↦ by
      by_contra hnot
      have hnotin : (k : ℕ) ∉ σ.partition.parts := fun hmem ↦
        hnot (Finset.mem_image.mpr ⟨⟨k, mem_Icc_of_mem_parts_partition σ hmem⟩,
          Finset.mem_attach _ _, PNat.coe_inj.mp rfl⟩)
      exact hk (Multiset.count_eq_zero_of_notMem hnotin))

/-- Definitional unfolding of `Equiv.Perm.cycleExponents`. -/
theorem cycleExponents_def {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    cycleExponents σ =
      Finsupp.onFinset
        ((Finset.Icc 1 (Fintype.card α)).attach.image fun k ↦
          Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1)
        (fun k ↦ σ.partition.parts.count (k : ℕ))
        (fun k hk ↦ by
          by_contra hnot
          have hnotin : (k : ℕ) ∉ σ.partition.parts := fun hmem ↦
            hnot (Finset.mem_image.mpr ⟨⟨k, mem_Icc_of_mem_parts_partition σ hmem⟩,
              Finset.mem_attach _ _, PNat.coe_inj.mp rfl⟩)
          exact hk (Multiset.count_eq_zero_of_notMem hnotin)) := by rfl

/-- At each positive integer $k$, `cycleExponents σ k` is the multiplicity of $k$ in
`σ.partition.parts`. -/
@[simp]
theorem cycleExponents_apply {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (k : ℕ+) :
    cycleExponents σ k = σ.partition.parts.count (k : ℕ) := by rfl

/-- Conjugate permutations have equal cycle exponent vectors. -/
@[simp]
theorem cycleExponents_conj {α : Type*} [Fintype α] [DecidableEq α] (g σ : Perm α) :
    cycleExponents (g * σ * g⁻¹) = cycleExponents σ := by
  ext k
  simp [parts_partition_conj]

/-- Inverting a permutation does not change its cycle exponent vector. -/
@[simp]
theorem cycleExponents_inv {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    cycleExponents σ⁻¹ = cycleExponents σ := by
  ext k
  simp [parts_partition_inv]

/-- Relabelling the underlying finite type does not change `cycleExponents`. -/
@[simp]
theorem cycleExponents_permCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (σ : Perm α) :
    cycleExponents (e.permCongr σ) = cycleExponents σ := by
  ext k
  simp [parts_partition_permCongr]

/-- The cycle exponents of the identity permutation are concentrated at $k = 1$ with value
$|\alpha|$. -/
@[simp]
theorem cycleExponents_one {α : Type*} [Fintype α] [DecidableEq α] :
    cycleExponents (1 : Perm α) = Finsupp.single 1 (Fintype.card α) := by
  classical
  ext k
  rw [cycleExponents_apply, parts_partition_one, Multiset.count_replicate, Finsupp.single_apply]
  by_cases hk : k = 1
  · subst hk
    simp
  · have hne : (1 : ℕ) ≠ (k : ℕ) := fun h ↦ hk (PNat.coe_inj.mp h.symm)
    simp [hk, hne]

/-- On an empty finite type, `cycleExponents` is zero. -/
@[simp]
theorem cycleExponents_of_isEmpty {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    (σ : Perm α) : cycleExponents σ = 0 := by
  ext k
  simp [parts_partition_of_isEmpty]

/-- Two permutations on a finite type have the same `cycleExponents` if and only if they are
conjugate. -/
theorem cycleExponents_eq_iff_isConj {α : Type*} [Fintype α] [DecidableEq α] {σ τ : Perm α} :
    cycleExponents σ = cycleExponents τ ↔ IsConj σ τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hparts : σ.partition.parts = τ.partition.parts := by
      rw [Multiset.ext]
      intro k
      rcases eq_or_ne k 0 with rfl | hk
      · rw [Multiset.count_eq_zero_of_notMem fun h0 ↦ (σ.partition.parts_pos h0).false,
          Multiset.count_eq_zero_of_notMem fun h0 ↦ (τ.partition.parts_pos h0).false]
      · exact congrFun (congrArg DFunLike.coe h) (Nat.toPNat k (Nat.pos_of_ne_zero hk))
    exact partition_eq_of_isConj.mpr (Nat.Partition.ext hparts)
  · obtain ⟨g, rfl⟩ := isConj_iff.mp h
    exact (cycleExponents_conj g σ).symm

private theorem sum_cycleExponents_eq {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α)
    (g : ℕ → ℕ) :
    (cycleExponents σ).sum (fun k c ↦ c * g k) = (σ.partition.parts.map g).sum := by
  classical
  let f : ↥(Finset.Icc 1 (Fintype.card α)) → ℕ+ :=
    fun k ↦ Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1
  have hsub : (cycleExponents σ).support ⊆ (Finset.Icc 1 (Fintype.card α)).attach.image f := by
    intro k hk
    rw [Finsupp.mem_support_iff, cycleExponents_apply] at hk
    have hmem : (k : ℕ) ∈ σ.partition.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hk)
    exact Finset.mem_image.mpr
      ⟨⟨k, mem_Icc_of_mem_parts_partition σ hmem⟩, Finset.mem_attach _ _, PNat.coe_inj.mp rfl⟩
  rw [Finsupp.sum_of_support_subset (cycleExponents σ) hsub (fun k c ↦ c * g (k : ℕ))
    (fun _ _ ↦ zero_mul _)]
  have hinj : ∀ x ∈ (Finset.Icc 1 (Fintype.card α)).attach,
      ∀ y ∈ (Finset.Icc 1 (Fintype.card α)).attach, f x = f y → x = y :=
    fun _ _ _ _ hxy ↦ Subtype.ext (congrArg PNat.val hxy)
  rw [Finset.sum_image hinj]
  change ∑ k ∈ (Finset.Icc 1 (Fintype.card α)).attach,
      σ.partition.parts.count k.val * g k.val = (σ.partition.parts.map g).sum
  rw [Finset.sum_attach (Finset.Icc 1 (Fintype.card α)) fun k ↦ σ.partition.parts.count k * g k]
  simpa [smul_eq_mul] using
    sum_Icc_mul_count_eq (Fintype.card α) σ.partition.parts
      (fun _ hk ↦ mem_Icc_of_mem_parts_partition σ hk) g

/-- The cycle exponents satisfy $\sum_{k \ge 1} k \, j_k(\sigma) = |\alpha|$. -/
theorem sum_cycleExponents {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    (cycleExponents σ).sum (fun k c ↦ (k : ℕ) * c) = Fintype.card α := by
  simpa [mul_comm, σ.partition.parts_sum] using sum_cycleExponents_eq σ id

/-- The sum of the cycle exponents $\sum_{k \ge 1} j_k(\sigma)$ equals the total number of
cycles (including fixed points) of $\sigma$. -/
theorem sum_const_cycleExponents {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    (cycleExponents σ).sum (fun _ c ↦ c) = σ.partition.parts.card := by
  simpa using sum_cycleExponents_eq σ (fun _ ↦ 1)

/-- The cycle-length weighted exponent identity
$\sum_{k=1}^{|\alpha|} k \, j_k(\sigma) = |\alpha|$. -/
theorem sum_Icc_mul_count_parts_partition {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card α), k * σ.partition.parts.count k = Fintype.card α := by
  simpa [smul_eq_mul, mul_comm, σ.partition.parts_sum] using
    sum_Icc_mul_count_eq (Fintype.card α) σ.partition.parts
      (fun _ hk ↦ mem_Icc_of_mem_parts_partition σ hk) id

/-- The cycle monomial $\prod_{k=1}^{|\alpha|} y_k^{j_k(\sigma)}$ in `MvPolynomial ℕ+ R`
associated with a permutation $\sigma$ of a finite type $\alpha$, where $j_k(\sigma)$ is the
number of $k$-cycles of $\sigma$ (with fixed points counted as $1$-cycles). -/
noncomputable def cycleMonomial (R : Type*) [CommSemiring R] {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Perm α) : MvPolynomial ℕ+ R :=
  ∏ k ∈ (Finset.Icc 1 (Fintype.card α)).attach,
    (MvPolynomial.X (Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1) : MvPolynomial ℕ+ R) ^
      (σ.partition.parts.count k.val)

/-- Definitional unfolding of `Equiv.Perm.cycleMonomial`. -/
theorem cycleMonomial_def (R : Type*) [CommSemiring R] {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) :
    cycleMonomial R σ =
      ∏ k ∈ (Finset.Icc 1 (Fintype.card α)).attach,
        (MvPolynomial.X (Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1) : MvPolynomial ℕ+ R) ^
          (σ.partition.parts.count k.val) := by rfl

/-- `cycleMonomial` is independent of the choice of `DecidableEq α` instance. -/
theorem cycleMonomial_congr_decidableEq (R : Type*) [CommSemiring R] {α : Type*} [Fintype α]
    (d₁ d₂ : DecidableEq α) (σ : Perm α) :
    @cycleMonomial R _ α _ d₁ σ = @cycleMonomial R _ α _ d₂ σ :=
  congrArg (fun d ↦ @cycleMonomial R _ α _ d σ) (Subsingleton.elim d₁ d₂)

/-- `cycleMonomial` written as a single multivariate monomial with exponent vector
`cycleExponents σ`. -/
theorem cycleMonomial_eq_monomial (R : Type*) [CommSemiring R] {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Perm α) :
    cycleMonomial R σ = MvPolynomial.monomial (cycleExponents σ) (1 : R) := by
  classical
  let f : ↥(Finset.Icc 1 (Fintype.card α)) → ℕ+ :=
    fun k ↦ Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1
  let g : ℕ+ → MvPolynomial ℕ+ R :=
    fun k ↦ (MvPolynomial.X k : MvPolynomial ℕ+ R) ^ (σ.partition.parts.count (k : ℕ))
  have hinj : ∀ x ∈ (Finset.Icc 1 (Fintype.card α)).attach,
      ∀ y ∈ (Finset.Icc 1 (Fintype.card α)).attach, f x = f y → x = y :=
    fun _ _ _ _ hxy ↦ Subtype.ext (congrArg PNat.val hxy)
  have hprod :
      ∏ k ∈ (Finset.Icc 1 (Fintype.card α)).attach,
          (MvPolynomial.X (f k) : MvPolynomial ℕ+ R) ^ (σ.partition.parts.count (f k : ℕ)) =
        ∏ k ∈ (Finset.Icc 1 (Fintype.card α)).attach.image f, g k :=
    (Finset.prod_image (f := g) hinj).symm
  rw [cycleMonomial_def]
  change ∏ k ∈ (Finset.Icc 1 (Fintype.card α)).attach,
      (MvPolynomial.X (f k) : MvPolynomial ℕ+ R) ^ (σ.partition.parts.count (f k : ℕ)) = _
  rw [hprod, MvPolynomial.prod_X_pow (fun k : ℕ+ ↦ σ.partition.parts.count (k : ℕ))]
  refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : R)) ?_
  ext k
  rw [Finsupp.indicator_apply, cycleExponents_apply]
  split_ifs with hk
  · rfl
  · symm
    exact Multiset.count_eq_zero_of_notMem fun hmem ↦ hk <|
      Finset.mem_image.mpr ⟨⟨k, mem_Icc_of_mem_parts_partition σ hmem⟩, Finset.mem_attach _ _,
        PNat.coe_inj.mp rfl⟩

/-- The coefficient of a monomial exponent `d` in `cycleMonomial R σ` is `1` when
`d = cycleExponents σ` and `0` otherwise. -/
@[simp]
theorem coeff_cycleMonomial (R : Type*) [CommSemiring R] {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (d : ℕ+ →₀ ℕ) :
    (cycleMonomial R σ).coeff d = if d = cycleExponents σ then 1 else 0 := by
  classical
  rw [cycleMonomial_eq_monomial, MvPolynomial.coeff_monomial]

/-- Two permutations on a finite type have the same `cycleMonomial` over any nontrivial
commutative semiring if and only if they are conjugate. -/
theorem cycleMonomial_eq_iff_isConj (R : Type*) [CommSemiring R] [Nontrivial R] {α : Type*}
    [Fintype α] [DecidableEq α] {σ τ : Perm α} :
    cycleMonomial R σ = cycleMonomial R τ ↔ IsConj σ τ := by
  rw [cycleMonomial_eq_monomial, cycleMonomial_eq_monomial,
    MvPolynomial.monomial_left_inj one_ne_zero, cycleExponents_eq_iff_isConj]

/-- `cycleMonomial` expressed as the product over the multiset `σ.partition.parts`. -/
theorem cycleMonomial_eq_prod_parts (R : Type*) [CommSemiring R] {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Perm α) :
    cycleMonomial R σ =
      (σ.partition.parts.map fun k ↦
        if hk : 0 < k then (MvPolynomial.X (Nat.toPNat k hk) : MvPolynomial ℕ+ R) else 1).prod := by
  rw [cycleMonomial_def]
  exact prod_attach_Icc_pow_count (Fintype.card α) σ.partition.parts
    (fun _ hk ↦ mem_Icc_of_mem_parts_partition σ hk)
    (fun k hk ↦ (MvPolynomial.X (Nat.toPNat k hk) : MvPolynomial ℕ+ R))

/-- `cycleMonomial` expressed as a product over any finset of positive integers containing all
cycle lengths of `σ`. -/
theorem cycleMonomial_eq_prod_finset_of_subset (R : Type*) [CommSemiring R] {α : Type*}
    [Fintype α] [DecidableEq α] (σ : Perm α) {s : Finset ℕ+}
    (hs : ∀ k ∈ σ.partition.parts, ∀ hk : 0 < k, Nat.toPNat k hk ∈ s) :
    cycleMonomial R σ =
      ∏ k ∈ s, (MvPolynomial.X k : MvPolynomial ℕ+ R) ^ (σ.partition.parts.count (k : ℕ)) := by
  classical
  rw [cycleMonomial_eq_monomial, MvPolynomial.prod_X_pow]
  refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : R)) ?_
  ext k
  rw [Finsupp.indicator_apply, cycleExponents_apply]
  split_ifs with hk
  · rfl
  · exact Multiset.count_eq_zero_of_notMem fun hmem ↦ hk (hs k hmem k.property)

/-- `cycleMonomial` expressed as a product over the underlying finset of distinct parts of
`σ.partition.parts`. -/
theorem cycleMonomial_eq_prod_toFinset (R : Type*) [CommSemiring R] {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Perm α) :
    cycleMonomial R σ =
      ∏ k ∈ σ.partition.parts.toFinset,
        if hk : 0 < k then (MvPolynomial.X (Nat.toPNat k hk) : MvPolynomial ℕ+ R) ^
          (σ.partition.parts.count k) else 1 := by
  let f : ↥σ.partition.parts.toFinset → ℕ+ :=
    fun k ↦ Nat.toPNat k.val (σ.partition.parts_pos (Multiset.mem_toFinset.mp k.property))
  rw [cycleMonomial_eq_prod_finset_of_subset R σ (s := σ.partition.parts.toFinset.attach.image f)
    fun k hk _ ↦ Finset.mem_image.mpr
      ⟨⟨k, Multiset.mem_toFinset.mpr hk⟩, Finset.mem_attach _ _, PNat.coe_inj.mp rfl⟩]
  have hinj : ∀ x ∈ σ.partition.parts.toFinset.attach,
      ∀ y ∈ σ.partition.parts.toFinset.attach, f x = f y → x = y :=
    fun _ _ _ _ hxy ↦ Subtype.ext (congrArg PNat.val hxy)
  rw [Finset.prod_image hinj]
  rw [← Finset.prod_attach σ.partition.parts.toFinset
    (fun k ↦ if hk : 0 < k then (MvPolynomial.X (Nat.toPNat k hk) : MvPolynomial ℕ+ R) ^
      (σ.partition.parts.count k) else 1)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [dite_eq_left (σ.partition.parts_pos (Multiset.mem_toFinset.mp k.property))]
  rfl

/-- Evaluating `cycleMonomial R σ` at `x : ℕ+ → R`. -/
@[simp]
theorem eval_cycleMonomial {R : Type*} [CommSemiring R] {α : Type*} [Fintype α] [DecidableEq α]
    (x : ℕ+ → R) (σ : Perm α) :
    MvPolynomial.eval x (cycleMonomial R σ) =
      ∏ k ∈ (Finset.Icc 1 (Fintype.card α)).attach,
        x (Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1) ^ (σ.partition.parts.count k.val)
          := by
  simp [cycleMonomial_def, MvPolynomial.eval_pow]

/-- Evaluating `cycleMonomial R σ` at `x : ℕ+ → R` written as a product over
`Finset.Icc 1 (Fintype.card α)`. -/
theorem eval_cycleMonomial_eq_prod_Icc {R : Type*} [CommSemiring R] {α : Type*} [Fintype α]
    [DecidableEq α] (x : ℕ+ → R) (σ : Perm α) :
    MvPolynomial.eval x (cycleMonomial R σ) =
      ∏ k ∈ Finset.Icc 1 (Fintype.card α),
        if hk : 0 < k then x (Nat.toPNat k hk) ^ (σ.partition.parts.count k) else 1 := by
  rw [eval_cycleMonomial, ← Finset.prod_attach (Finset.Icc 1 (Fintype.card α))
    (fun k ↦ if hk : 0 < k then x (Nat.toPNat k hk) ^ (σ.partition.parts.count k) else 1)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk0 : 0 < k.val := (Finset.mem_Icc.mp k.property).1
  rw [dite_eq_left hk0]

/-- Evaluating `cycleMonomial R σ` at `x : ℕ+ → R` as the product over `σ.partition.parts`. -/
theorem eval_cycleMonomial_eq_prod_parts {R : Type*} [CommSemiring R] {α : Type*} [Fintype α]
    [DecidableEq α] (x : ℕ+ → R) (σ : Perm α) :
    MvPolynomial.eval x (cycleMonomial R σ) =
      (σ.partition.parts.map fun k ↦ if hk : 0 < k then x (Nat.toPNat k hk) else 1).prod := by
  rw [cycleMonomial_eq_prod_parts, map_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ ?_)
  dsimp [Function.comp_def]
  split_ifs <;> simp

/-- `MvPolynomial.eval₂` applied to `cycleMonomial R σ`. -/
theorem eval₂_cycleMonomial {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (x : ℕ+ → S) {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    MvPolynomial.eval₂ f x (cycleMonomial R σ) =
      ∏ k ∈ (Finset.Icc 1 (Fintype.card α)).attach,
        x (Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1) ^ (σ.partition.parts.count k.val)
          := by
  simp [cycleMonomial_def]

/-- `MvPolynomial.aeval` applied to `cycleMonomial R σ`. -/
theorem aeval_cycleMonomial {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (x : ℕ+ → S) {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    MvPolynomial.aeval x (cycleMonomial R σ) =
      ∏ k ∈ (Finset.Icc 1 (Fintype.card α)).attach,
        x (Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1) ^ (σ.partition.parts.count k.val) :=
  eval₂_cycleMonomial (algebraMap R S) x σ

/-- Evaluating `cycleMonomial R σ` at a constant sequence `fun _ ↦ x` yields $x^{c(\sigma)}$,
where $c(\sigma)$ is the number of cycles (including fixed points) of $\sigma$. -/
theorem eval_const_cycleMonomial {R : Type*} [CommSemiring R] {α : Type*} [Fintype α]
    [DecidableEq α] (x : R) (σ : Perm α) :
    MvPolynomial.eval (fun _ ↦ x) (cycleMonomial R σ) = x ^ σ.partition.parts.card := by
  rw [eval_cycleMonomial_eq_prod_parts]
  have hmap :
      (σ.partition.parts.map fun k ↦ if hk : 0 < k then x else 1) =
        σ.partition.parts.map (fun _ ↦ x) :=
    Multiset.map_congr rfl fun k hk ↦ dite_eq_left (σ.partition.parts_pos hk)
  rw [hmap, Multiset.map_const', Multiset.prod_replicate]

/-- Evaluating `cycleMonomial R σ` at `fun _ ↦ 1` yields `1`. -/
theorem eval_one_cycleMonomial {R : Type*} [CommSemiring R] {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Perm α) :
    MvPolynomial.eval (fun _ ↦ (1 : R)) (cycleMonomial R σ) = 1 := by
  rw [eval_const_cycleMonomial, one_pow]

/-- Over a nontrivial commutative semiring, the total degree of `cycleMonomial R σ` equals the
number of cycles (including fixed points) of `σ`. -/
theorem totalDegree_cycleMonomial (R : Type*) [CommSemiring R] [Nontrivial R] {α : Type*}
    [Fintype α] [DecidableEq α] (σ : Perm α) :
    MvPolynomial.totalDegree (cycleMonomial R σ) = σ.partition.parts.card := by
  rw [cycleMonomial_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
    sum_const_cycleExponents]

/-- Base change along a ring homomorphism preserves `cycleMonomial`. -/
@[simp]
theorem cycleMonomial_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    MvPolynomial.map f (cycleMonomial R σ) = cycleMonomial S σ := by
  simp [cycleMonomial_def, map_prod]

/-- Permutations with equal partition parts have equal cycle monomials, even on distinct finite
types. -/
theorem cycleMonomial_eq_of_parts_eq (R : Type*) [CommSemiring R] {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {σ : Perm α} {τ : Perm β}
    (h : σ.partition.parts = τ.partition.parts) :
    cycleMonomial R σ = cycleMonomial R τ := by
  rw [cycleMonomial_eq_prod_parts, cycleMonomial_eq_prod_parts, h]

/-- Conjugating a permutation does not change its cycle monomial. -/
@[simp]
theorem cycleMonomial_conj (R : Type*) [CommSemiring R] {α : Type*} [Fintype α] [DecidableEq α]
    (g σ : Perm α) :
    cycleMonomial R (g * σ * g⁻¹) = cycleMonomial R σ :=
  cycleMonomial_eq_of_parts_eq R (parts_partition_conj g σ)

/-- Inverting a permutation does not change its cycle monomial. -/
@[simp]
theorem cycleMonomial_inv (R : Type*) [CommSemiring R] {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) :
    cycleMonomial R σ⁻¹ = cycleMonomial R σ :=
  cycleMonomial_eq_of_parts_eq R (parts_partition_inv σ)

/-- Relabelling the underlying finite type does not change a permutation's cycle monomial. -/
@[simp]
theorem cycleMonomial_permCongr (R : Type*) [CommSemiring R] {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Perm α) :
    cycleMonomial R (e.permCongr σ) = cycleMonomial R σ :=
  cycleMonomial_eq_of_parts_eq R (parts_partition_permCongr e σ)

/-- The cycle monomial of the identity permutation on $\alpha$ is $y_1^{|\alpha|}$. -/
@[simp]
theorem cycleMonomial_one (R : Type*) [CommSemiring R] {α : Type*} [Fintype α] [DecidableEq α] :
    cycleMonomial R (1 : Perm α) = (MvPolynomial.X 1 : MvPolynomial ℕ+ R) ^ Fintype.card α := by
  rw [cycleMonomial_eq_prod_parts, parts_partition_one]
  simp only [Multiset.map_replicate, Nat.zero_lt_one, ↓reduceDIte, Multiset.prod_replicate]
  rfl

/-- On an empty finite type, every cycle monomial is `1`. -/
@[simp]
theorem cycleMonomial_of_isEmpty (R : Type*) [CommSemiring R] {α : Type*} [Fintype α]
    [DecidableEq α] [IsEmpty α] (σ : Perm α) :
    cycleMonomial R σ = 1 := by
  rw [cycleMonomial_eq_prod_parts, parts_partition_of_isEmpty, Multiset.map_zero,
    Multiset.prod_zero]

/-- The cycle monomial of a cycle `σ` moving $k$ points is
$y_k \, y_1^{|\alpha| - k}$. -/
theorem cycleMonomial_of_isCycle (R : Type*) [CommSemiring R] {α : Type*} [Fintype α]
    [DecidableEq α] {σ : Perm α} (hσ : σ.IsCycle) :
    cycleMonomial R σ =
      (MvPolynomial.X (Nat.toPNat σ.supportFinset.card
          (Nat.lt_of_lt_of_le Nat.zero_lt_two (IsCycle.two_le_card_supportFinset hσ))) :
          MvPolynomial ℕ+ R) *
        (MvPolynomial.X 1 : MvPolynomial ℕ+ R) ^ (Fintype.card α - σ.supportFinset.card) := by
  have hpos : 0 < σ.supportFinset.card :=
    Nat.lt_of_lt_of_le Nat.zero_lt_two (IsCycle.two_le_card_supportFinset hσ)
  rw [cycleMonomial_eq_prod_parts, parts_partition_of_isCycle hσ, Multiset.map_cons,
    Multiset.prod_cons, dite_eq_left hpos]
  simp only [Multiset.map_replicate, Nat.zero_lt_one, ↓reduceDIte, Multiset.prod_replicate]
  rfl

/-- The cycle monomial of a transposition is $y_2 \, y_1^{|\alpha| - 2}$. -/
theorem cycleMonomial_swap (R : Type*) [CommSemiring R] {α : Type*} [Fintype α] [DecidableEq α]
    {x y : α} (hxy : x ≠ y) :
    cycleMonomial R (Equiv.swap x y) =
      (MvPolynomial.X 2 : MvPolynomial ℕ+ R) *
        (MvPolynomial.X 1 : MvPolynomial ℕ+ R) ^ (Fintype.card α - 2) := by
  rw [cycleMonomial_of_isCycle R (isCycle_swap hxy)]
  simp only [card_supportFinset_swap hxy]
  rfl

end CycleMonomial

end Equiv.Perm

namespace MulAction

section CycleIndex

/-- The unnormalized cycle index $\widetilde{Z}(G, \alpha) = \sum_{g \in G} M_{\pi_g}(y)$ of a
finite group $G$ acting on a finite type $\alpha$, in $\mathbb{N}[y_1, y_2, \dots]$. -/
noncomputable def unnormalizedCycleIndex (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] : MvPolynomial ℕ+ ℕ :=
  let _ := Classical.decEq α
  ∑ g : G, Equiv.Perm.cycleMonomial ℕ (toPerm g : Equiv.Perm α)

/-- Definitional unfolding of `MulAction.unnormalizedCycleIndex` using any `DecidableEq α`
instance. -/
theorem unnormalizedCycleIndex_def (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] :
    unnormalizedCycleIndex G α =
      ∑ g : G, Equiv.Perm.cycleMonomial ℕ (toPerm g : Equiv.Perm α) := by
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact Equiv.Perm.cycleMonomial_congr_decidableEq ℕ _ _ (toPerm g)

/-- The normalized cycle index
$Z(G, \alpha) = \frac{1}{|G|} \sum_{g \in G} M_{\pi_g}(y) \in \mathbb{Q}[y_1, y_2, \dots]$
of a finite group $G$ acting on a finite type $\alpha$. -/
noncomputable def cycleIndex (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] : MvPolynomial ℕ+ ℚ :=
  MvPolynomial.C (Fintype.card G : ℚ)⁻¹ *
    MvPolynomial.map (Nat.castRingHom ℚ) (unnormalizedCycleIndex G α)

/-- Definitional unfolding of `MulAction.cycleIndex`. -/
theorem cycleIndex_def (G α : Type*) [Group G] [MulAction G α] [Fintype G] [Fintype α] :
    cycleIndex G α =
      MvPolynomial.C (Fintype.card G : ℚ)⁻¹ *
        MvPolynomial.map (Nat.castRingHom ℚ) (unnormalizedCycleIndex G α) := by rfl

/-- `cycleIndex G α` written via scalar multiplication by `(|G| : ℚ)⁻¹`. -/
theorem cycleIndex_eq_smul (G α : Type*) [Group G] [MulAction G α] [Fintype G] [Fintype α] :
    cycleIndex G α =
      (Fintype.card G : ℚ)⁻¹ •
        MvPolynomial.map (Nat.castRingHom ℚ) (unnormalizedCycleIndex G α) := by
  rw [cycleIndex_def, MvPolynomial.smul_eq_C_mul]

/-- `cycleIndex G α` expressed directly as `(|G| : ℚ)⁻¹` times the sum of cycle monomials over
`ℚ`. -/
theorem cycleIndex_eq_inv_card_smul_sum (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] :
    cycleIndex G α =
      (Fintype.card G : ℚ)⁻¹ •
        ∑ g : G, Equiv.Perm.cycleMonomial ℚ (toPerm g : Equiv.Perm α) := by
  rw [cycleIndex_eq_smul, unnormalizedCycleIndex_def, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
  exact Equiv.Perm.cycleMonomial_map (Nat.castRingHom ℚ) (toPerm g : Equiv.Perm α)

/-- Clearing the group-order denominator in `cycleIndex G α` recovers the rational image of
`unnormalizedCycleIndex G α`. -/
theorem card_mul_cycleIndex_eq_map_unnormalizedCycleIndex (G α : Type*) [Group G]
    [MulAction G α] [Fintype G] [Fintype α] :
    MvPolynomial.C (Fintype.card G : ℚ) * cycleIndex G α =
      MvPolynomial.map (Nat.castRingHom ℚ) (unnormalizedCycleIndex G α) := by
  have hne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cycleIndex_def, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hne,
    MvPolynomial.C_1, one_mul]

/-- Scalar-multiplication form of `card_mul_cycleIndex_eq_map_unnormalizedCycleIndex`. -/
theorem card_smul_cycleIndex_eq_map_unnormalizedCycleIndex (G α : Type*) [Group G]
    [MulAction G α] [Fintype G] [Fintype α] :
    (Fintype.card G : ℚ) • cycleIndex G α =
      MvPolynomial.map (Nat.castRingHom ℚ) (unnormalizedCycleIndex G α) := by
  rw [MvPolynomial.smul_eq_C_mul, card_mul_cycleIndex_eq_map_unnormalizedCycleIndex]

/-- Evaluating `unnormalizedCycleIndex G α` at `x : ℕ+ → ℕ`. -/
@[simp]
theorem eval_unnormalizedCycleIndex (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] (x : ℕ+ → ℕ) :
    MvPolynomial.eval x (unnormalizedCycleIndex G α) =
      ∑ g : G, MvPolynomial.eval x (Equiv.Perm.cycleMonomial ℕ (toPerm g : Equiv.Perm α)) := by
  rw [unnormalizedCycleIndex_def, MvPolynomial.eval_sum]

/-- Evaluating `cycleIndex G α` at `x : ℕ+ → ℚ`. -/
@[simp]
theorem eval_cycleIndex (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] (x : ℕ+ → ℚ) :
    MvPolynomial.eval x (cycleIndex G α) =
      (Fintype.card G : ℚ)⁻¹ *
        ∑ g : G, MvPolynomial.eval x (Equiv.Perm.cycleMonomial ℚ (toPerm g : Equiv.Perm α)) := by
  rw [cycleIndex_eq_inv_card_smul_sum, MvPolynomial.smul_eval, MvPolynomial.eval_sum]

/-- Evaluating `unnormalizedCycleIndex G α` at a constant sequence `fun _ ↦ x`. -/
theorem eval_const_unnormalizedCycleIndex (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] (x : ℕ) :
    MvPolynomial.eval (fun _ ↦ x) (unnormalizedCycleIndex G α) =
      ∑ g : G, x ^ (toPerm g : Equiv.Perm α).partition.parts.card := by
  rw [eval_unnormalizedCycleIndex]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact Equiv.Perm.eval_const_cycleMonomial x (toPerm g : Equiv.Perm α)

/-- Evaluating `cycleIndex G α` at a constant sequence `fun _ ↦ x`. -/
theorem eval_const_cycleIndex (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] (x : ℚ) :
    MvPolynomial.eval (fun _ ↦ x) (cycleIndex G α) =
      (Fintype.card G : ℚ)⁻¹ *
        ∑ g : G, x ^ (toPerm g : Equiv.Perm α).partition.parts.card := by
  rw [eval_cycleIndex]
  refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
  exact Equiv.Perm.eval_const_cycleMonomial x (toPerm g : Equiv.Perm α)

/-- Evaluating `unnormalizedCycleIndex G α` at all variables equal to `1` yields `|G|`. -/
@[simp]
theorem eval_one_unnormalizedCycleIndex (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] :
    MvPolynomial.eval (fun _ ↦ (1 : ℕ)) (unnormalizedCycleIndex G α) = Fintype.card G := by
  classical
  rw [eval_unnormalizedCycleIndex]
  simp

/-- Evaluating `cycleIndex G α` at all variables equal to `1` yields `1`. -/
@[simp]
theorem eval_one_cycleIndex (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] :
    MvPolynomial.eval (fun _ ↦ (1 : ℚ)) (cycleIndex G α) = 1 := by
  classical
  rw [eval_cycleIndex]
  simp

/-- On an empty carrier `α`, the unnormalized cycle index is the constant `|G|`. -/
@[simp]
theorem unnormalizedCycleIndex_of_isEmpty (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [IsEmpty α] :
    unnormalizedCycleIndex G α = MvPolynomial.C (Fintype.card G) := by
  classical
  rw [unnormalizedCycleIndex_def]
  simp

/-- On an empty carrier `α`, the cycle index is `1`. -/
@[simp]
theorem cycleIndex_of_isEmpty (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [IsEmpty α] :
    cycleIndex G α = 1 := by
  have hne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cycleIndex_def, unnormalizedCycleIndex_of_isEmpty, MvPolynomial.map_C,
    ← MvPolynomial.C_mul, show (Nat.castRingHom ℚ) (Fintype.card G) = (Fintype.card G : ℚ)
      from rfl, inv_mul_cancel₀ hne, MvPolynomial.C_1]

/-- For a subsingleton group `G` acting on `α`, the unnormalized cycle index is $y_1^{|\alpha|}$. -/
theorem unnormalizedCycleIndex_of_subsingleton (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [Subsingleton G] :
    unnormalizedCycleIndex G α = (MvPolynomial.X 1 : MvPolynomial ℕ+ ℕ) ^ Fintype.card α := by
  classical
  have huniv : (Finset.univ : Finset G) = {1} := by
    ext g
    simp [Subsingleton.elim g 1]
  rw [unnormalizedCycleIndex_def, huniv, Finset.sum_singleton, MulAction.toPerm_one,
    Equiv.Perm.cycleMonomial_one]

/-- For a subsingleton group `G` acting on `α`, the cycle index is $y_1^{|\alpha|}$. -/
theorem cycleIndex_of_subsingleton (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [Subsingleton G] :
    cycleIndex G α = (MvPolynomial.X 1 : MvPolynomial ℕ+ ℚ) ^ Fintype.card α := by
  have _ : Unique G := uniqueOfSubsingleton (1 : G)
  rw [cycleIndex_def, unnormalizedCycleIndex_of_subsingleton, Fintype.card_unique, Nat.cast_one,
    inv_one, MvPolynomial.C_1, one_mul, map_pow, MvPolynomial.map_X]

end CycleIndex

section CycleIndexSubst

/-- The Pólya polynomial substitution $\widetilde{Z}(G, \alpha; f(x)) =
\widetilde{Z}(G, \alpha)(f(x), f(x^2), \dots)$ obtained by substituting $f(x^k)$ for $y_k$ in the
unnormalized cycle index. -/
noncomputable def unnormalizedCycleIndexSubst (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] {R : Type*} [CommSemiring R] (f : Polynomial R) : Polynomial R :=
  MvPolynomial.eval₂ (Polynomial.C.comp (Nat.castRingHom R))
    (fun k : ℕ+ ↦ f.comp (Polynomial.X ^ (k : ℕ))) (unnormalizedCycleIndex G α)

/-- Definitional unfolding of `MulAction.unnormalizedCycleIndexSubst`. -/
theorem unnormalizedCycleIndexSubst_def (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] {R : Type*} [CommSemiring R] (f : Polynomial R) :
    unnormalizedCycleIndexSubst G α f =
      MvPolynomial.eval₂ (Polynomial.C.comp (Nat.castRingHom R))
        (fun k : ℕ+ ↦ f.comp (Polynomial.X ^ (k : ℕ))) (unnormalizedCycleIndex G α) := by rfl

/-- The Pólya polynomial substitution $Z(G, \alpha; f(x)) =
Z(G, \alpha)(f(x), f(x^2), \dots)$ obtained by substituting $f(x^k)$ for $y_k$ in the
normalized cycle index over any commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def cycleIndexSubst (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    Polynomial R :=
  MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℚ R))
    (fun k : ℕ+ ↦ f.comp (Polynomial.X ^ (k : ℕ))) (cycleIndex G α)

/-- Definitional unfolding of `MulAction.cycleIndexSubst`. -/
theorem cycleIndexSubst_def (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    cycleIndexSubst G α f =
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℚ R))
        (fun k : ℕ+ ↦ f.comp (Polynomial.X ^ (k : ℕ))) (cycleIndex G α) := by rfl

/-- Expressing `unnormalizedCycleIndexSubst` as a sum over $G$ of products over cycle lengths. -/
theorem unnormalizedCycleIndexSubst_eq_sum (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] {R : Type*} [CommSemiring R] (f : Polynomial R) :
    unnormalizedCycleIndexSubst G α f =
      ∑ g : G, ∏ k ∈ (Finset.Icc 1 (Fintype.card α)).attach,
        (f.comp (Polynomial.X ^ k.val)) ^ ((toPerm g : Equiv.Perm α).partition.parts.count k.val)
          := by
  rw [unnormalizedCycleIndexSubst_def, unnormalizedCycleIndex_def, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Equiv.Perm.eval₂_cycleMonomial]
  rfl

/-- Expressing `cycleIndexSubst` via `algebraMap ℚ R (|G|⁻¹)` times the unnormalized
substitution. -/
theorem cycleIndexSubst_eq_C_inv_mul_unnormalizedCycleIndexSubst (G α : Type*) [Group G]
    [MulAction G α] [Fintype G] [Fintype α] {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : Polynomial R) :
    cycleIndexSubst G α f =
      Polynomial.C (algebraMap ℚ R (Fintype.card G : ℚ)⁻¹) *
        unnormalizedCycleIndexSubst G α f := by
  rw [cycleIndexSubst_def, cycleIndex_def, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    RingHom.comp_apply, MvPolynomial.eval₂_map]
  have hcomp :
      (Polynomial.C.comp (algebraMap ℚ R)).comp (Nat.castRingHom ℚ) =
        Polynomial.C.comp (Nat.castRingHom R) := by
    ext
    simp
  rw [hcomp, ← unnormalizedCycleIndexSubst_def]

/-- Multiplying `cycleIndexSubst G α f` by `Polynomial.C (|G| : R)` clears the denominator to
yield `unnormalizedCycleIndexSubst G α f`. -/
theorem card_mul_cycleIndexSubst_eq_unnormalizedCycleIndexSubst (G α : Type*) [Group G]
    [MulAction G α] [Fintype G] [Fintype α] {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : Polynomial R) :
    Polynomial.C (Fintype.card G : R) * cycleIndexSubst G α f =
      unnormalizedCycleIndexSubst G α f := by
  have hne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cycleIndexSubst_eq_C_inv_mul_unnormalizedCycleIndexSubst, ← mul_assoc, ← Polynomial.C_mul]
  have hmul :
      (Fintype.card G : R) * algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hne, map_one]
  rw [hmul, Polynomial.C_1, one_mul]

/-- Scalar-multiplication form of `card_mul_cycleIndexSubst_eq_unnormalizedCycleIndexSubst` over
`R`. -/
theorem card_smul_cycleIndexSubst_eq_unnormalizedCycleIndexSubst (G α : Type*) [Group G]
    [MulAction G α] [Fintype G] [Fintype α] {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : Polynomial R) :
    (Fintype.card G : R) • cycleIndexSubst G α f = unnormalizedCycleIndexSubst G α f := by
  rw [Polynomial.smul_eq_C_mul, card_mul_cycleIndexSubst_eq_unnormalizedCycleIndexSubst]

/-- Scalar-multiplication form of `card_mul_cycleIndexSubst_eq_unnormalizedCycleIndexSubst` over
`ℚ`. -/
theorem ratCard_smul_cycleIndexSubst_eq_unnormalizedCycleIndexSubst (G α : Type*) [Group G]
    [MulAction G α] [Fintype G] [Fintype α] {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : Polynomial R) :
    (Fintype.card G : ℚ) • cycleIndexSubst G α f = unnormalizedCycleIndexSubst G α f := by
  rw [Algebra.smul_def, Polynomial.algebraMap_apply, map_natCast,
    card_mul_cycleIndexSubst_eq_unnormalizedCycleIndexSubst]

/-- Evaluating `unnormalizedCycleIndexSubst G α f` at `x : R` agrees with evaluating
`unnormalizedCycleIndex G α` at `k ↦ f.eval (x ^ (k : ℕ))`. -/
@[simp]
theorem eval_unnormalizedCycleIndexSubst (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] {R : Type*} [CommSemiring R] (f : Polynomial R) (x : R) :
    (unnormalizedCycleIndexSubst G α f).eval x =
      MvPolynomial.eval₂ (Nat.castRingHom R) (fun k : ℕ+ ↦ f.eval (x ^ (k : ℕ)))
        (unnormalizedCycleIndex G α) := by
  rw [unnormalizedCycleIndexSubst_def]
  change (Polynomial.evalRingHom x) _ = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp :
      (Polynomial.evalRingHom x).comp (Polynomial.C.comp (Nat.castRingHom R)) =
        Nat.castRingHom R := by
    ext
    simp
  rw [hcomp]
  refine congrArg (fun g ↦ MvPolynomial.eval₂ (Nat.castRingHom R) g (unnormalizedCycleIndex G α))
    ?_
  funext k
  simp [Polynomial.eval_comp, Polynomial.eval_pow]

/-- Evaluating `cycleIndexSubst G α f` at `x : R` equals `MvPolynomial.aeval` of `cycleIndex G α`
at `k ↦ f.eval (x ^ (k : ℕ))`. -/
@[simp]
theorem eval_cycleIndexSubst (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) (x : R) :
    (cycleIndexSubst G α f).eval x =
      MvPolynomial.aeval (fun k : ℕ+ ↦ f.eval (x ^ (k : ℕ))) (cycleIndex G α) := by
  rw [cycleIndexSubst_def, MvPolynomial.aeval_def]
  change (Polynomial.evalRingHom x) _ = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp :
      (Polynomial.evalRingHom x).comp (Polynomial.C.comp (algebraMap ℚ R)) = algebraMap ℚ R := by
    ext
    simp
  rw [hcomp]
  refine congrArg (fun g ↦ MvPolynomial.eval₂ (algebraMap ℚ R) g (cycleIndex G α)) ?_
  funext k
  simp [Polynomial.eval_comp, Polynomial.eval_pow]

/-- Evaluating `cycleIndexSubst G α f` at `x : R` in terms of `MvPolynomial.eval` of the mapped
cycle index `MvPolynomial.map (algebraMap ℚ R) (cycleIndex G α)`. -/
theorem eval_cycleIndexSubst_eq_eval_map (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) (x : R) :
    (cycleIndexSubst G α f).eval x =
      MvPolynomial.eval (fun k : ℕ+ ↦ f.eval (x ^ (k : ℕ)))
        (MvPolynomial.map (algebraMap ℚ R) (cycleIndex G α)) := by
  rw [eval_cycleIndexSubst, MvPolynomial.aeval_def, MvPolynomial.eval_map]

/-- Evaluating `cycleIndexSubst G α f` at `1 : R` equals evaluating the mapped cycle index at the
constant sequence `fun _ ↦ f.eval 1`. -/
theorem eval_one_cycleIndexSubst (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    (cycleIndexSubst G α f).eval 1 =
      MvPolynomial.eval (fun _ : ℕ+ ↦ f.eval 1)
        (MvPolynomial.map (algebraMap ℚ R) (cycleIndex G α)) := by
  rw [eval_cycleIndexSubst_eq_eval_map]
  simp [one_pow]

/-- Explicit finite-sum evaluation formula for `(cycleIndexSubst G α f).eval 1` as
`algebraMap ℚ R (|G|⁻¹)` times $\sum_{g \in G} f(1)^{c(g)}$. -/
theorem eval_one_cycleIndexSubst_eq_sum (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : Polynomial R) :
    (cycleIndexSubst G α f).eval 1 =
      algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ *
        ∑ g : G, (f.eval 1) ^ (toPerm g : Equiv.Perm α).partition.parts.card := by
  rw [eval_one_cycleIndexSubst, cycleIndex_def, map_mul, MvPolynomial.map_C,
    MvPolynomial.map_map, MvPolynomial.eval_mul, MvPolynomial.eval_C, unnormalizedCycleIndex_def,
    map_sum, MvPolynomial.eval_sum]
  refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
  rw [Equiv.Perm.cycleMonomial_map, Equiv.Perm.eval_const_cycleMonomial]

end CycleIndexSubst

section Equivariance

/-- An isomorphism of finite group actions $(e_G : G \simeq^* H, e_\alpha : \alpha \simeq \beta)$
satisfying $e_\alpha(g \cdot a) = e_G(g) \cdot e_\alpha(a)$ preserves the unnormalized cycle
index. -/
theorem unnormalizedCycleIndex_congr {G H α β : Type*} [Group G] [Group H]
    [MulAction G α] [MulAction H β] [Fintype G] [Fintype H] [Fintype α] [Fintype β]
    (eG : G ≃* H) (eα : α ≃ β) (h : ∀ g a, eα (g • a) = eG g • eα a) :
    unnormalizedCycleIndex H β = unnormalizedCycleIndex G α := by
  classical
  rw [unnormalizedCycleIndex_def, unnormalizedCycleIndex_def]
  symm
  refine Fintype.sum_equiv eG.toEquiv _ _ fun g ↦ ?_
  have hperm : (toPerm (eG g) : Equiv.Perm β) = eα.permCongr (toPerm g : Equiv.Perm α) := by
    ext b
    simp only [Equiv.permCongr_apply, toPerm_apply]
    rw [h g (eα.symm b), Equiv.apply_symm_apply]
  change Equiv.Perm.cycleMonomial ℕ (toPerm g : Equiv.Perm α) =
    Equiv.Perm.cycleMonomial ℕ (toPerm (eG g) : Equiv.Perm β)
  rw [hperm, Equiv.Perm.cycleMonomial_permCongr]

/-- An isomorphism of finite group actions preserves the normalized cycle index. -/
theorem cycleIndex_congr {G H α β : Type*} [Group G] [Group H]
    [MulAction G α] [MulAction H β] [Fintype G] [Fintype H] [Fintype α] [Fintype β]
    (eG : G ≃* H) (eα : α ≃ β) (h : ∀ g a, eα (g • a) = eG g • eα a) :
    cycleIndex H β = cycleIndex G α := by
  rw [cycleIndex_def, cycleIndex_def, unnormalizedCycleIndex_congr eG eα h,
    Fintype.card_congr eG.toEquiv]

/-- An isomorphism of finite group actions preserves the unnormalized Pólya polynomial
substitution. -/
theorem unnormalizedCycleIndexSubst_congr {G H α β : Type*} [Group G] [Group H]
    [MulAction G α] [MulAction H β] [Fintype G] [Fintype H] [Fintype α] [Fintype β]
    (eG : G ≃* H) (eα : α ≃ β) (h : ∀ g a, eα (g • a) = eG g • eα a)
    {R : Type*} [CommSemiring R] (f : Polynomial R) :
    unnormalizedCycleIndexSubst H β f = unnormalizedCycleIndexSubst G α f := by
  rw [unnormalizedCycleIndexSubst_def, unnormalizedCycleIndexSubst_def,
    unnormalizedCycleIndex_congr eG eα h]

/-- An isomorphism of finite group actions preserves the normalized Pólya polynomial
substitution. -/
theorem cycleIndexSubst_congr {G H α β : Type*} [Group G] [Group H]
    [MulAction G α] [MulAction H β] [Fintype G] [Fintype H] [Fintype α] [Fintype β]
    (eG : G ≃* H) (eα : α ≃ β) (h : ∀ g a, eα (g • a) = eG g • eα a)
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    cycleIndexSubst H β f = cycleIndexSubst G α f := by
  rw [cycleIndexSubst_def, cycleIndexSubst_def, cycleIndex_congr eG eα h]

/-- A bijective `G`-equivariant map `φ : α →[G] β` induces equal unnormalized cycle indices. -/
theorem unnormalizedCycleIndex_eq_of_bijective_mulActionHom {G α β : Type*} [Group G]
    [MulAction G α] [MulAction G β] [Fintype G] [Fintype α] [Fintype β]
    (φ : α →[G] β) (hφ : Function.Bijective φ) :
    unnormalizedCycleIndex G α = unnormalizedCycleIndex G β :=
  (unnormalizedCycleIndex_congr (MulEquiv.refl G) (Equiv.ofBijective φ hφ)
    fun g a ↦ map_smul φ g a).symm

/-- A bijective `G`-equivariant map `φ : α →[G] β` induces equal cycle indices. -/
theorem cycleIndex_eq_of_bijective_mulActionHom {G α β : Type*} [Group G]
    [MulAction G α] [MulAction G β] [Fintype G] [Fintype α] [Fintype β]
    (φ : α →[G] β) (hφ : Function.Bijective φ) :
    cycleIndex G α = cycleIndex G β :=
  (cycleIndex_congr (MulEquiv.refl G) (Equiv.ofBijective φ hφ)
    fun g a ↦ map_smul φ g a).symm

/-- A bijective `G`-equivariant map `φ : α →[G] β` induces equal Pólya polynomial
substitutions. -/
theorem cycleIndexSubst_eq_of_bijective_mulActionHom {G α β : Type*} [Group G]
    [MulAction G α] [MulAction G β] [Fintype G] [Fintype α] [Fintype β]
    (φ : α →[G] β) (hφ : Function.Bijective φ) {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : Polynomial R) :
    cycleIndexSubst G α f = cycleIndexSubst G β f :=
  (cycleIndexSubst_congr (MulEquiv.refl G) (Equiv.ofBijective φ hφ)
    (fun g a ↦ map_smul φ g a) f).symm

end Equivariance

section PowersetCard

/-- If `m + r = Fintype.card α`, the induced `G`-actions on `r`-subsets and `m`-subsets of `α`
have the same unnormalized cycle index. -/
theorem unnormalizedCycleIndex_powersetCard_eq_of_add_eq (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] {m r : ℕ} (hm : m + r = Fintype.card α) :
    unnormalizedCycleIndex G (Set.powersetCard α r) =
      unnormalizedCycleIndex G (Set.powersetCard α m) :=
  unnormalizedCycleIndex_eq_of_bijective_mulActionHom
    (Set.powersetCard.mulActionHom_compl G α hm)
    (Set.powersetCard.mulActionHom_compl_bijective G α hm)

/-- If `m + r = Fintype.card α`, the induced `G`-actions on `r`-subsets and `m`-subsets of `α`
have the same cycle index. -/
theorem cycleIndex_powersetCard_eq_of_add_eq (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] {m r : ℕ} (hm : m + r = Fintype.card α) :
    cycleIndex G (Set.powersetCard α r) = cycleIndex G (Set.powersetCard α m) :=
  cycleIndex_eq_of_bijective_mulActionHom
    (Set.powersetCard.mulActionHom_compl G α hm)
    (Set.powersetCard.mulActionHom_compl_bijective G α hm)

/-- If `m + r = Fintype.card α`, the induced `G`-actions on `r`-subsets and `m`-subsets of `α`
have the same Pólya polynomial substitution. -/
theorem cycleIndexSubst_powersetCard_eq_of_add_eq (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] {m r : ℕ} (hm : m + r = Fintype.card α)
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    cycleIndexSubst G (Set.powersetCard α r) f = cycleIndexSubst G (Set.powersetCard α m) f :=
  cycleIndexSubst_eq_of_bijective_mulActionHom
    (Set.powersetCard.mulActionHom_compl G α hm)
    (Set.powersetCard.mulActionHom_compl_bijective G α hm) f

/-- For `r ≤ Fintype.card α`, the unnormalized cycle index of `G` acting on `r`-subsets of `α`
equals that on `(Fintype.card α - r)`-subsets of `α`. -/
theorem unnormalizedCycleIndex_powersetCard_compl (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] {r : ℕ} (hr : r ≤ Fintype.card α) :
    unnormalizedCycleIndex G (Set.powersetCard α r) =
      unnormalizedCycleIndex G (Set.powersetCard α (Fintype.card α - r)) :=
  unnormalizedCycleIndex_powersetCard_eq_of_add_eq G α (Nat.sub_add_cancel hr)

/-- For `r ≤ Fintype.card α`, the cycle index of `G` acting on `r`-subsets of `α` equals that on
`(Fintype.card α - r)`-subsets of `α`. -/
theorem cycleIndex_powersetCard_compl (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] {r : ℕ} (hr : r ≤ Fintype.card α) :
    cycleIndex G (Set.powersetCard α r) =
      cycleIndex G (Set.powersetCard α (Fintype.card α - r)) :=
  cycleIndex_powersetCard_eq_of_add_eq G α (Nat.sub_add_cancel hr)

/-- For `r ≤ Fintype.card α`, the Pólya polynomial substitution of `G` acting on `r`-subsets of
`α` equals that on `(Fintype.card α - r)`-subsets of `α`. -/
theorem cycleIndexSubst_powersetCard_compl (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] {r : ℕ} (hr : r ≤ Fintype.card α)
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    cycleIndexSubst G (Set.powersetCard α r) f =
      cycleIndexSubst G (Set.powersetCard α (Fintype.card α - r)) f :=
  cycleIndexSubst_powersetCard_eq_of_add_eq G α (Nat.sub_add_cancel hr) f

/-- The cycle index of `G` acting on 1-element subsets of `α` equals `cycleIndex G α`. -/
theorem cycleIndex_powersetCard_one (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [DecidableEq α] :
    cycleIndex G (Set.powersetCard α 1) = cycleIndex G α :=
  (cycleIndex_eq_of_bijective_mulActionHom
    (Set.powersetCard.mulActionHom_singleton G α)
    (Set.powersetCard.mulActionHom_singleton_bijective G α)).symm

end PowersetCard

section Benchmarks

private theorem univ_perm_fin_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hmem : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rcases hmem (σ 0) with h0 | h0 <;> rcases hmem (σ 1) with h1 | h1
  · exact (h01 (h0.trans h1.symm)).elim
  · left
    ext x
    fin_cases x <;> simp [h0, h1]
  · right
    ext x
    fin_cases x <;> simp [h0, h1]
  · exact (h01 (h0.trans h1.symm)).elim

/-- The unnormalized cycle index of $\mathrm{Sym}(\mathrm{Fin}\,2)$ acting on
$\mathrm{Fin}\,2$ is $y_1^2 + y_2$. -/
theorem unnormalizedCycleIndex_perm_fin_two :
    unnormalizedCycleIndex (Equiv.Perm (Fin 2)) (Fin 2) =
      (MvPolynomial.X 1 : MvPolynomial ℕ+ ℕ) ^ 2 + MvPolynomial.X 2 := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h
    simp at h0
  rw [unnormalizedCycleIndex_def, univ_perm_fin_two, Finset.sum_pair hne]
  have hto1 : (toPerm (1 : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 2)) = 1 := rfl
  have hto2 : (toPerm (Equiv.swap (0 : Fin 2) 1) : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 := rfl
  rw [hto1, hto2, Equiv.Perm.cycleMonomial_one, Equiv.Perm.cycleMonomial_swap ℕ (by decide),
    Fintype.card_fin]
  simp

/-- The cycle index of $\mathrm{Sym}(\mathrm{Fin}\,2)$ acting on $\mathrm{Fin}\,2$ is
$\frac{1}{2}(y_1^2 + y_2)$. -/
theorem cycleIndex_perm_fin_two :
    cycleIndex (Equiv.Perm (Fin 2)) (Fin 2) =
      (1 / 2 : ℚ) • ((MvPolynomial.X 1 : MvPolynomial ℕ+ ℚ) ^ 2 + MvPolynomial.X 2) := by
  rw [cycleIndex_eq_smul, unnormalizedCycleIndex_perm_fin_two, Fintype.card_perm,
    Fintype.card_fin, Nat.factorial_two]
  simp

/-- Evaluating the Pólya substitution $Z(\mathrm{Sym}(\mathrm{Fin}\,2), \mathrm{Fin}\,2; 1 + x)$
at $x = 1$ yields `3` (the number of 2-colorings of two indistinguishable points). -/
theorem eval_one_cycleIndexSubst_perm_fin_two :
    (cycleIndexSubst (Equiv.Perm (Fin 2)) (Fin 2) (1 + Polynomial.X : Polynomial ℚ)).eval 1 =
      3 := by
  rw [eval_one_cycleIndexSubst, cycleIndex_perm_fin_two,
    show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, MvPolynomial.map_id, MvPolynomial.smul_eval,
    MvPolynomial.eval_add, MvPolynomial.eval_pow, MvPolynomial.eval_X, MvPolynomial.eval_X]
  norm_num

/-- The cycle index of $\mathrm{Sym}(\mathrm{Fin}\,3)$ acting on $1$-element subsets equals that
on $2$-element subsets. -/
theorem cycleIndex_perm_fin_three_powersetCard_one_eq_two :
    cycleIndex (Equiv.Perm (Fin 3)) (Set.powersetCard (Fin 3) 1) =
      cycleIndex (Equiv.Perm (Fin 3)) (Set.powersetCard (Fin 3) 2) :=
  cycleIndex_powersetCard_compl (Equiv.Perm (Fin 3)) (Fin 3) (by decide)

/-- Hypothesis sharpness for `cycleIndex_powersetCard_compl`: when $r > |\alpha|$
(here $\alpha = \mathrm{Fin}\,2$ and $r = 3$), `Set.powersetCard (Fin 2) 3` is empty while
`Set.powersetCard (Fin 2) (2 - 3) = Set.powersetCard (Fin 2) 0` is a singleton, so their cycle
indices differ (`1 ≠ X 1`). -/
theorem cycleIndex_perm_fin_two_powersetCard_three_ne :
    cycleIndex (Equiv.Perm (Fin 2)) (Set.powersetCard (Fin 2) 3) ≠
      cycleIndex (Equiv.Perm (Fin 2)) (Set.powersetCard (Fin 2) (Fintype.card (Fin 2) - 3)) := by
  have hempty : IsEmpty (Set.powersetCard (Fin 2) 3) := by
    refine ⟨fun ⟨s, hs⟩ ↦ ?_⟩
    rw [Set.powersetCard.mem_iff] at hs
    have hle : s.card ≤ Fintype.card (Fin 2) := s.card_le_univ
    rw [hs, Fintype.card_fin] at hle
    omega
  have hcard0 : Fintype.card (Set.powersetCard (Fin 2) (Fintype.card (Fin 2) - 3)) = 1 := by
    rw [Fintype.card_fin, show (2 - 3 : ℕ) = 0 from rfl, ← Nat.card_eq_fintype_card,
      Set.powersetCard.card, Nat.card_fin, Nat.choose_zero_right]
  have hsub : Subsingleton (Set.powersetCard (Fin 2) (Fintype.card (Fin 2) - 3)) :=
    Fintype.card_le_one_iff_subsingleton.mp hcard0.le
  have h0 :
      cycleIndex (Equiv.Perm (Fin 2)) (Set.powersetCard (Fin 2) (Fintype.card (Fin 2) - 3)) =
        MvPolynomial.X 1 := by
    classical
    rw [cycleIndex_eq_inv_card_smul_sum]
    have hterm :
        ∀ g : Equiv.Perm (Fin 2),
          Equiv.Perm.cycleMonomial ℚ
              (toPerm g : Equiv.Perm (Set.powersetCard (Fin 2) (Fintype.card (Fin 2) - 3))) =
            MvPolynomial.X 1 := by
      intro g
      have hperm1 :
          (toPerm g : Equiv.Perm (Set.powersetCard (Fin 2) (Fintype.card (Fin 2) - 3))) = 1 :=
        Subsingleton.elim _ _
      rw [hperm1, Equiv.Perm.cycleMonomial_one, hcard0, pow_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card (Equiv.Perm (Fin 2)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← MvPolynomial.C_eq_natCast, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
      ← MvPolynomial.C_mul, inv_mul_cancel₀ hne, MvPolynomial.C_1, one_mul]
  rw [cycleIndex_of_isEmpty, h0]
  intro heq
  have heval := congrArg (MvPolynomial.eval (fun _ : ℕ+ ↦ (0 : ℚ))) heq
  simp at heval

end Benchmarks

end MulAction
