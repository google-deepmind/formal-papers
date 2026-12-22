module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cyclic Permanents, Liu's Inclusion-Exclusion Identity, and Doubly Stochastic Principal Minors

Full-cycle permutations (`Equiv.Perm.IsSpanningCycle`), cyclic sums (`Matrix.cyclicSum`) and
Hamiltonian path sums (`Matrix.pathSum`), uniform bordering (`Matrix.borderUniform`), Liu's 1991
inclusion-exclusion identity, and the principal minor derivative identity for row-stochastic and
doubly stochastic matrices.

## Main declarations

* `Equiv.Perm.IsSpanningCycle`, `Equiv.Perm.isSpanningCycle_def`, `Equiv.Perm.isSpanningCycle_iff`,
  `Equiv.Perm.isSpanningCycle_inv_iff`, `Equiv.Perm.isSpanningCycle_conj_iff`,
  `Equiv.Perm.isSpanningCycle_permCongr_iff`, `Equiv.Perm.isSpanningCycle_of_subsingleton`,
  `Equiv.Perm.isSpanningCycle_iff_isCycle_and_support_eq_univ`, `Equiv.Perm.card_isSpanningCycle`.
* `Equiv.Perm.invariantFinsetEquivOrbitFinset`,
  `Equiv.Perm.sign_eq_neg_one_pow_card_sub_card_orbits`,
  `Equiv.Perm.sign_subtypePerm_eq_neg_one_pow_card_sub`.
* `Matrix.cyclicSum`, `Matrix.pathSum`, `Matrix.borderUniform`,
  `Matrix.cyclicSum_borderUniform`, `Matrix.borderUniform_mem_doublyStochastic`.
* `Matrix.card_mul_cyclicSum_eq_sum_det_mul_permanent` (Liu's 1991 identity).
* `Matrix.uniformStochastic`, `Matrix.uniformStochastic_mem_doublyStochastic`,
  `Matrix.sum_card_neg_one_pow_mul_det_submatrix_eq_neg_eval_derivative`,
  `Matrix.sum_card_neg_one_pow_mul_det_submatrix_eq_det_one_sub`,
  `Matrix.sum_card_neg_one_pow_mul_det_submatrix_eq_det_one_sub_of_mem_doublyStochastic`.
* Concrete `Fin 2` and `Fin 3` witnesses verifying non-vacuity and nontrivial evaluations.
-/

@[expose] public section

open Finset

namespace Equiv.Perm

section IsSpanningCycle

variable {ι κ : Type*}

/-- A permutation `σ : Equiv.Perm ι` is a *full cycle* if `ι` is nonempty and every element of `ι`
is reachable from every other element by forward iteration of `σ`. -/
def IsSpanningCycle (σ : Perm ι) : Prop :=
  Nonempty ι ∧ ∀ x y : ι, ∃ k : ℕ, (σ ^ k) x = y

theorem isSpanningCycle_def (σ : Perm ι) :
    σ.IsSpanningCycle ↔ Nonempty ι ∧ ∀ x y : ι, ∃ k : ℕ, (σ ^ k) x = y :=
  Iff.rfl

theorem isSpanningCycle_iff [Finite ι] (σ : Perm ι) :
    σ.IsSpanningCycle ↔ Nonempty ι ∧ ∀ x y : ι, σ.SameCycle x y := by
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun x y ↦ ?_⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, fun x y ↦ (h x y).exists_nat_pow_eq⟩⟩
  obtain ⟨k, hk⟩ := h x y
  exact ⟨k, by simpa using hk⟩

theorem IsSpanningCycle.inv {σ : Perm ι} (h : σ.IsSpanningCycle) : σ⁻¹.IsSpanningCycle := by
  refine ⟨h.1, fun x y ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.2 y x
  exact ⟨k, by rw [inv_pow, ← hk]; simp⟩

@[simp, grind =]
theorem isSpanningCycle_inv_iff {σ : Perm ι} : σ⁻¹.IsSpanningCycle ↔ σ.IsSpanningCycle :=
  ⟨fun h ↦ by simpa using h.inv, IsSpanningCycle.inv⟩

@[simp, grind =]
theorem isSpanningCycle_conj_iff {σ τ : Perm ι} :
    (τ * σ * τ⁻¹).IsSpanningCycle ↔ σ.IsSpanningCycle := by
  have fwd : ∀ {a b : Perm ι}, a.IsSpanningCycle → (b * a * b⁻¹).IsSpanningCycle := by
    intro a b ⟨hne, h⟩
    refine ⟨hne, fun x y ↦ ?_⟩
    obtain ⟨k, hk⟩ := h (b⁻¹ x) (b⁻¹ y)
    exact ⟨k, by rw [conj_pow, mul_apply, mul_apply, hk]; simp⟩
  exact ⟨fun h ↦ by simpa [mul_assoc] using fwd (b := τ⁻¹) h, fwd⟩

@[simp, grind =]
theorem isSpanningCycle_permCongr_iff (e : ι ≃ κ) {σ : Perm ι} :
    (e.permCongr σ).IsSpanningCycle ↔ σ.IsSpanningCycle := by
  have hpow : ∀ (m : ℕ) (a : ι), ((e.permCongr σ) ^ m) (e a) = e ((σ ^ m) a) := fun m a ↦ by
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ', mul_apply, ih, Equiv.permCongr_apply]
  constructor
  · rintro ⟨⟨y⟩, h⟩
    refine ⟨⟨e.symm y⟩, fun a b ↦ ?_⟩
    obtain ⟨k, hk⟩ := h (e a) (e b)
    exact ⟨k, e.injective (by rwa [hpow k] at hk)⟩
  · rintro ⟨⟨x⟩, h⟩
    refine ⟨⟨e x⟩, fun a b ↦ ?_⟩
    obtain ⟨k, hk⟩ := h (e.symm a) (e.symm b)
    refine ⟨k, ?_⟩
    have := hpow k (e.symm a)
    simpa [hk] using this

/-- Every permutation of a singleton (`Unique`) type is a full cycle. -/
theorem isSpanningCycle_of_subsingleton [Unique ι] (σ : Perm ι) : σ.IsSpanningCycle :=
  ⟨inferInstance, fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Decidability of `Equiv.Perm.IsSpanningCycle` on finite types with decidable equality. -/
instance instDecidablePredIsSpanningCycle [Fintype ι] [DecidableEq ι] :
    DecidablePred (IsSpanningCycle (ι := ι)) := fun σ ↦
  decidable_of_iff (0 < Fintype.card ι ∧ ∀ x y : ι, σ.SameCycle x y) <| by
    rw [isSpanningCycle_iff, Fintype.card_pos_iff]

/-- On a finite type with at least `2` elements, `σ` is a full cycle if and only if `σ` is a
single cycle whose support is `Finset.univ`. -/
theorem isSpanningCycle_iff_isCycle_and_support_eq_univ [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {σ : Perm ι} :
    σ.IsSpanningCycle ↔ σ.IsCycle ∧ σ.supportFinset = Finset.univ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro h
    rw [isSpanningCycle_iff] at h
    have hsupp : σ.supportFinset = Finset.univ := by
      ext x
      simp only [mem_univ, iff_true, mem_supportFinset_iff]
      intro hx
      obtain ⟨y, hy⟩ := exists_ne x
      exact hy ((h.2 x y).eq_of_left hx).symm
    obtain ⟨x₀⟩ := h.1
    exact ⟨⟨x₀, mem_supportFinset_iff.mp (hsupp.symm ▸ mem_univ x₀), fun y _ ↦ h.2 x₀ y⟩, hsupp⟩
  · rintro ⟨hcyc, hsupp⟩
    refine ⟨inferInstance, fun x y ↦ hcyc.exists_pow_eq ?_ ?_⟩ <;>
      exact mem_supportFinset_iff.mp (hsupp.symm ▸ mem_univ _)

/-- The rotation `finRotate n` is a full cycle whenever `1 ≤ n`. -/
theorem isSpanningCycle_finRotate {n : ℕ} (hn : 1 ≤ n) : (finRotate n).IsSpanningCycle := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · exact isSpanningCycle_of_subsingleton _
  · have h2' : 2 ≤ n := h2
    exact (isSpanningCycle_iff_isCycle_and_support_eq_univ (by simpa using h2')).mpr
      ⟨isCycle_finRotate_of_le h2', supportFinset_finRotate_of_le h2'⟩

/-- On a finite type with at least `2` elements, `σ` is a full cycle if and only if its cycle type
is the singleton `{Fintype.card ι}`. -/
theorem isSpanningCycle_iff_cycleType_eq_singleton [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {σ : Perm ι} :
    σ.IsSpanningCycle ↔ σ.cycleType = {Fintype.card ι} := by
  rw [isSpanningCycle_iff_isCycle_and_support_eq_univ hcard]
  refine ⟨fun ⟨hc, hs⟩ ↦ by rw [hc.cycleType, hs, Finset.card_univ], fun hct ↦ ?_⟩
  refine ⟨card_cycleType_eq_one.mp (by rw [hct, Multiset.card_singleton]),
    Finset.eq_univ_of_card _ (by rw [← sum_cycleType, hct, Multiset.sum_singleton])⟩

/-- On a finite type of cardinality `n ≥ 1`, there are exactly `(n - 1)!` full-cycle
permutations. -/
theorem card_isSpanningCycle [Fintype ι] [DecidableEq ι] (hcard : 1 ≤ Fintype.card ι) :
    Fintype.card {σ : Perm ι // σ.IsSpanningCycle} = (Fintype.card ι - 1).factorial := by
  rcases eq_or_lt_of_le hcard with h1 | h2
  · have h1' : Fintype.card ι = 1 := h1.symm
    have : Unique ι := (Fintype.card_eq_one_iff_nonempty_unique.mp h1').some
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv isSpanningCycle_of_subsingleton),
      Fintype.card_perm, h1']
    rfl
  · have hcard_eq : Fintype.card {σ : Perm ι // σ.IsSpanningCycle} =
        #({σ : Perm ι | σ.cycleType = {Fintype.card ι}} : Finset (Perm ι)) := by
      rw [Fintype.card_subtype]
      congr 1; ext σ
      simp [isSpanningCycle_iff_cycleType_eq_singleton h2]
    rw [hcard_eq, card_of_cycleType ι {Fintype.card ι},
      ite_eq_left (by simp [show 2 ≤ Fintype.card ι from h2])]
    simp only [Multiset.sum_singleton, tsub_self, Nat.factorial_zero, Multiset.prod_singleton,
      one_mul, Multiset.toFinset_singleton, Finset.prod_singleton, Multiset.count_singleton_self,
      Nat.factorial_one, mul_one]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card ι ≠ 0)
    rw [hm, Nat.factorial_succ, Nat.succ_sub_one, Nat.mul_div_cancel_left _ (Nat.succ_pos m)]

end IsSpanningCycle

/-! ### Orbit decomposition and sign of restricted permutations -/

section OrbitSign

theorem orbitRel_zpowers_iff {ι : Type*} (σ : Perm ι) (x y : ι) :
    (MulAction.orbitRel (Subgroup.zpowers σ) ι).r x y ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨⟨_, k, rfl⟩, h⟩
    exact ⟨-k, by change (σ ^ k) y = x at h; rw [zpow_neg, ← h]; simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨σ ^ (-k), -k, rfl⟩, by change (σ ^ (-k)) y = x; rw [zpow_neg, ← hk]; simp⟩

/-- A `σ`-invariant finite subset satisfies the two-sided invariance `σ x ∈ U ↔ x ∈ U`. -/
theorem mem_invariant_iff_of_subset {ι : Type*} {σ : Perm ι} {U : Finset ι}
    (hU : ∀ x ∈ U, σ x ∈ U) (x : ι) :
    σ x ∈ U ↔ x ∈ U := by
  classical
  have himg : U.image σ = U := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact hU z hz)
    (by rw [Finset.card_image_of_injective U σ.injective])
  refine ⟨fun hx ↦ ?_, hU x⟩
  rw [← himg] at hx
  obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
  rwa [← σ.injective hzx]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Decidability of the orbit equivalence relation of `Subgroup.zpowers σ`. -/
instance instDecidableRelOrbitRelZpowers (σ : Perm ι) :
    DecidableRel (MulAction.orbitRel (Subgroup.zpowers σ) ι).r := fun x y ↦
  decidable_of_iff (σ.SameCycle x y) (orbitRel_zpowers_iff σ x y).symm

/-- For a permutation `σ` on a finite type `ι`, the `σ`-invariant subsets `U : Finset ι`
(`∀ x ∈ U, σ x ∈ U`) are in explicit bijection with subsets of the orbit space
`MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι`. -/
def invariantFinsetEquivOrbitFinset (σ : Perm ι) :
    {U : Finset ι // ∀ x ∈ U, σ x ∈ U} ≃
      Finset (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι) where
  toFun U := U.val.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι))
  invFun S :=
    ⟨Finset.univ.filter fun x ↦
        Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι) x ∈ S, fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hq : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι) (σ x) =
          Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι) x :=
        Quotient.sound ((orbitRel_zpowers_iff σ (σ x) x).mpr ⟨-1, by simp⟩)
      rwa [hq]⟩
  left_inv U := by
    apply Subtype.ext; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨y, hy, hq⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    obtain ⟨k, rfl⟩ := ((orbitRel_zpowers_iff σ y x).mp (Quotient.exact hq)).exists_nat_pow_eq
    suffices ∀ m : ℕ, (σ ^ m) y ∈ U.val from this k
    intro m
    induction m with
    | zero => simpa using hy
    | succ m ih => rw [pow_succ', mul_apply]; exact U.property _ ih
  right_inv S := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hq ↦ let ⟨x, hx⟩ := Quotient.exists_rep q; ⟨x, hx ▸ hq, hx⟩⟩

@[simp]
theorem invariantFinsetEquivOrbitFinset_apply (σ : Perm ι)
    (U : {U : Finset ι // ∀ x ∈ U, σ x ∈ U}) :
    invariantFinsetEquivOrbitFinset σ U =
      U.val.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)) :=
  rfl

@[simp]
theorem invariantFinsetEquivOrbitFinset_symm_apply (σ : Perm ι)
    (S : Finset (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι)) :
    ((invariantFinsetEquivOrbitFinset σ).symm S : Finset ι) =
      Finset.univ.filter fun x ↦
        Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι) x ∈ S :=
  rfl

/-- The number of orbits of `Subgroup.zpowers τ` on a finite type `ι` equals the number of
nontrivial cycles of `τ` plus the number of fixed points of `τ`. -/
theorem card_orbitQuotient_zpowers (τ : Perm ι) :
    Fintype.card (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) ι) =
      τ.cycleType.card + Fintype.card (Function.fixedPoints τ) := by
  classical
  let Q := MulAction.orbitRel.Quotient (Subgroup.zpowers τ) ι
  let mk : ι → Q := Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) ι)
  let isFixedQ : Q → Prop := Quotient.lift (fun x ↦ τ x = x) fun x y hxy ↦
    propext ((orbitRel_zpowers_iff τ x y).mp hxy).apply_eq_self_iff
  have hsplit : Fintype.card Q =
      #(Finset.univ.filter fun q : Q ↦ ¬ isFixedQ q) +
      #(Finset.univ.filter fun q : Q ↦ isFixedQ q) := by
    rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not isFixedQ, add_comm]
  rw [hsplit]
  congr 1
  · rw [show τ.cycleType.card = #τ.cycleFactorsFinset by simp [cycleType_def]]
    refine Finset.card_bij
      (fun q _ ↦ Quotient.liftOn q (fun x ↦ τ.cycleOf x) fun x y hxy ↦
        ((orbitRel_zpowers_iff τ x y).mp hxy).cycleOf_eq) ?_ ?_ ?_
    · intro q hq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_supportFinset_iff.mpr hq)
    · intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      exact Quotient.sound ((orbitRel_zpowers_iff τ x₁ x₂).mpr <|
        (sameCycle_iff_cycleOf_eq_of_mem_supportFinset (mem_supportFinset_iff.mpr hq₁)
          (mem_supportFinset_iff.mpr hq₂)).mpr heq)
    · intro c hc
      obtain ⟨hcyc, hact⟩ := mem_cycleFactorsFinset_iff.mp hc
      obtain ⟨x, hx, _⟩ := hcyc
      have hx_c : x ∈ c.supportFinset := mem_supportFinset_iff.mpr hx
      have hτx : τ x ≠ x := by rwa [← hact x hx_c]
      refine ⟨mk x, by simpa [mk, isFixedQ] using hτx, ?_⟩
      exact (cycle_is_cycleOf hx_c hc).symm
  · rw [← Finset.card_univ]
    refine Finset.card_bij (fun q hq ↦ ⟨Quotient.out q, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hq' : isFixedQ ⟦Quotient.out q⟧ := by rwa [Quotient.out_eq]
      exact hq'
    · intro q₁ _ q₂ _ heq
      have hval : Quotient.out q₁ = Quotient.out q₂ := congrArg Subtype.val heq
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, hval]
    · rintro ⟨x, hx⟩ _
      refine ⟨mk x, by simpa [mk, isFixedQ] using hx.eq, Subtype.ext ?_⟩
      exact ((orbitRel_zpowers_iff τ _ _).mp
        (Quotient.exact (Quotient.out_eq (mk x)))).eq_of_right hx

/-- For every permutation `τ` of a finite type `ι`, the sign of `τ` equals `(-1) ^ (|ι| - c(τ))`,
where `c(τ)` is the number of orbits of `Subgroup.zpowers τ` on `ι`. -/
theorem sign_eq_neg_one_pow_card_sub_card_orbits (τ : Perm ι) :
    (Perm.sign τ : ℤ) =
      (-1 : ℤ) ^ (Fintype.card ι -
        Fintype.card (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) ι)) := by
  have hsign : (Perm.sign τ : ℤ) = (-1 : ℤ) ^ (τ.cycleType.sum + τ.cycleType.card) := by
    rw [sign_of_cycleType]; simp
  rw [hsign, card_orbitQuotient_zpowers, card_fixedPoints]
  have hsum_le : τ.cycleType.sum ≤ Fintype.card ι := sum_cycleType_le τ
  have hcs : τ.cycleType.card ≤ τ.cycleType.sum := by
    have h2 : ∀ a ∈ τ.cycleType, 1 ≤ a := fun a ha ↦ le_trans (by decide : 1 ≤ 2)
      (two_le_of_mem_cycleType ha)
    generalize τ.cycleType = m at h2
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.card_cons, Multiset.sum_cons]
      have ha := h2 a (Multiset.mem_cons_self a s)
      have hs := ih fun b hb ↦ h2 b (Multiset.mem_cons_of_mem hb)
      omega
  rw [show Fintype.card ι - (τ.cycleType.card + (Fintype.card ι - τ.cycleType.sum)) =
      τ.cycleType.sum - τ.cycleType.card by omega,
    show τ.cycleType.sum + τ.cycleType.card =
      (τ.cycleType.sum - τ.cycleType.card) + 2 * τ.cycleType.card by omega,
    pow_add, pow_mul]
  simp

/-- On any `σ`-invariant subset `U : Finset ι`, the sign of the restricted permutation `σ|_U`
equals `(-1) ^ (#U - #{orbits in U})`. -/
theorem sign_subtypePerm_eq_neg_one_pow_card_sub (σ : Perm ι) (U : Finset ι)
    (hU : ∀ x, σ x ∈ U ↔ x ∈ U) :
    (Perm.sign (σ.subtypePerm hU) : ℤ) =
      (-1 : ℤ) ^ (#U -
        #(U.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)))) := by
  rw [sign_eq_neg_one_pow_card_sub_card_orbits, Fintype.card_coe]
  congr 2
  rw [← Finset.card_univ]
  refine Finset.card_bij
    (fun q _ ↦ Quotient.liftOn q
      (fun x : U ↦ Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι) x.val)
      (fun x y hxy ↦ Quotient.sound ((orbitRel_zpowers_iff σ x.val y.val).mpr
        (sameCycle_subtypePerm.mp ((orbitRel_zpowers_iff (σ.subtypePerm hU) x y).mp hxy)))))
    ?_ ?_ ?_
  · intro q _; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact Finset.mem_image_of_mem _ x.property
  · intro q₁ _ q₂ _ heq
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound ((orbitRel_zpowers_iff (σ.subtypePerm hU) x₁ x₂).mpr
      (sameCycle_subtypePerm.mpr ((orbitRel_zpowers_iff σ x₁.val x₂.val).mp (Quotient.exact heq))))
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (σ.subtypePerm hU)) U) ⟨x, hx⟩,
      Finset.mem_univ _, rfl⟩

/-- A permutation on a finite type `ι` is a full cycle if and only if `Subgroup.zpowers σ` has
exactly one orbit on `ι`. -/
theorem isSpanningCycle_iff_card_orbitQuotient_eq_one (σ : Perm ι) :
    σ.IsSpanningCycle ↔ Fintype.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι) = 1 := by
  rw [isSpanningCycle_iff, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨⟨x₀⟩, h⟩
    refine ⟨Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι) x₀, fun q ↦ ?_⟩
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound ((orbitRel_zpowers_iff σ y x₀).mpr (h y x₀))
  · rintro ⟨q₀, hq⟩
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q₀
    refine ⟨⟨x₀⟩, fun x y ↦ (orbitRel_zpowers_iff σ x y).mp (Quotient.exact ?_)⟩
    exact (hq (Quotient.mk _ x)).trans (hq (Quotient.mk _ y)).symm

end OrbitSign

end Equiv.Perm

namespace Matrix

/-! ### Cyclic sums, Hamiltonian path sums, and uniform bordering -/

section CyclicAndPathSum

variable {ι κ R : Type*}

/-- The cyclic sum (full-cycle permanent) of a square matrix `M`, defined as the sum over all
full-cycle permutations `σ` of `ι` of `∏ i, M i (σ i)`. -/
noncomputable def cyclicSum [Fintype ι] [CommSemiring R] (M : Matrix ι ι R) : R := by
  classical
  exact ∑ σ : Equiv.Perm ι with σ.IsSpanningCycle, ∏ i : ι, M i (σ i)

theorem cyclicSum_def [Fintype ι] [DecidableEq ι] [CommSemiring R] (M : Matrix ι ι R) :
    M.cyclicSum = ∑ σ : Equiv.Perm ι with σ.IsSpanningCycle, ∏ i : ι, M i (σ i) := by
  classical
  unfold cyclicSum
  congr 1; ext σ; simp

theorem cyclicSum_eq_sum_apply_left [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (M : Matrix ι ι R) :
    M.cyclicSum = ∑ σ : Equiv.Perm ι with σ.IsSpanningCycle, ∏ i : ι, M (σ i) i := by
  rw [cyclicSum_def]
  refine Finset.sum_bij (fun σ _ ↦ σ⁻¹)
    (fun σ hσ ↦ by simpa using (Finset.mem_filter.mp hσ).2.inv)
    (fun _ _ _ _ h ↦ inv_injective h)
    (fun σ hσ ↦ ⟨σ⁻¹, by simpa using (Finset.mem_filter.mp hσ).2.inv, inv_inv σ⟩)
    (fun σ _ ↦ Fintype.prod_equiv σ _ _ fun i ↦ by simp)

@[simp]
theorem cyclicSum_transpose [Fintype ι] [CommSemiring R] (M : Matrix ι ι R) :
    Mᵀ.cyclicSum = M.cyclicSum := by
  classical
  rw [cyclicSum_def, cyclicSum_eq_sum_apply_left]
  rfl

@[simp]
theorem cyclicSum_smul [Fintype ι] [CommSemiring R] (c : R) (M : Matrix ι ι R) :
    (c • M).cyclicSum = c ^ Fintype.card ι * M.cyclicSum := by
  classical
  simp only [cyclicSum_def, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.mul_sum]

/-- Diagonal scaling identity for `Matrix.cyclicSum`. -/
theorem cyclicSum_diagonal_mul_mul_diagonal [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (u v : ι → R) (M : Matrix ι ι R) :
    (diagonal u * M * diagonal v).cyclicSum = (∏ i, u i) * (∏ i, v i) * M.cyclicSum := by
  rw [cyclicSum_def, cyclicSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : ∏ i : ι, (diagonal u * M * diagonal v) i (σ i) =
      (∏ i : ι, u i) * (∏ i : ι, M i (σ i)) * (∏ i : ι, v (σ i)) := by
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.prod_mul_distrib]
  rw [hprod, Fintype.prod_equiv σ (fun i ↦ v (σ i)) v (fun _ ↦ rfl)]
  ac_rfl

/-- Exponential diagonal scaling identity for `Matrix.cyclicSum` over `ℝ`. -/
theorem cyclicSum_diagonal_exp_mul_mul_diagonal_exp [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (M : Matrix ι ι ℝ) :
    (diagonal (fun i ↦ Real.exp (u i)) * M * diagonal (fun i ↦ Real.exp (v i))).cyclicSum =
      Real.exp (∑ i, (u i + v i)) * M.cyclicSum := by
  rw [cyclicSum_diagonal_mul_mul_diagonal, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add,
    ← Finset.sum_add_distrib]

/-- Reindexing rows and columns by the same equivalence preserves `Matrix.cyclicSum`. -/
theorem cyclicSum_submatrix_equiv [Fintype ι] [Fintype κ] [CommSemiring R]
    (e : κ ≃ ι) (M : Matrix ι ι R) :
    (M.submatrix e e).cyclicSum = M.cyclicSum := by
  classical
  rw [cyclicSum_def, cyclicSum_def]
  refine Finset.sum_bij (fun σ _ ↦ e.permCongr σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Equiv.Perm.isSpanningCycle_permCongr_iff e).mpr (Finset.mem_filter.mp hσ).2⟩
  · intro _ _ _ _ h
    exact (Equiv.permCongr e).injective h
  · intro τ hτ
    refine ⟨e.symm.permCongr τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Equiv.Perm.isSpanningCycle_permCongr_iff e.symm).mpr (Finset.mem_filter.mp hτ).2⟩, ?_⟩
    ext x
    simp [Equiv.permCongr_apply]
  · intro σ _
    exact Fintype.prod_equiv e _ _ fun k ↦ by
      simp [Matrix.submatrix_apply, Equiv.permCongr_apply]

/-- Entrywise nonnegative matrices have nonnegative `Matrix.cyclicSum`. -/
theorem cyclicSum_nonneg [Fintype ι] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {M : Matrix ι ι R} (hM : ∀ i j, 0 ≤ M i j) :
    0 ≤ M.cyclicSum := by
  classical
  rw [cyclicSum_def]
  exact Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ hM i (σ i)

/-- Entrywise monotonicity of `Matrix.cyclicSum` on nonnegative matrices. -/
theorem cyclicSum_le_cyclicSum [Fintype ι] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {M N : Matrix ι ι R} (hM : ∀ i j, 0 ≤ M i j) (hMN : ∀ i j, M i j ≤ N i j) :
    M.cyclicSum ≤ N.cyclicSum := by
  classical
  rw [cyclicSum_def, cyclicSum_def]
  exact Finset.sum_le_sum fun σ _ ↦
    Finset.prod_le_prod₀ (fun i _ ↦ hM i (σ i)) (fun i _ ↦ hMN i (σ i))

/-- For any entrywise nonnegative matrix `M`, `M.cyclicSum ≤ M.permanent`. -/
theorem cyclicSum_le_permanent [Fintype ι] [DecidableEq ι] [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {M : Matrix ι ι R} (hM : ∀ i j, 0 ≤ M i j) :
    M.cyclicSum ≤ M.permanent := by
  rw [cyclicSum_eq_sum_apply_left, permanent]
  exact Finset.sum_le_univ_sum_of_nonneg fun σ ↦ Finset.prod_nonneg fun i _ ↦ hM (σ i) i

/-- The Hamiltonian path sum of an `n × n` matrix `M`, defined as the sum over all permutations
`σ : Equiv.Perm (Fin n)` of `∏ j : Fin (n - 1), M (σ j) (σ (j + 1))`. -/
def pathSum {n : ℕ} [CommSemiring R] (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n),
    ∏ j : Fin (n - 1), M (σ ⟨j.val, by omega⟩) (σ ⟨j.val + 1, by omega⟩)

theorem pathSum_def {n : ℕ} [CommSemiring R] (M : Matrix (Fin n) (Fin n) R) :
    M.pathSum =
      ∑ σ : Equiv.Perm (Fin n),
        ∏ j : Fin (n - 1), M (σ ⟨j.val, by omega⟩) (σ ⟨j.val + 1, by omega⟩) :=
  rfl

@[simp]
theorem pathSum_smul {n : ℕ} [CommSemiring R] (c : R) (M : Matrix (Fin n) (Fin n) R) :
    (c • M).pathSum = c ^ (n - 1) * M.pathSum := by
  simp only [pathSum_def, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]

/-- Entrywise nonnegative matrices have nonnegative `Matrix.pathSum`. -/
theorem pathSum_nonneg {n : ℕ} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : ∀ i j, 0 ≤ M i j) :
    0 ≤ M.pathSum :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hM _ _

/-- Diagonal scaling expansion for `Matrix.pathSum`. -/
theorem pathSum_diagonal_mul_mul_diagonal {n : ℕ} [CommSemiring R]
    (u v : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    (diagonal u * M * diagonal v).pathSum =
      ∑ σ : Equiv.Perm (Fin n),
        (∏ j : Fin (n - 1), u (σ ⟨j.val, by omega⟩)) *
        (∏ j : Fin (n - 1), v (σ ⟨j.val + 1, by omega⟩)) *
        ∏ j : Fin (n - 1), M (σ ⟨j.val, by omega⟩) (σ ⟨j.val + 1, by omega⟩) := by
  rw [pathSum_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.prod_mul_distrib]
  ac_rfl

private lemma sum_fin_sub_one_cast_add {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    (∑ j : Fin (n - 1), f ⟨j.val, by omega⟩) + f ⟨n - 1, by omega⟩ = ∑ i : Fin n, f i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Fin.sum_univ_castSucc]
  congr 1

private lemma sum_fin_sub_one_succ_add {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    f ⟨0, by omega⟩ + (∑ j : Fin (n - 1), f ⟨j.val + 1, by omega⟩) = ∑ i : Fin n, f i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Fin.sum_univ_succ]
  congr 1

/-- Exact exponential diagonal scaling formula for `Matrix.pathSum` when `1 ≤ n`. -/
theorem pathSum_diagonal_exp_mul_mul_diagonal_exp {n : ℕ} (hn : 1 ≤ n)
    (u v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (diagonal (fun i ↦ Real.exp (u i)) * M * diagonal (fun i ↦ Real.exp (v i))).pathSum =
      ∑ σ : Equiv.Perm (Fin n),
        Real.exp ((∑ i : Fin n, (u i + v i)) -
            u (σ ⟨n - 1, by omega⟩) - v (σ ⟨0, by omega⟩)) *
          ∏ j : Fin (n - 1), M (σ ⟨j.val, by omega⟩) (σ ⟨j.val + 1, by omega⟩) := by
  rw [pathSum_diagonal_mul_mul_diagonal]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
  congr 2
  have hu := sum_fin_sub_one_cast_add hn (fun i ↦ u (σ i))
  have hv := sum_fin_sub_one_succ_add hn (fun i ↦ v (σ i))
  have hu' : ∑ i : Fin n, u (σ i) = ∑ i : Fin n, u i := Fintype.sum_equiv σ _ u (fun _ ↦ rfl)
  have hv' : ∑ i : Fin n, v (σ i) = ∑ i : Fin n, v i := Fintype.sum_equiv σ _ v (fun _ ↦ rfl)
  rw [Finset.sum_add_distrib]
  linarith

/-- Lower bound for `Matrix.pathSum` under exponential diagonal scaling given upper bounds on
`u` and `v`. -/
theorem le_pathSum_diagonal_exp_mul_mul_diagonal_exp {n : ℕ} (hn : 1 ≤ n)
    {u v : Fin n → ℝ} {U V : ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hu : ∀ i, u i ≤ U) (hv : ∀ i, v i ≤ V) :
    Real.exp ((∑ i : Fin n, (u i + v i)) - U - V) * M.pathSum ≤
      (diagonal (fun i ↦ Real.exp (u i)) * M * diagonal (fun i ↦ Real.exp (v i))).pathSum := by
  rw [pathSum_diagonal_exp_mul_mul_diagonal_exp hn, pathSum_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [hu (σ ⟨n - 1, by omega⟩), hv (σ ⟨0, by omega⟩)]))
    (Finset.prod_nonneg fun _ _ ↦ hM _ _)

/-- Upper bound for `Matrix.pathSum` under exponential diagonal scaling given lower bounds on
`u` and `v`. -/
theorem pathSum_diagonal_exp_mul_mul_diagonal_exp_le {n : ℕ} (hn : 1 ≤ n)
    {u v : Fin n → ℝ} {U V : ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hu : ∀ i, U ≤ u i) (hv : ∀ i, V ≤ v i) :
    (diagonal (fun i ↦ Real.exp (u i)) * M * diagonal (fun i ↦ Real.exp (v i))).pathSum ≤
      Real.exp ((∑ i : Fin n, (u i + v i)) - U - V) * M.pathSum := by
  rw [pathSum_diagonal_exp_mul_mul_diagonal_exp hn, pathSum_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [hu (σ ⟨n - 1, by omega⟩), hv (σ ⟨0, by omega⟩)]))
    (Finset.prod_nonneg fun _ _ ↦ hM _ _)

/-- The `(n + 1) × (n + 1)` uniform bordering of an `n × n` real matrix `D`:
`(0, 0) ↦ 0`, `(0, j.succ) ↦ 1 / n`, `(i.succ, 0) ↦ 1 / n`, and
`(i.succ, j.succ) ↦ (1 - 1 / n) * D i j`. -/
noncomputable def borderUniform {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases 0 (fun _ ↦ 1 / (n : ℝ)) j)
      (fun i' ↦ Fin.cases (1 / (n : ℝ)) (fun j' ↦ (1 - 1 / (n : ℝ)) * D i' j') j)
      i

theorem borderUniform_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    D.borderUniform =
      Matrix.of fun i j ↦
        Fin.cases
          (Fin.cases 0 (fun _ ↦ 1 / (n : ℝ)) j)
          (fun i' ↦ Fin.cases (1 / (n : ℝ)) (fun j' ↦ (1 - 1 / (n : ℝ)) * D i' j') j)
          i :=
  rfl

@[simp, grind =]
theorem borderUniform_zero_zero {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    D.borderUniform 0 0 = 0 :=
  rfl

@[simp, grind =]
theorem borderUniform_zero_succ {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    D.borderUniform 0 j.succ = 1 / (n : ℝ) :=
  rfl

@[simp, grind =]
theorem borderUniform_succ_zero {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    D.borderUniform i.succ 0 = 1 / (n : ℝ) :=
  rfl

@[simp, grind =]
theorem borderUniform_succ_succ {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    D.borderUniform i.succ j.succ = (1 - 1 / (n : ℝ)) * D i j :=
  rfl

/-- Uniform bordering preserves double stochasticity for `n ≥ 1`. -/
theorem borderUniform_mem_doublyStochastic {n : ℕ} (hn : 1 ≤ n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ doublyStochastic ℝ (Fin n)) :
    D.borderUniform ∈ doublyStochastic ℝ (Fin (n + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_sub : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
    linarith
  rw [mem_doublyStochastic_iff_sum] at hD ⊢
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · simp
    · simp
    · exact mul_nonneg h1_sub (hD.1 i' j')
  · refine Fin.cases ?_ (fun i' ↦ ?_) i
    · rw [Fin.sum_univ_succ]; simp [hn_pos.ne']
    · rw [Fin.sum_univ_succ]
      simp only [borderUniform_succ_zero, borderUniform_succ_succ, ← Finset.mul_sum, hD.2.1 i']
      ring
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [Fin.sum_univ_succ]; simp [hn_pos.ne']
    · rw [Fin.sum_univ_succ]
      simp only [borderUniform_zero_succ, borderUniform_succ_succ, ← Finset.mul_sum, hD.2.2 j']
      ring

private lemma finRotate_pow_zero {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    ((finRotate (n + 1)) ^ k) (0 : Fin (n + 1)) = ⟨k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), finRotate_of_lt (by omega)]

/-- The cyclic permanent of the uniform bordering `D.borderUniform` equals
`(1 / n ^ 2) * (1 - 1 / n) ^ (n - 1) * D.pathSum` for `n ≥ 1`. -/
theorem cyclicSum_borderUniform {n : ℕ} (hn : 1 ≤ n) (D : Matrix (Fin n) (Fin n) ℝ) :
    D.borderUniform.cyclicSum =
      (1 / (n : ℝ) ^ 2) * (1 - 1 / (n : ℝ)) ^ (n - 1) * D.pathSum := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let ext0 : Equiv.Perm (Fin (m + 1)) → Equiv.Perm (Fin (m + 1 + 1)) :=
    fun π ↦ Equiv.Perm.decomposeFin.symm (0, π)
  let Φ : Equiv.Perm (Fin (m + 1)) → Equiv.Perm (Fin (m + 1 + 1)) :=
    fun π ↦ ext0 π * finRotate (m + 1 + 1) * (ext0 π)⁻¹
  have hext0_zero : ∀ π, ext0 π 0 = 0 := fun π ↦ Equiv.Perm.decomposeFin_symm_apply_zero 0 π
  have hext0_succ : ∀ π (i : Fin (m + 1)), ext0 π i.succ = (π i).succ := fun π i ↦ by simp [ext0]
  have hΦ_full : ∀ π, (Φ π).IsSpanningCycle := fun π ↦
    Equiv.Perm.isSpanningCycle_conj_iff.mpr (Equiv.Perm.isSpanningCycle_finRotate (by omega))
  have hΦ_inj : Function.Injective (fun π : Equiv.Perm (Fin (m + 1)) ↦
      (⟨Φ π, hΦ_full π⟩ : {σ : Equiv.Perm (Fin (m + 1 + 1)) // σ.IsSpanningCycle})) := by
    intro π₁ π₂ h
    have hval : Φ π₁ = Φ π₂ := congrArg Subtype.val h
    ext i
    have hpow : ∀ π (k : Fin (m + 1)), ((Φ π) ^ (k.val + 1)) 0 = (π k).succ := by
      intro π k
      have h0 : (ext0 π)⁻¹ 0 = 0 := (Equiv.Perm.inv_eq_iff_eq).mpr (hext0_zero π).symm
      rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h0,
        finRotate_pow_zero (k.val + 1) (by omega)]
      exact hext0_succ π k
    exact congrArg Fin.val (Fin.succ_injective _ (by rw [← hpow π₁ i, ← hpow π₂ i, hval]))
  have hΦ_bij : Function.Bijective (fun π : Equiv.Perm (Fin (m + 1)) ↦
      (⟨Φ π, hΦ_full π⟩ : {σ : Equiv.Perm (Fin (m + 1 + 1)) // σ.IsSpanningCycle})) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hΦ_inj, by
      rw [Equiv.Perm.card_isSpanningCycle (by simp), Fintype.card_perm, Fintype.card_fin,
        Fintype.card_fin, Nat.add_sub_cancel]⟩
  rw [cyclicSum_def, pathSum_def, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun π _ ↦ Φ π)
    (fun π _ ↦ by simpa using hΦ_full π)
    (fun _ _ _ _ heq ↦ hΦ_inj (Subtype.ext heq))
    (fun σ hσ ↦ let ⟨π, hπ⟩ := hΦ_bij.2 ⟨σ, (Finset.mem_filter.mp hσ).2⟩
      ⟨π, Finset.mem_univ _, congrArg Subtype.val hπ⟩)
    fun π _ ↦ ?_
  have hprod_reidx :
      ∏ x : Fin (m + 1 + 1), D.borderUniform x (Φ π x) =
        ∏ x : Fin (m + 1 + 1), D.borderUniform (ext0 π x) (ext0 π (finRotate (m + 1 + 1) x)) :=
    (Fintype.prod_equiv (ext0 π) _ _ fun x ↦ by simp [Φ, Equiv.Perm.mul_apply]).symm
  have h0_rot : finRotate (m + 1 + 1) 0 = (0 : Fin (m + 1)).succ :=
    Fin.ext (by simp)
  rw [hprod_reidx, Fin.prod_univ_succ, hext0_zero, h0_rot, hext0_succ, borderUniform_zero_succ,
    Fin.prod_univ_castSucc,
    show finRotate (m + 1 + 1) (Fin.last m).succ = 0 from finRotate_last,
    hext0_succ, hext0_zero, borderUniform_succ_zero]
  have hterm : ∀ i : Fin m,
      D.borderUniform (ext0 π i.castSucc.succ)
          (ext0 π (finRotate (m + 1 + 1) i.castSucc.succ)) =
        (1 - 1 / ((m + 1 : ℕ) : ℝ)) * D (π ⟨i.val, by omega⟩) (π ⟨i.val + 1, by omega⟩) := by
    intro i
    rw [show finRotate (m + 1 + 1) i.castSucc.succ = (⟨i.val + 1, by omega⟩ : Fin (m + 1)).succ
      from finRotate_of_lt (by omega), hext0_succ, hext0_succ, borderUniform_succ_succ]
    rfl
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpath_eq :
      ∏ j : Fin (m.succ - 1), D (π ⟨j.val, by omega⟩) (π ⟨j.val + 1, by omega⟩) =
        ∏ j : Fin m, D (π ⟨j.val, by omega⟩) (π ⟨j.val + 1, by omega⟩) := rfl
  rw [hpath_eq, Nat.succ_sub_one]
  change (1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ m * _ =
    (1 / ((m + 1 : ℕ) : ℝ)) * (((1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ m * _) * (1 / ((m + 1 : ℕ) : ℝ)))
  ring

end CyclicAndPathSum

/-! ### Liu's Inclusion-Exclusion Identity (1991) -/

section LiuIdentity

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private lemma det_submatrix_mul_permanent_compl_eq_sum (M : Matrix ι ι R) (U : Finset ι) :
    (M.submatrix ((↑) : U → ι) ((↑) : U → ι)).det *
        (M.submatrix ((↑) : (Uᶜ : Finset ι) → ι) ((↑) : (Uᶜ : Finset ι) → ι)).permanent =
      ∑ σ : Equiv.Perm ι with (∀ x ∈ U, σ x ∈ U),
        (-1 : R) ^ (#U -
          #(U.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)))) *
          ∏ i : ι, M (σ i) i := by
  rw [Matrix.det_apply, Matrix.permanent, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let eSplit : (U : Type _) ⊕ (Uᶜ : Finset ι) ≃ ι :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if hx : x ∈ U then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      left_inv := fun s ↦ by
        cases s with
        | inl x => simp [x.property]
        | inr y => simp [Finset.mem_compl.mp y.property]
      right_inv := fun x ↦ by by_cases hx : x ∈ U <;> simp [hx] }
  let glue : Equiv.Perm U × Equiv.Perm (Uᶜ : Finset ι) → Equiv.Perm ι :=
    fun p ↦ eSplit.permCongr (Equiv.Perm.sumCongr p.1 p.2)
  have hglue_mem : ∀ p (x : ι) (hx : x ∈ U), glue p x = (p.1 ⟨x, hx⟩).val := fun p x hx ↦ by
    simp [glue, eSplit, Equiv.permCongr_apply, hx]
  have hglue_notMem : ∀ p (x : ι) (hx : x ∉ U),
      glue p x = (p.2 ⟨x, Finset.mem_compl.mpr hx⟩).val := fun p x hx ↦ by
    simp [glue, eSplit, Equiv.permCongr_apply, hx]
  refine Finset.sum_bij (fun p _ ↦ glue p)
    (fun p _ ↦ by simpa using fun x hx ↦ by rw [hglue_mem p x hx]; exact (p.1 ⟨x, hx⟩).property)
    (fun p₁ _ p₂ _ heq ↦ by
      ext x
      · rw [← hglue_mem p₁ x.val x.property, ← hglue_mem p₂ x.val x.property, heq]
      · have hx : x.val ∉ U := Finset.mem_compl.mp x.property
        rw [← hglue_notMem p₁ x.val hx, ← hglue_notMem p₂ x.val hx, heq])
    (fun σ hσ ↦ by
      have hU : ∀ x, σ x ∈ U ↔ x ∈ U :=
        Equiv.Perm.mem_invariant_iff_of_subset (Finset.mem_filter.mp hσ).2
      have hUc : ∀ x, σ x ∈ (Uᶜ : Finset ι) ↔ x ∈ (Uᶜ : Finset ι) := fun x ↦ by simp [hU x]
      refine ⟨(σ.subtypePerm hU, σ.subtypePerm hUc), Finset.mem_univ _, ?_⟩
      ext x; by_cases hx : x ∈ U
      · simp [hglue_mem _ x hx]
      · simp [hglue_notMem _ x hx])
    fun p _ ↦ ?_
  have hσU : ∀ x ∈ U, glue p x ∈ U :=
    fun x hx ↦ by rw [hglue_mem p x hx]; exact (p.1 ⟨x, hx⟩).property
  have hU : ∀ x, glue p x ∈ U ↔ x ∈ U := Equiv.Perm.mem_invariant_iff_of_subset hσU
  have hp1 : (glue p).subtypePerm hU = p.1 := by ext x; simp [hglue_mem p x.val x.property]
  have hsign := Equiv.Perm.sign_subtypePerm_eq_neg_one_pow_card_sub (glue p) U hU
  rw [hp1] at hsign
  have hprod :
      (∏ x : U, M (p.1 x).val x.val) * (∏ y : (Uᶜ : Finset ι), M (p.2 y).val y.val) =
        ∏ i : ι, M (glue p i) i := by
    let f : (U : Type _) ⊕ (Uᶜ : Finset ι) → R :=
      Sum.elim (fun x : U ↦ M (p.1 x).val x.val) (fun y : (Uᶜ : Finset ι) ↦ M (p.2 y).val y.val)
    change (∏ x : U, f (Sum.inl x)) * (∏ y : (Uᶜ : Finset ι), f (Sum.inr y)) = _
    rw [← Fintype.prod_sum_type f]
    refine Fintype.prod_equiv eSplit f (fun i ↦ M (glue p i) i) fun s ↦ ?_
    cases s with
    | inl x => simp [f, eSplit, hglue_mem p x.val x.property]
    | inr y => simp [f, eSplit, hglue_notMem p y.val (Finset.mem_compl.mp y.property)]
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply]
  rw [show ((Equiv.Perm.sign p.1 : ℤ) : R) =
      (-1 : R) ^ (#U -
        #(U.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (glue p)) ι)))) from
    by simpa using congrArg (Int.cast (R := R)) hsign, mul_assoc, hprod]

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : R) ^ #t = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h ↦ by
        have h1 : a ∉ t₁ := fun ht ↦ ha (Finset.mem_powerset.mp ht₁ ht)
        have h2 : a ∉ t₂ := fun ht ↦ ha (Finset.mem_powerset.mp ht₂ ht)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase a) h)]
      have hterm : ∑ x ∈ s.powerset, (-1 : R) ^ #(insert a x) =
          -∑ x ∈ s.powerset, (-1 : R) ^ #x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp ht h)),
          pow_succ, mul_neg_one]
      rw [hterm, add_neg_cancel, ite_eq_right (Finset.insert_nonempty a s).ne_empty]
    · exact Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))

private lemma inner_orbit_weight_sum (σ : Equiv.Perm ι) :
    ∑ U : Finset ι with (U.Nonempty ∧ ∀ x ∈ U, σ x ∈ U),
        (#U : R) * (-1 : R) ^ (#U - 1) *
          (-1 : R) ^ (#U -
            #(U.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)))) =
      if σ.IsSpanningCycle then (Fintype.card ι : R) else 0 := by
  let Q := MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι
  let mk : ι → Q := Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)
  let w : Q → ℕ := fun q ↦ #(Finset.univ.filter fun x : ι ↦ mk x = q)
  have hreidx :
      ∑ U : Finset ι with (U.Nonempty ∧ ∀ x ∈ U, σ x ∈ U),
          (#U : R) * (-1 : R) ^ (#U - 1) * (-1 : R) ^ (#U - #(U.image mk)) =
        ∑ S : Finset Q with S.Nonempty, (∑ q ∈ S, (w q : R)) * (-1 : R) ^ (#S - 1) := by
    refine Finset.sum_bij (fun U _ ↦ U.image mk)
      (fun U hU ↦ by simpa using (Finset.mem_filter.mp hU).2.1.image mk)
      (fun U₁ hU₁ U₂ hU₂ heq ↦ congrArg Subtype.val <|
        (Equiv.Perm.invariantFinsetEquivOrbitFinset σ).injective
          (a₁ := ⟨U₁, (Finset.mem_filter.mp hU₁).2.2⟩)
          (a₂ := ⟨U₂, (Finset.mem_filter.mp hU₂).2.2⟩) heq)
      (fun S hS ↦ by
        let Usub := (Equiv.Perm.invariantFinsetEquivOrbitFinset σ).symm S
        obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hS).2
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        have hUne : Usub.val.Nonempty := ⟨x, by simp [Usub, hq]⟩
        exact ⟨Usub.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUne, Usub.property⟩,
          (Equiv.Perm.invariantFinsetEquivOrbitFinset σ).apply_symm_apply S⟩)
      fun U hU ↦ ?_
    obtain ⟨hUne, hUinv⟩ := (Finset.mem_filter.mp hU).2
    have hU_eq : U = Finset.univ.filter (fun x : ι ↦ mk x ∈ U.image mk) := by
      have := congrArg Subtype.val
        ((Equiv.Perm.invariantFinsetEquivOrbitFinset σ).symm_apply_apply ⟨U, hUinv⟩)
      simpa [mk] using this.symm
    have hcard_U : #U = ∑ q ∈ U.image mk, w q := by
      have hbi : U = (U.image mk).biUnion (fun q ↦ Finset.univ.filter fun x : ι ↦ mk x = q) := by
        ext x
        conv_lhs => rw [hU_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h ↦ ⟨mk x, h, rfl⟩, fun ⟨q, hq, hqx⟩ ↦ hqx ▸ hq⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro q₁ _ q₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    have hle1 : 1 ≤ #(U.image mk) := Finset.card_pos.mpr (hUne.image mk)
    have hle2 : #(U.image mk) ≤ #U := Finset.card_image_le
    have hsign : (-1 : R) ^ (#U - 1) * (-1 : R) ^ (#U - #(U.image mk)) =
        (-1 : R) ^ (#(U.image mk) - 1) := by
      rw [← pow_add, show (#U - 1) + (#U - #(U.image mk)) =
          (#(U.image mk) - 1) + 2 * (#U - #(U.image mk)) by omega, pow_add, pow_mul]
      simp
    rw [mul_assoc, hsign, hcard_U, Nat.cast_sum]
  rw [hreidx]
  have hswap :
      ∑ S : Finset Q with S.Nonempty, (∑ q ∈ S, (w q : R)) * (-1 : R) ^ (#S - 1) =
        ∑ q : Q, (w q : R) * ∑ S : Finset Q with q ∈ S, (-1 : R) ^ (#S - 1) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun q ↦ Finset.univ.filter (q ∈ ·))]
    · refine Finset.sum_congr rfl fun q _ ↦ by rw [Finset.mul_sum]
    · intro S q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact ⟨fun ⟨_, hq⟩ ↦ hq, fun hq ↦ ⟨⟨q, hq⟩, hq⟩⟩
  rw [hswap]
  have hinner : ∀ q : Q,
      ∑ S : Finset Q with q ∈ S, (-1 : R) ^ (#S - 1) =
        if Fintype.card Q = 1 then 1 else 0 := by
    intro q
    have hbij :
        ∑ S : Finset Q with q ∈ S, (-1 : R) ^ (#S - 1) =
          ∑ T ∈ (Finset.univ.erase q).powerset, (-1 : R) ^ #T := by
      symm
      refine Finset.sum_bij (fun T _ ↦ insert q T) (fun _ _ ↦ by simp)
        (fun T₁ hT₁ T₂ hT₂ heq ↦ by
          have h1 : q ∉ T₁ := fun hq ↦ Finset.notMem_erase q _ (Finset.mem_powerset.mp hT₁ hq)
          have h2 : q ∉ T₂ := fun hq ↦ Finset.notMem_erase q _ (Finset.mem_powerset.mp hT₂ hq)
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase q) heq)
        (fun S hS ↦ ⟨S.erase q, Finset.mem_powerset.mpr
          (Finset.erase_subset_erase q (Finset.subset_univ S)),
          Finset.insert_erase (Finset.mem_filter.mp hS).2⟩)
        (fun T hT ↦ by
          rw [Finset.card_insert_of_notMem
            (fun h ↦ Finset.notMem_erase q _ (Finset.mem_powerset.mp hT h)), Nat.add_sub_cancel])
    rw [hbij, sum_powerset_neg_one_pow]
    have heq_iff : Finset.univ.erase q = ∅ ↔ Fintype.card Q = 1 := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
      have : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
      omega
    simp [heq_iff]
  simp_rw [hinner]
  by_cases hfc : σ.IsSpanningCycle
  · have hq1 : Fintype.card Q = 1 :=
      (Equiv.Perm.isSpanningCycle_iff_card_orbitQuotient_eq_one σ).mp hfc
    simp only [hfc, hq1, ↓reduceIte, mul_one, ← Nat.cast_sum]
    congr 1
    have hpart : (Finset.univ : Finset ι) =
        Finset.univ.biUnion (fun q : Q ↦ Finset.univ.filter fun x : ι ↦ mk x = q) := by
      ext x; simp
    calc
      ∑ q : Q, w q =
          #(Finset.univ.biUnion fun q : Q ↦ Finset.univ.filter fun x : ι ↦ mk x = q) := by
        rw [Finset.card_biUnion]
        intro q₁ _ q₂ _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      _ = Fintype.card ι := by rw [← hpart, Finset.card_univ]
  · have hq1 : Fintype.card Q ≠ 1 := fun h ↦
      hfc ((Equiv.Perm.isSpanningCycle_iff_card_orbitQuotient_eq_one σ).mpr h)
    simp [hfc, hq1]

/-- **Liu's inclusion-exclusion identity (1991)**: for every finite type `ι`, commutative ring `R`,
and square matrix `M : Matrix ι ι R`,
`(|ι| : R) * M.cyclicSum = ∑_{U ≠ ∅} |U| * (-1)^{|U| - 1} * det(M|_U) * perm(M|_{Uᶜ})`. -/
theorem card_mul_cyclicSum_eq_sum_det_mul_permanent (M : Matrix ι ι R) :
    (Fintype.card ι : R) * M.cyclicSum =
      ∑ U : Finset ι with U.Nonempty,
        (#U : R) * (-1 : R) ^ (#U - 1) *
          (M.submatrix ((↑) : U → ι) ((↑) : U → ι)).det *
          (M.submatrix ((↑) : (Uᶜ : Finset ι) → ι) ((↑) : (Uᶜ : Finset ι) → ι)).permanent := by
  have h1 :
      ∑ U : Finset ι with U.Nonempty,
          (#U : R) * (-1 : R) ^ (#U - 1) *
            (M.submatrix ((↑) : U → ι) ((↑) : U → ι)).det *
            (M.submatrix ((↑) : (Uᶜ : Finset ι) → ι) ((↑) : (Uᶜ : Finset ι) → ι)).permanent =
        ∑ U : Finset ι with U.Nonempty,
          ∑ σ : Equiv.Perm ι with (∀ x ∈ U, σ x ∈ U),
            (#U : R) * (-1 : R) ^ (#U - 1) *
              (-1 : R) ^ (#U -
                #(U.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)))) *
              ∏ i : ι, M (σ i) i := by
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [mul_assoc ((#U : R) * (-1 : R) ^ (#U - 1)), det_submatrix_mul_permanent_compl_eq_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]
  have hswap :
      ∑ U : Finset ι with U.Nonempty,
          ∑ σ : Equiv.Perm ι with (∀ x ∈ U, σ x ∈ U),
            (#U : R) * (-1 : R) ^ (#U - 1) *
              (-1 : R) ^ (#U -
                #(U.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι)))) *
              ∏ i : ι, M (σ i) i =
        ∑ σ : Equiv.Perm ι,
          (∑ U : Finset ι with (U.Nonempty ∧ ∀ x ∈ U, σ x ∈ U),
            (#U : R) * (-1 : R) ^ (#U - 1) *
              (-1 : R) ^ (#U -
                #(U.image (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) ι))))) *
          ∏ i : ι, M (σ i) i := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm' (fun U σ ↦ by simp)
  rw [hswap]
  simp_rw [inner_orbit_weight_sum, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum, cyclicSum_eq_sum_apply_left]

end LiuIdentity

/-! ### Uniform matrix and principal minor derivative identity -/

section PrincipalMinorDerivative

/-- The uniform matrix on a finite index set `ι` over a field `R`, with every entry equal to
`(Fintype.card ι : R)⁻¹`. -/
def uniformStochastic (ι : Type*) [Fintype ι] (R : Type*) [Field R] : Matrix ι ι R :=
  Matrix.of fun _ _ ↦ (Fintype.card ι : R)⁻¹

theorem uniformStochastic_def (ι : Type*) [Fintype ι] (R : Type*) [Field R] :
    uniformStochastic ι R = Matrix.of fun _ _ ↦ (Fintype.card ι : R)⁻¹ :=
  rfl

@[simp, grind =]
theorem uniformStochastic_apply {ι R : Type*} [Fintype ι] [Field R] (i j : ι) :
    uniformStochastic ι R i j = (Fintype.card ι : R)⁻¹ :=
  rfl

/-- On any nonempty finite type over a linearly ordered field, `uniformStochastic ι R` is doubly
stochastic. -/
theorem uniformStochastic_mem_doublyStochastic {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    uniformStochastic ι R ∈ doublyStochastic R ι := by
  have hpos : (0 : R) < (Fintype.card ι : R) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ inv_nonneg.mpr hpos.le, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [hpos.ne']

/-- Over any commutative ring `R`, the weighted alternating sum of nonempty principal minors of `M`
equals `-(d/dX det(I - X M))|_{X = 1}`. -/
theorem sum_card_neg_one_pow_mul_det_submatrix_eq_neg_eval_derivative {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] (M : Matrix ι ι R) :
    ∑ U : Finset ι with U.Nonempty,
        (#U : R) * (-1 : R) ^ (#U - 1) *
          (M.submatrix ((↑) : U → ι) ((↑) : U → ι)).det =
      -(Polynomial.derivative
        (Matrix.det (1 - (Polynomial.X : Polynomial R) • M.map Polynomial.C))).eval 1 := by
  let p : Polynomial R := Matrix.det (1 - (Polynomial.X : Polynomial R) • M.map Polynomial.C)
  have hp_eq : p = Matrix.det (1 + (Polynomial.X : Polynomial R) • (-M).map Polynomial.C) := by
    simp only [p, sub_eq_add_neg]
    congr 2
    rw [Matrix.map_neg Polynomial.C (map_neg Polynomial.C) M, smul_neg]
  have hcoeff : ∀ k : ℕ, p.coeff k =
      ∑ U ∈ (Finset.univ : Finset ι).powersetCard k,
        (-1 : R) ^ k * (M.submatrix ((↑) : U → ι) ((↑) : U → ι)).det := by
    intro k
    rw [hp_eq, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [show (-M).submatrix ((↑) : U → ι) ((↑) : U → ι) =
        -(M.submatrix ((↑) : U → ι) ((↑) : U → ι)) from rfl,
      Matrix.det_neg, Fintype.card_coe, (Finset.mem_powersetCard.mp hU).2]
  have hdeg : p.derivative.natDegree < Fintype.card ι + 1 := by
    have hp_le : p.natDegree ≤ Fintype.card ι :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hcoeff k, Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]
    exact lt_of_le_of_lt ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _))
      (Nat.lt_succ_of_le hp_le)
  have heval : p.derivative.eval 1 =
      ∑ j ∈ Finset.range (Fintype.card ι), p.coeff (j + 1) * ((j + 1 : ℕ) : R) := by
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ]
    have htop : p.derivative.coeff (Fintype.card ι) = 0 := by
      rw [Polynomial.coeff_derivative, hcoeff (Fintype.card ι + 1),
        Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, zero_mul]
    rw [htop, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_derivative, one_pow, mul_one, Nat.cast_add, Nat.cast_one]
  change _ = -p.derivative.eval 1
  rw [heval]
  simp_rw [hcoeff, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hpart :
      ∑ U : Finset ι with U.Nonempty,
          (#U : R) * (-1 : R) ^ (#U - 1) *
            (M.submatrix ((↑) : U → ι) ((↑) : U → ι)).det =
        ∑ j ∈ Finset.range (Fintype.card ι),
          ∑ U ∈ (Finset.univ : Finset ι).powersetCard (j + 1),
            (#U : R) * (-1 : R) ^ (#U - 1) *
              (M.submatrix ((↑) : U → ι) ((↑) : U → ι)).det := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun hU ↦ ⟨#U - 1,
          by have := Finset.card_pos.mpr hU; have := Finset.card_le_univ U; omega,
          by have := Finset.card_pos.mpr hU; omega⟩,
        fun ⟨_, _, hj⟩ ↦ Finset.card_pos.mp (by omega)⟩
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun U hU1 hU2 ↦
        hne (by have := (Finset.mem_powersetCard.mp hU1).2
                have := (Finset.mem_powersetCard.mp hU2).2; omega)
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun U hU ↦ ?_
  rw [(Finset.mem_powersetCard.mp hU).2, Nat.add_sub_cancel, pow_succ]
  ring

/-- If every row of `D` sums to `1`, then `(D - J) * J = 0` where `J = uniformStochastic ι R`. -/
theorem sub_uniformStochastic_mul_uniformStochastic {ι R : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] {D : Matrix ι ι R} (hD : D *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1)) :
    (D - uniformStochastic ι R) * uniformStochastic ι R = 0 := by
  have hn : (Fintype.card ι : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, uniformStochastic_apply, Matrix.zero_apply,
    ← Finset.sum_mul, Finset.sum_sub_distrib]
  have hrow : ∑ k : ι, D i k = 1 := by simpa [Matrix.mulVec, dotProduct] using congrFun hD i
  rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  ring

/-- The reverse characteristic polynomial of the rank-one uniform matrix `uniformStochastic ι R` is
`1 - X`. -/
theorem det_one_sub_X_smul_uniformStochastic {ι R : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Field R] [CharZero R] :
    Matrix.det (1 - (Polynomial.X : Polynomial R) • (uniformStochastic ι R).map Polynomial.C) =
      1 - Polynomial.X := by
  have hn : (Fintype.card ι : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let u : ι → Polynomial R := fun _ ↦ -Polynomial.X * Polynomial.C (Fintype.card ι : R)⁻¹
  let v : ι → Polynomial R := fun _ ↦ 1
  have hrank1 :
      1 - (Polynomial.X : Polynomial R) • (uniformStochastic ι R).map Polynomial.C =
        1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j; simp [u, v, Matrix.mul_apply, sub_eq_add_neg]
  rw [hrank1, Matrix.det_one_add_mul_comm, Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, u, v, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hC : (Fintype.card ι : Polynomial R) * Polynomial.C (Fintype.card ι : R)⁻¹ = 1 := by
    rw [← Polynomial.C_eq_natCast, ← map_mul, mul_inv_cancel₀ hn, map_one]
  calc
    1 + (Fintype.card ι : Polynomial R) * (-Polynomial.X * Polynomial.C (Fintype.card ι : R)⁻¹)
      = 1 - Polynomial.X * ((Fintype.card ι : Polynomial R) *
          Polynomial.C (Fintype.card ι : R)⁻¹) := by ring
    _ = 1 - Polynomial.X := by rw [hC, mul_one]

/-- Factorization `det (1 - X • D) = (1 - X) * det (1 - X • (D - J))` for any matrix `D` whose
row sums equal `1`. -/
theorem det_one_sub_X_smul_eq_one_sub_X_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Field R] [CharZero R] {D : Matrix ι ι R} (hD : D *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1)) :
    Matrix.det (1 - (Polynomial.X : Polynomial R) • D.map Polynomial.C) =
      (1 - Polynomial.X) *
        Matrix.det (1 - (Polynomial.X : Polynomial R) •
          (D - uniformStochastic ι R).map Polynomial.C) := by
  set J : Matrix ι ι R := uniformStochastic ι R
  set B : Matrix ι ι R := D - J
  have hBJ_X : B.map Polynomial.C * J.map Polynomial.C = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      sub_uniformStochastic_mul_uniformStochastic hD, map_zero]
  have hfac :
      1 - (Polynomial.X : Polynomial R) • D.map Polynomial.C =
        (1 - (Polynomial.X : Polynomial R) • B.map Polynomial.C) *
        (1 - (Polynomial.X : Polynomial R) • J.map Polynomial.C) := by
    have hD_split : D.map Polynomial.C = B.map Polynomial.C + J.map Polynomial.C := by
      ext i j; simp [B, sub_add_cancel]
    simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      hBJ_X, smul_zero, sub_zero, hD_split, smul_add, sub_sub]
  rw [hfac, Matrix.det_mul, det_one_sub_X_smul_uniformStochastic, mul_comm]

/-- For every matrix `D` on a nonempty finite index set over a characteristic-zero field with row
sums equal to `1`, the weighted alternating sum of nonempty principal minors of `D` equals
`det (1 - (D - J))`, where `J = uniformStochastic ι R`. -/
theorem sum_card_neg_one_pow_mul_det_submatrix_eq_det_one_sub {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field R] [CharZero R]
    {D : Matrix ι ι R} (hD : D *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1)) :
    ∑ U : Finset ι with U.Nonempty,
        (#U : R) * (-1 : R) ^ (#U - 1) *
          (D.submatrix ((↑) : U → ι) ((↑) : U → ι)).det =
      (1 - (D - uniformStochastic ι R)).det := by
  rw [sum_card_neg_one_pow_mul_det_submatrix_eq_neg_eval_derivative,
    det_one_sub_X_smul_eq_one_sub_X_mul hD]
  set q : Polynomial R :=
    Matrix.det (1 - (Polynomial.X : Polynomial R) • (D - uniformStochastic ι R).map Polynomial.C)
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X, zero_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_neg, Polynomial.eval_one, sub_self, zero_mul, add_zero, neg_one_mul, neg_neg]
  rw [show q.eval 1 = (Polynomial.evalRingHom (1 : R)) q from rfl, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, one_mul, Matrix.one_apply]
  split_ifs <;> simp

/-- Specialization of `sum_card_neg_one_pow_mul_det_submatrix_eq_det_one_sub` to doubly stochastic
matrices over a linearly ordered field. -/
theorem sum_card_neg_one_pow_mul_det_submatrix_eq_det_one_sub_of_mem_doublyStochastic
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {D : Matrix ι ι R} (hD : D ∈ doublyStochastic R ι) :
    ∑ U : Finset ι with U.Nonempty,
        (#U : R) * (-1 : R) ^ (#U - 1) *
          (D.submatrix ((↑) : U → ι) ((↑) : U → ι)).det =
      (1 - (D - uniformStochastic ι R)).det :=
  sum_card_neg_one_pow_mul_det_submatrix_eq_det_one_sub (mulVec_one_of_mem_doublyStochastic hD)

end PrincipalMinorDerivative

end Matrix

/-! ### Non-vacuity and concrete `Fin 2` / `Fin 3` witnesses -/

namespace Equiv.Perm

/-- Positive witness: the transposition `finRotate 2` on `Fin 2` is a full cycle. -/
theorem exists_isSpanningCycle_fin_two : ∃ σ : Perm (Fin 2), σ.IsSpanningCycle :=
  ⟨finRotate 2, isSpanningCycle_finRotate (by decide)⟩

/-- Negative witness: the identity permutation on `Fin 2` is not a full cycle. -/
theorem exists_not_isSpanningCycle_fin_two : ∃ σ : Perm (Fin 2), ¬ σ.IsSpanningCycle := by
  refine ⟨1, fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.2 0 1
  simp at hk

/-- Positive witness: `finRotate 3` on `Fin 3` is a full cycle. -/
theorem exists_isSpanningCycle_fin_three : ∃ σ : Perm (Fin 3), σ.IsSpanningCycle :=
  ⟨finRotate 3, isSpanningCycle_finRotate (by decide)⟩

/-- Negative witness: the transposition `swap 0 1` on `Fin 3` is not a full cycle. -/
theorem exists_not_isSpanningCycle_fin_three : ∃ σ : Perm (Fin 3), ¬ σ.IsSpanningCycle := by
  refine ⟨swap (0 : Fin 3) 1, fun h ↦ ?_⟩
  have h2 := (isSpanningCycle_iff_isCycle_and_support_eq_univ (by decide)).mp h
  exact (mem_supportFinset_iff.mp (h2.2.symm ▸ Finset.mem_univ (2 : Fin 3))) (by decide)

end Equiv.Perm

namespace Matrix

/-- Concrete `Fin 2` witness on `J₂ = uniformStochastic (Fin 2) ℝ`: verifies double stochasticity,
`cyclicSum = 1 / 4`, `pathSum = 1`, uniform bordering (`cyclicSum = 1 / 8`), and the principal
minor identity (`= 1`). -/
theorem uniformStochastic_fin_two_witness :
    let J := uniformStochastic (Fin 2) ℝ
    J ∈ doublyStochastic ℝ (Fin 2) ∧
      J.cyclicSum = 1 / 4 ∧
      J.pathSum = 1 ∧
      J.borderUniform ∈ doublyStochastic ℝ (Fin 3) ∧
      J.borderUniform.cyclicSum = 1 / 8 ∧
      (∑ U : Finset (Fin 2) with U.Nonempty,
          (#U : ℝ) * (-1 : ℝ) ^ (#U - 1) *
            (J.submatrix ((↑) : U → Fin 2) ((↑) : U → Fin 2)).det) = 1 := by
  intro J
  have hJ_ds : J ∈ doublyStochastic ℝ (Fin 2) := uniformStochastic_mem_doublyStochastic
  have hcyc : J.cyclicSum = 1 / 4 := by
    rw [cyclicSum_def]
    have hconst : ∀ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, J i (σ i) = (1 / 4 : ℝ) := fun σ ↦ by
      rw [Fin.prod_univ_two]; simp [J]; norm_num
    simp_rw [hconst]
    rw [Finset.sum_const, ← Fintype.card_subtype (p := Equiv.Perm.IsSpanningCycle (ι := Fin 2)),
      Equiv.Perm.card_isSpanningCycle (by decide)]
    norm_num
  have hpath : J.pathSum = 1 := by
    rw [pathSum_def]
    have hconst : ∀ σ : Equiv.Perm (Fin 2),
        ∏ j : Fin (2 - 1), J (σ ⟨j.val, by omega⟩) (σ ⟨j.val + 1, by omega⟩) = (1 / 2 : ℝ) :=
          fun _ ↦ by
      simp [J]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have hbord_ds : J.borderUniform ∈ doublyStochastic ℝ (Fin 3) :=
    borderUniform_mem_doublyStochastic (by decide) hJ_ds
  have hbord_cyc : J.borderUniform.cyclicSum = 1 / 8 := by
    rw [cyclicSum_borderUniform (by decide), hpath]; norm_num
  have hminor :
      (∑ U : Finset (Fin 2) with U.Nonempty,
          (#U : ℝ) * (-1 : ℝ) ^ (#U - 1) *
            (J.submatrix ((↑) : U → Fin 2) ((↑) : U → Fin 2)).det) = 1 := by
    rw [sum_card_neg_one_pow_mul_det_submatrix_eq_det_one_sub_of_mem_doublyStochastic hJ_ds]
    simp [J]
  exact ⟨hJ_ds, hcyc, hpath, hbord_ds, hbord_cyc, hminor⟩

/-- Concrete `Fin 3` witness on the 3-cycle permutation matrix `M = (finRotate 3).permMatrix ℝ`:
verifies double stochasticity, `cyclicSum = 1`, Liu's identity (`3 * cyclicSum = 3`), and the
principal minor derivative identity (`det (1 - (M - J₃)) = 3`). -/
theorem finRotate_permMatrix_fin_three_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := (finRotate 3).permMatrix ℝ
    M ∈ doublyStochastic ℝ (Fin 3) ∧
      M.cyclicSum = 1 ∧
      (∑ U : Finset (Fin 3) with U.Nonempty,
          (#U : ℝ) * (-1 : ℝ) ^ (#U - 1) *
            (M.submatrix ((↑) : U → Fin 3) ((↑) : U → Fin 3)).det *
            (M.submatrix ((↑) : (Uᶜ : Finset (Fin 3)) → Fin 3)
              ((↑) : (Uᶜ : Finset (Fin 3)) → Fin 3)).permanent) = 3 ∧
      (∑ U : Finset (Fin 3) with U.Nonempty,
          (#U : ℝ) * (-1 : ℝ) ^ (#U - 1) *
            (M.submatrix ((↑) : U → Fin 3) ((↑) : U → Fin 3)).det) = 3 := by
  intro M
  have hM_ds : M ∈ doublyStochastic ℝ (Fin 3) := permMatrix_mem_doublyStochastic
  have hM_entry : ∀ i j : Fin 3, M i j = if finRotate 3 i = j then (1 : ℝ) else 0 := by
    intro i j
    simp [M, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply]
  have hcyc : M.cyclicSum = 1 := by
    rw [cyclicSum_def]
    have hmem : finRotate 3 ∈ Finset.univ.filter (Equiv.Perm.IsSpanningCycle (ι := Fin 3)) := by
      simp [Equiv.Perm.isSpanningCycle_finRotate]
    rw [Finset.sum_eq_single (finRotate 3)]
    · rw [Fin.prod_univ_three]; simp [hM_entry]
    · intro σ _ hne
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, finRotate 3 i ≠ σ i := by
        by_contra h; push Not at h; exact hne (Equiv.ext fun i ↦ (h i).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hM_entry, hi, ↓reduceIte])
    · exact fun h ↦ (h hmem).elim
  have hliu :
      (∑ U : Finset (Fin 3) with U.Nonempty,
          (#U : ℝ) * (-1 : ℝ) ^ (#U - 1) *
            (M.submatrix ((↑) : U → Fin 3) ((↑) : U → Fin 3)).det *
            (M.submatrix ((↑) : (Uᶜ : Finset (Fin 3)) → Fin 3)
              ((↑) : (Uᶜ : Finset (Fin 3)) → Fin 3)).permanent) = 3 := by
    rw [← card_mul_cyclicSum_eq_sum_det_mul_permanent M, hcyc]; norm_num
  have hminor :
      (∑ U : Finset (Fin 3) with U.Nonempty,
          (#U : ℝ) * (-1 : ℝ) ^ (#U - 1) *
            (M.submatrix ((↑) : U → Fin 3) ((↑) : U → Fin 3)).det) = 3 := by
    rw [sum_card_neg_one_pow_mul_det_submatrix_eq_det_one_sub_of_mem_doublyStochastic hM_ds,
      Matrix.det_fin_three]
    have h0 : finRotate 3 0 = 1 := by decide
    have h1 : finRotate 3 1 = 2 := by decide
    have h2 : finRotate 3 2 = 0 := by decide
    simp only [Matrix.sub_apply, Matrix.one_apply, uniformStochastic_apply, hM_entry, h0, h1, h2,
      Fintype.card_fin]
    norm_num
  exact ⟨hM_ds, hcyc, hliu, hminor⟩

end Matrix
