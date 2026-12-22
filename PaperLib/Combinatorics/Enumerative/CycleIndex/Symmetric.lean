module

public import PaperLib.Combinatorics.Enumerative.CycleIndex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.RepresentationTheory.Symmetric.ClassSize

import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Sort
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Cycle.Power
import TauCeti.GroupTheory.Perm.Partition

/-!
# Cycle Indices of Symmetric Groups and Subset Actions

Cycle index theory of $\mathrm{Sym}(\alpha)$ and induced $r$-subset actions $\alpha^{(r)}$,
culminating in Palmer's partition-level algorithm and a verified computable evaluator.

## Main declarations

- `Nat.Partition.cycleMonomial`: cycle monomial $\prod_{k=1}^n y_k^{m_k(\mu)}$ of $\mu \vdash n$.
- `MulAction.unnormalizedCycleIndex_perm_eq_sum_partition`,
  `MulAction.cycleIndex_perm_eq_sum_partition`,
  `MulAction.cycleIndex_perm_eq_sum_partition_of_isConj`: conjugacy-class expansions via `zPart`.
- `Equiv.Perm.parts_partition_pow`, `Equiv.Perm.cycleExponents_pow_apply`,
  `Equiv.Perm.cycleMonomial_pow`, `Equiv.Perm.cycleExponents_pow_one_eq_sum_divisors`,
  `Equiv.Perm.cycleExponents_eq_moebius_sum`: power cycle lengths, divisor sums, and Möbius.
- `Set.powersetCard.toPerm_pow`, `Set.powersetCard.smul_eq_self_iff_sameCycle`,
  `Equiv.Perm.cycleExponents_powersetCard_one`: Palmer's fixed $r$-subset formula.
- `MulAction.palmerPartitions`, `MulAction.palmerZPart`, `MulAction.palmerPowerCounts`,
  `MulAction.palmerFixedCount`, `MulAction.palmerCycleCounts`, `MulAction.palmerCycleIndex`,
  `MulAction.cycleIndex_perm_powersetCard_eq_palmer`, `MulAction.palmerUnnormalizedEval`,
  `MulAction.eval_cycleIndex_perm_powersetCard_eq_palmer`: fast computable Palmer evaluator.
- `MulAction.cycleIndex_perm_fin_four_powersetCard_two`,
  `Equiv.Perm.cycleExponents_pow_zero_ne_sum_divisors`: $S_4$ and $m = 0$ sharpness witnesses.

## References

* Arjun Maniyar, *Enumeration of $n$-plexes*, arXiv:2601.04258 (2026) (source licensed under CC
  BY 4.0).
-/

public section

private theorem prod_attach_Icc_pow_count_parts {M : Type*} [CommMonoid M] (n : ℕ)
    (m : Multiset ℕ) (hm : ∀ k ∈ m, k ∈ Finset.Icc 1 n) (f : ∀ k : ℕ, 0 < k → M) :
    ∏ k ∈ (Finset.Icc 1 n).attach, (f k.val (Finset.mem_Icc.mp k.property).1) ^ (m.count k.val) =
      (m.map fun k ↦ if hk : 0 < k then f k hk else 1).prod := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha := hm a (Multiset.mem_cons_self a m); have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
    simp only [Multiset.count_cons, pow_add, Finset.prod_mul_distrib,
      ih fun k hk ↦ hm k (Multiset.mem_cons_of_mem hk), Multiset.map_cons, Multiset.prod_cons,
      dite_eq_left ha0]
    have hsingle : ∏ k ∈ (Finset.Icc 1 n).attach,
        (f k.val (Finset.mem_Icc.mp k.property).1) ^ (if k.val = a then 1 else 0) = f a ha0 := by
      rw [Finset.prod_eq_single ⟨a, ha⟩]
      · simp
      · intro k _ hk; simp [show k.val ≠ a from fun heq ↦ hk (Subtype.ext heq)]
      · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
    rw [hsingle, mul_comm]

namespace Nat.Partition

/-- The cycle monomial $\prod_{k=1}^n y_k^{m_k(\mu)}$ in `MvPolynomial ℕ+ R` attached to an
integer partition `μ : n.Partition`. -/
noncomputable def cycleMonomial (R : Type*) [CommSemiring R] {n : ℕ} (μ : n.Partition) :
    MvPolynomial ℕ+ R :=
  ∏ k ∈ (Finset.Icc 1 n).attach,
    (MvPolynomial.X (Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1) : MvPolynomial ℕ+ R) ^
      (μ.parts.count k.val)

/-- Definitional unfolding of `Nat.Partition.cycleMonomial`. -/
theorem cycleMonomial_def (R : Type*) [CommSemiring R] {n : ℕ} (μ : n.Partition) :
    μ.cycleMonomial R =
      ∏ k ∈ (Finset.Icc 1 n).attach,
        (MvPolynomial.X (Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1) : MvPolynomial ℕ+ R) ^
          (μ.parts.count k.val) := by rfl

/-- The partition cycle monomial of `σ.partition` equals `Equiv.Perm.cycleMonomial R σ`. -/
theorem cycleMonomial_partition_eq (R : Type*) [CommSemiring R] {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Equiv.Perm α) :
    σ.partition.cycleMonomial R = Equiv.Perm.cycleMonomial R σ := by
  rw [cycleMonomial_def, Equiv.Perm.cycleMonomial_def]

/-- `Nat.Partition.cycleMonomial` expressed as a product over `μ.parts`. -/
theorem cycleMonomial_eq_prod_parts (R : Type*) [CommSemiring R] {n : ℕ} (μ : n.Partition) :
    μ.cycleMonomial R =
      (μ.parts.map fun k ↦
        if hk : 0 < k then (MvPolynomial.X (Nat.toPNat k hk) : MvPolynomial ℕ+ R) else 1).prod := by
  rw [cycleMonomial_def]
  exact prod_attach_Icc_pow_count_parts n μ.parts
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨μ.parts_pos hk, μ.le_of_mem_parts hk⟩)
    (fun k hk ↦ (MvPolynomial.X (Nat.toPNat k hk) : MvPolynomial ℕ+ R))

/-- Partitions with equal part multisets have equal cycle monomials, even across distinct totals. -/
theorem cycleMonomial_eq_of_parts_eq (R : Type*) [CommSemiring R] {m n : ℕ}
    {μ : m.Partition} {ν : n.Partition} (h : μ.parts = ν.parts) :
    μ.cycleMonomial R = ν.cycleMonomial R := by
  rw [cycleMonomial_eq_prod_parts, cycleMonomial_eq_prod_parts, h]

/-- Base change along a ring homomorphism preserves `Nat.Partition.cycleMonomial`. -/
@[simp]
theorem cycleMonomial_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {n : ℕ} (μ : n.Partition) :
    MvPolynomial.map f (μ.cycleMonomial R) = μ.cycleMonomial S := by
  simp [cycleMonomial_def, map_prod]

/-- Evaluating `Nat.Partition.cycleMonomial R μ` at `x : ℕ+ → R`. -/
@[simp]
theorem eval_cycleMonomial {R : Type*} [CommSemiring R] {n : ℕ} (x : ℕ+ → R)
    (μ : n.Partition) :
    MvPolynomial.eval x (μ.cycleMonomial R) =
      ∏ k ∈ (Finset.Icc 1 n).attach,
        x (Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1) ^ (μ.parts.count k.val) := by
  simp [cycleMonomial_def, MvPolynomial.eval_pow]

end Nat.Partition

namespace Equiv.Perm

private theorem sum_Icc_count_smul {M : Type*} [AddCommMonoid M] (n : ℕ) (m : Multiset ℕ)
    (hm : ∀ k ∈ m, k ∈ Finset.Icc 1 n) (g : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 n, m.count k • g k = (m.map g).sum := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha := hm a (Multiset.mem_cons_self a m)
    simp only [Multiset.count_cons, add_smul, Finset.sum_add_distrib,
      ih fun k hk ↦ hm k (Multiset.mem_cons_of_mem hk), Multiset.map_cons, Multiset.sum_cons]
    rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk]) (fun h ↦ (h ha).elim)]
    simp [add_comm]

private theorem multiset_count_sum {α : Type*} [DecidableEq α] (M : Multiset (Multiset α))
    (a : α) : M.sum.count a = (M.map fun s ↦ s.count a).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons s M ih => simp [Multiset.count_add, ih]

private theorem parts_partition_eq_map_card_orbit {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) [Fintype (Quotient (SameCycle.setoid σ))] :
    σ.partition.parts =
      (Finset.univ : Finset (Quotient (SameCycle.setoid σ))).val.map
        (fun O ↦ Nat.card {x : α // Quotient.mk (SameCycle.setoid σ) x = O}) := by
  classical
  let π : α → Quotient (SameCycle.setoid σ) := Quotient.mk (SameCycle.setoid σ)
  rw [← fullCycleType_def, fullCycleType_eq_map_card_filter σ π
    (fun x y ↦ (Quotient.eq (r := SameCycle.setoid σ)).symm)]
  have himg : @Finset.image α (Quotient (SameCycle.setoid σ))
      (Classical.decEq _) π Finset.univ = Finset.univ := by
    ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ Quotient.mk_surjective q⟩
  rw [himg]; refine Multiset.map_congr rfl fun O _ ↦ ?_
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl α) fun x ↦ by simp [π])

private theorem parts_partition_pow_of_forall_sameCycle {C : Type*} [Fintype C] [DecidableEq C]
    (ρ : Perm C) {x₀ : C} (hρ : ∀ y : C, ρ.SameCycle x₀ y) (m : ℕ) :
    (ρ ^ m).partition.parts =
      Multiset.replicate (Nat.gcd m (Fintype.card C))
        (Fintype.card C / Nat.gcd m (Fintype.card C)) := by
  set k := Fintype.card C; have hkpos : 0 < k := Fintype.card_pos_iff.mpr ⟨x₀⟩
  rcases Nat.lt_trichotomy k 1 with hlt | hk1 | hgt
  · omega
  · have hsub : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hk1.le
    rw [Subsingleton.elim (ρ ^ m) 1, parts_partition_one]
    change Multiset.replicate k 1 = Multiset.replicate (m.gcd k) (k / m.gcd k); simp [hk1]
  · have hx₀ : ρ x₀ ≠ x₀ := fun hfix ↦ by
      have hsub : Subsingleton C := ⟨fun a b ↦
        ((hρ a).eq_of_left hfix).symm.trans ((hρ b).eq_of_left hfix)⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub; omega
    have hcyc : ρ.IsCycle := ⟨x₀, hx₀, fun y _ ↦ hρ y⟩
    have hsupp : ρ.supportFinset = Finset.univ := Finset.eq_univ_of_forall fun y ↦
      mem_supportFinset_iff.mpr fun hy ↦ hx₀ ((hρ y).eq_of_right hy ▸ hy)
    have hcard : ρ.supportFinset.card = k := by rw [hsupp, Finset.card_univ]
    by_cases hdvd : k ∣ m
    · rw [orderOf_dvd_iff_pow_eq_one.mp (by rwa [hcyc.orderOf, hcard]), parts_partition_one,
        Nat.gcd_eq_right hdvd, Nat.div_self hkpos]
    · have hsp : (ρ ^ m).supportFinset = Finset.univ := by
        rw [hcyc.supportFinset_pow_eq_iff.mpr (by rwa [hcyc.orderOf, hcard]), hsupp]
      rw [parts_partition_eq_cycleType hsp, hcyc.cycleType_pow_of_not_dvd (hcard ▸ hdvd),
        hcard, Nat.gcd_comm]

private theorem fullCycleType_subtypePerm_pow_orbit {α : Type*} (σ : Perm α) (m : ℕ) (x₀ : α)
    {inst : Fintype {x : α // Quotient.mk (SameCycle.setoid σ) x = ⟦x₀⟧}}
    {instDec : DecidableEq {x : α // Quotient.mk (SameCycle.setoid σ) x = ⟦x₀⟧}}
    (hπσ : ∀ x, Quotient.mk (SameCycle.setoid σ) (σ x) = Quotient.mk (SameCycle.setoid σ) x)
    (hπpow : ∀ x, Quotient.mk (SameCycle.setoid σ) ((σ ^ m) x) =
      Quotient.mk (SameCycle.setoid σ) x) :
    @fullCycleType _ inst instDec ((σ ^ m).subtypePerm
      (p := fun x ↦ Quotient.mk (SameCycle.setoid σ) x = ⟦x₀⟧) fun x ↦ by rw [hπpow]) =
      let k := Nat.card {x : α // Quotient.mk (SameCycle.setoid σ) x = ⟦x₀⟧}
      Multiset.replicate (Nat.gcd m k) (k / Nat.gcd m k) := by
  let S := {x : α // Quotient.mk (SameCycle.setoid σ) x = ⟦x₀⟧}
  let ρ : Perm S := σ.subtypePerm (p := fun x ↦ Quotient.mk (SameCycle.setoid σ) x = ⟦x₀⟧)
    fun x ↦ by rw [hπσ]
  have hsub_pow : (σ ^ m).subtypePerm
      (p := fun x ↦ Quotient.mk (SameCycle.setoid σ) x = ⟦x₀⟧) (fun x ↦ by rw [hπpow]) =
      ρ ^ m := by
    induction m with
    | zero => ext ⟨x, hx⟩; rfl
    | succ k ih =>
      have hkpow : ∀ x, Quotient.mk (SameCycle.setoid σ) ((σ ^ k) x) =
          Quotient.mk (SameCycle.setoid σ) x :=
        fun x ↦ Quotient.sound (sameCycle_pow_left.mpr SameCycle.rfl)
      ext ⟨x, hx⟩; simp only [pow_succ, mul_apply, subtypePerm_apply, Subtype.coe_mk]
      exact congrArg (fun p : Perm S ↦ (p ⟨σ x, (hπσ x).trans hx⟩ : α)) (ih hkpow)
  have hsingle : ∀ y : S, ρ.SameCycle ⟨x₀, rfl⟩ y := fun ⟨y, hy⟩ ↦ by
    rw [sameCycle_subtypePerm]; exact Quotient.exact hy.symm
  rw [hsub_pow, @fullCycleType_def _ inst instDec,
    @parts_partition_pow_of_forall_sameCycle _ inst instDec ρ ⟨x₀, rfl⟩ hsingle m,
    @Nat.card_eq_fintype_card _ inst]

/-- The cycle lengths of `σ ^ m` (including fixed points) are obtained by splitting every
`k`-cycle of `σ` into `gcd m k` cycles of length `k / gcd m k`. -/
theorem parts_partition_pow {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (m : ℕ) :
    (σ ^ m).partition.parts =
      (σ.partition.parts.map fun k ↦
        Multiset.replicate (Nat.gcd m k) (k / Nat.gcd m k)).sum := by
  classical
  rcases eq_or_ne m 0 with rfl | hm
  · rw [pow_zero, parts_partition_one]
    have hsum_rep : ∀ M : Multiset ℕ, (∀ k ∈ M, 0 < k) →
        (M.map fun k ↦ Multiset.replicate (Nat.gcd 0 k) (k / Nat.gcd 0 k)).sum =
          Multiset.replicate M.sum 1 := fun M hM ↦ by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a M ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Nat.gcd_zero_left,
          Nat.div_self (hM a (Multiset.mem_cons_self a M)),
          ih fun k hk ↦ hM k (Multiset.mem_cons_of_mem hk), Multiset.sum_cons,
          Multiset.replicate_add]
    rw [hsum_rep σ.partition.parts (fun _ hk ↦ σ.partition.parts_pos hk), σ.partition.parts_sum]
  · let π : α → Quotient (SameCycle.setoid σ) := Quotient.mk (SameCycle.setoid σ)
    have hπσ : ∀ x, π (σ x) = π x := fun x ↦ Quotient.sound (sameCycle_apply_left.mpr SameCycle.rfl)
    have hπpow : ∀ x, π ((σ ^ m) x) = π x :=
      fun x ↦ Quotient.sound (sameCycle_pow_left.mpr SameCycle.rfl)
    have hfib := fullCycleType_eq_sum_subtypePerm (σ ^ m) π hπpow
    rw [fullCycleType_def] at hfib
    rw [hfib, parts_partition_eq_map_card_orbit σ, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    induction O using Quotient.inductionOn with
    | _ x₀ => exact fullCycleType_subtypePerm_pow_orbit σ m x₀ hπσ hπpow

/-- The cycle exponents of `σ ^ m` expressed in terms of those of `σ`: each `k`-cycle of `σ`
splits into `gcd m k` cycles of length `k / gcd m k`. -/
theorem cycleExponents_pow_apply {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (m : ℕ)
    (ℓ : ℕ+) :
    cycleExponents (σ ^ m) ℓ =
      ∑ k ∈ Finset.Icc 1 (Fintype.card α),
        if hk : 0 < k then
          if k / Nat.gcd m k = (ℓ : ℕ) then
            Nat.gcd m k * cycleExponents σ (Nat.toPNat k hk)
          else 0
        else 0 := by
  rw [cycleExponents_apply, parts_partition_pow, multiset_count_sum, Multiset.map_map]
  have hmap : (σ.partition.parts.map ((fun s : Multiset ℕ ↦ s.count (ℓ : ℕ)) ∘
      (fun k ↦ Multiset.replicate (Nat.gcd m k) (k / Nat.gcd m k)))).sum =
      (σ.partition.parts.map fun k ↦ if k / Nat.gcd m k = (ℓ : ℕ) then Nat.gcd m k else 0).sum :=
    congrArg Multiset.sum (Multiset.map_congr rfl fun k _ ↦ by simp [Multiset.count_replicate])
  rw [hmap, ← sum_Icc_count_smul (Fintype.card α) σ.partition.parts
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨σ.partition.parts_pos hk, σ.partition.le_of_mem_parts hk⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
  rw [dite_eq_left hk0, smul_eq_mul, cycleExponents_apply]; dsimp only [Nat.toPNat]
  split_ifs <;> simp [mul_comm]

/-- The cycle monomial of `σ ^ m` written as a product over the cycle lengths of `σ`. -/
theorem cycleMonomial_pow (R : Type*) [CommSemiring R] {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (m : ℕ) :
    cycleMonomial R (σ ^ m) =
      ∏ k ∈ (Finset.Icc 1 (Fintype.card α)).attach,
        (MvPolynomial.X (Nat.toPNat (k.val / Nat.gcd m k.val)
          (Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp k.property).1 (Nat.gcd_dvd_right m k.val))
            (Nat.gcd_pos_of_pos_right m (Finset.mem_Icc.mp k.property).1))) : MvPolynomial ℕ+ R) ^
          (Nat.gcd m k.val * σ.partition.parts.count k.val) := by
  classical
  rw [cycleMonomial_eq_prod_parts, parts_partition_pow]
  have hprod_sum : ∀ M : Multiset (Multiset ℕ), ∀ f : ℕ → MvPolynomial ℕ+ R,
      (M.sum.map f).prod = (M.map fun s ↦ (s.map f).prod).prod := fun M f ↦ by
    induction M using Multiset.induction_on with
    | empty => simp | cons s M ih => simp [Multiset.map_add, ih]
  rw [hprod_sum, Multiset.map_map]
  let g : ∀ k : ℕ, 0 < k → MvPolynomial ℕ+ R := fun k hk ↦ (MvPolynomial.X (Nat.toPNat
    (k / Nat.gcd m k) (Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right m k))
      (Nat.gcd_pos_of_pos_right m hk))) : MvPolynomial ℕ+ R) ^ Nat.gcd m k
  have hprod_rep : (σ.partition.parts.map ((fun s : Multiset ℕ ↦ (s.map fun j ↦
      if hj : 0 < j then (MvPolynomial.X (Nat.toPNat j hj) : MvPolynomial ℕ+ R) else 1).prod) ∘
      (fun k ↦ Multiset.replicate (Nat.gcd m k) (k / Nat.gcd m k)))).prod =
      (σ.partition.parts.map fun k ↦ if hk : 0 < k then g k hk else 1).prod :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun k hk ↦ by
      have hk0 := σ.partition.parts_pos hk
      have hdiv0 := Nat.div_pos (Nat.le_of_dvd hk0 (Nat.gcd_dvd_right m k))
        (Nat.gcd_pos_of_pos_right m hk0)
      simp only [Function.comp_def, Multiset.map_replicate, dite_eq_left hk0, dite_eq_left hdiv0,
        Multiset.prod_replicate, g])
  rw [hprod_rep, ← prod_attach_Icc_pow_count_parts (Fintype.card α) σ.partition.parts
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨σ.partition.parts_pos hk, σ.partition.le_of_mem_parts hk⟩) g]
  refine Finset.prod_congr rfl fun k _ ↦ ?_; simp [g, pow_mul]

private theorem div_gcd_eq_one_iff_dvd {m k : ℕ} (hk : 0 < k) :
    k / Nat.gcd m k = 1 ↔ k ∣ m :=
  ⟨fun h ↦ by
    have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
    rw [h, mul_one] at hmul; exact hmul ▸ Nat.gcd_dvd_left m k,
  fun hdvd ↦ by rw [Nat.gcd_eq_right hdvd, Nat.div_self hk]⟩

/-- For `0 < m`, the number of fixed points of `τ ^ m` is `∑_{d ∣ m} d · j_d(τ)`. -/
theorem cycleExponents_pow_one_eq_sum_divisors {β : Type*} [Fintype β] [DecidableEq β]
    (τ : Perm β) {m : ℕ} (hm : 0 < m) :
    cycleExponents (τ ^ m) 1 =
      ∑ d ∈ m.divisors, if hd : 0 < d then d * cycleExponents τ (Nat.toPNat d hd) else 0 := by
  rw [cycleExponents_pow_apply]
  have hcongr : ∑ k ∈ Finset.Icc 1 (Fintype.card β),
      (if hk : 0 < k then if k / Nat.gcd m k = ((1 : ℕ+) : ℕ) then
        Nat.gcd m k * cycleExponents τ (Nat.toPNat k hk) else 0 else 0) =
      ∑ k ∈ (Finset.Icc 1 (Fintype.card β)).filter (· ∣ m),
        if hk : 0 < k then k * cycleExponents τ (Nat.toPNat k hk) else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    rw [dite_eq_left hk0, dite_eq_left hk0, PNat.val_ofNat]
    by_cases hdvd : k ∣ m
    · simp [hdvd, Nat.gcd_eq_right hdvd, Nat.div_self hk0]
    · simp [hdvd, show k / Nat.gcd m k ≠ 1 from fun h ↦ hdvd ((div_gcd_eq_one_iff_dvd hk0).mp h)]
  rw [hcongr]; refine Finset.sum_subset ?_ fun d hd hnot ↦ ?_
  · intro d hd; rw [Finset.mem_filter, Finset.mem_Icc] at hd
    exact Nat.mem_divisors.mpr ⟨hd.2, hm.ne'⟩
  · have hd_dvd := (Nat.mem_divisors.mp hd).1; have hd0 := Nat.pos_of_dvd_of_pos hd_dvd hm
    rw [dite_eq_left hd0, cycleExponents_apply, show (Nat.toPNat d hd0 : ℕ) = d from rfl]
    have hgt : Fintype.card β < d := by
      rw [Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
      by_contra hle; exact hnot ⟨hd0, Nat.le_of_not_lt hle⟩ hd_dvd
    rw [Multiset.count_eq_zero.mpr fun hmem ↦
      Nat.not_lt.mpr (τ.partition.le_of_mem_parts hmem) hgt, mul_zero]

/-- Recursive divisor form for `0 < m`:
`j_1(τ^m) = m · j_m(τ) + ∑_{d ∈ m.properDivisors} d · j_d(τ)`. -/
theorem cycleExponents_pow_one_eq_mul_add_sum_properDivisors {β : Type*} [Fintype β]
    [DecidableEq β] (τ : Perm β) {m : ℕ} (hm : 0 < m) :
    cycleExponents (τ ^ m) 1 =
      m * cycleExponents τ (Nat.toPNat m hm) +
        ∑ d ∈ m.properDivisors,
          if hd : 0 < d then d * cycleExponents τ (Nat.toPNat d hd) else 0 := by
  rw [cycleExponents_pow_one_eq_sum_divisors τ hm, ← Nat.insert_self_properDivisors hm.ne',
    Finset.sum_insert (fun h ↦ (Nat.mem_properDivisors.mp h).2.false), dite_eq_left hm]

/-- Möbius inversion for permutation cycle exponents: for `0 < m`,
`m · j_m(τ) = ∑_{(d, q) : d * q = m} μ(d) · j_1(τ^q)`. -/
theorem cycleExponents_eq_moebius_sum {β : Type*} [Fintype β] [DecidableEq β] (τ : Perm β)
    {m : ℕ} (hm : 0 < m) :
    (m : ℤ) * (cycleExponents τ (Nat.toPNat m hm) : ℤ) =
      ∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (cycleExponents (τ ^ x.2) 1 : ℤ) := by
  let f : ℕ → ℤ := fun d ↦
    if hd : 0 < d then (d : ℤ) * (cycleExponents τ (Nat.toPNat d hd) : ℤ) else 0
  have hsum : ∀ n > 0, ∑ i ∈ n.divisors, f i = (cycleExponents (τ ^ n) 1 : ℤ) := fun n hn ↦ by
    have hcast : (cycleExponents (τ ^ n) 1 : ℤ) = ∑ d ∈ n.divisors,
        ((if hd : 0 < d then d * cycleExponents τ (Nat.toPNat d hd) else 0 : ℕ) : ℤ) := by
      exact_mod_cast cycleExponents_pow_one_eq_sum_divisors τ hn
    rw [hcast]; refine Finset.sum_congr rfl fun d _ ↦ ?_; simp only [f]; split_ifs <;> simp
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (f := f)).mp hsum m hm
  rw [show f m = (m : ℤ) * (cycleExponents τ (Nat.toPNat m hm) : ℤ) by simp [f, hm]] at hinv
  rw [← hinv]; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [smul_eq_mul]

end Equiv.Perm

namespace Set.powersetCard

open scoped Pointwise in
/-- The induced action of `g ^ m` on `Set.powersetCard α r` is the `m`-th power of the induced
permutation of `g`. -/
theorem toPerm_pow {G α : Type*} [Group G] [MulAction G α] [DecidableEq α] {r : ℕ}
    (g : G) (m : ℕ) :
    (MulAction.toPerm (g ^ m) : Equiv.Perm (Set.powersetCard α r)) =
      (MulAction.toPerm g : Equiv.Perm (Set.powersetCard α r)) ^ m :=
  map_pow (MulAction.toPermHom G (Set.powersetCard α r)) g m

open scoped Pointwise in
/-- An `r`-element subset `s` is fixed by `σ : Equiv.Perm α` if and only if `s` is a union of
cycles of `σ`. -/
theorem smul_eq_self_iff_sameCycle {α : Type*} [DecidableEq α] {r : ℕ} (σ : Equiv.Perm α)
    (s : Set.powersetCard α r) :
    σ • s = s ↔ ∀ x ∈ (s : Finset α), ∀ y, σ.SameCycle x y → y ∈ (s : Finset α) := by
  constructor
  · intro hs x hx y hxy; obtain ⟨i, rfl⟩ := hxy
    have hpow : (σ ^ i) • s = s := Subgroup.zpow_mem (MulAction.stabilizer (Equiv.Perm α) s) hs i
    have hmem : (σ ^ i) • x ∈ (((σ ^ i) • s : Set.powersetCard α r) : Finset α) := by
      rw [coe_smul]; exact Finset.smul_mem_smul_finset hx
    rwa [hpow] at hmem
  · intro h; apply Subtype.ext; rw [coe_smul]; ext y; rw [Finset.mem_smul_finset]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ h z hz y ⟨1, by simpa using hy⟩,
      fun hy ↦ ⟨σ⁻¹ y, h y hy (σ⁻¹ y) ⟨-1, by simp⟩, by simp⟩⟩

end Set.powersetCard

namespace Equiv.Perm

private theorem count_map_finset_val {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    (s.val.map f).count k = (s.filter fun q ↦ f q = k).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.insert_val_of_notMem has, Multiset.map_cons, Multiset.count_cons, ih,
      Finset.filter_insert]
    by_cases hfa : f a = k
    · have ha_not : a ∉ s.filter fun q ↦ f q = k := fun h ↦ has (Finset.mem_filter.mp h).1
      simp [hfa, Finset.card_insert_of_notMem ha_not]
    · simp [hfa, Ne.symm hfa]

private theorem card_finset_sum_len_eq {Q : Type*} [Fintype Q] (len : Q → ℕ)
    (hlen : ∀ q, 0 < len q) (r : ℕ) :
    Fintype.card {T : Finset Q // ∑ q ∈ T, len q = r} =
      ∑ μ : Nat.Partition r, ∏ k ∈ Finset.Icc 1 r,
        (Finset.univ.filter fun q ↦ len q = k).card.choose (μ.parts.count k) := by
  classical
  let toPart : {T : Finset Q // ∑ q ∈ T, len q = r} → Nat.Partition r := fun T ↦
    { parts := T.val.val.map len
      parts_pos := fun {i} hi ↦ by obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hi; exact hlen q
      parts_sum := by simpa [← Finset.sum_eq_multiset_sum] using T.property }
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv toPart), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  let Qk (k : ℕ) : Finset Q := Finset.univ.filter fun q ↦ len q = k
  let e2 : {T : {T : Finset Q // ∑ q ∈ T, len q = r} // toPart T = μ} ≃
      ((k : ↥(Finset.Icc 1 r)) → ↥((Qk k.val).powersetCard (μ.parts.count k.val))) :=
    { toFun := fun T k ↦
        ⟨T.val.val.filter fun q ↦ len q = k.val, Finset.mem_powersetCard.mpr ⟨fun q hq ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, by
          rw [← count_map_finset_val, show T.val.val.val.map len = μ.parts from
            congrArg Nat.Partition.parts T.property]⟩⟩
      invFun := fun f ↦
        let U := (Finset.Icc 1 r).attach.biUnion fun k ↦ (f k).val
        have hfk : ∀ k q, q ∈ (f k).val → len q = k.val := fun k q hq ↦
          (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f k).property).1 hq)).2
        have hfilt : ∀ m : ℕ, (U.filter fun q ↦ len q = m).card = μ.parts.count m := fun m ↦ by
          by_cases hm : m ∈ Finset.Icc 1 r
          · have hsub : U.filter (fun q ↦ len q = m) = (f ⟨m, hm⟩).val := by
              ext q; simp only [U, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach,
                true_and]
              refine ⟨fun ⟨⟨k, hqk⟩, hl⟩ ↦ ?_, fun hq ↦ ⟨⟨⟨m, hm⟩, hq⟩, hfk ⟨m, hm⟩ q hq⟩⟩
              exact (Subtype.ext ((hfk k q hqk).symm.trans hl) : k = ⟨m, hm⟩) ▸ hqk
            rw [hsub, (Finset.mem_powersetCard.mp (f ⟨m, hm⟩).property).2]
          · have hempty : U.filter (fun q ↦ len q = m) = ∅ := by
              ext q; simp only [U, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach,
                true_and, Finset.notMem_empty, iff_false]
              rintro ⟨⟨k, hqk⟩, hl⟩; exact hm ((hl ▸ hfk k q hqk) ▸ k.property)
            rw [hempty, Finset.card_empty, Multiset.count_eq_zero.mpr fun hmem ↦
              hm (Finset.mem_Icc.mpr ⟨μ.parts_pos hmem, μ.le_of_mem_parts hmem⟩)]
        have hsum : U.val.map len = μ.parts :=
          Multiset.ext.mpr fun m ↦ by rw [count_map_finset_val, hfilt m]
        ⟨⟨U, by simpa [← Finset.sum_eq_multiset_sum, μ.parts_sum] using
          congrArg Multiset.sum hsum⟩, Nat.Partition.ext hsum⟩
      left_inv := fun T ↦ by
        ext q; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_filter]
        refine ⟨fun ⟨_, hq, _⟩ ↦ hq, fun hq ↦ ?_⟩
        have hmem : len q ∈ μ.parts := by
          rw [← congrArg Nat.Partition.parts T.property]; exact Multiset.mem_map.mpr ⟨q, hq, rfl⟩
        exact ⟨⟨len q, Finset.mem_Icc.mpr ⟨μ.parts_pos hmem, μ.le_of_mem_parts hmem⟩⟩, hq, rfl⟩
      right_inv := fun f ↦ by
        ext k q; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and]
        refine ⟨fun ⟨⟨j, hqj⟩, hq⟩ ↦ ?_, fun hq ↦ ⟨⟨k, hq⟩,
          (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f k).property).1 hq)).2⟩⟩
        have hjq : len q = j.val :=
          (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f j).property).1 hqj)).2
        exact (Subtype.ext (hjq.symm.trans hq) : j = k) ▸ hqj }
  rw [Fintype.card_congr e2, Fintype.card_pi, Finset.prod_coe_sort_eq_attach]
  simp only [Fintype.card_coe, Finset.card_powersetCard]
  exact Finset.prod_attach (Finset.Icc 1 r) fun k ↦ (Qk k).card.choose (μ.parts.count k)

/-- **Palmer's fixed-subset formula**: the number of $r$-element subsets of $\alpha$ fixed by
$\sigma \in \mathrm{Sym}(\alpha)$ equals
$\sum_{\mu \vdash r} \prod_{k=1}^r \binom{j_k(\sigma)}{m_k(\mu)}$. -/
theorem cycleExponents_powersetCard_one {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (r : ℕ) :
    cycleExponents (MulAction.toPerm σ : Perm (Set.powersetCard α r)) 1 =
      ∑ μ : Nat.Partition r, ∏ k ∈ Finset.Icc 1 r,
        if hk : 0 < k then (cycleExponents σ (Nat.toPNat k hk)).choose (μ.parts.count k)
        else 1 := by
  classical
  let τ : Perm (Set.powersetCard α r) := MulAction.toPerm σ
  rw [show cycleExponents τ 1 = Fintype.card {s : Set.powersetCard α r // τ s = s} by
    rw [cycleExponents_apply, PNat.val_ofNat, ← Equiv.Perm.fullCycleType_def,
      Equiv.Perm.count_one_fullCycleType_eq_card_filter, ← Fintype.card_subtype]]
  let len : Quotient (SameCycle.setoid σ) → ℕ :=
    fun q ↦ Nat.card {x : α // Quotient.mk (SameCycle.setoid σ) x = q}
  have hlen_pos : ∀ q, 0 < len q := fun q ↦ Quotient.inductionOn q fun x ↦
    Nat.card_pos_iff.mpr ⟨⟨x, rfl⟩, inferInstance⟩
  have hcard_union : ∀ T : Finset (Quotient (SameCycle.setoid σ)),
      (Finset.univ.filter fun x : α ↦ Quotient.mk (SameCycle.setoid σ) x ∈ T).card =
        ∑ q ∈ T, len q := fun T ↦ by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun x : α ↦ Quotient.mk (SameCycle.setoid σ) x ∈ T) (t := T)
      (f := Quotient.mk (SameCycle.setoid σ)) (fun x hx ↦ (Finset.mem_filter.mp hx).2)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [show len q = Nat.card {x : α // Quotient.mk (SameCycle.setoid σ) x = q} from rfl,
      Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl α) fun x ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hx ▸ hq, hx⟩⟩
  have hsf : ∀ s : {s : Set.powersetCard α r // τ s = s},
      s.val.val = Finset.univ.filter fun x : α ↦
        Quotient.mk (SameCycle.setoid σ) x ∈ s.val.val.image (Quotient.mk (SameCycle.setoid σ)) :=
    fun s ↦ by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦
        (Set.powersetCard.smul_eq_self_iff_sameCycle σ s.val).mp
          (MulAction.toPerm_apply σ s.val ▸ s.property) y hy x (Quotient.exact hyx)⟩
  let e1 : {T : Finset (Quotient (SameCycle.setoid σ)) // ∑ q ∈ T, len q = r} ≃
      {s : Set.powersetCard α r // τ s = s} :=
    { toFun := fun T ↦
        ⟨⟨Finset.univ.filter fun x : α ↦ Quotient.mk (SameCycle.setoid σ) x ∈ T.val, by
          rw [Set.powersetCard.mem_iff, hcard_union, T.property]⟩, by
          rw [MulAction.toPerm_apply, Set.powersetCard.smul_eq_self_iff_sameCycle]
          intro x hx y hxy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rwa [show Quotient.mk (SameCycle.setoid σ) y = Quotient.mk (SameCycle.setoid σ) x from
            Quotient.sound hxy.symm]⟩
      invFun := fun s ↦ ⟨s.val.val.image (Quotient.mk (SameCycle.setoid σ)), by
        rw [← hcard_union, ← hsf s, Set.powersetCard.mem_iff.mp s.val.property]⟩
      left_inv := fun T ↦ by
        ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨_, hx, hxq⟩ ↦ hxq ▸ hx, fun hq ↦ ?_⟩
        obtain ⟨x, hx⟩ := Quotient.mk_surjective q; exact ⟨x, hx.symm ▸ hq, hx⟩
      right_inv := fun s ↦ Subtype.ext (Subtype.ext (hsf s).symm) }
  rw [← Fintype.card_congr e1, card_finset_sum_len_eq len hlen_pos r]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.prod_congr rfl fun k hk ↦ ?_
  have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
  rw [dite_eq_left hk0, cycleExponents_apply, show (Nat.toPNat k hk0 : ℕ) = k from rfl,
    parts_partition_eq_map_card_orbit σ, count_map_finset_val]

end Equiv.Perm

namespace MulAction

private theorem inv_factorial_mul_classSize {α : Type*} [Fintype α]
    (μ : (Fintype.card α).Partition) :
    ((Fintype.card α).factorial : ℚ)⁻¹ *
        (((Fintype.card α).factorial / TauCeti.zPart μ : ℕ) : ℚ) =
      (TauCeti.zPart μ : ℚ)⁻¹ := by
  classical
  have hfac_ne : ((Fintype.card α).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card α).factorial_ne_zero
  have hz_ne : (TauCeti.zPart μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos μ).ne'
  have hmul : ((Fintype.card α).factorial / TauCeti.zPart μ : ℕ) * TauCeti.zPart μ =
      (Fintype.card α).factorial := by
    have h := TauCeti.card_partition_mul_zPart μ; rwa [TauCeti.card_partition_div_zPart μ] at h
  have hmulQ : (((Fintype.card α).factorial / TauCeti.zPart μ : ℕ) : ℚ) * (TauCeti.zPart μ : ℚ) =
      ((Fintype.card α).factorial : ℚ) := by exact_mod_cast hmul
  rw [inv_mul_eq_iff_eq_mul₀ hfac_ne, eq_comm, mul_inv_eq_iff_eq_mul₀ hz_ne, eq_comm, hmulQ]

private theorem cycleMonomial_toPerm_rep {α β : Type*} [Fintype α] [DecidableEq α]
    [MulAction (Equiv.Perm α) β] [Fintype β] [DecidableEq β]
    (R : Type*) [CommSemiring R] (rep : (Fintype.card α).Partition → Equiv.Perm α)
    (hrep : ∀ μ, (rep μ).partition = μ) (σ : Equiv.Perm α) :
    Equiv.Perm.cycleMonomial R (toPerm σ : Equiv.Perm β) =
      Equiv.Perm.cycleMonomial R (toPerm (rep σ.partition) : Equiv.Perm β) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (Equiv.Perm.partition_eq_of_isConj.mpr (hrep σ.partition).symm)
  rw [← show (toPerm g : Equiv.Perm β) * (toPerm σ : Equiv.Perm β) *
      (toPerm g : Equiv.Perm β)⁻¹ = toPerm (rep σ.partition) by
        simp only [← toPermHom_apply, ← map_inv, ← map_mul, hg], Equiv.Perm.cycleMonomial_conj]

/-- Partition-class summation for any `Equiv.Perm α`-action whose cycle monomial factors through
`Equiv.Perm.partition` (unnormalized form). -/
theorem unnormalizedCycleIndex_perm_eq_sum_partition_of_factor (α β : Type*) [Fintype α]
    [DecidableEq α] [MulAction (Equiv.Perm α) β] [Fintype β] [DecidableEq β]
    (F : (Fintype.card α).Partition → MvPolynomial ℕ+ ℕ)
    (hF : ∀ σ : Equiv.Perm α,
      Equiv.Perm.cycleMonomial ℕ (toPerm σ : Equiv.Perm β) = F σ.partition) :
    unnormalizedCycleIndex (Equiv.Perm α) β =
      ∑ μ : (Fintype.card α).Partition, ((Fintype.card α).factorial / TauCeti.zPart μ) • F μ := by
  classical
  rw [unnormalizedCycleIndex_def, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm α)))
    (t := (Finset.univ : Finset (Fintype.card α).Partition))
    (g := Equiv.Perm.partition) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [hF σ, (Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, ← TauCeti.card_partition_div_zPart μ, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Partition-class summation for any `Equiv.Perm α`-action whose cycle monomial factors through
`Equiv.Perm.partition` (normalized `ℚ` form). -/
theorem cycleIndex_perm_eq_sum_partition_of_factor (α β : Type*) [Fintype α] [DecidableEq α]
    [MulAction (Equiv.Perm α) β] [Fintype β] [DecidableEq β]
    (F : (Fintype.card α).Partition → MvPolynomial ℕ+ ℚ)
    (hF : ∀ σ : Equiv.Perm α,
      Equiv.Perm.cycleMonomial ℚ (toPerm σ : Equiv.Perm β) = F σ.partition) :
    cycleIndex (Equiv.Perm α) β =
      ∑ μ : (Fintype.card α).Partition, (TauCeti.zPart μ : ℚ)⁻¹ • F μ := by
  classical
  rw [cycleIndex_eq_inv_card_smul_sum, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm α)))
    (t := (Finset.univ : Finset (Fintype.card α).Partition))
    (g := Equiv.Perm.partition) (fun _ _ ↦ Finset.mem_univ _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hcard : ((Finset.univ : Finset (Equiv.Perm α)).filter fun _σ ↦ _σ.partition = μ).card =
      (Fintype.card α).factorial / TauCeti.zPart μ := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, TauCeti.card_partition_div_zPart]
  rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [hF σ, (Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Fintype.card_perm,
    inv_factorial_mul_classSize]

/-- Unnormalized cycle index of `Equiv.Perm α` acting on `α`, expanded over partitions. -/
theorem unnormalizedCycleIndex_perm_eq_sum_partition (α : Type*) [Fintype α] [DecidableEq α] :
    unnormalizedCycleIndex (Equiv.Perm α) α =
      ∑ μ : (Fintype.card α).Partition,
        ((Fintype.card α).factorial / TauCeti.zPart μ) • μ.cycleMonomial ℕ :=
  unnormalizedCycleIndex_perm_eq_sum_partition_of_factor α α (fun μ ↦ μ.cycleMonomial ℕ)
    (fun σ ↦ (Nat.Partition.cycleMonomial_partition_eq ℕ σ).symm)

/-- Cycle index of `Equiv.Perm α` acting on `α`:
$Z(\mathrm{Sym}(\alpha), \alpha) = \sum_{\mu \vdash |\alpha|} z_\mu^{-1} m_\mu(y)$. -/
theorem cycleIndex_perm_eq_sum_partition (α : Type*) [Fintype α] [DecidableEq α] :
    cycleIndex (Equiv.Perm α) α =
      ∑ μ : (Fintype.card α).Partition, (TauCeti.zPart μ : ℚ)⁻¹ • μ.cycleMonomial ℚ :=
  cycleIndex_perm_eq_sum_partition_of_factor α α (fun μ ↦ μ.cycleMonomial ℚ)
    (fun σ ↦ (Nat.Partition.cycleMonomial_partition_eq ℚ σ).symm)

/-- Partition-class summation for `Equiv.Perm α` acting on `β` via representatives
(unnormalized). -/
theorem unnormalizedCycleIndex_perm_eq_sum_partition_of_isConj (α β : Type*) [Fintype α]
    [DecidableEq α] [MulAction (Equiv.Perm α) β] [Fintype β] [DecidableEq β]
    (rep : (Fintype.card α).Partition → Equiv.Perm α) (hrep : ∀ μ, (rep μ).partition = μ) :
    unnormalizedCycleIndex (Equiv.Perm α) β =
      ∑ μ : (Fintype.card α).Partition,
        ((Fintype.card α).factorial / TauCeti.zPart μ) •
          Equiv.Perm.cycleMonomial ℕ (toPerm (rep μ) : Equiv.Perm β) :=
  unnormalizedCycleIndex_perm_eq_sum_partition_of_factor α β
    (fun μ ↦ Equiv.Perm.cycleMonomial ℕ (toPerm (rep μ) : Equiv.Perm β))
    (cycleMonomial_toPerm_rep ℕ rep hrep)

/-- Partition-class summation for `Equiv.Perm α` acting on `β` via representatives (`ℚ` form). -/
theorem cycleIndex_perm_eq_sum_partition_of_isConj (α β : Type*) [Fintype α] [DecidableEq α]
    [MulAction (Equiv.Perm α) β] [Fintype β] [DecidableEq β]
    (rep : (Fintype.card α).Partition → Equiv.Perm α) (hrep : ∀ μ, (rep μ).partition = μ) :
    cycleIndex (Equiv.Perm α) β =
      ∑ μ : (Fintype.card α).Partition,
        (TauCeti.zPart μ : ℚ)⁻¹ •
          Equiv.Perm.cycleMonomial ℚ (toPerm (rep μ) : Equiv.Perm β) :=
  cycleIndex_perm_eq_sum_partition_of_factor α β
    (fun μ ↦ Equiv.Perm.cycleMonomial ℚ (toPerm (rep μ) : Equiv.Perm β))
    (cycleMonomial_toPerm_rep ℚ rep hrep)

/-- Unnormalized partition-class summation specialized to `Set.powersetCard α r`. -/
theorem unnormalizedCycleIndex_perm_powersetCard_eq_sum_partition (α : Type*) [Fintype α]
    [DecidableEq α] (r : ℕ) (rep : (Fintype.card α).Partition → Equiv.Perm α)
    (hrep : ∀ μ, (rep μ).partition = μ) :
    unnormalizedCycleIndex (Equiv.Perm α) (Set.powersetCard α r) =
      ∑ μ : (Fintype.card α).Partition,
        ((Fintype.card α).factorial / TauCeti.zPart μ) •
          Equiv.Perm.cycleMonomial ℕ (toPerm (rep μ) : Equiv.Perm (Set.powersetCard α r)) :=
  unnormalizedCycleIndex_perm_eq_sum_partition_of_isConj α (Set.powersetCard α r) rep hrep

/-- Normalized partition-class summation specialized to `Set.powersetCard α r`. -/
theorem cycleIndex_perm_powersetCard_eq_sum_partition (α : Type*) [Fintype α] [DecidableEq α]
    (r : ℕ) (rep : (Fintype.card α).Partition → Equiv.Perm α)
    (hrep : ∀ μ, (rep μ).partition = μ) :
    cycleIndex (Equiv.Perm α) (Set.powersetCard α r) =
      ∑ μ : (Fintype.card α).Partition,
        (TauCeti.zPart μ : ℚ)⁻¹ •
          Equiv.Perm.cycleMonomial ℚ (toPerm (rep μ) : Equiv.Perm (Set.powersetCard α r)) :=
  cycleIndex_perm_eq_sum_partition_of_isConj α (Set.powersetCard α r) rep hrep

section PalmerAlgorithm

/-- Generator for nonincreasing lists of positive integers summing to `n` with parts ≤ `m`. -/
@[expose] def palmerPartitionsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, n + 1, m + 1 =>
    if m + 1 ≤ n + 1 then
      (palmerPartitionsFuel fuel (n - m) (m + 1)).map ((m + 1) :: ·) ++
        palmerPartitionsFuel fuel (n + 1) m
    else palmerPartitionsFuel fuel (n + 1) m

/-- Computable enumeration of all integer partitions of `n` as nonincreasing positive lists. -/
@[expose] def palmerPartitions (n : ℕ) : List (List ℕ) := palmerPartitionsFuel (2 * n + 1) n n

/-- Computable centralizer weight `z_μ = ∏ k, k^{m_k} * m_k !` of a partition list `parts`. -/
@[expose] def palmerZPart (parts : List ℕ) : ℕ :=
  (parts.dedup.map fun k ↦ k ^ (parts.count k) * (parts.count k).factorial).prod

/-- Computable cycle-length counts `(ℓ, j_ℓ(σ^m))` for cycle lengths `parts` raised to `m`. -/
@[expose] def palmerPowerCounts (parts : List ℕ) (m : ℕ) : List (ℕ × ℕ) :=
  let raw := parts.map fun k ↦ (k / Nat.gcd m k, Nat.gcd m k)
  (raw.map Prod.fst).dedup.map fun ℓ ↦ (ℓ, ((raw.filter fun p ↦ p.1 == ℓ).map Prod.snd).sum)

/-- Look up the multiplicity of cycle length `ℓ` in an association list `counts`. -/
@[expose] def palmerLookup (counts : List (ℕ × ℕ)) (ℓ : ℕ) : ℕ :=
  ((counts.find? fun p ↦ p.1 == ℓ).map Prod.snd).getD 0

/-- Computable Palmer count of `r`-subsets fixed by `σ ^ m` for cycle lengths `parts`. -/
@[expose] def palmerFixedCount (parts : List ℕ) (r m : ℕ) : ℕ :=
  let counts := palmerPowerCounts parts m
  ((palmerPartitions r).map fun ν ↦
    (ν.dedup.map fun k ↦ (palmerLookup counts k).choose (ν.count k)).prod).sum

/-- Weighted divisor sum `∑_{d ∣ m, d < m} d · j_d` given `prev = [j₁, ..., j_{m-1}]`. -/
@[expose] def palmerDivisorWeightedSum (m : ℕ) (prev : List ℕ) : ℕ :=
  ((prev.zipIdx 1).map fun p ↦ if m % p.2 == 0 then p.2 * p.1 else 0).sum

/-- Recursive step computing `[j₁, ..., j_N]` on `r`-subsets for `parts` with lcm `L`. -/
@[expose] def palmerCycleCountsStep (parts : List ℕ) (r L : ℕ) : ℕ → List ℕ → List ℕ
  | 0, prev => prev
  | k + 1, prev =>
    let m := prev.length + 1
    let jm := if L % m == 0 then (palmerFixedCount parts r m - palmerDivisorWeightedSum m prev) / m
      else 0
    palmerCycleCountsStep parts r L k (prev ++ [jm])

/-- Computable list `[j₁, ..., j_N]` of cycle exponents on `r`-subsets for cycle lengths `parts`. -/
@[expose] def palmerCycleCounts (parts : List ℕ) (r N : ℕ) : List ℕ :=
  palmerCycleCountsStep parts r (parts.foldl Nat.lcm 1) N []

/-- Computable list of `(classSize, [j₁, ..., j_N])` pairs for `Sym_p` acting on `r`-subsets. -/
@[expose] def palmerTermWeights (p r : ℕ) : List (ℕ × List ℕ) :=
  (palmerPartitions p).map fun parts ↦
    (p.factorial / palmerZPart parts,
      palmerCycleCounts parts r (Nat.min (parts.foldl Nat.lcm 1) (p.choose r)))

/-- Monomial `∏ k, y_k^{j_k}` in `MvPolynomial ℕ+ R` built from a list `[j₁, j₂, ...]`. -/
noncomputable def listCycleMonomial (R : Type*) [CommSemiring R] (js : List ℕ) :
    MvPolynomial ℕ+ R :=
  ((js.zipIdx 1).map fun p ↦
    if hk : 0 < p.2 then (MvPolynomial.X (Nat.toPNat p.2 hk) : MvPolynomial ℕ+ R) ^ p.1
    else 1).prod

/-- Definitional unfolding of `MulAction.listCycleMonomial`. -/
theorem listCycleMonomial_def (R : Type*) [CommSemiring R] (js : List ℕ) :
    listCycleMonomial R js =
      ((js.zipIdx 1).map fun p ↦
        if hk : 0 < p.2 then (MvPolynomial.X (Nat.toPNat p.2 hk) : MvPolynomial ℕ+ R) ^ p.1
        else 1).prod := by rfl

/-- Partition-level cycle index $Z(\mathrm{Sym}_p, \{1, \dots, p\}^{(r)})$ via Palmer's method. -/
noncomputable def palmerCycleIndex (p r : ℕ) : MvPolynomial ℕ+ ℚ :=
  (p.factorial : ℚ)⁻¹ •
    ((palmerTermWeights p r).map fun t ↦ (t.1 : ℚ) • listCycleMonomial ℚ t.2).sum

/-- Definitional unfolding of `MulAction.palmerCycleIndex`. -/
theorem palmerCycleIndex_def (p r : ℕ) :
    palmerCycleIndex p r =
      (p.factorial : ℚ)⁻¹ •
        ((palmerTermWeights p r).map fun t ↦ (t.1 : ℚ) • listCycleMonomial ℚ t.2).sum := by rfl

/-- Computable evaluation of `∏ k, (x k)^{j_k}` in `ℕ` for a cycle-exponent list `[j₁, ...]`. -/
@[expose] def palmerEvalMonomial (x : ℕ → ℕ) (js : List ℕ) : ℕ :=
  ((js.zipIdx 1).map fun p ↦ (x p.2) ^ p.1).prod

/-- Computable unnormalized evaluation of `Z(Sym_p, X^(r))` at `y_k ↦ x k` in `ℕ`. -/
@[expose] def palmerUnnormalizedEval (x : ℕ → ℕ) (p r : ℕ) : ℕ :=
  ((palmerTermWeights p r).map fun t ↦ t.1 * palmerEvalMonomial x t.2).sum

private theorem palmerPartitionsFuel_spec (fuel n m : ℕ) (hfuel : n + m + 1 ≤ fuel) :
    (palmerPartitionsFuel fuel n m).Nodup ∧
      ∀ L : List ℕ, L ∈ palmerPartitionsFuel fuel n m ↔
        L.SortedGE ∧ (∀ x ∈ L, 0 < x ∧ x ≤ m) ∧ L.sum = n := by
  induction fuel generalizing n m with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero =>
      simp only [palmerPartitionsFuel, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, List.mem_singleton, true_and]
      refine fun L ↦ ⟨fun h ↦ h ▸ ⟨List.sortedGE_nil, by simp, rfl⟩, fun ⟨_, hp, hs⟩ ↦ ?_⟩
      cases L with | nil => rfl | cons a _ => have := (hp a (by simp)).1; simp at hs; omega
    | succ n =>
      cases m with
      | zero =>
        simp only [palmerPartitionsFuel, List.nodup_nil, List.not_mem_nil, false_iff, not_and,
          true_and]
        intro L _ hle _; cases L with | nil => simp_all | cons a _ => have := hle a (by simp); omega
      | succ m =>
        dsimp only [palmerPartitionsFuel]; split_ifs with hle
        · have ih1 := ih (n - m) (m + 1) (by omega); have ih2 := ih (n + 1) m (by omega)
          have hnodup : ((palmerPartitionsFuel fuel (n - m) (m + 1)).map ((m + 1) :: ·) ++
              palmerPartitionsFuel fuel (n + 1) m).Nodup := by
            rw [List.nodup_append]
            refine ⟨ih1.1.map (fun _ _ h ↦ (List.cons.inj h).2), ih2.1, fun L h1 L2 h2 heq ↦ ?_⟩
            subst heq; obtain ⟨L', -, rfl⟩ := List.mem_map.mp h1
            have := ((ih2.2 ((m + 1) :: L')).mp h2).2.1 (m + 1) (by simp); omega
          refine ⟨hnodup, fun L ↦ ?_⟩; rw [List.mem_append, List.mem_map, ih2.2]; constructor
          · rintro (⟨L', hL', rfl⟩ | hL)
            · obtain ⟨hs, hb, hsm⟩ := (ih1.2 L').mp hL'
              refine ⟨List.sortedGE_cons.mpr ⟨fun b hp ↦ (hb b hp).2, hs⟩, fun x hx ↦
                (List.mem_cons.mp hx).elim (fun h ↦ h.symm ▸ ⟨Nat.succ_pos m, le_rfl⟩) (hb x),
                by rw [List.sum_cons, hsm]; omega⟩
            · exact ⟨hL.1, fun x hx ↦ ⟨(hL.2.1 x hx).1, Nat.le_succ_of_le (hL.2.1 x hx).2⟩, hL.2.2⟩
          · rintro ⟨hsort, hbound, hsum⟩; cases L with
            | nil => simp at hsum
            | cons a t =>
              rw [List.sortedGE_cons] at hsort; have ha := hbound a (by simp)
              rcases Nat.lt_or_eq_of_le ha.2 with hlt | rfl
              · right; refine ⟨List.sortedGE_cons.mpr hsort, fun x hx ↦
                  (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ⟨ha.1, Nat.lt_succ_iff.mp hlt⟩)
                    fun hx' ↦ ⟨(hbound x hx).1, le_trans (hsort.1 x hx')
                      (Nat.lt_succ_iff.mp hlt)⟩, hsum⟩
              · left; refine ⟨t, (ih1.2 t).mpr ⟨hsort.2, fun x hx ↦ hbound x (by simp [hx]), ?_⟩,
                  rfl⟩
                rw [List.sum_cons] at hsum; omega
        · have ih2 := ih (n + 1) m (by omega); refine ⟨ih2.1, fun L ↦ ?_⟩; rw [ih2.2]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x hx ↦ ⟨(h2 x hx).1, Nat.le_succ_of_le (h2 x hx).2⟩,
              h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x hx ↦ ⟨(h2 x hx).1,
              by have := List.le_sum_of_mem hx; omega⟩, h3⟩⟩

private theorem palmerPartitions_nodup (n : ℕ) : (palmerPartitions n).Nodup :=
  (palmerPartitionsFuel_spec (2 * n + 1) n n (by omega)).1

private theorem mem_palmerPartitions_iff (n : ℕ) (L : List ℕ) :
    L ∈ palmerPartitions n ↔ L.SortedGE ∧ (∀ x ∈ L, 0 < x) ∧ L.sum = n := by
  rw [palmerPartitions, (palmerPartitionsFuel_spec (2 * n + 1) n n (by omega)).2 L]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).1, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x hx ↦ ⟨h2 x hx, h3 ▸ List.le_sum_of_mem hx⟩, h3⟩⟩

private theorem prod_map_dedup_eq_prod_toFinset {M : Type*} [CommMonoid M] (L : List ℕ)
    (f : ℕ → M) : (L.dedup.map f).prod = ∏ k ∈ L.toFinset, f k := by
  have hset : (⟨L.dedup, List.nodup_dedup L⟩ : Finset ℕ) = L.toFinset := by
    ext k; simp [Finset.mem_def]
  rw [← hset, Finset.prod_eq_multiset_prod]; rfl

private theorem palmerZPart_eq_zPart {n : ℕ} (μ : n.Partition) (L : List ℕ)
    (hL : (L : Multiset ℕ) = μ.parts) : palmerZPart L = TauCeti.zPart μ := by
  rw [palmerZPart, TauCeti.zPart_def, prod_map_dedup_eq_prod_toFinset,
    show L.toFinset = μ.parts.toFinset by ext k; simp [List.mem_toFinset, ← Multiset.mem_coe, hL]]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [show L.count k = μ.parts.count k by rw [← Multiset.coe_count, hL],
    TauCeti.partMultiplicity_eq_count]

private theorem find?_map_pair {α β : Type*} [BEq α] [LawfulBEq α] (L : List α)
    (hL : L.Nodup) (f : α → β) (k : α) :
    ((L.map fun a ↦ (a, f a)).find? (fun p ↦ p.1 == k)) =
      if k ∈ L then some (k, f k) else none := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.find?_cons]
    by_cases hka : a = k
    · subst hka; simp
    · simp [beq_false_of_ne hka, Ne.symm hka, ih (List.nodup_cons.mp hL).2]

private theorem sum_filter_raw_powerCounts (parts : List ℕ) (m ℓ : ℕ) :
    (((parts.map fun k ↦ (k / Nat.gcd m k, Nat.gcd m k)).filter
        fun p ↦ p.1 == ℓ).map Prod.snd).sum =
      (parts.map fun k ↦ if k / Nat.gcd m k = ℓ then Nat.gcd m k else 0).sum := by
  induction parts with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases ha : a / Nat.gcd m a = ℓ <;> simp [ha, ih]

private theorem palmerLookup_palmerPowerCounts {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (parts : List ℕ) (hparts : (parts : Multiset ℕ) = σ.partition.parts)
    (m ℓ : ℕ) (hℓ : 0 < ℓ) :
    palmerLookup (palmerPowerCounts parts m) ℓ =
      Equiv.Perm.cycleExponents (σ ^ m) (Nat.toPNat ℓ hℓ) := by
  let raw := parts.map fun k ↦ (k / Nat.gcd m k, Nat.gcd m k)
  let keys := (raw.map Prod.fst).dedup
  rw [palmerLookup, palmerPowerCounts]
  change (((keys.map fun a ↦ (a, ((raw.filter fun p ↦ p.1 == a).map Prod.snd).sum)).find?
    (fun p ↦ p.1 == ℓ)).map Prod.snd).getD 0 = _
  rw [find?_map_pair keys (List.nodup_dedup _) _ ℓ]
  have hval : ((if ℓ ∈ keys then some (ℓ, ((raw.filter fun p ↦ p.1 == ℓ).map Prod.snd).sum)
        else none).map Prod.snd).getD 0 =
      (parts.map fun k ↦ if k / Nat.gcd m k = ℓ then Nat.gcd m k else 0).sum := by
    rw [← sum_filter_raw_powerCounts parts m ℓ]
    split_ifs with hmem
    · rfl
    · rw [List.mem_dedup] at hmem
      rw [List.filter_eq_nil_iff.mpr fun p hp hbeq ↦
        hmem (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hbeq⟩)]; rfl
  rw [hval, ← Multiset.sum_coe, ← Multiset.map_coe, hparts, Equiv.Perm.cycleExponents_pow_apply,
    ← Equiv.Perm.sum_Icc_count_smul (Fintype.card α) σ.partition.parts
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨σ.partition.parts_pos hk, σ.partition.le_of_mem_parts hk⟩)
      (fun k ↦ if k / Nat.gcd m k = ℓ then Nat.gcd m k else 0)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
  rw [dite_eq_left hk0, smul_eq_mul, Equiv.Perm.cycleExponents_apply,
    show (Nat.toPNat ℓ hℓ : ℕ) = ℓ from rfl, show (Nat.toPNat k hk0 : ℕ) = k from rfl]
  split_ifs <;> simp [mul_comm]

private theorem sum_palmerPartitions {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List ℕ → M) :
    ((palmerPartitions n).map f).sum = ∑ μ : n.Partition, f (μ.parts.sort (· ≥ ·)) := by
  have hset : (⟨palmerPartitions n, palmerPartitions_nodup n⟩ : Finset (List ℕ)) =
      (palmerPartitions n).toFinset := by ext ν; simp [Finset.mem_def]
  rw [show ((palmerPartitions n).map f).sum = ∑ ν ∈ (palmerPartitions n).toFinset, f ν by
    rw [← hset, Finset.sum_eq_multiset_sum]; rfl]; symm
  refine Finset.sum_bij (fun μ _ ↦ μ.parts.sort (· ≥ ·)) ?_
    (fun _ _ _ _ h ↦ Nat.Partition.sort_parts_injective h) ?_ (fun _ _ ↦ rfl)
  · intro μ _; rw [List.mem_toFinset, mem_palmerPartitions_iff]
    exact ⟨List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _),
      fun x hx ↦ μ.parts_pos ((Multiset.mem_sort _).mp hx), Nat.Partition.sum_sort_parts μ⟩
  · intro ν hν; rw [List.mem_toFinset, mem_palmerPartitions_iff] at hν
    obtain ⟨hsort, hpos, hsum⟩ := hν
    refine ⟨⟨(ν : Multiset ℕ), fun hx ↦ hpos _ (Multiset.mem_coe.mp hx), by simpa using hsum⟩,
      Finset.mem_univ _, (show List.Perm _ ν by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq]).eq_of_sortedGE
          (List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)) hsort⟩

private theorem palmerFixedCount_eq_cycleExponents_pow_one {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (parts : List ℕ) (hparts : (parts : Multiset ℕ) = σ.partition.parts)
    (r m : ℕ) :
    palmerFixedCount parts r m =
      Equiv.Perm.cycleExponents (toPerm (σ ^ m) : Equiv.Perm (Set.powersetCard α r)) 1 := by
  rw [Equiv.Perm.cycleExponents_powersetCard_one, palmerFixedCount, sum_palmerPartitions]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [prod_map_dedup_eq_prod_toFinset]
  refine (Finset.prod_subset (fun k hk ↦ by
    rw [List.mem_toFinset, Multiset.mem_sort] at hk
    exact Finset.mem_Icc.mpr ⟨μ.parts_pos hk, μ.le_of_mem_parts hk⟩) fun k _ hnot ↦ ?_).trans
      (Finset.prod_congr rfl fun k hk ↦ ?_)
  · rw [List.mem_toFinset] at hnot; rw [List.count_eq_zero.mpr hnot, Nat.choose_zero_right]
  · have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    rw [dite_eq_left hk0, show (μ.parts.sort (· ≥ ·)).count k = μ.parts.count k by
      rw [← Multiset.coe_count, Multiset.sort_eq],
      palmerLookup_palmerPowerCounts σ parts hparts m k hk0]

private theorem foldl_lcm_eq_lcm (a : ℕ) (L : List ℕ) :
    L.foldl Nat.lcm a = Nat.lcm a (L : Multiset ℕ).lcm := by
  induction L generalizing a with
  | nil => simp
  | cons b t ih =>
    rw [List.foldl_cons, ih]
    change Nat.lcm (Nat.lcm a b) (t : Multiset ℕ).lcm =
      Nat.lcm a (Multiset.lcm (b ::ₘ (t : Multiset ℕ)))
    rw [Multiset.lcm_cons, Nat.lcm_assoc]; rfl

private theorem foldl_lcm_pos (a : ℕ) (L : List ℕ) (ha : 0 < a) (hL : ∀ x ∈ L, 0 < x) :
    0 < L.foldl Nat.lcm a := by
  induction L generalizing a with
  | nil => simpa using ha
  | cons b t ih =>
    rw [List.foldl_cons]
    exact ih _ (Nat.lcm_pos ha (hL b (by simp))) fun x hx ↦ hL x (by simp [hx])

private theorem orderOf_toPerm_dvd_foldl_lcm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (parts : List ℕ) (hparts : (parts : Multiset ℕ) = σ.partition.parts)
    (r : ℕ) :
    orderOf (toPerm σ : Equiv.Perm (Set.powersetCard α r)) ∣ parts.foldl Nat.lcm 1 := by
  have hord : orderOf σ = parts.foldl Nat.lcm 1 := by
    rw [← Equiv.Perm.lcm_parts_partition σ, ← hparts, foldl_lcm_eq_lcm, Nat.lcm_one_left]
  exact orderOf_dvd_of_pow_eq_one (by
    rw [← Set.powersetCard.toPerm_pow, ← hord, pow_orderOf_eq_one, MulAction.toPerm_one])

private theorem prod_map_zipIdx_eq_prod_Icc {M : Type*} [CommMonoid M] (js : List ℕ)
    (g : ℕ → ℕ → M) :
    ((js.zipIdx 1).map fun p ↦ g p.2 p.1).prod =
      ∏ k ∈ (Finset.Icc 1 js.length).attach, g k.val (js[k.val - 1]'(by
        have hk := Finset.mem_Icc.mp k.property; omega)) := by
  have haux : ∀ (s : ℕ) (l : List ℕ),
      ((l.zipIdx s).map fun p ↦ g p.2 p.1).prod = ∏ i : Fin l.length, g (s + i.val) l[i.val] := by
    intro s l; induction l generalizing s with
    | nil => simp
    | cons a t ih =>
      rw [List.zipIdx_cons, List.map_cons, List.prod_cons, ih (s + 1)]; symm
      refine (Fin.prod_univ_succ fun i : Fin (t.length + 1) ↦ g (s +
          i.val) (a :: t)[i.val]).trans ?_
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [Nat.add_assoc, Nat.add_comm 1 i.val]
  rw [haux 1 js]; symm
  refine Finset.prod_bij (fun k _ ↦ ⟨k.val - 1, by have := Finset.mem_Icc.mp k.property; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ hab ↦ Subtype.ext (by
      have := (Finset.mem_Icc.mp a.property).1; have := (Finset.mem_Icc.mp b.property).1
      have h := congrArg Fin.val hab; dsimp at h; omega))
    (fun i _ ↦ ⟨⟨1 + i.val, Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩⟩,
      Finset.mem_attach _ _, Fin.ext (by simp)⟩)
    (fun k _ ↦ by have hk := (Finset.mem_Icc.mp k.property).1; simp only [Nat.add_sub_cancel' hk])

private theorem sum_map_zipIdx_eq_sum_Icc (js : List ℕ) (g : ℕ → ℕ → ℕ) :
    ((js.zipIdx 1).map fun p ↦ g p.2 p.1).sum =
      ∑ k ∈ (Finset.Icc 1 js.length).attach, g k.val (js[k.val - 1]'(by
        have hk := Finset.mem_Icc.mp k.property; omega)) := by
  have hL : ∀ l : List ℕ, Multiplicative.toAdd (l.map Multiplicative.ofAdd).prod = l.sum := fun l ↦
    by induction l with | nil => rfl | cons _ _ ih => simp [ih]
  have h1 := congrArg Multiplicative.toAdd (prod_map_zipIdx_eq_prod_Icc (M := Multiplicative ℕ) js
    (fun a b ↦ Multiplicative.ofAdd (g a b)))
  have hcomp : ((js.zipIdx 1).map fun p ↦ Multiplicative.ofAdd (g p.2 p.1)) =
      ((js.zipIdx 1).map fun p ↦ g p.2 p.1).map Multiplicative.ofAdd := by simp
  rw [hcomp, hL, toAdd_prod] at h1; simpa only [toAdd_ofAdd] using h1

private theorem palmerDivisorWeightedSum_eq_sum_properDivisors {α : Type*} [Fintype α]
    [DecidableEq α] (τ : Equiv.Perm α) (prev : List ℕ)
    (hprev : ∀ i (hi : i < prev.length),
      prev[i] = Equiv.Perm.cycleExponents τ (Nat.toPNat (i + 1) (Nat.succ_pos i))) :
    palmerDivisorWeightedSum (prev.length + 1) prev =
      ∑ d ∈ (prev.length + 1).properDivisors,
        if hd : 0 < d then d * Equiv.Perm.cycleExponents τ (Nat.toPNat d hd) else 0 := by
  let m := prev.length + 1
  rw [palmerDivisorWeightedSum, sum_map_zipIdx_eq_sum_Icc prev
    (fun d j ↦ if m % d == 0 then d * j else 0)]
  have h1 : ∑ k ∈ (Finset.Icc 1 prev.length).attach, (if m % k.val == 0 then
      k.val * prev[k.val - 1]'(by have := Finset.mem_Icc.mp k.property; omega) else 0) =
      ∑ d ∈ (Finset.Icc 1 prev.length).filter (· ∣ m),
        if hd : 0 < d then d * Equiv.Perm.cycleExponents τ (Nat.toPNat d hd) else 0 := by
    rw [Finset.sum_filter, ← Finset.sum_attach (Finset.Icc 1 prev.length)
      (fun d ↦ if d ∣ m then if hd : 0 < d then
        d * Equiv.Perm.cycleExponents τ (Nat.toPNat d hd) else 0 else 0)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := Finset.mem_Icc.mp k.property
    have hpk : prev[k.val - 1]'(by omega) =
        Equiv.Perm.cycleExponents τ (Nat.toPNat k.val hk.1) := by
      rw [hprev (k.val - 1) (by omega)]
      exact congrArg _ (Subtype.ext (Nat.sub_add_cancel hk.1))
    by_cases hdvd : k.val ∣ m
    · simp [hdvd, show 0 < k.val from hk.1, hpk, Nat.mod_eq_zero_of_dvd hdvd]
    · simp [hdvd, beq_false_of_ne (mt Nat.dvd_of_mod_eq_zero hdvd)]
  rw [h1]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_properDivisors, m]
  exact ⟨fun ⟨⟨_, hle⟩, hdvd⟩ ↦ ⟨hdvd, Nat.lt_succ_of_le hle⟩,
    fun ⟨hdvd, hlt⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos _), Nat.lt_succ_iff.mp hlt⟩, hdvd⟩⟩

private theorem palmerCycleCountsStep_spec {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (parts : List ℕ) (hparts : (parts : Multiset ℕ) = σ.partition.parts)
    (r N : ℕ) (prev : List ℕ)
    (hprev : ∀ i (hi : i < prev.length),
      prev[i] = Equiv.Perm.cycleExponents
        (toPerm σ : Equiv.Perm (Set.powersetCard α r)) (Nat.toPNat (i + 1) (Nat.succ_pos i))) :
    let L := parts.foldl Nat.lcm 1
    let res := palmerCycleCountsStep parts r L N prev
    res.length = prev.length + N ∧
      ∀ i (hi : i < res.length),
        res[i] = Equiv.Perm.cycleExponents
          (toPerm σ : Equiv.Perm (Set.powersetCard α r)) (Nat.toPNat (i + 1) (Nat.succ_pos i)) := by
  intro L; let τ : Equiv.Perm (Set.powersetCard α r) := toPerm σ
  have hordτ := orderOf_toPerm_dvd_foldl_lcm σ parts hparts r
  induction N generalizing prev with
  | zero => exact ⟨rfl, hprev⟩
  | succ k ih =>
    dsimp only [palmerCycleCountsStep]
    let m := prev.length + 1; have hm : 0 < m := Nat.succ_pos prev.length
    let jm := if L % m == 0 then
      (palmerFixedCount parts r m - palmerDivisorWeightedSum m prev) / m else 0
    have hjm : jm = Equiv.Perm.cycleExponents τ (Nat.toPNat m hm) := by
      dsimp only [jm]; by_cases hdvd : m ∣ L
      · simp only [beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd), ↓reduceIte]
        rw [palmerFixedCount_eq_cycleExponents_pow_one σ parts hparts r m,
          Set.powersetCard.toPerm_pow, palmerDivisorWeightedSum_eq_sum_properDivisors τ prev hprev,
          Equiv.Perm.cycleExponents_pow_one_eq_mul_add_sum_properDivisors τ hm,
          Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hm]
      · simp only [beq_false_of_ne fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h), Bool.false_eq_true,
          ↓reduceIte, Equiv.Perm.cycleExponents_apply]
        exact (Multiset.count_eq_zero.mpr fun hmem ↦
          hdvd ((Equiv.Perm.dvd_of_mem_parts_partition hmem).trans hordτ)).symm
    have hnext : ∀ i (hi : i < (prev ++ [jm]).length), (prev ++ [jm])[i] =
        Equiv.Perm.cycleExponents τ (Nat.toPNat (i + 1) (Nat.succ_pos i)) := fun i hi ↦ by
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · rw [List.getElem_append_left hlt]; exact hprev i hlt
      · rw [List.getElem_append_right le_rfl]; simpa [m] using hjm
    obtain ⟨hlen, hget⟩ := ih (prev ++ [jm]) hnext
    exact ⟨by dsimp only [jm] at hlen; rw [hlen, List.length_append, List.length_singleton]; omega,
      hget⟩

private theorem listCycleMonomial_palmerCycleCounts {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (parts : List ℕ) (hparts : (parts : Multiset ℕ) = σ.partition.parts)
    (hpos : ∀ x ∈ parts, 0 < x) (r : ℕ) :
    listCycleMonomial ℚ (palmerCycleCounts parts r
        (Nat.min (parts.foldl Nat.lcm 1) ((Fintype.card α).choose r))) =
      Equiv.Perm.cycleMonomial ℚ (toPerm σ : Equiv.Perm (Set.powersetCard α r)) := by
  let τ : Equiv.Perm (Set.powersetCard α r) := toPerm σ
  let L := parts.foldl Nat.lcm 1; let nBound := Nat.min L ((Fintype.card α).choose r)
  have hstep := palmerCycleCountsStep_spec σ parts hparts r nBound [] (fun i hi ↦ by simp at hi)
  have hlen : (palmerCycleCounts parts r nBound).length = nBound := by
    simpa [palmerCycleCounts] using hstep.1
  have hget : ∀ i (hi : i < (palmerCycleCounts parts r nBound).length),
      (palmerCycleCounts parts r nBound)[i] = τ.partition.parts.count (i + 1) := fun i hi ↦ by
    have h1 := hstep.2 i hi; rw [Equiv.Perm.cycleExponents_apply] at h1; exact h1
  have hLpos := foldl_lcm_pos 1 parts Nat.one_pos hpos
  have hordτ := orderOf_toPerm_dvd_foldl_lcm σ parts hparts r
  have hcard_pow : Fintype.card (Set.powersetCard α r) = (Fintype.card α).choose r := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card]
  have hm_mem : ∀ k ∈ τ.partition.parts, k ∈ Finset.Icc 1 nBound := fun k hk ↦
    Finset.mem_Icc.mpr ⟨τ.partition.parts_pos hk, le_min
      (Nat.le_of_dvd hLpos ((Equiv.Perm.dvd_of_mem_parts_partition hk).trans hordτ))
      (by rw [← hcard_pow]; exact τ.partition.le_of_mem_parts hk)⟩
  rw [listCycleMonomial_def, prod_map_zipIdx_eq_prod_Icc _ (fun k j ↦ if hk : 0 < k then
    (MvPolynomial.X (Nat.toPNat k hk) : MvPolynomial ℕ+ ℚ) ^ j else 1)]
  have hattach : ∏ k ∈ (Finset.Icc 1 (palmerCycleCounts parts r nBound).length).attach,
      (if hk : 0 < k.val then (MvPolynomial.X (Nat.toPNat k.val hk) : MvPolynomial ℕ+ ℚ) ^
        ((palmerCycleCounts parts r nBound)[k.val - 1]'(by
          have := Finset.mem_Icc.mp k.property; omega)) else 1) =
      ∏ k ∈ (Finset.Icc 1 nBound).attach,
        (MvPolynomial.X (Nat.toPNat k.val (Finset.mem_Icc.mp k.property).1) : MvPolynomial ℕ+ ℚ) ^
          (τ.partition.parts.count k.val) := by
    refine Finset.prod_bij
      (fun k _ ↦ ⟨k.val, Finset.mem_Icc.mpr (by simpa [hlen] using Finset.mem_Icc.mp k.property)⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : ↥(Finset.Icc 1 nBound) ↦ x.val) h))
      (fun k _ ↦ ⟨⟨k.val, Finset.mem_Icc.mpr (by simpa [hlen] using Finset.mem_Icc.mp k.property)⟩,
        Finset.mem_attach _ _, rfl⟩) fun k _ ↦ ?_
    have hk := Finset.mem_Icc.mp k.property; have hk0 : 0 < k.val := hk.1
    rw [dite_eq_left hk0, hget (k.val - 1) (by omega), Nat.sub_add_cancel hk.1]
  rw [hattach, prod_attach_Icc_pow_count_parts nBound τ.partition.parts hm_mem
    (fun k hk ↦ (MvPolynomial.X (Nat.toPNat k hk) : MvPolynomial ℕ+ ℚ)),
    ← Equiv.Perm.cycleMonomial_eq_prod_parts]

/-- **Soundness of Palmer's algorithm**: for any finite type `α` of cardinality `p`,
`MulAction.cycleIndex (Equiv.Perm α) (Set.powersetCard α r)` equals the computable
partition-level evaluator `MulAction.palmerCycleIndex p r`. -/
theorem cycleIndex_perm_powersetCard_eq_palmer (α : Type*) [Fintype α] [DecidableEq α]
    {p : ℕ} (hp : Fintype.card α = p) (r : ℕ) :
    cycleIndex (Equiv.Perm α) (Set.powersetCard α r) = palmerCycleIndex p r := by
  classical
  subst hp
  let rep : (Fintype.card α).Partition → Equiv.Perm α :=
    fun μ ↦ (TauCeti.exists_perm_partition_eq μ).choose
  have hrep : ∀ μ, (rep μ).partition = μ :=
    fun μ ↦ (TauCeti.exists_perm_partition_eq μ).choose_spec
  rw [cycleIndex_perm_powersetCard_eq_sum_partition α r rep hrep, palmerCycleIndex_def,
    palmerTermWeights, List.map_map, sum_palmerPartitions, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hparts_eq : ((μ.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = (rep μ).partition.parts := by
    rw [Multiset.sort_eq, hrep μ]
  dsimp only [Function.comp_def]
  rw [listCycleMonomial_palmerCycleCounts (rep μ) (μ.parts.sort (· ≥ ·)) hparts_eq
      (fun x hx ↦ μ.parts_pos ((Multiset.mem_sort _).mp hx)) r,
    palmerZPart_eq_zPart μ (μ.parts.sort (· ≥ ·)) (Multiset.sort_eq _ _), smul_smul,
    inv_factorial_mul_classSize]

private theorem eval_listCycleMonomial (x : ℕ → ℕ) (js : List ℕ) :
    MvPolynomial.eval (fun k : ℕ+ ↦ (x (k : ℕ) : ℚ)) (listCycleMonomial ℚ js) =
      (palmerEvalMonomial x js : ℚ) := by
  rw [listCycleMonomial_def, palmerEvalMonomial]
  have h : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, 0 < p.2) →
      MvPolynomial.eval (fun k : ℕ+ ↦ (x (k : ℕ) : ℚ)) (l.map fun p ↦ if hk : 0 < p.2 then
        (MvPolynomial.X (Nat.toPNat p.2 hk) : MvPolynomial ℕ+ ℚ) ^ p.1 else 1).prod =
      ((l.map fun p ↦ (x p.2) ^ p.1).prod : ℚ) := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons p t ih =>
      have hk : 0 < p.2 := hl p (by simp)
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul, Nat.cast_mul,
        ih fun q hq ↦ hl q (by simp [hq]), dite_eq_left hk, MvPolynomial.eval_pow,
        MvPolynomial.eval_X]
      congr 1; simp [Nat.cast_pow]; rfl
  refine h (js.zipIdx 1) fun p hp ↦ ?_; have := List.mem_zipIdx hp; omega

/-- Fast computable evaluation of `MulAction.cycleIndex (Equiv.Perm α) (Set.powersetCard α r)`
at integer values `k ↦ (x k : ℚ)`. -/
theorem eval_cycleIndex_perm_powersetCard_eq_palmer (α : Type*) [Fintype α] [DecidableEq α]
    {p : ℕ} (hp : Fintype.card α = p) (r : ℕ) (x : ℕ → ℕ) :
    MvPolynomial.eval (fun k : ℕ+ ↦ (x (k : ℕ) : ℚ))
        (cycleIndex (Equiv.Perm α) (Set.powersetCard α r)) =
      (p.factorial : ℚ)⁻¹ * (palmerUnnormalizedEval x p r : ℚ) := by
  rw [cycleIndex_perm_powersetCard_eq_palmer α hp r, palmerCycleIndex_def, palmerUnnormalizedEval,
    MvPolynomial.smul_eval]
  congr 1; induction palmerTermWeights p r with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, Nat.cast_add, ih,
      MvPolynomial.smul_eval, Nat.cast_mul, eval_listCycleMonomial]

end PalmerAlgorithm

section Witnesses

/-- Concrete benchmark: $Z(S_4, (\mathrm{Fin}\,4)^{(2)}) = \frac{1}{24}(y_1^6 + 9 y_1^2 y_2^2 +
8 y_3^2 + 6 y_2 y_4)$. -/
theorem cycleIndex_perm_fin_four_powersetCard_two :
    cycleIndex (Equiv.Perm (Fin 4)) (Set.powersetCard (Fin 4) 2) =
      (1 / 24 : ℚ) •
        ((MvPolynomial.X 1 : MvPolynomial ℕ+ ℚ) ^ 6 +
          9 • ((MvPolynomial.X 1 : MvPolynomial ℕ+ ℚ) ^ 2 * (MvPolynomial.X 2) ^ 2) +
          8 • (MvPolynomial.X 3 : MvPolynomial ℕ+ ℚ) ^ 2 +
          6 • ((MvPolynomial.X 2 : MvPolynomial ℕ+ ℚ) * MvPolynomial.X 4)) := by
  rw [cycleIndex_perm_powersetCard_eq_palmer (Fin 4) (Fintype.card_fin 4) 2, palmerCycleIndex_def]
  have htw : palmerTermWeights 4 2 =
      [(6, [0, 1, 0, 1]), (8, [0, 0, 2]), (3, [2, 2]), (6, [2, 2]), (1, [6])] := by decide
  have h1 (h : 0 < 1) : Nat.toPNat 1 h = 1 := rfl
  have h2 (h : 0 < 2) : Nat.toPNat 2 h = 2 := rfl
  have h3 (h : 0 < 3) : Nat.toPNat 3 h = 3 := rfl
  have h4 (h : 0 < 4) : Nat.toPNat 4 h = 4 := rfl
  rw [htw]
  simp only [listCycleMonomial_def, List.zipIdx_cons, List.zipIdx_nil, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
    Nat.zero_lt_one, show 0 < 2 from by decide, show 0 < 3 from by decide,
    show 0 < 4 from by decide, dite_true, pow_zero, one_mul, mul_one, pow_one, add_zero,
    Nat.reduceAdd, h1, h2, h3, h4, MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, map_ofNat,
    show (4 : ℕ).factorial = 24 from rfl, Nat.cast_ofNat]
  norm_num; ring

end Witnesses

end MulAction

namespace Equiv.Perm

/-- Sharpness witness for `cycleExponents_pow_one_eq_sum_divisors`: the `0 < m` hypothesis is
necessary, since at `m = 0` on any nonempty finite type `β` the left-hand side is
`Fintype.card β > 0` whereas `(0 : ℕ).divisors = ∅` makes the right-hand side `0`. -/
theorem cycleExponents_pow_zero_ne_sum_divisors {β : Type*} [Fintype β] [DecidableEq β]
    [Nonempty β] (τ : Perm β) :
    cycleExponents (τ ^ 0) 1 ≠
      ∑ d ∈ (0 : ℕ).divisors, if hd : 0 < d then d * cycleExponents τ (Nat.toPNat d hd) else 0 := by
  rw [pow_zero, cycleExponents_one, Finsupp.single_eq_same, Nat.divisors_zero, Finset.sum_empty]
  exact Fintype.card_ne_zero

end Equiv.Perm

