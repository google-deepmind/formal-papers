module

public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gessel–Reutenauer Single-Descent Cycle Formula and Grassmannian $n$-Cycles

This module formalizes the single-descent cycle enumeration of I. M. Gessel and C. Reutenauer
("Counting permutations with given cycle structure and descent set", *J. Combin. Theory Ser. A* 64
(1993), no. 2, 189–215, Theorem 9.4) and the resulting Möbius-inversion formula for Grassmannian
$n$-cycles (full $n$-cycles in `Equiv.Perm (Fin n)` with at most one descent):

1. **Full $n$-cycle characterizations and single-descent reduction**: bridges equating
   `σ.IsCycle ∧ σ.support.card = n` with `σ.cycleType = {n}`, `σ.partition.parts = {n} ∧ 2 ≤ n`,
   and `TauCeti.orbitCount σ = 1 ∧ 2 ≤ n`; fixed-point freeness (`σ x ≠ x`, in particular at `0`
   and `Fin.last`); positive descent count (`1 ≤ σ.descentCount`); equivalence of
   `σ.descentCount ≤ 1` with `σ.descentCount = 1` for full $n$-cycles; and unique descent-position
   characterization `σ.descentCount = 1 ↔ ∃! p : Fin (n - 1), ...`.
2. **Gessel–Reutenauer Theorem 9.4 (`Equiv.Perm.card_isFullCycle_unique_descentAt`)**: for $n \ge 2$
   and $1 \le i \le n - 1$, an unconditional bijective Lyndon-rank proof and Möbius-inversion
   calculation proving both
   $$n \cdot \lvert\{\sigma \in \mathfrak{S}_n \mid \sigma\text{ is an }n\text{-cycle and }
   \mathrm{Des}(\sigma) = \{i - 1\}\}\rvert
   = \sum_{d \mid \gcd(i, n)} \mu(d) \binom{n / d}{i / d}$$
   in $\mathbb{Z}$ and the exact $\mathbb{Q}$-valued formula with factor $1 / n$.
3. **Grassmannian $n$-cycle enumeration (`Equiv.Perm.grassmannianCycleCount`)**: boundary
   evaluations at $n = 0, 1$, the integer and rational Möbius-inversion formulas over proper
   divisors of $n$, the prime-degree specialization $(2^p - 2) / p$, the lower bound
   $1 \le \mathrm{grassmannianCycleCount}\ n$ for $n \ge 2$ witnessed by `finRotate n`, and
   concrete evaluations at $n = 3$ (with exact witness set `{finRotate 3, (finRotate 3)⁻¹}`)
   and $n = 4$.

## Main declarations

* `Equiv.Perm.instDecidableIsCycle`: constructive decidability of `Equiv.Perm.IsCycle` on finite
  types with decidable equality.
* `Equiv.Perm.isCycle_and_card_support_iff_cycleType_eq_singleton`,
  `Equiv.Perm.two_le_of_isCycle_of_card_support`,
  `Equiv.Perm.isCycle_and_card_support_iff_parts_partition`,
  `Equiv.Perm.isCycle_and_card_support_iff_parts_partition_of_le`,
  `Equiv.Perm.isCycle_and_card_support_iff_orbitCount`,
  `Equiv.Perm.isCycle_and_card_support_iff_orbitCount_of_le`: cycle-type, full-partition, and
  orbit-count characterizations of full $n$-cycles on `Fin n`.
* `Equiv.Perm.apply_ne_self_of_card_support`, `Equiv.Perm.apply_zero_ne_zero_of_card_support`,
  `Equiv.Perm.apply_last_ne_last_of_card_support`, `Equiv.Perm.one_le_descentCount_of_isCycle`,
  `Equiv.Perm.descentCount_le_one_and_isFullCycle_iff`,
  `Equiv.Perm.descentCount_eq_one_iff_succ`, `Equiv.Perm.descentCount_eq_one_iff`: fixed-point
  freeness, positive descent count, and single-descent characterizations.
* `Equiv.Perm.mul_card_isFullCycle_unique_descentAt`,
  `Equiv.Perm.card_isFullCycle_unique_descentAt`: Gessel–Reutenauer (1993) Theorem 9.4 in
  $\mathbb{Z}$ and $\mathbb{Q}$.
* `Equiv.Perm.grassmannianCycleCount`, `Equiv.Perm.grassmannianCycleCount_def`,
  `Equiv.Perm.grassmannianCycleCount_zero`, `Equiv.Perm.grassmannianCycleCount_one`,
  `Equiv.Perm.mul_grassmannianCycleCount_eq_sum_moebius`,
  `Equiv.Perm.grassmannianCycleCount_eq_rat`, `Equiv.Perm.mul_grassmannianCycleCount_prime`,
  `Equiv.Perm.grassmannianCycleCount_prime`, `Equiv.Perm.grassmannianCycleCount_prime_rat`:
  definition, boundary values, general Möbius formulas, and prime specialization.
* `Equiv.Perm.isCycle_and_card_support_finRotate`, `Equiv.Perm.descentSet_finRotate`,
  `Equiv.Perm.descentCount_finRotate`, `Equiv.Perm.one_le_grassmannianCycleCount`,
  `Equiv.Perm.grassmannianCycleCount_three`, `Equiv.Perm.filter_grassmannian_three`,
  `Equiv.Perm.grassmannianCycleCount_four`: `finRotate` witnesses, positivity for $n \ge 2$,
  and exact counts on `Fin 3` and `Fin 4`.

## References

* Stijn Cambie, Jun Yan, *Descents and inversions in powers of permutations*, arXiv:2408.01211
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

attribute [local instance] instDecidablePredIsDescentAt

/-- Constructive decidability of `Equiv.Perm.IsCycle` on finite types with decidable equality. -/
@[instance_reducible]
def instDecidableIsCycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    Decidable σ.IsCycle :=
  decidable_of_iff (∃ x : α, σ x ≠ x ∧ ∀ y : α, σ y ≠ y → σ.SameCycle x y)
    ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, fun y hy ↦ h y hy⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, fun _ hy ↦ h hy⟩⟩

attribute [local instance] instDecidableIsCycle

/-! ### Full $n$-cycle characterizations and single-descent reductions -/

section FullCycle

/-- A permutation `σ : Perm (Fin n)` is a full $n$-cycle if and only if its cycle type multiset
is `{n}`. -/
theorem isCycle_and_card_support_iff_cycleType_eq_singleton {n : ℕ} (σ : Perm (Fin n)) :
    (σ.IsCycle ∧ σ.supportFinset.card = n) ↔ σ.cycleType = {n} :=
  cycleType_eq_singleton_iff.symm

/-- Every full $n$-cycle on `Fin n` satisfies `2 ≤ n`. -/
theorem two_le_of_isCycle_of_card_support {n : ℕ} {σ : Perm (Fin n)} (hcyc : σ.IsCycle)
    (hcard : σ.supportFinset.card = n) : 2 ≤ n :=
  hcard ▸ hcyc.two_le_card_supportFinset

/-- A permutation `σ : Perm (Fin n)` is a full $n$-cycle if and only if its full cycle partition
has parts `{n}` and `2 ≤ n`. -/
theorem isCycle_and_card_support_iff_parts_partition {n : ℕ} (σ : Perm (Fin n)) :
    (σ.IsCycle ∧ σ.supportFinset.card = n) ↔ σ.partition.parts = {n} ∧ 2 ≤ n := by
  constructor
  · rintro ⟨hcyc, hcard⟩
    refine ⟨?_, two_le_of_isCycle_of_card_support hcyc hcard⟩
    rw [parts_partition, hcyc.cycleType, hcard, Fintype.card_fin, Nat.sub_self,
      Multiset.replicate_zero, add_zero]
  · rintro ⟨hparts, hn⟩
    have hct : σ.cycleType = {n} := by
      rw [← filter_parts_partition_eq_cycleType, hparts]
      simp [hn]
    exact (isCycle_and_card_support_iff_cycleType_eq_singleton σ).mpr hct

/-- For `2 ≤ n`, a permutation `σ : Perm (Fin n)` is a full $n$-cycle if and only if its full
cycle partition has parts `{n}`. -/
theorem isCycle_and_card_support_iff_parts_partition_of_le {n : ℕ} (hn : 2 ≤ n)
    (σ : Perm (Fin n)) : (σ.IsCycle ∧ σ.supportFinset.card = n) ↔ σ.partition.parts = {n} := by
  rw [isCycle_and_card_support_iff_parts_partition, and_iff_left hn]

/-- A permutation `σ : Perm (Fin n)` is a full $n$-cycle if and only if it has exactly one orbit
(`TauCeti.orbitCount σ = 1`) and `2 ≤ n`. -/
theorem isCycle_and_card_support_iff_orbitCount {n : ℕ} (σ : Perm (Fin n)) :
    (σ.IsCycle ∧ σ.supportFinset.card = n) ↔ TauCeti.orbitCount σ = 1 ∧ 2 ≤ n := by
  rw [isCycle_and_card_support_iff_parts_partition]
  refine and_congr_left fun _ ↦ ?_
  rw [orbitCount_eq_card_parts_partition]
  refine ⟨fun h ↦ by rw [h, Multiset.card_singleton], fun hcard ↦ ?_⟩
  obtain ⟨m, hm⟩ := Multiset.card_eq_one.mp hcard
  have hsum := σ.partition.parts_sum
  rw [hm, Multiset.sum_singleton, Fintype.card_fin] at hsum
  rw [hm, hsum]

/-- For `2 ≤ n`, a permutation `σ : Perm (Fin n)` is a full $n$-cycle if and only if
`TauCeti.orbitCount σ = 1`. -/
theorem isCycle_and_card_support_iff_orbitCount_of_le {n : ℕ} (hn : 2 ≤ n) (σ : Perm (Fin n)) :
    (σ.IsCycle ∧ σ.supportFinset.card = n) ↔ TauCeti.orbitCount σ = 1 := by
  rw [isCycle_and_card_support_iff_orbitCount, and_iff_left hn]

/-- A permutation `σ : Perm (Fin n)` with full support (`σ.support.card = n`) has no fixed
points. -/
theorem apply_ne_self_of_card_support {n : ℕ} {σ : Perm (Fin n)} (hcard : σ.supportFinset.card = n)
    (x : Fin n) : σ x ≠ x := by
  have huniv : σ.supportFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
  exact mem_supportFinset_iff.mp (huniv ▸ Finset.mem_univ x)

/-- A permutation `σ : Perm (Fin n)` (`[NeZero n]`) with full support moves `0`. -/
theorem apply_zero_ne_zero_of_card_support {n : ℕ} [NeZero n] {σ : Perm (Fin n)}
    (hcard : σ.supportFinset.card = n) : σ 0 ≠ 0 :=
  apply_ne_self_of_card_support hcard 0

/-- A permutation `σ : Perm (Fin (n + 1))` with full support moves `Fin.last n`. -/
theorem apply_last_ne_last_of_card_support {n : ℕ} {σ : Perm (Fin (n + 1))}
    (hcard : σ.supportFinset.card = n + 1) : σ (Fin.last n) ≠ Fin.last n :=
  apply_ne_self_of_card_support hcard (Fin.last n)

private lemma eq_one_of_descentCount_eq_zero {n : ℕ} {σ : Perm (Fin n)}
    (hdes : σ.descentCount = 0) : σ = 1 := by
  rcases n with _ | m
  · exact Subsingleton.elim σ 1
  · rw [descentCount_succ_eq_card_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at hdes
    have hstep : ∀ j : Fin m, σ j.castSucc < σ j.succ := fun j ↦
      lt_of_le_of_ne (not_lt.mp fun h ↦ hdes (Finset.mem_univ j) h) fun h ↦
        Fin.castSucc_lt_succ.ne (σ.injective h)
    have hle : ∀ x : Fin (m + 1), (x : ℕ) ≤ (σ x : ℕ) := by
      intro x
      refine Fin.induction (Nat.zero_le _) (fun k ih ↦ ?_) x
      have hlt : (k.castSucc : ℕ) < (σ k.succ : ℕ) :=
        lt_of_le_of_lt ih (Fin.lt_def.mp (hstep k))
      exact Nat.succ_le_of_lt hlt
    have hsum : ∑ x : Fin (m + 1), (x : ℕ) = ∑ x : Fin (m + 1), (σ x : ℕ) :=
      (Equiv.sum_comp σ Fin.val).symm
    have heq : ∀ x ∈ (Finset.univ : Finset (Fin (m + 1))), (x : ℕ) = (σ x : ℕ) :=
      (Finset.sum_eq_sum_iff_of_le fun x _ ↦ hle x).mp hsum
    ext x
    exact (heq x (Finset.mem_univ x)).symm

/-- Every cycle `σ : Perm (Fin n)` has at least one descent (`1 ≤ σ.descentCount`). -/
theorem one_le_descentCount_of_isCycle {n : ℕ} {σ : Perm (Fin n)} (hcyc : σ.IsCycle) :
    1 ≤ σ.descentCount := by
  by_contra hlt
  have h0 : σ.descentCount = 0 := by omega
  exact hcyc.ne_one (eq_one_of_descentCount_eq_zero h0)

/-- For any `σ : Perm (Fin n)`, being a full $n$-cycle with at most one descent is equivalent to
being a full $n$-cycle with exactly one descent. -/
theorem descentCount_le_one_and_isFullCycle_iff {n : ℕ} (σ : Perm (Fin n)) :
    (σ.IsCycle ∧ σ.supportFinset.card = n ∧ σ.descentCount ≤ 1) ↔
      (σ.IsCycle ∧ σ.supportFinset.card = n ∧ σ.descentCount = 1) := by
  refine ⟨fun ⟨hcyc, hcard, hle⟩ ↦ ⟨hcyc, hcard, ?_⟩,
    fun ⟨hcyc, hcard, heq⟩ ↦ ⟨hcyc, hcard, heq.le⟩⟩
  have h1 := one_le_descentCount_of_isCycle hcyc
  omega

/-- On `Fin (m + 1)`, `σ.descentCount = 1` holds if and only if there is a unique `p : Fin m`
with `σ.descentSet = {p.castSucc}`. -/
theorem descentCount_eq_one_iff_succ {m : ℕ} (σ : Perm (Fin (m + 1))) :
    σ.descentCount = 1 ↔ ∃! p : Fin m, σ.descentSet = {p.castSucc} := by
  rw [descentCount_def, Finset.card_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨p, hp, _⟩ ↦ ⟨p.castSucc, hp⟩⟩
  have hne : a ≠ Fin.last m := by
    rintro rfl
    exact not_mem_descentSet_last σ (ha ▸ Finset.mem_singleton_self _)
  obtain ⟨p, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
  refine ⟨p, ha, fun q hq ↦
    Fin.castSucc_injective m (Finset.singleton_injective (hq.symm.trans ha))⟩

/-- For `1 ≤ n`, a permutation `σ : Perm (Fin n)` satisfies `σ.descentCount = 1` if and only if
there is a unique `p : Fin (n - 1)` such that `σ.descentSet` is the singleton at `p`. -/
theorem descentCount_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    σ.descentCount = 1 ↔
      ∃! p : Fin (n - 1), σ.descentSet = {Fin.cast (Nat.sub_add_cancel hn) p.castSucc} := by
  rcases n with _ | m
  · omega
  · simpa using descentCount_eq_one_iff_succ σ

end FullCycle

/-! ### Bijective Lyndon-rank proof of Gessel–Reutenauer (1993) Theorem 9.4 -/

section GesselReutenauer

private def rot {n : ℕ} (t : Fin n) (w : Fin n → Bool) : Fin n → Bool :=
  fun u ↦ w (u + t)

private lemma rot_zero {n : ℕ} [NeZero n] (w : Fin n → Bool) : rot 0 w = w := by
  ext u
  simp [rot]

private lemma rot_rot {n : ℕ} (s t : Fin n) (w : Fin n → Bool) :
    rot s (rot t w) = rot (s + t) w := by
  ext u
  simp [rot, add_assoc]

private def wordLt {n : ℕ} (u v : Fin n → Bool) : Prop :=
  ∃ k : Fin n, (∀ m < k, u m = v m) ∧ u k = false ∧ v k = true

private instance instDecidableRelWordLt {n : ℕ} : DecidableRel (@wordLt n) :=
  fun u v ↦ inferInstanceAs
    (Decidable (∃ k : Fin n, (∀ m < k, u m = v m) ∧ u k = false ∧ v k = true))

private lemma wordLt_irrefl {n : ℕ} (u : Fin n → Bool) : ¬ wordLt u u := by
  rintro ⟨k, -, hfalse, htrue⟩
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

private lemma wordLt_trans {n : ℕ} {u v w : Fin n → Bool} (huv : wordLt u v)
    (hvw : wordLt v w) : wordLt u w := by
  rcases huv with ⟨k₁, heq₁, hu₁, hv₁⟩
  rcases hvw with ⟨k₂, heq₂, hv₂, hw₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ⟨k₁, fun m hm ↦ (heq₁ m hm).trans (heq₂ m (hm.trans hlt)), hu₁, by
      rw [← heq₂ k₁ hlt, hv₁]⟩
  · exact False.elim (Bool.false_ne_true (hv₂.symm.trans hv₁))
  · exact ⟨k₂, fun m hm ↦ (heq₁ m (hm.trans hgt)).trans (heq₂ m hm), by
      rw [heq₁ k₂ hgt, hv₂], hw₂⟩

private lemma wordLt_asymm {n : ℕ} {u v : Fin n → Bool} (huv : wordLt u v) : ¬ wordLt v u :=
  fun hvu ↦ wordLt_irrefl u (wordLt_trans huv hvu)

private lemma wordLt_trichotomy {n : ℕ} {u v : Fin n → Bool} (hne : u ≠ v) :
    wordLt u v ∨ wordLt v u := by
  let S : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ u m ≠ v m
  have hS : S.Nonempty := by
    by_contra hneS
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hneS
    exact hne (funext fun m ↦ not_not.mp (hneS (Finset.mem_univ m)))
  let k := S.min' hS
  have hk_ne : u k ≠ v k := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hlt_eq : ∀ m < k, u m = v m := fun m hm ↦ by
    by_contra hne_m
    exact not_lt_of_ge (Finset.min'_le S m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne_m⟩)) hm
  cases hu : u k <;> cases hv : v k
  · exact False.elim (hk_ne (hu.trans hv.symm))
  · exact Or.inl ⟨k, hlt_eq, hu, hv⟩
  · exact Or.inr ⟨k, fun m hm ↦ (hlt_eq m hm).symm, hv, hu⟩
  · exact False.elim (hk_ne (hu.trans hv.symm))

private lemma wordLt_rot_succ {n : ℕ} [NeZero n] {w : Fin n → Bool} {t₁ t₂ : Fin n}
    (hlt : wordLt (rot t₁ w) (rot t₂ w)) (heq0 : w t₁ = w t₂) :
    wordLt (rot (t₁ + 1) w) (rot (t₂ + 1) w) := by
  rcases hlt with ⟨k, hpref, hfalse, htrue⟩
  have hkpos : 0 < k.val := by
    by_contra h0
    have hk0 : k = 0 := Fin.ext (by simp [Nat.eq_zero_of_not_pos h0])
    subst hk0
    have h01 : rot t₁ w 0 = rot t₂ w 0 := by simpa [rot] using heq0
    exact Bool.false_ne_true (hfalse.symm.trans (h01.trans htrue))
  have hn2 : 2 ≤ n := by have := k.isLt; omega
  have h1val : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  let k' : Fin n := ⟨k.val - 1, by omega⟩
  have hk'_add : k' + 1 = k := Fin.ext (by
    simp [k', Fin.val_add, Nat.sub_add_cancel hkpos, Nat.mod_eq_of_lt k.isLt])
  refine ⟨k', fun m hm ↦ ?_, ?_, ?_⟩
  · have hm_lt : m.val < k.val - 1 := Fin.lt_def.mp hm
    have hm1_lt : m + 1 < k := Fin.lt_def.mpr (by
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      omega)
    have hadd₁ : m + (t₁ + 1) = (m + 1) + t₁ := by rw [add_comm t₁ 1, add_assoc]
    have hadd₂ : m + (t₂ + 1) = (m + 1) + t₂ := by rw [add_comm t₂ 1, add_assoc]
    simpa [rot, hadd₁, hadd₂] using hpref (m + 1) hm1_lt
  · have hadd₁ : k' + (t₁ + 1) = k + t₁ := by rw [← hk'_add, add_comm t₁ 1, add_assoc]
    simpa [rot, hadd₁] using hfalse
  · have hadd₂ : k' + (t₂ + 1) = k + t₂ := by rw [← hk'_add, add_comm t₂ 1, add_assoc]
    simpa [rot, hadd₂] using htrue

private def aperiodicWords (n i : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun w : Fin n → Bool ↦
    (∀ t : Fin n, rot t w = w → t.val = 0) ∧
      (Finset.univ.filter fun u : Fin n ↦ w u = false).card = i

private lemma mem_aperiodicWords {n i : ℕ} {w : Fin n → Bool} :
    w ∈ aperiodicWords n i ↔
      (∀ t : Fin n, rot t w = w → t.val = 0) ∧
        (Finset.univ.filter fun u : Fin n ↦ w u = false).card = i := by
  simp [aperiodicWords]

private lemma rot_injective_of_aperiodic {n : ℕ} [NeZero n] {w : Fin n → Bool}
    (hw : ∀ t : Fin n, rot t w = w → t.val = 0) : Function.Injective fun t : Fin n ↦ rot t w := by
  intro t₁ t₂ h
  dsimp only at h
  have hsub : rot (t₁ - t₂) w = w := by
    calc
      rot (t₁ - t₂) w = rot (-t₂) (rot t₁ w) := by
        rw [rot_rot, add_comm (-t₂) t₁, ← sub_eq_add_neg]
      _ = rot (-t₂) (rot t₂ w) := by rw [h]
      _ = w := by rw [rot_rot, neg_add_cancel, rot_zero]
  exact sub_eq_zero.mp (Fin.ext (hw (t₁ - t₂) hsub))

private def rk {n : ℕ} (w : Fin n → Bool) (t : Fin n) : Fin n :=
  ⟨(Finset.univ.filter fun s : Fin n ↦ wordLt (rot s w) (rot t w)).card, by
    have hsub : (Finset.univ.filter fun s : Fin n ↦ wordLt (rot s w) (rot t w)) ⊆
        Finset.univ.erase t := by
      intro s hs
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ s⟩
      rintro rfl
      exact wordLt_irrefl _ (Finset.mem_filter.mp hs).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin] at hle
    exact Nat.lt_of_le_of_lt hle (Nat.sub_lt t.pos one_pos)⟩

private lemma rk_lt_rk_of_wordLt {n : ℕ} {w : Fin n → Bool} {t₁ t₂ : Fin n}
    (hlt : wordLt (rot t₁ w) (rot t₂ w)) : rk w t₁ < rk w t₂ := by
  rw [Fin.lt_def]
  dsimp only [rk]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨t₁, ?_, ?_⟩)
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ s,
      wordLt_trans (Finset.mem_filter.mp hs).2 hlt⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, hlt⟩
  · intro hmem
    exact wordLt_irrefl _ (Finset.mem_filter.mp hmem).2

private lemma rk_lt_rk_iff {n : ℕ} [NeZero n] {w : Fin n → Bool}
    (hw : ∀ t : Fin n, rot t w = w → t.val = 0) (t₁ t₂ : Fin n) :
    rk w t₁ < rk w t₂ ↔ wordLt (rot t₁ w) (rot t₂ w) := by
  refine ⟨fun hrk ↦ ?_, rk_lt_rk_of_wordLt⟩
  by_contra hnot
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · exact lt_irrefl _ hrk
  · rcases wordLt_trichotomy (fun h ↦ hne (rot_injective_of_aperiodic hw h)) with h12 | h21
    · exact hnot h12
    · exact lt_asymm hrk (rk_lt_rk_of_wordLt h21)

private noncomputable def rkEquiv {n : ℕ} [NeZero n] {w : Fin n → Bool}
    (hw : ∀ t : Fin n, rot t w = w → t.val = 0) : Perm (Fin n) :=
  Equiv.ofBijective (rk w) ((Fintype.bijective_iff_injective_and_card (rk w)).mpr ⟨fun t₁ t₂ h ↦ by
    by_contra hne
    rcases wordLt_trichotomy (fun heq ↦ hne (rot_injective_of_aperiodic hw heq)) with h12 | h21
    · exact (ne_of_lt (rk_lt_rk_of_wordLt h12)) h
    · exact (ne_of_gt (rk_lt_rk_of_wordLt h21)) h, rfl⟩)

private lemma rk_eq_false_iff_lt {n i : ℕ} {w : Fin n → Bool}
    (hcnt : (Finset.univ.filter fun u : Fin n ↦ w u = false).card = i) (t : Fin n) :
    w t = false ↔ (rk w t).val < i := by
  let F : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ w u = false
  let _ : NeZero n := ⟨t.pos.ne'⟩
  constructor
  · intro ht
    have htF : t ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
    have hsub : (Finset.univ.filter fun s : Fin n ↦ wordLt (rot s w) (rot t w)) ⊆ F.erase t := by
      intro s hs
      have hlt : wordLt (rot s w) (rot t w) := (Finset.mem_filter.mp hs).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩⟩
      · rintro rfl; exact wordLt_irrefl _ hlt
      · by_contra htrue
        have hts : wordLt (rot t w) (rot s w) :=
          ⟨0, fun m hm ↦ False.elim (Nat.not_lt_zero m.val (Fin.lt_def.mp hm)),
            by simpa [rot] using ht,
            by simpa [rot] using Bool.eq_true_of_not_eq_false htrue⟩
        exact wordLt_asymm hlt hts
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem htF, hcnt] at hle
    exact Nat.lt_of_le_of_lt hle (Nat.sub_lt (hcnt ▸ Finset.card_pos.mpr ⟨t, htF⟩) one_pos)
  · intro hlt
    by_contra hne
    have hsub : F ⊆ Finset.univ.filter fun s : Fin n ↦ wordLt (rot s w) (rot t w) := fun s hs ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, 0,
        fun m hm ↦ False.elim (Nat.not_lt_zero m.val (Fin.lt_def.mp hm)),
        by simpa [rot] using (Finset.mem_filter.mp hs).2,
        by simpa [rot] using Bool.eq_true_of_not_eq_false hne⟩
    exact not_lt_of_ge (hcnt ▸ Finset.card_le_card hsub) hlt

private lemma finRotate_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
    (finRotate n ^ k) x = x + Fin.ofNat n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply, ih, finRotate_apply]
    ext
    simp [Fin.val_add, Nat.add_assoc, Nat.add_mod_mod]

private lemma finRotate_pow_zero {n : ℕ} [NeZero n] (t : Fin n) :
    (finRotate n ^ t.val) 0 = t := by
  rw [finRotate_pow_apply, zero_add]
  ext
  simp

private lemma pow_apply_bijective_of_isFullCycle {n : ℕ} {σ : Perm (Fin n)} (hcyc : σ.IsCycle)
    (hcard : σ.supportFinset.card = n) (x₀ : Fin n) :
    Function.Bijective fun t : Fin n ↦ (σ ^ t.val) x₀ := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, rfl⟩
  wlog hle : a.val ≤ b.val generalizing a b
  · exact (this b a hab.symm (le_of_not_ge hle)).symm
  have hx₀ : σ x₀ ≠ x₀ := apply_ne_self_of_card_support hcard x₀
  have hpow : σ ^ a.val = σ ^ b.val := hcyc.pow_eq_pow_iff.mpr ⟨x₀, hx₀, hab⟩
  have hsub1 : σ ^ (b.val - a.val) = 1 := by
    rw [pow_sub _ hle, mul_inv_eq_one]
    exact hpow.symm
  have hdvd : orderOf σ ∣ b.val - a.val := orderOf_dvd_iff_pow_eq_one.mpr hsub1
  rw [hcyc.orderOf, hcard] at hdvd
  have h0 : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  exact Fin.ext (by omega)

private lemma perm_pow_card_eq_one_of_isFullCycle {n : ℕ} {σ : Perm (Fin n)} (hcyc : σ.IsCycle)
    (hcard : σ.supportFinset.card = n) : σ ^ n = 1 :=
  calc
    σ ^ n = σ ^ σ.supportFinset.card := by rw [hcard]
    _ = σ ^ orderOf σ := by rw [hcyc.orderOf]
    _ = 1 := pow_orderOf_eq_one σ

private lemma pow_add_fin_apply_of_isFullCycle {n : ℕ} {σ : Perm (Fin n)}
    (hcyc : σ.IsCycle) (hcard : σ.supportFinset.card = n) (s t x₀ : Fin n) :
    (σ ^ (s + t).val) x₀ = (σ ^ s.val) ((σ ^ t.val) x₀) := by
  have hpow_n : σ ^ n = 1 := perm_pow_card_eq_one_of_isFullCycle hcyc hcard
  have hmod : ∀ k : ℕ, σ ^ (k % n) = σ ^ k := fun k ↦ by
    conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hpow_n, one_pow, one_mul]
  rw [Fin.val_add, hmod (s.val + t.val), pow_add, mul_apply]

private lemma lt_apply_of_no_descent_between {n : ℕ} {σ : Perm (Fin n)} {u₁ u₂ : Fin n}
    (hlt : u₁ < u₂)
    (hno : ∀ k : ℕ, (hk : k + 1 < n) → u₁.val ≤ k → k < u₂.val →
      (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ∉ σ.descentSet) :
    σ u₁ < σ u₂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hlt)
  induction d generalizing u₁ with
  | zero =>
    have hk : u₁.val + 1 < n := by omega
    have hnot := hno u₁.val hk le_rfl (by omega)
    rw [mem_descentSet_iff, isDescentAt_iff] at hnot
    dsimp only at hnot
    push Not at hnot
    have hle := hnot hk
    have hu₂ : (⟨u₁.val + 1, hk⟩ : Fin n) = u₂ := Fin.ext (by dsimp only; omega)
    rw [hu₂] at hle
    exact lt_of_le_of_ne hle (fun h ↦ hlt.ne (σ.injective h))
  | succ d ih =>
    have hmid_lt : u₁.val + 1 < n := by omega
    let mid : Fin n := ⟨u₁.val + 1, hmid_lt⟩
    have hstep : σ u₁ < σ mid := by
      have hnot := hno u₁.val hmid_lt le_rfl (by omega)
      rw [mem_descentSet_iff, isDescentAt_iff] at hnot
      dsimp only at hnot
      push Not at hnot
      have hle := hnot hmid_lt
      exact lt_of_le_of_ne hle (fun h ↦ by
        have := congrArg Fin.val (σ.injective h)
        dsimp [mid] at this
        omega)
    exact lt_trans hstep (ih (Fin.lt_def.mpr (by dsimp [mid]; omega))
      (fun k hk h1 h2 ↦ hno k hk (by dsimp [mid] at h1; omega) h2) (by dsimp [mid]; omega))

private lemma lt_apply_of_unique_descent {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1)
    {σ : Perm (Fin n)} (hdes : σ.descentSet = {⟨i - 1, by omega⟩}) {u₁ u₂ : Fin n}
    (hlt : u₁ < u₂) (heq : decide (i ≤ u₁.val) = decide (i ≤ u₂.val)) : σ u₁ < σ u₂ := by
  refine lt_apply_of_no_descent_between hlt fun k hk h1 h2 hmem ↦ ?_
  rw [hdes, Finset.mem_singleton] at hmem
  have hval : k = i - 1 := congrArg Fin.val hmem
  by_cases hu₁ : i ≤ u₁.val
  · omega
  · have hu₂ : ¬ i ≤ u₂.val := fun h ↦ Bool.false_ne_true (by simp [hu₁, h] at heq)
    omega

private noncomputable def lyndonRankFwd {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1)
    (w : aperiodicWords n i) :
    Finset.univ.filter (fun p : Perm (Fin n) × Fin n ↦
      p.1.IsCycle ∧ p.1.supportFinset.card = n ∧ p.1.descentSet = {⟨i - 1, by omega⟩}) := by
  let _ : NeZero n := ⟨by omega⟩
  have hw_mem := mem_aperiodicWords.mp w.property
  let r := rkEquiv hw_mem.1
  let σ : Perm (Fin n) := r.permCongr (finRotate n)
  have hσ_cyc : σ.IsCycle := by
    have hconj : σ = r * finRotate n * r⁻¹ :=
      Equiv.Perm.ext fun x ↦ by simp [σ, mul_apply]
    rw [hconj]
    exact (isCycle_finRotate_of_le hn).conj
  refine ⟨(σ, r 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_cyc, ?_, ?_⟩⟩
  · rw [← sum_cycleType, cycleType_permCongr, sum_cycleType, supportFinset_finRotate_of_le hn,
      Finset.card_univ, Fintype.card_fin]
  · have hstep_lt : ∀ k : Fin (n - 1), k.val ≠ i - 1 →
        σ ⟨k.val, by omega⟩ < σ ⟨k.val + 1, by omega⟩ := by
      intro k hk_ne
      obtain ⟨t₁, ht₁⟩ := r.surjective ⟨k.val, by omega⟩
      obtain ⟨t₂, ht₂⟩ := r.surjective ⟨k.val + 1, by omega⟩
      have hrk12 : rk w.val t₁ < rk w.val t₂ := by
        change r t₁ < r t₂
        rw [ht₁, ht₂]
        exact Fin.lt_def.mpr (Nat.lt_succ_self k.val)
      have hrot12 := (rk_lt_rk_iff hw_mem.1 t₁ t₂).mp hrk12
      have hsame : w.val t₁ = w.val t₂ := by
        have hiff : w.val t₁ = false ↔ w.val t₂ = false := by
          rw [rk_eq_false_iff_lt hw_mem.2 t₁, rk_eq_false_iff_lt hw_mem.2 t₂]
          change (r t₁).val < i ↔ (r t₂).val < i
          rw [ht₁, ht₂]
          change k.val < i ↔ k.val + 1 < i
          omega
        cases h1 : w.val t₁ <;> cases h2 : w.val t₂ <;> simp_all
      have hσ1 : σ ⟨k.val, by omega⟩ = rk w.val (t₁ + 1) := by
        change (r.permCongr (finRotate n)) ⟨k.val, _⟩ = r (t₁ + 1)
        rw [← ht₁, Equiv.permCongr_apply, r.symm_apply_apply, finRotate_apply]
      have hσ2 : σ ⟨k.val + 1, by omega⟩ = rk w.val (t₂ + 1) := by
        change (r.permCongr (finRotate n)) ⟨k.val + 1, _⟩ = r (t₂ + 1)
        rw [← ht₂, Equiv.permCongr_apply, r.symm_apply_apply, finRotate_apply]
      rw [hσ1, hσ2]
      exact (rk_lt_rk_iff hw_mem.1 (t₁ + 1) (t₂ + 1)).mpr (wordLt_rot_succ hrot12 hsame)
    have hsub : σ.descentSet ⊆ {⟨i - 1, by omega⟩} := by
      intro x hx
      rw [mem_descentSet_iff, isDescentAt_iff] at hx
      rcases hx with ⟨hxlt, hdesc⟩
      rw [Finset.mem_singleton]
      by_contra hne
      exact lt_asymm (hstep_lt ⟨x.val, by omega⟩ fun hv ↦ hne (Fin.ext hv)) hdesc
    have hne_empty : σ.descentSet ≠ ∅ := fun hemp ↦ by
      have hdes0 : σ.descentCount = 0 := by rw [descentCount_def, hemp, Finset.card_empty]
      exact hσ_cyc.ne_one (eq_one_of_descentCount_eq_zero hdes0)
    obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.mp hne_empty
    exact Finset.Subset.antisymm hsub
      (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (hsub hy)) ▸ hy))

private lemma lyndonRankBwd_wordLt {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1)
    {σ : Perm (Fin n)} (hcyc : σ.IsCycle) (hcard : σ.supportFinset.card = n)
    (hdes : σ.descentSet = {⟨i - 1, by omega⟩}) {u₁ u₂ : Fin n} (hlt : u₁ < u₂) :
    wordLt (fun s : Fin n ↦ decide (i ≤ ((σ ^ s.val) u₁).val))
      (fun s : Fin n ↦ decide (i ≤ ((σ ^ s.val) u₂).val)) := by
  let f₁ : Fin n → Bool := fun s ↦ decide (i ≤ ((σ ^ s.val) u₁).val)
  let f₂ : Fin n → Bool := fun s ↦ decide (i ≤ ((σ ^ s.val) u₂).val)
  have hind : ∀ m : ℕ, (hm : m < n) → (∀ s : Fin n, s.val < m → f₁ s = f₂ s) →
      (σ ^ m) u₁ < (σ ^ m) u₂ := by
    intro m
    induction m with
    | zero => intro _ _; simpa using hlt
    | succ m ih =>
      intro hm hpref
      have hlt_m := ih (Nat.lt_of_succ_lt hm) fun s hs ↦ hpref s (Nat.lt_succ_of_lt hs)
      have heq_m := hpref ⟨m, Nat.lt_of_succ_lt hm⟩ (Nat.lt_succ_self m)
      simpa [pow_succ', mul_apply] using lt_apply_of_unique_descent hi1 hi2 hdes hlt_m heq_m
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ f₁ s ≠ f₂ s
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have hall : ∀ s : Fin n, f₁ s = f₂ s := fun s ↦ not_not.mp (hne (Finset.mem_univ s))
    obtain ⟨m, hm⟩ := (pow_apply_bijective_of_isFullCycle hcyc hcard u₁).2 ⟨n - 1, by omega⟩
    have hlt_m := hind m.val m.isLt fun s _ ↦ hall s
    dsimp only at hm
    rw [hm] at hlt_m
    exact not_lt_of_ge (Fin.le_def.mpr (Nat.le_pred_of_lt ((σ ^ m.val) u₂).isLt)) hlt_m
  let k := S.min' hS
  have hk_ne : f₁ k ≠ f₂ k := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hpref_k : ∀ s < k, f₁ s = f₂ s := fun s hs ↦ by
    by_contra hne_s
    exact not_lt_of_ge (Finset.min'_le S s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne_s⟩)) hs
  have hlt_k : (σ ^ k.val) u₁ < (σ ^ k.val) u₂ :=
    hind k.val k.isLt fun s hs ↦ hpref_k s (Fin.lt_def.mpr hs)
  have hft : f₁ k = false ∧ f₂ k = true := by
    cases h1 : f₁ k <;> cases h2 : f₂ k
    · exact False.elim (hk_ne (h1.trans h2.symm))
    · exact ⟨rfl, rfl⟩
    · have hi_le : i ≤ ((σ ^ k.val) u₁).val := by simpa [f₁] using h1
      have h_lt_i : ((σ ^ k.val) u₂).val < i := by simpa [f₂] using h2
      have hk_val := Fin.lt_def.mp hlt_k
      omega
    · exact False.elim (hk_ne (h1.trans h2.symm))
  exact ⟨k, hpref_k, hft.1, hft.2⟩

private noncomputable def lyndonRankBwd {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1)
    (p : Finset.univ.filter (fun p : Perm (Fin n) × Fin n ↦
      p.1.IsCycle ∧ p.1.supportFinset.card = n ∧ p.1.descentSet = {⟨i - 1, by omega⟩})) :
    aperiodicWords n i := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨hcyc, hcard, hdes⟩ := (Finset.mem_filter.mp p.property).2
  let σ := p.val.1
  let x₀ := p.val.2
  let w : Fin n → Bool := fun t ↦ decide (i ≤ ((σ ^ t.val) x₀).val)
  have hbij := pow_apply_bijective_of_isFullCycle hcyc hcard x₀
  refine ⟨w, mem_aperiodicWords.mpr ⟨?_, ?_⟩⟩
  · intro t ht
    by_contra ht0
    have hneq : (σ ^ t.val) x₀ ≠ x₀ := fun heq ↦ ht0 <| by
      have h0 : (σ ^ (0 : Fin n).val) x₀ = (σ ^ t.val) x₀ := by simpa using heq.symm
      exact congrArg Fin.val (hbij.1 h0).symm
    have hword_rot : ∀ r s : Fin n, rot r w s = decide (i ≤ ((σ ^ s.val) ((σ ^ r.val) x₀)).val) :=
      fun r s ↦ by
        dsimp only [rot, w]
        rw [pow_add_fin_apply_of_isFullCycle hcyc hcard s r x₀]
    have hcongr : (fun s : Fin n ↦ decide (i ≤ ((σ ^ s.val) ((σ ^ t.val) x₀)).val)) =
        (fun s : Fin n ↦ decide (i ≤ ((σ ^ s.val) x₀).val)) := by
      ext s
      simpa [hword_rot, rot_zero] using congrFun (ht.trans (rot_zero w).symm) s
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hwlt := lyndonRankBwd_wordLt hn hi1 hi2 hcyc hcard hdes hlt
      rw [hcongr] at hwlt
      exact wordLt_irrefl _ hwlt
    · have hwlt := lyndonRankBwd_wordLt hn hi1 hi2 hcyc hcard hdes hgt
      rw [hcongr] at hwlt
      exact wordLt_irrefl _ hwlt
  · let e : Fin n ≃ Fin n := Equiv.ofBijective (fun t ↦ (σ ^ t.val) x₀) hbij
    have hcard_eq : (Finset.univ.filter fun u : Fin n ↦ w u = false).card =
        (Finset.univ.filter fun y : Fin n ↦ y.val < i).card := by
      refine Finset.card_bij (fun t _ ↦ e t)
        (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp ht).2
          simpa [e, w] using this⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun y hy ↦ ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hylt : y.val < i := (Finset.mem_filter.mp hy).2
          have he_eq : (σ ^ (e.symm y).val) x₀ = y := e.apply_symm_apply y
          simp [w, he_eq, not_le_of_gt hylt]⟩, e.apply_symm_apply y⟩)
    rw [hcard_eq]
    have hfilt : (Finset.univ.filter fun y : Fin n ↦ y.val < i) =
        (Finset.range i).attach.map ⟨fun k ↦ ⟨k.val, by
          have := Finset.mem_range.mp k.property
          omega⟩,
          fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hy ↦ ⟨y.val, hy, Fin.ext rfl⟩, fun ⟨k, hk, hky⟩ ↦ hky ▸ hk⟩
    rw [hfilt, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma card_aperiodicWords_eq_mul_card_isFullCycle {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i)
    (hi2 : i ≤ n - 1) :
    (aperiodicWords n i).card = n *
      (Finset.univ.filter fun σ : Perm (Fin n) ↦
        σ.IsCycle ∧ σ.supportFinset.card = n ∧ σ.descentSet = {⟨i - 1, by omega⟩}).card := by
  let _ : NeZero n := ⟨by omega⟩
  let P := Finset.univ.filter (fun p : Perm (Fin n) × Fin n ↦
    p.1.IsCycle ∧ p.1.supportFinset.card = n ∧ p.1.descentSet = {⟨i - 1, by omega⟩})
  let Q := Finset.univ.filter fun σ : Perm (Fin n) ↦
    σ.IsCycle ∧ σ.supportFinset.card = n ∧ σ.descentSet = {⟨i - 1, by omega⟩}
  have hP_card : P.card = n * Q.card := by
    have hprod : P = Q ×ˢ (Finset.univ : Finset (Fin n)) := by ext ⟨σ, x₀⟩; simp [P, Q]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [← hP_card]
  refine Finset.card_eq_of_equiv ⟨lyndonRankFwd hn hi1 hi2, lyndonRankBwd hn hi1 hi2, ?_, ?_⟩
  · intro ⟨w, hw⟩
    ext t
    have hw_mem := mem_aperiodicWords.mp hw
    let r := rkEquiv hw_mem.1
    let σ : Perm (Fin n) := r.permCongr (finRotate n)
    have hpow : (σ ^ t.val) (r 0) = r t := by
      have hpow_congr : σ ^ t.val = r.permCongr (finRotate n ^ t.val) :=
        (map_pow (Equiv.permCongrHom r) (finRotate n) t.val).symm
      rw [hpow_congr, Equiv.permCongr_apply, r.symm_apply_apply, finRotate_pow_zero]
    change decide (i ≤ ((σ ^ t.val) (r 0)).val) = w t
    rw [hpow]
    have hfa : w t = false ↔ (rk w t).val < i := rk_eq_false_iff_lt hw_mem.2 t
    have hval : (r t).val = (rk w t).val := rfl
    rw [hval]
    cases hwt : w t
    · have hlt : (rk w t).val < i := hfa.mp hwt
      simp [not_le_of_gt hlt]
    · have hge : i ≤ (rk w t).val := by
        by_contra hlt
        exact Bool.false_ne_true ((hfa.mpr (lt_of_not_ge hlt)).symm.trans hwt)
      simp [hge]
  · intro ⟨⟨σ, x₀⟩, hp⟩
    obtain ⟨hcyc, hcard, hdes⟩ := (Finset.mem_filter.mp hp).2
    let w : Fin n → Bool := fun t ↦ decide (i ≤ ((σ ^ t.val) x₀).val)
    have hw_ap : ∀ t : Fin n, rot t w = w → t.val = 0 :=
      (mem_aperiodicWords.mp (lyndonRankBwd hn hi1 hi2 ⟨(σ, x₀), hp⟩).property).1
    have hbij := pow_apply_bijective_of_isFullCycle hcyc hcard x₀
    have hrk_eq : ∀ t : Fin n, rk w t = (σ ^ t.val) x₀ := by
      intro t
      have hword_rot : ∀ r u : Fin n,
          rot r w u = decide (i ≤ ((σ ^ u.val) ((σ ^ r.val) x₀)).val) := fun r u ↦ by
        dsimp only [rot, w]
        rw [pow_add_fin_apply_of_isFullCycle hcyc hcard u r x₀]
      have hfilt : (Finset.univ.filter fun s : Fin n ↦ wordLt (rot s w) (rot t w)) =
          Finset.univ.filter fun s : Fin n ↦ (σ ^ s.val) x₀ < (σ ^ t.val) x₀ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ by
          have hst := lyndonRankBwd_wordLt hn hi1 hi2 hcyc hcard hdes hlt
          simpa [fun r ↦ funext (hword_rot r)] using hst⟩
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
        · obtain rfl : s = t := hbij.1 heq.symm
          exact wordLt_irrefl _ hlt
        · have hts := lyndonRankBwd_wordLt hn hi1 hi2 hcyc hcard hdes hgt
          exact wordLt_asymm hlt (by simpa [fun r ↦ funext (hword_rot r)] using hts)
      let e : Fin n ≃ Fin n := Equiv.ofBijective (fun s ↦ (σ ^ s.val) x₀) hbij
      have hbij_lt :
          (Finset.univ.filter fun s : Fin n ↦ (σ ^ s.val) x₀ < (σ ^ t.val) x₀).card =
            (Finset.univ.filter fun y : Fin n ↦ y < (σ ^ t.val) x₀).card :=
        Finset.card_bij (fun s _ ↦ e s)
          (fun _ hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun y hy ↦ ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have he_eq : (σ ^ (e.symm y).val) x₀ = y := e.apply_symm_apply y
            rw [he_eq]
            exact (Finset.mem_filter.mp hy).2⟩, e.apply_symm_apply y⟩)
      have hIio : (Finset.univ.filter fun y : Fin n ↦ y < (σ ^ t.val) x₀) =
          Finset.Iio ((σ ^ t.val) x₀) := by ext y; simp
      exact Fin.ext (by simp [rk, hfilt, hbij_lt, hIio, Fin.card_Iio])
    have hx₀_eq : (lyndonRankFwd hn hi1 hi2 (lyndonRankBwd hn hi1 hi2 ⟨(σ, x₀), hp⟩)).val.2 =
      x₀ := by
      dsimp only [lyndonRankFwd, lyndonRankBwd]
      change rk w 0 = x₀
      rw [hrk_eq 0, Fin.val_zero, pow_zero, one_apply]
    have hσ_eq : (lyndonRankFwd hn hi1 hi2 (lyndonRankBwd hn hi1 hi2 ⟨(σ, x₀), hp⟩)).val.1 = σ := by
      refine Equiv.Perm.ext fun y ↦ ?_
      obtain ⟨t, rfl⟩ := hbij.2 y
      dsimp only [lyndonRankFwd, lyndonRankBwd]
      change (rkEquiv hw_ap).permCongr (finRotate n) ((σ ^ t.val) x₀) = σ ((σ ^ t.val) x₀)
      have hrt : (σ ^ t.val) x₀ = rkEquiv hw_ap t := (hrk_eq t).symm
      rw [hrt, Equiv.permCongr_apply, (rkEquiv hw_ap).symm_apply_apply, finRotate_apply]
      change rk w (t + 1) = σ (rk w t)
      rw [hrk_eq (t + 1), hrk_eq t, add_comm t 1,
        pow_add_fin_apply_of_isFullCycle hcyc hcard 1 t x₀]
      have h1val : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [h1val, pow_one]
    exact Subtype.ext (Prod.ext hσ_eq hx₀_eq)

private def wordsWithCount (n i : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun w : Fin n → Bool ↦
    (Finset.univ.filter fun u : Fin n ↦ w u = false).card = i

private lemma card_wordsWithCount (n i : ℕ) : (wordsWithCount n i).card = n.choose i := by
  have heq : (wordsWithCount n i).card = ((Finset.univ : Finset (Fin n)).powersetCard i).card := by
    refine Finset.card_bij (fun w _ ↦ Finset.univ.filter fun u : Fin n ↦ w u = false)
      (fun w hw ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩)
      ?_ ?_
    · intro w₁ _ w₂ _ h
      ext u
      have hu : w₁ u = false ↔ w₂ u = false := by simpa using Finset.ext_iff.mp h u
      cases h1 : w₁ u <;> cases h2 : w₂ u <;> simp_all
    · intro s hs
      refine ⟨fun u ↦ !decide (u ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hfilt : (Finset.univ.filter fun u : Fin n ↦ (!decide (u ∈ s)) = false) = s := by
          ext u; simp
        rw [hfilt, (Finset.mem_powersetCard.mp hs).2]
      · ext u; simp
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma word_period_dvd {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    ∃ p : ℕ, 0 < p ∧ ∀ u : Fin n, w ⟨(u.val + p) % n, Nat.mod_lt _ hn⟩ = w u :=
  ⟨n, hn, fun u ↦ by simp [Nat.mod_eq_of_lt u.isLt]⟩

private noncomputable def minPeriod {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) : ℕ :=
  Nat.find (word_period_dvd hn w)

private lemma minPeriod_pos {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) : 0 < minPeriod hn w :=
  (Nat.find_spec (word_period_dvd hn w)).1

private lemma minPeriod_spec {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) (u : Fin n) :
    w ⟨(u.val + minPeriod hn w) % n, Nat.mod_lt _ hn⟩ = w u :=
  (Nat.find_spec (word_period_dvd hn w)).2 u

private lemma word_apply_add_mul_period {n p : ℕ} (hn : 0 < n) (w : Fin n → Bool)
    (hp : ∀ u : Fin n, w ⟨(u.val + p) % n, Nat.mod_lt _ hn⟩ = w u) (k : ℕ) (u : Fin n) :
    w ⟨(u.val + p * k) % n, Nat.mod_lt _ hn⟩ = w u := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt u.isLt]
  | succ k ih =>
    have hstep : ((u.val + p * k) % n + p) % n = (u.val + p * (k + 1)) % n := by
      rw [Nat.mod_add_mod, Nat.mul_succ, ← add_assoc]
    have h1 := hp ⟨(u.val + p * k) % n, Nat.mod_lt _ hn⟩
    exact (congrArg w (Fin.ext hstep)).symm.trans (h1.trans ih)

private lemma minPeriod_dvd_of_period {n p : ℕ} (hn : 0 < n) (w : Fin n → Bool)
    (hp : ∀ u : Fin n, w ⟨(u.val + p) % n, Nat.mod_lt _ hn⟩ = w u) : minPeriod hn w ∣ p := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hr0
  have hrpos : 0 < p % minPeriod hn w := Nat.pos_of_ne_zero hr0
  have hrlt : p % minPeriod hn w < minPeriod hn w := Nat.mod_lt p (minPeriod_pos hn w)
  have hper : ∀ u : Fin n, w ⟨(u.val + p % minPeriod hn w) % n, Nat.mod_lt _ hn⟩ = w u := by
    intro u
    have hmul := word_apply_add_mul_period hn w (minPeriod_spec hn w) (p / minPeriod hn w)
      ⟨(u.val + p % minPeriod hn w) % n, Nat.mod_lt _ hn⟩
    have hmod_eq :
        ((u.val + p % minPeriod hn w) % n + minPeriod hn w * (p / minPeriod hn w)) % n =
          (u.val + p) % n := by
      rw [Nat.mod_add_mod, add_assoc, add_comm (p % minPeriod hn w), Nat.div_add_mod]
    exact hmul.symm.trans (congrArg w (Fin.ext hmod_eq)) |>.trans (hp u)
  exact Nat.find_min (word_period_dvd hn w) hrlt ⟨hrpos, hper⟩

private lemma minPeriod_dvd_len {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) : minPeriod hn w ∣ n :=
  minPeriod_dvd_of_period hn w fun u ↦ by simp [Nat.mod_eq_of_lt u.isLt]

private def repeatWord {n p : ℕ} (hp : 0 < p) (v : Fin p → Bool) (u : Fin n) : Bool :=
  v ⟨u.val % p, Nat.mod_lt _ hp⟩

private lemma card_filter_repeatWord {p d : ℕ} (hp : 0 < p) (v : Fin p → Bool) :
    (Finset.univ.filter fun u : Fin (p * d) ↦ repeatWord hp v u = false).card =
      d * (Finset.univ.filter fun r : Fin p ↦ v r = false).card := by
  have hbij :
      (Finset.univ.filter fun u : Fin (p * d) ↦ repeatWord hp v u = false).card =
        ((Finset.univ : Finset (Fin d)) ×ˢ
          (Finset.univ.filter fun r : Fin p ↦ v r = false)).card := by
    refine Finset.card_bij
      (fun u _ ↦ (⟨u.val / p, Nat.div_lt_of_lt_mul u.isLt⟩,
        ⟨u.val % p, Nat.mod_lt _ hp⟩))
      (fun _ hu ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩⟩)
      (fun u₁ _ u₂ _ h ↦ Fin.ext (by
        have hq : u₁.val / p = u₂.val / p := congrArg (fun z ↦ z.1.val) h
        have hr : u₁.val % p = u₂.val % p := congrArg (fun z ↦ z.2.val) h
        rw [← Nat.div_add_mod u₁.val p, ← Nat.div_add_mod u₂.val p, hq, hr]))
      ?_
    rintro ⟨q, r⟩ hqr
    have hlt : q.val * p + r.val < p * d := by nlinarith [q.isLt, r.isLt]
    have hmod : (q.val * p + r.val) % p = r.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hdiv : (q.val * p + r.val) / p = q.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt r.isLt, add_zero]
    refine ⟨⟨q.val * p + r.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Prod.ext (Fin.ext hdiv) (Fin.ext hmod)⟩
    simpa [repeatWord, hmod] using (Finset.mem_filter.mp (Finset.mem_product.mp hqr).2).2
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma minPeriod_repeatWord {b₀ m k : ℕ} (hb₀ : 0 < b₀) (hm : 0 < m)
    (hk_pos : 0 < k) (hk_dvd : k ∣ m) (v : Fin (k * b₀) → Bool)
    (hv_ap : ∀ t : Fin (k * b₀), rot t v = v → t.val = 0) :
    minPeriod (Nat.mul_pos hm hb₀) (repeatWord (Nat.mul_pos hk_pos hb₀) v) = k * b₀ := by
  let N := m * b₀
  let p := k * b₀
  have hN : 0 < N := Nat.mul_pos hm hb₀
  have hp_pos : 0 < p := Nat.mul_pos hk_pos hb₀
  have hp_dvd : p ∣ N := Nat.mul_dvd_mul_right hk_dvd b₀
  have hper_p : ∀ u : Fin N,
      repeatWord hp_pos v ⟨(u.val + p) % N, Nat.mod_lt _ hN⟩ = repeatWord hp_pos v u := by
    intro u
    dsimp only [repeatWord]
    refine congrArg v (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_mod_of_dvd _ hp_dvd, Nat.add_mod_right]
  apply Nat.dvd_antisymm (minPeriod_dvd_of_period hN _ hper_p)
  let mp := minPeriod hN (repeatWord hp_pos v)
  have hmp_le : mp ≤ p := Nat.le_of_dvd hp_pos (minPeriod_dvd_of_period hN _ hper_p)
  by_cases hlt : mp < p
  · let _ : NeZero p := ⟨hp_pos.ne'⟩
    let t : Fin p := ⟨mp, hlt⟩
    have ht0 : t.val ≠ 0 := (minPeriod_pos hN (repeatWord hp_pos v)).ne'
    have hrot_v : rot t v = v := by
      ext r
      have hw_spec := minPeriod_spec hN (repeatWord hp_pos v)
        ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_dvd hN hp_dvd)⟩
      dsimp only [repeatWord] at hw_spec
      have hadd_mod : ((r.val + minPeriod hN (repeatWord hp_pos v)) % N) % p = (r + t).val := by
        rw [Nat.mod_mod_of_dvd _ hp_dvd, Fin.val_add]
      have hr_mod : r.val % p = r.val := Nat.mod_eq_of_lt r.isLt
      have hl : v (r + t) =
          v ⟨((r.val + minPeriod hN (repeatWord hp_pos v)) % N) % p, Nat.mod_lt _ hp_pos⟩ :=
        congrArg v (Fin.ext hadd_mod.symm)
      have hr : v ⟨r.val % p, Nat.mod_lt _ hp_pos⟩ = v r := congrArg v (Fin.ext hr_mod)
      exact hl.trans (hw_spec.trans hr)
    exact False.elim (ht0 (hv_ap t hrot_v))
  · exact dvd_of_eq (le_antisymm (not_lt.mp hlt) hmp_le)

private lemma eq_repeatWord_of_wordsWithCount {b₀ c₀ m : ℕ} (hb₀ : 0 < b₀)
    (hcop : Nat.Coprime c₀ b₀) (hm : 0 < m) {w : Fin (m * b₀) → Bool}
    (hw : w ∈ wordsWithCount (m * b₀) (m * c₀)) :
    ∃ k : ℕ, ∃ hk : k ∈ m.divisors, ∃ v : Fin (k * b₀) → Bool,
      v ∈ aperiodicWords (k * b₀) (k * c₀) ∧
        repeatWord (Nat.mul_pos (Nat.pos_of_mem_divisors hk) hb₀) v = w := by
  let N := m * b₀
  let I := m * c₀
  have hN : 0 < N := Nat.mul_pos hm hb₀
  have hw_cnt : (Finset.univ.filter fun u : Fin N ↦ w u = false).card = I :=
    (Finset.mem_filter.mp hw).2
  let p := minPeriod hN w
  have hp_pos : 0 < p := minPeriod_pos hN w
  have hp_dvd : p ∣ N := minPeriod_dvd_len hN w
  let d := N / p
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hN hp_dvd) hp_pos
  have hN_eq : N = p * d := (Nat.mul_div_cancel' hp_dvd).symm
  let v : Fin p → Bool := fun r ↦ w ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_dvd hN hp_dvd)⟩
  have hw_repeat : ∀ u : Fin N, w u = v ⟨u.val % p, Nat.mod_lt _ hp_pos⟩ := fun u ↦ by
    have hdiv_mod : (u.val % p + p * (u.val / p)) % N = u.val := by
      rw [Nat.add_comm, Nat.div_add_mod, Nat.mod_eq_of_lt u.isLt]
    have hmul := word_apply_add_mul_period hN w (minPeriod_spec hN w) (u.val / p)
      ⟨u.val % p, lt_of_lt_of_le (Nat.mod_lt _ hp_pos) (Nat.le_of_dvd hN hp_dvd)⟩
    exact (congrArg w (Fin.ext hdiv_mod)).symm.trans hmul
  have hv_ap : ∀ t : Fin p, rot t v = v → t.val = 0 := by
    intro t ht
    let _ : NeZero p := ⟨hp_pos.ne'⟩
    have hper_t : ∀ u : Fin N, w ⟨(u.val + t.val) % N, Nat.mod_lt _ hN⟩ = w u := by
      intro u
      rw [hw_repeat ⟨(u.val + t.val) % N, Nat.mod_lt _ hN⟩, hw_repeat u]
      have hmod : ((u.val + t.val) % N) % p = (⟨u.val % p, Nat.mod_lt _ hp_pos⟩ + t).val := by
        rw [Nat.mod_mod_of_dvd _ hp_dvd, Fin.val_add, Nat.mod_add_mod]
      simpa [rot, hmod] using congrFun ht ⟨u.val % p, Nat.mod_lt _ hp_pos⟩
    exact Nat.eq_zero_of_dvd_of_lt (minPeriod_dvd_of_period hN w hper_t) t.isLt
  let j := (Finset.univ.filter fun r : Fin p ↦ v r = false).card
  have hI_eq : I = d * j := by
    rw [← hw_cnt]
    have hbij1 : (Finset.univ.filter fun u : Fin N ↦ w u = false).card =
        (Finset.univ.filter fun u : Fin (p * d) ↦ repeatWord hp_pos v u = false).card :=
      Finset.card_bij (fun u _ ↦ Fin.cast hN_eq u)
        (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [repeatWord, Fin.val_cast, ← hw_repeat u] using (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h ↦ Fin.cast_injective hN_eq h)
        (fun u hu ↦ ⟨Fin.cast hN_eq.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hw_repeat]
          simpa [repeatWord, Fin.val_cast] using (Finset.mem_filter.mp hu).2⟩, by simp⟩)
    rw [hbij1, card_filter_repeatWord hp_pos v]
  have hd_dvd_m : d ∣ m := by
    have hd_dvd_N : d ∣ m * b₀ := ⟨p, by change N = d * p; rw [hN_eq, mul_comm]⟩
    have hd_gcd : d ∣ Nat.gcd (m * c₀) (m * b₀) := Nat.dvd_gcd ⟨j, hI_eq⟩ hd_dvd_N
    rwa [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hd_gcd
  let k := m / d
  have hk_mem : k ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd_m, hm.ne'⟩
  have hp_eq : k * b₀ = p := Nat.mul_left_cancel hd_pos <| calc
    d * (k * b₀) = (d * k) * b₀ := by ring
    _ = m * b₀ := by rw [Nat.mul_div_cancel' hd_dvd_m]
    _ = d * p := by change N = d * p; rw [hN_eq, mul_comm]
  have hj_eq : k * c₀ = j := Nat.mul_left_cancel hd_pos <| calc
    d * (k * c₀) = (d * k) * c₀ := by ring
    _ = m * c₀ := by rw [Nat.mul_div_cancel' hd_dvd_m]
    _ = d * j := hI_eq
  let v' : Fin (k * b₀) → Bool := fun r ↦ v (Fin.cast hp_eq r)
  have hv'_mem : v' ∈ aperiodicWords (k * b₀) (k * c₀) := by
    refine mem_aperiodicWords.mpr ⟨fun t ht ↦ ?_, ?_⟩
    · let _ : NeZero (k * b₀) := ⟨(hp_eq.symm ▸ hp_pos).ne'⟩
      let _ : NeZero p := ⟨hp_pos.ne'⟩
      have hrot_v : rot (Fin.cast hp_eq t) v = v := by
        ext r
        have hcast_add : Fin.cast hp_eq (Fin.cast hp_eq.symm r + t) = r + Fin.cast hp_eq t :=
          Fin.ext (by simp [Fin.val_add, hp_eq])
        simpa [v', rot, hcast_add] using congrFun ht (Fin.cast hp_eq.symm r)
      simpa [Fin.val_cast] using hv_ap (Fin.cast hp_eq t) hrot_v
    · rw [hj_eq]
      refine Finset.card_bij (fun r _ ↦ Fin.cast hp_eq r)
        (fun _ hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h ↦ Fin.cast_injective hp_eq h)
        (fun r hr ↦ ⟨Fin.cast hp_eq.symm r, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [v'] using (Finset.mem_filter.mp hr).2⟩, by simp⟩)
  refine ⟨k, hk_mem, v', hv'_mem, funext fun u ↦ ?_⟩
  rw [hw_repeat u]
  dsimp only [repeatWord, v']
  exact congrArg v (Fin.ext (by simp [hp_eq]))

private lemma sum_card_aperiodicWords_eq_choose {b₀ c₀ m : ℕ} (hb₀ : 0 < b₀)
    (hcop : Nat.Coprime c₀ b₀) (hm : 0 < m) :
    ∑ k ∈ m.divisors, (aperiodicWords (k * b₀) (k * c₀)).card = (m * b₀).choose (m * c₀) := by
  let N := m * b₀
  let I := m * c₀
  have hN : 0 < N := Nat.mul_pos hm hb₀
  let S : Finset (Σ k : m.divisors,
      {v : Fin (k.val * b₀) → Bool // v ∈ aperiodicWords (k.val * b₀) (k.val * c₀)}) := Finset.univ
  have hS_card : S.card = ∑ k ∈ m.divisors, (aperiodicWords (k * b₀) (k * c₀)).card := by
    rw [Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_coe]
    exact Finset.sum_attach m.divisors fun k ↦ (aperiodicWords (k * b₀) (k * c₀)).card
  rw [← hS_card, ← card_wordsWithCount N I]
  refine Finset.card_bij
    (fun x _ ↦ repeatWord (Nat.mul_pos (Nat.pos_of_mem_divisors x.1.property) hb₀) x.2.val) ?_ ?_ ?_
  · rintro ⟨⟨k, hk⟩, ⟨v, hv⟩⟩ _
    have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
    have hk_dvd : k ∣ m := Nat.dvd_of_mem_divisors hk
    let p := k * b₀
    let d := m / k
    have hp_pos : 0 < p := Nat.mul_pos hk_pos hb₀
    have hN_eq : N = p * d := by
      dsimp [N, p, d]
      rw [mul_assoc, mul_comm b₀, ← mul_assoc, Nat.mul_div_cancel' hk_dvd]
    have hI_eq : d * (k * c₀) = I := by dsimp [I, d]; rw [← mul_assoc, Nat.div_mul_cancel hk_dvd]
    have hfin : (Finset.univ.filter fun u : Fin N ↦ repeatWord hp_pos v u = false).card =
        (Finset.univ.filter fun u : Fin (p * d) ↦ repeatWord hp_pos v u = false).card :=
      Finset.card_bij (fun u _ ↦ Fin.cast hN_eq u)
        (fun _ hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [repeatWord, Fin.val_cast] using (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h ↦ Fin.cast_injective hN_eq h)
        (fun u hu ↦ ⟨Fin.cast hN_eq.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [repeatWord, Fin.val_cast] using (Finset.mem_filter.mp hu).2⟩, by simp⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hfin, card_filter_repeatWord hp_pos v, (mem_aperiodicWords.mp hv).2, hI_eq]
  · rintro ⟨⟨k₁, hk₁⟩, ⟨v₁, hv₁⟩⟩ _ ⟨⟨k₂, hk₂⟩, ⟨v₂, hv₂⟩⟩ _ hw_eq
    have hk₁_pos := Nat.pos_of_mem_divisors hk₁
    have hk₂_pos := Nat.pos_of_mem_divisors hk₂
    have hk₁_dvd := Nat.dvd_of_mem_divisors hk₁
    have hk₂_dvd := Nat.dvd_of_mem_divisors hk₂
    have hk_eq : k₁ = k₂ := Nat.mul_right_cancel hb₀ <| calc
      k₁ * b₀ = minPeriod hN _ :=
        (minPeriod_repeatWord hb₀ hm hk₁_pos hk₁_dvd v₁ (mem_aperiodicWords.mp hv₁).1).symm
      _ = minPeriod hN _ := by rw [hw_eq]
      _ = k₂ * b₀ :=
        minPeriod_repeatWord hb₀ hm hk₂_pos hk₂_dvd v₂ (mem_aperiodicWords.mp hv₂).1
    subst hk_eq
    have hv_eq : v₁ = v₂ := funext fun r ↦ by
      have hfun := congrFun hw_eq
        ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_dvd hN (Nat.mul_dvd_mul_right hk₁_dvd b₀))⟩
      simpa [repeatWord, Nat.mod_eq_of_lt r.isLt] using hfun
    subst hv_eq
    rfl
  · intro w hw
    obtain ⟨k, hk, v, hv, hrep⟩ := eq_repeatWord_of_wordsWithCount hb₀ hcop hm hw
    exact ⟨⟨⟨k, hk⟩, ⟨v, hv⟩⟩, Finset.mem_univ _, hrep⟩

private lemma card_aperiodicWords_eq_sum_moebius {n i : ℕ} (hn : 1 ≤ n) :
    ((aperiodicWords n i).card : ℤ) =
      ∑ d ∈ (Nat.gcd i n).divisors,
        ArithmeticFunction.moebius d * (((n / d).choose (i / d) : ℕ) : ℤ) := by
  let g := Nat.gcd i n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right i hn
  let b₀ := n / g
  let c₀ := i / g
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right i n
  have hg_dvd_i : g ∣ i := Nat.gcd_dvd_left i n
  have hb₀_pos : 0 < b₀ := Nat.div_pos (Nat.le_of_dvd hn hg_dvd_n) hg_pos
  have hcop : Nat.Coprime c₀ b₀ := by
    rw [Nat.Coprime]
    exact Nat.mul_left_cancel hg_pos <| calc
      g * Nat.gcd c₀ b₀ = Nat.gcd (g * c₀) (g * b₀) := (Nat.gcd_mul_left g c₀ b₀).symm
      _ = Nat.gcd i n := by rw [Nat.mul_div_cancel' hg_dvd_i, Nat.mul_div_cancel' hg_dvd_n]
      _ = g * 1 := (mul_one g).symm
  let f : ℕ → ℤ := fun k ↦ ((aperiodicWords (k * b₀) (k * c₀)).card : ℤ)
  let G : ℕ → ℤ := fun m ↦ (((m * b₀).choose (m * c₀) : ℕ) : ℤ)
  have hsum : ∀ m > 0, ∑ k ∈ m.divisors, f k = G m := fun m hm ↦ by
    dsimp only [f, G]
    exact_mod_cast sum_card_aperiodicWords_eq_choose hb₀_pos hcop hm
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (R := ℤ)).mp hsum g hg_pos
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦ ArithmeticFunction.moebius x • G y)] at hinv
  have hg_n : g * b₀ = n := Nat.mul_div_cancel' hg_dvd_n
  have hg_i : g * c₀ = i := Nat.mul_div_cancel' hg_dvd_i
  have hleft : f g = ((aperiodicWords n i).card : ℤ) := by dsimp [f]; rw [hg_n, hg_i]
  rw [← hleft, ← hinv]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ g := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hn_div : (g / d) * b₀ = n / d := Nat.mul_left_cancel hd_pos <| calc
    d * ((g / d) * b₀) = (d * (g / d)) * b₀ := by ring
    _ = n := by rw [Nat.mul_div_cancel' hd_dvd, hg_n]
    _ = d * (n / d) := (Nat.mul_div_cancel' (hd_dvd.trans hg_dvd_n)).symm
  have hi_div : (g / d) * c₀ = i / d := Nat.mul_left_cancel hd_pos <| calc
    d * ((g / d) * c₀) = (d * (g / d)) * c₀ := by ring
    _ = i := by rw [Nat.mul_div_cancel' hd_dvd, hg_i]
    _ = d * (i / d) := (Nat.mul_div_cancel' (hd_dvd.trans hg_dvd_i)).symm
  dsimp only [G]
  rw [smul_eq_mul, hn_div, hi_div]

/-- **Gessel–Reutenauer (1993), Theorem 9.4** (integer multiplicative form): for $n \ge 2$ and
$1 \le i \le n - 1$, $n$ times the number of full $n$-cycles in `Perm (Fin n)` whose unique descent
is at position `i - 1` equals $\sum_{d \mid \gcd(i, n)} \mu(d) \binom{n / d}{i / d}$. -/
theorem mul_card_isFullCycle_unique_descentAt {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i)
    (hi2 : i ≤ n - 1) :
    (n : ℤ) * ((Finset.univ.filter fun σ : Perm (Fin n) ↦
      σ.IsCycle ∧ σ.supportFinset.card = n ∧ σ.descentSet = {⟨i - 1, by omega⟩}).card : ℤ) =
      ∑ d ∈ (Nat.gcd i n).divisors,
        ArithmeticFunction.moebius d * (((n / d).choose (i / d) : ℕ) : ℤ) := by
  have h1z : ((aperiodicWords n i).card : ℤ) =
      (n : ℤ) * ((Finset.univ.filter fun σ : Perm (Fin n) ↦
        σ.IsCycle ∧ σ.supportFinset.card = n ∧ σ.descentSet = {⟨i - 1, by omega⟩}).card : ℤ) := by
    exact_mod_cast card_aperiodicWords_eq_mul_card_isFullCycle hn hi1 hi2
  exact h1z.symm.trans (card_aperiodicWords_eq_sum_moebius (by omega))

/-- **Gessel–Reutenauer (1993), Theorem 9.4** (rational formula): for $n \ge 2$ and
$1 \le i \le n - 1$, the number of full $n$-cycles in `Perm (Fin n)` with unique descent at
position `i - 1` equals $\frac{1}{n} \sum_{d \mid \gcd(i, n)} \mu(d) \binom{n / d}{i / d}$. -/
theorem card_isFullCycle_unique_descentAt {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    ((Finset.univ.filter fun σ : Perm (Fin n) ↦
      σ.IsCycle ∧ σ.supportFinset.card = n ∧ σ.descentSet = {⟨i - 1, by omega⟩}).card : ℚ) =
      (1 / (n : ℚ)) * ∑ d ∈ (Nat.gcd i n).divisors,
        (ArithmeticFunction.moebius d : ℚ) * (((n / d).choose (i / d) : ℕ) : ℚ) := by
  have hmul := congrArg (Int.cast (R := ℚ)) (mul_card_isFullCycle_unique_descentAt hn hi1 hi2)
  push_cast at hmul
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  rw [one_div, eq_inv_mul_iff_mul_eq₀ hn0]
  exact hmul

end GesselReutenauer

/-! ### Grassmannian $n$-cycle enumeration, prime specialization, and concrete witnesses -/

section Grassmannian

/-- The number of Grassmannian $n$-cycles in `Perm (Fin n)`, i.e., full $n$-cycles having at most
one descent (`σ.descentCount ≤ 1`). -/
def grassmannianCycleCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Perm (Fin n) ↦
    σ.IsCycle ∧ σ.supportFinset.card = n ∧ σ.descentCount ≤ 1).card

/-- Definitional characterization of `Equiv.Perm.grassmannianCycleCount`. -/
theorem grassmannianCycleCount_def (n : ℕ) :
    grassmannianCycleCount n =
      (Finset.univ.filter fun σ : Perm (Fin n) ↦
        σ.IsCycle ∧ σ.supportFinset.card = n ∧ σ.descentCount ≤ 1).card :=
  rfl

/-- There are no Grassmannian $0$-cycles (`grassmannianCycleCount 0 = 0`). -/
@[simp, grind =]
theorem grassmannianCycleCount_zero : grassmannianCycleCount 0 = 0 := by
  rw [grassmannianCycleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ h
  have h2 := two_le_of_isCycle_of_card_support h.1 h.2.1
  omega

/-- There are no Grassmannian $1$-cycles (`grassmannianCycleCount 1 = 0`). -/
@[simp, grind =]
theorem grassmannianCycleCount_one : grassmannianCycleCount 1 = 0 := by
  rw [grassmannianCycleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ h
  have h2 := two_le_of_isCycle_of_card_support h.1 h.2.1
  omega

private lemma sum_Icc_choose_eq_two_pow_sub_two {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc 1 (m - 1), m.choose k = 2 ^ m - 2 := by
  have hsum : ∑ k ∈ Finset.range (m + 1), m.choose k = 2 ^ m := Nat.sum_range_choose m
  have hsplit : Finset.range (m + 1) = insert 0 (insert m (Finset.Icc 1 (m - 1))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hm_not : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
  have h0_not : (0 : ℕ) ∉ insert m (Finset.Icc 1 (m - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hm_not, Nat.choose_zero_right,
    Nat.choose_self] at hsum
  omega

private lemma sum_choose_div_eq_two_pow_sub_two {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∈ n.divisors.erase n) :
    (∑ i ∈ (Finset.Icc 1 (n - 1)).filter (fun i ↦ d ∣ i),
      (((n / d).choose (i / d) : ℕ) : ℤ)) = (((2 ^ (n / d) - 2 : ℕ) : ℤ)) := by
  have hd_mem := Finset.mem_erase.mp hd
  have hd_ne : d ≠ n := hd_mem.1
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_mem.2
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem.2
  have hm_ge : 2 ≤ n / d := by
    have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
    by_contra hlt
    have h1 : n / d = 1 := by omega
    have hmul := Nat.mul_div_cancel' hd_dvd
    rw [h1, mul_one] at hmul
    exact hd_ne hmul
  have hbij : (∑ i ∈ (Finset.Icc 1 (n - 1)).filter (fun i ↦ d ∣ i), (n / d).choose (i / d)) =
      ∑ k ∈ Finset.Icc 1 (n / d - 1), (n / d).choose k := by
    refine Finset.sum_bij (fun i _ ↦ i / d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      have hi_mem := Finset.mem_filter.mp hi
      have hi_icc := Finset.mem_Icc.mp hi_mem.1
      have hlt_n : d * (i / d) < d * (n / d) := by
        rw [Nat.mul_div_cancel' hi_mem.2, Nat.mul_div_cancel' hd_dvd]
        omega
      have := Nat.lt_of_mul_lt_mul_left hlt_n
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hi_icc.1 hi_mem.2) hd_pos, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hi₁).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hi₂).2, heq]
    · intro k hk
      have hk_icc := Finset.mem_Icc.mp hk
      have hle : d * k < d * (n / d) := Nat.mul_lt_mul_of_pos_left (by omega) hd_pos
      rw [Nat.mul_div_cancel' hd_dvd] at hle
      exact ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hk_icc.1,
        by omega⟩, dvd_mul_right d k⟩, Nat.mul_div_right k hd_pos⟩
  have hnat : (∑ i ∈ (Finset.Icc 1 (n - 1)).filter (fun i ↦ d ∣ i), (n / d).choose (i / d)) =
      2 ^ (n / d) - 2 := hbij.trans (sum_Icc_choose_eq_two_pow_sub_two hm_ge)
  exact_mod_cast hnat

/-- Exact integer multiplicative formula for Grassmannian $n$-cycles: for all $n \ge 1$,
$$n \cdot \mathrm{grassmannianCycleCount}\ n
= \sum_{d \in n.\mathrm{divisors}.\mathrm{erase}\ n} \mu(d) (2^{n / d} - 2).$$ -/
theorem mul_grassmannianCycleCount_eq_sum_moebius {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) * (grassmannianCycleCount n : ℤ) =
      ∑ d ∈ n.divisors.erase n,
        ArithmeticFunction.moebius d * (((2 ^ (n / d) - 2 : ℕ) : ℤ)) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  have hn2 : 2 ≤ n := hgt
  let S := Finset.univ.filter fun σ : Perm (Fin n) ↦
    σ.IsCycle ∧ σ.supportFinset.card = n ∧ σ.descentCount ≤ 1
  let fib : ℕ → Finset (Perm (Fin n)) := fun i ↦
    Finset.univ.filter fun σ : Perm (Fin n) ↦
      σ.IsCycle ∧ σ.supportFinset.card = n ∧ ∃ h : i - 1 < n, σ.descentSet = {⟨i - 1, h⟩}
  have hS_eq : S = (Finset.Icc 1 (n - 1)).biUnion fib := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and,
      S, fib]
    constructor
    · intro hσ
      have h1 := (descentCount_le_one_and_isFullCycle_iff σ).mp hσ
      obtain ⟨p, hp, -⟩ := (descentCount_eq_one_iff hn σ).mp h1.2.2
      have hlt : p.val + 1 - 1 < n := by omega
      have hcast : Fin.cast (Nat.sub_add_cancel hn) p.castSucc = ⟨p.val + 1 - 1, hlt⟩ :=
        Fin.ext (by simp)
      exact ⟨p.val + 1, ⟨Nat.succ_pos p.val, by omega⟩, h1.1, h1.2.1, hlt, hcast ▸ hp⟩
    · rintro ⟨i, hi, hcyc, hcard, hlt, hdes⟩
      exact ⟨hcyc, hcard, by rw [descentCount_def, hdes, Finset.card_singleton]⟩
  have hdisj : (Finset.Icc 1 (n - 1) : Set ℕ).PairwiseDisjoint fib := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hσi hσj
    have hi_mem := Finset.mem_Icc.mp hi
    have hj_mem := Finset.mem_Icc.mp hj
    obtain ⟨_, _, hi_lt, hsi⟩ := (Finset.mem_filter.mp hσi).2
    obtain ⟨_, _, hj_lt, hsj⟩ := (Finset.mem_filter.mp hσj).2
    have hval : i - 1 = j - 1 :=
      congrArg Fin.val (Finset.singleton_injective (hsi.symm.trans hsj))
    exact hij (by omega)
  have hcard_sum :
      (grassmannianCycleCount n : ℤ) = ∑ i ∈ Finset.Icc 1 (n - 1), ((fib i).card : ℤ) := by
    have hnat : grassmannianCycleCount n = ∑ i ∈ Finset.Icc 1 (n - 1), (fib i).card := by
      rw [grassmannianCycleCount_def]
      change S.card = _
      rw [hS_eq, Finset.card_biUnion hdisj]
    exact_mod_cast hnat
  rw [hcard_sum, Finset.mul_sum]
  have hgr : (∑ i ∈ Finset.Icc 1 (n - 1), (n : ℤ) * ((fib i).card : ℤ)) =
      ∑ i ∈ Finset.Icc 1 (n - 1), ∑ d ∈ (n.divisors.erase n).filter (fun d ↦ d ∣ i),
        ArithmeticFunction.moebius d * (((n / d).choose (i / d) : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ n - 1 := (Finset.mem_Icc.mp hi).2
    have hfib_eq : fib i = Finset.univ.filter fun σ : Perm (Fin n) ↦
        σ.IsCycle ∧ σ.supportFinset.card = n ∧ σ.descentSet = {⟨i - 1, by omega⟩} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib]
      exact ⟨fun ⟨hcyc, hcard, _, h⟩ ↦ ⟨hcyc, hcard, h⟩,
        fun ⟨hcyc, hcard, h⟩ ↦ ⟨hcyc, hcard, by omega, h⟩⟩
    rw [hfib_eq, mul_card_isFullCycle_unique_descentAt hn2 hi1 hi2]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_erase, Nat.dvd_gcd_iff]
    refine ⟨fun ⟨⟨hdi, hdn⟩, _⟩ ↦ ⟨⟨fun h ↦ by
      subst h
      exact absurd (Nat.le_of_dvd (by omega) hdi) (by omega), hdn, by omega⟩, hdi⟩,
      fun ⟨⟨_, hdn, _⟩, hdi⟩ ↦ ⟨⟨hdi, hdn⟩, (Nat.gcd_pos_of_pos_right i hn).ne'⟩⟩
  rw [hgr]
  have hswap : (∑ i ∈ Finset.Icc 1 (n - 1), ∑ d ∈ (n.divisors.erase n).filter (fun d ↦ d ∣ i),
        ArithmeticFunction.moebius d * (((n / d).choose (i / d) : ℕ) : ℤ)) =
      ∑ d ∈ n.divisors.erase n, ArithmeticFunction.moebius d *
        ∑ i ∈ (Finset.Icc 1 (n - 1)).filter (fun i ↦ d ∣ i),
          (((n / d).choose (i / d) : ℕ) : ℤ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hswap]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [sum_choose_div_eq_two_pow_sub_two hn hd]

/-- Rational Möbius-inversion formula for Grassmannian $n$-cycles: for all $n \ge 1$,
$$\mathrm{grassmannianCycleCount}\ n
= \frac{1}{n} \sum_{d \in n.\mathrm{divisors}.\mathrm{erase}\ n} \mu(d) (2^{n / d} - 2).$$ -/
theorem grassmannianCycleCount_eq_rat {n : ℕ} (hn : 1 ≤ n) :
    (grassmannianCycleCount n : ℚ) =
      (1 / (n : ℚ)) * ∑ d ∈ n.divisors.erase n,
        (ArithmeticFunction.moebius d : ℚ) * ((2 : ℚ) ^ (n / d) - 2) := by
  have hmul := congrArg (Int.cast (R := ℚ)) (mul_grassmannianCycleCount_eq_sum_moebius hn)
  have hsum : (∑ d ∈ n.divisors.erase n,
      (ArithmeticFunction.moebius d : ℚ) * (((2 ^ (n / d) - 2 : ℕ) : ℚ))) =
      ∑ d ∈ n.divisors.erase n,
        (ArithmeticFunction.moebius d : ℚ) * ((2 : ℚ) ^ (n / d) - 2) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_mem := Finset.mem_erase.mp hd
    have hnd_pos : 1 ≤ n / d :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd_mem.2))
        (Nat.pos_of_mem_divisors hd_mem.2)
    have h2 : 2 ≤ 2 ^ (n / d) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hnd_pos
    rw [Nat.cast_sub h2]
    push_cast
    rfl
  push_cast at hmul
  rw [hsum] at hmul
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  rw [one_div, eq_inv_mul_iff_mul_eq₀ hn0]
  exact hmul

private lemma divisors_erase_prime {p : ℕ} (hp : p.Prime) : p.divisors.erase p = {1} := by
  rw [hp.divisors]
  ext d
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hne, h⟩ ↦ h.elim id fun h' ↦ absurd h' hne,
    fun h ↦ by subst h; exact ⟨hp.ne_one.symm, Or.inl rfl⟩⟩

/-- For every prime $p$, $p \cdot \mathrm{grassmannianCycleCount}\ p = 2^p - 2$ in $\mathbb{N}$. -/
theorem mul_grassmannianCycleCount_prime {p : ℕ} (hp : p.Prime) :
    p * grassmannianCycleCount p = 2 ^ p - 2 := by
  have hmul := mul_grassmannianCycleCount_eq_sum_moebius hp.one_le
  rw [divisors_erase_prime hp, Finset.sum_singleton, Nat.div_one,
    ArithmeticFunction.moebius_apply_one, one_mul] at hmul
  exact_mod_cast hmul

/-- For every prime $p$, $\mathrm{grassmannianCycleCount}\ p = (2^p - 2) / p$ in $\mathbb{N}$. -/
theorem grassmannianCycleCount_prime {p : ℕ} (hp : p.Prime) :
    grassmannianCycleCount p = (2 ^ p - 2) / p := by
  rw [← mul_grassmannianCycleCount_prime hp, Nat.mul_div_right _ hp.pos]

/-- For every prime $p$, $\mathrm{grassmannianCycleCount}\ p = \frac{1}{p}(2^p - 2)$ in
$\mathbb{Q}$. -/
theorem grassmannianCycleCount_prime_rat {p : ℕ} (hp : p.Prime) :
    (grassmannianCycleCount p : ℚ) = (1 / (p : ℚ)) * ((2 : ℚ) ^ p - 2) := by
  have hrat := grassmannianCycleCount_eq_rat hp.one_le
  rwa [divisors_erase_prime hp, Finset.sum_singleton, Nat.div_one,
    ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul] at hrat

/-- For every $n \ge 2$, `finRotate n` is a full $n$-cycle on `Fin n`. -/
theorem isCycle_and_card_support_finRotate {n : ℕ} (hn : 2 ≤ n) :
    (finRotate n).IsCycle ∧ (finRotate n).supportFinset.card = n :=
  ⟨isCycle_finRotate_of_le hn,
    by rw [supportFinset_finRotate_of_le hn, Finset.card_univ, Fintype.card_fin]⟩

/-- For every $n \ge 2$, the cyclic rotation `finRotate n` has unique descent at `n - 2`. -/
theorem descentSet_finRotate {n : ℕ} (hn : 2 ≤ n) :
    (finRotate n).descentSet = {⟨n - 2, by omega⟩} := by
  let _ : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  ext x
  simp only [mem_descentSet_iff, isDescentAt_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hlt, hdesc⟩
    rw [finRotate_apply, finRotate_apply] at hdesc
    have hdesc_val := Fin.lt_def.mp hdesc
    rw [Fin.val_add, Fin.val_add, h1val] at hdesc_val
    by_contra hne
    have hx_ne : x.val ≠ n - 2 := fun hv ↦ hne (Fin.ext hv)
    have h1 : (x.val + 1) % n = x.val + 1 := Nat.mod_eq_of_lt hlt
    have h2 : (x.val + 1 + 1) % n = x.val + 2 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at hdesc_val
    omega
  · rintro rfl
    refine ⟨by dsimp; omega, ?_⟩
    rw [finRotate_apply, finRotate_apply, Fin.lt_def, Fin.val_add, Fin.val_add, h1val]
    dsimp only
    rw [show n - 2 + 1 + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
    omega

/-- For every $n \ge 2$, `finRotate n` has exactly one descent (`(finRotate n).descentCount = 1`).
-/
theorem descentCount_finRotate {n : ℕ} (hn : 2 ≤ n) : (finRotate n).descentCount = 1 := by
  rw [descentCount_def, descentSet_finRotate hn, Finset.card_singleton]

/-- For every $n \ge 2$, there exists at least one Grassmannian $n$-cycle (witnessed by
`finRotate n`), so `1 ≤ grassmannianCycleCount n`. -/
theorem one_le_grassmannianCycleCount {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ grassmannianCycleCount n := by
  rw [grassmannianCycleCount_def, Finset.one_le_card]
  have hcyc := isCycle_and_card_support_finRotate hn
  exact ⟨finRotate n, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hcyc.1, hcyc.2, (descentCount_finRotate hn).le⟩⟩

/-- Concrete degree-$3$ Grassmannian cycle evaluation: `grassmannianCycleCount 3 = 2` (matching
`finRotate 3` and `(finRotate 3)⁻¹`). -/
theorem grassmannianCycleCount_three : grassmannianCycleCount 3 = 2 := by
  have h := mul_grassmannianCycleCount_prime (by decide : Nat.Prime 3)
  omega

/-- Explicit set of Grassmannian $3$-cycles on `Fin 3`: `{finRotate 3, (finRotate 3)⁻¹}`. -/
theorem filter_grassmannian_three :
    (Finset.univ.filter fun σ : Perm (Fin 3) ↦
      σ.IsCycle ∧ σ.supportFinset.card = 3 ∧ σ.descentCount ≤ 1) =
      {finRotate 3, (finRotate 3)⁻¹} := by
  have hfin : finRotate 3 ∈ Finset.univ.filter fun σ : Perm (Fin 3) ↦
      σ.IsCycle ∧ σ.supportFinset.card = 3 ∧ σ.descentCount ≤ 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isCycle_and_card_support_finRotate (by omega)).1,
      (isCycle_and_card_support_finRotate (by omega)).2, (descentCount_finRotate (by omega)).le⟩
  have hinv_des : ((finRotate 3)⁻¹).descentCount = 1 := by
    rw [descentCount_succ_eq_card_filter]
    decide
  have hinv : (finRotate 3)⁻¹ ∈ Finset.univ.filter fun σ : Perm (Fin 3) ↦
      σ.IsCycle ∧ σ.supportFinset.card = 3 ∧ σ.descentCount ≤ 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isCycle_finRotate_of_le (by omega)).inv,
      by rw [supportFinset_inv, supportFinset_finRotate_of_le (by omega), Finset.card_univ,
        Fintype.card_fin],
      hinv_des.le⟩
  have hne : finRotate 3 ≠ (finRotate 3)⁻¹ := by decide
  refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
    ⟨hfin, Finset.singleton_subset_iff.mpr hinv⟩) ?_).symm
  rw [Finset.card_pair hne, ← grassmannianCycleCount_def, grassmannianCycleCount_three]

/-- Concrete degree-$4$ Grassmannian cycle evaluation: `grassmannianCycleCount 4 = 3`. -/
theorem grassmannianCycleCount_four : grassmannianCycleCount 4 = 3 := by
  have h := mul_grassmannianCycleCount_eq_sum_moebius (by decide : 1 ≤ 4)
  have herase : (4 : ℕ).divisors.erase 4 = {1, 2} := by decide
  rw [herase, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2)] at h
  norm_num at h
  omega

end Grassmannian

end Equiv.Perm
