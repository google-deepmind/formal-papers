module

public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.Order.Partition.Finpartition

/-!
# Cycle Quotients, Frieze Partitions, and Cartesian-Square Cycle Invariants

This module develops:
1. **Cycle quotients, cycle finsets, and cycle lengths** (`Equiv.Perm.CycleQuotient`,
   `Equiv.Perm.cycleFinset`, `Equiv.Perm.cycleLen`): canonical bridges to `TauCeti.orbitCount`
   and `Function.minimalPeriod`.
2. **Frieze total partitions on unions of cycle sets** (`Equiv.Perm.friezeBlock`,
   `Equiv.Perm.frieze`, `Equiv.Perm.IsFriezeOf`, `Equiv.Perm.card_filter_isFriezeOf`):
   cyclic block transport under `π` and the exact frieze count `d ^ (G.card - 1)`.
3. **Partition invariants and Cartesian-square cycle lengths** (`Nat.Partition.weight`,
   `Nat.Partition.betaD`, `Nat.Partition.beta`, `Nat.Partition.delta`, `Nat.Partition.gamma`,
   `Nat.Partition.eta`, `Nat.Partition.zeta`, `Equiv.prodCongr π π` panel structure, conjugacy
   class size `r! / p.weight`, and quadratic upper bounds).

## Main declarations

- `Equiv.Perm.CycleQuotient`, `Equiv.Perm.cycleFinset`, `Equiv.Perm.cycleLen`,
  `Equiv.Perm.cycleLen_pos`, `Equiv.Perm.cycleLen_eq_minimalPeriod`,
  `Equiv.Perm.sum_cycleLen_eq_card`: cycle quotient, cycle finsets, and cycle lengths.
- `Equiv.Perm.friezeBlock`, `Equiv.Perm.frieze`, `Equiv.Perm.frieze_card_parts`,
  `Equiv.Perm.frieze_stabilized_parts`, `Equiv.Perm.IsFriezeOf`,
  `Equiv.Perm.card_filter_isFriezeOf`: frieze total partitions and exact choice count.
- `Nat.Partition.weight`, `Nat.Partition.betaD`, `Nat.Partition.beta`, `Nat.Partition.delta`,
  `Nat.Partition.gamma`, `Nat.Partition.two_dvd_beta_add_delta`, `Nat.Partition.eta`,
  `Nat.Partition.zeta`, `Nat.Partition.zeta_eq_sum_toList`, `Nat.Partition.weight_dvd_factorial`,
  `Nat.Partition.beta_le_sq`: cycle-type invariants and quadratic bounds on `Nat.Partition`.
- `Equiv.Perm.prodCongr_self_cycleFinset_subset`, `Equiv.Perm.cycleLen_prodCongr_self`,
  `Equiv.Perm.card_cycles_in_panel`, `Equiv.Perm.orbitCount_prodCongr_self`,
  `Equiv.Perm.card_cycles_dvd_prodCongr_self`, `Equiv.Perm.card_filter_partition_eq`,
  `Equiv.Perm.two_mul_beta_add_le_of_ne_one`: Cartesian-square cycle structure, conjugacy-class
  size, and non-identity `beta` bound.

## References

* IGOR DOLINKA, D. G. FITZGERALD, JAMES D. MITCHELL, *Semirigidity and the enumeration of
  nilpotent semigroups of index three*, arXiv:2411.00466 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Finset Nat

/-! ### Cycle quotients, cycle finsets, and friezes -/

namespace Equiv.Perm

section CycleQuotient

variable {Y : Type*}

/-- The quotient of `Y` by the same-cycle equivalence relation of `π`. -/
abbrev CycleQuotient (π : Perm Y) : Type _ :=
  Quotient (SameCycle.setoid π)

variable [Fintype Y] [DecidableEq Y]

/-- Decidability of equality on `CycleQuotient π`. -/
scoped instance instDecidableEqCycleQuotient (π : Perm Y) : DecidableEq (CycleQuotient π) :=
  @Quotient.decidableEq _ (SameCycle.setoid π) (inferInstanceAs (DecidableRel π.SameCycle))

/-- Fintype instance on `CycleQuotient π`. -/
scoped instance instFintypeCycleQuotient (π : Perm Y) : Fintype (CycleQuotient π) :=
  @Quotient.fintype Y _ (SameCycle.setoid π) (inferInstanceAs (DecidableRel π.SameCycle))

/-- The cardinality of `CycleQuotient π` equals `TauCeti.orbitCount π`. -/
theorem card_cycleQuotient (π : Perm Y) :
    Fintype.card (CycleQuotient π) = TauCeti.orbitCount π := by
  rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]

/-- The finite set of points of `Y` belonging to the cycle class `Γ : CycleQuotient π`. -/
@[expose]
def cycleFinset (π : Perm Y) (Γ : CycleQuotient π) : Finset Y :=
  Finset.univ.filter fun y ↦ Quotient.mk (SameCycle.setoid π) y = Γ

/-- Definitional unfolding of `Equiv.Perm.cycleFinset`. -/
theorem cycleFinset_def (π : Perm Y) (Γ : CycleQuotient π) :
    cycleFinset π Γ = Finset.univ.filter fun y ↦ Quotient.mk (SameCycle.setoid π) y = Γ := rfl

@[simp, grind =]
theorem mem_cycleFinset {π : Perm Y} {Γ : CycleQuotient π} {y : Y} :
    y ∈ cycleFinset π Γ ↔ Quotient.mk (SameCycle.setoid π) y = Γ := by
  simp [cycleFinset_def]

/-- Every cycle class `Γ` represents a nonempty subset of `Y`. -/
theorem cycleFinset_nonempty (π : Perm Y) (Γ : CycleQuotient π) :
    (cycleFinset π Γ).Nonempty := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective Γ
  exact ⟨x, mem_cycleFinset.2 rfl⟩

/-- Applying `π` preserves each cycle finset. -/
theorem apply_mem_cycleFinset_iff (π : Perm Y) (Γ : CycleQuotient π) (y : Y) :
    π y ∈ cycleFinset π Γ ↔ y ∈ cycleFinset π Γ := by
  rw [mem_cycleFinset, mem_cycleFinset,
    Quotient.sound (sameCycle_apply_left.2 (.refl π y) : π.SameCycle (π y) y)]

/-- Natural powers of `π` preserve each cycle finset. -/
theorem pow_apply_mem_cycleFinset_iff (π : Perm Y) (Γ : CycleQuotient π) (n : ℕ) (y : Y) :
    (π ^ n) y ∈ cycleFinset π Γ ↔ y ∈ cycleFinset π Γ := by
  rw [mem_cycleFinset, mem_cycleFinset,
    Quotient.sound (sameCycle_pow_left.2 (.refl π y) : π.SameCycle ((π ^ n) y) y)]

/-- `π` acts as a single cycle (`IsCycleOn`) on every `cycleFinset π Γ`. -/
theorem isCycleOn_cycleFinset (π : Perm Y) (Γ : CycleQuotient π) :
    π.IsCycleOn (cycleFinset π Γ) :=
  ⟨π.bijOn fun y ↦ apply_mem_cycleFinset_iff π Γ y, fun _ hx _ hy ↦
    Quotient.exact ((mem_cycleFinset.1 hx).trans (mem_cycleFinset.1 hy).symm)⟩

/-- Distinct cycle classes have disjoint cycle finsets. -/
theorem disjoint_cycleFinset_of_ne {π : Perm Y} {Γ₁ Γ₂ : CycleQuotient π} (h : Γ₁ ≠ Γ₂) :
    _root_.Disjoint (cycleFinset π Γ₁) (cycleFinset π Γ₂) :=
  Finset.disjoint_left.2 fun _ h₁ h₂ ↦
    h ((mem_cycleFinset.1 h₁).symm.trans (mem_cycleFinset.1 h₂))

/-- The cycle finsets indexed by `G` are supremum-independent. -/
theorem supIndep_cycleFinset (π : Perm Y) (G : Finset (CycleQuotient π)) :
    G.SupIndep (cycleFinset π) :=
  Finset.supIndep_iff_pairwiseDisjoint.2 fun _ _ _ _ h ↦ disjoint_cycleFinset_of_ne h

/-- All cycle finsets partition `Finset.univ : Finset Y`. -/
theorem biUnion_cycleFinset_univ (π : Perm Y) :
    (Finset.univ : Finset (CycleQuotient π)).biUnion (cycleFinset π) = Finset.univ := by
  ext y; simp

/-- The length of a cycle class `Γ : CycleQuotient π`. -/
@[expose]
def cycleLen (π : Perm Y) (Γ : CycleQuotient π) : ℕ :=
  (cycleFinset π Γ).card

/-- Definitional unfolding of `Equiv.Perm.cycleLen`. -/
theorem cycleLen_def (π : Perm Y) (Γ : CycleQuotient π) :
    cycleLen π Γ = (cycleFinset π Γ).card := rfl

/-- Every cycle of a permutation on a finite type has strictly positive length. -/
theorem cycleLen_pos (π : Perm Y) (Γ : CycleQuotient π) : 0 < cycleLen π Γ :=
  Finset.card_pos.2 (cycleFinset_nonempty π Γ)

/-- Every cycle length is bounded above by the ambient cardinality. -/
theorem cycleLen_le_card (π : Perm Y) (Γ : CycleQuotient π) :
    cycleLen π Γ ≤ Fintype.card Y :=
  (cycleFinset π Γ).card_le_univ

/-- The length of the cycle class of `x` equals `Function.minimalPeriod π x`. -/
theorem cycleLen_eq_minimalPeriod (π : Perm Y) (x : Y) :
    cycleLen π (Quotient.mk (SameCycle.setoid π) x) = Function.minimalPeriod π x := by
  rw [cycleLen_def, ← Set.ncard_coe_finset, ← ncard_setOf_sameCycle]
  congr 1; ext y
  simp only [Finset.mem_coe, mem_cycleFinset, Set.mem_ofPred_eq, Quotient.eq]
  exact sameCycle_comm

/-- Iterating `π` by `cycleLen π Γ` fixes every point of `cycleFinset π Γ`. -/
theorem pow_cycleLen_apply {π : Perm Y} {Γ : CycleQuotient π} {x : Y}
    (hx : x ∈ cycleFinset π Γ) : (π ^ cycleLen π Γ) x = x :=
  (isCycleOn_cycleFinset π Γ).pow_card_apply hx

/-- Two natural powers of `π` agree on a point of `cycleFinset π Γ` iff their exponents are
congruent modulo `cycleLen π Γ`. -/
theorem pow_apply_eq_pow_apply_iff_modEq {π : Perm Y} {Γ : CycleQuotient π} {x : Y}
    (hx : x ∈ cycleFinset π Γ) {m n : ℕ} :
    (π ^ m) x = (π ^ n) x ↔ m ≡ n [MOD cycleLen π Γ] :=
  (isCycleOn_cycleFinset π Γ).pow_apply_eq_pow_apply hx

/-- Every element of `cycleFinset π Γ` is `(π ^ k) x` for a unique `k < cycleLen π Γ`. -/
theorem existsUnique_lt_cycleLen_pow_eq {π : Perm Y} {Γ : CycleQuotient π} {x y : Y}
    (hx : x ∈ cycleFinset π Γ) (hy : y ∈ cycleFinset π Γ) :
    ∃! k : ℕ, k < cycleLen π Γ ∧ (π ^ k) x = y := by
  obtain ⟨k, hk, rfl⟩ := (isCycleOn_cycleFinset π Γ).exists_pow_eq hx hy
  refine ⟨k, ⟨hk, rfl⟩, fun k' ⟨hk', heq⟩ ↦ ?_⟩
  exact ((pow_apply_eq_pow_apply_iff_modEq hx).1 heq).eq_of_lt_of_lt hk' hk

/-- Summing `cycleLen π Γ` over all cycle classes equals `Fintype.card Y`. -/
theorem sum_cycleLen_eq_card (π : Perm Y) :
    ∑ Γ : CycleQuotient π, cycleLen π Γ = Fintype.card Y := by
  calc ∑ Γ : CycleQuotient π, cycleLen π Γ
      = ((Finset.univ : Finset (CycleQuotient π)).biUnion (cycleFinset π)).card := by
        symm; exact Finset.card_biUnion fun _ _ _ _ h ↦ disjoint_cycleFinset_of_ne h
    _ = Fintype.card Y := by rw [biUnion_cycleFinset_univ, Finset.card_univ]

/-- The multiset of cycle lengths over `CycleQuotient π` equals `π.fullCycleType`, i.e.,
`π.partition.parts`. -/
theorem map_cycleLen_eq_parts_partition (π : Perm Y) :
    (Finset.univ : Finset (CycleQuotient π)).val.map (cycleLen π) = π.partition.parts := by
  rw [← fullCycleType_def]
  exact (fullCycleType_eq_map_univ π (Equiv.refl _) fun x ↦ cycleLen_eq_minimalPeriod π x).symm

end CycleQuotient

/-! ### Friezes -/

section Frieze

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The `i`-th block `F_i` of a frieze partition on `G.biUnion (cycleFinset π)`, defined as
`(π ^ i) '' {y | ∃ Γ ∈ G, ∃ q < cycleLen π Γ / d, (π ^ (d * q)) (E Γ) = y}`. -/
@[expose]
def friezeBlock (π : Perm Y) (G : Finset (CycleQuotient π)) (d : ℕ) (E : G → Y) (i : ℕ) :
    Finset Y :=
  G.attach.biUnion fun Γ ↦
    (Finset.range (cycleLen π Γ.val / d)).image fun q ↦ (π ^ (d * q + i)) (E Γ)

/-- Definitional unfolding of `Equiv.Perm.friezeBlock`. -/
theorem friezeBlock_def (π : Perm Y) (G : Finset (CycleQuotient π)) (d : ℕ) (E : G → Y)
    (i : ℕ) :
    friezeBlock π G d E i =
      G.attach.biUnion fun Γ ↦
        (Finset.range (cycleLen π Γ.val / d)).image fun q ↦ (π ^ (d * q + i)) (E Γ) := rfl

private lemma mem_friezeBlock_shift {π : Perm Y} {G : Finset (CycleQuotient π)} {d : ℕ}
    (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) {E : G → Y}
    (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val)
    {Γ : G} {yRef : Y} (hyRef : yRef ∈ cycleFinset π Γ.val) {a : ℕ} (hay : (π ^ a) yRef = E Γ)
    (i : ℕ) {y : Y} (hy : y ∈ cycleFinset π Γ.val) :
    y ∈ friezeBlock π G d E i ↔
      ∃ k < cycleLen π Γ.val, (π ^ k) yRef = y ∧ k % d = (a + i) % d := by
  constructor
  · intro hyF
    simp only [friezeBlock_def, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_image, Finset.mem_range] at hyF
    obtain ⟨Γ', q, _, hqy⟩ := hyF
    have hΓ' : Γ' = Γ := Subtype.ext
      ((mem_cycleFinset.1 ((pow_apply_mem_cycleFinset_iff π Γ'.val _ _).2
        (mem_cycleFinset.2 (hE Γ')))).symm.trans (hqy ▸ mem_cycleFinset.1 hy))
    rw [hΓ'] at hqy
    let k := (a + (d * q + i)) % cycleLen π Γ.val
    refine ⟨k, Nat.mod_lt _ (cycleLen_pos π Γ.val), ?_, ?_⟩
    · have hk_eq : (π ^ k) yRef = (π ^ (a + (d * q + i))) yRef :=
        (pow_apply_eq_pow_apply_iff_modEq hyRef).2 (Nat.mod_modEq _ _)
      rw [hk_eq, add_comm a, pow_add, Perm.mul_apply, hay, hqy]
    · rw [Nat.mod_mod_of_dvd _ (hdiv Γ.val Γ.property), Nat.add_mod, Nat.mul_add_mod, ← Nat.add_mod]
  · rintro ⟨k', _, hk'y, hmod'⟩
    set m := cycleLen π Γ.val / d
    have hm_pos : 0 < m :=
      Nat.div_pos (Nat.le_of_dvd (cycleLen_pos π Γ.val) (hdiv Γ.val Γ.property)) hd
    have hdm : d * m = cycleLen π Γ.val := Nat.mul_div_cancel' (hdiv Γ.val Γ.property)
    let t := a + i + 1
    have hle : a + i ≤ d * m * t := by
      have h1 : 1 * 1 ≤ d * m := Nat.mul_le_mul hd hm_pos
      calc a + i ≤ t := Nat.le_succ _
        _ = 1 * t := (one_mul t).symm
        _ ≤ d * m * t := Nat.mul_le_mul_right t h1
    have hdvd_diff : d ∣ (d * m * t + k' - (a + i)) := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.zero_mod d]
      refine Nat.ModEq.add_right_cancel' (a + i) ?_
      change (d * m * t + k' - (a + i) + (a + i)) % d = (0 + (a + i)) % d
      rw [Nat.sub_add_cancel (hle.trans (Nat.le_add_right _ _)), zero_add,
        mul_assoc, Nat.mul_add_mod_self_left, hmod']
    let N := (d * m * t + k' - (a + i)) / d
    let q := N % m
    have hq : q < m := Nat.mod_lt _ hm_pos
    refine Finset.mem_biUnion.2 ⟨Γ, Finset.mem_attach _ _,
      Finset.mem_image.2 ⟨q, Finset.mem_range.2 hq, ?_⟩⟩
    rw [← hay, ← Perm.mul_apply, ← pow_add, ← hk'y,
      pow_apply_eq_pow_apply_iff_modEq hyRef, ← hdm]
    have hN : N = m * (N / m) + q := (Nat.div_add_mod N m).symm
    have hdN : d * N = d * m * t + k' - (a + i) := Nat.mul_div_cancel' hdvd_diff
    have hmul : d * q + i + a + d * m * (N / m) = d * m * t + k' := by
      have h1 : d * q + d * m * (N / m) = d * N := by
        have := congrArg (d * ·) hN; linarith
      have h2 : d * m * t + k' - (a + i) + (a + i) = d * m * t + k' :=
        Nat.sub_add_cancel (hle.trans (Nat.le_add_right _ k'))
      linarith
    change (d * q + i + a) % (d * m) = k' % (d * m)
    rw [← Nat.add_mul_mod_self_left (d * q + i + a) (d * m) (N / m), hmul,
      Nat.mul_add_mod_self_left]

private lemma mem_friezeBlock_aux {π : Perm Y} {G : Finset (CycleQuotient π)} {d : ℕ}
    (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) {E : G → Y}
    (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val) (i : ℕ) (y : Y) :
    y ∈ friezeBlock π G d E i ↔
      ∃ Γ : G, y ∈ cycleFinset π Γ.val ∧
        ∃ k < cycleLen π Γ.val, (π ^ k) (E Γ) = y ∧ k % d = i % d := by
  constructor
  · intro hy
    have hy' := hy
    simp only [friezeBlock_def, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_image, Finset.mem_range] at hy'
    obtain ⟨Γ, q, _, rfl⟩ := hy'
    have hΓE : E Γ ∈ cycleFinset π Γ.val := mem_cycleFinset.2 (hE Γ)
    have hyΓ : (π ^ (d * q + i)) (E Γ) ∈ cycleFinset π Γ.val :=
      (pow_apply_mem_cycleFinset_iff π Γ.val (d * q + i) (E Γ)).2 hΓE
    refine ⟨Γ, hyΓ, ?_⟩
    have h0 : (π ^ 0) (E Γ) = E Γ := rfl
    simpa only [zero_add] using (mem_friezeBlock_shift hd hdiv hE hΓE h0 i hyΓ).1 hy
  · rintro ⟨Γ, hyΓ, k, hk, hky, hmod⟩
    have hΓE : E Γ ∈ cycleFinset π Γ.val := mem_cycleFinset.2 (hE Γ)
    have h0 : (π ^ 0) (E Γ) = E Γ := rfl
    exact (mem_friezeBlock_shift hd hdiv hE hΓE h0 i hyΓ).2
      ⟨k, hk, hky, by simpa only [zero_add] using hmod⟩

theorem friezeBlock_mod {π : Perm Y} {G : Finset (CycleQuotient π)} {d : ℕ}
    (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) {E : G → Y}
    (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val) (i : ℕ) :
    friezeBlock π G d E i = friezeBlock π G d E (i % d) := by
  ext y
  rw [mem_friezeBlock_aux hd hdiv hE i, mem_friezeBlock_aux hd hdiv hE (i % d)]
  simp only [Nat.mod_mod]

/-- Applying `π` advances the `i`-th frieze block to the `(i + 1) mod d`-th frieze block. -/
theorem image_friezeBlock {π : Perm Y} {G : Finset (CycleQuotient π)} {d : ℕ}
    (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) {E : G → Y}
    (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val) (i : ℕ) :
    (friezeBlock π G d E i).image π = friezeBlock π G d E ((i + 1) % d) := by
  rw [← friezeBlock_mod hd hdiv hE (i + 1)]
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [friezeBlock_def, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨Γ, q, hq, rfl⟩ := hx
    exact ⟨Γ, q, hq, by rw [← Perm.mul_apply, ← pow_succ', add_assoc]⟩
  · intro hy
    refine ⟨π⁻¹ y, ?_, by simp⟩
    rw [mem_friezeBlock_aux hd hdiv hE] at hy ⊢
    obtain ⟨Γ, hyΓ, k, hk, hky, hmod⟩ := hy
    have hΓE : E Γ ∈ cycleFinset π Γ.val := mem_cycleFinset.2 (hE Γ)
    have hyinv : π⁻¹ y ∈ cycleFinset π Γ.val :=
      (apply_mem_cycleFinset_iff π Γ.val _).1 (by simpa using hyΓ)
    let k' := (k + cycleLen π Γ.val - 1) % cycleLen π Γ.val
    refine ⟨Γ, hyinv, k', Nat.mod_lt _ (cycleLen_pos π Γ.val), ?_, ?_⟩
    · have hpow : (π ^ k') (E Γ) = (π ^ (k + cycleLen π Γ.val - 1)) (E Γ) :=
        (pow_apply_eq_pow_apply_iff_modEq hΓE).2 (Nat.mod_modEq _ _)
      apply π.injective
      rw [hpow, ← Perm.mul_apply, ← pow_succ',
        Nat.sub_add_cancel (Nat.le_add_left_of_le (cycleLen_pos π Γ.val)),
        (pow_apply_eq_pow_apply_iff_modEq hΓE).2 (Nat.add_mod_right k _), hky]
      simp
    · rw [Nat.mod_mod_of_dvd _ (hdiv Γ.val Γ.property)]
      obtain ⟨m, hm⟩ := hdiv Γ.val Γ.property
      have h1 : (k + cycleLen π Γ.val - 1) + 1 ≡ i + 1 [MOD d] := by
        change (k + cycleLen π Γ.val - 1 + 1) % d = (i + 1) % d
        rw [Nat.sub_add_cancel (Nat.le_add_left_of_le (cycleLen_pos π Γ.val)), hm,
          Nat.add_mul_mod_self_left, hmod]
      exact Nat.ModEq.add_right_cancel' 1 h1

private lemma friezeBlock_nonempty {π : Perm Y} {G : Finset (CycleQuotient π)}
    (hG : G.Nonempty) {d : ℕ} (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ)
    (E : G → Y) (i : ℕ) : (friezeBlock π G d E i).Nonempty := by
  obtain ⟨Γ₀, hΓ₀⟩ := hG
  have hm : 0 < cycleLen π Γ₀ / d :=
    Nat.div_pos (Nat.le_of_dvd (cycleLen_pos π Γ₀) (hdiv Γ₀ hΓ₀)) hd
  refine ⟨(π ^ (d * 0 + i)) (E ⟨Γ₀, hΓ₀⟩), Finset.mem_biUnion.2 ⟨⟨Γ₀, hΓ₀⟩,
    Finset.mem_attach _ _, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hm, rfl⟩⟩⟩

theorem friezeBlock_injOn {π : Perm Y} {G : Finset (CycleQuotient π)}
    (hG : G.Nonempty) {d : ℕ} (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ)
    {E : G → Y} (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val) :
    Set.InjOn (friezeBlock π G d E) (Finset.range d) := by
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  obtain ⟨Γ₀, hΓ₀⟩ := hG
  have hm : 0 < cycleLen π Γ₀ / d :=
    Nat.div_pos (Nat.le_of_dvd (cycleLen_pos π Γ₀) (hdiv Γ₀ hΓ₀)) hd
  have hyi : (π ^ i) (E ⟨Γ₀, hΓ₀⟩) ∈ friezeBlock π G d E i :=
    Finset.mem_biUnion.2 ⟨⟨Γ₀, hΓ₀⟩, Finset.mem_attach _ _,
      Finset.mem_image.2 ⟨0, Finset.mem_range.2 hm, by simp⟩⟩
  rw [heq, mem_friezeBlock_aux hd hdiv hE] at hyi
  obtain ⟨Γ', -, k, _, hky, hmod⟩ := hyi
  have hΓE : E ⟨Γ₀, hΓ₀⟩ ∈ cycleFinset π Γ₀ := mem_cycleFinset.2 (hE ⟨Γ₀, hΓ₀⟩)
  have hΓ' : Γ' = ⟨Γ₀, hΓ₀⟩ := Subtype.ext
    ((mem_cycleFinset.1 ((pow_apply_mem_cycleFinset_iff π Γ'.val k _).2
      (mem_cycleFinset.2 (hE Γ')))).symm.trans (hky ▸ mem_cycleFinset.1
        ((pow_apply_mem_cycleFinset_iff π Γ₀ i _).2 hΓE)))
  rw [hΓ'] at hky
  have hmodd := ((pow_apply_eq_pow_apply_iff_modEq hΓE).1 hky).of_dvd (hdiv Γ₀ hΓ₀)
  change k % d = i % d at hmodd
  rw [hmod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmodd
  exact hmodd.symm

private lemma disjoint_friezeBlock {π : Perm Y} {G : Finset (CycleQuotient π)} {d : ℕ}
    (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ)
    {E : G → Y} (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val)
    {i j : ℕ} (hi : i < d) (hj : j < d) (hij : i ≠ j) :
    _root_.Disjoint (friezeBlock π G d E i) (friezeBlock π G d E j) := by
  rw [Finset.disjoint_left]
  intro y hyi hyj
  rw [mem_friezeBlock_aux hd hdiv hE] at hyi hyj
  obtain ⟨Γ₁, hy₁, k₁, hk₁, hky₁, hmod₁⟩ := hyi
  obtain ⟨Γ₂, hy₂, k₂, hk₂, hky₂, hmod₂⟩ := hyj
  have hΓ : Γ₁ = Γ₂ := Subtype.ext ((mem_cycleFinset.1 hy₁).symm.trans (mem_cycleFinset.1 hy₂))
  subst hΓ
  have hΓE : E Γ₁ ∈ cycleFinset π Γ₁.val := mem_cycleFinset.2 (hE Γ₁)
  obtain ⟨k, -, hk_uniq⟩ := existsUnique_lt_cycleLen_pow_eq hΓE hy₁
  have hk12 : k₁ = k₂ := (hk_uniq k₁ ⟨hk₁, hky₁⟩).trans (hk_uniq k₂ ⟨hk₂, hky₂⟩).symm
  subst hk12
  have heq : i % d = j % d := hmod₁.symm.trans hmod₂
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
  exact hij heq

/-- Construct the frieze partition of `G.biUnion (cycleFinset π)` determined by modulus `d`
and cross-section `E`. -/
@[expose]
def frieze (π : Perm Y) (G : Finset (CycleQuotient π)) (hG : G.Nonempty) (d : ℕ)
    (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) (E : G → Y)
    (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val) :
    Finpartition (G.biUnion (cycleFinset π)) where
  parts := (Finset.range d).image (friezeBlock π G d E)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    exact disjoint_friezeBlock hd hdiv hE (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
      fun hij ↦ hne (congrArg _ hij)
  sup_parts := by
    ext y
    simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, Finset.mem_range,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨i, _, hy⟩
      rw [mem_friezeBlock_aux hd hdiv hE] at hy
      obtain ⟨Γ, hyΓ, -⟩ := hy; exact ⟨Γ.val, Γ.property, hyΓ⟩
    · rintro ⟨Γ, hΓ, hyΓ⟩
      have hΓE : E ⟨Γ, hΓ⟩ ∈ cycleFinset π Γ := mem_cycleFinset.2 (hE ⟨Γ, hΓ⟩)
      obtain ⟨k, ⟨hk, hky⟩, -⟩ := existsUnique_lt_cycleLen_pow_eq hΓE hyΓ
      refine ⟨k % d, Nat.mod_lt k hd, ?_⟩
      rw [mem_friezeBlock_aux hd hdiv hE]
      exact ⟨⟨Γ, hΓ⟩, hyΓ, k, hk, hky, (Nat.mod_mod _ _).symm⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨i, _, hi⟩
    exact (friezeBlock_nonempty hG hd hdiv E i).ne_empty hi

@[simp]
theorem frieze_parts (π : Perm Y) (G : Finset (CycleQuotient π)) (hG : G.Nonempty) (d : ℕ)
    (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) (E : G → Y)
    (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val) :
    (frieze π G hG d hd hdiv E hE).parts = (Finset.range d).image (friezeBlock π G d E) := rfl

/-- A frieze of modulus `d` has exactly `d` blocks. -/
theorem frieze_card_parts (π : Perm Y) (G : Finset (CycleQuotient π)) (hG : G.Nonempty) (d : ℕ)
    (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) (E : G → Y)
    (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val) :
    #(frieze π G hG d hd hdiv E hE).parts = d := by
  rw [frieze_parts, Finset.card_image_of_injOn (friezeBlock_injOn hG hd hdiv hE),
    Finset.card_range]

/-- `π` permutes the blocks of a frieze cyclically, so `π` stabilizes the frieze. -/
theorem frieze_stabilized_parts (π : Perm Y) (G : Finset (CycleQuotient π)) (hG : G.Nonempty)
    (d : ℕ) (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) (E : G → Y)
    (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val) :
    (frieze π G hG d hd hdiv E hE).parts.image (Finset.image π) =
      (frieze π G hG d hd hdiv E hE).parts := by
  ext B
  simp only [frieze_parts, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨(i + 1) % d, Nat.mod_lt _ hd, (image_friezeBlock hd hdiv hE i).symm⟩
  · rintro ⟨i, hi, rfl⟩
    let j := if i = 0 then d - 1 else i - 1
    have hj : j < d := by dsimp [j]; split_ifs <;> omega
    have hj1 : (j + 1) % d = i := by
      dsimp [j]; split_ifs with h0
      · rw [h0, Nat.sub_add_cancel hd, Nat.mod_self]
      · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), Nat.mod_eq_of_lt hi]
    exact ⟨friezeBlock π G d E j, ⟨j, hj, rfl⟩,
      (image_friezeBlock hd hdiv hE j).trans (by rw [hj1])⟩

/-- Predicate stating that `F` is a frieze partition of `G.biUnion (cycleFinset π)` of
modulus `d`. -/
@[expose]
def IsFriezeOf (π : Perm Y) (G : Finset (CycleQuotient π)) (d : ℕ)
    (F : Finpartition (G.biUnion (cycleFinset π))) : Prop :=
  ∃ (hG : G.Nonempty) (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ)
    (E : G → Y) (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val),
    F = frieze π G hG d hd hdiv E hE

/-- Definitional unfolding of `Equiv.Perm.IsFriezeOf`. -/
theorem isFriezeOf_def (π : Perm Y) (G : Finset (CycleQuotient π)) (d : ℕ)
    (F : Finpartition (G.biUnion (cycleFinset π))) :
    IsFriezeOf π G d F =
      (∃ (hG : G.Nonempty) (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ)
        (E : G → Y) (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val),
        F = frieze π G hG d hd hdiv E hE) := rfl

/-- Decidability of `Equiv.Perm.IsFriezeOf`. -/
instance instDecidableIsFriezeOf (π : Perm Y) (G : Finset (CycleQuotient π)) (d : ℕ)
    (F : Finpartition (G.biUnion (cycleFinset π))) : Decidable (IsFriezeOf π G d F) :=
  if hG : G.Nonempty then
    if hd : 0 < d then
      if hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ then
        decidable_of_iff
          (∃ E : G → Y, ∃ hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val,
            F = frieze π G hG d hd hdiv E hE)
          ⟨fun ⟨E, hE, hF⟩ ↦ ⟨hG, hd, hdiv, E, hE, hF⟩,
            fun ⟨_, _, _, E, hE, hF⟩ ↦ ⟨E, hE, hF⟩⟩
      else isFalse fun ⟨_, _, h, _⟩ ↦ hdiv h
    else isFalse fun ⟨_, h, _⟩ ↦ hd h
  else isFalse fun ⟨h, _⟩ ↦ hG h

/-- Iterating `π ^ j` shifts the `i₀`-th frieze block to the `(i₀ + j) % d`-th frieze block. -/
theorem image_pow_friezeBlock {π : Perm Y} {G : Finset (CycleQuotient π)} {d : ℕ}
    (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) {E : G → Y}
    (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val) (i₀ j : ℕ) :
    (friezeBlock π G d E i₀).image (π ^ j : Perm Y) = friezeBlock π G d E ((i₀ + j) % d) := by
  induction j with
  | zero => simp [friezeBlock_mod hd hdiv hE]
  | succ j ih =>
    have hpow : ((π ^ (j + 1) : Perm Y) : Y → Y) = π ∘ (π ^ j : Perm Y) := by
      ext z; simp [pow_succ']
    rw [hpow, ← Finset.image_image, ih, image_friezeBlock hd hdiv hE, Nat.add_mod,
      Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma frieze_parts_eq_image_pow_part {π : Perm Y} {G : Finset (CycleQuotient π)}
    (hG : G.Nonempty) {d : ℕ} (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ)
    {E : G → Y} (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val)
    {y₀ : Y} (hy₀ : y₀ ∈ G.biUnion (cycleFinset π)) :
    (frieze π G hG d hd hdiv E hE).parts =
      (Finset.range d).image fun j ↦
        ((frieze π G hG d hd hdiv E hE).part y₀).image (π ^ j : Perm Y) := by
  let F := frieze π G hG d hd hdiv E hE
  obtain ⟨B₀, hB₀, hyB₀⟩ := F.exists_mem hy₀
  obtain ⟨i₀, hi₀_lt, rfl⟩ := by simpa [F] using hB₀
  rw [F.part_eq_of_mem hB₀ hyB₀]
  ext B
  simp only [frieze_parts, Finset.mem_image, Finset.mem_range,
    image_pow_friezeBlock hd hdiv hE]
  constructor
  · rintro ⟨i, hi, rfl⟩
    let j := if i₀ ≤ i then i - i₀ else d + i - i₀
    refine ⟨j, by dsimp [j]; split_ifs <;> omega, ?_⟩
    have hmod : (i₀ + j) % d = i := by
      dsimp [j]; split_ifs with h
      · rw [Nat.add_sub_cancel' h, Nat.mod_eq_of_lt hi]
      · rw [show i₀ + (d + i - i₀) = d + i by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    rw [hmod]
  · rintro ⟨j, _, rfl⟩
    exact ⟨(i₀ + j) % d, Nat.mod_lt _ hd, rfl⟩

/-- The number of distinct friezes on `G` of modulus `d` equals `d ^ (G.card - 1)`. -/
theorem card_filter_isFriezeOf {π : Perm Y} {G : Finset (CycleQuotient π)}
    (hG : G.Nonempty) {d : ℕ} (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) :
    #{F : Finpartition (G.biUnion (cycleFinset π)) | IsFriezeOf π G d F} = d ^ (G.card - 1) := by
  classical
  let Γ₀ := hG.choose
  have hΓ₀ : Γ₀ ∈ G := hG.choose_spec
  let y₀ : Y := (cycleFinset_nonempty π Γ₀).choose
  have hy₀ : y₀ ∈ cycleFinset π Γ₀ := (cycleFinset_nonempty π Γ₀).choose_spec
  have hy₀_mem : y₀ ∈ G.biUnion (cycleFinset π) := Finset.mem_biUnion.2 ⟨Γ₀, hΓ₀, hy₀⟩
  let ref : G → Y := fun Γ ↦ if Γ.val = Γ₀ then y₀ else (cycleFinset_nonempty π Γ.val).choose
  have href : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (ref Γ) = Γ.val := fun Γ ↦ by
    dsimp [ref]; split_ifs with h
    · exact h ▸ mem_cycleFinset.1 hy₀
    · exact mem_cycleFinset.1 (cycleFinset_nonempty π Γ.val).choose_spec
  let G' := G.erase Γ₀
  rw [← Fintype.card_subtype]
  have hcard : Fintype.card (G' → Fin d) = d ^ (G.card - 1) := by
    rw [Fintype.card_fun, Fintype.card_coe (G' : Finset _), Fintype.card_fin,
      Finset.card_erase_of_mem hΓ₀]
  rw [← hcard]
  refine Fintype.card_congr ?_
  have hex_uniq : ∀ (F : Finpartition (G.biUnion (cycleFinset π))), IsFriezeOf π G d F →
      ∀ Γ : G, ∃! r : Fin d, ∀ y ∈ cycleFinset π Γ.val,
        (y ∈ F.part y₀ ↔ ∃ k < cycleLen π Γ.val, (π ^ k) (ref Γ) = y ∧ k % d = r.val) := by
    rintro F ⟨hG', hd', hdiv', E, hE, rfl⟩ Γ
    have hB₀ := (frieze π G hG' d hd' hdiv' E hE).part_mem.2 hy₀_mem
    obtain ⟨i, _, hiB₀⟩ := Finset.mem_image.1 (by simpa only [frieze_parts] using hB₀)
    have hΓref : ref Γ ∈ cycleFinset π Γ.val := mem_cycleFinset.2 (href Γ)
    have hΓE : E Γ ∈ cycleFinset π Γ.val := mem_cycleFinset.2 (hE Γ)
    obtain ⟨a, ⟨_, hay⟩, -⟩ := existsUnique_lt_cycleLen_pow_eq hΓref hΓE
    refine ⟨⟨(a + i) % d, Nat.mod_lt _ hd⟩, fun y hy ↦ ?_, fun r hr ↦ ?_⟩
    · rw [← hiB₀]
      exact mem_friezeBlock_shift hd' hdiv' hE hΓref hay i hy
    · have hmem : (π ^ ((a + i) % cycleLen π Γ.val)) (ref Γ) ∈ friezeBlock π G d E i := by
        rw [mem_friezeBlock_shift hd' hdiv' hE hΓref hay i
          ((pow_apply_mem_cycleFinset_iff π Γ.val _ _).2 hΓref)]
        exact ⟨(a + i) % cycleLen π Γ.val, Nat.mod_lt _ (cycleLen_pos π Γ.val), rfl,
          Nat.mod_mod_of_dvd _ (hdiv' Γ.val Γ.property)⟩
      rw [hiB₀] at hmem
      obtain ⟨k, hk, hky, hkmod⟩ :=
        (hr _ ((pow_apply_mem_cycleFinset_iff π Γ.val _ _).2 hΓref)).1 hmem
      have hkeq : k = (a + i) % cycleLen π Γ.val :=
        ((pow_apply_eq_pow_apply_iff_modEq hΓref).1 hky).eq_of_lt_of_lt hk
          (Nat.mod_lt _ (cycleLen_pos π Γ.val))
      subst hkeq
      rw [Nat.mod_mod_of_dvd _ (hdiv' Γ.val Γ.property)] at hkmod
      exact Fin.ext hkmod.symm
  let toTuple : {F : Finpartition (G.biUnion (cycleFinset π)) // IsFriezeOf π G d F} →
      (G' → Fin d) := fun F ⟨Γ, hΓ⟩ ↦
    (hex_uniq F.val F.property ⟨Γ, Finset.mem_of_mem_erase hΓ⟩).choose
  let fromTuple : (G' → Fin d) → {F : Finpartition (G.biUnion (cycleFinset π)) //
      IsFriezeOf π G d F} := fun c ↦
    let E : G → Y := fun Γ ↦ if h : Γ.val ∈ G' then (π ^ (c ⟨Γ.val, h⟩).val) (ref Γ) else y₀
    have hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.val := fun Γ ↦ by
      dsimp [E]; split_ifs with h
      · exact mem_cycleFinset.1 ((pow_apply_mem_cycleFinset_iff π Γ.val _ _).2
          (mem_cycleFinset.2 (href Γ)))
      · have hEq : Γ.val = Γ₀ := by by_contra hne; exact h (Finset.mem_erase.2 ⟨hne, Γ.property⟩)
        exact hEq ▸ mem_cycleFinset.1 hy₀
    ⟨frieze π G hG d hd hdiv E hE, ⟨hG, hd, hdiv, E, hE, rfl⟩⟩
  refine Equiv.ofBijective toTuple ⟨?_, ?_⟩
  · intro F₁ F₂ hEq
    obtain ⟨hG₁, hd₁, hdiv₁, E₁, hE₁, hF₁⟩ := F₁.property
    obtain ⟨hG₂, hd₂, hdiv₂, E₂, hE₂, hF₂⟩ := F₂.property
    refine Subtype.ext (Finpartition.ext ?_)
    rw [hF₁, hF₂, frieze_parts_eq_image_pow_part hG₁ hd₁ hdiv₁ hE₁ hy₀_mem,
      frieze_parts_eq_image_pow_part hG₂ hd₂ hdiv₂ hE₂ hy₀_mem]
    congr 1; ext j
    suffices hpart : F₁.val.part y₀ = F₂.val.part y₀ by rw [← hF₁, ← hF₂, hpart]
    ext y
    by_cases hyG : y ∈ G.biUnion (cycleFinset π)
    · obtain ⟨Γ, hΓG, hyΓ⟩ := Finset.mem_biUnion.1 hyG
      by_cases hΓ₀' : Γ = Γ₀
      · have hΓ_eq : (⟨Γ, hΓG⟩ : G) = ⟨Γ₀, hΓ₀⟩ := Subtype.ext hΓ₀'
        have href₀ : ref ⟨Γ, hΓG⟩ = y₀ := by rw [hΓ_eq]; simp [ref]
        have h1 := (hex_uniq F₁.val F₁.property ⟨Γ, hΓG⟩).choose_spec.1
        have h2 := (hex_uniq F₂.val F₂.property ⟨Γ, hΓG⟩).choose_spec.1
        obtain ⟨k₁, hk₁, hk1y, hk1r⟩ := (h1 y₀ (hΓ₀' ▸ hy₀)).1 (F₁.val.mem_part hy₀_mem)
        obtain ⟨k₂, hk₂, hk2y, hk2r⟩ := (h2 y₀ (hΓ₀' ▸ hy₀)).1 (F₂.val.mem_part hy₀_mem)
        rw [href₀] at hk1y hk2y
        obtain ⟨k₀, -, hk₀⟩ := existsUnique_lt_cycleLen_pow_eq (hΓ₀' ▸ hy₀) (hΓ₀' ▸ hy₀)
        have hk1_0 : k₁ = 0 := (hk₀ k₁ ⟨hk₁, hk1y⟩).trans (hk₀ 0 ⟨cycleLen_pos _ _, rfl⟩).symm
        have hk2_0 : k₂ = 0 := (hk₀ k₂ ⟨hk₂, hk2y⟩).trans (hk₀ 0 ⟨cycleLen_pos _ _, rfl⟩).symm
        have hr_eq : (hex_uniq F₁.val F₁.property ⟨Γ, hΓG⟩).choose =
            (hex_uniq F₂.val F₂.property ⟨Γ, hΓG⟩).choose :=
          Fin.ext (by rw [← hk1r, ← hk2r, hk1_0, hk2_0])
        rw [h1 y hyΓ, h2 y hyΓ, hr_eq]
      · have hΓG' : Γ ∈ G' := Finset.mem_erase.2 ⟨hΓ₀', hΓG⟩
        have hc : (hex_uniq F₁.val F₁.property ⟨Γ, hΓG⟩).choose =
            (hex_uniq F₂.val F₂.property ⟨Γ, hΓG⟩).choose := congrFun hEq ⟨Γ, hΓG'⟩
        rw [(hex_uniq F₁.val F₁.property ⟨Γ, hΓG⟩).choose_spec.1 y hyΓ,
          (hex_uniq F₂.val F₂.property ⟨Γ, hΓG⟩).choose_spec.1 y hyΓ, hc]
    · have hnot1 : y ∉ F₁.val.part y₀ := fun h ↦ hyG (F₁.val.part_subset y₀ h)
      have hnot2 : y ∉ F₂.val.part y₀ := fun h ↦ hyG (F₂.val.part_subset y₀ h)
      simp only [hnot1, hnot2]
  · intro c
    refine ⟨fromTuple c, funext fun ⟨Γ, hΓ⟩ ↦ ?_⟩
    have hΓG : Γ ∈ G := Finset.mem_of_mem_erase hΓ
    let E : G → Y := fun Γ' ↦ if h : Γ'.val ∈ G' then (π ^ (c ⟨Γ'.val, h⟩).val) (ref Γ') else y₀
    have hE : ∀ Γ' : G, Quotient.mk (SameCycle.setoid π) (E Γ') = Γ'.val := fun Γ' ↦ by
      by_cases h : Γ'.val ∈ G'
      · simp only [E, dite_eq_left h]
        exact mem_cycleFinset.1 ((pow_apply_mem_cycleFinset_iff π Γ'.val _ _).2
          (mem_cycleFinset.2 (href Γ')))
      · have hEq : Γ'.val = Γ₀ := by by_contra hne; exact h (Finset.mem_erase.2 ⟨hne, Γ'.property⟩)
        simp only [E, dite_eq_right h]; exact hEq ▸ mem_cycleFinset.1 hy₀
    have hB₀ : friezeBlock π G d E 0 ∈ (frieze π G hG d hd hdiv E hE).parts := by
      rw [frieze_parts]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hd)
    have hpart_eq : (fromTuple c).val.part y₀ = friezeBlock π G d E 0 := by
      refine Finpartition.part_eq_of_mem _ hB₀ ?_
      rw [mem_friezeBlock_aux hd hdiv hE 0 y₀]
      exact ⟨⟨Γ₀, hΓ₀⟩, hy₀, 0, cycleLen_pos π Γ₀, by simp [E, G'], rfl⟩
    have hrefΓ : ref ⟨Γ, hΓG⟩ ∈ cycleFinset π Γ := mem_cycleFinset.2 (href ⟨Γ, hΓG⟩)
    have hE_eq : (π ^ (c ⟨Γ, hΓ⟩).val) (ref ⟨Γ, hΓG⟩) = E ⟨Γ, hΓG⟩ := by simp [E, hΓ]
    have hspec := (hex_uniq (fromTuple c).val (fromTuple c).property ⟨Γ, hΓG⟩)
    refine hspec.unique hspec.choose_spec.1 fun y hyΓ ↦ ?_
    rw [hpart_eq, mem_friezeBlock_shift hd hdiv hE hrefΓ hE_eq 0 hyΓ]
    simp only [add_zero, Nat.mod_eq_of_lt (c ⟨Γ, hΓ⟩).isLt]

end Frieze

end Equiv.Perm

/-! ### Cycle-type invariants on `Nat.Partition` -/

namespace Nat.Partition

/-- The centralizer weight `w(λ) = (∏ a ∈ λ, a) * ∏ m ∈ λ.toFinset, (λ.count m)!` of an integer
partition `p : r.Partition`. -/
@[expose]
def weight {r : ℕ} (p : r.Partition) : ℕ :=
  p.parts.prod * ∏ m ∈ p.parts.toFinset, (p.parts.count m)!

/-- Definitional unfolding of `Nat.Partition.weight`. -/
theorem weight_def {r : ℕ} (p : r.Partition) :
    p.weight = p.parts.prod * ∏ m ∈ p.parts.toFinset, (p.parts.count m)! := rfl

/-- The `d`-divisible Cartesian-square cycle count
`β_d(λ) = ∑_{a ∈ λ} ∑_{b ∈ λ} 1_{d ∣ lcm(a, b)} gcd(a, b)`. -/
@[expose]
def betaD {r : ℕ} (d : ℕ) (p : r.Partition) : ℕ :=
  (p.parts.map fun a ↦
    (p.parts.map fun b ↦ if d ∣ Nat.lcm a b then Nat.gcd a b else 0).sum).sum

/-- Definitional unfolding of `Nat.Partition.betaD`. -/
theorem betaD_def {r : ℕ} (d : ℕ) (p : r.Partition) :
    p.betaD d = (p.parts.map fun a ↦
      (p.parts.map fun b ↦ if d ∣ Nat.lcm a b then Nat.gcd a b else 0).sum).sum := rfl

/-- The total Cartesian-square cycle count `β(λ) = β_1(λ) = ∑_{a ∈ λ} ∑_{b ∈ λ} gcd(a, b)`. -/
@[expose]
def beta {r : ℕ} (p : r.Partition) : ℕ :=
  p.betaD 1

/-- Definitional unfolding of `Nat.Partition.beta`. -/
theorem beta_def {r : ℕ} (p : r.Partition) : p.beta = p.betaD 1 := rfl

/-- Explicit double-sum formula for `Nat.Partition.beta`. -/
theorem beta_eq_sum {r : ℕ} (p : r.Partition) :
    p.beta = (p.parts.map fun a ↦ (p.parts.map fun b ↦ Nat.gcd a b).sum).sum := by
  simp [beta_def, betaD_def]

/-- The symmetric Cartesian-square cycle count `δ(λ) = ∑_{a ∈ λ} (if Even a then 2 else 1)`. -/
@[expose]
def delta {r : ℕ} (p : r.Partition) : ℕ :=
  (p.parts.map fun a ↦ if Even a then 2 else 1).sum

/-- Definitional unfolding of `Nat.Partition.delta`. -/
theorem delta_def {r : ℕ} (p : r.Partition) :
    p.delta = (p.parts.map fun a ↦ if Even a then 2 else 1).sum := rfl

/-- The symmetric building-block count `γ(λ) = (β(λ) + δ(λ)) / 2`. -/
@[expose]
def gamma {r : ℕ} (p : r.Partition) : ℕ :=
  (p.beta + p.delta) / 2

/-- Definitional unfolding of `Nat.Partition.gamma`. -/
theorem gamma_def {r : ℕ} (p : r.Partition) : p.gamma = (p.beta + p.delta) / 2 := rfl

private lemma multiset_sum_map_add {α : Type*} (s : Multiset α) (g h : α → ℕ) :
    (s.map fun a ↦ g a + h a).sum = (s.map g).sum + (s.map h).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t iht => simp only [Multiset.map_cons, Multiset.sum_cons, iht]; ring

private lemma multiset_symm_double_sum {s : Multiset ℕ} (f : ℕ → ℕ → ℕ)
    (hf : ∀ a b, f a b = f b a) :
    ∃ k : ℕ, (s.map fun a ↦ (s.map fun b ↦ f a b).sum).sum =
      (s.map fun a ↦ f a a).sum + 2 * k := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons x s ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + (s.map (f x)).sum, ?_⟩
    have hcomm : (s.map fun a ↦ f a x).sum = (s.map (f x)).sum := by
      congr 1; exact Multiset.map_congr rfl fun a _ ↦ hf a x
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [multiset_sum_map_add, hcomm, hk]
    ring

/-- Guarded divisibility: `2 ∣ p.beta + p.delta` for every partition `p`. -/
theorem two_dvd_beta_add_delta {r : ℕ} (p : r.Partition) : 2 ∣ p.beta + p.delta := by
  obtain ⟨k, hk⟩ := multiset_symm_double_sum Nat.gcd Nat.gcd_comm (s := p.parts)
  rw [beta_eq_sum, hk, delta_def]
  have hdiag : (p.parts.map fun a ↦ Nat.gcd a a).sum +
      (p.parts.map fun a ↦ if Even a then 2 else 1).sum =
      (p.parts.map fun a ↦ a + if Even a then 2 else 1).sum := by
    rw [← multiset_sum_map_add]; simp [Nat.gcd_self]
  have heven : ∀ a : ℕ, 2 ∣ a + if Even a then 2 else 1 := fun a ↦ by
    by_cases ha : Even a
    · rw [ite_eq_left ha]; obtain ⟨m, rfl⟩ := ha; exact ⟨m + 1, by ring⟩
    · rw [ite_eq_right ha]; obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 ha; exact ⟨m + 1, by ring⟩
  have hsum_dvd : 2 ∣ (p.parts.map fun a ↦ a + if Even a then 2 else 1).sum := by
    induction p.parts using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact dvd_add (heven a) ih
  rw [show (p.parts.map fun a ↦ Nat.gcd a a).sum + 2 * k +
      (p.parts.map fun a ↦ if Even a then 2 else 1).sum =
      ((p.parts.map fun a ↦ Nat.gcd a a).sum +
        (p.parts.map fun a ↦ if Even a then 2 else 1).sum) + 2 * k by ring, hdiag]
  exact dvd_add hsum_dvd (dvd_mul_right 2 k)

/-- Singular cycle count `η(λ) = ∑_{a ∈ λ} (if a % 4 = 2 then 2 else if Even a then 0 else 1)`. -/
@[expose]
def eta {r : ℕ} (p : r.Partition) : ℕ :=
  (p.parts.map fun a ↦ if a % 4 = 2 then 2 else if Even a then 0 else 1).sum

/-- Definitional unfolding of `Nat.Partition.eta`. -/
theorem eta_def {r : ℕ} (p : r.Partition) :
    p.eta = (p.parts.map fun a ↦ if a % 4 = 2 then 2 else if Even a then 0 else 1).sum := rfl

/-- Associate-pair count `ζ(λ)` for `π²` and twist `τ` on `X × X`. -/
@[expose]
def zeta {r : ℕ} (p : r.Partition) : ℕ :=
  (p.parts.map fun a ↦
      if a % 4 = 0 then a else if a % 4 = 2 then a - 1 else (a - 1) / 2).sum +
    ((p.parts.map fun a ↦
        (p.parts.map fun b ↦ (if Even a ∨ Even b then 2 else 1) * Nat.gcd a b).sum).sum -
      (p.parts.map fun a ↦ (if Even a ∨ Even a then 2 else 1) * Nat.gcd a a).sum) / 2

/-- Definitional unfolding of `Nat.Partition.zeta`. -/
theorem zeta_def {r : ℕ} (p : r.Partition) :
    p.zeta = (p.parts.map fun a ↦
        if a % 4 = 0 then a else if a % 4 = 2 then a - 1 else (a - 1) / 2).sum +
      ((p.parts.map fun a ↦
          (p.parts.map fun b ↦ (if Even a ∨ Even b then 2 else 1) * Nat.gcd a b).sum).sum -
        (p.parts.map fun a ↦ (if Even a ∨ Even a then 2 else 1) * Nat.gcd a a).sum) / 2 := rfl

private lemma list_offDiag_sum (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b = f b a) :
    ∀ l : List ℕ,
      (((l : Multiset ℕ).map fun a ↦ ((l : Multiset ℕ).map fun b ↦ f a b).sum).sum -
        ((l : Multiset ℕ).map fun a ↦ f a a).sum) / 2 =
      ∑ i : Fin l.length, ∑ j ∈ Finset.univ.filter (i < ·), f l[i] l[j]
  | [] => by simp
  | x :: xs => by
    have ih := list_offDiag_sum f hf xs
    have hcomm : ((xs : Multiset ℕ).map fun a ↦ f a x).sum =
        ((xs : Multiset ℕ).map (f x)).sum := by
      congr 1; exact Multiset.map_congr rfl fun a _ ↦ hf a x
    obtain ⟨k, hk⟩ := multiset_symm_double_sum f hf (s := (xs : Multiset ℕ))
    have hk_div : (((xs : Multiset ℕ).map fun a ↦
        ((xs : Multiset ℕ).map fun b ↦ f a b).sum).sum -
        ((xs : Multiset ℕ).map fun a ↦ f a a).sum) / 2 = k := by
      rw [hk, Nat.add_sub_cancel_left, Nat.mul_div_right _ two_pos]
    rw [hk_div] at ih
    rw [← Multiset.cons_coe]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [multiset_sum_map_add, hcomm, hk]
    have hsub : f x x + ((xs : Multiset ℕ).map (f x)).sum +
        (((xs : Multiset ℕ).map (f x)).sum +
          (((xs : Multiset ℕ).map fun a ↦ f a a).sum + 2 * k)) -
        (f x x + ((xs : Multiset ℕ).map fun a ↦ f a a).sum) =
        2 * (((xs : Multiset ℕ).map (f x)).sum + k) := by omega
    rw [hsub, Nat.mul_div_right _ two_pos, ih]
    symm
    have hsucc_sum := Fin.sum_univ_succ (n := xs.length) fun i : Fin (xs.length + 1) ↦
      ∑ j ∈ Finset.univ.filter (i < ·), f (x :: xs)[i] (x :: xs)[j]
    refine hsucc_sum.trans ?_
    congr 1
    · have h0 : (Finset.univ.filter fun j : Fin (xs.length + 1) ↦ (0 : Fin (xs.length + 1)) < j) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hj ↦ ⟨j.pred (Fin.pos_iff_ne_zero.1 hj), Fin.succ_pred _ _⟩,
          fun ⟨i, hi⟩ ↦ hi ▸ Fin.succ_pos i⟩
      rw [h0, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Multiset.map_coe, Multiset.sum_coe]
      conv_rhs => rw [← List.ofFn_getElem (xs := xs), List.map_ofFn, List.sum_ofFn]
      rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsucc : (Finset.univ.filter fun j : Fin (xs.length + 1) ↦ i.succ < j) =
          (Finset.univ.filter (i < ·)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hj
          have hj0 : j ≠ 0 := Fin.pos_iff_ne_zero.1 ((Fin.succ_pos i).trans hj)
          refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
          exact hj
        · rintro ⟨k, hk', rfl⟩
          exact Fin.succ_lt_succ_iff.2 hk'
      rw [hsucc, Finset.sum_map]
      rfl

/-- Bridge between `Nat.Partition.zeta` and the source's indexed sum over `i < j` for any
representative list `l` with `(l : Multiset ℕ) = p.parts`. -/
theorem zeta_eq_sum_list {r : ℕ} (p : r.Partition) (l : List ℕ)
    (hl : (l : Multiset ℕ) = p.parts) :
    p.zeta =
      (∑ i : Fin l.length,
        ((if Even l[i] then 2 else 1) * (l[i] + 1) - 2 * (if l[i] % 4 = 2 then 2 else 1)) / 2) +
      ∑ i : Fin l.length, ∑ j ∈ Finset.univ.filter (i < ·),
        (if Even l[i] ∨ Even l[j] then 2 else 1) * Nat.gcd l[i] l[j] := by
  rw [zeta_def, ← hl, list_offDiag_sum (fun a b ↦ (if Even a ∨ Even b then 2 else 1) * Nat.gcd a b)
    (fun a b ↦ by simp [or_comm, Nat.gcd_comm])]
  congr 1
  rw [Multiset.map_coe, Multiset.sum_coe]
  conv_lhs => rw [← List.ofFn_getElem (xs := l), List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < l[i.val] := p.parts_pos (hl ▸ List.getElem_mem i.isLt)
  change (if l[i.val] % 4 = 0 then l[i.val] else if l[i.val] % 4 = 2 then l[i.val] - 1
      else (l[i.val] - 1) / 2) =
    ((if Even l[i.val] then 2 else 1) * (l[i.val] + 1) - 2 * (if l[i.val] % 4 =
      2 then 2 else 1)) / 2
  by_cases h4 : l[i.val] % 4 = 0
  · have hev : Even l[i.val] := even_iff_two_dvd.2 (by omega)
    have h2 : ¬ l[i.val] % 4 = 2 := by omega
    rw [ite_eq_left h4, ite_eq_left hev, ite_eq_right h2]; omega
  · by_cases h2 : l[i.val] % 4 = 2
    · have hev : Even l[i.val] := even_iff_two_dvd.2 (by omega)
      rw [ite_eq_right h4, ite_eq_left h2, ite_eq_left h2, ite_eq_left hev]; omega
    · have hodd : ¬ Even l[i.val] := by rw [even_iff_two_dvd]; omega
      rw [ite_eq_right h4, ite_eq_right h2, ite_eq_right h2, ite_eq_right hodd]; omega

/-- Indexed-sum formula for `Nat.Partition.zeta` along `p.parts.sort (· ≥ ·)`. -/
theorem zeta_eq_sum_sort {r : ℕ} (p : r.Partition) :
    let l := p.parts.sort (· ≥ ·)
    p.zeta =
      (∑ i : Fin l.length,
        ((if Even l[i] then 2 else 1) * (l[i] + 1) - 2 * (if l[i] % 4 = 2 then 2 else 1)) / 2) +
      ∑ i : Fin l.length, ∑ j ∈ Finset.univ.filter (i < ·),
        (if Even l[i] ∨ Even l[j] then 2 else 1) * Nat.gcd l[i] l[j] :=
  zeta_eq_sum_list p (p.parts.sort (· ≥ ·)) (Multiset.sort_eq _ _)

private lemma multiset_sq_sum (s : Multiset ℕ) :
    s.sum ^ 2 = (s.map fun a ↦ (s.map fun b ↦ a * b).sum).sum := by
  have hmul_r : ∀ (m : Multiset ℕ) (c : ℕ), m.sum * c = (m.map (· * c)).sum := fun m c ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [add_mul, ih]
  have hmul_l : ∀ (c : ℕ) (m : Multiset ℕ), c * m.sum = (m.map (c * ·)).sum := fun c m ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons b t ih => simp [mul_add, ih]
  rw [sq, hmul_r]
  congr 1; exact Multiset.map_congr rfl fun a _ ↦ hmul_l a s

/-- Quadratic upper bound `β(p) ≤ r ^ 2` for every `p : r.Partition`. -/
theorem beta_le_sq {r : ℕ} (p : r.Partition) : p.beta ≤ r ^ 2 := by
  have hsq : r ^ 2 = (p.parts.map fun a ↦ (p.parts.map fun b ↦ a * b).sum).sum :=
    (congrArg (· ^ 2) p.parts_sum.symm).trans (multiset_sq_sum p.parts)
  rw [beta_eq_sum, hsq]
  refine Multiset.sum_map_le_sum_map _ _ fun a ha ↦ Multiset.sum_map_le_sum_map _ _ fun b hb ↦ ?_
  calc Nat.gcd a b ≤ a := Nat.gcd_le_left b (p.parts_pos ha)
    _ = a * 1 := (mul_one a).symm
    _ ≤ a * b := Nat.mul_le_mul_left a (p.parts_pos hb)

/-- Equality `β(1^r) = r ^ 2` on the finest partition `TauCeti.Nat.Partition.ones r`. -/
@[simp]
theorem beta_ones (r : ℕ) : (TauCeti.Nat.Partition.ones r).beta = r ^ 2 := by
  rw [beta_eq_sum, TauCeti.Nat.Partition.ones_parts]
  simp [sq]

end Nat.Partition

/-! ### Cartesian-square cycle structure and conjugacy-class enumeration -/

namespace Equiv.Perm

section CartesianSquare

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Every cycle of the Cartesian square `Equiv.prodCongr π π` is contained in a unique product
panel `cycleFinset π Γ₁ ×ˢ cycleFinset π Γ₂`. -/
theorem prodCongr_self_cycleFinset_subset (π : Perm X)
    (Γ : CycleQuotient (Equiv.prodCongr π π)) :
    ∃! p : CycleQuotient π × CycleQuotient π,
      cycleFinset (Equiv.prodCongr π π) Γ ⊆ cycleFinset π p.1 ×ˢ cycleFinset π p.2 := by
  obtain ⟨⟨x₀, y₀⟩, h₀⟩ := cycleFinset_nonempty (Equiv.prodCongr π π) Γ
  refine ⟨(Quotient.mk _ x₀, Quotient.mk _ y₀), fun ⟨x, y⟩ hxy ↦ ?_, fun ⟨Γ₁, Γ₂⟩ hsub ↦ ?_⟩
  · have hsc : Perm.SameCycle (Equiv.prodCongr π π) (x₀, y₀) (x, y) :=
      Quotient.exact ((mem_cycleFinset.1 h₀).trans (mem_cycleFinset.1 hxy).symm)
    obtain ⟨k, hk⟩ := hsc
    have hpow : ∀ n : ℤ, ((Equiv.prodCongr π π : Perm (X × X)) ^ n) (x₀, y₀) =
        ((π ^ n) x₀, (π ^ n) y₀) := fun n ↦ by
      induction n using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + n by ring, zpow_add, zpow_one, Perm.mul_apply, ih]
        simp [zpow_add]
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih]
        simp [zpow_add]
    rw [hpow k, Prod.mk.injEq] at hk
    have hsc1 : π.SameCycle x₀ x := ⟨k, hk.1⟩
    have hsc2 : π.SameCycle y₀ y := ⟨k, hk.2⟩
    exact Finset.mem_product.2 ⟨mem_cycleFinset.2 (Quotient.sound hsc1).symm,
      mem_cycleFinset.2 (Quotient.sound hsc2).symm⟩
  · have hmem := Finset.mem_product.1 (hsub h₀)
    exact Prod.ext (mem_cycleFinset.1 hmem.1).symm (mem_cycleFinset.1 hmem.2).symm

/-- Every `Equiv.prodCongr π π`-cycle contained in `cycleFinset π Γ₁ ×ˢ cycleFinset π Γ₂` has
length `Nat.lcm (cycleLen π Γ₁) (cycleLen π Γ₂)`. -/
theorem cycleLen_prodCongr_self {π : Perm X} {Γ : CycleQuotient (Equiv.prodCongr π π)}
    {Γ₁ Γ₂ : CycleQuotient π}
    (hsub : cycleFinset (Equiv.prodCongr π π) Γ ⊆ cycleFinset π Γ₁ ×ˢ cycleFinset π Γ₂) :
    cycleLen (Equiv.prodCongr π π) Γ = Nat.lcm (cycleLen π Γ₁) (cycleLen π Γ₂) := by
  obtain ⟨⟨x, y⟩, hxy⟩ := cycleFinset_nonempty (Equiv.prodCongr π π) Γ
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 (hsub hxy)
  have hΓ : Γ = Quotient.mk _ (x, y) := (mem_cycleFinset.1 hxy).symm
  have hΓ₁ : Γ₁ = Quotient.mk _ x := (mem_cycleFinset.1 hx).symm
  have hΓ₂ : Γ₂ = Quotient.mk _ y := (mem_cycleFinset.1 hy).symm
  subst hΓ hΓ₁ hΓ₂
  rw [cycleLen_eq_minimalPeriod, cycleLen_eq_minimalPeriod, cycleLen_eq_minimalPeriod]
  have hpow : ∀ n : ℕ, ((Equiv.prodCongr π π : Perm (X × X)) ^ n) (x, y) =
      ((π ^ n) x, (π ^ n) y) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, ih]; simp [pow_succ']
  have hper : ∀ n : ℕ,
      Function.IsPeriodicPt ((Equiv.prodCongr π π : Perm (X × X)) : X × X → X × X) n (x, y) ↔
      Function.minimalPeriod π x ∣ n ∧ Function.minimalPeriod π y ∣ n := fun n ↦ by
    have h1 : (((Equiv.prodCongr π π : Perm (X × X)) : X × X → X × X))^[n] (x, y) = (x, y) ↔
        (π : X → X)^[n] x = x ∧ (π : X → X)^[n] y = y := by
      rw [← Perm.coe_pow, hpow, Prod.mk.injEq, Perm.coe_pow]
    exact h1.trans (and_congr Function.isPeriodicPt_iff_minimalPeriod_dvd
      Function.isPeriodicPt_iff_minimalPeriod_dvd)
  have hdvd1 : Function.minimalPeriod (Equiv.prodCongr π π : Perm (X × X)) (x, y) ∣
      Nat.lcm (Function.minimalPeriod π x) (Function.minimalPeriod π y) :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.1
      ((hper _).2 ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩)
  have hdvd2 : Nat.lcm (Function.minimalPeriod π x) (Function.minimalPeriod π y) ∣
      Function.minimalPeriod (Equiv.prodCongr π π : Perm (X × X)) (x, y) := by
    obtain ⟨h1, h2⟩ := (hper _).1 (Function.isPeriodicPt_minimalPeriod _ _)
    exact Nat.lcm_dvd h1 h2
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- The panel `cycleFinset π Γ₁ ×ˢ cycleFinset π Γ₂` decomposes into exactly
`Nat.gcd (cycleLen π Γ₁) (cycleLen π Γ₂)` cycles of `Equiv.prodCongr π π`. -/
theorem card_cycles_in_panel (π : Perm X) (Γ₁ Γ₂ : CycleQuotient π) :
    #{Γ : CycleQuotient (Equiv.prodCongr π π) |
        cycleFinset (Equiv.prodCongr π π) Γ ⊆ cycleFinset π Γ₁ ×ˢ cycleFinset π Γ₂} =
      Nat.gcd (cycleLen π Γ₁) (cycleLen π Γ₂) := by
  let S := Finset.univ.filter fun Γ : CycleQuotient (Equiv.prodCongr π π) ↦
    cycleFinset (Equiv.prodCongr π π) Γ ⊆ cycleFinset π Γ₁ ×ˢ cycleFinset π Γ₂
  have hbi : S.biUnion (cycleFinset (Equiv.prodCongr π π)) =
      cycleFinset π Γ₁ ×ˢ cycleFinset π Γ₂ := by
    ext ⟨x, y⟩
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨Γ, hsub, hxy⟩; exact hsub hxy
    · intro hxy
      refine ⟨Quotient.mk _ (x, y), ?_, mem_cycleFinset.2 rfl⟩
      obtain ⟨p, hp, _⟩ := prodCongr_self_cycleFinset_subset π (Quotient.mk _ (x, y))
      obtain ⟨hx1, hy1⟩ := Finset.mem_product.1 (hp (mem_cycleFinset.2 rfl))
      obtain ⟨hx2, hy2⟩ := Finset.mem_product.1 hxy
      have hp1 : p.1 = Γ₁ := (mem_cycleFinset.1 hx1).symm.trans (mem_cycleFinset.1 hx2)
      have hp2 : p.2 = Γ₂ := (mem_cycleFinset.1 hy1).symm.trans (mem_cycleFinset.1 hy2)
      rwa [← hp1, ← hp2]
  have hcard_prod : (cycleFinset π Γ₁ ×ˢ cycleFinset π Γ₂).card =
      cycleLen π Γ₁ * cycleLen π Γ₂ := Finset.card_product _ _
  have hcard_bi : (S.biUnion (cycleFinset (Equiv.prodCongr π π))).card =
      S.card * Nat.lcm (cycleLen π Γ₁) (cycleLen π Γ₂) := by
    rw [Finset.card_biUnion fun _ _ _ _ h ↦ disjoint_cycleFinset_of_ne h]
    calc ∑ Γ ∈ S, (cycleFinset (Equiv.prodCongr π π) Γ).card
        = ∑ _Γ ∈ S, Nat.lcm (cycleLen π Γ₁) (cycleLen π Γ₂) :=
          Finset.sum_congr rfl fun Γ hΓ ↦ cycleLen_prodCongr_self (Finset.mem_filter.1 hΓ).2
      _ = S.card * Nat.lcm (cycleLen π Γ₁) (cycleLen π Γ₂) := by simp
  have hlcm_pos : 0 < Nat.lcm (cycleLen π Γ₁) (cycleLen π Γ₂) :=
    Nat.lcm_pos (cycleLen_pos π Γ₁) (cycleLen_pos π Γ₂)
  have hmul : S.card * Nat.lcm (cycleLen π Γ₁) (cycleLen π Γ₂) =
      Nat.gcd (cycleLen π Γ₁) (cycleLen π Γ₂) * Nat.lcm (cycleLen π Γ₁) (cycleLen π Γ₂) := by
    rw [← hcard_bi, hbi, hcard_prod, Nat.gcd_mul_lcm]
  exact Nat.eq_of_mul_eq_mul_right hlcm_pos hmul

/-- The number of cycles of `Equiv.prodCongr π π` whose length is divisible by `d` equals
`π.partition.betaD d`. -/
theorem card_cycles_dvd_prodCongr_self (π : Perm X) (d : ℕ) :
    #{Γ : CycleQuotient (Equiv.prodCongr π π) |
        d ∣ cycleLen (Equiv.prodCongr π π) Γ} = π.partition.betaD d := by
  classical
  let panelOf (Γ : CycleQuotient (Equiv.prodCongr π π)) : CycleQuotient π × CycleQuotient π :=
    (prodCongr_self_cycleFinset_subset π Γ).choose
  have hpanel (Γ : CycleQuotient (Equiv.prodCongr π π)) :
      cycleFinset (Equiv.prodCongr π π) Γ ⊆
        cycleFinset π (panelOf Γ).1 ×ˢ cycleFinset π (panelOf Γ).2 :=
    (prodCongr_self_cycleFinset_subset π Γ).choose_spec.1
  have hpanel_iff (Γ : CycleQuotient (Equiv.prodCongr π π))
      (p : CycleQuotient π × CycleQuotient π) :
      panelOf Γ = p ↔
        cycleFinset (Equiv.prodCongr π π) Γ ⊆ cycleFinset π p.1 ×ˢ cycleFinset π p.2 :=
    ⟨fun h ↦ h ▸ hpanel Γ, fun h ↦
      ((prodCongr_self_cycleFinset_subset π Γ).choose_spec.2 p h).symm⟩
  have hfib : #{Γ : CycleQuotient (Equiv.prodCongr π π) |
      d ∣ cycleLen (Equiv.prodCongr π π) Γ} =
      ∑ p : CycleQuotient π × CycleQuotient π,
        #{Γ ∈ Finset.univ.filter (fun Γ ↦ d ∣ cycleLen (Equiv.prodCongr π π) Γ) |
          panelOf Γ = p} :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  rw [hfib, Fintype.sum_prod_type]
  have hinner : ∀ Γ₁ Γ₂ : CycleQuotient π,
      #{Γ ∈ Finset.univ.filter (fun Γ ↦ d ∣ cycleLen (Equiv.prodCongr π π) Γ) |
          panelOf Γ = (Γ₁, Γ₂)} =
        if d ∣ Nat.lcm (cycleLen π Γ₁) (cycleLen π Γ₂) then
          Nat.gcd (cycleLen π Γ₁) (cycleLen π Γ₂) else 0 := fun Γ₁ Γ₂ ↦ by
    have hflt : ({Γ ∈ Finset.univ.filter (fun Γ ↦ d ∣ cycleLen (Equiv.prodCongr π π) Γ) |
        panelOf Γ = (Γ₁, Γ₂)}) =
        if d ∣ Nat.lcm (cycleLen π Γ₁) (cycleLen π Γ₂) then
          Finset.univ.filter (fun Γ ↦
            cycleFinset (Equiv.prodCongr π π) Γ ⊆ cycleFinset π Γ₁ ×ˢ cycleFinset π Γ₂)
        else ∅ := by
      ext Γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpanel_iff]
      split_ifs with hdvd
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hsub; rwa [cycleLen_prodCongr_self hsub]
      · simp only [Finset.notMem_empty, iff_false, not_and]
        intro hdvd' hsub; exact hdvd (cycleLen_prodCongr_self hsub ▸ hdvd')
    rw [hflt]
    split_ifs
    · exact card_cycles_in_panel π Γ₁ Γ₂
    · exact Finset.card_empty
  simp_rw [hinner]
  rw [Nat.Partition.betaD_def, ← map_cycleLen_eq_parts_partition π]
  simp only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]

/-- The total orbit count of `Equiv.prodCongr π π` equals `π.partition.beta`. -/
theorem orbitCount_prodCongr_self (π : Perm X) :
    TauCeti.orbitCount (Equiv.prodCongr π π) = π.partition.beta := by
  rw [← card_cycleQuotient, Nat.Partition.beta_def, ← card_cycles_dvd_prodCongr_self π 1]
  have hflt : Finset.univ.filter (fun Γ : CycleQuotient (Equiv.prodCongr π π) ↦
      1 ∣ cycleLen (Equiv.prodCongr π π) Γ) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ ↦ one_dvd _
  rw [hflt, Finset.card_univ]

end CartesianSquare

section ConjugacyAndBounds

/-- For every `p : r.Partition`, the number of permutations `σ : Perm (Fin r)` with
`σ.partition.parts = p.parts` multiplied by `p.weight` equals `r!`. -/
theorem card_filter_partition_eq_mul_weight {r : ℕ} (p : r.Partition) :
    #{σ : Perm (Fin r) | σ.partition.parts = p.parts} * p.weight = r ! := by
  classical
  let m := p.parts.filter (2 ≤ ·)
  have hm_ge : ∀ a ∈ m, 2 ≤ a := fun a ha ↦ (Multiset.mem_filter.1 ha).2
  have hm_sum : m.sum ≤ r := by
    calc m.sum ≤ m.sum + (p.parts.filter (fun a ↦ ¬ 2 ≤ a)).sum := Nat.le_add_right _ _
      _ = p.parts.sum := by rw [← Multiset.sum_add, Multiset.filter_add_not]
      _ = r := p.parts_sum
  have hp_split : p.parts = m + Multiset.replicate (r - m.sum) 1 := by
    have hnot : p.parts.filter (fun a ↦ ¬ 2 ≤ a) =
        Multiset.replicate (p.parts.filter (fun a ↦ ¬ 2 ≤ a)).card 1 := by
      rw [Multiset.eq_replicate]
      refine ⟨rfl, fun a ha ↦ ?_⟩
      have h1 := p.parts_pos (Multiset.mem_of_mem_filter ha)
      have h2 := (Multiset.mem_filter.1 ha).2
      omega
    have hdecomp := (Multiset.filter_add_not (2 ≤ ·) p.parts).symm
    have hsum : r = m.sum + (p.parts.filter (fun a ↦ ¬ 2 ≤ a)).card := by
      have := congrArg Multiset.sum hdecomp
      rw [p.parts_sum, Multiset.sum_add, hnot, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
      exact this
    have hcard : (p.parts.filter (fun a ↦ ¬ 2 ≤ a)).card = r - m.sum := by omega
    rwa [hnot, hcard] at hdecomp
  have hiff : ∀ σ : Perm (Fin r), σ.partition.parts = p.parts ↔ σ.cycleType = m := fun σ ↦ by
    constructor
    · intro h
      rw [← filter_parts_partition_eq_cycleType, h]
    · intro hσ
      rw [parts_partition, Fintype.card_fin, ← sum_cycleType, hσ, hp_split]
  have hweight : p.weight = (r - m.sum)! * m.prod * ∏ n ∈ m.toFinset, (m.count n)! := by
    rw [Nat.Partition.weight_def]
    have hprod : p.parts.prod = m.prod := by
      rw [hp_split, Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one]
    have h1_notMem : 1 ∉ m.toFinset := by
      rw [Multiset.mem_toFinset]; intro h; have := hm_ge 1 h; omega
    have hcnt_ne1 : ∀ n, n ≠ 1 → p.parts.count n = m.count n := fun n hn ↦ by
      rw [hp_split, Multiset.count_add, Multiset.count_replicate, ite_eq_right hn.symm, add_zero]
    have hcnt1 : p.parts.count 1 = r - m.sum := by
      rw [hp_split, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero.2 (by intro h; have := hm_ge 1 h; omega), zero_add]
    by_cases h1 : 1 ∈ p.parts.toFinset
    · have htoFin : p.parts.toFinset = insert 1 m.toFinset := by
        ext n; simp only [Multiset.mem_toFinset, Finset.mem_insert]
        by_cases hn1 : n = 1
        · subst hn1; simp [Multiset.mem_toFinset.1 h1]
        · simp only [hn1, false_or, ← Multiset.count_pos, hcnt_ne1 n hn1]
      rw [hprod, htoFin, Finset.prod_insert h1_notMem, hcnt1]
      have hrest : ∏ n ∈ m.toFinset, (p.parts.count n)! = ∏ n ∈ m.toFinset, (m.count n)! :=
        Finset.prod_congr rfl fun n hn ↦ by
          rw [hcnt_ne1 n (by rintro rfl; exact h1_notMem hn)]
      rw [hrest]; ring
    · have hr0 : r - m.sum = 0 := by
        have hc0 : p.parts.count 1 = 0 :=
          Multiset.count_eq_zero.2 (Multiset.mem_toFinset.not.1 h1)
        omega
      have htoFin : p.parts.toFinset = m.toFinset := by
        ext n; simp only [Multiset.mem_toFinset]
        by_cases hn1 : n = 1
        · subst hn1; simp [Multiset.mem_toFinset.not.1 h1, Multiset.mem_toFinset.not.1 h1_notMem]
        · simp only [← Multiset.count_pos, hcnt_ne1 n hn1]
      rw [hprod, hr0, Nat.factorial_zero, one_mul, htoFin]
      congr 1; exact Finset.prod_congr rfl fun n hn ↦ by
        rw [hcnt_ne1 n (by rintro rfl; exact h1_notMem hn)]
  have hflt : Finset.univ.filter (fun σ : Perm (Fin r) ↦ σ.partition.parts = p.parts) =
      Finset.univ.filter (fun σ : Perm (Fin r) ↦ σ.cycleType = m) :=
    Finset.filter_congr fun σ _ ↦ hiff σ
  rw [hflt, hweight]
  have hcard := card_of_cycleType_mul_eq (Fin r) m
  rwa [Fintype.card_fin, ite_eq_left ⟨hm_sum, hm_ge⟩] at hcard

end ConjugacyAndBounds

end Equiv.Perm

namespace Nat.Partition

/-- Every partition weight `p.weight` is strictly positive. -/
theorem weight_pos {r : ℕ} (p : r.Partition) : 0 < p.weight := by
  rw [Nat.Partition.weight_def]
  exact Nat.mul_pos (Multiset.prod_pos fun a ha ↦ p.parts_pos ha)
    (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)

/-- Guarded divisibility: `p.weight ∣ r!` for every `p : r.Partition`. -/
theorem weight_dvd_factorial {r : ℕ} (p : r.Partition) : p.weight ∣ r ! :=
  ⟨#{σ : Equiv.Perm (Fin r) | σ.partition.parts = p.parts}, by
    rw [mul_comm, Equiv.Perm.card_filter_partition_eq_mul_weight]⟩

end Nat.Partition

namespace Equiv.Perm

section ConjugacyAndBounds

/-- Exact conjugacy-class size formula:
`#{σ : Perm (Fin r) | σ.partition.parts = p.parts} = r! / p.weight`. -/
theorem card_filter_partition_eq {r : ℕ} (p : r.Partition) :
    #{σ : Perm (Fin r) | σ.partition.parts = p.parts} = r ! / p.weight :=
  Nat.eq_div_of_mul_eq_left p.weight_pos.ne' (card_filter_partition_eq_mul_weight p)

/-- Non-identity support bound and quadratic `beta` bound on `Perm (Fin r)`:
if `σ ≠ 1` and `s = σ.support.card`, then `2 ≤ s` and
`2 * σ.partition.beta + 2 * s * r ≤ 2 * r ^ 2 + s ^ 2`. -/
theorem two_mul_beta_add_le_of_ne_one {r : ℕ} {σ : Perm (Fin r)} (hσ : σ ≠ 1) :
    2 ≤ σ.supportFinset.card ∧
      2 * σ.partition.beta + 2 * σ.supportFinset.card * r ≤
        2 * r ^ 2 + σ.supportFinset.card ^ 2 := by
  have hs_ge2 : 2 ≤ σ.supportFinset.card := two_le_card_supportFinset_of_ne_one hσ
  refine ⟨hs_ge2, ?_⟩
  let s := σ.supportFinset.card
  let f := r - s
  have hsr : s ≤ r := by simpa [s] using σ.supportFinset.card_le_univ
  have hrf : r = s + f := by omega
  let m := σ.cycleType
  have hm_sum : m.sum = s := sum_cycleType σ
  have hm_ge2 : ∀ a ∈ m, 2 ≤ a := fun a ha ↦ two_le_of_mem_cycleType ha
  have hp : σ.partition.parts = m + Multiset.replicate f 1 := by
    rw [parts_partition, Fintype.card_fin]
  have h2card : 2 * m.card ≤ s := by
    calc 2 * m.card = (m.map fun _ ↦ 2).sum := by simp [mul_comm]
      _ ≤ (m.map id).sum := Multiset.sum_map_le_sum_map _ _ hm_ge2
      _ = s := by rw [Multiset.map_id, hm_sum]
  have h2mm : 2 * (m.map fun a ↦ (m.map fun b ↦ Nat.gcd a b).sum).sum ≤ s ^ 2 := by
    have hs2 : s ^ 2 = (m.map fun a ↦ (m.map fun b ↦ a * b).sum).sum := by
      rw [← hm_sum, Nat.Partition.multiset_sq_sum]
    have hmul2 : 2 * (m.map fun a ↦ (m.map fun b ↦ Nat.gcd a b).sum).sum =
        (m.map fun a ↦ (m.map fun b ↦ 2 * Nat.gcd a b).sum).sum := by
      have h1 : ∀ x : Multiset ℕ, 2 * x.sum = (x.map (2 * ·)).sum := fun x ↦ by
        induction x using Multiset.induction_on with
        | empty => simp
        | cons c t ih => simp [mul_add, ih]
      rw [h1, Multiset.map_map]; congr 1; refine Multiset.map_congr rfl fun a _ ↦ ?_
      dsimp only [Function.comp_apply]; rw [h1, Multiset.map_map]; rfl
    rw [hmul2, hs2]
    refine Multiset.sum_map_le_sum_map _ _ fun a ha ↦ Multiset.sum_map_le_sum_map _ _ fun b hb ↦ ?_
    have ha_pos : 0 < a := lt_of_lt_of_le two_pos (hm_ge2 a ha)
    calc 2 * Nat.gcd a b ≤ 2 * a := Nat.mul_le_mul_left 2 (Nat.gcd_le_left b ha_pos)
      _ = a * 2 := mul_comm 2 a
      _ ≤ a * b := Nat.mul_le_mul_left a (hm_ge2 b hb)
  have hbeta : σ.partition.beta =
      (m.map fun a ↦ (m.map fun b ↦ Nat.gcd a b).sum).sum + 2 * f * m.card + f ^ 2 := by
    rw [Nat.Partition.beta_eq_sum, hp]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Nat.gcd_one_right, Nat.gcd_one_left, Multiset.sum_replicate, smul_eq_mul, mul_one,
      Multiset.map_const']
    have hmap_add : ∀ t : Multiset ℕ, (t.map fun a ↦ (m.map (Nat.gcd a)).sum + f).sum =
        (t.map fun a ↦ (m.map (Nat.gcd a)).sum).sum + t.card * f := fun t ↦ by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; ring
    rw [hmap_add m]
    ring
  have hfm : 4 * f * m.card ≤ 2 * f * s := by
    have := Nat.mul_le_mul_left (2 * f) h2card
    linarith
  have hcalc : 2 * σ.partition.beta + 2 * s * r ≤ 2 * r ^ 2 + s ^ 2 := by
    rw [hbeta, hrf]
    linarith
  exact hcalc

end ConjugacyAndBounds

end Equiv.Perm
