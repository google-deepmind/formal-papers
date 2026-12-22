module

public import TauCeti.KnotTheory.GaussCode.Unbased

/-!
# Linear-Order Cyclic Orbits and Chord-Pair Reduction of Perfect Matchings

This module develops the cyclic basepoint shift action on perfect matchings of a finite linear
order `Fin m` (in particular `Fin (2 * n)`), orbit decomposition and orbit–stabilizer counting,
chord-pair deletion (`forgetPair`), the bridge to `TauCeti.BasedOrientedGaussCode.rotateBasepoint`,
and the complete classification of the `15` perfect matchings of `Fin 6` (`n = 3`) into `5` cyclic
orbits.

## Main declarations

* `TauCeti.PerfectMatching.cyclicShift`, `cyclicShift_def`, `cyclicShift_val_apply`,
  `cyclicShiftEquiv`, `cyclicShift_iterate_self`, `cyclicShift_iterate_two_mul`: one-step
  Fox–Hatcher / basepoint shift on `PerfectMatching (Fin m)`, its equivalence, and periodicity.
* `TauCeti.PerfectMatching.cyclicShiftOrbit`, `mem_cyclicShiftOrbit_iff`,
  `self_mem_cyclicShiftOrbit`, `disjoint_or_eq_of_cyclicShiftOrbit`,
  `card_cyclicShiftOrbit_mul_stabilizer`, `card_cyclicShiftOrbit_dvd`: finite cyclic orbits,
  orbit partition, and orbit–stabilizer divisibility.
* `TauCeti.BasedOrientedGaussCode.partner_rotateBasepoint_eq_cyclicShift`,
  `partner_rotateBasepoint_pow_eq_cyclicShift_iterate`,
  `partner_mem_cyclicShiftOrbit_of_forgetBasepoint_eq`: compatibility with Gauss-code basepoint
  rotation.
* `TauCeti.PerfectMatching.complPairOrderIso`, `complPairOrderEmb`, `forgetPair`,
  `forgetPair_def`, `complPairOrderEmb_forgetPair_val`, `forgetPair_cyclicShift_last`,
  `forgetPair_cyclicShift_sub_one`: deleting a matched chord pair via the canonical order
  isomorphism onto the complement.
* `TauCeti.PerfectMatching.fin6TypeIRep`, `fin6TypeIIRep`, `fin6TypeIIIRep`, `fin6OmittedARep`,
  `fin6OmittedBRep`, `fin6_cyclicShiftOrbit_classification`, and explicit 6-step visit counts
  (`1`, `2`, `2`, `3`, `6`): complete classification of the `5` cyclic orbits on `Fin 6`
  (`6 + 3 + 1 + 2 + 3 = 15`).

## References

* Saki Kanou, Keiichi Sakai, *The Fox-Hatcher cycle and a Vassiliev invariant of order three*,
  arXiv:2203.15329 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace TauCeti

namespace PerfectMatching

section CyclicShift

variable {m n : ℕ}

/-- Cyclically shift a perfect matching on `Fin m` one step backward along the linear order,
sending `0 ↦ m - 1` and `k + 1 ↦ k`. On `Fin (2 * n)` this matches the partner transport of
`BasedOrientedGaussCode.rotateBasepoint`. -/
def cyclicShift (p : PerfectMatching (Fin m)) : PerfectMatching (Fin m) :=
  congr (finRotate m).symm p

/-- Definitional expansion of `TauCeti.PerfectMatching.cyclicShift`. -/
theorem cyclicShift_def (p : PerfectMatching (Fin m)) :
    p.cyclicShift = congr (finRotate m).symm p := by rfl

/-- Evaluation of the cyclically shifted matching at an index `i : Fin m`. -/
@[simp, grind =]
theorem cyclicShift_val_apply (p : PerfectMatching (Fin m)) (i : Fin m) :
    p.cyclicShift.val i = (finRotate m).symm (p.val (finRotate m i)) := by
  rw [cyclicShift_def, congr_val_apply, Equiv.symm_symm]

/-- Evaluation of the cyclically shifted matching at `i : Fin m` in modular arithmetic when
`m` is nonzero. -/
theorem cyclicShift_val_apply_of_neZero [NeZero m] (p : PerfectMatching (Fin m)) (i : Fin m) :
    p.cyclicShift.val i = p.val (i + 1) - 1 := by
  rw [cyclicShift_val_apply, finRotate_apply, finRotate_symm_apply]

/-- Characterization of pairings under `cyclicShift` when `m` is nonzero. -/
theorem cyclicShift_val_eq_iff [NeZero m] (p : PerfectMatching (Fin m)) (i j : Fin m) :
    p.cyclicShift.val i = j ↔ p.val (i + 1) = j + 1 := by
  rw [cyclicShift_val_apply_of_neZero, sub_eq_iff_eq_add]

/-- Evaluating `cyclicShift` at `i - 1` shifts the partner by `- 1`. -/
theorem cyclicShift_val_sub_one [NeZero m] (p : PerfectMatching (Fin m)) (i : Fin m) :
    p.cyclicShift.val (i - 1) = p.val i - 1 := by
  rw [cyclicShift_val_apply_of_neZero, sub_add_cancel]

/-- The cyclic shift as an equivalence (permutation) of `PerfectMatching (Fin m)`. -/
def cyclicShiftEquiv (m : ℕ) : Equiv.Perm (PerfectMatching (Fin m)) :=
  congr (finRotate m).symm

/-- Applying `cyclicShiftEquiv` computes `cyclicShift`. -/
@[simp]
theorem cyclicShiftEquiv_apply (p : PerfectMatching (Fin m)) :
    cyclicShiftEquiv m p = p.cyclicShift := by rfl

/-- Applying the inverse of `cyclicShiftEquiv` transports along forward `finRotate`. -/
@[simp]
theorem cyclicShiftEquiv_symm_apply (p : PerfectMatching (Fin m)) :
    (cyclicShiftEquiv m).symm p = congr (finRotate m) p := by
  rw [cyclicShiftEquiv, congr_symm, Equiv.symm_symm]

/-- `cyclicShift` is bijective on `PerfectMatching (Fin m)`. -/
theorem cyclicShift_bijective (m : ℕ) : Function.Bijective (cyclicShift (m := m)) :=
  (cyclicShiftEquiv m).bijective

/-- `cyclicShift` is injective on `PerfectMatching (Fin m)`. -/
theorem cyclicShift_injective (m : ℕ) : Function.Injective (cyclicShift (m := m)) :=
  (cyclicShiftEquiv m).injective

/-- `cyclicShift` is surjective on `PerfectMatching (Fin m)`. -/
theorem cyclicShift_surjective (m : ℕ) : Function.Surjective (cyclicShift (m := m)) :=
  (cyclicShiftEquiv m).surjective

/-- Iterating `cyclicShift` `k` times transports along the `k`-th power of `(finRotate m).symm`. -/
theorem cyclicShift_iterate_eq_congr (k : ℕ) (p : PerfectMatching (Fin m)) :
    (cyclicShift^[k]) p = congr ((finRotate m).symm ^ k) p := by
  induction k generalizing p with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, Equiv.Perm.one_def, congr_refl]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, cyclicShift_def, congr_trans]
    congr 1
    rw [pow_succ, Equiv.Perm.mul_def]

/-- Evaluation of the `k`-fold cyclic shift at an index `i : Fin m`. -/
@[simp, grind =]
theorem cyclicShift_iterate_val_apply (k : ℕ) (p : PerfectMatching (Fin m)) (i : Fin m) :
    ((cyclicShift^[k]) p).val i = ((finRotate m).symm ^ k) (p.val ((finRotate m ^ k) i)) := by
  rw [cyclicShift_iterate_eq_congr, congr_val_apply, ← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def,
    inv_pow, inv_inv]

private theorem finRotate_pow_eq_add_ofNat [NeZero m] (k : ℕ) (i : Fin m) :
    (finRotate m ^ k) i = i + Fin.ofNat m k := by
  induction k with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply, Fin.ofNat_zero, add_zero]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, add_assoc]
    congr 1
    apply Fin.ext
    simp [Fin.val_add, Fin.ofNat, Nat.add_mod]

private theorem finRotate_symm_pow_eq_sub_ofNat [NeZero m] (k : ℕ) (i : Fin m) :
    ((finRotate m).symm ^ k) i = i - Fin.ofNat m k := by
  induction k with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply, Fin.ofNat_zero, sub_zero]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_symm_apply, sub_sub]
    congr 1
    apply Fin.ext
    simp [Fin.val_add, Fin.ofNat, Nat.add_mod]

/-- Explicit modular-arithmetic evaluation of `(cyclicShift^[k]) p` when `m` is nonzero. -/
theorem cyclicShift_iterate_val_apply_of_neZero [NeZero m] (k : ℕ)
    (p : PerfectMatching (Fin m)) (i : Fin m) :
    ((cyclicShift^[k]) p).val i = p.val (i + Fin.ofNat m k) - Fin.ofNat m k := by
  rw [cyclicShift_iterate_val_apply, finRotate_pow_eq_add_ofNat,
    finRotate_symm_pow_eq_sub_ofNat]

private theorem finRotate_pow_self (m : ℕ) : finRotate m ^ m = 1 := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [Equiv.Perm.one_apply, Fin.coe_finRotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Shifting a perfect matching on `Fin m` by `m` steps returns the original matching. -/
@[simp]
theorem cyclicShift_iterate_self (p : PerfectMatching (Fin m)) :
    (cyclicShift^[m]) p = p := by
  rw [cyclicShift_iterate_eq_congr, ← Equiv.Perm.inv_def, inv_pow, finRotate_pow_self, inv_one,
    Equiv.Perm.one_def, congr_refl]

/-- Shifting a perfect matching on `Fin (2 * n)` by `2 * n` steps returns the original matching. -/
theorem cyclicShift_iterate_two_mul (p : PerfectMatching (Fin (2 * n))) :
    (cyclicShift^[2 * n]) p = p :=
  cyclicShift_iterate_self p

/-- `cyclicShiftEquiv m` has order dividing `m`. -/
theorem cyclicShiftEquiv_pow_self (m : ℕ) : cyclicShiftEquiv m ^ m = 1 := by
  apply Equiv.ext
  intro p
  have hiter : ∀ k : ℕ, (cyclicShiftEquiv m ^ k) p = (cyclicShift^[k]) p := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, cyclicShiftEquiv_apply,
        Function.iterate_succ_apply']
  rw [hiter, cyclicShift_iterate_self, Equiv.Perm.one_apply]

/-- Reducing the iteration count modulo `m` preserves `cyclicShift^[k] p`. -/
theorem cyclicShift_iterate_mod (k : ℕ) (p : PerfectMatching (Fin m)) :
    (cyclicShift^[k % m]) p = (cyclicShift^[k]) p := by
  have hdiv : (cyclicShift^[m * (k / m)]) p = p := by
    induction (k / m) with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, cyclicShift_iterate_self]
  calc
    (cyclicShift^[k % m]) p
      = (cyclicShift^[k % m]) ((cyclicShift^[m * (k / m)]) p) := by rw [hdiv]
    _ = (cyclicShift^[k % m + m * (k / m)]) p := (Function.iterate_add_apply _ _ _ _).symm
    _ = (cyclicShift^[k]) p := by rw [add_comm, Nat.div_add_mod]

end CyclicShift

section Orbit

variable {m : ℕ}

private theorem eq_of_fin_zero (p q : PerfectMatching (Fin 0)) : p = q :=
  Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i)

/-- The finite cyclic orbit of a perfect matching `p : PerfectMatching (Fin m)` under
`cyclicShift`, defined as `Finset.univ.image (fun k : Fin m ↦ (cyclicShift^[k.1]) p)` for
`m > 0` and `{p}` for `m = 0`. -/
def cyclicShiftOrbit (p : PerfectMatching (Fin m)) :
    Finset (PerfectMatching (Fin m)) :=
  if m = 0 then {p} else Finset.univ.image fun k : Fin m ↦ (cyclicShift^[k.val]) p

/-- Definitional expansion of `TauCeti.PerfectMatching.cyclicShiftOrbit`. -/
theorem cyclicShiftOrbit_def (p : PerfectMatching (Fin m)) :
    p.cyclicShiftOrbit =
      if m = 0 then {p} else Finset.univ.image fun k : Fin m ↦ (cyclicShift^[k.val]) p := by
  rfl

/-- For `m = 0`, the cyclic shift orbit is the singleton `{p}`. -/
@[simp]
theorem cyclicShiftOrbit_zero (p : PerfectMatching (Fin 0)) :
    p.cyclicShiftOrbit = {p} := by
  simp [cyclicShiftOrbit_def]

/-- For `m > 0`, the cyclic shift orbit is the image of `Fin m` under `cyclicShift^[k.1]`. -/
theorem cyclicShiftOrbit_of_pos (hm : 0 < m) (p : PerfectMatching (Fin m)) :
    p.cyclicShiftOrbit = Finset.univ.image fun k : Fin m ↦ (cyclicShift^[k.val]) p := by
  simp [cyclicShiftOrbit_def, hm.ne']

/-- Membership in `cyclicShiftOrbit p` holds iff `q` is an iterate `cyclicShift^[k] p`. -/
theorem mem_cyclicShiftOrbit_iff (p q : PerfectMatching (Fin m)) :
    q ∈ p.cyclicShiftOrbit ↔ ∃ k : ℕ, (cyclicShift^[k]) p = q := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [cyclicShiftOrbit_zero, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, rfl⟩
    · rintro ⟨k, rfl⟩
      exact eq_of_fin_zero _ _
  · rw [cyclicShiftOrbit_of_pos hm, Finset.mem_image]
    constructor
    · rintro ⟨k, -, rfl⟩
      exact ⟨k.val, rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨⟨k % m, Nat.mod_lt k hm⟩, Finset.mem_univ _, ?_⟩
      exact cyclicShift_iterate_mod k p

/-- For `m > 0`, membership in `cyclicShiftOrbit p` is witnessed by `k : Fin m`. -/
theorem mem_cyclicShiftOrbit_iff_fin (hm : 0 < m) (p q : PerfectMatching (Fin m)) :
    q ∈ p.cyclicShiftOrbit ↔ ∃ k : Fin m, (cyclicShift^[k.val]) p = q := by
  rw [cyclicShiftOrbit_of_pos hm]
  simp

/-- Every perfect matching belongs to its own cyclic shift orbit. -/
@[simp]
theorem self_mem_cyclicShiftOrbit (p : PerfectMatching (Fin m)) :
    p ∈ p.cyclicShiftOrbit :=
  (mem_cyclicShiftOrbit_iff p p).mpr ⟨0, rfl⟩

/-- Every cyclic shift orbit is nonempty. -/
theorem cyclicShiftOrbit_nonempty (p : PerfectMatching (Fin m)) :
    p.cyclicShiftOrbit.Nonempty :=
  ⟨p, p.self_mem_cyclicShiftOrbit⟩

/-- Applying `cyclicShift` preserves membership in a cyclic shift orbit. -/
theorem cyclicShift_mem_cyclicShiftOrbit_iff (p q : PerfectMatching (Fin m)) :
    q.cyclicShift ∈ p.cyclicShiftOrbit ↔ q ∈ p.cyclicShiftOrbit := by
  rw [mem_cyclicShiftOrbit_iff, mem_cyclicShiftOrbit_iff]
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, eq_of_fin_zero _ _⟩
    · refine ⟨k + m - 1, ?_⟩
      have h1 : k + m - 1 + 1 = k + m := by omega
      apply cyclicShift_injective m
      rw [← Function.iterate_succ_apply' cyclicShift (k + m - 1) p, Nat.succ_eq_add_one, h1,
        Function.iterate_add_apply, cyclicShift_iterate_self, hk]
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩

/-- Shifting a matching does not change its cyclic shift orbit. -/
@[simp]
theorem cyclicShiftOrbit_cyclicShift (p : PerfectMatching (Fin m)) :
    p.cyclicShift.cyclicShiftOrbit = p.cyclicShiftOrbit := by
  ext q
  rw [mem_cyclicShiftOrbit_iff, mem_cyclicShiftOrbit_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, Function.iterate_succ_apply _ _ _⟩
  · rintro ⟨k, rfl⟩
    rcases k with _ | k
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨0, eq_of_fin_zero _ _⟩
      · refine ⟨m - 1, ?_⟩
        rw [Function.iterate_zero_apply, ← Function.iterate_succ_apply cyclicShift (m - 1) p,
          Nat.succ_eq_add_one, Nat.sub_add_cancel hm, cyclicShift_iterate_self]
    · exact ⟨k, (Function.iterate_succ_apply _ _ _).symm⟩

/-- Orbit membership is symmetric. -/
theorem mem_cyclicShiftOrbit_comm {p q : PerfectMatching (Fin m)} :
    q ∈ p.cyclicShiftOrbit ↔ p ∈ q.cyclicShiftOrbit := by
  suffices h : ∀ {a b : PerfectMatching (Fin m)},
      b ∈ a.cyclicShiftOrbit → a ∈ b.cyclicShiftOrbit from ⟨h, h⟩
  intro a b hab
  rw [mem_cyclicShiftOrbit_iff] at hab ⊢
  obtain ⟨k, rfl⟩ := hab
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, eq_of_fin_zero _ _⟩
  · refine ⟨m - k % m, ?_⟩
    rw [← cyclicShift_iterate_mod k a, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.mod_lt k hm).le, cyclicShift_iterate_self]

/-- Any member of `p.cyclicShiftOrbit` generates the exact same orbit. -/
theorem cyclicShiftOrbit_eq_of_mem {p q : PerfectMatching (Fin m)}
    (hq : q ∈ p.cyclicShiftOrbit) : q.cyclicShiftOrbit = p.cyclicShiftOrbit := by
  ext r
  rw [mem_cyclicShiftOrbit_iff, mem_cyclicShiftOrbit_iff]
  rw [mem_cyclicShiftOrbit_iff] at hq
  obtain ⟨k, rfl⟩ := hq
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s + k, Function.iterate_add_apply cyclicShift s k p⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := (mem_cyclicShiftOrbit_iff ((cyclicShift^[k]) p) p).mp
      (mem_cyclicShiftOrbit_comm.mp ((mem_cyclicShiftOrbit_iff p _).mpr ⟨k, rfl⟩))
    refine ⟨s + t, ?_⟩
    rw [Function.iterate_add_apply, ht]

/-- Two cyclic shift orbits are either disjoint or identical. -/
theorem disjoint_or_eq_of_cyclicShiftOrbit (p q : PerfectMatching (Fin m)) :
    Disjoint p.cyclicShiftOrbit q.cyclicShiftOrbit ∨ p.cyclicShiftOrbit = q.cyclicShiftOrbit := by
  by_cases h : Disjoint p.cyclicShiftOrbit q.cyclicShiftOrbit
  · exact Or.inl h
  · right
    rw [Finset.not_disjoint_iff] at h
    obtain ⟨r, hrp, hrq⟩ := h
    rw [← cyclicShiftOrbit_eq_of_mem hrp, ← cyclicShiftOrbit_eq_of_mem hrq]

/-- Cardinality of a cyclic shift orbit is at most `m` when `m > 0`. -/
theorem card_cyclicShiftOrbit_le (hm : 0 < m) (p : PerfectMatching (Fin m)) :
    p.cyclicShiftOrbit.card ≤ m := by
  rw [cyclicShiftOrbit_of_pos hm]
  exact (Finset.card_image_le).trans (by simp)

private theorem cyclicShift_iterate_fin_add (hm : 0 < m) (a b : Fin m)
    (p : PerfectMatching (Fin m)) :
    (cyclicShift^[(a + b : Fin m).val]) p =
      (cyclicShift^[a.val]) ((cyclicShift^[b.val]) p) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [Fin.val_add, cyclicShift_iterate_mod, Function.iterate_add_apply]

/-- Orbit–stabilizer identity for cyclic shifts when `m > 0`: the orbit size times the number
of `k : Fin m` fixing `p` equals `m`. -/
theorem card_cyclicShiftOrbit_mul_stabilizer (hm : 0 < m) (p : PerfectMatching (Fin m)) :
    p.cyclicShiftOrbit.card *
        (Finset.univ.filter fun k : Fin m ↦ (cyclicShift^[k.val]) p = p).card =
      m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hmaps : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      (cyclicShift^[k.val]) p ∈ p.cyclicShiftOrbit :=
    fun k _ ↦ (mem_cyclicShiftOrbit_iff_fin hm p _).mpr ⟨k, rfl⟩
  have hfiber : ∀ q ∈ p.cyclicShiftOrbit,
      (Finset.univ.filter fun k : Fin m ↦ (cyclicShift^[k.val]) p = q).card =
        (Finset.univ.filter fun k : Fin m ↦ (cyclicShift^[k.val]) p = p).card := by
    intro q hq
    obtain ⟨k₀, hk₀⟩ := (mem_cyclicShiftOrbit_iff_fin hm p q).mp hq
    refine Finset.card_bij (fun k _ ↦ k - k₀) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      apply (cyclicShift_injective m).iterate k₀.val
      rw [← cyclicShift_iterate_fin_add hm k₀ (k - k₀), add_sub_cancel, hk, hk₀]
    · intro a _ b _ hab
      exact sub_left_inj.mp hab
    · intro k hk
      refine ⟨k + k₀, ?_, add_sub_cancel_right k k₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [cyclicShift_iterate_fin_add hm k k₀, ← hk₀, ← cyclicShift_iterate_fin_add hm k k₀,
        add_comm k k₀, cyclicShift_iterate_fin_add hm k₀ k, hk, hk₀]
  calc
    p.cyclicShiftOrbit.card *
        (Finset.univ.filter fun k : Fin m ↦ (cyclicShift^[k.val]) p = p).card
      = ∑ q ∈ p.cyclicShiftOrbit,
          (Finset.univ.filter fun k : Fin m ↦ (cyclicShift^[k.val]) p = q).card :=
          (Finset.sum_const_nat hfiber).symm
    _ = (Finset.univ : Finset (Fin m)).card :=
          (Finset.card_eq_sum_card_fiberwise hmaps).symm
    _ = m := by simp

/-- The cardinality of every cyclic shift orbit divides `m` (in particular `2 * n` on
`Fin (2 * n)`). -/
theorem card_cyclicShiftOrbit_dvd (p : PerfectMatching (Fin m)) :
    p.cyclicShiftOrbit.card ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact ⟨_, (card_cyclicShiftOrbit_mul_stabilizer hm p).symm⟩

end Orbit

end PerfectMatching

namespace BasedOrientedGaussCode

variable {n : ℕ}

/-- Forward basepoint rotation on a based oriented Gauss code shifts its underlying partner
matching by `PerfectMatching.cyclicShift`. -/
theorem partner_rotateBasepoint_eq_cyclicShift (D : BasedOrientedGaussCode n) :
    (rotateBasepoint n D).partner = D.partner.cyclicShift := by
  rw [partner_rotateBasepoint, PerfectMatching.cyclicShift_def]

/-- Iterated forward basepoint rotation shifts the underlying partner matching by the same power
of `PerfectMatching.cyclicShift`. -/
@[simp]
theorem partner_rotateBasepoint_pow_eq_cyclicShift_iterate (k : ℕ)
    (D : BasedOrientedGaussCode n) :
    ((rotateBasepoint n ^ k) D).partner = (PerfectMatching.cyclicShift^[k]) D.partner := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, partner_rotateBasepoint_eq_cyclicShift, ih,
      Function.iterate_succ_apply']

/-- Two based oriented Gauss codes representing the same unbased oriented Gauss code have partner
matchings in the same `cyclicShiftOrbit`. -/
theorem partner_mem_cyclicShiftOrbit_of_forgetBasepoint_eq {D E : BasedOrientedGaussCode n}
    (h : D.forgetBasepoint = E.forgetBasepoint) :
    D.partner ∈ E.partner.cyclicShiftOrbit := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : D.partner = E.partner := Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i)
    rw [heq]
    exact E.partner.self_mem_cyclicShiftOrbit
  · obtain ⟨k, hk⟩ := forgetBasepoint_eq_iff.mp h
    have hpow : rotateBasepoint n ^ (2 * n) = 1 := by
      apply Equiv.ext
      intro C
      apply BasedOrientedGaussCode.ext
      · funext i
        rw [visit_rotateBasepoint_pow, Equiv.Perm.one_apply]
        congr 1
        apply Fin.ext
        rw [Fin.coe_finRotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      · funext i
        rw [over_rotateBasepoint_pow, Equiv.Perm.one_apply]
        congr 1
        apply Fin.ext
        rw [Fin.coe_finRotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      · rw [sign_rotateBasepoint_pow, Equiv.Perm.one_apply]
    let r : ℕ := (k % (2 * n : ℤ)).toNat
    have hr : (r : ℤ) = k % (2 * n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))
    let q : ℤ := k / (2 * n : ℤ)
    have hdecomp : k = (2 * n : ℤ) * q + (r : ℤ) := by
      rw [hr]
      exact (Int.mul_ediv_add_emod k (2 * n : ℤ)).symm
    have hpow_z : rotateBasepoint n ^ (2 * n : ℤ) = 1 := by
      exact_mod_cast hpow
    have hrot : (rotateBasepoint n ^ r) D = E := by
      rw [← hk, ← zpow_natCast]
      conv_rhs => rw [hdecomp, zpow_add, zpow_mul, hpow_z, one_zpow, one_mul]
    rw [PerfectMatching.mem_cyclicShiftOrbit_comm, PerfectMatching.mem_cyclicShiftOrbit_iff]
    refine ⟨r, ?_⟩
    rw [← partner_rotateBasepoint_pow_eq_cyclicShift_iterate, hrot]

end BasedOrientedGaussCode

namespace PerfectMatching

section ForgetPair

variable {n : ℕ}

private theorem card_compl_pair (p : PerfectMatching (Fin (2 * (n + 1))))
    (a : Fin (2 * (n + 1))) :
    ({a, p.val a}ᶜ : Finset (Fin (2 * (n + 1)))).card = 2 * n := by
  have hne : a ≠ p.val a := (p.apply_ne a).symm
  rw [Finset.card_compl, Finset.card_pair hne, Fintype.card_fin]
  omega

/-- Canonical order isomorphism from `Fin (2 * n)` onto the complement of the matched pair
`{a, p.val a}` in `Fin (2 * (n + 1))`. -/
def complPairOrderIso (p : PerfectMatching (Fin (2 * (n + 1)))) (a : Fin (2 * (n + 1))) :
    Fin (2 * n) ≃o ({a, p.val a}ᶜ : Finset (Fin (2 * (n + 1)))) :=
  ({a, p.val a}ᶜ : Finset (Fin (2 * (n + 1)))).orderIsoOfFin (card_compl_pair p a)

/-- Canonical order embedding of `Fin (2 * n)` into `Fin (2 * (n + 1))` enumerating the
complement of `{a, p.val a}` in increasing order. -/
def complPairOrderEmb (p : PerfectMatching (Fin (2 * (n + 1)))) (a : Fin (2 * (n + 1))) :
    Fin (2 * n) ↪o Fin (2 * (n + 1)) :=
  ({a, p.val a}ᶜ : Finset (Fin (2 * (n + 1)))).orderEmbOfFin (card_compl_pair p a)

@[simp]
theorem coe_complPairOrderIso (p : PerfectMatching (Fin (2 * (n + 1))))
    (a : Fin (2 * (n + 1))) (i : Fin (2 * n)) :
    (p.complPairOrderIso a i : Fin (2 * (n + 1))) = p.complPairOrderEmb a i := by
  exact Finset.coe_orderIsoOfFin_apply _ _ i

@[simp]
theorem complPairOrderEmb_ne_self (p : PerfectMatching (Fin (2 * (n + 1))))
    (a : Fin (2 * (n + 1))) (i : Fin (2 * n)) :
    p.complPairOrderEmb a i ≠ a := by
  have hmem := (p.complPairOrderIso a i).property
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
  exact hmem.1

@[simp]
theorem complPairOrderEmb_ne_partner (p : PerfectMatching (Fin (2 * (n + 1))))
    (a : Fin (2 * (n + 1))) (i : Fin (2 * n)) :
    p.complPairOrderEmb a i ≠ p.val a := by
  have hmem := (p.complPairOrderIso a i).property
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
  exact hmem.2

private def complSubtypeEquiv (p : PerfectMatching (Fin (2 * (n + 1))))
    (a : Fin (2 * (n + 1))) :
    {x : Fin (2 * (n + 1)) // x ∈ ({a, p.val a}ᶜ : Finset (Fin (2 * (n + 1))))} ≃
      {x : Fin (2 * (n + 1)) // x ≠ a ∧ x ≠ p.val a} :=
  Equiv.subtypeEquivRight fun _ ↦ by
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]

/-- Delete the matched chord pair `{a, p.val a}` from `p : PerfectMatching (Fin (2 * (n + 1)))`,
transporting the restricted matching on `{a, p.val a}ᶜ` back to `Fin (2 * n)` along the canonical
order isomorphism `complPairOrderIso p a`. -/
def forgetPair (p : PerfectMatching (Fin (2 * (n + 1)))) (a : Fin (2 * (n + 1))) :
    PerfectMatching (Fin (2 * n)) :=
  congr ((p.complPairOrderIso a).toEquiv.trans (complSubtypeEquiv p a)).symm
    (p.restrict (rfl : p.val a = p.val a))

/-- Definitional expansion of `TauCeti.PerfectMatching.forgetPair`. -/
theorem forgetPair_def (p : PerfectMatching (Fin (2 * (n + 1)))) (a : Fin (2 * (n + 1))) :
    p.forgetPair a =
      congr ((p.complPairOrderIso a).toEquiv.trans
        (Equiv.subtypeEquivRight fun x ↦ by
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or])).symm
        (p.restrict (rfl : p.val a = p.val a)) := by
  rfl

/-- Evaluation invariance: the canonical complement embedding commutes with passing from
`p.forgetPair a` to `p`. -/
@[simp, grind =]
theorem complPairOrderEmb_forgetPair_val (p : PerfectMatching (Fin (2 * (n + 1))))
    (a : Fin (2 * (n + 1))) (i : Fin (2 * n)) :
    p.complPairOrderEmb a ((p.forgetPair a).val i) = p.val (p.complPairOrderEmb a i) := by
  let e : Fin (2 * n) ≃ {x : Fin (2 * (n + 1)) // x ≠ a ∧ x ≠ p.val a} :=
    (p.complPairOrderIso a).toEquiv.trans (complSubtypeEquiv p a)
  have hval : p.forgetPair a = congr e.symm (p.restrict (rfl : p.val a = p.val a)) := rfl
  have he (k : Fin (2 * n)) : (e k : Fin (2 * (n + 1))) = p.complPairOrderEmb a k := by
    simp [e, complSubtypeEquiv, coe_complPairOrderIso]
  rw [← he ((p.forgetPair a).val i), hval, congr_val_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, restrict_apply_coe, he]

/-- Characterization of pairings in `p.forgetPair a` via `complPairOrderEmb`. -/
theorem forgetPair_val_eq_iff (p : PerfectMatching (Fin (2 * (n + 1))))
    (a : Fin (2 * (n + 1))) (i j : Fin (2 * n)) :
    (p.forgetPair a).val i = j ↔
      p.val (p.complPairOrderEmb a i) = p.complPairOrderEmb a j := by
  rw [← complPairOrderEmb_forgetPair_val, (p.complPairOrderEmb a).injective.eq_iff]

/-- Order-preservation invariance of `forgetPair` under `complPairOrderEmb`. -/
theorem forgetPair_val_lt_iff (p : PerfectMatching (Fin (2 * (n + 1))))
    (a : Fin (2 * (n + 1))) (i j : Fin (2 * n)) :
    (p.forgetPair a).val i < (p.forgetPair a).val j ↔
      p.val (p.complPairOrderEmb a i) < p.val (p.complPairOrderEmb a j) := by
  rw [← complPairOrderEmb_forgetPair_val, ← complPairOrderEmb_forgetPair_val,
    (p.complPairOrderEmb a).lt_iff_lt]

private theorem complPairOrderEmb_eq_of_range_eq {p : PerfectMatching (Fin (2 * (n + 1)))}
    {a : Fin (2 * (n + 1))} {g : Fin (2 * n) → Fin (2 * (n + 1))}
    (hg : StrictMono g)
    (hrange : Set.range (p.complPairOrderEmb a) = Set.range g) :
    (p.complPairOrderEmb a : Fin (2 * n) → Fin (2 * (n + 1))) = g :=
  ((p.complPairOrderEmb a).strictMono.range_inj_of_wellFoundedLT hg).mp hrange

/-- Deleting the chord at `p.val a` produces the exact same matching as deleting at `a`. -/
@[simp]
theorem forgetPair_partner (p : PerfectMatching (Fin (2 * (n + 1))))
    (a : Fin (2 * (n + 1))) :
    p.forgetPair (p.val a) = p.forgetPair a := by
  have hcompl : ({p.val a, p.val (p.val a)}ᶜ : Finset (Fin (2 * (n + 1)))) =
      ({a, p.val a}ᶜ : Finset (Fin (2 * (n + 1)))) := by
    rw [p.apply_apply, Finset.pair_comm]
  have hemb : (p.complPairOrderEmb (p.val a) : Fin (2 * n) → Fin (2 * (n + 1))) =
      p.complPairOrderEmb a := by
    apply complPairOrderEmb_eq_of_range_eq (p.complPairOrderEmb a).strictMono
    simp only [complPairOrderEmb, Finset.range_orderEmbOfFin, hcompl]
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  apply (p.complPairOrderEmb a).injective
  have hi := p.complPairOrderEmb_forgetPair_val (p.val a) i
  rw [hemb] at hi
  rw [hi, complPairOrderEmb_forgetPair_val]

private theorem finRotate_symm_lt_of_ne_zero {m : ℕ} [NeZero m] {x y : Fin m}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x < y) :
    (finRotate m).symm x < (finRotate m).symm y := by
  rw [finRotate_symm_apply, finRotate_symm_apply, Fin.lt_def,
    Fin.val_sub_one_of_ne_zero hx, Fin.val_sub_one_of_ne_zero hy]
  rw [Fin.lt_def] at hxy
  have hx0 : 0 < x.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hx)
  omega

/-- Deleting the pair containing `Fin.last (2 * n + 1)` after one `cyclicShift` yields the
exact same matching as deleting the pair containing `0` before shifting. -/
theorem forgetPair_cyclicShift_last (p : PerfectMatching (Fin (2 * (n + 1)))) :
    p.cyclicShift.forgetPair (Fin.last (2 * n + 1)) = p.forgetPair 0 := by
  let rotSymm : Equiv.Perm (Fin (2 * (n + 1))) := (finRotate (2 * (n + 1))).symm
  let g : Fin (2 * n) → Fin (2 * (n + 1)) := fun i ↦ rotSymm (p.complPairOrderEmb 0 i)
  have hg_mono : StrictMono g := by
    intro i j hij
    exact finRotate_symm_lt_of_ne_zero (p.complPairOrderEmb_ne_self 0 i)
      (p.complPairOrderEmb_ne_self 0 j) ((p.complPairOrderEmb 0).lt_iff_lt.mpr hij)
  have hlast_eq : Fin.last (2 * n + 1) = rotSymm 0 := by
    dsimp [rotSymm]
    rw [finRotate_symm_apply]
    exact Fin.ext (by simp)
  have hp_last : p.cyclicShift.val (Fin.last (2 * n + 1)) = rotSymm (p.val 0) := by
    rw [hlast_eq, cyclicShift_val_apply]
    simp [rotSymm]
  have hrange : Set.range (p.cyclicShift.complPairOrderEmb (Fin.last (2 * n + 1))) =
      Set.range g := by
    ext y
    simp only [complPairOrderEmb, Finset.range_orderEmbOfFin, Finset.coe_compl, Set.mem_compl_iff,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range, g]
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := rotSymm.surjective y
      have hx0 : x ≠ 0 := fun h ↦ hy (Or.inl (by rw [h, hlast_eq]))
      have hxp : x ≠ p.val 0 := fun h ↦ hy (Or.inr (by rw [h, hp_last]))
      have hxmem : x ∈ ({0, p.val 0}ᶜ : Finset (Fin (2 * (n + 1)))) := by
        simp [Finset.mem_compl, Finset.mem_singleton, hx0, hxp]
      let j := (p.complPairOrderIso 0).symm ⟨x, hxmem⟩
      refine ⟨j, ?_⟩
      have hj : p.complPairOrderEmb 0 j = x := by
        rw [← coe_complPairOrderIso]
        simp [j]
      exact congrArg rotSymm hj
    · rintro ⟨i, rfl⟩
      rintro (h1 | h2)
      · rw [hlast_eq] at h1
        exact p.complPairOrderEmb_ne_self 0 i (rotSymm.injective h1)
      · rw [hp_last] at h2
        exact p.complPairOrderEmb_ne_partner 0 i (rotSymm.injective h2)
  have hemb := complPairOrderEmb_eq_of_range_eq hg_mono hrange
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  apply (p.cyclicShift.complPairOrderEmb (Fin.last (2 * n + 1))).injective
  rw [complPairOrderEmb_forgetPair_val, hemb]
  dsimp [g, rotSymm]
  rw [cyclicShift_val_apply, Equiv.apply_symm_apply, ← complPairOrderEmb_forgetPair_val]

/-- Deleting a pair that avoids `0` commutes with `cyclicShift` (shifting the deleted endpoint from
`a` to `a - 1`). -/
theorem forgetPair_cyclicShift_sub_one (p : PerfectMatching (Fin (2 * (n + 1))))
    {a : Fin (2 * (n + 1))} (ha : a ≠ 0) (hpa : p.val a ≠ 0) :
    p.cyclicShift.forgetPair (a - 1) = (p.forgetPair a).cyclicShift := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact eq_of_fin_zero _ _
  · have : NeZero (2 * n) := ⟨by omega⟩
    let rotSymm : Equiv.Perm (Fin (2 * (n + 1))) := (finRotate (2 * (n + 1))).symm
    let rot : Equiv.Perm (Fin (2 * n)) := finRotate (2 * n)
    let g : Fin (2 * n) → Fin (2 * (n + 1)) := fun i ↦ rotSymm (p.complPairOrderEmb a (rot i))
    have h0mem : (0 : Fin (2 * (n + 1))) ∈ ({a, p.val a}ᶜ : Finset (Fin (2 * (n + 1)))) := by
      simp [Finset.mem_compl, Finset.mem_singleton, ha.symm, hpa.symm]
    have hemb0 : p.complPairOrderEmb a 0 = 0 := by
      have h0eq : (⟨0, Nat.pos_of_ne_zero (NeZero.ne (2 * n))⟩ : Fin (2 * n)) = 0 := rfl
      rw [← h0eq, complPairOrderEmb, Finset.orderEmbOfFin_zero]
      exact le_antisymm (Finset.min'_le _ _ h0mem) (Fin.zero_le _)
    have hemb_ne_zero : ∀ k : Fin (2 * n), k ≠ 0 → p.complPairOrderEmb a k ≠ 0 := by
      intro k hk hzero
      apply hk
      apply (p.complPairOrderEmb a).injective
      rw [hzero, hemb0]
    have hrot_eq_zero_of_val {k : Fin (2 * n)} (hk : (k : ℕ) + 1 = 2 * n) : rot k = 0 := by
      apply Fin.ext
      rw [Fin.coe_finRotate_eq_ite]
      split_ifs
      rfl
    have hrot_ne_zero_of_val {k : Fin (2 * n)} (hk : (k : ℕ) + 1 ≠ 2 * n) : rot k ≠ 0 := by
      intro h0
      have hval : (rot k : ℕ) = 0 := by rw [h0]; rfl
      rw [Fin.coe_finRotate_eq_ite] at hval
      split_ifs at hval; omega
    have hg_mono : StrictMono g := by
      intro i j hij
      dsimp [g]
      by_cases hj : (j : ℕ) + 1 = 2 * n
      · have hrotj : rot j = 0 := hrot_eq_zero_of_val hj
        have hi_lt : (i : ℕ) + 1 < 2 * n := by
          rw [Fin.lt_def] at hij
          omega
        have hroti_ne0 : rot i ≠ 0 := hrot_ne_zero_of_val hi_lt.ne
        have hval_ne0 : p.complPairOrderEmb a (rot i) ≠ 0 := hemb_ne_zero (rot i) hroti_ne0
        have hrotSymm_j : rotSymm (p.complPairOrderEmb a (rot j)) = Fin.last (2 * n + 1) := by
          rw [hrotj, hemb0]
          dsimp [rotSymm]
          rw [finRotate_symm_apply]
          exact Fin.ext (by simp)
        rw [hrotSymm_j]
        have hlt_last : rotSymm (p.complPairOrderEmb a (rot i)) ≠ Fin.last (2 * n + 1) := by
          intro h
          apply hval_ne0
          apply rotSymm.injective
          rw [h]
          dsimp [rotSymm]
          rw [finRotate_symm_apply]
          exact Fin.ext (by simp)
        exact lt_of_le_of_ne (Fin.le_last _) hlt_last
      · have hi_ne : (i : ℕ) + 1 ≠ 2 * n := by
          rw [Fin.lt_def] at hij
          have hj_lt := j.isLt
          omega
        have hroti_ne0 : rot i ≠ 0 := hrot_ne_zero_of_val hi_ne
        have hrotj_ne0 : rot j ≠ 0 := hrot_ne_zero_of_val hj
        have hrot_lt : rot i < rot j := by
          rw [Fin.lt_def, Fin.coe_finRotate_eq_ite, Fin.coe_finRotate_eq_ite]
          rw [Fin.lt_def] at hij
          split_ifs <;> omega
        exact finRotate_symm_lt_of_ne_zero (hemb_ne_zero _ hroti_ne0)
          (hemb_ne_zero _ hrotj_ne0) ((p.complPairOrderEmb a).lt_iff_lt.mpr hrot_lt)
    have hrange : Set.range (p.cyclicShift.complPairOrderEmb (a - 1)) = Set.range g := by
      ext y
      simp only [complPairOrderEmb, Finset.range_orderEmbOfFin, Finset.coe_compl, Set.mem_compl_iff,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_range, g]
      have ha_eq : a - 1 = rotSymm a := by simp [rotSymm]
      have hpa_eq : p.cyclicShift.val (a - 1) = rotSymm (p.val a) := by
        rw [cyclicShift_val_sub_one]
        simp [rotSymm]
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := rotSymm.surjective y
        have hxa : x ≠ a := fun h ↦ hy (Or.inl (by rw [h, ha_eq]))
        have hxpa : x ≠ p.val a := fun h ↦ hy (Or.inr (by rw [h, hpa_eq]))
        have hxmem : x ∈ ({a, p.val a}ᶜ : Finset (Fin (2 * (n + 1)))) := by
          simp [Finset.mem_compl, Finset.mem_singleton, hxa, hxpa]
        let j := (p.complPairOrderIso a).symm ⟨x, hxmem⟩
        refine ⟨rot.symm j, ?_⟩
        rw [Equiv.apply_symm_apply]
        have hj : p.complPairOrderEmb a j = x := by
          rw [← coe_complPairOrderIso]
          simp [j]
        exact congrArg rotSymm hj
      · rintro ⟨i, rfl⟩
        rintro (h1 | h2)
        · rw [ha_eq] at h1
          exact p.complPairOrderEmb_ne_self a (rot i) (rotSymm.injective h1)
        · rw [hpa_eq] at h2
          exact p.complPairOrderEmb_ne_partner a (rot i) (rotSymm.injective h2)
    have hemb := complPairOrderEmb_eq_of_range_eq hg_mono hrange
    refine Subtype.ext (Equiv.ext fun i ↦ ?_)
    apply (p.cyclicShift.complPairOrderEmb (a - 1)).injective
    rw [complPairOrderEmb_forgetPair_val, hemb]
    have hlhs : p.cyclicShift.val (g i) = rotSymm (p.val (p.complPairOrderEmb a (rot i))) := by
      dsimp [g, rotSymm]
      rw [cyclicShift_val_apply, Equiv.apply_symm_apply]
    have hrot_eq : (p.forgetPair a).val (rot i) = rot ((p.forgetPair a).cyclicShift.val i) := by
      have hshift := cyclicShift_val_apply (p.forgetPair a) i
      exact (by simp [rot, hshift] : rot ((p.forgetPair a).cyclicShift.val i) =
        (p.forgetPair a).val (rot i)).symm
    rw [hlhs, ← complPairOrderEmb_forgetPair_val, hrot_eq]

end ForgetPair

section Fin6Classification

/-- Type I orbit representative `{0,4},{1,2},{3,5}` in `PerfectMatching (Fin 6)`
(orbit size `6`). -/
def fin6TypeIRep : PerfectMatching (Fin 6) :=
  PerfectMatching.mk (Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 3 5) (by decide) (by decide)

/-- Type II orbit representative `{0,2},{1,4},{3,5}` in `PerfectMatching (Fin 6)`
(orbit size `3`). -/
def fin6TypeIIRep : PerfectMatching (Fin 6) :=
  PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 3 5) (by decide) (by decide)

/-- Type III orbit representative `{0,3},{1,4},{2,5}` in `PerfectMatching (Fin 6)`
(orbit size `1`). -/
def fin6TypeIIIRep : PerfectMatching (Fin 6) :=
  PerfectMatching.mk (Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5) (by decide) (by decide)

/-- Omitted orbit A representative `{0,1},{2,3},{4,5}` in `PerfectMatching (Fin 6)`
(orbit size `2`). -/
def fin6OmittedARep : PerfectMatching (Fin 6) :=
  PerfectMatching.mk (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5) (by decide) (by decide)

/-- Omitted orbit B representative `{0,5},{1,4},{2,3}` in `PerfectMatching (Fin 6)`
(orbit size `3`). -/
def fin6OmittedBRep : PerfectMatching (Fin 6) :=
  PerfectMatching.mk (Equiv.swap 0 5 * Equiv.swap 1 4 * Equiv.swap 2 3) (by decide) (by decide)

/-- Underlying permutation of `fin6TypeIRep`. -/
@[simp]
theorem fin6TypeIRep_val :
    fin6TypeIRep.val = Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 3 5 := by
  simp [fin6TypeIRep]

/-- Underlying permutation of `fin6TypeIIRep`. -/
@[simp]
theorem fin6TypeIIRep_val :
    fin6TypeIIRep.val = Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 3 5 := by
  simp [fin6TypeIIRep]

/-- Underlying permutation of `fin6TypeIIIRep`. -/
@[simp]
theorem fin6TypeIIIRep_val :
    fin6TypeIIIRep.val = Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5 := by
  simp [fin6TypeIIIRep]

/-- Underlying permutation of `fin6OmittedARep`. -/
@[simp]
theorem fin6OmittedARep_val :
    fin6OmittedARep.val = Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 := by
  simp [fin6OmittedARep]

/-- Underlying permutation of `fin6OmittedBRep`. -/
@[simp]
theorem fin6OmittedBRep_val :
    fin6OmittedBRep.val = Equiv.swap 0 5 * Equiv.swap 1 4 * Equiv.swap 2 3 := by
  simp [fin6OmittedBRep]

private theorem fin6_ofNat_eq (k : Fin 6) : Fin.ofNat 6 k.val = k := by
  ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt k.isLt]

private theorem fin6_cyclicShift_iterate_eq_iff (p q : PerfectMatching (Fin 6)) (k : Fin 6) :
    (cyclicShift^[k.val]) p = q ↔ ∀ i : Fin 6, p.val (i + k) - k = q.val i := by
  refine Subtype.ext_iff.trans (Equiv.ext_iff.trans (forall_congr' fun i ↦ ?_))
  rw [cyclicShift_iterate_val_apply_of_neZero, fin6_ofNat_eq]

/-- Explicit 6-step cyclic orbit trajectory of `fin6TypeIRep`:
`{0,4},{1,2},{3,5} ↦ {0,1},{2,4},{3,5} ↦ {0,5},{1,3},{2,4} ↦ {0,2},{1,3},{4,5} ↦
{0,2},{1,5},{3,4} ↦ {0,4},{1,5},{2,3} ↦ {0,4},{1,2},{3,5}`. -/
theorem fin6TypeIRep_six_step_trajectory :
    fin6TypeIRep.cyclicShift.val = Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 5 ∧
      ((cyclicShift^[2]) fin6TypeIRep).val = Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4 ∧
      ((cyclicShift^[3]) fin6TypeIRep).val = Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 5 ∧
      ((cyclicShift^[4]) fin6TypeIRep).val = Equiv.swap 0 2 * Equiv.swap 1 5 * Equiv.swap 3 4 ∧
      ((cyclicShift^[5]) fin6TypeIRep).val = Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 3 ∧
      (cyclicShift^[6]) fin6TypeIRep = fin6TypeIRep := by
  refine ⟨Equiv.ext fun i ↦ ?_, Equiv.ext fun i ↦ ?_, Equiv.ext fun i ↦ ?_,
    Equiv.ext fun i ↦ ?_, Equiv.ext fun i ↦ ?_, cyclicShift_iterate_self fin6TypeIRep⟩
  · rw [cyclicShift_val_apply_of_neZero, fin6TypeIRep_val]
    revert i; decide
  · rw [cyclicShift_iterate_val_apply_of_neZero, fin6TypeIRep_val]
    revert i; decide
  · rw [cyclicShift_iterate_val_apply_of_neZero, fin6TypeIRep_val]
    revert i; decide
  · rw [cyclicShift_iterate_val_apply_of_neZero, fin6TypeIRep_val]
    revert i; decide
  · rw [cyclicShift_iterate_val_apply_of_neZero, fin6TypeIRep_val]
    revert i; decide

private theorem card_filter_fin6_eq {p : PerfectMatching (Fin 6)} {c : ℕ}
    (h : (Finset.univ.filter fun k : Fin 6 ↦
      ∀ i : Fin 6, p.val (i + k) - k = p.val i).card = c) :
    (Finset.univ.filter fun k : Fin 6 ↦ (cyclicShift^[k.val]) p = p).card = c := by
  simpa only [fin6_cyclicShift_iterate_eq_iff] using h

/-- Explicit 6-step visit count (`1`) for the Type I representative `fin6TypeIRep`. -/
theorem card_filter_cyclicShift_iterate_eq_fin6TypeIRep :
    (Finset.univ.filter fun k : Fin 6 ↦ (cyclicShift^[k.val]) fin6TypeIRep = fin6TypeIRep).card =
      1 := by
  apply card_filter_fin6_eq
  rw [fin6TypeIRep_val]
  decide

/-- Explicit 6-step visit count (`2`) for the Type II representative `fin6TypeIIRep`. -/
theorem card_filter_cyclicShift_iterate_eq_fin6TypeIIRep :
    (Finset.univ.filter fun k : Fin 6 ↦ (cyclicShift^[k.val]) fin6TypeIIRep = fin6TypeIIRep).card =
      2 := by
  apply card_filter_fin6_eq
  rw [fin6TypeIIRep_val]
  decide

/-- Explicit 6-step visit count (`6`) for the Type III representative `fin6TypeIIIRep`. -/
theorem card_filter_cyclicShift_iterate_eq_fin6TypeIIIRep :
    (Finset.univ.filter fun k : Fin 6 ↦
      (cyclicShift^[k.val]) fin6TypeIIIRep = fin6TypeIIIRep).card = 6 := by
  apply card_filter_fin6_eq
  rw [fin6TypeIIIRep_val]
  decide

/-- Explicit 6-step visit count (`3`) for the omitted orbit A representative `fin6OmittedARep`. -/
theorem card_filter_cyclicShift_iterate_eq_fin6OmittedARep :
    (Finset.univ.filter fun k : Fin 6 ↦
      (cyclicShift^[k.val]) fin6OmittedARep = fin6OmittedARep).card = 3 := by
  apply card_filter_fin6_eq
  rw [fin6OmittedARep_val]
  decide

/-- Explicit 6-step visit count (`2`) for the omitted orbit B representative `fin6OmittedBRep`. -/
theorem card_filter_cyclicShift_iterate_eq_fin6OmittedBRep :
    (Finset.univ.filter fun k : Fin 6 ↦
      (cyclicShift^[k.val]) fin6OmittedBRep = fin6OmittedBRep).card = 2 := by
  apply card_filter_fin6_eq
  rw [fin6OmittedBRep_val]
  decide

/-- Exact orbit size (`6`) of `fin6TypeIRep`. -/
theorem card_cyclicShiftOrbit_fin6TypeIRep : fin6TypeIRep.cyclicShiftOrbit.card = 6 := by
  have h := card_cyclicShiftOrbit_mul_stabilizer (by decide : 0 < 6) fin6TypeIRep
  rw [card_filter_cyclicShift_iterate_eq_fin6TypeIRep] at h
  omega

/-- Exact orbit size (`3`) of `fin6TypeIIRep`. -/
theorem card_cyclicShiftOrbit_fin6TypeIIRep : fin6TypeIIRep.cyclicShiftOrbit.card = 3 := by
  have h := card_cyclicShiftOrbit_mul_stabilizer (by decide : 0 < 6) fin6TypeIIRep
  rw [card_filter_cyclicShift_iterate_eq_fin6TypeIIRep] at h
  omega

/-- Exact orbit size (`1`) of `fin6TypeIIIRep`. -/
theorem card_cyclicShiftOrbit_fin6TypeIIIRep : fin6TypeIIIRep.cyclicShiftOrbit.card = 1 := by
  have h := card_cyclicShiftOrbit_mul_stabilizer (by decide : 0 < 6) fin6TypeIIIRep
  rw [card_filter_cyclicShift_iterate_eq_fin6TypeIIIRep] at h
  omega

/-- Exact orbit size (`2`) of `fin6OmittedARep`. -/
theorem card_cyclicShiftOrbit_fin6OmittedARep : fin6OmittedARep.cyclicShiftOrbit.card = 2 := by
  have h := card_cyclicShiftOrbit_mul_stabilizer (by decide : 0 < 6) fin6OmittedARep
  rw [card_filter_cyclicShift_iterate_eq_fin6OmittedARep] at h
  omega

/-- Exact orbit size (`3`) of `fin6OmittedBRep`. -/
theorem card_cyclicShiftOrbit_fin6OmittedBRep : fin6OmittedBRep.cyclicShiftOrbit.card = 3 := by
  have h := card_cyclicShiftOrbit_mul_stabilizer (by decide : 0 < 6) fin6OmittedBRep
  rw [card_filter_cyclicShift_iterate_eq_fin6OmittedBRep] at h
  omega

private theorem disjoint_orbit_of_not_mem {p q : PerfectMatching (Fin 6)}
    (h : ¬ ∃ k : Fin 6, ∀ i : Fin 6, p.val (i + k) - k = q.val i) :
    Disjoint p.cyclicShiftOrbit q.cyclicShiftOrbit := by
  have hq : q ∉ p.cyclicShiftOrbit := by
    rw [mem_cyclicShiftOrbit_iff_fin (by decide : 0 < 6)]
    simpa only [fin6_cyclicShift_iterate_eq_iff] using h
  rcases disjoint_or_eq_of_cyclicShiftOrbit p q with hdisj | heq
  · exact hdisj
  · exfalso
    apply hq
    rw [heq]
    exact q.self_mem_cyclicShiftOrbit

/-- Total count of perfect matchings on `Fin 6` is `15 = 5‼`. -/
theorem card_perfectMatching_fin6 : Fintype.card (PerfectMatching (Fin 6)) = 15 := by
  rw [card_perfectMatching (Fin 6) (by decide : Fintype.card (Fin 6) = 2 * 3)]
  decide

/-- Complete `n = 3` (`Fin 6`) orbit classification theorem:
the five explicit cyclic shift orbits (`fin6TypeIRep`, `fin6TypeIIRep`, `fin6TypeIIIRep`,
`fin6OmittedARep`, `fin6OmittedBRep`) have exact cardinalities `6, 3, 1, 2, 3`, are pairwise
disjoint, and partition `Finset.univ : Finset (PerfectMatching (Fin 6))` of cardinality `15`. -/
theorem fin6_cyclicShiftOrbit_classification :
    fin6TypeIRep.cyclicShiftOrbit.card = 6 ∧
      fin6TypeIIRep.cyclicShiftOrbit.card = 3 ∧
      fin6TypeIIIRep.cyclicShiftOrbit.card = 1 ∧
      fin6OmittedARep.cyclicShiftOrbit.card = 2 ∧
      fin6OmittedBRep.cyclicShiftOrbit.card = 3 ∧
      [fin6TypeIRep.cyclicShiftOrbit, fin6TypeIIRep.cyclicShiftOrbit,
        fin6TypeIIIRep.cyclicShiftOrbit, fin6OmittedARep.cyclicShiftOrbit,
        fin6OmittedBRep.cyclicShiftOrbit].Pairwise Disjoint ∧
      fin6TypeIRep.cyclicShiftOrbit ∪ fin6TypeIIRep.cyclicShiftOrbit ∪
        fin6TypeIIIRep.cyclicShiftOrbit ∪ fin6OmittedARep.cyclicShiftOrbit ∪
        fin6OmittedBRep.cyclicShiftOrbit = Finset.univ ∧
      (Finset.univ : Finset (PerfectMatching (Fin 6))).card = 15 := by
  have h12 : Disjoint fin6TypeIRep.cyclicShiftOrbit fin6TypeIIRep.cyclicShiftOrbit :=
    disjoint_orbit_of_not_mem (by rw [fin6TypeIRep_val, fin6TypeIIRep_val]; decide)
  have h13 : Disjoint fin6TypeIRep.cyclicShiftOrbit fin6TypeIIIRep.cyclicShiftOrbit :=
    disjoint_orbit_of_not_mem (by rw [fin6TypeIRep_val, fin6TypeIIIRep_val]; decide)
  have h1A : Disjoint fin6TypeIRep.cyclicShiftOrbit fin6OmittedARep.cyclicShiftOrbit :=
    disjoint_orbit_of_not_mem (by rw [fin6TypeIRep_val, fin6OmittedARep_val]; decide)
  have h1B : Disjoint fin6TypeIRep.cyclicShiftOrbit fin6OmittedBRep.cyclicShiftOrbit :=
    disjoint_orbit_of_not_mem (by rw [fin6TypeIRep_val, fin6OmittedBRep_val]; decide)
  have h23 : Disjoint fin6TypeIIRep.cyclicShiftOrbit fin6TypeIIIRep.cyclicShiftOrbit :=
    disjoint_orbit_of_not_mem (by rw [fin6TypeIIRep_val, fin6TypeIIIRep_val]; decide)
  have h2A : Disjoint fin6TypeIIRep.cyclicShiftOrbit fin6OmittedARep.cyclicShiftOrbit :=
    disjoint_orbit_of_not_mem (by rw [fin6TypeIIRep_val, fin6OmittedARep_val]; decide)
  have h2B : Disjoint fin6TypeIIRep.cyclicShiftOrbit fin6OmittedBRep.cyclicShiftOrbit :=
    disjoint_orbit_of_not_mem (by rw [fin6TypeIIRep_val, fin6OmittedBRep_val]; decide)
  have h3A : Disjoint fin6TypeIIIRep.cyclicShiftOrbit fin6OmittedARep.cyclicShiftOrbit :=
    disjoint_orbit_of_not_mem (by rw [fin6TypeIIIRep_val, fin6OmittedARep_val]; decide)
  have h3B : Disjoint fin6TypeIIIRep.cyclicShiftOrbit fin6OmittedBRep.cyclicShiftOrbit :=
    disjoint_orbit_of_not_mem (by rw [fin6TypeIIIRep_val, fin6OmittedBRep_val]; decide)
  have hAB : Disjoint fin6OmittedARep.cyclicShiftOrbit fin6OmittedBRep.cyclicShiftOrbit :=
    disjoint_orbit_of_not_mem (by rw [fin6OmittedARep_val, fin6OmittedBRep_val]; decide)
  have hpair :
      [fin6TypeIRep.cyclicShiftOrbit, fin6TypeIIRep.cyclicShiftOrbit,
        fin6TypeIIIRep.cyclicShiftOrbit, fin6OmittedARep.cyclicShiftOrbit,
        fin6OmittedBRep.cyclicShiftOrbit].Pairwise Disjoint := by
    simp [h12, h13, h1A, h1B, h23, h2A, h2B, h3A, h3B, hAB]
  let u12 := fin6TypeIRep.cyclicShiftOrbit ∪ fin6TypeIIRep.cyclicShiftOrbit
  let u123 := u12 ∪ fin6TypeIIIRep.cyclicShiftOrbit
  let u123A := u123 ∪ fin6OmittedARep.cyclicShiftOrbit
  let uAll := u123A ∪ fin6OmittedBRep.cyclicShiftOrbit
  have hu12 : u12.card = 9 := by
    rw [Finset.card_union_of_disjoint h12, card_cyclicShiftOrbit_fin6TypeIRep,
      card_cyclicShiftOrbit_fin6TypeIIRep]
  have hu123 : u123.card = 10 := by
    have hd : Disjoint u12 fin6TypeIIIRep.cyclicShiftOrbit :=
      Finset.disjoint_union_left.mpr ⟨h13, h23⟩
    rw [Finset.card_union_of_disjoint hd, hu12, card_cyclicShiftOrbit_fin6TypeIIIRep]
  have hu123A : u123A.card = 12 := by
    have hd : Disjoint u123 fin6OmittedARep.cyclicShiftOrbit :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h1A, h2A⟩, h3A⟩
    rw [Finset.card_union_of_disjoint hd, hu123, card_cyclicShiftOrbit_fin6OmittedARep]
  have huAll : uAll.card = 15 := by
    have hd : Disjoint u123A fin6OmittedBRep.cyclicShiftOrbit :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h1B, h2B⟩, h3B⟩, hAB⟩
    rw [Finset.card_union_of_disjoint hd, hu123A, card_cyclicShiftOrbit_fin6OmittedBRep]
  have huniv_card : (Finset.univ : Finset (PerfectMatching (Fin 6))).card = 15 := by
    rw [Finset.card_univ, card_perfectMatching_fin6]
  have huniv_eq : uAll = Finset.univ := Finset.eq_univ_of_card uAll (huAll.trans huniv_card.symm)
  exact ⟨card_cyclicShiftOrbit_fin6TypeIRep, card_cyclicShiftOrbit_fin6TypeIIRep,
    card_cyclicShiftOrbit_fin6TypeIIIRep, card_cyclicShiftOrbit_fin6OmittedARep,
    card_cyclicShiftOrbit_fin6OmittedBRep, hpair, huniv_eq, huniv_card⟩

/-- Every perfect matching of `Fin 6` lies in exactly one of the five canonical cyclic orbits. -/
theorem mem_fin6_cyclicShiftOrbit_classification (p : PerfectMatching (Fin 6)) :
    p ∈ fin6TypeIRep.cyclicShiftOrbit ∨
      p ∈ fin6TypeIIRep.cyclicShiftOrbit ∨
      p ∈ fin6TypeIIIRep.cyclicShiftOrbit ∨
      p ∈ fin6OmittedARep.cyclicShiftOrbit ∨
      p ∈ fin6OmittedBRep.cyclicShiftOrbit := by
  have huniv := fin6_cyclicShiftOrbit_classification.2.2.2.2.2.2.1
  have hp : p ∈ (Finset.univ : Finset (PerfectMatching (Fin 6))) := Finset.mem_univ p
  rw [← huniv] at hp
  simp only [Finset.mem_union] at hp
  tauto

/-! ### `[Nontrivial]` Positive and Negative Witnesses -/

/-- Positive `[Nontrivial]` orbit-membership witness on `Fin 6`: `fin6TypeIRep.cyclicShift`
is distinct from `fin6TypeIRep` and belongs to `fin6TypeIRep.cyclicShiftOrbit`. -/
theorem exists_mem_cyclicShiftOrbit_fin6 :
    ∃ p q : PerfectMatching (Fin 6), q ≠ p ∧ q ∈ p.cyclicShiftOrbit := by
  refine ⟨fin6TypeIRep, fin6TypeIRep.cyclicShift, ?_,
    (cyclicShift_mem_cyclicShiftOrbit_iff _ _).mpr fin6TypeIRep.self_mem_cyclicShiftOrbit⟩
  intro h
  have hval := congrArg (fun x : PerfectMatching (Fin 6) ↦ x.val 0) h
  rw [cyclicShift_val_apply_of_neZero, fin6TypeIRep_val] at hval
  revert hval
  decide

/-- Negative `[Nontrivial]` orbit-membership witness on `Fin 6`: `fin6TypeIIRep` does not belong
to `fin6TypeIRep.cyclicShiftOrbit`. -/
theorem exists_not_mem_cyclicShiftOrbit_fin6 :
    ∃ p q : PerfectMatching (Fin 6), q ∉ p.cyclicShiftOrbit := by
  refine ⟨fin6TypeIRep, fin6TypeIIRep, ?_⟩
  rw [mem_cyclicShiftOrbit_iff_fin (by decide : 0 < 6)]
  simp only [fin6_cyclicShift_iterate_eq_iff, fin6TypeIRep_val, fin6TypeIIRep_val]
  decide

/-- Fixed-point vs non-fixed-point `[Nontrivial]` witnesses for `cyclicShift` on `Fin 6`. -/
theorem exists_cyclicShift_fixed_and_nonfixed_fin6 :
    (∃ p : PerfectMatching (Fin 6), p.cyclicShift = p) ∧
      ∃ q : PerfectMatching (Fin 6), q.cyclicShift ≠ q := by
  refine ⟨⟨fin6TypeIIIRep, Subtype.ext (Equiv.ext fun i ↦ ?_)⟩,
    ⟨fin6TypeIRep, fun h ↦ ?_⟩⟩
  · rw [cyclicShift_val_apply_of_neZero, fin6TypeIIIRep_val]
    revert i; decide
  · have hval := congrArg (fun x : PerfectMatching (Fin 6) ↦ x.val 0) h
    rw [cyclicShift_val_apply_of_neZero, fin6TypeIRep_val] at hval
    revert hval
    decide

/-- Positive and negative `[Nontrivial]` chord-deletion witnesses on `Fin 6`: deleting distinct
pairs `{0, 4}` and `{1, 2}` from `fin6TypeIRep` yields distinct matchings on `Fin 4`, whereas
deleting `{0, 4}` from either endpoint `0` or `4` yields the same matching. -/
theorem exists_forgetPair_witness_fin6 :
    forgetPair (n := 2) fin6TypeIRep 0 = forgetPair (n := 2) fin6TypeIRep 4 ∧
      forgetPair (n := 2) fin6TypeIRep 0 ≠ forgetPair (n := 2) fin6TypeIRep 1 := by
  let p6 : PerfectMatching (Fin (2 * (2 + 1))) := fin6TypeIRep
  change p6.forgetPair 0 = p6.forgetPair 4 ∧ p6.forgetPair 0 ≠ p6.forgetPair 1
  refine ⟨?_, fun h ↦ ?_⟩
  · have h4 : p6.val 0 = 4 := by
      rw [show p6.val = fin6TypeIRep.val from rfl, fin6TypeIRep_val]; decide
    rw [← h4, forgetPair_partner]
  · let e0 := p6.complPairOrderEmb 0
    let e1 := p6.complPairOrderEmb 1
    have h4 : p6.val 0 = 4 := by
      rw [show p6.val = fin6TypeIRep.val from rfl, fin6TypeIRep_val]; decide
    have h2 : p6.val 1 = 2 := by
      rw [show p6.val = fin6TypeIRep.val from rfl, fin6TypeIRep_val]; decide
    have he0_mem (i : Fin 4) : (e0 i).val ≠ 0 ∧ (e0 i).val ≠ 4 := by
      have hne0 := p6.complPairOrderEmb_ne_self 0 i
      have hne4 := p6.complPairOrderEmb_ne_partner 0 i
      rw [h4] at hne4
      exact ⟨fun hv ↦ hne0 (Fin.ext hv), fun hv ↦ hne4 (Fin.ext hv)⟩
    have he1_mem (i : Fin 4) : (e1 i).val ≠ 1 ∧ (e1 i).val ≠ 2 := by
      have hne1 := p6.complPairOrderEmb_ne_self 1 i
      have hne2 := p6.complPairOrderEmb_ne_partner 1 i
      rw [h2] at hne2
      exact ⟨fun hv ↦ hne1 (Fin.ext hv), fun hv ↦ hne2 (Fin.ext hv)⟩
    have he0_vals : (e0 0).val = 1 ∧ (e0 1).val = 2 := by
      have h01 : (e0 0).val < (e0 1).val := e0.lt_iff_lt.mpr (by decide)
      have h12 : (e0 1).val < (e0 2).val := e0.lt_iff_lt.mpr (by decide)
      have h23 : (e0 2).val < (e0 3).val := e0.lt_iff_lt.mpr (by decide)
      have h0 := he0_mem 0; have h1 := he0_mem 1; have h2' := he0_mem 2; have h3 := he0_mem 3
      have hl3 : (e0 3).val < 6 := (e0 3).isLt
      omega
    have he0_0 : e0 0 = 1 := Fin.ext he0_vals.1
    have he0_1 : e0 1 = 2 := Fin.ext he0_vals.2
    have hval0 : (p6.forgetPair 0).val 0 = 1 := by
      rw [forgetPair_val_eq_iff, he0_0, he0_1, show p6.val = fin6TypeIRep.val from rfl,
        fin6TypeIRep_val]
      decide
    have hval1 : (p6.forgetPair 1).val 0 = 1 := by
      rw [← h, hval0]
    have he1_vals : (e1 0).val = 0 ∧ (e1 1).val = 3 := by
      have h01 : (e1 0).val < (e1 1).val := e1.lt_iff_lt.mpr (by decide)
      have h12 : (e1 1).val < (e1 2).val := e1.lt_iff_lt.mpr (by decide)
      have h23 : (e1 2).val < (e1 3).val := e1.lt_iff_lt.mpr (by decide)
      have h0 := he1_mem 0; have h1 := he1_mem 1; have h2' := he1_mem 2; have h3 := he1_mem 3
      have hl3 : (e1 3).val < 6 := (e1 3).isLt
      omega
    have hbad : p6.val 0 = 3 := by
      have hv := (forgetPair_val_eq_iff p6 1 0 1).mp hval1
      have he10 : e1 0 = 0 := Fin.ext he1_vals.1
      have he11 : e1 1 = 3 := Fin.ext he1_vals.2
      rwa [he10, he11] at hv
    rw [h4] at hbad
    exact (by decide : (4 : Fin 6) ≠ 3) hbad

end Fin6Classification

end PerfectMatching

end TauCeti
