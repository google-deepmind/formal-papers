module

public import PaperLib.InformationTheory.Coding.CyclicCode

/-!
# Necklaces, Cyclic Rotation Orbits, and Moreau–MacMahon Enumeration

This module develops the combinatorics of $n$-bead necklaces `Necklace α n` over an arbitrary
alphabet `α` as cyclic-rotation equivalence classes of length-`n` words `Fin n → α`, connects
positive-length necklaces to orbits of the finite cyclic group `Multiplicative (ZMod n)`,
characterizes fixed points of arbitrary shift steps via greatest-common-divisor periodicity, proves
periodic GCD-fiber totient identities, and establishes the Burnside–Moreau–MacMahon necklace
enumeration formula together with its arithmetic divisibility and prime-length specializations.

## Main declarations

* `wordRotate`, `wordRotate_def`, `wordRotate_apply`, `wordRotate_zero`, `wordRotate_add`,
  `wordRotate_self`, `wordRotate_mod`:
  the `k`-step right cyclic rotation on `Fin n → α` induced by `TauCeti.cyclicShiftPerm n`.
* `necklaceSetoid`, `necklaceSetoid_eq_eqvGen`, `necklaceSetoid_rel_iff_exists_fin`,
  `instDecidableRelNecklaceSetoid`:
  the cyclic-rotation `Setoid` on `Fin n → α` (uniform for all `n : ℕ`), its coincidence with the
  equivalence closure of single-step rotation, its finite-witness characterization for `n ≠ 0`,
  and its decidability when `[DecidableEq α]`.
* `Necklace`, `Necklace.mk`, `Necklace.mk_eq_mk_iff`, `Necklace.mk_wordRotate`,
  `Necklace.instDecidableEq`, `Necklace.instFintype`, `Necklace.instUniqueZero`,
  `Necklace.equivOne`, `card_necklace_zero`, `card_necklace_one`:
  the quotient type of `n`-bead necklaces over `α`, decidable equality under `[DecidableEq α]`,
  finiteness under `[Fintype α]` alone, and cardinality at `n = 0` and `n = 1`.
* `cyclicRotateMulAction`, `orbitRel_cyclicRotate_eq_necklaceSetoid`,
  `Necklace.equivOrbitQuotient`:
  the `Multiplicative (ZMod n)` group action on `Fin n → α` for `[NeZero n]` and identification of
  its orbit equivalence relation with `necklaceSetoid α n`.
* `wordRotate_eq_self_iff_mod_gcd`, `fixedByWordRotateEquiv`, `card_fixedByWordRotate`:
  characterization and restriction–extension equivalence between `i`-step rotation-invariant words
  in `Fin n → α` (`[NeZero n]`) and arbitrary tuples in `Fin (Nat.gcd n i) → α`, giving
  cardinality `Fintype.card α ^ Nat.gcd n i`.
* `Nat.card_filter_Icc_gcd_eq_totient`, `Nat.card_filter_Icc_gcd_eq_mul_totient`,
  `Nat.image_Icc_gcd_eq_divisors`:
  exact totient cardinalities and divisor-set image of `Nat.gcd n` along periodic intervals
  `Finset.Icc 1 (r * n)`.
* `card_necklace_mul_eq`, `Nat.dvd_sum_totient_div_mul_pow`, `card_necklace_eq_nat`,
  `card_necklace_eq_rat`, `card_necklace_prime`, `card_necklace_fin_two_four`,
  `card_necklace_fin_five_two`, `necklace_mk_fin_two_four_eq`, `necklace_mk_fin_two_four_ne`:
  the Burnside–Moreau–MacMahon necklace-counting formulas over `ℕ` and `ℚ`, arithmetic divisibility
  `n ∣ ∑ d ∈ n.divisors, φ(n / d) * q ^ d`, prime-length specialization, and concrete benchmarks.

## References

* V. Ch. Venkaiah, *Efficient Methods in Counting Generalized Necklaces*, arXiv:1808.03155
  (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### Cyclic word rotation, rotational equivalence, and the `Necklace` quotient -/

section WordRotate

variable {α : Type*}

/-- The `k`-step right cyclic rotation on length-`n` words `Fin n → α`, sending `v` to
`fun i ↦ v (((TauCeti.cyclicShiftPerm n) ^ k).symm i)`. -/
def wordRotate (n k : ℕ) (v : Fin n → α) : Fin n → α :=
  fun i ↦ v (((TauCeti.cyclicShiftPerm n) ^ k).symm i)

/-- Defining equation for `wordRotate`. -/
theorem wordRotate_def (n k : ℕ) (v : Fin n → α) :
    wordRotate n k v = fun i ↦ v (((TauCeti.cyclicShiftPerm n) ^ k).symm i) :=
  rfl

/-- Coordinate evaluation of `wordRotate n k v`. -/
@[simp, grind =]
theorem wordRotate_apply (n k : ℕ) (v : Fin n → α) (i : Fin n) :
    wordRotate n k v i = v (((TauCeti.cyclicShiftPerm n) ^ k).symm i) :=
  rfl

/-- Rotating a length-`n` word by `0` steps returns the original word. -/
@[simp]
theorem wordRotate_zero (n : ℕ) (v : Fin n → α) : wordRotate n 0 v = v :=
  rfl

/-- Rotating by `k₁ + k₂` steps equals rotating by `k₂` steps followed by `k₁` steps. -/
theorem wordRotate_add (n k₁ k₂ : ℕ) (v : Fin n → α) :
    wordRotate n (k₁ + k₂) v = wordRotate n k₁ (wordRotate n k₂ v) := by
  ext i
  simp only [wordRotate_apply, pow_add, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

/-- Rotating a length-`n` word by `n` steps returns the original word. -/
@[simp]
theorem wordRotate_self (n : ℕ) (v : Fin n → α) : wordRotate n n v = v := by
  ext i
  rw [wordRotate_apply, TauCeti.cyclicShiftPerm_pow_self]
  rfl

private lemma wordRotate_mul_self (n q : ℕ) (v : Fin n → α) : wordRotate n (n * q) v = v := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, wordRotate_add, wordRotate_self, ih]

/-- Reducing the shift count modulo `n` leaves `wordRotate` unchanged for every `n k : ℕ`. -/
theorem wordRotate_mod (n k : ℕ) (v : Fin n → α) :
    wordRotate n (k % n) v = wordRotate n k v := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [wordRotate_add, wordRotate_mul_self]

private lemma cyclicShiftPerm_pow_apply_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

end WordRotate

section NecklaceCarrier

/-- The cyclic-rotation `Setoid` on length-`n` words `Fin n → α`, relating `u` and `v` whenever
`wordRotate n k u = v` for some `k : ℕ` (uniform across all `n : ℕ`, including `n = 0`). -/
def necklaceSetoid (α : Type*) (n : ℕ) : Setoid (Fin n → α) where
  r u v := ∃ k : ℕ, wordRotate n k u = v
  iseqv :=
    { refl := fun u ↦ ⟨0, wordRotate_zero n u⟩
      symm := by
        rintro u v ⟨k, rfl⟩
        rcases n with _ | m
        · exact ⟨0, Subsingleton.elim _ _⟩
        · refine ⟨(m + 1) * k - k, ?_⟩
          have hadd : (m + 1) * k - k + k = (m + 1) * k :=
            Nat.sub_add_cancel (Nat.le_mul_of_pos_left k (Nat.succ_pos m))
          rw [← wordRotate_add, hadd, wordRotate_mul_self]
      trans := by
        rintro u v w ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        exact ⟨k₂ + k₁, wordRotate_add n k₂ k₁ u⟩ }

/-- Defining equation for `necklaceSetoid`. -/
theorem necklaceSetoid_def (α : Type*) (n : ℕ) :
    necklaceSetoid α n =
      { r := fun u v ↦ ∃ k : ℕ, wordRotate n k u = v
        iseqv := (necklaceSetoid α n).iseqv } :=
  rfl

/-- Unfolding `(necklaceSetoid α n).r u v` to existence of a cyclic shift `k : ℕ`. -/
@[simp, grind =]
theorem necklaceSetoid_rel_iff {α : Type*} {n : ℕ} {u v : Fin n → α} :
    (necklaceSetoid α n).r u v ↔ ∃ k : ℕ, wordRotate n k u = v :=
  Iff.rfl

/-- The cyclic-rotation relation `(necklaceSetoid α n).r` coincides with the equivalence closure
of the single-step cyclic shift `fun u v ↦ wordRotate n 1 u = v`. -/
theorem necklaceSetoid_eq_eqvGen (α : Type*) (n : ℕ) :
    (necklaceSetoid α n).r = Relation.EqvGen (fun u v ↦ wordRotate n 1 u = v) := by
  ext u v
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero =>
      rw [wordRotate_zero]
      exact Relation.EqvGen.refl u
    | succ k ih =>
      have hstep : wordRotate n (k + 1) u = wordRotate n 1 (wordRotate n k u) := by
        rw [Nat.add_comm k 1, wordRotate_add]
      rw [hstep]
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ rfl)
  · intro h
    induction h with
    | rel _ _ hxy => exact ⟨1, hxy⟩
    | refl x => exact (necklaceSetoid α n).iseqv.refl x
    | symm _ _ _ ih => exact (necklaceSetoid α n).iseqv.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (necklaceSetoid α n).iseqv.trans ih₁ ih₂

/-- For `n ≠ 0`, two words in `Fin n → α` are rotationally equivalent if and only if they differ by
`wordRotate n k.1` for some `k : Fin n`. -/
theorem necklaceSetoid_rel_iff_exists_fin {α : Type*} {n : ℕ} [NeZero n] {u v : Fin n → α} :
    (necklaceSetoid α n).r u v ↔ ∃ k : Fin n, wordRotate n k.val u = v := by
  rw [necklaceSetoid_rel_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k.val, hk⟩⟩
  simpa only [wordRotate_mod] using hk

/-- Decidability of `(necklaceSetoid α n).r` when `α` has decidable equality. -/
instance instDecidableRelNecklaceSetoid {α : Type*} [DecidableEq α] (n : ℕ) :
    DecidableRel (necklaceSetoid α n).r := fun u v ↦
  match n, u, v with
  | 0, _, _ => isTrue ⟨0, Subsingleton.elim _ _⟩
  | m + 1, u, v =>
    decidable_of_iff (∃ k : Fin (m + 1), wordRotate (m + 1) k.val u = v)
      necklaceSetoid_rel_iff_exists_fin.symm

/-- The type of `n`-bead **necklaces** over an alphabet `α`, defined as the quotient of length-`n`
words `Fin n → α` by cyclic rotation (`necklaceSetoid α n`). -/
def Necklace (α : Type*) (n : ℕ) : Type _ :=
  Quotient (necklaceSetoid α n)

/-- Defining equation for `Necklace`. -/
theorem necklace_def (α : Type*) (n : ℕ) : Necklace α n = Quotient (necklaceSetoid α n) :=
  rfl

namespace Necklace

/-- Quotient projection sending a length-`n` word `v : Fin n → α` to its necklace class. -/
def mk {α : Type*} {n : ℕ} (v : Fin n → α) : Necklace α n :=
  Quotient.mk (necklaceSetoid α n) v

/-- Defining equation for `Necklace.mk`. -/
theorem mk_def {α : Type*} {n : ℕ} (v : Fin n → α) :
    Necklace.mk v = Quotient.mk (necklaceSetoid α n) v :=
  rfl

/-- Two words represent the same necklace if and only if one is a cyclic rotation of the other. -/
@[simp, grind =]
theorem mk_eq_mk_iff {α : Type*} {n : ℕ} {u v : Fin n → α} :
    Necklace.mk u = Necklace.mk v ↔ ∃ k : ℕ, wordRotate n k u = v :=
  Quotient.eq (r := necklaceSetoid α n)

/-- Cyclically rotating a word preserves its necklace equivalence class. -/
@[simp]
theorem mk_wordRotate {α : Type*} (n k : ℕ) (v : Fin n → α) :
    Necklace.mk (wordRotate n k v) = Necklace.mk v :=
  (mk_eq_mk_iff.mpr ⟨k, rfl⟩).symm

/-- Decidable equality on `Necklace α n` induced by decidable equality on `α`. -/
instance instDecidableEq {α : Type*} [DecidableEq α] (n : ℕ) : DecidableEq (Necklace α n) :=
  @Quotient.decidableEq _ (necklaceSetoid α n) (instDecidableRelNecklaceSetoid n)

/-- Finite-type instance on `Necklace α n` over a finite alphabet `α` (requiring `[Fintype α]`
alone without `[DecidableEq α]`). -/
noncomputable instance instFintype {α : Type*} [Fintype α] (n : ℕ) : Fintype (Necklace α n) := by
  classical
  exact Quotient.fintype (necklaceSetoid α n)

/-- There is a unique `0`-bead necklace over any alphabet `α`. -/
instance instUniqueZero (α : Type*) : Unique (Necklace α 0) where
  default := Necklace.mk Fin.elim0
  uniq := Quotient.ind fun v ↦ congrArg Necklace.mk (Subsingleton.elim v Fin.elim0)

/-- Canonical equivalence between `1`-bead necklaces `Necklace α 1` and letters in `α`. -/
def equivOne (α : Type*) : Necklace α 1 ≃ α where
  toFun := Quotient.lift (fun v : Fin 1 → α ↦ v 0) fun u v ⟨k, hk⟩ ↦ by
    rw [← hk, wordRotate_apply,
      Subsingleton.elim (((TauCeti.cyclicShiftPerm 1) ^ k).symm 0) 0]
  invFun a := Necklace.mk (fun _ ↦ a)
  left_inv := Quotient.ind fun v ↦
    congrArg Necklace.mk (funext fun i ↦ congrArg v (Subsingleton.elim 0 i))
  right_inv _ := rfl

@[simp, grind =]
theorem equivOne_mk {α : Type*} (v : Fin 1 → α) : equivOne α (Necklace.mk v) = v 0 :=
  rfl

@[simp, grind =]
theorem equivOne_symm_apply {α : Type*} (a : α) :
    (equivOne α).symm a = Necklace.mk (fun _ ↦ a) :=
  rfl

end Necklace

/-- Over any finite alphabet `α`, there is exactly `1` necklace of length `0`. -/
theorem card_necklace_zero {α : Type*} [Fintype α] : Fintype.card (Necklace α 0) = 1 :=
  Fintype.card_unique

/-- Over any finite alphabet `α`, the number of `1`-bead necklaces equals `Fintype.card α`. -/
@[simp]
theorem card_necklace_one {α : Type*} [Fintype α] :
    Fintype.card (Necklace α 1) = Fintype.card α :=
  Fintype.card_congr (Necklace.equivOne α)

end NecklaceCarrier

/-! ### Group action of `Multiplicative (ZMod n)` on words of positive length -/

section GroupActionBridge

/-- Group action of the finite cyclic group `Multiplicative (ZMod n)` (`n ≠ 0`) on length-`n` words
`Fin n → α` via `g • v = wordRotate n g.toAdd.val v`. Declared as a `scoped[Necklace]` instance to
avoid colliding with coordinatewise `Pi.mulAction` when `α` itself carries a
`Multiplicative (ZMod n)` action. -/
@[instance_reducible]
def cyclicRotateMulAction (α : Type*) (n : ℕ) [NeZero n] :
    MulAction (Multiplicative (ZMod n)) (Fin n → α) where
  smul g v := wordRotate n g.toAdd.val v
  one_smul v := by
    change wordRotate n (0 : ZMod n).val v = v
    rw [ZMod.val_zero, wordRotate_zero]
  mul_smul g₁ g₂ v := by
    change wordRotate n (g₁.toAdd + g₂.toAdd).val v =
      wordRotate n g₁.toAdd.val (wordRotate n g₂.toAdd.val v)
    rw [ZMod.val_add, wordRotate_mod, wordRotate_add]

scoped[Necklace] attribute [instance] cyclicRotateMulAction

open scoped Necklace

/-- Under `cyclicRotateMulAction`, `g : Multiplicative (ZMod n)` acts by `wordRotate n g.toAdd.val`.
-/
@[simp, grind =]
theorem cyclicRotateMulAction_smul {α : Type*} {n : ℕ} [NeZero n]
    (g : Multiplicative (ZMod n)) (v : Fin n → α) :
    g • v = wordRotate n g.toAdd.val v :=
  rfl

/-- For `n ≠ 0`, the orbit equivalence relation of `Multiplicative (ZMod n)` acting on `Fin n → α`
via `cyclicRotateMulAction` coincides with `necklaceSetoid α n`. -/
theorem orbitRel_cyclicRotate_eq_necklaceSetoid (α : Type*) (n : ℕ) [NeZero n] :
    MulAction.orbitRel (Multiplicative (ZMod n)) (Fin n → α) = necklaceSetoid α n := by
  ext u v
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact (necklaceSetoid α n).iseqv.symm ⟨g.toAdd.val, rfl⟩
  · intro huv
    obtain ⟨k, rfl⟩ := (necklaceSetoid α n).iseqv.symm huv
    refine ⟨Multiplicative.ofAdd (k : ZMod n), ?_⟩
    simp only [cyclicRotateMulAction_smul, toAdd_ofAdd, ZMod.val_natCast, wordRotate_mod]

/-- Canonical equivalence between `Necklace α n` (`n ≠ 0`) and the orbit quotient
`MulAction.orbitRel.Quotient (Multiplicative (ZMod n)) (Fin n → α)`. -/
def Necklace.equivOrbitQuotient (α : Type*) (n : ℕ) [NeZero n] :
    Necklace α n ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod n)) (Fin n → α) :=
  Quotient.congrRight fun _ _ ↦ by
    rw [orbitRel_cyclicRotate_eq_necklaceSetoid]

end GroupActionBridge

/-! ### Fixed-point bijection for `i`-step shifts and periodic GCD-fiber totient counts -/

section FixedPoints

private lemma exists_mul_mod_eq_gcd_mod {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ∃ m : ℕ, (m * i) % n = Nat.gcd n i % n := by
  let b : ℤ := Nat.gcdB n i
  have hnZ : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  let m : ℕ := (b % (n : ℤ)).toNat
  have hm_cast : (m : ℤ) = b % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b hnZ.ne')
  refine ⟨m, ?_⟩
  apply Int.natCast_modEq_iff.mp
  rw [Nat.cast_mul, hm_cast, Int.ModEq]
  calc
    (b % (n : ℤ) * (i : ℤ)) % (n : ℤ)
        = (b * (i : ℤ)) % (n : ℤ) := by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    _ = ((Nat.gcd n i : ℤ) + (-Nat.gcdA n i) * (n : ℤ)) % (n : ℤ) := by
        congr 1
        have hbez := Nat.gcd_eq_gcd_ab n i
        linarith
    _ = (Nat.gcd n i : ℤ) % (n : ℤ) := Int.add_mul_emod_self_right _ _ _

/-- For `n ≠ 0` and any shift step `i : ℕ`, a word `v : Fin n → α` is fixed by `wordRotate n i` if
and only if `v` is periodic modulo `d = Nat.gcd n i`, i.e., `v k = v (k mod d)` for all `k`. -/
theorem wordRotate_eq_self_iff_mod_gcd {α : Type*} {n : ℕ} [NeZero n] (i : ℕ) (v : Fin n → α) :
    wordRotate n i v = v ↔
      ∀ k : Fin n,
        v k = v ⟨(k : ℕ) % Nat.gcd n i,
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.gcd_pos_of_pos_left i (NeZero.pos n)))
            (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n i))⟩ := by
  have hn : 0 < n := NeZero.pos n
  set d := Nat.gcd n i
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left i hn
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n i
  have hd_dvd_i : d ∣ i := Nat.gcd_dvd_right n i
  have hd_le_n : d ≤ n := Nat.le_of_dvd hn hd_dvd_n
  constructor
  · intro hv
    have hmul : ∀ m : ℕ, wordRotate n (m * i) v = v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul, wordRotate_add, hv, ih]
    have hshift_mi : ∀ (m : ℕ) (x : Fin n),
        v ⟨((x : ℕ) + m * i) % n, Nat.mod_lt _ hn⟩ = v x := fun m x ↦ by
      have heval := congrFun (hmul m) (((TauCeti.cyclicShiftPerm n) ^ (m * i)) x)
      rw [wordRotate_apply, Equiv.symm_apply_apply] at heval
      rw [heval]
      congr 1
      exact Fin.ext (cyclicShiftPerm_pow_apply_val (m * i) x).symm
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, (m₀ * i) % n = d % n := exists_mul_mod_eq_gcd_mod hn i
    have hstep_d : ∀ x : Fin n, v ⟨((x : ℕ) + d) % n, Nat.mod_lt _ hn⟩ = v x := fun x ↦ by
      have hmod : ((x : ℕ) + d) % n = ((x : ℕ) + m₀ * i) % n := by
        rw [Nat.add_mod (x : ℕ) d, ← hm₀, ← Nat.add_mod]
      calc
        v ⟨((x : ℕ) + d) % n, Nat.mod_lt _ hn⟩
            = v ⟨((x : ℕ) + m₀ * i) % n, Nat.mod_lt _ hn⟩ := by congr 1; exact Fin.ext hmod
        _ = v x := hshift_mi m₀ x
    have hstep_qd : ∀ (q : ℕ) (x : Fin n),
        v ⟨((x : ℕ) + q * d) % n, Nat.mod_lt _ hn⟩ = v x := fun q ↦ by
      induction q with
      | zero => intro x; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])
      | succ q ih =>
        intro x
        have hassoc : ((x : ℕ) + (q + 1) * d) % n =
            ((((x : ℕ) + q * d) % n) + d) % n := by
          rw [Nat.succ_mul, ← Nat.add_assoc, Nat.mod_add_mod]
        calc
          v ⟨((x : ℕ) + (q + 1) * d) % n, Nat.mod_lt _ hn⟩
              = v ⟨((((x : ℕ) + q * d) % n) + d) % n, Nat.mod_lt _ hn⟩ := by
                congr 1; exact Fin.ext hassoc
          _ = v ⟨((x : ℕ) + q * d) % n, Nat.mod_lt _ hn⟩ :=
                hstep_d ⟨((x : ℕ) + q * d) % n, Nat.mod_lt _ hn⟩
          _ = v x := ih x
    intro k
    let x₀ : Fin n := ⟨(k : ℕ) % d, Nat.lt_of_lt_of_le (Nat.mod_lt _ hd_pos) hd_le_n⟩
    have hkx : ((x₀ : ℕ) + ((k : ℕ) / d) * d) % n = (k : ℕ) := by
      change ((k : ℕ) % d + ((k : ℕ) / d) * d) % n = (k : ℕ)
      rw [Nat.mul_comm, Nat.mod_add_div, Nat.mod_eq_of_lt k.isLt]
    calc
      v k = v ⟨((x₀ : ℕ) + ((k : ℕ) / d) * d) % n, Nat.mod_lt _ hn⟩ := by
            congr 1; exact Fin.ext hkx.symm
      _ = v x₀ := hstep_qd ((k : ℕ) / d) x₀
  · intro hper
    ext j
    obtain ⟨k, rfl⟩ := ((TauCeti.cyclicShiftPerm n) ^ i).surjective j
    rw [wordRotate_apply, Equiv.symm_apply_apply, hper k,
      hper (((TauCeti.cyclicShiftPerm n) ^ i) k)]
    have hmod_i : ((k : ℕ) + i) % d = (k : ℕ) % d := by
      obtain ⟨c, hc⟩ := hd_dvd_i
      rw [hc, Nat.add_mul_mod_self_left]
    congr 1
    refine Fin.ext ?_
    dsimp only
    rw [cyclicShiftPerm_pow_apply_val, Nat.mod_mod_of_dvd _ hd_dvd_n, hmod_i]

/-- Canonical restriction–extension equivalence between length-`n` words (`n ≠ 0`) fixed by
`wordRotate n i` and arbitrary tuples `Fin (Nat.gcd n i) → α`. -/
def fixedByWordRotateEquiv (α : Type*) {n : ℕ} [NeZero n] (i : ℕ) :
    {v : Fin n → α // wordRotate n i v = v} ≃ (Fin (Nat.gcd n i) → α) where
  toFun v j := v.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt
    (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n i))⟩
  invFun w :=
    ⟨fun k ↦ w ⟨(k : ℕ) % Nat.gcd n i,
        Nat.mod_lt _ (Nat.gcd_pos_of_pos_left i (NeZero.pos n))⟩,
      (wordRotate_eq_self_iff_mod_gcd i _).mpr fun k ↦ by
        congr 1
        refine Fin.ext ?_
        exact (Nat.mod_mod _ _).symm⟩
  left_inv v := Subtype.ext <| funext fun k ↦
      ((wordRotate_eq_self_iff_mod_gcd i v.val).mp v.property k).symm
  right_inv w := funext fun j ↦ by
    dsimp only
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)

@[simp, grind =]
theorem fixedByWordRotateEquiv_apply {α : Type*} {n : ℕ} [NeZero n] (i : ℕ)
    (v : {v : Fin n → α // wordRotate n i v = v}) (j : Fin (Nat.gcd n i)) :
    fixedByWordRotateEquiv α i v j =
      v.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt
        (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n i))⟩ :=
  rfl

@[simp, grind =]
theorem fixedByWordRotateEquiv_symm_apply {α : Type*} {n : ℕ} [NeZero n] (i : ℕ)
    (w : Fin (Nat.gcd n i) → α) (k : Fin n) :
    ((fixedByWordRotateEquiv α i).symm w).val k =
      w ⟨(k : ℕ) % Nat.gcd n i, Nat.mod_lt _ (Nat.gcd_pos_of_pos_left i (NeZero.pos n))⟩ :=
  rfl

/-- Over a finite alphabet `α` with `n ≠ 0`, the number of length-`n` words fixed by
`wordRotate n i` equals `Fintype.card α ^ Nat.gcd n i`. -/
theorem card_fixedByWordRotate {α : Type*} [Fintype α] {n : ℕ} [NeZero n] (i : ℕ)
    [Fintype {v : Fin n → α // wordRotate n i v = v}] :
    Fintype.card {v : Fin n → α // wordRotate n i v = v} = Fintype.card α ^ Nat.gcd n i := by
  rw [Fintype.card_congr (fixedByWordRotateEquiv α i), Fintype.card_fun, Fintype.card_fin]

end FixedPoints

namespace Nat

/-- For `0 < n` and `d ∣ n`, the number of integers `i ∈ [1, n]` with `Nat.gcd n i = d` equals
`Nat.totient (n / d)`. -/
theorem card_filter_Icc_gcd_eq_totient {n : ℕ} (hn : 0 < n) {d : ℕ} (hd : d ∣ n) :
    ((Finset.Icc 1 n).filter (fun i ↦ Nat.gcd n i = d)).card = Nat.totient (n / d) := by
  rw [Nat.totient_div_of_dvd hd]
  symm
  refine Finset.card_bij (fun k _ ↦ if k = 0 then n else k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    split_ifs with hk0
    · subst hk0
      rw [Nat.gcd_zero_right] at hk
      exact ⟨⟨hn, le_rfl⟩, by rw [Nat.gcd_self, hk.2]⟩
    · exact ⟨⟨Nat.pos_of_ne_zero hk0, hk.1.le⟩, hk.2⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    split_ifs at heq <;> omega
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi
    rcases eq_or_lt_of_le hi.1.2 with rfl | hilt
    · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, ?_⟩, by simp⟩
      rw [Nat.gcd_zero_right]
      simpa only [Nat.gcd_self] using hi.2
    · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, hi.2⟩, ?_⟩
      have hne0 : i ≠ 0 := by omega
      simp [hne0]

/-- For `0 < n`, any `r : ℕ`, and `d ∣ n`, the number of integers `i ∈ [1, r * n]` with
`Nat.gcd n i = d` equals `r * Nat.totient (n / d)`. -/
theorem card_filter_Icc_gcd_eq_mul_totient {n : ℕ} (hn : 0 < n) (r : ℕ) {d : ℕ} (hd : d ∣ n) :
    ((Finset.Icc 1 (r * n)).filter (fun i ↦ Nat.gcd n i = d)).card =
      r * Nat.totient (n / d) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hunion : Finset.Icc 1 ((r + 1) * n) =
        Finset.Icc 1 (r * n) ∪ Finset.Icc (r * n + 1) (r * n + n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hmul : (r + 1) * n = r * n + n := Nat.succ_mul r n
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (r * n)).filter (fun i ↦ Nat.gcd n i = d))
        ((Finset.Icc (r * n + 1) (r * n + n)).filter (fun i ↦ Nat.gcd n i = d)) := by
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
      omega
    have hshift : ((Finset.Icc (r * n + 1) (r * n + n)).filter (fun i ↦ Nat.gcd n i = d)).card =
        ((Finset.Icc 1 n).filter (fun j ↦ Nat.gcd n j = d)).card := by
      symm
      refine Finset.card_bij (fun j _ ↦ r * n + j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.gcd_rec n (r * n + j), Nat.mul_add_mod_self_right, ← Nat.gcd_rec n j, hj.2]
      · intro j₁ _ j₂ _ heq
        omega
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_Icc] at hi
        refine ⟨i - r * n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
          by omega⟩
        have heq_i : r * n + (i - r * n) = i := by omega
        rw [← heq_i, Nat.gcd_rec n (r * n + (i - r * n)), Nat.mul_add_mod_self_right,
          ← Nat.gcd_rec n (i - r * n)] at hi
        exact hi.2
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hshift,
      card_filter_Icc_gcd_eq_totient hn hd, Nat.succ_mul]

/-- For `0 < n` and `0 < r`, the image of `Finset.Icc 1 (r * n)` under `Nat.gcd n` equals
`n.divisors`. -/
theorem image_Icc_gcd_eq_divisors {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (Finset.Icc 1 (r * n)).image (Nat.gcd n) = n.divisors := by
  ext d
  simp only [Finset.mem_image, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨Nat.gcd_dvd_left n i, hn.ne'⟩
  · rintro ⟨hd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    have hd_le_n : d ≤ n := Nat.le_of_dvd hn hd
    have hn_le_rn : n ≤ r * n := Nat.le_mul_of_pos_left n hr
    exact ⟨d, ⟨hd_pos, hd_le_n.trans hn_le_rn⟩, Nat.gcd_eq_right hd⟩

end Nat

/-! ### Burnside–Moreau–MacMahon necklace enumeration and specializations -/

section MoreauEnumeration

open scoped Necklace

private lemma sum_range_pow_gcd_eq_sum_Icc {n : ℕ} (hn : 0 < n) (q : ℕ) :
    (∑ k ∈ Finset.range n, q ^ Nat.gcd n k) = ∑ i ∈ Finset.Icc 1 n, q ^ Nat.gcd n i := by
  refine Finset.sum_bij (fun k _ ↦ if k = 0 then n else k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    split_ifs with hk0
    · exact ⟨hn, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero hk0, hk.le⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    split_ifs at heq <;> omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rcases eq_or_lt_of_le hi.2 with rfl | hilt
    · exact ⟨0, Finset.mem_range.mpr hn, by simp⟩
    · refine ⟨i, Finset.mem_range.mpr hilt, ?_⟩
      have hne0 : i ≠ 0 := by omega
      simp [hne0]
  · intro k _
    split_ifs with hk0
    · subst hk0
      rw [Nat.gcd_zero_right, Nat.gcd_self]
    · rfl

/-- **Burnside–Moreau–MacMahon multiplicative necklace identity**: for any finite alphabet `α` and
any positive length `0 < n`,
`Fintype.card (Necklace α n) * n = ∑ d ∈ n.divisors, φ(n / d) * Fintype.card α ^ d`. -/
theorem card_necklace_mul_eq {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n) :
    Fintype.card (Necklace α n) * n =
      ∑ d ∈ n.divisors, Nat.totient (n / d) * Fintype.card α ^ d := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hburn :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (G := Multiplicative (ZMod n)) (X := Fin n → α)
  have horb :
      Fintype.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod n)) (Fin n → α)) =
        Fintype.card (Necklace α n) :=
    Fintype.card_congr (Necklace.equivOrbitQuotient α n).symm
  have hgrp : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card n]
  rw [horb, hgrp] at hburn
  rw [← hburn]
  set q := Fintype.card α
  have hfix : (∑ g : Multiplicative (ZMod n), Fintype.card (MulAction.fixedBy (Fin n → α) g)) =
      ∑ g : Multiplicative (ZMod n), q ^ Nat.gcd n g.toAdd.val := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    exact card_fixedByWordRotate g.toAdd.val
  rw [hfix]
  have hzmod_range : (∑ g : Multiplicative (ZMod n), q ^ Nat.gcd n g.toAdd.val) =
      ∑ k ∈ Finset.range n, q ^ Nat.gcd n k := by
    rw [← Multiplicative.toAdd.sum_comp]
    refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
      (fun _ _ _ _ h ↦ ZMod.val_injective n h) ?_ (fun _ _ ↦ rfl)
    intro k hk
    exact ⟨(k : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
  rw [hzmod_range, sum_range_pow_gcd_eq_sum_Icc hn q]
  have hmaps : ∀ i ∈ Finset.Icc 1 n, Nat.gcd n i ∈ n.divisors := fun i _ ↦
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n i, hn.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hconst : (∑ i ∈ (Finset.Icc 1 n).filter (fun i ↦ Nat.gcd n i = d), q ^ Nat.gcd n i) =
      ((Finset.Icc 1 n).filter (fun i ↦ Nat.gcd n i = d)).card * q ^ d := by
    calc
      (∑ i ∈ (Finset.Icc 1 n).filter (fun i ↦ Nat.gcd n i = d), q ^ Nat.gcd n i)
          = ∑ _i ∈ (Finset.Icc 1 n).filter (fun i ↦ Nat.gcd n i = d), q ^ d := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [(Finset.mem_filter.mp hi).2]
      _ = ((Finset.Icc 1 n).filter (fun i ↦ Nat.gcd n i = d)).card * q ^ d := by
            rw [Finset.sum_const, smul_eq_mul]
  rw [hconst, Nat.card_filter_Icc_gcd_eq_totient hn (Nat.dvd_of_mem_divisors hd)]

/-- **Moreau totient-power divisibility**: for every `0 < n` and every `q : ℕ`, `n` divides
`∑ d ∈ n.divisors, Nat.totient (n / d) * q ^ d`. -/
theorem Nat.dvd_sum_totient_div_mul_pow {n : ℕ} (hn : 0 < n) (q : ℕ) :
    n ∣ ∑ d ∈ n.divisors, Nat.totient (n / d) * q ^ d := by
  have h := card_necklace_mul_eq (α := Fin q) hn
  rw [Fintype.card_fin] at h
  exact ⟨Fintype.card (Necklace (Fin q) n), by rw [← h, mul_comm]⟩

/-- **Burnside–Moreau–MacMahon necklace formula (`ℕ`)**: for any finite alphabet `α` and `0 < n`,
`Fintype.card (Necklace α n) = (∑ d ∈ n.divisors, φ(n / d) * Fintype.card α ^ d) / n`
(where the division by `n` is exact by `Nat.dvd_sum_totient_div_mul_pow`). -/
theorem card_necklace_eq_nat {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n) :
    Fintype.card (Necklace α n) =
      (∑ d ∈ n.divisors, Nat.totient (n / d) * Fintype.card α ^ d) / n := by
  rw [← card_necklace_mul_eq hn, Nat.mul_div_cancel _ hn]

/-- **Burnside–Moreau–MacMahon necklace formula (`ℚ`)**: for any finite alphabet `α` and `0 < n`,
`(Fintype.card (Necklace α n) : ℚ) = (1 / n) * ∑ d ∈ n.divisors, φ(n / d) * |α| ^ d`. -/
theorem card_necklace_eq_rat {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n) :
    (Fintype.card (Necklace α n) : ℚ) =
      (1 / (n : ℚ)) *
        ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℚ) * (Fintype.card α : ℚ) ^ d := by
  have h := congrArg (Nat.cast (R := ℚ)) (card_necklace_mul_eq (α := α) hn)
  push_cast at h
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [one_div, ← h, mul_comm, mul_assoc, mul_inv_cancel₀ hn0, mul_one]

/-- **Prime-length necklace count**: for any prime `p` and finite alphabet `α`,
`Fintype.card (Necklace α p) = (Fintype.card α ^ p + (p - 1) * Fintype.card α) / p`. -/
theorem card_necklace_prime {α : Type*} [Fintype α] {p : ℕ} (hp : p.Prime) :
    Fintype.card (Necklace α p) = (Fintype.card α ^ p + (p - 1) * Fintype.card α) / p := by
  rw [card_necklace_eq_nat hp.pos, hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_one,
    Nat.totient_prime hp, Nat.div_self hp.pos, Nat.totient_one, pow_one, one_mul, add_comm]

/-- There are exactly `6` binary necklaces of length `4` (`0000`, `0001`, `0011`, `0101`, `0111`,
`1111`). -/
theorem card_necklace_fin_two_four : Fintype.card (Necklace (Fin 2) 4) = 6 := by
  rw [card_necklace_eq_nat (by decide), Fintype.card_fin]
  decide

/-- There are exactly `15` necklaces of length `2` over a `5`-letter alphabet (`5` monochromatic
and `10` dichromatic classes). -/
theorem card_necklace_fin_five_two : Fintype.card (Necklace (Fin 5) 2) = 15 := by
  rw [card_necklace_prime Nat.prime_two, Fintype.card_fin]
  decide

/-- Non-vacuity witness on `Necklace (Fin 2) 4`: the words `0100` and `0010` determine the same
necklace class. -/
theorem necklace_mk_fin_two_four_eq :
    Necklace.mk (fun i : Fin 4 ↦ if i.val = 1 then (1 : Fin 2) else 0) =
      Necklace.mk (fun i : Fin 4 ↦ if i.val = 2 then (1 : Fin 2) else 0) := by
  decide

/-- Non-tautology witness on `Necklace (Fin 2) 4`: the alternating word `0101` and the block word
`0011` determine distinct necklace classes. -/
theorem necklace_mk_fin_two_four_ne :
    Necklace.mk (fun i : Fin 4 ↦ if i.val % 2 = 1 then (1 : Fin 2) else 0) ≠
      Necklace.mk (fun i : Fin 4 ↦ if 2 ≤ i.val then (1 : Fin 2) else 0) := by
  decide

end MoreauEnumeration
