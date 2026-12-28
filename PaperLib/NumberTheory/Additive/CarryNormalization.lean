module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-b Digit Cubes, Positional Evaluation, and Carry Normalization

This module develops the foundational arithmetic and linear-algebraic theory of base-$b$ digit
cubes, big-endian positional evaluation on `Fin n → ℤ`, right-to-left carry propagation, and carry
normalization over `ℤ`:

- **Digit cubes (`PaperLib.Int.digitCube`, `PaperLib.Int.digitCubeFinset`)**: the hypercube
  $\{v \in \mathbb{Z}^n : 0 \le v_i < b\}$ as a `Set (Fin n → ℤ)` and as an explicit `Finset` of
  cardinality $b^n$, together with coordinatewise difference bounds in `Set.Icc (1 - b) (b - 1)`.
- **Positional evaluation (`PaperLib.Int.positionalEval`)**: the $\mathbb{Z}$-linear map
  $x \mapsto \sum_{i = 0}^{n - 1} x_i b^{n - 1 - i}$, range bounds on `digitCube b n`, injectivity
  on `digitCube b n`, existence of canonical representations on $[0, b^n)$, and the bundled
  equivalences `PaperLib.Int.digitCubeEquivIco` and `PaperLib.Int.digitCubeEquivFin`.
- **Carry propagation and normalization (`PaperLib.Int.rightCarry`, `PaperLib.Int.nextCarry`,
  `PaperLib.Int.carryIn`, `PaperLib.Int.carryOut`, `PaperLib.Int.carryNormalize`,
  `PaperLib.Int.carryDiff`)**: recursive right-to-left carry sequences, incoming/outgoing carries,
  carry normalization $(u_i + c_{\mathrm{in}, i}) \bmod b$, telescoping evaluation
  $\mathrm{positionalEval}_b(u^{\mathrm{norm}} - u) = -c_n b^n$, congruence modulo $b^n$ in
  `ZMod`, Euclidean remainder identity, uniqueness characterizations, and injectivity of
  $v \mapsto \mathrm{carryDiff}_b(b^k \cdot v)$ on `digitCube b n` for $k \ge 1$.

## Main declarations

- `PaperLib.Int.digitCube`, `PaperLib.Int.digitCube_def`, `PaperLib.Int.mem_digitCube_iff`,
  `PaperLib.Int.digitCube_nonempty`, `PaperLib.Int.sub_mem_Icc_of_mem_digitCube`.
- `PaperLib.Int.digitCubeFinset`, `PaperLib.Int.digitCubeFinset_def`,
  `PaperLib.Int.mem_digitCubeFinset_iff`, `PaperLib.Int.coe_digitCubeFinset`,
  `PaperLib.Int.card_digitCubeFinset`.
- `PaperLib.Int.positionalEval`, `PaperLib.Int.positionalEval_def`,
  `PaperLib.Int.positionalEval_apply`, `PaperLib.Int.positionalEval_nonneg_of_mem_digitCube`,
  `PaperLib.Int.positionalEval_lt_pow_of_mem_digitCube`,
  `PaperLib.Int.positionalEval_injOn_digitCube`,
  `PaperLib.Int.exists_mem_digitCube_positionalEval_eq`,
  `PaperLib.Int.digitCubeEquivIco`, `PaperLib.Int.digitCubeEquivIco_apply`,
  `PaperLib.Int.positionalEval_digitCubeEquivIco_symm`,
  `PaperLib.Int.digitCubeEquivIco_symm_apply_positionalEval`,
  `PaperLib.Int.digitCubeEquivFin`.
- `PaperLib.Int.rightCarry`, `PaperLib.Int.rightCarry_zero`, `PaperLib.Int.rightCarry_succ`.
- `PaperLib.Int.nextCarry`, `PaperLib.Int.nextCarry_def`, `PaperLib.Int.nextCarry_of_lt`,
  `PaperLib.Int.nextCarry_of_ge`.
- `PaperLib.Int.carryIn`, `PaperLib.Int.carryIn_def`, `PaperLib.Int.carryOut`,
  `PaperLib.Int.carryOut_def`, `PaperLib.Int.carryOut_eq_ediv`,
  `PaperLib.Int.carryIn_eq_nextCarry_carryOut`, `PaperLib.Int.carryOut_eq_ediv_nextCarry`,
  `PaperLib.Int.mul_carryOut_le_and_lt`.
- `PaperLib.Int.carryNormalize`, `PaperLib.Int.carryNormalize_def`,
  `PaperLib.Int.carryNormalize_apply`, `PaperLib.Int.carryNormalize_apply_eq_sub`,
  `PaperLib.Int.carryNormalize_mem_digitCube`,
  `PaperLib.Int.carryNormalize_eq_self_of_mem_digitCube`.
- `PaperLib.Int.carryDiff`, `PaperLib.Int.carryDiff_def`, `PaperLib.Int.carryDiff_apply`,
  `PaperLib.Int.carryDiff_apply_eq`, `PaperLib.Int.positionalEval_carryDiff`,
  `PaperLib.Int.positionalEval_carryNormalize_sub`,
  `PaperLib.Int.zmod_positionalEval_carryNormalize`,
  `PaperLib.Int.positionalEval_carryNormalize_eq_emod`,
  `PaperLib.Int.positionalEval_carryNormalize_unique`,
  `PaperLib.Int.carryNormalize_eq_digitCubeEquivIco_symm`,
  `PaperLib.Int.carryOut_eq_iff`, `PaperLib.Int.carryDiff_eq_iff`.
- `PaperLib.Int.carryOut_pow_smul`, `PaperLib.Int.injOn_carryDiff_pow_smul`.

## References

* Håkon Kolderup, *A symmetry approach to number tricks*, arXiv:2509.04487 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Int

/-! ### 1. Digit Cubes and Finset Enumeration -/

/-- The base-`b` digit cube in `Fin n → ℤ`, consisting of all vectors `v` whose coordinates
satisfy `0 ≤ v i ∧ v i < b`. -/
@[expose] def digitCube (b : ℤ) (n : ℕ) : Set (Fin n → ℤ) :=
  {v | ∀ i, 0 ≤ v i ∧ v i < b}

/-- Definitional equality for `PaperLib.Int.digitCube`. -/
theorem digitCube_def (b : ℤ) (n : ℕ) :
    digitCube b n = {v | ∀ i, 0 ≤ v i ∧ v i < b} :=
  rfl

/-- Membership characterization for `PaperLib.Int.digitCube`. -/
@[grind =]
theorem mem_digitCube_iff {b : ℤ} {n : ℕ} {v : Fin n → ℤ} :
    v ∈ digitCube b n ↔ ∀ i, 0 ≤ v i ∧ v i < b :=
  Iff.rfl

/-- For any positive base `b : ℤ` and length `n`, `digitCube b n` is nonempty, witnessed by `0`. -/
theorem digitCube_nonempty {b : ℤ} (hb : 0 < b) (n : ℕ) : (digitCube b n).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, hb⟩⟩

/-- Coordinatewise difference of two vectors in `digitCube b n` lies in `Set.Icc (1 - b) (b - 1)`.
-/
theorem sub_mem_Icc_of_mem_digitCube {b : ℤ} {n : ℕ} {u v : Fin n → ℤ}
    (hu : u ∈ digitCube b n) (hv : v ∈ digitCube b n) (i : Fin n) :
    (u - v) i ∈ Set.Icc (1 - b) (b - 1) := by
  obtain ⟨hu0, hub⟩ := hu i
  obtain ⟨hv0, hvb⟩ := hv i
  rw [Pi.sub_apply]
  exact ⟨by omega, by omega⟩

/-- Finite enumeration of `digitCube (b : ℤ) n` as a `Finset (Fin n → ℤ)` mapped from
`Finset.univ : Finset (Fin n → Fin b)`. -/
@[expose] def digitCubeFinset (b n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ : Finset (Fin n → Fin b)).map
    ⟨fun f i ↦ (f i : ℤ),
      fun _ _ h ↦ funext fun i ↦ Fin.ext (Int.ofNat.inj (congr_fun h i))⟩

/-- Definitional equality for `PaperLib.Int.digitCubeFinset`. -/
theorem digitCubeFinset_def (b n : ℕ) :
    digitCubeFinset b n = (Finset.univ : Finset (Fin n → Fin b)).map
      ⟨fun f i ↦ (f i : ℤ),
        fun _ _ h ↦ funext fun i ↦ Fin.ext (Int.ofNat.inj (congr_fun h i))⟩ :=
  rfl

/-- Membership characterization for `PaperLib.Int.digitCubeFinset`. -/
@[grind =]
theorem mem_digitCubeFinset_iff {b n : ℕ} {v : Fin n → ℤ} :
    v ∈ digitCubeFinset b n ↔ ∀ i, 0 ≤ v i ∧ v i < b := by
  rw [digitCubeFinset_def, Finset.mem_map]
  constructor
  · rintro ⟨f, _, rfl⟩ i
    exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (f i).isLt⟩
  · intro hv
    refine ⟨fun i ↦ ⟨(v i).toNat, ?_⟩, Finset.mem_univ _, funext fun i ↦ ?_⟩
    · have h0 := (hv i).1
      have hb := (hv i).2
      omega
    · exact Int.toNat_of_nonneg (hv i).1

/-- Coercion of `digitCubeFinset b n` to `Set (Fin n → ℤ)` equals `digitCube (b : ℤ) n`. -/
@[simp]
theorem coe_digitCubeFinset (b n : ℕ) :
    (digitCubeFinset b n : Set (Fin n → ℤ)) = digitCube (b : ℤ) n := by
  ext v
  simp [mem_digitCube_iff, mem_digitCubeFinset_iff]

/-- Cardinality of `digitCubeFinset b n` equals `b ^ n`. -/
@[simp]
theorem card_digitCubeFinset (b n : ℕ) : (digitCubeFinset b n).card = b ^ n := by
  simp [digitCubeFinset_def]

/-! ### 2. Positional Evaluation and Digit-Cube Equivalences -/

/-- Big-endian base-`b` positional evaluation `∑ i : Fin n, x i * b ^ (n - 1 - i.val)` as a
`ℤ`-linear map `(Fin n → ℤ) →ₗ[ℤ] ℤ`. -/
@[expose] def positionalEval (b : ℤ) (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ i : Fin n, x i * b ^ (n - 1 - i.val)
  map_add' x y := by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [mul_assoc, Finset.mul_sum]

/-- Definitional equality for the underlying function of `PaperLib.Int.positionalEval`. -/
theorem positionalEval_def (b : ℤ) (n : ℕ) :
    (positionalEval b n : (Fin n → ℤ) → ℤ) =
      fun x ↦ ∑ i : Fin n, x i * b ^ (n - 1 - i.val) :=
  rfl

/-- Evaluation formula for `PaperLib.Int.positionalEval`. -/
@[simp, grind =]
theorem positionalEval_apply (b : ℤ) (n : ℕ) (x : Fin n → ℤ) :
    positionalEval b n x = ∑ i : Fin n, x i * b ^ (n - 1 - i.val) :=
  rfl

private lemma positionalEval_succ (b : ℤ) (n : ℕ) (x : Fin (n + 1) → ℤ) :
    positionalEval b (n + 1) x =
      positionalEval b n (x ∘ Fin.castSucc) * b + x (Fin.last n) := by
  rw [positionalEval_apply, Fin.sum_univ_castSucc, positionalEval_apply, Finset.sum_mul]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
    Function.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : 1 ≤ n - j.val := by omega
  have hexp : n - j.val = (n - 1 - j.val) + 1 := by omega
  rw [hexp, pow_succ]
  ring

private lemma positionalEval_bounds_aux {b : ℤ} (hb : 0 < b) :
    ∀ (n : ℕ) (v : Fin n → ℤ), v ∈ digitCube b n →
      0 ≤ positionalEval b n v ∧ positionalEval b n v < b ^ n
  | 0, v, _ => by simp
  | n + 1, v, hv => by
    have hv' : v ∘ Fin.castSucc ∈ digitCube b n := fun j ↦ hv (Fin.castSucc j)
    obtain ⟨h0, hlt⟩ := positionalEval_bounds_aux hb n (v ∘ Fin.castSucc) hv'
    obtain ⟨hlast0, hlastb⟩ := hv (Fin.last n)
    rw [positionalEval_succ]
    refine ⟨add_nonneg (mul_nonneg h0 hb.le) hlast0, ?_⟩
    have hmul : positionalEval b n (v ∘ Fin.castSucc) * b ≤ (b ^ n - 1) * b :=
      mul_le_mul_of_nonneg_right (by omega) hb.le
    have hpow : b ^ (n + 1) = b ^ n * b := pow_succ b n
    linarith

/-- Positional evaluation of any vector in `digitCube b n` is nonnegative. -/
theorem positionalEval_nonneg_of_mem_digitCube {b : ℤ} {n : ℕ} {v : Fin n → ℤ}
    (hv : v ∈ digitCube b n) : 0 ≤ positionalEval b n v := by
  cases n with
  | zero => simp
  | succ n =>
    have hb : 0 < b := lt_of_le_of_lt (hv 0).1 (hv 0).2
    exact (positionalEval_bounds_aux hb (n + 1) v hv).1

/-- Positional evaluation of any vector in `digitCube b n` is strictly less than `b ^ n`. -/
theorem positionalEval_lt_pow_of_mem_digitCube {b : ℤ} {n : ℕ} {v : Fin n → ℤ}
    (hv : v ∈ digitCube b n) : positionalEval b n v < b ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    have hb : 0 < b := lt_of_le_of_lt (hv 0).1 (hv 0).2
    exact (positionalEval_bounds_aux hb (n + 1) v hv).2

private lemma eq_zero_of_positionalEval_eq_zero {b : ℤ} (hb : 0 < b) :
    ∀ (n : ℕ) (w : Fin n → ℤ), (∀ i, w i ∈ Set.Icc (1 - b) (b - 1)) →
      positionalEval b n w = 0 → w = 0
  | 0, w, _, _ => funext fun i ↦ i.elim0
  | n + 1, w, hw, heval => by
    rw [positionalEval_succ] at heval
    obtain ⟨hlo, hhi⟩ := hw (Fin.last n)
    have hdvd : b ∣ w (Fin.last n) :=
      ⟨-positionalEval b n (w ∘ Fin.castSucc), by linarith⟩
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by nlinarith
    have hlast0 : w (Fin.last n) = 0 := by rw [hq, hq0, mul_zero]
    rw [hlast0, add_zero] at heval
    have hpref0 : positionalEval b n (w ∘ Fin.castSucc) = 0 :=
      (mul_eq_zero.mp heval).resolve_right hb.ne'
    have hw' : w ∘ Fin.castSucc = 0 :=
      eq_zero_of_positionalEval_eq_zero hb n (w ∘ Fin.castSucc)
        (fun j ↦ hw (Fin.castSucc j)) hpref0
    funext i
    refine Fin.lastCases hlast0 (fun j ↦ congr_fun hw' j) i

/-- Base-`b` positional evaluation is injective on `digitCube b n`. -/
theorem positionalEval_injOn_digitCube (b : ℤ) (n : ℕ) :
    Set.InjOn (positionalEval b n) (digitCube b n) := by
  intro u hu v hv huv
  cases n with
  | zero => exact funext fun i ↦ i.elim0
  | succ n =>
    have hb : 0 < b := lt_of_le_of_lt (hu 0).1 (hu 0).2
    have hw_sub : positionalEval b (n + 1) (u - v) = 0 := by
      rw [map_sub, huv, sub_self]
    have hw0 := eq_zero_of_positionalEval_eq_zero hb (n + 1) (u - v)
      (sub_mem_Icc_of_mem_digitCube hu hv) hw_sub
    exact sub_eq_zero.mp hw0

/-- Every integer `m` with `0 ≤ m < b ^ n` (`0 < b`) is the positional evaluation of some vector
in `digitCube b n`. -/
theorem exists_mem_digitCube_positionalEval_eq {b : ℤ} (hb : 0 < b) :
    ∀ (n : ℕ) {m : ℤ}, 0 ≤ m → m < b ^ n →
      ∃ v ∈ digitCube b n, positionalEval b n v = m
  | 0, m, hm0, hmb => by
    have hm : m = 0 := by simp at hmb; omega
    exact ⟨0, fun i ↦ i.elim0, by simp [hm]⟩
  | n + 1, m, hm0, hmb => by
    have hdiv_nonneg : 0 ≤ m / b := Int.ediv_nonneg hm0 hb.le
    have hdiv_lt : m / b < b ^ n := by
      have hdecomp : b * (m / b) + m % b = m := Int.mul_ediv_add_emod m b
      have hmod0 : 0 ≤ m % b := Int.emod_nonneg m hb.ne'
      have hpow : b ^ (n + 1) = b * b ^ n := pow_succ' b n
      nlinarith
    obtain ⟨v', hv', hval'⟩ := exists_mem_digitCube_positionalEval_eq hb n hdiv_nonneg hdiv_lt
    refine ⟨Fin.lastCases (m % b) v', ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using ⟨Int.emod_nonneg m hb.ne', Int.emod_lt_of_pos m hb⟩
      · intro j
        simpa using hv' j
    · rw [positionalEval_succ]
      have hcomp : Fin.lastCases (m % b) v' ∘ Fin.castSucc = v' := by
        ext j
        simp
      rw [hcomp, Fin.lastCases_last, hval', mul_comm, Int.mul_ediv_add_emod]

/-- Equivalence between `digitCube b n` and `{m : ℤ // 0 ≤ m ∧ m < b ^ n}` for `1 < b`. -/
noncomputable def digitCubeEquivIco (b : ℤ) (hb : 1 < b) (n : ℕ) :
    digitCube b n ≃ {m : ℤ // 0 ≤ m ∧ m < b ^ n} where
  toFun v :=
    ⟨positionalEval b n v.val,
      positionalEval_nonneg_of_mem_digitCube v.property,
      positionalEval_lt_pow_of_mem_digitCube v.property⟩
  invFun m :=
    ⟨Classical.choose (exists_mem_digitCube_positionalEval_eq
      (by omega) n m.property.1 m.property.2),
      (Classical.choose_spec
        (exists_mem_digitCube_positionalEval_eq (by omega) n m.property.1 m.property.2)).1⟩
  left_inv v := by
    ext i
    have hspec := Classical.choose_spec
      (exists_mem_digitCube_positionalEval_eq (by omega) n
        (positionalEval_nonneg_of_mem_digitCube v.property)
        (positionalEval_lt_pow_of_mem_digitCube v.property))
    exact congr_fun (positionalEval_injOn_digitCube b n hspec.1 v.property hspec.2) i
  right_inv m := by
    ext
    exact (Classical.choose_spec
      (exists_mem_digitCube_positionalEval_eq (by omega) n m.property.1 m.property.2)).2

/-- Coercion to `ℤ` of `digitCubeEquivIco b hb n v` equals `positionalEval b n v.1`. -/
@[simp]
theorem digitCubeEquivIco_apply (b : ℤ) (hb : 1 < b) (n : ℕ) (v : digitCube b n) :
    (digitCubeEquivIco b hb n v : ℤ) = positionalEval b n v.val := by
  rfl

/-- Applying `positionalEval b n` to `(digitCubeEquivIco b hb n).symm m` recovers `m.1`. -/
theorem positionalEval_digitCubeEquivIco_symm (b : ℤ) (hb : 1 < b) (n : ℕ)
    (m : {m : ℤ // 0 ≤ m ∧ m < b ^ n}) :
    positionalEval b n ((digitCubeEquivIco b hb n).symm m).val = m.val := by
  simpa only [digitCubeEquivIco_apply] using
    congrArg Subtype.val ((digitCubeEquivIco b hb n).apply_symm_apply m)

/-- Applying `(digitCubeEquivIco b hb n).symm` to the positional evaluation of `v ∈ digitCube b n`
recovers `v`. -/
theorem digitCubeEquivIco_symm_apply_positionalEval {b : ℤ} (hb : 1 < b) {n : ℕ}
    {v : Fin n → ℤ} (hv : v ∈ digitCube b n) :
    ((digitCubeEquivIco b hb n).symm
      ⟨positionalEval b n v,
        positionalEval_nonneg_of_mem_digitCube hv,
        positionalEval_lt_pow_of_mem_digitCube hv⟩ : Fin n → ℤ) = v :=
  congrArg Subtype.val ((digitCubeEquivIco b hb n).symm_apply_apply ⟨v, hv⟩)

/-- Equivalence between `digitCube (b : ℤ) n` and `Fin (b ^ n)` for a natural base `b > 1`. -/
noncomputable def digitCubeEquivFin (b : ℕ) (hb : 1 < b) (n : ℕ) :
    digitCube (b : ℤ) n ≃ Fin (b ^ n) :=
  (digitCubeEquivIco (b : ℤ) (by exact_mod_cast hb) n).trans
    { toFun := fun m ↦ ⟨m.val.toNat, by
        have h0 := m.property.1
        have hlt : m.val < ((b ^ n : ℕ) : ℤ) := by exact_mod_cast m.property.2
        omega⟩
      invFun := fun k ↦ ⟨(k.val : ℤ), Nat.cast_nonneg _, by exact_mod_cast k.isLt⟩
      left_inv := fun ⟨m, hm0, hmb⟩ ↦ Subtype.ext (Int.toNat_of_nonneg hm0)
      right_inv := fun ⟨k, hk⟩ ↦ Fin.ext (Int.toNat_natCast k) }

/-! ### 3. Right-to-Left Carry Propagation and Carry Normalization -/

/-- Recursive right-to-left carry sequence `rightCarry b u m` for `u : Fin n → ℤ` in base `b`. -/
@[expose] def rightCarry (b : ℤ) {n : ℕ} (u : Fin n → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 =>
    if h : m < n then
      (u ⟨n - 1 - m, by omega⟩ + rightCarry b u m) / b
    else 0

/-- Initial carry `rightCarry b u 0` is `0`. -/
@[simp]
theorem rightCarry_zero (b : ℤ) {n : ℕ} (u : Fin n → ℤ) : rightCarry b u 0 = 0 :=
  rfl

/-- Recursive step for `PaperLib.Int.rightCarry`. -/
theorem rightCarry_succ (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (m : ℕ) :
    rightCarry b u (m + 1) =
      if h : m < n then
        (u ⟨n - 1 - m, by omega⟩ + rightCarry b u m) / b
      else 0 :=
  rfl

/-- Shifted carry lookup `nextCarry k i`, returning `k (i + 1)` if `i.val + 1 < n` and `0`
otherwise. -/
@[expose] def nextCarry {n : ℕ} (k : Fin n → ℤ) (i : Fin n) : ℤ :=
  if h : i.val + 1 < n then k ⟨i.val + 1, h⟩ else 0

/-- Definitional equality for `PaperLib.Int.nextCarry`. -/
theorem nextCarry_def {n : ℕ} (k : Fin n → ℤ) (i : Fin n) :
    nextCarry k i = if h : i.val + 1 < n then k ⟨i.val + 1, h⟩ else 0 :=
  rfl

/-- Value of `nextCarry k i` when `i.val + 1 < n`. -/
@[simp]
theorem nextCarry_of_lt {n : ℕ} {k : Fin n → ℤ} {i : Fin n} (h : i.val + 1 < n) :
    nextCarry k i = k ⟨i.val + 1, h⟩ := by
  simp [nextCarry, h]

/-- Value of `nextCarry k i` at the rightmost position `n ≤ i.val + 1`. -/
@[simp]
theorem nextCarry_of_ge {n : ℕ} {k : Fin n → ℤ} {i : Fin n} (h : n ≤ i.val + 1) :
    nextCarry k i = 0 := by
  simp [nextCarry, Nat.not_lt.mpr h]

/-- Incoming carry `carryIn b u i` into position `i` from the right. -/
@[expose] def carryIn (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) : ℤ :=
  rightCarry b u (n - 1 - i.val)

/-- Definitional equality for `PaperLib.Int.carryIn`. -/
theorem carryIn_def (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    carryIn b u i = rightCarry b u (n - 1 - i.val) :=
  rfl

/-- Outgoing carry `carryOut b u i` leaving position `i` to the left. -/
@[expose] def carryOut (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) : ℤ :=
  rightCarry b u (n - i.val)

/-- Definitional equality for `PaperLib.Int.carryOut`. -/
theorem carryOut_def (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    carryOut b u i = rightCarry b u (n - i.val) :=
  rfl

/-- Expresses `carryOut b u i` as `(u i + carryIn b u i) / b`. -/
theorem carryOut_eq_ediv (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    carryOut b u i = (u i + carryIn b u i) / b := by
  have hi : i.val < n := i.isLt
  have hsub : n - i.val = (n - 1 - i.val) + 1 := by omega
  have hm : n - 1 - i.val < n := by omega
  rw [carryOut_def, hsub, rightCarry_succ]
  simp only [hm, ↓reduceDIte, carryIn_def]
  have hidx : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rw [hidx]

/-- Incoming carry at position `i` equals `nextCarry (carryOut b u) i`. -/
theorem carryIn_eq_nextCarry_carryOut (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    carryIn b u i = nextCarry (carryOut b u) i := by
  by_cases h : i.val + 1 < n
  · rw [nextCarry_of_lt h, carryIn_def, carryOut_def]
    congr 1
    simp
    omega
  · have hge : n ≤ i.val + 1 := Nat.not_lt.mp h
    have h0 : n - 1 - i.val = 0 := by omega
    rw [nextCarry_of_ge hge, carryIn_def, h0, rightCarry_zero]

/-- Expresses `carryOut b u i` via `nextCarry (carryOut b u) i`. -/
theorem carryOut_eq_ediv_nextCarry (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    carryOut b u i = (u i + nextCarry (carryOut b u) i) / b := by
  rw [carryOut_eq_ediv, carryIn_eq_nextCarry_carryOut]

/-- Euclidean division bounds for `carryOut b u i` when `0 < b`:
`b * carryOut b u i ≤ u i + nextCarry (carryOut b u) i < b * carryOut b u i + b`. -/
theorem mul_carryOut_le_and_lt {b : ℤ} (hb : 0 < b) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    b * carryOut b u i ≤ u i + nextCarry (carryOut b u) i ∧
      u i + nextCarry (carryOut b u) i < b * carryOut b u i + b := by
  rw [carryOut_eq_ediv_nextCarry]
  set x := u i + nextCarry (carryOut b u) i
  have hdecomp : b * (x / b) + x % b = x := Int.mul_ediv_add_emod x b
  have hmod0 : 0 ≤ x % b := Int.emod_nonneg x hb.ne'
  have hmodb : x % b < b := Int.emod_lt_of_pos x hb
  omega

/-- Base-`b` carry-normalized digit vector `carryNormalize b u : Fin n → ℤ`, whose `i`-th
entry is `(u i + carryIn b u i) % b`. -/
@[expose] def carryNormalize (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) : ℤ :=
  (u i + carryIn b u i) % b

/-- Definitional equality for `PaperLib.Int.carryNormalize`. -/
theorem carryNormalize_def (b : ℤ) {n : ℕ} (u : Fin n → ℤ) :
    carryNormalize b u = fun i ↦ (u i + carryIn b u i) % b :=
  rfl

/-- Coordinate evaluation of `PaperLib.Int.carryNormalize`. -/
@[simp, grind =]
theorem carryNormalize_apply (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    carryNormalize b u i = (u i + carryIn b u i) % b :=
  rfl

/-- Expresses `carryNormalize b u i` in terms of `nextCarry (carryOut b u) i` and
`carryOut b u i`. -/
theorem carryNormalize_apply_eq_sub (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    carryNormalize b u i = u i + nextCarry (carryOut b u) i - b * carryOut b u i := by
  rw [carryNormalize_apply, carryIn_eq_nextCarry_carryOut, carryOut_eq_ediv_nextCarry]
  set x := u i + nextCarry (carryOut b u) i
  have hdecomp : b * (x / b) + x % b = x := Int.mul_ediv_add_emod x b
  omega

/-- For any positive base `b`, `carryNormalize b u` lies in `digitCube b n`. -/
theorem carryNormalize_mem_digitCube {b : ℤ} (hb : 0 < b) {n : ℕ} (u : Fin n → ℤ) :
    carryNormalize b u ∈ digitCube b n := by
  intro i
  rw [carryNormalize_apply]
  exact ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩

private lemma rightCarry_eq_zero_of_mem_digitCube {b : ℤ} {n : ℕ} {u : Fin n → ℤ}
    (hu : u ∈ digitCube b n) : ∀ m : ℕ, rightCarry b u m = 0
  | 0 => rightCarry_zero b u
  | m + 1 => by
    rw [rightCarry_succ]
    split_ifs with h
    · rw [rightCarry_eq_zero_of_mem_digitCube hu m, add_zero]
      obtain ⟨h0, hb⟩ := hu ⟨n - 1 - m, by omega⟩
      exact Int.ediv_eq_zero_of_lt h0 hb
    · rfl

/-- Carry normalization fixes every vector already in `digitCube b n`. -/
theorem carryNormalize_eq_self_of_mem_digitCube {b : ℤ} {n : ℕ} {u : Fin n → ℤ}
    (hu : u ∈ digitCube b n) : carryNormalize b u = u := by
  ext i
  rw [carryNormalize_apply, carryIn_def, rightCarry_eq_zero_of_mem_digitCube hu, add_zero]
  obtain ⟨h0, hb⟩ := hu i
  exact Int.emod_eq_of_lt h0 hb

/-! ### 4. Carry Difference, Telescoping Identity, and Uniqueness -/

/-- Carry-difference vector `carryDiff b u = carryNormalize b u - u`. -/
@[expose] def carryDiff (b : ℤ) {n : ℕ} (u : Fin n → ℤ) : Fin n → ℤ :=
  carryNormalize b u - u

/-- Definitional equality for `PaperLib.Int.carryDiff`. -/
theorem carryDiff_def (b : ℤ) {n : ℕ} (u : Fin n → ℤ) :
    carryDiff b u = carryNormalize b u - u :=
  rfl

/-- Coordinate evaluation of `PaperLib.Int.carryDiff`. -/
@[simp, grind =]
theorem carryDiff_apply (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    carryDiff b u i = carryNormalize b u i - u i :=
  rfl

/-- Expresses `carryDiff b u i` as `nextCarry (carryOut b u) i - b * carryOut b u i`. -/
theorem carryDiff_apply_eq (b : ℤ) {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    carryDiff b u i = nextCarry (carryOut b u) i - b * carryOut b u i := by
  rw [carryDiff_apply, carryNormalize_apply_eq_sub]
  ring

private lemma positionalEval_carryCoboundary (b : ℤ) :
    ∀ (n : ℕ) (k : Fin n → ℤ),
      positionalEval b n (fun i ↦ nextCarry k i - b * k i) =
        if h : 0 < n then - k ⟨0, h⟩ * b ^ n else 0
  | 0, k => by simp
  | n + 1, k => by
    rw [positionalEval_apply, Fin.sum_univ_succ]
    set k' : Fin n → ℤ := fun j ↦ k j.succ
    have hnext_succ : ∀ j : Fin n, nextCarry k j.succ = nextCarry k' j := by
      intro j
      by_cases hj : j.val + 1 < n
      · have hj' : j.succ.val + 1 < n + 1 := by simp; omega
        rw [nextCarry_of_lt hj', nextCarry_of_lt hj]
        rfl
      · have hge : n ≤ j.val + 1 := Nat.not_lt.mp hj
        have hge' : n + 1 ≤ j.succ.val + 1 := by simp; omega
        rw [nextCarry_of_ge hge', nextCarry_of_ge hge]
    have htail :
        (∑ j : Fin n, (nextCarry k j.succ - b * k j.succ) * b ^ (n + 1 - 1 - j.succ.val)) =
          positionalEval b n (fun j ↦ nextCarry k' j - b * k' j) := by
      rw [positionalEval_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hnext_succ j, show n + 1 - 1 - j.succ.val = n - 1 - j.val by simp; omega]
    rw [htail, positionalEval_carryCoboundary b n k']
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Nat.succ_pos, dite_true]
    cases n with
    | zero =>
      simp [nextCarry_of_ge]
      ring
    | succ m =>
      have h0 : (0 : Fin (m + 2)).val + 1 < m + 2 := by simp
      rw [nextCarry_of_lt h0]
      simp only [Nat.succ_pos, dite_true]
      have hidx : (⟨(0 : Fin (m + 2)).val + 1, h0⟩ : Fin (m + 2)) =
          (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).succ :=
        Fin.ext rfl
      have hzero : (0 : Fin (m + 2)) = ⟨0, Nat.succ_pos (m + 1)⟩ := rfl
      rw [hidx, ← hzero]
      simp only [k', pow_succ]
      ring

/-- Telescoping evaluation identity for `PaperLib.Int.carryDiff`:
`positionalEval b n (carryDiff b u) = - rightCarry b u n * b ^ n`. -/
theorem positionalEval_carryDiff (b : ℤ) {n : ℕ} (u : Fin n → ℤ) :
    positionalEval b n (carryDiff b u) = - rightCarry b u n * b ^ n := by
  have hfun : carryDiff b u = fun i ↦ nextCarry (carryOut b u) i - b * carryOut b u i :=
    funext (carryDiff_apply_eq b u)
  rw [hfun, positionalEval_carryCoboundary]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_pos, dite_true]
    rw [carryOut_def, Nat.sub_zero]

/-- Difference between the positional evaluations of `carryNormalize b u` and `u`. -/
theorem positionalEval_carryNormalize_sub (b : ℤ) {n : ℕ} (u : Fin n → ℤ) :
    positionalEval b n (carryNormalize b u) - positionalEval b n u =
      - rightCarry b u n * b ^ n := by
  rw [← map_sub, ← carryDiff_def, positionalEval_carryDiff]

/-- Carry normalization preserves positional evaluation modulo `b.natAbs ^ n` in `ZMod`. -/
theorem zmod_positionalEval_carryNormalize (b : ℤ) {n : ℕ} (u : Fin n → ℤ) :
    (positionalEval b n (carryNormalize b u) : ZMod (b.natAbs ^ n)) =
      (positionalEval b n u : ZMod (b.natAbs ^ n)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hsub : positionalEval b n u - positionalEval b n (carryNormalize b u) =
      rightCarry b u n * b ^ n := by
    linarith [positionalEval_carryNormalize_sub b u]
  rw [hsub]
  have hdvd : ((b.natAbs ^ n : ℕ) : ℤ) ∣ b ^ n := by
    rw [← Int.natAbs_pow b n]
    exact Int.natAbs_dvd.mpr dvd_rfl
  exact hdvd.mul_left _

/-- For a positive base `b`, `positionalEval b n (carryNormalize b u)` equals
`positionalEval b n u % b ^ n`. -/
theorem positionalEval_carryNormalize_eq_emod {b : ℤ} (hb : 0 < b) {n : ℕ} (u : Fin n → ℤ) :
    positionalEval b n (carryNormalize b u) = positionalEval b n u % b ^ n := by
  have hmem := carryNormalize_mem_digitCube hb u
  have h0 := positionalEval_nonneg_of_mem_digitCube hmem
  have hlt := positionalEval_lt_pow_of_mem_digitCube hmem
  have hz := zmod_positionalEval_carryNormalize b u
  rw [ZMod.intCast_eq_intCast_iff'] at hz
  have hcast : ((b.natAbs ^ n : ℕ) : ℤ) = b ^ n := by
    rw [Nat.cast_pow, Int.natAbs_of_nonneg hb.le]
  rw [hcast, Int.emod_eq_of_lt h0 hlt] at hz
  exact hz

/-- Uniqueness characterization of `carryNormalize b u`: if `v ∈ digitCube b n` and
`positionalEval b n v = positionalEval b n u % b ^ n`, then `v = carryNormalize b u`. -/
theorem positionalEval_carryNormalize_unique {b : ℤ} (hb : 0 < b) {n : ℕ}
    {u v : Fin n → ℤ} (hv : v ∈ digitCube b n)
    (heval : positionalEval b n v = positionalEval b n u % b ^ n) :
    v = carryNormalize b u := by
  refine positionalEval_injOn_digitCube b n hv (carryNormalize_mem_digitCube hb u) ?_
  rw [heval, positionalEval_carryNormalize_eq_emod hb u]

/-- Identifies `carryNormalize b u` with the inverse image of `positionalEval b n u % b ^ n`
under `digitCubeEquivIco b hb n`. -/
theorem carryNormalize_eq_digitCubeEquivIco_symm {b : ℤ} (hb : 1 < b) {n : ℕ}
    (u : Fin n → ℤ) :
    carryNormalize b u =
      ((digitCubeEquivIco b hb n).symm
        ⟨positionalEval b n u % b ^ n,
          Int.emod_nonneg _ (pow_pos (by omega) n).ne',
          Int.emod_lt_of_pos _ (pow_pos (by omega) n)⟩ : Fin n → ℤ) := by
  set m : {m : ℤ // 0 ≤ m ∧ m < b ^ n} :=
    ⟨positionalEval b n u % b ^ n,
      Int.emod_nonneg _ (pow_pos (by omega) n).ne',
      Int.emod_lt_of_pos _ (pow_pos (by omega) n)⟩
  exact (positionalEval_carryNormalize_unique (by omega)
    ((digitCubeEquivIco b hb n).symm m).property
    (positionalEval_digitCubeEquivIco_symm b hb n m)).symm

private lemma ediv_eq_of_mul_le_lt {b x q : ℤ} (hb : 0 < b) (hle : b * q ≤ x)
    (hlt : x < b * q + b) : x / b = q := by
  have hmod : (x - b * q) % b = x - b * q := Int.emod_eq_of_lt (by omega) (by omega)
  have hdecomp : b * (x / b) + x % b = x := Int.mul_ediv_add_emod x b
  have hmod_eq : x % b = x - b * q := by
    have h1 : (x - b * q) % b = x % b := by
      rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
    rw [← h1, hmod]
  nlinarith

private lemma carryOut_eq_of_forall_le_lt {b : ℤ} (hb : 0 < b) {n : ℕ} (u k : Fin n → ℤ)
    (hk : ∀ i : Fin n, b * k i ≤ u i + nextCarry k i ∧ u i + nextCarry k i < b * k i + b) :
    ∀ (m : ℕ) (i : Fin n), n - 1 - i.val = m → carryOut b u i = k i
  | 0, i, hm => by
    have hge : n ≤ i.val + 1 := by omega
    rw [carryOut_eq_ediv_nextCarry, nextCarry_of_ge hge, add_zero]
    obtain ⟨hle, hlt⟩ := hk i
    rw [nextCarry_of_ge hge, add_zero] at hle hlt
    exact ediv_eq_of_mul_le_lt hb hle hlt
  | m + 1, i, hm => by
    have hi1 : i.val + 1 < n := by omega
    let i' : Fin n := ⟨i.val + 1, hi1⟩
    have hm' : n - 1 - i'.val = m := by simp [i']; omega
    have hind : carryOut b u i' = k i' := carryOut_eq_of_forall_le_lt hb u k hk m i' hm'
    rw [carryOut_eq_ediv_nextCarry, nextCarry_of_lt hi1, hind]
    obtain ⟨hle, hlt⟩ := hk i
    rw [nextCarry_of_lt hi1] at hle hlt
    exact ediv_eq_of_mul_le_lt hb hle hlt

/-- Uniqueness characterization of `carryOut b u`: for `0 < b`, `carryOut b u = k` if and only
if `b * k i ≤ u i + nextCarry k i < b * k i + b` for every `i : Fin n`. -/
theorem carryOut_eq_iff {b : ℤ} (hb : 0 < b) {n : ℕ} (u k : Fin n → ℤ) :
    carryOut b u = k ↔
      ∀ i : Fin n,
        b * k i ≤ u i + nextCarry k i ∧ u i + nextCarry k i < b * k i + b := by
  constructor
  · rintro rfl i
    exact mul_carryOut_le_and_lt hb u i
  · intro hk
    ext i
    exact carryOut_eq_of_forall_le_lt hb u k hk (n - 1 - i.val) i rfl

/-- Uniqueness characterization of `carryDiff b u`: for `0 < b`, `carryDiff b u = d` if and only
if `u + d ∈ digitCube b n` and `d` has the form `d i = nextCarry k i - b * k i` for some
`k : Fin n → ℤ`. -/
theorem carryDiff_eq_iff {b : ℤ} (hb : 0 < b) {n : ℕ} (u d : Fin n → ℤ) :
    carryDiff b u = d ↔
      u + d ∈ digitCube b n ∧
        ∃ k : Fin n → ℤ, ∀ i : Fin n, d i = nextCarry k i - b * k i := by
  constructor
  · rintro rfl
    refine ⟨?_, carryOut b u, carryDiff_apply_eq b u⟩
    have hsum : u + carryDiff b u = carryNormalize b u := by
      ext i
      simp [carryDiff_apply]
    rw [hsum]
    exact carryNormalize_mem_digitCube hb u
  · rintro ⟨hud, k, hk⟩
    have hcarry : carryOut b u = k := by
      rw [carryOut_eq_iff hb]
      intro i
      obtain ⟨h0, hlt⟩ := hud i
      simp only [Pi.add_apply, hk i] at h0 hlt
      omega
    ext i
    rw [carryDiff_apply_eq, hcarry, hk i]

/-! ### 5. Carry Propagation Under Base-Power Scaling -/

private lemma sum_range_mul_base (b : ℤ) {n k : ℕ} (hk : 1 ≤ k) (v : Fin n → ℤ) (i M : ℕ)
    (hi : i < n) (hMk : M ≤ k - 1) (hMn : M ≤ n - 1 - i) :
    b * (∑ j ∈ Finset.range (M + 1),
        if h : i + j < n then b ^ (k - 1 - j) * v ⟨i + j, h⟩ else 0) =
      b ^ k * v ⟨i, hi⟩ +
        ∑ j ∈ Finset.range M,
          if h : i + 1 + j < n then b ^ (k - 1 - j) * v ⟨i + 1 + j, h⟩ else 0 := by
  rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
  have hlast : i + 0 < n := by simpa using hi
  simp only [hlast, ↓reduceDIte, Nat.sub_zero]
  have hidx0 : (⟨i + 0, hlast⟩ : Fin n) = ⟨i, hi⟩ := Fin.ext (Nat.add_zero i)
  rw [hidx0]
  have h0_eq : b * (b ^ (k - 1) * v ⟨i, hi⟩) = b ^ k * v ⟨i, hi⟩ := by
    have hpow : b ^ k = b * b ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow, mul_assoc]
  rw [add_comm, h0_eq]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjM : j < M := Finset.mem_range.mp hj
  have hij1 : i + (j + 1) < n := by omega
  have hij2 : i + 1 + j < n := by omega
  simp only [hij1, hij2, ↓reduceDIte]
  have hexp : k - 1 - j = (k - 1 - (j + 1)) + 1 := by omega
  have hidx : (⟨i + (j + 1), hij1⟩ : Fin n) = ⟨i + 1 + j, hij2⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx, hexp, pow_succ']
  ring

/-- Exact carry-out formula when scaling a digit vector `v ∈ digitCube b n` by `b ^ k`
(`1 < b`, `1 ≤ k`). -/
theorem carryOut_pow_smul {b : ℤ} (hb : 1 < b) {n k : ℕ} (hk : 1 ≤ k)
    {v : Fin n → ℤ} (hv : v ∈ digitCube b n) (i : Fin n) :
    carryOut b ((b ^ k) • v) i =
      ∑ j ∈ Finset.range (min (n - 1 - i.val) (k - 1) + 1),
        if h : i.val + j < n then b ^ (k - 1 - j) * v ⟨i.val + j, h⟩ else 0 := by
  let s : Fin n → ℤ := fun p ↦
    ∑ j ∈ Finset.range (min (n - 1 - p.val) (k - 1) + 1),
      if h : p.val + j < n then b ^ (k - 1 - j) * v ⟨p.val + j, h⟩ else 0
  change carryOut b ((b ^ k) • v) i = s i
  suffices h : carryOut b ((b ^ k) • v) = s by rw [h]
  rw [carryOut_eq_iff (by omega)]
  intro p
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hcase : n - 1 - p.val ≤ k - 1
  · have hmin : min (n - 1 - p.val) (k - 1) = n - 1 - p.val := Nat.min_eq_left hcase
    have hmul := sum_range_mul_base b hk v p.val (n - 1 - p.val) p.isLt hcase le_rfl
    have hp_eq : (⟨p.val, p.isLt⟩ : Fin n) = p := Fin.ext rfl
    rw [hp_eq] at hmul
    have hs_eq : s p =
        ∑ j ∈ Finset.range ((n - 1 - p.val) + 1),
          if h : p.val + j < n then b ^ (k - 1 - j) * v ⟨p.val + j, h⟩ else 0 := by
      simp [s, hmin]
    rw [hs_eq]
    by_cases hp1 : p.val + 1 < n
    · have hmin' : min (n - 1 - (p.val + 1)) (k - 1) = n - 1 - (p.val + 1) :=
        Nat.min_eq_left (by omega)
      have hsucc_eq : (n - 1 - (p.val + 1)) + 1 = n - 1 - p.val := by omega
      have hnext : nextCarry s p =
          ∑ j ∈ Finset.range (n - 1 - p.val),
            if h : p.val + 1 + j < n then b ^ (k - 1 - j) * v ⟨p.val + 1 + j, h⟩ else 0 := by
        rw [nextCarry_of_lt hp1]
        simp [s, hmin', hsucc_eq]
      rw [hnext, ← hmul]
      refine ⟨by linarith, by linarith⟩
    · have hge : n ≤ p.val + 1 := Nat.not_lt.mp hp1
      have h0 : n - 1 - p.val = 0 := by omega
      rw [nextCarry_of_ge hge, add_zero]
      rw [h0, Finset.range_zero, Finset.sum_empty, add_zero] at hmul
      rw [h0, ← hmul]
      refine ⟨by linarith, by linarith⟩
  · have hcase' : k - 1 < n - 1 - p.val := Nat.not_le.mp hcase
    have hmin : min (n - 1 - p.val) (k - 1) = k - 1 := Nat.min_eq_right hcase'.le
    have hmul := sum_range_mul_base b hk v p.val (k - 1) p.isLt le_rfl hcase'.le
    have hp_eq : (⟨p.val, p.isLt⟩ : Fin n) = p := Fin.ext rfl
    rw [hp_eq] at hmul
    have hs_eq : s p =
        ∑ j ∈ Finset.range ((k - 1) + 1),
          if h : p.val + j < n then b ^ (k - 1 - j) * v ⟨p.val + j, h⟩ else 0 := by
      simp [s, hmin]
    have hp1 : p.val + 1 < n := by omega
    have hmin' : min (n - 1 - (p.val + 1)) (k - 1) = k - 1 :=
      Nat.min_eq_right (by omega)
    have hnext : nextCarry s p =
        (∑ j ∈ Finset.range (k - 1),
          if h : p.val + 1 + j < n then b ^ (k - 1 - j) * v ⟨p.val + 1 + j, h⟩ else 0) +
          v ⟨p.val + k, by omega⟩ := by
      rw [nextCarry_of_lt hp1]
      simp only [s, hmin']
      rw [Finset.sum_range_succ]
      have hpk : p.val + 1 + (k - 1) < n := by omega
      simp only [hpk, ↓reduceDIte]
      have hexp0 : k - 1 - (k - 1) = 0 := Nat.sub_self _
      have hidx : (⟨p.val + 1 + (k - 1), hpk⟩ : Fin n) = ⟨p.val + k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hexp0, pow_zero, one_mul, hidx]
    obtain ⟨hv0, hvb⟩ := hv ⟨p.val + k, by omega⟩
    rw [hs_eq, hnext]
    refine ⟨by linarith, by linarith⟩

/-- For any base `b > 1`, length `n`, and shift `k ≥ 1`, the map
`v ↦ carryDiff b ((b ^ k) • v)` is injective on `digitCube b n`. -/
theorem injOn_carryDiff_pow_smul {b : ℤ} (hb : 1 < b) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Set.InjOn (fun v : Fin n → ℤ ↦ carryDiff b ((b ^ k) • v)) (digitCube b n) := by
  intro u hu v hv huv
  have hnorm_eq : carryNormalize b ((b ^ k) • u) - carryNormalize b ((b ^ k) • v) =
      (b ^ k) • (u - v) := by
    ext i
    have hi := congr_fun huv i
    simp only [carryDiff_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    linarith
  have hmem_u : carryNormalize b ((b ^ k) • u) ∈ digitCube b n :=
    carryNormalize_mem_digitCube (by omega) ((b ^ k) • u)
  have hmem_v : carryNormalize b ((b ^ k) • v) ∈ digitCube b n :=
    carryNormalize_mem_digitCube (by omega) ((b ^ k) • v)
  have hpow_ge : b ≤ b ^ k := le_self_pow₀ (by omega) (by omega)
  ext i
  obtain ⟨hlo, hhi⟩ := sub_mem_Icc_of_mem_digitCube hmem_u hmem_v i
  rw [hnorm_eq] at hlo hhi
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hlo hhi
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle1 : u i - v i ≤ -1 := by omega
    nlinarith
  · have hge1 : 1 ≤ u i - v i := by omega
    nlinarith

/-- The natural-number index assigned by `digitCubeEquivFin` is the positional evaluation. -/
theorem digitCubeEquivFin_apply_val (b : ℕ) (hb : 1 < b) (n : ℕ)
    (v : digitCube (b : ℤ) n) :
    (digitCubeEquivFin b hb n v : ℕ) = (positionalEval (b : ℤ) n v.val).toNat := by
  rfl

/-- The assigned finite index, viewed in `ℤ`, is the positional evaluation without truncation. -/
theorem digitCubeEquivFin_apply_int (b : ℕ) (hb : 1 < b) (n : ℕ)
    (v : digitCube (b : ℤ) n) :
    ((digitCubeEquivFin b hb n v : ℕ) : ℤ) = positionalEval (b : ℤ) n v.val := by
  rw [digitCubeEquivFin_apply_val]
  exact Int.toNat_of_nonneg (positionalEval_nonneg_of_mem_digitCube v.property)

/-- Evaluating the digit vector represented by a finite index recovers that index as an integer. -/
theorem positionalEval_digitCubeEquivFin_symm (b : ℕ) (hb : 1 < b) (n : ℕ)
    (m : Fin (b ^ n)) :
    positionalEval (b : ℤ) n ((digitCubeEquivFin b hb n).symm m).val = (m : ℕ) := by
  exact (digitCubeEquivFin_apply_int b hb n ((digitCubeEquivFin b hb n).symm m)).symm.trans
    (congrArg (fun i : Fin (b ^ n) ↦ ((i : ℕ) : ℤ))
      ((digitCubeEquivFin b hb n).apply_symm_apply m))

end PaperLib.Int
