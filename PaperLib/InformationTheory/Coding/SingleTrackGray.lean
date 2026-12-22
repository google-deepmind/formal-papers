module

public import PaperLib.Combinatorics.Words.Necklace
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
# Single-Track Gray Codes, Necklace Tables, and Self-Dual Block Tables

This module develops the combinatorial coding theory of cyclic Gray codes and single-track Gray
codes (STGCs) over arbitrary alphabets `α` and residue rings `ZMod m` under standard Lean axioms.
Following Hiltgen, Paterson, and Brandestini (1996) and Schwartz and Etzion (1999) together with
the uniform-step `m`-ary generalization, we formalize left cyclic word shifts, contiguous modular
block extraction, minimal cyclic period predicates, cyclic and single-track Gray codes,
full-period single-track Gray codes, the necklace-shift table construction, and the self-dual
block-extraction table construction (with binary and full-period specializations, a concrete
`m = 2, n = 2` full-period rotary witness, and a coprimality sharpness converse).

## Main declarations

* `InformationTheory.Coding.leftCyclicShift`, `InformationTheory.Coding.blockExtract`:
  `k`-step left cyclic word shift and length-`n` contiguous cyclic block extraction.
* `InformationTheory.Coding.HasMinimalPeriod`: minimal cyclic period `n` of `v : Fin n → α` and
  its period-lattice, proper-divisor, and `wordRotate` characterizations.
* `InformationTheory.Coding.IsGrayCode`, `InformationTheory.Coding.IsSingleTrackGrayCode`,
  `InformationTheory.Coding.IsFullPeriodSingleTrackGrayCode`: cyclic, single-track, and
  full-period single-track Gray codes, column-necklace characterization, and bijectivity.
* `InformationTheory.Coding.necklaceTable`, `InformationTheory.Coding.selfDualBlockTable`:
  the `n × r` necklace-shift table, the `(m * n) × r` self-dual block table, their STGC and
  full-period theorems, unit-step lemmas, `m = 2, n = 2` witness, and coprimality sharpness.

## References

* Tuvi Etzion, *Optimal Non-Binary Single-Track Gray Code*, arXiv:2607.13588 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace InformationTheory.Coding

/-! ### Left cyclic word shift and contiguous modular block extraction -/

section ShiftsAndBlocks

/-- The `k`-step left cyclic shift on length-`n` words `Fin n → α`, sending `v` to
`fun i ↦ v ⟨(i.1 + k) % n, _⟩` (and acting as the identity when `n = 0`). -/
def leftCyclicShift {α : Type*} (n k : ℕ) (v : Fin n → α) : Fin n → α :=
  fun i ↦ v ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Defining equation for `leftCyclicShift`. -/
theorem leftCyclicShift_def {α : Type*} (n k : ℕ) (v : Fin n → α) :
    leftCyclicShift n k v =
      fun i ↦ v ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl

/-- Coordinate evaluation of `leftCyclicShift n k v`. -/
@[simp, grind =]
theorem leftCyclicShift_apply {α : Type*} (n k : ℕ) (v : Fin n → α) (i : Fin n) :
    leftCyclicShift n k v i = v ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl

/-- Shifting a length-`n` word left by `0` steps returns the original word. -/
@[simp]
theorem leftCyclicShift_zero {α : Type*} (n : ℕ) (v : Fin n → α) :
    leftCyclicShift n 0 v = v := by ext i; simp [Nat.mod_eq_of_lt i.isLt]

/-- Shifting left by `k₁ + k₂` steps equals shifting left by `k₂` steps followed by `k₁` steps. -/
theorem leftCyclicShift_add {α : Type*} (n k₁ k₂ : ℕ) (v : Fin n → α) :
    leftCyclicShift n (k₁ + k₂) v = leftCyclicShift n k₁ (leftCyclicShift n k₂ v) := by
  ext i; simp only [leftCyclicShift_apply]
  exact congrArg v (Fin.ext (by dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]))

/-- Shifting a length-`n` word left by `n` steps returns the original word. -/
@[simp]
theorem leftCyclicShift_self {α : Type*} (n : ℕ) (v : Fin n → α) :
    leftCyclicShift n n v = v := by ext i; simp [Nat.mod_eq_of_lt i.isLt]

/-- Reducing the shift count modulo `n` leaves `leftCyclicShift` unchanged. -/
theorem leftCyclicShift_mod {α : Type*} (n k : ℕ) (v : Fin n → α) :
    leftCyclicShift n (k % n) v = leftCyclicShift n k v := by
  ext i; simp only [leftCyclicShift_apply]
  exact congrArg v (Fin.ext (by dsimp only; rw [Nat.add_mod_mod]))

private lemma leftCyclicShift_mul_self {α : Type*} (n q : ℕ) (v : Fin n → α) :
    leftCyclicShift n (n * q) v = v := by
  rw [← leftCyclicShift_mod, Nat.mul_mod_right, leftCyclicShift_zero]

private lemma cyclicShiftPerm_pow_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ k) i : ℕ) = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Left cyclic shift by `k` steps coincides with right cyclic rotation `wordRotate` by
`n - k % n` steps for every `n k : ℕ`. -/
theorem leftCyclicShift_eq_wordRotate {α : Type*} (n k : ℕ) (v : Fin n → α) :
    leftCyclicShift n k v = wordRotate n (n - k % n) v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn.ne'⟩
    ext i; rw [leftCyclicShift_apply, wordRotate_apply]; congr 1
    apply ((TauCeti.cyclicShiftPerm n) ^ (n - k % n)).injective
    rw [Equiv.apply_symm_apply]; apply Fin.ext; rw [cyclicShiftPerm_pow_val]; dsimp only
    rw [← Nat.add_mod_mod i.val k n, Nat.mod_add_mod, Nat.add_assoc,
      Nat.add_sub_of_le (Nat.mod_lt k hn).le, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma wordRotate_eq_leftCyclicShift {α : Type*} (n k : ℕ) (v : Fin n → α) :
    wordRotate n k v = leftCyclicShift n (n - k % n) v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · rw [leftCyclicShift_eq_wordRotate]
    rcases Nat.eq_zero_or_pos (k % n) with hk0 | hkpos
    · rw [hk0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, ← wordRotate_mod, hk0, wordRotate_zero,
        wordRotate_self]
    · rw [Nat.mod_eq_of_lt (Nat.sub_lt hn hkpos), Nat.sub_sub_self (Nat.mod_lt k hn).le,
        wordRotate_mod]

/-- Shifting a word left by `k` steps preserves its `Necklace` equivalence class. -/
@[simp]
theorem necklace_mk_leftCyclicShift {α : Type*} (n k : ℕ) (v : Fin n → α) :
    Necklace.mk (leftCyclicShift n k v) = Necklace.mk v := by
  rw [leftCyclicShift_eq_wordRotate, Necklace.mk_wordRotate]

private lemma necklace_mk_eq_mk_iff_leftCyclicShift {α : Type*} {n : ℕ} {u v : Fin n → α} :
    Necklace.mk u = Necklace.mk v ↔ ∃ k : ℕ, leftCyclicShift n k u = v := by
  rw [Necklace.mk_eq_mk_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨n - k % n, hk ▸ (wordRotate_eq_leftCyclicShift n k u).symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨n - k % n, hk ▸ (leftCyclicShift_eq_wordRotate n k u).symm⟩⟩

private lemma leftCyclicShift_injective {α : Type*} (n k : ℕ) :
    Function.Injective (leftCyclicShift (α := α) n k) := by
  intro u v huv
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim u v
  · have hinv : ∀ w : Fin n → α, leftCyclicShift n (n - k % n) (leftCyclicShift n k w) = w := by
      intro w
      rw [← leftCyclicShift_add, ← leftCyclicShift_mod, ← Nat.add_mod_mod,
        Nat.sub_add_cancel (Nat.mod_lt k hn).le, Nat.mod_self, leftCyclicShift_zero]
    rw [← hinv u, huv, hinv v]

private lemma hammingDist_leftCyclicShift {α : Type*} [DecidableEq α] (n k : ℕ)
    (u v : Fin n → α) :
    hammingDist (leftCyclicShift n k u) (leftCyclicShift n k v) = hammingDist u v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (leftCyclicShift 0 k u) u, Subsingleton.elim (leftCyclicShift 0 k v) v]
  · have : NeZero n := ⟨hn.ne'⟩
    let e : Equiv.Perm (Fin n) := (TauCeti.cyclicShiftPerm n) ^ k
    have he : ∀ (w : Fin n → α) (i : Fin n), leftCyclicShift n k w i = w (e i) := fun w i ↦
      congrArg w (Fin.ext (cyclicShiftPerm_pow_val k i).symm)
    simp only [hammingDist]
    refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [he u i, he v i] at hi
    · intro j hj; refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [he u (e.symm j), he v (e.symm j), e.apply_symm_apply]

/-- Contiguous cyclic block extraction of length `n` starting at offset `j` modulo `N` (`N ≠ 0`)
from a word `v : Fin N → α`. -/
def blockExtract {α : Type*} {N : ℕ} [NeZero N] (n j : ℕ) (v : Fin N → α) : Fin n → α :=
  fun t ↦ v ⟨(j + t.val) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Defining equation for `blockExtract`. -/
theorem blockExtract_def {α : Type*} {N : ℕ} [NeZero N] (n j : ℕ) (v : Fin N → α) :
    blockExtract n j v = fun t ↦ v ⟨(j + t.val) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl

/-- Coordinate evaluation of `blockExtract n j v`. -/
@[simp, grind =]
theorem blockExtract_apply {α : Type*} {N : ℕ} [NeZero N] (n j : ℕ) (v : Fin N → α) (t : Fin n) :
    blockExtract n j v t = v ⟨(j + t.val) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl

/-- Extracting a length-`n` block at offset `j + k` equals extracting at offset `j` after a
`k`-step left cyclic shift. -/
theorem blockExtract_add {α : Type*} {N : ℕ} [NeZero N] (n j k : ℕ) (v : Fin N → α) :
    blockExtract n (j + k) v = blockExtract n j (leftCyclicShift N k v) := by
  ext t; simp only [blockExtract_apply, leftCyclicShift_apply]
  exact congrArg v (Fin.ext (by dsimp only; rw [Nat.mod_add_mod]; ring_nf))

end ShiftsAndBlocks

/-! ### Minimal cyclic period of a finite word -/

section MinimalPeriod

/-- A length-`n` word `v : Fin n → α` has minimal cyclic period `n` if `0 < n` and no positive
shift `0 < d < n` fixes `v` under `leftCyclicShift`. -/
def HasMinimalPeriod {α : Type*} {n : ℕ} (v : Fin n → α) : Prop :=
  0 < n ∧ ∀ d : ℕ, 0 < d → d < n → leftCyclicShift n d v ≠ v

/-- Defining equation for `HasMinimalPeriod`. -/
theorem hasMinimalPeriod_def {α : Type*} {n : ℕ} (v : Fin n → α) :
    HasMinimalPeriod v = (0 < n ∧ ∀ d : ℕ, 0 < d → d < n → leftCyclicShift n d v ≠ v) := by rfl

/-- Unfolding equivalence for `HasMinimalPeriod`. -/
theorem hasMinimalPeriod_iff {α : Type*} {n : ℕ} {v : Fin n → α} :
    HasMinimalPeriod v ↔ 0 < n ∧ ∀ d : ℕ, 0 < d → d < n → leftCyclicShift n d v ≠ v := by rfl

/-- A word with minimal cyclic period `n` has positive length `0 < n`. -/
theorem HasMinimalPeriod.pos {α : Type*} {n : ℕ} {v : Fin n → α} (hv : HasMinimalPeriod v) :
    0 < n := hv.1

/-- If `v : Fin n → α` has minimal cyclic period `n`, then every shift `k : ℕ` fixing `v` under
`leftCyclicShift` is divisible by `n`. -/
theorem HasMinimalPeriod.dvd_of_leftCyclicShift_eq {α : Type*} {n : ℕ} {v : Fin n → α}
    (hv : HasMinimalPeriod v) {k : ℕ} (hk : leftCyclicShift n k v = v) :
    n ∣ k := by
  apply Nat.dvd_of_mod_eq_zero; by_contra hmod
  exact hv.2 _ (Nat.pos_of_ne_zero hmod) (Nat.mod_lt k hv.pos) (by rwa [leftCyclicShift_mod])

/-- Period-lattice characterization of `HasMinimalPeriod`: `v : Fin n → α` has minimal period `n`
if and only if `0 < n` and the shifts fixing `v` are precisely the multiples of `n`. -/
theorem hasMinimalPeriod_iff_dvd {α : Type*} {n : ℕ} {v : Fin n → α} :
    HasMinimalPeriod v ↔ 0 < n ∧ ∀ k : ℕ, leftCyclicShift n k v = v ↔ n ∣ k := by
  refine ⟨fun hv ↦ ⟨hv.pos, fun k ↦ ⟨hv.dvd_of_leftCyclicShift_eq, ?_⟩⟩, ?_⟩
  · rintro ⟨q, rfl⟩; exact leftCyclicShift_mul_self n q v
  · rintro ⟨hn, hdvd⟩
    exact ⟨hn, fun d hd_pos hd_lt heq ↦
      absurd (Nat.le_of_dvd hd_pos ((hdvd d).mp heq)) (not_le_of_gt hd_lt)⟩

private lemma leftCyclicShift_gcd_eq_self {α : Type*} {n : ℕ} (hn : 0 < n) {k : ℕ}
    {v : Fin n → α} (hk : leftCyclicShift n k v = v) :
    leftCyclicShift n (Nat.gcd n k) v = v := by
  have : NeZero n := ⟨hn.ne'⟩
  have hrot : wordRotate n (n - k % n) v = v := by rwa [← leftCyclicShift_eq_wordRotate]
  have hgcd_eq : Nat.gcd n (n - k % n) = Nat.gcd n k := by
    have hle : k % n ≤ n := (Nat.mod_lt k hn).le
    refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.dvd_mod_iff (Nat.gcd_dvd_left _ _)).mp ?_))
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_sub (Nat.gcd_dvd_left n k)
        ((Nat.dvd_mod_iff (Nat.gcd_dvd_left n k)).mpr (Nat.gcd_dvd_right n k))))
    have hsub := Nat.dvd_sub (Nat.gcd_dvd_left n (n - k % n)) (Nat.gcd_dvd_right n (n - k % n))
    rwa [Nat.sub_sub_self hle] at hsub
  have hper := (wordRotate_eq_self_iff_mod_gcd (n - k % n) v).mp hrot
  ext i; rw [leftCyclicShift_apply]
  let g := Nat.gcd n k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k hn
  have hg_dvd : g ∣ n := Nat.gcd_dvd_left n k
  have hper' : ∀ x : Fin n,
      v x = v ⟨x.val % g, Nat.lt_of_lt_of_le (Nat.mod_lt _ hg_pos) (Nat.le_of_dvd hn hg_dvd)⟩ :=
    fun x ↦ by simpa only [hgcd_eq] using hper x
  rw [hper' ⟨(i.val + g) % n, Nat.mod_lt _ hn⟩, hper' i]
  exact congrArg v (Fin.ext (by dsimp only; rw [Nat.mod_mod_of_dvd _ hg_dvd, Nat.add_mod_right]))

/-- Proper-divisor characterization of `HasMinimalPeriod`: `v : Fin n → α` has minimal period `n`
if and only if `0 < n` and `leftCyclicShift n d v ≠ v` for every proper divisor `d ∣ n` (`d < n`).
-/
theorem hasMinimalPeriod_iff_forall_dvd {α : Type*} {n : ℕ} {v : Fin n → α} :
    HasMinimalPeriod v ↔ 0 < n ∧ ∀ d : ℕ, d ∣ n → d < n → leftCyclicShift n d v ≠ v := by
  refine ⟨fun ⟨hn, h⟩ ↦ ⟨hn, fun d hd_dvd ↦ h d (Nat.pos_of_dvd_of_pos hd_dvd hn)⟩, ?_⟩
  rintro ⟨hn, hdvd⟩
  exact ⟨hn, fun d hd_pos hd_lt heq ↦ hdvd (Nat.gcd n d) (Nat.gcd_dvd_left n d)
    (Nat.lt_of_le_of_lt (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_right n d)) hd_lt)
    (leftCyclicShift_gcd_eq_self hn heq)⟩

/-- Equivalence between `HasMinimalPeriod` formulated via `leftCyclicShift` and via `wordRotate`.
-/
theorem hasMinimalPeriod_iff_wordRotate {α : Type*} {n : ℕ} {v : Fin n → α} :
    HasMinimalPeriod v ↔ 0 < n ∧ ∀ d : ℕ, 0 < d → d < n → wordRotate n d v ≠ v := by
  constructor <;> rintro ⟨hn, h⟩ <;> refine ⟨hn, fun d hd_pos hd_lt heq ↦ ?_⟩
  · rw [wordRotate_eq_leftCyclicShift, Nat.mod_eq_of_lt hd_lt] at heq
    exact h (n - d) (Nat.sub_pos_of_lt hd_lt) (Nat.sub_lt hn hd_pos) heq
  · rw [leftCyclicShift_eq_wordRotate, Nat.mod_eq_of_lt hd_lt] at heq
    exact h (n - d) (Nat.sub_pos_of_lt hd_lt) (Nat.sub_lt hn hd_pos) heq

end MinimalPeriod

/-! ### Cyclic Gray codes, single-track Gray codes, and full-period STGCs -/

section GrayCodes

/-- A sequence of `P` words `W : Fin P → Fin n → α` of length `n` over `α` is a cyclic Gray code
of period `P` if `0 < P`, all `P` codewords are pairwise distinct (`Function.Injective W`), and
every cyclically adjacent pair `(W i, W ((i + 1) mod P))` has Hamming distance `1`. -/
def IsGrayCode {α : Type*} {P n : ℕ} (W : Fin P → Fin n → α) : Prop :=
  0 < P ∧ Function.Injective W ∧
    ∀ i : Fin P,
      @hammingDist (Fin n) (fun _ ↦ α) inferInstance (fun _ ↦ Classical.decEq α)
        (W i) (W ⟨(i.val + 1) % P, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = 1

/-- Defining equation for `IsGrayCode`. -/
theorem isGrayCode_def {α : Type*} {P n : ℕ} (W : Fin P → Fin n → α) :
    IsGrayCode W =
      (0 < P ∧ Function.Injective W ∧
        ∀ i : Fin P,
          @hammingDist (Fin n) (fun _ ↦ α) inferInstance (fun _ ↦ Classical.decEq α)
            (W i) (W ⟨(i.val + 1) % P, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = 1) := by rfl

/-- Unfolding equivalence for `IsGrayCode` using any `[DecidableEq α]` instance on `α`. -/
theorem isGrayCode_iff {α : Type*} [DecidableEq α] {P n : ℕ} {W : Fin P → Fin n → α} :
    IsGrayCode W ↔
      0 < P ∧ Function.Injective W ∧
        ∀ i : Fin P,
          hammingDist (W i) (W ⟨(i.val + 1) % P, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = 1 := by
  rw [isGrayCode_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
  congr!

/-- A table `W : Fin P → Fin n → α` is a single-track Gray code (STGC) of period `P` and length
`n` if `W` is a cyclic Gray code and every column `t : Fin n` is a cyclic shift of column `0`. -/
def IsSingleTrackGrayCode {α : Type*} {P n : ℕ} (W : Fin P → Fin n → α) : Prop :=
  IsGrayCode W ∧
    ∀ t : Fin n, ∃ s : ℕ, ∀ i : Fin P,
      W i t = W ⟨(i.val +
          s) % P, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ ⟨0, Nat.zero_lt_of_lt t.isLt⟩

/-- Defining equation for `IsSingleTrackGrayCode`. -/
theorem isSingleTrackGrayCode_def {α : Type*} {P n : ℕ} (W : Fin P → Fin n → α) :
    IsSingleTrackGrayCode W = (IsGrayCode W ∧ ∀ t : Fin n, ∃ s : ℕ, ∀ i : Fin P,
      W i t = W ⟨(i.val + s) % P, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        ⟨0, Nat.zero_lt_of_lt t.isLt⟩) := by rfl

/-- Unfolding equivalence for `IsSingleTrackGrayCode`. -/
theorem isSingleTrackGrayCode_iff {α : Type*} {P n : ℕ} {W : Fin P → Fin n → α} :
    IsSingleTrackGrayCode W ↔ IsGrayCode W ∧ ∀ t : Fin n, ∃ s : ℕ, ∀ i : Fin P,
      W i t = W ⟨(i.val + s) % P, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        ⟨0, Nat.zero_lt_of_lt t.isLt⟩ := by rfl

/-- Necklace characterization of `IsSingleTrackGrayCode`: a cyclic Gray code `W` is single-track
if and only if every column defines the same `P`-bead `Necklace` as column `0`. -/
theorem isSingleTrackGrayCode_iff_necklace {α : Type*} {P n : ℕ} (W : Fin P → Fin n → α) :
    IsSingleTrackGrayCode W ↔ IsGrayCode W ∧ ∀ t : Fin n,
      Necklace.mk (fun i ↦ W i t) = Necklace.mk (fun i ↦ W i ⟨0, Nat.zero_lt_of_lt t.isLt⟩) := by
  rw [isSingleTrackGrayCode_iff]; refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [eq_comm, necklace_mk_eq_mk_iff_leftCyclicShift]
  exact exists_congr fun _ ↦ by simp [funext_iff, eq_comm]

/-- A single-track Gray code `W : Fin P → Fin n → α` over a finite alphabet `α` has full period if
`P = Fintype.card α ^ n`. -/
def IsFullPeriodSingleTrackGrayCode {α : Type*} [Fintype α] {P n : ℕ}
    (W : Fin P → Fin n → α) : Prop := IsSingleTrackGrayCode W ∧ P = Fintype.card α ^ n

/-- Defining equation for `IsFullPeriodSingleTrackGrayCode`. -/
theorem isFullPeriodSingleTrackGrayCode_def {α : Type*} [Fintype α] {P n : ℕ}
    (W : Fin P → Fin n → α) :
    IsFullPeriodSingleTrackGrayCode W = (IsSingleTrackGrayCode W ∧ P = Fintype.card α ^ n) := by
  rfl

/-- Unfolding equivalence for `IsFullPeriodSingleTrackGrayCode`. -/
theorem isFullPeriodSingleTrackGrayCode_iff {α : Type*} [Fintype α] {P n : ℕ}
    {W : Fin P → Fin n → α} :
    IsFullPeriodSingleTrackGrayCode W ↔ IsSingleTrackGrayCode W ∧ P = Fintype.card α ^ n := by rfl

/-- Every full-period single-track Gray code enumerates all words in `Fin n → α` bijectively. -/
theorem IsFullPeriodSingleTrackGrayCode.bijective {α : Type*} [Fintype α] {P n : ℕ}
    {W : Fin P → Fin n → α} (h : IsFullPeriodSingleTrackGrayCode W) :
    Function.Bijective W := by
  rw [Fintype.bijective_iff_injective_and_card]; exact ⟨h.1.1.2.1, by simp [h.2]⟩

end GrayCodes

/-! ### Necklace-shift table construction (Hiltgen–Paterson–Brandestini) -/

section NecklaceTable

private lemma div_mod_add_mul_mod {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (idx u : ℕ) :
    ((idx + u * r) % (N * r)) / r = (idx / r + u) % N ∧
      ((idx + u * r) % (N * r)) % r = idx % r := by
  have hmod_lt : idx % r < r := Nat.mod_lt idx hr
  set q' := (idx / r + u) % N
  have hdecomp : idx + u * r = (N * r) * ((idx / r + u) / N) + (r * q' + idx % r) := by
    have h1 := Nat.div_add_mod idx r
    have h2 : N * ((idx / r + u) / N) + q' = idx / r + u := Nat.div_add_mod (idx / r + u) N
    calc idx + u * r = (r * (idx / r) + idx % r) + u * r := by congr 1; exact h1.symm
      _ = r * (idx / r + u) + idx % r := by ring
      _ = r * (N * ((idx / r + u) / N) + q') + idx % r := by congr 2; exact h2.symm
      _ = (N * r) * ((idx / r + u) / N) + (r * q' + idx % r) := by ring
  have hrem_lt : r * q' + idx % r < N * r := by
    calc r * q' + idx % r < r * q' + r := Nat.add_lt_add_left hmod_lt _
      _ = (q' + 1) * r := by ring
      _ ≤ N * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt (Nat.mod_lt _ hN))
  rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  exact ⟨by rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hmod_lt, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]⟩

private lemma div_mod_succ_of_rem_lt {N r idx : ℕ} (hr : 0 < r) (hidx : idx < N * r)
    (hrem : idx % r + 1 < r) :
    ((idx + 1) % (N * r)) / r = idx / r ∧ ((idx + 1) % (N * r)) % r = idx % r + 1 := by
  have hq_lt : idx / r < N := (Nat.div_lt_iff_lt_mul hr).mpr hidx
  have hidx_eq := Nat.div_add_mod idx r
  have hlt : idx + 1 < N * r := by
    calc idx + 1 = r * (idx / r) + (idx % r + 1) := by omega
      _ < (idx / r + 1) * r := by linarith
      _ ≤ N * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hq_lt)
  rw [Nat.mod_eq_of_lt hlt, show idx + 1 = r * (idx / r) + (idx % r + 1) by omega]
  exact ⟨by rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hrem, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]⟩

private lemma div_mod_succ_of_rem_last {N r idx : ℕ} (hr : 0 < r) (hidx : idx < N * r)
    (hrem : ¬ idx % r + 1 < r) :
    ((idx + 1) % (N * r)) / r = (idx / r + 1) % N ∧ ((idx + 1) % (N * r)) % r = 0 := by
  have hq_lt : idx / r < N := (Nat.div_lt_iff_lt_mul hr).mpr hidx
  have hrem_lt : idx % r < r := Nat.mod_lt idx hr
  have hidx_eq := Nat.div_add_mod idx r
  have hsucc : idx + 1 = (idx / r + 1) * r := by
    calc idx + 1 = r * (idx / r) + r := by omega
      _ = (idx / r + 1) * r := by ring
  by_cases hq : idx / r + 1 < N
  · rw [hsucc, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hq hr), Nat.mod_eq_of_lt hq]
    exact ⟨Nat.mul_div_cancel _ hr, Nat.mul_mod_left _ r⟩
  · rw [hsucc, show idx / r + 1 = N by omega, Nat.mod_self]; simp

private lemma exists_mul_mod_eq {N ℓ : ℕ} (hN : 0 < N) (hcop : Nat.Coprime ℓ N) (t : ℕ) :
    ∃ u : ℕ, (u * ℓ) % N = t % N := by
  have : NeZero N := ⟨hN.ne'⟩
  let z : ZMod N := (t : ZMod N) * ↑(ZMod.unitOfCoprime ℓ hcop)⁻¹
  have hz : ((z.val * ℓ : ℕ) : ZMod N) = (t : ZMod N) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc, ← ZMod.coe_unitOfCoprime ℓ hcop,
      Units.inv_mul, mul_one]
  exact ⟨z.val, by simpa only [ZMod.val_natCast] using congrArg ZMod.val hz⟩

private lemma exists_pos_lt_mul_dvd_of_not_coprime {x M : ℕ} (hM : 0 < M)
    (hncop : ¬ Nat.Coprime x M) :
    ∃ q : ℕ, 0 < q ∧ q < M ∧ M ∣ q * x := by
  set g := Nat.gcd x M
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x hM
  have hg_ne : g ≠ 1 := hncop
  have hg_dvd_M : g ∣ M := Nat.gcd_dvd_right x M
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left x M
  refine ⟨M / g, Nat.div_pos (Nat.le_of_dvd hM hg_dvd_M) hg_pos,
    Nat.div_lt_self hM (by omega), k, ?_⟩
  rw [hk, ← Nat.mul_assoc, Nat.div_mul_cancel hg_dvd_M]

/-- The `n × r` necklace-shift codeword table generated by `r` seed sequences
`S : Fin r → Fin n → α` and row shift step `ℓ : ℕ`, read row by row so index `idx : Fin (n * r)`
selects `leftCyclicShift n ((idx.1 / r) * ℓ) (S ⟨idx.1 % r, _⟩)`. -/
def necklaceTable {α : Type*} {n r : ℕ} (S : Fin r → Fin n → α) (ℓ : ℕ) :
    Fin (n * r) → Fin n → α :=
  fun idx ↦ leftCyclicShift n ((idx.val / r) * ℓ)
    (S ⟨idx.val % r, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))⟩)

/-- Defining equation for `necklaceTable`. -/
theorem necklaceTable_def {α : Type*} {n r : ℕ} (S : Fin r → Fin n → α) (ℓ : ℕ) :
    necklaceTable S ℓ = fun idx ↦ leftCyclicShift n ((idx.val / r) * ℓ)
      (S ⟨idx.val % r, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))⟩) :=
          by rfl

/-- Row-wise evaluation of `necklaceTable S ℓ`. -/
@[simp, grind =]
theorem necklaceTable_apply {α : Type*} {n r : ℕ} (S : Fin r → Fin n → α) (ℓ : ℕ)
    (idx : Fin (n * r)) :
    necklaceTable S ℓ idx = leftCyclicShift n ((idx.val / r) * ℓ)
      (S ⟨idx.val % r, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))⟩) :=
          by rfl

private lemma necklaceTable_injective {α : Type*} {N r : ℕ} {S : Fin r → Fin N → α} {ℓ : ℕ}
    (hr : 0 < r) (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hcop : Nat.Coprime ℓ N) :
    Function.Injective (necklaceTable S ℓ) := by
  have cancel_le : ∀ {i : Fin r} {a b : ℕ}, a ≤ b → b < N →
      leftCyclicShift N (a * ℓ) (S i) = leftCyclicShift N (b * ℓ) (S i) → a = b := by
    intro i a b hab hb hshift
    rw [show b * ℓ = a * ℓ + (b - a) * ℓ by rw [← Nat.add_mul, Nat.add_sub_of_le hab],
      leftCyclicShift_add] at hshift
    have hdvd : N ∣ b - a := hcop.symm.dvd_of_dvd_mul_right
      ((hper i).dvd_of_leftCyclicShift_eq (leftCyclicShift_injective N (a * ℓ) hshift).symm)
    have hzero := Nat.eq_zero_of_dvd_of_lt hdvd (Nat.lt_of_le_of_lt (Nat.sub_le b a) hb)
    omega
  intro idx₁ idx₂ heq; simp only [necklaceTable_apply] at heq
  set i₁ : Fin r := ⟨idx₁.val % r, Nat.mod_lt _ hr⟩
  set i₂ : Fin r := ⟨idx₂.val % r, Nat.mod_lt _ hr⟩
  have hneck : Necklace.mk (S i₁) = Necklace.mk (S i₂) := by
    simpa only [necklace_mk_leftCyclicShift] using congrArg Necklace.mk heq
  have hi_eq : i₁ = i₂ := by by_contra hne; exact hineq hne hneck
  have hrem_eq : idx₁.val % r = idx₂.val % r := congrArg Fin.val hi_eq
  have hshift : leftCyclicShift N ((idx₁.val / r) * ℓ) (S i₁) =
      leftCyclicShift N ((idx₂.val / r) * ℓ) (S i₁) := by simpa only [hi_eq] using heq
  have hdiv_eq : idx₁.val / r = idx₂.val / r :=
    (le_total (idx₁.val / r) (idx₂.val / r)).elim
      (fun h ↦ cancel_le h ((Nat.div_lt_iff_lt_mul hr).mpr idx₂.isLt) hshift)
      (fun h ↦ (cancel_le h ((Nat.div_lt_iff_lt_mul hr).mpr idx₁.isLt) hshift.symm).symm)
  exact Fin.ext (by rw [← Nat.div_add_mod idx₁.val r, ← Nat.div_add_mod idx₂.val r, hdiv_eq,
      hrem_eq])

private lemma necklaceTable_hammingDist_succ {α : Type*} [DecidableEq α] {N r D : ℕ}
    {S : Fin r → Fin N → α} {ℓ : ℕ} (hN : 0 < N) (hr : 0 < r)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = D)
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift N ℓ (S ⟨0, hr⟩)) = D)
    (idx : Fin (N * r)) :
    hammingDist (necklaceTable S ℓ idx)
      (necklaceTable S ℓ ⟨(idx.val + 1) % (N * r), Nat.mod_lt _ (Nat.mul_pos hN hr)⟩) = D := by
  simp only [necklaceTable_apply]
  by_cases hrem : idx.val % r + 1 < r
  · obtain ⟨hdiv, hmod⟩ := div_mod_succ_of_rem_lt hr idx.isLt hrem
    have hS : S ⟨((idx.val + 1) % (N * r)) % r, Nat.mod_lt _ hr⟩ = S ⟨idx.val % r + 1, hrem⟩ :=
      congrArg S (Fin.ext hmod)
    rw [hS, hdiv, hammingDist_leftCyclicShift]; exact hadj (idx.val % r) hrem
  · obtain ⟨hdiv, hmod⟩ := div_mod_succ_of_rem_last hr idx.isLt hrem
    have hrem_lt : idx.val % r < r := Nat.mod_lt idx.val hr
    have hS0 : S ⟨((idx.val + 1) % (N * r)) % r, Nat.mod_lt _ hr⟩ = S ⟨0, hr⟩ :=
      congrArg S (Fin.ext hmod)
    have hSlast : S ⟨idx.val % r, hrem_lt⟩ = S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ :=
      congrArg S (Fin.ext (by dsimp only; omega))
    have hshift_wrap :
        leftCyclicShift N (((idx.val / r + 1) % N) * ℓ) (S ⟨0, hr⟩) =
          leftCyclicShift N ((idx.val / r) * ℓ) (leftCyclicShift N ℓ (S ⟨0, hr⟩)) := by
      rw [← leftCyclicShift_mod N (((idx.val / r + 1) % N) * ℓ), Nat.mod_mul_mod,
        leftCyclicShift_mod, Nat.add_mul, Nat.one_mul, leftCyclicShift_add]
    rw [hS0, hdiv, hshift_wrap, hSlast, hammingDist_leftCyclicShift]; exact hwrap

private lemma necklaceTable_singleTrack {α : Type*} {N r : ℕ} (S : Fin r → Fin N → α) {ℓ : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hcop : Nat.Coprime ℓ N) (t : Fin N) :
    ∃ s : ℕ, ∀ idx : Fin (N * r),
      necklaceTable S ℓ idx t =
        necklaceTable S ℓ ⟨(idx.val + s) % (N * r), Nat.mod_lt _ (Nat.mul_pos hN hr)⟩ ⟨0, hN⟩ := by
  obtain ⟨u, hu⟩ := exists_mul_mod_eq hN hcop t.val
  refine ⟨u * r, fun idx ↦ ?_⟩
  obtain ⟨hdiv, hrem⟩ := div_mod_add_mul_mod hN hr idx.val u
  simp only [necklaceTable_apply, leftCyclicShift_apply]
  have hS : S ⟨((idx.val + u * r) % (N * r)) % r, Nat.mod_lt _ hr⟩ =
      S ⟨idx.val % r, Nat.mod_lt _ hr⟩ := congrArg S (Fin.ext hrem)
  rw [hS]; congr 1; apply Fin.ext; dsimp only
  rw [hdiv, Nat.zero_add, Nat.mod_mul_mod, ← Nat.mod_add_mod, ← hu, Nat.mod_add_mod]
  congr 1; ring

/-- **Necklace-table single-track Gray code theorem** (Hiltgen–Paterson–Brandestini):
if `S : Fin r → Fin n → α` (`0 < n`, `0 < r`) consists of `r` pairwise necklace-inequivalent words
of minimal period `n` with consecutive Hamming distance `1`, `Nat.Coprime ℓ n`, and `S (r - 1)` at
Hamming distance `1` from `leftCyclicShift n ℓ (S 0)`, then `necklaceTable S ℓ` is a single-track
Gray code of period `n * r` and length `n`. -/
theorem isSingleTrackGrayCode_necklaceTable {α : Type*} [DecidableEq α] {n r : ℕ}
    {S : Fin r → Fin n → α} {ℓ : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = 1)
    (hcop : Nat.Coprime ℓ n)
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift n ℓ (S ⟨0, hr⟩)) = 1) :
    IsSingleTrackGrayCode (necklaceTable S ℓ) := by
  rw [isSingleTrackGrayCode_iff, isGrayCode_iff]
  exact ⟨⟨Nat.mul_pos hn hr, necklaceTable_injective hr hper hineq hcop,
    necklaceTable_hammingDist_succ hn hr hadj hwrap⟩, necklaceTable_singleTrack S hn hr hcop⟩

/-- **Sharpness of coprimality in `necklaceTable`**: whenever `¬ Nat.Coprime ℓ n`, the table
`necklaceTable S ℓ` fails `IsGrayCode` for every alphabet `α`, count `r`, and seed family `S`. -/
theorem not_isGrayCode_necklaceTable_of_not_coprime {α : Type*} {n r : ℕ}
    (S : Fin r → Fin n → α) {ℓ : ℕ} (hcop : ¬ Nat.Coprime ℓ n) :
    ¬ IsGrayCode (necklaceTable S ℓ) := by
  rw [isGrayCode_def]; rintro ⟨hpos, hinj, -⟩
  have hn : 0 < n := Nat.pos_of_mul_pos_right hpos
  have hr : 0 < r := Nat.pos_of_mul_pos_left hpos
  obtain ⟨q, hq_pos, hq_lt, k, hmul⟩ := exists_pos_lt_mul_dvd_of_not_coprime hn hcop
  let idx₀ : Fin (n * r) := ⟨0, hpos⟩
  let idx₁ : Fin (n * r) := ⟨q * r, Nat.mul_lt_mul_of_pos_right hq_lt hr⟩
  have hne : idx₀ ≠ idx₁ := fun h ↦ (Nat.mul_pos hq_pos hr).ne' (congrArg Fin.val h).symm
  refine hne (hinj ?_); simp only [necklaceTable_apply, idx₀, idx₁]
  have hS : S ⟨(q * r) % r, Nat.mod_lt _ hr⟩ = S ⟨0 % r, Nat.mod_lt _ hr⟩ :=
    congrArg S (Fin.ext (by simp [Nat.mul_mod_left q r]))
  rw [hS, Nat.mul_div_cancel q hr, Nat.zero_div, Nat.zero_mul, leftCyclicShift_zero, hmul,
    leftCyclicShift_mul_self]

end NecklaceTable

/-! ### Self-dual block-extraction table construction (`m`-ary and binary) -/

section SelfDualTable

/-- The `(m * n) × r` contiguous block-extraction codeword table generated by `r` sequences
`S : Fin r → Fin (m * n) → ZMod m` and shift step `ℓ : ℕ`, extracting at `idx : Fin (m * n * r)`
the length-`n` block of `S (idx.1 % r)` starting at `((idx.1 / r) * ℓ) mod (m * n)`. -/
def selfDualBlockTable {m n r : ℕ} (S : Fin r → Fin (m * n) → ZMod m) (ℓ : ℕ) :
    Fin (m * n * r) → Fin n → ZMod m :=
  fun idx ↦
    let hpos : 0 < m * n * r := Nat.zero_lt_of_lt idx.isLt
    @blockExtract (ZMod m) (m * n) ⟨(Nat.pos_of_mul_pos_right hpos).ne'⟩ n ((idx.val / r) * ℓ)
      (S ⟨idx.val % r, Nat.mod_lt _ (Nat.pos_of_mul_pos_left hpos)⟩)

/-- Defining equation for `selfDualBlockTable`. -/
theorem selfDualBlockTable_def {m n r : ℕ} (S : Fin r → Fin (m * n) → ZMod m) (ℓ : ℕ) :
    selfDualBlockTable S ℓ =
      fun idx ↦
        let hpos : 0 < m * n * r := Nat.zero_lt_of_lt idx.isLt
        @blockExtract (ZMod m) (m * n) ⟨(Nat.pos_of_mul_pos_right hpos).ne'⟩ n ((idx.val / r) * ℓ)
          (S ⟨idx.val % r, Nat.mod_lt _ (Nat.pos_of_mul_pos_left hpos)⟩) := by rfl

/-- Coordinate evaluation of `selfDualBlockTable S ℓ`. -/
@[simp, grind =]
theorem selfDualBlockTable_apply {m n r : ℕ} (S : Fin r → Fin (m * n) → ZMod m) (ℓ : ℕ)
    (idx : Fin (m * n * r)) (t : Fin n) :
    selfDualBlockTable S ℓ idx t =
      S ⟨idx.val % r, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))⟩
        ⟨((idx.val / r) * ℓ + t.val) % (m * n),
          Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt idx.isLt))⟩ := by rfl

private lemma leftCyclicShift_mul_step_add {m n : ℕ} {v : Fin (m * n) → ZMod m} {c : ZMod m}
    (hstep : leftCyclicShift (m * n) n v = fun j ↦ v j + c) (k : ℕ) :
    leftCyclicShift (m * n) (k * n) v = fun j ↦ v j + (k : ZMod m) * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * n = k * n + n by ring, leftCyclicShift_add, hstep]
    ext j; have hij := congrFun ih j; simp only [leftCyclicShift_apply] at hij ⊢
    rw [hij, Nat.cast_add, Nat.cast_one]; ring

private lemma leftCyclicShift_preserves_step_add {m n : ℕ} {v : Fin (m * n) → ZMod m} {c : ZMod m}
    (hstep : leftCyclicShift (m * n) n v = fun j ↦ v j + c) (s : ℕ) :
    leftCyclicShift (m * n) n (leftCyclicShift (m * n) s v) =
      fun j ↦ leftCyclicShift (m * n) s v j + c := by
  rw [← leftCyclicShift_add, Nat.add_comm n s, leftCyclicShift_add, hstep]; rfl

private lemma step_add_coord {m n : ℕ} (hm : 0 < m) {v : Fin (m * n) → ZMod m} {c : ZMod m}
    (hv : leftCyclicShift (m * n) n v = fun x ↦ v x + c) (k : Fin m) (t : Fin n) :
    v ⟨k.val * n + t.val, by
      calc k.val * n + t.val < (k.val + 1) * n := by linarith [t.isLt]
        _ ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt k.isLt)⟩ =
      v ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_mul_of_pos_left n hm)⟩ +
          (k.val : ZMod m) * c := by
  have hmn : 0 < m * n := Nat.mul_pos hm (Nat.zero_lt_of_lt t.isLt)
  have ht_mn : t.val < m * n := Nat.lt_of_lt_of_le t.isLt (Nat.le_mul_of_pos_left n hm)
  have hlt : k.val * n + t.val < m * n := by
    calc k.val * n + t.val < (k.val + 1) * n := by linarith [t.isLt]
      _ ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt k.isLt)
  have hk := congrFun (leftCyclicShift_mul_step_add hv k.val) ⟨t.val, ht_mn⟩
  rw [leftCyclicShift_apply] at hk
  have hidx : (⟨(t.val + k.val * n) % (m * n), Nat.mod_lt _ hmn⟩ : Fin (m * n)) =
      ⟨k.val * n + t.val, hlt⟩ :=
    Fin.ext (by dsimp only; rw [Nat.add_comm t.val (k.val * n), Nat.mod_eq_of_lt hlt])
  rwa [hidx] at hk

private lemma eq_of_blockExtract_zero_eq_of_step_add {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {u v : Fin (m * n) → ZMod m} {c : ZMod m}
    (hu : leftCyclicShift (m * n) n u = fun x ↦ u x + c)
    (hv : leftCyclicShift (m * n) n v = fun x ↦ v x + c)
    (hblk : @blockExtract (ZMod m) (m * n) ⟨(Nat.mul_pos hm hn).ne'⟩ n 0 u =
      @blockExtract (ZMod m) (m * n) ⟨(Nat.mul_pos hm hn).ne'⟩ n 0 v) :
    u = v := by
  ext x
  let k : Fin m := ⟨x.val / n, (Nat.div_lt_iff_lt_mul hn).mpr x.isLt⟩
  let t : Fin n := ⟨x.val % n, Nat.mod_lt x.val hn⟩
  have hx : x = ⟨k.val * n + t.val, by
      calc k.val * n + t.val < (k.val + 1) * n := by linarith [t.isLt]
        _ ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt k.isLt)⟩ :=
    Fin.ext (by have h := Nat.div_add_mod x.val n; rw [Nat.mul_comm] at h; exact h.symm)
  have ht := congrFun hblk t
  simp only [blockExtract_apply, Nat.zero_add] at ht
  have ht_mn : t.val < m * n := Nat.lt_of_lt_of_le t.isLt (Nat.le_mul_of_pos_left n hm)
  have hbase : u ⟨t.val, ht_mn⟩ = v ⟨t.val, ht_mn⟩ := by
      simpa only [Nat.mod_eq_of_lt ht_mn] using ht
  rw [hx, step_add_coord hm hu k t, step_add_coord hm hv k t, hbase]

private lemma hammingDist_eq_mul_blockExtract_zero_of_step_add {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {u v : Fin (m * n) → ZMod m} {c : ZMod m}
    (hu : leftCyclicShift (m * n) n u = fun x ↦ u x + c)
    (hv : leftCyclicShift (m * n) n v = fun x ↦ v x + c) :
    hammingDist u v =
      m * hammingDist
        (@blockExtract (ZMod m) (m * n) ⟨(Nat.mul_pos hm hn).ne'⟩ n 0 u)
        (@blockExtract (ZMod m) (m * n) ⟨(Nat.mul_pos hm hn).ne'⟩ n 0 v) := by
  let instNe : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  set B := Finset.univ.filter (fun t : Fin n ↦
    @blockExtract (ZMod m) (m * n) instNe n 0 u t ≠
      @blockExtract (ZMod m) (m * n) instNe n 0 v t)
  change (Finset.univ.filter (fun x : Fin (m * n) ↦ u x ≠ v x)).card = m * B.card
  rw [show m * B.card = ((Finset.univ : Finset (Fin m)) ×ˢ B).card by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]]
  symm
  refine Finset.card_bij
    (fun p _ ↦ ⟨p.1.val * n + p.2.val, by
      calc p.1.val * n + p.2.val < (p.1.val + 1) * n := by linarith [p.2.isLt]
        _ ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt p.1.isLt)⟩) ?_ ?_ ?_
  · rintro ⟨k, t⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, B, Finset.mem_filter,
      blockExtract_apply, Nat.zero_add] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [step_add_coord hm hu k t, step_add_coord hm hv k t, ne_eq, add_left_inj]
    simpa only [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le t.isLt (Nat.le_mul_of_pos_left n hm))] using hp
  · rintro ⟨k₁, t₁⟩ _ ⟨k₂, t₂⟩ _ heq
    have hval : k₁.val * n + t₁.val = k₂.val * n + t₂.val := congrArg Fin.val heq
    have hk_eq : k₁.val = k₂.val := by
      have h1 : (n * k₁.val + t₁.val) / n = k₁.val := by
        rw [Nat.mul_add_div hn, Nat.div_eq_of_lt t₁.isLt, Nat.add_zero]
      have h2 : (n * k₂.val + t₂.val) / n = k₂.val := by
        rw [Nat.mul_add_div hn, Nat.div_eq_of_lt t₂.isLt, Nat.add_zero]
      rw [Nat.mul_comm] at h1 h2; rw [← h1, hval, h2]
    rw [hk_eq] at hval
    exact Prod.ext (Fin.ext hk_eq) (Fin.ext (Nat.add_left_cancel hval))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    let k : Fin m := ⟨x.val / n, (Nat.div_lt_iff_lt_mul hn).mpr x.isLt⟩
    let t : Fin n := ⟨x.val % n, Nat.mod_lt x.val hn⟩
    have hx_val : k.val * n + t.val = x.val := by
      have h := Nat.div_add_mod x.val n; rwa [Nat.mul_comm] at h
    refine ⟨(k, t), ?_, Fin.ext hx_val⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, B, Finset.mem_filter,
      blockExtract_apply, Nat.zero_add]
    have hx_eq : x = ⟨k.val * n + t.val, hx_val.symm ▸ x.isLt⟩ := Fin.ext hx_val.symm
    rw [hx_eq, step_add_coord hm hu k t, step_add_coord hm hv k t, ne_eq, add_left_inj] at hx
    simpa only [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le t.isLt (Nat.le_mul_of_pos_left n hm))] using hx

/-- If `v : Fin (m * n) → ZMod m` (`1 < m`, `0 < n`) has minimal period `m * n` and satisfies
`leftCyclicShift (m * n) n v = fun j ↦ v j + c`, then the step constant `c` is a unit in `ZMod m`.
-/
theorem isUnit_of_leftCyclicShift_eq_add_of_hasMinimalPeriod {m n : ℕ} (hm : 1 < m) (hn : 0 < n)
    {v : Fin (m * n) → ZMod m} {c : ZMod m}
    (hstep : leftCyclicShift (m * n) n v = fun j ↦ v j + c) (hper : HasMinimalPeriod v) :
    IsUnit c := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hm
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hcop : Nat.Coprime c.val m := by
    by_contra hncop
    obtain ⟨q, hq_pos, hq_lt, k, hmul⟩ := exists_pos_lt_mul_dvd_of_not_coprime hm_pos hncop
    have hqc_zero : (q : ZMod m) * c = 0 := by
      rw [← ZMod.natCast_zmod_val c, ← Nat.cast_mul, hmul]; simp
    have hfix : leftCyclicShift (m * n) (q * n) v = v := by
      rw [leftCyclicShift_mul_step_add hstep q, hqc_zero]; ext j; simp
    exact hper.2 (q * n) (Nat.mul_pos hq_pos hn) (Nat.mul_lt_mul_of_pos_right hq_lt hn) hfix
  rw [show c = (ZMod.unitOfCoprime c.val hcop : ZMod m) by
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]]
  exact Units.isUnit _

/-- Every `m`-ary self-dual sequence `v : Fin (m * n) → ZMod m` (`1 < m`, `0 < n`) satisfying
`Necklace.mk (fun j ↦ v j + 1) = Necklace.mk v` and `HasMinimalPeriod v` shifts by a unit constant
`c : ZMod m` under an `n`-step left cyclic shift. -/
theorem exists_isUnit_step_of_selfDual_hasMinimalPeriod {m n : ℕ} (hm : 1 < m) (hn : 0 < n)
    {v : Fin (m * n) → ZMod m} (hsds : Necklace.mk (fun j ↦ v j + 1) = Necklace.mk v)
    (hper : HasMinimalPeriod v) :
    ∃ c : ZMod m, IsUnit c ∧ leftCyclicShift (m * n) n v = fun j ↦ v j + c := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hm
  have hmn_pos : 0 < m * n := Nat.mul_pos hm_pos hn
  have : NeZero m := ⟨hm_pos.ne'⟩
  obtain ⟨d, hd⟩ := necklace_mk_eq_mk_iff_leftCyclicShift.mp hsds.symm
  have hd_iter : ∀ q : ℕ, leftCyclicShift (m * n) (q * d) v = fun j ↦ v j + (q : ZMod m) := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * d = q * d + d by ring, leftCyclicShift_add, hd]
      ext j; have hij := congrFun ih j; simp only [leftCyclicShift_apply] at hij ⊢
      rw [hij, Nat.cast_add, Nat.cast_one, add_assoc]
  have hmd_fix : leftCyclicShift (m * n) (m * d) v = v := by rw [hd_iter m]; ext j; simp
  obtain ⟨k, rfl⟩ : n ∣ d :=
    (Nat.mul_dvd_mul_iff_left hm_pos).mp (hper.dvd_of_leftCyclicShift_eq hmd_fix)
  have hcop_km : Nat.Coprime k m := by
    by_contra hncop
    obtain ⟨q, hq_pos, hq_lt, t, ht⟩ := exists_pos_lt_mul_dvd_of_not_coprime hm_pos hncop
    have hqd : q * (n * k) = (m * n) * t := by
      calc q * (n * k) = (q * k) * n := by ring
        _ = (m * n) * t := by rw [ht]; ring
    have hfix : leftCyclicShift (m * n) (q * (n * k)) v = v := by
      rw [hqd, leftCyclicShift_mul_self]
    rw [hd_iter q] at hfix
    have hval0 : v ⟨0, hmn_pos⟩ + (q : ZMod m) = v ⟨0, hmn_pos⟩ := congrFun hfix ⟨0, hmn_pos⟩
    have hq_zero : (q : ZMod m) = 0 := by
      calc (q : ZMod m) = (v ⟨0, hmn_pos⟩ + (q : ZMod m)) - v ⟨0, hmn_pos⟩ := by ring
        _ = 0 := by rw [hval0, sub_self]
    exact absurd (Nat.le_of_dvd hq_pos ((ZMod.natCast_eq_zero_iff q m).mp hq_zero))
      (not_le_of_gt hq_lt)
  obtain ⟨a, ha⟩ := exists_mul_mod_eq hm_pos hcop_km 1
  have ha_mod : (a * k) % m = 1 := by simpa only [Nat.mod_eq_of_lt hm] using ha
  have had_mod : (a * (n * k)) % (m * n) = n % (m * n) := by
    set qm := (a * k) / m
    have hdiv : m * qm + 1 = a * k := by simpa only [ha_mod] using Nat.div_add_mod (a * k) m
    have hdecomp : a * (n * k) = (m * n) * qm + n := by
      calc a * (n * k) = (a * k) * n := by ring
        _ = (m * qm + 1) * n := by rw [← hdiv]
        _ = (m * n) * qm + n := by ring
    rw [hdecomp, Nat.mul_add_mod]
  have hshift_n : leftCyclicShift (m * n) n v = fun j ↦ v j + (a : ZMod m) := by
    rw [← leftCyclicShift_mod (m * n) n v, ← had_mod, leftCyclicShift_mod, hd_iter a]
  exact ⟨(a : ZMod m),
    isUnit_of_leftCyclicShift_eq_add_of_hasMinimalPeriod hm hn hshift_n hper, hshift_n⟩

/-- **Generalized `m`-ary self-dual block-table single-track Gray code theorem**:
if `S : Fin r → Fin (m * n) → ZMod m` (`1 < m`, `0 < n`, `0 < r`) consists of `r` pairwise
necklace-inequivalent sequences of minimal period `m * n` sharing an `n`-step additive shift
`leftCyclicShift (m * n) n (S i) = fun j ↦ S i j + c`, consecutive sequences differ in `m`
coordinates, `Nat.Coprime ℓ (m * n)`, and `S (r - 1)` differs from
`leftCyclicShift (m * n) ℓ (S 0)` in `m` coordinates, then `selfDualBlockTable S ℓ` is a
single-track Gray code of period `m * n * r` and length `n` over `ZMod m`. -/
theorem isSingleTrackGrayCode_selfDualTable {m n r : ℕ} {S : Fin r → Fin (m * n) → ZMod m}
    {ℓ : ℕ} {c : ZMod m} (hm : 1 < m) (hn : 0 < n) (hr : 0 < r)
    (hsds : ∀ i : Fin r, leftCyclicShift (m * n) n (S i) = fun j ↦ S i j + c)
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = m)
    (hcop : Nat.Coprime ℓ (m * n))
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift (m * n) ℓ (S ⟨0, hr⟩)) = m) :
    IsSingleTrackGrayCode (selfDualBlockTable S ℓ) := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hm
  have hmn : 0 < m * n := Nat.mul_pos hm_pos hn
  have hP : 0 < m * n * r := Nat.mul_pos hmn hr
  let instNe : NeZero (m * n) := ⟨hmn.ne'⟩
  have hbridge : ∀ idx : Fin (m * n * r),
      selfDualBlockTable S ℓ idx =
        @blockExtract (ZMod m) (m * n) instNe n 0 (necklaceTable S ℓ idx) := by
    intro idx; ext t
    simp only [selfDualBlockTable_apply, blockExtract_apply, necklaceTable_apply,
      leftCyclicShift_apply, Nat.zero_add]
    exact congrArg _ (Fin.ext (by dsimp only; rw [Nat.mod_add_mod, Nat.add_comm]))
  have hstep_full : ∀ idx : Fin (m * n * r),
      leftCyclicShift (m * n) n (necklaceTable S ℓ idx) = fun j ↦ necklaceTable S ℓ idx j + c :=
    fun idx ↦ leftCyclicShift_preserves_step_add (hsds _) _
  rw [isSingleTrackGrayCode_iff, isGrayCode_iff]
  refine ⟨⟨hP, ?_, ?_⟩, ?_⟩
  · intro idx₁ idx₂ heq; rw [hbridge idx₁, hbridge idx₂] at heq
    exact necklaceTable_injective hr hper hineq hcop
      (eq_of_blockExtract_zero_eq_of_step_add hm_pos hn (hstep_full idx₁) (hstep_full idx₂) heq)
  · intro idx
    let next : Fin (m * n * r) := ⟨(idx.val + 1) % (m * n * r), Nat.mod_lt _ hP⟩
    rw [hbridge idx, hbridge next]
    have hscale := hammingDist_eq_mul_blockExtract_zero_of_step_add hm_pos hn
      (hstep_full idx) (hstep_full next)
    rw [necklaceTable_hammingDist_succ hmn hr hadj hwrap idx] at hscale
    exact (Nat.eq_of_mul_eq_mul_left hm_pos (by rwa [Nat.mul_one] : m * 1 = _)).symm
  · intro t
    have ht_mn : t.val < m * n := Nat.lt_of_lt_of_le t.isLt (Nat.le_mul_of_pos_left n hm_pos)
    obtain ⟨s, hs⟩ := necklaceTable_singleTrack S hmn hr hcop ⟨t.val, ht_mn⟩
    refine ⟨s, fun idx ↦ ?_⟩
    let next : Fin (m * n * r) := ⟨(idx.val + s) % (m * n * r), Nat.mod_lt _ hP⟩
    rw [hbridge idx, hbridge next, blockExtract_apply, blockExtract_apply]
    have h1 : necklaceTable S ℓ idx ⟨(0 + t.val) % (m * n), Nat.mod_lt _ hmn⟩ =
        necklaceTable S ℓ idx ⟨t.val, ht_mn⟩ := congrArg (necklaceTable S ℓ idx)
      (Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt ht_mn]))
    have h2 : necklaceTable S ℓ next ⟨(0 + 0) % (m * n), Nat.mod_lt _ hmn⟩ =
        necklaceTable S ℓ next ⟨0, hmn⟩ := congrArg (necklaceTable S ℓ next) (Fin.ext (by simp))
    rw [h1, h2]; exact hs idx

/-- **Binary self-dual block-table single-track Gray code theorem** (Hiltgen–Paterson–Brandestini,
Schwartz–Etzion): for `m = 2`, every binary self-dual sequence (`Necklace.mk (S i + 1) =
Necklace.mk (S i)`) of minimal period `2 * n` automatically satisfies
`leftCyclicShift (2 * n) n (S i) = fun j ↦ S i j + 1`, so `selfDualBlockTable S ℓ` forms a
single-track Gray code of period `2 * n * r` and length `n` over `ZMod 2`. -/
theorem isSingleTrackGrayCode_binarySelfDualTable {n r : ℕ}
    {S : Fin r → Fin (2 * n) → ZMod 2} {ℓ : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hsds : ∀ i : Fin r, Necklace.mk (fun j ↦ S i j + 1) = Necklace.mk (S i))
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = 2)
    (hcop : Nat.Coprime ℓ (2 * n))
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift (2 * n) ℓ (S ⟨0, hr⟩)) = 2) :
    IsSingleTrackGrayCode (selfDualBlockTable S ℓ) := by
  have hstep : ∀ i : Fin r, leftCyclicShift (2 * n) n (S i) = fun j ↦ S i j + 1 := by
    intro i
    obtain ⟨c, hc_unit, hc_step⟩ :=
      exists_isUnit_step_of_selfDual_hasMinimalPeriod (by decide : 1 < 2) hn (hsds i) (hper i)
    have hc_ne_zero : c ≠ 0 := hc_unit.ne_zero
    have hc_one : c = 1 := by fin_cases c <;> first | contradiction | rfl
    rwa [hc_one] at hc_step
  exact isSingleTrackGrayCode_selfDualTable (by decide : 1 < 2) hn hr hstep hper hineq hadj hcop
    hwrap

/-- **Full-period `m`-ary self-dual block-table theorem**: when `m * n * r = m ^ n`, the table
`selfDualBlockTable S ℓ` forms a full-period single-track Gray code over `ZMod m`. -/
theorem isFullPeriodSingleTrackGrayCode_selfDualTable {m n r : ℕ} [NeZero m]
    {S : Fin r → Fin (m * n) → ZMod m} {ℓ : ℕ} {c : ZMod m}
    (hm : 1 < m) (hn : 0 < n) (hr : 0 < r)
    (hsds : ∀ i : Fin r, leftCyclicShift (m * n) n (S i) = fun j ↦ S i j + c)
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = m)
    (hcop : Nat.Coprime ℓ (m * n))
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift (m * n) ℓ (S ⟨0, hr⟩)) = m)
    (hcard : m * n * r = m ^ n) :
    IsFullPeriodSingleTrackGrayCode (selfDualBlockTable S ℓ) :=
  ⟨isSingleTrackGrayCode_selfDualTable hm hn hr hsds hper hineq hadj hcop hwrap,
    by simpa only [ZMod.card] using hcard⟩

/-- **Concrete full-period witness (`m = 2, n = 2, P = 4`)**: there exists a full-period
single-track Gray code of length `2` and period `4` over `ZMod 2`, constructed via
`selfDualBlockTable` from the single period-`4` binary self-dual sequence `(0, 0, 1, 1)`. -/
theorem exists_fullPeriodSingleTrackGrayCode_zmod_two_two :
    ∃ W : Fin 4 → Fin 2 → ZMod 2, IsFullPeriodSingleTrackGrayCode W := by
  let S : Fin 1 → Fin (2 * 2) → ZMod 2 := fun _ j ↦ if j.val < 2 then 0 else 1
  have hstep : ∀ i : Fin 1, leftCyclicShift (2 * 2) 2 (S i) = fun j ↦ S i j + 1 := by
    intro i; ext j; fin_cases i; fin_cases j <;> decide
  have hper : ∀ i : Fin 1, HasMinimalPeriod (S i) := by
    intro i; fin_cases i; refine ⟨by decide, fun d hd_pos hd_lt hshift ↦ ?_⟩
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
    · exact absurd (congrFun hshift ⟨1, by decide⟩) (by decide)
    all_goals exact absurd (congrFun hshift ⟨0, by decide⟩) (by decide)
  have hineq : Pairwise (fun i j : Fin 1 ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)) :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  exact ⟨selfDualBlockTable S 1,
    isFullPeriodSingleTrackGrayCode_selfDualTable (c := (1 : ZMod 2))
      (by decide : 1 < 2) (by decide : 0 < 2) (by decide : 0 < 1)
      hstep hper hineq (fun _ hi ↦ by omega) (Nat.coprime_one_left _) (by decide) rfl⟩

end SelfDualTable

end InformationTheory.Coding
