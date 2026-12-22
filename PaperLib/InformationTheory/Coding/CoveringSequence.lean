module

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Algebra.Field.ZMod

/-!
# Covering Sequences, Covering-Sequences Codes, and Interleaved Parity-Check Codes

Reusable coding-theoretic infrastructure for cyclic covering sequences, covering-sequences codes,
periodicity and extended words, cyclic and constacyclic code realizations, and $p$-fold
column-interleaved parity-check codes on canonical `Mathlib` and `TauCeti` carriers:

1. **Cyclic sequences, windows, and covering-sequences codes**: `InformationTheory.cyclicTuple`,
   `InformationTheory.cyclicTuples`, `InformationTheory.contiguousTuple`,
   `InformationTheory.contiguousTuples`, `InformationTheory.IsCoveringSequence`,
   `InformationTheory.IsCoveringSequenceCode`,
   `InformationTheory.isCoveringSequenceCode_singleton_iff`, and
   `InformationTheory.sphere_covering_bound_real`.
2. **Periodicity, degenerated vs. full-period words, rotation invariance, and extended words**:
   `InformationTheory.HasPeriod`, `InformationTheory.IsDegenerated`,
   `InformationTheory.IsFullPeriod`, `InformationTheory.minimalPeriod`,
   `InformationTheory.isFullPeriod_of_prime_length`,
   `InformationTheory.cyclicTuples_eq_of_isRotated`,
   `InformationTheory.isCoveringSequence_iff_of_isRotated`, `InformationTheory.extendedWord`,
   `InformationTheory.cyclicTuples_subset_contiguousTuples_extendedWord`, and
   `InformationTheory.contiguousTuples_subset_cyclicTuples_of_isPrefix_replicate`.
3. **Bridges from cyclic and constacyclic linear codes**: `InformationTheory.constacyclicCycle`,
   `InformationTheory.isCoveringSequenceCode_of_isCyclicCode`,
   `InformationTheory.isCoveringSequenceCode_of_isCyclicCode_orbits`,
   `InformationTheory.isCoveringSequenceCode_of_isConstacyclicCode`, and
   `InformationTheory.isCoveringSequenceCode_of_isConstacyclicCode_orbits`.
4. **$p$-Fold column interleaving of parity-check matrices**:
   `InformationTheory.interleaveParityCheck`, `InformationTheory.interleaveCode`,
   `InformationTheory.isParityCheckMatrix_interleaveParityCheck`,
   `InformationTheory.finrank_interleaveCode`,
   `InformationTheory.coveringRadius_interleaveCode`,
   `InformationTheory.isConstacyclicCode_interleaveCode`, and
   `InformationTheory.isCyclicCode_interleaveCode`.
5. **Concrete positive and negative witnesses over `ZMod 2`**:
   `InformationTheory.isCoveringSequence_witness_zmod_two`,
   `InformationTheory.isFullPeriod_witness_zmod_two`,
   `InformationTheory.isDegenerated_witness_zmod_two`, and
   `InformationTheory.not_isCoveringSequence_witness_zmod_two`.

## Main declarations

* `InformationTheory.cyclicTuple`, `InformationTheory.cyclicTuples`,
  `InformationTheory.contiguousTuple`, `InformationTheory.contiguousTuples`,
  `InformationTheory.IsCoveringSequence`, `InformationTheory.IsCoveringSequenceCode`,
  `InformationTheory.sphere_covering_bound_real`.
* `InformationTheory.HasPeriod`, `InformationTheory.IsDegenerated`,
  `InformationTheory.IsFullPeriod`, `InformationTheory.minimalPeriod`,
  `InformationTheory.isFullPeriod_of_prime_length`,
  `InformationTheory.cyclicTuples_eq_of_isRotated`, `InformationTheory.extendedWord`,
  `InformationTheory.cyclicTuples_subset_contiguousTuples_extendedWord`,
  `InformationTheory.contiguousTuples_subset_cyclicTuples_of_isPrefix_replicate`.
* `InformationTheory.constacyclicCycle`, `InformationTheory.isCoveringSequenceCode_of_isCyclicCode`,
  `InformationTheory.isCoveringSequenceCode_of_isCyclicCode_orbits`,
  `InformationTheory.isCoveringSequenceCode_of_isConstacyclicCode`,
  `InformationTheory.isCoveringSequenceCode_of_isConstacyclicCode_orbits`.
* `InformationTheory.interleaveParityCheck`, `InformationTheory.interleaveCode`,
  `InformationTheory.isParityCheckMatrix_interleaveParityCheck`,
  `InformationTheory.finrank_interleaveCode`,
  `InformationTheory.coveringRadius_interleaveCode`,
  `InformationTheory.isConstacyclicCode_interleaveCode`,
  `InformationTheory.isCyclicCode_interleaveCode`.
* `InformationTheory.isCoveringSequence_witness_zmod_two`,
  `InformationTheory.isFullPeriod_witness_zmod_two`,
  `InformationTheory.isDegenerated_witness_zmod_two`,
  `InformationTheory.not_isCoveringSequence_witness_zmod_two`.

## References

* Tuvi Etzion, *Covering Sequences and Covering-Sequences Codes*, arXiv:2607.14840 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Matrix Set TauCeti

namespace InformationTheory

/-! ### Cyclic windows, covering sequences, and covering-sequences codes -/

section CoveringSequenceDefs

variable {α : Type*}

/-- The consecutive cyclic `n`-tuple of a finite sequence `S : List α` starting at position
`i : Fin S.length`, wrapping modulo `S.length`. -/
def cyclicTuple (S : List α) (n : ℕ) (i : Fin S.length) : Fin n → α :=
  fun j ↦ S[(i.val + j.val) % S.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))

/-- Definitional expansion of `InformationTheory.cyclicTuple`. -/
theorem cyclicTuple_def (S : List α) (n : ℕ) (i : Fin S.length) :
    cyclicTuple S n i =
      fun j ↦ S[(i.val + j.val) % S.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
  rfl

/-- Pointwise evaluation of `InformationTheory.cyclicTuple`. -/
@[simp, grind =]
theorem cyclicTuple_apply (S : List α) (n : ℕ) (i : Fin S.length) (j : Fin n) :
    cyclicTuple S n i j = S[(i.val + j.val) % S.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
  rfl

/-- The set of all consecutive cyclic `n`-tuples of `S : List α` (empty when `S = []`). -/
def cyclicTuples (S : List α) (n : ℕ) : Set (Fin n → α) :=
  { w | ∃ i : Fin S.length, w = cyclicTuple S n i }

/-- Membership characterization for `InformationTheory.cyclicTuples`. -/
@[simp, grind =]
theorem mem_cyclicTuples {S : List α} {n : ℕ} {w : Fin n → α} :
    w ∈ cyclicTuples S n ↔ ∃ i : Fin S.length, w = cyclicTuple S n i :=
  Iff.rfl

/-- The empty sequence has no cyclic `n`-tuples. -/
@[simp]
theorem cyclicTuples_nil (n : ℕ) : cyclicTuples ([] : List α) n = ∅ := by
  ext w; simp

/-- `cyclicTuples S n` is nonempty if and only if `S ≠ []`. -/
theorem cyclicTuples_nonempty_iff {S : List α} {n : ℕ} :
    (cyclicTuples S n).Nonempty ↔ S ≠ [] := by
  cases S with
  | nil => simp
  | cons a t => exact ⟨fun _ ↦ List.cons_ne_nil a t,
      fun _ ↦ ⟨cyclicTuple (a :: t) n ⟨0, by simp⟩, ⟨0, by simp⟩, rfl⟩⟩

/-- The contiguous (non-wrapping) `n`-tuple of `S : List α` starting at `i` when `i + n ≤ S.length`.
-/
def contiguousTuple (S : List α) (n i : ℕ) (hi : i + n ≤ S.length) : Fin n → α :=
  fun j ↦ S[i + j.val]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt i) hi)

/-- Pointwise evaluation of `InformationTheory.contiguousTuple`. -/
@[simp, grind =]
theorem contiguousTuple_apply (S : List α) (n i : ℕ) (hi : i + n ≤ S.length) (j : Fin n) :
    contiguousTuple S n i hi j =
        S[i + j.val]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt i) hi) :=
  rfl

/-- The set of all contiguous (non-wrapping) length-`n` subwords of `S : List α`. -/
def contiguousTuples (S : List α) (n : ℕ) : Set (Fin n → α) :=
  { w | ∃ (i : ℕ) (hi : i + n ≤ S.length), w = contiguousTuple S n i hi }

/-- Membership characterization for `InformationTheory.contiguousTuples`. -/
@[simp, grind =]
theorem mem_contiguousTuples {S : List α} {n : ℕ} {w : Fin n → α} :
    w ∈ contiguousTuples S n ↔ ∃ (i : ℕ) (hi : i + n ≤ S.length), w = contiguousTuple S n i hi :=
  Iff.rfl

/-- A finite sequence `S : List α` is an `(n, R)`-covering sequence over a finite alphabet `α`
if `S` is nonempty and its cyclic `n`-tuples form an `(n, R)`-covering code in `Fin n → α`. -/
def IsCoveringSequence [Fintype α] [DecidableEq α] (S : List α) (n R : ℕ) : Prop :=
  S ≠ [] ∧ coveringRadius (cyclicTuples S n) ≤ R

/-- Definitional expansion of `InformationTheory.IsCoveringSequence`. -/
theorem isCoveringSequence_def [Fintype α] [DecidableEq α] (S : List α) (n R : ℕ) :
    IsCoveringSequence S n R ↔ S ≠ [] ∧ coveringRadius (cyclicTuples S n) ≤ R :=
  Iff.rfl

/-- Unfolding `InformationTheory.IsCoveringSequence` in terms of Hamming distance. -/
theorem isCoveringSequence_iff [Fintype α] [DecidableEq α] {S : List α} {n R : ℕ} :
    IsCoveringSequence S n R ↔
      S ≠ [] ∧ ∀ y : Fin n → α, ∃ w ∈ cyclicTuples S n, hammingDist y w ≤ R := by
  rw [isCoveringSequence_def]
  refine and_congr_right fun hS ↦ ?_
  rw [coveringRadius_le_iff (cyclicTuples_nonempty_iff.mpr hS)]
  simp only [mem_hammingBall, hammingDist_comm]

/-- A set `C : Set (List α)` is an `(n, m, R)`-covering-sequences code (CSC) over `α` if `C` is
nonempty, every word in `C` has length `m`, and the union of the cyclic `n`-tuples of all words in
`C` has covering radius at most `R` in `Fin n → α`. -/
def IsCoveringSequenceCode [Fintype α] [DecidableEq α]
    (C : Set (List α)) (n m R : ℕ) : Prop :=
  C.Nonempty ∧ (∀ c ∈ C, c.length = m) ∧ coveringRadius (⋃ c ∈ C, cyclicTuples c n) ≤ R

/-- Definitional expansion of `InformationTheory.IsCoveringSequenceCode`. -/
theorem isCoveringSequenceCode_def [Fintype α] [DecidableEq α]
    (C : Set (List α)) (n m R : ℕ) :
    IsCoveringSequenceCode C n m R ↔
      C.Nonempty ∧ (∀ c ∈ C, c.length = m) ∧ coveringRadius (⋃ c ∈ C, cyclicTuples c n) ≤ R :=
  Iff.rfl

/-- A singleton `{S}` of length `m ≥ 1` is an `(n, m, R)`-CSC if and only if `S` is an
`(n, R)`-covering sequence. -/
theorem isCoveringSequenceCode_singleton_iff [Fintype α] [DecidableEq α]
    {S : List α} {n m R : ℕ} (hm : 0 < m) :
    IsCoveringSequenceCode ({S} : Set (List α)) n m R ↔
      S.length = m ∧ IsCoveringSequence S n R := by
  rw [isCoveringSequenceCode_def, isCoveringSequence_def]
  simp only [Set.singleton_nonempty, Set.mem_singleton_iff, forall_eq, Set.iUnion_iUnion_eq_left,
    true_and]
  exact ⟨fun ⟨hl, hc⟩ ↦ ⟨hl, fun hn ↦ by rw [hn, List.length_nil] at hl; omega, hc⟩,
    fun ⟨hl, _, hc⟩ ↦ ⟨hl, hc⟩⟩

/-- Real-valued sphere-covering lower bound `q ^ n / V_q(n, R) ≤ |C|` for any nonempty covering code
`C ⊆ Fin n → α` with `coveringRadius C ≤ R` and `0 < V_q(n, R)`. -/
theorem sphere_covering_bound_real [Fintype α] [DecidableEq α]
    {n R : ℕ} {C : Set (Fin n → α)} (hC : C.Nonempty) (hr : coveringRadius C ≤ R)
    (hvol : 0 < hammingBallVolume (Fintype.card α) n R) :
    (Fintype.card α : ℝ) ^ n / (hammingBallVolume (Fintype.card α) n R : ℝ) ≤
      (Nat.card C : ℝ) := by
  have hnat := pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hC hr
  simp only [Fintype.card_fin] at hnat
  have hreal : (Fintype.card α : ℝ) ^ n ≤
      (Nat.card C : ℝ) * (hammingBallVolume (Fintype.card α) n R : ℝ) := by exact_mod_cast hnat
  exact (div_le_iff₀ (Nat.cast_pos.mpr hvol)).mpr hreal

end CoveringSequenceDefs

/-! ### Periodicity, degenerated sequences, cyclic equivalence, and extended words -/

section PeriodicityAndRotation

variable {α : Type*}

/-- A finite sequence `S : List α` has period `ℓ` if `0 < ℓ`, `ℓ ∣ S.length`, and `S` is the
concatenation of `S.length / ℓ` copies of a length-`ℓ` list `p`. -/
def HasPeriod (S : List α) (ℓ : ℕ) : Prop :=
  0 < ℓ ∧ ℓ ∣ S.length ∧ ∃ p : List α, p.length = ℓ ∧ S = (List.replicate (S.length / ℓ) p).flatten

private lemma length_flatten_replicate (p : List α) (k : ℕ) :
    (List.replicate k p).flatten.length = k * p.length := by
  simp [List.length_flatten, List.map_replicate, List.sum_replicate]

private lemma getElem_flatten_replicate {p : List α} (hp : 0 < p.length) (k i : ℕ)
    (hi : i < (List.replicate k p).flatten.length) :
    ((List.replicate k p).flatten)[i]'hi = p[i % p.length]'(Nat.mod_lt i hp) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append,
      length_flatten_replicate] at hi ⊢
    by_cases hip : i < p.length
    · rw [List.getElem_append_left hip]
      congr 1; exact (Nat.mod_eq_of_lt hip).symm
    · have hle : p.length ≤ i := Nat.le_of_not_lt hip
      have hi' : i - p.length < (List.replicate k p).flatten.length := by
        rw [length_flatten_replicate]; omega
      rw [List.getElem_append_right hle, ih (i - p.length) hi']
      congr 1; rw [← Nat.add_mod_right (i - p.length) p.length, Nat.sub_add_cancel hle]

/-- Index-wise characterization of `InformationTheory.HasPeriod` for nonempty sequences `S ≠ []`:
`HasPeriod S ℓ` holds iff `0 < ℓ`, `ℓ ∣ S.length`, and `S[i] = S[i % ℓ]` for all `i < S.length`. -/
theorem hasPeriod_iff_forall_getElem {S : List α} (hS : S ≠ []) {ℓ : ℕ} :
    HasPeriod S ℓ ↔
      ∃ (hℓ : 0 < ℓ) (hdvd : ℓ ∣ S.length),
        ∀ (i : ℕ) (hi : i < S.length),
          S[i]'hi = S[i % ℓ]'(Nat.lt_of_lt_of_le (Nat.mod_lt i hℓ)
            (Nat.le_of_dvd (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) hdvd)) := by
  have hSpos : 0 < S.length := List.length_pos_of_ne_nil hS
  constructor
  · rintro ⟨hℓ, hdvd, p, hplen, hrep⟩
    subst hplen
    refine ⟨hℓ, hdvd, fun i hi ↦ ?_⟩
    have hi1 : i < (List.replicate (S.length / p.length) p).flatten.length := hrep ▸ hi
    have hi2 : i % p.length < (List.replicate (S.length / p.length) p).flatten.length :=
      hrep ▸ Nat.lt_of_lt_of_le (Nat.mod_lt i hℓ) (Nat.le_of_dvd hSpos hdvd)
    have h1 : S[i]'hi = ((List.replicate (S.length / p.length) p).flatten)[i]'hi1 := by congr 1
    have h2 : S[i % p.length]'(Nat.lt_of_lt_of_le (Nat.mod_lt i hℓ)
        (Nat.le_of_dvd hSpos hdvd)) =
        ((List.replicate (S.length / p.length) p).flatten)[i % p.length]'hi2 := by congr 1
    rw [h1, h2, getElem_flatten_replicate hℓ _ i hi1,
      getElem_flatten_replicate hℓ _ (i % p.length) hi2]
    congr 1; exact (Nat.mod_mod i p.length).symm
  · rintro ⟨hℓ, hdvd, hget⟩
    have hle : ℓ ≤ S.length := Nat.le_of_dvd hSpos hdvd
    refine ⟨hℓ, hdvd, S.take ℓ, List.length_take_of_le hle, ?_⟩
    refine List.ext_getElem (by
      rw [length_flatten_replicate, List.length_take_of_le hle, Nat.div_mul_cancel hdvd])
      fun i hi₁ hi₂ ↦ ?_
    have htake_len : (S.take ℓ).length = ℓ := List.length_take_of_le hle
    rw [getElem_flatten_replicate (htake_len.symm ▸ hℓ) (S.length / ℓ) i hi₂]
    simp only [htake_len, List.getElem_take]
    exact hget i hi₁

/-- Every nonempty sequence `S` has period `S.length`. -/
theorem hasPeriod_length {S : List α} (hS : S ≠ []) : HasPeriod S S.length := by
  rw [hasPeriod_iff_forall_getElem hS]
  exact ⟨List.length_pos_of_ne_nil hS, dvd_rfl, fun i hi ↦ by simp [Nat.mod_eq_of_lt hi]⟩

/-- A sequence `S` is degenerated if it has a period strictly smaller than `S.length`. -/
def IsDegenerated (S : List α) : Prop :=
  ∃ ℓ : ℕ, ℓ < S.length ∧ HasPeriod S ℓ

/-- A sequence `S` has full period if it is nonempty and not degenerated. -/
def IsFullPeriod (S : List α) : Prop :=
  S ≠ [] ∧ ¬ IsDegenerated S

/-- The minimal positive period of a nonempty sequence `S` (and `0` for `[]`). -/
noncomputable def minimalPeriod (S : List α) : ℕ := by
  classical
  exact if h : S ≠ [] then Nat.find (⟨S.length, hasPeriod_length h⟩ : ∃ ℓ, HasPeriod S ℓ) else 0

/-- For nonempty `S`, `minimalPeriod S` satisfies `HasPeriod S (minimalPeriod S)`. -/
theorem hasPeriod_minimalPeriod {S : List α} (hS : S ≠ []) : HasPeriod S (minimalPeriod S) := by
  classical
  dsimp only [minimalPeriod]
  split_ifs
  exact Nat.find_spec _

/-- For nonempty `S`, `0 < minimalPeriod S`. -/
theorem minimalPeriod_pos {S : List α} (hS : S ≠ []) : 0 < minimalPeriod S :=
  (hasPeriod_minimalPeriod hS).1

/-- For nonempty `S`, `minimalPeriod S ∣ S.length`. -/
theorem minimalPeriod_dvd {S : List α} (hS : S ≠ []) : minimalPeriod S ∣ S.length :=
  (hasPeriod_minimalPeriod hS).2.1

/-- For nonempty `S`, `minimalPeriod S ≤ S.length`. -/
theorem minimalPeriod_le {S : List α} (hS : S ≠ []) : minimalPeriod S ≤ S.length := by
  classical
  dsimp only [minimalPeriod]
  split_ifs
  exact Nat.find_le (hasPeriod_length hS)

/-- Any positive period `ℓ` of a nonempty sequence `S` bounds `minimalPeriod S ≤ ℓ`. -/
theorem minimalPeriod_le_of_hasPeriod {S : List α} {ℓ : ℕ} (hS : S ≠ []) (hper : HasPeriod S ℓ) :
    minimalPeriod S ≤ ℓ := by
  classical
  dsimp only [minimalPeriod]
  split_ifs
  exact Nat.find_le hper

/-- For nonempty `S`, `IsDegenerated S ↔ minimalPeriod S < S.length`. -/
theorem isDegenerated_iff_minimalPeriod_lt {S : List α} (hS : S ≠ []) :
    IsDegenerated S ↔ minimalPeriod S < S.length := by
  classical
  refine ⟨fun ⟨ℓ, hlt, hper⟩ ↦ lt_of_le_of_lt ?_ hlt,
    fun hlt ↦ ⟨minimalPeriod S, hlt, hasPeriod_minimalPeriod hS⟩⟩
  dsimp only [minimalPeriod]
  split_ifs
  exact Nat.find_le hper

/-- For nonempty `S`, `IsFullPeriod S ↔ minimalPeriod S = S.length`. -/
theorem isFullPeriod_iff_minimalPeriod_eq {S : List α} (hS : S ≠ []) :
    IsFullPeriod S ↔ minimalPeriod S = S.length := by
  rw [IsFullPeriod, isDegenerated_iff_minimalPeriod_lt hS]
  have hle : minimalPeriod S ≤ S.length := minimalPeriod_le hS
  exact ⟨fun ⟨_, hlt⟩ ↦ by omega, fun heq ↦ ⟨hS, by omega⟩⟩

/-- A non-constant sequence of prime length has full period. -/
theorem isFullPeriod_of_prime_length {S : List α} (hp : Nat.Prime S.length)
    (hnc : ¬ ∃ a : α, S = List.replicate S.length a) : IsFullPeriod S := by
  have hS : S ≠ [] := fun hnil ↦ by rw [hnil, List.length_nil] at hp; exact Nat.not_prime_zero hp
  rw [isFullPeriod_iff_minimalPeriod_eq hS]
  rcases (Nat.dvd_prime hp).mp (minimalPeriod_dvd hS) with h1 | heq
  · exfalso
    obtain ⟨_, _, p, hplen, hrep⟩ := hasPeriod_minimalPeriod hS
    rw [h1, Nat.div_one] at hrep
    rcases List.length_eq_one_iff.mp (hplen.trans h1) with ⟨a, rfl⟩
    exact hnc ⟨a, by simpa using hrep⟩
  · exact heq

private lemma isRotated_iff_exists_eq_append {S₁ S₂ : List α} :
    List.IsRotated S₁ S₂ ↔ ∃ u v : List α, S₁ = u ++ v ∧ S₂ = v ++ u :=
  ⟨fun h ↦ let ⟨k, hk, hrot⟩ := List.isRotated_iff_mod.mp h
    ⟨S₁.take k, S₁.drop k, (List.take_append_drop k S₁).symm,
      hrot ▸ List.rotate_eq_drop_append_take hk⟩,
   fun ⟨_u, _v, h1, h2⟩ ↦ h1 ▸ h2 ▸ List.isRotated_append⟩

private lemma mod_add_mod_add_len (x y la lb : ℕ) :
    (((x + lb) % (lb + la)) + y) % (lb + la) = ((x + y) % (la + lb) + lb) % (lb + la) := by
  rw [Nat.mod_add_mod]
  conv_rhs => rw [Nat.add_comm la lb, Nat.add_mod ((x + y) % (lb + la)) lb, Nat.mod_mod,
    ← Nat.add_mod]
  rw [Nat.add_right_comm]

/-- Cyclically equivalent lists (`List.IsRotated S₁ S₂`) have the exact same set of cyclic
`n`-tuples. -/
theorem cyclicTuples_eq_of_isRotated {S₁ S₂ : List α} (hrot : List.IsRotated S₁ S₂) (n : ℕ) :
    cyclicTuples S₁ n = cyclicTuples S₂ n := by
  obtain ⟨u, v, rfl, rfl⟩ := isRotated_iff_exists_eq_append.mp hrot
  have hsub : ∀ a b : List α, cyclicTuples (a ++ b) n ⊆ cyclicTuples (b ++ a) n := by
    intro a b w ⟨i, hi⟩
    have hlen : (a ++ b).length = (b ++ a).length := by simp [Nat.add_comm]
    have hpos : 0 < (b ++ a).length := hlen ▸ Nat.zero_lt_of_lt i.isLt
    refine ⟨⟨(i.val + b.length) % (b ++ a).length, Nat.mod_lt _ hpos⟩, funext fun j ↦ ?_⟩
    rw [hi, cyclicTuple_apply, cyclicTuple_apply]
    have hidx : (((i.val + b.length) % (b ++ a).length) + j.val) % (b ++ a).length =
        ((i.val + j.val) % (a ++ b).length + b.length) % (b ++ a).length := by
      simpa [List.length_append] using mod_add_mod_add_len i.val j.val a.length b.length
    set k : ℕ := (i.val + j.val) % (a ++ b).length
    have hk : k < (a ++ b).length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    rw [List.length_append] at hk
    by_cases hka : k < a.length
    · have hkb : k + b.length < (b ++ a).length := by rw [List.length_append]; omega
      have hidx' : (((i.val + b.length) % (b ++ a).length) + j.val) % (b ++ a).length =
          k + b.length := hidx.trans (Nat.mod_eq_of_lt hkb)
      have hget : (b ++ a)[(((i.val + b.length) % (b ++ a).length) + j.val) % (b ++ a).length]'(
          Nat.mod_lt _ hpos) = (b ++ a)[k + b.length]'hkb := by congr 1
      rw [List.getElem_append_left hka, hget,
        List.getElem_append_right (Nat.le_add_left b.length k)]
      congr 1; omega
    · have hak : a.length ≤ k := Nat.le_of_not_lt hka
      have hkb : k + b.length = (k - a.length) + (b ++ a).length := by
        rw [List.length_append]; omega
      have hltb : k - a.length < (b ++ a).length := by rw [List.length_append]; omega
      have hidx' : (((i.val + b.length) % (b ++ a).length) + j.val) % (b ++ a).length =
          k - a.length := by rw [hidx, hkb, Nat.add_mod_right, Nat.mod_eq_of_lt hltb]
      have hget : (b ++ a)[(((i.val + b.length) % (b ++ a).length) + j.val) % (b ++ a).length]'(
          Nat.mod_lt _ hpos) = (b ++ a)[k - a.length]'hltb := by congr 1
      rw [List.getElem_append_right hak, hget,
        List.getElem_append_left (by omega : k - a.length < b.length)]
  exact subset_antisymm (hsub u v) (hsub v u)

/-- Cyclic equivalence preserves the `(n, R)`-covering-sequence property. -/
theorem isCoveringSequence_iff_of_isRotated [Fintype α] [DecidableEq α]
    {S₁ S₂ : List α} (hrot : List.IsRotated S₁ S₂) (n R : ℕ) :
    IsCoveringSequence S₁ n R ↔ IsCoveringSequence S₂ n R := by
  rw [isCoveringSequence_def, isCoveringSequence_def, cyclicTuples_eq_of_isRotated hrot n]
  obtain ⟨k, rfl⟩ := hrot
  simp

/-- The extended word of length `ℓ + n - 1` associated to a codeword `c` of period `ℓ ≤ c.length`
(`0 < ℓ`), whose `k`-th entry is `c[k % ℓ]`. -/
def extendedWord (c : List α) (ℓ n : ℕ) (hℓ : 0 < ℓ) (hℓc : ℓ ≤ c.length) : List α :=
  (List.range (ℓ + n - 1)).map fun k ↦ c[k % ℓ]'(Nat.lt_of_lt_of_le (Nat.mod_lt k hℓ) hℓc)

/-- The length of `extendedWord c ℓ n hℓ hℓc` is `ℓ + n - 1`. -/
@[simp]
theorem length_extendedWord (c : List α) (ℓ n : ℕ) (hℓ : 0 < ℓ) (hℓc : ℓ ≤ c.length) :
    (extendedWord c ℓ n hℓ hℓc).length = ℓ + n - 1 := by
  simp [extendedWord]

/-- Every cyclic `n`-tuple of a periodic word `c` of period `ℓ` (`0 < ℓ`, `ℓ ∣ c.length`) appears as
a contiguous `n`-tuple of `extendedWord c ℓ n` when `0 < n`. -/
theorem cyclicTuples_subset_contiguousTuples_extendedWord
    {c : List α} {ℓ n : ℕ} (hper : HasPeriod c ℓ) (hℓc : ℓ ≤ c.length) (hn : 0 < n) :
    cyclicTuples c n ⊆ contiguousTuples (extendedWord c ℓ n hper.1 hℓc) n := by
  intro w ⟨i, hi⟩
  have hℓ : 0 < ℓ := hper.1
  have hcne : c ≠ [] := List.ne_nil_of_length_pos (lt_of_lt_of_le hℓ hℓc)
  obtain ⟨_, _, hget⟩ := (hasPeriod_iff_forall_getElem hcne).mp hper
  have hmod : i.val % ℓ < ℓ := Nat.mod_lt i.val hℓ
  refine ⟨i.val % ℓ, by rw [length_extendedWord]; omega, funext fun j ↦ ?_⟩
  rw [hi, cyclicTuple_apply, contiguousTuple_apply]
  simp only [extendedWord, List.getElem_map, List.getElem_range]
  rw [hget ((i.val + j.val) % c.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]
  congr 1; rw [Nat.mod_add_mod, Nat.mod_mod_of_dvd (i.val + j.val) hper.2.1]

/-- Every contiguous length-`n` subword of any prefix of `(List.replicate k S).flatten` (for
nonempty `S`) belongs to `cyclicTuples S n`. -/
theorem contiguousTuples_subset_cyclicTuples_of_isPrefix_replicate
    {S w : List α} (hS : S ≠ []) (k : ℕ)
    (hpref : w <+: (List.replicate k S).flatten) (n : ℕ) :
    contiguousTuples w n ⊆ cyclicTuples S n := by
  have hSpos : 0 < S.length := List.length_pos_of_ne_nil hS
  rintro u ⟨i, hi, rfl⟩
  refine ⟨⟨i % S.length, Nat.mod_lt i hSpos⟩, funext fun j ↦ ?_⟩
  rw [contiguousTuple_apply, cyclicTuple_apply]
  have hij_w : i + j.val < w.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt i) hi
  have hij_rep : i + j.val < (List.replicate k S).flatten.length :=
    lt_of_lt_of_le hij_w hpref.length_le
  have hget_pref : w[i + j.val]'hij_w = ((List.replicate k S).flatten)[i + j.val]'hij_rep :=
    hpref.getElem hij_w
  rw [hget_pref, getElem_flatten_replicate hSpos k (i + j.val) hij_rep]
  congr 1; exact (Nat.mod_add_mod i S.length j.val).symm

end PeriodicityAndRotation

/-! ### Bridges from cyclic and constacyclic linear codes to CSCs -/

section LinearCodeBridges

variable {F : Type*} [Field F]

/-- Every cyclic `n`-tuple of `List.ofFn (cyclicShift F n v)` agrees with a cyclic `n`-tuple of
`List.ofFn v`. -/
theorem cyclicTuples_ofFn_cyclicShift {n : ℕ} (v : Fin n → F) :
    cyclicTuples (List.ofFn (cyclicShift F n v)) n = cyclicTuples (List.ofFn v) n := by
  cases n with
  | zero => simp
  | succ m =>
    have hrot : List.IsRotated (List.ofFn (cyclicShift F (m + 1) v)) (List.ofFn v) := by
      rw [List.ofFn_succ, List.ofFn_succ', List.concat_eq_append]
      simpa [cyclicShift_apply_zero, cyclicShift_apply_succ] using
        (List.IsRotated.cons_append_singleton (a := v (Fin.last m))
          (l := List.ofFn (fun i : Fin m ↦ v i.castSucc)))
    exact cyclicTuples_eq_of_isRotated hrot (m + 1)

private lemma cyclicShiftPerm_pow_val_local {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (((cyclicShiftPerm n) ^ k) j : ℕ) = ((j : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma cyclicShiftPerm_pow_symm_val_local {n : ℕ} [NeZero n] (t : ℕ) (j : Fin n) :
    (((cyclicShiftPerm n) ^ t).symm j : ℕ) = ((j : ℕ) + (n - t % n)) % n := by
  have hpos : 0 < n := NeZero.pos n
  have hsum : (((cyclicShiftPerm n) ^ t)
      ⟨((j : ℕ) + (n - t % n)) % n, Nat.mod_lt _ hpos⟩ : ℕ) = (j : ℕ) := by
    rw [cyclicShiftPerm_pow_val_local, Nat.mod_add_mod]
    have hdiv := Nat.div_add_mod t n
    have hrem := Nat.mod_lt t hpos
    have hadd : (j : ℕ) + (n - t % n) + t = ((j : ℕ) + n * (t / n)) + n := by omega
    rw [hadd, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have heq := congrArg ((cyclicShiftPerm n) ^ t).symm
    (Fin.ext hsum : ((cyclicShiftPerm n) ^ t)
      ⟨((j : ℕ) + (n - t % n)) % n, Nat.mod_lt _ hpos⟩ = j)
  rw [Equiv.symm_apply_apply] at heq
  exact congrArg Fin.val heq.symm

private lemma cyclicShiftEquiv_pow_apply_local (n k : ℕ) (v : Fin n → F) (j : Fin n) :
    ((cyclicShiftEquiv F n) ^ k) v j = v (((cyclicShiftPerm n) ^ k).symm j) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, cyclicShiftEquiv_apply, ih]; rfl

private lemma add_sub_mod_cancel_local (n a b : ℕ) (ha : a < n) (hb : b < n) :
    (b + (n - (n - a) % n)) % n = (a + b) % n := by
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · simp [Nat.mod_eq_of_lt hb]
  · have hlt : n - a < n := Nat.sub_lt (by omega) hapos
    rw [Nat.mod_eq_of_lt hlt, show b + (n - (n - a)) = a + b by omega]

/-- For `n ≠ 0`, the cyclic `n`-tuples of `List.ofFn v` are precisely the iterated right cyclic
shifts `(cyclicShiftEquiv F n ^ k) v`. -/
theorem cyclicTuples_ofFn {n : ℕ} [NeZero n] (v : Fin n → F) :
    cyclicTuples (List.ofFn v) n =
      { w | ∃ k : ℕ, w = ((cyclicShiftEquiv F n) ^ k) v } := by
  have hpos : 0 < n := NeZero.pos n
  ext w
  simp only [mem_cyclicTuples, mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    have hil : (i : ℕ) < n := by simpa using i.isLt
    refine ⟨n - (i : ℕ), funext fun j ↦ ?_⟩
    rw [cyclicTuple_apply, List.getElem_ofFn, cyclicShiftEquiv_pow_apply_local]
    congr 1; ext; dsimp only
    rw [cyclicShiftPerm_pow_symm_val_local, add_sub_mod_cancel_local n i.val j.val hil j.isLt]
    congr 1; exact List.length_ofFn
  · rintro ⟨k, rfl⟩
    have hidx : (n - k % n) % n < (List.ofFn v).length := by
      rw [List.length_ofFn]; exact Nat.mod_lt _ hpos
    refine ⟨⟨(n - k % n) % n, hidx⟩, funext fun j ↦ ?_⟩
    rw [cyclicTuple_apply, List.getElem_ofFn, cyclicShiftEquiv_pow_apply_local]
    congr 1; ext; dsimp only
    rw [cyclicShiftPerm_pow_symm_val_local, List.length_ofFn, Nat.mod_add_mod, Nat.add_comm]

/-- Any cyclic linear code `C : LinearCode F (Fin n)` (`n ≠ 0`) over a finite field with
`coveringRadius (C : Set (Fin n → F)) ≤ R` yields an `(n, n, R)`-covering-sequences code
`List.ofFn '' (C : Set (Fin n → F))`. -/
theorem isCoveringSequenceCode_of_isCyclicCode [Fintype F] [DecidableEq F]
    {n R : ℕ} [NeZero n] {C : LinearCode F (Fin n)} (hcyc : IsCyclicCode C)
    (hcov : coveringRadius (C : Set (Fin n → F)) ≤ R) :
    IsCoveringSequenceCode (List.ofFn '' (C : Set (Fin n → F))) n n R := by
  refine ⟨⟨List.ofFn 0, 0, C.zero_mem, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨v, _, rfl⟩; simp
  · have hunion : (⋃ c ∈ List.ofFn '' (C : Set (Fin n → F)), cyclicTuples c n) =
        (C : Set (Fin n → F)) := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop, exists_exists_and_eq_and,
        SetLike.mem_coe, cyclicTuples_ofFn, mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, k, rfl⟩
        induction k with
        | zero => simpa using hv
        | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hcyc _ ih
      · intro hw; exact ⟨w, hw, 0, by simp⟩
    rw [hunion]; exact hcov

/-- Any orbit transversal `T ⊆ List.ofFn '' (C : Set (Fin n → F))` (`n ≠ 0`) of a cyclic linear
code `C` with `coveringRadius C ≤ R` forms an `(n, n, R)`-covering-sequences code. -/
theorem isCoveringSequenceCode_of_isCyclicCode_orbits [Fintype F] [DecidableEq F]
    {n R : ℕ} [NeZero n] {C : LinearCode F (Fin n)} (hcyc : IsCyclicCode C)
    (hcov : coveringRadius (C : Set (Fin n → F)) ≤ R)
    {T : Set (List F)} (hTsub : T ⊆ List.ofFn '' (C : Set (Fin n → F)))
    (hTorb : ∀ v ∈ C, ∃ s ∈ T, List.IsRotated s (List.ofFn v)) :
    IsCoveringSequenceCode T n n R := by
  have hfull := isCoveringSequenceCode_of_isCyclicCode hcyc hcov
  obtain ⟨s₀, hs₀, _⟩ := hTorb 0 C.zero_mem
  refine ⟨⟨s₀, hs₀⟩, fun s hs ↦ hfull.2.1 s (hTsub hs), ?_⟩
  have hunion : (⋃ s ∈ T, cyclicTuples s n) =
      (⋃ c ∈ List.ofFn '' (C : Set (Fin n → F)), cyclicTuples c n) := by
    apply subset_antisymm
    · exact Set.iUnion₂_mono' fun s hs ↦ ⟨s, hTsub hs, subset_rfl⟩
    · intro w hw_mem
      rw [Set.mem_iUnion₂] at hw_mem
      obtain ⟨c, ⟨v, hv, rfl⟩, hw⟩ := hw_mem
      obtain ⟨s, hs, hrot⟩ := hTorb v hv
      exact Set.mem_iUnion₂.mpr ⟨s, hs, (cyclicTuples_eq_of_isRotated hrot n).symm ▸ hw⟩
  rw [hunion]; exact hfull.2.2

/-- The length-`(orderOf γ * n)` constacyclic cycle generated by a word `c : Fin n → F` under
`γ : Fˣ` (`n ≠ 0`), whose `t`-th coordinate is `(((constacyclicShiftEquiv F n γ)⁻¹ ^ t) c) 0`. -/
noncomputable def constacyclicCycle {n : ℕ} [NeZero n] (γ : Fˣ) (c : Fin n → F) : List F :=
  List.ofFn fun t : Fin (orderOf γ * n) ↦
    (((constacyclicShiftEquiv F n γ)⁻¹ ^ (t : ℕ)) c) ⟨0, NeZero.pos n⟩

/-- The length of `constacyclicCycle γ c` is `orderOf γ * n`. -/
@[simp]
theorem length_constacyclicCycle {n : ℕ} [NeZero n] (γ : Fˣ) (c : Fin n → F) :
    (constacyclicCycle γ c).length = orderOf γ * n := by
  simp [constacyclicCycle]

private lemma constacyclicShiftEquiv_inv_pow_zero_apply_aux {n : ℕ} [NeZero n] (γ : Fˣ)
    (j : ℕ) (hj : j < n) (w : Fin n → F) :
    (((constacyclicShiftEquiv F n γ)⁻¹ ^ j) w) ⟨0, NeZero.pos n⟩ = w ⟨j, hj⟩ := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (by omega) ((constacyclicShiftEquiv F n γ)⁻¹ w)]
    change (constacyclicShiftEquiv F n γ).symm w ⟨j, by omega⟩ = w ⟨j + 1, hj⟩
    rw [constacyclicShiftEquiv_symm_apply]
    have hperm : (cyclicShiftPerm n ⟨j, by omega⟩ : ℕ) = j + 1 := by
      rw [cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt hj]
    have hne : (cyclicShiftPerm n ⟨j, by omega⟩ : ℕ) ≠ 0 := by omega
    split_ifs with h0
    · exact absurd h0 hne
    · congr 1; exact Fin.ext hperm

private lemma constacyclicShiftEquiv_inv_pow_zero_apply {n : ℕ} [NeZero n] (γ : Fˣ)
    (j : Fin n) (w : Fin n → F) :
    (((constacyclicShiftEquiv F n γ)⁻¹ ^ (j : ℕ)) w) ⟨0, NeZero.pos n⟩ = w j :=
  constacyclicShiftEquiv_inv_pow_zero_apply_aux γ j.val j.isLt w

/-- Pointwise evaluation of `constacyclicCycle γ c` at any natural index `k` (for finite `F`):
`(constacyclicCycle γ c)[k % (orderOf γ * n)] = (((constacyclicShiftEquiv F n γ)⁻¹ ^ k) c) 0`. -/
theorem getElem_constacyclicCycle [Finite F] {n : ℕ} [NeZero n] (γ : Fˣ)
    (c : Fin n → F) (k : ℕ) :
    (constacyclicCycle γ c)[k % (orderOf γ * n)]'(by
      rw [length_constacyclicCycle]
      exact Nat.mod_lt k (Nat.mul_pos (orderOf_pos γ) (NeZero.pos n))) =
      (((constacyclicShiftEquiv F n γ)⁻¹ ^ k) c) ⟨0, NeZero.pos n⟩ := by
  have hlt : k % (orderOf γ * n) < orderOf γ * n :=
    Nat.mod_lt k (Nat.mul_pos (orderOf_pos γ) (NeZero.pos n))
  have hof : (constacyclicCycle γ c)[k % (orderOf γ * n)]'(by
      rw [length_constacyclicCycle]; exact hlt) =
      (((constacyclicShiftEquiv F n γ)⁻¹ ^ (k % (orderOf γ * n))) c) ⟨0, NeZero.pos n⟩ := by
    have hlt' : k % (orderOf γ * n) < (List.ofFn fun t : Fin (orderOf γ * n) ↦
        (((constacyclicShiftEquiv F n γ)⁻¹ ^ (t : ℕ)) c) ⟨0, NeZero.pos n⟩).length := by
      simpa using hlt
    change (List.ofFn fun t : Fin (orderOf γ * n) ↦
      (((constacyclicShiftEquiv F n γ)⁻¹ ^ (t : ℕ)) c) ⟨0, NeZero.pos n⟩)[k %
        (orderOf γ * n)]'hlt' = _
    rw [List.getElem_ofFn]
  rw [hof]
  have hord : ((constacyclicShiftEquiv F n γ)⁻¹ ^ (orderOf γ * n)) = 1 := by
    rw [inv_pow, constacyclicShiftEquiv_pow_orderOf_mul, inv_one]
  have hdiv := Nat.div_add_mod k (orderOf γ * n)
  conv_rhs => rw [← hdiv, pow_add, mul_apply_eq_comp, pow_mul, hord, one_pow]
  rfl

/-- Over a finite field `F` (`n ≠ 0`), the cyclic `n`-tuples of `constacyclicCycle γ c`
are the iterated inverse `γ`-constacyclic shifts `((constacyclicShiftEquiv F n γ)⁻¹ ^ t) c`. -/
theorem cyclicTuples_constacyclicCycle [Finite F] {n : ℕ} [NeZero n] (γ : Fˣ)
    (c : Fin n → F) :
    cyclicTuples (constacyclicCycle γ c) n =
      { w | ∃ t : ℕ, w = ((constacyclicShiftEquiv F n γ)⁻¹ ^ t) c } := by
  have hpos : 0 < orderOf γ * n := Nat.mul_pos (orderOf_pos γ) (NeZero.pos n)
  ext w
  simp only [mem_cyclicTuples, mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i.val, funext fun j ↦ ?_⟩
    rw [cyclicTuple_apply]
    have hget : (constacyclicCycle γ c)[(i.val + j.val) % (constacyclicCycle γ c).length]'(
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        (((constacyclicShiftEquiv F n γ)⁻¹ ^ (i.val + j.val)) c) ⟨0, NeZero.pos n⟩ := by
      simpa [length_constacyclicCycle] using getElem_constacyclicCycle γ c (i.val + j.val)
    rw [hget]
    have hzero := constacyclicShiftEquiv_inv_pow_zero_apply γ j
      (((constacyclicShiftEquiv F n γ)⁻¹ ^ i.val) c)
    rw [← mul_apply_eq_comp, ← pow_add, add_comm] at hzero
    exact hzero
  · rintro ⟨t, rfl⟩
    have hlt : t % (orderOf γ * n) < (constacyclicCycle γ c).length := by
      rw [length_constacyclicCycle]; exact Nat.mod_lt t hpos
    refine ⟨⟨t % (orderOf γ * n), hlt⟩, funext fun j ↦ ?_⟩
    rw [cyclicTuple_apply]
    have hget : (constacyclicCycle γ c)[((t % (orderOf γ * n)) + j.val) %
        (constacyclicCycle γ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hlt)) =
        (((constacyclicShiftEquiv F n γ)⁻¹ ^ (t + j.val)) c) ⟨0, NeZero.pos n⟩ := by
      simpa [length_constacyclicCycle, Nat.mod_add_mod] using
        getElem_constacyclicCycle γ c (t + j.val)
    rw [hget]
    have hzero := constacyclicShiftEquiv_inv_pow_zero_apply γ j
      (((constacyclicShiftEquiv F n γ)⁻¹ ^ t) c)
    rw [← mul_apply_eq_comp, ← pow_add, add_comm] at hzero
    exact hzero.symm

/-- If `C : LinearCode F (Fin n)` (`n ≠ 0`) over a finite field is `γ`-constacyclic
(`IsConstacyclicCode γ C`), then `C` is also closed under `(constacyclicShiftEquiv F n γ)⁻¹`. -/
theorem inv_constacyclicShiftEquiv_mem_of_isConstacyclicCode [Finite F] {n : ℕ} [NeZero n]
    {γ : Fˣ} {C : LinearCode F (Fin n)} (hconst : IsConstacyclicCode γ C)
    {v : Fin n → F} (hv : v ∈ C) :
    (constacyclicShiftEquiv F n γ)⁻¹ v ∈ C := by
  have hpos : 0 < orderOf γ * n := Nat.mul_pos (orderOf_pos γ) (NeZero.pos n)
  have hpow : ∀ k : ℕ, ((constacyclicShiftEquiv F n γ) ^ k) v ∈ C := fun k ↦ by
    induction k with
    | zero => simpa using hv
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hconst _ ih
  have hinv : (constacyclicShiftEquiv F n γ)⁻¹ v =
      ((constacyclicShiftEquiv F n γ) ^ (orderOf γ * n - 1)) v := by
    have hmul : (constacyclicShiftEquiv F n γ) *
        (constacyclicShiftEquiv F n γ) ^ (orderOf γ * n - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hpos, constacyclicShiftEquiv_pow_orderOf_mul]
    exact LinearEquiv.congr_fun (inv_eq_of_mul_eq_one_right hmul) v
  rw [hinv]
  exact hpow (orderOf γ * n - 1)

/-- The constacyclic cycles `{ constacyclicCycle γ c | c ∈ C }` of a `γ`-constacyclic code `C` of
length `n ≠ 0` and covering radius `≤ R` form an `(n, orderOf γ * n, R)`-CSC over `F`. -/
theorem isCoveringSequenceCode_of_isConstacyclicCode [Fintype F] [DecidableEq F]
    {n R : ℕ} [NeZero n] {γ : Fˣ} {C : LinearCode F (Fin n)}
    (hconst : IsConstacyclicCode γ C)
    (hcov : coveringRadius (C : Set (Fin n → F)) ≤ R) :
    IsCoveringSequenceCode (constacyclicCycle γ '' (C : Set (Fin n → F))) n (orderOf γ * n) R := by
  refine ⟨⟨constacyclicCycle γ 0, 0, C.zero_mem, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨c, _, rfl⟩; exact length_constacyclicCycle γ c
  · have hunion : (⋃ s ∈ constacyclicCycle γ '' (C : Set (Fin n → F)), cyclicTuples s n) =
        (C : Set (Fin n → F)) := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop, exists_exists_and_eq_and,
        SetLike.mem_coe, cyclicTuples_constacyclicCycle, mem_ofPred_eq]
      constructor
      · rintro ⟨c, hc, t, rfl⟩
        induction t with
        | zero => simpa using hc
        | succ t ih =>
          rw [pow_succ', mul_apply_eq_comp]
          exact inv_constacyclicShiftEquiv_mem_of_isConstacyclicCode hconst ih
      · intro hw; exact ⟨w, hw, 0, by simp⟩
    rw [hunion]; exact hcov

/-- Any orbit transversal `T ⊆ constacyclicCycle γ '' (C : Set (Fin n → F))` of the constacyclic
cycles of `C` forms an `(n, orderOf γ * n, R)`-CSC over `F`. -/
theorem isCoveringSequenceCode_of_isConstacyclicCode_orbits [Fintype F] [DecidableEq F]
    {n R : ℕ} [NeZero n] {γ : Fˣ} {C : LinearCode F (Fin n)}
    (hconst : IsConstacyclicCode γ C)
    (hcov : coveringRadius (C : Set (Fin n → F)) ≤ R)
    {T : Set (List F)} (hTsub : T ⊆ constacyclicCycle γ '' (C : Set (Fin n → F)))
    (hTorb : ∀ c ∈ C, ∃ s ∈ T, List.IsRotated s (constacyclicCycle γ c)) :
    IsCoveringSequenceCode T n (orderOf γ * n) R := by
  have hfull := isCoveringSequenceCode_of_isConstacyclicCode hconst hcov
  obtain ⟨s₀, hs₀, _⟩ := hTorb 0 C.zero_mem
  refine ⟨⟨s₀, hs₀⟩, fun s hs ↦ hfull.2.1 s (hTsub hs), ?_⟩
  have hunion : (⋃ s ∈ T, cyclicTuples s n) =
      (⋃ s ∈ constacyclicCycle γ '' (C : Set (Fin n → F)), cyclicTuples s n) := by
    apply subset_antisymm
    · exact Set.iUnion₂_mono' fun s hs ↦ ⟨s, hTsub hs, subset_rfl⟩
    · intro w hw_mem
      rw [Set.mem_iUnion₂] at hw_mem
      obtain ⟨s', ⟨c, hc, rfl⟩, hw⟩ := hw_mem
      obtain ⟨s, hs, hrot⟩ := hTorb c hc
      exact Set.mem_iUnion₂.mpr ⟨s, hs, (cyclicTuples_eq_of_isRotated hrot n).symm ▸ hw⟩
  rw [hunion]; exact hfull.2.2

end LinearCodeBridges

/-! ### `p`-Fold column interleaving of parity-check matrices -/

section Interleaving

variable {F ρ : Type*} [Field F]

@[simp] private lemma divNat_finProdFinEquiv {m p : ℕ} (j : Fin m) (t : Fin p) :
    (finProdFinEquiv (j, t)).divNat = j :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, t))

@[simp] private lemma modNat_finProdFinEquiv {m p : ℕ} (j : Fin m) (t : Fin p) :
    (finProdFinEquiv (j, t)).modNat = t :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, t))

private lemma finProdFinEquiv_val {m p : ℕ} (j : Fin m) (t : Fin p) :
    (finProdFinEquiv (j, t) : ℕ) = t.val + p * j.val :=
  rfl

/-- The `p`-fold column-interleaved parity-check matrix `H^{(p)}` of `H : Matrix ρ (Fin n) F`,
with rows `ρ × Fin p` and columns `Fin (n * p)`. -/
def interleaveParityCheck (p : ℕ) {n : ℕ} (H : Matrix ρ (Fin n) F) :
    Matrix (ρ × Fin p) (Fin (n * p)) F :=
  fun (i, t) col ↦ let js := finProdFinEquiv.symm col; if t = js.2 then H i js.1 else 0

/-- Entry evaluation of `interleaveParityCheck p H` at `(i, t)` and `finProdFinEquiv (j, s)`. -/
@[simp]
theorem interleaveParityCheck_apply (p : ℕ) {n : ℕ} (H : Matrix ρ (Fin n) F)
    (i : ρ) (t : Fin p) (j : Fin n) (s : Fin p) :
    interleaveParityCheck p H (i, t) (finProdFinEquiv (j, s)) = if t = s then H i j else 0 := by
  simp [interleaveParityCheck]

omit [Field F] in
/-- The `t`-th de-interleaved slice `Fin n → F` of a word `x : Fin (n * p) → F`. -/
def deinterleaveSlice (p : ℕ) {n : ℕ} (x : Fin (n * p) → F) (t : Fin p) : Fin n → F :=
  fun j ↦ x (finProdFinEquiv (j, t))

omit [Field F] in
/-- Pointwise evaluation of `deinterleaveSlice`. -/
@[simp, grind =]
theorem deinterleaveSlice_apply (p : ℕ) {n : ℕ} (x : Fin (n * p) → F) (t : Fin p) (j : Fin n) :
    deinterleaveSlice p x t j = x (finProdFinEquiv (j, t)) := rfl

/-- The `p`-fold interleaved linear code `C^{(p)} ≤ Fin (n * p) → F` consisting of words whose `p`
de-interleaved slices all belong to `C`. -/
def interleaveCode (p : ℕ) {n : ℕ} (C : LinearCode F (Fin n)) : LinearCode F (Fin (n * p)) where
  carrier := { x | ∀ t : Fin p, deinterleaveSlice p x t ∈ C }
  zero_mem' _ := C.zero_mem
  add_mem' hx hy t := C.add_mem (hx t) (hy t)
  smul_mem' a _ hx t := C.smul_mem a (hx t)

/-- Membership in `interleaveCode p C`. -/
@[simp, grind =]
theorem mem_interleaveCode_iff (p : ℕ) {n : ℕ} {C : LinearCode F (Fin n)} {x : Fin (n * p) → F} :
    x ∈ interleaveCode p C ↔ ∀ t : Fin p, deinterleaveSlice p x t ∈ C := Iff.rfl

/-- Syndrome evaluation of `interleaveParityCheck p H` on `x` splits slice-by-slice into
`(H *ᵥ deinterleaveSlice p x t) i`. -/
theorem mulVec_interleaveParityCheck (p : ℕ) {n : ℕ} (H : Matrix ρ (Fin n) F)
    (x : Fin (n * p) → F) (i : ρ) (t : Fin p) :
    (interleaveParityCheck p H *ᵥ x) (i, t) = (H *ᵥ deinterleaveSlice p x t) i := by
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right,
    Finset.sum_eq_single t]
  · simp [interleaveParityCheck_apply, Matrix.mulVec, dotProduct]
  · intro s _ hst
    exact Finset.sum_eq_zero fun j _ ↦ by simp [interleaveParityCheck_apply, hst.symm]
  · intro ht; exact absurd (Finset.mem_univ t) ht

/-- If `H` is a parity-check matrix of `C`, then `interleaveParityCheck p H` is a parity-check
matrix of `interleaveCode p C`. -/
theorem isParityCheckMatrix_interleaveParityCheck (p : ℕ) {n : ℕ}
    {C : LinearCode F (Fin n)} {H : Matrix ρ (Fin n) F} (hH : C.IsParityCheckMatrix H) :
    (interleaveCode p C).IsParityCheckMatrix (interleaveParityCheck p H) := by
  rw [LinearCode.isParityCheckMatrix_def] at hH ⊢
  rw [← hH]
  ext x
  simp only [Matrix.checkedBy_def, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    mem_interleaveCode_iff]
  rw [funext_iff, Prod.forall]
  simp_rw [Pi.zero_apply, mulVec_interleaveParityCheck, funext_iff, Pi.zero_apply]
  exact forall_comm

/-- The `F`-linear isomorphism between `Fin p → C` and `interleaveCode p C`. -/
def interleaveCodeEquiv (p : ℕ) {n : ℕ} (C : LinearCode F (Fin n)) :
    (Fin p → C) ≃ₗ[F] interleaveCode p C where
  toFun f :=
    ⟨fun col ↦ let js := finProdFinEquiv.symm col; (f js.2).val js.1, fun t ↦ by
      have heq : deinterleaveSlice p
          (fun col ↦ let js := finProdFinEquiv.symm col; (f js.2).val js.1) t = (f t).val := by
        ext j; simp
      rw [heq]; exact (f t).property⟩
  invFun x t := ⟨deinterleaveSlice p x.val t, x.property t⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv f := by ext t j; simp
  right_inv x := by ext col; obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective col; simp

/-- The dimension of `interleaveCode p C` is `p * Module.finrank F C`. -/
@[simp]
theorem finrank_interleaveCode (p : ℕ) {n : ℕ} (C : LinearCode F (Fin n)) :
    Module.finrank F (interleaveCode p C) = p * Module.finrank F C := by
  rw [← (interleaveCodeEquiv p C).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

omit [Field F] in
/-- Hamming distance decomposes additively across the `p` de-interleaved slices. -/
theorem hammingDist_eq_sum_deinterleaveSlice [DecidableEq F] (p : ℕ) {n : ℕ}
    (x y : Fin (n * p) → F) :
    hammingDist x y =
      ∑ t : Fin p, hammingDist (deinterleaveSlice p x t) (deinterleaveSlice p y t) := by
  simp only [hammingDist, Finset.card_filter]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- Over a finite field `F`, the covering radius of `interleaveCode p C` is `p * coveringRadius C`.
-/
@[simp]
theorem coveringRadius_interleaveCode [Fintype F] [DecidableEq F]
    {p n : ℕ} (C : LinearCode F (Fin n)) :
    coveringRadius (interleaveCode p C : Set (Fin (n * p) → F)) =
      p * coveringRadius (C : Set (Fin n → F)) := by
  classical
  have hCne : (C : Set (Fin n → F)).Nonempty := ⟨0, C.zero_mem⟩
  have hCpne : (interleaveCode p C : Set (Fin (n * p) → F)).Nonempty :=
    ⟨0, (interleaveCode p C).zero_mem⟩
  apply le_antisymm
  · rw [coveringRadius_le_iff hCpne]
    intro y
    have hslice : ∀ t : Fin p, ∃ c ∈ C,
        hammingDist (deinterleaveSlice p y t) c ≤ coveringRadius (C : Set (Fin n → F)) := fun t ↦ by
      obtain ⟨c, hc, hball⟩ := (coveringRadius_le_iff hCne).mp le_rfl (deinterleaveSlice p y t)
      exact ⟨c, hc, (hammingDist_comm _ _).trans_le (mem_hammingBall.mp hball)⟩
    choose c hc hdist using hslice
    let c' : Fin (n * p) → F := fun col ↦ let js := finProdFinEquiv.symm col; c js.2 js.1
    have hslice_c' : ∀ t : Fin p, deinterleaveSlice p c' t = c t := fun t ↦ by ext j; simp [c']
    refine ⟨c', fun t ↦ hslice_c' t ▸ hc t, mem_hammingBall.mpr ?_⟩
    rw [hammingDist_comm, hammingDist_eq_sum_deinterleaveSlice]
    calc
      ∑ t : Fin p, hammingDist (deinterleaveSlice p y t) (deinterleaveSlice p c' t)
        = ∑ t : Fin p, hammingDist (deinterleaveSlice p y t) (c t) := by simp_rw [hslice_c']
      _ ≤ ∑ _t : Fin p, coveringRadius (C : Set (Fin n → F)) :=
            Finset.sum_le_sum fun t _ ↦ hdist t
      _ = p * coveringRadius (C : Set (Fin n → F)) := by simp
  · by_cases hR : coveringRadius (C : Set (Fin n → F)) = 0
    · simp [hR]
    · have hnot : ¬ coveringRadius (C : Set (Fin n → F)) ≤
          coveringRadius (C : Set (Fin n → F)) - 1 := by omega
      rw [coveringRadius_le_iff hCne] at hnot
      push Not at hnot
      obtain ⟨y₀, hy₀⟩ := hnot
      have hy₀_ge : ∀ c ∈ C, coveringRadius (C : Set (Fin n → F)) ≤ hammingDist y₀ c := fun c hc ↦
        by have hlt : coveringRadius (C : Set (Fin n → F)) - 1 < hammingDist c y₀ := by
             simpa [mem_hammingBall] using hy₀ c hc
           rw [hammingDist_comm] at hlt; omega
      let y : Fin (n * p) → F := fun col ↦ y₀ (finProdFinEquiv.symm col).1
      have hy_slice : ∀ t : Fin p, deinterleaveSlice p y t = y₀ := fun t ↦ by ext j; simp [y]
      obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf y hCpne
      have hy_inf : p * coveringRadius (C : Set (Fin n → F)) ≤
          hammingDistInf y (interleaveCode p C : Set (Fin (n * p) → F)) := by
        rw [← hdist, hammingDist_eq_sum_deinterleaveSlice]
        calc
          p * coveringRadius (C : Set (Fin n → F))
            = ∑ _t : Fin p, coveringRadius (C : Set (Fin n → F)) := by simp
          _ ≤ ∑ t : Fin p, hammingDist (deinterleaveSlice p y t) (deinterleaveSlice p c t) :=
              Finset.sum_le_sum fun t _ ↦ hy_slice t ▸ hy₀_ge _ (hc t)
      exact hy_inf.trans (hammingDistInf_le_coveringRadius hCpne y)

private lemma deinterleave_zero_idx {p n j : ℕ} (hp : 0 < p) (hn : 0 < n) (hj : j < n) :
    (p * j + (n * p - 1)) % (n * p) = (p - 1) + p * ((j + (n - 1)) % n) := by
  have hpos : 0 < n * p := Nat.mul_pos hn hp
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [mul_zero, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.one_pos), zero_add,
      Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos)]
    zify [hn, hp, hpos]; ring
  · have hsub1 : p * j + (n * p - 1) = (p - 1) + p * (j - 1) + n * p := by
      have h1 : p ≤ p * j := Nat.le_mul_of_pos_right p hjpos
      zify [h1, hpos, hjpos, hp]; ring
    have hlt1 : (p - 1) + p * (j - 1) < n * p := by
      have hle : j - 1 ≤ n - 1 := by omega
      calc (p - 1) + p * (j - 1) ≤ (p - 1) + p * (n - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left p hle) _
        _ = n * p - 1 := by zify [hn, hp, hpos]; ring
        _ < n * p := Nat.sub_lt hpos Nat.one_pos
    rw [hsub1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
      show j + (n - 1) = (j - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma deinterleaveSlice_constacyclicShift_zero {p n : ℕ} [NeZero p] [NeZero n]
    (γ : Fˣ) (x : Fin (n * p) → F) :
    deinterleaveSlice p (constacyclicShift F (n * p) γ x) ⟨0, NeZero.pos p⟩ =
      constacyclicShift F n γ
        (deinterleaveSlice p x ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩) := by
  have hp : 0 < p := NeZero.pos p
  have hn : 0 < n := NeZero.pos n
  have hne_prod : NeZero (n * p) := ⟨Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne p)⟩
  ext j
  rw [deinterleaveSlice_apply, constacyclicShift_apply, constacyclicShift_apply]
  have hfin : (finProdFinEquiv (j, (0 : Fin p)) : ℕ) = p * j.val := by
    rw [finProdFinEquiv_val, Fin.val_zero, zero_add]
  have hidx : ((cyclicShiftPerm (n * p)).symm (finProdFinEquiv (j, (0 : Fin p))) : ℕ) =
      (finProdFinEquiv ((cyclicShiftPerm n).symm j,
        ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) : ℕ) := by
    simp only [@cyclicShiftPerm_symm_apply_val (n * p) hne_prod, cyclicShiftPerm_symm_apply_val,
      finProdFinEquiv_val, Fin.val_zero, zero_add]
    exact deinterleave_zero_idx hp hn j.isLt
  have hperm_eq : (cyclicShiftPerm (n * p)).symm (finProdFinEquiv (j, (0 : Fin p))) =
      finProdFinEquiv ((cyclicShiftPerm n).symm j, ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) :=
    Fin.ext hidx
  have hzero_iff : (finProdFinEquiv (j, (0 : Fin p)) : ℕ) = 0 ↔ (j : ℕ) = 0 := by
    rw [hfin]; exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (NeZero.ne p), fun h ↦ by simp [h]⟩
  change (if (finProdFinEquiv (j, (0 : Fin p)) : ℕ) = 0 then
      x ((cyclicShiftPerm (n * p)).symm (finProdFinEquiv (j, (0 : Fin p)))) * (γ : F)
    else x ((cyclicShiftPerm (n * p)).symm (finProdFinEquiv (j, (0 : Fin p))))) =
    if (j : ℕ) = 0 then
      x (finProdFinEquiv ((cyclicShiftPerm n).symm j, ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩)) * (γ : F)
    else x (finProdFinEquiv ((cyclicShiftPerm n).symm j, ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩))
  rw [hperm_eq, ite_congr (propext hzero_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)]

private lemma deinterleaveSlice_constacyclicShift_succ {p n : ℕ} [NeZero p] [NeZero n]
    (γ : Fˣ) (x : Fin (n * p) → F) (t : ℕ) (ht : t + 1 < p) :
    deinterleaveSlice p (constacyclicShift F (n * p) γ x) ⟨t + 1, ht⟩ =
      deinterleaveSlice p x ⟨t, by omega⟩ := by
  have hp : 0 < p := NeZero.pos p
  have hn : 0 < n := NeZero.pos n
  have hpos_prod : 0 < n * p := Nat.mul_pos hn hp
  have hne_prod : NeZero (n * p) := ⟨Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne p)⟩
  ext j
  rw [deinterleaveSlice_apply, constacyclicShift_apply, deinterleaveSlice_apply]
  have hfin : (finProdFinEquiv (j, ⟨t + 1, ht⟩) : ℕ) = (t + 1) + p * j.val := rfl
  rw [ite_eq_right (by omega)]
  congr 1; ext
  rw [@cyclicShiftPerm_symm_apply_val (n * p) hne_prod, hfin, finProdFinEquiv_val]
  have hsub : (t + 1) + p * (j : ℕ) + (n * p - 1) = (t + p * (j : ℕ)) + n * p := by omega
  have hlt : t + p * (j : ℕ) < n * p := by
    calc t + p * (j : ℕ) ≤ (p - 1) + p * (n - 1) :=
          Nat.add_le_add (by omega) (Nat.mul_le_mul_left p (by omega))
      _ = n * p - 1 := by zify [hn, hp, hpos_prod]; ring
      _ < n * p := Nat.sub_lt hpos_prod Nat.one_pos
  rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- `p`-Fold interleaving preserves `γ`-constacyclicity for every unit `γ : Fˣ` (`p ≠ 0`). -/
theorem isConstacyclicCode_interleaveCode {p n : ℕ} [NeZero p] {γ : Fˣ}
    {C : LinearCode F (Fin n)} (hconst : IsConstacyclicCode γ C) :
    IsConstacyclicCode γ (interleaveCode p C) := by
  cases n with
  | zero =>
    intro x _ t
    have hzero : deinterleaveSlice p (constacyclicShift F (0 * p) γ x) t = 0 := by
      ext j; exact Fin.elim0 j
    rw [hzero]; exact C.zero_mem
  | succ m =>
    intro x hx t
    rcases t with ⟨t, ht⟩
    cases t with
    | zero => rw [deinterleaveSlice_constacyclicShift_zero]; exact hconst _ (hx _)
    | succ t' => rw [deinterleaveSlice_constacyclicShift_succ]; exact hx _

/-- `p`-Fold interleaving preserves cyclicity (`p ≠ 0`). -/
theorem isCyclicCode_interleaveCode {p n : ℕ} [NeZero p]
    {C : LinearCode F (Fin n)} (hcyc : IsCyclicCode C) :
    IsCyclicCode (interleaveCode p C) := by
  rw [← isConstacyclicCode_one_iff_isCyclicCode] at hcyc ⊢
  exact isConstacyclicCode_interleaveCode hcyc

end Interleaving

/-! ### Concrete positive and negative witnesses over `ZMod 2` -/

section ConcreteWitnesses

/-- Positive witness: `[0, 1]` over `ZMod 2` is a `(2, 1)`-covering sequence. -/
theorem isCoveringSequence_witness_zmod_two :
    IsCoveringSequence ([0, 1] : List (ZMod 2)) 2 1 := by
  rw [isCoveringSequence_iff]
  refine ⟨by decide, fun y ↦ ?_⟩
  have hy : y = ![0, 0] ∨ y = ![0, 1] ∨ y = ![1, 0] ∨ y = ![1, 1] := by
    rcases Fin.exists_fin_two.mp ⟨y 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨y 1, rfl⟩ with h1 | h1
    · exact Or.inl (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    · exact Or.inr (Or.inl (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))))
  rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact ⟨cyclicTuple [0, 1] 2 ⟨0, by decide⟩, ⟨⟨0, by decide⟩, rfl⟩, by decide⟩
    | exact ⟨cyclicTuple [0, 1] 2 ⟨1, by decide⟩, ⟨⟨1, by decide⟩, rfl⟩, by decide⟩

/-- Positive full-period witness: `[0, 1]` over `ZMod 2` has full period. -/
theorem isFullPeriod_witness_zmod_two : IsFullPeriod ([0, 1] : List (ZMod 2)) :=
  isFullPeriod_of_prime_length (by decide) (by rintro ⟨a, ha⟩; fin_cases a <;> cases ha)

/-- Negative period witness: `[0, 1, 0, 1]` over `ZMod 2` is degenerated with period `2`. -/
theorem isDegenerated_witness_zmod_two : IsDegenerated ([0, 1, 0, 1] : List (ZMod 2)) :=
  ⟨2, by decide, by decide, by decide, [0, 1], rfl, rfl⟩

/-- Negative covering-sequence witness: `[0, 1, 0, 1]` over `ZMod 2` is not a
`(3, 0)`-covering sequence because `(0, 0, 0)` does not appear among its cyclic `3`-tuples. -/
theorem not_isCoveringSequence_witness_zmod_two :
    ¬ IsCoveringSequence ([0, 1, 0, 1] : List (ZMod 2)) 3 0 := by
  rw [isCoveringSequence_iff]
  rintro ⟨_, hcov⟩
  obtain ⟨w, ⟨i, rfl⟩, hw⟩ := hcov (fun _ ↦ 0)
  fin_cases i <;> revert hw <;> decide

end ConcreteWitnesses

end InformationTheory
