module

public import PaperLib.Computability.AlgorithmicRandomness.OracleTest
public import PaperLib.Computability.AlgorithmicRandomness.Schnorr
public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import PaperLib.Computability.KolmogorovComplexity.UpperBound

/-!
# K-Triviality and Lowness for Martin-Löf Randomness

This module defines K-triviality (`Computability.IsKTrivial`) and lowness for Martin-Löf randomness
(`Computability.IsLowForMartinLofRandom`) on binary Cantor space `ℕ → Bool` and establishes their
foundational closure, separation, and measure-zero properties under standard Lean axioms:

- **K-triviality** (`Computability.IsKTrivial`): initial-segment prefix-free Kolmogorov complexity
  bounded within an additive constant of `prefixComplexity (List.replicate ℓ false)` (equivalently
  `prefixComplexityNat ℓ`, `AsymptoticLe`, or `AsymptoticEq`), computable sequences are K-trivial
  (`Computability.isKTrivial_of_computable`), and K-triviality is invariant under cofinite
  modifications (`Computability.isKTrivial_congr_atTop`).
- **Lowness for Martin-Löf randomness** (`Computability.IsLowForMartinLofRandom`): sequences `X`
  preserving every Martin-Löf random sequence (`∀ R, IsMartinLofRandom R ↔
  IsOracleMartinLofRandom X R`), downward closure under `TuringReducible`
  (`Computability.IsLowForMartinLofRandom.mono_turingReducible`), computability sufficiency
  (`Computability.isLowForMartinLofRandom_of_computable`), and cofinite-modification invariance
  (`Computability.isLowForMartinLofRandom_congr_atTop`).
- **Disjointness from Martin-Löf randomness and full-measure non-triviality**: no Martin-Löf
  random sequence is K-trivial (`Computability.not_isKTrivial_of_isMartinLofRandom`) or low for
  Martin-Löf randomness (`Computability.not_isLowForMartinLofRandom_of_isMartinLofRandom`),
  yielding full fair-coin measure of non-K-trivial and non-low sequences together with explicit
  positive and negative witnesses.

## Main declarations

- `Computability.IsKTrivial`, `Computability.isKTrivial_iff_prefixComplexityNat`,
  `Computability.isKTrivial_iff_asymptoticLe`, `Computability.isKTrivial_iff_asymptoticEq`:
  K-triviality on `ℕ → Bool` and equivalent complexity characterizations.
- `Computability.isKTrivial_of_computable`, `Computability.IsKTrivial.congr_atTop`,
  `Computability.isKTrivial_congr_atTop`: K-triviality of computable sequences and cofinite
  modification invariance.
- `Computability.IsLowForMartinLofRandom`, `Computability.isLowForMartinLofRandom_iff_forall_imp`,
  `Computability.isLowForMartinLofRandom_of_computable`,
  `Computability.IsLowForMartinLofRandom.mono_turingReducible`,
  `Computability.isLowForMartinLofRandom_congr_atTop`: lowness for Martin-Löf randomness and its
  basic closure properties.
- `Computability.not_isKTrivial_of_isMartinLofRandom`,
  `Computability.not_isLowForMartinLofRandom_of_isMartinLofRandom`,
  `Computability.ae_not_isKTrivial`, `Computability.ae_not_isLowForMartinLofRandom`: disjointness
  from Martin-Löf randomness and almost-everywhere failure under `fairCoinMeasure`.

## References

* Antonio Montalban, Theodore A. Slaman, *K-trivials are NCR*, arXiv:0812.1600 (2008) (source
  licensed under CC-PDDC).
-/

public section

namespace Computability

section KTriviality

/-- An infinite binary sequence `X : ℕ → Bool` is *K-trivial* if there exists `k : ℕ` such that
`prefixComplexity (prefixWord X ℓ) ≤ prefixComplexity (List.replicate ℓ false) + k` for every
prefix length `ℓ : ℕ`. -/
def IsKTrivial (X : ℕ → Bool) : Prop :=
  ∃ k : ℕ, ∀ ℓ : ℕ,
    prefixComplexity (prefixWord X ℓ) ≤ prefixComplexity (List.replicate ℓ false) + k

/-- Definitional equality unfolding `Computability.IsKTrivial`. -/
lemma isKTrivial_def (X : ℕ → Bool) :
    IsKTrivial X =
      (∃ k : ℕ, ∀ ℓ : ℕ,
        prefixComplexity (prefixWord X ℓ) ≤ prefixComplexity (List.replicate ℓ false) + k) := by
  rfl

@[simp, grind =]
lemma isKTrivial_iff {X : ℕ → Bool} :
    IsKTrivial X ↔
      ∃ k : ℕ, ∀ ℓ : ℕ,
        prefixComplexity (prefixWord X ℓ) ≤ prefixComplexity (List.replicate ℓ false) + k :=
  Iff.rfl

/-- Characterization of `Computability.IsKTrivial` via `prefixComplexityNat ℓ`. -/
theorem isKTrivial_iff_prefixComplexityNat {X : ℕ → Bool} :
    IsKTrivial X ↔
      ∃ k : ℕ, ∀ ℓ : ℕ, prefixComplexity (prefixWord X ℓ) ≤ prefixComplexityNat ℓ + k := by
  simp only [isKTrivial_iff, prefixComplexityNat_def, natAsString_def]

/-- Lower bound `prefixComplexityNat ℓ ≤ prefixComplexity (prefixWord X ℓ)` for every binary
sequence `X` and length `ℓ`. -/
theorem prefixComplexityNat_le_prefixComplexity_prefixWord (X : ℕ → Bool) (ℓ : ℕ) :
    prefixComplexityNat ℓ ≤ prefixComplexity (prefixWord X ℓ) := by
  simpa [length_prefixWord] using prefixComplexityNat_le_prefixComplexity (prefixWord X ℓ)

/-- `IsKTrivial X` holds iff `(fun ℓ ↦ prefixComplexity (prefixWord X ℓ))` is asymptotically
bounded above (`≤⁺`) by `prefixComplexityNat`. -/
theorem isKTrivial_iff_asymptoticLe {X : ℕ → Bool} :
    IsKTrivial X ↔
      AsymptoticLe (fun ℓ : ℕ ↦ prefixComplexity (prefixWord X ℓ)) prefixComplexityNat := by
  rw [isKTrivial_iff_prefixComplexityNat, asymptoticLe_iff]

/-- `IsKTrivial X` holds iff `(fun ℓ ↦ prefixComplexity (prefixWord X ℓ))` is asymptotically
equal (`=⁺`) to `prefixComplexityNat`. -/
theorem isKTrivial_iff_asymptoticEq {X : ℕ → Bool} :
    IsKTrivial X ↔
      AsymptoticEq (fun ℓ : ℕ ↦ prefixComplexity (prefixWord X ℓ)) prefixComplexityNat := by
  rw [asymptoticEq_iff, ← isKTrivial_iff_asymptoticLe]
  refine ⟨fun h ↦ ⟨h, asymptoticLe_iff.mpr ⟨0, fun ℓ ↦ ?_⟩⟩, fun h ↦ h.1⟩
  simpa using prefixComplexityNat_le_prefixComplexity_prefixWord X ℓ

/-- Every computable binary sequence `X : ℕ → Bool` is K-trivial. -/
theorem isKTrivial_of_computable {X : ℕ → Bool} (hX : Computable X) : IsKTrivial X := by
  have hf : Computable (fun s : List Bool ↦ prefixWord X s.length) :=
    (computable_prefixWord hX).comp Primrec.list_length.to_comp
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hf
  refine isKTrivial_iff.mpr ⟨c, fun ℓ ↦ ?_⟩
  simpa [List.length_replicate] using hc (List.replicate ℓ false)

/-- The constant-`false` sequence is K-trivial. -/
theorem isKTrivial_false : IsKTrivial (fun _ ↦ false) :=
  isKTrivial_of_computable (Computable.const false)

/-- The constant-`true` sequence is K-trivial. -/
theorem isKTrivial_true : IsKTrivial (fun _ ↦ true) :=
  isKTrivial_of_computable (Computable.const true)

/-- Cofinite-modification stability of `Computability.IsKTrivial`: if `X` is K-trivial and agrees
with `Y` eventually along `Filter.atTop`, then `Y` is K-trivial. -/
theorem IsKTrivial.congr_atTop {X Y : ℕ → Bool} (hX : IsKTrivial X)
    (h : X =ᶠ[Filter.atTop] Y) : IsKTrivial Y := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  let w : List Bool := prefixWord Y N
  let f : List Bool → List Bool := fun s ↦
    if s.length ≤ N then w.take s.length else w ++ s.drop N
  have hf_prim : Primrec f :=
    Primrec.ite (Primrec.nat_le.comp Primrec.list_length (Primrec.const N))
      (Primrec.list_take.comp Primrec.list_length (Primrec.const w))
      (Primrec.list_append.comp (Primrec.const w)
        (Primrec.list_drop.comp (Primrec.const N) Primrec.id))
  have hf_eq : ∀ ℓ : ℕ, f (prefixWord X ℓ) = prefixWord Y ℓ := by
    intro ℓ
    by_cases hℓ : ℓ ≤ N
    · simp only [f, w, length_prefixWord, hℓ, ↓reduceIte]
      exact take_prefixWord Y hℓ
    · have hNℓ : N ≤ ℓ := Nat.le_of_not_ge hℓ
      have hlen_w : w.length = N := length_prefixWord Y N
      simp only [f, length_prefixWord, hℓ, ↓reduceIte]
      refine List.ext_getElem (by simp [hlen_w, hNℓ]) fun i hi₁ hi₂ ↦ ?_
      have hiℓ : i < ℓ := by simpa [length_prefixWord] using hi₂
      by_cases hiN : i < N
      · have hiw : i < w.length := by simpa [hlen_w] using hiN
        rw [List.getElem_append_left hiw, getElem_prefixWord Y N i hiw,
          getElem_prefixWord Y ℓ i hi₂]
      · have hNi : N ≤ i := Nat.le_of_not_lt hiN
        have hwi : w.length ≤ i := by simpa [hlen_w] using hNi
        rw [List.getElem_append_right hwi, List.getElem_drop]
        have hidx : N + (i - w.length) = i := by rw [hlen_w]; omega
        have hiX : N + (i - w.length) < (prefixWord X ℓ).length := by
          rw [hidx, length_prefixWord]; exact hiℓ
        rw [getElem_prefixWord X ℓ _ hiX, hidx, hN i hNi, getElem_prefixWord Y ℓ i hi₂]
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hf_prim.to_comp
  obtain ⟨k, hk⟩ := isKTrivial_iff.mp hX
  refine isKTrivial_iff.mpr ⟨k + c, fun ℓ ↦ ?_⟩
  calc prefixComplexity (prefixWord Y ℓ)
      = prefixComplexity (f (prefixWord X ℓ)) := by rw [hf_eq ℓ]
    _ ≤ prefixComplexity (prefixWord X ℓ) + c := hc (prefixWord X ℓ)
    _ ≤ (prefixComplexity (List.replicate ℓ false) + k) + c := Nat.add_le_add_right (hk ℓ) c
    _ = prefixComplexity (List.replicate ℓ false) + (k + c) := Nat.add_assoc _ _ _

/-- Eventual equality along `Filter.atTop` preserves `Computability.IsKTrivial`. -/
theorem isKTrivial_congr_atTop {X Y : ℕ → Bool} (h : X =ᶠ[Filter.atTop] Y) :
    IsKTrivial X ↔ IsKTrivial Y :=
  ⟨fun hX ↦ hX.congr_atTop h, fun hY ↦ hY.congr_atTop h.symm⟩

end KTriviality

section LowForMartinLofRandom

/-- `(boolSeqSet X).oracle` is Turing reducible to `(boolSeqSet (fun _ ↦ false)).oracle` iff `X`
is computable. -/
theorem turingReducible_boolSeqSet_false_iff {X : ℕ → Bool} :
    TuringReducible (boolSeqSet X).oracle (boolSeqSet (fun _ ↦ false)).oracle ↔ Computable X := by
  rw [boolSeqSet_false, (boolSeqSet X).turingReducible_empty_iff,
    ← computable_iff_computablePred_mem_boolSeqSet]

/-- If `X =ᶠ[Filter.atTop] Y`, then `(boolSeqSet Y).oracle` is Turing reducible to
`(boolSeqSet X).oracle`. -/
theorem turingReducible_boolSeqSet_of_eventuallyEq {X Y : ℕ → Bool}
    (h : X =ᶠ[Filter.atTop] Y) :
    TuringReducible (boolSeqSet Y).oracle (boolSeqSet X).oracle := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  let w : List Bool := prefixWord Y N
  have hpatch : Primrec₂ (fun (n : ℕ) (b : Bool) ↦ (w[n]?).getD b) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.const w) Primrec.fst) Primrec.snd
  have hYcomp : ComputableIn {(boolSeqSet X).oracle}
      (fun n : ℕ ↦ (w[n]?).getD (X n)) :=
    hpatch.computableIn.comp (ComputableIn.id.pair (computableIn_self_boolSeqSet X))
  refine turingReducible_boolSeqSet_iff_computableIn.mpr (hYcomp.of_eq fun n ↦ Part.some_inj.mpr ?_)
  dsimp only
  by_cases hn : n < N
  · have hlt : n < w.length := by simpa [w, length_prefixWord] using hn
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, getElem_prefixWord Y N n hlt]
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    have hge' : w.length ≤ n := by simpa [w, length_prefixWord] using hge
    rw [List.getElem?_eq_none hge', Option.getD_none, hN n hge]

/-- A binary sequence `X : ℕ → Bool` is *low for Martin-Löf randomness* if relativizing to `X`
captures no Martin-Löf random sequence (`∀ R, IsMartinLofRandom R ↔ IsOracleMartinLofRandom X R`).
-/
def IsLowForMartinLofRandom (X : ℕ → Bool) : Prop :=
  ∀ R : ℕ → Bool, IsMartinLofRandom R ↔ IsOracleMartinLofRandom X R

/-- Definitional equality unfolding `Computability.IsLowForMartinLofRandom`. -/
lemma isLowForMartinLofRandom_def (X : ℕ → Bool) :
    IsLowForMartinLofRandom X =
      (∀ R : ℕ → Bool, IsMartinLofRandom R ↔ IsOracleMartinLofRandom X R) := by rfl

@[simp, grind =]
lemma isLowForMartinLofRandom_iff {X : ℕ → Bool} :
    IsLowForMartinLofRandom X ↔
      ∀ R : ℕ → Bool, IsMartinLofRandom R ↔ IsOracleMartinLofRandom X R := Iff.rfl

/-- One-way characterization of `IsLowForMartinLofRandom`: since every `X`-Martin-Löf random
sequence is already Martin-Löf random, only `IsMartinLofRandom R → IsOracleMartinLofRandom X R`
needs to be checked. -/
theorem isLowForMartinLofRandom_iff_forall_imp {X : ℕ → Bool} :
    IsLowForMartinLofRandom X ↔
      ∀ R : ℕ → Bool, IsMartinLofRandom R → IsOracleMartinLofRandom X R := by
  rw [isLowForMartinLofRandom_iff]
  exact forall_congr' fun _ ↦ ⟨Iff.mp, fun h ↦ ⟨h, IsOracleMartinLofRandom.isMartinLofRandom⟩⟩

/-- Downward closure of `IsLowForMartinLofRandom` under `TuringReducible`: if `Y ≤ᵀ X` and `X` is
low for Martin-Löf randomness, then `Y` is low for Martin-Löf randomness. -/
theorem IsLowForMartinLofRandom.mono_turingReducible {X Y : ℕ → Bool}
    (hYX : TuringReducible (boolSeqSet Y).oracle (boolSeqSet X).oracle)
    (hX : IsLowForMartinLofRandom X) : IsLowForMartinLofRandom Y :=
  isLowForMartinLofRandom_iff_forall_imp.mpr fun R hR ↦
    ((isLowForMartinLofRandom_iff.mp hX R).mp hR).mono_turingReducible hYX

/-- Every computable binary sequence `X : ℕ → Bool` is low for Martin-Löf randomness. -/
theorem isLowForMartinLofRandom_of_computable {X : ℕ → Bool} (hX : Computable X) :
    IsLowForMartinLofRandom X := by
  have h0 : IsLowForMartinLofRandom (fun _ ↦ false) :=
    isLowForMartinLofRandom_iff_forall_imp.mpr fun _ hR ↦ isOracleMartinLofRandom_false_iff.mpr hR
  exact h0.mono_turingReducible (turingReducible_boolSeqSet_false_iff.mpr hX)

/-- The constant-`false` sequence is low for Martin-Löf randomness. -/
theorem isLowForMartinLofRandom_false : IsLowForMartinLofRandom (fun _ ↦ false) :=
  isLowForMartinLofRandom_of_computable (Computable.const false)

/-- The constant-`true` sequence is low for Martin-Löf randomness. -/
theorem isLowForMartinLofRandom_true : IsLowForMartinLofRandom (fun _ ↦ true) :=
  isLowForMartinLofRandom_of_computable (Computable.const true)

/-- Cofinite-modification stability of `Computability.IsLowForMartinLofRandom`. -/
theorem IsLowForMartinLofRandom.congr_atTop {X Y : ℕ → Bool}
    (hX : IsLowForMartinLofRandom X) (h : X =ᶠ[Filter.atTop] Y) :
    IsLowForMartinLofRandom Y :=
  hX.mono_turingReducible (turingReducible_boolSeqSet_of_eventuallyEq h)

/-- Eventual equality along `Filter.atTop` preserves `Computability.IsLowForMartinLofRandom`. -/
theorem isLowForMartinLofRandom_congr_atTop {X Y : ℕ → Bool} (h : X =ᶠ[Filter.atTop] Y) :
    IsLowForMartinLofRandom X ↔ IsLowForMartinLofRandom Y :=
  ⟨fun hX ↦ hX.congr_atTop h, fun hY ↦ hY.congr_atTop h.symm⟩

end LowForMartinLofRandom

section SeparationFromRandomness

/-- No Martin-Löf random sequence `X : ℕ → Bool` is K-trivial. -/
theorem not_isKTrivial_of_isMartinLofRandom {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    ¬ IsKTrivial X := by
  intro hK
  obtain ⟨N, hN⟩ :=
    isMartinLofRandom_iff_forall_exists_add_le_prefixComplexity_prefixWord.mp hX 0
  obtain ⟨k, hk⟩ := isKTrivial_iff_prefixComplexityNat.mp hK
  obtain ⟨c, hc⟩ := prefixComplexityNat_le_two_mul_length_bits
  let n : ℕ := max N (2 * (c + k) + 9)
  have hnN : N ≤ n := le_max_left _ _
  have hn_large : 2 * (c + k) + 9 ≤ n := le_max_right _ _
  have h1 : n ≤ prefixComplexity (prefixWord X n) := by simpa using hN n hnN
  have h2 : prefixComplexity (prefixWord X n) ≤ 2 * n.bits.length + c + k :=
    (hk n).trans (Nat.add_le_add_right (hc n) k)
  have h3 : 4 * n.bits.length ≤ n + 8 := four_mul_length_bits_le n
  omega

/-- No Martin-Löf random sequence `X : ℕ → Bool` is low for Martin-Löf randomness. -/
theorem not_isLowForMartinLofRandom_of_isMartinLofRandom {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) : ¬ IsLowForMartinLofRandom X := fun hlow ↦
  not_isOracleMartinLofRandom_self X ((isLowForMartinLofRandom_iff.mp hlow X).mp hX)

/-- `fairCoinMeasure`-almost every binary sequence is not K-trivial. -/
theorem ae_not_isKTrivial : ∀ᵐ X ∂fairCoinMeasure, ¬ IsKTrivial X :=
  ae_isMartinLofRandom.mono fun _ hX ↦ not_isKTrivial_of_isMartinLofRandom hX

/-- `fairCoinMeasure`-almost every binary sequence is not low for Martin-Löf randomness. -/
theorem ae_not_isLowForMartinLofRandom : ∀ᵐ X ∂fairCoinMeasure, ¬ IsLowForMartinLofRandom X :=
  ae_isMartinLofRandom.mono fun _ hX ↦ not_isLowForMartinLofRandom_of_isMartinLofRandom hX

/-- Non-vacuity witness: there exists a K-trivial binary sequence. -/
theorem exists_isKTrivial : ∃ X : ℕ → Bool, IsKTrivial X :=
  ⟨fun _ ↦ false, isKTrivial_false⟩

/-- Non-tautology witness: there exists a binary sequence that is not K-trivial. -/
theorem exists_not_isKTrivial : ∃ X : ℕ → Bool, ¬ IsKTrivial X :=
  ae_not_isKTrivial.exists

/-- Non-vacuity witness: there exists a binary sequence low for Martin-Löf randomness. -/
theorem exists_isLowForMartinLofRandom : ∃ X : ℕ → Bool, IsLowForMartinLofRandom X :=
  ⟨fun _ ↦ false, isLowForMartinLofRandom_false⟩

/-- Non-tautology witness: there exists a binary sequence not low for Martin-Löf randomness. -/
theorem exists_not_isLowForMartinLofRandom : ∃ X : ℕ → Bool, ¬ IsLowForMartinLofRandom X :=
  ae_not_isLowForMartinLofRandom.exists

end SeparationFromRandomness

end Computability
