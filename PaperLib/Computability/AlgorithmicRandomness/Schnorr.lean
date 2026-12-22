module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.KolmogorovComplexity.Invariance

import PaperLib.Computability.AlgorithmicRandomness.KraftChaitin
import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
import PaperLib.Computability.KolmogorovComplexity.Kraft
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import TauCeti.Computability.RE

/-!
# Schnorr–Levin Theorem, Chaitin's Divergence Theorem, and Plain-Complexity Oscillation

Prefix-free Kolmogorov complexity characterizations of Martin-Löf randomness on binary Cantor space
`ℕ → Bool` (`Computability.IsPrefixComplexRandom`, `Computability.prefixDeficiencyTest`, the
Schnorr–Levin equivalence, and Chaitin's prefix-complexity divergence theorem), together with
upper-semicomputability (`REPred`) of conditional and unconditional $K$ and $C$, Martin-Löf's
universal plain-complexity prefix oscillation theorem, and logarithmic plain-complexity lower bounds
for Martin-Löf random sequences.

## Main declarations

- `Computability.IsPrefixComplexRandom`, `Computability.isPrefixComplexRandom_iff_tsub`,
  `Computability.isPrefixComplexRandom_iff_bddAbove_tsub`,
  `Computability.isPrefixComplexRandom_iff_real`,
  `Computability.isPrefixComplexRandom_iff_bddAbove_sub`, `Computability.prefixDeficiencyTest`,
  `Computability.isMartinLofTest_prefixDeficiencyTest`,
  `Computability.isMartinLofRandom_iff_isPrefixComplexRandom`,
  `Computability.isMartinLofRandom_iff_exists_tsub_prefixComplexity_le`,
  `Computability.schnorr_levin_tfae`.
- `Computability.rePred_prefixComplexity_lt`, `Computability.rePred_prefixComplexity_le`,
  `Computability.rePred_plainComplexity_lt`, `Computability.rePred_plainComplexity_le`.
- `Computability.finite_prefixComplexity_prefixWord_le_add_of_isMartinLofRandom`,
  `Computability.isMartinLofRandom_iff_forall_finite_prefixComplexity_prefixWord_le_add`,
  `Computability.isMartinLofRandom_iff_forall_exists_add_le_prefixComplexity_prefixWord`,
  `Computability.isMartinLofRandom_iff_tendsto_prefixComplexity_sub_atTop`,
  `Computability.isMartinLofRandom_iff_tendsto_real_prefixComplexity_sub_atTop`,
  `Computability.chaitin_divergence_tfae`.
- `Computability.frequently_plainComplexity_prefixWord_add_le`,
  `Computability.not_exists_forall_le_plainComplexity_prefixWord`,
  `Computability.exists_le_plainComplexity_add_two_mul_prefixComplexityNat_of_isMartinLofRandom`,
  `Computability.exists_le_plainComplexity_add_four_mul_log2_of_isMartinLofRandom`.
-/

@[expose] public section

namespace Computability

open scoped ENNReal KolmogorovComplexity

section PrefixComplexRandom

/-- An infinite binary sequence `X : ℕ → Bool` is prefix-complexity random if there exists `c : ℕ`
such that `n ≤ prefixComplexity (prefixWord X n) + c` for every `n : ℕ`. -/
def IsPrefixComplexRandom (X : ℕ → Bool) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, n ≤ prefixComplexity (prefixWord X n) + c

/-- Definitional equality unfolding `Computability.IsPrefixComplexRandom`. -/
lemma isPrefixComplexRandom_def (X : ℕ → Bool) :
    IsPrefixComplexRandom X = (∃ c : ℕ, ∀ n : ℕ, n ≤ prefixComplexity (prefixWord X n) + c) := rfl

/-- Logical characterization of `Computability.IsPrefixComplexRandom`. -/
@[simp, grind =] lemma isPrefixComplexRandom_iff {X : ℕ → Bool} :
    IsPrefixComplexRandom X ↔ ∃ c : ℕ, ∀ n : ℕ, n ≤ prefixComplexity (prefixWord X n) + c := Iff.rfl

/-- Characterization of `Computability.IsPrefixComplexRandom` via `Computability.AsymptoticLe`. -/
theorem isPrefixComplexRandom_iff_asymptoticLe {X : ℕ → Bool} :
    IsPrefixComplexRandom X ↔ (id ≤⁺ fun n : ℕ ↦ prefixComplexity (prefixWord X n)) :=
  asymptoticLe_iff.symm

/-- Truncating `ℕ`-subtraction characterization of `Computability.IsPrefixComplexRandom`. -/
theorem isPrefixComplexRandom_iff_tsub {X : ℕ → Bool} :
    IsPrefixComplexRandom X ↔
      ∃ c : ℕ, ∀ n : ℕ, n - prefixComplexity (prefixWord X n) ≤ c := by
  rw [isPrefixComplexRandom_iff]
  exact exists_congr fun _ ↦ forall_congr' fun _ ↦ by omega

/-- `IsPrefixComplexRandom X` holds iff `n ↦ n - prefixComplexity (prefixWord X n)` is bounded above
(`BddAbove`) in `ℕ`. -/
theorem isPrefixComplexRandom_iff_bddAbove_tsub {X : ℕ → Bool} :
    IsPrefixComplexRandom X ↔
      BddAbove (Set.range fun n : ℕ ↦ n - prefixComplexity (prefixWord X n)) := by
  rw [isPrefixComplexRandom_iff_tsub, bddAbove_def]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rintro _ ⟨n, rfl⟩; exact hc n⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, fun n ↦ hc _ ⟨n, rfl⟩⟩⟩

/-- Integer-valued characterization of `Computability.IsPrefixComplexRandom`. -/
theorem isPrefixComplexRandom_iff_int {X : ℕ → Bool} :
    IsPrefixComplexRandom X ↔
      ∃ c : ℤ, ∀ n : ℕ, (n : ℤ) - c ≤ (prefixComplexity (prefixWord X n) : ℤ) := by
  rw [isPrefixComplexRandom_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨(c : ℤ), fun n ↦ by have h := hc n; omega⟩,
    fun ⟨c, hc⟩ ↦ ⟨(max c 0).toNat, fun n ↦ by have h := hc n; omega⟩⟩

/-- Real-valued characterization of `Computability.IsPrefixComplexRandom`. -/
theorem isPrefixComplexRandom_iff_real {X : ℕ → Bool} :
    IsPrefixComplexRandom X ↔
      ∃ c : ℝ, ∀ n : ℕ, (n : ℝ) - c ≤ (prefixComplexity (prefixWord X n) : ℝ) := by
  rw [isPrefixComplexRandom_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨(c : ℝ), fun n ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨⌈max c 0⌉₊, fun n ↦ ?_⟩⟩
  · have h : (n : ℝ) ≤ (prefixComplexity (prefixWord X n) : ℝ) + (c : ℝ) := by exact_mod_cast hc n
    linarith
  · have hceil : c ≤ (⌈max c 0⌉₊ : ℝ) := (le_max_left c 0).trans (Nat.le_ceil _)
    have h : (n : ℝ) ≤ (prefixComplexity (prefixWord X n) : ℝ) + (⌈max c 0⌉₊ : ℝ) := by
      linarith [hc n]
    exact_mod_cast h

/-- `IsPrefixComplexRandom X` holds iff `n ↦ (n : ℝ) - (prefixComplexity (prefixWord X n) : ℝ)` is
bounded above (`BddAbove`). -/
theorem isPrefixComplexRandom_iff_bddAbove_sub {X : ℕ → Bool} :
    IsPrefixComplexRandom X ↔
      BddAbove (Set.range fun n : ℕ ↦ (n : ℝ) - (prefixComplexity (prefixWord X n) : ℝ)) := by
  rw [isPrefixComplexRandom_iff_real, bddAbove_def]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rintro _ ⟨n, rfl⟩; linarith [hc n]⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, fun n ↦ by linarith [hc _ ⟨n, rfl⟩]⟩⟩

/-- `IsPrefixComplexRandom X` holds iff `n ↦ (prefixComplexity (prefixWord X n) : ℝ) - (n : ℝ)` is
bounded below (`BddBelow`). -/
theorem isPrefixComplexRandom_iff_bddBelow_sub {X : ℕ → Bool} :
    IsPrefixComplexRandom X ↔
      BddBelow (Set.range fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) - (n : ℝ)) := by
  rw [isPrefixComplexRandom_iff_real, bddBelow_def]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨-c, by rintro _ ⟨n, rfl⟩; linarith [hc n]⟩,
    fun ⟨b, hb⟩ ↦ ⟨-b, fun n ↦ by linarith [hb _ ⟨n, rfl⟩]⟩⟩

end PrefixComplexRandom

section UpperSemicomputability

private lemma rePred_comp_iff {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop}
    {q : α → Prop} (hp : REPred p) {f : α → β} (hf : Computable f)
    (heq : ∀ a, p (f a) ↔ q a) : REPred q :=
  REPred.of_eq (hp.comp hf) heq

/-- Conditional prefix-free Kolmogorov complexity is upper-semicomputable (`<` is `REPred`). -/
theorem rePred_prefixComplexityCond_lt :
    REPred (fun p : (List Bool × List Bool) × ℕ ↦ prefixComplexityCond p.1.1 p.1.2 < p.2) := by
  let P (p : (List Bool × List Bool) × ℕ) (s : ℕ) : Prop :=
    (stageProg s).length < p.2 ∧
      evalPrefixStage univPrefixCode (stageProg s) p.1.2 s = some p.1.1
  have hlen : PrimrecPred (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦
      (stageProg q.2).length < q.1.2) :=
    Primrec.nat_lt.comp (Primrec.list_length.comp (primrec_stageProg.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)
  have hst : Primrec (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦
      evalPrefixStage univPrefixCode (stageProg q.2) q.1.1.2 q.2) :=
    (primrec_evalPrefixStage_stageProg univPrefixCode).comp
      ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
  have hev : PrimrecPred (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦
      evalPrefixStage univPrefixCode (stageProg q.2) q.1.1.2 q.2 = some q.1.1.1) :=
    Primrec.eq.comp hst (Primrec.option_some.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hP : ComputablePred (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦ P q.1 q.2) :=
    (hlen.and hev).computablePred
  refine (ComputablePred.rePred_exists (p := P) hP).of_eq fun ⟨⟨x, y⟩, k⟩ ↦
    ⟨fun ⟨s, hslen, hsev⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have hmem : x ∈ univPrefixMachine (stageProg s) y := by
      rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff]
      exact ⟨s, Option.mem_def.mpr hsev⟩
    exact (prefixComplexityCond_le hmem).trans_lt hslen
  · obtain ⟨p, hplen, hx⟩ := exists_prog_prefixComplexityCond x y
    rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff] at hx
    obtain ⟨s, hs⟩ := hx
    obtain rfl : stageProg s = p := stageProg_eq_of_mem_evalPrefixStage hs
    exact ⟨s, hplen.symm ▸ hlt, Option.mem_def.mp hs⟩

/-- Conditional prefix-free Kolmogorov complexity is upper-semicomputable (`≤` is `REPred`). -/
theorem rePred_prefixComplexityCond_le :
    REPred (fun p : (List Bool × List Bool) × ℕ ↦ prefixComplexityCond p.1.1 p.1.2 ≤ p.2) := by
  have hmap : Computable (fun p : (List Bool × List Bool) × ℕ ↦ (p.1, p.2 + 1)) :=
    Computable.fst.pair (Primrec.succ.comp Primrec.snd).to_comp
  exact rePred_comp_iff rePred_prefixComplexityCond_lt hmap fun _ ↦ Nat.lt_succ_iff

/-- Unconditional prefix-free Kolmogorov complexity is upper-semicomputable (`<` is `REPred`). -/
theorem rePred_prefixComplexity_lt :
    REPred (fun p : List Bool × ℕ ↦ prefixComplexity p.1 < p.2) := by
  have hmap : Computable (fun p : List Bool × ℕ ↦ ((p.1, ([] : List Bool)), p.2)) :=
    (Computable.fst.pair (Computable.const [])).pair Computable.snd
  exact rePred_comp_iff rePred_prefixComplexityCond_lt hmap fun _ ↦ by rw [prefixComplexity_def]

/-- Unconditional prefix-free Kolmogorov complexity is upper-semicomputable (`≤` is `REPred`). -/
theorem rePred_prefixComplexity_le :
    REPred (fun p : List Bool × ℕ ↦ prefixComplexity p.1 ≤ p.2) := by
  have hmap : Computable (fun p : List Bool × ℕ ↦ ((p.1, ([] : List Bool)), p.2)) :=
    (Computable.fst.pair (Computable.const [])).pair Computable.snd
  exact rePred_comp_iff rePred_prefixComplexityCond_le hmap fun _ ↦ by rw [prefixComplexity_def]

/-- Conditional plain Kolmogorov complexity is upper-semicomputable (`<` is `REPred`). -/
theorem rePred_plainComplexityCond_lt :
    REPred (fun p : (List Bool × List Bool) × ℕ ↦ plainComplexityCond p.1.1 p.1.2 < p.2) := by
  obtain ⟨c, hc⟩ := exists_evalPlainCode_eq isPlainMachine_univPlainMachine
  let P (p : (List Bool × List Bool) × ℕ) (s : ℕ) : Prop :=
    (stageProg s).length < p.2 ∧
      evalPlainStep c (stageProg s) p.1.2 s.unpair.1 = some p.1.1
  have hlen : PrimrecPred (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦
      (stageProg q.2).length < q.1.2) :=
    Primrec.nat_lt.comp (Primrec.list_length.comp (primrec_stageProg.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)
  have hstep : Primrec (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦
      evalPlainStep c (stageProg q.2) q.1.1.2 q.2.unpair.1) :=
    (primrec_evalPlainStep_code c).comp
      (((primrec_stageProg.comp Primrec.snd).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  have hev : PrimrecPred (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦
      evalPlainStep c (stageProg q.2) q.1.1.2 q.2.unpair.1 = some q.1.1.1) :=
    Primrec.eq.comp hstep
      (Primrec.option_some.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hP : ComputablePred (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦ P q.1 q.2) :=
    (hlen.and hev).computablePred
  refine (ComputablePred.rePred_exists (p := P) hP).of_eq fun ⟨⟨x, y⟩, k⟩ ↦
    ⟨fun ⟨s, hslen, hsev⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have hmem : x ∈ univPlainMachine (stageProg s) y := by
      rw [← hc]
      exact mem_evalPlainCode_of_mem_evalPlainStep (Option.mem_def.mpr hsev)
    exact (plainComplexityCond_le hmem).trans_lt hslen
  · obtain ⟨p, hplen, hx⟩ := exists_prog_plainComplexityCond x y
    rw [← hc] at hx
    obtain ⟨t, ht⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hx
    refine ⟨Nat.pair t (Encodable.encode p), ?_, ?_⟩
    · dsimp only; rw [stageProg_pair_encode, hplen]; exact hlt
    · dsimp only; rw [stageProg_pair_encode, Nat.unpair_pair]; exact Option.mem_def.mp ht

/-- Conditional plain Kolmogorov complexity is upper-semicomputable (`≤` is `REPred`). -/
theorem rePred_plainComplexityCond_le :
    REPred (fun p : (List Bool × List Bool) × ℕ ↦ plainComplexityCond p.1.1 p.1.2 ≤ p.2) := by
  have hmap : Computable (fun p : (List Bool × List Bool) × ℕ ↦ (p.1, p.2 + 1)) :=
    Computable.fst.pair (Primrec.succ.comp Primrec.snd).to_comp
  exact rePred_comp_iff rePred_plainComplexityCond_lt hmap fun _ ↦ Nat.lt_succ_iff

/-- Unconditional plain Kolmogorov complexity is upper-semicomputable (`<` is `REPred`). -/
theorem rePred_plainComplexity_lt :
    REPred (fun p : List Bool × ℕ ↦ plainComplexity p.1 < p.2) := by
  have hmap : Computable (fun p : List Bool × ℕ ↦ ((p.1, ([] : List Bool)), p.2)) :=
    (Computable.fst.pair (Computable.const [])).pair Computable.snd
  exact rePred_comp_iff rePred_plainComplexityCond_lt hmap fun _ ↦ by rw [plainComplexity_def]

/-- Unconditional plain Kolmogorov complexity is upper-semicomputable (`≤` is `REPred`). -/
theorem rePred_plainComplexity_le :
    REPred (fun p : List Bool × ℕ ↦ plainComplexity p.1 ≤ p.2) := by
  have hmap : Computable (fun p : List Bool × ℕ ↦ ((p.1, ([] : List Bool)), p.2)) :=
    (Computable.fst.pair (Computable.const [])).pair Computable.snd
  exact rePred_comp_iff rePred_plainComplexityCond_le hmap fun _ ↦ by rw [plainComplexity_def]

end UpperSemicomputability

section SchnorrLevin

private lemma two_pow_mul_two_inv_pow {a b : ℕ} (h : b ≤ a) :
    (2 : ℝ≥0∞) ^ b * (2 : ℝ≥0∞)⁻¹ ^ a = (2 : ℝ≥0∞)⁻¹ ^ (a - b) := by
  have hb0 : (2 : ℝ≥0∞) ^ b ≠ 0 := pow_ne_zero b two_ne_zero
  have hbtop : (2 : ℝ≥0∞) ^ b ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  conv_lhs => rw [show a = b + (a - b) by omega]
  rw [pow_add, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel hb0 hbtop, one_mul]

private lemma le_of_two_inv_pow_le {a b : ℕ}
    (h : (2 : ℝ≥0∞)⁻¹ ^ a ≤ (2 : ℝ≥0∞)⁻¹ ^ b) : b ≤ a := by
  by_contra! hlt
  have h1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ (b - a) := by
    calc (1 : ℝ≥0∞)
        = (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ a := by rw [two_pow_mul_two_inv_pow le_rfl]; simp
      _ ≤ (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ b := by gcongr
      _ = (2 : ℝ≥0∞)⁻¹ ^ (b - a) := two_pow_mul_two_inv_pow hlt.le
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ (b - a) ≤ (2 : ℝ≥0∞)⁻¹ :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  exact absurd (h1.trans h2) (by norm_num)

/-- Level-`m` prefix-complexity deficiency open set
`⋃ (σ : List Bool) (_ : prefixComplexity σ + m ≤ σ.length), PiNat.wordCylinder σ`. -/
noncomputable def prefixDeficiencyTest (m : ℕ) : Set (ℕ → Bool) :=
  ⋃ (σ : List Bool) (_ : prefixComplexity σ + m ≤ σ.length), PiNat.wordCylinder σ

/-- Definitional characterization of `Computability.prefixDeficiencyTest`. -/
lemma prefixDeficiencyTest_def (m : ℕ) :
    prefixDeficiencyTest m =
      ⋃ (σ : List Bool) (_ : prefixComplexity σ + m ≤ σ.length), PiNat.wordCylinder σ := rfl

/-- Membership characterization for `Computability.prefixDeficiencyTest`. -/
@[simp, grind =] lemma mem_prefixDeficiencyTest_iff {m : ℕ} {X : ℕ → Bool} :
    X ∈ prefixDeficiencyTest m ↔
      ∃ σ : List Bool, prefixComplexity σ + m ≤ σ.length ∧ X ∈ PiNat.wordCylinder σ := by
  simp [prefixDeficiencyTest_def]

/-- Initial-segment characterization of membership in `Computability.prefixDeficiencyTest m`. -/
theorem mem_prefixDeficiencyTest_iff_exists_prefixWord {m : ℕ} {X : ℕ → Bool} :
    X ∈ prefixDeficiencyTest m ↔ ∃ n : ℕ, prefixComplexity (prefixWord X n) + m ≤ n := by
  rw [mem_prefixDeficiencyTest_iff]
  refine ⟨fun ⟨σ, hle, hXσ⟩ ↦ ⟨σ.length, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨prefixWord X n, ?_, by simp⟩⟩
  · rwa [mem_wordCylinder_iff_prefixWord.mp hXσ]
  · simpa using hn

/-- `Computability.prefixDeficiencyTest` is antitone in the compression threshold `m`. -/
theorem prefixDeficiencyTest_anti : Antitone prefixDeficiencyTest := by
  intro m₁ m₂ hle X hX
  obtain ⟨σ, hσ, hXσ⟩ := mem_prefixDeficiencyTest_iff.mp hX
  exact mem_prefixDeficiencyTest_iff.mpr ⟨σ, by omega, hXσ⟩

/-- `Computability.prefixDeficiencyTest` is a uniformly c.e. sequence of open sets. -/
theorem isUniformCEOpenSeq_prefixDeficiencyTest : IsUniformCEOpenSeq prefixDeficiencyTest := by
  have hguard : Computable (fun p : ℕ × List Bool ↦ decide (p.1 ≤ p.2.length)) :=
    (Primrec.nat_le.comp Primrec.fst (Primrec.list_length.comp Primrec.snd)).decide.to_comp
  have hsub : Computable (fun p : ℕ × List Bool ↦ (p.2, p.2.length - p.1)) :=
    Computable.snd.pair
      (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst).to_comp
  have hre : REPred (fun p : ℕ × List Bool ↦ prefixComplexity p.2 + p.1 ≤ p.2.length) := by
    have hcomp : REPred (fun p : ℕ × List Bool ↦ prefixComplexity p.2 ≤ p.2.length - p.1) :=
      rePred_comp_iff rePred_prefixComplexity_le hsub fun _ ↦ Iff.rfl
    have hand : REPred (fun p : ℕ × List Bool ↦
        decide (p.1 ≤ p.2.length) = true ∧ prefixComplexity p.2 ≤ p.2.length - p.1) := by
      refine (Partrec.cond hguard hcomp Partrec.none).of_eq fun p ↦ Part.ext fun u ↦ ?_
      cases u; cases hc : decide (p.1 ≤ p.2.length) <;> simp [hc]
    refine hand.of_eq fun ⟨m, σ⟩ ↦ ?_
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨by omega, by omega⟩⟩
  exact isUniformCEOpenSeq_iff.mpr ⟨_, hre, fun m ↦ prefixDeficiencyTest_def m⟩

/-- Every level `prefixDeficiencyTest m` has fair-coin measure at most `2⁻¹ ^ m`. -/
theorem fairCoinMeasure_prefixDeficiencyTest_le (m : ℕ) :
    fairCoinMeasure (prefixDeficiencyTest m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  let S : Set (List Bool) := {σ : List Bool | prefixComplexity σ + m ≤ σ.length}
  rw [prefixDeficiencyTest_def m]
  calc fairCoinMeasure (⋃ σ ∈ S, PiNat.wordCylinder σ)
      ≤ ∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length := fairCoinMeasure_biUnion_le_tsum S
    _ ≤ ∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ m * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ.val := by
        refine tsum_le_tsum fun σ ↦ ?_
        have hpow : (2 : ℝ≥0∞)⁻¹ ^ σ.val.length ≤ (2 : ℝ≥0∞)⁻¹ ^ (prefixComplexity σ.val + m) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) σ.property
        exact hpow.trans_eq (by rw [pow_add, mul_comm])
    _ = (2 : ℝ≥0∞)⁻¹ ^ m * ∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ.val :=
        ENNReal.tsum_mul_left
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m * ∑' σ : List Bool, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ := by
        have hinj : (∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ.val) ≤
            ∑' σ : List Bool, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun σ : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ)
        gcongr
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m * 1 := by have hkr := tsum_two_inv_pow_prefixComplexity_le_one; gcongr
    _ = (2 : ℝ≥0∞)⁻¹ ^ m := mul_one _

/-- `Computability.prefixDeficiencyTest` is a Martin-Löf test on `ℕ → Bool`. -/
theorem isMartinLofTest_prefixDeficiencyTest : IsMartinLofTest prefixDeficiencyTest :=
  isMartinLofTest_iff.mpr
    ⟨isUniformCEOpenSeq_prefixDeficiencyTest, fairCoinMeasure_prefixDeficiencyTest_le⟩

private lemma isPrefixComplexRandom_of_not_mem_iInter_prefixDeficiencyTest {X : ℕ → Bool}
    (hnot : X ∉ ⋂ m : ℕ, prefixDeficiencyTest m) : IsPrefixComplexRandom X := by
  rw [Set.mem_iInter, not_forall] at hnot
  obtain ⟨m, hm⟩ := hnot
  refine isPrefixComplexRandom_iff.mpr ⟨m, fun n ↦ ?_⟩
  by_contra hlt
  exact hm (mem_prefixDeficiencyTest_iff_exists_prefixWord.mpr ⟨n, by omega⟩)

/-- **Schnorr–Levin Theorem (Martin-Löf Random → Prefix-Complexity Random)**: every Martin-Löf
random sequence `X : ℕ → Bool` is prefix-complexity random (`IsPrefixComplexRandom X`). -/
theorem IsMartinLofRandom.isPrefixComplexRandom {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    IsPrefixComplexRandom X :=
  isPrefixComplexRandom_of_not_mem_iInter_prefixDeficiencyTest
    (isMartinLofRandom_iff.mp hX prefixDeficiencyTest isMartinLofTest_prefixDeficiencyTest)

private def univCandWord (r t : ℕ) : Option (List Bool) :=
  (trimmedStageList t.unpair.1.unpair.1
    (r + t.unpair.1.unpair.1 + 1) t.unpair.1.unpair.2)[t.unpair.2]?

private lemma primrec_univCandWord : Primrec₂ univCandWord := by
  have he : Primrec (fun rt : ℕ × ℕ ↦ rt.2.unpair.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  have hs : Primrec (fun rt : ℕ × ℕ ↦ rt.2.unpair.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  have hi : Primrec (fun rt : ℕ × ℕ ↦ rt.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hlvl : Primrec (fun rt : ℕ × ℕ ↦ rt.1 + rt.2.unpair.1.unpair.1 + 1) :=
    Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst he)
  exact (Primrec.list_getElem?.comp
    (primrec_trimmedStageList.comp ((he.pair hlvl).pair hs)) hi).to₂

private def disjUnivStep (r t : ℕ) (acc : List (List Bool)) : List (List Bool) :=
  match univCandWord r t with
  | none => []
  | some σ => cylinderDiffList σ acc

private def disjUnivAcc (r : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | t + 1 => disjUnivAcc r t ++ disjUnivStep r t (disjUnivAcc r t)

private lemma primrec_disjUnivAcc : Primrec₂ disjUnivAcc := by
  have hcand : Primrec (fun q : ℕ × (ℕ × List (List Bool)) ↦ univCandWord q.1 q.2.1) :=
    primrec_univCandWord.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hacc : Primrec (fun q : ℕ × (ℕ × List (List Bool)) ↦ q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hstep : Primrec (fun q : ℕ × (ℕ × List (List Bool)) ↦ disjUnivStep q.1 q.2.1 q.2.2) :=
    (Primrec.option_casesOn hcand (Primrec.const [])
      (primrec_cylinderDiffList.comp Primrec.snd (hacc.comp Primrec.fst)).to₂).of_eq
      fun ⟨r, t, acc⟩ ↦ by dsimp only [disjUnivStep]; cases univCandWord r t <;> rfl
  refine (Primrec.nat_rec (Primrec.const [])
    (Primrec.list_append.comp hacc hstep).to₂).of_eq fun r t ↦ ?_
  induction t with
  | zero => rfl
  | succ t ih => dsimp only [disjUnivAcc] at ih ⊢; rw [ih]

private lemma disjUnivAcc_prefix {r t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    disjUnivAcc r t₁ <+: disjUnivAcc r t₂ := by
  induction hle with
  | refl => exact List.prefix_refl _
  | @step m _ ih => exact ih.trans (List.prefix_append _ _)

private lemma subset_universalMLTest_of_univCandWord {r t : ℕ} {σ : List Bool}
    (h : univCandWord r t = some σ) : PiNat.wordCylinder σ ⊆ universalMLTest r := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact fun Y hY ↦ mem_universalMLTest_iff.mpr
    ⟨t.unpair.1.unpair.1, mem_trimmedOpenSet_iff.mpr ⟨t.unpair.1.unpair.2, _,
      List.getElem_mem hi, hY⟩⟩

private lemma subset_universalMLTest_of_mem_disjUnivAcc {r t : ℕ} {w : List Bool}
    (hw : w ∈ disjUnivAcc r t) : PiNat.wordCylinder w ⊆ universalMLTest r := by
  induction t with
  | zero => simp [disjUnivAcc] at hw
  | succ t ih =>
    rcases List.mem_append.mp hw with hold | hnew
    · exact ih hold
    · dsimp only [disjUnivStep] at hnew
      rcases hcand : univCandWord r t with _ | σ <;> rw [hcand] at hnew
      · simp at hnew
      · exact (mem_cylinderDiffList_iff.mp hnew).2.1.wordCylinder_subset.trans
          (subset_universalMLTest_of_univCandWord hcand)

private lemma isPrefixFree_disjUnivAcc (r t : ℕ) :
    InformationTheory.IsPrefixFree {w : List Bool | w ∈ disjUnivAcc r t} := by
  induction t with
  | zero => simp [disjUnivAcc, InformationTheory.isPrefixFree_empty]
  | succ t ih =>
    dsimp only [disjUnivAcc, disjUnivStep]
    rcases hcand : univCandWord r t with _ | σ
    · simpa using ih
    · have hincomp : ∀ u ∈ disjUnivAcc r t,
          ∀ v ∈ cylinderDiffList σ (disjUnivAcc r t), ¬ (u <+: v ∨ v <+: u) := by
        intro u hu v hv
        rw [← PiNat.disjoint_wordCylinder_iff, Set.disjoint_left]
        intro Y hYu hYv
        have hdiff : Y ∈ PiNat.wordCylinder σ \
            (⋃ ρ ∈ disjUnivAcc r t, PiNat.wordCylinder ρ) := by
          rw [wordCylinder_diff_biUnion_eq_cylinderDiffList]
          exact Set.mem_iUnion₂.mpr ⟨v, hv, hYv⟩
        exact hdiff.2 (Set.mem_iUnion₂.mpr ⟨u, hu, hYu⟩)
      intro w₁ hw₁ w₂ hw₂ hpref
      rcases List.mem_append.mp hw₁ with h₁ | h₁ <;> rcases List.mem_append.mp hw₂ with h₂ | h₂
      · exact ih w₁ h₁ w₂ h₂ hpref
      · exact (hincomp w₁ h₁ w₂ h₂ (Or.inl hpref)).elim
      · exact (hincomp w₂ h₂ w₁ h₁ (Or.inr hpref)).elim
      · exact isPrefixFree_cylinderDiffList σ (disjUnivAcc r t) w₁ h₁ w₂ h₂ hpref

private def disjUnivSet (r : ℕ) : Set (List Bool) :=
  {w : List Bool | ∃ t : ℕ, w ∈ disjUnivAcc r t}

private lemma isPrefixFree_disjUnivSet (r : ℕ) :
    InformationTheory.IsPrefixFree (disjUnivSet r) := by
  rintro w₁ ⟨t₁, hw₁⟩ w₂ ⟨t₂, hw₂⟩ hpref
  exact isPrefixFree_disjUnivAcc r (max t₁ t₂)
    w₁ ((disjUnivAcc_prefix (le_max_left t₁ t₂)).subset hw₁)
    w₂ ((disjUnivAcc_prefix (le_max_right t₁ t₂)).subset hw₂) hpref

private lemma exists_mem_disjUnivSet_of_mem_universalMLTest {r : ℕ} {X : ℕ → Bool}
    (hX : X ∈ universalMLTest r) : ∃ w ∈ disjUnivSet r, X ∈ PiNat.wordCylinder w := by
  obtain ⟨e, he⟩ := mem_universalMLTest_iff.mp hX
  obtain ⟨s, σ, hσ, hXσ⟩ := mem_trimmedOpenSet_iff.mp he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
  let t := Nat.pair (Nat.pair e s) i
  have hcand : univCandWord r t = some (trimmedStageList e (r + e + 1) s)[i] := by
    simp [univCandWord, t]
  by_cases hprev : X ∈ ⋃ ρ ∈ disjUnivAcc r t, PiNat.wordCylinder ρ
  · rcases Set.mem_iUnion₂.mp hprev with ⟨w, hw, hXw⟩
    exact ⟨w, ⟨t, hw⟩, hXw⟩
  · have hdiff : X ∈ PiNat.wordCylinder (trimmedStageList e (r + e + 1) s)[i] \
        (⋃ ρ ∈ disjUnivAcc r t, PiNat.wordCylinder ρ) := ⟨hXσ, hprev⟩
    rw [wordCylinder_diff_biUnion_eq_cylinderDiffList] at hdiff
    rcases Set.mem_iUnion₂.mp hdiff with ⟨w, hw, hXw⟩
    exact ⟨w, ⟨t + 1, List.mem_append_right _ (by simpa [disjUnivStep, hcand] using hw)⟩, hXw⟩

private lemma length_ge_of_mem_disjUnivSet {r : ℕ} {w : List Bool} (hw : w ∈ disjUnivSet r) :
    r ≤ w.length := by
  obtain ⟨t, hwt⟩ := hw
  refine le_of_two_inv_pow_le ?_
  calc (2 : ℝ≥0∞)⁻¹ ^ w.length
      = fairCoinMeasure (PiNat.wordCylinder w) := (fairCoinMeasure_wordCylinder w).symm
    _ ≤ fairCoinMeasure (universalMLTest r) :=
        MeasureTheory.measure_mono (subset_universalMLTest_of_mem_disjUnivAcc hwt)
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ r := isMartinLofTest_universalMLTest.measure_le r

private lemma tsum_disjUnivSet_le (r : ℕ) :
    (∑' w : disjUnivSet r, (2 : ℝ≥0∞)⁻¹ ^ w.val.length) ≤ (2 : ℝ≥0∞)⁻¹ ^ r := by
  rw [← fairCoinMeasure_biUnion_of_isPrefixFree (isPrefixFree_disjUnivSet r)]
  refine (MeasureTheory.measure_mono ?_).trans (isMartinLofTest_universalMLTest.measure_le r)
  intro Y hY
  rcases Set.mem_iUnion₂.mp hY with ⟨w, ⟨t, hwt⟩, hYw⟩
  exact subset_universalMLTest_of_mem_disjUnivAcc hwt hYw

private lemma tsum_two_inv_pow_succ_eq_one :
    (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = 1 := by
  simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **Schnorr–Levin Theorem (Prefix-Complexity Random → Martin-Löf Random)**: every
prefix-complexity random sequence `X : ℕ → Bool` is Martin-Löf random (`IsMartinLofRandom X`). -/
theorem IsPrefixComplexRandom.isMartinLofRandom {X : ℕ → Bool}
    (hX : IsPrefixComplexRandom X) : IsMartinLofRandom X := by
  by_contra hnotML
  have hmemU : X ∈ ⋂ m : ℕ, universalMLTest m := by
    by_contra hnot; exact hnotML (isMartinLofRandom_iff_not_mem_universalMLTest.mpr hnot)
  let S : Set (ℕ × List Bool) :=
    {p : ℕ × List Bool | ∃ k : ℕ, p.2 ∈ disjUnivSet (2 * k + 2) ∧ p.1 + (k + 1) = p.2.length}
  have hS_re : REPred (· ∈ S) := by
    let P (p : ℕ × List Bool) (u : ℕ) : Prop :=
      p.2 ∈ disjUnivAcc (2 * u.unpair.1 + 2) u.unpair.2 ∧ p.1 + (u.unpair.1 + 1) = p.2.length
    have hk : Primrec (fun q : (ℕ × List Bool) × ℕ ↦ q.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have ht : Primrec (fun q : (ℕ × List Bool) × ℕ ↦ q.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have hr : Primrec (fun q : (ℕ × List Bool) × ℕ ↦ 2 * q.2.unpair.1 + 2) :=
      Primrec.succ.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hk))
    have hmem_list : PrimrecPred (fun q : (ℕ × List Bool) × ℕ ↦
        q.1.2 ∈ disjUnivAcc (2 * q.2.unpair.1 + 2) q.2.unpair.2) :=
      ((PrimrecRel.exists_mem_list Primrec.eq).comp
        (primrec_disjUnivAcc.comp hr ht) (Primrec.snd.comp Primrec.fst)).of_eq fun _ ↦ by simp
    have heq_len : PrimrecPred (fun q : (ℕ × List Bool) × ℕ ↦
        q.1.1 + (q.2.unpair.1 + 1) = q.1.2.length) :=
      Primrec.eq.comp
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp hk))
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
    have hP : ComputablePred (fun q : (ℕ × List Bool) × ℕ ↦ P q.1 q.2) :=
      (hmem_list.and heq_len).computablePred
    refine (ComputablePred.rePred_exists (p := P) hP).of_eq fun ⟨d, w⟩ ↦
      ⟨fun ⟨u, hu₁, hu₂⟩ ↦ ⟨u.unpair.1, ⟨u.unpair.2, hu₁⟩, hu₂⟩,
        fun ⟨k, ⟨t, ht⟩, hd⟩ ↦ ⟨Nat.pair k t, by simpa [P] using ht, by simpa [P] using hd⟩⟩
  let ι : S → (Σ k : ℕ, disjUnivSet (2 * k + 2)) := fun p ↦
    ⟨p.val.2.length - p.val.1 - 1,
      ⟨p.val.2, by
        obtain ⟨k, hk, hd⟩ := p.property
        obtain rfl : k = p.val.2.length - p.val.1 - 1 := by omega
        exact hk⟩⟩
  have hι_inj : Function.Injective ι := by
    rintro ⟨⟨d₁, w₁⟩, hp₁⟩ ⟨⟨d₂, w₂⟩, hp₂⟩ h
    have hpair : (w₁.length - d₁ - 1, w₁) = (w₂.length - d₂ - 1, w₂) :=
      congr_arg (fun kw : (Σ k : ℕ, disjUnivSet (2 * k + 2)) ↦ (kw.1, kw.2.val)) h
    rcases Prod.mk.inj hpair with ⟨hk_eq, rfl⟩
    obtain ⟨k₁, -, hd₁⟩ := hp₁
    obtain ⟨k₂, -, hd₂⟩ := hp₂
    dsimp only at hd₁ hd₂
    exact Subtype.ext (Prod.ext (show d₁ = d₂ by omega) rfl)
  have hι_val : ∀ p : S,
      (2 : ℝ≥0∞)⁻¹ ^ p.val.1 = (2 : ℝ≥0∞)⁻¹ ^ ((ι p).2.val.length - ((ι p).1 + 1)) := by
    rintro ⟨⟨d, w⟩, k, -, hd⟩
    dsimp only [ι] at hd ⊢
    congr 1; omega
  have hS_kraft : (∑' p : S, (2 : ℝ≥0∞)⁻¹ ^ p.val.1) ≤ 1 := by
    let g : (Σ k : ℕ, disjUnivSet (2 * k + 2)) → ℝ≥0∞ :=
      fun kw ↦ (2 : ℝ≥0∞)⁻¹ ^ (kw.2.val.length - (kw.1 + 1))
    have hcomp : (fun p : S ↦ (2 : ℝ≥0∞)⁻¹ ^ p.val.1) = fun p : S ↦ g (ι p) := by
      ext p; exact hι_val p
    rw [hcomp]
    calc (∑' p : S, g (ι p))
        ≤ ∑' kw : (Σ k : ℕ, disjUnivSet (2 * k + 2)), g kw :=
          tsum_comp_le_tsum_of_injective hι_inj g
      _ = ∑' k : ℕ, ∑' w : disjUnivSet (2 * k + 2),
            (2 : ℝ≥0∞)⁻¹ ^ (w.val.length - (k + 1)) := tsum_sigma' g
      _ = ∑' k : ℕ, (2 : ℝ≥0∞) ^ (k + 1) *
            ∑' w : disjUnivSet (2 * k + 2), (2 : ℝ≥0∞)⁻¹ ^ w.val.length := by
          congr 1; ext k; rw [← ENNReal.tsum_mul_left]; congr 1; ext w
          have hle : k + 1 ≤ w.val.length := by
            have h := length_ge_of_mem_disjUnivSet w.property; omega
          exact (two_pow_mul_two_inv_pow hle).symm
      _ ≤ ∑' k : ℕ, (2 : ℝ≥0∞) ^ (k + 1) * (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 2) := by
          refine tsum_le_tsum fun k ↦ ?_
          have hts := tsum_disjUnivSet_le (2 * k + 2)
          gcongr
      _ = ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
          congr 1; ext k
          simpa [show 2 * k + 2 - (k + 1) = k + 1 by omega] using
            two_pow_mul_two_inv_pow (a := 2 * k + 2) (b := k + 1) (by omega)
      _ = 1 := tsum_two_inv_pow_succ_eq_one
  obtain ⟨c₀, hc₀⟩ := exists_prefixComplexity_le_of_rePred_kraft hS_re hS_kraft
  obtain ⟨c, hc⟩ := isPrefixComplexRandom_iff.mp hX
  let k := c + c₀
  obtain ⟨w, hw, hXw⟩ := exists_mem_disjUnivSet_of_mem_universalMLTest
    (Set.mem_iInter.mp hmemU (2 * k + 2))
  have hw_len := length_ge_of_mem_disjUnivSet hw
  have hw_memS : (w.length - (k + 1), w) ∈ S := ⟨k, hw, by dsimp only; omega⟩
  have hK_upper := hc₀ (w.length - (k + 1)) w hw_memS
  have hK_lower : w.length ≤ prefixComplexity w + c := by
    simpa [mem_wordCylinder_iff_prefixWord.mp hXw] using hc w.length
  omega

/-- **The Schnorr–Levin Theorem**: an infinite binary sequence `X : ℕ → Bool` is Martin-Löf random
if and only if its initial segments are uniformly incompressible with respect to prefix-free
Kolmogorov complexity (`IsMartinLofRandom X ↔ IsPrefixComplexRandom X`). -/
@[grind =] theorem isMartinLofRandom_iff_isPrefixComplexRandom {X : ℕ → Bool} :
    IsMartinLofRandom X ↔ IsPrefixComplexRandom X :=
  ⟨IsMartinLofRandom.isPrefixComplexRandom, IsPrefixComplexRandom.isMartinLofRandom⟩

/-- Truncating `ℕ`-subtraction Schnorr–Levin characterization of `IsMartinLofRandom`. -/
theorem isMartinLofRandom_iff_exists_tsub_prefixComplexity_le {X : ℕ → Bool} :
    IsMartinLofRandom X ↔ ∃ c : ℕ, ∀ n : ℕ, n - prefixComplexity (prefixWord X n) ≤ c :=
  isMartinLofRandom_iff_isPrefixComplexRandom.trans isPrefixComplexRandom_iff_tsub

/-- **The Schnorr–Levin Equivalence (`List.TFAE`)**: Martin-Löf randomness, prefix-complexity
incompressibility, bounded real prefix deficiency, and bounded truncating `ℕ`-deficiency are
equivalent for every `X : ℕ → Bool`. -/
theorem schnorr_levin_tfae {X : ℕ → Bool} :
    List.TFAE [IsMartinLofRandom X,
      IsPrefixComplexRandom X,
      ∃ c : ℝ, ∀ n : ℕ, (n : ℝ) - (prefixComplexity (prefixWord X n) : ℝ) ≤ c,
      ∃ c : ℕ, ∀ n : ℕ, n - prefixComplexity (prefixWord X n) ≤ c] := by
  have h23 : IsPrefixComplexRandom X ↔
      ∃ c : ℝ, ∀ n : ℕ, (n : ℝ) - (prefixComplexity (prefixWord X n) : ℝ) ≤ c :=
    isPrefixComplexRandom_iff_real.trans (exists_congr fun _ ↦ forall_congr' fun _ ↦ sub_le_comm)
  exact List.tfae_cons_cons.mpr ⟨isMartinLofRandom_iff_isPrefixComplexRandom,
    List.tfae_cons_cons.mpr ⟨h23,
      List.tfae_cons_cons.mpr ⟨h23.symm.trans isPrefixComplexRandom_iff_tsub,
        List.tfae_singleton _⟩⟩⟩

/-- `X` avoids `⋂ m : ℕ, prefixDeficiencyTest m` if and only if `IsPrefixComplexRandom X`. -/
theorem not_mem_iInter_prefixDeficiencyTest_iff_isPrefixComplexRandom {X : ℕ → Bool} :
    X ∉ (⋂ m : ℕ, prefixDeficiencyTest m) ↔ IsPrefixComplexRandom X :=
  ⟨isPrefixComplexRandom_of_not_mem_iInter_prefixDeficiencyTest, fun hX ↦
    isMartinLofRandom_iff.mp hX.isMartinLofRandom
      prefixDeficiencyTest isMartinLofTest_prefixDeficiencyTest⟩

/-- Universality of `Computability.prefixDeficiencyTest`: `X` is Martin-Löf random if and only if
`X ∉ ⋂ m : ℕ, prefixDeficiencyTest m`. -/
theorem isMartinLofRandom_iff_not_mem_iInter_prefixDeficiencyTest {X : ℕ → Bool} :
    IsMartinLofRandom X ↔ X ∉ ⋂ m : ℕ, prefixDeficiencyTest m :=
  isMartinLofRandom_iff_isPrefixComplexRandom.trans
    not_mem_iInter_prefixDeficiencyTest_iff_isPrefixComplexRandom.symm

/-- Left-shifting a prefix-complexity random sequence by one coordinate preserves randomness. -/
theorem IsPrefixComplexRandom.shift {X : ℕ → Bool} (hX : IsPrefixComplexRandom X) :
    IsPrefixComplexRandom (fun n ↦ X (n + 1)) :=
  hX.isMartinLofRandom.shift.isPrefixComplexRandom

/-- If `fun n ↦ X (n + 1)` is prefix-complexity random, then `X` is prefix-complexity random. -/
theorem IsPrefixComplexRandom.of_shift {X : ℕ → Bool}
    (hX : IsPrefixComplexRandom (fun n ↦ X (n + 1))) : IsPrefixComplexRandom X :=
  hX.isMartinLofRandom.of_shift.isPrefixComplexRandom

/-- One-step coordinate-shift invariance of `Computability.IsPrefixComplexRandom`. -/
theorem isPrefixComplexRandom_shift_iff {X : ℕ → Bool} :
    IsPrefixComplexRandom (fun n ↦ X (n + 1)) ↔ IsPrefixComplexRandom X :=
  ⟨IsPrefixComplexRandom.of_shift, IsPrefixComplexRandom.shift⟩

/-- Arbitrary `k`-step coordinate-shift invariance of `Computability.IsPrefixComplexRandom`. -/
theorem isPrefixComplexRandom_shift_add_iff (k : ℕ) {X : ℕ → Bool} :
    IsPrefixComplexRandom (fun n ↦ X (n + k)) ↔ IsPrefixComplexRandom X := by
  rw [← isMartinLofRandom_iff_isPrefixComplexRandom,
    ← isMartinLofRandom_iff_isPrefixComplexRandom, isMartinLofRandom_shift_add_iff]

/-- Cofinite-modification invariance along `Filter.atTop` for `IsPrefixComplexRandom`. -/
theorem isPrefixComplexRandom_congr_atTop {X Y : ℕ → Bool} (h : X =ᶠ[Filter.atTop] Y) :
    IsPrefixComplexRandom X ↔ IsPrefixComplexRandom Y := by
  rw [← isMartinLofRandom_iff_isPrefixComplexRandom,
    ← isMartinLofRandom_iff_isPrefixComplexRandom, isMartinLofRandom_congr_atTop h]

/-- No computable binary sequence `X : ℕ → Bool` is prefix-complexity random. -/
theorem not_isPrefixComplexRandom_of_computable {X : ℕ → Bool} (hX : Computable X) :
    ¬ IsPrefixComplexRandom X :=
  fun h ↦ not_isMartinLofRandom_of_computable hX h.isMartinLofRandom

/-- The set `{X : ℕ → Bool | IsPrefixComplexRandom X}` is measurable in `ℕ → Bool`. -/
theorem measurableSet_isPrefixComplexRandom :
    MeasurableSet {X : ℕ → Bool | IsPrefixComplexRandom X} := by
  simp_rw [← isMartinLofRandom_iff_isPrefixComplexRandom]
  exact measurableSet_isMartinLofRandom

/-- Almost every sequence `X : ℕ → Bool` under `fairCoinMeasure` is prefix-complexity random. -/
theorem ae_isPrefixComplexRandom : ∀ᵐ X ∂fairCoinMeasure, IsPrefixComplexRandom X :=
  ae_isMartinLofRandom.mono fun _ hX ↦ hX.isPrefixComplexRandom

/-- The set `{X : ℕ → Bool | IsPrefixComplexRandom X}` has fair-coin measure `1`. -/
theorem fairCoinMeasure_isPrefixComplexRandom :
    fairCoinMeasure {X : ℕ → Bool | IsPrefixComplexRandom X} = 1 := by
  simp_rw [← isMartinLofRandom_iff_isPrefixComplexRandom]
  exact fairCoinMeasure_isMartinLofRandom

/-- Non-vacuity witness: there exists a prefix-complexity random sequence `X : ℕ → Bool`. -/
theorem exists_isPrefixComplexRandom : ∃ X : ℕ → Bool, IsPrefixComplexRandom X :=
  let ⟨X, hX⟩ := exists_isMartinLofRandom; ⟨X, hX.isPrefixComplexRandom⟩

/-- Non-tautology witness: some sequence `X : ℕ → Bool` is not prefix-complexity random. -/
theorem exists_not_isPrefixComplexRandom : ∃ X : ℕ → Bool, ¬ IsPrefixComplexRandom X :=
  ⟨fun _ ↦ false, not_isPrefixComplexRandom_of_computable (Computable.const false)⟩

end SchnorrLevin

section ChaitinDivergence

/-- **Chaitin's Initial-Segment Finiteness Theorem**: for every Martin-Löf random sequence
`X : ℕ → Bool` and excess bound `d : ℕ`, `{n : ℕ | prefixComplexity (prefixWord X n) ≤ n + d}` is
finite. -/
theorem finite_prefixComplexity_prefixWord_le_add_of_isMartinLofRandom
    {X : ℕ → Bool} (hX : IsMartinLofRandom X) (d : ℕ) :
    {n : ℕ | prefixComplexity (prefixWord X n) ≤ n + d}.Finite := by
  let A : List Bool → Prop := fun σ ↦ prefixComplexity σ ≤ σ.length + d
  have hA : REPred A :=
    rePred_comp_iff rePred_prefixComplexity_le
      (Computable.id.pair
        (Primrec.nat_add.comp Primrec.list_length (Primrec.const d)).to_comp)
      fun _ ↦ Iff.rfl
  have hsum : (∑' σ : {σ : List Bool | A σ}, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length) ≠ ⊤ := by
    refine ne_of_lt ?_
    calc (∑' σ : {σ : List Bool | A σ}, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length)
        ≤ ∑' σ : {σ : List Bool | A σ},
            (2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ.val := by
          refine tsum_le_tsum fun σ ↦ ?_
          have hpow : (2 : ℝ≥0∞)⁻¹ ^ (σ.val.length + d) ≤
              (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ.val :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) σ.property
          have hident : (2 : ℝ≥0∞)⁻¹ ^ σ.val.length =
              (2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞)⁻¹ ^ (σ.val.length + d) := by
            simpa [show σ.val.length + d - d = σ.val.length by omega] using
              (two_pow_mul_two_inv_pow (a := σ.val.length + d) (b := d) (by omega)).symm
          rw [hident]; gcongr
      _ = (2 : ℝ≥0∞) ^ d * ∑' σ : {σ : List Bool | A σ}, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ.val :=
          ENNReal.tsum_mul_left
      _ ≤ (2 : ℝ≥0∞) ^ d * ∑' σ : List Bool, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ := by
          have hinj : (∑' σ : {σ : List Bool | A σ}, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ.val) ≤
              ∑' σ : List Bool, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ :=
            tsum_comp_le_tsum_of_injective Subtype.val_injective
              (fun σ : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity σ)
          gcongr
      _ ≤ (2 : ℝ≥0∞) ^ d * 1 := by have hkr := tsum_two_inv_pow_prefixComplexity_le_one; gcongr
      _ = (2 : ℝ≥0∞) ^ d := mul_one _
      _ < ⊤ := ENNReal.pow_lt_top ENNReal.ofNat_lt_top
  simpa [A] using finite_prefixWord_of_rePred_tsum_ne_top hA hsum hX

private lemma exists_add_le_prefixComplexity_of_finite {X : ℕ → Bool} {d : ℕ}
    (hfin : {n : ℕ | prefixComplexity (prefixWord X n) ≤ n + d}.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, n + d ≤ prefixComplexity (prefixWord X n) := by
  have hcof : ∀ᶠ n in Filter.atTop, ¬ (prefixComplexity (prefixWord X n) ≤ n + d) := by
    rw [← Nat.cofinite_eq_atTop]; exact hfin.compl_mem_cofinite
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcof
  exact ⟨N, fun n hn ↦ by have h := hN n hn; omega⟩

/-- **Chaitin's Eventual Excess Characterization of Martin-Löf Randomness**: `X : ℕ → Bool` is
Martin-Löf random iff for every `d : ℕ` there exists `N : ℕ` such that
`n + d ≤ prefixComplexity (prefixWord X n)` for all `n ≥ N`. -/
theorem isMartinLofRandom_iff_forall_exists_add_le_prefixComplexity_prefixWord {X : ℕ → Bool} :
    IsMartinLofRandom X ↔
      ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, n + d ≤ prefixComplexity (prefixWord X n) := by
  refine ⟨fun hX d ↦ exists_add_le_prefixComplexity_of_finite
      (finite_prefixComplexity_prefixWord_le_add_of_isMartinLofRandom hX d), fun hev ↦ ?_⟩
  obtain ⟨N, hN⟩ := hev 0
  refine (isPrefixComplexRandom_iff.mpr ⟨N, fun n ↦ ?_⟩).isMartinLofRandom
  by_cases hle : N ≤ n
  · have hn := hN n hle; omega
  · omega

/-- **Chaitin's Initial-Segment Finiteness Characterization of Martin-Löf Randomness**:
`X : ℕ → Bool` is Martin-Löf random iff `{n : ℕ | prefixComplexity (prefixWord X n) ≤ n + d}` is
finite for every `d : ℕ`. -/
theorem isMartinLofRandom_iff_forall_finite_prefixComplexity_prefixWord_le_add {X : ℕ → Bool} :
    IsMartinLofRandom X ↔
      ∀ d : ℕ, {n : ℕ | prefixComplexity (prefixWord X n) ≤ n + d}.Finite :=
  ⟨finite_prefixComplexity_prefixWord_le_add_of_isMartinLofRandom, fun hfin ↦
    isMartinLofRandom_iff_forall_exists_add_le_prefixComplexity_prefixWord.mpr fun d ↦
      exists_add_le_prefixComplexity_of_finite (hfin d)⟩

/-- **Chaitin's Prefix-Complexity Divergence Theorem (`ℤ`)**: for every Martin-Löf random sequence
`X : ℕ → Bool`, `(prefixComplexity (prefixWord X n) : ℤ) - (n : ℤ) → +∞` as `n → ∞`. -/
theorem tendsto_prefixComplexity_sub_atTop_of_isMartinLofRandom
    {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    Filter.Tendsto (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℤ) - (n : ℤ))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨N, hN⟩ := isMartinLofRandom_iff_forall_exists_add_le_prefixComplexity_prefixWord.mp
    hX (max b 0).toNat
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by have h := hN n hn; omega⟩

private lemma tendsto_real_prefixComplexity_sub_of_int {X : ℕ → Bool}
    (ht : Filter.Tendsto (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℤ) - (n : ℤ))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) - (n : ℝ))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun r ↦ (Filter.tendsto_atTop.mp ht ⌈r⌉).mono fun n hn ↦ ?_
  have hcast : ((⌈r⌉ : ℤ) : ℝ) ≤ (prefixComplexity (prefixWord X n) : ℝ) - (n : ℝ) := by
    exact_mod_cast hn
  exact (Int.le_ceil r).trans hcast

/-- **Chaitin's Prefix-Complexity Divergence Theorem (`ℝ`)**: for every Martin-Löf random sequence
`X : ℕ → Bool`, `(prefixComplexity (prefixWord X n) : ℝ) - (n : ℝ) → +∞` as `n → ∞`. -/
theorem tendsto_real_prefixComplexity_sub_atTop_of_isMartinLofRandom
    {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    Filter.Tendsto (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) - (n : ℝ))
      Filter.atTop Filter.atTop :=
  tendsto_real_prefixComplexity_sub_of_int
    (tendsto_prefixComplexity_sub_atTop_of_isMartinLofRandom hX)

/-- **Chaitin's Divergence Characterization of Martin-Löf Randomness (`ℝ`)**: `X : ℕ → Bool` is
Martin-Löf random iff `(prefixComplexity (prefixWord X n) : ℝ) - (n : ℝ) → +∞` as `n → ∞`. -/
theorem isMartinLofRandom_iff_tendsto_real_prefixComplexity_sub_atTop {X : ℕ → Bool} :
    IsMartinLofRandom X ↔
      Filter.Tendsto (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) - (n : ℝ))
        Filter.atTop Filter.atTop := by
  refine ⟨tendsto_real_prefixComplexity_sub_atTop_of_isMartinLofRandom, fun ht ↦ ?_⟩
  refine isMartinLofRandom_iff_forall_exists_add_le_prefixComplexity_prefixWord.mpr fun d ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht (d : ℝ))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hreal : (n : ℝ) + (d : ℝ) ≤ (prefixComplexity (prefixWord X n) : ℝ) := by
    linarith [hN n hn]
  exact_mod_cast hreal

/-- **Chaitin's Divergence Characterization of Martin-Löf Randomness (`ℤ`)**: `X : ℕ → Bool` is
Martin-Löf random iff `(prefixComplexity (prefixWord X n) : ℤ) - (n : ℤ) → +∞` as `n → ∞`. -/
theorem isMartinLofRandom_iff_tendsto_prefixComplexity_sub_atTop {X : ℕ → Bool} :
    IsMartinLofRandom X ↔
      Filter.Tendsto (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℤ) - (n : ℤ))
        Filter.atTop Filter.atTop :=
  ⟨tendsto_prefixComplexity_sub_atTop_of_isMartinLofRandom, fun ht ↦
    isMartinLofRandom_iff_tendsto_real_prefixComplexity_sub_atTop.mpr
      (tendsto_real_prefixComplexity_sub_of_int ht)⟩

/-- **Chaitin's Prefix-Complexity Divergence Theorem (`List.TFAE`)**: for every `X : ℕ → Bool`,
Martin-Löf randomness, real prefix-complexity divergence, eventual arbitrary excess, and initial
segment excess finiteness are equivalent. -/
theorem chaitin_divergence_tfae {X : ℕ → Bool} :
    List.TFAE [IsMartinLofRandom X,
      Filter.Tendsto (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) - (n : ℝ))
        Filter.atTop Filter.atTop,
      ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, n + d ≤ prefixComplexity (prefixWord X n),
      ∀ d : ℕ, {n : ℕ | prefixComplexity (prefixWord X n) ≤ n + d}.Finite] := by
  have h12 := isMartinLofRandom_iff_tendsto_real_prefixComplexity_sub_atTop (X := X)
  have h13 := isMartinLofRandom_iff_forall_exists_add_le_prefixComplexity_prefixWord (X := X)
  have h14 := isMartinLofRandom_iff_forall_finite_prefixComplexity_prefixWord_le_add (X := X)
  exact List.tfae_cons_cons.mpr ⟨h12,
    List.tfae_cons_cons.mpr ⟨h12.symm.trans h13,
      List.tfae_cons_cons.mpr ⟨h13.symm.trans h14, List.tfae_singleton _⟩⟩⟩

end ChaitinDivergence

section PlainComplexityOscillation

/-- **Martin-Löf's Plain-Complexity Prefix Oscillation Theorem**: for *every* infinite binary
sequence `X : ℕ → Bool` and compression margin `c : ℕ`, infinitely many initial-segment lengths
`n : ℕ` satisfy `plainComplexity (prefixWord X n) + c ≤ n`. -/
theorem frequently_plainComplexity_prefixWord_add_le (X : ℕ → Bool) (c : ℕ) :
    ∃ᶠ n in Filter.atTop, plainComplexity (prefixWord X n) + c ≤ n := by
  let f : List Bool → List Bool :=
    fun p ↦ (Encodable.decode (α := List Bool) p.length).getD [] ++ p
  have hf : Primrec f :=
    Primrec.list_append.comp
      (Primrec.option_getD_default.comp (Primrec.decode.comp Primrec.list_length)) Primrec.id
  have hM : IsPlainMachine (fun p _ ↦ Part.some (f p)) :=
    isPlainMachine_iff.mpr (hf.comp Primrec.fst).to_comp.partrec
  obtain ⟨c₀, hc₀⟩ := plainComplexity_le_of_isPlainMachine hM
  refine Filter.frequently_atTop.mpr fun N ↦ ?_
  let k := max N (c + c₀)
  let u := prefixWord X k
  let m := Encodable.encode u
  let n := k + m
  let v := (prefixWord X n).drop k
  have hv_len : v.length = m := by
    simp only [v, List.length_drop, length_prefixWord, n]; omega
  have hfv : f v = prefixWord X n := by
    simp only [f, hv_len, m, Encodable.encodek, Option.getD_some, u, v]
    rw [← take_prefixWord X (Nat.le_add_right k (Encodable.encode (prefixWord X k))),
      List.take_append_drop]
  have hC : plainComplexity (prefixWord X n) ≤ m + c₀ := by
    have hle := hc₀ v (prefixWord X n) (hfv ▸ Part.mem_some (f v))
    rwa [hv_len] at hle
  have hkN : N ≤ n := (le_max_left N (c + c₀)).trans (Nat.le_add_right k m)
  have hkc : c + c₀ ≤ k := le_max_right N (c + c₀)
  exact ⟨n, hkN, by omega⟩

/-- For every `X : ℕ → Bool` and `c : ℕ`, `{n : ℕ | plainComplexity (prefixWord X n) + c ≤ n}` is
infinite. -/
theorem infinite_plainComplexity_prefixWord_add_le (X : ℕ → Bool) (c : ℕ) :
    {n : ℕ | plainComplexity (prefixWord X n) + c ≤ n}.Infinite :=
  Nat.frequently_atTop_iff_infinite.mp (frequently_plainComplexity_prefixWord_add_le X c)

/-- **Failure of Plain-Complexity Prefix Incompressibility**: no infinite binary sequence
`X : ℕ → Bool` satisfies `∃ c : ℕ, ∀ n : ℕ, n ≤ plainComplexity (prefixWord X n) + c`. -/
theorem not_exists_forall_le_plainComplexity_prefixWord (X : ℕ → Bool) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, n ≤ plainComplexity (prefixWord X n) + c := fun ⟨c, hc⟩ ↦ by
  obtain ⟨n, hn⟩ := (frequently_plainComplexity_prefixWord_add_le X (c + 1)).exists
  have hcn := hc n; omega

/-- For every `X : ℕ → Bool`, `n ↦ (n : ℝ) - (plainComplexity (prefixWord X n) : ℝ)` is not bounded
above (`¬ BddAbove`). -/
theorem not_bddAbove_sub_plainComplexity_prefixWord (X : ℕ → Bool) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ (n : ℝ) - (plainComplexity (prefixWord X n) : ℝ)) := by
  intro hbdd
  obtain ⟨B, hB⟩ := bddAbove_def.mp hbdd
  let c : ℕ := ⌈max B 0⌉₊
  refine not_exists_forall_le_plainComplexity_prefixWord X ⟨c, fun n ↦ ?_⟩
  have hn := hB ((n : ℝ) - (plainComplexity (prefixWord X n) : ℝ)) ⟨n, rfl⟩
  have hcB : B ≤ (c : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
  have hreal : (n : ℝ) ≤ (plainComplexity (prefixWord X n) : ℝ) + (c : ℝ) := by linarith
  exact_mod_cast hreal

/-- For every `X : ℕ → Bool`, no `c : ℝ` bounds `(n : ℝ) - (plainComplexity (prefixWord X n) : ℝ)`
for all `n : ℕ`. -/
theorem not_exists_forall_sub_plainComplexity_prefixWord_le_real (X : ℕ → Bool) :
    ¬ ∃ c : ℝ, ∀ n : ℕ, (n : ℝ) - (plainComplexity (prefixWord X n) : ℝ) ≤ c :=
  fun ⟨c, hc⟩ ↦ not_bddAbove_sub_plainComplexity_prefixWord X
    (bddAbove_def.mpr ⟨c, by rintro _ ⟨n, rfl⟩; exact hc n⟩)

/-- **Plain-Complexity Lower Bound via $K(n)$ for Martin-Löf Random Sequences**: for every
Martin-Löf random sequence `X : ℕ → Bool`, there exists `c : ℕ` such that
`n ≤ plainComplexity (prefixWord X n) + 2 * prefixComplexityNat n + c` for all `n : ℕ`. -/
theorem exists_le_plainComplexity_add_two_mul_prefixComplexityNat_of_isMartinLofRandom
    {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    ∃ c : ℕ, ∀ n : ℕ,
      n ≤ plainComplexity (prefixWord X n) + 2 * prefixComplexityNat n + c := by
  obtain ⟨c₀, hc₀⟩ := length_sub_plainComplexity_add_two_mul_prefixComplexity_le
  obtain ⟨c₁, hc₁⟩ := isPrefixComplexRandom_iff.mp hX.isPrefixComplexRandom
  refine ⟨c₀ + 2 * c₁, fun n ↦ ?_⟩
  have h₀ : n - plainComplexity (prefixWord X n) + 2 * prefixComplexity (prefixWord X n) ≤
      2 * n + 2 * prefixComplexityNat n + c₀ := by
    simpa using hc₀ (prefixWord X n)
  have h₁ := hc₁ n; omega

/-- **Logarithmic Plain-Complexity Lower Bound for Martin-Löf Random Sequences** (under the
standard convention `Nat.log2 0 = 0`): for every Martin-Löf random sequence `X : ℕ → Bool`, there
exists `c : ℕ` such that `n ≤ plainComplexity (prefixWord X n) + 4 * Nat.log2 n + c` for all
`n : ℕ`. -/
theorem exists_le_plainComplexity_add_four_mul_log2_of_isMartinLofRandom
    {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    ∃ c : ℕ, ∀ n : ℕ,
      n ≤ plainComplexity (prefixWord X n) + 4 * Nat.log2 n + c := by
  obtain ⟨c₁, hc₁⟩ :=
    exists_le_plainComplexity_add_two_mul_prefixComplexityNat_of_isMartinLofRandom hX
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_log
  refine ⟨c₁ + 2 * c₂, fun n ↦ ?_⟩
  have h₁ := hc₁ n; have h₂ := hc₂ n; omega

end PlainComplexityOscillation

end Computability

end
