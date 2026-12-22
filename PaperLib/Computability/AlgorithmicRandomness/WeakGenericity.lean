module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import TauCeti.Computability.Hierarchy.Basic

import PaperLib.Computability.AlgorithmicRandomness.Schnorr
import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import PaperLib.Computability.TuringDegree.DeltaTwo
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.RE

/-!
# Weak $n$-Genericity and Computable Stage Approximations of Prefix-Free Complexity

This module develops weak $n$-genericity on binary Cantor space `ℕ → Bool`, establishes existence
and non-genericity of computable sequences, constructs a primitive-recursive nonincreasing stage
approximation $K_s(\sigma)$ converging pointwise down to prefix-free Kolmogorov complexity
$K(\sigma)$, and proves that every weakly $2$-generic sequence exhibits both low and high
prefix-complexity density drops along every infinite computable set of lengths:

- Dense sets of binary strings `Computability.IsDenseStrings` and sequence meeting
  `Computability.MeetsStrings` via word cylinders `PiNat.wordCylinder` and initial segments
  `Computability.prefixWord`.
- Weak $n$-genericity `Computability.IsWeaklyGeneric`, downward monotonicity
  `Computability.IsWeaklyGeneric.of_le`, countability of $\Sigma^0_n(Z)$ predicates
  `Computability.countable_isSigma`, existence of weakly $n$-generic sequences
  `Computability.exists_isWeaklyGeneric` by finite-extension diagonalization, and non-genericity
  of computable sequences (`Computability.not_isWeaklyGeneric_of_computable`).
- Primitive-recursive nonincreasing stage approximation `Computability.prefixComplexityStage`
  ($K_s(\sigma)$) bounded above by $2|\sigma| + c_0$ (`Computability.prefixComplexityBoundConst`),
  with exact downward convergence (`Computability.prefixComplexity_le_prefixComplexityStage`,
  `Computability.exists_forall_prefixComplexityStage_eq`) and stage quantifier characterizations
  for `<` and `≤` against $K(\sigma)$.
- Density and arithmetical complexity ($\Sigma^0_1$ and $\Pi^0_1 \subseteq \Sigma^0_2$) of the
  low- and high-complexity prefix-density sets `Computability.lowComplexityStrings` and
  `Computability.highComplexityStrings`, yielding prefix-complexity density oscillations along any
  infinite computable set of lengths for every weakly $2$-generic sequence.

## Main declarations

- `Computability.IsDenseStrings`, `Computability.MeetsStrings`,
  `Computability.meetsStrings_iff_exists_prefixWord`,
  `Computability.meetsStrings_iff_mem_biUnion_wordCylinder`: dense string sets and cylinder meeting.
- `Computability.IsWeaklyGeneric`, `Computability.IsWeaklyGeneric.of_le`,
  `Computability.countable_isSigma`, `Computability.exists_isWeaklyGeneric`,
  `Computability.not_isWeaklyGeneric_of_computable`, `Computability.exists_not_isWeaklyGeneric`:
  weak $n$-genericity, countability of $\Sigma^0_n(Z)$, existence, and computable counterexamples.
- `Computability.prefixComplexity_le_two_mul_length`, `Computability.prefixComplexityBoundConst`,
  `Computability.prefixComplexityStage`, `Computability.primrec₂_prefixComplexityStage`,
  `Computability.computable₂_prefixComplexityStage`, `Computability.prefixComplexityStage_anti`,
  `Computability.prefixComplexity_le_prefixComplexityStage`,
  `Computability.exists_forall_prefixComplexityStage_eq`,
  `Computability.prefixComplexity_lt_iff_exists_stage`,
  `Computability.lt_prefixComplexity_iff_forall_stage`,
  `Computability.prefixComplexity_le_iff_exists_stage`,
  `Computability.le_prefixComplexity_iff_forall_stage`: primitive-recursive nonincreasing stage
  approximation of $K$.
- `Computability.prefixComplexity_replicate_false_le`, `Computability.lowComplexityStrings`,
  `Computability.isDenseStrings_lowComplexityStrings`,
  `Computability.isSigma_one_lowComplexityStrings`, `Computability.highComplexityStrings`,
  `Computability.isDenseStrings_highComplexityStrings`,
  `Computability.isPi_one_highComplexityStrings`,
  `Computability.isSigma_two_highComplexityStrings`,
  `Computability.exists_mem_prefixComplexity_div_lt_inv_of_isWeaklyGeneric`,
  `Computability.exists_mem_one_sub_inv_lt_prefixComplexity_div_of_isWeaklyGeneric`:
  prefix-complexity density oscillations for weakly $2$-generic sequences.
-/

@[expose] public section

namespace Computability

open TauCeti.ArithmeticalHierarchy

section DenseAndMeeting

/-- A set `S : Set (List Bool)` of binary strings is dense if every binary string `σ` admits an
extension `τ ∈ S` with `σ <+: τ`. -/
def IsDenseStrings (S : Set (List Bool)) : Prop :=
  ∀ σ : List Bool, ∃ τ ∈ S, σ <+: τ

/-- Definitional equality unfolding `Computability.IsDenseStrings`. -/
lemma isDenseStrings_def (S : Set (List Bool)) :
    IsDenseStrings S = (∀ σ : List Bool, ∃ τ ∈ S, σ <+: τ) := rfl

/-- Logical characterization of `Computability.IsDenseStrings`. -/
@[simp, grind =] lemma isDenseStrings_iff {S : Set (List Bool)} :
    IsDenseStrings S ↔ ∀ σ : List Bool, ∃ τ ∈ S, σ <+: τ := Iff.rfl

/-- Density of binary string sets is monotone under set inclusion. -/
lemma IsDenseStrings.mono {S T : Set (List Bool)} (hST : S ⊆ T) (hS : IsDenseStrings S) :
    IsDenseStrings T := fun σ ↦
  let ⟨τ, hτS, hστ⟩ := hS σ
  ⟨τ, hST hτS, hστ⟩

/-- Non-vacuity witness: `Set.univ : Set (List Bool)` is dense. -/
theorem isDenseStrings_univ : IsDenseStrings (Set.univ : Set (List Bool)) :=
  fun σ ↦ ⟨σ, Set.mem_univ σ, List.prefix_refl σ⟩

/-- Non-tautology witness: the empty set `∅ : Set (List Bool)` is not dense. -/
theorem not_isDenseStrings_empty : ¬ IsDenseStrings (∅ : Set (List Bool)) := by
  intro h
  obtain ⟨_, hmem, _⟩ := h []
  exact Set.notMem_empty _ hmem

/-- An infinite binary sequence `X : ℕ → Bool` meets `S : Set (List Bool)` if `X` lies in the
word cylinder `PiNat.wordCylinder σ` for some `σ ∈ S`. -/
def MeetsStrings (X : ℕ → Bool) (S : Set (List Bool)) : Prop :=
  ∃ σ ∈ S, X ∈ PiNat.wordCylinder σ

/-- Definitional equality unfolding `Computability.MeetsStrings`. -/
lemma meetsStrings_def (X : ℕ → Bool) (S : Set (List Bool)) :
    MeetsStrings X S = (∃ σ ∈ S, X ∈ PiNat.wordCylinder σ) := rfl

/-- Logical characterization of `Computability.MeetsStrings`. -/
@[simp, grind =] lemma meetsStrings_iff {X : ℕ → Bool} {S : Set (List Bool)} :
    MeetsStrings X S ↔ ∃ σ ∈ S, X ∈ PiNat.wordCylinder σ := Iff.rfl

/-- `MeetsStrings X S` holds iff some finite initial segment `prefixWord X n` belongs to `S`. -/
theorem meetsStrings_iff_exists_prefixWord {X : ℕ → Bool} {S : Set (List Bool)} :
    MeetsStrings X S ↔ ∃ n : ℕ, prefixWord X n ∈ S := by
  rw [meetsStrings_iff]
  refine ⟨fun ⟨σ, hσ, hXσ⟩ ↦ ⟨σ.length, ?_⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  · rwa [mem_wordCylinder_iff_prefixWord.mp hXσ]
  · exact ⟨prefixWord X n, hn, prefixWord_self_mem_wordCylinder X n⟩

/-- `MeetsStrings X S` holds iff `X` belongs to the union `⋃ σ ∈ S, PiNat.wordCylinder σ`. -/
theorem meetsStrings_iff_mem_biUnion_wordCylinder {X : ℕ → Bool} {S : Set (List Bool)} :
    MeetsStrings X S ↔ X ∈ ⋃ σ ∈ S, PiNat.wordCylinder σ := by
  simp [meetsStrings_iff]

end DenseAndMeeting

section WeakGenericity

/-- An infinite binary sequence `X : ℕ → Bool` is weakly `n`-generic if it meets every dense
`Σ⁰_n` set of binary strings. -/
def IsWeaklyGeneric (n : ℕ) (X : ℕ → Bool) : Prop :=
  ∀ S : Set (List Bool), IsDenseStrings S → IsSigma ∅ n (· ∈ S) → MeetsStrings X S

/-- Definitional equality unfolding `Computability.IsWeaklyGeneric`. -/
lemma isWeaklyGeneric_def (n : ℕ) (X : ℕ → Bool) :
    IsWeaklyGeneric n X =
      (∀ S : Set (List Bool), IsDenseStrings S → IsSigma ∅ n (· ∈ S) → MeetsStrings X S) := rfl

/-- Logical characterization of `Computability.IsWeaklyGeneric`. -/
@[simp, grind =] lemma isWeaklyGeneric_iff {n : ℕ} {X : ℕ → Bool} :
    IsWeaklyGeneric n X ↔
      ∀ S : Set (List Bool), IsDenseStrings S → IsSigma ∅ n (· ∈ S) → MeetsStrings X S := Iff.rfl

/-- Downward monotonicity: if `m ≤ n`, every weakly `n`-generic sequence is weakly `m`-generic. -/
theorem IsWeaklyGeneric.of_le {m n : ℕ} {X : ℕ → Bool} (hX : IsWeaklyGeneric n X) (hmn : m ≤ n) :
    IsWeaklyGeneric m X :=
  fun S hS_dense hS_sigma ↦ hX S hS_dense (hS_sigma.of_le hmn)

/-- For every oracle `Z : Set ℕ`, level `n : ℕ`, and `Primcodable` type `α`, the collection of
`Σ⁰_n(Z)` predicates on `α` is countable. -/
theorem countable_isSigma (Z : Set ℕ) (n : ℕ) {α : Type*} [Primcodable α] :
    {p : α → Prop | IsSigma Z n p}.Countable := by
  induction n generalizing α with
  | zero =>
    let decPred : TauCeti.Oracle.Single.Code → α → Prop := fun c x ↦
      Encodable.encode true ∈ TauCeti.Oracle.Single.Code.eval Z.oracle c (Encodable.encode x)
    refine (Set.countable_range decPred).mono ?_
    intro p hp
    obtain ⟨b, hb, hbp⟩ := isSigma_zero_iff.mp hp
    obtain ⟨c, hc⟩ := TauCeti.Oracle.Single.Code.exists_code.mp hb.recursiveIn
    refine ⟨c, funext fun x ↦ propext ?_⟩
    have hval : TauCeti.Oracle.Single.Code.eval Z.oracle c (Encodable.encode x) =
        Part.some (Encodable.encode (b x)) := by
      have hfx := congr_fun hc (Encodable.encode x)
      simpa using hfx
    dsimp only [decPred]
    rw [hval, Part.mem_some_iff, Encodable.encode_inj, eq_comm]
    exact hbp x
  | succ n ih =>
    let liftPred : (α × ℕ → Prop) → (α → Prop) := fun r x ↦ ∃ y : ℕ, ¬ r (x, y)
    refine (ih.image liftPred).mono ?_
    intro p hp
    obtain ⟨q, hq, hpx⟩ := isSigma_succ_iff.mp hp
    refine ⟨fun a ↦ ¬ q a, isSigma_not_iff.mpr hq, funext fun x ↦ propext ?_⟩
    classical
    simp only [liftPred, not_not, hpx x]

/-- For every `n : ℕ`, there exists a weakly `n`-generic binary sequence `X : ℕ → Bool`. -/
theorem exists_isWeaklyGeneric (n : ℕ) : ∃ X : ℕ → Bool, IsWeaklyGeneric n X := by
  let D : Set (Set (List Bool)) := {S : Set (List Bool) | IsDenseStrings S ∧ IsSigma ∅ n (· ∈ S)}
  have hD_count : D.Countable := by
    have hinj : Function.Injective (fun S : Set (List Bool) ↦ (· ∈ S)) :=
      fun _ _ h ↦ Set.ext fun x ↦ (congr_fun h x).to_iff
    exact ((countable_isSigma ∅ n (α := List Bool)).preimage hinj).mono
      fun _ hS ↦ hS.2
  have huniv_mem : (Set.univ : Set (List Bool)) ∈ D := by
    refine ⟨isDenseStrings_univ, ?_⟩
    have h0 : IsSigma ∅ 0 (· ∈ (Set.univ : Set (List Bool))) :=
      isSigma_zero_iff.mpr ⟨fun _ ↦ true, ComputableIn.const true, fun _ ↦ by simp⟩
    exact h0.of_le (Nat.zero_le n)
  obtain ⟨E, hED⟩ := hD_count.exists_eq_range ⟨Set.univ, huniv_mem⟩
  have hE_mem : ∀ k : ℕ, E k ∈ D := fun k ↦ hED ▸ Set.mem_range_self k
  let step : List Bool → ℕ → List Bool := fun σ k ↦
    Classical.choose ((hE_mem k).1 (σ ++ [false]))
  have hstep_mem : ∀ σ k, step σ k ∈ E k := fun σ k ↦
    (Classical.choose_spec ((hE_mem k).1 (σ ++ [false]))).1
  have hstep_pref : ∀ σ k, σ ++ [false] <+: step σ k := fun σ k ↦
    (Classical.choose_spec ((hE_mem k).1 (σ ++ [false]))).2
  let seq : ℕ → List Bool := Nat.rec [] fun k σ ↦ step σ k
  have hseq_succ_pref : ∀ k : ℕ, seq k <+: seq (k + 1) := fun k ↦
    (List.prefix_append (seq k) [false]).trans (hstep_pref (seq k) k)
  have hseq_len : ∀ k : ℕ, k ≤ (seq k).length := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      have hlen := (hstep_pref (seq k) k).length_le
      simp only [List.length_append, List.length_singleton] at hlen
      change (seq k).length + 1 ≤ (step (seq k) k).length at hlen
      change k + 1 ≤ (step (seq k) k).length
      omega
  have hseq_mono : ∀ {j k : ℕ}, j ≤ k → seq j <+: seq k := by
    intro j k hjk
    induction hjk with
    | refl => exact List.prefix_refl _
    | @step m _ ih => exact ih.trans (hseq_succ_pref m)
  let X : ℕ → Bool := fun i ↦ (seq (i + 1))[i]'(by have := hseq_len (i + 1); omega)
  refine ⟨X, fun S hS_dense hS_sigma ↦ ?_⟩
  have hSD : S ∈ D := ⟨hS_dense, hS_sigma⟩
  rw [hED] at hSD
  obtain ⟨k, rfl⟩ := hSD
  refine meetsStrings_iff.mpr ⟨seq (k + 1), hstep_mem (seq k) k, PiNat.mem_wordCylinder_iff.mpr ?_⟩
  intro i hi
  change (seq (i + 1))[i]'(by have := hseq_len (i + 1); omega) = (seq (k + 1))[i]'hi
  rcases le_total (i + 1) (k + 1) with hle | hle
  · exact (hseq_mono hle).getElem _
  · exact ((hseq_mono hle).getElem _).symm

/-- No computable sequence `X : ℕ → Bool` is weakly `n`-generic for any `n ≥ 1`. -/
theorem not_isWeaklyGeneric_of_computable {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Bool}
    (hX : Computable X) : ¬ IsWeaklyGeneric n X := by
  intro hgen
  have hgen1 : IsWeaklyGeneric 1 X := hgen.of_le hn
  let S : Set (List Bool) := {σ : List Bool | σ ≠ prefixWord X σ.length}
  have hS_dense : IsDenseStrings S := by
    intro σ
    refine ⟨σ ++ [!X σ.length], ?_, List.prefix_append σ [!X σ.length]⟩
    intro heq
    have hget : (σ ++ [!X σ.length])[σ.length]? =
        (prefixWord X (σ ++ [!X σ.length]).length)[σ.length]? :=
      congrArg (fun l : List Bool ↦ l[σ.length]?) heq
    simp at hget
  have hS_comp : ComputablePred (· ∈ S) := by
    have hpred : Computable (fun σ : List Bool ↦ !decide (σ = prefixWord X σ.length)) :=
      Primrec.not.to_comp.comp
        (Primrec.eq.decide.to_comp.comp Computable.id
          ((computable_prefixWord hX).comp Primrec.list_length.to_comp))
    exact Computable.computablePred <| hpred.of_eq fun σ ↦ by simp [S]
  have hS_sigma1 : IsSigma ∅ 1 (· ∈ S) :=
    (isSigma_zero_empty_iff_computablePred.mpr hS_comp).one_of_zero
  obtain ⟨m, hm⟩ := meetsStrings_iff_exists_prefixWord.mp (hgen1 S hS_dense hS_sigma1)
  exact hm (by simp)

/-- For every `n ≥ 1`, there exists a sequence `X : ℕ → Bool` that is not weakly `n`-generic. -/
theorem exists_not_isWeaklyGeneric {n : ℕ} (hn : 1 ≤ n) :
    ∃ X : ℕ → Bool, ¬ IsWeaklyGeneric n X :=
  ⟨fun _ ↦ false, not_isWeaklyGeneric_of_computable hn (Computable.const false)⟩

end WeakGenericity

section StageApproximation

/-- Linear-length upper bound on unconditional prefix-free Kolmogorov complexity: there exists
`c : ℕ` such that `prefixComplexity σ ≤ 2 * σ.length + c` for all `σ : List Bool`. -/
theorem prefixComplexity_le_two_mul_length :
    ∃ c : ℕ, ∀ σ : List Bool, prefixComplexity σ ≤ 2 * σ.length + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_of_isPrefixFreeMachine isPrefixFreeMachine_selfDelimMachine
  refine ⟨c + 1, fun σ ↦ ?_⟩
  have hmem : σ ∈ selfDelimMachine (selfDelim σ) [] := by
    rw [selfDelimMachine_selfDelim]
    exact Part.mem_some σ
  have hle := hc (selfDelim σ) σ hmem
  rw [length_selfDelim] at hle
  omega

/-- Uniform additive constant `c₀` witnessing `prefixComplexity σ ≤ 2 * σ.length + c₀` for all
binary strings `σ : List Bool`. -/
noncomputable def prefixComplexityBoundConst : ℕ :=
  Classical.choose prefixComplexity_le_two_mul_length

/-- Specification of `Computability.prefixComplexityBoundConst`: every binary string `σ` satisfies
`prefixComplexity σ ≤ 2 * σ.length + prefixComplexityBoundConst`. -/
lemma prefixComplexityBoundConst_spec (σ : List Bool) :
    prefixComplexity σ ≤ 2 * σ.length + prefixComplexityBoundConst :=
  Classical.choose_spec prefixComplexity_le_two_mul_length σ

/-- Primitive-recursive nonincreasing stage approximation $K_s(\sigma)$ to prefix-free
Kolmogorov complexity $K(\sigma)$, taking the minimum program length among stages `t < s` at which
`evalPrefixStage univPrefixCode (stageProg t) [] t = some σ` (seeded at the uniform upper bound
`2 * σ.length + prefixComplexityBoundConst`). -/
noncomputable def prefixComplexityStage (s : ℕ) (σ : List Bool) : ℕ :=
  ((List.range s).filterMap fun t ↦
    if evalPrefixStage univPrefixCode (stageProg t) [] t = some σ then
      some (stageProg t).length
    else
      none).foldl min (2 * σ.length + prefixComplexityBoundConst)

/-- Definitional characterization of `Computability.prefixComplexityStage`. -/
lemma prefixComplexityStage_def (s : ℕ) (σ : List Bool) :
    prefixComplexityStage s σ =
      ((List.range s).filterMap fun t ↦
        if evalPrefixStage univPrefixCode (stageProg t) [] t = some σ then
          some (stageProg t).length
        else
          none).foldl min (2 * σ.length + prefixComplexityBoundConst) := rfl

/-- At stage `0`, `prefixComplexityStage 0 σ` equals `2 * σ.length + prefixComplexityBoundConst`. -/
@[simp, grind =] lemma prefixComplexityStage_zero (σ : List Bool) :
    prefixComplexityStage 0 σ = 2 * σ.length + prefixComplexityBoundConst := rfl

/-- `Computability.prefixComplexityStage` is primitive recursive in `(s, σ)`. -/
theorem primrec₂_prefixComplexityStage : Primrec₂ prefixComplexityStage := by
  have hrange : Primrec (fun p : ℕ × List Bool ↦ List.range p.1) :=
    Primrec.list_range.comp Primrec.fst
  have heval : Primrec (fun q : (ℕ × List Bool) × ℕ ↦
      evalPrefixStage univPrefixCode (stageProg q.2) [] q.2) :=
    (primrec_evalPrefixStage_stageProg univPrefixCode).comp
      ((Primrec.const ([] : List Bool)).pair Primrec.snd)
  have hcond : PrimrecPred (fun q : (ℕ × List Bool) × ℕ ↦
      evalPrefixStage univPrefixCode (stageProg q.2) [] q.2 = some q.1.2) :=
    Primrec.eq.comp heval (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst))
  have hlen : Primrec (fun q : (ℕ × List Bool) × ℕ ↦ some (stageProg q.2).length) :=
    Primrec.option_some.comp (Primrec.list_length.comp (primrec_stageProg.comp Primrec.snd))
  have hmap : Primrec₂ (fun (p : ℕ × List Bool) (t : ℕ) ↦
      if evalPrefixStage univPrefixCode (stageProg t) [] t = some p.2 then
        some (stageProg t).length
      else
        none) :=
    (Primrec.ite hcond hlen (Primrec.const none)).to₂
  have hfm : Primrec (fun p : ℕ × List Bool ↦
      (List.range p.1).filterMap fun t ↦
        if evalPrefixStage univPrefixCode (stageProg t) [] t = some p.2 then
          some (stageProg t).length
        else
          none) :=
    Primrec.listFilterMap hrange hmap
  have hinit : Primrec (fun p : ℕ × List Bool ↦ 2 * p.2.length + prefixComplexityBoundConst) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.snd))
      (Primrec.const prefixComplexityBoundConst)
  have hmin : Primrec₂ (fun (_ : ℕ × List Bool) (ab : ℕ × ℕ) ↦ min ab.1 ab.2) :=
    (Primrec.ite
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).of_eq
      (fun _ ↦ rfl) |>.to₂
  exact (Primrec.list_foldl hfm hinit hmin).to₂

/-- `Computability.prefixComplexityStage` is computable in `(s, σ)`. -/
theorem computable₂_prefixComplexityStage : Computable₂ prefixComplexityStage :=
  primrec₂_prefixComplexityStage.to_comp

private lemma foldl_min_le_init (L : List ℕ) (init : ℕ) : L.foldl min init ≤ init := by
  induction L generalizing init with
  | nil => exact le_rfl
  | cons a as ih => exact (ih (min init a)).trans (min_le_left init a)

private lemma foldl_min_le_of_mem {L : List ℕ} {init a : ℕ} (ha : a ∈ L) :
    L.foldl min init ≤ a := by
  induction L generalizing init with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact (foldl_min_le_init bs (min init a)).trans (min_le_right init a)
    · exact ih hmem

private lemma foldl_min_eq_init_or_mem (L : List ℕ) (init : ℕ) :
    L.foldl min init = init ∨ L.foldl min init ∈ L := by
  induction L generalizing init with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    rw [List.foldl_cons]
    rcases ih (min init b) with h | h
    · rw [h]
      rcases min_choice init b with hmin | hmin
      · exact Or.inl hmin
      · rw [hmin]; exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem b h)

/-- For every `σ : List Bool`, `s ↦ prefixComplexityStage s σ` is nonincreasing (`Antitone`). -/
theorem prefixComplexityStage_anti (σ : List Bool) :
    Antitone (fun s ↦ prefixComplexityStage s σ) := by
  refine antitone_nat_of_succ_le fun s ↦ ?_
  rw [prefixComplexityStage_def, prefixComplexityStage_def, List.range_succ,
    List.filterMap_append, List.foldl_append]
  exact foldl_min_le_init _ _

/-- For every stage `s : ℕ` and string `σ : List Bool`,
`prefixComplexity σ ≤ prefixComplexityStage s σ`. -/
theorem prefixComplexity_le_prefixComplexityStage (s : ℕ) (σ : List Bool) :
    prefixComplexity σ ≤ prefixComplexityStage s σ := by
  rw [prefixComplexityStage_def]
  rcases foldl_min_eq_init_or_mem
      ((List.range s).filterMap fun t ↦
        if evalPrefixStage univPrefixCode (stageProg t) [] t = some σ then
          some (stageProg t).length
        else
          none)
      (2 * σ.length + prefixComplexityBoundConst) with h | h
  · rw [h]
    exact prefixComplexityBoundConst_spec σ
  · simp only [List.mem_filterMap, List.mem_range] at h
    obtain ⟨t, _, ht⟩ := h
    split_ifs at ht with hev
    · simp only [Option.some.injEq] at ht
      rw [← ht]
      have hmem : σ ∈ univPrefixMachine (stageProg t) [] := by
        rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff]
        exact ⟨t, Option.mem_def.mpr hev⟩
      exact prefixComplexity_le hmem

/-- For every `σ : List Bool`, `prefixComplexityStage s σ` stabilizes at `prefixComplexity σ` for
all sufficiently large stages `s`. -/
theorem exists_forall_prefixComplexityStage_eq (σ : List Bool) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, prefixComplexityStage s σ = prefixComplexity σ := by
  obtain ⟨p, hplen, hmem⟩ := exists_prog_prefixComplexity σ
  rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff] at hmem
  obtain ⟨s₁, hs₁⟩ := hmem
  have hprog : stageProg s₁ = p := stageProg_eq_of_mem_evalPrefixStage hs₁
  refine ⟨s₁ + 1, fun s hs ↦ Nat.le_antisymm ?_ (prefixComplexity_le_prefixComplexityStage s σ)⟩
  rw [prefixComplexityStage_def]
  refine (foldl_min_le_of_mem ?_).trans_eq hplen
  simp only [List.mem_filterMap, List.mem_range]
  refine ⟨s₁, by omega, ?_⟩
  have hev : evalPrefixStage univPrefixCode (stageProg s₁) [] s₁ = some σ := by
    rw [hprog]; exact Option.mem_def.mp hs₁
  split_ifs
  simp [hprog]

/-- Upper-semicomputability equivalence (`<`): `prefixComplexity σ < k` iff some stage `s`
satisfies `prefixComplexityStage s σ < k`. -/
theorem prefixComplexity_lt_iff_exists_stage {σ : List Bool} {k : ℕ} :
    prefixComplexity σ < k ↔ ∃ s : ℕ, prefixComplexityStage s σ < k := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ (prefixComplexity_le_prefixComplexityStage s σ).trans_lt hs⟩
  obtain ⟨s₀, hs₀⟩ := exists_forall_prefixComplexityStage_eq σ
  exact ⟨s₀, (hs₀ s₀ le_rfl).symm ▸ h⟩

/-- Lower-semicomputability dual (`>`): `k < prefixComplexity σ` iff every stage `s` satisfies
`k < prefixComplexityStage s σ`. -/
theorem lt_prefixComplexity_iff_forall_stage {σ : List Bool} {k : ℕ} :
    k < prefixComplexity σ ↔ ∀ s : ℕ, k < prefixComplexityStage s σ := by
  refine ⟨fun h s ↦ h.trans_le (prefixComplexity_le_prefixComplexityStage s σ), fun h ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := exists_forall_prefixComplexityStage_eq σ
  exact (hs₀ s₀ le_rfl) ▸ h s₀

/-- Upper-semicomputability equivalence (`≤`): `prefixComplexity σ ≤ k` iff some stage `s`
satisfies `prefixComplexityStage s σ ≤ k`. -/
theorem prefixComplexity_le_iff_exists_stage {σ : List Bool} {k : ℕ} :
    prefixComplexity σ ≤ k ↔ ∃ s : ℕ, prefixComplexityStage s σ ≤ k := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ (prefixComplexity_le_prefixComplexityStage s σ).trans hs⟩
  obtain ⟨s₀, hs₀⟩ := exists_forall_prefixComplexityStage_eq σ
  exact ⟨s₀, (hs₀ s₀ le_rfl).symm ▸ h⟩

/-- Lower-semicomputability dual (`≥`): `k ≤ prefixComplexity σ` iff every stage `s` satisfies
`k ≤ prefixComplexityStage s σ`. -/
theorem le_prefixComplexity_iff_forall_stage {σ : List Bool} {k : ℕ} :
    k ≤ prefixComplexity σ ↔ ∀ s : ℕ, k ≤ prefixComplexityStage s σ := by
  refine ⟨fun h s ↦ h.trans (prefixComplexity_le_prefixComplexityStage s σ), fun h ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := exists_forall_prefixComplexityStage_eq σ
  exact (hs₀ s₀ le_rfl) ▸ h s₀

end StageApproximation

section ComplexityDensitySets

/-- Logarithmic upper bound on prefix-free Kolmogorov complexity of unary false strings
`List.replicate n false`: there exists `c : ℕ` such that
`prefixComplexity (List.replicate n false) ≤ 2 * Nat.log2 n + c` for all `n : ℕ`. -/
theorem prefixComplexity_replicate_false_le :
    ∃ c : ℕ, ∀ n : ℕ, prefixComplexity (List.replicate n false) ≤ 2 * Nat.log2 n + c := by
  obtain ⟨c, hc⟩ := prefixComplexityNat_le_two_log
  refine ⟨c, fun n ↦ ?_⟩
  simpa only [← natAsString_def, ← prefixComplexityNat_def] using hc n

private lemma sq_le_two_pow_of_four_le {e : ℕ} (he : 4 ≤ e) : e * e ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hquad : 2 * k + 1 ≤ k * k := by nlinarith
    calc (k + 1) * (k + 1)
        = k * k + (2 * k + 1) := by ring
      _ ≤ k * k + k * k := Nat.add_le_add_left hquad _
      _ = 2 * (k * k) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ']

private lemma exists_forall_mul_log2_add_lt (A B : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, A * Nat.log2 m + B < m := by
  let E := max 4 (max (A + 1) (B + 1))
  refine ⟨2 ^ E, fun m hm ↦ ?_⟩
  have h16 : 16 ≤ 2 ^ E := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (le_max_left 4 _)
  have hm0 : m ≠ 0 := by omega
  have hEm : E ≤ Nat.log2 m := (Nat.le_log2 hm0).mpr hm
  have h4 : 4 ≤ Nat.log2 m := (le_max_left 4 _).trans hEm
  have hA : A + 1 ≤ Nat.log2 m := ((le_max_left _ _).trans (le_max_right 4 _)).trans hEm
  have hB : B + 1 ≤ Nat.log2 m := ((le_max_right _ _).trans (le_max_right 4 _)).trans hEm
  have hsq : Nat.log2 m * Nat.log2 m ≤ 2 ^ Nat.log2 m := sq_le_two_pow_of_four_le h4
  have hlog : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm0
  have hmul : A * Nat.log2 m ≤ (Nat.log2 m - 1) * Nat.log2 m :=
    Nat.mul_le_mul_right _ (by omega)
  have hprod : (Nat.log2 m - 1) * Nat.log2 m + Nat.log2 m = Nat.log2 m * Nat.log2 m := by
    calc (Nat.log2 m - 1) * Nat.log2 m + Nat.log2 m
        = (Nat.log2 m - 1 + 1) * Nat.log2 m := by ring
      _ = Nat.log2 m * Nat.log2 m := by rw [Nat.sub_add_cancel (by omega)]
  have hlt : A * Nat.log2 m + B < Nat.log2 m * Nat.log2 m := by omega
  exact hlt.trans_le (hsq.trans hlog)

/-- The set of binary strings `σ` whose length lies in `N` and whose prefix complexity satisfies
`k * K_s(σ) < |σ|` at some stage `s : ℕ`. -/
noncomputable def lowComplexityStrings (N : Set ℕ) (k : ℕ) : Set (List Bool) :=
  {σ : List Bool | σ.length ∈ N ∧ ∃ s : ℕ, k * prefixComplexityStage s σ < σ.length}

/-- Definitional equality unfolding `Computability.lowComplexityStrings`. -/
lemma lowComplexityStrings_def (N : Set ℕ) (k : ℕ) :
    lowComplexityStrings N k =
      {σ : List Bool | σ.length ∈ N ∧ ∃ s : ℕ, k * prefixComplexityStage s σ < σ.length} := rfl

/-- Membership characterization for `Computability.lowComplexityStrings`. -/
@[simp, grind =] lemma mem_lowComplexityStrings_iff {N : Set ℕ} {k : ℕ} {σ : List Bool} :
    σ ∈ lowComplexityStrings N k ↔
      σ.length ∈ N ∧ ∃ s : ℕ, k * prefixComplexityStage s σ < σ.length := Iff.rfl

/-- For every infinite set `N : Set ℕ` and `k : ℕ`, `lowComplexityStrings N k` is dense. -/
theorem isDenseStrings_lowComplexityStrings {N : Set ℕ} (hN : N.Infinite) (k : ℕ) :
    IsDenseStrings (lowComplexityStrings N k) := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_append_le
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_replicate_false_le
  intro τ
  let C := prefixComplexity τ + c₂ + c₁
  obtain ⟨M, hM⟩ := exists_forall_mul_log2_add_lt (2 * k) (k * C)
  obtain ⟨n, hnN, hngt⟩ := hN.exists_gt (τ.length + max M 1)
  let m := n - τ.length
  have hm_ge : M ≤ m := by omega
  let σ := τ ++ List.replicate m false
  have hlen : σ.length = n := by simp [σ, m]; omega
  have hK : prefixComplexity σ ≤ 2 * Nat.log2 m + C := by
    have h1 : prefixComplexity σ ≤
        prefixComplexity τ + prefixComplexity (List.replicate m false) + c₁ :=
      hc₁ τ (List.replicate m false)
    have h2 : prefixComplexity (List.replicate m false) ≤ 2 * Nat.log2 m + c₂ := hc₂ m
    omega
  have hkC : k * prefixComplexity σ < σ.length := by
    have hm_lt := hM m hm_ge
    have hk_le : k * prefixComplexity σ ≤ 2 * k * Nat.log2 m + k * C := by
      calc k * prefixComplexity σ
          ≤ k * (2 * Nat.log2 m + C) := Nat.mul_le_mul_left k hK
        _ = 2 * k * Nat.log2 m + k * C := by ring
    omega
  obtain ⟨s₀, hs₀⟩ := exists_forall_prefixComplexityStage_eq σ
  refine ⟨σ, ⟨hlen ▸ hnN, s₀, ?_⟩, List.prefix_append τ _⟩
  rwa [hs₀ s₀ le_rfl]

/-- For every computable set `N : Set ℕ` and `k : ℕ`, membership in `lowComplexityStrings N k` is
`Σ⁰_1`. -/
theorem isSigma_one_lowComplexityStrings {N : Set ℕ} (hN : ComputablePred (· ∈ N)) (k : ℕ) :
    IsSigma ∅ 1 (· ∈ lowComplexityStrings N k) := by
  have hN0 : IsSigma ∅ 0 (fun σ : List Bool ↦ σ.length ∈ N) :=
    (isSigma_zero_empty_iff_computablePred.mpr hN).preimage Primrec.list_length.computableIn
  have hN1 : IsSigma ∅ 1 (fun σ : List Bool ↦ σ.length ∈ N) := hN0.one_of_zero
  have hstage : Computable (fun p : List Bool × ℕ ↦
      decide (k * prefixComplexityStage p.2 p.1 < p.1.length)) := by
    have hmul : Computable (fun p : List Bool × ℕ ↦ k * prefixComplexityStage p.2 p.1) :=
      Primrec.nat_mul.to_comp.comp (Computable.const k)
        (computable₂_prefixComplexityStage.comp Computable.snd Computable.fst)
    exact Primrec.nat_lt.decide.to_comp.comp hmul (Primrec.list_length.to_comp.comp Computable.fst)
  have hex1 : IsSigma ∅ 1 (fun σ : List Bool ↦ ∃ s : ℕ, k * prefixComplexityStage s σ < σ.length) :=
    isSigma_one_iff.mpr ⟨_, hstage.computableIn, fun σ ↦ by simp⟩
  exact (hN1.and hex1).of_eq fun _ ↦ mem_lowComplexityStrings_iff.symm

/-- The set of binary strings `σ` whose length lies in `N` and whose stage complexities satisfy
`(k - 1) * |σ| < k * K_s(σ)` at every stage `s : ℕ`. -/
noncomputable def highComplexityStrings (N : Set ℕ) (k : ℕ) : Set (List Bool) :=
  {σ : List Bool | σ.length ∈ N ∧ ∀ s : ℕ, (k - 1) * σ.length < k * prefixComplexityStage s σ}

/-- Definitional equality unfolding `Computability.highComplexityStrings`. -/
lemma highComplexityStrings_def (N : Set ℕ) (k : ℕ) :
    highComplexityStrings N k =
      {σ : List Bool |
        σ.length ∈ N ∧ ∀ s : ℕ, (k - 1) * σ.length < k * prefixComplexityStage s σ} := rfl

/-- Membership characterization for `Computability.highComplexityStrings`. -/
@[simp, grind =] lemma mem_highComplexityStrings_iff {N : Set ℕ} {k : ℕ} {σ : List Bool} :
    σ ∈ highComplexityStrings N k ↔
      σ.length ∈ N ∧ ∀ s : ℕ, (k - 1) * σ.length < k * prefixComplexityStage s σ := Iff.rfl

/-- For every infinite set `N : Set ℕ` and `k ≥ 1`, `highComplexityStrings N k` is dense. -/
theorem isDenseStrings_highComplexityStrings {N : Set ℕ} (hN : N.Infinite) {k : ℕ}
    (hk : 1 ≤ k) : IsDenseStrings (highComplexityStrings N k) := by
  obtain ⟨R, hR⟩ := exists_isMartinLofRandom
  intro τ
  let Y : ℕ → Bool := PiNat.prependWord τ R
  have hY_shift : (fun n ↦ Y (n + τ.length)) = R := by
    ext n
    simpa [Y, Nat.add_comm] using PiNat.prependWord_apply_length_add τ R n
  have hY_ML : IsMartinLofRandom Y :=
    (isMartinLofRandom_shift_add_iff τ.length (X := Y)).mp (hY_shift ▸ hR)
  obtain ⟨c, hc⟩ := isPrefixComplexRandom_iff.mp hY_ML.isPrefixComplexRandom
  obtain ⟨n, hnN, hngt⟩ := hN.exists_gt (max τ.length (k * c))
  have hτn : τ.length ≤ n := (le_max_left _ _).trans hngt.le
  have hkcn : k * c < n := (le_max_right _ _).trans_lt hngt
  let σ := prefixWord Y n
  have hpref : τ <+: σ :=
    (mem_wordCylinder_iff_isPrefix hτn).mp (PiNat.prependWord_mem_wordCylinder τ R)
  have hkn : k * n = (k - 1) * n + n := by
    calc k * n = ((k - 1) + 1) * n := by rw [Nat.sub_add_cancel hk]
      _ = (k - 1) * n + n := by ring
  have hK : (k - 1) * n < k * prefixComplexity σ := by
    have hcn : n ≤ prefixComplexity σ + c := hc n
    have hmul : k * n ≤ k * prefixComplexity σ + k * c := by
      calc k * n ≤ k * (prefixComplexity σ + c) := Nat.mul_le_mul_left k hcn
        _ = k * prefixComplexity σ + k * c := by ring
    omega
  refine ⟨σ, ⟨by simpa [σ] using hnN, fun s ↦ ?_⟩, hpref⟩
  have hstage := Nat.mul_le_mul_left k (prefixComplexity_le_prefixComplexityStage s σ)
  have hlen : σ.length = n := length_prefixWord Y n
  rw [hlen]
  omega

/-- For every computable set `N : Set ℕ` and `k : ℕ`, membership in `highComplexityStrings N k` is
`Π⁰_1`. -/
theorem isPi_one_highComplexityStrings {N : Set ℕ} (hN : ComputablePred (· ∈ N)) (k : ℕ) :
    IsPi ∅ 1 (· ∈ highComplexityStrings N k) := by
  have hN0 : IsSigma ∅ 0 (fun σ : List Bool ↦ σ.length ∈ N) :=
    (isSigma_zero_empty_iff_computablePred.mpr hN).preimage Primrec.list_length.computableIn
  have hN_pi1 : IsPi ∅ 1 (fun σ : List Bool ↦ σ.length ∈ N) := (isPi_zero_iff.mpr hN0).succ
  have hstage : Computable (fun p : List Bool × ℕ ↦
      decide ((k - 1) * p.1.length < k * prefixComplexityStage p.2 p.1)) := by
    have hlhs : Computable (fun p : List Bool × ℕ ↦ (k - 1) * p.1.length) :=
      Primrec.nat_mul.to_comp.comp (Computable.const (k - 1))
        (Primrec.list_length.to_comp.comp Computable.fst)
    have hrhs : Computable (fun p : List Bool × ℕ ↦ k * prefixComplexityStage p.2 p.1) :=
      Primrec.nat_mul.to_comp.comp (Computable.const k)
        (computable₂_prefixComplexityStage.comp Computable.snd Computable.fst)
    exact Primrec.nat_lt.decide.to_comp.comp hlhs hrhs
  have hq0 : IsSigma ∅ 0 (fun p : List Bool × ℕ ↦
      (k - 1) * p.1.length < k * prefixComplexityStage p.2 p.1) :=
    isSigma_zero_iff.mpr ⟨_, hstage.computableIn, fun _ ↦ by simp⟩
  have hall_pi1 : IsPi ∅ 1 (fun σ : List Bool ↦
      ∀ s : ℕ, (k - 1) * σ.length < k * prefixComplexityStage s σ) :=
    isPi_succ_iff.mpr ⟨_, hq0, fun _ ↦ Iff.rfl⟩
  exact (hN_pi1.and hall_pi1).of_eq fun _ ↦ mem_highComplexityStrings_iff.symm

/-- For every computable set `N : Set ℕ` and `k : ℕ`, membership in `highComplexityStrings N k` is
`Σ⁰_2`. -/
theorem isSigma_two_highComplexityStrings {N : Set ℕ} (hN : ComputablePred (· ∈ N)) (k : ℕ) :
    IsSigma ∅ 2 (· ∈ highComplexityStrings N k) :=
  (isPi_one_highComplexityStrings hN k).sigma_succ

/-- For every weakly `2`-generic sequence `A : ℕ → Bool`, every infinite computable set `N : Set ℕ`,
and every `k ≥ 1`, there exists `n ∈ N` with `0 < n` and
`(prefixComplexity (prefixWord A n) : ℝ) / (n : ℝ) < 1 / (k : ℝ)`. -/
theorem exists_mem_prefixComplexity_div_lt_inv_of_isWeaklyGeneric {A : ℕ → Bool}
    (hA : IsWeaklyGeneric 2 A) {N : Set ℕ} (hN_inf : N.Infinite)
    (hN_comp : ComputablePred (· ∈ N)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n ∈ N, 0 < n ∧ (prefixComplexity (prefixWord A n) : ℝ) / (n : ℝ) < 1 / (k : ℝ) := by
  have hS_sigma2 : IsSigma ∅ 2 (· ∈ lowComplexityStrings N k) :=
    (isSigma_one_lowComplexityStrings hN_comp k).succ
  obtain ⟨n, hnN, s, hs⟩ :=
    meetsStrings_iff_exists_prefixWord.mp
      (hA (lowComplexityStrings N k) (isDenseStrings_lowComplexityStrings hN_inf k) hS_sigma2)
  rw [length_prefixWord] at hnN hs
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have hK : k * prefixComplexity (prefixWord A n) < n :=
    (Nat.mul_le_mul_left k
      (prefixComplexity_le_prefixComplexityStage s (prefixWord A n))).trans_lt hs
  refine ⟨n, hnN, hn_pos, ?_⟩
  have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hK_real : (k : ℝ) * (prefixComplexity (prefixWord A n) : ℝ) < (n : ℝ) := by
    exact_mod_cast hK
  rw [div_lt_div_iff₀ hn_real hk_real]
  linarith

/-- For every weakly `2`-generic sequence `A : ℕ → Bool`, every infinite computable set `N : Set ℕ`,
and every `k ≥ 1`, there exists `n ∈ N` with `0 < n` and
`1 - 1 / (k : ℝ) < (prefixComplexity (prefixWord A n) : ℝ) / (n : ℝ)`. -/
theorem exists_mem_one_sub_inv_lt_prefixComplexity_div_of_isWeaklyGeneric {A : ℕ → Bool}
    (hA : IsWeaklyGeneric 2 A) {N : Set ℕ} (hN_inf : N.Infinite)
    (hN_comp : ComputablePred (· ∈ N)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n ∈ N, 0 < n ∧ 1 - 1 / (k : ℝ) < (prefixComplexity (prefixWord A n) : ℝ) / (n : ℝ) := by
  let N' : Set ℕ := N \ {0}
  have hN'_inf : N'.Infinite := hN_inf.sdiff (Set.finite_singleton 0)
  have hN'_comp : ComputablePred (· ∈ N') := by
    have hne0 : ComputablePred (fun m : ℕ ↦ m ≠ 0) :=
      Computable.computablePred <|
        (Primrec.not.to_comp.comp
          (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0))).of_eq
          fun m ↦ by simp
    exact (hN_comp.and hne0).of_eq fun m ↦ by simp [N']
  obtain ⟨n, hnN', hs⟩ :=
    meetsStrings_iff_exists_prefixWord.mp
      (hA (highComplexityStrings N' k)
        (isDenseStrings_highComplexityStrings hN'_inf hk)
        (isSigma_two_highComplexityStrings hN'_comp k))
  rw [length_prefixWord] at hnN' hs
  obtain ⟨hnN, hn0⟩ := hnN'
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (Set.notMem_singleton_iff.mp hn0)
  obtain ⟨s₀, hs₀⟩ := exists_forall_prefixComplexityStage_eq (prefixWord A n)
  have hK : (k - 1) * n < k * prefixComplexity (prefixWord A n) := by
    simpa [hs₀ s₀ le_rfl] using hs s₀
  refine ⟨n, hnN, hn_pos, ?_⟩
  have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hK_real : ((k : ℝ) - 1) * (n : ℝ) < (k : ℝ) * (prefixComplexity (prefixWord A n) : ℝ) := by
    rw [← hk_sub]
    exact_mod_cast hK
  have hdiv : ((k : ℝ) - 1) / (k : ℝ) < (prefixComplexity (prefixWord A n) : ℝ) / (n : ℝ) := by
    rw [div_lt_div_iff₀ hk_real hn_real]
    linarith
  have heq : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
    field_simp [hk_real.ne']
  exact heq ▸ hdiv

end ComplexityDensitySets

end Computability
