module

public import PaperLib.Computability.KolmogorovComplexity.Symmetry
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Rat.Denumerable

import PaperLib.Computability.AlgorithmicRandomness.KraftChaitin
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.RE

/-!
# Canonical Minimal Programs and Levin's Coding Theorem

This module formalizes canonical minimal-length prefix-free programs, Chaitin's conditional
prefix-free complexity `Computability.chaitinComplexityCond`, the universal a priori semimeasure
`Computability.univPriorProb`, and Levin's coding theorem for lower semicomputable semimeasures:

- Canonical minimal-length prefix-free program `Computability.canonMinPrefixProg` ($x^*$),
  bidirectional partial-recursive maps `Computability.progToPairWithLen` and
  `Computability.pairToMinProg` between $x^*$ and $\langle x, 0^{K(x)} \rangle_{\mathrm{sd}}$,
  right-composition monotonicity (`Computability.prefixComplexityCond_comp_right_partrec`), and
  Chaitin's conditional complexity `Computability.chaitinComplexityCond` ($K(y \mid x^*)$).
- Universal a priori semimeasure `Computability.univPriorProb` ($Q(x)$), with
  `Computability.tsum_univPriorProb_le_one` and
  `Computability.two_inv_pow_prefixComplexity_le_univPriorProb`.
- **Levin's Coding Theorem** (`Computability.exists_prefixComplexity_le_of_computable_approx`,
  `Computability.exists_lsc_semimeasure_le_two_pow_prefixComplexity`), specialized to
  `Computability.univPriorProb` (`Computability.abs_prefixComplexity_add_logb_univPriorProb_le`)
  and to the pair marginal (`Computability.exists_tsum_univPriorProb_pairStrings_le`).

## Main declarations

- `Computability.canonMinPrefixProg`, `Computability.progToPairWithLen`,
  `Computability.pairToMinProg`, `Computability.prefixComplexityCond_comp_right_partrec`,
  `Computability.chaitinComplexityCond`: canonical minimal prefix-free programs and Chaitin's
  conditional complexity.
- `Computability.univPriorProb`, `Computability.tsum_univPriorProb_le_one`,
  `Computability.two_inv_pow_prefixComplexity_le_univPriorProb`: universal a priori semimeasure.
- `Computability.exists_prefixComplexity_le_of_computable_approx`,
  `Computability.exists_prefixComplexity_le_of_lsc_semimeasure`,
  `Computability.exists_lsc_semimeasure_le_two_pow_prefixComplexity`,
  `Computability.stageHits`, `Computability.firstStageHits`, `Computability.stageProgApprox`,
  `Computability.univPriorApprox`, `Computability.abs_prefixComplexity_add_logb_univPriorProb_le`,
  `Computability.univPriorPairApprox`, `Computability.exists_tsum_univPriorProb_pairStrings_le`:
  Levin's coding theorem and applications.

## References

* Leon Lang, Pierre Baudot, Rick Quax, Patrick Forré, *Information Decomposition Diagrams
  Applied beyond Shannon Entropy: A Generalization of Hu's Theorem*, arXiv:2202.09393 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open Encodable Denumerable Computable InformationTheory
open scoped ENNReal KolmogorovComplexity

section CanonicalMinPrograms

/-- For every binary word `x`, there exists a stage `s : ℕ` at which `stageProg s` has length
`prefixComplexity x` and `evalPrefixStage univPrefixCode (stageProg s) [] s = some x`. -/
lemma exists_stage_prefixComplexity (x : List Bool) :
    ∃ s : ℕ, (stageProg s).length = prefixComplexity x ∧
      evalPrefixStage univPrefixCode (stageProg s) [] s = some x := by
  obtain ⟨p, hlen, hp⟩ := exists_prog_prefixComplexity x
  rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff] at hp
  obtain ⟨s, hs⟩ := hp
  have hsp : stageProg s = p := stageProg_eq_of_mem_evalPrefixStage hs
  exact ⟨s, hsp ▸ hlen, hsp ▸ hs⟩

/-- Canonical minimal-length prefix-free program $x^*$ producing `x` on
`Computability.univPrefixMachine · []`, chosen via the least stage index `s` in
`Computability.evalPrefixStage Computability.univPrefixCode` whose candidate program has length
`prefixComplexity x` and outputs `x`. -/
noncomputable def canonMinPrefixProg (x : List Bool) : List Bool :=
  stageProg (@Nat.find (fun s ↦ (stageProg s).length = prefixComplexity x ∧
      evalPrefixStage univPrefixCode (stageProg s) [] s = some x)
    (Classical.decPred _) (exists_stage_prefixComplexity x))

/-- Definitional characterization of `Computability.canonMinPrefixProg`. -/
lemma canonMinPrefixProg_def (x : List Bool) :
    canonMinPrefixProg x =
      stageProg (@Nat.find (fun s ↦ (stageProg s).length = prefixComplexity x ∧
          evalPrefixStage univPrefixCode (stageProg s) [] s = some x)
        (Classical.decPred _) (exists_stage_prefixComplexity x)) := rfl

/-- The canonical minimal program `Computability.canonMinPrefixProg x` has length
`Computability.prefixComplexity x`. -/
@[simp, grind =]
lemma length_canonMinPrefixProg (x : List Bool) :
    (canonMinPrefixProg x).length = prefixComplexity x :=
  (@Nat.find_spec (fun s ↦ (stageProg s).length = prefixComplexity x ∧
      evalPrefixStage univPrefixCode (stageProg s) [] s = some x)
    (Classical.decPred _) (exists_stage_prefixComplexity x)).1

/-- `Computability.univPrefixMachine` outputs `x` on `Computability.canonMinPrefixProg x` with
empty auxiliary input `[]`. -/
theorem mem_univPrefixMachine_canonMinPrefixProg (x : List Bool) :
    x ∈ univPrefixMachine (canonMinPrefixProg x) [] := by
  have hspec := @Nat.find_spec (fun s ↦ (stageProg s).length = prefixComplexity x ∧
      evalPrefixStage univPrefixCode (stageProg s) [] s = some x)
    (Classical.decPred _) (exists_stage_prefixComplexity x)
  rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff]
  exact ⟨_, hspec.2⟩

/-- Characterization of `Computability.canonMinPrefixProg x` as the candidate program at the least
halting stage of `Computability.evalPrefixStage Computability.univPrefixCode` of length
`prefixComplexity x` outputting `x`. -/
theorem canonMinPrefixProg_eq_of_mem_stage {x : List Bool} {s : ℕ}
    (hlen : (stageProg s).length = prefixComplexity x)
    (hs : evalPrefixStage univPrefixCode (stageProg s) [] s = some x)
    (hmin : ∀ t < s, (stageProg t).length = prefixComplexity x →
      evalPrefixStage univPrefixCode (stageProg t) [] t ≠ some x) :
    canonMinPrefixProg x = stageProg s := by
  have hfind : @Nat.find (fun t ↦ (stageProg t).length = prefixComplexity x ∧
      evalPrefixStage univPrefixCode (stageProg t) [] t = some x)
      (Classical.decPred _) (exists_stage_prefixComplexity x) = s := by
    refine le_antisymm
      (@Nat.find_min' _ (Classical.decPred _) (exists_stage_prefixComplexity x) s ⟨hlen, hs⟩)
      (not_lt.mp fun hlt ↦ ?_)
    have hsp := @Nat.find_spec (fun t ↦ (stageProg t).length = prefixComplexity x ∧
        evalPrefixStage univPrefixCode (stageProg t) [] t = some x)
      (Classical.decPred _) (exists_stage_prefixComplexity x)
    exact hmin _ hlt hsp.1 hsp.2
  rw [canonMinPrefixProg_def, hfind]

/-- The canonical minimal-program map `Computability.canonMinPrefixProg` is injective. -/
theorem canonMinPrefixProg_injective : Function.Injective canonMinPrefixProg := by
  intro x₁ x₂ h
  have h₁ := mem_univPrefixMachine_canonMinPrefixProg x₁
  have h₂ := mem_univPrefixMachine_canonMinPrefixProg x₂
  rw [h] at h₁
  exact Part.mem_unique h₁ h₂

/-- Partial recursive conversion sending a prefix-free program `p` halting on `[]` with output `x`
to the self-delimiting pair `Computability.pairStrings x (natAsString p.length)`. -/
noncomputable def progToPairWithLen (p : List Bool) : Part (List Bool) :=
  (evalPrefixCode univPrefixCode p []).map fun x ↦ pairStrings x (natAsString p.length)

/-- Definitional characterization of `Computability.progToPairWithLen`. -/
lemma progToPairWithLen_def (p : List Bool) :
    progToPairWithLen p =
      (evalPrefixCode univPrefixCode p []).map fun x ↦ pairStrings x (natAsString p.length) :=
  rfl

/-- `Computability.progToPairWithLen` is partial recursive. -/
theorem partrec_progToPairWithLen : Partrec progToPairWithLen := by
  have hev : Partrec (fun p : List Bool ↦ evalPrefixCode univPrefixCode p []) :=
    partrec_evalPrefixCode.comp
      ((Computable.const univPrefixCode).pair (Computable.id.pair (Computable.const [])))
  have hmap : Computable₂ (fun (p x : List Bool) ↦ pairStrings x (natAsString p.length)) :=
    (primrec_pairStrings.comp (Primrec.snd.pair
      (primrec_natAsString.comp (Primrec.list_length.comp Primrec.fst)))).to_comp.to₂
  exact hev.map hmap

/-- Evaluating `Computability.progToPairWithLen` on `Computability.canonMinPrefixProg x` outputs
`pairStrings x (natAsString (prefixComplexity x))`. -/
theorem mem_progToPairWithLen_canonMinPrefixProg (x : List Bool) :
    pairStrings x (natAsString (prefixComplexity x)) ∈
      progToPairWithLen (canonMinPrefixProg x) := by
  rw [progToPairWithLen_def, Part.mem_map_iff]
  refine ⟨x, ?_, by rw [length_canonMinPrefixProg]⟩
  rw [evalPrefixCode_univPrefixCode]
  exact mem_univPrefixMachine_canonMinPrefixProg x

/-- Partial recursive conversion inverting `Computability.progToPairWithLen` on
`pairStrings x (natAsString (prefixComplexity x))`: parses `u` via `Computability.unpairStrings`
into `(x, kStr)` and searches for the least halting stage `s` of length `kStr.length` outputting
`x` on `Computability.univPrefixCode`. -/
noncomputable def pairToMinProg (u : List Bool) : Part (List Bool) :=
  Nat.rfindOpt fun s ↦
    (unpairStrings u).bind fun xk ↦
      if (stageProg s).length = xk.2.length ∧
          evalPrefixStage univPrefixCode (stageProg s) [] s = some xk.1 then
        some (stageProg s)
      else none

/-- Definitional characterization of `Computability.pairToMinProg`. -/
lemma pairToMinProg_def (u : List Bool) :
    pairToMinProg u =
      Nat.rfindOpt fun s ↦
        (unpairStrings u).bind fun xk ↦
          if (stageProg s).length = xk.2.length ∧
              evalPrefixStage univPrefixCode (stageProg s) [] s = some xk.1 then
            some (stageProg s)
          else none := rfl

/-- `Computability.pairToMinProg` is partial recursive. -/
theorem partrec_pairToMinProg : Partrec pairToMinProg := by
  have hs := Primrec.snd (α := List Bool) (β := ℕ) |>.comp
    (Primrec.fst (α := List Bool × ℕ) (β := List Bool × List Bool))
  have hlen := Primrec.list_length.comp (primrec_stageProg.comp hs)
  have hev := (primrec_evalPrefixStage_stageProg univPrefixCode).comp
    ((Primrec.const ([] : List Bool)).pair hs)
  have hcond := (Primrec.eq.comp hlen
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).and
    (Primrec.eq.comp hev (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)))
  have hbr := (Primrec.ite hcond
    (Primrec.option_some.comp (primrec_stageProg.comp hs))
    (Primrec.const (none : Option (List Bool)))).to₂
  have hst := (Primrec.option_bind
    (primrec_unpairStrings.comp (Primrec.fst (α := List Bool) (β := ℕ))) hbr).to₂
  exact (Partrec.rfindOpt hst.to_comp).of_eq fun _ ↦ rfl

/-- Evaluating `Computability.pairToMinProg` on `pairStrings x (natAsString (prefixComplexity x))`
outputs `Computability.canonMinPrefixProg x`. -/
theorem mem_pairToMinProg_pairStrings (x : List Bool) :
    canonMinPrefixProg x ∈ pairToMinProg (pairStrings x (natAsString (prefixComplexity x))) := by
  classical
  let Q (s : ℕ) : Prop := (stageProg s).length = prefixComplexity x ∧
    evalPrefixStage univPrefixCode (stageProg s) [] s = some x
  let s₀ := @Nat.find Q (Classical.decPred _) (exists_stage_prefixComplexity x)
  have hs₀ : Q s₀ := @Nat.find_spec Q (Classical.decPred _) (exists_stage_prefixComplexity x)
  have hmin : ∀ m < s₀, ¬ Q m :=
    fun m hm ↦ @Nat.find_min Q (Classical.decPred _) (exists_stage_prefixComplexity x) m hm
  have hstage : ∀ s : ℕ,
      ((unpairStrings (pairStrings x (natAsString (prefixComplexity x)))).bind fun xk ↦
        if (stageProg s).length = xk.2.length ∧
            evalPrefixStage univPrefixCode (stageProg s) [] s = some xk.1 then
          some (stageProg s) else none) =
      if Q s then some (stageProg s) else none := fun s ↦ by
    simp only [unpairStrings_pairStrings, Option.bind_some, length_natAsString, Q]
  rw [pairToMinProg_def]
  simp_rw [hstage]
  rw [Nat.rfindOpt, Part.mem_bind_iff]
  refine ⟨s₀, Nat.mem_rfind.mpr ⟨?_, fun {m} hm ↦ ?_⟩, ?_⟩
  · simp [hs₀]
  · simp [hmin m hm]
  · simp only [Part.mem_ofOption, Option.mem_def, hs₀, ↓reduceIte, canonMinPrefixProg_def, s₀]

/-- Right-composition monotonicity of conditional prefix-free Kolmogorov complexity under any
partial recursive map `f : List Bool →. List Bool`: if `y ∈ f z`, then
`K(w ∣ z) ≤ K(w ∣ y) + c` for a uniform constant `c : ℕ`. -/
theorem prefixComplexityCond_comp_right_partrec {f : List Bool →. List Bool} (hf : Partrec f) :
    ∃ c : ℕ, ∀ w y z : List Bool, y ∈ f z →
      prefixComplexityCond w z ≤ prefixComplexityCond w y + c := by
  let M (p z : List Bool) : Part (List Bool) := (f z).bind fun y ↦ univPrefixMachine p y
  have hplain : IsPlainMachine M := isPlainMachine_iff.mpr (Partrec.bind (hf.comp Computable.snd)
    (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
      (Computable.fst.comp Computable.fst) Computable.snd).to₂)
  have hpf : IsPrefixFreeMachine M := by
    refine isPrefixFreeMachine_iff.mpr ⟨hplain, fun z p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
    rcases Part.dom_iff_mem.mp hp₁ with ⟨w₁, hw₁⟩
    rcases Part.dom_iff_mem.mp hp₂ with ⟨w₂, hw₂⟩
    rw [Part.mem_bind_iff] at hw₁ hw₂
    rcases hw₁ with ⟨y₁, hy₁, hw₁⟩; rcases hw₂ with ⟨y₂, hy₂, hw₂⟩
    obtain rfl : y₁ = y₂ := Part.mem_unique hy₁ hy₂
    exact isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom y₁ p₁ hw₁.fst p₂ hw₂.fst hpref
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hpf
  refine ⟨c, fun w y z hyz ↦ ?_⟩
  obtain ⟨p, hlen, hp⟩ := exists_prog_prefixComplexityCond w y
  exact (hc p w z (Part.mem_bind_iff.mpr ⟨y, hyz, hp⟩)).trans (by omega)

/-- Chaitin's conditional prefix-free Kolmogorov complexity $K(y \mid x^*) :=
K(y \mid \mathrm{canon}(x))$ conditioned on the canonical minimal program
`Computability.canonMinPrefixProg x`. -/
noncomputable def chaitinComplexityCond (y x : List Bool) : ℕ :=
  prefixComplexityCond y (canonMinPrefixProg x)

/-- Definitional characterization of `Computability.chaitinComplexityCond`. -/
lemma chaitinComplexityCond_def (y x : List Bool) :
    chaitinComplexityCond y x = prefixComplexityCond y (canonMinPrefixProg x) := rfl

/-- Chaitin conditional complexity $K(y \mid x^*)$ is bounded above by
$K(y \mid \langle x, 0^{K(x)} \rangle_{\mathrm{sd}})$ up to a uniform additive constant. -/
theorem chaitinComplexityCond_le_prefixComplexityCond_pair :
    ∃ c : ℕ, ∀ y x : List Bool,
      chaitinComplexityCond y x ≤
        prefixComplexityCond y (pairStrings x (natAsString (prefixComplexity x))) + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_comp_right_partrec partrec_progToPairWithLen
  exact ⟨c, fun y x ↦ hc y _ (canonMinPrefixProg x) (mem_progToPairWithLen_canonMinPrefixProg x)⟩

/-- Conditional complexity $K(y \mid \langle x, 0^{K(x)} \rangle_{\mathrm{sd}})$ is bounded above by
Chaitin conditional complexity $K(y \mid x^*)$ up to a uniform additive constant. -/
theorem prefixComplexityCond_pair_le_chaitinComplexityCond :
    ∃ c : ℕ, ∀ y x : List Bool,
      prefixComplexityCond y (pairStrings x (natAsString (prefixComplexity x))) ≤
        chaitinComplexityCond y x + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_comp_right_partrec partrec_pairToMinProg
  exact ⟨c, fun y x ↦ hc y (canonMinPrefixProg x) _ (mem_pairToMinProg_pairStrings x)⟩

/-- Chaitin conditional complexity $K(y \mid x^*)$ and
$K(y \mid \langle x, 0^{K(x)} \rangle_{\mathrm{sd}})$ are asymptotically equal up to a uniform
additive constant (`=⁺`) on `List Bool × List Bool`. -/
theorem asymptoticEq_chaitinComplexityCond_prefixComplexityCond_pair :
    (fun yx : List Bool × List Bool ↦ chaitinComplexityCond yx.1 yx.2) =⁺
      (fun yx : List Bool × List Bool ↦
        prefixComplexityCond yx.1 (pairStrings yx.2 (natAsString (prefixComplexity yx.2)))) := by
  obtain ⟨c₁, hc₁⟩ := chaitinComplexityCond_le_prefixComplexityCond_pair
  obtain ⟨c₂, hc₂⟩ := prefixComplexityCond_pair_le_chaitinComplexityCond
  exact asymptoticEq_iff.mpr
    ⟨asymptoticLe_iff.mpr ⟨c₁, fun ⟨y, x⟩ ↦ hc₁ y x⟩,
      asymptoticLe_iff.mpr ⟨c₂, fun ⟨y, x⟩ ↦ hc₂ y x⟩⟩

/-- Chaitin conditional complexity $K(y \mid x^*)$ is bounded above by unconditional prefix-free
complexity $K(y)$ up to a uniform additive constant. -/
theorem chaitinComplexityCond_le_prefixComplexity :
    ∃ c : ℕ, ∀ y x : List Bool, chaitinComplexityCond y x ≤ prefixComplexity y + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_prefixComplexity
  exact ⟨c, fun y x ↦ hc y (canonMinPrefixProg x)⟩

end CanonicalMinPrograms

section UnivPriorProb

/-- Universal a priori discrete semimeasure $Q(x) := \sum_{p} [U_K(p, \varepsilon) = x]\,2^{-|p|}$
over binary words `x : List Bool` in `ℝ≥0∞`. -/
noncomputable def univPriorProb (x : List Bool) : ℝ≥0∞ :=
  ∑' p : List Bool,
    @ite ℝ≥0∞ (x ∈ univPrefixMachine p []) (Classical.propDecidable _)
      ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0

/-- Definitional characterization of `Computability.univPriorProb`. -/
lemma univPriorProb_def (x : List Bool) :
    univPriorProb x =
      ∑' p : List Bool,
        @ite ℝ≥0∞ (x ∈ univPrefixMachine p []) (Classical.propDecidable _)
          ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0 := rfl

/-- Subtype-sum characterization of `Computability.univPriorProb x`. -/
lemma univPriorProb_eq_tsum_subtype (x : List Bool) :
    univPriorProb x =
      ∑' p : {p : List Bool | x ∈ univPrefixMachine p []}, (2 : ℝ≥0∞)⁻¹ ^ p.val.length := by
  classical
  have hcongr : (∑' p : List Bool,
      @ite ℝ≥0∞ (x ∈ univPrefixMachine p []) (Classical.propDecidable _)
        ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0) =
      ∑' p : List Bool, Set.indicator {p : List Bool | x ∈ univPrefixMachine p []}
        (fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length) p :=
    tsum_congr fun p ↦ by simp [Set.indicator_apply]
  rw [univPriorProb_def, hcongr,
    ← tsum_subtype {p : List Bool | x ∈ univPrefixMachine p []} (fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length)]

/-- Total mass of the universal a priori semimeasure: `∑' x, univPriorProb x ≤ 1`. -/
theorem tsum_univPriorProb_le_one : (∑' x : List Bool, univPriorProb x) ≤ 1 := by
  classical
  have hswap : (∑' x : List Bool, univPriorProb x) =
      ∑' p : List Bool, ∑' x : List Bool,
        @ite ℝ≥0∞ (x ∈ univPrefixMachine p []) (Classical.propDecidable _)
          ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0 := by simp_rw [univPriorProb_def]; exact tsum_comm
  have hinner : ∀ p : List Bool,
      (∑' x : List Bool, @ite ℝ≥0∞ (x ∈ univPrefixMachine p []) (Classical.propDecidable _)
          ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0) =
      Set.indicator {q : List Bool | (univPrefixMachine q []).Dom}
        (fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length) p := fun p ↦ by
    by_cases hdom : (univPrefixMachine p []).Dom
    · let x₀ := (univPrefixMachine p []).get hdom
      rw [Set.indicator_of_mem hdom, tsum_eq_single x₀ fun x hx ↦
        ite_eq_right_iff.mpr fun hm ↦ (hx (Part.mem_unique hm (Part.get_mem hdom))).elim]
      exact ite_eq_left_iff.mpr fun h ↦ (h (Part.get_mem hdom)).elim
    · rw [Set.indicator_of_notMem hdom, tsum_eq_zero_iff]
      exact fun x ↦ ite_eq_right_iff.mpr fun hm ↦ (hdom hm.fst).elim
  rw [hswap, tsum_congr hinner,
    ← tsum_subtype {q : List Bool | (univPrefixMachine q []).Dom} (fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length)]
  exact (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom
    []).tsum_ennreal_two_inv_pow_length_le_one

/-- Lower bound relating `Computability.prefixComplexity` to `Computability.univPriorProb`:
`(2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x ≤ univPriorProb x`. -/
theorem two_inv_pow_prefixComplexity_le_univPriorProb (x : List Bool) :
    (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x ≤ univPriorProb x := by
  classical
  rw [univPriorProb_def]
  have hle := le_tsum (fun p : List Bool ↦
    @ite ℝ≥0∞ (x ∈ univPrefixMachine p []) (Classical.propDecidable _)
      ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0) (canonMinPrefixProg x)
  rwa [ite_eq_left_iff.mpr fun h ↦ (h (mem_univPrefixMachine_canonMinPrefixProg x)).elim,
    length_canonMinPrefixProg] at hle

/-- Every binary word `x : List Bool` has strictly positive universal a priori probability
`0 < univPriorProb x`. -/
theorem univPriorProb_pos (x : List Bool) : 0 < univPriorProb x :=
  lt_of_lt_of_le (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _)
    (two_inv_pow_prefixComplexity_le_univPriorProb x)

/-- Every binary word `x : List Bool` has universal a priori probability at most `1`. -/
theorem univPriorProb_le_one (x : List Bool) : univPriorProb x ≤ 1 :=
  (le_tsum univPriorProb x).trans tsum_univPriorProb_le_one

/-- Every binary word `x : List Bool` has finite universal a priori probability
`univPriorProb x ≠ ⊤`. -/
theorem univPriorProb_ne_top (x : List Bool) : univPriorProb x ≠ ⊤ :=
  ne_of_lt ((univPriorProb_le_one x).trans_lt ENNReal.one_lt_top)

end UnivPriorProb

section LevinCoding

private lemma tsum_two_inv_pow_add_succ (d₀ : ℕ) :
    (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (d₀ + 1 + k)) = (2 : ℝ≥0∞)⁻¹ ^ d₀ := by
  have h2 : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k) = 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
      ENNReal.sub_eq_of_eq_add (by norm_num) (by rw [ENNReal.inv_two_add_inv_two])
    rw [hsub, inv_inv]
  have hterm : (fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (d₀ + 1 + k)) =
      fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ (d₀ + 1) * (2 : ℝ≥0∞)⁻¹ ^ k := funext fun k ↦ pow_add _ _ _
  rw [hterm, ENNReal.tsum_mul_left, h2, pow_succ, mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

private lemma ennreal_ofReal_rat_two_inv_pow (d : ℕ) :
    ENNReal.ofReal (((2 : ℚ)⁻¹ ^ d : ℚ) : ℝ) = (2 : ℝ≥0∞)⁻¹ ^ d := by
  push_cast
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]

/-- **Levin's Coding Theorem (Dyadic-Approximation Form)**: if `mApprox : ℕ → List Bool → ℚ` is
computable and every rational value `mApprox t x` satisfies `ENNReal.ofReal (mApprox t x : ℝ) ≤ m x`
for a semimeasure `m : List Bool → ℝ≥0∞` with `∑' x, m x ≤ 1`, then there is a uniform constant
`c : ℕ` such that `(2 : ℚ)⁻¹ ^ d ≤ mApprox t x` implies `prefixComplexity x ≤ d + c`. -/
theorem exists_prefixComplexity_le_of_computable_approx
    {m : List Bool → ℝ≥0∞} {mApprox : ℕ → List Bool → ℚ}
    (hmApprox : Computable₂ mApprox)
    (hm_sum : (∑' x : List Bool, m x) ≤ 1)
    (hle : ∀ t : ℕ, ∀ x : List Bool, ENNReal.ofReal (mApprox t x : ℝ) ≤ m x) :
    ∃ c : ℕ, ∀ x : List Bool, ∀ d : ℕ,
      (∃ t : ℕ, (2 : ℚ)⁻¹ ^ d ≤ mApprox t x) → prefixComplexity x ≤ d + c := by
  classical
  let S : Set (ℕ × List Bool) :=
    {p | 1 ≤ p.1 ∧ ∃ t : ℕ, (2 : ℚ)⁻¹ ^ (p.1 - 1) ≤ mApprox t p.2}
  have hS : REPred (· ∈ S) := by
    have h1 : ComputablePred fun pt : (ℕ × List Bool) × ℕ ↦ 1 ≤ pt.1.1 :=
      (Primrec.nat_le.comp (Primrec.const 1) (Primrec.fst.comp Primrec.fst)).computablePred
    have hpow := computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹))
      (Primrec.pred.to_comp.comp (Computable.fst.comp (Computable.fst (α := ℕ × List Bool)
        (β := ℕ))))
    have hval : Computable fun pt : (ℕ × List Bool) × ℕ ↦ mApprox pt.2 pt.1.2 :=
      hmApprox.comp (Computable.snd (α := ℕ × List Bool) (β := ℕ))
        ((Computable.snd (α := ℕ) (β := List Bool)).comp
          (Computable.fst (α := ℕ × List Bool) (β := ℕ)))
    have h0 : Computable (fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2)) := computablePred_rat_le.decide
    have h2 : ComputablePred fun pt : (ℕ × List Bool) × ℕ ↦
        (2 : ℚ)⁻¹ ^ (pt.1.1 - 1) ≤ mApprox pt.2 pt.1.2 :=
      Computable.computablePred ((h0.comp (hpow.pair hval)).of_eq fun _ ↦ rfl)
    exact (ComputablePred.rePred_exists
      (p := fun (p : ℕ × List Bool) (t : ℕ) ↦
        1 ≤ p.1 ∧ (2 : ℚ)⁻¹ ^ (p.1 - 1) ≤ mApprox t p.2)
      (h1.and h2)).of_eq fun p ↦ by
      simp only [S, Set.mem_ofPred_eq]
      exact ⟨fun ⟨t, ht1, ht2⟩ ↦ ⟨ht1, t, ht2⟩, fun ⟨ht1, t, ht2⟩ ↦ ⟨t, ht1, ht2⟩⟩
  have hkraft : (∑' p : S, (2 : ℝ≥0∞)⁻¹ ^ p.val.1) ≤ 1 := by
    let D (x : List Bool) : Set ℕ := {d : ℕ | ∃ t : ℕ, (2 : ℚ)⁻¹ ^ d ≤ mApprox t x}
    let e : S ≃ Σ x : List Bool, D x :=
      { toFun := fun p ↦ ⟨p.val.2, ⟨p.val.1 - 1, p.property.2⟩⟩
        invFun := fun xd ↦ ⟨(xd.2.val + 1, xd.1), ⟨Nat.succ_pos xd.2.val, xd.2.property⟩⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext (Nat.sub_add_cancel p.property.1) rfl)
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hsum_eq : (∑' p : S, (2 : ℝ≥0∞)⁻¹ ^ p.val.1) =
        ∑' x : List Bool, ∑' d : D x, (2 : ℝ≥0∞)⁻¹ ^ (d.val + 1) := by
      rw [← e.symm.tsum_eq (fun p : S ↦ (2 : ℝ≥0∞)⁻¹ ^ p.val.1)]
      exact tsum_sigma' (f := fun xd : Σ x : List Bool, D x ↦ (2 : ℝ≥0∞)⁻¹ ^ (e.symm xd).val.1)
    have hfib_le : ∀ x : List Bool, (∑' d : D x, (2 : ℝ≥0∞)⁻¹ ^ (d.val + 1)) ≤ m x := fun x ↦ by
      by_cases hne : (D x).Nonempty
      · let d₀ := @Nat.find (fun d ↦ d ∈ D x) (Classical.decPred _) hne
        obtain ⟨t₀, ht₀⟩ := @Nat.find_spec (fun d ↦ d ∈ D x) (Classical.decPred _) hne
        have hm_ge : (2 : ℝ≥0∞)⁻¹ ^ d₀ ≤ m x :=
          (ennreal_ofReal_rat_two_inv_pow d₀ ▸
            ENNReal.ofReal_le_ofReal
              (show (((2 : ℚ)⁻¹ ^ d₀ : ℚ) : ℝ) ≤ (mApprox t₀ x : ℝ) from
                Rat.cast_le.mpr ht₀)).trans (hle t₀ x)
        let g : D x → ℕ := fun d ↦ d.val - d₀
        have hg_inj : Function.Injective g := fun d₁ d₂ h ↦ by
          have h₁ : d₀ ≤ d₁.val := @Nat.find_min' _ (Classical.decPred _) hne d₁.val d₁.property
          have h₂ : d₀ ≤ d₂.val := @Nat.find_min' _ (Classical.decPred _) hne d₂.val d₂.property
          apply Subtype.ext; dsimp only [g] at h; omega
        have hcomp : (fun d : D x ↦ (2 : ℝ≥0∞)⁻¹ ^ (d.val + 1)) =
            (fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (d₀ + 1 + k)) ∘ g := funext fun d ↦ by
          have hd_ge : d₀ ≤ d.val := @Nat.find_min' _ (Classical.decPred _) hne d.val d.property
          dsimp only [Function.comp_apply, g]
          rw [show d₀ + 1 + (d.val - d₀) = d.val + 1 by omega]
        rw [hcomp]
        exact (tsum_comp_le_tsum_of_injective hg_inj _).trans
          ((tsum_two_inv_pow_add_succ d₀).le.trans hm_ge)
      · have hEmpty : IsEmpty (D x) := ⟨fun d ↦ hne ⟨d.val, d.property⟩⟩
        rw [tsum_empty]; exact zero_le
    exact hsum_eq ▸ (tsum_le_tsum hfib_le).trans hm_sum
  obtain ⟨c, hc⟩ := exists_prefixComplexity_le_of_rePred_kraft hS hkraft
  refine ⟨c + 1, fun x d ⟨t, ht⟩ ↦ ?_⟩
  exact (hc (d + 1) x ⟨Nat.succ_pos d, t, by simpa using ht⟩).trans (by omega)

/-- **Levin's Coding Theorem (Strict Semimeasure Cut Form)**: if `mApprox : ℕ → List Bool → ℚ` is
computable, bounded above by `m`, and reaches every dyadic rational strictly below `m x`, with
`∑' x, m x ≤ 1`, then there is `c : ℕ` such that `(2 : ℝ≥0∞)⁻¹ ^ d < m x` implies
`prefixComplexity x ≤ d + c`. -/
theorem exists_prefixComplexity_le_of_lsc_semimeasure
    {m : List Bool → ℝ≥0∞} {mApprox : ℕ → List Bool → ℚ}
    (hmApprox : Computable₂ mApprox)
    (hm_sum : (∑' x : List Bool, m x) ≤ 1)
    (hle : ∀ t : ℕ, ∀ x : List Bool, ENNReal.ofReal (mApprox t x : ℝ) ≤ m x)
    (happrox : ∀ x : List Bool, ∀ d : ℕ,
      (2 : ℝ≥0∞)⁻¹ ^ d < m x → ∃ t : ℕ, (2 : ℚ)⁻¹ ^ d ≤ mApprox t x) :
    ∃ c : ℕ, ∀ x : List Bool, ∀ d : ℕ,
      (2 : ℝ≥0∞)⁻¹ ^ d < m x → prefixComplexity x ≤ d + c := by
  obtain ⟨c, hc⟩ := exists_prefixComplexity_le_of_computable_approx hmApprox hm_sum hle
  exact ⟨c, fun x d hlt ↦ hc x d (happrox x d hlt)⟩

/-- **Levin's Coding Theorem (Universal Domination Form)**: every lower semicomputable semimeasure
`m : List Bool → ℝ≥0∞` with `∑' x, m x ≤ 1` is dominated by `(2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ K(x)`
for a uniform constant `C : ℕ`. -/
theorem exists_lsc_semimeasure_le_two_pow_prefixComplexity
    {m : List Bool → ℝ≥0∞} {mApprox : ℕ → List Bool → ℚ}
    (hmApprox : Computable₂ mApprox)
    (hm_sum : (∑' x : List Bool, m x) ≤ 1)
    (hle : ∀ t : ℕ, ∀ x : List Bool, ENNReal.ofReal (mApprox t x : ℝ) ≤ m x)
    (happrox : ∀ x : List Bool, ∀ d : ℕ,
      (2 : ℝ≥0∞)⁻¹ ^ d < m x → ∃ t : ℕ, (2 : ℚ)⁻¹ ^ d ≤ mApprox t x) :
    ∃ C : ℕ, ∀ x : List Bool,
      m x ≤ (2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x := by
  obtain ⟨c, hc⟩ := exists_prefixComplexity_le_of_lsc_semimeasure hmApprox hm_sum hle happrox
  refine ⟨c + 1, fun x ↦ ?_⟩
  by_cases hle_c : prefixComplexity x ≤ c
  · have hsplit : c + 1 = prefixComplexity x + (c + 1 - prefixComplexity x) := by omega
    have hprod : (2 : ℝ≥0∞) ^ (c + 1) * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x =
        (2 : ℝ≥0∞) ^ (c + 1 - prefixComplexity x) := by
      conv_lhs => rw [hsplit, pow_add, mul_right_comm, ← mul_pow,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
    exact hprod ▸ ((le_tsum m x).trans hm_sum).trans (one_le_pow₀ (by norm_num))
  · have hgt : c + 1 ≤ prefixComplexity x := not_le.mp hle_c
    let d := prefixComplexity x - (c + 1)
    have hsplit : prefixComplexity x = (c + 1) + d := by omega
    have hle_d : m x ≤ (2 : ℝ≥0∞)⁻¹ ^ d := not_lt.mp fun hlt ↦ by have := hc x d hlt; omega
    have hprod : (2 : ℝ≥0∞) ^ (c + 1) * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x =
        (2 : ℝ≥0∞)⁻¹ ^ d := by
      rw [hsplit, pow_add _ (c + 1) d, ← mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
    exact hprod ▸ hle_d

/-- Stage-halting predicate testing whether stage `s` of `Computability.univPrefixCode` outputs
some `w` satisfying `P w x = true`. -/
noncomputable def stageHits (P : List Bool → List Bool → Bool) (s : ℕ) (x : List Bool) : Bool :=
  ((evalPrefixStage univPrefixCode (stageProg s) [] s).map fun w ↦ P w x).getD false

/-- Definitional characterization of `Computability.stageHits`. -/
lemma stageHits_def (P : List Bool → List Bool → Bool) (s : ℕ) (x : List Bool) :
    stageHits P s x =
      ((evalPrefixStage univPrefixCode (stageProg s) [] s).map fun w ↦ P w x).getD false := rfl

/-- First-occurrence filter on `Computability.stageHits`: true iff `stageHits P s x = true` and
no earlier stage `s' < s` with `stageProg s' = stageProg s` also satisfied `stageHits P s' x`. -/
noncomputable def firstStageHits (P : List Bool → List Bool → Bool) (s : ℕ)
    (x : List Bool) : Bool :=
  stageHits P s x &&
    (List.range s).all (fun s' ↦ !(stageHits P s' x && decide (stageProg s' = stageProg s)))

/-- Definitional characterization of `Computability.firstStageHits`. -/
lemma firstStageHits_def (P : List Bool → List Bool → Bool) (s : ℕ) (x : List Bool) :
    firstStageHits P s x =
      (stageHits P s x &&
        (List.range s).all
          (fun s' ↦ !(stageHits P s' x && decide (stageProg s' = stageProg s)))) := rfl

/-- Cumulative dyadic rational lower approximator summing `2 ^ (-|stageProg s|)` over distinct
candidate programs halting before stage `t` on `Computability.univPrefixCode` with an output
satisfying `P w x = true`. -/
noncomputable def stageProgApprox (P : List Bool → List Bool → Bool) : ℕ → List Bool → ℚ
  | 0, _ => 0
  | t + 1, x =>
    stageProgApprox P t x +
      if firstStageHits P t x then (2 : ℚ)⁻¹ ^ (stageProg t).length else 0

/-- Definitional characterization of `Computability.stageProgApprox` at `0`. -/
@[simp, grind =]
lemma stageProgApprox_zero (P : List Bool → List Bool → Bool) (x : List Bool) :
    stageProgApprox P 0 x = 0 := rfl

/-- Definitional characterization of `Computability.stageProgApprox` at `t + 1`. -/
lemma stageProgApprox_succ (P : List Bool → List Bool → Bool) (t : ℕ) (x : List Bool) :
    stageProgApprox P (t + 1) x =
      stageProgApprox P t x +
        if firstStageHits P t x then (2 : ℚ)⁻¹ ^ (stageProg t).length else 0 := rfl

private lemma primrec₂_stageHits {P : List Bool → List Bool → Bool} (hP : Primrec₂ P) :
    Primrec₂ (stageHits P) := by
  have hev := (primrec_evalPrefixStage_stageProg univPrefixCode).comp
    ((Primrec.const ([] : List Bool)).pair (Primrec.fst (α := ℕ) (β := List Bool)))
  have hmap := Primrec.option_map hev
    (hP.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  exact (Primrec.option_getD.comp hmap (Primrec.const false)).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec₂_firstStageHits {P : List Bool → List Bool → Bool} (hP : Primrec₂ P) :
    Primrec₂ (firstStageHits P) := by
  have hhit := primrec₂_stageHits hP
  have hb := Primrec.not.comp <| Primrec.and.comp
    (hhit.comp Primrec.fst (Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × List Bool))))
    ((Primrec.eq.comp (primrec_stageProg.comp Primrec.fst)
      (primrec_stageProg.comp (Primrec.fst.comp Primrec.snd))).decide)
  have hprev := (Primrec.eq.comp hb (Primrec.const true)).primrecRel
  have hall := (PrimrecRel.forall_mem_list hprev).comp
    (Primrec.list_range.comp (Primrec.fst (α := ℕ) (β := List Bool))) Primrec.id
  exact (Primrec.and.comp hhit hall.decide).to₂.of_eq fun s x ↦ by
    rw [firstStageHits_def]
    congr 1
    by_cases h : ∀ a ∈ List.range s,
        (!(stageHits P a x && decide (stageProg a = stageProg s))) = true
    · have ha : (List.range s).all
          (fun s' ↦ !(stageHits P s' x && decide (stageProg s' = stageProg s))) = true :=
        List.all_eq_true.mpr h
      have hd : decide (∀ a ∈ List.range s,
          (!(stageHits P a (id (s, x)).2 &&
            decide (stageProg a = stageProg (id (s, x)).1))) = true) = true :=
        decide_eq_true h
      rw [ha, hd]
    · have ha : (List.range s).all
          (fun s' ↦ !(stageHits P s' x && decide (stageProg s' = stageProg s))) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ h (List.all_eq_true.mp ht)
      have hd : decide (∀ a ∈ List.range s,
          (!(stageHits P a (id (s, x)).2 &&
            decide (stageProg a = stageProg (id (s, x)).1))) = true) = false :=
        decide_eq_false h
      rw [ha, hd]

private lemma computable₂_stageProgApprox {P : List Bool → List Bool → Bool} (hP : Primrec₂ P) :
    Computable₂ (stageProgApprox P) := by
  have hf := primrec₂_firstStageHits hP
  have hfst_n := (Computable.fst (α := ℕ) (β := ℚ)).comp
    (Computable.snd (α := List Bool) (β := ℕ × ℚ))
  have hcond := hf.to_comp.comp hfst_n (Computable.fst (α := List Bool) (β := ℕ × ℚ))
  have hpow := computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹))
    (Primrec.list_length.to_comp.comp (primrec_stageProg.to_comp.comp hfst_n))
  have hterm : Computable fun a : List Bool × (ℕ × ℚ) ↦
      if firstStageHits P a.2.1 a.1 then (2 : ℚ)⁻¹ ^ (stageProg a.2.1).length else 0 :=
    (Computable.cond hcond hpow (Computable.const (0 : ℚ))).of_eq
      fun a : List Bool × (ℕ × ℚ) ↦ by cases firstStageHits P a.2.1 a.1 <;> rfl
  have hstep : Computable₂ fun x : List Bool ↦ fun p : ℕ × ℚ ↦
      p.2 + if firstStageHits P p.1 x then (2 : ℚ)⁻¹ ^ (stageProg p.1).length else 0 :=
    Computable₂.mk <| computable_rat_add.comp
      ((Computable.snd (α := ℕ) (β := ℚ)).comp (Computable.snd (α := List Bool) (β := ℕ × ℚ)))
      hterm
  refine Computable₂.mk <| (Computable.nat_rec Computable.fst (Computable.const (0 : ℚ))
    (hstep.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂).of_eq fun tx ↦ ?_
  dsimp only
  induction tx.1 with
  | zero => rfl
  | succ t ih => dsimp only [stageProgApprox]; rw [ih]

private lemma stageHits_true_iff (P : List Bool → List Bool → Bool) (s : ℕ) (x : List Bool) :
    stageHits P s x = true ↔
      ∃ w : List Bool, evalPrefixStage univPrefixCode (stageProg s) [] s = some w ∧
        P w x = true := by
  dsimp only [stageHits]
  rcases evalPrefixStage univPrefixCode (stageProg s) [] s with _ | w <;> simp

private lemma exists_firstStageHits_of_stageHits (P : List Bool → List Bool → Bool)
    {s : ℕ} {x : List Bool} (hs : stageHits P s x = true) :
    ∃ s₀ ≤ s, firstStageHits P s₀ x = true ∧ stageProg s₀ = stageProg s := by
  classical
  let Q (t : ℕ) : Prop := stageHits P t x = true ∧ stageProg t = stageProg s
  have hex : ∃ t : ℕ, Q t := ⟨s, hs, rfl⟩
  let s₀ := @Nat.find Q (Classical.decPred _) hex
  have hs₀ := @Nat.find_spec Q (Classical.decPred _) hex
  refine ⟨s₀, @Nat.find_min' Q (Classical.decPred _) hex s ⟨hs, rfl⟩, ?_, hs₀.2⟩
  rw [firstStageHits_def, Bool.and_eq_true, List.all_eq_true]
  refine ⟨hs₀.1, fun s' hs' ↦ ?_⟩
  have hmin : ¬ Q s' := @Nat.find_min Q (Classical.decPred _) hex s' (List.mem_range.mp hs')
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases hhit : stageHits P s' x = true
  · right; intro hsp; exact hmin ⟨hhit, hsp.trans hs₀.2⟩
  · left; exact Bool.eq_false_iff.mpr hhit

private lemma ennreal_ofReal_stageProgApprox (P : List Bool → List Bool → Bool)
    (t : ℕ) (x : List Bool) :
    ENNReal.ofReal (stageProgApprox P t x : ℝ) =
      ∑ p ∈ ((Finset.range t).filter (fun s ↦ firstStageHits P s x = true)).image stageProg,
        (2 : ℝ≥0∞)⁻¹ ^ p.length := by
  have hnonneg : ∀ n : ℕ, (0 : ℝ) ≤ stageProgApprox P n x := fun n ↦ by
    induction n with
    | zero => simp [stageProgApprox_zero]
    | succ n ih =>
      rw [stageProgApprox_succ, Rat.cast_add]
      exact add_nonneg ih (by split_ifs <;> positivity)
  induction t with
  | zero => simp [stageProgApprox_zero]
  | succ t ih =>
    rw [stageProgApprox_succ, Rat.cast_add, ENNReal.ofReal_add (hnonneg t)
      (by split_ifs <;> positivity), ih, Finset.range_add_one, Finset.filter_insert]
    by_cases ht : firstStageHits P t x = true
    · have hnot : stageProg t ∉
          ((Finset.range t).filter (fun s ↦ firstStageHits P s x = true)).image stageProg := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨s', hs', hsp⟩
        rw [Finset.mem_filter, Finset.mem_range] at hs'
        have hall := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ht).2 s'
          (List.mem_range.mpr hs'.1)
        simp [((Bool.and_eq_true _ _).mp hs'.2).1, hsp] at hall
      simp only [ht, ↓reduceIte, Finset.image_insert, Finset.sum_insert hnot, add_comm]
      congr 1; exact ennreal_ofReal_rat_two_inv_pow (stageProg t).length
    · simp [ht]

private lemma exists_stage_of_mem_univPrefixMachine {p w : List Bool}
    (hw : w ∈ univPrefixMachine p []) :
    ∃ s : ℕ, evalPrefixStage univPrefixCode (stageProg s) [] s = some w ∧ stageProg s = p := by
  rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff] at hw
  obtain ⟨s, hs⟩ := hw
  have hsp : stageProg s = p := stageProg_eq_of_mem_evalPrefixStage hs
  exact ⟨s, hsp ▸ hs, hsp⟩

private lemma stageProgApprox_le_tsum (P : List Bool → List Bool → Bool) (t : ℕ) (x : List Bool) :
    ENNReal.ofReal (stageProgApprox P t x : ℝ) ≤
      ∑' p : List Bool,
        @ite ℝ≥0∞ (∃ w : List Bool, w ∈ univPrefixMachine p [] ∧ P w x = true)
          (Classical.propDecidable _) ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0 := by
  classical
  rw [ennreal_ofReal_stageProgApprox]
  let F := ((Finset.range t).filter (fun s ↦ firstStageHits P s x = true)).image stageProg
  have hle : ∑ p ∈ F, (2 : ℝ≥0∞)⁻¹ ^ p.length ≤ ∑ p ∈ F,
      @ite ℝ≥0∞ (∃ w : List Bool, w ∈ univPrefixMachine p [] ∧ P w x = true)
        (Classical.propDecidable _) ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0 := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
    rcases (stageHits_true_iff P s x).mp
      ((Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hs).2).1 with ⟨w, hw, hPw⟩
    have hmem : w ∈ univPrefixMachine (stageProg s) [] := by
      rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff]; exact ⟨s, hw⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨w, hmem, hPw⟩).elim]
  exact hle.trans (sum_le_tsum F)

private lemma exists_stageProgApprox_ge_of_lt_tsum (P : List Bool → List Bool → Bool)
    (x : List Bool) (d : ℕ)
    (hlt : (2 : ℝ≥0∞)⁻¹ ^ d <
      ∑' p : List Bool,
        @ite ℝ≥0∞ (∃ w : List Bool, w ∈ univPrefixMachine p [] ∧ P w x = true)
          (Classical.propDecidable _) ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0) :
    ∃ t : ℕ, (2 : ℚ)⁻¹ ^ d ≤ stageProgApprox P t x := by
  classical
  let f (p : List Bool) : ℝ≥0∞ :=
    @ite ℝ≥0∞ (∃ w : List Bool, w ∈ univPrefixMachine p [] ∧ P w x = true)
      (Classical.propDecidable _) ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0
  have htsum : (∑' p : List Bool, f p) = ⨆ F : Finset (List Bool), ∑ p ∈ F, f p :=
    tsum_eq_iSup_sum
  rcases lt_iSup_iff.mp (htsum ▸ hlt) with ⟨F, hF⟩
  let G := F.filter (fun p ↦ ∃ w : List Bool, w ∈ univPrefixMachine p [] ∧ P w x = true)
  have hG_sum : ∑ p ∈ F, f p = ∑ p ∈ G, (2 : ℝ≥0∞)⁻¹ ^ p.length := by
    have hzero : ∑ p ∈ F.filter (fun p ↦ ¬ ∃ w : List Bool,
        w ∈ univPrefixMachine p [] ∧ P w x = true), f p = 0 :=
      Finset.sum_eq_zero fun p hp ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hp).2 h).elim
    rw [← Finset.sum_filter_add_sum_filter_not F
      (fun p ↦ ∃ w : List Bool, w ∈ univPrefixMachine p [] ∧ P w x = true), hzero, add_zero]
    exact Finset.sum_congr rfl fun p hp ↦
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hp).2).elim
  rw [hG_sum] at hF
  have hex_stage : ∀ p ∈ G, ∃ s : ℕ, firstStageHits P s x = true ∧ stageProg s = p := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨w, hw, hPw⟩
    rcases exists_stage_of_mem_univPrefixMachine hw with ⟨s, hs_ev, rfl⟩
    rcases exists_firstStageHits_of_stageHits P
      ((stageHits_true_iff P s x).mpr ⟨w, hs_ev, hPw⟩) with ⟨s₀, _, hs₀, hsp⟩
    exact ⟨s₀, hs₀, hsp⟩
  let stageOf (p : List Bool) : ℕ :=
    if hp : p ∈ G then Classical.choose (hex_stage p hp) else 0
  let t := G.sup stageOf + 1
  have hG_sub : G ⊆ ((Finset.range t).filter (fun s ↦ firstStageHits P s x = true)).image
      stageProg := fun p hp ↦ by
    have hs := Classical.choose_spec (hex_stage p hp)
    have h1 : stageOf p ≤ G.sup stageOf := Finset.le_sup hp
    have h2 : Classical.choose (hex_stage p hp) = stageOf p := by simp [stageOf, hp]
    exact Finset.mem_image.mpr
      ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs.1⟩, hs.2⟩
  have hlt_enn : (2 : ℝ≥0∞)⁻¹ ^ d < ENNReal.ofReal (stageProgApprox P t x : ℝ) :=
    hF.trans_le ((ennreal_ofReal_stageProgApprox P t x).symm ▸ Finset.sum_le_sum_of_subset hG_sub)
  rw [← ennreal_ofReal_rat_two_inv_pow d] at hlt_enn
  exact ⟨t, by
    exact_mod_cast ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hlt_enn).le⟩

/-- Computable dyadic rational lower approximator for `Computability.univPriorProb x`: sums
`2 ^ (-|p|)` over distinct candidate programs `p = stageProg s` (`s < t`) halting at stage
`s` with output `x` on `Computability.univPrefixCode`. -/
noncomputable def univPriorApprox (t : ℕ) (x : List Bool) : ℚ :=
  stageProgApprox (fun w x' ↦ decide (w = x')) t x

/-- Definitional characterization of `Computability.univPriorApprox`. -/
lemma univPriorApprox_def (t : ℕ) (x : List Bool) :
    univPriorApprox t x = stageProgApprox (fun w x' ↦ decide (w = x')) t x := rfl

/-- `Computability.univPriorApprox` is computable jointly in `(t, x)`. -/
theorem computable_univPriorApprox : Computable₂ univPriorApprox :=
  (computable₂_stageProgApprox (Primrec.eq.decide).to₂).of_eq fun _ ↦ rfl

private lemma tsum_eqTargetPred_eq_univPriorProb (x : List Bool) :
    (∑' p : List Bool,
      @ite ℝ≥0∞ (∃ w : List Bool, w ∈ univPrefixMachine p [] ∧ decide (w = x) = true)
        (Classical.propDecidable _) ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0) = univPriorProb x := by
  classical
  rw [univPriorProb_def]
  refine tsum_congr fun p ↦ ?_
  by_cases hx : x ∈ univPrefixMachine p []
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨x, hx, by simp⟩).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
      ite_eq_right_iff.mpr fun ⟨w, hw, hwx⟩ ↦ (hx ((decide_eq_true_eq.mp hwx) ▸ hw)).elim]

/-- **Levin's Coding Theorem for `Computability.univPriorProb` (Dyadic Cut Form)**: there exists
`c : ℕ` such that `(2 : ℝ≥0∞)⁻¹ ^ d < univPriorProb x` implies `prefixComplexity x ≤ d + c`. -/
theorem exists_prefixComplexity_le_of_lt_univPriorProb :
    ∃ c : ℕ, ∀ x : List Bool, ∀ d : ℕ,
      (2 : ℝ≥0∞)⁻¹ ^ d < univPriorProb x → prefixComplexity x ≤ d + c :=
  exists_prefixComplexity_le_of_lsc_semimeasure computable_univPriorApprox
    tsum_univPriorProb_le_one
    (fun t x ↦ (stageProgApprox_le_tsum _ t x).trans_eq (tsum_eqTargetPred_eq_univPriorProb x))
    (fun x d hlt ↦ exists_stageProgApprox_ge_of_lt_tsum _ x d
      ((tsum_eqTargetPred_eq_univPriorProb x).symm ▸ hlt))

/-- **Levin's Coding Theorem for `Computability.univPriorProb` (Power-of-Two Form)**: there
exists `C : ℕ` such that `univPriorProb x ≤ (2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x`
for all `x : List Bool`. -/
theorem exists_univPriorProb_le_two_pow_prefixComplexity :
    ∃ C : ℕ, ∀ x : List Bool,
      univPriorProb x ≤ (2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x :=
  exists_lsc_semimeasure_le_two_pow_prefixComplexity computable_univPriorApprox
    tsum_univPriorProb_le_one
    (fun t x ↦ (stageProgApprox_le_tsum _ t x).trans_eq (tsum_eqTargetPred_eq_univPriorProb x))
    (fun x d hlt ↦ exists_stageProgApprox_ge_of_lt_tsum _ x d
      ((tsum_eqTargetPred_eq_univPriorProb x).symm ▸ hlt))

/-- **Levin's Coding Theorem for `Computability.univPriorProb` (Logarithmic Upper Bound)**:
there exists `C : ℕ` such that `(prefixComplexity x : ℝ) ≤ -Real.logb 2 (univPriorProb x).toReal +
C` for every `x : List Bool`. -/
theorem exists_prefixComplexity_le_neg_logb_univPriorProb :
    ∃ C : ℕ, ∀ x : List Bool,
      (prefixComplexity x : ℝ) ≤ -Real.logb 2 (univPriorProb x).toReal + C := by
  obtain ⟨C, hC⟩ := exists_univPriorProb_le_two_pow_prefixComplexity
  refine ⟨C, fun x ↦ ?_⟩
  have hpos : 0 < (univPriorProb x).toReal :=
    ENNReal.toReal_pos (univPriorProb_pos x).ne' (univPriorProb_ne_top x)
  have htop : (2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))
  have hbound : (univPriorProb x).toReal ≤ (2 : ℝ) ^ C * (2 : ℝ)⁻¹ ^ prefixComplexity x := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using ENNReal.toReal_mono htop (hC x)
  have hrpow : (univPriorProb x).toReal ≤ (2 : ℝ) ^ ((C : ℝ) - (prefixComplexity x : ℝ)) :=
    hbound.trans_eq (by rw [Real.rpow_sub zero_lt_two, Real.rpow_natCast, Real.rpow_natCast,
      div_eq_mul_inv, inv_pow])
  linarith [(Real.logb_le_iff_le_rpow one_lt_two hpos).mpr hrpow]

/-- **Levin's Coding Theorem for `Computability.univPriorProb` (Two-Sided Logarithmic Form)**:
there exists `C : ℕ` such that
`|(prefixComplexity x : ℝ) + Real.logb 2 (univPriorProb x).toReal| ≤ C` for every `x`. -/
theorem abs_prefixComplexity_add_logb_univPriorProb_le :
    ∃ C : ℕ, ∀ x : List Bool,
      |(prefixComplexity x : ℝ) + Real.logb 2 (univPriorProb x).toReal| ≤ C := by
  obtain ⟨C, hC⟩ := exists_prefixComplexity_le_neg_logb_univPriorProb
  refine ⟨C, fun x ↦ ?_⟩
  have hpos : 0 < (univPriorProb x).toReal :=
    ENNReal.toReal_pos (univPriorProb_pos x).ne' (univPriorProb_ne_top x)
  have hlo : (2 : ℝ) ^ (-(prefixComplexity x : ℝ)) ≤ (univPriorProb x).toReal := by
    have hle := ENNReal.toReal_mono (univPriorProb_ne_top x)
      (two_inv_pow_prefixComplexity_le_univPriorProb x)
    have heq : (2 : ℝ) ^ (-(prefixComplexity x : ℝ)) =
        ((2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x).toReal := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow]; simp [ENNReal.toReal_pow]
    exact heq.symm ▸ hle
  have hlog_lo := (Real.le_logb_iff_rpow_le one_lt_two hpos).mpr hlo
  have hlog_hi := hC x
  rw [abs_le]; constructor <;> linarith

/-- Total mass of the marginal pair semimeasure `x ↦ ∑' y, univPriorProb (pairStrings x y)` is at
most `1`. -/
theorem tsum_tsum_univPriorProb_pairStrings_le_one :
    (∑' x : List Bool, ∑' y : List Bool, univPriorProb (pairStrings x y)) ≤ 1 := by
  have hprod : (∑' x : List Bool, ∑' y : List Bool, univPriorProb (pairStrings x y)) =
      ∑' xy : List Bool × List Bool, univPriorProb (pairStrings xy.1 xy.2) :=
    (tsum_prod' (f := fun xy : List Bool × List Bool ↦
      univPriorProb (pairStrings xy.1 xy.2))).symm
  exact hprod ▸ (tsum_comp_le_tsum_of_injective pairStrings_uncurry_injective univPriorProb).trans
    tsum_univPriorProb_le_one

private lemma eqPairFirstPred_eq_true_iff {w x : List Bool} :
    ((unpairStrings w).map fun xy ↦ decide (xy.1 = x)).getD false = true ↔
      ∃ y : List Bool, w = pairStrings x y := by
  rcases hw : unpairStrings w with _ | ⟨x', y⟩
  · simp only [Option.map_none, Option.getD_none, Bool.false_eq_true, false_iff, not_exists]
    intro y hy; rw [hy, unpairStrings_pairStrings] at hw; cases hw
  · simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
    refine ⟨fun hx ↦ ⟨y, unpairStrings_eq_some_iff.mp (hx ▸ hw)⟩, fun ⟨y', hy'⟩ ↦ ?_⟩
    rw [hy', unpairStrings_pairStrings] at hw
    exact (Prod.mk.inj (Option.some.inj hw)).1.symm

private lemma tsum_univPriorProb_pairStrings_eq (x : List Bool) :
    (∑' y : List Bool, univPriorProb (pairStrings x y)) =
      ∑' p : List Bool,
        @ite ℝ≥0∞ (∃ w : List Bool, w ∈ univPrefixMachine p [] ∧
          ((unpairStrings w).map fun xy ↦ decide (xy.1 = x)).getD false = true)
          (Classical.propDecidable _) ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0 := by
  classical
  have hswap : (∑' y : List Bool, univPriorProb (pairStrings x y)) =
      ∑' p : List Bool, ∑' y : List Bool,
        @ite ℝ≥0∞ (pairStrings x y ∈ univPrefixMachine p []) (Classical.propDecidable _)
          ((2 : ℝ≥0∞)⁻¹ ^ p.length) 0 := by simp_rw [univPriorProb_def]; exact tsum_comm
  rw [hswap]
  refine tsum_congr fun p ↦ ?_
  by_cases hex : ∃ y : List Bool, pairStrings x y ∈ univPrefixMachine p []
  · rcases hex with ⟨y₀, hy₀⟩
    rw [tsum_eq_single y₀ fun y hy ↦ ite_eq_right_iff.mpr fun hm ↦
      (hy (eq_right_of_pairStrings_eq (Part.mem_unique hm hy₀))).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hy₀).elim, ite_eq_left_iff.mpr fun h ↦
        (h ⟨pairStrings x y₀, hy₀, eqPairFirstPred_eq_true_iff.mpr ⟨y₀, rfl⟩⟩).elim]
  · rw [tsum_eq_zero_iff.mpr fun y ↦ ite_eq_right_iff.mpr fun hm ↦ (hex ⟨y, hm⟩).elim]
    refine (ite_eq_right_iff.mpr fun ⟨w, hw, hPw⟩ ↦ ?_).symm
    rcases eqPairFirstPred_eq_true_iff.mp hPw with ⟨y, rfl⟩
    exact (hex ⟨y, hw⟩).elim

/-- Computable dyadic rational lower approximator for the marginal semimeasure
$x \mapsto \sum_y Q(\langle x, y \rangle_{\mathrm{sd}})$: sums $2^{-|p|}$ over distinct candidate
programs `p = stageProg s` (`s < t`) halting at stage `s` with an output parsing as
`pairStrings x y` for some `y`. -/
noncomputable def univPriorPairApprox (t : ℕ) (x : List Bool) : ℚ :=
  stageProgApprox (fun w x' ↦ ((unpairStrings w).map fun xy ↦ decide (xy.1 = x')).getD false) t x

/-- Definitional characterization of `Computability.univPriorPairApprox`. -/
lemma univPriorPairApprox_def (t : ℕ) (x : List Bool) :
    univPriorPairApprox t x =
      stageProgApprox
        (fun w x' ↦ ((unpairStrings w).map fun xy ↦ decide (xy.1 = x')).getD false) t x := rfl

/-- `Computability.univPriorPairApprox` is computable jointly in `(t, x)`. -/
theorem computable_univPriorPairApprox : Computable₂ univPriorPairApprox := by
  have hP : Primrec₂ (fun w x' : List Bool ↦
      ((unpairStrings w).map fun xy ↦ decide (xy.1 = x')).getD false) :=
    (Primrec.option_getD.comp
      (Primrec.option_map (primrec_unpairStrings.comp Primrec.fst)
        (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.fst)).to₂)
      (Primrec.const false)).to₂.of_eq fun _ _ ↦ rfl
  exact (computable₂_stageProgApprox hP).of_eq fun _ ↦ rfl

/-- **Levin's Coding Theorem for the Pair Marginal**: there exists a uniform constant `C : ℕ` such
that `∑' y, univPriorProb (pairStrings x y) ≤ (2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x`
for every `x : List Bool`. -/
theorem exists_tsum_univPriorProb_pairStrings_le :
    ∃ C : ℕ, ∀ x : List Bool,
      (∑' y : List Bool, univPriorProb (pairStrings x y)) ≤
        (2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x :=
  exists_lsc_semimeasure_le_two_pow_prefixComplexity
    computable_univPriorPairApprox tsum_tsum_univPriorProb_pairStrings_le_one
    (fun t x ↦ (stageProgApprox_le_tsum _ t x).trans_eq
      (tsum_univPriorProb_pairStrings_eq x).symm)
    (fun x d hlt ↦ exists_stageProgApprox_ge_of_lt_tsum _ x d
      ((tsum_univPriorProb_pairStrings_eq x) ▸ hlt))

end LevinCoding

end Computability

end
