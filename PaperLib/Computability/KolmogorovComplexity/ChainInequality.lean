/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.KolmogorovComplexity.MutualInformation

/-!
# Complexity Positivity, Chain Inequalities, Mutual Information, and Computation Conservation

This module establishes plain complexity positivity, conditional and unconditional chain
inequalities for plain ($C$) and prefix-free ($K$) Kolmogorov complexity on binary words
`List Bool`, bounds on prefix-free algorithmic mutual information, and information conservation
under one- and two-argument partial recursive computations. All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Positivity of plain complexity values (`Computability.plainComplexityCond_pos`,
  `Computability.plainComplexity_pos`) arising from length normalization of
  `Computability.univPlainMachine`.
- Bounds and empty-context vanishing for prefix-free algorithmic mutual information
  `Computability.prefixMutualInfo` ($I_K(x : y) := K(y) - K(y \mid x)$) from
  `PaperLib.Computability.KolmogorovComplexity.MutualInformation`: $I_K(\varepsilon : y) = 0$,
  almost non-negativity, and an upper bound by $K(x)$ up to an additive constant.
- Sequential prefix-free stage chaining `Computability.chainPrefixStage` and
  `Computability.chainPrefixMachine`, yielding the conditional prefix-free chain inequalities
  $K(f(y, z) \mid x) \le K(y \mid x) + K(z \mid y) + c$ for any primitive recursive `f`
  (`Computability.prefixComplexityCond_chain_map₂_le`) and $K(y) \le K(x) + K(y \mid x) + c$
  (`Computability.prefixComplexity_le_add_cond`), together with self-delimiting pair variants.
- Conditional plain Kolmogorov complexity chain inequalities
  $C(z \mid x) \le C(y \mid x) + C(z \mid y) + 2\lfloor \log_2 C(y \mid x) \rfloor + c$
  (`Computability.plainComplexityCond_le_add_two_log2_cond`) and
  $C(z \mid x) \le 2\,C(y \mid x) + C(z \mid y) + c$
  (`Computability.plainComplexityCond_le_two_mul_add_cond`).
- Information conservation under one-argument partial recursive maps (`Partrec f`) on both output
  and conditioning arguments (`Computability.plainComplexityCond_partrec_map_le`,
  `Computability.prefixComplexityCond_partrec_map_le`,
  `Computability.plainComplexityCond_le_partrec_cond`,
  `Computability.prefixComplexityCond_le_partrec_cond`), and two-input computation conservation
  (`Partrec₂ M`) via `Computability.compPairPrefixStage` and `Computability.compPairPrefixMachine`
  (`Computability.prefixComplexityCond_partrec₂_le`, `Computability.prefixComplexity_partrec₂_le`,
  `Computability.plainComplexityCond_partrec₂_le`, `Computability.plainComplexity_partrec₂_le`,
  `Computability.plainComplexityCond_partrec₂_log2_le`).

## Main declarations

- `Computability.plainComplexityCond_pos`, `Computability.plainComplexity_pos`: positivity
  (`≥ 1`) of conditional and unconditional plain Kolmogorov complexities.
- `Computability.prefixMutualInfo_nil_left`, `Computability.neg_le_prefixMutualInfo`,
  `Computability.prefixMutualInfo_le_prefixComplexity_left`: empty-context vanishing and integer
  bounds for prefix-free algorithmic mutual information.
- `Computability.chainPrefixStage`, `Computability.chainPrefixMachine`,
  `Computability.isPrefixFreeMachine_chainPrefixMachine`,
  `Computability.prefixComplexityCond_chain_map₂_le`,
  `Computability.prefixComplexity_le_add_cond`,
  `Computability.prefixComplexityCond_pairStrings_le_add_cond`,
  `Computability.prefixComplexity_pairStrings_le_add_cond`: chained prefix-free composition and
  conditional/unconditional prefix-free chain inequalities.
- `Computability.plainComplexityCond_le_add_two_log2_cond`,
  `Computability.plainComplexityCond_le_two_mul_add_cond`: conditional plain chain inequalities.
- `Computability.plainComplexityCond_partrec_map_le`,
  `Computability.prefixComplexityCond_partrec_map_le`,
  `Computability.plainComplexityCond_le_partrec_cond`,
  `Computability.prefixComplexityCond_le_partrec_cond`,
  `Computability.compPairPrefixStage`, `Computability.compPairPrefixMachine`,
  `Computability.isPrefixFreeMachine_compPairPrefixMachine`,
  `Computability.prefixComplexityCond_partrec₂_le`, `Computability.prefixComplexity_partrec₂_le`,
  `Computability.plainComplexityCond_partrec₂_le`, `Computability.plainComplexity_partrec₂_le`,
  `Computability.plainComplexityCond_partrec₂_log2_le`: one- and two-argument partial recursive
  information conservation bounds.

## References

- M. Li and P. M. B. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*,
  4th ed., Springer, Cham, 2019 (ISBN 978-3-030-11297-4).
- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Springer,
  New York, 2010 (ISBN 978-0-387-95567-4).
- A. Shen, V. A. Uspensky, and N. Vereshchagin, *Kolmogorov Complexity and Algorithmic
  Randomness*, Mathematical Surveys and Monographs, vol. 220, American Mathematical Society,
  2017 (doi:10.1090/surv/220).
* Zhangchi Liu, *An Algorithmic Information-Theoretic Perspective on the Symbol Grounding
  Problem*, arXiv:2510.05153 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

open Computable

section Positivity

/-- Because `Computability.univPlainMachine` is length-normalized and diverges on `[]`, every
binary word `x` has conditional plain Kolmogorov complexity `1 ≤ plainComplexityCond x y`. -/
theorem plainComplexityCond_pos (x y : List Bool) : 1 ≤ plainComplexityCond x y := by
  obtain ⟨p, hlen, hx⟩ := exists_prog_plainComplexityCond x y
  have hne : p ≠ [] := ne_nil_of_mem_univPlainMachine hx
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  omega

/-- Because `Computability.univPlainMachine` is length-normalized and diverges on `[]`, every
binary word `x` has unconditional plain Kolmogorov complexity `1 ≤ plainComplexity x`. -/
theorem plainComplexity_pos (x : List Bool) : 1 ≤ plainComplexity x :=
  plainComplexityCond_pos x []

end Positivity

section ChainedPrefixComposition

/-- Stage evaluator for chained prefix-free composition of two Kleene codes `c₁` and `c₂` via a
combiner `f : List Bool × List Bool → List Bool`: `s.unpair.1` drives `evalPrefixStage c₁` on
auxiliary input `x` to produce `y`, and `s.unpair.2` drives `evalPrefixStage c₂` conditioned on
`y` to produce `z`, combining `(y, z)` with `f` when the candidate prefixes concatenate to `w`. -/
def chainPrefixStage (c₁ c₂ : Nat.Partrec.Code) (f : List Bool × List Bool → List Bool)
    (w x : List Bool) (s : ℕ) : Option (List Bool) :=
  seqPrefixCombine f (stageProg s.unpair.1) (stageProg s.unpair.2) w
    (evalPrefixStage c₁ (stageProg s.unpair.1) x s.unpair.1)
    (evalPrefixStage c₂ (stageProg s.unpair.2)
      ((evalPrefixStage c₁ (stageProg s.unpair.1) x s.unpair.1).getD []) s.unpair.2)

/-- Definitional characterization of `Computability.chainPrefixStage`. -/
lemma chainPrefixStage_def (c₁ c₂ : Nat.Partrec.Code)
    (f : List Bool × List Bool → List Bool) (w x : List Bool) (s : ℕ) :
    chainPrefixStage c₁ c₂ f w x s =
      seqPrefixCombine f (stageProg s.unpair.1) (stageProg s.unpair.2) w
        (evalPrefixStage c₁ (stageProg s.unpair.1) x s.unpair.1)
        (evalPrefixStage c₂ (stageProg s.unpair.2)
          ((evalPrefixStage c₁ (stageProg s.unpair.1) x s.unpair.1).getD []) s.unpair.2) := by
  rfl

/-- `chainPrefixStage c₁ c₂ f w x s` equals `some out` if and only if `stageProg s.unpair.1 ++
stageProg s.unpair.2 = w` and the conflict-trimmed stages output `y` and `z` with
`f (y, z) = out`. -/
@[simp, grind =]
lemma chainPrefixStage_eq_some_iff {c₁ c₂ : Nat.Partrec.Code}
    {f : List Bool × List Bool → List Bool} {w x out : List Bool} {s : ℕ} :
    chainPrefixStage c₁ c₂ f w x s = some out ↔
      ∃ y z : List Bool,
        stageProg s.unpair.1 ++ stageProg s.unpair.2 = w ∧
        (∀ t < s.unpair.1, ¬ StageConflicts c₁ (stageProg s.unpair.1) x t) ∧
        evalPlainStep c₁ (stageProg s.unpair.1) x s.unpair.1.unpair.1 = some y ∧
        (∀ t < s.unpair.2, ¬ StageConflicts c₂ (stageProg s.unpair.2) y t) ∧
        evalPlainStep c₂ (stageProg s.unpair.2) y s.unpair.2.unpair.1 = some z ∧
        f (y, z) = out := by
  rw [chainPrefixStage_def, seqPrefixCombine_def]
  constructor
  · intro h
    split_ifs at h with hcond
    rcases hcond with ⟨hw, hs₁, hs₂⟩
    rcases Option.isSome_iff_exists.mp hs₁ with ⟨y, hy⟩
    simp only [hy, Option.getD_some] at hs₂
    rcases Option.isSome_iff_exists.mp hs₂ with ⟨z, hz⟩
    simp only [hy, hz, Option.getD_some, Option.some.injEq] at h
    obtain ⟨⟨-, hnc₁⟩, hev₁⟩ := evalPrefixStage_eq_some_iff.mp hy
    obtain ⟨⟨-, hnc₂⟩, hev₂⟩ := evalPrefixStage_eq_some_iff.mp hz
    exact ⟨y, z, hw, hnc₁, hev₁, hnc₂, hev₂, h⟩
  · rintro ⟨y, z, rfl, hnc₁, hev₁, hnc₂, hev₂, rfl⟩
    have hy : evalPrefixStage c₁ (stageProg s.unpair.1) x s.unpair.1 = some y :=
      evalPrefixStage_eq_some_iff.mpr ⟨⟨rfl, hnc₁⟩, hev₁⟩
    have hz : evalPrefixStage c₂ (stageProg s.unpair.2) y s.unpair.2 = some z :=
      evalPrefixStage_eq_some_iff.mpr ⟨⟨rfl, hnc₂⟩, hev₂⟩
    simp [hy, hz]

/-- Membership characterization for `Computability.chainPrefixStage`. -/
@[grind =]
lemma mem_chainPrefixStage_iff {c₁ c₂ : Nat.Partrec.Code}
    {f : List Bool × List Bool → List Bool} {w x out : List Bool} {s : ℕ} :
    out ∈ chainPrefixStage c₁ c₂ f w x s ↔
      ∃ y z : List Bool,
        stageProg s.unpair.1 ++ stageProg s.unpair.2 = w ∧
        (∀ t < s.unpair.1, ¬ StageConflicts c₁ (stageProg s.unpair.1) x t) ∧
        evalPlainStep c₁ (stageProg s.unpair.1) x s.unpair.1.unpair.1 = some y ∧
        (∀ t < s.unpair.2, ¬ StageConflicts c₂ (stageProg s.unpair.2) y t) ∧
        evalPlainStep c₂ (stageProg s.unpair.2) y s.unpair.2.unpair.1 = some z ∧
        f (y, z) = out := by
  simp only [Option.mem_def, chainPrefixStage_eq_some_iff]

/-- `Computability.chainPrefixStage c₁ c₂ f` is primitive recursive in `((w, x), s)` whenever
`f` is primitive recursive. -/
lemma primrec_chainPrefixStage (c₁ c₂ : Nat.Partrec.Code)
    {f : List Bool × List Bool → List Bool} (hf : Primrec f) :
    Primrec (fun wxs : (List Bool × List Bool) × ℕ ↦
      chainPrefixStage c₁ c₂ f wxs.1.1 wxs.1.2 wxs.2) :=
  (primrec_seqPrefixCombine hf).comp <|
    (((primrec_stageProg.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).pair
      (primrec_stageProg.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).pair
      (Primrec.fst.comp Primrec.fst)).pair
    (((primrec_evalPrefixStage_stageProg c₁).comp
        ((Primrec.snd.comp Primrec.fst).pair
          (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).pair
      ((primrec_evalPrefixStage_stageProg c₂).comp
        ((Primrec.option_getD.comp
            ((primrec_evalPrefixStage_stageProg c₁).comp
              ((Primrec.snd.comp Primrec.fst).pair
                (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))))
            (Primrec.const [])).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))))

/-- Chained prefix-free machine associated to Kleene codes `c₁`, `c₂` and combiner `f`, running
`Nat.rfindOpt` on `Computability.chainPrefixStage c₁ c₂ f w x`. -/
def chainPrefixMachine (c₁ c₂ : Nat.Partrec.Code)
    (f : List Bool × List Bool → List Bool) (w x : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (chainPrefixStage c₁ c₂ f w x)

/-- Definitional characterization of `Computability.chainPrefixMachine`. -/
lemma chainPrefixMachine_def (c₁ c₂ : Nat.Partrec.Code)
    (f : List Bool × List Bool → List Bool) (w x : List Bool) :
    chainPrefixMachine c₁ c₂ f w x = Nat.rfindOpt (chainPrefixStage c₁ c₂ f w x) := by rfl

/-- Any output `out ∈ chainPrefixStage c₁ c₂ f w x s` decomposes `w = q₁ ++ q₂` with
`y ∈ evalPrefixCode c₁ q₁ x`, `z ∈ evalPrefixCode c₂ q₂ y`, and `out = f (y, z)`. -/
lemma mem_chainPrefixStage_decomp {c₁ c₂ : Nat.Partrec.Code}
    {f : List Bool × List Bool → List Bool} {w x out : List Bool} {s : ℕ}
    (h : out ∈ chainPrefixStage c₁ c₂ f w x s) :
    ∃ q₁ q₂ y z : List Bool, w = q₁ ++ q₂ ∧
      y ∈ evalPrefixCode c₁ q₁ x ∧ z ∈ evalPrefixCode c₂ q₂ y ∧ out = f (y, z) := by
  rcases mem_chainPrefixStage_iff.mp h with ⟨y, z, hw, hnc₁, hev₁, hnc₂, hev₂, hf⟩
  have hy : y ∈ evalPrefixStage c₁ (stageProg s.unpair.1) x s.unpair.1 :=
    mem_evalPrefixStage_iff.mpr ⟨⟨rfl, hnc₁⟩, hev₁⟩
  have hz : z ∈ evalPrefixStage c₂ (stageProg s.unpair.2) y s.unpair.2 :=
    mem_evalPrefixStage_iff.mpr ⟨⟨rfl, hnc₂⟩, hev₂⟩
  exact ⟨stageProg s.unpair.1, stageProg s.unpair.2, y, z, hw.symm,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.1, hy⟩,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.2, hz⟩, hf.symm⟩

private lemma eq_parts_of_chain_decomp {c₁ c₂ : Nat.Partrec.Code} {x : List Bool}
    {q₁ r₁ y₁ q₂ r₂ y₂ : List Bool}
    (hy₁ : y₁ ∈ evalPrefixCode c₁ q₁ x) (hr₁ : (evalPrefixCode c₂ r₁ y₁).Dom)
    (hy₂ : y₂ ∈ evalPrefixCode c₁ q₂ x) (hr₂ : (evalPrefixCode c₂ r₂ y₂).Dom)
    (hpref : q₁ ++ r₁ <+: q₂ ++ r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  obtain rfl : q₁ = q₂ := eq_left_of_append_prefix_dom_evalPrefixCode hy₁.fst hy₂.fst hpref
  obtain rfl : y₁ = y₂ := Part.mem_unique hy₁ hy₂
  exact ⟨rfl, isPrefixFree_dom_evalPrefixCode c₂ y₁ r₁ hr₁ r₂ hr₂
    ((List.prefix_append_right_inj q₁).mp hpref)⟩

/-- `chainPrefixMachine c₁ c₂ f w x` outputs `out` if and only if
`chainPrefixStage c₁ c₂ f w x s` outputs `out` at some stage `s : ℕ`. -/
@[grind =]
lemma mem_chainPrefixMachine_iff {c₁ c₂ : Nat.Partrec.Code}
    {f : List Bool × List Bool → List Bool} {w x out : List Bool} :
    out ∈ chainPrefixMachine c₁ c₂ f w x ↔
      ∃ s : ℕ, out ∈ chainPrefixStage c₁ c₂ f w x s := by
  refine ⟨Nat.rfindOpt_spec, fun ⟨s, hs⟩ ↦ ?_⟩
  have hdom : (chainPrefixMachine c₁ c₂ f w x).Dom := Nat.rfindOpt_dom.mpr ⟨s, out, hs⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  obtain ⟨q₁, r₁, y₁, z₁, hw₁, hy₁, hz₁, ho₁⟩ := mem_chainPrefixStage_decomp hs
  obtain ⟨q₂, r₂, y₂, z₂, hw₂, hy₂, hz₂, ho₂⟩ := mem_chainPrefixStage_decomp hs'
  have hpref : q₁ ++ r₁ <+: q₂ ++ r₂ := by rw [← hw₁, ← hw₂]
  obtain ⟨rfl, rfl⟩ := eq_parts_of_chain_decomp hy₁ hz₁.fst hy₂ hz₂.fst hpref
  obtain rfl : y₁ = y₂ := Part.mem_unique hy₁ hy₂
  obtain rfl : z₁ = z₂ := Part.mem_unique hz₁ hz₂
  rw [ho₁, ← ho₂]
  exact Part.get_mem hdom

/-- If `y ∈ evalPrefixCode c₁ q₁ x` and `z ∈ evalPrefixCode c₂ q₂ y`, then
`f (y, z) ∈ chainPrefixMachine c₁ c₂ f (q₁ ++ q₂) x`. -/
lemma mem_chainPrefixMachine_of_mem {c₁ c₂ : Nat.Partrec.Code}
    {f : List Bool × List Bool → List Bool} {q₁ q₂ x y z : List Bool}
    (hy : y ∈ evalPrefixCode c₁ q₁ x) (hz : z ∈ evalPrefixCode c₂ q₂ y) :
    f (y, z) ∈ chainPrefixMachine c₁ c₂ f (q₁ ++ q₂) x := by
  rcases mem_evalPrefixCode_iff.mp hy with ⟨s₁, hs₁⟩
  rcases mem_evalPrefixCode_iff.mp hz with ⟨s₂, hs₂⟩
  obtain ⟨⟨hq₁, hnc₁⟩, hev₁⟩ := mem_evalPrefixStage_iff.mp hs₁
  obtain ⟨⟨hq₂, hnc₂⟩, hev₂⟩ := mem_evalPrefixStage_iff.mp hs₂
  rw [mem_chainPrefixMachine_iff]
  refine ⟨Nat.pair s₁ s₂, mem_chainPrefixStage_iff.mpr ⟨y, z, ?_⟩⟩
  simp only [Nat.unpair_pair, hq₁, hq₂, true_and, and_true]
  exact ⟨hnc₁, hev₁, hnc₂, hev₂⟩

/-- `chainPrefixMachine c₁ c₂ f` is a prefix-free machine whenever `f` is primitive recursive. -/
theorem isPrefixFreeMachine_chainPrefixMachine (c₁ c₂ : Nat.Partrec.Code)
    {f : List Bool × List Bool → List Bool} (hf : Primrec f) :
    IsPrefixFreeMachine (chainPrefixMachine c₁ c₂ f) := by
  refine ⟨Partrec.rfindOpt (primrec_chainPrefixStage c₁ c₂ hf).to_comp.to₂,
    fun x w₁ hw₁ w₂ hw₂ hpref ↦ ?_⟩
  rcases Part.dom_iff_mem.mp hw₁ with ⟨out₁, ho₁⟩
  rcases Part.dom_iff_mem.mp hw₂ with ⟨out₂, ho₂⟩
  rcases mem_chainPrefixMachine_iff.mp ho₁ with ⟨s₁, hs₁⟩
  rcases mem_chainPrefixMachine_iff.mp ho₂ with ⟨s₂, hs₂⟩
  obtain ⟨q₁, r₁, y₁, z₁, rfl, hy₁, hz₁, -⟩ := mem_chainPrefixStage_decomp hs₁
  obtain ⟨q₂, r₂, y₂, z₂, rfl, hy₂, hz₂, -⟩ := mem_chainPrefixStage_decomp hs₂
  obtain ⟨hq, hr⟩ := eq_parts_of_chain_decomp hy₁ hz₁.fst hy₂ hz₂.fst hpref
  rw [hq, hr]

end ChainedPrefixComposition

section ChainInequalitiesAndMutualInfo

/-- Chained subadditivity of conditional prefix-free Kolmogorov complexity for any primitive
recursive binary operation `f : List Bool × List Bool → List Bool`: there exists a uniform constant
`c : ℕ` such that $K(f(y, z) \mid x) \le K(y \mid x) + K(z \mid y) + c$ for all binary words
`x`, `y`, and `z`. -/
theorem prefixComplexityCond_chain_map₂_le {f : List Bool × List Bool → List Bool}
    (hf : Primrec f) :
    ∃ c : ℕ, ∀ x y z : List Bool,
      prefixComplexityCond (f (y, z)) x ≤
        prefixComplexityCond y x + prefixComplexityCond z y + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_chainPrefixMachine univPrefixCode univPrefixCode hf)
  refine ⟨c, fun x y z ↦ ?_⟩
  obtain ⟨p₁, hlen₁, hy⟩ := exists_prog_prefixComplexityCond y x
  obtain ⟨p₂, hlen₂, hz⟩ := exists_prog_prefixComplexityCond z y
  rw [← evalPrefixCode_univPrefixCode] at hy hz
  have hmem := mem_chainPrefixMachine_of_mem (f := f) hy hz
  have hle := hc (p₁ ++ p₂) (f (y, z)) x hmem
  rw [List.length_append, hlen₁, hlen₂] at hle
  exact hle

/-- Chain upper bound for unconditional prefix-free Kolmogorov complexity: there exists a uniform
constant `c : ℕ` such that $K(y) \le K(x) + K(y \mid x) + c$ for all binary words `x` and
`y`. -/
theorem prefixComplexity_le_add_cond :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexity y ≤ prefixComplexity x + prefixComplexityCond y x + c := by
  obtain ⟨c, hc⟩ := exists_prefixComplexityCond_trans
  exact ⟨c, fun x y ↦ by have h := hc y x []; simp only [prefixComplexityCond_nil] at h; omega⟩

/-- Conditional prefix-free pair chain upper bound: there exists a uniform constant `c : ℕ` such
that $K(\langle y, z \rangle_{\mathrm{sd}} \mid x) \le K(y \mid x) + K(z \mid y) + c$ for all
binary words `x`, `y`, and `z`. -/
theorem prefixComplexityCond_pairStrings_le_add_cond :
    ∃ c : ℕ, ∀ x y z : List Bool,
      prefixComplexityCond (pairStrings y z) x ≤
        prefixComplexityCond y x + prefixComplexityCond z y + c :=
  prefixComplexityCond_chain_map₂_le primrec_pairStrings

/-- Prefix-free Kolmogorov complexity upper bound for self-delimiting pairs: there exists a uniform
constant `c : ℕ` such that
$K(\langle x, y \rangle_{\mathrm{sd}}) \le K(x) + K(y \mid x) + c$ for all binary words `x` and
`y`. -/
theorem prefixComplexity_pairStrings_le_add_cond :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexity (pairStrings x y) ≤ prefixComplexity x + prefixComplexityCond y x + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_pairStrings_le_add_cond
  exact ⟨c, fun x y ↦ by simpa using hc [] x y⟩

/-- Conditioning on the empty word `[]` yields zero prefix-free mutual information. -/
@[simp, grind =]
lemma prefixMutualInfo_nil_left (y : List Bool) :
    prefixMutualInfo [] y = 0 := by
  rw [prefixMutualInfo_def, prefixComplexityCond_nil, sub_self]

/-- Prefix-free algorithmic mutual information is non-negative up to a uniform additive constant:
`∃ c : ℕ, ∀ x y : List Bool, -(c : ℤ) ≤ prefixMutualInfo x y`. -/
theorem neg_le_prefixMutualInfo :
    ∃ c : ℕ, ∀ x y : List Bool, -(c : ℤ) ≤ prefixMutualInfo x y := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_prefixComplexity
  refine ⟨c, fun x y ↦ ?_⟩
  have h := hc y x
  rw [prefixMutualInfo_def]
  omega

/-- Prefix-free algorithmic mutual information $I_K(x : y)$ is bounded above by $K(x)$ up to a
uniform additive constant: `∃ c : ℕ, ∀ x y : List Bool, prefixMutualInfo x y ≤ K(x) + c`. -/
theorem prefixMutualInfo_le_prefixComplexity_left :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixMutualInfo x y ≤ (prefixComplexity x : ℤ) + (c : ℤ) := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_add_cond
  refine ⟨c, fun x y ↦ ?_⟩
  have h := hc x y
  rw [prefixMutualInfo_def]
  omega

private def splitLenPair (n : ℕ) (z : List Bool) : Option (List Bool × List Bool) :=
  if n ≤ z.length then some (z.take n, z.drop n) else none

private lemma primrec_splitLenPair : Primrec₂ splitLenPair :=
  Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))
    (Primrec.option_some.comp (Primrec.pair Primrec.list_take Primrec.list_drop))
    (Primrec.const none)

private def parseLenPair (p : List Bool) : Option (List Bool × List Bool) :=
  match unpairStrings p with
  | none => none
  | some (b, rest) => splitLenPair (ofBits b) rest

private lemma parseLenPair_pairStrings (q₁ q₂ : List Bool) :
    parseLenPair (pairStrings q₁.length.bits (q₁ ++ q₂)) = some (q₁, q₂) := by
  simp [parseLenPair, splitLenPair]

private lemma primrec_parseLenPair : Primrec parseLenPair := by
  refine ((Primrec.option_bind₁
    (primrec_splitLenPair.comp (primrec_ofBits.comp Primrec.fst) Primrec.snd)).comp
    primrec_unpairStrings).of_eq fun p ↦ ?_
  simp only [parseLenPair]
  rcases unpairStrings p with _ | ⟨b, r⟩ <;> rfl

private lemma isPlainMachine_chainParse
    {parse : List Bool → Option (List Bool × List Bool)} (hp : Primrec parse) :
    IsPlainMachine (fun p x ↦ (Part.ofOption (parse p)).bind fun q ↦
      (univPlainMachine q.1 x).bind fun y ↦ univPlainMachine q.2 y) := by
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hparse : Partrec (fun px : List Bool × List Bool ↦ Part.ofOption (parse px.1)) :=
    (hp.to_comp.comp fst).ofOption
  have hstep₁ :
      Partrec (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦
        univPlainMachine a.2.1 a.1.2) :=
    Partrec₂.comp hU (fst.comp snd) (snd.comp fst)
  have hstep₂ :
      Partrec (fun b : ((List Bool × List Bool) × (List Bool × List Bool)) × List Bool ↦
        univPlainMachine b.1.2.2 b.2) :=
    Partrec₂.comp hU (snd.comp (snd.comp fst)) snd
  exact isPlainMachine_iff.mpr (Partrec.bind hparse (Partrec.bind hstep₁ hstep₂.to₂).to₂)

private lemma length_pairStrings_bits_append_le (q₁ q₂ : List Bool) :
    (pairStrings q₁.length.bits (q₁ ++ q₂)).length ≤
      q₁.length + q₂.length + 2 * Nat.log2 q₁.length + 3 := by
  have hlen : (pairStrings q₁.length.bits (q₁ ++ q₂)).length =
      2 * q₁.length.bits.length + q₁.length + q₂.length + 1 := by
    simp only [length_pairStrings, List.length_append]
    omega
  have hbits := length_bits_le_log2_add_one q₁.length
  omega

/-- Conditional plain Kolmogorov complexity chain inequality with logarithmic length-delimiter
overhead: there exists a uniform constant `c : ℕ` such that
$C(z \mid x) \le C(y \mid x) + C(z \mid y) + 2\lfloor \log_2 C(y \mid x) \rfloor + c$ for all
binary words `x`, `y`, and `z`. -/
theorem plainComplexityCond_le_add_two_log2_cond :
    ∃ c : ℕ, ∀ x y z : List Bool,
      plainComplexityCond z x ≤
        plainComplexityCond y x + plainComplexityCond z y +
          2 * Nat.log2 (plainComplexityCond y x) + c := by
  let M : List Bool → List Bool →. List Bool :=
    fun p x ↦ (Part.ofOption (parseLenPair p)).bind fun q ↦
      (univPlainMachine q.1 x).bind fun y ↦
        univPlainMachine q.2 y
  have hM : IsPlainMachine M := isPlainMachine_chainParse primrec_parseLenPair
  obtain ⟨cM, hcM⟩ := plainComplexityCond_le_of_isPlainMachine hM
  refine ⟨cM + 3, fun x y z ↦ ?_⟩
  let q₁ := minPlainProg y x
  let q₂ := minPlainProg z y
  let p := pairStrings q₁.length.bits (q₁ ++ q₂)
  have hmem : z ∈ M p x := by
    simp only [M, Part.mem_bind_iff, Part.mem_ofOption]
    exact ⟨(q₁, q₂), parseLenPair_pairStrings q₁ q₂, y,
      mem_univPlainMachine_minPlainProg y x, mem_univPlainMachine_minPlainProg z y⟩
  have hle := hcM p z x hmem
  have hplen : p.length ≤
      plainComplexityCond y x + plainComplexityCond z y +
        2 * Nat.log2 (plainComplexityCond y x) + 3 := by
    simpa [p, q₁, q₂, length_minPlainProg] using length_pairStrings_bits_append_le q₁ q₂
  omega

/-- Conditional plain Kolmogorov complexity chain inequality with doubled intermediate complexity:
there exists a uniform constant `c : ℕ` such that
$C(z \mid x) \le 2\,C(y \mid x) + C(z \mid y) + c$ for all binary words `x`, `y`, and `z`. -/
theorem plainComplexityCond_le_two_mul_add_cond :
    ∃ c : ℕ, ∀ x y z : List Bool,
      plainComplexityCond z x ≤
        2 * plainComplexityCond y x + plainComplexityCond z y + c := by
  let M : List Bool → List Bool →. List Bool :=
    fun p x ↦ (Part.ofOption (unpairStrings p)).bind fun q ↦
      (univPlainMachine q.1 x).bind fun y ↦
        univPlainMachine q.2 y
  have hM : IsPlainMachine M := isPlainMachine_chainParse primrec_unpairStrings
  obtain ⟨cM, hcM⟩ := plainComplexityCond_le_of_isPlainMachine hM
  refine ⟨cM + 1, fun x y z ↦ ?_⟩
  let q₁ := minPlainProg y x
  let q₂ := minPlainProg z y
  let p := pairStrings q₁ q₂
  have hmem : z ∈ M p x := by
    simp only [M, p, Part.mem_bind_iff, Part.mem_ofOption]
    exact ⟨(q₁, q₂), unpairStrings_pairStrings q₁ q₂, y,
      mem_univPlainMachine_minPlainProg y x, mem_univPlainMachine_minPlainProg z y⟩
  have hle := hcM p z x hmem
  simp only [p, q₁, q₂, length_pairStrings, length_minPlainProg] at hle
  omega

end ChainInequalitiesAndMutualInfo

section PartrecComputationConservation

/-- Partial recursive output post-composition never increases conditional plain Kolmogorov
complexity by more than a uniform additive constant: for any `f : List Bool →. List Bool` with
`Partrec f`, there exists `c : ℕ` such that `z ∈ f x` implies `C(z ∣ y) ≤ C(x ∣ y) + c`. -/
theorem plainComplexityCond_partrec_map_le {f : List Bool →. List Bool} (hf : Partrec f) :
    ∃ c : ℕ, ∀ x z y : List Bool, z ∈ f x →
      plainComplexityCond z y ≤ plainComplexityCond x y + c := by
  have hM : IsPlainMachine (fun p y ↦ (univPlainMachine p y).bind f) :=
    isPlainMachine_iff.mpr
      (Partrec.bind (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
        (hf.comp snd).to₂)
  obtain ⟨c, hc⟩ := plainComplexityCond_le_of_isPlainMachine hM
  refine ⟨c, fun x z y hzx ↦ ?_⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_plainComplexityCond x y
  exact (hc p z y (Part.mem_bind_iff.mpr ⟨x, hx, hzx⟩)).trans (by omega)

/-- Partial recursive output post-composition never increases conditional prefix-free Kolmogorov
complexity by more than a uniform additive constant: for any `f : List Bool →. List Bool` with
`Partrec f`, there exists `c : ℕ` such that `z ∈ f x` implies `K(z ∣ y) ≤ K(x ∣ y) + c`. -/
theorem prefixComplexityCond_partrec_map_le {f : List Bool →. List Bool} (hf : Partrec f) :
    ∃ c : ℕ, ∀ x z y : List Bool, z ∈ f x →
      prefixComplexityCond z y ≤ prefixComplexityCond x y + c := by
  have hM : IsPrefixFreeMachine (fun p y ↦ (univPrefixMachine p y).bind f) :=
    isPrefixFreeMachine_iff.mpr
      ⟨isPlainMachine_iff.mpr
        (Partrec.bind (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
          (hf.comp snd).to₂),
        fun y ↦ (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom y).anti
          (fun _ h ↦ h.fst)⟩
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hM
  refine ⟨c, fun x z y hzx ↦ ?_⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_prefixComplexityCond x y
  exact (hc p z y (Part.mem_bind_iff.mpr ⟨x, hx, hzx⟩)).trans (by omega)

/-- Partial recursive conditioning transformation cannot reduce conditional plain Kolmogorov
complexity by more than a uniform additive constant: for any `f : List Bool →. List Bool` with
`Partrec f`, there exists `c : ℕ` such that `z ∈ f y` implies `C(x ∣ y) ≤ C(x ∣ z) + c`. -/
theorem plainComplexityCond_le_partrec_cond {f : List Bool →. List Bool} (hf : Partrec f) :
    ∃ c : ℕ, ∀ x y z : List Bool, z ∈ f y →
      plainComplexityCond x y ≤ plainComplexityCond x z + c := by
  have hM : IsPlainMachine (fun p y ↦ (f y).bind fun z ↦ univPlainMachine p z) :=
    isPlainMachine_iff.mpr
      (Partrec.bind (hf.comp snd)
        (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
          (fst.comp fst) snd).to₂)
  obtain ⟨c, hc⟩ := plainComplexityCond_le_of_isPlainMachine hM
  refine ⟨c, fun x y z hzy ↦ ?_⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_plainComplexityCond x z
  exact (hc p x y (Part.mem_bind_iff.mpr ⟨z, hzy, hx⟩)).trans (by omega)

/-- Partial recursive conditioning transformation cannot reduce conditional prefix-free Kolmogorov
complexity by more than a uniform additive constant: for any `f : List Bool →. List Bool` with
`Partrec f`, there exists `c : ℕ` such that `z ∈ f y` implies `K(x ∣ y) ≤ K(x ∣ z) + c`. -/
theorem prefixComplexityCond_le_partrec_cond {f : List Bool →. List Bool} (hf : Partrec f) :
    ∃ c : ℕ, ∀ x y z : List Bool, z ∈ f y →
      prefixComplexityCond x y ≤ prefixComplexityCond x z + c := by
  have hM : IsPrefixFreeMachine (fun p y ↦ (f y).bind fun z ↦ univPrefixMachine p z) := by
    refine isPrefixFreeMachine_iff.mpr
      ⟨isPlainMachine_iff.mpr
        (Partrec.bind (hf.comp snd)
          (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
            (fst.comp fst) snd).to₂),
        fun y p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
    rcases Part.dom_iff_mem.mp hp₁ with ⟨x₁, hx₁⟩
    rcases Part.mem_bind_iff.mp hx₁ with ⟨z₁, hz₁, hpx₁⟩
    rcases Part.dom_iff_mem.mp hp₂ with ⟨x₂, hx₂⟩
    rcases Part.mem_bind_iff.mp hx₂ with ⟨z₂, hz₂, hpx₂⟩
    obtain rfl : z₁ = z₂ := Part.mem_unique hz₁ hz₂
    exact isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom z₁
      p₁ hpx₁.fst p₂ hpx₂.fst hpref
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hM
  refine ⟨c, fun x y z hzy ↦ ?_⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_prefixComplexityCond x z
  exact (hc p x y (Part.mem_bind_iff.mpr ⟨z, hzy, hx⟩)).trans (by omega)

private lemma primrec_compPairCombine (cM : Nat.Partrec.Code) :
    Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
        ((Option (List Bool) × Option (List Bool)) × ℕ) ↦
      if a.1.1.1 ++ a.1.1.2 = a.1.2 ∧ a.2.1.1.isSome ∧ a.2.1.2.isSome then
        evalPlainStep cM (a.2.1.1.getD []) (a.2.1.2.getD []) a.2.2
      else
        none) := by
  have hq₁ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      ((Option (List Bool) × Option (List Bool)) × ℕ) ↦ a.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hq₂ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      ((Option (List Bool) × Option (List Bool)) × ℕ) ↦ a.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hw : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      ((Option (List Bool) × Option (List Bool)) × ℕ) ↦ a.1.2) :=
    Primrec.snd.comp Primrec.fst
  have ho₁ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      ((Option (List Bool) × Option (List Bool)) × ℕ) ↦ a.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have ho₂ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      ((Option (List Bool) × Option (List Bool)) × ℕ) ↦ a.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hk : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      ((Option (List Bool) × Option (List Bool)) × ℕ) ↦ a.2.2) :=
    Primrec.snd.comp Primrec.snd
  have heq : PrimrecPred (fun a : ((List Bool × List Bool) × List Bool) ×
      ((Option (List Bool) × Option (List Bool)) × ℕ) ↦ a.1.1.1 ++ a.1.1.2 = a.1.2) :=
    Primrec.eq.comp (Primrec.list_append.comp hq₁ hq₂) hw
  have his₁ : PrimrecPred (fun a : ((List Bool × List Bool) × List Bool) ×
      ((Option (List Bool) × Option (List Bool)) × ℕ) ↦ a.2.1.1.isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp ho₁) (Primrec.const true)
  have his₂ : PrimrecPred (fun a : ((List Bool × List Bool) × List Bool) ×
      ((Option (List Bool) × Option (List Bool)) × ℕ) ↦ a.2.1.2.isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp ho₂) (Primrec.const true)
  have heval : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      ((Option (List Bool) × Option (List Bool)) × ℕ) ↦
      evalPlainStep cM (a.2.1.1.getD []) (a.2.1.2.getD []) a.2.2) :=
    (primrec_evalPlainStep_code cM).comp <|
      ((Primrec.option_getD.comp ho₁ (Primrec.const [])).pair
        (Primrec.option_getD.comp ho₂ (Primrec.const []))).pair hk
  exact Primrec.ite (heq.and (his₁.and his₂)) heval (Primrec.const none)

/-- Stage evaluator running two independent prefix-free descriptions `c₁`, `c₂` conditioned on `y`
and feeding their outputs `(p, u)` into Kleene code `cM` for `s.unpair.2.unpair.2` steps. -/
def compPairPrefixStage (c₁ c₂ cM : Nat.Partrec.Code)
    (w y : List Bool) (s : ℕ) : Option (List Bool) :=
  if stageProg s.unpair.1 ++ stageProg s.unpair.2.unpair.1 = w ∧
      (evalPrefixStage c₁ (stageProg s.unpair.1) y s.unpair.1).isSome ∧
      (evalPrefixStage c₂ (stageProg s.unpair.2.unpair.1) y s.unpair.2.unpair.1).isSome then
    evalPlainStep cM
      ((evalPrefixStage c₁ (stageProg s.unpair.1) y s.unpair.1).getD [])
      ((evalPrefixStage c₂ (stageProg s.unpair.2.unpair.1) y s.unpair.2.unpair.1).getD [])
      s.unpair.2.unpair.2
  else
    none

/-- Definitional characterization of `Computability.compPairPrefixStage`. -/
lemma compPairPrefixStage_def (c₁ c₂ cM : Nat.Partrec.Code)
    (w y : List Bool) (s : ℕ) :
    compPairPrefixStage c₁ c₂ cM w y s =
      if stageProg s.unpair.1 ++ stageProg s.unpair.2.unpair.1 = w ∧
          (evalPrefixStage c₁ (stageProg s.unpair.1) y s.unpair.1).isSome ∧
          (evalPrefixStage c₂ (stageProg s.unpair.2.unpair.1) y s.unpair.2.unpair.1).isSome then
        evalPlainStep cM
          ((evalPrefixStage c₁ (stageProg s.unpair.1) y s.unpair.1).getD [])
          ((evalPrefixStage c₂ (stageProg s.unpair.2.unpair.1) y s.unpair.2.unpair.1).getD [])
          s.unpair.2.unpair.2
      else
        none := by rfl

/-- `compPairPrefixStage c₁ c₂ cM w y s` equals `some out` if and only if
`stageProg s.unpair.1 ++ stageProg s.unpair.2.unpair.1 = w`, the two conflict-trimmed prefix
stages output `p` and `u`, and `evalPlainStep cM p u s.unpair.2.unpair.2 = some out`. -/
@[simp, grind =]
lemma compPairPrefixStage_eq_some_iff {c₁ c₂ cM : Nat.Partrec.Code}
    {w y out : List Bool} {s : ℕ} :
    compPairPrefixStage c₁ c₂ cM w y s = some out ↔
      ∃ p u : List Bool,
        stageProg s.unpair.1 ++ stageProg s.unpair.2.unpair.1 = w ∧
        (∀ t < s.unpair.1, ¬ StageConflicts c₁ (stageProg s.unpair.1) y t) ∧
        evalPlainStep c₁ (stageProg s.unpair.1) y s.unpair.1.unpair.1 = some p ∧
        (∀ t < s.unpair.2.unpair.1,
          ¬ StageConflicts c₂ (stageProg s.unpair.2.unpair.1) y t) ∧
        evalPlainStep c₂ (stageProg s.unpair.2.unpair.1) y
          s.unpair.2.unpair.1.unpair.1 = some u ∧
        evalPlainStep cM p u s.unpair.2.unpair.2 = some out := by
  rw [compPairPrefixStage_def]
  constructor
  · intro h
    split_ifs at h with hcond
    rcases hcond with ⟨hw, hs₁, hs₂⟩
    rcases Option.isSome_iff_exists.mp hs₁ with ⟨p, hp⟩
    rcases Option.isSome_iff_exists.mp hs₂ with ⟨u, hu⟩
    simp only [hp, hu, Option.getD_some] at h
    obtain ⟨⟨-, hnc₁⟩, hev₁⟩ := evalPrefixStage_eq_some_iff.mp hp
    obtain ⟨⟨-, hnc₂⟩, hev₂⟩ := evalPrefixStage_eq_some_iff.mp hu
    exact ⟨p, u, hw, hnc₁, hev₁, hnc₂, hev₂, h⟩
  · rintro ⟨p, u, hw, hnc₁, hev₁, hnc₂, hev₂, hout⟩
    have hp : evalPrefixStage c₁ (stageProg s.unpair.1) y s.unpair.1 = some p :=
      evalPrefixStage_eq_some_iff.mpr ⟨⟨rfl, hnc₁⟩, hev₁⟩
    have hu :
        evalPrefixStage c₂ (stageProg s.unpair.2.unpair.1) y s.unpair.2.unpair.1 = some u :=
      evalPrefixStage_eq_some_iff.mpr ⟨⟨rfl, hnc₂⟩, hev₂⟩
    simp only [hp, hu, hw, Option.isSome_some, and_self, ↓reduceIte, Option.getD_some, hout]

/-- Membership characterization for `Computability.compPairPrefixStage`. -/
@[grind =]
lemma mem_compPairPrefixStage_iff {c₁ c₂ cM : Nat.Partrec.Code}
    {w y out : List Bool} {s : ℕ} :
    out ∈ compPairPrefixStage c₁ c₂ cM w y s ↔
      ∃ p u : List Bool,
        stageProg s.unpair.1 ++ stageProg s.unpair.2.unpair.1 = w ∧
        (∀ t < s.unpair.1, ¬ StageConflicts c₁ (stageProg s.unpair.1) y t) ∧
        evalPlainStep c₁ (stageProg s.unpair.1) y s.unpair.1.unpair.1 = some p ∧
        (∀ t < s.unpair.2.unpair.1,
          ¬ StageConflicts c₂ (stageProg s.unpair.2.unpair.1) y t) ∧
        evalPlainStep c₂ (stageProg s.unpair.2.unpair.1) y
          s.unpair.2.unpair.1.unpair.1 = some u ∧
        evalPlainStep cM p u s.unpair.2.unpair.2 = some out := by
  simp only [Option.mem_def, compPairPrefixStage_eq_some_iff]

/-- `Computability.compPairPrefixStage c₁ c₂ cM` is primitive recursive in `((w, y), s)`. -/
lemma primrec_compPairPrefixStage (c₁ c₂ cM : Nat.Partrec.Code) :
    Primrec (fun wys : (List Bool × List Bool) × ℕ ↦
      compPairPrefixStage c₁ c₂ cM wys.1.1 wys.1.2 wys.2) :=
  (primrec_compPairCombine cM).comp <|
    (((primrec_stageProg.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).pair
      (primrec_stageProg.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
          (Primrec.unpair.comp Primrec.snd)))))).pair
      (Primrec.fst.comp Primrec.fst)).pair
    ((((primrec_evalPrefixStage_stageProg c₁).comp
        ((Primrec.snd.comp Primrec.fst).pair
          (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).pair
      ((primrec_evalPrefixStage_stageProg c₂).comp
        ((Primrec.snd.comp Primrec.fst).pair
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
            (Primrec.unpair.comp Primrec.snd))))))).pair
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
        (Primrec.unpair.comp Primrec.snd)))))

/-- Prefix-free machine feeding two independent prefix-free descriptions on `(c₁, c₂)` conditioned
on `y` into a partial recursive binary computation encoded by Kleene code `cM`. -/
def compPairPrefixMachine (c₁ c₂ cM : Nat.Partrec.Code)
    (w y : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (compPairPrefixStage c₁ c₂ cM w y)

/-- Definitional characterization of `Computability.compPairPrefixMachine`. -/
lemma compPairPrefixMachine_def (c₁ c₂ cM : Nat.Partrec.Code)
    (w y : List Bool) :
    compPairPrefixMachine c₁ c₂ cM w y =
      Nat.rfindOpt (compPairPrefixStage c₁ c₂ cM w y) := by rfl

/-- Any output `out ∈ compPairPrefixStage c₁ c₂ cM w y s` decomposes `w = q₁ ++ q₂` with
`p ∈ evalPrefixCode c₁ q₁ y`, `u ∈ evalPrefixCode c₂ q₂ y`, and `out ∈ evalPlainCode cM p u`. -/
lemma mem_compPairPrefixStage_decomp {c₁ c₂ cM : Nat.Partrec.Code}
    {w y out : List Bool} {s : ℕ}
    (h : out ∈ compPairPrefixStage c₁ c₂ cM w y s) :
    ∃ q₁ q₂ p u : List Bool, w = q₁ ++ q₂ ∧
      p ∈ evalPrefixCode c₁ q₁ y ∧ u ∈ evalPrefixCode c₂ q₂ y ∧
      out ∈ evalPlainCode cM p u := by
  rcases mem_compPairPrefixStage_iff.mp h with ⟨p, u, hw, hnc₁, hev₁, hnc₂, hev₂, hout⟩
  have hp : p ∈ evalPrefixStage c₁ (stageProg s.unpair.1) y s.unpair.1 :=
    mem_evalPrefixStage_iff.mpr ⟨⟨rfl, hnc₁⟩, hev₁⟩
  have hu : u ∈ evalPrefixStage c₂ (stageProg s.unpair.2.unpair.1) y s.unpair.2.unpair.1 :=
    mem_evalPrefixStage_iff.mpr ⟨⟨rfl, hnc₂⟩, hev₂⟩
  exact ⟨stageProg s.unpair.1, stageProg s.unpair.2.unpair.1, p, u, hw.symm,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.1, hp⟩,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.2.unpair.1, hu⟩,
    mem_evalPlainCode_of_mem_evalPlainStep (Option.mem_def.mpr hout)⟩

/-- `compPairPrefixMachine c₁ c₂ cM w y` outputs `out` if and only if
`compPairPrefixStage c₁ c₂ cM w y s` outputs `out` at some stage `s : ℕ`. -/
@[grind =]
lemma mem_compPairPrefixMachine_iff {c₁ c₂ cM : Nat.Partrec.Code}
    {w y out : List Bool} :
    out ∈ compPairPrefixMachine c₁ c₂ cM w y ↔
      ∃ s : ℕ, out ∈ compPairPrefixStage c₁ c₂ cM w y s := by
  refine ⟨Nat.rfindOpt_spec, fun ⟨s, hs⟩ ↦ ?_⟩
  have hdom : (compPairPrefixMachine c₁ c₂ cM w y).Dom := Nat.rfindOpt_dom.mpr ⟨s, out, hs⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  obtain ⟨q₁, r₁, p₁, u₁, hw₁, hp₁, hu₁, ho₁⟩ := mem_compPairPrefixStage_decomp hs
  obtain ⟨q₂, r₂, p₂, u₂, hw₂, hp₂, hu₂, ho₂⟩ := mem_compPairPrefixStage_decomp hs'
  have hpref : q₁ ++ r₁ <+: q₂ ++ r₂ := by rw [← hw₁, ← hw₂]
  obtain rfl : q₁ = q₂ := eq_left_of_append_prefix_dom_evalPrefixCode hp₁.fst hp₂.fst hpref
  obtain rfl : r₁ = r₂ :=
    eq_right_of_append_prefix_dom_evalPrefixCode hp₁.fst hu₁.fst hp₂.fst hu₂.fst hpref
  obtain rfl : p₁ = p₂ := Part.mem_unique hp₁ hp₂
  obtain rfl : u₁ = u₂ := Part.mem_unique hu₁ hu₂
  rw [Part.mem_unique ho₁ ho₂]
  exact Part.get_mem hdom

/-- If `p ∈ evalPrefixCode c₁ q₁ y`, `u ∈ evalPrefixCode c₂ q₂ y`, and
`out ∈ evalPlainCode cM p u`, then `out ∈ compPairPrefixMachine c₁ c₂ cM (q₁ ++ q₂) y`. -/
lemma mem_compPairPrefixMachine_of_mem {c₁ c₂ cM : Nat.Partrec.Code}
    {q₁ q₂ y p u out : List Bool}
    (hp : p ∈ evalPrefixCode c₁ q₁ y) (hu : u ∈ evalPrefixCode c₂ q₂ y)
    (hout : out ∈ evalPlainCode cM p u) :
    out ∈ compPairPrefixMachine c₁ c₂ cM (q₁ ++ q₂) y := by
  rcases mem_evalPrefixCode_iff.mp hp with ⟨s₁, hs₁⟩
  rcases mem_evalPrefixCode_iff.mp hu with ⟨s₂, hs₂⟩
  rcases exists_mem_evalPlainStep_of_mem_evalPlainCode hout with ⟨k, hk⟩
  obtain ⟨⟨hq₁, hnc₁⟩, hev₁⟩ := mem_evalPrefixStage_iff.mp hs₁
  obtain ⟨⟨hq₂, hnc₂⟩, hev₂⟩ := mem_evalPrefixStage_iff.mp hs₂
  rw [Option.mem_def] at hk
  rw [mem_compPairPrefixMachine_iff]
  refine ⟨Nat.pair s₁ (Nat.pair s₂ k), mem_compPairPrefixStage_iff.mpr ⟨p, u, ?_⟩⟩
  simp only [Nat.unpair_pair, hq₁, hq₂, true_and]
  exact ⟨hnc₁, hev₁, hnc₂, hev₂, hk⟩

/-- `compPairPrefixMachine c₁ c₂ cM` is a prefix-free machine for any Kleene codes
`c₁ c₂ cM : Nat.Partrec.Code`. -/
theorem isPrefixFreeMachine_compPairPrefixMachine (c₁ c₂ cM : Nat.Partrec.Code) :
    IsPrefixFreeMachine (compPairPrefixMachine c₁ c₂ cM) := by
  refine ⟨Partrec.rfindOpt (primrec_compPairPrefixStage c₁ c₂ cM).to_comp.to₂,
    fun y w₁ hw₁ w₂ hw₂ hpref ↦ ?_⟩
  rcases Part.dom_iff_mem.mp hw₁ with ⟨out₁, ho₁⟩
  rcases Part.dom_iff_mem.mp hw₂ with ⟨out₂, ho₂⟩
  rcases mem_compPairPrefixMachine_iff.mp ho₁ with ⟨s₁, hs₁⟩
  rcases mem_compPairPrefixMachine_iff.mp ho₂ with ⟨s₂, hs₂⟩
  obtain ⟨q₁, r₁, p₁, u₁, rfl, hp₁, hu₁, -⟩ := mem_compPairPrefixStage_decomp hs₁
  obtain ⟨q₂, r₂, p₂, u₂, rfl, hp₂, hu₂, -⟩ := mem_compPairPrefixStage_decomp hs₂
  rw [eq_left_of_append_prefix_dom_evalPrefixCode hp₁.fst hp₂.fst hpref,
    eq_right_of_append_prefix_dom_evalPrefixCode hp₁.fst hu₁.fst hp₂.fst hu₂.fst hpref]

/-- Information conservation for conditional prefix-free Kolmogorov complexity under two-input
partial recursive computation (`Partrec₂ M`): there exists a constant `c_M : ℕ` depending only on
`M` such that `out ∈ M p u` implies `K(out ∣ y) ≤ K(p ∣ y) + K(u ∣ y) + c_M`. -/
theorem prefixComplexityCond_partrec₂_le
    {M : List Bool → List Bool →. List Bool} (hM : Partrec₂ M) :
    ∃ c_M : ℕ, ∀ p u out y : List Bool, out ∈ M p u →
      prefixComplexityCond out y ≤
        prefixComplexityCond p y + prefixComplexityCond u y + c_M := by
  obtain ⟨cM, hcM⟩ := exists_evalPlainCode_eq (isPlainMachine_iff.mpr hM)
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_compPairPrefixMachine univPrefixCode univPrefixCode cM)
  refine ⟨c, fun p u out y hout ↦ ?_⟩
  obtain ⟨q₁, hlen₁, hp⟩ := exists_prog_prefixComplexityCond p y
  obtain ⟨q₂, hlen₂, hu⟩ := exists_prog_prefixComplexityCond u y
  rw [← evalPrefixCode_univPrefixCode] at hp hu
  rw [← hcM] at hout
  have hmem := mem_compPairPrefixMachine_of_mem hp hu hout
  have hle := hc (q₁ ++ q₂) out y hmem
  rw [List.length_append, hlen₁, hlen₂] at hle
  exact hle

/-- Information conservation for unconditional prefix-free Kolmogorov complexity under two-input
partial recursive computation (`Partrec₂ M`): there exists a constant `c_M : ℕ` such that
`out ∈ M p u` implies `K(out) ≤ K(p) + K(u) + c_M`. -/
theorem prefixComplexity_partrec₂_le
    {M : List Bool → List Bool →. List Bool} (hM : Partrec₂ M) :
    ∃ c_M : ℕ, ∀ p u out : List Bool, out ∈ M p u →
      prefixComplexity out ≤ prefixComplexity p + prefixComplexity u + c_M := by
  obtain ⟨c_M, hc⟩ := prefixComplexityCond_partrec₂_le hM
  exact ⟨c_M, fun p u out hout ↦ by simpa using hc p u out [] hout⟩

private lemma isPlainMachine_compPairParse
    {parse : List Bool → Option (List Bool × List Bool)} (hp : Primrec parse)
    {M : List Bool → List Bool →. List Bool} (hM : Partrec₂ M) :
    IsPlainMachine (fun w y ↦ (Part.ofOption (parse w)).bind fun q ↦
      (univPlainMachine q.1 y).bind fun p ↦
        (univPlainMachine q.2 y).bind fun u ↦ M p u) := by
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hparse : Partrec (fun wy : List Bool × List Bool ↦ Part.ofOption (parse wy.1)) :=
    (hp.to_comp.comp fst).ofOption
  have hstep₁ :
      Partrec (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦
        univPlainMachine a.2.1 a.1.2) :=
    Partrec₂.comp hU (fst.comp snd) (snd.comp fst)
  have hstep₂ :
      Partrec (fun b : ((List Bool × List Bool) × (List Bool × List Bool)) × List Bool ↦
        (univPlainMachine b.1.2.2 b.1.1.2).bind fun u ↦ M b.2 u) :=
    Partrec.bind
      (Partrec₂.comp hU (snd.comp (snd.comp fst)) (snd.comp (fst.comp fst)))
      (Partrec₂.comp hM (snd.comp fst) snd).to₂
  exact isPlainMachine_iff.mpr (Partrec.bind hparse (Partrec.bind hstep₁ hstep₂.to₂).to₂)

/-- Information conservation for conditional plain Kolmogorov complexity under two-input partial
recursive computation (`Partrec₂ M`) with logarithmic delimiter overhead: there exists `c_M : ℕ`
such that `out ∈ M p u` implies `C(out ∣ y) ≤ C(p ∣ y) + C(u ∣ y) + 2⌊log₂ C(p ∣ y)⌋ + c_M`. -/
theorem plainComplexityCond_partrec₂_log2_le
    {M : List Bool → List Bool →. List Bool} (hM : Partrec₂ M) :
    ∃ c_M : ℕ, ∀ p u out y : List Bool, out ∈ M p u →
      plainComplexityCond out y ≤
        plainComplexityCond p y + plainComplexityCond u y +
          2 * Nat.log2 (plainComplexityCond p y) + c_M := by
  let N : List Bool → List Bool →. List Bool :=
    fun w y ↦ (Part.ofOption (parseLenPair w)).bind fun q ↦
      (univPlainMachine q.1 y).bind fun p ↦
        (univPlainMachine q.2 y).bind fun u ↦
          M p u
  have hN : IsPlainMachine N := isPlainMachine_compPairParse primrec_parseLenPair hM
  obtain ⟨cN, hcN⟩ := plainComplexityCond_le_of_isPlainMachine hN
  refine ⟨cN + 3, fun p u out y hout ↦ ?_⟩
  let q₁ := minPlainProg p y
  let q₂ := minPlainProg u y
  let w := pairStrings q₁.length.bits (q₁ ++ q₂)
  have hmem : out ∈ N w y := by
    simp only [N, Part.mem_bind_iff, Part.mem_ofOption]
    exact ⟨(q₁, q₂), parseLenPair_pairStrings q₁ q₂, p,
      mem_univPlainMachine_minPlainProg p y, u,
      mem_univPlainMachine_minPlainProg u y, hout⟩
  have hle := hcN w out y hmem
  have hwlen : w.length ≤
      plainComplexityCond p y + plainComplexityCond u y +
        2 * Nat.log2 (plainComplexityCond p y) + 3 := by
    simpa [w, q₁, q₂, length_minPlainProg] using length_pairStrings_bits_append_le q₁ q₂
  omega

/-- Information conservation for conditional plain Kolmogorov complexity under two-input partial
recursive computation (`Partrec₂ M`): there exists `c_M : ℕ` such that `out ∈ M p u` implies
`C(out ∣ y) ≤ 2 * C(p ∣ y) + C(u ∣ y) + c_M`. -/
theorem plainComplexityCond_partrec₂_le
    {M : List Bool → List Bool →. List Bool} (hM : Partrec₂ M) :
    ∃ c_M : ℕ, ∀ p u out y : List Bool, out ∈ M p u →
      plainComplexityCond out y ≤
        2 * plainComplexityCond p y + plainComplexityCond u y + c_M := by
  let N : List Bool → List Bool →. List Bool :=
    fun w y ↦ (Part.ofOption (unpairStrings w)).bind fun q ↦
      (univPlainMachine q.1 y).bind fun p ↦
        (univPlainMachine q.2 y).bind fun u ↦
          M p u
  have hN : IsPlainMachine N := isPlainMachine_compPairParse primrec_unpairStrings hM
  obtain ⟨cN, hcN⟩ := plainComplexityCond_le_of_isPlainMachine hN
  refine ⟨cN + 1, fun p u out y hout ↦ ?_⟩
  let q₁ := minPlainProg p y
  let q₂ := minPlainProg u y
  let w := pairStrings q₁ q₂
  have hmem : out ∈ N w y := by
    simp only [N, w, Part.mem_bind_iff, Part.mem_ofOption]
    exact ⟨(q₁, q₂), unpairStrings_pairStrings q₁ q₂, p,
      mem_univPlainMachine_minPlainProg p y, u,
      mem_univPlainMachine_minPlainProg u y, hout⟩
  have hle := hcN w out y hmem
  simp only [w, q₁, q₂, length_pairStrings, length_minPlainProg] at hle
  omega

/-- Information conservation for unconditional plain Kolmogorov complexity under two-input partial
recursive computation (`Partrec₂ M`): there exists `c_M : ℕ` such that `out ∈ M p u` implies
`C(out) ≤ 2 * C(p) + C(u) + c_M`. -/
theorem plainComplexity_partrec₂_le
    {M : List Bool → List Bool →. List Bool} (hM : Partrec₂ M) :
    ∃ c_M : ℕ, ∀ p u out : List Bool, out ∈ M p u →
      plainComplexity out ≤ 2 * plainComplexity p + plainComplexity u + c_M := by
  obtain ⟨c_M, hc⟩ := plainComplexityCond_partrec₂_le hM
  exact ⟨c_M, fun p u out hout ↦ by simpa using hc p u out [] hout⟩

end PartrecComputationConservation

end Computability

end
