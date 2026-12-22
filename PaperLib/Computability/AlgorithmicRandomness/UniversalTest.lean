module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.KolmogorovComplexity.PrefixMachine

import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.RE

/-!
# Universal Martin-Löf Test and Solovay's Characterization of Randomness

This module establishes Kleene-index and positive-level presentations of Martin-Löf tests, shift
and cofinite-modification invariance of Martin-Löf randomness, Martin-Löf's explicit universal
test via stage-trimmed effective enumeration, and Solovay's series-bounded characterization of
Martin-Löf randomness on binary Cantor space `ℕ → Bool`:

- Kleene-code presentation `Computability.isUniformCEOpenSeq_iff_exists_computable_code` via
  `Nat.Partrec.Code.curry`, positive-level (`m ≥ 1`) test characterization
  `Computability.isMartinLofRandom_iff_forall_pos_test`, and coordinate-shift and
  cofinite-modification invariance (`Computability.IsMartinLofRandom.shift`,
  `Computability.isMartinLofRandom_shift_iff`, `Computability.isMartinLofRandom_congr_atTop`).
- Primitive-recursive dyadic measure-trimmed stage lists `Computability.trimmedStageList`, stage
  open sets `Computability.trimmedOpenSet`, and the universal Martin-Löf test
  `Computability.universalMLTest` dominating every Martin-Löf test up to an additive shift
  (`Computability.isMartinLofTest_universalMLTest`,
  `Computability.subset_universalMLTest_of_isMartinLofTest`,
  `Computability.isMartinLofRandom_iff_not_mem_universalMLTest`).
- Solovay tests `Computability.IsSolovayTest`, infinitely-often capture
  `Computability.CapturesSolovay`, Solovay's equivalence theorem
  `Computability.isMartinLofRandom_iff_forall_solovay`, and c.e. dyadic cylinder-series finiteness
  (`Computability.solovay_finite_of_isMartinLofRandom`,
  `Computability.finite_wordCylinder_of_rePred_tsum_ne_top`,
  `Computability.finite_prefixWord_of_rePred_tsum_ne_top`).

## Main declarations

- `Computability.isUniformCEOpenSeq_iff_exists_computable_code`,
  `Computability.isMartinLofRandom_iff_forall_pos_test`,
  `Computability.IsMartinLofRandom.shift`, `Computability.isMartinLofRandom_shift_iff`,
  `Computability.isMartinLofRandom_congr_atTop`: Kleene-index and positive-level presentations and
  shift / cofinite-modification invariance of Martin-Löf randomness.
- `Computability.trimmedStageList`, `Computability.trimmedOpenSet`,
  `Computability.universalMLTest`, `Computability.isMartinLofTest_universalMLTest`,
  `Computability.subset_universalMLTest_of_isMartinLofTest`,
  `Computability.isMartinLofRandom_iff_not_mem_universalMLTest`: stage-trimmed enumeration and the
  universal Martin-Löf test theorem.
- `Computability.IsSolovayTest`, `Computability.CapturesSolovay`,
  `Computability.isMartinLofRandom_iff_forall_solovay`,
  `Computability.solovay_finite_of_isMartinLofRandom`,
  `Computability.finite_prefixWord_of_rePred_tsum_ne_top`: Solovay tests, Solovay's characterization
  theorem, and c.e. cylinder-series finiteness for Martin-Löf random sequences.
-/

@[expose] public section

namespace Computability

open scoped ENNReal

section EffectiveHelpers

private lemma rePred_comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop}
    (hp : REPred p) {f : α → β} (hf : Computable f) : REPred (fun a ↦ p (f a)) :=
  hp.comp hf

private lemma rePred_and_left {α : Type*} [Primcodable α] {c : α → Bool} (hc : Computable c)
    {p : α → Prop} (hp : REPred p) : REPred (fun a ↦ c a = true ∧ p a) := by
  refine (Partrec.cond hc hp Partrec.none).of_eq fun a ↦ Part.ext fun u ↦ ?_
  cases u; cases hc' : c a <;> simp [hc']

private lemma rePred_or_left {α : Type*} [Primcodable α] {c : α → Bool} (hc : Computable c)
    {p : α → Prop} (hp : REPred p) : REPred (fun a ↦ c a = true ∨ p a) := by
  refine (Partrec.cond hc (Computable.const ()).partrec hp).of_eq fun a ↦ Part.ext fun u ↦ ?_
  cases u; cases hc' : c a <;> simp [hc']

private lemma exists_code_of_rePred_pair {R : ℕ × List Bool → Prop} (hR : REPred R) :
    ∃ c : Nat.Partrec.Code,
      ∀ (m : ℕ) (σ : List Bool), R (m, σ) ↔ (c.eval (Encodable.encode (m, σ))).Dom := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  refine ⟨c, fun m σ ↦ ?_⟩
  have ha := congr_fun hc (Encodable.encode (m, σ))
  simp only [Encodable.encodek] at ha
  rw [ha, Part.dom_iff_mem]; simp

private lemma tsum_two_inv_pow_eq_two : (∑' e : ℕ, (2 : ℝ≥0∞)⁻¹ ^ e) = 2 := by
  rw [ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    apply ENNReal.sub_eq_of_eq_add (by norm_num)
    rw [ENNReal.inv_two_add_inv_two]
  rw [hsub, inv_inv]

end EffectiveHelpers

section PresentationsAndInvariance

/-- `IsUniformCEOpenSeq V` holds iff some computable Kleene-code sequence `g` enumerates `V m`. -/
theorem isUniformCEOpenSeq_iff_exists_computable_code {V : ℕ → Set (ℕ → Bool)} :
    IsUniformCEOpenSeq V ↔
      ∃ g : ℕ → Nat.Partrec.Code, Computable g ∧
        ∀ m : ℕ, V m =
          ⋃ (σ : List Bool) (_ : ((g m).eval (Encodable.encode σ)).Dom), PiNat.wordCylinder σ := by
  rw [isUniformCEOpenSeq_iff]
  refine ⟨fun ⟨R, hR, hVEq⟩ ↦ ?_, fun ⟨g, hg, hVEq⟩ ↦ ?_⟩
  · have hdecode : Primrec (fun z : ℕ ↦
        (z.unpair.1, (Encodable.decode (α := List Bool) z.unpair.2).getD [])) :=
      (Primrec.fst.comp Primrec.unpair).pair
        (Primrec.option_getD_default.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair)))
    obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp (rePred_comp hR hdecode.to_comp)
    refine ⟨fun m ↦ c.curry m,
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp, fun m ↦ ?_⟩
    have hdom : ∀ σ : List Bool, R (m, σ) ↔ ((c.curry m).eval (Encodable.encode σ)).Dom := by
      intro σ; rw [Nat.Partrec.Code.eval_curry, ← hc (Nat.pair m (Encodable.encode σ))]; simp
    rw [hVEq m]; ext X; simp [hdom]
  · refine ⟨fun p ↦ ((g p.1).eval (Encodable.encode p.2)).Dom,
      (Nat.Partrec.Code.eval_part.comp
        (hg.comp Computable.fst) (Computable.encode.comp Computable.snd)).dom_re, hVEq⟩

/-- Positive-index (`m ≥ 1`) characterization of `Computability.IsMartinLofRandom`. -/
theorem isMartinLofRandom_iff_forall_pos_test {X : ℕ → Bool} :
    IsMartinLofRandom X ↔
      ∀ V : ℕ → Set (ℕ → Bool), IsUniformCEOpenSeq V →
        (∀ m : ℕ, 1 ≤ m → fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) →
        X ∉ ⋂ (m : ℕ) (_ : 1 ≤ m), V m := by
  rw [isMartinLofRandom_iff]
  refine ⟨fun hX V hV hmeas hmem ↦ ?_, fun h V hV hmem ↦ ?_⟩
  · obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV
    let V' : ℕ → Set (ℕ → Bool) := fun m ↦ if m = 0 then Set.univ else V m
    have hc0 : Computable (fun p : ℕ × List Bool ↦ decide (p.1 = 0)) :=
      ((Primrec.eq.comp Primrec.fst (Primrec.const 0)).decide).to_comp
    have hV'ce : IsUniformCEOpenSeq V' := by
      refine isUniformCEOpenSeq_iff.mpr ⟨_, rePred_or_left hc0 hR, fun m ↦ ?_⟩
      by_cases hm0 : m = 0
      · subst hm0; ext Y
        simp only [V', ↓reduceIte, Set.mem_univ, decide_true, true_or, Set.mem_iUnion,
          exists_const, true_iff]
        exact ⟨[], by simp⟩
      · simp only [V', hm0, ↓reduceIte, decide_eq_true_eq, false_or, hVEq m]
    have hV'test : IsMartinLofTest V' := by
      refine isMartinLofTest_iff.mpr ⟨hV'ce, fun m ↦ ?_⟩
      by_cases hm0 : m = 0
      · subst hm0; simp [V']
      · simpa [V', hm0] using hmeas m (Nat.one_le_iff_ne_zero.mpr hm0)
    refine hX V' hV'test (Set.mem_iInter.mpr fun m ↦ ?_)
    by_cases hm0 : m = 0
    · simp [V', hm0]
    · simpa [V', hm0] using Set.mem_iInter₂.mp hmem m (Nat.one_le_iff_ne_zero.mpr hm0)
  · exact h V hV.isUniformCEOpenSeq (fun m _ ↦ hV.measure_le m)
      (Set.mem_iInter₂.mpr fun m _ ↦ Set.mem_iInter.mp hmem m)

private lemma mem_PiNat.wordCylinder_cons_iff {b : Bool} {σ : List Bool} {Z : ℕ → Bool} :
    Z ∈ PiNat.wordCylinder (b :: σ) ↔ Z 0 = b ∧ (fun n ↦ Z (n + 1)) ∈ PiNat.wordCylinder σ := by
  simp only [PiNat.mem_wordCylinder_iff, List.length_cons]
  refine ⟨fun h ↦ ⟨by simpa using h 0 (Nat.zero_lt_succ _), fun i hi ↦ ?_⟩,
    fun ⟨h0, hs⟩ i hi ↦ ?_⟩
  · simpa using h (i + 1) (Nat.succ_lt_succ hi)
  · cases i with
    | zero => simpa using h0
    | succ j => simpa using hs j (Nat.lt_of_succ_lt_succ hi)

/-- Left-shifting a Martin-Löf random sequence by one coordinate preserves randomness. -/
theorem IsMartinLofRandom.shift {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    IsMartinLofRandom (fun n ↦ X (n + 1)) := by
  rw [isMartinLofRandom_iff]
  intro V hV hmem
  obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV.isUniformCEOpenSeq
  let b := X 0
  let W : ℕ → Set (ℕ → Bool) := fun m ↦
    ⋃ (τ : List Bool) (_ : τ.head? = some b ∧ R (m, τ.tail)), PiNat.wordCylinder τ
  have hc : Computable (fun p : ℕ × List Bool ↦ decide (p.2.head? = some b)) :=
    ((Primrec.eq.comp (Primrec.list_head?.comp Primrec.snd)
      (Primrec.const (some b))).decide).to_comp
  have hW_ce : IsUniformCEOpenSeq W := by
    refine isUniformCEOpenSeq_iff.mpr
      ⟨fun p : ℕ × List Bool ↦ p.2.head? = some b ∧ R (p.1, p.2.tail), ?_, fun _ ↦ rfl⟩
    exact (rePred_and_left hc (rePred_comp hR
      (Computable.fst.pair (Primrec.list_tail.to_comp.comp Computable.snd)))).of_eq fun _ ↦ by simp
  have hW_eq : ∀ m : ℕ, W m = ⋃ (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder (b :: σ) := by
    intro m; ext Z; simp only [W, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨τ, ⟨hhd, hRτ⟩, hZ⟩ ↦ ?_, fun ⟨σ, hRσ, hZ⟩ ↦ ⟨b :: σ, ⟨rfl, hRσ⟩, hZ⟩⟩
    cases τ with
    | nil => simp at hhd
    | cons c σ =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd; exact ⟨σ, hRτ, hZ⟩
  have hW_meas : ∀ m : ℕ, fairCoinMeasure (W m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
    intro m
    let S : Set (List Bool) := {σ : List Bool | R (m, σ)}
    let M : Set (List Bool) := minimalPrefixes S
    have hsub : W m ⊆ ⋃ σ : M, PiNat.wordCylinder (b :: σ.val) := by
      intro Z hZ; rw [hW_eq m] at hZ
      rcases Set.mem_iUnion₂.mp hZ with ⟨σ, hσ, hZσ⟩
      obtain ⟨ρ, hρM, hρσ⟩ := exists_mem_minimalPrefixes_isPrefix (S := S) hσ
      exact Set.mem_iUnion.mpr ⟨⟨ρ, hρM⟩,
        (List.cons_prefix_cons.mpr ⟨rfl, hρσ⟩).wordCylinder_subset hZσ⟩
    have : Countable M := M.to_countable
    calc fairCoinMeasure (W m)
        ≤ fairCoinMeasure (⋃ σ : M, PiNat.wordCylinder (b :: σ.val)) :=
          MeasureTheory.measure_mono hsub
      _ ≤ ∑' σ : M, fairCoinMeasure (PiNat.wordCylinder (b :: σ.val)) :=
          MeasureTheory.measure_iUnion_le _
      _ = (2 : ℝ≥0∞)⁻¹ * ∑' σ : M, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length := by
          rw [← ENNReal.tsum_mul_left]; congr 1; ext σ; simp [pow_succ']
      _ = (2 : ℝ≥0∞)⁻¹ * fairCoinMeasure (V m) := by
          rw [← fairCoinMeasure_biUnion_of_isPrefixFree (isPrefixFree_minimalPrefixes S),
            biUnion_minimalPrefixes_wordCylinder]
          simp [S, hVEq m]
      _ ≤ 1 * (2 : ℝ≥0∞)⁻¹ ^ m := mul_le_mul' (by norm_num) (hV.measure_le m)
      _ = (2 : ℝ≥0∞)⁻¹ ^ m := one_mul _
  refine isMartinLofRandom_iff.mp hX W (isMartinLofTest_iff.mpr ⟨hW_ce, hW_meas⟩)
    (Set.mem_iInter.mpr fun m ↦ ?_)
  have hm := Set.mem_iInter.mp hmem m
  rw [hVEq m] at hm
  rcases Set.mem_iUnion₂.mp hm with ⟨σ, hRσ, hXσ⟩
  rw [hW_eq m]
  exact Set.mem_iUnion₂.mpr ⟨σ, hRσ, mem_PiNat.wordCylinder_cons_iff.mpr ⟨rfl, hXσ⟩⟩

/-- If `fun n ↦ X (n + 1)` is Martin-Löf random, then `X` is Martin-Löf random. -/
theorem IsMartinLofRandom.of_shift {X : ℕ → Bool}
    (hX : IsMartinLofRandom (fun n ↦ X (n + 1))) : IsMartinLofRandom X := by
  rw [isMartinLofRandom_iff]
  intro V hV hmem
  obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV.isUniformCEOpenSeq
  let b := X 0
  let U : ℕ → Set (ℕ → Bool) := fun m ↦
    ⋃ (τ : List Bool) (_ : R (m + 1, b :: τ)), PiNat.wordCylinder τ
  have hU_ce : IsUniformCEOpenSeq U :=
    isUniformCEOpenSeq_iff.mpr ⟨fun p ↦ R (p.1 + 1, b :: p.2),
      rePred_comp hR ((Primrec.succ.comp Primrec.fst).pair
        (Primrec.list_cons.comp (Primrec.const b) Primrec.snd)).to_comp, fun _ ↦ rfl⟩
  have hU_meas : ∀ m : ℕ, fairCoinMeasure (U m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
    intro m
    let T := minimalPrefixes {τ : List Bool | R (m + 1, b :: τ)}
    have hT_pf : InformationTheory.IsPrefixFree T := isPrefixFree_minimalPrefixes _
    let bT : Set (List Bool) := (List.cons b) '' T
    have hbT_pf : InformationTheory.IsPrefixFree bT := by
      rintro _ ⟨τ₁, h₁, rfl⟩ _ ⟨τ₂, h₂, rfl⟩ hpref
      rw [List.cons_prefix_cons] at hpref
      exact congr_arg (List.cons b) (hT_pf τ₁ h₁ τ₂ h₂ hpref.2)
    have hbT_sub : (⋃ σ ∈ bT, PiNat.wordCylinder σ) ⊆ V (m + 1) := by
      intro Z hZ
      rcases Set.mem_iUnion₂.mp hZ with ⟨_, ⟨τ, hτT, rfl⟩, hZτ⟩
      rw [hVEq (m + 1)]
      exact Set.mem_iUnion₂.mpr ⟨b :: τ, minimalPrefixes_subset _ hτT, hZτ⟩
    let ι : T → bT := fun τ ↦ ⟨b :: τ.val, ⟨τ.val, τ.property, rfl⟩⟩
    have hι_inj : Function.Injective ι := fun _ _ h ↦
      Subtype.ext (List.cons.inj (Subtype.mk.inj h)).2
    have hι_supp : Function.support (fun σ : bT ↦ (2 : ℝ≥0∞)⁻¹ ^ σ.val.length) ⊆ Set.range ι := by
      rintro ⟨_, τ, hτ, rfl⟩ _; exact ⟨⟨τ, hτ⟩, rfl⟩
    have hle : (2 : ℝ≥0∞)⁻¹ * fairCoinMeasure (U m) ≤
        (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ m := by
      calc (2 : ℝ≥0∞)⁻¹ * fairCoinMeasure (U m)
          = (2 : ℝ≥0∞)⁻¹ * ∑' τ : T, (2 : ℝ≥0∞)⁻¹ ^ τ.val.length := by
            have hUeq : U m = ⋃ τ ∈ T, PiNat.wordCylinder τ := by
              simpa [U, T] using (biUnion_minimalPrefixes_wordCylinder
                {τ : List Bool | R (m + 1, b :: τ)}).symm
            rw [hUeq, fairCoinMeasure_biUnion_of_isPrefixFree hT_pf]
        _ = ∑' τ : T, (2 : ℝ≥0∞)⁻¹ ^ (ι τ).val.length := by
            rw [← ENNReal.tsum_mul_left]; congr 1; ext τ; simp [ι, pow_succ']
        _ = ∑' σ : bT, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length :=
            Function.Injective.tsum_eq hι_inj hι_supp
        _ = fairCoinMeasure (⋃ σ ∈ bT, PiNat.wordCylinder σ) :=
            (fairCoinMeasure_biUnion_of_isPrefixFree hbT_pf).symm
        _ ≤ fairCoinMeasure (V (m + 1)) := MeasureTheory.measure_mono hbT_sub
        _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := hV.measure_le (m + 1)
        _ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ m := by rw [pow_succ']
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hle
  refine isMartinLofRandom_iff.mp hX U (isMartinLofTest_iff.mpr ⟨hU_ce, hU_meas⟩)
    (Set.mem_iInter.mpr fun m ↦ ?_)
  have hm := Set.mem_iInter.mp hmem (m + 1)
  rw [hVEq (m + 1)] at hm
  rcases Set.mem_iUnion₂.mp hm with ⟨σ, hRσ, hXσ⟩
  cases σ with
  | nil =>
    exfalso
    have h1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := by
      calc (1 : ℝ≥0∞) = fairCoinMeasure (PiNat.wordCylinder ([] : List Bool)) := by simp
        _ ≤ fairCoinMeasure (V (m + 1)) :=
            MeasureTheory.measure_mono fun Y hY ↦ by
              rw [hVEq (m + 1)]; exact Set.mem_iUnion₂.mpr ⟨[], hRσ, hY⟩
        _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := hV.measure_le (m + 1)
    have h2 : (2 : ℝ≥0∞)⁻¹ ^ (m + 1) ≤ (2 : ℝ≥0∞)⁻¹ :=
      pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero m)
    have h3 := h1.trans h2
    norm_num at h3
  | cons c τ =>
    obtain ⟨hc0, hshift⟩ := mem_PiNat.wordCylinder_cons_iff.mp hXσ
    have hcb : c = b := hc0.symm
    subst hcb
    exact Set.mem_iUnion₂.mpr ⟨τ, hRσ, hshift⟩

/-- One-step shift invariance of `Computability.IsMartinLofRandom`. -/
theorem isMartinLofRandom_shift_iff {X : ℕ → Bool} :
    IsMartinLofRandom (fun n ↦ X (n + 1)) ↔ IsMartinLofRandom X :=
  ⟨IsMartinLofRandom.of_shift, IsMartinLofRandom.shift⟩

/-- Arbitrary `k`-step shift invariance of `Computability.IsMartinLofRandom`. -/
theorem isMartinLofRandom_shift_add_iff (k : ℕ) {X : ℕ → Bool} :
    IsMartinLofRandom (fun n ↦ X (n + k)) ↔ IsMartinLofRandom X := by
  induction k generalizing X with
  | zero => exact Iff.rfl
  | succ k ih =>
    have hstep : (fun n ↦ X (n + (k + 1))) = fun n ↦ (fun m ↦ X (m + 1)) (n + k) := by
      funext n; exact congr_arg X (by omega)
    rw [hstep]
    exact (ih (X := fun m ↦ X (m + 1))).trans isMartinLofRandom_shift_iff

/-- Prepending a bit `b : Bool` at coordinate `0` preserves `Computability.IsMartinLofRandom`. -/
theorem isMartinLofRandom_cons_iff (b : Bool) {X : ℕ → Bool} :
    IsMartinLofRandom (fun n ↦ match n with | 0 => b | k + 1 => X k) ↔ IsMartinLofRandom X :=
  isMartinLofRandom_shift_iff.symm

/-- Cofinite-modification invariance: eventual equality along `Filter.atTop` preserves
`Computability.IsMartinLofRandom`. -/
theorem isMartinLofRandom_congr_atTop {X Y : ℕ → Bool} (h : X =ᶠ[Filter.atTop] Y) :
    IsMartinLofRandom X ↔ IsMartinLofRandom Y := by
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp h
  have hshift : (fun n ↦ X (n + k)) = fun n ↦ Y (n + k) :=
    funext fun n ↦ hk (n + k) (Nat.le_add_left k n)
  rw [← isMartinLofRandom_shift_add_iff k (X := X), hshift, isMartinLofRandom_shift_add_iff]

end PresentationsAndInvariance

section UniversalMartinLofTest

/-- Stage-`s` primitive-recursive list of candidate cylinder prefixes enumerated by Kleene index
`e` at level `r`, retaining `stageProg t` at step `t < s` iff code `e` halts on
`encode (r, stageProg t)` within `t.unpair.1` steps and appending `stageProg t` keeps the finite
cylinder union measure at most `2⁻¹ ^ r`. -/
def trimmedStageList (e r : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | s + 1 =>
    let acc := trimmedStageList e r s
    let σ := stageProg s
    if ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1
          (Encodable.encode (r, σ))).isSome = true ∧
        finCylinderMeasureLeTwoPowInv (acc ++ [σ]) r = true then
      acc ++ [σ]
    else
      acc

/-- At stage `0`, `Computability.trimmedStageList e r 0` is `[]`. -/
@[simp, grind =]
lemma trimmedStageList_zero (e r : ℕ) : trimmedStageList e r 0 = [] := rfl

/-- Single-stage transition equation for `Computability.trimmedStageList`. -/
lemma trimmedStageList_succ (e r s : ℕ) :
    trimmedStageList e r (s + 1) =
      if ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1
            (Encodable.encode (r, stageProg s))).isSome = true ∧
          finCylinderMeasureLeTwoPowInv (trimmedStageList e r s ++ [stageProg s]) r = true then
        trimmedStageList e r s ++ [stageProg s]
      else
        trimmedStageList e r s := rfl

/-- `Computability.trimmedStageList` is primitive recursive jointly in `((e, r), s)`. -/
theorem primrec_trimmedStageList :
    Primrec (fun a : (ℕ × ℕ) × ℕ ↦ trimmedStageList a.1.1 a.1.2 a.2) := by
  have he : Primrec (fun q : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      Denumerable.ofNat Nat.Partrec.Code q.1.1) :=
    (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.fst)
  have hr : Primrec (fun q : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦ q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hs : Primrec (fun q : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦ q.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hacc : Primrec (fun q : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦ q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hσ := primrec_stageProg.comp hs
  have hcand := Primrec.list_append.comp hacc (Primrec.list_cons.comp hσ (Primrec.const []))
  have heval : PrimrecPred (fun q : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      ((Denumerable.ofNat Nat.Partrec.Code q.1.1).evaln q.2.1.unpair.1
        (Encodable.encode (q.1.2, stageProg q.2.1))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp hs)).pair he).pair
        (Primrec.encode.comp (hr.pair hσ))))) (Primrec.const true)
  have hmeas : PrimrecPred (fun q : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      finCylinderMeasureLeTwoPowInv (q.2.2 ++ [stageProg q.2.1]) q.1.2 = true) :=
    Primrec.eq.comp (primrec_finCylinderMeasureLeTwoPowInv.comp hcand hr) (Primrec.const true)
  have hrec : Primrec₂ (fun (er : ℕ × ℕ) (s : ℕ) ↦ trimmedStageList er.1 er.2 s) := by
    refine (Primrec.nat_rec (Primrec.const [])
      (Primrec.ite (heval.and hmeas) hcand hacc).to₂).of_eq fun er s ↦ ?_
    induction s with
    | zero => rfl
    | succ s ih => rw [trimmedStageList_succ, ← ih]
  exact hrec

/-- Stage monotonicity: `s₁ ≤ s₂ → trimmedStageList e r s₁ <+: trimmedStageList e r s₂`. -/
theorem isPrefix_trimmedStageList_of_le {e r s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    trimmedStageList e r s₁ <+: trimmedStageList e r s₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    rw [trimmedStageList_succ]
    split_ifs
    · exact ih.trans (List.prefix_append _ _)
    · exact ih

/-- Membership monotonicity of `Computability.trimmedStageList` in the stage `s`. -/
theorem mem_trimmedStageList_of_le {e r s₁ s₂ : ℕ} (h : s₁ ≤ s₂) {σ : List Bool}
    (hσ : σ ∈ trimmedStageList e r s₁) : σ ∈ trimmedStageList e r s₂ :=
  (isPrefix_trimmedStageList_of_le h).subset hσ

/-- Soundness of `Computability.trimmedStageList`: every `σ ∈ trimmedStageList e r s` lies in the
halting domain of `Denumerable.ofNat Nat.Partrec.Code e` at `(r, σ)`. -/
theorem dom_of_mem_trimmedStageList {e r s : ℕ} {σ : List Bool}
    (hσ : σ ∈ trimmedStageList e r s) :
    ((Denumerable.ofNat Nat.Partrec.Code e).eval (Encodable.encode (r, σ))).Dom := by
  induction s with
  | zero => simp at hσ
  | succ s ih =>
    rw [trimmedStageList_succ] at hσ
    split_ifs at hσ with hc
    · rcases List.mem_append.mp hσ with hmem | hmem
      · exact ih hmem
      · rw [List.mem_singleton] at hmem; subst hmem
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc.1
        exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩
    · exact ih hσ

/-- Every finite stage `trimmedStageList e r s` generates a cylinder union of fair-coin measure at
most `2⁻¹ ^ r`. -/
theorem fairCoinMeasure_biUnion_trimmedStageList_le (e r s : ℕ) :
    fairCoinMeasure (⋃ σ ∈ trimmedStageList e r s, PiNat.wordCylinder σ) ≤ (2 : ℝ≥0∞)⁻¹ ^ r := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [trimmedStageList_succ]
    split_ifs with hc
    · exact finCylinderMeasureLeTwoPowInv_eq_true_iff.mp hc.2
    · exact ih

/-- Limit open set `⋃ s, ⋃ σ ∈ trimmedStageList e r s, PiNat.wordCylinder σ` for Kleene index `e` at
dyadic level `r`. -/
def trimmedOpenSet (e r : ℕ) : Set (ℕ → Bool) :=
  ⋃ s : ℕ, ⋃ σ ∈ trimmedStageList e r s, PiNat.wordCylinder σ

/-- Definitional characterization of `Computability.trimmedOpenSet`. -/
lemma trimmedOpenSet_def (e r : ℕ) :
    trimmedOpenSet e r = ⋃ s : ℕ, ⋃ σ ∈ trimmedStageList e r s, PiNat.wordCylinder σ := rfl

/-- Membership characterization for `Computability.trimmedOpenSet`. -/
@[simp, grind =]
lemma mem_trimmedOpenSet_iff {e r : ℕ} {X : ℕ → Bool} :
    X ∈ trimmedOpenSet e r ↔
      ∃ (s : ℕ) (σ : List Bool), σ ∈ trimmedStageList e r s ∧ X ∈ PiNat.wordCylinder σ := by
  simp [trimmedOpenSet]

/-- Monotone continuity of `fairCoinMeasure` yields `fairCoinMeasure (trimmedOpenSet e r) ≤ 2⁻¹ ^ r`
for all `e, r : ℕ`. -/
theorem fairCoinMeasure_trimmedOpenSet_le (e r : ℕ) :
    fairCoinMeasure (trimmedOpenSet e r) ≤ (2 : ℝ≥0∞)⁻¹ ^ r := by
  have hmono : Monotone (fun s : ℕ ↦ ⋃ σ ∈ trimmedStageList e r s, PiNat.wordCylinder σ) := by
    intro s₁ s₂ hle X hX
    rcases Set.mem_iUnion₂.mp hX with ⟨σ, hσ, hXσ⟩
    exact Set.mem_iUnion₂.mpr ⟨σ, mem_trimmedStageList_of_le hle hσ, hXσ⟩
  rw [trimmedOpenSet_def, hmono.measure_iUnion]
  exact iSup_le (fairCoinMeasure_biUnion_trimmedStageList_le e r)

/-- Whenever the untrimmed c.e. open set enumerated by index `e` at level `r` has fair-coin measure
at most `2⁻¹ ^ r`, stage trimming rejects no valid prefix and `trimmedOpenSet e r` equals it. -/
theorem trimmedOpenSet_eq_of_measure_le {e r : ℕ}
    (h : fairCoinMeasure
      (⋃ (σ : List Bool)
        (_ : ((Denumerable.ofNat Nat.Partrec.Code e).eval (Encodable.encode (r, σ))).Dom),
        PiNat.wordCylinder σ) ≤ (2 : ℝ≥0∞)⁻¹ ^ r) :
    trimmedOpenSet e r =
      ⋃ (σ : List Bool)
        (_ : ((Denumerable.ofNat Nat.Partrec.Code e).eval (Encodable.encode (r, σ))).Dom),
        PiNat.wordCylinder σ := by
  let W := ⋃ (σ : List Bool)
    (_ : ((Denumerable.ofNat Nat.Partrec.Code e).eval (Encodable.encode (r, σ))).Dom),
    PiNat.wordCylinder σ
  refine Set.Subset.antisymm ?_ fun X hX ↦ ?_
  · intro X hX
    rcases mem_trimmedOpenSet_iff.mp hX with ⟨_, σ, hσ, hXσ⟩
    exact Set.mem_iUnion₂.mpr ⟨σ, dom_of_mem_trimmedStageList hσ, hXσ⟩
  · rcases Set.mem_iUnion₂.mp hX with ⟨σ, hdom, hXσ⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    let s := Nat.pair k (Encodable.encode σ)
    have hstage : stageProg s = σ := stageProg_pair_encode k σ
    have heval : ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1
        (Encodable.encode (r, stageProg s))).isSome = true := by
      rw [hstage, Nat.unpair_pair, Option.isSome_iff_exists]; exact ⟨y, hk⟩
    have hsub : (⋃ τ ∈ trimmedStageList e r s ++ [stageProg s], PiNat.wordCylinder τ) ⊆ W := by
      intro Y hY
      rcases Set.mem_iUnion₂.mp hY with ⟨τ, hτ, hYτ⟩
      rcases List.mem_append.mp hτ with hτs | hτeq
      · exact Set.mem_iUnion₂.mpr ⟨τ, dom_of_mem_trimmedStageList hτs, hYτ⟩
      · rw [List.mem_singleton, hstage] at hτeq; rcases hτeq with rfl
        exact Set.mem_iUnion₂.mpr ⟨τ, hdom, hYτ⟩
    have hbound : finCylinderMeasureLeTwoPowInv
        (trimmedStageList e r s ++ [stageProg s]) r = true :=
      finCylinderMeasureLeTwoPowInv_eq_true_iff.mpr ((MeasureTheory.measure_mono hsub).trans h)
    have hmem_succ : σ ∈ trimmedStageList e r (s + 1) := by
      rw [trimmedStageList_succ]
      split_ifs with hc
      · rw [hstage]; exact List.mem_append_right _ (List.mem_singleton_self σ)
      · exact False.elim (hc ⟨heval, hbound⟩)
    exact mem_trimmedOpenSet_iff.mpr ⟨s + 1, σ, hmem_succ, hXσ⟩

/-- Martin-Löf's universal test `U_m = ⋃ e : ℕ, trimmedOpenSet e (m + e + 1)` on `ℕ → Bool`. -/
def universalMLTest (m : ℕ) : Set (ℕ → Bool) :=
  ⋃ e : ℕ, trimmedOpenSet e (m + e + 1)

/-- Definitional characterization of `Computability.universalMLTest`. -/
lemma universalMLTest_def (m : ℕ) :
    universalMLTest m = ⋃ e : ℕ, trimmedOpenSet e (m + e + 1) := rfl

/-- Membership characterization for `Computability.universalMLTest`. -/
@[simp, grind =]
lemma mem_universalMLTest_iff {m : ℕ} {X : ℕ → Bool} :
    X ∈ universalMLTest m ↔ ∃ e : ℕ, X ∈ trimmedOpenSet e (m + e + 1) :=
  Set.mem_iUnion

/-- `Computability.universalMLTest` is a Martin-Löf test on `ℕ → Bool`. -/
theorem isMartinLofTest_universalMLTest : IsMartinLofTest universalMLTest := by
  refine isMartinLofTest_iff.mpr ⟨?_, fun m ↦ ?_⟩
  · have hpred : PrimrecPred (fun x : (ℕ × List Bool) × ℕ ↦
        x.1.2 ∈ trimmedStageList x.2.unpair.1 (x.1.1 + x.2.unpair.1 + 1) x.2.unpair.2) := by
      have he : Primrec (fun x : (ℕ × List Bool) × ℕ ↦ x.2.unpair.1) :=
        Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
      have hs : Primrec (fun x : (ℕ × List Bool) × ℕ ↦ x.2.unpair.2) :=
        Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
      have hr : Primrec (fun x : (ℕ × List Bool) × ℕ ↦ x.1.1 + x.2.unpair.1 + 1) :=
        Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) he)
      have hlist := primrec_trimmedStageList.comp ((he.pair hr).pair hs)
      exact ((PrimrecRel.exists_mem_list Primrec.eq).comp
        hlist (Primrec.snd.comp Primrec.fst)).of_eq fun _ ↦ by simp
    have hre : REPred (fun p : ℕ × List Bool ↦
        ∃ n : ℕ, p.2 ∈ trimmedStageList n.unpair.1 (p.1 + n.unpair.1 + 1) n.unpair.2) :=
      ComputablePred.rePred_exists hpred.computablePred
    refine isUniformCEOpenSeq_iff.mpr ⟨_, hre, fun m ↦ ?_⟩
    ext X; simp only [universalMLTest_def, trimmedOpenSet_def, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨e, s, σ, hσ, hX⟩ ↦ ⟨σ, ⟨Nat.pair e s, by simpa using hσ⟩, hX⟩,
      fun ⟨σ, ⟨n, hn⟩, hX⟩ ↦ ⟨n.unpair.1, n.unpair.2, σ, hn, hX⟩⟩
  · calc fairCoinMeasure (universalMLTest m)
        ≤ ∑' e : ℕ, fairCoinMeasure (trimmedOpenSet e (m + e + 1)) :=
          MeasureTheory.measure_iUnion_le _
      _ ≤ ∑' e : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + e + 1) :=
          tsum_le_tsum fun e ↦ fairCoinMeasure_trimmedOpenSet_le e (m + e + 1)
      _ = ((2 : ℝ≥0∞)⁻¹ ^ m * (2 : ℝ≥0∞)⁻¹) * ∑' e : ℕ, (2 : ℝ≥0∞)⁻¹ ^ e := by
          rw [← ENNReal.tsum_mul_left]; congr 1; ext e; ring
      _ = ((2 : ℝ≥0∞)⁻¹ ^ m * (2 : ℝ≥0∞)⁻¹) * 2 := by rw [tsum_two_inv_pow_eq_two]
      _ = (2 : ℝ≥0∞)⁻¹ ^ m := by
          rw [mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- Additive-shift domination: for every Martin-Löf test `V`, there exists `k : ℕ` with
`V (m + k) ⊆ universalMLTest m` for all `m : ℕ`. -/
theorem subset_universalMLTest_of_isMartinLofTest {V : ℕ → Set (ℕ → Bool)}
    (hV : IsMartinLofTest V) :
    ∃ k : ℕ, ∀ m : ℕ, V (m + k) ⊆ universalMLTest m := by
  obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV.isUniformCEOpenSeq
  obtain ⟨c, hc⟩ := exists_code_of_rePred_pair hR
  let e := Encodable.encode c
  have hce : Denumerable.ofNat Nat.Partrec.Code e = c := Denumerable.ofNat_encode c
  refine ⟨e + 1, fun m ↦ ?_⟩
  have hVr : V (m + (e + 1)) =
      ⋃ (σ : List Bool)
        (_ : ((Denumerable.ofNat Nat.Partrec.Code e).eval
          (Encodable.encode (m + (e + 1), σ))).Dom),
        PiNat.wordCylinder σ := by
    rw [hVEq (m + (e + 1)), hce]; ext X; simp [hc]
  have htrim : trimmedOpenSet e (m + e + 1) = V (m + (e + 1)) := by
    have hadd : m + e + 1 = m + (e + 1) := by omega
    rw [hadd, hVr]
    exact trimmedOpenSet_eq_of_measure_le (hVr ▸ hV.measure_le (m + (e + 1)))
  rw [← htrim, universalMLTest_def]
  exact Set.subset_iUnion (fun e' ↦ trimmedOpenSet e' (m + e' + 1)) e

/-- For every Martin-Löf test `V`, `(⋂ m, V m) ⊆ ⋂ m, universalMLTest m`. -/
theorem iInter_subset_iInter_universalMLTest_of_isMartinLofTest {V : ℕ → Set (ℕ → Bool)}
    (hV : IsMartinLofTest V) :
    (⋂ m : ℕ, V m) ⊆ ⋂ m : ℕ, universalMLTest m := by
  obtain ⟨k, hk⟩ := subset_universalMLTest_of_isMartinLofTest hV
  exact fun X hX ↦ Set.mem_iInter.mpr fun m ↦ hk m (Set.mem_iInter.mp hX (m + k))

/-- **Universal Martin-Löf Test Theorem**: `X` is Martin-Löf random iff
`X ∉ ⋂ m : ℕ, universalMLTest m`. -/
@[grind =]
theorem isMartinLofRandom_iff_not_mem_universalMLTest {X : ℕ → Bool} :
    IsMartinLofRandom X ↔ X ∉ ⋂ m : ℕ, universalMLTest m :=
  ⟨fun hX ↦ isMartinLofRandom_iff.mp hX universalMLTest isMartinLofTest_universalMLTest,
    fun hnot ↦ isMartinLofRandom_iff.mpr fun _ hV hmem ↦
      hnot (iInter_subset_iInter_universalMLTest_of_isMartinLofTest hV hmem)⟩

end UniversalMartinLofTest

section SolovayTests

/-- A sequence `S : ℕ → Set (ℕ → Bool)` is a Solovay test if it is uniformly c.e. open and
`∑' k : ℕ, fairCoinMeasure (S k) ≠ ⊤`. -/
def IsSolovayTest (S : ℕ → Set (ℕ → Bool)) : Prop :=
  IsUniformCEOpenSeq S ∧ (∑' k : ℕ, fairCoinMeasure (S k)) ≠ ⊤

/-- Definitional equality unfolding `Computability.IsSolovayTest`. -/
lemma isSolovayTest_def (S : ℕ → Set (ℕ → Bool)) :
    IsSolovayTest S = (IsUniformCEOpenSeq S ∧ (∑' k : ℕ, fairCoinMeasure (S k)) ≠ ⊤) := rfl

/-- Logical characterization of `Computability.IsSolovayTest`. -/
@[simp, grind =]
lemma isSolovayTest_iff {S : ℕ → Set (ℕ → Bool)} :
    IsSolovayTest S ↔ IsUniformCEOpenSeq S ∧ (∑' k : ℕ, fairCoinMeasure (S k)) ≠ ⊤ := Iff.rfl

/-- Every Solovay test is a uniformly c.e. open sequence. -/
lemma IsSolovayTest.isUniformCEOpenSeq {S : ℕ → Set (ℕ → Bool)} (hS : IsSolovayTest S) :
    IsUniformCEOpenSeq S := hS.1

/-- Finiteness `(∑' k : ℕ, fairCoinMeasure (S k)) ≠ ⊤` for a Solovay test `S`. -/
lemma IsSolovayTest.tsum_measure_ne_top {S : ℕ → Set (ℕ → Bool)} (hS : IsSolovayTest S) :
    (∑' k : ℕ, fairCoinMeasure (S k)) ≠ ⊤ := hS.2

/-- Every level `S k` of a Solovay test is open in `ℕ → Bool`. -/
lemma IsSolovayTest.isOpen {S : ℕ → Set (ℕ → Bool)} (hS : IsSolovayTest S) (k : ℕ) :
    IsOpen (S k) := hS.1.isOpen k

/-- Every level `S k` of a Solovay test is measurable in `ℕ → Bool`. -/
lemma IsSolovayTest.measurableSet {S : ℕ → Set (ℕ → Bool)} (hS : IsSolovayTest S) (k : ℕ) :
    MeasurableSet (S k) := hS.1.measurableSet k

/-- Every Martin-Löf test `V` has total level measure `∑' k : ℕ, fairCoinMeasure (V k) ≤ 2`. -/
theorem IsMartinLofTest.tsum_measure_le_two {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTest V) :
    (∑' k : ℕ, fairCoinMeasure (V k)) ≤ 2 :=
  (tsum_le_tsum hV.measure_le).trans_eq tsum_two_inv_pow_eq_two

/-- Every Martin-Löf test `V` is a Solovay test (`∑' k, fairCoinMeasure (V k) ≤ 2 < ⊤`). -/
theorem IsMartinLofTest.isSolovayTest {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTest V) :
    IsSolovayTest V :=
  ⟨hV.isUniformCEOpenSeq, ne_of_lt (hV.tsum_measure_le_two.trans_lt ENNReal.ofNat_lt_top)⟩

/-- `S` captures `X` in Solovay's sense if `X ∈ S k` for infinitely many `k : ℕ`. -/
def CapturesSolovay (S : ℕ → Set (ℕ → Bool)) (X : ℕ → Bool) : Prop :=
  ∃ᶠ k in Filter.atTop, X ∈ S k

/-- Definitional equality unfolding `Computability.CapturesSolovay`. -/
lemma capturesSolovay_def (S : ℕ → Set (ℕ → Bool)) (X : ℕ → Bool) :
    CapturesSolovay S X = (∃ᶠ k in Filter.atTop, X ∈ S k) := rfl

/-- Logical characterization of `Computability.CapturesSolovay`. -/
@[simp, grind =]
lemma capturesSolovay_iff {S : ℕ → Set (ℕ → Bool)} {X : ℕ → Bool} :
    CapturesSolovay S X ↔ ∃ᶠ k in Filter.atTop, X ∈ S k := Iff.rfl

/-- `CapturesSolovay S X` holds iff `{k : ℕ | X ∈ S k}` is infinite. -/
theorem capturesSolovay_iff_infinite {S : ℕ → Set (ℕ → Bool)} {X : ℕ → Bool} :
    CapturesSolovay S X ↔ {k : ℕ | X ∈ S k}.Infinite :=
  Nat.frequently_atTop_iff_infinite

/-- `CapturesSolovay S X` holds iff `∀ N : ℕ, ∃ k ≥ N, X ∈ S k`. -/
theorem capturesSolovay_iff_forall_exists_ge {S : ℕ → Set (ℕ → Bool)} {X : ℕ → Bool} :
    CapturesSolovay S X ↔ ∀ N : ℕ, ∃ k ≥ N, X ∈ S k :=
  Filter.frequently_atTop

/-- **Solovay's Characterization Theorem**: `X : ℕ → Bool` is Martin-Löf random if and only if no
Solovay test captures `X` infinitely often. -/
theorem isMartinLofRandom_iff_forall_solovay {X : ℕ → Bool} :
    IsMartinLofRandom X ↔
      ∀ S : ℕ → Set (ℕ → Bool), IsSolovayTest S → ¬ CapturesSolovay S X := by
  refine ⟨fun hX S hS hcap ↦ ?_, fun h ↦ isMartinLofRandom_iff.mpr fun V hV hmem ↦ ?_⟩
  · classical
    obtain ⟨R, hR, hSEq⟩ := isUniformCEOpenSeq_iff.mp hS.isUniformCEOpenSeq
    obtain ⟨cR, hcR⟩ := exists_code_of_rePred_pair hR
    let c : ℕ := ⌈(∑' k : ℕ, fairCoinMeasure (S k)).toReal⌉₊
    have hBc : (∑' k : ℕ, fairCoinMeasure (S k)) ≤ (2 : ℝ≥0∞) ^ c := by
      calc (∑' k : ℕ, fairCoinMeasure (S k))
          = ENNReal.ofReal (∑' k : ℕ, fairCoinMeasure (S k)).toReal :=
            (ENNReal.ofReal_toReal hS.tsum_measure_ne_top).symm
        _ ≤ ENNReal.ofReal (c : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
        _ = (c : ℝ≥0∞) := ENNReal.ofReal_natCast c
        _ ≤ ((2 ^ c : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr c.lt_two_pow_self.le
        _ = (2 : ℝ≥0∞) ^ c := by simp
    let U : ℕ → Set (ℕ → Bool) := fun m ↦
      {Y : ℕ → Bool | ∃ F : Finset ℕ, F.card = 2 ^ (m + c) ∧ ∀ k ∈ F, Y ∈ S k}
    have hU_ce : IsUniformCEOpenSeq U := by
      have hinner : PrimrecRel (fun (i : ℕ) (kx : ℕ × ((ℕ × List Bool) × ℕ)) ↦
          (cR.evaln kx.2.2.unpair.1
            (Encodable.encode (kx.1, kx.2.1.2.take i))).isSome = true) := by
        have hstep : Primrec (fun p : ℕ × (ℕ × ((ℕ × List Bool) × ℕ)) ↦ p.2.2.2.unpair.1) :=
          Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        have htake : Primrec (fun p : ℕ × (ℕ × ((ℕ × List Bool) × ℕ)) ↦ p.2.2.1.2.take p.1) :=
          Primrec.list_take.comp Primrec.fst
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        have henc := Primrec.encode.comp ((Primrec.fst.comp Primrec.snd).pair htake)
        exact Primrec.eq.comp (Primrec.option_isSome.comp
          (Nat.Partrec.Code.primrec_evaln.comp
            ((hstep.pair (Primrec.const cR)).pair henc))) (Primrec.const true)
      have houter : PrimrecRel (fun (k : ℕ) (x : (ℕ × List Bool) × ℕ) ↦
          ∃ i ∈ List.range (x.1.2.length + 1),
            (cR.evaln x.2.unpair.1 (Encodable.encode (k, x.1.2.take i))).isSome = true) :=
        (PrimrecRel.exists_mem_list hinner).comp
          (Primrec.list_range.comp (Primrec.succ.comp
            (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))))
          Primrec.id
      have hb : Primrec (fun x : (ℕ × List Bool) × ℕ ↦ x.2.unpair.2.bitIndices) :=
        Primrec.nat_bitIndices.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      have hlen : PrimrecPred (fun x : (ℕ × List Bool) × ℕ ↦
          x.2.unpair.2.bitIndices.length = 2 ^ (x.1.1 + c)) :=
        Primrec.eq.comp (Primrec.list_length.comp hb)
          (Primrec.nat_pow.comp (Primrec.const 2)
            (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const c)))
      have hall : PrimrecPred (fun x : (ℕ × List Bool) × ℕ ↦
          ∀ k ∈ x.2.unpair.2.bitIndices, ∃ i ∈ List.range (x.1.2.length + 1),
            (cR.evaln x.2.unpair.1 (Encodable.encode (k, x.1.2.take i))).isSome = true) :=
        (PrimrecRel.forall_mem_list houter).comp hb Primrec.id
      let P (ms : ℕ × List Bool) (s : ℕ) : Prop :=
        s.unpair.2.bitIndices.length = 2 ^ (ms.1 + c) ∧
          ∀ k ∈ s.unpair.2.bitIndices, ∃ i ∈ List.range (ms.2.length + 1),
            (cR.evaln s.unpair.1 (Encodable.encode (k, ms.2.take i))).isSome = true
      have hP : ComputablePred (fun x : (ℕ × List Bool) × ℕ ↦ P x.1 x.2) :=
        (hlen.and hall).computablePred
      refine isUniformCEOpenSeq_iff.mpr
        ⟨_, ComputablePred.rePred_exists (p := P) hP, fun m ↦ ?_⟩
      ext Y; simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨F, hFcard, hFY⟩ ↦ ?_, fun ⟨τ, ⟨s, hslen, hsall⟩, hYτ⟩ ↦ ?_⟩
      · have hex : ∀ k : ℕ, k ∈ F → ∃ (σ : List Bool) (t : ℕ),
            (cR.evaln t (Encodable.encode (k, σ))).isSome = true ∧ Y ∈ PiNat.wordCylinder σ := by
          intro k hk
          have hkY := hFY k hk; rw [hSEq k] at hkY
          rcases Set.mem_iUnion₂.mp hkY with ⟨σ, hRσ, hYσ⟩
          obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hcR k σ).mp hRσ)
          obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hy
          exact ⟨σ, t, Option.isSome_iff_exists.mpr ⟨y, ht⟩, hYσ⟩
        let σOf (k : ℕ) : List Bool := if hk : k ∈ F then (hex k hk).choose else []
        let tOf (k : ℕ) : ℕ := if hk : k ∈ F then (hex k hk).choose_spec.choose else 0
        let N := F.sup fun k ↦ (σOf k).length
        let T := F.sup tOf
        let bCode := Finset.equivBitIndices.symm F
        have hbF : bCode.bitIndices.toFinset = F := by
          rw [← Finset.equivBitIndices_apply, Finset.equivBitIndices.apply_symm_apply]
        refine ⟨prefixWord Y N, ⟨Nat.pair T bCode, ?_, ?_⟩, by simp⟩
        · rw [Nat.unpair_pair, ← List.toFinset_card_of_nodup bCode.bitIndices_nodup, hbF, hFcard]
        · intro k hk; rw [Nat.unpair_pair] at hk ⊢
          have hkF : k ∈ F := hbF ▸ List.mem_toFinset.mpr hk
          have hspec := (hex k hkF).choose_spec.choose_spec
          have hσeq : σOf k = (hex k hkF).choose := by simp [σOf, hkF]
          have hteq : tOf k = (hex k hkF).choose_spec.choose := by simp [tOf, hkF]
          have hlen_le : (σOf k).length ≤ N := Finset.le_sup (f := fun j ↦ (σOf j).length) hkF
          have ht_le : tOf k ≤ T := Finset.le_sup (f := tOf) hkF
          have hpref : σOf k <+: prefixWord Y N :=
            (mem_wordCylinder_iff_isPrefix hlen_le).mp (hσeq ▸ hspec.2)
          refine ⟨(σOf k).length, ?_, ?_⟩
          · rw [List.mem_range, length_prefixWord]; exact Nat.lt_succ_of_le hlen_le
          · rw [← List.prefix_iff_eq_take.mp hpref]
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hσeq ▸ hteq ▸ hspec.1)
            exact Option.isSome_iff_exists.mpr ⟨y, Nat.Partrec.Code.evaln_mono ht_le hy⟩
      · refine ⟨Finset.equivBitIndices s.unpair.2, ?_, fun k hk ↦ ?_⟩
        · rw [Finset.equivBitIndices_apply,
            List.toFinset_card_of_nodup s.unpair.2.bitIndices_nodup, hslen]
        · rw [Finset.equivBitIndices_apply, List.mem_toFinset] at hk
          obtain ⟨i, _, hev⟩ := hsall k hk
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hev
          have hRtake : R (k, τ.take i) :=
            (hcR k (τ.take i)).mpr (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)
          rw [hSEq k]
          exact Set.mem_iUnion₂.mpr ⟨τ.take i, hRtake,
            (List.take_prefix i τ).wordCylinder_subset hYτ⟩
    have hU_meas : ∀ m : ℕ, fairCoinMeasure (U m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
      intro m
      have hpw : ∀ Y : ℕ → Bool,
          (2 : ℝ≥0∞) ^ (m + c) * (U m).indicator 1 Y ≤
            ∑' k : ℕ, (S k).indicator 1 Y := by
        intro Y
        by_cases hYU : Y ∈ U m
        · rw [Set.indicator_of_mem hYU, Pi.one_apply, mul_one]
          rcases hYU with ⟨F, hFcard, hFY⟩
          calc (2 : ℝ≥0∞) ^ (m + c)
              = ((2 ^ (m + c) : ℕ) : ℝ≥0∞) := by simp
            _ = (F.card : ℝ≥0∞) := by rw [hFcard]
            _ = ∑ k ∈ F, (S k).indicator (1 : (ℕ → Bool) → ℝ≥0∞) Y := by
                have hsum : ∀ k ∈ F, (S k).indicator (1 : (ℕ → Bool) → ℝ≥0∞) Y = 1 :=
                  fun k hk ↦ Set.indicator_of_mem (hFY k hk) 1
                rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ∑' k : ℕ, (S k).indicator 1 Y := sum_le_tsum F
        · rw [Set.indicator_of_notMem hYU, mul_zero]; exact bot_le
      have hint : (2 : ℝ≥0∞) ^ (m + c) * fairCoinMeasure (U m) ≤ (2 : ℝ≥0∞) ^ c := by
        have hUm := hU_ce.measurableSet m
        have hlhs : (∫⁻ Y, (2 : ℝ≥0∞) ^ (m + c) * (U m).indicator 1 Y ∂fairCoinMeasure) =
            (2 : ℝ≥0∞) ^ (m + c) * fairCoinMeasure (U m) := by
          rw [MeasureTheory.lintegral_const_mul _ (measurable_one.indicator hUm),
            MeasureTheory.lintegral_indicator_one hUm]
        have hrhs : (∫⁻ Y, (∑' k : ℕ, (S k).indicator 1 Y) ∂fairCoinMeasure) =
            ∑' k : ℕ, fairCoinMeasure (S k) := by
          rw [MeasureTheory.lintegral_tsum
            (fun k ↦ (measurable_one.indicator (hS.measurableSet k)).aemeasurable)]
          congr 1; ext k; exact MeasureTheory.lintegral_indicator_one (hS.measurableSet k)
        exact hlhs ▸ (MeasureTheory.lintegral_mono hpw).trans (hrhs.le.trans hBc)
      have hmc0 : (2 : ℝ≥0∞) ^ (m + c) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hmctop : (2 : ℝ≥0∞) ^ (m + c) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      have hc0 : (2 : ℝ≥0∞) ^ c ≠ 0 := pow_ne_zero _ two_ne_zero
      have hctop : (2 : ℝ≥0∞) ^ c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      have hcc : (2 : ℝ≥0∞)⁻¹ ^ c * (2 : ℝ≥0∞) ^ c = 1 := by
        rw [← ENNReal.inv_pow, ENNReal.inv_mul_cancel hc0 hctop]
      calc fairCoinMeasure (U m)
          = ((2 : ℝ≥0∞) ^ (m + c))⁻¹ * ((2 : ℝ≥0∞) ^ (m + c) * fairCoinMeasure (U m)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hmc0 hmctop, one_mul]
        _ ≤ ((2 : ℝ≥0∞) ^ (m + c))⁻¹ * (2 : ℝ≥0∞) ^ c := by gcongr
        _ = (2 : ℝ≥0∞)⁻¹ ^ m * ((2 : ℝ≥0∞)⁻¹ ^ c * (2 : ℝ≥0∞) ^ c) := by
            rw [ENNReal.inv_pow, pow_add, mul_assoc]
        _ = (2 : ℝ≥0∞)⁻¹ ^ m := by rw [hcc, mul_one]
    have hXinf : {k : ℕ | X ∈ S k}.Infinite := capturesSolovay_iff_infinite.mp hcap
    refine isMartinLofRandom_iff.mp hX U (isMartinLofTest_iff.mpr ⟨hU_ce, hU_meas⟩)
      (Set.mem_iInter.mpr fun m ↦ ?_)
    obtain ⟨F, hFsub, hFcard⟩ := hXinf.exists_subset_card_eq (2 ^ (m + c))
    exact ⟨F, hFcard, fun k hk ↦ hFsub hk⟩
  · exact h V hV.isSolovayTest
      (capturesSolovay_iff_forall_exists_ge.mpr fun N ↦ ⟨N, le_rfl, Set.mem_iInter.mp hmem N⟩)

/-- Non-vacuity witness: there exists a Solovay test on `ℕ → Bool`. -/
theorem exists_isSolovayTest : ∃ S : ℕ → Set (ℕ → Bool), IsSolovayTest S :=
  ⟨universalMLTest, isMartinLofTest_universalMLTest.isSolovayTest⟩

/-- Non-tautology witness: some sequence of subsets of `ℕ → Bool` is not a Solovay test. -/
theorem exists_not_isSolovayTest : ∃ S : ℕ → Set (ℕ → Bool), ¬ IsSolovayTest S :=
  ⟨fun _ ↦ Set.univ, fun hS ↦ hS.tsum_measure_ne_top (by simp)⟩

/-- Active witness: there exist a Solovay test `S` and a sequence `X` captured by `S`. -/
theorem exists_capturesSolovay :
    ∃ (S : ℕ → Set (ℕ → Bool)) (X : ℕ → Bool), IsSolovayTest S ∧ CapturesSolovay S X := by
  obtain ⟨X, hX⟩ := exists_not_isMartinLofRandom
  have hmem : X ∈ ⋂ m : ℕ, universalMLTest m := by
    by_contra hnot; exact hX (isMartinLofRandom_iff_not_mem_universalMLTest.mpr hnot)
  exact ⟨universalMLTest, X, isMartinLofTest_universalMLTest.isSolovayTest,
    capturesSolovay_iff_forall_exists_ge.mpr fun N ↦ ⟨N, le_rfl, Set.mem_iInter.mp hmem N⟩⟩

/-- Separation witness: there exist a Solovay test `S` and a sequence `X` not captured by `S`. -/
theorem exists_not_capturesSolovay :
    ∃ (S : ℕ → Set (ℕ → Bool)) (X : ℕ → Bool), IsSolovayTest S ∧ ¬ CapturesSolovay S X := by
  obtain ⟨X, hX⟩ := exists_isMartinLofRandom
  have hS := isMartinLofTest_universalMLTest.isSolovayTest
  exact ⟨universalMLTest, X, hS, isMartinLofRandom_iff_forall_solovay.mp hX universalMLTest hS⟩

/-- **Solovay Cylinder-Series Finiteness**: if `R : ℕ × List Bool → Prop` is r.e. and
`∑' p : {x | R x}, 2⁻¹ ^ |p.2| ≠ ⊤`, then every Martin-Löf random `X` belongs to
`PiNat.wordCylinder p.2` for only finitely many `p` satisfying `R p`. -/
theorem solovay_finite_of_isMartinLofRandom {R : ℕ × List Bool → Prop} (hR : REPred R)
    (hsum : (∑' p : {x : ℕ × List Bool | R x}, (2 : ℝ≥0∞)⁻¹ ^ p.val.2.length) ≠ ⊤)
    {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    {p : ℕ × List Bool | R p ∧ X ∈ PiNat.wordCylinder p.2}.Finite := by
  let Q (a : ℕ × List Bool) : Prop :=
    ∃ p : ℕ × List Bool,
      Encodable.decode a.1 = some p ∧ Encodable.encode p = a.1 ∧ p.2 = a.2 ∧ R p
  let S (z : ℕ) : Set (ℕ → Bool) := ⋃ (σ : List Bool) (_ : Q (z, σ)), PiNat.wordCylinder σ
  have hQ_re : REPred Q := by
    let pVal (a : ℕ × List Bool) : ℕ × List Bool :=
      (Encodable.decode (α := ℕ × List Bool) a.1).getD (0, [])
    have hpVal : Primrec pVal :=
      Primrec.option_getD_default.comp (Primrec.decode.comp Primrec.fst)
    have hcond : Primrec (fun a : ℕ × List Bool ↦
        decide (Encodable.decode a.1 = some (pVal a) ∧
          Encodable.encode (pVal a) = a.1 ∧ (pVal a).2 = a.2)) :=
      ((Primrec.eq.comp (Primrec.decode.comp Primrec.fst) (Primrec.option_some.comp hpVal)).and
        ((Primrec.eq.comp (Primrec.encode.comp hpVal) Primrec.fst).and
          (Primrec.eq.comp (Primrec.snd.comp hpVal) Primrec.snd))).decide
    refine (rePred_and_left hcond.to_comp (rePred_comp hR hpVal.to_comp)).of_eq fun a ↦ ?_
    simp only [Q, pVal, decide_eq_true_eq]
    refine ⟨fun ⟨⟨hdec, henc, h2⟩, hRp⟩ ↦ ⟨_, hdec, henc, h2, hRp⟩,
      fun ⟨p, hdec, henc, h2, hRp⟩ ↦ ?_⟩
    rw [hdec]; exact ⟨⟨rfl, henc, h2⟩, hRp⟩
  have hS_ce : IsUniformCEOpenSeq S := isUniformCEOpenSeq_iff.mpr ⟨Q, hQ_re, fun _ ↦ rfl⟩
  let ι : {x : ℕ × List Bool | R x} → ℕ := fun q ↦ Encodable.encode q.val
  have hι_inj : Function.Injective ι := Encodable.encode_injective.comp Subtype.val_injective
  have hS_apply : ∀ q : {x : ℕ × List Bool | R x},
      fairCoinMeasure (S (ι q)) = (2 : ℝ≥0∞)⁻¹ ^ q.val.2.length := by
    intro q
    have hSq : S (ι q) = PiNat.wordCylinder q.val.2 := by
      ext Y
      simp only [S, Q, ι, Encodable.encodek, Option.some.injEq, Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨σ, ⟨p, hp, _, hσ, _⟩, hY⟩ ↦ ?_,
        fun hY ↦ ⟨q.val.2, ⟨q.val, rfl, rfl, rfl, q.property⟩, hY⟩⟩
      cases hp; cases hσ; exact hY
    rw [hSq, fairCoinMeasure_wordCylinder]
  have hsupp : Function.support (fun z ↦ fairCoinMeasure (S z)) ⊆ Set.range ι := by
    intro z hz; rw [Function.mem_support] at hz; by_contra hnot; refine hz ?_
    have hSz : S z = ∅ := by
      ext Y; simp only [S, Q, Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨p, -, henc, -, hRp⟩, -⟩; exact hnot ⟨⟨p, hRp⟩, henc⟩
    simp [hSz]
  have htsum_eq : (∑' z : ℕ, fairCoinMeasure (S z)) =
      ∑' q : {x : ℕ × List Bool | R x}, (2 : ℝ≥0∞)⁻¹ ^ q.val.2.length := by
    rw [← Function.Injective.tsum_eq hι_inj hsupp]; congr 1; ext q; exact hS_apply q
  have hS_sol : IsSolovayTest S := ⟨hS_ce, htsum_eq ▸ hsum⟩
  have hnot_cap : ¬ CapturesSolovay S X := isMartinLofRandom_iff_forall_solovay.mp hX S hS_sol
  have hfin_z : {z : ℕ | X ∈ S z}.Finite :=
    Set.not_infinite.mp (capturesSolovay_iff_infinite.not.mp hnot_cap)
  refine (hfin_z.preimage Encodable.encode_injective.injOn).subset fun p ⟨hRp, hXp⟩ ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Q, Encodable.encodek,
    Option.some.injEq, Set.mem_iUnion, exists_prop]
  exact ⟨p.2, ⟨p, rfl, rfl, rfl, hRp⟩, hXp⟩

/-- If an r.e. predicate `A : List Bool → Prop` satisfies `∑' σ : {σ | A σ}, 2⁻¹ ^ |σ| ≠ ⊤`, then
every Martin-Löf random `X` belongs to `PiNat.wordCylinder σ` for only finitely many `σ`
with `A σ`. -/
theorem finite_wordCylinder_of_rePred_tsum_ne_top {A : List Bool → Prop} (hA : REPred A)
    (hsum : (∑' σ : {σ : List Bool | A σ}, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length) ≠ ⊤)
    {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    {σ : List Bool | A σ ∧ X ∈ PiNat.wordCylinder σ}.Finite := by
  let R (p : ℕ × List Bool) : Prop := p.1 = 0 ∧ A p.2
  have hc0 : Computable (fun p : ℕ × List Bool ↦ decide (p.1 = 0)) :=
    ((Primrec.eq.comp Primrec.fst (Primrec.const 0)).decide).to_comp
  have hR : REPred R :=
    (rePred_and_left hc0 (rePred_comp hA Computable.snd)).of_eq fun p ↦ by simp [R]
  let e : {σ : List Bool | A σ} ≃ {x : ℕ × List Bool | R x} :=
    { toFun := fun σ ↦ ⟨(0, σ.val), ⟨rfl, σ.property⟩⟩
      invFun := fun p ↦ ⟨p.val.2, p.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hk, _⟩ ↦ Subtype.ext (Prod.ext hk.symm rfl) }
  have hsumR : (∑' p : {x : ℕ × List Bool | R x}, (2 : ℝ≥0∞)⁻¹ ^ p.val.2.length) ≠ ⊤ :=
    (Equiv.tsum_eq e (fun p : {x : ℕ × List Bool | R x} ↦ (2 : ℝ≥0∞)⁻¹ ^ p.val.2.length)) ▸ hsum
  have hfin := solovay_finite_of_isMartinLofRandom hR hsumR hX
  have hinj : Function.Injective (fun σ : List Bool ↦ ((0 : ℕ), σ)) := fun _ _ h ↦
    (Prod.mk.inj h).2
  exact (hfin.preimage hinj.injOn).subset fun σ ⟨hAσ, hXσ⟩ ↦ ⟨⟨rfl, hAσ⟩, hXσ⟩

/-- If an r.e. predicate `A : List Bool → Prop` satisfies `∑' σ : {σ | A σ}, 2⁻¹ ^ |σ| ≠ ⊤`, then
for every Martin-Löf random `X`, `A (prefixWord X n)` holds for only finitely many `n : ℕ`. -/
theorem finite_prefixWord_of_rePred_tsum_ne_top {A : List Bool → Prop} (hA : REPred A)
    (hsum : (∑' σ : {σ : List Bool | A σ}, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length) ≠ ⊤)
    {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    {n : ℕ | A (prefixWord X n)}.Finite := by
  have hfin := finite_wordCylinder_of_rePred_tsum_ne_top hA hsum hX
  have hinj : Function.Injective (prefixWord X) := fun _ _ h ↦ by
    simpa only [length_prefixWord] using congr_arg List.length h
  exact (hfin.preimage hinj.injOn).subset fun n hn ↦ ⟨hn, by simp⟩

end SolovayTests

end Computability
