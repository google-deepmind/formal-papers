module

public import PaperLib.Computability.AlgorithmicRandomness.KTrivial
public import PaperLib.Computability.AlgorithmicRandomness.Semimeasure

import TauCeti.Computability.RE

/-!
# Kjos-Hanssen's Universal-Oracle-Cover Characterization of Lowness

This module proves Kjos-Hanssen's characterization of lowness for Martin-Löf randomness
(`PaperLib.Computability.isLowForMartinLofRandom_iff_exists_ceOpenSet_cover_universalOracleMLTest`)
under standard Lean axioms: a binary sequence `X : ℕ → Bool` is low for Martin-Löf randomness if
and only if some level `universalOracleMLTest X i` of the relativized universal Martin-Löf test is
contained in an unrelativized c.e. open set `V` of fair-coin measure strictly less than `1`.

## Main results

- `PaperLib.Computability.isCEOpenSet_preimage_prependWord`: prefix-localization preserves
  unrelativized c.e. open sets.
- `PaperLib.Computability.isOracleMartinLofTest_prependWord_image`: prepending a finite word
  preserves oracle Martin-Löf tests.
- `PaperLib.Computability.not_isOracleMartinLofRandom_dropStream`: dropping a finite prefix
  preserves non-randomness relative to an oracle.
- `PaperLib.Computability.isLowForMartinLofRandom_iff_exists_ceOpenSet_cover_universalOracleMLTest`:
  Kjos-Hanssen's universal-oracle-cover characterization of `Computability.IsLowForMartinLofRandom`.

## References

- Bjørn Kjos-Hanssen (2007), *"Low for random reals and positive-measure domination"*,
  *Proceedings of the American Mathematical Society* 135(11), 3703–3709, Theorem 3.2,
  DOI `10.1090/s0002-9939-07-08648-0`.
- André Nies (2009), *Computability and Randomness*, Oxford Logic Guides 51, Oxford University
  Press, Theorem 5.1.11, ISBN `978-0-19-923076-1`,
  DOI `10.1093/acprof:oso/9780199230761.001.0001`.
-/

open Computability
open scoped ENNReal

public section

namespace PaperLib.Computability

section PrefixTools

private lemma preimage_prependWord_wordCylinder (w σ : List Bool) :
    PiNat.prependWord w ⁻¹' PiNat.wordCylinder σ =
      if σ <+: w then Set.univ
      else if w <+: σ then PiNat.wordCylinder (σ.drop w.length)
      else ∅ := by
  split_ifs with h₁ h₂
  · ext Y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact h₁.wordCylinder_subset (PiNat.prependWord_mem_wordCylinder w Y)
  · rcases h₂ with ⟨v, rfl⟩
    have hdrop : (w ++ v).drop w.length = v := by simp
    rw [hdrop]
    ext Y
    simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff]
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · have hi' : w.length + i < (w ++ v).length := by simp; omega
      have h1 := h (w.length + i) hi'
      rw [PiNat.prependWord_apply_length_add,
        List.getElem_append_right (Nat.le_add_right _ _)] at h1
      simpa using h1
    · by_cases hiw : i < w.length
      · rw [PiNat.prependWord_apply_of_lt hiw, List.getElem_append_left hiw]
      · have hwle : w.length ≤ i := Nat.le_of_not_lt hiw
        have hsub : i - w.length < v.length := by simp at hi; omega
        rw [PiNat.prependWord_apply_of_le hwle, List.getElem_append_right hwle]
        exact h (i - w.length) hsub
  · ext Y
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hY
    have hdisj : Disjoint (PiNat.wordCylinder w) (PiNat.wordCylinder σ) :=
      PiNat.disjoint_wordCylinder_iff.mpr fun h ↦ h.elim h₂ h₁
    exact Set.disjoint_left.mp hdisj (PiNat.prependWord_mem_wordCylinder w Y) hY

private def localizeWord (w σ : List Bool) : List (List Bool) :=
  if σ <+: w then [[]]
  else if w <+: σ then [σ.drop w.length]
  else []

private lemma primrec_localizeWord (w : List Bool) : Primrec (localizeWord w) :=
  Primrec.ite (List.primrecRel_isPrefix.comp Primrec.id (Primrec.const w))
    (Primrec.const [[]])
    (Primrec.ite (List.primrecRel_isPrefix.comp (Primrec.const w) Primrec.id)
      (Primrec.list_cons.comp (Primrec.list_drop.comp (Primrec.const w.length) Primrec.id)
        (Primrec.const []))
      (Primrec.const []))

private lemma biUnion_localizeWord (w σ : List Bool) :
    (⋃ v ∈ localizeWord w σ, PiNat.wordCylinder v) =
      PiNat.prependWord w ⁻¹' PiNat.wordCylinder σ := by
  rw [preimage_prependWord_wordCylinder, localizeWord]
  split_ifs <;> simp

/-- Prefix-localization preserves unrelativized c.e. open sets on Cantor space `ℕ → Bool`. -/
theorem isCEOpenSet_preimage_prependWord {V : Set (ℕ → Bool)} (hV : IsCEOpenSet V)
    (w : List Bool) : IsCEOpenSet (PiNat.prependWord w ⁻¹' V) := by
  obtain ⟨L, hLprim, hLpref, hVEq⟩ := isCEOpenSet_iff_exists_primrec_stageList.mp hV
  let L' : ℕ → List (List Bool) := fun s ↦ ((L s).map (localizeWord w)).flatten
  have hL'prim : Primrec L' :=
    Primrec.list_flatten.comp (Primrec.list_map hLprim ((primrec_localizeWord w).comp Primrec.snd))
  have hL'pref : ∀ ⦃s₁ s₂ : ℕ⦄, s₁ ≤ s₂ → L' s₁ <+: L' s₂ := by
    intro s₁ s₂ hle
    rcases hLpref hle with ⟨r, hr⟩
    refine ⟨(r.map (localizeWord w)).flatten, ?_⟩
    simp [L', ← hr]
  refine isCEOpenSet_iff_exists_primrec_stageList.mpr ⟨L', hL'prim, hL'pref, ?_⟩
  rw [hVEq, Set.preimage_iUnion]
  ext Y
  simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop, L', List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨s, σ, hσ, hY⟩
    have hY' : Y ∈ ⋃ v ∈ localizeWord w σ, PiNat.wordCylinder v := by
      rw [biUnion_localizeWord]; exact hY
    rcases Set.mem_iUnion₂.mp hY' with ⟨v, hv, hYv⟩
    exact ⟨s, v, ⟨localizeWord w σ, ⟨σ, hσ, rfl⟩, hv⟩, hYv⟩
  · rintro ⟨s, v, ⟨_, ⟨σ, hσ, rfl⟩, hv⟩, hYv⟩
    have hY' : Y ∈ ⋃ v ∈ localizeWord w σ, PiNat.wordCylinder v :=
      Set.mem_iUnion₂.mpr ⟨v, hv, hYv⟩
    rw [biUnion_localizeWord] at hY'
    exact ⟨s, σ, hσ, hY'⟩

private lemma image_prependWord_wordCylinder (w σ : List Bool) :
    PiNat.prependWord w '' PiNat.wordCylinder σ = PiNat.wordCylinder (w ++ σ) := by
  ext X
  simp only [Set.mem_image]
  refine ⟨?_, fun hX ↦ ?_⟩
  · rintro ⟨Y, hY, rfl⟩
    have hpre := preimage_prependWord_wordCylinder w (w ++ σ)
    rw [Set.ext_iff] at hpre
    have hY' := (hpre Y).mpr
    simp only [Set.mem_preimage] at hY'
    refine hY' ?_
    split_ifs with h₁ h₂
    · trivial
    · simpa using hY
    · exact False.elim (h₂ (List.prefix_append w σ))
  · refine ⟨dropStream w.length X, ?_, prependWord_dropStream_of_mem_wordCylinder
        ((List.prefix_append w σ).wordCylinder_subset hX)⟩
    have hpre := preimage_prependWord_wordCylinder w (w ++ σ)
    have hmem : dropStream w.length X ∈ PiNat.prependWord w ⁻¹' PiNat.wordCylinder (w ++ σ) := by
      rw [Set.mem_preimage, prependWord_dropStream_of_mem_wordCylinder
        ((List.prefix_append w σ).wordCylinder_subset hX)]
      exact hX
    rw [hpre] at hmem
    split_ifs at hmem with h₁ h₂
    · have hnil : σ = [] := by
        have hlen := h₁.length_le
        simpa using hlen
      simp [hnil]
    · simpa using hmem
    · exact False.elim (h₂ (List.prefix_append w σ))

/-- Prepending a finite binary word `w` to every level of an `X`-Martin-Löf test yields an
`X`-Martin-Löf test. -/
theorem isOracleMartinLofTest_prependWord_image {X : ℕ → Bool} {T : ℕ → Set (ℕ → Bool)}
    (hT : IsOracleMartinLofTest X T) (w : List Bool) :
    IsOracleMartinLofTest X (fun m ↦ PiNat.prependWord w '' T m) := by
  obtain ⟨R, hR, hTEq⟩ := isUniformOracleCEOpenSeq_iff.mp hT.isUniformOracleCEOpenSeq
  refine isOracleMartinLofTest_iff.mpr ⟨?_, fun m ↦ ?_⟩
  · refine isUniformOracleCEOpenSeq_iff.mpr
      ⟨fun p ↦ w <+: p.2 ∧ R (p.1, p.2.drop w.length), ?_, fun m ↦ ?_⟩
    · have hpref : ComputablePredIn {(boolSeqSet X).oracle}
          (fun p : ℕ × List Bool ↦ w <+: p.2) :=
        ComputablePred.computablePredIn
          (List.primrecRel_isPrefix.comp (Primrec.const w) Primrec.snd).computablePred
      have hdrop : ComputableIn {(boolSeqSet X).oracle}
          (fun p : ℕ × List Bool ↦ (p.1, p.2.drop w.length)) :=
        (Primrec.fst.pair
          (Primrec.list_drop.comp (Primrec.const w.length) Primrec.snd)).computableIn
      exact hpref.rePredIn.and (hR.preimage hdrop)
    · rw [hTEq m, Set.image_iUnion₂]
      ext Y
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨σ, hσ, hY⟩ ↦ ⟨w ++ σ, ⟨List.prefix_append w σ, by simpa using hσ⟩, ?_⟩,
        fun ⟨τ, ⟨hpref, hτ⟩, hY⟩ ↦ ?_⟩
      · rwa [image_prependWord_wordCylinder] at hY
      · rcases hpref with ⟨σ, rfl⟩
        refine ⟨σ, by simpa using hτ, ?_⟩
        rwa [image_prependWord_wordCylinder]
  · have hsub : PiNat.prependWord w '' T m =
        (PiNat.prependWord w '' T m) ∩ PiNat.wordCylinder w := by
      refine Set.Subset.antisymm (Set.subset_inter subset_rfl ?_) Set.inter_subset_left
      rintro _ ⟨Y, _, rfl⟩
      exact PiNat.prependWord_mem_wordCylinder w Y
    have hpre : PiNat.prependWord w ⁻¹' (PiNat.prependWord w '' T m) = T m := by
      ext Y
      simp only [Set.mem_preimage, Set.mem_image]
      refine ⟨fun ⟨Z, hZ, hEq⟩ ↦ ?_, fun hY ↦ ⟨Y, hY, rfl⟩⟩
      have hYZ : Z = Y := by
        simpa [dropStream_prependWord] using congr_arg (dropStream w.length) hEq
      exact hYZ ▸ hZ
    have hmeas : MeasurableSet (PiNat.prependWord w '' T m) := by
      rw [hTEq m, Set.image_iUnion₂]
      refine MeasurableSet.iUnion fun σ ↦ MeasurableSet.iUnion fun _ ↦ ?_
      rw [image_prependWord_wordCylinder]
      exact PiNat.measurableSet_wordCylinder (w ++ σ)
    rw [hsub, fairCoinMeasure_inter_wordCylinder_eq hmeas w, hpre]
    calc (2 : ℝ≥0∞)⁻¹ ^ w.length * fairCoinMeasure (T m)
        ≤ 1 * fairCoinMeasure (T m) := by
          gcongr
          exact pow_le_one₀ (by positivity) (by norm_num)
      _ = fairCoinMeasure (T m) := one_mul _
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m := hT.measure_le m

private lemma isUniformOracleCEOpenSeq_preimage_prependWord {X : ℕ → Bool}
    {T : ℕ → Set (ℕ → Bool)} (hT : IsUniformOracleCEOpenSeq X T) (w : List Bool) :
    IsUniformOracleCEOpenSeq X (fun m ↦ PiNat.prependWord w ⁻¹' T (m + w.length)) := by
  obtain ⟨R, hR, hTEq⟩ := isUniformOracleCEOpenSeq_iff.mp hT
  have hR₁ : REPredIn {(boolSeqSet X).oracle}
      (fun p : ℕ × List Bool ↦ p.2 = [] ∧ ∃ σ : List Bool, σ <+: w ∧ R (p.1 + w.length, σ)) := by
    have hcore : REPredIn {(boolSeqSet X).oracle}
        (fun q : (ℕ × List Bool) × ℕ ↦
          (q.1.2 = [] ∧ q.2 ≤ w.length) ∧ R (q.1.1 + w.length, w.take q.2)) := by
      have hc : ComputablePredIn {(boolSeqSet X).oracle}
          (fun q : (ℕ × List Bool) × ℕ ↦ q.1.2 = [] ∧ q.2 ≤ w.length) :=
        ComputablePred.computablePredIn
          ((Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const [])).and
            (Primrec.nat_le.comp Primrec.snd (Primrec.const w.length))).computablePred
      have hf : ComputableIn {(boolSeqSet X).oracle}
          (fun q : (ℕ × List Bool) × ℕ ↦ (q.1.1 + w.length, w.take q.2)) :=
        ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.const w.length)).pair
          (Primrec.list_take.comp Primrec.snd (Primrec.const w))).computableIn
      exact hc.rePredIn.and (hR.preimage hf)
    have hcoe : REPredIn {(boolSeqSet X).oracle}
        (fun p : ℕ × List Bool ↦ ∃ k : ℕ,
          (p.2 = [] ∧ k ≤ w.length) ∧ R (p.1 + w.length, w.take k)) := by
      rw [(boolSeqSet X).oracle_eq_indicator] at hcore ⊢
      exact hcore.exists_nat
    refine hcoe.of_eq fun p ↦ ?_
    constructor
    · rintro ⟨k, ⟨hp2, _⟩, hRk⟩
      exact ⟨hp2, w.take k, List.take_prefix k w, hRk⟩
    · rintro ⟨hp2, σ, hσw, hRσ⟩
      rcases hσw with ⟨r, rfl⟩
      exact ⟨σ.length, ⟨hp2, by simp⟩, by simpa using hRσ⟩
  have hR₂ : REPredIn {(boolSeqSet X).oracle}
      (fun p : ℕ × List Bool ↦ R (p.1 + w.length, w ++ p.2)) :=
    hR.preimage ((Primrec.nat_add.comp Primrec.fst (Primrec.const w.length)).pair
      (Primrec.list_append.comp (Primrec.const w) Primrec.snd)).computableIn
  have hRor : REPredIn {(boolSeqSet X).oracle}
      (fun p : ℕ × List Bool ↦
        (p.2 = [] ∧ ∃ σ : List Bool, σ <+: w ∧ R (p.1 + w.length, σ)) ∨
          R (p.1 + w.length, w ++ p.2)) := by
    rw [(boolSeqSet X).oracle_eq_indicator] at hR₁ hR₂ ⊢
    exact hR₁.or hR₂
  refine isUniformOracleCEOpenSeq_iff.mpr ⟨_, hRor, fun m ↦ ?_⟩
  rw [hTEq (m + w.length), Set.preimage_iUnion₂]
  ext Y
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨σ, hσ, hY⟩
    rw [preimage_prependWord_wordCylinder] at hY
    split_ifs at hY with h₁ h₂
    · exact ⟨[], Or.inl ⟨rfl, σ, h₁, hσ⟩, by simp⟩
    · rcases h₂ with ⟨v, rfl⟩
      exact ⟨v, Or.inr hσ, by simpa using hY⟩
    · exact False.elim hY
  · rintro ⟨v, (⟨rfl, σ, hσw, hσ⟩ | hwv), hYv⟩
    · refine ⟨σ, hσ, ?_⟩
      rw [preimage_prependWord_wordCylinder]
      simp [hσw]
    · refine ⟨w ++ v, hwv, ?_⟩
      rw [preimage_prependWord_wordCylinder]
      split_ifs with h₁ h₂
      · trivial
      · simpa using hYv
      · exact False.elim (h₂ (List.prefix_append w v))

/-- Dropping a finite prefix of length `n` preserves non-randomness relative to any oracle `X`. -/
theorem not_isOracleMartinLofRandom_dropStream {X R : ℕ → Bool}
    (hR : ¬ IsOracleMartinLofRandom X R) (n : ℕ) :
    ¬ IsOracleMartinLofRandom X (dropStream n R) := by
  obtain ⟨T, hT, hRT⟩ := not_isOracleMartinLofRandom_iff.mp hR
  let w : List Bool := prefixWord R n
  have hwlen : w.length = n := length_prefixWord R n
  let S : ℕ → Set (ℕ → Bool) := fun m ↦ PiNat.prependWord w ⁻¹' T (m + w.length)
  have hS : IsOracleMartinLofTest X S := by
    refine isOracleMartinLofTest_iff.mpr
      ⟨isUniformOracleCEOpenSeq_preimage_prependWord hT.isUniformOracleCEOpenSeq w, fun m ↦ ?_⟩
    have hmul : (2 : ℝ≥0∞)⁻¹ ^ w.length * fairCoinMeasure (S m) ≤
        (2 : ℝ≥0∞)⁻¹ ^ w.length * (2 : ℝ≥0∞)⁻¹ ^ m := by
      calc (2 : ℝ≥0∞)⁻¹ ^ w.length * fairCoinMeasure (S m)
          ≤ fairCoinMeasure (T (m + w.length)) :=
            two_inv_pow_mul_fairCoinMeasure_preimage_prependWord_le (hT.measurableSet _) w
        _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + w.length) := hT.measure_le (m + w.length)
        _ = (2 : ℝ≥0∞)⁻¹ ^ w.length * (2 : ℝ≥0∞)⁻¹ ^ m := by rw [pow_add, mul_comm]
    have hne0 : (2 : ℝ≥0∞)⁻¹ ^ w.length ≠ 0 :=
      pow_ne_zero w.length (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
    have hnetop : (2 : ℝ≥0∞)⁻¹ ^ w.length ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
    exact (ENNReal.mul_le_mul_iff_right hne0 hnetop).mp hmul
  refine not_isOracleMartinLofRandom_iff.mpr ⟨S, hS, Set.mem_iInter.mpr fun m ↦ ?_⟩
  change PiNat.prependWord w (dropStream n R) ∈ T (m + w.length)
  rw [prependWord_prefixWord_dropStream n R]
  exact Set.mem_iInter.mp hRT (m + w.length)

end PrefixTools

section DisjointCoverAndSufficiency

private def disjointizeList : List (List Bool) → List (List Bool) → List (List Bool)
  | acc, [] => acc
  | acc, σ :: rest => disjointizeList (acc ++ cylinderDiffList σ acc) rest

private lemma primrec_disjointizeList : Primrec₂ disjointizeList := by
  have hstep : Primrec₂ (fun (accL : List (List Bool) × List (List Bool))
      (p : List (List Bool) × List Bool) ↦ p.1 ++ cylinderDiffList p.2 p.1) :=
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (primrec_cylinderDiffList.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd))).to₂
  have hfold : Primrec₂ (fun (acc : List (List Bool)) (L : List (List Bool)) ↦
      L.foldl (fun a σ ↦ a ++ cylinderDiffList σ a) acc) :=
    Primrec.list_foldl Primrec.snd Primrec.fst hstep
  refine hfold.of_eq fun acc L ↦ ?_
  induction L generalizing acc with
  | nil => rfl
  | cons σ rest ih => exact ih (acc ++ cylinderDiffList σ acc)

private lemma isPrefix_disjointizeList (acc L : List (List Bool)) :
    acc <+: disjointizeList acc L := by
  induction L generalizing acc with
  | nil => exact List.prefix_refl acc
  | cons σ rest ih => exact (List.prefix_append _ _).trans (ih _)

private lemma isPrefixFree_append_cylinderDiffList {acc : List (List Bool)}
    (hacc : InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ acc}) (σ : List Bool) :
    InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ acc ++ cylinderDiffList σ acc} := by
  intro u hu v hv hpref
  simp only [Set.mem_ofPred_eq, List.mem_append] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hacc u hu v hv hpref
  · exact False.elim ((mem_cylinderDiffList_iff.mp hv).2.2 u hu hpref)
  · have hlenu : u.length = max σ.length (maxLenList acc) := length_mem_cylinderDiffList hu
    have hlenv : v.length ≤ maxLenList acc := length_le_maxLenList hv
    have hle := hpref.length_le
    have hEqlen : u.length = v.length := by omega
    rcases hpref with ⟨r, rfl⟩
    have hr : r = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_append] at hEqlen; omega)
    subst hr
    simp only [List.append_nil] at hv
    exact False.elim ((mem_cylinderDiffList_iff.mp hu).2.2 u hv (List.prefix_refl u))
  · exact isPrefixFree_cylinderDiffList σ acc u hu v hv hpref

private lemma isPrefixFree_disjointizeList {acc : List (List Bool)}
    (hacc : InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ acc}) (L : List (List Bool)) :
    InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ disjointizeList acc L} := by
  induction L generalizing acc with
  | nil => exact hacc
  | cons σ rest ih => exact ih (isPrefixFree_append_cylinderDiffList hacc σ)

private lemma biUnion_disjointizeList (acc L : List (List Bool)) :
    (⋃ τ ∈ disjointizeList acc L, PiNat.wordCylinder τ) =
      (⋃ τ ∈ acc, PiNat.wordCylinder τ) ∪ (⋃ σ ∈ L, PiNat.wordCylinder σ) := by
  induction L generalizing acc with
  | nil => simp [disjointizeList]
  | cons σ rest ih =>
    rw [disjointizeList, ih]
    have hstep : (⋃ τ ∈ acc ++ cylinderDiffList σ acc, PiNat.wordCylinder τ) =
        (⋃ τ ∈ acc, PiNat.wordCylinder τ) ∪ PiNat.wordCylinder σ := by
      have happ : (⋃ τ ∈ acc ++ cylinderDiffList σ acc, PiNat.wordCylinder τ) =
          (⋃ τ ∈ acc, PiNat.wordCylinder τ) ∪
            (⋃ τ ∈ cylinderDiffList σ acc, PiNat.wordCylinder τ) := by
        ext X; simp [or_and_right, exists_or]
      rw [happ, ← wordCylinder_diff_biUnion_eq_cylinderDiffList, Set.union_sdiff_self]
    rw [hstep]
    ext X
    simp [Set.mem_union, or_left_comm, or_assoc]

private def disjointStageList (L : ℕ → List (List Bool)) : ℕ → List (List Bool)
  | 0 => []
  | s + 1 => disjointizeList (disjointStageList L s) (L s)

private lemma primrec_disjointStageList {L : ℕ → List (List Bool)} (hL : Primrec L) :
    Primrec (disjointStageList L) := by
  refine (Primrec.nat_rec₁ [] (primrec_disjointizeList.comp Primrec.snd
    (hL.comp Primrec.fst)).to₂).of_eq fun s ↦ ?_
  induction s with
  | zero => rfl
  | succ s ih => simp [disjointStageList, ih]

private lemma isPrefix_disjointStageList_of_le (L : ℕ → List (List Bool)) {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) : disjointStageList L s₁ <+: disjointStageList L s₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih => exact ih.trans (isPrefix_disjointizeList _ _)

private lemma isPrefixFree_disjointStageList (L : ℕ → List (List Bool)) (s : ℕ) :
    InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ disjointStageList L s} := by
  induction s with
  | zero => intro u hu; simp [disjointStageList] at hu
  | succ s ih => exact isPrefixFree_disjointizeList ih (L s)

private lemma biUnion_disjointStageList (L : ℕ → List (List Bool)) :
    (⋃ s : ℕ, ⋃ τ ∈ disjointStageList L s, PiNat.wordCylinder τ) =
      ⋃ s : ℕ, ⋃ σ ∈ L s, PiNat.wordCylinder σ := by
  ext X
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨s, τ, hτ, hX⟩ ↦ ?_, fun ⟨s, σ, hσ, hX⟩ ↦ ?_⟩
  · induction s generalizing τ with
    | zero => simp [disjointStageList] at hτ
    | succ s ih =>
      have hmem : X ∈ ⋃ τ ∈ disjointStageList L (s + 1), PiNat.wordCylinder τ :=
        Set.mem_iUnion₂.mpr ⟨τ, hτ, hX⟩
      rw [disjointStageList, biUnion_disjointizeList] at hmem
      rcases hmem with hmem | hmem
      · rcases Set.mem_iUnion₂.mp hmem with ⟨τ', hτ', hX'⟩
        exact ih τ' hτ' hX'
      · rcases Set.mem_iUnion₂.mp hmem with ⟨σ, hσ, hX'⟩
        exact ⟨s, σ, hσ, hX'⟩
  · have hmem : X ∈ (⋃ τ ∈ disjointStageList L s, PiNat.wordCylinder τ) ∪
        (⋃ σ ∈ L s, PiNat.wordCylinder σ) :=
      Or.inr (Set.mem_iUnion₂.mpr ⟨σ, hσ, hX⟩)
    rw [← biUnion_disjointizeList] at hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨τ, hτ, hX'⟩
    exact ⟨s + 1, τ, hτ, hX'⟩

private def concatListPow (D : ℕ → List (List Bool)) : ℕ → ℕ → List (List Bool)
  | 0, _ => [[]]
  | n + 1, s => ((concatListPow D n s).map fun u ↦ (D s).map fun v ↦ u ++ v).flatten

private lemma primrec_concatListPow {D : ℕ → List (List Bool)} (hD : Primrec D) :
    Primrec₂ (concatListPow D) := by
  have hinner : Primrec₂ (fun (p : ℕ × (ℕ × List (List Bool))) (u : List Bool) ↦
      (D p.1).map fun v ↦ u ++ v) :=
    Primrec.list_map (hD.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hstep : Primrec₂ (fun (s : ℕ) (acc : ℕ × List (List Bool)) ↦
      (acc.2.map fun u ↦ (D s).map fun v ↦ u ++ v).flatten) :=
    (Primrec.list_flatten.comp
      (Primrec.list_map (Primrec.snd.comp Primrec.snd) hinner)).to₂
  have hrec : Primrec₂ (fun (s n : ℕ) ↦ concatListPow D n s) := by
    refine (Primrec.nat_rec (Primrec.const [[]]) hstep).of_eq fun s n ↦ ?_
    induction n with
    | zero => rfl
    | succ n ih => simp [concatListPow, ih]
  exact hrec.comp Primrec.snd Primrec.fst

private lemma isPrefixFree_concat {A B : Set (List Bool)}
    (hA : InformationTheory.IsPrefixFree A) (hB : InformationTheory.IsPrefixFree B) :
    InformationTheory.IsPrefixFree {w : List Bool | ∃ u ∈ A, ∃ v ∈ B, w = u ++ v} := by
  rintro _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ _ ⟨u₂, hu₂, v₂, hv₂, rfl⟩ hpref
  have h1 : u₁ <+: u₂ ++ v₂ := (List.prefix_append u₁ v₁).trans hpref
  have h2 : u₂ <+: u₂ ++ v₂ := List.prefix_append u₂ v₂
  have heq : u₁ = u₂ := by
    rcases List.prefix_or_prefix_of_prefix h1 h2 with hu | hu
    · exact hA u₁ hu₁ u₂ hu₂ hu
    · exact (hA u₂ hu₂ u₁ hu₁ hu).symm
  subst heq
  have hv : v₁ <+: v₂ := by
    rcases hpref with ⟨r, hr⟩
    rw [List.append_assoc] at hr
    exact ⟨r, List.append_cancel_left hr⟩
  rw [hB v₁ hv₁ v₂ hv₂ hv]

private lemma tsum_concat_two_inv_pow {A B : Set (List Bool)}
    (hA : InformationTheory.IsPrefixFree A) :
    (∑' w : {w : List Bool | ∃ u ∈ A, ∃ v ∈ B, w = u ++ v}, (2 : ℝ≥0∞)⁻¹ ^ w.val.length) =
      (∑' u : A, (2 : ℝ≥0∞)⁻¹ ^ u.val.length) * (∑' v : B, (2 : ℝ≥0∞)⁻¹ ^ v.val.length) := by
  let C : Set (List Bool) := {w : List Bool | ∃ u ∈ A, ∃ v ∈ B, w = u ++ v}
  let e : A × B ≃ C :=
    { toFun := fun p ↦ ⟨p.1.val ++ p.2.val, p.1.val, p.1.property, p.2.val, p.2.property, rfl⟩
      invFun := fun w ↦
        let hu := Classical.choose w.property
        let hrest := Classical.choose_spec w.property
        let hv := Classical.choose hrest.2
        ⟨⟨hu, hrest.1⟩, ⟨hv, (Classical.choose_spec hrest.2).1⟩⟩
      left_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
        dsimp only
        have hw : u ++ v ∈ C := ⟨u, hu, v, hv, rfl⟩
        set u' := Classical.choose hw
        have hrest := Classical.choose_spec hw
        set v' := Classical.choose hrest.2
        have hv' := Classical.choose_spec hrest.2
        have hEq : u ++ v = u' ++ v' := hv'.2
        have huu' : u = u' := by
          have h1 : u <+: u' ++ v' := by rw [← hEq]; exact List.prefix_append u v
          have h2 : u' <+: u' ++ v' := List.prefix_append u' v'
          rcases List.prefix_or_prefix_of_prefix h1 h2 with h | h
          · exact hA u hu u' hrest.1 h
          · exact (hA u' hrest.1 u hu h).symm
        have hvv' : v = v' := by
          rw [huu'] at hEq
          exact List.append_cancel_left hEq
        exact Prod.ext (Subtype.ext huu'.symm) (Subtype.ext hvv'.symm)
      right_inv := fun ⟨w, hw⟩ ↦ by
        dsimp only
        have hrest := Classical.choose_spec hw
        have hv' := Classical.choose_spec hrest.2
        exact Subtype.ext hv'.2.symm }
  rw [← e.tsum_eq]
  simp only [e, Equiv.coe_fn_mk, List.length_append, pow_add]
  rw [tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

private lemma primrecRel_mem_list {α : Type*} [Primcodable α] :
    PrimrecRel (fun (L : List α) (x : α) ↦ x ∈ L) := by
  classical
  exact (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun _ _ ↦ by simp

private lemma isLowForMartinLofRandom_of_exists_ceOpenSet_cover {X : ℕ → Bool} {i : ℕ}
    {V : Set (ℕ → Bool)} (hV : IsCEOpenSet V) (hmeas : fairCoinMeasure V < 1)
    (hsub : universalOracleMLTest X i ⊆ V) : IsLowForMartinLofRandom X := by
  obtain ⟨L, hLprim, _, hVEq⟩ := isCEOpenSet_iff_exists_primrec_stageList.mp hV
  let D : ℕ → List (List Bool) := disjointStageList L
  have hDprim : Primrec D := primrec_disjointStageList hLprim
  have hDpref : ∀ ⦃s₁ s₂ : ℕ⦄, s₁ ≤ s₂ → D s₁ <+: D s₂ := fun _ _ h ↦
    isPrefix_disjointStageList_of_le L h
  let S : Set (List Bool) := {v : List Bool | ∃ s : ℕ, v ∈ D s}
  have hSpf : InformationTheory.IsPrefixFree S := by
    rintro u ⟨s₁, hu⟩ v ⟨s₂, hv⟩ hpref
    let s := max s₁ s₂
    exact isPrefixFree_disjointStageList L s u
      ((hDpref (le_max_left s₁ s₂)).subset hu) v
      ((hDpref (le_max_right s₁ s₂)).subset hv) hpref
  have hSV : (⋃ v ∈ S, PiNat.wordCylinder v) = V := by
    rw [hVEq, ← biUnion_disjointStageList L]
    ext Y
    simp only [Set.mem_iUnion, exists_prop, S, Set.mem_ofPred_eq, D]
    exact ⟨fun ⟨v, ⟨s, hv⟩, hY⟩ ↦ ⟨s, v, hv, hY⟩, fun ⟨s, v, hv, hY⟩ ↦ ⟨v, ⟨s, hv⟩, hY⟩⟩
  have hSmeas : (∑' v : S, (2 : ℝ≥0∞)⁻¹ ^ v.val.length) = fairCoinMeasure V := by
    rw [← hSV, fairCoinMeasure_biUnion_of_isPrefixFree hSpf]
  let S_pow : ℕ → Set (List Bool) := fun n ↦ {w : List Bool | ∃ s : ℕ, w ∈ concatListPow D n s}
  have hS_pow_zero : S_pow 0 = {[]} := by
    ext w; simp [S_pow, concatListPow]
  have hS_pow_succ : ∀ n : ℕ, S_pow (n + 1) =
      {w : List Bool | ∃ u ∈ S_pow n, ∃ v ∈ S, w = u ++ v} := by
    intro n
    ext w
    simp only [S_pow, S, Set.mem_ofPred_eq, concatListPow, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨s, l, ⟨u, hu, rfl⟩, hmem⟩
      rcases List.mem_map.mp hmem with ⟨v, hv, rfl⟩
      exact ⟨u, ⟨s, hu⟩, v, ⟨s, hv⟩, rfl⟩
    · rintro ⟨u, ⟨s₁, hu⟩, v, ⟨s₂, hv⟩, rfl⟩
      have hmono : ∀ m : ℕ, ∀ ⦃a b : ℕ⦄, a ≤ b →
          ∀ x ∈ concatListPow D m a, x ∈ concatListPow D m b := by
        intro m
        induction m with
        | zero => intro a b _ x hx; simpa [concatListPow] using hx
        | succ m ih =>
          intro a b hab x hx
          simp only [concatListPow, List.mem_flatten, List.mem_map] at hx ⊢
          rcases hx with ⟨l, ⟨u', hu', rfl⟩, hmem⟩
          rcases List.mem_map.mp hmem with ⟨v', hv', rfl⟩
          exact ⟨(D b).map fun v ↦ u' ++ v, ⟨u', ih hab u' hu', rfl⟩,
            List.mem_map.mpr ⟨v', (hDpref hab).subset hv', rfl⟩⟩
      exact ⟨max s₁ s₂, (D (max s₁ s₂)).map fun v ↦ u ++ v,
        ⟨u, hmono n (le_max_left s₁ s₂) u hu, rfl⟩,
        List.mem_map.mpr ⟨v, (hDpref (le_max_right s₁ s₂)).subset hv, rfl⟩⟩
  have hS_pow_pf : ∀ n : ℕ, InformationTheory.IsPrefixFree (S_pow n) := by
    intro n
    induction n with
    | zero =>
      rw [hS_pow_zero]
      rintro u rfl v rfl _; rfl
    | succ n ih =>
      rw [hS_pow_succ n]
      exact isPrefixFree_concat ih hSpf
  have hS_pow_meas : ∀ n : ℕ,
      fairCoinMeasure (⋃ w ∈ S_pow n, PiNat.wordCylinder w) = fairCoinMeasure V ^ n := by
    intro n
    rw [fairCoinMeasure_biUnion_of_isPrefixFree (hS_pow_pf n)]
    induction n with
    | zero =>
      have hEq : (∑' w : S_pow 0, (2 : ℝ≥0∞)⁻¹ ^ w.val.length) = 1 := by
        have hsub : S_pow 0 = {[]} := hS_pow_zero
        let he : Unit ≃ S_pow 0 :=
          { toFun := fun _ ↦ ⟨[], hsub ▸ Set.mem_singleton []⟩
            invFun := fun _ ↦ ()
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by rw [hsub] at hw; exact hw.symm) }
        rw [← he.tsum_eq, tsum_fintype]
        simp [he]
      simpa using hEq
    | succ n ih =>
      rw [hS_pow_succ n, tsum_concat_two_inv_pow (hS_pow_pf n), ih, hSmeas, pow_succ]
  have htend : Filter.Tendsto (fun k : ℕ ↦ fairCoinMeasure V ^ k) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hmeas
  have hlt : ∀ᶠ k : ℕ in Filter.atTop, fairCoinMeasure V ^ k < (2 : ℝ≥0∞)⁻¹ :=
    htend.eventually (gt_mem_nhds (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top))
  obtain ⟨k, hk⟩ := hlt.exists
  let W : ℕ → Set (ℕ → Bool) := fun m ↦ ⋃ w ∈ S_pow (k * m), PiNat.wordCylinder w
  have hW_test : IsMartinLofTest W := by
    refine isMartinLofTest_iff.mpr ⟨?_, fun m ↦ ?_⟩
    · refine isUniformCEOpenSeq_iff.mpr ⟨fun p ↦ p.2 ∈ S_pow (k * p.1), ?_, fun m ↦ rfl⟩
      have hpred : PrimrecPred (fun q : (ℕ × List Bool) × ℕ ↦
          q.1.2 ∈ concatListPow D (k * q.1.1) q.2) :=
        primrecRel_mem_list.comp
          ((primrec_concatListPow hDprim).comp
            (Primrec.nat_mul.comp (Primrec.const k) (Primrec.fst.comp Primrec.fst))
            Primrec.snd)
          (Primrec.snd.comp Primrec.fst)
      exact ComputablePred.rePred_exists hpred.computablePred
    · rw [hS_pow_meas (k * m), pow_mul]
      exact pow_le_pow_left hk.le m
  refine isLowForMartinLofRandom_iff_forall_imp.mpr fun R hR ↦ ?_
  by_contra hnot
  have hmem_pow : ∀ n : ℕ, R ∈ ⋃ w ∈ S_pow n, PiNat.wordCylinder w := by
    intro n
    induction n with
    | zero =>
      rw [hS_pow_zero]
      exact Set.mem_iUnion₂.mpr ⟨[], Set.mem_singleton [], by simp⟩
    | succ n ih =>
      rcases Set.mem_iUnion₂.mp ih with ⟨u, hu, hRu⟩
      have htail : ¬ IsOracleMartinLofRandom X (dropStream u.length R) :=
        not_isOracleMartinLofRandom_dropStream hnot u.length
      have htailMem : dropStream u.length R ∈ ⋂ m : ℕ, universalOracleMLTest X m := by
        by_contra hnotMem
        exact htail (isOracleMartinLofRandom_iff_not_mem_universalOracleMLTest.mpr hnotMem)
      have htailU : dropStream u.length R ∈ universalOracleMLTest X i :=
        Set.mem_iInter.mp htailMem i
      have htailV : dropStream u.length R ∈ ⋃ v ∈ S, PiNat.wordCylinder v :=
        hSV.symm ▸ hsub htailU
      rcases Set.mem_iUnion₂.mp htailV with ⟨v, hv, hRv⟩
      rw [hS_pow_succ n]
      refine Set.mem_iUnion₂.mpr ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, ?_⟩
      have hEqR : R = PiNat.prependWord u (dropStream u.length R) :=
        (prependWord_dropStream_of_mem_wordCylinder hRu).symm
      rw [hEqR, ← image_prependWord_wordCylinder]
      exact ⟨dropStream u.length R, hRv, rfl⟩
  exact isMartinLofRandom_iff.mp hR W hW_test (Set.mem_iInter.mpr fun m ↦ hmem_pow (k * m))

end DisjointCoverAndSufficiency

section MaximalOperatorAndNecessity

private def coveredInCylCount (L : List (List Bool)) (u : List Bool) : ℕ :=
  ((coveredWordsOfLength L (max u.length (maxLenList L))).filter
    (fun v ↦ decide (u <+: v))).length

private lemma primrec_coveredInCylCount : Primrec₂ coveredInCylCount := by
  have hN : Primrec (fun p : List (List Bool) × List Bool ↦
      max p.2.length (maxLenList p.1)) :=
    Primrec.nat_max.comp (Primrec.list_length.comp Primrec.snd)
      (primrec_maxLenList.comp Primrec.fst)
  have hcov : Primrec (fun p : List (List Bool) × List Bool ↦
      coveredWordsOfLength p.1 (max p.2.length (maxLenList p.1))) :=
    primrec_coveredWordsOfLength.comp Primrec.fst hN
  have hfilt : Primrec (fun p : List (List Bool) × List Bool ↦
      (coveredWordsOfLength p.1 (max p.2.length (maxLenList p.1))).filter
        (fun v ↦ decide (p.2 <+: v))) := by
    have hR : PrimrecRel (fun (v : List Bool) (p : List (List Bool) × List Bool) ↦ p.2 <+: v) :=
      List.primrecRel_isPrefix.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
    refine (hR.listFilter.comp hcov Primrec.id).of_eq fun p ↦ ?_
    exact List.filter_congr fun v _ ↦ by simp
  exact Primrec.list_length.comp hfilt

private lemma fairCoinMeasure_biUnion_inter_wordCylinder (L : List (List Bool)) (u : List Bool) :
    fairCoinMeasure ((⋃ σ ∈ L, PiNat.wordCylinder σ) ∩ PiNat.wordCylinder u) =
      (coveredInCylCount L u : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ max u.length (maxLenList L) := by
  let N := max u.length (maxLenList L)
  let C := (coveredWordsOfLength L N).filter (fun v ↦ decide (u <+: v))
  have hEq : (⋃ σ ∈ L, PiNat.wordCylinder σ) ∩ PiNat.wordCylinder u =
      ⋃ v ∈ C.toFinset, PiNat.wordCylinder v := by
    rw [biUnion_wordCylinder_eq_coveredWordsOfLength (N := N)
      (fun σ hσ ↦ (length_le_maxLenList hσ).trans (le_max_right _ _))]
    ext X
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, List.mem_toFinset, C,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨v, hv, hXv⟩, hXu⟩
      refine ⟨v, ⟨hv, ?_⟩, hXv⟩
      have hvlen : v.length = N := length_mem_coveredWordsOfLength hv
      have huv : u.length ≤ v.length := hvlen ▸ le_max_left _ _
      rw [← mem_wordCylinder_iff_prefixWord.mp hXv]
      exact (mem_wordCylinder_iff_isPrefix huv).mp hXu
    · rintro ⟨v, ⟨hv, huv⟩, hXv⟩
      exact ⟨⟨v, hv, hXv⟩, huv.wordCylinder_subset hXv⟩
  rw [hEq, MeasureTheory.measure_biUnion_finset]
  · have hsum : (∑ v ∈ C.toFinset, fairCoinMeasure (PiNat.wordCylinder v)) =
        ∑ _v ∈ C.toFinset, (2 : ℝ≥0∞)⁻¹ ^ N := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [fairCoinMeasure_wordCylinder,
        length_mem_coveredWordsOfLength (List.mem_filter.mp (List.mem_toFinset.mp hv)).1]
    rw [hsum, Finset.sum_const, nsmul_eq_mul,
      List.toFinset_card_of_nodup ((nodup_coveredWordsOfLength L N).filter _)]
    rfl
  · intro v₁ hv₁ v₂ hv₂ hne
    have hpf := isPrefixFree_coveredWordsOfLength L N
    have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hv₁)).1
    have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hv₂)).1
    exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
      h.elim (fun h12 ↦ hne (hpf v₁ h1 v₂ h2 h12))
        (fun h21 ↦ hne (hpf v₂ h2 v₁ h1 h21).symm)
  · exact fun v _ ↦ PiNat.measurableSet_wordCylinder v

private lemma exists_ceOpenSet_maximal {V : Set (ℕ → Bool)} (hV : IsCEOpenSet V)
    {p q : ℕ} (hp : 0 < p) (hmeas : (q : ℝ≥0∞) * fairCoinMeasure V < (p : ℝ≥0∞)) :
    ∃ M : Set (ℕ → Bool), IsCEOpenSet M ∧ fairCoinMeasure M < 1 ∧
      ∀ u : List Bool, ¬ PiNat.wordCylinder u ⊆ M →
        (q : ℝ≥0∞) * fairCoinMeasure (V ∩ PiNat.wordCylinder u) ≤
          (p : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u) := by
  obtain ⟨L, hLprim, hLpref, hVEq⟩ := isCEOpenSet_iff_exists_primrec_stageList.mp hV
  let S : Set (List Bool) := {u : List Bool |
    (p : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u) <
      (q : ℝ≥0∞) * fairCoinMeasure (V ∩ PiNat.wordCylinder u)}
  let M : Set (ℕ → Bool) := ⋃ u ∈ S, PiNat.wordCylinder u
  have hS_iff : ∀ u : List Bool, u ∈ S ↔
      ∃ s : ℕ, p * 2 ^ (max u.length (maxLenList (L s)) - u.length) <
        q * coveredInCylCount (L s) u := by
    intro u
    let Vs : ℕ → Set (ℕ → Bool) :=
      fun s ↦ (⋃ σ ∈ L s, PiNat.wordCylinder σ) ∩ PiNat.wordCylinder u
    have hmono : Monotone Vs := by
      intro s₁ s₂ hle X ⟨hX₁, hXu⟩
      rcases Set.mem_iUnion₂.mp hX₁ with ⟨σ, hσ, hXσ⟩
      exact ⟨Set.mem_iUnion₂.mpr ⟨σ, (hLpref hle).subset hσ, hXσ⟩, hXu⟩
    have hEqV : V ∩ PiNat.wordCylinder u = ⋃ s : ℕ, Vs s := by
      rw [hVEq, Set.iUnion_inter]
    have hsup : fairCoinMeasure (V ∩ PiNat.wordCylinder u) = ⨆ s : ℕ, fairCoinMeasure (Vs s) := by
      rw [hEqV, hmono.measure_iUnion]
    have hiff_s : (p : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u) <
        (q : ℝ≥0∞) * fairCoinMeasure (V ∩ PiNat.wordCylinder u) ↔
        ∃ s : ℕ, (p : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u) <
          (q : ℝ≥0∞) * fairCoinMeasure (Vs s) := by
      rw [hsup, ENNReal.mul_iSup]
      exact lt_iSup_iff
    rw [Set.mem_ofPred_eq, hiff_s]
    refine exists_congr fun s ↦ ?_
    let N := max u.length (maxLenList (L s))
    have hulen : u.length ≤ N := le_max_left _ _
    have hVs : fairCoinMeasure (Vs s) =
        (coveredInCylCount (L s) u : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N :=
      fairCoinMeasure_biUnion_inter_wordCylinder (L s) u
    rw [hVs, fairCoinMeasure_wordCylinder]
    have h2N0 : (2 : ℝ≥0∞) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
    have h2Ntop : (2 : ℝ≥0∞) ^ N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hmul_cancel : (2 : ℝ≥0∞)⁻¹ ^ N * (2 : ℝ≥0∞) ^ N = 1 := by
      rw [← ENNReal.inv_pow, ENNReal.inv_mul_cancel h2N0 h2Ntop]
    have hmul_u : (2 : ℝ≥0∞)⁻¹ ^ u.length * (2 : ℝ≥0∞) ^ N =
        ((2 ^ (N - u.length) : ℕ) : ℝ≥0∞) := by
      have hsplit : (2 : ℝ≥0∞) ^ N = (2 : ℝ≥0∞) ^ u.length * (2 : ℝ≥0∞) ^ (N - u.length) := by
        rw [← pow_add, Nat.add_sub_of_le hulen]
      have h2u0 : (2 : ℝ≥0∞) ^ u.length ≠ 0 := pow_ne_zero u.length two_ne_zero
      have h2utop : (2 : ℝ≥0∞) ^ u.length ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      rw [hsplit, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel h2u0 h2utop, one_mul]
      norm_cast
    rw [← ENNReal.mul_lt_mul_iff_left h2N0 h2Ntop]
    calc ((p : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ u.length) * (2 : ℝ≥0∞) ^ N <
          ((q : ℝ≥0∞) * ((coveredInCylCount (L s) u : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N)) *
            (2 : ℝ≥0∞) ^ N
        ↔ ((p * 2 ^ (N - u.length) : ℕ) : ℝ≥0∞) <
            ((q * coveredInCylCount (L s) u : ℕ) : ℝ≥0∞) := by
          rw [mul_assoc (p : ℝ≥0∞), hmul_u, mul_assoc (q : ℝ≥0∞),
            mul_assoc (coveredInCylCount (L s) u : ℝ≥0∞), hmul_cancel, mul_one]
          norm_cast
      _ ↔ p * 2 ^ (N - u.length) < q * coveredInCylCount (L s) u := Nat.cast_lt
  have hMce : IsCEOpenSet M := by
    refine isCEOpenSet_iff.mpr ⟨(· ∈ S), ?_, rfl⟩
    have hpow2 : Primrec (fun n : ℕ ↦ 2 ^ n) := by
      refine (Primrec.nat_rec₁ 1
        (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun n ↦ ?_
      induction n with
      | zero => rfl
      | succ n ih => simp [Nat.pow_succ, ih]
    have hpred : PrimrecPred (fun x : List Bool × ℕ ↦
        p * 2 ^ (max x.1.length (maxLenList (L x.2)) - x.1.length) <
          q * coveredInCylCount (L x.2) x.1) := by
      have hN : Primrec (fun x : List Bool × ℕ ↦ max x.1.length (maxLenList (L x.2))) :=
        Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst)
          (primrec_maxLenList.comp (hLprim.comp Primrec.snd))
      have hlhs : Primrec (fun x : List Bool × ℕ ↦
          p * 2 ^ (max x.1.length (maxLenList (L x.2)) - x.1.length)) :=
        Primrec.nat_mul.comp (Primrec.const p)
          (hpow2.comp (Primrec.nat_sub.comp hN (Primrec.list_length.comp Primrec.fst)))
      have hrhs : Primrec (fun x : List Bool × ℕ ↦ q * coveredInCylCount (L x.2) x.1) :=
        Primrec.nat_mul.comp (Primrec.const q)
          (primrec_coveredInCylCount.comp (hLprim.comp Primrec.snd) Primrec.fst)
      exact Primrec.nat_lt.comp hlhs hrhs
    exact (ComputablePred.rePred_exists
      (p := fun (u : List Bool) (s : ℕ) ↦
        p * 2 ^ (max u.length (maxLenList (L s)) - u.length) <
          q * coveredInCylCount (L s) u)
      hpred.computablePred).of_eq fun u ↦ (hS_iff u).symm
  have hMmeas : fairCoinMeasure M < 1 := by
    let Smin := minimalPrefixes S
    have hMEq : M = ⋃ u ∈ Smin, PiNat.wordCylinder u :=
      (biUnion_minimalPrefixes_wordCylinder S).symm
    have hdisj : Pairwise fun u₁ u₂ : Smin ↦
        Disjoint (V ∩ PiNat.wordCylinder u₁.val) (V ∩ PiNat.wordCylinder u₂.val) := by
      intro u₁ u₂ hne
      have hd : Disjoint (PiNat.wordCylinder u₁.val) (PiNat.wordCylinder u₂.val) :=
        PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
          h.elim
            (fun h1 ↦
              hne (Subtype.ext (isPrefixFree_minimalPrefixes S u₁.val u₁.property u₂.val
                  u₂.property h1)))
            (fun h2 ↦
              hne (Subtype.ext (isPrefixFree_minimalPrefixes S u₂.val u₂.property u₁.val
                  u₁.property h2)).symm)
      exact hd.mono Set.inter_subset_right Set.inter_subset_right
    have hpmul : (p : ℝ≥0∞) * fairCoinMeasure M ≤ (q : ℝ≥0∞) * fairCoinMeasure V := by
      rw [hMEq, fairCoinMeasure_biUnion_of_isPrefixFree (isPrefixFree_minimalPrefixes S),
        ← ENNReal.tsum_mul_left]
      calc ∑' u : Smin, (p : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ u.val.length
          ≤ ∑' u : Smin, (q : ℝ≥0∞) * fairCoinMeasure (V ∩ PiNat.wordCylinder u.val) := by
            refine tsum_le_tsum fun u ↦ ?_
            rw [← fairCoinMeasure_wordCylinder]
            exact le_of_lt (minimalPrefixes_subset S u.property)
        _ = (q : ℝ≥0∞) * ∑' u : Smin, fairCoinMeasure (V ∩ PiNat.wordCylinder u.val) :=
            ENNReal.tsum_mul_left
        _ = (q : ℝ≥0∞) * fairCoinMeasure (⋃ u : Smin, V ∩ PiNat.wordCylinder u.val) := by
            have : Countable Smin := Smin.to_countable
            rw [MeasureTheory.measure_iUnion hdisj
              (fun u ↦ hV.measurableSet.inter (PiNat.measurableSet_wordCylinder u.val))]
        _ ≤ (q : ℝ≥0∞) * fairCoinMeasure V := by
            gcongr
            exact Set.iUnion_subset fun _ ↦ Set.inter_subset_left
    have hltp : (p : ℝ≥0∞) * fairCoinMeasure M < (p : ℝ≥0∞) * 1 := by
      simpa only [mul_one] using hpmul.trans_lt hmeas
    have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
    exact (ENNReal.mul_lt_mul_iff_right hp0 hptop).mp hltp
  refine ⟨M, hMce, hMmeas, fun u hnot ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hnot (Set.subset_iUnion₂_of_subset u hlt subset_rfl)

private lemma exists_ratio_lt_of_lt_one {x : ℝ≥0∞} (hx : x < 1) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ (q : ℝ≥0∞) * x < (p : ℝ≥0∞) := by
  have hreal : x.toReal < 1 := by
    have hxtop : x ≠ ⊤ := ne_top_of_lt hx
    simpa using (ENNReal.toReal_lt_toReal hxtop ENNReal.one_ne_top).mpr hx
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 - x.toReal)⁻¹)
  have hpos : 0 < 1 - x.toReal := sub_pos.mpr hreal
  have h1 : 1 < ((k : ℝ) + 1) * (1 - x.toReal) := by
    have hlt1 : (1 - x.toReal)⁻¹ < (k : ℝ) + 1 := hk.trans (lt_add_one _)
    have := (inv_lt_iff_one_lt_mul₀ hpos).mp hlt1
    linarith
  refine ⟨k + 1, k + 2, Nat.succ_pos k, Nat.lt_succ_self (k + 1), ?_⟩
  have hxtop : x ≠ ⊤ := ne_top_of_lt hx
  have hqtop : ((k + 2 : ℕ) : ℝ≥0∞) * x ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hxtop
  rw [← ENNReal.toReal_lt_toReal hqtop (ENNReal.natCast_ne_top _), ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  push_cast
  have hxnonneg : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  nlinarith

private lemma exists_ceOpenSet_cover_of_isLowForMartinLofRandom {X : ℕ → Bool}
    (hX : IsLowForMartinLofRandom X) :
    ∃ (i : ℕ) (V : Set (ℕ → Bool)),
      IsCEOpenSet V ∧ fairCoinMeasure V < 1 ∧ universalOracleMLTest X i ⊆ V := by
  by_contra hno
  push Not at hno
  let U : Set (ℕ → Bool) := universalMLTest 2
  have hUce : IsCEOpenSet U := isMartinLofTest_universalMLTest.isUniformCEOpenSeq.isCEOpenSet 2
  have hUmeas : fairCoinMeasure U < 1 :=
    (isMartinLofTest_universalMLTest.measure_le 2).trans_lt <| by
      have h1 : ((2 : ℝ≥0∞)⁻¹) ^ 2 ≤ (2 : ℝ≥0∞)⁻¹ := by
        rw [sq]
        exact mul_le_of_le_one_right zero_le (by norm_num)
      exact h1.trans_lt (by norm_num)
  have hstep : ∀ (n : ℕ) (w : List Bool),
      fairCoinMeasure (U ∩ PiNat.wordCylinder w) < fairCoinMeasure (PiNat.wordCylinder w) →
      ∃ w' : List Bool, w <+: w' ∧ w.length < w'.length ∧
        PiNat.wordCylinder w' ⊆ universalOracleMLTest X (n + 1) ∧
        fairCoinMeasure (U ∩ PiNat.wordCylinder w') < fairCoinMeasure (PiNat.wordCylinder w') := by
    intro n w hw
    let Vw : Set (ℕ → Bool) := PiNat.prependWord w ⁻¹' U
    have hVw_ce : IsCEOpenSet Vw := isCEOpenSet_preimage_prependWord hUce w
    have hVw_lt : fairCoinMeasure Vw < 1 := by
      have hne0 : (2 : ℝ≥0∞)⁻¹ ^ w.length ≠ 0 :=
        pow_ne_zero w.length (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      have hnetop : (2 : ℝ≥0∞)⁻¹ ^ w.length ≠ ⊤ :=
        ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
      rw [fairCoinMeasure_inter_wordCylinder_eq hUce.measurableSet w,
        fairCoinMeasure_wordCylinder] at hw
      have hw' : (2 : ℝ≥0∞)⁻¹ ^ w.length * fairCoinMeasure Vw <
          (2 : ℝ≥0∞)⁻¹ ^ w.length * 1 := by simpa only [mul_one] using hw
      exact (ENNReal.mul_lt_mul_iff_right hne0 hnetop).mp hw'
    obtain ⟨p, q, hp, hpq, hqlt⟩ := exists_ratio_lt_of_lt_one hVw_lt
    obtain ⟨M, hMce, hMmeas, hMbound⟩ := exists_ceOpenSet_maximal hVw_ce hp hqlt
    have hShift : IsOracleMartinLofTest X
        (fun m ↦ PiNat.prependWord w '' universalOracleMLTest X m) :=
      isOracleMartinLofTest_prependWord_image (isOracleMartinLofTest_universalOracleMLTest X) w
    obtain ⟨c, hc⟩ := subset_universalOracleMLTest_of_isOracleMartinLofTest hShift
    have hnotSub : ¬ universalOracleMLTest X (n + 1 + c) ⊆ M := hno (n + 1 + c) M hMce hMmeas
    obtain ⟨Y, hYtest, hYnotM⟩ := Set.not_subset.mp hnotSub
    have hopen : IsOpen (universalOracleMLTest X (n + 1 + c)) :=
      (isOracleMartinLofTest_universalOracleMLTest X).isOpen (n + 1 + c)
    obtain ⟨m, hm⟩ := exists_prefixWord_wordCylinder_subset hopen hYtest
    let u : List Bool := prefixWord Y (m + 1)
    have hu_sub : PiNat.wordCylinder u ⊆ universalOracleMLTest X (n + 1 + c) := by
      have hpref : prefixWord Y m <+: u := by
        rw [← take_prefixWord Y (Nat.le_succ m)]
        exact List.take_prefix m u
      exact hpref.wordCylinder_subset.trans hm
    have hu_notM : ¬ PiNat.wordCylinder u ⊆ M := fun hsub ↦
      hYnotM (hsub (prefixWord_self_mem_wordCylinder Y (m + 1)))
    have hbound := hMbound u hu_notM
    have hu_lt : fairCoinMeasure (Vw ∩ PiNat.wordCylinder u) <
        fairCoinMeasure (PiNat.wordCylinder u) := by
      have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
      have hcyl0 : fairCoinMeasure (PiNat.wordCylinder u) ≠ 0 := by
        rw [fairCoinMeasure_wordCylinder]
        exact pow_ne_zero u.length (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      have hcyltop : fairCoinMeasure (PiNat.wordCylinder u) ≠ ⊤ := by
        rw [fairCoinMeasure_wordCylinder]
        exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
      have hpltq : (p : ℝ≥0∞) < (q : ℝ≥0∞) := Nat.cast_lt.mpr hpq
      have hltq : (q : ℝ≥0∞) * fairCoinMeasure (Vw ∩ PiNat.wordCylinder u) <
          (q : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u) :=
        hbound.trans_lt ((ENNReal.mul_lt_mul_iff_left hcyl0 hcyltop).mpr hpltq)
      exact (ENNReal.mul_lt_mul_iff_right hq0 hqtop).mp hltq
    refine ⟨w ++ u, List.prefix_append w u, ?_, ?_, ?_⟩
    · simp [u]
    · rw [← image_prependWord_wordCylinder]
      exact (Set.image_mono hu_sub).trans (hc (n + 1))
    · have hinter : U ∩ PiNat.wordCylinder (w ++ u) =
          (U ∩ PiNat.wordCylinder (w ++ u)) ∩ PiNat.wordCylinder w := by
        refine Set.Subset.antisymm (Set.subset_inter subset_rfl ?_) Set.inter_subset_left
        exact Set.inter_subset_right.trans (List.prefix_append w u).wordCylinder_subset
      have hpre : PiNat.prependWord w ⁻¹' (U ∩ PiNat.wordCylinder (w ++ u)) =
          Vw ∩ PiNat.wordCylinder u := by
        ext Z
        simp only [Set.mem_preimage, Set.mem_inter_iff, Vw]
        refine and_congr_right fun _ ↦ ?_
        rw [← image_prependWord_wordCylinder]
        refine ⟨fun ⟨Z', hZ', hEq⟩ ↦ ?_, fun hZ ↦ ⟨Z, hZ, rfl⟩⟩
        have hEq' : Z' = Z := by
          simpa [dropStream_prependWord] using congr_arg (dropStream w.length) hEq
        exact hEq' ▸ hZ'
      rw [hinter, fairCoinMeasure_inter_wordCylinder_eq
        (hUce.measurableSet.inter (PiNat.measurableSet_wordCylinder (w ++ u))) w, hpre,
        fairCoinMeasure_wordCylinder, List.length_append, pow_add, ← fairCoinMeasure_wordCylinder u]
      have hne0 : (2 : ℝ≥0∞)⁻¹ ^ w.length ≠ 0 :=
        pow_ne_zero w.length (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      have hnetop : (2 : ℝ≥0∞)⁻¹ ^ w.length ≠ ⊤ :=
        ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
      exact (ENNReal.mul_lt_mul_iff_right hne0 hnetop).mpr hu_lt
  let State := {w : List Bool //
    fairCoinMeasure (U ∩ PiNat.wordCylinder w) < fairCoinMeasure (PiNat.wordCylinder w)}
  let seq : ℕ → State := Nat.rec
    ⟨[], by simpa using hUmeas⟩
    fun n st ↦
      let h := hstep n st.val st.property
      ⟨Classical.choose h, (Classical.choose_spec h).2.2.2⟩
  have hseq_pref : ∀ n : ℕ, (seq n).val <+: (seq (n + 1)).val := fun n ↦
    (Classical.choose_spec (hstep n (seq n).val (seq n).property)).1
  have hseq_len_lt : ∀ n : ℕ, (seq n).val.length < (seq (n + 1)).val.length := fun n ↦
    (Classical.choose_spec (hstep n (seq n).val (seq n).property)).2.1
  have hseq_sub : ∀ n : ℕ, PiNat.wordCylinder (seq (n + 1)).val ⊆ universalOracleMLTest X (n + 1) :=
    fun n ↦ (Classical.choose_spec (hstep n (seq n).val (seq n).property)).2.2.1
  have hseq_le : ∀ n : ℕ, n ≤ (seq n).val.length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hseq_len_lt n))
  have hseq_pref_le : ∀ {m n : ℕ}, m ≤ n → (seq m).val <+: (seq n).val := by
    intro m n hle
    induction hle with
    | refl => exact List.prefix_refl _
    | @step k _ ih => exact ih.trans (hseq_pref k)
  let R : ℕ → Bool := fun k ↦ (seq (k + 1)).val[k]'(by have := hseq_le (k + 1); omega)
  have hR_mem : ∀ n : ℕ, R ∈ PiNat.wordCylinder (seq n).val := by
    intro n
    refine PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_
    change (seq (i + 1)).val[i]'_ = (seq n).val[i]'hi
    by_cases hle : i + 1 ≤ n
    · exact (hseq_pref_le hle).getElem _
    · have hn : n ≤ i + 1 := Nat.le_of_not_ge hle
      exact ((hseq_pref_le hn).getElem hi).symm
  have hR_not_U : R ∉ U := by
    intro hRU
    obtain ⟨m, hm⟩ := exists_prefixWord_wordCylinder_subset hUce.isOpen hRU
    have hpref : prefixWord R m <+: (seq m).val := by
      have hEq : prefixWord R (seq m).val.length = (seq m).val :=
        mem_wordCylinder_iff_prefixWord.mp (hR_mem m)
      rw [← hEq, ← take_prefixWord R (hseq_le m)]
      exact List.take_prefix m (prefixWord R (seq m).val.length)
    have hsubU : PiNat.wordCylinder (seq m).val ⊆ U := hpref.wordCylinder_subset.trans hm
    have hinter : U ∩ PiNat.wordCylinder (seq m).val = PiNat.wordCylinder (seq m).val :=
      Set.inter_eq_right.mpr hsubU
    exact lt_irrefl _ (hinter ▸ (seq m).property)
  have hR_mlr : IsMartinLofRandom R := by
    rw [isMartinLofRandom_iff_not_mem_universalMLTest]
    exact fun hmem ↦ hR_not_U (Set.mem_iInter.mp hmem 2)
  have hR_oracle_mlr : IsOracleMartinLofRandom X R :=
    (isLowForMartinLofRandom_iff.mp hX R).mp hR_mlr
  let T : ℕ → Set (ℕ → Bool) := fun m ↦ universalOracleMLTest X (m + 1)
  have hT : IsOracleMartinLofTest X T := by
    refine isOracleMartinLofTest_iff.mpr ⟨?_, fun m ↦ ?_⟩
    · obtain ⟨Rel, hRel, hEq⟩ := isUniformOracleCEOpenSeq_iff.mp
        (isOracleMartinLofTest_universalOracleMLTest X).isUniformOracleCEOpenSeq
      exact isUniformOracleCEOpenSeq_iff.mpr ⟨fun p ↦ Rel (p.1 + 1, p.2),
        hRel.preimage ((Primrec.succ.comp Primrec.fst).pair Primrec.snd).computableIn,
        fun m ↦ hEq (m + 1)⟩
    · exact ((isOracleMartinLofTest_universalOracleMLTest X).measure_le (m + 1)).trans
        (pow_le_pow_right_of_le_one (by norm_num) (Nat.le_succ m))
  exact isOracleMartinLofRandom_iff.mp hR_oracle_mlr T hT
    (Set.mem_iInter.mpr fun m ↦ hseq_sub m (hR_mem (m + 1)))

end MaximalOperatorAndNecessity

section MainTheorem

/-- **Kjos-Hanssen's Universal-Oracle-Cover Characterization of Lowness** (Bjørn Kjos-Hanssen
(2007), *"Low for random reals and positive-measure domination"*, *Proceedings of the American
Mathematical Society* 135(11), 3703–3709, Theorem 3.2; André Nies (2009), *Computability and
Randomness*, Oxford Logic Guides 51, Oxford University Press, Theorem 5.1.11): a binary sequence
`X : ℕ → Bool` is low for Martin-Löf randomness if and only if there exist a level `i : ℕ` and an
unrelativized c.e. open set `V : Set (ℕ → Bool)` of fair-coin measure strictly less than `1`
containing `universalOracleMLTest X i`. -/
theorem isLowForMartinLofRandom_iff_exists_ceOpenSet_cover_universalOracleMLTest
    {X : ℕ → Bool} :
    IsLowForMartinLofRandom X ↔
      ∃ (i : ℕ) (V : Set (ℕ → Bool)),
        IsCEOpenSet V ∧ fairCoinMeasure V < 1 ∧ universalOracleMLTest X i ⊆ V :=
  ⟨exists_ceOpenSet_cover_of_isLowForMartinLofRandom,
    fun ⟨_, _, hV, hmeas, hsub⟩ ↦ isLowForMartinLofRandom_of_exists_ceOpenSet_cover hV hmeas hsub⟩

end MainTheorem

end PaperLib.Computability
