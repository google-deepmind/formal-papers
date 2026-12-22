module

public import PaperLib.Computability.AlgorithmicRandomness.KolmogorovLoveland
public import PaperLib.Computability.AlgorithmicRandomness.CylinderMartingale

/-!
# The Kolmogorov–Loveland Splitting Theorem

This module formalizes the Merkle–Miller–Nies–Reimann–Stephan splitting theorem (2006) for
Kolmogorov–Loveland randomness on binary Cantor space `ℕ → Bool`:

- Effective finite-stage universal Martin-Löf test lists (`Computability.univTestStage`) and
  primitive-recursive waiting times.
- Exact rational conditional cylinder density (`Computability.finCylinderDensity`) and its real
  bridge to `Computability.cylinderDensity`.
- Truncated rational series (`Computability.approxMartingale`) and exact rational betting martingale
  (`Computability.exactRatMartingale`), preserving exact martingale conservation on `ℚ` while
  majorizing the ideal universal test martingale.
- Parity-interleaved MMNRS betting strategy and the splitting theorem
  (`Computability.isMartinLofRandom_or_of_isKolmogorovLovelandRandom_seqJoin` and
  `Computability.isMartinLofRandom_seqEven_or_seqOdd_of_isKolmogorovLovelandRandom`).

## Main declarations

- `Computability.univTestStage`, `Computability.primrec₂_univTestStage`: effective finite-stage
  universal Martin-Löf test lists.
- `Computability.finCylinderDensity`, `Computability.computable₂_finCylinderDensity`,
  `Computability.cast_finCylinderDensity`, `Computability.finCylinderDensity_step_eq`: exact
  rational conditional cylinder density.
- `Computability.approxMartingale`, `Computability.exactRatMartingaleStep`,
  `Computability.exactRatMartingaleAux`, `Computability.exactRatMartingale`,
  `Computability.exactRatMartingale_step_eq`, `Computability.computable₂_exactRatMartingale`:
  computable exact rational martingale.
- `Computability.isMartinLofRandom_or_of_isKolmogorovLovelandRandom_seqJoin`,
  `Computability.isMartinLofRandom_seqEven_or_seqOdd_of_isKolmogorovLovelandRandom`: the 2006
  Merkle–Miller–Nies–Reimann–Stephan splitting theorem.

## References

* Bjørn Kjos-Hanssen, David J. Webb, *KL-randomness and effective dimension under strong
  reducibility*, arXiv:2104.13511 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open scoped ENNReal

section SplittingTheorem

/-! ### Parity-swap symmetry -/

private def swapParity (n : ℕ) : ℕ :=
  if n % 2 = 0 then n + 1 else n - 1

private lemma primrec_swapParity : Primrec swapParity :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
    (Primrec.const 0)) Primrec.succ Primrec.pred).of_eq fun _ ↦ rfl

private lemma swapParity_involutive : Function.Involutive swapParity := fun n ↦ by
  dsimp only [swapParity]; split_ifs <;> omega

private lemma seqJoin_swapParity (A₀ A₁ : ℕ → Bool) (n : ℕ) :
    seqJoin A₁ A₀ (swapParity n) = seqJoin A₀ A₁ n := by
  dsimp only [swapParity]; rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hm : (n + 1) % 2 = 1 := by omega
    have hd : (n + 1) / 2 = n / 2 := by omega
    simp [seqJoin_def, h, hm, hd]
  · have hm : (n - 1) % 2 = 0 := by omega
    have hd : (n - 1) / 2 = n / 2 := by omega
    simp [seqJoin_def, h, hm, hd]

private lemma isKolmogorovLovelandRandom_seqJoin_comm {A₀ A₁ : ℕ → Bool}
    (hA : IsKolmogorovLovelandRandom (seqJoin A₀ A₁)) :
    IsKolmogorovLovelandRandom (seqJoin A₁ A₀) := by
  rw [isKolmogorovLovelandRandom_iff] at hA ⊢; intro S hS
  let mapHist (h : List (ℕ × Bool)) : List (ℕ × Bool) := h.map fun pb ↦ (swapParity pb.1, pb.2)
  have hmap_prim : Primrec mapHist := Primrec.list_map Primrec.id
    ((primrec_swapParity.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd)).to₂
  have hmap_inv (h : List (ℕ × Bool)) : mapHist (mapHist h) = h := by
    induction h with
    | nil => rfl
    | cons pb tl ih =>
      simp only [mapHist, List.map_cons, swapParity_involutive pb.1] at ih ⊢
      exact congrArg (pb :: ·) ih
  let S' : KLBettingStrategy :=
    { nextPos := fun h ↦ (S.nextPos (mapHist h)).map swapParity
      betBit := fun h ↦ S.betBit (mapHist h)
      betFrac := fun h ↦ S.betFrac (mapHist h)
      partrec_nextPos := (S.partrec_nextPos.comp hmap_prim.to_comp).map
        (primrec_swapParity.to_comp.comp Computable.snd).to₂
      partrec_betBit := S.partrec_betBit.comp hmap_prim.to_comp
      partrec_betFrac := S.partrec_betFrac.comp hmap_prim.to_comp
      notMem_nextPos := fun h q hq hmem ↦ by
        rw [Part.mem_map_iff] at hq; obtain ⟨p, hp, rfl⟩ := hq
        obtain ⟨pb, hpb, hfst⟩ := List.mem_map.mp hmem
        exact S.notMem_nextPos (mapHist h) p hp (List.mem_map.mpr
          ⟨(swapParity pb.1, pb.2), List.mem_map.mpr ⟨pb, hpb, rfl⟩,
            by dsimp only; rw [hfst, swapParity_involutive]⟩)
      betFrac_mem_Icc := fun h q hq ↦ S.betFrac_mem_Icc (mapHist h) q hq }
  have hrun : ∀ k h c, (h, c) ∈ S.state (seqJoin A₁ A₀) k →
      (mapHist h, c) ∈ S'.state (seqJoin A₀ A₁) k := by
    intro k; induction k with
    | zero =>
      intro h c hs; simp only [KLBettingStrategy.state_zero, Part.mem_some_iff, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩; simp [mapHist]
    | succ k ih =>
      intro h' c' hs'
      obtain ⟨h, c, p, b, q, hs, hp, hb, hq, rfl, rfl⟩ :=
        KLBettingStrategy.mem_state_succ_iff.mp hs'
      have hsw : seqJoin A₀ A₁ (swapParity p) = seqJoin A₁ A₀ p := by
        rw [← seqJoin_swapParity A₀ A₁ (swapParity p), swapParity_involutive]
      exact KLBettingStrategy.mem_state_succ_iff.mpr ⟨mapHist h, c, swapParity p, b, q, ih h c hs,
        Part.mem_map _ (by simpa [S', hmap_inv] using hp), by simpa [S', hmap_inv] using hb,
        by simpa [S', hmap_inv] using hq, by simp [mapHist, hsw], by rw [hsw]⟩
  exact hA S' (KLBettingStrategy.succeedsOn_iff.mpr fun B ↦
    let ⟨k, h, c, hs, hB⟩ := KLBettingStrategy.succeedsOn_iff.mp hS B
    ⟨k, mapHist h, c, hrun k h c hs, hB⟩)

/-! ### Effective universal-test stages and waiting times -/

/-- Stage-`t` finite list of prefix cylinders from the first `t` levels of
`Computability.universalMLTest m`. -/
def univTestStage (m t : ℕ) : List (List Bool) :=
  (List.range t).flatMap fun e ↦ trimmedStageList e (m + e + 1) t

/-- Definitional characterization of `Computability.univTestStage`. -/
lemma univTestStage_def (m t : ℕ) :
    univTestStage m t = (List.range t).flatMap fun e ↦ trimmedStageList e (m + e + 1) t := rfl

/-- Membership characterization for `Computability.univTestStage m t`. -/
@[simp, grind =] lemma mem_univTestStage_iff {m t : ℕ} {σ : List Bool} :
    σ ∈ univTestStage m t ↔ ∃ e < t, σ ∈ trimmedStageList e (m + e + 1) t := by
  simp [univTestStage]

/-- `Computability.univTestStage` is primitive recursive in `(m, t)`. -/
theorem primrec₂_univTestStage : Primrec₂ univTestStage := by
  have hf : Primrec (fun mt : ℕ × ℕ ↦ List.range mt.2) := Primrec.list_range.comp Primrec.snd
  have htrim : Primrec (fun q : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      trimmedStageList q.2.1 (q.1.1 + q.2.1 + 1) q.1.2) :=
    primrec_trimmedStageList.comp
      (((Primrec.fst.comp Primrec.snd).pair
        (Primrec.succ.comp (Primrec.nat_add.comp
          (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))).pair
        (Primrec.snd.comp Primrec.fst))
  have hcomb : Primrec₂ (fun (mt : ℕ × ℕ) (p : ℕ × List (List Bool)) ↦
      trimmedStageList p.1 (mt.1 + p.1 + 1) mt.2 ++ p.2) :=
    (Primrec.list_append.comp htrim (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr hf (Primrec.const ([] : List (List Bool))) hcomb).to₂.of_eq
    fun m t ↦ ?_
  dsimp only [univTestStage]
  induction (List.range t) with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, ih]

private lemma mem_univTestStage_of_le {m t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {σ : List Bool}
    (hσ : σ ∈ univTestStage m t₁) : σ ∈ univTestStage m t₂ := by
  obtain ⟨e, he, hσe⟩ := mem_univTestStage_iff.mp hσ
  exact mem_univTestStage_iff.mpr
    ⟨e, lt_of_lt_of_le he hle, mem_trimmedStageList_of_le hle hσe⟩

private lemma exists_univTestStage_of_not_isMartinLofRandom {X : ℕ → Bool}
    (hX : ¬ IsMartinLofRandom X) (m : ℕ) :
    ∃ t : ℕ, ∃ σ ∈ univTestStage m t, σ <+: prefixWord X t := by
  have hmem : X ∈ universalMLTest m := by
    have hall : X ∈ ⋂ r : ℕ, universalMLTest r := by
      by_contra hnot; exact hX (isMartinLofRandom_iff_not_mem_universalMLTest.mpr hnot)
    exact Set.mem_iInter.mp hall m
  obtain ⟨e, he⟩ := mem_universalMLTest_iff.mp hmem
  obtain ⟨s, σ, hσ, hXσ⟩ := mem_trimmedOpenSet_iff.mp he
  let t := max (e + 1) (max s σ.length)
  refine ⟨t, σ, mem_univTestStage_iff.mpr ⟨e, lt_of_lt_of_le (Nat.lt_succ_self e) (le_max_left _ _),
    mem_trimmedStageList_of_le (le_trans (le_max_left _ _) (le_max_right _ _)) hσ⟩, ?_⟩
  exact (mem_wordCylinder_iff_isPrefix (le_trans (le_max_right _ _) (le_max_right _ _))).mp hXσ

private lemma fairCoinMeasure_biUnion_univTestStage_le (m t : ℕ) :
    fairCoinMeasure (⋃ σ ∈ univTestStage m t, PiNat.wordCylinder σ) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  have hgeom : ∀ n : ℕ, ∑ e ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ e ≤ 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ', pow_zero]
      have hpow : (∑ e ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ (e + 1)) =
          (2 : ℝ≥0∞)⁻¹ * ∑ e ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ e := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ pow_succ' _ _
      rw [hpow]
      calc (2 : ℝ≥0∞)⁻¹ * ∑ e ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ e + 1
          ≤ (2 : ℝ≥0∞)⁻¹ * 2 + 1 := by gcongr
        _ = 2 := by rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]; norm_num
  have hsub : (⋃ σ ∈ univTestStage m t, PiNat.wordCylinder σ) ⊆
      ⋃ e ∈ Finset.range t, ⋃ σ ∈ trimmedStageList e (m + e + 1) t, PiNat.wordCylinder σ := by
    intro X hX; rcases Set.mem_iUnion₂.mp hX with ⟨σ, hσ, hXσ⟩
    obtain ⟨e, he, hσe⟩ := mem_univTestStage_iff.mp hσ
    exact Set.mem_iUnion₂.mpr ⟨e, Finset.mem_range.mpr he, Set.mem_iUnion₂.mpr ⟨σ, hσe, hXσ⟩⟩
  calc fairCoinMeasure (⋃ σ ∈ univTestStage m t, PiNat.wordCylinder σ)
      ≤ fairCoinMeasure
          (⋃ e ∈ Finset.range t, ⋃ σ ∈ trimmedStageList e (m + e + 1) t, PiNat.wordCylinder σ) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ e ∈ Finset.range t,
          fairCoinMeasure (⋃ σ ∈ trimmedStageList e (m + e + 1) t, PiNat.wordCylinder σ) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ e ∈ Finset.range t, (2 : ℝ≥0∞)⁻¹ ^ (m + e + 1) :=
        Finset.sum_le_sum fun e _ ↦ fairCoinMeasure_biUnion_trimmedStageList_le e (m + e + 1) t
    _ = (2 : ℝ≥0∞)⁻¹ ^ (m + 1) * ∑ e ∈ Finset.range t, (2 : ℝ≥0∞)⁻¹ ^ e := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by
          rw [← pow_add, show m + 1 + e = m + e + 1 by omega]
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + 1) * 2 := mul_le_mul_of_nonneg_left (hgeom t) (by positivity)
    _ = (2 : ℝ≥0∞)⁻¹ ^ m := by
        rw [pow_succ, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

private def stageCapturesBool (m t : ℕ) (ρ : List Bool) : Bool :=
  decide (t ≤ ρ.length) && (univTestStage m t).any fun σ ↦ decide (σ <+: ρ.take t)

private lemma stageCapturesBool_eq_decide (m t : ℕ) (ρ : List Bool) :
    stageCapturesBool m t ρ =
      decide (t ≤ ρ.length ∧ ∃ σ ∈ univTestStage m t, σ <+: ρ.take t) := by
  rw [Bool.eq_iff_iff]; simp [stageCapturesBool]

private lemma primrec_stageCapturesBool :
    Primrec (fun q : (ℕ × ℕ) × List Bool ↦ stageCapturesBool q.1.1 q.1.2 q.2) := by
  have hle : PrimrecPred (fun q : (ℕ × ℕ) × List Bool ↦ q.1.2 ≤ q.2.length) :=
    Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  have hex : PrimrecPred (fun q : (ℕ × ℕ) × List Bool ↦
      ∃ σ ∈ univTestStage q.1.1 q.1.2, σ <+: q.2.take q.1.2) := by
    have hR : PrimrecRel (fun (σ : List Bool) (q : (ℕ × ℕ) × List Bool) ↦
        σ <+: q.2.take q.1.2) :=
      List.primrecRel_isPrefix.comp Primrec.fst
        (Primrec.list_take.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd))
    exact (PrimrecRel.exists_mem_list hR).comp
      (primrec₂_univTestStage.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      Primrec.id
  exact (hle.and hex).decide.of_eq fun q ↦ (stageCapturesBool_eq_decide q.1.1 q.1.2 q.2).symm

private def waitTimeOpt (m : ℕ) (ρ : List Bool) : Option ℕ :=
  let idx := (List.range (ρ.length + 1)).findIdx fun t ↦ stageCapturesBool m t ρ
  if idx < ρ.length + 1 then some idx else none

private lemma primrec₂_waitTimeOpt : Primrec₂ waitTimeOpt := by
  have hidx : Primrec (fun p : ℕ × List Bool ↦
      (List.range (p.2.length + 1)).findIdx fun t ↦ stageCapturesBool p.1 t p.2) :=
    Primrec.list_findIdx
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)))
      (primrec_stageCapturesBool.comp
        (((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair
          (Primrec.snd.comp Primrec.fst))).to₂
  exact (Primrec.ite (Primrec.nat_lt.comp hidx
    (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)))
    (Primrec.option_some.comp hidx) (Primrec.const none)).to₂

private noncomputable def waitTime {X : ℕ → Bool} (hX : ¬ IsMartinLofRandom X) (m : ℕ) : ℕ :=
  Nat.find (exists_univTestStage_of_not_isMartinLofRandom hX m)

private lemma waitTime_spec {X : ℕ → Bool} (hX : ¬ IsMartinLofRandom X) (m : ℕ) :
    ∃ σ ∈ univTestStage m (waitTime hX m), σ <+: prefixWord X (waitTime hX m) :=
  Nat.find_spec (exists_univTestStage_of_not_isMartinLofRandom hX m)

private lemma stageCapturesBool_prefixWord_iff {m t k : ℕ} {X : ℕ → Bool} (ht : t ≤ k) :
    stageCapturesBool m t (prefixWord X k) = true ↔
      ∃ σ ∈ univTestStage m t, σ <+: prefixWord X t := by
  rw [stageCapturesBool_eq_decide, decide_eq_true_iff, length_prefixWord, take_prefixWord X ht]
  exact and_iff_right ht

private lemma waitTimeOpt_prefixWord_eq_some_iff {X : ℕ → Bool} (hX : ¬ IsMartinLofRandom X)
    {m k t : ℕ} :
    waitTimeOpt m (prefixWord X k) = some t ↔ t ≤ k ∧ t = waitTime hX m := by
  dsimp only [waitTimeOpt]; rw [length_prefixWord]
  set idx := (List.range (k + 1)).findIdx fun t ↦ stageCapturesBool m t (prefixWord X k)
  constructor
  · intro h; split_ifs at h with hlt
    simp only [Option.some.injEq] at h; subst h
    have htk : idx ≤ k := Nat.lt_succ_iff.mp hlt
    have heq := (List.findIdx_eq (by rw [List.length_range]; exact hlt)).mp rfl
    rw [List.getElem_range] at heq
    have hspec := (stageCapturesBool_prefixWord_iff htk).mp heq.1
    refine ⟨htk, le_antisymm ?_ (Nat.find_min' _ hspec)⟩
    by_contra! hgt; have hf := heq.2 (waitTime hX m) hgt; rw [List.getElem_range] at hf
    have ht := (stageCapturesBool_prefixWord_iff (hgt.le.trans htk)).mpr (waitTime_spec hX m)
    simp [ht] at hf
  · rintro ⟨htk, rfl⟩
    have hlt : waitTime hX m < (List.range (k + 1)).length := by rw [List.length_range]; omega
    have hidx : idx = waitTime hX m := by
      refine (List.findIdx_eq hlt).mpr ⟨?_, fun j hj ↦ ?_⟩
      · rw [List.getElem_range]
        exact (stageCapturesBool_prefixWord_iff htk).mpr (waitTime_spec hX m)
      · rw [List.getElem_range, Bool.eq_false_iff]; intro hc
        exact Nat.find_min (exists_univTestStage_of_not_isMartinLofRandom hX m) hj
          ((stageCapturesBool_prefixWord_iff (hj.le.trans htk)).mp hc)
    simp [hidx, Nat.lt_succ_of_le htk]

/-! ### Exact rational cylinder density and exact rational martingale -/

/-- Exact rational conditional cylinder density of `⋃ ρ ∈ L, PiNat.wordCylinder ρ` inside
`PiNat.wordCylinder σ`. -/
def finCylinderDensity (L : List (List Bool)) (σ : List Bool) : ℚ :=
  let N := max σ.length (maxLenList L)
  (((coveredWordsOfLength L N).filter fun τ ↦ decide (σ <+: τ)).length : ℚ) /
    (2 : ℚ) ^ (N - σ.length)

/-- Definitional characterization of `Computability.finCylinderDensity`. -/
lemma finCylinderDensity_def (L : List (List Bool)) (σ : List Bool) :
    finCylinderDensity L σ =
      let N := max σ.length (maxLenList L)
      (((coveredWordsOfLength L N).filter fun τ ↦ decide (σ <+: τ)).length : ℚ) /
        (2 : ℚ) ^ (N - σ.length) := rfl

/-- `Computability.finCylinderDensity` is computable jointly in `(L, σ)`. -/
theorem computable₂_finCylinderDensity : Computable₂ finCylinderDensity := by
  have hN : Primrec (fun p : List (List Bool) × List Bool ↦ max p.2.length (maxLenList p.1)) :=
    Primrec.nat_max.comp (Primrec.list_length.comp Primrec.snd)
      (primrec_maxLenList.comp Primrec.fst)
  have hcov := primrec_coveredWordsOfLength.comp Primrec.fst hN
  have hR : PrimrecRel (fun (τ : List Bool) (p : List (List Bool) × List Bool) ↦ p.2 <+: τ) :=
    List.primrecRel_isPrefix.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have hfilt : Primrec (fun p : List (List Bool) × List Bool ↦
      (coveredWordsOfLength p.1 (max p.2.length (maxLenList p.1))).filter
        fun τ ↦ decide (p.2 <+: τ)) :=
    (hR.listFilter.comp hcov Primrec.id).of_eq fun ⟨L, σ⟩ ↦ List.filter_congr fun τ _ ↦ by simp
  have hnum := computable_rat_ofNat.comp (Primrec.list_length.comp hfilt).to_comp
  have hden := computable_rat_pow.comp (Computable.const (2 : ℚ))
    (Primrec.nat_sub.comp hN (Primrec.list_length.comp Primrec.snd)).to_comp
  exact (computable_rat_div.comp hnum hden).to₂

/-- Every value `finCylinderDensity L σ` is nonnegative. -/
lemma finCylinderDensity_nonneg (L : List (List Bool)) (σ : List Bool) :
    0 ≤ finCylinderDensity L σ := by rw [finCylinderDensity_def]; positivity

/-- Exact real bridge relating `finCylinderDensity L σ` to `Computability.cylinderDensity`. -/
theorem cast_finCylinderDensity (L : List (List Bool)) (σ : List Bool) :
    (finCylinderDensity L σ : ℝ) = cylinderDensity (⋃ ρ ∈ L, PiNat.wordCylinder ρ) σ := by
  let N := max σ.length (maxLenList L)
  let C := (coveredWordsOfLength L N).filter fun τ ↦ decide (σ <+: τ)
  have hNσ : σ.length ≤ N := le_max_left _ _
  have hNL : ∀ ρ ∈ L, ρ.length ≤ N := fun ρ hρ ↦ (length_le_maxLenList hρ).trans (le_max_right _ _)
  have hEq : (⋃ ρ ∈ L, PiNat.wordCylinder ρ) ∩ PiNat.wordCylinder σ =
      ⋃ τ ∈ C, PiNat.wordCylinder τ := by
    rw [biUnion_wordCylinder_eq_coveredWordsOfLength hNL]; ext X
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, C, List.mem_filter,
      decide_eq_true_eq]
    refine ⟨fun ⟨⟨τ, hτ, hXτ⟩, hXσ⟩ ↦ ⟨τ, ⟨hτ, ?_⟩, hXτ⟩,
      fun ⟨τ, ⟨hτ, hστ⟩, hXτ⟩ ↦ ⟨⟨τ, hτ, hXτ⟩, hστ.wordCylinder_subset hXτ⟩⟩
    have hXpref := (mem_wordCylinder_iff_isPrefix (length_mem_coveredWordsOfLength hτ ▸ hNσ)).mp hXσ
    rwa [mem_wordCylinder_iff_prefixWord.mp hXτ] at hXpref
  have hmeas : fairCoinMeasure (⋃ τ ∈ C, PiNat.wordCylinder τ) =
      (C.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
    have hEq' : (⋃ τ ∈ C, PiNat.wordCylinder τ) = ⋃ τ ∈ C.toFinset, PiNat.wordCylinder τ := by
      ext X; simp
    rw [hEq', MeasureTheory.measure_biUnion_finset]
    · have hsum : (∑ τ ∈ C.toFinset, fairCoinMeasure (PiNat.wordCylinder τ)) =
          ∑ _τ ∈ C.toFinset, (2 : ℝ≥0∞)⁻¹ ^ N :=
        Finset.sum_congr rfl fun τ hτ ↦ by
          rw [fairCoinMeasure_wordCylinder,
            length_mem_coveredWordsOfLength (List.mem_filter.mp (List.mem_toFinset.mp hτ)).1]
      rw [hsum, Finset.sum_const, nsmul_eq_mul,
        List.toFinset_card_of_nodup ((nodup_coveredWordsOfLength L N).filter _)]
    · intro τ₁ hτ₁ τ₂ hτ₂ hne
      have hm₁ := (List.mem_filter.mp (List.mem_toFinset.mp hτ₁)).1
      have hm₂ := (List.mem_filter.mp (List.mem_toFinset.mp hτ₂)).1
      have hpf := isPrefixFree_coveredWordsOfLength L N
      exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
        h.elim (fun h1 ↦ hne (hpf τ₁ hm₁ τ₂ hm₂ h1)) (fun h2 ↦ hne (hpf τ₂ hm₂ τ₁ hm₁ h2).symm)
    · exact fun τ _ ↦ PiNat.measurableSet_wordCylinder τ
  rw [cylinderDensity_def, hEq, hmeas, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, finCylinderDensity_def]
  push_cast
  have hpow : (2 : ℝ) ^ σ.length * ((C.length : ℝ) * (2 : ℝ)⁻¹ ^ N) =
      (C.length : ℝ) / (2 : ℝ) ^ (N - σ.length) := by
    have hsplit : N = σ.length + (N - σ.length) := (Nat.add_sub_cancel' hNσ).symm
    conv_lhs => rw [hsplit]
    rw [inv_pow, pow_add, mul_inv, mul_comm ((2 : ℝ) ^ σ.length)⁻¹]
    field_simp [pow_ne_zero σ.length (two_ne_zero : (2 : ℝ) ≠ 0)]
  simpa [N, C] using hpow.symm

/-- Exact martingale identity for `finCylinderDensity L`. -/
theorem finCylinderDensity_step_eq (L : List (List Bool)) (σ : List Bool) :
    finCylinderDensity L (σ ++ [false]) + finCylinderDensity L (σ ++ [true]) =
      2 * finCylinderDensity L σ := by
  rw [← @Rat.cast_inj ℝ _ _ _]; push_cast; simp only [cast_finCylinderDensity]
  have hU : MeasurableSet (⋃ ρ ∈ L, PiNat.wordCylinder ρ) :=
    MeasurableSet.biUnion (Set.to_countable _) fun ρ _ ↦ PiNat.measurableSet_wordCylinder ρ
  exact (isMartingale_cylinderDensity hU).step_eq σ

/-- If `σ` extends a prefix `τ ∈ L`, then `finCylinderDensity L σ = 1`. -/
theorem finCylinderDensity_eq_one_of_isPrefix {L : List (List Bool)} {σ : List Bool}
    (h : ∃ τ ∈ L, τ <+: σ) : finCylinderDensity L σ = 1 := by
  rw [← @Rat.cast_inj ℝ _ _ _, cast_finCylinderDensity, Rat.cast_one]
  obtain ⟨τ, hτ, hτσ⟩ := h
  exact cylinderDensity_of_subset fun _ hX ↦ Set.mem_iUnion₂.mpr ⟨τ, hτ, hτσ.wordCylinder_subset hX⟩

/-- Level bound: `finCylinderDensity L σ ≤ 2 ^ σ.length * fairCoinMeasure.real (⋃ τ ∈ L, [τ])`. -/
theorem cast_finCylinderDensity_le (L : List (List Bool)) (σ : List Bool) :
    (finCylinderDensity L σ : ℝ) ≤
      (2 : ℝ) ^ σ.length * fairCoinMeasure.real (⋃ τ ∈ L, PiNat.wordCylinder τ) := by
  rw [cast_finCylinderDensity, cylinderDensity_def, MeasureTheory.measureReal_def]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_mono Set.inter_subset_left)) (by positivity)

/-- Truncated rational martingale approximation summing `finCylinderDensity` over the first
`σ.length + k + 2` universal-test stages indexed by waiting times `ts`. -/
def approxMartingale (ts : List ℕ) (σ : List Bool) (k : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (σ.length + k + 2),
    finCylinderDensity (univTestStage m (ts.getD m 0)) σ

/-- Definitional characterization of `Computability.approxMartingale`. -/
lemma approxMartingale_def (ts : List ℕ) (σ : List Bool) (k : ℕ) :
    approxMartingale ts σ k =
      ∑ m ∈ Finset.range (σ.length + k + 2),
        finCylinderDensity (univTestStage m (ts.getD m 0)) σ := rfl

private lemma computable_approxMartingale :
    Computable (fun p : (List ℕ × List Bool) × ℕ ↦ approxMartingale p.1.1 p.1.2 p.2) := by
  let A := (List ℕ × List Bool) × ℕ
  let Q := A × (ℕ × ℚ)
  have hm : Computable (fun q : Q ↦ q.2.1) := Computable.fst.comp Computable.snd
  have hts : Computable (fun q : Q ↦ q.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hσ : Computable (fun q : Q ↦ q.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hterm : Computable (fun q : Q ↦
      finCylinderDensity (univTestStage q.2.1 (q.1.1.1.getD q.2.1 0)) q.1.1.2) :=
    computable₂_finCylinderDensity.comp
      (primrec₂_univTestStage.to_comp.to₂.comp hm
        ((Primrec.list_getD (0 : ℕ)).to_comp.to₂.comp hts hm)) hσ
  have hacc : Computable (fun q : Q ↦ q.2.2) :=
    Computable.snd.comp (Computable.snd : Computable (fun q : Q ↦ q.2))
  have hstep := (computable_rat_add.comp hacc hterm).to₂
  have hlen : Computable (fun a : A ↦ a.1.2.length + a.2 + 2) :=
    (Primrec.succ.comp (Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))).to_comp
  refine (Computable.nat_rec hlen (Computable.const (0 : ℚ)) hstep).of_eq fun ⟨⟨ts, σ⟩, k⟩ ↦ ?_
  rw [approxMartingale_def]
  suffices hsum : ∀ n : ℕ,
      Nat.rec (motive := fun _ ↦ ℚ) 0
        (fun m acc ↦ acc + finCylinderDensity (univTestStage m (ts.getD m 0)) σ) n =
      ∑ m ∈ Finset.range n, finCylinderDensity (univTestStage m (ts.getD m 0)) σ from
    hsum (σ.length + k + 2)
  intro n; induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ← ih]

/-- One-step rational update advancing `(ρ, r)` to `(ρ ++ [b], r')` in `exactRatMartingale`. -/
def exactRatMartingaleStep (ts : List ℕ) (acc : List Bool × ℚ) (b : Bool) : List Bool × ℚ :=
  let p := approxMartingale ts acc.1 (acc.1.length + 3)
  let q₀ := approxMartingale ts (acc.1 ++ [false]) (acc.1.length + 3)
  let r₀ := q₀ + acc.2 - p
  (acc.1 ++ [b], if b then 2 * acc.2 - r₀ else r₀)

/-- Auxiliary prefix accumulator for `Computability.exactRatMartingale`. -/
def exactRatMartingaleAux (ts : List ℕ) (σ : List Bool) : ℕ → List Bool × ℚ
  | 0 => ([], 3)
  | k + 1 =>
    let prev := exactRatMartingaleAux ts σ k
    match σ[k]? with
    | none => prev
    | some b => exactRatMartingaleStep ts prev b

/-- Exact rational martingale computed recursively along bits of `σ : List Bool` from initial
capital `3` at `[]`. -/
def exactRatMartingale (ts : List ℕ) (σ : List Bool) : ℚ :=
  (exactRatMartingaleAux ts σ σ.length).2

/-- Definitional characterization of `Computability.exactRatMartingale`. -/
lemma exactRatMartingale_def (ts : List ℕ) (σ : List Bool) :
    exactRatMartingale ts σ = (exactRatMartingaleAux ts σ σ.length).2 := rfl

private lemma exactRatMartingaleAux_fst (ts : List ℕ) (σ : List Bool) :
    ∀ k ≤ σ.length, (exactRatMartingaleAux ts σ k).1 = σ.take k
  | 0, _ => by simp [exactRatMartingaleAux]
  | k + 1, hk => by
    have hk' : k < σ.length := Nat.lt_of_succ_le hk
    simp only [exactRatMartingaleAux, List.getElem?_eq_getElem hk', exactRatMartingaleStep]
    rw [exactRatMartingaleAux_fst ts σ k hk'.le, List.take_succ_eq_append_getElem hk']

private lemma exactRatMartingaleAux_append (ts : List ℕ) (σ : List Bool) (b : Bool) :
    ∀ k ≤ σ.length, exactRatMartingaleAux ts (σ ++ [b]) k = exactRatMartingaleAux ts σ k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < σ.length := Nat.lt_of_succ_le hk
    simp only [exactRatMartingaleAux, List.getElem?_append_left hk',
      exactRatMartingaleAux_append ts σ b k hk'.le]

/-- Base value `exactRatMartingale ts [] = 3`. -/
@[simp, grind =] lemma exactRatMartingale_nil (ts : List ℕ) :
    exactRatMartingale ts [] = 3 := rfl

/-- Step value of `exactRatMartingale ts` on `σ ++ [false]`. -/
lemma exactRatMartingale_append_false (ts : List ℕ) (σ : List Bool) :
    exactRatMartingale ts (σ ++ [false]) =
      approxMartingale ts (σ ++ [false]) (σ.length + 3) +
        exactRatMartingale ts σ - approxMartingale ts σ (σ.length + 3) := by
  have heq : exactRatMartingaleAux ts σ σ.length = (σ, exactRatMartingale ts σ) :=
    Prod.ext (by simpa using exactRatMartingaleAux_fst ts σ σ.length le_rfl)
      (exactRatMartingale_def ts σ).symm
  rw [exactRatMartingale_def, List.length_append, List.length_singleton]
  dsimp only [exactRatMartingaleAux]
  rw [List.getElem?_concat_length, exactRatMartingaleAux_append ts σ false σ.length le_rfl, heq]
  rfl

/-- Step value of `exactRatMartingale ts` on `σ ++ [true]`. -/
lemma exactRatMartingale_append_true (ts : List ℕ) (σ : List Bool) :
    exactRatMartingale ts (σ ++ [true]) =
      2 * exactRatMartingale ts σ - exactRatMartingale ts (σ ++ [false]) := by
  have heq : exactRatMartingaleAux ts σ σ.length = (σ, exactRatMartingale ts σ) :=
    Prod.ext (by simpa using exactRatMartingaleAux_fst ts σ σ.length le_rfl)
      (exactRatMartingale_def ts σ).symm
  rw [exactRatMartingale_append_false, exactRatMartingale_def, List.length_append,
    List.length_singleton]
  dsimp only [exactRatMartingaleAux]
  rw [List.getElem?_concat_length, exactRatMartingaleAux_append ts σ true σ.length le_rfl, heq]
  rfl

/-- Exact martingale identity for `exactRatMartingale ts`. -/
theorem exactRatMartingale_step_eq (ts : List ℕ) (σ : List Bool) :
    exactRatMartingale ts (σ ++ [false]) + exactRatMartingale ts (σ ++ [true]) =
      2 * exactRatMartingale ts σ := by rw [exactRatMartingale_append_true]; ring

private lemma computable_exactRatMartingaleStep :
    Computable (fun q : (List ℕ × (List Bool × ℚ)) × Bool ↦
      exactRatMartingaleStep q.1.1 q.1.2 q.2) := by
  let S := (List ℕ × (List Bool × ℚ)) × Bool
  have hts : Computable (fun q : S ↦ q.1.1) := Computable.fst.comp Computable.fst
  have hρ : Computable (fun q : S ↦ q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hr : Computable (fun q : S ↦ q.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hlen3 := (Primrec.nat_add.comp Primrec.list_length (Primrec.const 3)).to_comp.comp hρ
  have hp := computable_approxMartingale.comp ((hts.pair hρ).pair hlen3)
  have hq0 := computable_approxMartingale.comp
    ((hts.pair (Primrec.list_append.to_comp.comp hρ (Computable.const [false]))).pair hlen3)
  have hr0 := computable_rat_sub.comp (computable_rat_add.comp hq0 hr) hp
  have hr1 := computable_rat_sub.comp (computable_rat_mul.comp (Computable.const 2) hr) hr0
  have hhist := Primrec.list_append.to_comp.comp hρ
    (Computable.list_concat.comp (Computable.const ([] : List Bool)) Computable.snd)
  have hcap := Computable.cond (Computable.snd : Computable fun q : S ↦ q.2) hr1 hr0
  refine (hhist.pair hcap).of_eq fun q ↦ ?_; cases q.2 <;> simp [exactRatMartingaleStep]

/-- `Computability.exactRatMartingale` is computable jointly in `(ts, σ)`. -/
theorem computable₂_exactRatMartingale : Computable₂ exactRatMartingale := by
  let A := List ℕ × List Bool
  let Q := A × (ℕ × (List Bool × ℚ))
  have hb : Computable (fun q : Q ↦ q.1.2[q.2.1]?) :=
    (Primrec.list_getElem? (α := Bool)).to_comp.to₂.comp
      (Computable.snd.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hacc : Computable (fun q : Q ↦ q.2.2) :=
    Computable.snd.comp (Computable.snd : Computable (fun q : Q ↦ q.2))
  have hstep1 : Computable₂ (fun (q : Q) (b : Bool) ↦ exactRatMartingaleStep q.1.1 q.2.2 b) :=
    (computable_exactRatMartingaleStep.comp
      (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp (Computable.snd.comp Computable.fst))).pair Computable.snd)).to₂
  have hstep := (Computable.option_casesOn hb hacc hstep1).to₂
  have hlen : Computable (fun a : A ↦ a.2.length) :=
    Primrec.list_length.to_comp.comp Computable.snd
  have hrec := Computable.nat_rec hlen (Computable.const (([] : List Bool), (3 : ℚ))) hstep
  refine Computable₂.mk <| (Computable.snd.comp hrec).of_eq fun ⟨ts, σ⟩ ↦ ?_
  rw [exactRatMartingale_def]
  suffices haux : ∀ k : ℕ,
      Nat.rec (motive := fun _ ↦ List Bool × ℚ) ([], 3)
        (fun i acc ↦ Option.casesOn σ[i]? acc (fun b ↦ exactRatMartingaleStep ts acc b)) k =
      exactRatMartingaleAux ts σ k from congr_arg Prod.snd (haux σ.length)
  intro k; induction k with
  | zero => rfl
  | succ k ih => dsimp only; rw [ih]; dsimp only [exactRatMartingaleAux]; cases σ[k]? <;> rfl

private lemma exactRatMartingale_congr {ts₁ ts₂ : List ℕ} {σ : List Bool}
    (h : ∀ m < 2 * σ.length + 4, ts₁.getD m 0 = ts₂.getD m 0) :
    exactRatMartingale ts₁ σ = exactRatMartingale ts₂ σ := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton ρ b ih =>
    have hρ := ih fun m hm ↦ h m (by rw [List.length_append, List.length_singleton]; omega)
    have hap₁ : approxMartingale ts₁ ρ (ρ.length + 3) =
        approxMartingale ts₂ ρ (ρ.length + 3) := Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm; rw [h m (by simp; omega)]
    have hap₀ : approxMartingale ts₁ (ρ ++ [false]) (ρ.length + 3) =
        approxMartingale ts₂ (ρ ++ [false]) (ρ.length + 3) := Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range, List.length_append, List.length_singleton] at hm
      rw [h m (by simp; omega)]
    cases b <;>
      simp [exactRatMartingale_append_false, exactRatMartingale_append_true, hρ, hap₁, hap₀]

private noncomputable def idealMartingale {A₀ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀)
    (σ : List Bool) : ℚ :=
  exactRatMartingale ((List.range (2 * σ.length + 4)).map (waitTime hA₀)) σ

private lemma exactRatMartingale_eq_idealMartingale {A₀ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀)
    {ts : List ℕ} {σ : List Bool}
    (hts : ∀ m < 2 * σ.length + 4, ts.getD m 0 = waitTime hA₀ m) :
    exactRatMartingale ts σ = idealMartingale hA₀ σ := by
  refine exactRatMartingale_congr fun m hm ↦ ?_
  rw [hts m hm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]; rfl

private lemma localD_le {A₀ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀) (m : ℕ) (σ : List Bool) :
    (finCylinderDensity (univTestStage m (waitTime hA₀ m)) σ : ℝ) ≤
      (2 : ℝ) ^ σ.length * (2 : ℝ)⁻¹ ^ m := by
  have hmeas : fairCoinMeasure.real
      (⋃ τ ∈ univTestStage m (waitTime hA₀ m), PiNat.wordCylinder τ) ≤ (2 : ℝ)⁻¹ ^ m := by
    rw [MeasureTheory.measureReal_def]
    calc (fairCoinMeasure (⋃ τ ∈ univTestStage m (waitTime hA₀ m), PiNat.wordCylinder τ)).toReal
        ≤ ((2 : ℝ≥0∞)⁻¹ ^ m).toReal :=
          ENNReal.toReal_mono (by simp)
            (fairCoinMeasure_biUnion_univTestStage_le m (waitTime hA₀ m))
      _ = (2 : ℝ)⁻¹ ^ m := by simp
  exact (cast_finCylinderDensity_le _ σ).trans (mul_le_mul_of_nonneg_left hmeas (by positivity))

private lemma summable_localD {A₀ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀) (σ : List Bool) :
    Summable fun m : ℕ ↦ (finCylinderDensity (univTestStage m (waitTime hA₀ m)) σ : ℝ) :=
  Summable.of_nonneg_of_le (fun _ ↦ Rat.cast_nonneg.mpr (finCylinderDensity_nonneg _ σ))
    (fun m ↦ localD_le hA₀ m σ)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _)

private lemma tsum_localD_tail_le {A₀ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀) (K : ℕ)
    (σ : List Bool) :
    (∑' m : ℕ, (finCylinderDensity (univTestStage (K + m) (waitTime hA₀ (K + m))) σ : ℝ)) ≤
      (2 : ℝ) ^ (σ.length + 1) * (2 : ℝ)⁻¹ ^ K := by
  have hsum : Summable fun m : ℕ ↦
      ((2 : ℝ) ^ σ.length * (2 : ℝ)⁻¹ ^ K) * (2 : ℝ)⁻¹ ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _
  have hle : ∀ m : ℕ,
      (finCylinderDensity (univTestStage (K + m) (waitTime hA₀ (K + m))) σ : ℝ) ≤
        ((2 : ℝ) ^ σ.length * (2 : ℝ)⁻¹ ^ K) * (2 : ℝ)⁻¹ ^ m := fun m ↦
    (localD_le hA₀ (K + m) σ).trans_eq (by rw [pow_add]; ring)
  have hcomp : Summable fun m : ℕ ↦
      (finCylinderDensity (univTestStage (K + m) (waitTime hA₀ (K + m))) σ : ℝ) := by
    convert (summable_localD hA₀ σ).comp_injective (add_left_injective K) using 2; simp [add_comm]
  have hgeom : (∑' m : ℕ, (2 : ℝ)⁻¹ ^ m) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)]; norm_num
  calc (∑' m : ℕ, (finCylinderDensity (univTestStage (K + m) (waitTime hA₀ (K + m))) σ : ℝ))
      ≤ ∑' m : ℕ, ((2 : ℝ) ^ σ.length * (2 : ℝ)⁻¹ ^ K) * (2 : ℝ)⁻¹ ^ m :=
        hcomp.tsum_le_tsum hle hsum
    _ = ((2 : ℝ) ^ σ.length * (2 : ℝ)⁻¹ ^ K) * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ m := tsum_mul_left
    _ = (2 : ℝ) ^ (σ.length + 1) * (2 : ℝ)⁻¹ ^ K := by rw [hgeom, pow_succ']; ring

private lemma idealMartingale_step_real {A₀ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀)
    (ρ : List Bool) :
    ((idealMartingale hA₀ (ρ ++ [false]) : ℝ) =
      (∑ m ∈ Finset.range (2 * ρ.length + 6),
          (finCylinderDensity (univTestStage m (waitTime hA₀ m)) (ρ ++ [false]) : ℝ)) +
        (idealMartingale hA₀ ρ : ℝ) -
        ∑ m ∈ Finset.range (2 * ρ.length + 5),
          (finCylinderDensity (univTestStage m (waitTime hA₀ m)) ρ : ℝ)) ∧
    ((idealMartingale hA₀ (ρ ++ [true]) : ℝ) =
      2 * (idealMartingale hA₀ ρ : ℝ) - (idealMartingale hA₀ (ρ ++ [false]) : ℝ)) := by
  let ts := (List.range (2 * (ρ ++ [false]).length + 4)).map (waitTime hA₀)
  have hts_eq : ∀ m < 2 * (ρ ++ [false]).length + 4, ts.getD m 0 = waitTime hA₀ m := fun m hm ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]; rfl
  have hcongr_ρ : idealMartingale hA₀ ρ = exactRatMartingale ts ρ :=
    (exactRatMartingale_eq_idealMartingale hA₀ fun m hm ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (lt_of_lt_of_le hm (by simp))]; rfl).symm
  have hap (τ : List Bool) (hτ : τ.length ≤ ρ.length + 1) :
      (approxMartingale ts τ (ρ.length + 3) : ℝ) =
        ∑ m ∈ Finset.range (τ.length + (ρ.length + 3) + 2),
          (finCylinderDensity (univTestStage m (waitTime hA₀ m)) τ : ℝ) := by
    rw [approxMartingale_def, Rat.cast_sum]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [hts_eq m (by rw [Finset.mem_range] at hm; simp; omega)]
  constructor
  · have hrw := congr_arg (Rat.cast (K := ℝ)) (exactRatMartingale_append_false ts ρ)
    push_cast at hrw
    have h0 : (approxMartingale ts (ρ ++ [false]) (ρ.length + 3) : ℝ) =
        ∑ m ∈ Finset.range (2 * ρ.length + 6),
          (finCylinderDensity (univTestStage m (waitTime hA₀ m)) (ρ ++ [false]) : ℝ) := by
      have hlen : (ρ ++ [false]).length + (ρ.length + 3) + 2 = 2 * ρ.length + 6 := by simp; omega
      rw [← hlen]; exact hap (ρ ++ [false]) (by simp)
    have h1 : (approxMartingale ts ρ (ρ.length + 3) : ℝ) =
        ∑ m ∈ Finset.range (2 * ρ.length + 5),
          (finCylinderDensity (univTestStage m (waitTime hA₀ m)) ρ : ℝ) := by
      have hlen : ρ.length + (ρ.length + 3) + 2 = 2 * ρ.length + 5 := by omega
      rw [← hlen]; exact hap ρ (Nat.le_succ _)
    change (exactRatMartingale ts (ρ ++ [false]) : ℝ) = _; rw [hrw, ← hcongr_ρ, h0, h1]
  · have hlen_tf : (ρ ++ [true]).length = (ρ ++ [false]).length := by simp
    let ts' := (List.range (2 * (ρ ++ [true]).length + 4)).map (waitTime hA₀)
    have hf : exactRatMartingale ts' (ρ ++ [false]) = idealMartingale hA₀ (ρ ++ [false]) :=
      exactRatMartingale_eq_idealMartingale hA₀ fun m hm ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by simpa [hlen_tf] using hm)]; rfl
    have hρ : exactRatMartingale ts' ρ = idealMartingale hA₀ ρ :=
      exactRatMartingale_eq_idealMartingale hA₀ fun m hm ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (lt_of_lt_of_le hm (by simp))]; rfl
    have hrw := congr_arg (Rat.cast (K := ℝ)) (exactRatMartingale_append_true ts' ρ)
    push_cast at hrw; change (exactRatMartingale ts' (ρ ++ [true]) : ℝ) = _; rw [hrw, hf, hρ]

private lemma totalD_add_pow_le_idealMartingale {A₀ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀)
    (σ : List Bool) :
    (∑' m : ℕ, (finCylinderDensity (univTestStage m (waitTime hA₀ m)) σ : ℝ)) +
      (2 : ℝ)⁻¹ ^ σ.length ≤ (idealMartingale hA₀ σ : ℝ) := by
  let D (τ : List Bool) : ℝ :=
    ∑' m : ℕ, (finCylinderDensity (univTestStage m (waitTime hA₀ m)) τ : ℝ)
  let S (M : ℕ) (τ : List Bool) : ℝ :=
    ∑ m ∈ Finset.range M, (finCylinderDensity (univTestStage m (waitTime hA₀ m)) τ : ℝ)
  let T (M : ℕ) (τ : List Bool) : ℝ :=
    ∑' m : ℕ, (finCylinderDensity (univTestStage (M + m) (waitTime hA₀ (M + m))) τ : ℝ)
  change D σ + (2 : ℝ)⁻¹ ^ σ.length ≤ (idealMartingale hA₀ σ : ℝ)
  induction σ using List.reverseRecOn with
  | nil =>
    have hD0 : D [] ≤ 2 := by simpa [D] using tsum_localD_tail_le hA₀ 0 []
    have hid : (idealMartingale hA₀ [] : ℝ) = 3 := by simp [idealMartingale]
    rw [hid]; simp only [List.length_nil, pow_zero]; linarith
  | append_singleton ρ b ih =>
    let n := ρ.length; let K := 2 * n + 5
    have hD_decomp (τ : List Bool) (M : ℕ) : D τ = S M τ + T M τ := by
      have hs := ((summable_localD hA₀ τ).sum_add_tsum_nat_add M).symm
      convert hs using 2; simp [T, add_comm]
    have hTKρ : 0 ≤ T K ρ :=
      tsum_nonneg fun _ ↦ Rat.cast_nonneg.mpr (finCylinderDensity_nonneg _ ρ)
    have hpow_mul : (2 : ℝ) ^ (n + 2) * (2 : ℝ)⁻¹ ^ (K + 1) = (2 : ℝ)⁻¹ ^ (n + 4) := by
      rw [show K + 1 = (n + 2) + (n + 4) by omega]
      nth_rw 2 [pow_add]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
    have hT_pow_le (τ : List Bool) (hτ : τ.length = n + 1) : T (K + 1) τ ≤ (2 : ℝ)⁻¹ ^ (n + 4) := by
      refine (tsum_localD_tail_le hA₀ (K + 1) τ).trans_eq ?_
      rw [hτ, show n + 1 + 1 = n + 2 by omega]; exact hpow_mul
    have hpow_step : (2 : ℝ)⁻¹ ^ (n + 1) + 2 * (2 : ℝ)⁻¹ ^ (n + 4) ≤ (2 : ℝ)⁻¹ ^ n := by
      have hle3 : 2 * (2 : ℝ)⁻¹ ^ (n + 4) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
        rw [show 2 * (2 : ℝ)⁻¹ ^ (n + 4) = (2 : ℝ)⁻¹ ^ (n + 3) by rw [pow_succ']; ring]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have h2 : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 1) := by rw [pow_succ]; ring
      linarith
    have hpow4 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 4) := by positivity
    obtain ⟨hr0, hr1⟩ := idealMartingale_step_real hA₀ ρ
    cases b
    · have hT1 := hT_pow_le (ρ ++ [false]) (by simp [n])
      have hDρ := hD_decomp ρ K; have hDf := hD_decomp (ρ ++ [false]) (K + 1)
      simp only [List.length_append, List.length_singleton]; linarith
    · have hT1 := hT_pow_le (ρ ++ [true]) (by simp [n])
      have hK_bound : 2 * (finCylinderDensity (univTestStage K (waitTime hA₀ K)) ρ : ℝ) ≤
          (2 : ℝ)⁻¹ ^ (n + 4) := by
        refine (mul_le_mul_of_nonneg_left (localD_le hA₀ K ρ) zero_le_two).trans_eq ?_
        rw [show 2 * ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ K) = (2 : ℝ) ^ (n + 2) * (2 : ℝ)⁻¹ ^ (K + 1) by
          rw [pow_succ', pow_succ', pow_succ']; ring]
        exact hpow_mul
      have hsum_step : S K (ρ ++ [false]) + S K (ρ ++ [true]) = 2 * S K ρ := by
        simp only [S, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by
          exact_mod_cast finCylinderDensity_step_eq (univTestStage m (waitTime hA₀ m)) ρ
      have hsum_f : S (K + 1) (ρ ++ [false]) =
          S K (ρ ++ [false]) +
            (finCylinderDensity (univTestStage K (waitTime hA₀ K)) (ρ ++ [false]) : ℝ) :=
        Finset.sum_range_succ _ K
      have hsum_t : S (K + 1) (ρ ++ [true]) =
          S K (ρ ++ [true]) +
            (finCylinderDensity (univTestStage K (waitTime hA₀ K)) (ρ ++ [true]) : ℝ) :=
        Finset.sum_range_succ _ K
      have hstepK :
          (finCylinderDensity (univTestStage K (waitTime hA₀ K)) (ρ ++ [false]) : ℝ) +
          (finCylinderDensity (univTestStage K (waitTime hA₀ K)) (ρ ++ [true]) : ℝ) =
          2 * (finCylinderDensity (univTestStage K (waitTime hA₀ K)) ρ : ℝ) := by
        exact_mod_cast finCylinderDensity_step_eq (univTestStage K (waitTime hA₀ K)) ρ
      have hDρ := hD_decomp ρ K; have hDt := hD_decomp (ρ ++ [true]) (K + 1)
      simp only [List.length_append, List.length_singleton]; linarith

private lemma idealMartingale_pos {A₀ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀) (σ : List Bool) :
    0 < idealMartingale hA₀ σ := by
  rw [← Rat.cast_pos (K := ℝ)]
  have hD : 0 ≤ ∑' m : ℕ, (finCylinderDensity (univTestStage m (waitTime hA₀ m)) σ : ℝ) :=
    tsum_nonneg fun _ ↦ Rat.cast_nonneg.mpr (finCylinderDensity_nonneg _ σ)
  have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ σ.length := by positivity
  linarith [totalD_add_pow_le_idealMartingale hA₀ σ]

/-! ### Universal MMNRS strategy and the splitting theorem -/

private def parityFilter (r : ℕ) (h : List (ℕ × Bool)) : List (ℕ × Bool) :=
  h.filter fun pb ↦ decide (pb.1 % 2 = r)

private def parityPos (r : ℕ) (h : List (ℕ × Bool)) : List ℕ :=
  (parityFilter r h).map Prod.fst

private def parityBits (r : ℕ) (h : List (ℕ × Bool)) : List Bool :=
  (parityFilter r h).map Prod.snd

private def isValidHist (h : List (ℕ × Bool)) : Bool :=
  decide (parityPos 0 h = (List.range (parityPos 0 h).length).map (2 * ·)) &&
  decide (parityPos 1 h = (List.range (parityPos 1 h).length).map (2 * · + 1))

private lemma primrec_parityFilter (r : ℕ) : Primrec (parityFilter r) :=
  let hR : PrimrecRel (fun (pb : ℕ × Bool) (_ : List (ℕ × Bool)) ↦ pb.1 % 2 = r) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2))
      (Primrec.const r)).primrecRel
  (hR.listFilter.comp Primrec.id Primrec.id).of_eq fun _ ↦ rfl

private lemma primrec_parityPos (r : ℕ) : Primrec (parityPos r) :=
  Primrec.list_map (primrec_parityFilter r) (Primrec.fst.comp Primrec.snd).to₂

private lemma primrec_parityBits (r : ℕ) : Primrec (parityBits r) :=
  Primrec.list_map (primrec_parityFilter r) (Primrec.snd.comp Primrec.snd).to₂

private lemma primrec_isValidHist : Primrec isValidHist := by
  have h2 : Primrec (fun l : List ℕ ↦ (List.range l.length).map (2 * ·)) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  have h21 : Primrec (fun l : List ℕ ↦ (List.range l.length).map (2 * · + 1)) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
  exact Primrec.and.comp
    ((Primrec.eq.comp (primrec_parityPos 0) (h2.comp (primrec_parityPos 0))).decide)
    ((Primrec.eq.comp (primrec_parityPos 1) (h21.comp (primrec_parityPos 1))).decide)

private def readyWaitTimesAux (evens : List Bool) : ℕ → Option (List ℕ)
  | 0 => some []
  | m + 1 =>
    (readyWaitTimesAux evens m).bind fun ts ↦ (waitTimeOpt m evens).map fun t ↦ ts ++ [t]

private lemma primrec₂_readyWaitTimesAux : Primrec₂ readyWaitTimesAux := by
  let A := List Bool × ℕ
  let Q := A × (ℕ × Option (List ℕ))
  have hwt : Primrec (fun q : Q ↦ waitTimeOpt q.2.1 q.1.1) :=
    primrec₂_waitTimeOpt.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hstep : Primrec (fun q : Q ↦
      q.2.2.bind fun ts ↦ (waitTimeOpt q.2.1 q.1.1).map fun t ↦ ts ++ [t]) :=
    Primrec.option_bind (Primrec.snd.comp Primrec.snd)
      (Primrec.option_map (hwt.comp Primrec.fst)
        (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂).to₂
  refine (Primrec.nat_rec' Primrec.snd (Primrec.const (some ([] : List ℕ))) hstep.to₂).to₂.of_eq
    fun evens m ↦ ?_
  induction m with | zero => rfl | succ m ih => dsimp only [readyWaitTimesAux]; rw [← ih]

private lemma readyWaitTimesAux_eq_some_iff {A₀ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀)
    {k₀ M : ℕ} {ts : List ℕ} :
    readyWaitTimesAux (prefixWord A₀ k₀) M = some ts ↔
      (∀ m < M, waitTime hA₀ m ≤ k₀) ∧ ts.length = M ∧
        ∀ m < M, ts.getD m 0 = waitTime hA₀ m := by
  induction M generalizing ts with
  | zero =>
    simp only [readyWaitTimesAux, Option.some.injEq]
    exact ⟨(by rintro rfl; exact ⟨fun _ hm ↦ absurd hm (Nat.not_lt_zero _), rfl,
      fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩), fun ⟨_, hlen, _⟩ ↦
      (List.length_eq_zero_iff.mp hlen).symm⟩
  | succ M ih =>
    simp only [readyWaitTimesAux, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      waitTimeOpt_prefixWord_eq_some_iff hA₀]
    constructor
    · rintro ⟨ts₀, hts₀, t, ⟨htk, rfl⟩, rfl⟩
      obtain ⟨hw₀, hlen₀, hm₀⟩ := ih.mp hts₀
      refine ⟨fun m hm ↦ (Nat.lt_succ_iff_lt_or_eq.mp hm).elim (hw₀ m) (fun h ↦ h ▸ htk),
        by simp [hlen₀], fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]; exact hm₀ m hm'
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          hlen₀, Nat.sub_self]; rfl
    · rintro ⟨hw, hlen, hm⟩
      obtain ⟨ts₀, b, hconc⟩ := (List.eq_nil_or_concat ts).resolve_left
        (by intro hnil; simp [hnil] at hlen)
      rw [List.concat_eq_append] at hconc; subst hconc
      have hlen₀ : ts₀.length = M := by simp at hlen; omega
      have hM : ∀ m < M, ts₀.getD m 0 = waitTime hA₀ m := fun m hm' ↦ by
        have hm'' := hm m (Nat.lt_succ_of_lt hm')
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD] at hm''; exact hm''
      have hb : b = waitTime hA₀ M := by
        simpa [List.getD_eq_getElem?_getD, hlen₀] using hm M (Nat.lt_succ_self M)
      exact ⟨ts₀, ih.mpr ⟨fun m hm' ↦ hw m (Nat.lt_succ_of_lt hm'), hlen₀, hM⟩,
        b, ⟨hb ▸ hw M (Nat.lt_succ_self M), hb⟩, rfl⟩

private lemma exists_readyWaitTimesAux_of_le {A₀ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀)
    {k₀ M : ℕ} (hw : ∀ m < M, waitTime hA₀ m ≤ k₀) :
    ∃ ts : List ℕ, readyWaitTimesAux (prefixWord A₀ k₀) M = some ts := by
  let ts := (List.range M).map (waitTime hA₀)
  refine ⟨ts, (readyWaitTimesAux_eq_some_iff hA₀).mpr ⟨hw, by simp [ts], fun m hm ↦ ?_⟩⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]; rfl

private lemma notMem_of_isValidHist {h : List (ℕ × Bool)} (hv : isValidHist h = true) :
    2 * (parityBits 0 h).length ∉ h.map Prod.fst ∧
    2 * (parityBits 1 h).length + 1 ∉ h.map Prod.fst := by
  simp only [isValidHist, Bool.and_eq_true, decide_eq_true_eq] at hv
  constructor <;> intro hmem <;> obtain ⟨pb, hpb, heq⟩ := List.mem_map.mp hmem
  · have hin : pb.1 ∈ parityPos 0 h :=
      List.mem_map.mpr ⟨pb, List.mem_filter.mpr ⟨hpb, decide_eq_true (by omega)⟩, rfl⟩
    rw [hv.1, List.mem_map] at hin
    obtain ⟨i, hi, hi_eq⟩ := hin; rw [List.mem_range] at hi
    have hlen : (parityBits 0 h).length = (parityPos 0 h).length := by simp [parityBits, parityPos]
    omega
  · have hin : pb.1 ∈ parityPos 1 h :=
      List.mem_map.mpr ⟨pb, List.mem_filter.mpr ⟨hpb, decide_eq_true (by omega)⟩, rfl⟩
    rw [hv.2, List.mem_map] at hin
    obtain ⟨i, hi, hi_eq⟩ := hin; rw [List.mem_range] at hi
    have hlen : (parityBits 1 h).length = (parityPos 1 h).length := by simp [parityBits, parityPos]
    omega

private lemma isValidHist_append_even {h : List (ℕ × Bool)} (hv : isValidHist h = true) (b : Bool) :
    let h' := h ++ [(2 * (parityBits 0 h).length, b)]
    isValidHist h' = true ∧ parityBits 0 h' = parityBits 0 h ++ [b] ∧
      parityBits 1 h' = parityBits 1 h := by
  simp only [isValidHist, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
  have hlen_e : (parityBits 0 h).length = (parityPos 0 h).length := by simp [parityBits, parityPos]
  have hepos : parityPos 0 (h ++ [(2 * (parityBits 0 h).length, b)]) =
      parityPos 0 h ++ [2 * (parityBits 0 h).length] := by
    simp [parityPos, parityFilter, List.filter_append]
  have hopos : parityPos 1 (h ++ [(2 * (parityBits 0 h).length, b)]) = parityPos 1 h := by
    simp [parityPos, parityFilter, List.filter_append]
  refine ⟨⟨?_, by rw [hopos, hv.2]; simp⟩,
    by simp [parityBits, parityFilter, List.filter_append],
    by simp [parityBits, parityFilter, List.filter_append]⟩
  rw [hepos, hv.1, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.map_singleton, List.length_map, List.length_range, hlen_e]

private lemma isValidHist_append_odd {h : List (ℕ × Bool)} (hv : isValidHist h = true) (b : Bool) :
    let h' := h ++ [(2 * (parityBits 1 h).length + 1, b)]
    isValidHist h' = true ∧ parityBits 0 h' = parityBits 0 h ∧
      parityBits 1 h' = parityBits 1 h ++ [b] := by
  simp only [isValidHist, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
  have hlen_o : (parityBits 1 h).length = (parityPos 1 h).length := by simp [parityBits, parityPos]
  have hepos : parityPos 0 (h ++ [(2 * (parityBits 1 h).length + 1, b)]) = parityPos 0 h := by
    simp [parityPos, parityFilter, List.filter_append]
  have hopos : parityPos 1 (h ++ [(2 * (parityBits 1 h).length + 1, b)]) =
      parityPos 1 h ++ [2 * (parityBits 1 h).length + 1] := by
    simp [parityPos, parityFilter, List.filter_append]
  refine ⟨⟨by rw [hepos, hv.1]; simp, ?_⟩,
    by simp [parityBits, parityFilter, List.filter_append],
    by simp [parityBits, parityFilter, List.filter_append]⟩
  rw [hopos, hv.2, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.map_singleton, List.length_map, List.length_range, hlen_o]

private lemma parityBits_eq_prefixWord {A₀ A₁ : ℕ → Bool} {h : List (ℕ × Bool)}
    (hv : isValidHist h = true) (hcons : ∀ pb ∈ h, seqJoin A₀ A₁ pb.1 = pb.2) :
    parityBits 0 h = prefixWord A₀ (parityBits 0 h).length ∧
    parityBits 1 h = prefixWord A₁ (parityBits 1 h).length := by
  simp only [isValidHist, Bool.and_eq_true, decide_eq_true_eq] at hv
  constructor
  · refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    have hi_f : i < (parityFilter 0 h).length := by simpa [parityBits] using hi₁
    have h1 := congr_arg (fun l : List ℕ ↦ l[i]?) hv.1
    have hlen_p : (parityPos 0 h).length = (parityFilter 0 h).length := by simp [parityPos]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_map,
      List.getElem?_range (by omega)] at h1
    have hfst : (parityFilter 0 h)[i].1 = 2 * i := by simpa [parityPos] using Option.some.inj h1
    have hbit := hcons _ (List.mem_filter.mp (List.getElem_mem hi_f)).1
    rw [hfst, seqJoin_two_mul] at hbit; simp [parityBits, hbit]
  · refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    have hi_f : i < (parityFilter 1 h).length := by simpa [parityBits] using hi₁
    have h1 := congr_arg (fun l : List ℕ ↦ l[i]?) hv.2
    have hlen_p : (parityPos 1 h).length = (parityFilter 1 h).length := by simp [parityPos]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_map,
      List.getElem?_range (by omega)] at h1
    have hfst : (parityFilter 1 h)[i].1 = 2 * i + 1 := by simpa [parityPos] using Option.some.inj h1
    have hbit := hcons _ (List.mem_filter.mp (List.getElem_mem hi_f)).1
    rw [hfst, seqJoin_two_mul_add_one] at hbit; simp [parityBits, hbit]

private def mmnrsChoice (r r₀ r₁ : ℚ) : Option (Bool × ℚ) :=
  if 0 < r ∧ 0 ≤ r₀ ∧ 0 ≤ r₁ ∧ r₀ + r₁ = 2 * r then
    some (decide (r₀ ≤ r₁), if r₀ ≤ r₁ then (r₁ - r) / r else (r₀ - r) / r)
  else none

private lemma computable_ratLeDecide : Computable (fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2)) := by
  obtain ⟨fle, hfle, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  exact hfle.of_eq fun p ↦ Bool.eq_iff_iff.mpr
    ((Eq.to_iff (congr_fun heq p)).symm.trans decide_eq_true_iff.symm)

private lemma computable_ratLtDecide : Computable (fun p : ℚ × ℚ ↦ decide (p.1 < p.2)) := by
  obtain ⟨flt, hflt, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  exact hflt.of_eq fun p ↦ Bool.eq_iff_iff.mpr
    ((Eq.to_iff (congr_fun heq p)).symm.trans decide_eq_true_iff.symm)

private lemma computable_mmnrsChoice :
    Computable (fun p : ℚ × ℚ × ℚ ↦ mmnrsChoice p.1 p.2.1 p.2.2) := by
  let P := ℚ × ℚ × ℚ
  have hr : Computable (fun p : P ↦ p.1) := Computable.fst
  have hr0 : Computable (fun p : P ↦ p.2.1) := Computable.fst.comp Computable.snd
  have hr1 : Computable (fun p : P ↦ p.2.2) := Computable.snd.comp Computable.snd
  have hc1 := computable_ratLtDecide.comp ((Computable.const 0).pair hr)
  have hc2 := computable_ratLeDecide.comp ((Computable.const 0).pair hr0)
  have hc3 := computable_ratLeDecide.comp ((Computable.const 0).pair hr1)
  have hc4 := Primrec.eq.decide.to_comp.comp
    (computable_rat_add.comp hr0 hr1) (computable_rat_mul.comp (Computable.const 2) hr)
  have hvalid := Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp hc1 hc2) (Primrec.and.to_comp.comp hc3 hc4)
  have hle := computable_ratLeDecide.comp (hr0.pair hr1)
  have hq1 := computable_rat_div.comp (computable_rat_sub.comp hr1 hr) hr
  have hq0 := computable_rat_div.comp (computable_rat_sub.comp hr0 hr) hr
  have hpair := Computable.option_some.comp (hle.pair (Computable.cond hle hq1 hq0))
  refine (Computable.cond hvalid hpair (Computable.const none)).of_eq fun ⟨r, r₀, r₁⟩ ↦ ?_
  dsimp only [mmnrsChoice]; split_ifs with hcond hcmp <;> simp_all

private def mmnrsBetStep (ts : List ℕ) (σ : List Bool) : Option (Bool × ℚ) :=
  mmnrsChoice (exactRatMartingale ts σ) (exactRatMartingale ts (σ ++ [false]))
    (exactRatMartingale ts (σ ++ [true]))

private lemma computable₂_mmnrsBetStep : Computable₂ mmnrsBetStep := by
  have hr := computable₂_exactRatMartingale
  have hr0 := computable₂_exactRatMartingale.comp Computable.fst
    (Primrec.list_append.to_comp.comp Computable.snd (Computable.const [false]))
  have hr1 := computable₂_exactRatMartingale.comp Computable.fst
    (Primrec.list_append.to_comp.comp Computable.snd (Computable.const [true]))
  exact (computable_mmnrsChoice.comp (hr.pair (hr0.pair hr1))).to₂

private def mmnrsQuery (h : List (ℕ × Bool)) : Option (ℕ × Bool × ℚ) :=
  if isValidHist h then
    match readyWaitTimesAux (parityBits 0 h) (2 * (parityBits 1 h).length + 6) with
    | none => some (2 * (parityBits 0 h).length, false, 0)
    | some ts =>
      (mmnrsBetStep ts (parityBits 1 h)).map fun bq ↦ (2 * (parityBits 1 h).length + 1, bq.1, bq.2)
  else none

private lemma computable_mmnrsQuery : Computable mmnrsQuery := by
  let H := List (ℕ × Bool)
  have hk₀ := (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.list_length.comp (primrec_parityBits 0))).to_comp
  have hn1 := (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.list_length.comp (primrec_parityBits 1)))).to_comp
  have hm := (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.list_length.comp (primrec_parityBits 1))) (Primrec.const 6)).to_comp
  have hready := primrec₂_readyWaitTimesAux.to_comp.to₂.comp (primrec_parityBits 0).to_comp hm
  have hnone := Computable.option_some.comp (hk₀.pair (Computable.const (false, (0 : ℚ))))
  have hsome : Computable₂ (fun (h : H) (ts : List ℕ) ↦
      (mmnrsBetStep ts (parityBits 1 h)).map fun bq ↦
        (2 * (parityBits 1 h).length + 1, bq.1, bq.2)) :=
    (Computable.option_map
      (computable₂_mmnrsBetStep.comp Computable.snd
        ((primrec_parityBits 1).to_comp.comp Computable.fst))
      ((hn1.comp (Computable.fst.comp Computable.fst)).pair Computable.snd).to₂).to₂
  refine (Computable.cond primrec_isValidHist.to_comp
    (Computable.option_casesOn hready hnone hsome) (Computable.const none)).of_eq fun h ↦ ?_
  dsimp only [mmnrsQuery]
  cases isValidHist h <;>
    cases readyWaitTimesAux (parityBits 0 h) (2 * (parityBits 1 h).length + 6) <;> rfl

private def mmnrsStrategy : KLBettingStrategy where
  nextPos h := Part.ofOption ((mmnrsQuery h).map Prod.fst)
  betBit h := Part.ofOption ((mmnrsQuery h).map fun x ↦ x.2.1)
  betFrac h := Part.ofOption ((mmnrsQuery h).map fun x ↦ x.2.2)
  partrec_nextPos :=
    (Computable.option_map computable_mmnrsQuery (Computable.fst.comp Computable.snd).to₂).ofOption
  partrec_betBit :=
    (Computable.option_map computable_mmnrsQuery
      (Computable.fst.comp (Computable.snd.comp Computable.snd)).to₂).ofOption
  partrec_betFrac :=
    (Computable.option_map computable_mmnrsQuery
      (Computable.snd.comp (Computable.snd.comp Computable.snd)).to₂).ofOption
  notMem_nextPos := fun h p hp ↦ by
    simp only [Part.mem_ofOption, Option.mem_def, Option.map_eq_some_iff] at hp
    obtain ⟨⟨p', b, q⟩, hq, rfl⟩ := hp
    dsimp only [mmnrsQuery] at hq
    by_cases hv : isValidHist h = true
    · simp only [hv, ↓reduceIte] at hq
      cases hready : readyWaitTimesAux (parityBits 0 h) (2 * (parityBits 1 h).length + 6) with
      | none =>
        rw [hready, Option.some.injEq] at hq
        rcases Prod.mk.inj hq with ⟨hpeq, -⟩; rw [← hpeq]; exact (notMem_of_isValidHist hv).1
      | some ts =>
        rw [hready, Option.map_eq_some_iff] at hq; obtain ⟨bq, -, heq⟩ := hq
        rcases Prod.mk.inj heq with ⟨hpeq, -⟩; rw [← hpeq]; exact (notMem_of_isValidHist hv).2
    · simp [hv] at hq
  betFrac_mem_Icc := fun h q hq ↦ by
    simp only [Part.mem_ofOption, Option.mem_def, Option.map_eq_some_iff] at hq
    obtain ⟨⟨p, b, q'⟩, hmq, rfl⟩ := hq
    dsimp only [mmnrsQuery] at hmq
    by_cases hv : isValidHist h = true
    · simp only [hv, ↓reduceIte] at hmq
      cases hready : readyWaitTimesAux (parityBits 0 h) (2 * (parityBits 1 h).length + 6) with
      | none => rw [hready, Option.some.injEq] at hmq; rw [← hmq]; norm_num
      | some ts =>
        rw [hready, Option.map_eq_some_iff] at hmq; obtain ⟨bq, hbq, heq⟩ := hmq
        rw [← (Prod.mk.inj (Prod.mk.inj heq).2).2]
        dsimp only [mmnrsBetStep, mmnrsChoice] at hbq
        split_ifs at hbq with hvalid hcmp
        all_goals try (cases hbq; done)
        all_goals
          rcases hvalid with ⟨hr, hr0, hr1, hsum⟩
          simp only [Option.some.injEq] at hbq; rw [← hbq]
          exact ⟨div_nonneg (by linarith) hr.le, (div_le_one hr).mpr (by linarith)⟩
    · simp [hv] at hmq

private lemma bet_case_eval (r r₀ r₁ : ℚ) (hr : r ≠ 0) (hsum : r₀ + r₁ = 2 * r) (bit : Bool) :
    (if bit = decide (r₀ ≤ r₁) then
        (1 + if r₀ ≤ r₁ then (r₁ - r) / r else (r₀ - r) / r) * (r / 3)
      else (1 - if r₀ ≤ r₁ then (r₁ - r) / r else (r₀ - r) / r) * (r / 3)) =
      (if bit then r₁ else r₀) / 3 := by
  cases bit <;> by_cases hcmp : r₀ ≤ r₁ <;> simp [hcmp] <;> field_simp [hr] <;> linarith

private lemma mmnrsStrategy_step {A₀ A₁ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀)
    {k : ℕ} {h : List (ℕ × Bool)} {c : ℚ}
    (hs : (h, c) ∈ mmnrsStrategy.state (seqJoin A₀ A₁) k)
    (hv : isValidHist h = true) (hcons : ∀ pb ∈ h, seqJoin A₀ A₁ pb.1 = pb.2)
    (hcap : c = idealMartingale hA₀ (parityBits 1 h) / 3) :
    ∃ h' c', (h', c') ∈ mmnrsStrategy.state (seqJoin A₀ A₁) (k + 1) ∧
      isValidHist h' = true ∧ (∀ pb ∈ h', seqJoin A₀ A₁ pb.1 = pb.2) ∧
      c' = idealMartingale hA₀ (parityBits 1 h') / 3 ∧
      (∀ ts, readyWaitTimesAux (parityBits 0 h) (2 * (parityBits 1 h).length + 6) = some ts →
        (parityBits 1 h').length = (parityBits 1 h).length + 1 ∧
        (parityBits 0 h').length = (parityBits 0 h).length) ∧
      (readyWaitTimesAux (parityBits 0 h) (2 * (parityBits 1 h).length + 6) = none →
        (parityBits 1 h').length = (parityBits 1 h).length ∧
        (parityBits 0 h').length = (parityBits 0 h).length + 1) := by
  let k₀ := (parityBits 0 h).length
  let n := (parityBits 1 h).length
  have hev : parityBits 0 h = prefixWord A₀ k₀ := (parityBits_eq_prefixWord hv hcons).1
  cases hready : readyWaitTimesAux (parityBits 0 h) (2 * n + 6) with
  | none =>
    have hq : mmnrsQuery h = some (2 * k₀, false, 0) := by simp [mmnrsQuery, hv, hready, k₀, n]
    obtain ⟨hv', hev', hod'⟩ := isValidHist_append_even hv (seqJoin A₀ A₁ (2 * k₀))
    refine ⟨_, _, KLBettingStrategy.mem_state_succ_iff.mpr
        ⟨h, c, 2 * k₀, false, 0, hs, by simp [mmnrsStrategy, hq], by simp [mmnrsStrategy, hq],
          by simp [mmnrsStrategy, hq], rfl, rfl⟩,
      hv', fun pb hpb ↦ (List.mem_append.mp hpb).elim (hcons pb) (fun hp ↦ by
        rw [List.mem_singleton] at hp; subst hp; rfl), ?_, ?_, ?_⟩
    · dsimp only [k₀] at hod' ⊢; rw [hod']; split_ifs <;> simp [hcap]
    · intro ts hts; cases hts
    · intro _; dsimp only [k₀] at hev' hod' ⊢; exact ⟨by rw [hod'], by rw [hev']; simp⟩
  | some ts =>
    have hts_spec := (readyWaitTimesAux_eq_some_iff hA₀).mp (hev ▸ hready)
    let σ := parityBits 1 h
    have hσ_len : σ.length = n := rfl
    let r := exactRatMartingale ts σ
    let r₀ := exactRatMartingale ts (σ ++ [false])
    let r₁ := exactRatMartingale ts (σ ++ [true])
    have hr_id : r = idealMartingale hA₀ σ :=
      exactRatMartingale_eq_idealMartingale hA₀ fun m hm ↦
        hts_spec.2.2 m (by rw [hσ_len] at hm; omega)
    have hr0_id : r₀ = idealMartingale hA₀ (σ ++ [false]) :=
      exactRatMartingale_eq_idealMartingale hA₀ fun m hm ↦ hts_spec.2.2 m (by
        rw [List.length_append, List.length_singleton, hσ_len] at hm; omega)
    have hr1_id : r₁ = idealMartingale hA₀ (σ ++ [true]) :=
      exactRatMartingale_eq_idealMartingale hA₀ fun m hm ↦ hts_spec.2.2 m (by
        rw [List.length_append, List.length_singleton, hσ_len] at hm; omega)
    have hr_pos : 0 < r := hr_id ▸ idealMartingale_pos hA₀ σ
    have hr0_pos : 0 < r₀ := hr0_id ▸ idealMartingale_pos hA₀ (σ ++ [false])
    have hr1_pos : 0 < r₁ := hr1_id ▸ idealMartingale_pos hA₀ (σ ++ [true])
    have hsum : r₀ + r₁ = 2 * r := exactRatMartingale_step_eq ts σ
    let b := decide (r₀ ≤ r₁)
    let frac := if r₀ ≤ r₁ then (r₁ - r) / r else (r₀ - r) / r
    have hchoice : mmnrsBetStep ts σ = some (b, frac) := by
      change (if 0 < r ∧ 0 ≤ r₀ ∧ 0 ≤ r₁ ∧ r₀ + r₁ = 2 * r then some (b, frac) else none) =
        some (b, frac)
      simp [show 0 < r ∧ 0 ≤ r₀ ∧ 0 ≤ r₁ ∧ r₀ + r₁ = 2 * r from
        ⟨hr_pos, hr0_pos.le, hr1_pos.le, hsum⟩]
    have hq : mmnrsQuery h = some (2 * n + 1, b, frac) := by
      dsimp only [mmnrsQuery, n] at hready ⊢
      simp only [hv, ↓reduceIte, hready]
      change Option.map (fun bq ↦ (2 * (parityBits 1 h).length + 1, bq)) (mmnrsBetStep ts σ) = _
      rw [hchoice]; rfl
    obtain ⟨hv', hev', hod'⟩ := isValidHist_append_odd hv (seqJoin A₀ A₁ (2 * n + 1))
    refine ⟨_, _, KLBettingStrategy.mem_state_succ_iff.mpr
        ⟨h, c, 2 * n + 1, b, frac, hs, by simp [mmnrsStrategy, hq], by simp [mmnrsStrategy, hq],
          by simp [mmnrsStrategy, hq], rfl, rfl⟩,
      hv', fun pb hpb ↦ (List.mem_append.mp hpb).elim (hcons pb) (fun hp ↦ by
        rw [List.mem_singleton] at hp; subst hp; rfl), ?_, ?_, ?_⟩
    · dsimp only [n] at hod' ⊢; rw [hod', seqJoin_two_mul_add_one, hcap, ← hr_id]
      have hval := bet_case_eval r r₀ r₁ hr_pos.ne' hsum (A₁ (parityBits 1 h).length)
      change (if A₁ (parityBits 1 h).length = b then (1 + frac) * (r / 3)
        else (1 - frac) * (r / 3)) = _
      rw [hval]; cases A₁ (parityBits 1 h).length <;> simp [hr0_id, hr1_id, σ]
    · intro _ _; exact ⟨by dsimp only [n] at hod' ⊢; rw [hod']; simp, by rw [hev']⟩
    · intro hnone; cases hnone

private lemma mmnrsStrategy_reach_length {A₀ A₁ : ℕ → Bool} (hA₀ : ¬ IsMartinLofRandom A₀) :
    ∀ N : ℕ, ∃ k h c, (h, c) ∈ mmnrsStrategy.state (seqJoin A₀ A₁) k ∧
      isValidHist h = true ∧ (∀ pb ∈ h, seqJoin A₀ A₁ pb.1 = pb.2) ∧
      (parityBits 1 h).length = N ∧ c = idealMartingale hA₀ (parityBits 1 h) / 3 := by
  intro N; induction N with
  | zero =>
    refine ⟨0, [], 1, by simp, rfl, fun _ hmem ↦ by simp at hmem, rfl, ?_⟩
    simp [parityBits, parityFilter, idealMartingale]
  | succ N ih =>
    obtain ⟨k, h, c, hs, hv, hcons, hlen, hcap⟩ := ih
    let M₀ := (Finset.range (2 * N + 6)).sup (waitTime hA₀)
    suffices ∀ d k h c, (h, c) ∈ mmnrsStrategy.state (seqJoin A₀ A₁) k →
        isValidHist h = true → (∀ pb ∈ h, seqJoin A₀ A₁ pb.1 = pb.2) →
        (parityBits 1 h).length = N → c = idealMartingale hA₀ (parityBits 1 h) / 3 →
        M₀ - (parityBits 0 h).length ≤ d →
        ∃ k' h' c', (h', c') ∈ mmnrsStrategy.state (seqJoin A₀ A₁) k' ∧
          isValidHist h' = true ∧ (∀ pb ∈ h', seqJoin A₀ A₁ pb.1 = pb.2) ∧
          (parityBits 1 h').length = N + 1 ∧ c' = idealMartingale hA₀ (parityBits 1 h') / 3 from
      this (M₀ - (parityBits 0 h).length) k h c hs hv hcons hlen hcap le_rfl
    intro d; induction d with
    | zero =>
      intro k h c hs hv hcons hlen hcap hd
      have hwait : ∀ m < 2 * N + 6, waitTime hA₀ m ≤ (parityBits 0 h).length := fun m hm ↦
        (Finset.le_sup (f := waitTime hA₀) (Finset.mem_range.mpr hm)).trans (by omega)
      obtain ⟨ts, hts⟩ := exists_readyWaitTimesAux_of_le hA₀ hwait
      rw [← (parityBits_eq_prefixWord hv hcons).1] at hts
      obtain ⟨h', c', hs', hv', hcons', hcap', hstep, -⟩ :=
        mmnrsStrategy_step hA₀ hs hv hcons hcap
      exact ⟨k + 1, h', c', hs', hv', hcons',
        (hstep ts (by simpa [hlen] using hts)).1.trans (by rw [hlen]), hcap'⟩
    | succ d ih_d =>
      intro k h c hs hv hcons hlen hcap hd
      obtain ⟨h', c', hs', hv', hcons', hcap', hsome, hnone⟩ :=
        mmnrsStrategy_step hA₀ hs hv hcons hcap
      cases hready : readyWaitTimesAux (parityBits 0 h) (2 * (parityBits 1 h).length + 6) with
      | some ts =>
        exact ⟨k + 1, h', c', hs', hv', hcons', (hsome ts hready).1.trans (by rw [hlen]), hcap'⟩
      | none =>
        obtain ⟨hod', hev'⟩ := hnone hready
        have hlt : (parityBits 0 h).length < M₀ := by
          by_contra! hle
          have hwait : ∀ m < 2 * N + 6, waitTime hA₀ m ≤ (parityBits 0 h).length := fun m hm ↦
            (Finset.le_sup (f := waitTime hA₀) (Finset.mem_range.mpr hm)).trans hle
          obtain ⟨ts, hts⟩ := exists_readyWaitTimesAux_of_le hA₀ hwait
          rw [← (parityBits_eq_prefixWord hv hcons).1, ← hlen] at hts
          rw [hts] at hready; cases hready
        exact ih_d (k + 1) h' c' hs' hv' hcons' (hod'.trans hlen) hcap' (by rw [hev']; omega)

private lemma not_isKolmogorovLovelandRandom_of_infinite_waitTime_le {A₀ A₁ : ℕ → Bool}
    (hA₀ : ¬ IsMartinLofRandom A₀) (hA₁ : ¬ IsMartinLofRandom A₁)
    (hinf : {m : ℕ | waitTime hA₁ m ≤ waitTime hA₀ m}.Infinite) :
    ¬ IsKolmogorovLovelandRandom (seqJoin A₀ A₁) := by
  rw [not_isKolmogorovLovelandRandom_iff]
  refine ⟨mmnrsStrategy, KLBettingStrategy.succeedsOn_iff_forall_real.mpr fun B ↦ ?_⟩
  let K : ℕ := ⌈3 * max B 0⌉₊ + 1
  obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq K
  let N : ℕ := F.sup (waitTime hA₁)
  obtain ⟨k, h, c, hs, hv, hcons, hlen, hcap⟩ := mmnrsStrategy_reach_length hA₀ N
  have hod : parityBits 1 h = prefixWord A₁ N := hlen ▸ (parityBits_eq_prefixWord hv hcons).2
  have h1 : ∀ m ∈ F,
      (finCylinderDensity (univTestStage m (waitTime hA₀ m)) (prefixWord A₁ N) : ℝ) = 1 := by
    intro m hm; obtain ⟨σ, hσ, hpref⟩ := waitTime_spec hA₁ m
    exact_mod_cast finCylinderDensity_eq_one_of_isPrefix
      ⟨σ, mem_univTestStage_of_le (hFsub hm) hσ,
        hpref.trans (prefixWord_isPrefix_iff.mpr (Finset.le_sup (f := waitTime hA₁) hm))⟩
  have hsum_le : (K : ℝ) ≤ (idealMartingale hA₀ (prefixWord A₁ N) : ℝ) := by
    calc (K : ℝ) = (F.card : ℝ) := by rw [hFcard]
      _ = ∑ m ∈ F, (finCylinderDensity (univTestStage m (waitTime hA₀ m))
            (prefixWord A₁ N) : ℝ) := by
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]
      _ ≤ ∑' m : ℕ, (finCylinderDensity (univTestStage m (waitTime hA₀ m))
            (prefixWord A₁ N) : ℝ) :=
          (summable_localD hA₀ (prefixWord A₁ N)).sum_le_tsum F
            fun m _ ↦ Rat.cast_nonneg.mpr (finCylinderDensity_nonneg _ _)
      _ ≤ (idealMartingale hA₀ (prefixWord A₁ N) : ℝ) := by
          have hp : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (prefixWord A₁ N).length := by positivity
          linarith [totalD_add_pow_le_idealMartingale hA₀ (prefixWord A₁ N)]
  have hBK : B ≤ (K : ℝ) / 3 := by
    have h1' : 3 * B ≤ 3 * max B 0 := mul_le_mul_of_nonneg_left (le_max_left B 0) (by norm_num)
    have h2' : 3 * max B 0 ≤ (⌈3 * max B 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3' : (⌈3 * max B 0⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ ⌈3 * max B 0⌉₊
    linarith
  refine ⟨k, h, c, hs, hBK.trans ?_⟩
  rw [hcap, hod, Rat.cast_div, Rat.cast_ofNat]
  exact div_le_div_of_nonneg_right hsum_le (by norm_num)

/-- **Merkle–Miller–Nies–Reimann–Stephan Splitting Theorem (2006)**: if the parity join
`seqJoin A₀ A₁` is Kolmogorov–Loveland random, then at least one of `A₀` or `A₁` is Martin-Löf
random. -/
theorem isMartinLofRandom_or_of_isKolmogorovLovelandRandom_seqJoin {A₀ A₁ : ℕ → Bool}
    (hA : IsKolmogorovLovelandRandom (seqJoin A₀ A₁)) :
    IsMartinLofRandom A₀ ∨ IsMartinLofRandom A₁ := by
  by_contra hnot; push Not at hnot; obtain ⟨hA₀, hA₁⟩ := hnot
  by_cases hinf : {m : ℕ | waitTime hA₁ m ≤ waitTime hA₀ m}.Infinite
  · exact not_isKolmogorovLovelandRandom_of_infinite_waitTime_le hA₀ hA₁ hinf hA
  · have hinf' : {m : ℕ | waitTime hA₀ m ≤ waitTime hA₁ m}.Infinite := by
      have hfin : {m : ℕ | waitTime hA₁ m ≤ waitTime hA₀ m}.Finite := Set.not_infinite.mp hinf
      intro hfin'
      have huniv : (Set.univ : Set ℕ) ⊆
          {m : ℕ | waitTime hA₁ m ≤ waitTime hA₀ m} ∪
            {m : ℕ | waitTime hA₀ m ≤ waitTime hA₁ m} :=
        fun m _ ↦ le_total (waitTime hA₁ m) (waitTime hA₀ m)
      exact Set.infinite_univ ((hfin.union hfin').subset huniv)
    exact not_isKolmogorovLovelandRandom_of_infinite_waitTime_le hA₁ hA₀ hinf'
      (isKolmogorovLovelandRandom_seqJoin_comm hA)

/-- **Splitting Corollary for Cantor Sequences**: if `A : ℕ → Bool` is Kolmogorov–Loveland random,
then at least one of its even half `seqEven A` or its odd half `seqOdd A` is Martin-Löf random. -/
theorem isMartinLofRandom_seqEven_or_seqOdd_of_isKolmogorovLovelandRandom {A : ℕ → Bool}
    (hA : IsKolmogorovLovelandRandom A) :
    IsMartinLofRandom (seqEven A) ∨ IsMartinLofRandom (seqOdd A) :=
  isMartinLofRandom_or_of_isKolmogorovLovelandRandom_seqJoin
    (by simpa [seqJoin_seqEven_seqOdd] using hA)

end SplittingTheorem

end Computability
