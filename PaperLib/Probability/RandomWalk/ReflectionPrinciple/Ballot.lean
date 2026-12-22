module

public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.BinaryTrajectory
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic

import PaperLib.Probability.RandomWalk.ReflectionPrinciple.RunningMax

/-!
# Bertrand's Ballot Theorem, Otter–Kemperman Formula, and Sharpness

Fixed-endpoint ballot counting and prefix time reversal act within a single fixed-endpoint fiber of
binary step words `Fin n → Bool`, where every trajectory carries the same product Bernoulli weight
`p ^ u * (1 - p) ^ d`. Combining `reflectMaxEndpointEquiv` with the finite-horizon path-law bridge
`markovChainLaw_integerWalk_prefix_event` yields Bertrand's ballot theorem for nearest-neighbor
lattice paths, the universal Otter–Kemperman first-passage hitting-time formula for every
`p : unitInterval` (including asymmetric and deterministic regimes `p ∈ {0, 1}`), small explicit
evaluations, and a counterexample showing that the symmetric joint reflection principle strictly
fails whenever `0 < (p : ℝ) < 1` and `(p : ℝ) ≠ 1 / 2`.

## Main declarations

- `TauCeti.Probability.ballotWords`, `TauCeti.Probability.strictBallotWords`,
  `TauCeti.Probability.card_ballotWords`, `TauCeti.Probability.card_strictBallotWords_eq_sub`,
  `TauCeti.Probability.mul_card_strictBallotWords`,
  `TauCeti.Probability.card_strictBallotWords_cast`: Bertrand's ballot theorem for nearest-neighbor
  lattice paths (`(u + d) * #(strictBallotWords u d) = (u - d) * (u + d).choose u` for `d < u`).
- `TauCeti.Probability.integerWalk_otter_kemperman`,
  `TauCeti.Probability.integerWalk_otter_kemperman_real`,
  `TauCeti.Probability.integerWalk_hittingAfter_eq_div_real`: universal Otter–Kemperman
  first-passage hitting-time identity for arbitrary `p : unitInterval`, `x : ℤ`, and `a n : ℕ`.
- `TauCeti.Probability.card_strictBallotWords_two_one`,
  `TauCeti.Probability.integerWalk_hittingAfter_one_eq_three`,
  `TauCeti.Probability.integerWalk_max_ge_inter_ne_of_ne_half`: small explicit evaluations and
  sharpness of symmetry, showing strict failure of joint reflection whenever `0 < (p : ℝ)`,
  `(p : ℝ) < 1`, and `(p : ℝ) ≠ 1 / 2`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-! ### Bertrand's ballot theorem -/

section BertrandBallot

/-- Binary step words of length `u + d` containing exactly `u` `true`s (and hence `d` `false`s). -/
def ballotWords (u d : ℕ) : Finset (Fin (u + d) → Bool) :=
  univ.filter fun ε ↦ #{j : Fin (u + d) | ε j = true} = u

/-- Definitional expansion of `ballotWords`. -/
theorem ballotWords_def (u d : ℕ) :
    ballotWords u d = univ.filter fun ε ↦ #{j : Fin (u + d) | ε j = true} = u := by rfl

/-- Membership characterization for `ballotWords u d`. -/
@[simp, grind =]
theorem mem_ballotWords {u d : ℕ} {ε : Fin (u + d) → Bool} :
    ε ∈ ballotWords u d ↔ #{j : Fin (u + d) | ε j = true} = u := by
  simp [ballotWords]

/-- Strictly positive ballot words: binary words in `ballotWords u d` whose trajectory started at
`0` remains strictly positive at every step `1 ≤ k ≤ u + d`. -/
def strictBallotWords (u d : ℕ) : Finset (Fin (u + d) → Bool) :=
  (ballotWords u d).filter fun ε ↦ ∀ k : ℕ, 1 ≤ k → k ≤ u + d → 0 < binaryWalkPos 0 ε k

/-- Definitional expansion of `strictBallotWords`. -/
theorem strictBallotWords_def (u d : ℕ) :
    strictBallotWords u d =
      (ballotWords u d).filter fun ε ↦ ∀ k : ℕ, 1 ≤ k → k ≤ u + d → 0 < binaryWalkPos 0 ε k := by
  rfl

/-- Membership characterization for `strictBallotWords u d`. -/
theorem mem_strictBallotWords {u d : ℕ} {ε : Fin (u + d) → Bool} :
    ε ∈ strictBallotWords u d ↔
      #{j : Fin (u + d) | ε j = true} = u ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ u + d → 0 < binaryWalkPos 0 ε k := by
  simp [strictBallotWords]

private lemma card_true_congr_fin {m m' : ℕ} (h : m = m') (ε : Fin m → Bool) :
    #{j : Fin m' | Equiv.arrowCongr (finCongr h) (Equiv.refl Bool) ε j = true} =
      #{j : Fin m | ε j = true} := by
  subst h
  rfl

private lemma card_words_with_true_count (m r : ℕ) :
    #(univ.filter fun ε : Fin m → Bool ↦ #{j : Fin m | ε j = true} = r) = m.choose r := by
  have heq : #(univ.filter fun ε : Fin m → Bool ↦ #{j : Fin m | ε j = true} = r) =
      #(powersetCard r (univ : Finset (Fin m))) := by
    refine card_bij (fun ε _ ↦ univ.filter fun j : Fin m ↦ ε j = true) ?_ ?_ ?_
    · intro ε hε
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hε).2⟩
    · intro ε₁ _ ε₂ _ h
      ext j
      have hj := Finset.ext_iff.mp h j
      simp only [mem_filter, mem_univ, true_and] at hj
      cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp_all
    · intro s hs
      refine ⟨fun j ↦ decide (j ∈ s), ?_, ?_⟩
      · simp [(mem_powersetCard.mp hs).2]
      · ext j; simp
  rw [heq, card_powersetCard, card_fin]

/-- The cardinality of `ballotWords u d` is `(u + d).choose u`. -/
@[simp, grind =]
theorem card_ballotWords (u d : ℕ) : (ballotWords u d).card = (u + d).choose u :=
  card_words_with_true_count (u + d) u

private lemma binaryWalkPos_finCons {m : ℕ} (x : ℤ) (b : Bool) (η : Fin m → Bool) (k : ℕ) :
    binaryWalkPos x (Fin.cons (α := fun _ ↦ Bool) b η) (k + 1) =
      binaryWalkPos (x + binaryStep b) η k := by
  simp only [binaryWalkPos_def, add_assoc]
  congr 1
  have hsplit : ({j : Fin (m + 1) | j.val < k + 1} : Finset (Fin (m + 1))) =
      insert 0 (({i : Fin m | i.val < k} : Finset (Fin m)).map
        ⟨Fin.succ, Fin.succ_injective m⟩) := by
    ext j; refine Fin.cases (by simp) (fun _ ↦ by simp) j
  rw [hsplit, sum_insert (by simp), Fin.cons_zero, sum_map]
  simp

private lemma card_true_finCons {m : ℕ} (b : Bool) (η : Fin m → Bool) :
    #{j : Fin (m + 1) | Fin.cons (α := fun _ ↦ Bool) b η j = true} =
      (if b then 1 else 0) + #{i : Fin m | η i = true} := by
  have hsplit : ({j : Fin (m + 1) | Fin.cons (α := fun _ ↦ Bool) b η j = true} :
      Finset (Fin (m + 1))) =
      (if b then {0} else ∅) ∪
        (({i : Fin m | η i = true} : Finset (Fin m)).map ⟨Fin.succ, Fin.succ_injective m⟩) := by
    ext j; refine Fin.cases (by cases b <;> simp) (fun _ ↦ by cases b <;> simp) j
  have hdisj : Disjoint (if b then ({0} : Finset (Fin (m + 1))) else ∅)
      (({i : Fin m | η i = true} : Finset (Fin m)).map ⟨Fin.succ, Fin.succ_injective m⟩) := by
    cases b <;> simp
  rw [hsplit, card_union_of_disjoint hdisj, card_map]
  cases b <;> simp

/-- Exact binomial-difference formula for `strictBallotWords`: for `d < u`,
`#(strictBallotWords u d) = (u + d - 1).choose (u - 1) - (u + d - 1).choose u`. -/
theorem card_strictBallotWords_eq_sub {u d : ℕ} (hdu : d < u) :
    (strictBallotWords u d).card = (u + d - 1).choose (u - 1) - (u + d - 1).choose u := by
  set m := u + d - 1
  have hmn : m + 1 = u + d := by omega
  let e : (Fin (m + 1) → Bool) ≃ (Fin (u + d) → Bool) :=
    Equiv.arrowCongr (finCongr hmn) (Equiv.refl Bool)
  have hpos_e (w : Fin (m + 1) → Bool) (k : ℕ) :
      binaryWalkPos 0 (e w) k = binaryWalkPos 0 w k := binaryWalkPos_congr_fin hmn 0 w k
  have htrue_e (w : Fin (m + 1) → Bool) :
      #{j : Fin (u + d) | e w j = true} = #{j : Fin (m + 1) | w j = true} :=
    card_true_congr_fin hmn w
  set AllSuffix : Finset (Fin m → Bool) :=
    univ.filter fun η ↦ #{i : Fin m | η i = true} = u - 1
  set GoodSuffix : Finset (Fin m → Bool) :=
    AllSuffix.filter fun η ↦ ∀ k ≤ m, 0 < binaryWalkPos 1 η k
  set BadSuffix : Finset (Fin m → Bool) :=
    AllSuffix.filter fun η ↦ ¬ ∀ k ≤ m, 0 < binaryWalkPos 1 η k
  have hb0_of_pos (ε : Fin (u + d) → Bool)
      (hpos : ∀ k, 1 ≤ k → k ≤ u + d → 0 < binaryWalkPos 0 ε k) : e.symm ε 0 = true := by
    have h1 : 0 < binaryWalkPos 0 (e.symm ε) 1 := by
      rw [← hpos_e, e.apply_symm_apply]; exact hpos 1 le_rfl (by omega)
    have hs1 := binaryWalkPos_succ_of_lt 0 (e.symm ε) (Nat.zero_lt_succ m)
    rw [binaryWalkPos_zero, zero_add] at hs1
    rw [hs1] at h1
    cases hb : e.symm ε 0
    · simp [hb] at h1
    · rfl
  have hcard_strict : (strictBallotWords u d).card = GoodSuffix.card := by
    refine card_bij (fun ε _ ↦ Fin.tail (e.symm ε)) ?_ ?_ ?_
    · intro ε hε
      rw [mem_strictBallotWords] at hε
      have hb0 := hb0_of_pos ε hε.2
      have hcons : Fin.cons (α := fun _ ↦ Bool) true (Fin.tail (e.symm ε)) = e.symm ε := by
        simpa [hb0] using Fin.cons_self_tail (e.symm ε)
      have hcnt : #{i : Fin m | Fin.tail (e.symm ε) i = true} = u - 1 := by
        have hc := card_true_finCons true (Fin.tail (e.symm ε))
        simp only [ite_true] at hc
        rw [hcons, ← htrue_e, e.apply_symm_apply, hε.1] at hc
        omega
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcnt⟩, fun k hkm ↦ ?_⟩
      have hstep := binaryWalkPos_finCons 0 true (Fin.tail (e.symm ε)) k
      rw [hcons, zero_add, binaryStep_true] at hstep
      rw [← hstep, ← hpos_e, e.apply_symm_apply]
      exact hε.2 (k + 1) (by omega) (by omega)
    · intro ε₁ hε₁ ε₂ hε₂ htail
      rw [mem_strictBallotWords] at hε₁ hε₂
      apply e.symm.injective
      rw [← Fin.cons_self_tail (e.symm ε₁), ← Fin.cons_self_tail (e.symm ε₂),
        hb0_of_pos ε₁ hε₁.2, hb0_of_pos ε₂ hε₂.2, htail]
    · intro η hη
      rcases mem_filter.mp hη with ⟨hηA, hηpos⟩
      have hηcnt : #{i : Fin m | η i = true} = u - 1 := (mem_filter.mp hηA).2
      refine ⟨e (Fin.cons (α := fun _ ↦ Bool) true η), ?_, by simp⟩
      rw [mem_strictBallotWords, htrue_e, card_true_finCons, hηcnt]
      simp only [ite_true]
      refine ⟨by omega, fun k hk1 hkn ↦ ?_⟩
      rw [hpos_e]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [binaryWalkPos_finCons, zero_add, binaryStep_true]
      exact hηpos k' (by omega)
  have hpart : GoodSuffix.card + BadSuffix.card = AllSuffix.card :=
    card_filter_add_card_filter_not (s := AllSuffix) (p := fun η ↦ ∀ k ≤ m, 0 < binaryWalkPos 1 η k)
  have hcard_all : AllSuffix.card = m.choose (u - 1) := card_words_with_true_count m (u - 1)
  have hcard_bad : BadSuffix.card = m.choose u := by
    set Target : Finset (Fin m → Bool) :=
      univ.filter fun ζ ↦ binaryWalkPos (-1) ζ m = (u : ℤ) - d
    have hbij : BadSuffix.card = Target.card := by
      let φ := reflectMaxEndpointEquiv (n := m) (x := -1) (a := 0) (y := -((u : ℤ) - d))
        (by omega) (by omega)
      have hbad_iff (η : Fin m → Bool) :
          η ∈ BadSuffix ↔
            (∃ k ≤ m, 0 ≤ binaryWalkPos (-1) (fun i ↦ !η i) k) ∧
              binaryWalkPos (-1) (fun i ↦ !η i) m = -((u : ℤ) - d) := by
        simp only [BadSuffix, AllSuffix, mem_filter, mem_univ, true_and, not_forall, not_lt,
          binaryWalkPos_neg]
        refine ⟨fun ⟨hcnt, k, hkm, hk0⟩ ↦ ⟨⟨k, hkm, by omega⟩, ?_⟩,
          fun ⟨⟨k, hkm, hk0⟩, hend⟩ ↦ ?_⟩
        · rw [binaryWalkPos_end, hcnt]; omega
        · rw [binaryWalkPos_end] at hend; exact ⟨by omega, k, hkm, by omega⟩
      refine card_bij (fun η hη ↦ (φ ⟨fun i ↦ !η i, (hbad_iff η).mp hη⟩).val) ?_ ?_ ?_
      · intro η hη
        have hp := (φ ⟨fun i ↦ !η i, (hbad_iff η).mp hη⟩).property
        exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
      · intro η₁ hη₁ η₂ hη₂ heq
        have hsub := φ.injective (Subtype.ext heq :
          φ ⟨fun i ↦ !η₁ i, (hbad_iff η₁).mp hη₁⟩ = φ ⟨fun i ↦ !η₂ i, (hbad_iff η₂).mp hη₂⟩)
        ext i; simpa using congrFun (congrArg Subtype.val hsub) i
      · intro ζ hζ
        have hζ' : binaryWalkPos (-1) ζ m = 2 * 0 - -((u : ℤ) - d) := by
          have hm := (mem_filter.mp hζ).2; linarith
        set pre := φ.symm ⟨ζ, hζ'⟩
        have hnot : (fun i ↦ ! !pre.val i) = pre.val := by ext i; simp
        have hbad_pre : (fun i ↦ !pre.val i) ∈ BadSuffix := by
          rw [hbad_iff, hnot]; exact pre.property
        refine ⟨fun i ↦ !pre.val i, hbad_pre, ?_⟩
        have hsub : (⟨fun i ↦ ! !pre.val i, (hbad_iff _).mp hbad_pre⟩ :
            {ε : Fin m → Bool // (∃ k ≤ m, 0 ≤ binaryWalkPos (-1) ε k) ∧
              binaryWalkPos (-1) ε m = -((u : ℤ) - d)}) = pre := Subtype.ext hnot
        exact congrArg Subtype.val ((congrArg φ hsub).trans (φ.apply_symm_apply ⟨ζ, hζ'⟩))
    have htarget_eq :
        Target = univ.filter fun ζ : Fin m → Bool ↦ #{i : Fin m | ζ i = true} = u := by
      ext ζ
      simp only [Target, mem_filter, mem_univ, true_and, binaryWalkPos_end]
      omega
    rw [hbij, htarget_eq, card_words_with_true_count]
  rw [hcard_strict]
  omega

/-- **Bertrand's Ballot Theorem** (multiplicative natural-number form): for `d < u`,
`(u + d) * (strictBallotWords u d).card = (u - d) * (u + d).choose u`. -/
theorem mul_card_strictBallotWords {u d : ℕ} (hdu : d < u) :
    (u + d) * (strictBallotWords u d).card = (u - d) * (u + d).choose u := by
  rw [card_strictBallotWords_eq_sub hdu, Nat.mul_sub]
  set m := u + d - 1
  have hm : m + 1 = u + d := by omega
  have habs1 : (u + d) * m.choose (u - 1) = u * (u + d).choose u := by
    have h := Nat.add_one_mul_choose_eq m (u - 1)
    rw [hm, show u - 1 + 1 = u by omega] at h
    linarith
  have habs2 : (u + d) * m.choose u = d * (u + d).choose u := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [Nat.choose_eq_zero_of_lt (by omega : m < u)]
    · have hsym1 : m.choose u = m.choose (d - 1) := by
        rw [← Nat.choose_symm (by omega : u ≤ m)]; congr 1; omega
      have hsym2 : (u + d).choose d = (u + d).choose u := by
        rw [← Nat.choose_symm (by omega : u ≤ u + d)]; congr 1; omega
      have h := Nat.add_one_mul_choose_eq m (d - 1)
      rw [hm, show d - 1 + 1 = d by omega, hsym2] at h
      rw [hsym1]; linarith
  rw [habs1, habs2, ← Nat.sub_mul]

/-- **Bertrand's Ballot Theorem** (real ratio form): for `d < u`,
`((strictBallotWords u d).card : ℝ) = ((u : ℝ) - d) / (u + d) * ((u + d).choose u : ℝ)`. -/
theorem card_strictBallotWords_cast {u d : ℕ} (hdu : d < u) :
    ((strictBallotWords u d).card : ℝ) =
      ((u : ℝ) - (d : ℝ)) / ((u : ℝ) + (d : ℝ)) * ((u + d).choose u : ℝ) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (mul_card_strictBallotWords hdu)
  push_cast [hdu.le] at hnat
  have hpos : (0 : ℝ) < (u : ℝ) + (d : ℝ) := by
    have hu : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  linarith

end BertrandBallot

/-! ### Universal Otter–Kemperman hitting-time formula -/

section OtterKemperman

private def reverseBinarySteps {n : ℕ} (ε : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ ε i.rev

private lemma reverseBinarySteps_involutive {n : ℕ} (ε : Fin n → Bool) :
    reverseBinarySteps (reverseBinarySteps ε) = ε := by
  ext i; simp [reverseBinarySteps]

private lemma card_true_reverseBinarySteps {n : ℕ} (ε : Fin n → Bool) :
    #{i : Fin n | reverseBinarySteps ε i = true} = #{j : Fin n | ε j = true} := by
  refine card_bij (fun i _ ↦ i.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro j hj
    refine ⟨j.rev, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.rev_rev j⟩
    simpa [reverseBinarySteps] using (mem_filter.mp hj).2

private lemma binaryWalkPos_reverseBinarySteps {n : ℕ} (ε : Fin n → Bool) {k : ℕ} (hk : k ≤ n) :
    binaryWalkPos 0 (reverseBinarySteps ε) k =
      binaryWalkPos 0 ε n - binaryWalkPos 0 ε (n - k) := by
  simp only [binaryWalkPos_def, zero_add]
  have hpart : ∑ j : Fin n with j.val < n, binaryStep (ε j) =
      (∑ j : Fin n with j.val < n - k, binaryStep (ε j)) +
        ∑ j : Fin n with n - k ≤ j.val, binaryStep (ε j) := by
    have huniv : ({j : Fin n | j.val < n} : Finset (Fin n)) = univ := by ext j; simp
    rw [huniv, ← sum_filter_add_sum_filter_not univ (fun j : Fin n ↦ j.val < n - k)]
    congr 2; ext j; simp
  rw [hpart, add_sub_cancel_left]
  refine sum_bij (fun i _ ↦ i.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_ (fun _ _ ↦ rfl)
  · intro i hi
    have hik : i.val < k := (mem_filter.mp hi).2
    simp only [mem_filter, mem_univ, true_and, Fin.val_rev]; omega
  · intro j hj
    have hjnk : n - k ≤ j.val := (mem_filter.mp hj).2
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simp only [mem_filter, mem_univ, true_and, Fin.val_rev]; omega

private lemma hittingAfter_coord_eq_nat_iff {z : ℤ} {n : ℕ} (ω : ℕ → ℤ) :
    Function.hittingAfter ω {z} 0 = (n : WithTop ℕ) ↔
      ω (Fin.last n).val = z ∧ ∀ i : Fin n, ω i.castSucc.val ≠ z := by
  simp only [Fin.val_last, Fin.val_castSucc]
  constructor
  · intro hτ
    have hmem : ω n = z := by
      have hm := Function.hittingAfter_mem_of_ne_top (f := ω) (A := {z}) (t₀ := 0)
        (by simp [hτ])
      rw [hτ] at hm; exact hm
    refine ⟨hmem, fun i hi ↦ ?_⟩
    exact Function.notMem_of_lt_hittingAfter (Nat.zero_le i.val)
      (by rw [hτ]; exact WithTop.coe_lt_coe.mpr i.isLt) hi
  · rintro ⟨hn_eq, havoid⟩
    have hle : Function.hittingAfter ω {z} 0 ≤ (n : WithTop ℕ) :=
      Function.hittingAfter_le_of_mem (Nat.zero_le n) hn_eq
    refine le_antisymm hle ?_
    cases hτ : Function.hittingAfter ω {z} 0 with
    | top => simp
    | coe m =>
      rw [hτ] at hle
      rcases eq_or_lt_of_le (WithTop.coe_le_coe.mp hle) with rfl | hlt
      · exact le_rfl
      · have hm : ω m = z := by
          have hm' := Function.hittingAfter_mem_of_ne_top (f := ω) (A := {z}) (t₀ := 0)
            (by simp [hτ])
          rw [hτ] at hm'; exact hm'
        exact absurd hm (havoid ⟨m, hlt⟩)

/-- **Otter–Kemperman First-Passage Hitting-Time Formula** (`ℝ≥0∞` multiplicative form): for
**every** `p : unitInterval` (including asymmetric walks and deterministic endpoints `p ∈ {0, 1}`),
every initial state `x : ℤ`, and every `a n : ℕ`,
`n * P {Function.hittingAfter ω {x + a} 0 = n} = a * P {ω n = x + a}`. -/
theorem integerWalk_otter_kemperman (p : unitInterval) (x : ℤ) (a n : ℕ) :
    (n : ℝ≥0∞) * markovChainLaw (Measure.dirac x) (integerWalk p)
        {ω | Function.hittingAfter ω {x + (a : ℤ)} 0 = (n : WithTop ℕ)} =
      (a : ℝ≥0∞) * markovChainLaw (Measure.dirac x) (integerWalk p)
        {ω | ω n = x + (a : ℤ)} := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · symm; rw [mul_eq_zero]; right
      rw [Measure.markovChainLaw_setOf_apply_eq_comp,
        Measure.dirac_bind (Kernel.measurable _),
        integerWalk_pow_apply_singleton_eq_zero p 0 x (x + (a : ℤ))]
      rintro ⟨k, hk0, hka⟩
      omega
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.cast_zero, add_zero, zero_mul, mul_eq_zero, Nat.cast_eq_zero, hn.ne', false_or]
    have hsub : {ω : ℕ → ℤ | Function.hittingAfter ω {x} 0 = (n : WithTop ℕ)} ⊆
        {ω | ω 0 ≠ x} := fun ω hω h0 ↦ by
      have hle : Function.hittingAfter ω {x} 0 ≤ (0 : WithTop ℕ) :=
        Function.hittingAfter_le_of_mem (le_rfl : 0 ≤ 0) h0
      rw [hω] at hle
      exact absurd (WithTop.coe_le_coe.mp hle) (not_le.mpr hn)
    refine measure_mono_null hsub ?_
    simpa only [ae_iff, ne_eq] using markovChainLaw_dirac_ae_apply_zero (integerWalk p) x
  have hhit_event : {ω : ℕ → ℤ | Function.hittingAfter ω {x + (a : ℤ)} 0 =
        (n : WithTop ℕ)} =
      {ω | ω (Fin.last n).val = x + (a : ℤ) ∧
        ∀ i : Fin n, ω i.castSucc.val ≠ x + (a : ℤ)} :=
    Set.ext fun ω ↦ hittingAfter_coord_eq_nat_iff ω
  have hend_event : ({ω : ℕ → ℤ | ω n = x + (a : ℤ)}) =
      {ω | ω (Fin.last n).val = x + (a : ℤ)} := rfl
  rw [hhit_event, hend_event,
    markovChainLaw_integerWalk_prefix_event p x n
      (fun w ↦ w (Fin.last n) = x + (a : ℤ) ∧ ∀ i : Fin n, w i.castSucc ≠ x + (a : ℤ)),
    markovChainLaw_integerWalk_prefix_event p x n (fun w ↦ w (Fin.last n) = x + (a : ℤ))]
  set HitWords : Finset (Fin n → Bool) :=
    univ.filter fun ε ↦ binaryWalkPos x ε n = x + (a : ℤ) ∧
      ∀ i : Fin n, binaryWalkPos x ε i.val ≠ x + (a : ℤ)
  set EndWords : Finset (Fin n → Bool) :=
    univ.filter fun ε ↦ binaryWalkPos x ε n = x + (a : ℤ)
  by_cases hex : ∃ u : ℕ, u ≤ n ∧ 2 * (u : ℤ) - (n : ℤ) = (a : ℤ)
  · obtain ⟨u, hun, hua⟩ := hex
    set d := n - u
    have hud : u + d = n := by omega
    have hdu : d < u := by omega
    have hua_sub : u - d = a := by omega
    have hEnd_cnt (ε : Fin n → Bool) :
        binaryWalkPos x ε n = x + (a : ℤ) ↔ #{j : Fin n | ε j = true} = u := by
      rw [binaryWalkPos_end]; omega
    have hw_hit : ∑ ε : Fin n → Bool with
          binaryWalkPos x ε (Fin.last n).val = x + (a : ℤ) ∧
            ∀ i : Fin n, binaryWalkPos x ε i.castSucc.val ≠ x + (a : ℤ),
          ENNReal.ofReal ((p : ℝ) ^ #{j : Fin n | ε j = true} *
            (1 - (p : ℝ)) ^ (n - #{j : Fin n | ε j = true})) =
        HitWords.card • ENNReal.ofReal ((p : ℝ) ^ u * (1 - (p : ℝ)) ^ d) := by
      rw [← sum_const]
      refine sum_congr rfl fun ε hε ↦ ?_
      rw [(hEnd_cnt ε).mp (mem_filter.mp hε).2.1]
    have hw_end : ∑ ε : Fin n → Bool with binaryWalkPos x ε (Fin.last n).val = x + (a : ℤ),
          ENNReal.ofReal ((p : ℝ) ^ #{j : Fin n | ε j = true} *
            (1 - (p : ℝ)) ^ (n - #{j : Fin n | ε j = true})) =
        EndWords.card • ENNReal.ofReal ((p : ℝ) ^ u * (1 - (p : ℝ)) ^ d) := by
      rw [← sum_const]
      refine sum_congr rfl fun ε hε ↦ ?_
      rw [(hEnd_cnt ε).mp (mem_filter.mp hε).2]
    rw [hw_hit, hw_end]
    have hcard_end : EndWords.card = (u + d).choose u := by
      have heq : EndWords = univ.filter fun ε : Fin n → Bool ↦ #{j : Fin n | ε j = true} = u := by
        ext ε; simp [EndWords, hEnd_cnt]
      rw [heq, card_words_with_true_count, hud]
    have hcard_hit : HitWords.card = (strictBallotWords u d).card := by
      let e : (Fin n → Bool) ≃ (Fin (u + d) → Bool) :=
        Equiv.arrowCongr (finCongr hud.symm) (Equiv.refl Bool)
      refine card_bij (fun ε _ ↦ e (reverseBinarySteps ε)) ?_ ?_ ?_
      · intro ε hε
        rcases (mem_filter.mp hε).2 with ⟨hend, havoid⟩
        have hcnt : #{j : Fin n | ε j = true} = u := (hEnd_cnt ε).mp hend
        have hend0 : binaryWalkPos 0 ε n = (a : ℤ) := by
          rw [binaryWalkPos_eq_add_zero] at hend; omega
        rw [mem_strictBallotWords, card_true_congr_fin hud.symm, card_true_reverseBinarySteps, hcnt]
        refine ⟨rfl, fun k hk1 hkn ↦ ?_⟩
        rw [binaryWalkPos_congr_fin hud.symm, binaryWalkPos_reverseBinarySteps ε (hud ▸ hkn), hend0]
        by_contra hge
        obtain ⟨m, hmk, hma⟩ := exists_eq_of_unit_step (f := binaryWalkPos 0 ε)
          (by simp) (by omega : (a : ℤ) ≤ binaryWalkPos 0 ε (n - k))
          (fun j _ ↦ abs_binaryWalkPos_succ_sub_le_one 0 ε j)
        exact havoid ⟨m, by omega⟩ (by rw [binaryWalkPos_eq_add_zero, hma])
      · intro ε₁ _ ε₂ _ h
        have hrev := e.injective h
        rw [← reverseBinarySteps_involutive ε₁, ← reverseBinarySteps_involutive ε₂, hrev]
      · intro ζ hζ
        rw [mem_strictBallotWords] at hζ
        set ε := reverseBinarySteps (e.symm ζ)
        have hrev_eq : e (reverseBinarySteps ε) = ζ := by simp [ε, reverseBinarySteps_involutive]
        refine ⟨ε, mem_filter.mpr ⟨mem_univ _, ?_⟩, hrev_eq⟩
        have hcnt : #{j : Fin n | ε j = true} = u := by
          rw [card_true_reverseBinarySteps]
          have hc := card_true_congr_fin hud.symm (e.symm ζ)
          rw [e.apply_symm_apply] at hc; omega
        have hend : binaryWalkPos x ε n = x + (a : ℤ) := (hEnd_cnt ε).mpr hcnt
        refine ⟨hend, fun i hi ↦ ?_⟩
        have hpos := hζ.2 (n - i.val) (by omega) (by omega)
        rw [← hrev_eq, binaryWalkPos_congr_fin hud.symm,
          binaryWalkPos_reverseBinarySteps ε (by omega), Nat.sub_sub_self i.isLt.le] at hpos
        rw [binaryWalkPos_eq_add_zero] at hi hend
        omega
    rw [hcard_hit, hcard_end, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
    congr 1
    have hballot : n * (strictBallotWords u d).card = a * (u + d).choose u := by
      have hb := mul_card_strictBallotWords hdu
      nlinarith
    exact_mod_cast hballot
  · have hempty1 : ({ε : Fin n → Bool |
        binaryWalkPos x ε (Fin.last n).val = x + (a : ℤ) ∧
          ∀ i : Fin n, binaryWalkPos x ε i.castSucc.val ≠ x + (a : ℤ)} : Finset _) = ∅ := by
      ext ε
      simp only [mem_filter, mem_univ, true_and, Fin.val_last, notMem_empty, iff_false, not_and]
      intro hend _
      rw [binaryWalkPos_end] at hend
      have hle : #{j : Fin n | ε j = true} ≤ n := by
        simpa using card_filter_le (univ : Finset (Fin n)) (fun j : Fin n ↦ ε j = true)
      exact hex ⟨#{j : Fin n | ε j = true}, hle, by omega⟩
    have hempty2 : ({ε : Fin n → Bool |
        binaryWalkPos x ε (Fin.last n).val = x + (a : ℤ)} : Finset _) = ∅ := by
      ext ε
      simp only [mem_filter, mem_univ, true_and, Fin.val_last, notMem_empty, iff_false]
      intro hend
      rw [binaryWalkPos_end] at hend
      have hle : #{j : Fin n | ε j = true} ≤ n := by
        simpa using card_filter_le (univ : Finset (Fin n)) (fun j : Fin n ↦ ε j = true)
      exact hex ⟨#{j : Fin n | ε j = true}, hle, by omega⟩
    rw [hempty1, hempty2]; simp

/-- **Otter–Kemperman First-Passage Hitting-Time Formula** (`Measure.real` multiplicative form). -/
theorem integerWalk_otter_kemperman_real (p : unitInterval) (x : ℤ) (a n : ℕ) :
    (n : ℝ) * (markovChainLaw (Measure.dirac x) (integerWalk p)).real
        {ω | Function.hittingAfter ω {x + (a : ℤ)} 0 = (n : WithTop ℕ)} =
      (a : ℝ) * (markovChainLaw (Measure.dirac x) (integerWalk p)).real
        {ω | ω n = x + (a : ℤ)} := by
  have h := congrArg ENNReal.toReal (integerWalk_otter_kemperman p x a n)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def] using h

/-- **Otter–Kemperman First-Passage Hitting-Time Formula** (`Measure.real` ratio form for
`0 < n`). -/
theorem integerWalk_hittingAfter_eq_div_real (p : unitInterval) (x : ℤ) (a : ℕ) {n : ℕ}
    (hn : 0 < n) :
    (markovChainLaw (Measure.dirac x) (integerWalk p)).real
        {ω | Function.hittingAfter ω {x + (a : ℤ)} 0 = (n : WithTop ℕ)} =
      ((a : ℝ) / (n : ℝ)) * (markovChainLaw (Measure.dirac x) (integerWalk p)).real
        {ω | ω n = x + (a : ℤ)} := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul := integerWalk_otter_kemperman_real p x a n
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  linarith

end OtterKemperman

/-! ### Explicit evaluations and sharpness of symmetry -/

section Examples

/-- Explicit evaluation of Bertrand's ballot theorem at `u = 2, d = 1`: exactly `1` word of
length `3` (`(true, true, false)`) stays strictly positive at every step `1 ≤ k ≤ 3`. -/
theorem card_strictBallotWords_two_one : (strictBallotWords 2 1).card = 1 := by
  have h := mul_card_strictBallotWords (u := 2) (d := 1) (by omega)
  have hc : (2 + 1).choose 2 = 3 := by decide
  omega

/-- Explicit evaluation of the Otter–Kemperman formula at `x = 0, a = 1, n = 3`: for every
`p : unitInterval`, `P_{0, p}(\tau_{\{1\}} = 3) = p^2 (1 - p)`. -/
theorem integerWalk_hittingAfter_one_eq_three (p : unitInterval) :
    markovChainLaw (Measure.dirac 0) (integerWalk p)
        {ω | Function.hittingAfter ω {1} 0 = (3 : WithTop ℕ)} =
      ENNReal.ofReal ((p : ℝ) ^ 2 * (1 - (p : ℝ))) := by
  have hok := integerWalk_otter_kemperman p 0 1 3
  simp only [zero_add, Nat.cast_one, one_mul] at hok
  have hend : markovChainLaw (Measure.dirac 0) (integerWalk p) {ω | ω 3 = 1} =
      (3 : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) ^ 2 * (1 - (p : ℝ))) := by
    rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
    have hsing := integerWalk_pow_apply_singleton p 3 2 0
    have h1 : (0 : ℤ) + 2 * ((2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) = 1 := by norm_num
    have h2 : 3 - 2 = 1 := by omega
    have h3 : (3 : ℕ).choose 2 = 3 := by decide
    rw [h1, h2, h3] at hsing
    rw [hsing, pow_one, mul_assoc, ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [hend] at hok
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp hok

/-- Sharpness of the symmetry hypothesis `(p : ℝ) = 1 / 2` in the joint reflection principle: for
every asymmetric non-degenerate parameter `0 < (p : ℝ)`, `(p : ℝ) < 1`, `(p : ℝ) ≠ 1 / 2`, the
joint reflection equality strictly fails at `n = 2, x = 0, a = 1, y = 0`. -/
theorem integerWalk_max_ge_inter_ne_of_ne_half {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hphalf : (p : ℝ) ≠ 1 / 2) :
    markovChainLaw (Measure.dirac 0) (integerWalk p)
        ({ω | ∃ k ≤ 2, 1 ≤ ω k} ∩ {ω | ω 2 = 0}) ≠
      markovChainLaw (Measure.dirac 0) (integerWalk p) {ω | ω 2 = 2 * 1 - 0} := by
  classical
  have hrhs : markovChainLaw (Measure.dirac 0) (integerWalk p) {ω | ω 2 = 2 * 1 - 0} =
      ENNReal.ofReal ((p : ℝ) ^ 2) := by
    rw [show (2 : ℤ) * 1 - 0 = 2 by norm_num, Measure.markovChainLaw_setOf_apply_eq_comp,
      Measure.dirac_bind (Kernel.measurable _)]
    have hsing := integerWalk_pow_apply_singleton p 2 2 0
    rw [show (0 : ℤ) + 2 * ((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = 2 by norm_num] at hsing
    simpa using hsing
  have hlhs : markovChainLaw (Measure.dirac 0) (integerWalk p)
      ({ω | ∃ k ≤ 2, 1 ≤ ω k} ∩ {ω | ω 2 = 0}) =
      ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ))) := by
    have hset : ({ω : ℕ → ℤ | ∃ k ≤ 2, 1 ≤ ω k} ∩ {ω | ω 2 = 0}) =
        {ω | (∃ i : Fin 3, 1 ≤ ω i.val) ∧ ω (Fin.last 2).val = 0} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.val_last]
      exact and_congr ⟨fun ⟨k, hk, hak⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, hak⟩,
        fun ⟨i, hai⟩ ↦ ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hai⟩⟩ Iff.rfl
    rw [hset, markovChainLaw_integerWalk_prefix_event p 0 2
      (fun w ↦ (∃ i : Fin 3, 1 ≤ w i) ∧ w (Fin.last 2) = 0)]
    let w₀ : Fin 2 → Bool := fun j ↦ j.val = 0
    have hfilt : ({ε : Fin 2 → Bool |
        (∃ i : Fin 3, 1 ≤ binaryWalkPos 0 ε i.val) ∧ binaryWalkPos 0 ε (Fin.last 2).val = 0} :
        Finset (Fin 2 → Bool)) = {w₀} := by
      ext ε
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.val_last]
      constructor
      · rintro ⟨⟨i, hi⟩, hend⟩
        have hend' := hend
        rw [binaryWalkPos_end] at hend'
        have hb0 : ε 0 = true := by
          by_contra hf0
          have hf0' : ε 0 = false := Bool.eq_false_iff.mpr hf0
          fin_cases i
          · simp at hi
          · have h1 := binaryWalkPos_succ_of_lt 0 ε (by omega : 0 < 2)
            simp [hf0'] at h1; linarith
          · change 1 ≤ binaryWalkPos 0 ε 2 at hi; linarith
        have hb1 : ε 1 = false := by
          by_contra ht1
          simp only [Bool.not_eq_false] at ht1
          have hc : #{j : Fin 2 | ε j = true} = 2 := by
            have hall : ({j : Fin 2 | ε j = true} : Finset (Fin 2)) = univ := by
              ext j; fin_cases j <;> simp [hb0, ht1]
            rw [hall, card_fin]
          omega
        ext j; fin_cases j <;> simp [w₀, hb0, hb1]
      · rintro rfl
        refine ⟨⟨1, ?_⟩, ?_⟩
        · change 1 ≤ binaryWalkPos 0 w₀ 1
          rw [binaryWalkPos_succ_of_lt 0 w₀ (by omega : 0 < 2), binaryWalkPos_zero, zero_add]
          simp [w₀]
        · have hc : #{j : Fin 2 | w₀ j = true} = 1 := by decide
          rw [binaryWalkPos_end, hc]; norm_num
    rw [hfilt, sum_singleton]
    have hc : #{j : Fin 2 | w₀ j = true} = 1 := by decide
    rw [hc]; simp
  rw [hlhs, hrhs]
  intro heq
  have hreal : (p : ℝ) * (1 - (p : ℝ)) = (p : ℝ) ^ 2 := by
    have ht := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_ofReal (mul_nonneg hp0.le (by linarith)),
      ENNReal.toReal_ofReal (sq_nonneg _)] at ht
  rcases mul_eq_zero.mp (by linarith : (p : ℝ) * (1 - 2 * (p : ℝ)) = 0) with hpz | hph
  · linarith
  · exact hphalf (by linarith)

end Examples

end TauCeti.Probability
