module

public import PaperLib.SetTheory.Cardinal.NullAdditivity
public import PaperLib.SetTheory.Cardinal.SlalomLocalization
import PaperLib.MeasureTheory.Constructions.BinaryExpansion
import TauCeti.Topology.Instances.CantorSpace
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Nat.Pairing
import Mathlib.Basic.Countable.Defs
import Mathlib.Logic.Encodable.Basic

/-!
# Bartoszyński's Localization Theorem

This file proves Bartoszyński's Localization Theorem under standard Lean axioms: for every
growth function `h : ℕ → ℕ` tending to `∞`, the additivity of the Lebesgue null ideal
`Cardinal.addLebesgueNull` coincides with the slalom localization cardinal
`PaperLib.Cardinal.localizationNumber h`.

## Main results

- `PaperLib.Cardinal.localizationNumber_le_addLebesgueNull`:
  `localizationNumber (fun n ↦ 2 ^ n) ≤ addLebesgueNull`.
- `PaperLib.Cardinal.addLebesgueNull_le_localizationNumber`:
  `addLebesgueNull ≤ localizationNumber (fun n ↦ (n + 1) ^ 2 * 2 ^ (n + 2))`.
- `PaperLib.Cardinal.addLebesgueNull_eq_localizationNumber`:
  for any `h : ℕ → ℕ` with `Filter.Tendsto h .atTop .atTop`,
  `addLebesgueNull = localizationNumber h`.
- `PaperLib.Cardinal.addLebesgueNull_eq_localizationNumber_succ`:
  `addLebesgueNull = localizationNumber (fun n ↦ n + 1)`.

## References

- Tomek Bartoszyński, *Additivity of measure implies additivity of category*, Trans. Amer. Math.
  Soc. **281** (1984), no. 1, 209--213.
- Tomek Bartoszyński and Haim Judah, *Set Theory: On the Structure of the Real Line*, A K Peters,
  1995, Theorem 2.3.9.
* Rafał Filipów, Adam Kwela, *Spaces not distinguishing ideal pointwise and $\sigma$-uniform
  convergence*, arXiv:2308.09557 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory PiNat Set _root_.Cardinal
open scoped ENNReal Topology

namespace PaperLib.Cardinal

/-! ### Open-set decomposition into minimal prefix-free cylinders -/

private lemma exists_wordCylinder_subset_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U)
    {x : ℕ → Bool} (hx : x ∈ U) :
    ∃ w : List Bool, x ∈ wordCylinder w ∧ wordCylinder w ⊆ U := by
  obtain ⟨I, u, hIu, hsub⟩ := isOpen_pi_iff.mp hU x hx
  let N : ℕ := I.sup (· + 1)
  refine ⟨List.ofFn (fun i : Fin N ↦ x i.val), ?_, ?_⟩
  · rw [mem_wordCylinder_iff]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp
  · intro y hy
    apply hsub
    intro a ha
    have haN : a < N := Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) ha)
    have hya : y a = x a := by
      have h := (mem_wordCylinder_iff.mp hy) a (by simpa using haN)
      simpa using h
    rw [hya]
    exact (hIu a ha).2

private def minWords (U : Set (ℕ → Bool)) : Set (List Bool) :=
  {w | wordCylinder w ⊆ U ∧ ∀ v : List Bool, v <+: w → v ≠ w → ¬ wordCylinder v ⊆ U}

private lemma pairwiseDisjoint_minWords (U : Set (ℕ → Bool)) :
    (minWords U).Pairwise (fun v w ↦ Disjoint (wordCylinder v) (wordCylinder w)) := by
  intro v hv w hw hne
  rw [disjoint_wordCylinder_iff]
  rintro (hvw | hwv)
  · exact hw.2 v hvw hne hv.1
  · exact hv.2 w hwv hne.symm hw.1

private lemma exists_minWord_mem_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U)
    {x : ℕ → Bool} (hx : x ∈ U) :
    ∃ w ∈ minWords U, x ∈ wordCylinder w := by
  classical
  have hex : ∃ n : ℕ, wordCylinder (List.ofFn fun i : Fin n ↦ x i.val) ⊆ U := by
    obtain ⟨w, hxw, hwU⟩ := exists_wordCylinder_subset_of_isOpen hU hx
    refine ⟨w.length, ?_⟩
    have hEq : List.ofFn (fun i : Fin w.length ↦ x i.val) = w := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.getElem_ofFn]
      exact (mem_wordCylinder_iff.mp hxw) i (by simpa using hi)
    rwa [hEq]
  let n : ℕ := Nat.find hex
  let w : List Bool := List.ofFn (fun i : Fin n ↦ x i.val)
  have hwU : wordCylinder w ⊆ U := Nat.find_spec hex
  have hxw : x ∈ wordCylinder w := by
    rw [mem_wordCylinder_iff]
    intro i hi
    simp only [w, List.length_ofFn] at hi
    simp [w]
  refine ⟨w, ⟨hwU, ?_⟩, hxw⟩
  intro v hvw hne hvU
  have hlen_lt : v.length < n := by
    have hle : v.length ≤ w.length := hvw.length_le
    have hne_len : v.length ≠ w.length := fun heq ↦ hne (hvw.eq_of_length heq)
    have hlt : v.length < w.length := lt_of_le_of_ne hle hne_len
    simpa [w] using hlt
  have hxv : x ∈ wordCylinder v := hvw.wordCylinder_subset hxw
  have hvEq : List.ofFn (fun i : Fin v.length ↦ x i.val) = v := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.getElem_ofFn]
    exact (mem_wordCylinder_iff.mp hxv) i (by simpa using hi)
  exact Nat.find_min hex hlen_lt (by rwa [hvEq])

private lemma isOpen_eq_iUnion_minWords {U : Set (ℕ → Bool)} (hU : IsOpen U) :
    U = ⋃ w : minWords U, wordCylinder w.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨w, hw, hxw⟩ := exists_minWord_mem_of_isOpen hU hx
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, hxw⟩
  · intro hx
    obtain ⟨⟨w, hw⟩, hxw⟩ := mem_iUnion.mp hx
    exact hw.1 hxw

private lemma cantorUniformMeasure_isOpen_eq_tsum_minWords {U : Set (ℕ → Bool)} (hU : IsOpen U) :
    cantorUniformMeasure U = ∑' w : minWords U, cantorUniformMeasure (wordCylinder w.val) := by
  conv_lhs => rw [isOpen_eq_iUnion_minWords hU]
  refine measure_iUnion ?_ (fun w ↦ measurableSet_wordCylinder w.val)
  intro w₁ w₂ hne
  exact pairwiseDisjoint_minWords U w₁.property w₂.property (fun h ↦ hne (Subtype.ext h))

/-! ### Direction 1: `localizationNumber (fun n ↦ 2 ^ n) ≤ addLebesgueNull` -/

private lemma tsum_half_pow : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j = 2 := by
  rw [ENNReal.tsum_geometric]
  have h : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (by simp)]
    rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
  rw [h, inv_inv]

private lemma tsum_half_pow_shift (k : ℕ) :
    ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + k) = (2⁻¹ : ℝ≥0∞) ^ k * 2 := by
  simp_rw [pow_add, ENNReal.tsum_mul_right, tsum_half_pow]
  rw [mul_comm]

private noncomputable def tailSum (f : ℕ → ℝ≥0∞) (m : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, if m ≤ k then f k else 0

private lemma tailSum_zero (f : ℕ → ℝ≥0∞) : tailSum f 0 = ∑' k : ℕ, f k := by
  simp [tailSum]

private lemma tailSum_anti (f : ℕ → ℝ≥0∞) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    tailSum f m₂ ≤ tailSum f m₁ := by
  refine tsum_le_tsum (fun k ↦ ?_)
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (le_trans h h1)).elim
  · exact zero_le
  · exact le_rfl

private lemma sum_Ico_le_tailSum (f : ℕ → ℝ≥0∞) (a b : ℕ) :
    ∑ k ∈ Finset.Ico a b, f k ≤ tailSum f a := by
  have hEq : ∑ k ∈ Finset.Ico a b, f k =
      ∑ k ∈ Finset.Ico a b, if a ≤ k then f k else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [(Finset.mem_Ico.mp hk).1]
  rw [hEq]
  exact sum_le_tsum (Finset.Ico a b)

private lemma tsum_split_range (f : ℕ → ℝ≥0∞) (m : ℕ) :
    ∑' k : ℕ, f k = (∑ k ∈ Finset.range m, f k) + tailSum f m := by
  have hpt : f = fun k ↦ (if k < m then f k else 0) + (if m ≤ k then f k else 0) := by
    funext k
    by_cases h : k < m
    · have h' : ¬ m ≤ k := not_le.mpr h
      simp [h, h']
    · have h' : m ≤ k := not_lt.mp h
      simp [h, h']
  conv_lhs => rw [hpt]
  rw [tsum_add]
  congr 1
  rw [tsum_eq_sum (s := Finset.range m)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [Finset.mem_range.mp hk]
  · intro k hk
    have hnot : ¬ k < m := by simpa [Finset.mem_range] using hk
    simp [hnot]

private lemma exists_tail_tsum_le {f : ℕ → ℝ≥0∞} (hfin : ∑' k : ℕ, f k ≠ ⊤) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ m : ℕ, tailSum f m ≤ ε := by
  set S : ℝ≥0∞ := ∑' k : ℕ, f k
  by_cases hS : S ≤ ε
  · refine ⟨0, ?_⟩
    simpa [tailSum_zero, S] using hS
  · have hεS : ε < S := lt_of_not_ge hS
    have hS0 : S ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hεS)
    have hsub : S - ε < S := ENNReal.sub_lt_self hfin hS0 hε
    have htend := ENNReal.tendsto_nat_tsum f
    have hev : ∀ᶠ m in atTop, S - ε < ∑ k ∈ Finset.range m, f k :=
      htend.eventually (Ioi_mem_nhds hsub)
    obtain ⟨m, hm⟩ := hev.exists
    refine ⟨m, ?_⟩
    have hPfin : (∑ k ∈ Finset.range m, f k) ≠ ⊤ := by
      have hle : ∑ k ∈ Finset.range m, f k ≤ S := sum_le_tsum (Finset.range m)
      exact ne_top_of_le_ne_top hfin hle
    have hSle : S ≤ (∑ k ∈ Finset.range m, f k) + ε := tsub_le_iff_right.mp hm.le
    rw [show S = (∑ k ∈ Finset.range m, f k) + tailSum f m from tsum_split_range f m] at hSle
    exact (ENNReal.add_le_add_iff_left hPfin).mp hSle

private lemma exists_finset_word_seq_of_null {A : Set (ℕ → Bool)}
    (hA : cantorUniformMeasure A = 0) :
    ∃ G : ℕ → Finset (List Bool),
      (∀ n : ℕ, cantorUniformMeasure (⋃ w ∈ G n, wordCylinder w) ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n + 2)) ∧
      (∀ x ∈ A, ∀ N : ℕ, ∃ n ≥ N, x ∈ ⋃ w ∈ G n, wordCylinder w) := by
  classical
  have hU_exists : ∀ j : ℕ,
      ∃ U : Set (ℕ → Bool), A ⊆ U ∧ IsOpen U ∧
        cantorUniformMeasure U < (2⁻¹ : ℝ≥0∞) ^ (j + 3) := by
    intro j
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (j + 3) :=
      ENNReal.pow_pos (by simp) _
    obtain ⟨U, hAU, hUopen, hUlt⟩ :=
      Set.exists_isOpen_lt_of_lt A ((2⁻¹ : ℝ≥0∞) ^ (j + 3)) (by rwa [hA])
    exact ⟨U, hAU, hUopen, hUlt⟩
  choose U hAU hUopen hUlt using hU_exists
  let evalOpt : Option (List Bool) → Set (ℕ → Bool)
    | none => ∅
    | some w => wordCylinder w
  let fPair : ℕ × List Bool → Option (List Bool) :=
    fun p ↦ if p.2 ∈ minWords (U p.1) then some p.2 else none
  let D : ℕ → Option (List Bool) :=
    fun k ↦ if h : ∃ p : ℕ × List Bool, Encodable.encode p = k then
      fPair (Classical.choose h) else none
  let term : ℕ → ℝ≥0∞ := fun k ↦ cantorUniformMeasure (evalOpt (D k))
  have hD_enc : ∀ p : ℕ × List Bool, D (Encodable.encode p) = fPair p := by
    intro p
    have hex : ∃ q : ℕ × List Bool, Encodable.encode q = Encodable.encode p := ⟨p, rfl⟩
    have hch : Classical.choose hex = p := Encodable.encode_injective (Classical.choose_spec hex)
    simp only [D, hex, ↓reduceDIte, hch]
  have hterm_sum_le : ∑' k : ℕ, term k ≤ (2⁻¹ : ℝ≥0∞) ^ 2 := by
    have hsupp : Function.support term ⊆ Set.range (Encodable.encode (α := ℕ × List Bool)) := by
      intro k hk
      by_contra hnot
      apply hk
      have hno : ¬ ∃ p : ℕ × List Bool, Encodable.encode p = k := hnot
      simp only [term, D, hno, ↓reduceDIte, evalOpt, measure_empty]
    have h1 : ∑' k : ℕ, term k =
        ∑' p : ℕ × List Bool, cantorUniformMeasure (evalOpt (fPair (p.1, p.2))) := by
      rw [← (Encodable.encode_injective (α := ℕ × List Bool)).tsum_eq hsupp]
      refine tsum_congr fun p ↦ ?_
      simp only [term, hD_enc]
    rw [h1, tsum_prod (f := fun j w ↦ cantorUniformMeasure (evalOpt (fPair (j, w))))]
    have hinner : ∀ j : ℕ,
        (∑' w : List Bool, cantorUniformMeasure (evalOpt (fPair (j, w)))) =
          cantorUniformMeasure (U j) := by
      intro j
      rw [cantorUniformMeasure_isOpen_eq_tsum_minWords (hUopen j),
        tsum_subtype (minWords (U j)) (fun w ↦ cantorUniformMeasure (wordCylinder w))]
      refine tsum_congr fun w ↦ ?_
      by_cases hw : w ∈ minWords (U j)
      · simp [fPair, evalOpt, hw]
      · simp [fPair, evalOpt, hw]
    simp_rw [hinner]
    calc
      ∑' j : ℕ, cantorUniformMeasure (U j)
          ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 3) := tsum_le_tsum fun j ↦ (hUlt j).le
      _ = (2⁻¹ : ℝ≥0∞) ^ 3 * 2 := tsum_half_pow_shift 3
      _ = (2⁻¹ : ℝ≥0∞) ^ 2 := by
          rw [pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have hterm_fin : ∑' k : ℕ, term k ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hterm_sum_le
  have htail_ex : ∀ n : ℕ, ∃ m : ℕ,
      tailSum term m ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n + 2) := by
    intro n
    exact exists_tail_tsum_le hterm_fin (ENNReal.pow_ne_zero (by simp) _)
  choose mTail hmTail using htail_ex
  let M : ℕ → ℕ := Nat.rec 0 (fun n prev ↦ max (prev + 1) (mTail (n + 1)))
  have hM_strict : StrictMono M :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_tail : ∀ n : ℕ, tailSum term (M n) ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n + 2) := by
    intro n
    cases n with
    | zero =>
      simpa [M, tailSum_zero] using hterm_sum_le
    | succ n =>
      exact le_trans (tailSum_anti term (le_max_right _ _)) (hmTail (n + 1))
  let G : ℕ → Finset (List Bool) :=
    fun n ↦ (Finset.Ico (M n) (M (n + 1))).biUnion (fun k ↦ (D k).toFinset)
  refine ⟨G, ?_, ?_⟩
  · intro n
    have hsub : (⋃ w ∈ G n, wordCylinder w) ⊆
        ⋃ k ∈ Finset.Ico (M n) (M (n + 1)), evalOpt (D k) := by
      intro x hx
      simp only [mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨w, hwG, hxw⟩ := hx
      rw [Finset.mem_biUnion] at hwG
      obtain ⟨k, hk, hwk⟩ := hwG
      refine ⟨k, hk, ?_⟩
      cases hDk : D k with
      | none => simp [hDk] at hwk
      | some w' =>
        simp only [hDk, Option.toFinset_some, Finset.mem_singleton] at hwk
        subst hwk
        exact hxw
    calc
      cantorUniformMeasure (⋃ w ∈ G n, wordCylinder w)
          ≤ cantorUniformMeasure (⋃ k ∈ Finset.Ico (M n) (M (n + 1)), evalOpt (D k)) :=
            measure_mono hsub
      _ ≤ ∑ k ∈ Finset.Ico (M n) (M (n + 1)), term k :=
            measure_biUnion_finset_le _ _
      _ ≤ tailSum term (M n) := sum_Ico_le_tailSum term (M n) (M (n + 1))
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n + 2) := hM_tail n
  · intro x hxA N
    have hw_ex : ∀ j : ℕ, ∃ w ∈ minWords (U j), x ∈ wordCylinder w :=
      fun j ↦ exists_minWord_mem_of_isOpen (hUopen j) (hAU j hxA)
    choose w hw_min hxw using hw_ex
    let enc : ℕ → ℕ := fun j ↦ Encodable.encode (j, w j)
    have henc_inj : Function.Injective enc := by
      intro j₁ j₂ h
      have hp := Encodable.encode_injective h
      exact congrArg Prod.fst hp
    have hinf : (Set.range enc).Infinite := Set.infinite_range_of_injective henc_inj
    have hnot_sub : ¬ Set.range enc ⊆ {k : ℕ | k < M N} := by
      intro hsub
      exact hinf ((Set.finite_lt_nat (M N)).subset hsub)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨k, ⟨j, rfl⟩, hk_ge⟩ := hnot_sub
    have hkMN : M N ≤ enc j := not_lt.mp hk_ge
    have hex_gt : ∃ m : ℕ, enc j < M (m + 1) :=
      ⟨enc j, lt_of_le_of_lt (hM_strict.id_le (enc j)) (hM_strict (Nat.lt_succ_self _))⟩
    let n : ℕ := Nat.find hex_gt
    have hn_lt : enc j < M (n + 1) := Nat.find_spec hex_gt
    have hn_le : M n ≤ enc j := by
      cases hn : n with
      | zero => exact Nat.zero_le _
      | succ n' =>
        have hmin := Nat.find_min hex_gt (by omega : n' < n)
        simpa [hn] using not_lt.mp hmin
    have hNn : N ≤ n := by
      have hlt : M N < M (n + 1) := lt_of_le_of_lt hkMN hn_lt
      exact Nat.lt_succ_iff.mp (hM_strict.lt_iff_lt.mp hlt)
    refine ⟨n, hNn, ?_⟩
    simp only [mem_iUnion, exists_prop]
    refine ⟨w j, ?_, hxw j⟩
    rw [Finset.mem_biUnion]
    refine ⟨enc j, Finset.mem_Ico.mpr ⟨hn_le, hn_lt⟩, ?_⟩
    have hD : D (enc j) = some (w j) := by
      rw [show enc j = Encodable.encode (j, w j) from rfl, hD_enc]
      simp [fPair, hw_min j]
    simp [hD]

/-- Bartoszyński's Localization Theorem (first inequality): the localization number for `2 ^ n`
is at most the additivity of the Lebesgue null ideal. -/
theorem localizationNumber_le_addLebesgueNull :
    localizationNumber (fun n : ℕ ↦ 2 ^ n) ≤ addLebesgueNull := by
  classical
  by_contra hlt
  have hlt' : addLebesgueNull < localizationNumber (fun n : ℕ ↦ 2 ^ n) := lt_of_not_ge hlt
  have hlt_addNull : (addLebesgueNull : WithTop Cardinal.{0}) < addNull cantorUniformMeasure := by
    rw [lt_addNull_iff]
    intro 𝒜 hnull hcard
    have hcard_lt : #𝒜 < localizationNumber (fun n : ℕ ↦ 2 ^ n) :=
      lt_of_le_of_lt hcard hlt'
    have hG_ex : ∀ A : 𝒜, ∃ G : ℕ → Finset (List Bool),
        (∀ n : ℕ, cantorUniformMeasure (⋃ w ∈ G n, wordCylinder w) ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n + 2)) ∧
        (∀ x ∈ A.val, ∀ N : ℕ, ∃ n ≥ N, x ∈ ⋃ w ∈ G n, wordCylinder w) :=
      fun A ↦ exists_finset_word_seq_of_null (hnull A.val A.property)
    choose G hG_meas hG_inf using hG_ex
    let 𝒢 : Set (ℕ → Finset (List Bool)) := Set.range G
    have h𝒢_card : #𝒢 < Cardinal.lift.{0} (localizationNumber (fun n : ℕ ↦ 2 ^ n)) := by
      calc
        #𝒢 ≤ #𝒜 := mk_range_le
        _ < localizationNumber (fun n : ℕ ↦ 2 ^ n) := hcard_lt
        _ = Cardinal.lift.{0} (localizationNumber (fun n : ℕ ↦ 2 ^ n)) := by simp
    have hloc := isSlalomLocalized_of_countable h𝒢_card
    rw [SetTheory.isSlalomLocalized_iff] at hloc
    obtain ⟨S, hS_slalom, hS_loc⟩ := hloc
    rw [SetTheory.isSlalom_iff] at hS_slalom
    rw [SetTheory.isLocalizedBy_iff] at hS_loc
    let S' : ℕ → Finset (Finset (List Bool)) := fun n ↦
      (S n).filter fun F ↦
        cantorUniformMeasure (⋃ w ∈ F, wordCylinder w) ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n + 2)
    let H : ℕ → Set (ℕ → Bool) := fun n ↦ ⋃ F ∈ S' n, ⋃ w ∈ F, wordCylinder w
    let E : Set (ℕ → Bool) := ⋂ N : ℕ, ⋃ n ≥ N, H n
    have hH_meas : ∀ n : ℕ, cantorUniformMeasure (H n) ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 2) := by
      intro n
      have hcard_le : (S' n).card ≤ 2 ^ n :=
        le_trans (Finset.card_filter_le _ _) (hS_slalom n)
      calc
        cantorUniformMeasure (H n)
            ≤ ∑ F ∈ S' n, cantorUniformMeasure (⋃ w ∈ F, wordCylinder w) :=
              measure_biUnion_finset_le _ _
        _ ≤ ∑ _F ∈ S' n, (2⁻¹ : ℝ≥0∞) ^ (2 * n + 2) := by
              refine Finset.sum_le_sum fun F hF ↦ (Finset.mem_filter.mp hF).2
        _ = ((S' n).card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (2 * n + 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ n : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (2 * n + 2) := by
              gcongr
        _ = (2⁻¹ : ℝ≥0∞) ^ (n + 2) := by
              push_cast
              rw [show 2 * n + 2 = n + (n + 2) by omega, pow_add, ← mul_assoc, ← mul_pow,
                ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]
    have hE_null : cantorUniformMeasure E = 0 := by
      have hE_le : ∀ N : ℕ, cantorUniformMeasure E ≤ (2⁻¹ : ℝ≥0∞) ^ (N + 1) := by
        intro N
        have hsub : E ⊆ ⋃ k : ℕ, H (N + k) := by
          intro x hx
          have hxN := mem_iInter.mp hx N
          simp only [mem_iUnion, exists_prop] at hxN ⊢
          obtain ⟨n, hn, hxn⟩ := hxN
          refine ⟨n - N, ?_⟩
          rwa [Nat.add_sub_of_le hn]
        calc
          cantorUniformMeasure E
              ≤ cantorUniformMeasure (⋃ k : ℕ, H (N + k)) := measure_mono hsub
          _ ≤ ∑' k : ℕ, cantorUniformMeasure (H (N + k)) := measure_iUnion_le _
          _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (N + k + 2) :=
                tsum_le_tsum fun k ↦ hH_meas (N + k)
          _ = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + (N + 2)) := by
                refine tsum_congr fun k ↦ ?_
                congr 1; omega
          _ = (2⁻¹ : ℝ≥0∞) ^ (N + 2) * 2 := tsum_half_pow_shift (N + 2)
          _ = (2⁻¹ : ℝ≥0∞) ^ (N + 1) := by
                rw [pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
      have htend : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (N + 1)) atTop (𝓝 0) := by
        have hlt1 : (2⁻¹ : ℝ≥0∞) < 1 := by
          rw [ENNReal.inv_lt_one]
          norm_num
        exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1).comp
          (tendsto_add_atTop_nat 1)
      exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hE_le)) zero_le
    have hsubE : ⋃₀ 𝒜 ⊆ E := by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      have hev := hS_loc (G ⟨A, hA⟩) ⟨⟨A, hA⟩, rfl⟩
      rw [eventually_atTop] at hev
      obtain ⟨N₀, hN₀⟩ := hev
      rw [mem_iInter]
      intro N
      obtain ⟨n, hn, hxn⟩ := hG_inf ⟨A, hA⟩ x hxA (max N N₀)
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hnN₀ : N₀ ≤ n := le_trans (le_max_right _ _) hn
      simp only [mem_iUnion, exists_prop]
      refine ⟨n, hnN, ?_⟩
      simp only [H, mem_iUnion, exists_prop]
      refine ⟨G ⟨A, hA⟩ n, Finset.mem_filter.mpr ⟨hN₀ n hnN₀, hG_meas ⟨A, hA⟩ n⟩, ?_⟩
      simpa using hxn
    exact measure_mono_null hsubE hE_null
  rw [addNull_cantorUniformMeasure_eq_addLebesgueNull] at hlt_addNull
  exact lt_irrefl _ hlt_addNull

/-! ### Direction 2: `addLebesgueNull ≤ localizationNumber (fun n ↦ (n + 1) ^ 2 * 2 ^ (n + 2))` -/

private def block (n m : ℕ) : Finset ℕ :=
  (Finset.range (n + 2)).image (fun i ↦ Nat.pair (Nat.pair n m) i)

private lemma block_card (n m : ℕ) : (block n m).card = n + 2 := by
  unfold block
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range (n + 2)
  · intro i₁ i₂ h
    have hu := congrArg (fun k ↦ (Nat.unpair k).2) h
    simpa [Nat.unpair_pair] using hu

private lemma disjoint_block {n₁ m₁ n₂ m₂ : ℕ} (h : (n₁, m₁) ≠ (n₂, m₂)) :
    Disjoint (block n₁ m₁) (block n₂ m₂) := by
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  simp only [block, Finset.mem_image] at hb₁ hb₂
  obtain ⟨i₁, _, rfl⟩ := hb₁
  obtain ⟨i₂, _, hEq⟩ := hb₂
  have hu₁ := congrArg (fun k ↦ (Nat.unpair k).1) hEq
  simp only [Nat.unpair_pair] at hu₁
  have hu₂ := congrArg Nat.unpair hu₁
  simp only [Nat.unpair_pair] at hu₂
  exact h hu₂.symm

private def event (n m : ℕ) : Set (ℕ → Bool) :=
  {x | ∀ b ∈ block n m, x b = false}

private lemma event_eq_pi (n m : ℕ) :
    event n m = (block n m : Set ℕ).pi (fun _ ↦ ({false} : Set Bool)) := by
  ext x
  simp [event, Set.mem_pi]

private lemma isClosed_event (n m : ℕ) : IsClosed (event n m) := by
  have h : event n m = ⋂ b ∈ block n m, (fun x : ℕ → Bool ↦ x b) ⁻¹' {false} := by
    ext x; simp [event]
  rw [h]
  exact isClosed_biInter fun b _ ↦ isClosed_singleton.preimage (continuous_apply b)

private lemma cantorUniformMeasure_event (n m : ℕ) :
    cantorUniformMeasure (event n m) = (2⁻¹ : ℝ≥0∞) ^ (n + 2) := by
  rw [cantorUniformMeasure_def, event_eq_pi, Measure.infinitePi_pi]
  · simp [block_card]
  · intro b _
    exact measurableSet_singleton false

private def coordCyl (U : Finset ℕ) (σ : U → Bool) : Set (ℕ → Bool) :=
  (U : Set ℕ).pi (fun b ↦ if h : b ∈ U then {σ ⟨b, h⟩} else Set.univ)

private lemma mem_coordCyl_iff {U : Finset ℕ} {σ : U → Bool} {x : ℕ → Bool} :
    x ∈ coordCyl U σ ↔ ∀ b : U, x b.val = σ b := by
  simp only [coordCyl, Set.mem_pi, Finset.mem_coe]
  constructor
  · intro h b
    have hb := h b.val b.property
    simpa [b.property] using hb
  · intro h b hb
    simpa [hb] using h ⟨b, hb⟩

private lemma measurableSet_coordCyl (U : Finset ℕ) (σ : U → Bool) :
    MeasurableSet (coordCyl U σ) := by
  refine MeasurableSet.pi (Finset.countable_toSet U) fun b _ ↦ ?_
  by_cases hb : b ∈ U
  · simp [hb]
  · simp [hb]

private lemma cantorUniformMeasure_coordCyl (U : Finset ℕ) (σ : U → Bool) :
    cantorUniformMeasure (coordCyl U σ) = (2⁻¹ : ℝ≥0∞) ^ U.card := by
  rw [cantorUniformMeasure_def, coordCyl, Measure.infinitePi_pi]
  · have hprod : ∀ b ∈ U,
        uniformBoolPMF.toMeasure (if h : b ∈ U then {σ ⟨b, h⟩} else Set.univ) = 2⁻¹ := by
      intro b hb
      simp [hb]
    rw [Finset.prod_congr rfl hprod, Finset.prod_const]
  · intro b hb
    simp [hb]

private lemma pairwiseDisjoint_coordCyl (U : Finset ℕ) :
    (Set.univ : Set (U → Bool)).PairwiseDisjoint (coordCyl U) := by
  intro σ₁ _ σ₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext b
  rw [← mem_coordCyl_iff.mp hx₁ b, mem_coordCyl_iff.mp hx₂ b]

private lemma cantorUniformMeasure_iInter_compl_event (n : ℕ) (T : Finset ℕ) :
    cantorUniformMeasure (⋂ m ∈ T, (event n m)ᶜ) =
      (1 - (2⁻¹ : ℝ≥0∞) ^ (n + 2)) ^ T.card := by
  classical
  let U : Finset ℕ := T.biUnion (block n)
  have hdisj : (T : Set ℕ).PairwiseDisjoint (block n) := by
    intro m₁ _ m₂ _ hne
    exact disjoint_block (by simp [hne])
  have hU_card : U.card = T.card * (n + 2) := by
    rw [Finset.card_biUnion hdisj]
    simp [block_card]
  let Good : (U → Bool) → Prop :=
    fun σ ↦ ∀ m : T, ∃ b : block n m.val, σ ⟨b.val, Finset.mem_biUnion.mpr ⟨m.val, m.property,
        b.property⟩⟩ = true
  let goodSet : Finset (U → Bool) := Finset.univ.filter Good
  have hEq : (⋂ m ∈ T, (event n m)ᶜ) = ⋃ σ ∈ goodSet, coordCyl U σ := by
    ext x
    constructor
    · intro hx
      let σ : U → Bool := fun b ↦ x b.val
      refine mem_iUnion₂.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro m
        have hxm : x ∉ event n m.val := mem_iInter₂.mp hx m.val m.property
        simp only [event, mem_ofPred_eq, not_forall] at hxm
        obtain ⟨b, hb, hxb⟩ := hxm
        refine ⟨⟨b, hb⟩, ?_⟩
        cases hval : x b with
        | false => exact (hxb hval).elim
        | true => exact hval
      · rw [mem_coordCyl_iff]
        intro b
        rfl
    · intro hx
      obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
      have hgood : Good σ := (Finset.mem_filter.mp hσ).2
      rw [mem_iInter₂]
      intro m hm hxm
      obtain ⟨b, hb⟩ := hgood ⟨m, hm⟩
      have hxb := mem_coordCyl_iff.mp hxσ ⟨b.val, Finset.mem_biUnion.mpr ⟨m, hm, b.property⟩⟩
      have hfalse := hxm b.val b.property
      rw [hxb, hb] at hfalse
      exact Bool.noConfusion hfalse
  rw [hEq, measure_biUnion_finset]
  · have hsum : ∑ σ ∈ goodSet, cantorUniformMeasure (coordCyl U σ) =
        (goodSet.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ U.card := by
      simp_rw [cantorUniformMeasure_coordCyl]
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have howner : ∀ u : U, ∃ m : T, u.val ∈ block n m.val := by
      intro u
      obtain ⟨m, hm, hbu⟩ := Finset.mem_biUnion.mp u.property
      exact ⟨⟨m, hm⟩, hbu⟩
    choose owner howner_mem using howner
    have howner_eq : ∀ (m : T) (b : block n m.val),
        owner ⟨b.val, Finset.mem_biUnion.mpr ⟨m.val, m.property, b.property⟩⟩ = m := by
      intro m b
      set u : U := ⟨b.val, Finset.mem_biUnion.mpr ⟨m.val, m.property, b.property⟩⟩
      by_contra hne
      have hne' : (owner u).val ≠ m.val := fun h ↦ hne (Subtype.ext h)
      have hd := Finset.disjoint_left.mp
        (disjoint_block (by simp [hne'] : (n, (owner u).val) ≠ (n, m.val)))
      exact hd (howner_mem u) b.property
    let e : {σ : U → Bool // Good σ} ≃
        ((m : T) → {τ : block n m.val → Bool // ∃ b, τ b = true}) :=
      { toFun := fun ⟨σ, hσ⟩ m ↦
          ⟨fun b ↦ σ ⟨b.val, Finset.mem_biUnion.mpr ⟨m.val, m.property, b.property⟩⟩, hσ m⟩
        invFun := fun f ↦
          ⟨fun u ↦ (f (owner u)).val ⟨u.val, howner_mem u⟩, by
            intro m
            obtain ⟨b, hb⟩ := (f m).property
            refine ⟨b, ?_⟩
            dsimp only
            have ho := howner_eq m b
            set u : U := ⟨b.val, Finset.mem_biUnion.mpr ⟨m.val, m.property, b.property⟩⟩
            have hmem : ∀ (m' : T) (hm' : u.val ∈ block n m'.val) (heq : m' = m),
                (f m').val ⟨u.val, hm'⟩ = (f m).val b := by
              rintro m' hm' rfl
              rfl
            rw [hmem (owner u) (howner_mem u) ho]
            exact hb⟩
        left_inv := fun ⟨σ, hσ⟩ ↦ by
          apply Subtype.ext
          funext u
          rfl
        right_inv := fun f ↦ by
          funext m
          apply Subtype.ext
          funext b
          dsimp only
          have ho := howner_eq m b
          set u : U := ⟨b.val, Finset.mem_biUnion.mpr ⟨m.val, m.property, b.property⟩⟩
          have hmem : ∀ (m' : T) (hm' : u.val ∈ block n m'.val) (heq : m' = m),
              (f m').val ⟨u.val, hm'⟩ = (f m).val b := by
            rintro m' hm' rfl
            rfl
          exact hmem (owner u) (howner_mem u) ho }
    have hgood_card : goodSet.card = (2 ^ (n + 2) - 1) ^ T.card := by
      have h1 : goodSet.card = Fintype.card {σ : U → Bool // Good σ} := by
        rw [Fintype.card_subtype]
      rw [h1, Fintype.card_congr e, Fintype.card_pi]
      have hfactor : ∀ m : T,
          Fintype.card {τ : block n m.val → Bool // ∃ b, τ b = true} = 2 ^ (n + 2) - 1 := by
        intro m
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter (fun τ : block n m.val → Bool ↦ ∃ b, τ b = true)) =
            Finset.univ.erase (fun _ : block n m.val ↦ false) := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro ⟨b, hb⟩ heq
            have h := congrFun heq b
            rw [hb] at h
            exact Bool.noConfusion h
          · intro hne
            by_contra hall
            push Not at hall
            apply hne
            funext b
            cases hval : τ b with
            | false => rfl
            | true => exact (hall b hval).elim
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        simp [block_card]
      simp_rw [hfactor]
      simp
    rw [hgood_card, hU_card, mul_comm T.card, pow_mul, Nat.cast_pow, ← mul_pow]
    congr 1
    have hpow_ge : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    have hsub_cast : ((2 ^ (n + 2) - 1 : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (n + 2) - 1 := by
      refine ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top ?_
      have hadd : (2 ^ (n + 2) - 1) + 1 = 2 ^ (n + 2) := Nat.sub_add_cancel hpow_ge
      exact_mod_cast hadd
    rw [hsub_cast, ENNReal.sub_mul (fun _ _ ↦ by simp)]
    rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]
  · intro σ₁ _ σ₂ _ hne
    exact pairwiseDisjoint_coordCyl U (Set.mem_univ σ₁) (Set.mem_univ σ₂) hne
  · intro σ _
    exact measurableSet_coordCyl U σ

private lemma card_le_of_measure_inter_event_eq_zero {A : Set (ℕ → Bool)} {n : ℕ}
    (hA : ((n + 1 : ℝ≥0∞)⁻¹) ≤ cantorUniformMeasure A) {T : Finset ℕ}
    (hT : ∀ m ∈ T, cantorUniformMeasure (A ∩ event n m) = 0) :
    T.card ≤ (n + 1) * 2 ^ (n + 2) := by
  have hsub : A ⊆ (⋂ m ∈ T, (event n m)ᶜ) ∪ ⋃ m ∈ T, (A ∩ event n m) := by
    intro x hx
    by_cases h : x ∈ ⋂ m ∈ T, (event n m)ᶜ
    · exact Or.inl h
    · right
      simp only [mem_iInter, mem_compl_iff, not_forall, not_not] at h
      obtain ⟨m, hm, hxm⟩ := h
      exact mem_iUnion₂.mpr ⟨m, hm, hx, hxm⟩
  have hmeas_le : cantorUniformMeasure A ≤ (1 - (2⁻¹ : ℝ≥0∞) ^ (n + 2)) ^ T.card := by
    calc
      cantorUniformMeasure A
          ≤ cantorUniformMeasure ((⋂ m ∈ T, (event n m)ᶜ) ∪ ⋃ m ∈ T, (A ∩ event n m)) :=
            measure_mono hsub
      _ ≤ cantorUniformMeasure (⋂ m ∈ T, (event n m)ᶜ) +
            cantorUniformMeasure (⋃ m ∈ T, (A ∩ event n m)) := measure_union_le _ _
      _ ≤ (1 - (2⁻¹ : ℝ≥0∞) ^ (n + 2)) ^ T.card +
            ∑ m ∈ T, cantorUniformMeasure (A ∩ event n m) := by
            rw [cantorUniformMeasure_iInter_compl_event]
            gcongr
            exact measure_biUnion_finset_le _ _
      _ = (1 - (2⁻¹ : ℝ≥0∞) ^ (n + 2)) ^ T.card := by
            simp [Finset.sum_eq_zero hT]
  have hle_enn : ((n + 1 : ℝ≥0∞)⁻¹) ≤ (1 - (2⁻¹ : ℝ≥0∞) ^ (n + 2)) ^ T.card :=
    le_trans hA hmeas_le
  have hrhs_ne_top : (1 - (2⁻¹ : ℝ≥0∞) ^ (n + 2)) ^ T.card ≠ ⊤ :=
    ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have hle_real := ENNReal.toReal_mono hrhs_ne_top hle_enn
  set p : ℝ := (2⁻¹ : ℝ) ^ (n + 2)
  have hp_pos : 0 < p := by positivity
  have hp_le1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlhs_toReal : (((n + 1 : ℝ≥0∞)⁻¹)).toReal = ((n + 1 : ℝ)⁻¹) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
  have hrhs_toReal : ((1 - (2⁻¹ : ℝ≥0∞) ^ (n + 2)) ^ T.card).toReal = (1 - p) ^ T.card := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le _ ENNReal.one_ne_top]
    · simp [p]
    · exact pow_le_one₀ zero_le (by
        rw [ENNReal.inv_le_one]
        norm_num)
  rw [hlhs_toReal, hrhs_toReal] at hle_real
  have hbern : (1 - p) ^ T.card * (1 + (T.card : ℝ) * p) ≤ 1 := by
    have h1 : 1 + (T.card : ℝ) * p ≤ (1 + p) ^ T.card :=
      one_add_mul_le_pow (by linarith) T.card
    have h2 : 0 ≤ (1 - p) ^ T.card := pow_nonneg (by linarith) T.card
    have h3 : (1 - p) * (1 + p) ≤ 1 := by nlinarith
    have h4 : 0 ≤ (1 - p) * (1 + p) := mul_nonneg (by linarith) (by linarith)
    calc
      (1 - p) ^ T.card * (1 + (T.card : ℝ) * p)
          ≤ (1 - p) ^ T.card * (1 + p) ^ T.card := mul_le_mul_of_nonneg_left h1 h2
      _ = ((1 - p) * (1 + p)) ^ T.card := (mul_pow _ _ _).symm
      _ ≤ 1 ^ T.card := pow_le_pow_left₀ h4 h3 T.card
      _ = 1 := one_pow _
  have hpos_factor : 0 ≤ 1 + (T.card : ℝ) * p := by positivity
  have hbound1 : ((n + 1 : ℝ)⁻¹) * (1 + (T.card : ℝ) * p) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hle_real hpos_factor) hbern
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hbound2 : 1 + (T.card : ℝ) * p ≤ (n + 1 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hbound1 hn1_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn1_pos.ne', one_mul, mul_one] at h
    exact h
  have hbound3 : (T.card : ℝ) * p ≤ (n + 1 : ℝ) := by linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
  have hbound4 : (T.card : ℝ) ≤ (n + 1 : ℝ) * (2 : ℝ) ^ (n + 2) := by
    have h := mul_le_mul_of_nonneg_right hbound3 hpow_pos.le
    have hp_mul : p * (2 : ℝ) ^ (n + 2) = 1 := by
      simp only [p, ← mul_pow]
      norm_num
    rw [mul_assoc, hp_mul, mul_one] at h
    exact h
  exact_mod_cast hbound4

private def enumWord (i : ℕ) : List Bool :=
  (Encodable.decode (α := List Bool) i).getD []

private lemma enumWord_encode (w : List Bool) : enumWord (Encodable.encode w) = w := by
  simp [enumWord, Encodable.encodek]

private def badSet (A : Set (ℕ → Bool)) (n : ℕ) : Set ℕ :=
  {m : ℕ | cantorUniformMeasure (A ∩ event n m) = 0}

private lemma finite_badSet_of_le_measure {A : Set (ℕ → Bool)} {n : ℕ}
    (hA : ((n + 1 : ℝ≥0∞)⁻¹) ≤ cantorUniformMeasure A) :
    (badSet A n).Finite := by
  by_contra hinf
  obtain ⟨T, hTsub, hTcard⟩ :=
    Set.Infinite.exists_subset_card_eq hinf ((n + 1) * 2 ^ (n + 2) + 1)
  have hle := card_le_of_measure_inter_event_eq_zero hA (fun _ hm ↦ hTsub hm)
  omega

private lemma card_badSet_le {A : Set (ℕ → Bool)} {n : ℕ}
    (hA : ((n + 1 : ℝ≥0∞)⁻¹) ≤ cantorUniformMeasure A) (hfin : (badSet A n).Finite) :
    hfin.toFinset.card ≤ (n + 1) * 2 ^ (n + 2) :=
  card_le_of_measure_inter_event_eq_zero hA (fun _ hm ↦ (Set.Finite.mem_toFinset hfin).mp hm)

private lemma exists_wordCylinder_refine {F : Set (ℕ → Bool)} {v : List Bool} {n m : ℕ}
    (hpos : 0 < cantorUniformMeasure (F ∩ wordCylinder v ∩ event n m)) :
    ∃ v' : List Bool, wordCylinder v' ⊆ wordCylinder v ∩ event n m ∧
      0 < cantorUniformMeasure (F ∩ wordCylinder v') := by
  classical
  let M : ℕ := max v.length ((block n m).sup (· + 1))
  let goodWords : Finset (Fin M → Bool) :=
    Finset.univ.filter fun σ ↦ wordCylinder (List.ofFn σ) ⊆ wordCylinder v ∩ event n m
  have hcover : wordCylinder v ∩ event n m ⊆ ⋃ σ ∈ goodWords, wordCylinder (List.ofFn σ) := by
    intro x ⟨hxv, hxe⟩
    let σ : Fin M → Bool := fun i ↦ x i.val
    refine mem_iUnion₂.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro y hy
      constructor
      · rw [mem_wordCylinder_iff]
        intro i hi
        have hiM : i < M := lt_of_lt_of_le hi (le_max_left _ _)
        have hyi := (mem_wordCylinder_iff.mp hy) i (by simpa using hiM)
        simp only [List.getElem_ofFn, σ] at hyi
        rw [hyi]
        exact (mem_wordCylinder_iff.mp hxv) i hi
      · intro b hb
        have hbM : b < M :=
          lt_of_lt_of_le (Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) hb)) (le_max_right _ _)
        have hyb := (mem_wordCylinder_iff.mp hy) b (by simpa using hbM)
        simp only [List.getElem_ofFn, σ] at hyb
        rw [hyb]
        exact hxe b hb
    · rw [mem_wordCylinder_iff]
      intro i hi
      simp only [List.length_ofFn] at hi
      simp [σ]
  have hsub : F ∩ wordCylinder v ∩ event n m ⊆
      ⋃ σ ∈ goodWords, (F ∩ wordCylinder (List.ofFn σ)) := by
    intro x ⟨⟨hxF, hxv⟩, hxe⟩
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp (hcover ⟨hxv, hxe⟩)
    exact mem_iUnion₂.mpr ⟨σ, hσ, hxF, hxσ⟩
  have hsum_pos :
      0 < ∑ σ ∈ goodWords, cantorUniformMeasure (F ∩ wordCylinder (List.ofFn σ)) :=
    lt_of_lt_of_le hpos (le_trans (measure_mono hsub) (measure_biUnion_finset_le _ _))
  by_contra hall
  push Not at hall
  have hzero : ∑ σ ∈ goodWords, cantorUniformMeasure (F ∩ wordCylinder (List.ofFn σ)) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    exact le_antisymm (hall (List.ofFn σ) (Finset.mem_filter.mp hσ).2) zero_le
  exact (ne_of_gt hsum_pos) hzero

private lemma exists_nat_inv_le_of_pos {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ K : ℕ, ((K + 1 : ℝ≥0∞)⁻¹) ≤ a := by
  by_cases htop : a = ⊤
  · exact ⟨0, by simp [htop]⟩
  · have hpos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' htop
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hpos
    refine ⟨K, ?_⟩
    rw [← ENNReal.ofReal_toReal htop]
    have hK' : ((K + 1 : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / ((K : ℝ) + 1)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg K) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [hK']
    exact ENNReal.ofReal_le_ofReal hK.le

private def nullEvent (f : ℕ → ℕ) : Set (ℕ → Bool) :=
  ⋂ k : ℕ, ⋃ n ≥ k, event n (f n)

private lemma cantorUniformMeasure_nullEvent (f : ℕ → ℕ) :
    cantorUniformMeasure (nullEvent f) = 0 := by
  have hle : ∀ k : ℕ, cantorUniformMeasure (nullEvent f) ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
    intro k
    have hsub : nullEvent f ⊆ ⋃ j : ℕ, event (k + j) (f (k + j)) := by
      intro x hx
      have hxk := mem_iInter.mp hx k
      simp only [mem_iUnion, exists_prop] at hxk ⊢
      obtain ⟨n, hn, hxn⟩ := hxk
      refine ⟨n - k, ?_⟩
      rwa [Nat.add_sub_of_le hn]
    calc
      cantorUniformMeasure (nullEvent f)
          ≤ cantorUniformMeasure (⋃ j : ℕ, event (k + j) (f (k + j))) := measure_mono hsub
      _ ≤ ∑' j : ℕ, cantorUniformMeasure (event (k + j) (f (k + j))) := measure_iUnion_le _
      _ = ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + (k + 2)) := by
            refine tsum_congr fun j ↦ ?_
            rw [cantorUniformMeasure_event]
            congr 1; omega
      _ = (2⁻¹ : ℝ≥0∞) ^ (k + 2) * 2 := tsum_half_pow_shift (k + 2)
      _ = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
            rw [pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have htend : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) atTop (𝓝 0) := by
    have hlt1 : (2⁻¹ : ℝ≥0∞) < 1 := by
      rw [ENNReal.inv_lt_one]
      norm_num
    exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1).comp (tendsto_add_atTop_nat 1)
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) zero_le

/-- Bartoszyński's Localization Theorem (second inequality): the additivity of the Lebesgue null
ideal is at most the localization number for `(n + 1) ^ 2 * 2 ^ (n + 2)`. -/
theorem addLebesgueNull_le_localizationNumber :
    addLebesgueNull ≤ localizationNumber (fun n : ℕ ↦ (n + 1) ^ 2 * 2 ^ (n + 2)) := by
  classical
  set h : ℕ → ℕ := fun n ↦ (n + 1) ^ 2 * 2 ^ (n + 2)
  by_contra hlt
  have hlt' : localizationNumber h < addLebesgueNull := lt_of_not_ge hlt
  obtain ⟨ℱ, hℱ_not, hℱ_card⟩ := exists_not_isSlalomLocalized_card_eq_localizationNumber h
  have hlt_addNull : (#ℱ : WithTop Cardinal.{0}) < addNull cantorUniformMeasure := by
    rw [addNull_cantorUniformMeasure_eq_addLebesgueNull, hℱ_card]
    exact WithTop.coe_lt_coe.mpr hlt'
  let 𝒜 : Set (Set (ℕ → Bool)) := nullEvent '' ℱ
  have h𝒜_null : ∀ A ∈ 𝒜, cantorUniformMeasure A = 0 := by
    rintro _ ⟨f, _, rfl⟩
    exact cantorUniformMeasure_nullEvent f
  have h𝒜_card : #𝒜 ≤ #ℱ := mk_image_le
  have hUnion_null : cantorUniformMeasure (⋃₀ 𝒜) = 0 :=
    (lt_addNull_iff.mp hlt_addNull) 𝒜 h𝒜_null h𝒜_card
  have hhalf_pos : (0 : ℝ≥0∞) < 2⁻¹ := by simp
  obtain ⟨U, hU_sup, hU_open, hU_lt⟩ :=
    Set.exists_isOpen_lt_of_lt (⋃₀ 𝒜) (2⁻¹ : ℝ≥0∞) (by rwa [hUnion_null])
  let F : Set (ℕ → Bool) := Uᶜ
  have hF_closed : IsClosed F := hU_open.isClosed_compl
  have hF_pos : 0 < cantorUniformMeasure F := by
    have hU_ne_top : cantorUniformMeasure U ≠ ⊤ := ne_top_of_lt hU_lt
    rw [measure_compl hU_open.measurableSet hU_ne_top, measure_univ]
    have hlt1 : cantorUniformMeasure U < 1 := lt_trans hU_lt (by
      rw [ENNReal.inv_lt_one]
      norm_num)
    exact tsub_pos_of_lt hlt1
  have hF_disj : ∀ f ∈ ℱ, F ∩ nullEvent f = ∅ := by
    intro f hf
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxF, hxn⟩
    have hxU : x ∈ U := hU_sup (mem_sUnion.mpr ⟨nullEvent f, ⟨f, hf, rfl⟩, hxn⟩)
    exact hxF hxU
  let A : ℕ → Set (ℕ → Bool) := fun i ↦ F ∩ wordCylinder (enumWord i)
  let S : ℕ → Finset ℕ := fun n ↦
    ((Finset.range (n + 1)).filter fun i ↦
      ((n + 1 : ℝ≥0∞)⁻¹) ≤ cantorUniformMeasure (A i)).biUnion
        fun i ↦ if hfin : (badSet (A i) n).Finite then hfin.toFinset else ∅
  have hS_slalom : SetTheory.IsSlalom h S := by
    rw [SetTheory.isSlalom_iff]
    intro n
    set I : Finset ℕ :=
      (Finset.range (n + 1)).filter fun i ↦ ((n + 1 : ℝ≥0∞)⁻¹) ≤ cantorUniformMeasure (A i)
    calc
      (S n).card
          ≤ ∑ i ∈ I, (if hfin : (badSet (A i) n).Finite then hfin.toFinset else ∅).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I, ((n + 1) * 2 ^ (n + 2)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hAi : ((n + 1 : ℝ≥0∞)⁻¹) ≤ cantorUniformMeasure (A i) :=
              (Finset.mem_filter.mp hi).2
            have hfin := finite_badSet_of_le_measure hAi
            simp only [hfin, ↓reduceDIte]
            exact card_badSet_le hAi hfin
      _ = I.card * ((n + 1) * 2 ^ (n + 2)) := by simp
      _ ≤ (n + 1) * ((n + 1) * 2 ^ (n + 2)) := by
            gcongr
            exact le_trans (Finset.card_filter_le _ _) (by simp)
      _ = h n := by
            simp only [h, sq, mul_assoc]
  have hS_loc : SetTheory.IsLocalizedBy ℱ S := by
    rw [SetTheory.isLocalizedBy_iff]
    intro f hf
    by_contra hnot
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    have hstep : ∀ (v : List Bool) (hv : 0 < cantorUniformMeasure (F ∩ wordCylinder v)) (L : ℕ),
        ∃ p : List Bool × ℕ, L ≤ p.2 ∧
          wordCylinder p.1 ⊆ wordCylinder v ∩ event p.2 (f p.2) ∧
          0 < cantorUniformMeasure (F ∩ wordCylinder p.1) := by
      intro v hv L
      let i : ℕ := Encodable.encode v
      have hi_eq : A i = F ∩ wordCylinder v := by simp [A, i, enumWord_encode]
      obtain ⟨K, hK⟩ := exists_nat_inv_le_of_pos hv
      obtain ⟨n', hn'_ge, hfn'_not⟩ := hnot (max L (max i K))
      have hn'L : L ≤ n' := le_trans (le_max_left _ _) hn'_ge
      have hn'i : i ≤ n' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn'_ge
      have hn'K : K ≤ n' := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn'_ge
      have hAi : ((n' + 1 : ℝ≥0∞)⁻¹) ≤ cantorUniformMeasure (A i) := by
        rw [hi_eq]
        refine le_trans ?_ hK
        rw [ENNReal.inv_le_inv]
        exact_mod_cast Nat.add_le_add_right hn'K 1
      have hfin := finite_badSet_of_le_measure hAi
      have hfn'_not_bad : f n' ∉ badSet (A i) n' := by
        intro hbad
        apply hfn'_not
        rw [Finset.mem_biUnion]
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn'i), hAi⟩, ?_⟩
        simp only [hfin, ↓reduceDIte, Set.Finite.mem_toFinset]
        exact hbad
      have hpos_inter : 0 < cantorUniformMeasure (F ∩ wordCylinder v ∩ event n' (f n')) := by
        rw [← hi_eq]
        exact pos_iff_ne_zero.mpr hfn'_not_bad
      obtain ⟨v', hv'_sub, hv'_pos⟩ := exists_wordCylinder_refine hpos_inter
      exact ⟨(v', n'), hn'L, hv'_sub, hv'_pos⟩
    let State := {p : List Bool × ℕ // 0 < cantorUniformMeasure (F ∩ wordCylinder p.1)}
    let nextState : State → State := fun s ↦
      let h := hstep s.val.1 s.property (s.val.2 + 1)
      ⟨Classical.choose h, (Classical.choose_spec h).2.2⟩
    let seq : ℕ → State := Nat.rec ⟨([], 0), by simpa [wordCylinder_nil] using hF_pos⟩
      (fun _ s ↦ nextState s)
    let C : ℕ → Set (ℕ → Bool) := fun j ↦ F ∩ wordCylinder (seq j).val.1
    have hstep_n : ∀ j : ℕ, (seq j).val.2 + 1 ≤ (seq (j + 1)).val.2 := fun j ↦
      (Classical.choose_spec (hstep (seq j).val.1 (seq j).property ((seq j).val.2 + 1))).1
    have hstep_sub : ∀ j : ℕ,
        wordCylinder (seq (j + 1)).val.1 ⊆
          wordCylinder (seq j).val.1 ∩ event (seq (j + 1)).val.2 (f (seq (j + 1)).val.2) :=
      fun j ↦ (Classical.choose_spec (hstep (seq j).val.1 (seq j).property ((seq j).val.2 + 1))).2.1
    have hC_anti : ∀ j : ℕ, C (j + 1) ⊆ C j := by
      intro j x ⟨hxF, hxw⟩
      exact ⟨hxF, (hstep_sub j hxw).1⟩
    have hC_nonempty : ∀ j : ℕ, (C j).Nonempty := by
      intro j
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hpos := (seq j).property
      change 0 < cantorUniformMeasure (C j) at hpos
      rw [hempty, measure_empty] at hpos
      exact lt_irrefl _ hpos
    have hC_closed : ∀ j : ℕ, IsClosed (C j) := fun j ↦
      hF_closed.inter (isClosed_wordCylinder (seq j).val.1)
    have hInter_ne : (⋂ j : ℕ, C j).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        C hC_anti hC_nonempty (hC_closed 0).isCompact hC_closed
    obtain ⟨x, hx⟩ := hInter_ne
    have hxF : x ∈ F := (mem_iInter.mp hx 0).1
    have hnj_ge : ∀ j : ℕ, j ≤ (seq j).val.2 := by
      intro j
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => exact le_trans (Nat.add_le_add_right ih 1) (hstep_n j)
    have hxNull : x ∈ nullEvent f := by
      rw [nullEvent, mem_iInter]
      intro k
      simp only [mem_iUnion, exists_prop]
      refine ⟨(seq (k + 1)).val.2, le_trans (Nat.le_succ k) (hnj_ge (k + 1)), ?_⟩
      exact (hstep_sub k (mem_iInter.mp hx (k + 1)).2).2
    have hempty := hF_disj f hf
    have hmem : x ∈ F ∩ nullEvent f := ⟨hxF, hxNull⟩
    rw [hempty] at hmem
    exact hmem
  exact hℱ_not (SetTheory.isSlalomLocalized_iff.mpr ⟨S, hS_slalom, hS_loc⟩)

/-! ### Bartoszyński's Localization Theorem -/

/-- **Bartoszyński's Localization Theorem**: for every growth function `h : ℕ → ℕ` tending to
infinity, the additivity of the Lebesgue null ideal equals the slalom localization cardinal
`PaperLib.Cardinal.localizationNumber h`. Proved unconditionally under standard Lean axioms. -/
theorem addLebesgueNull_eq_localizationNumber {h : ℕ → ℕ} (hh : Filter.Tendsto h .atTop .atTop) :
    addLebesgueNull = localizationNumber h := by
  have h1 : Tendsto (fun n : ℕ ↦ 2 ^ n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) tendsto_id
  have h2 : Tendsto (fun n : ℕ ↦ (n + 1) ^ 2 * 2 ^ (n + 2)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by
      have hpos : 0 < (n + 1) * 2 ^ (n + 2) := by positivity
      calc
        n ≤ n + 1 := Nat.le_succ n
        _ = (n + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (n + 1) * ((n + 1) * 2 ^ (n + 2)) := Nat.mul_le_mul_left _ hpos
        _ = (n + 1) ^ 2 * 2 ^ (n + 2) := by ring) tendsto_id
  apply le_antisymm
  · calc
      addLebesgueNull
          ≤ localizationNumber (fun n : ℕ ↦ (n + 1) ^ 2 * 2 ^ (n + 2)) :=
            addLebesgueNull_le_localizationNumber
      _ = localizationNumber h := localizationNumber_eq_of_tendsto_atTop h2 hh
  · calc
      localizationNumber h
          = localizationNumber (fun n : ℕ ↦ 2 ^ n) :=
            localizationNumber_eq_of_tendsto_atTop hh h1
      _ ≤ addLebesgueNull := localizationNumber_le_addLebesgueNull

/-- Bartoszyński's Localization Theorem specialized to the canonical growth rate `n ↦ n + 1`. -/
theorem addLebesgueNull_eq_localizationNumber_succ :
    addLebesgueNull = localizationNumber (fun n : ℕ ↦ n + 1) :=
  addLebesgueNull_eq_localizationNumber (tendsto_add_atTop_nat 1)

end PaperLib.Cardinal

end
