module

public import PaperLib.Probability.CoveringHittingTimes.WalkCover
public import Mathlib.NumberTheory.Harmonic.Defs

import PaperLib.Probability.CoveringHittingTimes.TailBounds

/-!
# Matthews' Upper and Lower Cover-Time Bounds

For a homogeneous discrete-time Markov kernel `κ : Kernel S S` on a measurable state space `S` with
measurable singletons, symmetrizing prefix-covering stopping times over all `m!` permutations of an
`m`-element target set and pairing last-hit indicators across transpositions reduces expected subset
and global covering times to harmonic-number multiples of extremal pairwise hitting times.

We establish `ℝ≥0∞` reciprocal-sum identities for `harmonic m` and `harmonic m - 1`, Matthews'
refined and worst-case upper bounds (`meanCoverAfter_finset_le_avg_add_sSup_mul_harmonic_sub_one`,
`meanCoverAfter_le_avg_add_sSup_mul_harmonic_sub_one`, `meanCoverAfter_le_sSup_insert_mul_harmonic`,
`meanCoverAfter_le_sSup_mul_harmonic_pred`), Matthews' off-diagonal lower bound
(`sInf_mul_harmonic_pred_le_meanCoverAfter`), the subset lower bound on worst-case global cover
time (`sInf_mul_harmonic_pred_le_iSup_meanCoverTime`), exact subset and global formulas under
constant off-diagonal hitting times, finiteness of global cover time for finite irreducible Markov
chains, and a `[Nontrivial S]` sharpness witness.

## Main declarations

- `ProbabilityTheory.Kernel.ennreal_harmonic_eq_sum`,
  `ProbabilityTheory.Kernel.ennreal_harmonic_sub_one_eq_sum`: `ℝ≥0∞` reciprocal-sum formulas for
  `harmonic m` and `harmonic m - 1`.
- `ProbabilityTheory.Kernel.meanCoverAfter_finset_le_avg_add_sSup_mul_harmonic_sub_one`,
  `ProbabilityTheory.Kernel.meanCoverAfter_le_avg_add_sSup_mul_harmonic_sub_one`,
  `ProbabilityTheory.Kernel.meanCoverAfter_le_sSup_insert_mul_harmonic`,
  `ProbabilityTheory.Kernel.meanCoverAfter_le_sSup_mul_harmonic_pred`,
  `ProbabilityTheory.Kernel.sInf_mul_harmonic_pred_le_meanCoverAfter`: Matthews' upper and lower
  cover-time bounds.
- `ProbabilityTheory.Kernel.sInf_mul_harmonic_pred_le_iSup_meanCoverTime`,
  `ProbabilityTheory.Kernel.meanCoverAfter_eq_mul_harmonic_pred_of_const`,
  `ProbabilityTheory.Kernel.meanCoverTime_eq_mul_harmonic_pred_of_const`,
  `ProbabilityTheory.Kernel.iSup_meanCoverTime_lt_top_of_isIrreducible`,
  `ProbabilityTheory.Kernel.meanCoverTime_ne_top_of_isIrreducible`,
  `ProbabilityTheory.Kernel.exists_meanCoverAfter_pair_eq_one`: global subset lower bound,
  constant-hitting exact formulas, finite irreducible cover-time finiteness, and `[Nontrivial S]`
  sharpness witness.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

/-! ### Harmonic numbers in `ℝ≥0∞` -/

section Harmonic

private lemma harmonic_mono : Monotone harmonic :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)

/-- In `ℝ≥0∞`, the `m`-th harmonic number `ENNReal.ofReal (harmonic m : ℝ)` equals the reciprocal
sum `∑ i ∈ Finset.range m, ((i + 1 : ℝ≥0∞))⁻¹`. -/
theorem ennreal_harmonic_eq_sum (m : ℕ) :
    ENNReal.ofReal (harmonic m : ℝ) = ∑ i ∈ Finset.range m, ((i + 1 : ℝ≥0∞))⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnonneg : (0 : ℝ) ≤ (harmonic m : ℝ) := by
      exact_mod_cast harmonic_zero ▸ harmonic_mono (Nat.zero_le m)
    rw [harmonic_succ, Rat.cast_add, ENNReal.ofReal_add hnonneg (by positivity), ih,
      Finset.sum_range_succ]
    congr 1
    rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- For `1 ≤ m`, `ENNReal.ofReal ((harmonic m : ℝ) - 1)` equals the tail reciprocal sum
`∑ i ∈ Finset.Ico 1 m, ((i + 1 : ℝ≥0∞))⁻¹`. -/
theorem ennreal_harmonic_sub_one_eq_sum {m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal ((harmonic m : ℝ) - 1) = ∑ i ∈ Finset.Ico 1 m, ((i + 1 : ℝ≥0∞))⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp [harmonic_succ]
  | succ k ih =>
    have h1 : 1 ≤ 1 + k := Nat.le_add_right 1 k
    have hge1 : (1 : ℝ) ≤ (harmonic (1 + k) : ℝ) :=
      (show (harmonic 1 : ℝ) = 1 by simp [harmonic_succ]) ▸ Rat.cast_mono (harmonic_mono h1)
    have hadd : 1 + (k + 1) = (1 + k) + 1 := by omega
    rw [hadd, harmonic_succ (1 + k), Rat.cast_add, add_sub_right_comm,
      ENNReal.ofReal_add (sub_nonneg.mpr hge1) (by positivity), ih h1, Finset.sum_Ico_succ_top h1]
    congr 1
    rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
      ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg (1 + k)) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]

private lemma one_add_ennreal_harmonic_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ≥0∞) + ENNReal.ofReal ((harmonic m : ℝ) - 1) = ENNReal.ofReal (harmonic m : ℝ) := by
  rw [ennreal_harmonic_sub_one_eq_sum hm, ennreal_harmonic_eq_sum m]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  rw [hk, Nat.add_comm 1 k, Finset.sum_range_succ']
  have hIco : Finset.Ico 1 (k + 1) = (Finset.range k).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hr1, hr⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIco, Finset.sum_map]
  simp [add_comm]

end Harmonic

/-! ### Matthews' upper and lower cover-time bounds -/

section MatthewsPermHelpers

private def permPrefix {S : Type*} {m : ℕ} (e : Fin m ↪ S) (π : Equiv.Perm (Fin m)) (k : ℕ) :
    Set S :=
  {y | ∃ j : Fin m, j.val < k ∧ e (π j) = y}

private noncomputable def permCover {S : Type*} {m : ℕ} (e : Fin m ↪ S) (π : Equiv.Perm (Fin m))
    (k : ℕ) : (ℕ → S) → WithTop ℕ :=
  coverAfter (fun n ω ↦ ω n) (permPrefix e π k) 0

private def permIncrease {S : Type*} {m : ℕ} (e : Fin m ↪ S) (π : Equiv.Perm (Fin m)) (r : ℕ) :
    Set (ℕ → S) :=
  {ω | permCover e π r ω ≠ ⊤ ∧ permCover e π r ω < permCover e π (r + 1) ω}

private lemma permPrefix_one {S : Type*} {m : ℕ} (hm : 0 < m) (e : Fin m ↪ S)
    (π : Equiv.Perm (Fin m)) : permPrefix e π 1 = {e (π ⟨0, hm⟩)} := by
  ext y
  simp only [permPrefix, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨j, hj1, hy⟩ ↦ ?_, fun hy ↦ ⟨⟨0, hm⟩, Nat.zero_lt_one, hy.symm⟩⟩
  rw [show j = ⟨0, hm⟩ from Fin.ext (Nat.lt_one_iff.mp hj1)] at hy
  exact hy.symm

private lemma permPrefix_self {S : Type*} {m : ℕ} (e : Fin m ↪ S) (π : Equiv.Perm (Fin m)) :
    permPrefix e π m = Set.range e := by
  ext y
  simp only [permPrefix, Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨j, _, hy⟩ ↦ ⟨π j, hy⟩, fun ⟨i, hi⟩ ↦ ⟨π.symm i, (π.symm i).isLt, by simp [hi]⟩⟩

private lemma permPrefix_succ {S : Type*} {m : ℕ} (e : Fin m ↪ S) (π : Equiv.Perm (Fin m))
    {r : ℕ} (hr : r < m) :
    permPrefix e π (r + 1) = insert (e (π ⟨r, hr⟩)) (permPrefix e π r) := by
  ext y
  simp only [permPrefix, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjr | hjr
    · exact Or.inl (by rw [show j = ⟨r, hr⟩ from Fin.ext hjr])
    · exact Or.inr ⟨j, hjr, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

private lemma finite_permPrefix {S : Type*} {m : ℕ} (e : Fin m ↪ S) (π : Equiv.Perm (Fin m))
    (k : ℕ) : (permPrefix e π k).Finite :=
  (Set.finite_range e).subset fun _ ⟨j, _, hy⟩ ↦ ⟨π j, hy⟩

private lemma hittingAfter_eq_add_shift_of_lt {S : Type*} {z : S} {t : ℕ} {ω : ℕ → S}
    (hlt : (t : WithTop ℕ) < Function.hittingAfter ω {z} 0) :
    Function.hittingAfter ω {z} 0 =
      (t : WithTop ℕ) + Function.hittingAfter ((shift S)^[t] ω) {z} 0 := by
  cases hh : Function.hittingAfter ((shift S)^[t] ω) {z} 0 with
  | top =>
    rw [WithTop.add_top]
    rw [Function.hittingAfter_eq_top_iff] at hh ⊢
    intro j _
    rcases lt_or_ge j t with hjt | htj
    · exact fun hjz ↦ not_lt_of_ge (WithTop.coe_le_coe.mp (hlt.le.trans
        (Function.hittingAfter_le_of_mem (Nat.zero_le _) (Set.mem_singleton_iff.mpr hjz)))) hjt
    · simpa [shift_iterate_apply, Nat.sub_add_cancel htj] using hh (j - t) (Nat.zero_le _)
  | coe s =>
    refine le_antisymm ?_ ?_
    · have hm := Function.hittingAfter_mem_of_ne_top (f := (shift S)^[t] ω) (A := {z}) (t₀ := 0)
        (by simp [hh])
      rw [hh, shift_iterate_apply] at hm
      refine (Function.hittingAfter_le_of_mem (Nat.zero_le _) hm).trans_eq ?_
      change ((s + t : ℕ) : WithTop ℕ) = ((t + s : ℕ) : WithTop ℕ)
      congr 1; omega
    · change ((t + s : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω {z} 0
      rw [hittingAfter_coord_ge_add_iff]
      exact ⟨hlt.le, by rw [hh, Nat.cast_withTop]⟩

private lemma permCover_succ_toENNReal {S : Type*} {m : ℕ} (e : Fin m ↪ S)
    (π : Equiv.Perm (Fin m)) {r : ℕ} (hr : r < m) (ω : ℕ → S) :
    ENat.toENNReal (permCover e π (r + 1) ω) =
      ENat.toENNReal (permCover e π r ω) +
        (permIncrease e π r).indicator
          (fun w ↦ ENat.toENNReal (Function.hittingAfter
            (stoppedValue (fun t ↦ (shift S)^[t]) (permCover e π r) w) {e (π ⟨r, hr⟩)} 0)) ω := by
  have hmax : permCover e π (r + 1) ω =
      Function.hittingAfter ω {e (π ⟨r, hr⟩)} 0 ⊔ permCover e π r ω := by
    dsimp only [permCover]; rw [permPrefix_succ e π hr, coverAfter_insert]
  by_cases hω : ω ∈ permIncrease e π r
  · rw [Set.indicator_of_mem hω]
    obtain ⟨hne, hlt⟩ := hω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    have hlt_hit : (t : WithTop ℕ) < Function.hittingAfter ω {e (π ⟨r, hr⟩)} 0 := by
      by_contra! hge
      exact not_lt_of_ge (by rw [hmax, ← ht]; exact sup_le hge le_rfl) hlt
    have hmax_eq : permCover e π (r + 1) ω = Function.hittingAfter ω {e (π ⟨r, hr⟩)} 0 := by
      rw [hmax, ← ht]; exact sup_eq_left.mpr hlt_hit.le
    have hstop : stoppedValue (fun t ↦ (shift S)^[t]) (permCover e π r) ω = (shift S)^[t] ω := by
      simp only [stoppedValue, ← ht]; rfl
    rw [hmax_eq, hstop, hittingAfter_eq_add_shift_of_lt hlt_hit, ← ht]
    exact (ENat.toENNReal_add (t : WithTop ℕ)
      (Function.hittingAfter ((shift S)^[t] ω) {e (π ⟨r, hr⟩)} 0))
  · rw [Set.indicator_of_notMem hω, add_zero]
    simp only [permIncrease, Set.mem_ofPred_eq, not_and_or, not_ne_iff, not_lt] at hω
    rcases hω with htop | hge
    · rw [htop, hmax, htop, sup_top_eq]
    · rw [le_antisymm hge (coverAfter_apply_mono _ 0 ω (by
        rw [permPrefix_succ e π hr]; exact Set.subset_insert _ _))]

private lemma stoppedValue_permCover_mem_and_ne {S : Type*} {m : ℕ} (e : Fin m ↪ S)
    (π : Equiv.Perm (Fin m)) {r : ℕ} (hr1 : 1 ≤ r) (hr : r < m) {ω : ℕ → S}
    (hω : ω ∈ permIncrease e π r) :
    stoppedValue (fun n x ↦ x n) (permCover e π r) ω ∈ Set.range e ∧
      stoppedValue (fun n x ↦ x n) (permCover e π r) ω ≠ e (π ⟨r, hr⟩) := by
  have hne_set : (permPrefix e π r).Nonempty := ⟨e (π ⟨0, by omega⟩), ⟨0, by omega⟩, hr1, rfl⟩
  obtain ⟨j, hjr, hj_eq⟩ := stoppedValue_coverAfter_mem hne_set hω.1
  refine ⟨⟨π j, hj_eq⟩, fun heq ↦ ?_⟩
  have hjeq : j = ⟨r, hr⟩ := π.injective (e.injective (hj_eq.trans heq))
  rw [hjeq] at hjr
  exact Nat.lt_irrefl r hjr

private lemma permPrefix_mul_swap_succ {S : Type*} {m : ℕ} (e : Fin m ↪ S)
    (π : Equiv.Perm (Fin m)) {r : ℕ} (hr : r < m) {j : Fin m} (hj : j.val ≤ r) :
    permPrefix e (π * Equiv.swap j ⟨r, hr⟩) (r + 1) = permPrefix e π (r + 1) := by
  classical
  have hlt_swap : ∀ {i : Fin m}, i.val < r + 1 → (Equiv.swap j ⟨r, hr⟩ i).val < r + 1 := by
    intro i hi
    by_cases hij : i = j
    · rw [hij, Equiv.swap_apply_left]; exact Nat.lt_succ_self r
    · by_cases hir : i = ⟨r, hr⟩
      · rw [hir, Equiv.swap_apply_right]; exact Nat.lt_succ_of_le hj
      · rw [Equiv.swap_apply_of_ne_of_ne hij hir]; exact hi
  ext y
  simp only [permPrefix, Set.mem_ofPred_eq, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨i, hi, hy⟩ ↦ ⟨Equiv.swap j ⟨r, hr⟩ i, hlt_swap hi, hy⟩,
    fun ⟨i, hi, hy⟩ ↦
      ⟨Equiv.swap j ⟨r, hr⟩ i, hlt_swap hi, by rw [Equiv.swap_apply_self]; exact hy⟩⟩

private lemma permPrefix_mul_swap_eq {S : Type*} {m : ℕ} (e : Fin m ↪ S)
    (π : Equiv.Perm (Fin m)) {r : ℕ} (hr : r < m) {j : Fin m} (hj : j.val ≤ r) :
    permPrefix e (π * Equiv.swap j ⟨r, hr⟩) r =
      {y | ∃ i : Fin m, i.val ≤ r ∧ i ≠ j ∧ e (π i) = y} := by
  classical
  ext y
  simp only [permPrefix, Set.mem_ofPred_eq, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hir : i ≠ ⟨r, hr⟩ := fun h ↦ by simp [h] at hi
    by_cases hij : i = j
    · refine ⟨⟨r, hr⟩, le_rfl, fun hrj ↦ hir (hij.trans hrj.symm), ?_⟩
      rw [hij, Equiv.swap_apply_left]
    · exact ⟨i, hi.le, hij, by rw [Equiv.swap_apply_of_ne_of_ne hij hir]⟩
  · rintro ⟨i, hi, hij, rfl⟩
    rcases eq_or_lt_of_le hi with hir | hilt
    · have hieq : i = ⟨r, hr⟩ := Fin.ext hir
      refine ⟨j, lt_of_le_of_ne hj fun h ↦ hij (hieq.trans (Fin.ext h).symm), ?_⟩
      rw [Equiv.swap_apply_left, hieq]
    · exact ⟨i, hilt, by rw [Equiv.swap_apply_of_ne_of_ne hij (fun h ↦ by simp [h] at hilt)]⟩

private lemma subsingleton_permIncrease_swap {S : Type*} {m : ℕ} (e : Fin m ↪ S)
    (π : Equiv.Perm (Fin m)) {r : ℕ} (hr : r < m) (ω : ℕ → S) {j₁ j₂ : Fin m}
    (hj₁ : j₁.val ≤ r) (hj₂ : j₂.val ≤ r)
    (h₁ : ω ∈ permIncrease e (π * Equiv.swap j₁ ⟨r, hr⟩) r)
    (h₂ : ω ∈ permIncrease e (π * Equiv.swap j₂ ⟨r, hr⟩) r) :
    j₁ = j₂ := by
  classical
  by_contra hne
  have hlt_of : ∀ {a b : Fin m}, a.val ≤ r → b.val ≤ r → a ≠ b →
      ω ∈ permIncrease e (π * Equiv.swap a ⟨r, hr⟩) r →
      Function.hittingAfter ω {e (π b)} 0 <
        Function.hittingAfter ω {e (π a)} 0 := by
    intro a b ha hb hab hmem
    have hb_mem : e (π b) ∈ permPrefix e (π * Equiv.swap a ⟨r, hr⟩) r := by
      rw [permPrefix_mul_swap_eq e π hr ha]; exact ⟨b, hb, hab.symm, rfl⟩
    refine (hittingAfter_singleton_le_coverAfter (u := fun n x ↦ x n) hb_mem 0 ω).trans_lt ?_
    have hmax : permCover e (π * Equiv.swap a ⟨r, hr⟩) (r + 1) ω =
        Function.hittingAfter ω {e (π a)} 0 ⊔
          permCover e (π * Equiv.swap a ⟨r, hr⟩) r ω := by
      dsimp only [permCover]
      rw [permPrefix_succ e _ hr, Equiv.Perm.mul_apply, Equiv.swap_apply_right, coverAfter_insert]
    by_contra! hge
    exact not_lt_of_ge (by rw [hmax]; exact sup_le hge le_rfl) hmem.2
  exact lt_asymm (hlt_of hj₁ hj₂ hne h₁) (hlt_of hj₂ hj₁ (Ne.symm hne) h₂)

private lemma exists_permIncrease_swap_of_ne_top {S : Type*} {m : ℕ} (e : Fin m ↪ S)
    (π : Equiv.Perm (Fin m)) {r : ℕ} (hr1 : 1 ≤ r) (hr : r < m) {ω : ℕ → S}
    (hfin : coverAfter (fun n x ↦ x n) (Set.range e) 0 ω ≠ ⊤) :
    ∃ j : Fin m, j.val ≤ r ∧ ω ∈ permIncrease e (π * Equiv.swap j ⟨r, hr⟩) r := by
  classical
  have hfin_k : permCover e π (r + 1) ω ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (coverAfter_apply_mono _ 0 ω fun _ ⟨i, _, hy⟩ ↦ ⟨π i, hy⟩)
  have hne_k : (permPrefix e π (r + 1)).Nonempty :=
    ⟨e (π ⟨r, hr⟩), ⟨r, hr⟩, Nat.lt_succ_self r, rfl⟩
  obtain ⟨z, ⟨j, hj_lt, rfl⟩, hzeq⟩ := exists_mem_hittingAfter_eq_coverAfter hne_k hfin_k
  have hj : j.val ≤ r := Nat.lt_succ_iff.mp hj_lt
  have hfin_r : permCover e (π * Equiv.swap j ⟨r, hr⟩) r ω ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (coverAfter_apply_mono _ 0 ω fun _ ⟨i, _, hy⟩ ↦ ⟨_, hy⟩)
  refine ⟨j, hj, hfin_r, ?_⟩
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin_k
  have hcov_eq : permCover e (π * Equiv.swap j ⟨r, hr⟩) (r + 1) ω = (t : WithTop ℕ) := by
    dsimp only [permCover]; rw [permPrefix_mul_swap_succ e π hr hj]; exact ht.symm
  rw [hcov_eq]
  have hle_r : permCover e (π * Equiv.swap j ⟨r, hr⟩) r ω ≤ (t : WithTop ℕ) := by
    rw [← hcov_eq]; exact coverAfter_apply_mono _ 0 ω (by
      rw [permPrefix_succ e _ hr]; exact Set.subset_insert _ _)
  refine lt_of_le_of_ne hle_r fun heq_r ↦ ?_
  have hne_r : (permPrefix e (π * Equiv.swap j ⟨r, hr⟩) r).Nonempty :=
    ⟨e ((π * Equiv.swap j ⟨r, hr⟩) ⟨0, by omega⟩), ⟨0, by omega⟩, hr1, rfl⟩
  obtain ⟨y, hy_mem, hyeq⟩ := exists_mem_hittingAfter_eq_coverAfter hne_r hfin_r
  rw [permPrefix_mul_swap_eq e π hr hj] at hy_mem
  obtain ⟨i, _, hij, rfl⟩ := hy_mem
  exact hittingAfter_singleton_ne_of_ne (u := fun n (x : ℕ → S) ↦ x n)
    (fun h ↦ hij (π.injective (e.injective h)).symm)
    (hzeq.trans ht.symm) (hyeq.trans heq_r)

private lemma sum_swap_indicator_permIncrease {S : Type*} {m : ℕ} (e : Fin m ↪ S)
    {r : ℕ} (hr : r < m) (ω : ℕ → S) :
    (r + 1 : ℝ≥0∞) *
        ∑ π : Equiv.Perm (Fin m), (permIncrease e π r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
      ∑ π : Equiv.Perm (Fin m),
        ∑ j ∈ Finset.Iic (⟨r, hr⟩ : Fin m),
          (permIncrease e (π * Equiv.swap j ⟨r, hr⟩) r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  classical
  have hcard : (Finset.Iic (⟨r, hr⟩ : Fin m)).card = r + 1 := by simp
  calc (r + 1 : ℝ≥0∞) *
          ∑ π : Equiv.Perm (Fin m), (permIncrease e π r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
      = ∑ _j ∈ Finset.Iic (⟨r, hr⟩ : Fin m),
          ∑ π : Equiv.Perm (Fin m), (permIncrease e π r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ = ∑ j ∈ Finset.Iic (⟨r, hr⟩ : Fin m),
          ∑ π : Equiv.Perm (Fin m),
            (permIncrease e (π * Equiv.swap j ⟨r, hr⟩) r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
        Finset.sum_congr rfl fun j _ ↦ (Equiv.sum_comp (Equiv.mulRight (Equiv.swap j ⟨r, hr⟩))
          (fun σ : Equiv.Perm (Fin m) ↦
            (permIncrease e σ r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω)).symm
    _ = _ := Finset.sum_comm

private lemma sum_swap_indicator_eq_one_of_mem {S : Type*} {m : ℕ} (e : Fin m ↪ S)
    (π : Equiv.Perm (Fin m)) {r : ℕ} (hr : r < m) {ω : ℕ → S} {j₀ : Fin m}
    (hj₀ : j₀ ∈ Finset.Iic (⟨r, hr⟩ : Fin m))
    (hmem₀ : ω ∈ permIncrease e (π * Equiv.swap j₀ ⟨r, hr⟩) r) :
    ∑ j ∈ Finset.Iic (⟨r, hr⟩ : Fin m),
        (permIncrease e (π * Equiv.swap j ⟨r, hr⟩) r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 := by
  classical
  rw [Finset.sum_eq_single j₀, Set.indicator_of_mem hmem₀]
  · intro j hj hne
    exact Set.indicator_of_notMem (f := fun _ ↦ (1 : ℝ≥0∞)) fun hmem ↦ hne
      (subsingleton_permIncrease_swap e π hr ω
        (Fin.le_def.mp (Finset.mem_Iic.mp hj)) (Fin.le_def.mp (Finset.mem_Iic.mp hj₀))
        hmem hmem₀)
  · exact fun hj₀_not ↦ absurd hj₀ hj₀_not

private lemma sum_indicator_permIncrease_le {S : Type*} {m : ℕ} (e : Fin m ↪ S)
    {r : ℕ} (hr : r < m) (ω : ℕ → S) :
    (r + 1 : ℝ≥0∞) *
        ∑ π : Equiv.Perm (Fin m), (permIncrease e π r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
      (m.factorial : ℝ≥0∞) := by
  classical
  rw [sum_swap_indicator_permIncrease e hr ω]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ≥0∞)) fun π _ ↦ ?_).trans_eq ?_
  · by_cases hex : ∃ j ∈ Finset.Iic (⟨r, hr⟩ : Fin m),
        ω ∈ permIncrease e (π * Equiv.swap j ⟨r, hr⟩) r
    · obtain ⟨j₀, hj₀, hmem₀⟩ := hex
      exact (sum_swap_indicator_eq_one_of_mem e π hr hj₀ hmem₀).le
    · push Not at hex
      rw [Finset.sum_eq_zero fun j hj ↦
        Set.indicator_of_notMem (f := fun _ ↦ (1 : ℝ≥0∞)) (hex j hj)]
      exact zero_le_one
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_one]

private lemma sum_indicator_permIncrease_eq_of_ne_top {S : Type*} {m : ℕ} (e : Fin m ↪ S)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r < m) {ω : ℕ → S}
    (hfin : coverAfter (fun n x ↦ x n) (Set.range e) 0 ω ≠ ⊤) :
    (r + 1 : ℝ≥0∞) *
        ∑ π : Equiv.Perm (Fin m), (permIncrease e π r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
      (m.factorial : ℝ≥0∞) := by
  classical
  rw [sum_swap_indicator_permIncrease e hr ω]
  refine (Finset.sum_congr (g := fun _ ↦ (1 : ℝ≥0∞)) rfl fun π _ ↦ ?_).trans ?_
  · obtain ⟨j₀, hj₀, hmem₀⟩ := exists_permIncrease_swap_of_ne_top e π hr1 hr hfin
    exact sum_swap_indicator_eq_one_of_mem e π hr (Finset.mem_Iic.mpr (Fin.le_def.mpr hj₀)) hmem₀
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_one]

private lemma factorial_cast_eq_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ≥0∞) = (m : ℝ≥0∞) * ((m - 1).factorial : ℝ≥0∞) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k, Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]

private lemma sum_perm_apply_zero {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ≥0∞) :
    ∑ π : Equiv.Perm (Fin m), f (π ⟨0, hm⟩) =
      ((m - 1).factorial : ℝ≥0∞) * ∑ i : Fin m, f i := by
  classical
  refine (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)).mp ?_
  rw [← mul_assoc, ← factorial_cast_eq_mul_pred hm]
  calc (m : ℝ≥0∞) * ∑ π : Equiv.Perm (Fin m), f (π ⟨0, hm⟩)
      = ∑ _i : Fin m, ∑ π : Equiv.Perm (Fin m), f (π ⟨0, hm⟩) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ j : Fin m, ∑ π : Equiv.Perm (Fin m), f ((π * Equiv.swap ⟨0, hm⟩ j) ⟨0, hm⟩) :=
        Finset.sum_congr rfl fun j _ ↦ (Equiv.sum_comp (Equiv.mulRight (Equiv.swap ⟨0, hm⟩ j))
          (fun σ : Equiv.Perm (Fin m) ↦ f (σ ⟨0, hm⟩))).symm
    _ = ∑ π : Equiv.Perm (Fin m), ∑ j : Fin m, f (π j) :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]).trans Finset.sum_comm
    _ = (m.factorial : ℝ≥0∞) * ∑ i : Fin m, f i := by
        rw [Finset.sum_congr rfl fun π _ ↦ Equiv.sum_comp π f, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end MatthewsPermHelpers

section MatthewsBounds

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  (κ : Kernel S S) [IsMarkovKernel κ]

private lemma isStoppingTime_permCover {m : ℕ} (e : Fin m ↪ S) (π : Equiv.Perm (Fin m))
    (k : ℕ) : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (permCover e π k) :=
  Filtration.adapted_piLE.isStoppingTime_coverAfter_of_finite (finite_permPrefix e π k)

private lemma measurableSet_permIncrease {m : ℕ} (e : Fin m ↪ S) (π : Equiv.Perm (Fin m))
    {r : ℕ} (hr : r < m) :
    MeasurableSet[(isStoppingTime_permCover (S := S) e π r).measurableSpace]
      (permIncrease e π r) := by
  have hT := isStoppingTime_permCover (S := S) e π r
  have hH : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S))
      (fun ω ↦ Function.hittingAfter ω {e (π ⟨r, hr⟩)} 0) :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      (measurableSet_singleton (e (π ⟨r, hr⟩)))
  have heq : permIncrease e π r =
      {ω : ℕ → S | permCover e π r ω = ⊤}ᶜ ∩
        {ω : ℕ → S | Function.hittingAfter ω {e (π ⟨r, hr⟩)} 0 ≤ permCover e π r ω}ᶜ := by
    ext ω
    simp only [permIncrease, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_le]
    refine and_congr_right fun hne ↦ ?_
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    have hmax : permCover e π (r + 1) ω =
        Function.hittingAfter ω {e (π ⟨r, hr⟩)} 0 ⊔ permCover e π r ω := by
      dsimp only [permCover]; rw [permPrefix_succ e π hr, coverAfter_insert]
    rw [hmax, ← ht]
    exact ⟨fun hlt ↦ by by_contra! hge; exact not_lt_of_ge (sup_le hge le_rfl) hlt,
      fun hlt_hit ↦ by rwa [sup_eq_left.mpr hlt_hit.le]⟩
  rw [heq]
  exact ((measurableSet_singleton ⊤).preimage hT.measurable).compl.inter
    (hH.measurableSet_stopping_time_le hT).compl

private lemma lintegral_permIncrease_hittingAfter {m : ℕ} (e : Fin m ↪ S)
    (π : Equiv.Perm (Fin m)) {r : ℕ} (hr : r < m) (x₀ : S) :
    ∫⁻ ω, (permIncrease e π r).indicator
        (fun w ↦ ENat.toENNReal (Function.hittingAfter
          (stoppedValue (fun t ↦ (shift S)^[t]) (permCover e π r) w) {e (π ⟨r, hr⟩)} 0)) ω
      ∂markovChainLaw (Measure.dirac x₀) κ =
    ∫⁻ ω in permIncrease e π r,
        κ.meanHittingTime (stoppedValue (fun n x ↦ x n) (permCover e π r) ω) (e (π ⟨r, hr⟩))
      ∂markovChainLaw (Measure.dirac x₀) κ := by
  set z := e (π ⟨r, hr⟩)
  have hT := isStoppingTime_permCover (S := S) e π r
  have hU_τ := measurableSet_permIncrease (S := S) e π hr
  have hU : MeasurableSet (permIncrease e π r) := hT.measurableSpace_le _ hU_τ
  have hθ : Measurable (stoppedValue (fun t ↦ (shift S)^[t]) (permCover e π r)) :=
    measurable_stoppedValue_of_countable (fun t ↦ measurable_shift_iterate t) hT.measurable'
  have hXτ := (Filtration.adapted_piLE.measurable_stoppedValue hT).mono hT.measurableSpace_le le_rfl
  have hhit_meas : Measurable fun w : ℕ → S ↦
      ENat.toENNReal (Function.hittingAfter w {z} 0) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton z)).measurable'
  have hU_inter : permIncrease e π r ∩ {ω | permCover e π r ω ≠ ⊤} = permIncrease e π r :=
    Set.inter_eq_left.mpr fun _ hω ↦ hω.1
  have hlaw := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate
    (Measure.dirac x₀) κ hT hU_τ
  rw [hU_inter] at hlaw
  rw [lintegral_indicator hU, ← MeasureTheory.lintegral_map hhit_meas hθ, hlaw,
    κ.lintegral_hittingAfter_markovChainLaw_eq _ (measurableSet_singleton z),
    MeasureTheory.lintegral_map (κ.measurable_meanSetHittingTime (measurableSet_singleton z)) hXτ]
  exact lintegral_congr fun _ ↦ by rw [meanHittingTime_def]

private noncomputable def permStepIntegral {m : ℕ} (e : Fin m ↪ S) (π : Equiv.Perm (Fin m))
    (x₀ : S) (r : ℕ) : ℝ≥0∞ :=
  if hr : r < m then
    ∫⁻ ω in permIncrease e π r,
      κ.meanHittingTime (stoppedValue (fun n x ↦ x n) (permCover e π r) ω) (e (π ⟨r, hr⟩))
    ∂markovChainLaw (Measure.dirac x₀) κ
  else 0

private lemma lintegral_permCover_eq {m : ℕ} (hm : 0 < m) (e : Fin m ↪ S)
    (π : Equiv.Perm (Fin m)) (x₀ : S) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∫⁻ ω, ENat.toENNReal (permCover e π k ω) ∂markovChainLaw (Measure.dirac x₀) κ =
      κ.meanHittingTime x₀ (e (π ⟨0, hm⟩)) +
        ∑ r ∈ Finset.Ico 1 k, κ.permStepIntegral e π x₀ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction d with
  | zero =>
    rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
    dsimp only [permCover]
    rw [permPrefix_one hm e π, ← κ.meanCoverAfter_def, κ.meanCoverAfter_singleton]
  | succ d ih =>
    have hd1 : 1 ≤ 1 + d := Nat.le_add_right 1 d
    have hdm : 1 + d < m := by omega
    have hadd : 1 + (d + 1) = (1 + d) + 1 := by omega
    have hT_meas : Measurable fun ω : ℕ → S ↦ ENat.toENNReal (permCover e π (1 + d) ω) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        (isStoppingTime_permCover (S := S) e π (1 + d)).measurable'
    rw [hadd]
    simp_rw [permCover_succ_toENNReal e π hdm]
    rw [lintegral_add_left hT_meas, ih hd1 hdm.le,
      κ.lintegral_permIncrease_hittingAfter e π hdm x₀,
      Finset.sum_Ico_succ_top hd1, add_assoc]
    congr 2
    dsimp only [permStepIntegral]
    rw [dite_eq_left_of_eq_true (eq_true hdm)]

private lemma meanCoverAfter_range_eq_perm_sum {m : ℕ} (hm : 0 < m) (e : Fin m ↪ S)
    (π : Equiv.Perm (Fin m)) (x₀ : S) :
    κ.meanCoverAfter (Set.range e) x₀ =
      κ.meanHittingTime x₀ (e (π ⟨0, hm⟩)) +
        ∑ r ∈ Finset.Ico 1 m, κ.permStepIntegral e π x₀ r := by
  have heq : κ.meanCoverAfter (Set.range e) x₀ =
      ∫⁻ ω, ENat.toENNReal (permCover e π m ω) ∂markovChainLaw (Measure.dirac x₀) κ := by
    rw [meanCoverAfter_def]; dsimp only [permCover]; rw [permPrefix_self e π]
  rw [heq]
  exact κ.lintegral_permCover_eq hm e π x₀ hm le_rfl

private lemma sum_perm_measure_eq_lintegral {m : ℕ} (e : Fin m ↪ S) {r : ℕ} (hr : r < m)
    (x₀ : S) :
    (r + 1 : ℝ≥0∞) * ∑ π : Equiv.Perm (Fin m),
        markovChainLaw (Measure.dirac x₀) κ (permIncrease e π r) =
      ∫⁻ ω, (r + 1 : ℝ≥0∞) * ∑ π : Equiv.Perm (Fin m),
        (permIncrease e π r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
        ∂markovChainLaw (Measure.dirac x₀) κ := by
  classical
  have hmeas : ∀ π : Equiv.Perm (Fin m), MeasurableSet (permIncrease e π r) := fun π ↦
    (isStoppingTime_permCover (S := S) e π r).measurableSpace_le _
      (measurableSet_permIncrease (S := S) e π hr)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ ↦
      measurable_const.indicator (hmeas π)),
    MeasureTheory.lintegral_finsetSum _ fun π _ ↦ measurable_const.indicator (hmeas π)]
  congr 1
  exact Finset.sum_congr rfl fun π _ ↦ by rw [lintegral_indicator_const (hmeas π), one_mul]

private lemma sum_perm_measure_permIncrease_le {m : ℕ} (e : Fin m ↪ S) {r : ℕ} (hr : r < m)
    (x₀ : S) :
    ∑ π : Equiv.Perm (Fin m), markovChainLaw (Measure.dirac x₀) κ (permIncrease e π r) ≤
      (m.factorial : ℝ≥0∞) * ((r + 1 : ℝ≥0∞))⁻¹ := by
  classical
  have hr0 : (r + 1 : ℝ≥0∞) ≠ 0 := by positivity
  have hr_top : (r + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
  rw [mul_comm (m.factorial : ℝ≥0∞), ← ENNReal.mul_le_mul_iff_right hr0 hr_top, ← mul_assoc,
    ENNReal.mul_inv_cancel hr0 hr_top, one_mul, κ.sum_perm_measure_eq_lintegral e hr x₀]
  exact (lintegral_mono fun ω ↦ sum_indicator_permIncrease_le e hr ω).trans_eq
    (by rw [MeasureTheory.lintegral_const, measure_univ, mul_one])

private lemma sum_perm_measure_permIncrease_eq_of_ae_ne_top {m : ℕ} (e : Fin m ↪ S) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r < m) {x₀ : S}
    (hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) κ,
      coverAfter (fun n x ↦ x n) (Set.range e) 0 ω ≠ ⊤) :
    ∑ π : Equiv.Perm (Fin m), markovChainLaw (Measure.dirac x₀) κ (permIncrease e π r) =
      (m.factorial : ℝ≥0∞) * ((r + 1 : ℝ≥0∞))⁻¹ := by
  classical
  have hr0 : (r + 1 : ℝ≥0∞) ≠ 0 := by positivity
  have hr_top : (r + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
  rw [mul_comm (m.factorial : ℝ≥0∞), ← ENNReal.mul_right_inj hr0 hr_top, ← mul_assoc,
    ENNReal.mul_inv_cancel hr0 hr_top, one_mul, κ.sum_perm_measure_eq_lintegral e hr x₀]
  have hae_eq : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) κ, (r + 1 : ℝ≥0∞) *
      ∑ π : Equiv.Perm (Fin m), (permIncrease e π r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
      (m.factorial : ℝ≥0∞) := by
    filter_upwards [hae] with ω hω using sum_indicator_permIncrease_eq_of_ne_top e hr1 hr hω
  rw [lintegral_congr_ae hae_eq, MeasureTheory.lintegral_const, measure_univ, mul_one]

private lemma sum_perm_meanCoverAfter_range_eq {m : ℕ} (hm : 1 ≤ m) (e : Fin m ↪ S) (x₀ : S) :
    (m.factorial : ℝ≥0∞) * κ.meanCoverAfter (Set.range e) x₀ =
      ((m - 1).factorial : ℝ≥0∞) * (∑ i : Fin m, κ.meanHittingTime x₀ (e i)) +
        ∑ r ∈ Finset.Ico 1 m, ∑ π : Equiv.Perm (Fin m), κ.permStepIntegral e π x₀ r := by
  classical
  calc (m.factorial : ℝ≥0∞) * κ.meanCoverAfter (Set.range e) x₀
      = ∑ _π : Equiv.Perm (Fin m), κ.meanCoverAfter (Set.range e) x₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ π : Equiv.Perm (Fin m),
          (κ.meanHittingTime x₀ (e (π ⟨0, hm⟩)) +
            ∑ r ∈ Finset.Ico 1 m, κ.permStepIntegral e π x₀ r) :=
        Finset.sum_congr rfl fun π _ ↦ κ.meanCoverAfter_range_eq_perm_sum hm e π x₀
    _ = (∑ π : Equiv.Perm (Fin m), κ.meanHittingTime x₀ (e (π ⟨0, hm⟩))) +
          ∑ r ∈ Finset.Ico 1 m, ∑ π : Equiv.Perm (Fin m), κ.permStepIntegral e π x₀ r := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = _ := by rw [sum_perm_apply_zero hm (fun i ↦ κ.meanHittingTime x₀ (e i))]

/-- **Matthews' refined upper bound (`Finset` form).** For any nonempty `B : Finset S` and starting
state `x₀ : S`, the mean cover time of `B` from `x₀` is bounded by the average hitting time from
`x₀` into `B` plus the worst-case internal hitting time across `B` times `harmonic B.card - 1`. -/
theorem meanCoverAfter_finset_le_avg_add_sSup_mul_harmonic_sub_one {B : Finset S}
    (hB : B.Nonempty) (x₀ : S) :
    κ.meanCoverAfter (B : Set S) x₀ ≤
      (∑ y ∈ B, κ.meanHittingTime x₀ y) / (B.card : ℝ≥0∞) +
        sSup ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) '' ((B : Set S) ×ˢ (B : Set S))) *
          ENNReal.ofReal ((harmonic B.card : ℝ) - 1) := by
  classical
  set m := B.card
  have hm : 1 ≤ m := Finset.Nonempty.card_pos hB
  let eqv : Fin m ≃ B := B.equivFin.symm
  let e : Fin m ↪ S := eqv.toEmbedding.trans (Function.Embedding.subtype _)
  have hrange : Set.range e = (B : Set S) := by
    ext y
    simp only [e, Set.mem_range, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqv i).property, fun hy ↦ ⟨eqv.symm ⟨y, hy⟩, by simp⟩⟩
  set M := sSup ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) '' ((B : Set S) ×ˢ (B : Set S)))
  have hstep_le : ∀ {r : ℕ} (hr1 : 1 ≤ r) (hr : r < m) (π : Equiv.Perm (Fin m)),
      κ.permStepIntegral e π x₀ r ≤
        M * markovChainLaw (Measure.dirac x₀) κ (permIncrease e π r) := by
    intro r hr1 hr π
    dsimp only [permStepIntegral]; rw [dite_eq_left_of_eq_true (eq_true hr)]
    have hU := (isStoppingTime_permCover (S := S) e π r).measurableSpace_le _
      (measurableSet_permIncrease (S := S) e π hr)
    refine (setLIntegral_mono' (g := fun _ ↦ M) hU fun ω hω ↦ ?_).trans_eq ?_
    · have hmem1 : stoppedValue (fun n x ↦ x n) (permCover e π r) ω ∈ (B : Set S) :=
        hrange ▸ (stoppedValue_permCover_mem_and_ne e π hr1 hr hω).1
      exact le_sSup (Set.mem_image_of_mem (fun p : S × S ↦ κ.meanHittingTime p.1 p.2)
        (Set.mk_mem_prod hmem1 (hrange ▸ ⟨π ⟨r, hr⟩, rfl⟩)))
    · rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ]
  have hsum_fin : ∑ i : Fin m, κ.meanHittingTime x₀ (e i) = ∑ y ∈ B, κ.meanHittingTime x₀ y :=
    (Equiv.sum_comp eqv (fun z : B ↦ κ.meanHittingTime x₀ z.val)).trans (Finset.sum_coe_sort B _)
  have hm_ne0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [← hrange, ← ENNReal.mul_le_mul_iff_right
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (ENNReal.natCast_ne_top m.factorial),
    κ.sum_perm_meanCoverAfter_range_eq hm e x₀, hsum_fin, mul_add]
  refine add_le_add ?_ ?_
  · refine le_of_eq ?_
    rw [factorial_cast_eq_mul_pred hm, div_eq_mul_inv]
    calc ((m - 1).factorial : ℝ≥0∞) * ∑ y ∈ B, κ.meanHittingTime x₀ y
        = ((m : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) *
            (((m - 1).factorial : ℝ≥0∞) * ∑ y ∈ B, κ.meanHittingTime x₀ y) := by
          rw [ENNReal.mul_inv_cancel hm_ne0 hm_top, one_mul]
      _ = _ := by ac_rfl
  · rw [ennreal_harmonic_sub_one_eq_sum hm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr_mem ↦ ?_
    obtain ⟨hr1, hr⟩ := Finset.mem_Ico.mp hr_mem
    calc ∑ π : Equiv.Perm (Fin m), κ.permStepIntegral e π x₀ r
        ≤ M * ∑ π : Equiv.Perm (Fin m),
            markovChainLaw (Measure.dirac x₀) κ (permIncrease e π r) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun π _ ↦ hstep_le hr1 hr π
      _ ≤ M * ((m.factorial : ℝ≥0∞) * ((r + 1 : ℝ≥0∞))⁻¹) :=
          mul_le_mul_right (κ.sum_perm_measure_permIncrease_le e hr x₀) M
      _ = _ := by ac_rfl

/-- **Matthews' refined upper bound (`Set` form).** For any finite nonempty subset `B ⊆ S` and
starting state `x₀ : S`, the mean cover time `κ.meanCoverAfter B x₀` is bounded by the average
hitting time from `x₀` into `hB.toFinset` plus the worst-case internal hitting time on `B ×ˢ B`
times `harmonic B.ncard - 1`. -/
theorem meanCoverAfter_le_avg_add_sSup_mul_harmonic_sub_one {B : Set S} (hB : B.Finite)
    (hBne : B.Nonempty) (x₀ : S) :
    κ.meanCoverAfter B x₀ ≤
      (∑ y ∈ hB.toFinset, κ.meanHittingTime x₀ y) / (B.ncard : ℝ≥0∞) +
        sSup ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) '' (B ×ˢ B)) *
          ENNReal.ofReal ((harmonic B.ncard : ℝ) - 1) := by
  have hcard : hB.toFinset.card = B.ncard := by rw [← Set.ncard_coe_finset, hB.coe_toFinset]
  have h := κ.meanCoverAfter_finset_le_avg_add_sSup_mul_harmonic_sub_one
    (hB.toFinset_nonempty.mpr hBne) x₀
  rwa [hB.coe_toFinset, hcard] at h

/-- **Matthews' upper bound over `insert x₀ B`.** For any finite nonempty subset `B ⊆ S` and
starting state `x₀ : S`, `κ.meanCoverAfter B x₀` is at most the supremum of `κ.meanHittingTime x y`
over `x ∈ insert x₀ B` and `y ∈ B`, multiplied by `harmonic B.ncard`. -/
theorem meanCoverAfter_le_sSup_insert_mul_harmonic {B : Set S} (hB : B.Finite)
    (hBne : B.Nonempty) (x₀ : S) :
    κ.meanCoverAfter B x₀ ≤
      sSup ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) '' (insert x₀ B ×ˢ B)) *
        ENNReal.ofReal (harmonic B.ncard : ℝ) := by
  set M₀ := sSup ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) '' (insert x₀ B ×ˢ B))
  set m := B.ncard
  have hcard : hB.toFinset.card = m := by rw [← Set.ncard_coe_finset, hB.coe_toFinset]
  have hm : 1 ≤ m := hcard ▸ Finset.Nonempty.card_pos (hB.toFinset_nonempty.mpr hBne)
  have hm_ne0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have havg : (∑ y ∈ hB.toFinset, κ.meanHittingTime x₀ y) / (m : ℝ≥0∞) ≤ M₀ := by
    have hsum : ∑ y ∈ hB.toFinset, κ.meanHittingTime x₀ y ≤ (m : ℝ≥0∞) * M₀ := by
      refine (Finset.sum_le_sum fun y hy ↦ le_sSup (Set.mem_image_of_mem
        (fun p : S × S ↦ κ.meanHittingTime p.1 p.2)
        (Set.mk_mem_prod (Set.mem_insert x₀ B) (hB.mem_toFinset.mp hy)))).trans_eq ?_
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [div_eq_mul_inv]
    calc (∑ y ∈ hB.toFinset, κ.meanHittingTime x₀ y) * (m : ℝ≥0∞)⁻¹
        ≤ ((m : ℝ≥0∞) * M₀) * (m : ℝ≥0∞)⁻¹ := mul_le_mul_left hsum _
      _ = M₀ * ((m : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) := by ac_rfl
      _ = M₀ := by rw [ENNReal.mul_inv_cancel hm_ne0 hm_top, mul_one]
  have hsub : sSup ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) '' (B ×ˢ B)) ≤ M₀ :=
    sSup_le_sSup (Set.image_mono (Set.prod_mono (Set.subset_insert x₀ B) Set.Subset.rfl))
  refine (κ.meanCoverAfter_le_avg_add_sSup_mul_harmonic_sub_one hB hBne x₀).trans ?_
  calc _ ≤ M₀ + M₀ * ENNReal.ofReal ((harmonic m : ℝ) - 1) :=
        add_le_add havg (mul_le_mul_left hsub _)
    _ = M₀ * ENNReal.ofReal (harmonic m : ℝ) := by
        rw [← one_add_ennreal_harmonic_sub_one hm, mul_add, mul_one]

/-- **Matthews' upper bound from inside the target set.** For every finite subset `A ⊆ S` and
starting state `x₀ ∈ A`, `κ.meanCoverAfter A x₀` is bounded above by the maximum pairwise hitting
time across `A ×ˢ A` multiplied by `harmonic (A.ncard - 1)`. -/
theorem meanCoverAfter_le_sSup_mul_harmonic_pred {A : Set S} (hA : A.Finite) {x₀ : S}
    (hx₀ : x₀ ∈ A) :
    κ.meanCoverAfter A x₀ ≤
      sSup ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) '' (A ×ˢ A)) *
        ENNReal.ofReal (harmonic (A.ncard - 1) : ℝ) := by
  have hB : (A \ {x₀}).Finite := hA.sdiff
  rw [← κ.meanCoverAfter_diff_singleton_self A x₀, ← Set.ncard_sdiff_singleton_of_mem hx₀]
  rcases (A \ {x₀}).eq_empty_or_nonempty with hBemp | hBne
  · rw [hBemp, κ.meanCoverAfter_empty, Set.ncard_empty, harmonic_zero, Rat.cast_zero,
      ENNReal.ofReal_zero, mul_zero]
  · refine (κ.meanCoverAfter_le_sSup_insert_mul_harmonic hB hBne x₀).trans ?_
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx₀]
    exact mul_le_mul_left (sSup_le_sSup (Set.image_mono
      (Set.prod_mono Set.Subset.rfl Set.sdiff_subset))) _

/-- **Matthews' lower bound from inside the target set.** For every finite subset `A ⊆ S` and
starting state `x₀ ∈ A`, `κ.meanCoverAfter A x₀` is bounded below by the infimum of off-diagonal
pairwise hitting times on `A` multiplied by `harmonic (A.ncard - 1)` (holding unconditionally even
when `A.ncard ≤ 1`, where `sInf ∅ * 0 = ⊤ * 0 = 0`). -/
theorem sInf_mul_harmonic_pred_le_meanCoverAfter {A : Set S} (hA : A.Finite) {x₀ : S}
    (hx₀ : x₀ ∈ A) :
    sInf ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) ''
        {p : S × S | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2}) *
      ENNReal.ofReal (harmonic (A.ncard - 1) : ℝ) ≤
    κ.meanCoverAfter A x₀ := by
  classical
  set L := sInf ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) ''
    {p : S × S | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2})
  have hB : (A \ {x₀}).Finite := hA.sdiff
  rw [← Set.ncard_sdiff_singleton_of_mem hx₀, ← κ.meanCoverAfter_diff_singleton_self A x₀]
  rcases (A \ {x₀}).eq_empty_or_nonempty with hBemp | hBne
  · rw [hBemp, Set.ncard_empty, harmonic_zero, Rat.cast_zero, ENNReal.ofReal_zero, mul_zero]
    exact zero_le
  · set P := markovChainLaw (Measure.dirac x₀) κ
    have hcov_meas := measurableSet_coverAfter_coord_ne_top hB 0
    by_cases hae : ∀ᵐ ω ∂P, coverAfter (fun n x ↦ x n) (A \ {x₀}) 0 ω ≠ ⊤
    · set F := hB.toFinset
      set m := F.card
      have hm_eq : m = (A \ {x₀}).ncard :=
        (Set.ncard_coe_finset F).symm.trans (congrArg Set.ncard hB.coe_toFinset)
      rw [← hm_eq]
      have hm : 1 ≤ m := Finset.Nonempty.card_pos (hB.toFinset_nonempty.mpr hBne)
      let eqv : Fin m ≃ F := F.equivFin.symm
      let e : Fin m ↪ S := eqv.toEmbedding.trans (Function.Embedding.subtype _)
      have hrange : Set.range e = A \ {x₀} := by
        ext y
        simp only [e, Set.mem_range, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Function.Embedding.coe_subtype]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hB.mem_toFinset.mp (eqv i).property,
          fun hy ↦ ⟨eqv.symm ⟨y, hB.mem_toFinset.mpr hy⟩, by simp⟩⟩
      have hae_range : ∀ᵐ ω ∂P, coverAfter (fun n x ↦ x n) (Set.range e) 0 ω ≠ ⊤ := hrange ▸ hae
      have hstep_ge : ∀ {r : ℕ} (hr1 : 1 ≤ r) (hr : r < m) (π : Equiv.Perm (Fin m)),
          L * P (permIncrease e π r) ≤ κ.permStepIntegral e π x₀ r := by
        intro r hr1 hr π
        dsimp only [permStepIntegral]; rw [dite_eq_left_of_eq_true (eq_true hr)]
        have hU := (isStoppingTime_permCover (S := S) e π r).measurableSpace_le _
          (measurableSet_permIncrease (S := S) e π hr)
        rw [show L * P (permIncrease e π r) = ∫⁻ _ω in permIncrease e π r, L ∂P by
          rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ]]
        refine setLIntegral_mono' hU fun ω hω ↦ ?_
        obtain ⟨hmem_r, hne_z⟩ := stoppedValue_permCover_mem_and_ne e π hr1 hr hω
        rw [hrange] at hmem_r
        have hz_B : e (π ⟨r, hr⟩) ∈ A \ {x₀} := hrange ▸ ⟨π ⟨r, hr⟩, rfl⟩
        exact sInf_le (Set.mem_image_of_mem (fun p : S × S ↦ κ.meanHittingTime p.1 p.2)
          (show (_, _) ∈ {p : S × S | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2} from
            ⟨hmem_r.1, hz_B.1, hne_z⟩))
      have hfirst_ge : ∀ i : Fin m, L ≤ κ.meanHittingTime x₀ (e i) := fun i ↦ by
        have hei : e i ∈ A \ {x₀} := hrange ▸ ⟨i, rfl⟩
        exact sInf_le (Set.mem_image_of_mem (fun p : S × S ↦ κ.meanHittingTime p.1 p.2)
          (show (x₀, e i) ∈ {p : S × S | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2} from
            ⟨hx₀, hei.1, fun h ↦ hei.2 h.symm⟩))
      rw [← hrange, ← ENNReal.mul_le_mul_iff_right
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (ENNReal.natCast_ne_top m.factorial),
        κ.sum_perm_meanCoverAfter_range_eq hm e x₀,
        ← one_add_ennreal_harmonic_sub_one hm, mul_add, mul_one, mul_add]
      refine add_le_add ?_ ?_
      · rw [factorial_cast_eq_mul_pred hm, show (m : ℝ≥0∞) * ((m - 1).factorial : ℝ≥0∞) * L =
          ((m - 1).factorial : ℝ≥0∞) * ((m : ℝ≥0∞) * L) by ac_rfl]
        refine mul_le_mul_right ?_ _
        rw [show (m : ℝ≥0∞) * L = ∑ _i : Fin m, L by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]]
        exact Finset.sum_le_sum fun i _ ↦ hfirst_ge i
      · rw [ennreal_harmonic_sub_one_eq_sum hm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr_mem ↦ ?_
        obtain ⟨hr1, hr⟩ := Finset.mem_Ico.mp hr_mem
        rw [show (m.factorial : ℝ≥0∞) * (L * ((r + 1 : ℝ≥0∞))⁻¹) =
          L * ((m.factorial : ℝ≥0∞) * ((r + 1 : ℝ≥0∞))⁻¹) by ac_rfl,
          ← κ.sum_perm_measure_permIncrease_eq_of_ae_ne_top e hr1 hr hae_range, Finset.mul_sum]
        exact Finset.sum_le_sum fun π _ ↦ hstep_ge hr1 hr π
    · have hpos : 0 < P {ω | coverAfter (fun n x ↦ x n) (A \ {x₀}) 0 ω ≠ ⊤}ᶜ :=
        pos_iff_ne_zero.mpr (ae_iff.not.mp hae)
      have htop : κ.meanCoverAfter (A \ {x₀}) x₀ = ⊤ := by
        rw [meanCoverAfter_def]
        refine top_unique ?_
        rw [← ENNReal.top_mul hpos.ne', ← lintegral_indicator_const hcov_meas.compl]
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ {ω : ℕ → S | coverAfter (fun n x ↦ x n) (A \ {x₀}) 0 ω ≠ ⊤}ᶜ
        · rw [Set.indicator_of_mem hω]
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hω
          change ⊤ ≤ ENat.toENNReal (coverAfter (fun n x ↦ x n) (A \ {x₀}) 0 ω)
          rw [hω, show ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ from ENat.toENNReal_top]
        · rw [Set.indicator_of_notMem hω]; exact zero_le
      rw [htop]
      exact le_top

/-- `Finset` specialization of Matthews' upper bound from `x₀ ∈ A`. -/
theorem meanCoverAfter_coe_le_matthews {A : Finset S} {x₀ : S} (hx₀ : x₀ ∈ A) :
    κ.meanCoverAfter (A : Set S) x₀ ≤
      sSup ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) '' ((A : Set S) ×ˢ (A : Set S))) *
        ENNReal.ofReal (harmonic (A.card - 1) : ℝ) := by
  simpa only [Set.ncard_coe_finset] using
    κ.meanCoverAfter_le_sSup_mul_harmonic_pred A.finite_toSet hx₀

/-- `Finset` specialization of Matthews' lower bound from `x₀ ∈ A`. -/
theorem matthews_le_meanCoverAfter_coe {A : Finset S} {x₀ : S} (hx₀ : x₀ ∈ A) :
    sInf ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) ''
        {p : S × S | p.1 ∈ (A : Set S) ∧ p.2 ∈ (A : Set S) ∧ p.1 ≠ p.2}) *
      ENNReal.ofReal (harmonic (A.card - 1) : ℝ) ≤
    κ.meanCoverAfter (A : Set S) x₀ := by
  simpa only [Set.ncard_coe_finset] using
    κ.sInf_mul_harmonic_pred_le_meanCoverAfter A.finite_toSet hx₀

/-- **Matthews' subset lower bound on the worst-case global cover time.** For every finite subset
`A ⊆ S`, `⨆ x : S, κ.meanCoverTime x` is bounded below by the off-diagonal hitting-time infimum on
`A` multiplied by `harmonic (A.ncard - 1)`. -/
theorem sInf_mul_harmonic_pred_le_iSup_meanCoverTime {A : Set S} (hA : A.Finite) :
    sInf ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) ''
        {p : S × S | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2}) *
      ENNReal.ofReal (harmonic (A.ncard - 1) : ℝ) ≤
    ⨆ x : S, κ.meanCoverTime x := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [Set.ncard_empty, Nat.zero_sub, harmonic_zero, Rat.cast_zero, ENNReal.ofReal_zero, mul_zero]
    exact zero_le
  · calc sInf ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) ''
            {p : S × S | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2}) *
          ENNReal.ofReal (harmonic (A.ncard - 1) : ℝ)
        ≤ κ.meanCoverAfter A x₀ := κ.sInf_mul_harmonic_pred_le_meanCoverAfter hA hx₀
      _ ≤ κ.meanCoverAfter Set.univ x₀ := κ.meanCoverAfter_mono x₀ (Set.subset_univ A)
      _ = κ.meanCoverTime x₀ := (κ.meanCoverTime_eq_meanCoverAfter_univ x₀).symm
      _ ≤ ⨆ x : S, κ.meanCoverTime x := le_iSup (fun x : S ↦ κ.meanCoverTime x) x₀

/-- **Exact subset cover-time formula under constant off-diagonal hitting times.** If `A ⊆ S` is
finite, `x₀ ∈ A`, and `κ.meanHittingTime x y = μ` for all distinct `x, y ∈ A`, then
`κ.meanCoverAfter A x₀ = μ * ENNReal.ofReal (harmonic (A.ncard - 1) : ℝ)`. -/
theorem meanCoverAfter_eq_mul_harmonic_pred_of_const {A : Set S} (hA : A.Finite) {x₀ : S}
    (hx₀ : x₀ ∈ A) {μ : ℝ≥0∞} (hconst : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → κ.meanHittingTime x y = μ) :
    κ.meanCoverAfter A x₀ = μ * ENNReal.ofReal (harmonic (A.ncard - 1) : ℝ) := by
  by_cases hsub : (A \ {x₀}).Nonempty
  · have hsSup_le : sSup ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) '' (A ×ˢ A)) ≤ μ :=
      sSup_le fun _ ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ↦ h ▸ by
        dsimp only; by_cases hxy : x = y
        · rw [hxy, κ.meanHittingTime_self]; exact zero_le
        · exact (hconst x hx y hy hxy).le
    have hμ_le_sInf : μ ≤ sInf ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) ''
        {p : S × S | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2}) :=
      le_sInf fun _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, h⟩ ↦ h ▸ (hconst x hx y hy hxy).ge
    exact le_antisymm
      ((κ.meanCoverAfter_le_sSup_mul_harmonic_pred hA hx₀).trans (mul_le_mul_left hsSup_le _))
      ((mul_le_mul_left hμ_le_sInf _).trans (κ.sInf_mul_harmonic_pred_le_meanCoverAfter hA hx₀))
  · have hdiff_emp : A \ {x₀} = ∅ := Set.not_nonempty_iff_eq_empty.mp hsub
    have hcard0 : A.ncard - 1 = 0 := by
      rw [← Set.ncard_sdiff_singleton_of_mem hx₀, hdiff_emp, Set.ncard_empty]
    rw [← κ.meanCoverAfter_diff_singleton_self A x₀, hdiff_emp, κ.meanCoverAfter_empty, hcard0,
      harmonic_zero, Rat.cast_zero, ENNReal.ofReal_zero, mul_zero]

/-- **Exact global cover-time formula under constant off-diagonal hitting times.** On a finite state
space `S`, if `κ.meanHittingTime x y = μ` for all distinct `x, y : S`, then
`κ.meanCoverTime x₀ = μ * ENNReal.ofReal (harmonic (Nat.card S - 1) : ℝ)`. -/
theorem meanCoverTime_eq_mul_harmonic_pred_of_const [Finite S] (x₀ : S) {μ : ℝ≥0∞}
    (hconst : ∀ x y : S, x ≠ y → κ.meanHittingTime x y = μ) :
    κ.meanCoverTime x₀ = μ * ENNReal.ofReal (harmonic (Nat.card S - 1) : ℝ) := by
  rw [κ.meanCoverTime_eq_meanCoverAfter_univ,
    κ.meanCoverAfter_eq_mul_harmonic_pred_of_const Set.finite_univ (Set.mem_univ x₀)
      (fun x _ y _ hxy ↦ hconst x y hxy),
    Set.ncard_univ]

/-- **Finiteness of global cover time for finite irreducible Markov chains.** On a finite state
space `S` with measurable singletons, every irreducible Markov kernel `κ` satisfies
`(⨆ x : S, κ.meanCoverTime x) < ⊤`. -/
theorem iSup_meanCoverTime_lt_top_of_isIrreducible [Finite S]
    [Kernel.IsIrreducible Measure.count κ] :
    (⨆ x : S, κ.meanCoverTime x) < ⊤ := by
  have hsSup_le :
      sSup ((fun p : S × S ↦ κ.meanHittingTime p.1 p.2) '' (Set.univ ×ˢ Set.univ)) ≤
        ⨆ p : S × S, κ.meanHittingTime p.1 p.2 :=
    sSup_le fun _ ⟨p, _, hp⟩ ↦ hp ▸ le_iSup (fun q : S × S ↦ κ.meanHittingTime q.1 q.2) p
  refine lt_of_le_of_lt
    (b := (⨆ p : S × S, κ.meanHittingTime p.1 p.2) *
      ENNReal.ofReal (harmonic (Nat.card S - 1) : ℝ))
    (iSup_le fun x₀ ↦ ?_)
    (ENNReal.mul_lt_top κ.iSup_meanHittingTime_lt_top_of_isIrreducible ENNReal.ofReal_lt_top)
  rw [κ.meanCoverTime_eq_meanCoverAfter_univ, ← Set.ncard_univ]
  exact (κ.meanCoverAfter_le_sSup_mul_harmonic_pred Set.finite_univ (Set.mem_univ x₀)).trans
    (mul_le_mul_left hsSup_le _)

/-- Every state of a finite irreducible Markov chain has finite mean global cover time. -/
theorem meanCoverTime_ne_top_of_isIrreducible [Finite S]
    [Kernel.IsIrreducible Measure.count κ] (x : S) :
    κ.meanCoverTime x ≠ ⊤ :=
  ((le_iSup (fun y : S ↦ κ.meanCoverTime y) x).trans_lt
    κ.iSup_meanCoverTime_lt_top_of_isIrreducible).ne

end MatthewsBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Sharp finite two-point cover-time witness.** On any nontrivial measurable state space with
measurable singletons, there exist a Markov kernel `κ` and distinct states `a ≠ b` such that
`κ.meanCoverAfter {a, b} a = 1` and `κ.meanCoverAfter {a, b} b = 1` (attaining Matthews' exact
constant-hitting formula at `μ = 1` and `harmonic 1 = 1`). -/
theorem exists_meanCoverAfter_pair_eq_one (S : Type*) [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nontrivial S] :
    ∃ (κ : Kernel S S) (_ : IsMarkovKernel κ) (a b : S),
      a ≠ b ∧ κ.meanCoverAfter {a, b} a = 1 ∧ κ.meanCoverAfter {a, b} b = 1 := by
  obtain ⟨κ, hκ, a, b, hab, hab1, hba1, -⟩ := exists_commuteTime_eq_two S
  have hconst : ∀ x ∈ ({a, b} : Set S), ∀ y ∈ ({a, b} : Set S), x ≠ y →
      κ.meanHittingTime x y = 1 := by
    rintro x (rfl | rfl) y (rfl | rfl) hne
    · exact absurd rfl hne
    · exact hab1
    · exact hba1
    · exact absurd rfl hne
  have hcard : ({a, b} : Set S).ncard = 2 := Set.ncard_pair hab
  have heval : ∀ z ∈ ({a, b} : Set S), κ.meanCoverAfter {a, b} z = 1 := fun z hz ↦ by
    rw [κ.meanCoverAfter_eq_mul_harmonic_pred_of_const (Set.toFinite {a, b}) hz hconst, hcard]
    simp [harmonic]
  exact ⟨κ, hκ, a, b, hab, heval a (Or.inl rfl), heval b (Or.inr (Set.mem_singleton b))⟩

end Witnesses

end ProbabilityTheory.Kernel

end
