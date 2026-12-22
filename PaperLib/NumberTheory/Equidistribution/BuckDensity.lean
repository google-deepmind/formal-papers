/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

/-!
# Buck Measure Density and Buck Equidistribution Modulo One

This module develops R. C. Buck's arithmetic-progression measure density on `ℕ` and M. Paštéka's
Buck equidistribution modulo one for real sequences. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.Nat.arithProg`: the infinite arithmetic progression `{n ∈ ℕ | n ≡ r (mod d)}`.
- `PaperLib.Nat.IsBuckCover`: finite arithmetic-progression covers of `S ⊆ ℕ` of total reciprocal
  modulus weight `w`.
- `PaperLib.Nat.buckOuterDensity`: Buck's outer measure density `d*(S)` as the infimum of weights
  of finite progression covers.
- `PaperLib.Nat.IsBuckMeasurable`: Buck measurable subsets `S ⊆ ℕ` satisfying
  `d*(S) + d*(Sᶜ) = 1`.
- `PaperLib.Real.IsBuckEquidistributedModOne`: Buck equidistribution modulo one for real sequences
  `v : ℕ → ℝ`.

## Main results

- `PaperLib.Nat.buckOuterDensity_mono`, `PaperLib.Nat.buckOuterDensity_biUnion_le`,
  `PaperLib.Nat.buckOuterDensity_arithProg`, `PaperLib.Nat.buckOuterDensity_of_finite`,
  `PaperLib.Nat.buckOuterDensity_preimage_add_right`: monotonicity, finite subadditivity,
  progression evaluation, vanishing on finite sets, and right-shift invariance of `d*`.
- `PaperLib.Nat.IsBuckMeasurable.compl`, `PaperLib.Nat.IsBuckMeasurable.union`,
  `PaperLib.Nat.IsBuckMeasurable.inter`, `PaperLib.Nat.IsBuckMeasurable.sdiff`,
  `PaperLib.Nat.buckOuterDensity_biUnion_disjoint`,
  `PaperLib.Nat.isBuckMeasurable_of_disjoint_biUnion_univ`,
  `PaperLib.Nat.IsBuckMeasurable.hasAsymptoticDensity`: Boolean-algebra closure, finite disjoint
  additivity, partition forcing, and asymptotic natural density
  `ProbabilityTheory.HasAsymptoticDensity` for Buck measurable sets.
- `PaperLib.Real.isBuckEquidistributedModOne_iff_preimage_of_mem_Icc`,
  `PaperLib.Real.isBuckEquidistributedModOne_iff_partition`,
  `PaperLib.Real.isBuckEquidistributedModOne_shift_iff`,
  `PaperLib.Real.IsBuckEquidistributedModOne.isEquidistributedModOne`,
  `PaperLib.Real.not_isBuckEquidistributedModOne_const`: preimage and partition characterizations,
  shift invariance, implication to `Real.IsEquidistributedModOne`, and failure on constant
  sequences.

## References

- R. C. Buck, *The measure theoretic approach to density*, Amer. J. Math. **68** (1946), no. 4,
  560–580, doi:10.2307/2371785.
- S. K. Lo and H. Niederreiter, *Banach-Buck measure, density, and uniform distribution in rings
  of algebraic integers*, Pacific J. Math. **61** (1975), no. 1, 191–208,
  doi:10.2140/pjm.1975.61.191.
- M. Paštéka, *On Buck's measure density and uniform distribution*, Unif. Distrib. Theory **2**
  (2007), no. 1, 79–92.
- M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*, Lecture Notes in
  Mathematics 1651, Springer, 1997, doi:10.1007/bfb0093404.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Graduate
  Studies in Mathematics 163, AMS, 2015, doi:10.1090/gsm/163.
* Milan Pasteka, *On one type of ud-preserving mapping*, arXiv:2603.18121 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace PaperLib.Nat

/-! ### Arithmetic progressions in `ℕ` -/

/-- The infinite arithmetic progression `{n ∈ ℕ | n ≡ r (mod d)}` of residue `r` and modulus `d`. -/
def arithProg (r : ℤ) (d : ℕ) : Set ℕ := {n : ℕ | (n : ℤ) ≡ r [ZMOD (d : ℤ)]}

/-- Definitional unfolding of `PaperLib.Nat.arithProg`. -/
theorem arithProg_def (r : ℤ) (d : ℕ) :
    arithProg r d = {n : ℕ | (n : ℤ) ≡ r [ZMOD (d : ℤ)]} := by rfl

/-- Membership characterization for `PaperLib.Nat.arithProg`. -/
@[simp] theorem mem_arithProg_iff {r : ℤ} {d n : ℕ} :
    n ∈ arithProg r d ↔ (n : ℤ) ≡ r [ZMOD (d : ℤ)] := by rfl

/-- Natural-number congruence characterization of membership in
`PaperLib.Nat.arithProg (r : ℤ) d`. -/
theorem mem_arithProg_nat_iff {r d n : ℕ} : n ∈ arithProg (r : ℤ) d ↔ n ≡ r [MOD d] := by
  rw [mem_arithProg_iff, Int.natCast_modEq_iff]

/-- Every arithmetic progression of modulus `1` equals `Set.univ`. -/
@[simp] theorem arithProg_one (r : ℤ) : arithProg r 1 = Set.univ := by ext n; simp [Int.modEq_one]

/-- Preimage of an arithmetic progression under the right translation `n ↦ n + k`. -/
theorem preimage_add_right_arithProg (r : ℤ) (d k : ℕ) :
    (fun n : ℕ ↦ n + k) ⁻¹' arithProg r d = arithProg (r - (k : ℤ)) d := by
  ext n; simp only [Set.mem_preimage, mem_arithProg_iff, _root_.Nat.cast_add]
  exact ⟨fun h ↦ by simpa using h.sub_right (k : ℤ), fun h ↦ by simpa using h.add_right (k : ℤ)⟩

/-! ### Buck covers and Buck outer measure density -/

/-- A subset `S ⊆ ℕ` admits a Buck cover of weight `w : ℝ` if `S` is covered by finitely many
arithmetic progressions of positive moduli `D j ≥ 1` whose reciprocal moduli sum to `w`. -/
def IsBuckCover (S : Set ℕ) (w : ℝ) : Prop :=
  ∃ (k : ℕ) (r : Fin k → ℤ) (D : Fin k → ℕ),
    (∀ j, 1 ≤ D j) ∧ S ⊆ ⋃ j, arithProg (r j) (D j) ∧ w = ∑ j, (1 : ℝ) / (D j : ℝ)

/-- Definitional equality for `PaperLib.Nat.IsBuckCover`. -/
theorem isBuckCover_def (S : Set ℕ) (w : ℝ) :
    IsBuckCover S w = (∃ (k : ℕ) (r : Fin k → ℤ) (D : Fin k → ℕ),
      (∀ j, 1 ≤ D j) ∧ S ⊆ ⋃ j, arithProg (r j) (D j) ∧ w = ∑ j, (1 : ℝ) / (D j : ℝ)) := by rfl

/-- Unfolding characterization of `PaperLib.Nat.IsBuckCover`. -/
theorem isBuckCover_iff {S : Set ℕ} {w : ℝ} :
    IsBuckCover S w ↔ ∃ (k : ℕ) (r : Fin k → ℤ) (D : Fin k → ℕ),
      (∀ j, 1 ≤ D j) ∧ S ⊆ ⋃ j, arithProg (r j) (D j) ∧ w = ∑ j, (1 : ℝ) / (D j : ℝ) := by rfl

/-- Every Buck cover weight is nonnegative. -/
theorem IsBuckCover.nonneg {S : Set ℕ} {w : ℝ} (hw : IsBuckCover S w) : 0 ≤ w := by
  rcases hw with ⟨_, _, D, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma isBuckCover_one (S : Set ℕ) : IsBuckCover S 1 :=
  ⟨1, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ le_rfl, fun _ _ ↦ Set.mem_iUnion.mpr ⟨0, by simp⟩, by simp⟩

/-- The set of Buck cover weights of any `S ⊆ ℕ` is bounded below. -/
theorem bddBelow_setOf_isBuckCover (S : Set ℕ) : BddBelow {w : ℝ | IsBuckCover S w} :=
  ⟨0, fun _ hw ↦ hw.nonneg⟩

/-- Every subset `S ⊆ ℕ` admits at least one Buck cover. -/
theorem nonempty_setOf_isBuckCover (S : Set ℕ) : {w : ℝ | IsBuckCover S w}.Nonempty :=
  ⟨1, isBuckCover_one S⟩

/-- Buck's outer measure density `d*(S)` of `S ⊆ ℕ`, defined as the infimum of weights of finite
covers of `S` by arithmetic progressions of positive modulus. -/
noncomputable def buckOuterDensity (S : Set ℕ) : ℝ := sInf {w : ℝ | IsBuckCover S w}

/-- Definitional unfolding of `PaperLib.Nat.buckOuterDensity`. -/
theorem buckOuterDensity_def (S : Set ℕ) :
    buckOuterDensity S = sInf {w : ℝ | IsBuckCover S w} := by rfl

/-- Buck outer measure density is nonnegative for every `S ⊆ ℕ`. -/
theorem buckOuterDensity_nonneg (S : Set ℕ) : 0 ≤ buckOuterDensity S :=
  le_csInf (nonempty_setOf_isBuckCover S) fun _ hw ↦ hw.nonneg

/-- Buck outer measure density never exceeds `1`. -/
theorem buckOuterDensity_le_one (S : Set ℕ) : buckOuterDensity S ≤ 1 :=
  csInf_le (bddBelow_setOf_isBuckCover S) (isBuckCover_one S)

/-- Any Buck cover of `S` of weight `w` bounds `buckOuterDensity S` from above by `w`. -/
theorem buckOuterDensity_le_of_isBuckCover {S : Set ℕ} {w : ℝ} (hw : IsBuckCover S w) :
    buckOuterDensity S ≤ w := csInf_le (bddBelow_setOf_isBuckCover S) hw

private lemma hasAsymptoticDensity_arithProg {d : ℕ} (hd : 1 ≤ d) (r : ℤ) :
    ProbabilityTheory.HasAsymptoticDensity (arithProg r d) (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
  set r₀ : ℕ := (r % (d : ℤ)).toNat
  have hr₀_lt : r₀ < d := by have := Int.emod_lt_of_pos r hd_pos; omega
  have hset : arithProg r d = {n : ℕ | n % d = r₀ % d} := by
    ext n; rw [mem_arithProg_iff, Int.ModEq, ← Int.toNat_of_nonneg (Int.emod_nonneg r hd_pos.ne'),
      Set.mem_ofPred_eq, _root_.Nat.mod_eq_of_lt hr₀_lt, ← Int.natCast_emod]
    exact ⟨Int.ofNat.inj, congrArg _root_.Nat.cast⟩
  exact hset ▸ ProbabilityTheory.hasAsymptoticDensity_mod (by omega) r₀

private lemma natInitialDensity_le_sum_of_subset_iUnion {k : ℕ} {S : Set ℕ}
    {A : Fin k → Set ℕ} (hsub : S ⊆ ⋃ j, A j) (N : ℕ) :
    ProbabilityTheory.natInitialDensity S N ≤
      ∑ j : Fin k, ProbabilityTheory.natInitialDensity (A j) N := by
  have hcount : ProbabilityTheory.natInitialCount S N ≤
      ∑ j : Fin k, ProbabilityTheory.natInitialCount (A j) N := by
    simp only [ProbabilityTheory.natInitialCount_def]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    by_cases hn : n ∈ S
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hsub hn); rw [Set.indicator_of_mem hn, Pi.one_apply]
      exact le_trans (by simp [hj]) (Finset.single_le_sum (fun _ _ ↦ _root_.Nat.zero_le _)
        (Finset.mem_univ j))
    · simp [hn]
  simp only [ProbabilityTheory.natInitialDensity_def, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (_root_.Nat.cast_nonneg N)

private lemma le_buckOuterDensity_of_hasAsymptoticDensity {S : Set ℕ} {d : ℝ}
    (hd : ProbabilityTheory.HasAsymptoticDensity S d) : d ≤ buckOuterDensity S :=
  le_csInf (nonempty_setOf_isBuckCover S) fun _ ⟨_, r, _, hD, hsub, hw⟩ ↦ hw ▸
    le_of_tendsto_of_tendsto' hd
      (tendsto_finsetSum Finset.univ fun j _ ↦ hasAsymptoticDensity_arithProg (hD j) (r j))
      (natInitialDensity_le_sum_of_subset_iUnion hsub)

private lemma eventually_natInitialDensity_lt_buckOuterDensity_add (S : Set ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ProbabilityTheory.natInitialDensity S N < buckOuterDensity S + ε := by
  obtain ⟨_, ⟨k, r, D, hD, hsub, rfl⟩, hw_lt⟩ := exists_lt_of_csInf_lt
    (nonempty_setOf_isBuckCover S) (lt_add_of_pos_right (buckOuterDensity S) (half_pos hε))
  have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ hasAsymptoticDensity_arithProg (hD j) (r j)
  filter_upwards [hsum.eventually (gt_mem_nhds
    (lt_add_of_pos_right (∑ j : Fin k, (1 : ℝ) / (D j : ℝ)) (half_pos hε)))] with N hN
  linarith [natInitialDensity_le_sum_of_subset_iUnion hsub N]

/-- The Buck outer measure density of the empty set is `0`. -/
@[simp] theorem buckOuterDensity_empty : buckOuterDensity ∅ = 0 :=
  le_antisymm (buckOuterDensity_le_of_isBuckCover
    ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, Set.empty_subset _, by simp⟩)
    (buckOuterDensity_nonneg ∅)

/-- The Buck outer measure density of `Set.univ` is `1`. -/
@[simp] theorem buckOuterDensity_univ : buckOuterDensity Set.univ = 1 :=
  le_antisymm (buckOuterDensity_le_one Set.univ)
    (le_buckOuterDensity_of_hasAsymptoticDensity ProbabilityTheory.hasAsymptoticDensity_univ)

/-- Monotonicity of `PaperLib.Nat.buckOuterDensity` with respect to set inclusion. -/
@[gcongr]
theorem buckOuterDensity_mono {S T : Set ℕ} (h : S ⊆ T) :
    buckOuterDensity S ≤ buckOuterDensity T :=
  le_csInf (nonempty_setOf_isBuckCover T) fun _ ⟨k, r, D, hD, hsub, hw⟩ ↦
    buckOuterDensity_le_of_isBuckCover ⟨k, r, D, hD, h.trans hsub, hw⟩

private lemma IsBuckCover.union {S T : Set ℕ} {w₁ w₂ : ℝ}
    (h₁ : IsBuckCover S w₁) (h₂ : IsBuckCover T w₂) : IsBuckCover (S ∪ T) (w₁ + w₂) := by
  rcases h₁ with ⟨k₁, r₁, D₁, hD₁, hsub₁, rfl⟩; rcases h₂ with ⟨k₂, r₂, D₂, hD₂, hsub₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.addCases r₁ r₂, Fin.addCases D₁ D₂,
    fun j ↦ Fin.addCases (fun i ↦ by simp [hD₁]) (fun i ↦ by simp [hD₂]) j, ?_, ?_⟩
  · rintro n (hn | hn)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub₁ hn)
      exact Set.mem_iUnion.mpr ⟨Fin.castAdd k₂ i, by simpa using hi⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub₂ hn)
      exact Set.mem_iUnion.mpr ⟨Fin.natAdd k₁ i, by simpa using hi⟩
  · rw [Fin.sum_univ_add]; simp

/-- Binary subadditivity of `PaperLib.Nat.buckOuterDensity`. -/
theorem buckOuterDensity_union_le (S T : Set ℕ) :
    buckOuterDensity (S ∪ T) ≤ buckOuterDensity S + buckOuterDensity T := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨w₁, hw₁, h₁⟩ := exists_lt_of_csInf_lt (nonempty_setOf_isBuckCover S)
    (lt_add_of_pos_right (buckOuterDensity S) (half_pos hε))
  obtain ⟨w₂, hw₂, h₂⟩ := exists_lt_of_csInf_lt (nonempty_setOf_isBuckCover T)
    (lt_add_of_pos_right (buckOuterDensity T) (half_pos hε))
  linarith [buckOuterDensity_le_of_isBuckCover (hw₁.union hw₂)]

/-- Subadditivity of `PaperLib.Nat.buckOuterDensity` over finite indexed unions (`Finset`). -/
theorem buckOuterDensity_biUnion_le {ι : Type*} (t : Finset ι) (A : ι → Set ℕ) :
    buckOuterDensity (⋃ i ∈ t, A i) ≤ ∑ i ∈ t, buckOuterDensity (A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (buckOuterDensity_union_le _ _).trans (add_le_add_right ih _)

/-- Subadditivity of `PaperLib.Nat.buckOuterDensity` over finite types (`Fintype`). -/
theorem buckOuterDensity_iUnion_le {ι : Type*} [Fintype ι] (A : ι → Set ℕ) :
    buckOuterDensity (⋃ i, A i) ≤ ∑ i, buckOuterDensity (A i) := by
  simpa using buckOuterDensity_biUnion_le Finset.univ A

/-- Every arithmetic progression of modulus `d ≥ 1` has Buck outer measure density `1 / d`. -/
theorem buckOuterDensity_arithProg {d : ℕ} (hd : 1 ≤ d) (r : ℤ) :
    buckOuterDensity (arithProg r d) = 1 / (d : ℝ) :=
  le_antisymm (buckOuterDensity_le_of_isBuckCover
    ⟨1, fun _ ↦ r, fun _ ↦ d, fun _ ↦ hd, fun _ hn ↦ Set.mem_iUnion.mpr ⟨0, hn⟩, by simp⟩)
    (le_buckOuterDensity_of_hasAsymptoticDensity (hasAsymptoticDensity_arithProg hd r))

/-- Every singleton `{n} ⊆ ℕ` has Buck outer measure density `0`. -/
theorem buckOuterDensity_singleton (n : ℕ) : buckOuterDensity {n} = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (buckOuterDensity_nonneg {n})
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hsub : ({n} : Set ℕ) ⊆ arithProg (n : ℤ) (m + 1) := fun k hk ↦ by
    rw [Set.mem_singleton_iff.mp hk, mem_arithProg_iff]
  have hle := (buckOuterDensity_mono hsub).trans_eq (buckOuterDensity_arithProg (by omega) (n : ℤ))
  have hlt : 1 / ((m + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity)]; have hm' := (div_lt_iff₀ hε).mp hm; push_cast; nlinarith
  linarith

/-- Every finite subset `S ⊆ ℕ` has Buck outer measure density `0`. -/
theorem buckOuterDensity_of_finite {S : Set ℕ} (hS : S.Finite) : buckOuterDensity S = 0 := by
  refine le_antisymm ?_ (buckOuterDensity_nonneg S)
  have hsub : S ⊆ ⋃ n ∈ hS.toFinset, ({n} : Set ℕ) := fun n hn ↦
    Set.mem_iUnion₂.mpr ⟨n, hS.mem_toFinset.mpr hn, rfl⟩
  exact (buckOuterDensity_mono hsub).trans
    ((buckOuterDensity_biUnion_le hS.toFinset _).trans_eq (by simp [buckOuterDensity_singleton]))

/-- Right-shift preimage invariance of `PaperLib.Nat.buckOuterDensity`. -/
theorem buckOuterDensity_preimage_add_right (S : Set ℕ) (k : ℕ) :
    buckOuterDensity ((fun n : ℕ ↦ n + k) ⁻¹' S) = buckOuterDensity S := by
  refine le_antisymm (le_csInf (nonempty_setOf_isBuckCover S) fun w ⟨m, r, D, hD, hsub, hw⟩ ↦ ?_)
    (le_csInf (nonempty_setOf_isBuckCover _) fun w ⟨m, r, D, hD, hsub, hw⟩ ↦ ?_)
  · refine buckOuterDensity_le_of_isBuckCover ⟨m, fun j ↦ r j - (k : ℤ), D, hD, fun n hn ↦ ?_, hw⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hsub hn)
    exact Set.mem_iUnion.mpr ⟨j, by simpa [← preimage_add_right_arithProg] using hj⟩
  · have hcov : S ⊆ Set.Iio k ∪ ⋃ j, arithProg (r j + (k : ℤ)) (D j) := fun n hn ↦ by
      rcases lt_or_ge n k with hnk | hkn
      · exact Or.inl hnk
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp
          (hsub (show n - k + k ∈ S by rwa [_root_.Nat.sub_add_cancel hkn]))
        rw [mem_arithProg_iff, Int.ofNat_sub hkn] at hj
        exact Or.inr (Set.mem_iUnion.mpr ⟨j, by simpa using hj.add_right (k : ℤ)⟩)
    have h1 : buckOuterDensity (Set.Iio k) = 0 := buckOuterDensity_of_finite (Set.finite_Iio k)
    have h2 : buckOuterDensity (⋃ j, arithProg (r j + (k : ℤ)) (D j)) ≤ w :=
      buckOuterDensity_le_of_isBuckCover ⟨m, fun j ↦ r j + (k : ℤ), D, hD, Subset.rfl, hw⟩
    linarith [(buckOuterDensity_mono hcov).trans (buckOuterDensity_union_le _ _)]

/-! ### Periodic sets and Buck measurable subsets of `ℕ` -/

private def IsPeriodicSet (P : Set ℕ) : Prop := ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, n + M ∈ P ↔ n ∈ P

private lemma IsPeriodicSet.compl {P : Set ℕ} : IsPeriodicSet P → IsPeriodicSet Pᶜ :=
  fun ⟨M, hM, hper⟩ ↦ ⟨M, hM, fun n ↦ not_iff_not.mpr (hper n)⟩

private lemma mem_periodic_add_mul {P : Set ℕ} {M : ℕ} (hper : ∀ n : ℕ, n + M ∈ P ↔ n ∈ P)
    (n q : ℕ) : n + q * M ∈ P ↔ n ∈ P := by
  induction q with
  | zero => simp
  | succ q ih => rw [_root_.Nat.succ_mul, ← _root_.Nat.add_assoc, hper, ih]

private lemma IsPeriodicSet.union {P Q : Set ℕ} :
    IsPeriodicSet P → IsPeriodicSet Q → IsPeriodicSet (P ∪ Q) := by
  rintro ⟨M₁, hM₁, hper₁⟩ ⟨M₂, hM₂, hper₂⟩
  refine ⟨M₁ * M₂, _root_.Nat.mul_pos hM₁ hM₂,
    fun n ↦ or_congr ?_ (mem_periodic_add_mul hper₂ n M₁)⟩
  rw [_root_.Nat.mul_comm]; exact mem_periodic_add_mul hper₁ n M₂

private lemma IsPeriodicSet.sdiff {P Q : Set ℕ}
    (hP : IsPeriodicSet P) (hQ : IsPeriodicSet Q) : IsPeriodicSet (P \ Q) := by
  have heq : P \ Q = (Pᶜ ∪ Q)ᶜ := by ext; simp
  exact heq ▸ (hP.compl.union hQ).compl

private lemma isPeriodicSet_arithProg {d : ℕ} (hd : 1 ≤ d) (r : ℤ) :
    IsPeriodicSet (arithProg r d) := by
  refine ⟨d, hd, fun n ↦ ?_⟩; simp only [mem_arithProg_iff, _root_.Nat.cast_add]
  have hd0 : (n : ℤ) + (d : ℤ) ≡ (n : ℤ) [ZMOD (d : ℤ)] := by simp [Int.ModEq]
  exact ⟨hd0.symm.trans, hd0.trans⟩

private lemma isPeriodicSet_iUnion_fin {k : ℕ} {A : Fin k → Set ℕ}
    (hA : ∀ j, IsPeriodicSet (A j)) : IsPeriodicSet (⋃ j, A j) := by
  have hbi : ∀ t : Finset (Fin k), IsPeriodicSet (⋃ j ∈ t, A j) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, le_rfl, fun _ ↦ by simp⟩
    | insert a s _ ih => rw [Finset.set_biUnion_insert]; exact (hA a).union ih
  simpa using hbi Finset.univ

private lemma buckOuterDensity_periodic_eq {P : Set ℕ} {M : ℕ} (hM : 1 ≤ M)
    (hper : ∀ n : ℕ, n + M ∈ P ↔ n ∈ P) :
    buckOuterDensity P = (ProbabilityTheory.natInitialCount P M : ℝ) / (M : ℝ) := by
  classical
  let F : Finset ℕ := (Finset.range M).filter (· ∈ P)
  rw [ProbabilityTheory.natInitialCount_eq_card_filter]
  have hmem_mod : ∀ n : ℕ, n ∈ P ↔ n % M ∈ P := fun n ↦ by
    conv_lhs => rw [← _root_.Nat.mod_add_div n M, _root_.Nat.mul_comm]
    exact mem_periodic_add_mul hper (n % M) (n / M)
  have hP_mod : P = ⋃ r ∈ F, {n : ℕ | n % M = r % M} := by
    ext n; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hn ↦ ⟨n % M, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (_root_.Nat.mod_lt n hM), (hmem_mod n).mp hn⟩,
      (_root_.Nat.mod_eq_of_lt (_root_.Nat.mod_lt n hM)).symm⟩, ?_⟩
    rintro ⟨r, hrF, hmod⟩; obtain ⟨hrM, hrP⟩ := Finset.mem_filter.mp hrF
    rw [_root_.Nat.mod_eq_of_lt (Finset.mem_range.mp hrM)] at hmod
    exact (hmem_mod n).mpr (hmod ▸ hrP)
  have hP_ap : P = ⋃ r ∈ F, arithProg (r : ℤ) M := by
    rw [hP_mod]; ext n; simp [Int.natCast_modEq_iff, _root_.Nat.ModEq]
  have hle : buckOuterDensity P ≤ (F.card : ℝ) / (M : ℝ) := by
    rw [hP_ap]
    exact (buckOuterDensity_biUnion_le F _).trans_eq
      (by simp [buckOuterDensity_arithProg hM, div_eq_mul_inv])
  have hdisj : (F : Set ℕ).PairwiseDisjoint (fun r : ℕ ↦ {n : ℕ | n % M = r % M}) := by
    intro r₁ hr₁ r₂ hr₂ hne; rw [Function.onFun, Set.disjoint_left]; intro n hn₁ hn₂
    rw [Set.mem_ofPred_eq,
      _root_.Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)] at hn₁
    rw [Set.mem_ofPred_eq,
      _root_.Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)] at hn₂
    exact hne (hn₁.symm.trans hn₂)
  have hsum := ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint F hdisj
    (fun r _ ↦ ProbabilityTheory.hasAsymptoticDensity_mod (by omega : M ≠ 0) r)
  rw [← hP_mod] at hsum
  exact le_antisymm hle (le_buckOuterDensity_of_hasAsymptoticDensity
    (by simpa [div_eq_mul_inv] using hsum))

private lemma IsPeriodicSet.add_compl_eq_one {P : Set ℕ} :
    IsPeriodicSet P → buckOuterDensity P + buckOuterDensity Pᶜ = 1 := by
  rintro ⟨M, hM, hper⟩
  rw [buckOuterDensity_periodic_eq hM hper,
    buckOuterDensity_periodic_eq hM (fun n ↦ not_iff_not.mpr (hper n)), ← add_div]
  have hcard : (ProbabilityTheory.natInitialCount P M : ℝ) +
      (ProbabilityTheory.natInitialCount Pᶜ M : ℝ) = (M : ℝ) := by
    exact_mod_cast ProbabilityTheory.natInitialCount_add_compl P M
  rw [hcard, div_self (_root_.Nat.cast_ne_zero.mpr (by omega))]

private lemma IsPeriodicSet.buckOuterDensity_union_disjoint {P Q : Set ℕ}
    (hP : IsPeriodicSet P) (hQ : IsPeriodicSet Q) (hd : Disjoint P Q) :
    buckOuterDensity (P ∪ Q) = buckOuterDensity P + buckOuterDensity Q := by
  rcases hP with ⟨M₁, hM₁, hper₁⟩; rcases hQ with ⟨M₂, hM₂, hper₂⟩
  have hM : 1 ≤ M₁ * M₂ := _root_.Nat.mul_pos hM₁ hM₂
  have hpP : ∀ n : ℕ, n + M₁ * M₂ ∈ P ↔ n ∈ P := fun n ↦ by
    rw [_root_.Nat.mul_comm]; exact mem_periodic_add_mul hper₁ n M₂
  have hpQ : ∀ n : ℕ, n + M₁ * M₂ ∈ Q ↔ n ∈ Q := fun n ↦ mem_periodic_add_mul hper₂ n M₁
  rw [buckOuterDensity_periodic_eq hM (fun n ↦ or_congr (hpP n) (hpQ n)),
    buckOuterDensity_periodic_eq hM hpP, buckOuterDensity_periodic_eq hM hpQ, ← add_div,
    ProbabilityTheory.natInitialCount_union_disjoint hd (M₁ * M₂), _root_.Nat.cast_add]

private lemma one_le_buckOuterDensity_add_compl (S : Set ℕ) :
    1 ≤ buckOuterDensity S + buckOuterDensity Sᶜ := by
  calc (1 : ℝ) = buckOuterDensity (S ∪ Sᶜ) := by rw [Set.union_compl_self, buckOuterDensity_univ]
    _ ≤ buckOuterDensity S + buckOuterDensity Sᶜ := buckOuterDensity_union_le S Sᶜ

private lemma buckOuterDensity_le_add_sdiff {P S Q : Set ℕ} (hPS : P ⊆ S) (hSQ : S ⊆ Q) :
    buckOuterDensity S ≤ buckOuterDensity P + buckOuterDensity (Q \ P) := by
  have hsub : S ⊆ P ∪ (Q \ P) := by rw [Set.union_sdiff_cancel (hPS.trans hSQ)]; exact hSQ
  exact (buckOuterDensity_mono hsub).trans (buckOuterDensity_union_le P (Q \ P))

/-- A subset `S ⊆ ℕ` is Buck measurable if `buckOuterDensity S + buckOuterDensity Sᶜ = 1`. -/
def IsBuckMeasurable (S : Set ℕ) : Prop := buckOuterDensity S + buckOuterDensity Sᶜ = 1

/-- Definitional equality for `PaperLib.Nat.IsBuckMeasurable`. -/
theorem isBuckMeasurable_def (S : Set ℕ) :
    IsBuckMeasurable S = (buckOuterDensity S + buckOuterDensity Sᶜ = 1) := by rfl

/-- Unfolding characterization of `PaperLib.Nat.IsBuckMeasurable`. -/
theorem isBuckMeasurable_iff {S : Set ℕ} :
    IsBuckMeasurable S ↔ buckOuterDensity S + buckOuterDensity Sᶜ = 1 := by rfl

private lemma exists_periodic_superset_lt (S : Set ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Set ℕ, IsPeriodicSet Q ∧ S ⊆ Q ∧ buckOuterDensity Q < buckOuterDensity S + ε := by
  obtain ⟨_, ⟨k, r, D, hD, hsub, rfl⟩, hw_lt⟩ := exists_lt_of_csInf_lt
    (nonempty_setOf_isBuckCover S) (lt_add_of_pos_right (buckOuterDensity S) hε)
  exact ⟨⋃ j, arithProg (r j) (D j),
    isPeriodicSet_iUnion_fin fun j ↦ isPeriodicSet_arithProg (hD j) (r j), hsub,
    (buckOuterDensity_le_of_isBuckCover ⟨k, r, D, hD, Subset.rfl, rfl⟩).trans_lt hw_lt⟩

private lemma isBuckMeasurable_iff_periodic_approx {S : Set ℕ} :
    IsBuckMeasurable S ↔ ∀ δ : ℝ, 0 < δ → ∃ P Q : Set ℕ,
      IsPeriodicSet P ∧ IsPeriodicSet Q ∧ P ⊆ S ∧ S ⊆ Q ∧ buckOuterDensity (Q \ P) < δ := by
  refine ⟨fun hS δ hδ ↦ ?_, fun happrox ↦ ?_⟩
  · obtain ⟨Q, hQ_per, hSQ, hQ_lt⟩ := exists_periodic_superset_lt S (half_pos hδ)
    obtain ⟨R, hR_per, hScR, hR_lt⟩ := exists_periodic_superset_lt Sᶜ (half_pos hδ)
    set P := Rᶜ
    have hPS : P ⊆ S := Set.compl_subset_comm.mp hScR
    have hPR : buckOuterDensity P + buckOuterDensity R = 1 := by
      have h := hR_per.add_compl_eq_one; linarith
    have hQP_add : buckOuterDensity P + buckOuterDensity (Q \ P) = buckOuterDensity Q := by
      rw [← hR_per.compl.buckOuterDensity_union_disjoint (hQ_per.sdiff hR_per.compl)
        disjoint_sdiff_self_right, Set.union_sdiff_cancel (hPS.trans hSQ)]
    have hS_eq : buckOuterDensity S + buckOuterDensity Sᶜ = 1 := hS
    exact ⟨P, Q, hR_per.compl, hQ_per, hPS, hSQ, by linarith⟩
  · refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (one_le_buckOuterDensity_add_compl S)
    obtain ⟨P, Q, hP_per, _, hPS, hSQ, hQP_lt⟩ := happrox δ hδ
    linarith [buckOuterDensity_le_add_sdiff hPS hSQ,
      buckOuterDensity_mono (Set.compl_subset_compl.mpr hPS), hP_per.add_compl_eq_one]

/-- Every subset of Buck outer measure density `0` is Buck measurable. -/
theorem isBuckMeasurable_of_buckOuterDensity_eq_zero {S : Set ℕ} (hS : buckOuterDensity S = 0) :
    IsBuckMeasurable S := by
  rw [isBuckMeasurable_iff]
  linarith [one_le_buckOuterDensity_add_compl S, buckOuterDensity_le_one Sᶜ]

/-- The empty set is Buck measurable. -/
@[simp] theorem isBuckMeasurable_empty : IsBuckMeasurable ∅ :=
  isBuckMeasurable_of_buckOuterDensity_eq_zero buckOuterDensity_empty

/-- The full set `Set.univ` is Buck measurable. -/
@[simp] theorem isBuckMeasurable_univ : IsBuckMeasurable Set.univ := by
  rw [isBuckMeasurable_iff, compl_univ, buckOuterDensity_univ, buckOuterDensity_empty, add_zero]

/-- Buck measurability is closed under set complement. -/
theorem IsBuckMeasurable.compl {S : Set ℕ} (hS : IsBuckMeasurable S) : IsBuckMeasurable Sᶜ := by
  rw [isBuckMeasurable_iff] at hS ⊢; rw [compl_compl, add_comm]; exact hS

/-- A set `Sᶜ` is Buck measurable if and only if `S` is Buck measurable. -/
@[simp] theorem isBuckMeasurable_compl_iff {S : Set ℕ} : IsBuckMeasurable Sᶜ ↔ IsBuckMeasurable S :=
  ⟨fun h ↦ compl_compl S ▸ h.compl, IsBuckMeasurable.compl⟩

/-- Every arithmetic progression of modulus `d ≥ 1` is Buck measurable. -/
theorem isBuckMeasurable_arithProg {d : ℕ} (hd : 1 ≤ d) (r : ℤ) :
    IsBuckMeasurable (arithProg r d) := (isPeriodicSet_arithProg hd r).add_compl_eq_one

/-- Every finite subset of `ℕ` is Buck measurable. -/
theorem isBuckMeasurable_of_finite {S : Set ℕ} (hS : S.Finite) : IsBuckMeasurable S :=
  isBuckMeasurable_of_buckOuterDensity_eq_zero (buckOuterDensity_of_finite hS)

/-- Buck measurability is closed under binary union. -/
theorem IsBuckMeasurable.union {S T : Set ℕ}
    (hS : IsBuckMeasurable S) (hT : IsBuckMeasurable T) : IsBuckMeasurable (S ∪ T) := by
  rw [isBuckMeasurable_iff_periodic_approx] at hS hT ⊢; intro δ hδ
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hP₁S, hSQ₁, hlt₁⟩ := hS (δ / 2) (half_pos hδ)
  obtain ⟨P₂, Q₂, hP₂, hQ₂, hP₂T, hTQ₂, hlt₂⟩ := hT (δ / 2) (half_pos hδ)
  refine ⟨P₁ ∪ P₂, Q₁ ∪ Q₂, hP₁.union hP₂, hQ₁.union hQ₂,
    Set.union_subset_union hP₁S hP₂T, Set.union_subset_union hSQ₁ hTQ₂, ?_⟩
  have hdiff : (Q₁ ∪ Q₂) \ (P₁ ∪ P₂) ⊆ (Q₁ \ P₁) ∪ (Q₂ \ P₂) := fun _ ⟨hnQ, hnP⟩ ↦
    hnQ.imp (fun h₁ ↦ ⟨h₁, fun h ↦ hnP (Or.inl h)⟩) (fun h₂ ↦ ⟨h₂, fun h ↦ hnP (Or.inr h)⟩)
  linarith [(buckOuterDensity_mono hdiff).trans (buckOuterDensity_union_le _ _)]

/-- Buck measurability is closed under binary intersection. -/
theorem IsBuckMeasurable.inter {S T : Set ℕ}
    (hS : IsBuckMeasurable S) (hT : IsBuckMeasurable T) : IsBuckMeasurable (S ∩ T) := by
  have heq : S ∩ T = (Sᶜ ∪ Tᶜ)ᶜ := by ext; simp
  exact heq ▸ (hS.compl.union hT.compl).compl

/-- Buck measurability is closed under set difference. -/
theorem IsBuckMeasurable.sdiff {S T : Set ℕ}
    (hS : IsBuckMeasurable S) (hT : IsBuckMeasurable T) : IsBuckMeasurable (S \ T) :=
  hS.inter hT.compl

/-- Additivity of `PaperLib.Nat.buckOuterDensity` on disjoint Buck measurable subsets of `ℕ`. -/
theorem buckOuterDensity_union_disjoint {S T : Set ℕ} (hd : Disjoint S T)
    (hS : IsBuckMeasurable S) (hT : IsBuckMeasurable T) :
    buckOuterDensity (S ∪ T) = buckOuterDensity S + buckOuterDensity T := by
  refine le_antisymm (buckOuterDensity_union_le S T) (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  obtain ⟨P₁, Q₁, hP₁, _, hP₁S, hSQ₁, hlt₁⟩ :=
    isBuckMeasurable_iff_periodic_approx.mp hS (δ / 2) (half_pos hδ)
  obtain ⟨P₂, Q₂, hP₂, _, hP₂T, hTQ₂, hlt₂⟩ :=
    isBuckMeasurable_iff_periodic_approx.mp hT (δ / 2) (half_pos hδ)
  linarith [hP₁.buckOuterDensity_union_disjoint hP₂ (hd.mono hP₁S hP₂T),
    buckOuterDensity_mono (Set.union_subset_union hP₁S hP₂T),
    buckOuterDensity_le_add_sdiff hP₁S hSQ₁, buckOuterDensity_le_add_sdiff hP₂T hTQ₂]

/-- Buck measurability is closed under finite indexed unions (`Finset`). -/
theorem isBuckMeasurable_biUnion {ι : Type*} (t : Finset ι) {A : ι → Set ℕ}
    (hA : ∀ i ∈ t, IsBuckMeasurable (A i)) : IsBuckMeasurable (⋃ i ∈ t, A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simpa [Finset.set_biUnion_insert] using (hA a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- Finite pairwise-disjoint additivity of `PaperLib.Nat.buckOuterDensity` on Buck measurable
sets. -/
theorem buckOuterDensity_biUnion_disjoint {ι : Type*} (t : Finset ι) {A : ι → Set ℕ}
    (hd : (t : Set ι).PairwiseDisjoint A) (hA : ∀ i ∈ t, IsBuckMeasurable (A i)) :
    buckOuterDensity (⋃ i ∈ t, A i) = ∑ i ∈ t, buckOuterDensity (A i) := by
  classical
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have hcons : (⋃ i ∈ Finset.cons a s has, A i) = A a ∪ ⋃ i ∈ s, A i := by ext; simp
    have hdisj : Disjoint (A a) (⋃ i ∈ s, A i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hd (Finset.mem_cons_self a s)
        (Finset.mem_cons_of_mem hi) (ne_of_mem_of_not_mem hi has).symm
    have hms : ∀ i ∈ s, IsBuckMeasurable (A i) := fun i hi ↦ hA i (Finset.mem_cons_of_mem hi)
    rw [hcons, Finset.sum_cons, buckOuterDensity_union_disjoint hdisj
      (hA a (Finset.mem_cons_self a s)) (isBuckMeasurable_biUnion s hms),
      ih (hd.subset (Finset.subset_cons _)) hms]

/-- Buck measurability is preserved under right-shift preimages `n ↦ n + k`. -/
theorem IsBuckMeasurable.preimage_add_right {S : Set ℕ} (hS : IsBuckMeasurable S) (k : ℕ) :
    IsBuckMeasurable ((fun n : ℕ ↦ n + k) ⁻¹' S) := by
  rw [isBuckMeasurable_iff] at hS ⊢
  rwa [← Set.preimage_compl, buckOuterDensity_preimage_add_right,
    buckOuterDensity_preimage_add_right]

/-- If a finite pairwise-disjoint family `(A i)_{i ∈ t}` partitions `Set.univ` and the sum of its
Buck outer measure densities is at most `1`, then every `A i` (`i ∈ t`) is Buck measurable and the
Buck outer measure densities sum to `1`. -/
theorem isBuckMeasurable_of_disjoint_biUnion_univ {ι : Type*} (t : Finset ι) {A : ι → Set ℕ}
    (hd : (t : Set ι).PairwiseDisjoint A) (huniv : (⋃ i ∈ t, A i) = Set.univ)
    (hsum : ∑ i ∈ t, buckOuterDensity (A i) ≤ 1) :
    (∀ i ∈ t, IsBuckMeasurable (A i)) ∧ ∑ i ∈ t, buckOuterDensity (A i) = 1 := by
  classical
  have hsum_eq : ∑ i ∈ t, buckOuterDensity (A i) = 1 := le_antisymm hsum
    (by calc (1 : ℝ) = buckOuterDensity (⋃ i ∈ t, A i) := by rw [huniv, buckOuterDensity_univ]
      _ ≤ ∑ i ∈ t, buckOuterDensity (A i) := buckOuterDensity_biUnion_le t A)
  refine ⟨fun i hi ↦ ?_, hsum_eq⟩
  have hcompl : (A i)ᶜ = ⋃ j ∈ t.erase i, A j := by
    ext n; simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase]
    refine ⟨fun hni ↦ ?_, fun ⟨j, ⟨hji, hjt⟩, hnj⟩ hni ↦
      Set.disjoint_left.mp (hd hi hjt hji.symm) hni hnj⟩
    have hn_univ : n ∈ ⋃ j ∈ t, A j := by rw [huniv]; trivial
    rcases Set.mem_iUnion₂.mp hn_univ with ⟨j, hjt, hnj⟩
    exact ⟨j, ⟨fun hji ↦ hni (hji ▸ hnj), hjt⟩, hnj⟩
  refine le_antisymm ?_ (one_le_buckOuterDensity_add_compl (A i))
  rw [hcompl, ← (Finset.add_sum_erase t _ hi).trans hsum_eq]
  exact add_le_add_right (buckOuterDensity_biUnion_le _ _) _

/-- Every Buck measurable subset `S ⊆ ℕ` admits an asymptotic natural density equal to
`PaperLib.Nat.buckOuterDensity S`. -/
theorem IsBuckMeasurable.hasAsymptoticDensity {S : Set ℕ} (hS : IsBuckMeasurable S) :
    ProbabilityTheory.HasAsymptoticDensity S (buckOuterDensity S) := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff, Metric.tendsto_atTop]; intro ε hε
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_natInitialDensity_lt_buckOuterDensity_add S hε,
    eventually_natInitialDensity_lt_buckOuterDensity_add Sᶜ hε, eventually_ne_atTop 0]
    with N hSN hScN hN_ne
  have hcompl := ProbabilityTheory.natInitialDensity_compl (B := S) hN_ne
  have hmeas : buckOuterDensity S + buckOuterDensity Sᶜ = 1 := hS
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

example : IsBuckMeasurable (arithProg 0 2) ∧
    buckOuterDensity (arithProg 0 2) = 1 / 2 ∧
    ProbabilityTheory.HasAsymptoticDensity (arithProg 0 2) (1 / 2) := by
  have hm : IsBuckMeasurable (arithProg 0 2) := isBuckMeasurable_arithProg (by decide) 0
  have hd : buckOuterDensity (arithProg 0 2) = 1 / 2 := by
    rw [buckOuterDensity_arithProg (by decide) 0]; norm_num
  exact ⟨hm, hd, hd ▸ hm.hasAsymptoticDensity⟩

end PaperLib.Nat

open Real

namespace PaperLib.Real

/-! ### Buck equidistribution modulo one -/

/-- A sequence `v : ℕ → ℝ` is *Buck equidistributed modulo `1`* if for every order-connected subset
`I ⊆ [0, 1]`, the fractional-part visit set `{n ∈ ℕ | Int.fract (v n) ∈ I}` is Buck measurable with
Buck outer measure density equal to `MeasureTheory.volume.real I`. -/
def IsBuckEquidistributedModOne (v : ℕ → ℝ) : Prop :=
  ∀ I : Set ℝ, I.OrdConnected → I ⊆ Set.Icc (0 : ℝ) 1 →
    PaperLib.Nat.IsBuckMeasurable {n : ℕ | Int.fract (v n) ∈ I} ∧
      PaperLib.Nat.buckOuterDensity {n : ℕ | Int.fract (v n) ∈ I} = MeasureTheory.volume.real I

/-- Definitional equality for `PaperLib.Real.IsBuckEquidistributedModOne`. -/
theorem isBuckEquidistributedModOne_def (v : ℕ → ℝ) :
    IsBuckEquidistributedModOne v = (∀ I : Set ℝ, I.OrdConnected → I ⊆ Set.Icc (0 : ℝ) 1 →
      PaperLib.Nat.IsBuckMeasurable {n : ℕ | Int.fract (v n) ∈ I} ∧
        PaperLib.Nat.buckOuterDensity {n : ℕ | Int.fract (v n) ∈ I} =
          MeasureTheory.volume.real I) := by rfl

/-- Unfolding characterization of `PaperLib.Real.IsBuckEquidistributedModOne`. -/
theorem isBuckEquidistributedModOne_iff {v : ℕ → ℝ} :
    IsBuckEquidistributedModOne v ↔ ∀ I : Set ℝ, I.OrdConnected → I ⊆ Set.Icc (0 : ℝ) 1 →
      PaperLib.Nat.IsBuckMeasurable {n : ℕ | Int.fract (v n) ∈ I} ∧
        PaperLib.Nat.buckOuterDensity {n : ℕ | Int.fract (v n) ∈ I} =
          MeasureTheory.volume.real I := by rfl

private lemma buckOuterDensity_eq_of_null_diff {A B Z : Set ℕ}
    (hZ : PaperLib.Nat.buckOuterDensity Z = 0) (hAB : ∀ n : ℕ, n ∉ Z → (n ∈ A ↔ n ∈ B)) :
    PaperLib.Nat.buckOuterDensity B = PaperLib.Nat.buckOuterDensity A := by
  classical
  have hle : ∀ {X Y : Set ℕ}, (∀ n, n ∉ Z → n ∈ X → n ∈ Y) →
      PaperLib.Nat.buckOuterDensity X ≤ PaperLib.Nat.buckOuterDensity Y := fun {X Y} hXY ↦ by
    have h : X ⊆ Y ∪ Z := fun n hn ↦ if hZ' : n ∈ Z then .inr hZ' else .inl (hXY n hZ' hn)
    linarith [(PaperLib.Nat.buckOuterDensity_mono h).trans
      (PaperLib.Nat.buckOuterDensity_union_le Y Z)]
  exact le_antisymm (hle fun n hn ↦ (hAB n hn).mpr) (hle fun n hn ↦ (hAB n hn).mp)

private lemma buckMeasurable_and_density_congr_of_null_diff {A B Z : Set ℕ}
    (hZ : PaperLib.Nat.buckOuterDensity Z = 0) (hAB : ∀ n : ℕ, n ∉ Z → (n ∈ A ↔ n ∈ B))
    (hA : PaperLib.Nat.IsBuckMeasurable A) :
    PaperLib.Nat.IsBuckMeasurable B ∧
      PaperLib.Nat.buckOuterDensity B = PaperLib.Nat.buckOuterDensity A := by
  have hd := buckOuterDensity_eq_of_null_diff hZ hAB
  have hdc := buckOuterDensity_eq_of_null_diff (A := Aᶜ) (B := Bᶜ) hZ fun n hn ↦
    not_iff_not.mpr (hAB n hn)
  rw [PaperLib.Nat.isBuckMeasurable_iff] at hA ⊢; exact ⟨by linarith, hd⟩

private lemma volume_ne_top_of_subset_Icc_zero_one {E : Set ℝ} (hsub : E ⊆ Set.Icc (0 : ℝ) 1) :
    volume E ≠ ⊤ :=
  measure_ne_top_of_subset hsub (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- For a `[0, 1]`-valued sequence `v : ℕ → ℝ`, Buck equidistribution modulo `1` is equivalent to
requiring `v ⁻¹' I` to be Buck measurable with Buck outer measure density `volume.real I` for every
order-connected `I ⊆ [0, 1]`. -/
theorem isBuckEquidistributedModOne_iff_preimage_of_mem_Icc {v : ℕ → ℝ}
    (hv : ∀ n, v n ∈ Set.Icc (0 : ℝ) 1) :
    IsBuckEquidistributedModOne v ↔ ∀ I : Set ℝ, I.OrdConnected → I ⊆ Set.Icc (0 : ℝ) 1 →
      PaperLib.Nat.IsBuckMeasurable (v ⁻¹' I) ∧
        PaperLib.Nat.buckOuterDensity (v ⁻¹' I) = MeasureTheory.volume.real I := by
  have hagree (I : Set ℝ) (n : ℕ) (hn1 : n ∉ {k : ℕ | v k = 1}) :
      n ∈ {k : ℕ | Int.fract (v k) ∈ I} ↔ n ∈ v ⁻¹' I := by
    simp [Int.fract_eq_self.mpr ⟨(hv n).1, lt_of_le_of_ne (hv n).2 hn1⟩]
  refine ⟨fun h I hI hsub ↦ ?_, fun h I hI hsub ↦ ?_⟩
  · have h0 := (h {0} Set.ordConnected_singleton
      (Set.singleton_subset_iff.mpr ⟨le_rfl, zero_le_one⟩)).2
    rw [Measure.real, volume_singleton, ENNReal.toReal_zero] at h0
    have hsub1 : {k : ℕ | v k = 1} ⊆ {k : ℕ | Int.fract (v k) ∈ ({0} : Set ℝ)} := fun k hk ↦ by
      rw [Set.mem_ofPred_eq] at hk ⊢; simp [hk]
    have hZ := le_antisymm ((PaperLib.Nat.buckOuterDensity_mono hsub1).trans_eq h0)
      (PaperLib.Nat.buckOuterDensity_nonneg _)
    obtain ⟨hm', hd'⟩ := buckMeasurable_and_density_congr_of_null_diff hZ (hagree I)
      (h I hI hsub).1
    exact ⟨hm', hd'.trans (h I hI hsub).2⟩
  · have hZ := (h {1} Set.ordConnected_singleton
      (Set.singleton_subset_iff.mpr ⟨zero_le_one, le_rfl⟩)).2
    rw [Measure.real, volume_singleton, ENNReal.toReal_zero] at hZ
    obtain ⟨hm', hd'⟩ := buckMeasurable_and_density_congr_of_null_diff hZ
      (fun n hn ↦ (hagree I n hn).symm) (h I hI hsub).1
    exact ⟨hm', hd'.trans (h I hI hsub).2⟩

private lemma preimage_biUnion_buckDensity {v : ℕ → ℝ} {s : ℕ} {I : Fin s → Set ℝ}
    (hdisj : Pairwise (Disjoint on I)) (hord : ∀ j, (I j).OrdConnected)
    (hsub : ∀ j, I j ⊆ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ j, PaperLib.Nat.IsBuckMeasurable (v ⁻¹' I j) ∧
      PaperLib.Nat.buckOuterDensity (v ⁻¹' I j) = volume.real (I j)) (T : Finset (Fin s)) :
    PaperLib.Nat.IsBuckMeasurable (v ⁻¹' (⋃ j ∈ T, I j)) ∧
      PaperLib.Nat.buckOuterDensity (v ⁻¹' (⋃ j ∈ T, I j)) = volume.real (⋃ j ∈ T, I j) ∧
      volume.real (⋃ j ∈ T, I j) = ∑ j ∈ T, volume.real (I j) := by
  have hpre : v ⁻¹' (⋃ j ∈ T, I j) = ⋃ j ∈ T, v ⁻¹' I j := by ext; simp
  have hpd : (T : Set (Fin s)).PairwiseDisjoint (fun j ↦ v ⁻¹' I j) :=
    fun _ _ _ _ hne ↦ (hdisj hne).preimage v
  have hId : (T : Set (Fin s)).PairwiseDisjoint I := fun _ _ _ _ hne ↦ hdisj hne
  have h1 : PaperLib.Nat.buckOuterDensity (v ⁻¹' (⋃ j ∈ T, I j)) =
      ∑ j ∈ T, volume.real (I j) := by
    rw [hpre, PaperLib.Nat.buckOuterDensity_biUnion_disjoint T hpd (fun j _ ↦ (hmeas j).1)]
    exact Finset.sum_congr rfl fun j _ ↦ (hmeas j).2
  have h2 := measureReal_biUnion_finset hId (fun j _ ↦ (hord j).measurableSet)
    (fun j _ ↦ volume_ne_top_of_subset_Icc_zero_one (hsub j))
  exact ⟨hpre ▸ PaperLib.Nat.isBuckMeasurable_biUnion T fun j _ ↦ (hmeas j).1,
    h1.trans h2.symm, h2⟩

private lemma exists_uniform_Ico_partition {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℕ) (I : Fin s → Set ℝ),
      Pairwise (Disjoint on I) ∧ (∀ j, (I j).OrdConnected) ∧
      (⋃ j, I j) = Set.Ico (0 : ℝ) 1 ∧ (∀ j, I j ⊆ Set.Ico (0 : ℝ) 1) ∧
      (∀ j, volume.real (I j) < ε) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  set s : ℕ := m + 1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hinv_lt : 1 / (s : ℝ) < ε := by
    rw [div_lt_iff₀ hs_pos]; have hm' : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    have hms : (m : ℝ) < (s : ℝ) := by exact_mod_cast Nat.lt_succ_self m
    nlinarith
  let I : Fin s → Set ℝ := fun j ↦ Set.Ico ((j.val : ℝ) / (s : ℝ)) (((j.val : ℝ) + 1) / (s : ℝ))
  have hI_sub (j : Fin s) : I j ⊆ Set.Ico (0 : ℝ) 1 := fun x ⟨hx0, hx1⟩ ↦
    ⟨le_trans (by positivity) hx0,
      hx1.trans_le ((div_le_one hs_pos).mpr (by exact_mod_cast j.isLt))⟩
  have hI_vol (j : Fin s) : volume.real (I j) = 1 / (s : ℝ) := by
    rw [volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) hs_pos.le)]; ring
  refine ⟨s, I, ?_, fun _ ↦ Set.ordConnected_Ico, ?_, hI_sub, fun j ↦ (hI_vol j).trans_lt hinv_lt⟩
  · intro j₁ j₂ hne; rw [Function.onFun, Set.disjoint_left]
    intro x ⟨hj₁_lo, hj₁_hi⟩ ⟨hj₂_lo, hj₂_hi⟩
    have hn1 : j₁.val < j₂.val + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hs_pos).mp (hj₁_lo.trans_lt hj₂_hi)
    have hn2 : j₂.val < j₁.val + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hs_pos).mp (hj₂_lo.trans_lt hj₁_hi)
    exact hne (Fin.ext (by omega))
  · refine Subset.antisymm (Set.iUnion_subset hI_sub) fun x ⟨hx0, hx1⟩ ↦ ?_
    have hk_lt : ⌊x * (s : ℝ)⌋₊ < s := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
    exact Set.mem_iUnion.mpr ⟨⟨⌊x * (s : ℝ)⌋₊, hk_lt⟩,
      (div_le_iff₀ hs_pos).mpr (Nat.floor_le (by positivity)),
      (lt_div_iff₀ hs_pos).mpr (Nat.lt_floor_add_one _)⟩

private lemma buckMeasurable_and_density_of_partition_Ico {v : ℕ → ℝ}
    (hpart : ∀ ε : ℝ, 0 < ε → ∃ (s : ℕ) (I : Fin s → Set ℝ),
      Pairwise (Disjoint on I) ∧ (∀ j, (I j).OrdConnected) ∧ (⋃ j, I j) = Set.Ico (0 : ℝ) 1 ∧
      (∀ j, volume.real (I j) < ε) ∧
      ∀ j, PaperLib.Nat.IsBuckMeasurable (v ⁻¹' I j) ∧
        PaperLib.Nat.buckOuterDensity (v ⁻¹' I j) = volume.real (I j))
    {K : Set ℝ} (hK_ord : K.OrdConnected) (hK_sub_Ico : K ⊆ Set.Ico (0 : ℝ) 1) :
    PaperLib.Nat.IsBuckMeasurable (v ⁻¹' K) ∧
      PaperLib.Nat.buckOuterDensity (v ⁻¹' K) = volume.real K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  -- Step 1: Sandwich nonempty `K ⊆ [0, 1)` between `(a, b)` and `[a, b]`.
  have hK_sub_Icc : K ⊆ Set.Icc (0 : ℝ) 1 := hK_sub_Ico.trans Set.Ico_subset_Icc_self
  set a := sInf K; set b := sSup K
  have hK_Icc : K ⊆ Set.Icc a b := fun x hx ↦
    ⟨csInf_le ⟨0, fun y hy ↦ (hK_sub_Icc hy).1⟩ hx,
      le_csSup ⟨1, fun y hy ↦ (hK_sub_Icc hy).2⟩ hx⟩
  have hIoo_K : Set.Ioo a b ⊆ K := fun x ⟨hax, hxb⟩ ↦ by
    obtain ⟨u, huK, hux⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hax
    obtain ⟨w, hwK, hxw⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hxb
    exact hK_ord.out huK hwK ⟨hux.le, hxw.le⟩
  -- Step 2: Bracket `v ⁻¹' K` by inner and outer unions of `ε`-fine partition pieces.
  have happrox (ε : ℝ) (hε : 0 < ε) :
      PaperLib.Nat.buckOuterDensity (v ⁻¹' K) ≤ volume.real K + 2 * ε ∧
        volume.real K ≤ PaperLib.Nat.buckOuterDensity (v ⁻¹' K) + 2 * ε ∧
        PaperLib.Nat.buckOuterDensity (v ⁻¹' K) +
          PaperLib.Nat.buckOuterDensity (v ⁻¹' K)ᶜ ≤ 1 + 2 * ε := by
    obtain ⟨s, I, hdisj, hord, huniv, hlen, hmeas⟩ := hpart ε hε
    have hI_sub (j : Fin s) : I j ⊆ Set.Icc (0 : ℝ) 1 :=
      (Set.subset_iUnion I j).trans (huniv.le.trans Set.Ico_subset_Icc_self)
    let F_in : Finset (Fin s) := Finset.univ.filter fun j ↦ (I j).Nonempty ∧ I j ⊆ K
    let F_out : Finset (Fin s) := Finset.univ.filter fun j ↦ (I j ∩ K).Nonempty
    have hFin_sub : F_in ⊆ F_out := fun j hj ↦ by
      obtain ⟨_, hne_j, hsub_j⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rwa [Set.inter_eq_left.mpr hsub_j]⟩
    set U_in : Set ℝ := ⋃ j ∈ F_in, I j; set U_out : Set ℝ := ⋃ j ∈ F_out, I j
    have hUin_K : U_in ⊆ K := Set.iUnion₂_subset fun _ hj ↦ (Finset.mem_filter.mp hj).2.2
    have hK_Uout : K ⊆ U_out := fun x hxK ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (huniv.symm ▸ hK_sub_Ico hxK)
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨x, hj, hxK⟩⟩, hj⟩
    obtain ⟨hmeas_in, hdens_in, hsum_in⟩ :=
      preimage_biUnion_buckDensity hdisj hord hI_sub hmeas F_in
    obtain ⟨_, hdens_out, hsum_out⟩ :=
      preimage_biUnion_buckDensity hdisj hord hI_sub hmeas F_out
    have hcard1 (z : ℝ) : (Finset.univ.filter fun j ↦ z ∈ I j).card ≤ 1 :=
      Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (hdisj hne) (Finset.mem_filter.mp hj₁).2
          (Finset.mem_filter.mp hj₂).2
    have hsdiff_sub : F_out \ F_in ⊆
        (Finset.univ.filter fun j ↦ a ∈ I j) ∪ Finset.univ.filter fun j ↦ b ∈ I j :=
      fun j hj ↦ by
        obtain ⟨hj_out, hj_in⟩ := Finset.mem_sdiff.mp hj
        obtain ⟨_, x, hxI, hxK⟩ := Finset.mem_filter.mp hj_out
        obtain ⟨y, hyI, hyK⟩ := Set.not_subset.mp fun hsub_j ↦
          hj_in (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨x, hxI⟩, hsub_j⟩)
        have hy_out : y ≤ a ∨ b ≤ y := by by_contra! h; exact hyK (hIoo_K ⟨h.1, h.2⟩)
        exact Finset.mem_union.mpr (hy_out.imp
          (fun hya ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, (hord j).out hyI hxI ⟨hya, (hK_Icc hxK).1⟩⟩)
          (fun hby ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, (hord j).out hxI hyI ⟨(hK_Icc hxK).2, hby⟩⟩))
    have hcard_le : (F_out \ F_in).card ≤ 2 := by
      have := (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
      have := hcard1 a; have := hcard1 b; omega
    have hdiff_le :
        PaperLib.Nat.buckOuterDensity (v ⁻¹' U_out) -
          PaperLib.Nat.buckOuterDensity (v ⁻¹' U_in) ≤ 2 * ε := by
      rw [hdens_out, hsum_out, hdens_in, hsum_in, ← Finset.sum_sdiff_eq_sub hFin_sub]
      have hc : ((F_out \ F_in).card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
      calc ∑ j ∈ F_out \ F_in, volume.real (I j)
        _ ≤ ∑ _ ∈ F_out \ F_in, ε := Finset.sum_le_sum fun j _ ↦ (hlen j).le
        _ = ((F_out \ F_in).card : ℝ) * ε := by simp
        _ ≤ 2 * ε := by nlinarith
    have hvol_in : PaperLib.Nat.buckOuterDensity (v ⁻¹' U_in) ≤ volume.real K :=
      hdens_in.trans_le (measureReal_mono hUin_K (volume_ne_top_of_subset_Icc_zero_one hK_sub_Icc))
    have hvol_out : volume.real K ≤ PaperLib.Nat.buckOuterDensity (v ⁻¹' U_out) :=
      (measureReal_mono hK_Uout (volume_ne_top_of_subset_Icc_zero_one
        (Set.iUnion₂_subset fun j _ ↦ hI_sub j))).trans_eq hdens_out.symm
    have hmeas_eq : PaperLib.Nat.buckOuterDensity (v ⁻¹' U_in) +
        PaperLib.Nat.buckOuterDensity (v ⁻¹' U_in)ᶜ = 1 := hmeas_in
    have hsub_in := PaperLib.Nat.buckOuterDensity_mono (Set.preimage_mono (f := v) hUin_K)
    have hsub_out := PaperLib.Nat.buckOuterDensity_mono (Set.preimage_mono (f := v) hK_Uout)
    have hsub_c := PaperLib.Nat.buckOuterDensity_mono
      (Set.compl_subset_compl.mpr (Set.preimage_mono (f := v) hUin_K))
    exact ⟨by linarith, by linarith, by linarith⟩
  -- Step 3: Let `ε → 0⁺` to conclude Buck measurability and density equality.
  exact ⟨le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦
      by linarith [(happrox (δ / 2) (half_pos hδ)).2.2])
    (PaperLib.Nat.one_le_buckOuterDensity_add_compl _),
    le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦
      by linarith [(happrox (δ / 2) (half_pos hδ)).1])
      (le_of_forall_pos_le_add fun δ hδ ↦
        by linarith [(happrox (δ / 2) (half_pos hδ)).2.1])⟩

/-- Partition characterization of `PaperLib.Real.IsBuckEquidistributedModOne` for `[0, 1]`-valued
sequences: `v` is Buck equidistributed modulo `1` if and only if `[0, 1)` admits arbitrarily fine
finite partitions into pairwise-disjoint order-connected intervals whose preimages under `v` are
Buck measurable with Buck outer measure density equal to their Lebesgue measure. -/
theorem isBuckEquidistributedModOne_iff_partition {v : ℕ → ℝ}
    (hv : ∀ n, v n ∈ Set.Icc (0 : ℝ) 1) :
    IsBuckEquidistributedModOne v ↔ ∀ ε : ℝ, 0 < ε → ∃ (s : ℕ) (I : Fin s → Set ℝ),
      Pairwise (Disjoint on I) ∧ (∀ j, (I j).OrdConnected) ∧ (⋃ j, I j) = Set.Ico (0 : ℝ) 1 ∧
      (∀ j, MeasureTheory.volume.real (I j) < ε) ∧
      ∀ j, PaperLib.Nat.IsBuckMeasurable (v ⁻¹' I j) ∧
        PaperLib.Nat.buckOuterDensity (v ⁻¹' I j) = MeasureTheory.volume.real (I j) := by
  rw [isBuckEquidistributedModOne_iff_preimage_of_mem_Icc hv]
  refine ⟨fun h ε hε ↦ ?_, fun hpart J hJ hJ_sub ↦ ?_⟩
  · obtain ⟨s, I, hdisj, hord, huniv, hI_sub, hlen⟩ := exists_uniform_Ico_partition hε
    exact ⟨s, I, hdisj, hord, huniv, hlen,
      fun j ↦ h (I j) (hord j) ((hI_sub j).trans Set.Ico_subset_Icc_self)⟩
  · -- Step 1: Deduce that `{n | v n = 1}` has Buck outer measure density `0`.
    have hZ_one : PaperLib.Nat.buckOuterDensity {n : ℕ | v n = 1} = 0 := by
      obtain ⟨s, I, hdisj, hord, huniv, _, hmeas⟩ := hpart 1 one_pos
      have hsub (j : Fin s) : I j ⊆ Set.Icc (0 : ℝ) 1 :=
        (Set.subset_iUnion I j).trans (huniv.le.trans Set.Ico_subset_Icc_self)
      obtain ⟨hm_u, hd_u, _⟩ := preimage_biUnion_buckDensity hdisj hord hsub hmeas Finset.univ
      have hu : (⋃ j ∈ (Finset.univ : Finset (Fin s)), I j) = Set.Ico (0 : ℝ) 1 := by
        simpa using huniv
      rw [hu] at hm_u hd_u; rw [volume_real_Ico_of_le zero_le_one, sub_zero] at hd_u
      have hsub1 : {n : ℕ | v n = 1} ⊆ (v ⁻¹' Set.Ico (0 : ℝ) 1)ᶜ :=
        fun n (hn : v n = 1) ⟨_, hlt⟩ ↦ hlt.ne hn
      have hsum_one : PaperLib.Nat.buckOuterDensity (v ⁻¹' Set.Ico (0 : ℝ) 1) +
          PaperLib.Nat.buckOuterDensity (v ⁻¹' Set.Ico (0 : ℝ) 1)ᶜ = 1 := hm_u
      linarith [PaperLib.Nat.buckOuterDensity_nonneg {n : ℕ | v n = 1},
        PaperLib.Nat.buckOuterDensity_mono hsub1]
    -- Step 2: Reduce `J ⊆ [0, 1]` to `K = J ∩ [0, 1)` up to the null set `{n | v n = 1}`.
    set K : Set ℝ := J ∩ Set.Ico (0 : ℝ) 1
    have hJK_vol : volume.real K = volume.real J := by
      conv_rhs => rw [← Set.inter_eq_left.mpr hJ_sub]
      exact measureReal_congr (EventuallyEqSet.inter EventuallyEqSet.rfl Ico_ae_eq_Icc)
    have hJK_agree (n : ℕ) (hn1 : n ∉ {k : ℕ | v k = 1}) : n ∈ v ⁻¹' K ↔ n ∈ v ⁻¹' J := by
      simp [K, (hv n).1, lt_of_le_of_ne (hv n).2 hn1]
    obtain ⟨hKm, hKd⟩ := buckMeasurable_and_density_of_partition_Ico hpart
      (hJ.inter Set.ordConnected_Ico) Set.inter_subset_right
    obtain ⟨hJm, hJd⟩ := buckMeasurable_and_density_congr_of_null_diff hZ_one hJK_agree hKm
    exact ⟨hJm, hJd.trans (hKd.trans hJK_vol)⟩

/-- Buck equidistribution modulo `1` is invariant under shifting sequence indices by `k : ℕ`. -/
theorem isBuckEquidistributedModOne_shift_iff (v : ℕ → ℝ) (k : ℕ) :
    IsBuckEquidistributedModOne (fun n ↦ v (n + k)) ↔ IsBuckEquidistributedModOne v := by
  simp only [isBuckEquidistributedModOne_iff, PaperLib.Nat.isBuckMeasurable_iff]
  refine forall₃_congr fun I _ _ ↦ ?_
  rw [← PaperLib.Nat.buckOuterDensity_preimage_add_right {n | Int.fract (v n) ∈ I} k,
    ← PaperLib.Nat.buckOuterDensity_preimage_add_right {n | Int.fract (v n) ∈ I}ᶜ k]; rfl

/-- Every sequence Buck equidistributed modulo `1` is equidistributed modulo `1` in Weyl's sense. -/
theorem IsBuckEquidistributedModOne.isEquidistributedModOne {v : ℕ → ℝ}
    (hv : IsBuckEquidistributedModOne v) : IsEquidistributedModOne v := by
  classical
  rw [isEquidistributedModOne_iff_range]; intro a b ha hab hb
  obtain ⟨hmeas, hdens⟩ := hv (Set.Icc a b) Set.ordConnected_Icc (Set.Icc_subset_Icc ha hb)
  rw [volume_real_Icc_of_le hab.le] at hdens
  have hhas := ProbabilityTheory.hasAsymptoticDensity_iff.mp (hdens ▸ hmeas.hasAsymptoticDensity)
  refine hhas.congr fun N ↦ ?_
  rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter]
  congr 2

/-- No constant sequence `n ↦ c` is Buck equidistributed modulo `1`. -/
theorem not_isBuckEquidistributedModOne_const (c : ℝ) :
    ¬ IsBuckEquidistributedModOne (fun _ ↦ c) :=
  fun h ↦ not_isEquidistributedModOne_const c h.isEquidistributedModOne

example : ¬ IsBuckEquidistributedModOne (fun _ : ℕ ↦ (1 / 3 : ℝ)) :=
  not_isBuckEquidistributedModOne_const (1 / 3)

end PaperLib.Real
