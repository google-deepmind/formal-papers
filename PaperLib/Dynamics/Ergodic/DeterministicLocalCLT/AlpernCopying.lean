module

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.NumberTheory.Real.Irrational

/-!
# Alpern Multitowers and Three-Stage Collar-and-Interior Block Copying

Reusable ergodic-theoretic copying infrastructure for multi-scale coboundary approximations and
deterministic limit theorems, following Kosloff and Volný (*Ann. Inst. H. Poincaré Probab. Statist.*
**58** (2022), 548–566): Alpern `(N, N + 1)` multitowers from Kakutani return-time towers at
threshold `N * (N + 1)` (`PaperLib.Dynamics.exists_alpernMultitower_of_isAperiodic`), three-stage
atomless collar-and-interior PMF copying on `(2 * m + 2, 2 * m + 3)` multitowers
(`PaperLib.Dynamics.exists_measurable_blockCopying_pmf_of_isAlpernMultitower`), unconditional PMF
and `IdentDistrib` block copying (`PaperLib.Dynamics.exists_measurable_blockCopying_indepFun_pmf`,
`PaperLib.Dynamics.exists_measurable_blockCopying_identDistrib`), coherent inductive multi-scale
block sequences (`PaperLib.Dynamics.exists_indep_kvBlockSeq_pmf`), and domain-authentic positive
and negative realizations (on `(ℝ, volume.restrict [0, 1))` and via
`PaperLib.Dynamics.not_exists_measurable_fair_coin_cocountable`).

## Main results

- `PaperLib.Dynamics.exists_alpernMultitower_of_isAperiodic`: Alpern `(N, N + 1)` multitower
  (`1 ≤ N`) for any aperiodic invertible finite-measure-preserving map on a countably separated
  space.
- `PaperLib.Dynamics.exists_measurable_blockCopying_pmf_of_isAlpernMultitower`: three-stage
  atomless collar-and-interior PMF copying on a `(2 * m + 2, 2 * m + 3)` Alpern multitower.
- `PaperLib.Dynamics.exists_measurable_blockCopying_indepFun_pmf`,
  `PaperLib.Dynamics.exists_measurable_blockCopying_identDistrib`: unconditional PMF and
  `IdentDistrib` block copying for all `l : ℕ` on countably separated aperiodic invertible systems.
- `PaperLib.Dynamics.exists_indep_kvBlockSeq_pmf`: inductive multi-scale block-sequence
  construction.
- `PaperLib.Dynamics.not_exists_measurable_fair_coin_cocountable`: cocountable sharpness
  counterexample (complemented by a positive realization on `(ℝ, volume.restrict [0, 1))`).

## References

- S. Alpern, *Return times and conjugates of an antiperiodic transformation*, Ergodic Theory Dynam.
  Systems **1** (1981), 135–143, doi:10.1017/S0143385700009172.
- Z. Kosloff and D. Volný, *Local limit theorem in deterministic systems*, Ann. Inst. H. Poincaré
  Probab. Statist. **58** (2022), 548–566, doi:10.1214/21-AIHP1169.
- K. Petersen, *Ergodic Theory*, CUP, 1983, doi:10.1017/CBO9780511608728.
* Wen Huang, Song Shao, Xiangdong Ye, *A counterexample on polynomial multiple convergence
  without commutativity*, arXiv:2301.12409 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace PaperLib.Dynamics

section Helpers

private lemma measurableEmbedding_iterate {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : MeasurableEmbedding f) (n : ℕ) : MeasurableEmbedding f^[n] :=
  Nat.rec MeasurableEmbedding.id (fun _ ih ↦ by simpa only [iterate_succ] using ih.comp hf) n

private lemma equiv_iterate_symm_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ)
    (x : X) : (T : X → X)^[n] ((T.symm : X → X)^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply, ih (T.symm x), T.apply_symm_apply]

private lemma equiv_symm_iterate_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ)
    (x : X) : (T.symm : X → X)^[n] ((T : X → X)^[n] x) = x := equiv_iterate_symm_apply T.symm n x

private lemma equiv_iterate_image_eq_preimage {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (n : ℕ) (B : Set X) : (T : X → X)^[n] '' B = (T.symm : X → X)^[n] ⁻¹' B := by
  ext x; exact ⟨fun ⟨y, hy, hEq⟩ ↦ hEq ▸ by simpa only [mem_preimage, equiv_symm_iterate_apply],
    fun hx ↦ ⟨(T.symm : X → X)^[n] x, hx, equiv_iterate_symm_apply T n x⟩⟩

private lemma equiv_iterate_sub_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) {h k : ℕ}
    (hk : k ≤ h) (b : X) : (T.symm : X → X)^[k] ((T : X → X)^[h] b) = (T : X → X)^[h - k] b := by
  conv_lhs => rw [← Nat.add_sub_of_le hk]; rw [iterate_add_apply, equiv_symm_iterate_apply]

private lemma measurePreserving_image_iterate {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X}
    {μ : Measure X} (hT : MeasurePreserving T μ μ) {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    μ ((T : X → X)^[n] '' B) = μ B := by
  rw [equiv_iterate_image_eq_preimage]
  exact ((hT.symm T).iterate n).measure_preimage hB.nullMeasurableSet

private lemma measurePreserving_symm_image_iterate {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X}
    {μ : Measure X} (hT : MeasurePreserving T μ μ) {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    μ ((T.symm : X → X)^[n] '' B) = μ B := measurePreserving_image_iterate (hT.symm T) hB n

private lemma image_iterate_inter_iff {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ)
    (U V W : Set X) (h : ∀ b ∈ U, b ∈ V ↔ (T : X → X)^[n] b ∈ W) :
    (T : X → X)^[n] '' (U ∩ V) = ((T : X → X)^[n] '' U) ∩ W := by
  ext x; refine ⟨fun ⟨b, ⟨hbU, hbV⟩, hEq⟩ ↦ hEq ▸ ⟨⟨b, hbU, rfl⟩, (h b hbU).mp hbV⟩, ?_⟩
  rintro ⟨⟨b, hbU, rfl⟩, hxW⟩; exact ⟨b, ⟨hbU, (h b hbU).mpr hxW⟩, rfl⟩

private lemma measurable_of_finite_singleton_preimage {X α : Type*} [MeasurableSpace X] [Finite α]
    [MeasurableSpace α] {f : X → α} (hf : ∀ a : α, MeasurableSet (f ⁻¹' {a})) : Measurable f := by
  cases nonempty_fintype α; classical
  intro s _; rw [show f ⁻¹' s = ⋃ a ∈ Finset.univ.filter (· ∈ s), f ⁻¹' {a} by ext x; simp]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ hf a

private lemma measurableSet_preimage_set_of_finite {X α : Type*} [MeasurableSpace X] [Finite α]
    {f : X → α} (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (S : Set α) : MeasurableSet (f ⁻¹' S) := by
  cases nonempty_fintype α; classical
  rw [show f ⁻¹' S = ⋃ a ∈ Finset.univ.filter (· ∈ S), f ⁻¹' {a} by ext x; simp]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ hf a

private lemma measure_inter_preimage_finset_eq_sum {X α : Type*} [MeasurableSpace X]
    {μ : Measure X} {E : Set X} (hE : MeasurableSet E) {f : X → α}
    (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (s : Finset α) :
    μ (E ∩ f ⁻¹' (s : Set α)) = ∑ a ∈ s, μ (E ∩ f ⁻¹' {a}) := by
  have hdisj : (s : Set α).PairwiseDisjoint (fun a ↦ E ∩ f ⁻¹' {a}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  rw [show E ∩ f ⁻¹' (s : Set α) = ⋃ a ∈ s, (E ∩ f ⁻¹' {a}) by ext x; simp,
    measure_biUnion_finset hdisj fun a _ ↦ hE.inter (hf a)]

private lemma measure_preimage_finset_eq_sum {X α : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → α} (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (s : Finset α) :
    μ (f ⁻¹' (s : Set α)) = ∑ a ∈ s, μ (f ⁻¹' {a}) := by
  simpa only [univ_inter] using measure_inter_preimage_finset_eq_sum MeasurableSet.univ hf s

private lemma measure_inter_preimage_set_eq_sum {X α : Type*} [MeasurableSpace X] {μ : Measure X}
    [Fintype α] {E : Set X} (hE : MeasurableSet E) {f : X → α}
    (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (S : Set α) [DecidablePred (· ∈ S)] :
    μ (E ∩ f ⁻¹' S) = ∑ a ∈ Finset.univ.filter (· ∈ S), μ (E ∩ f ⁻¹' {a}) := by
  classical rw [show E ∩ f ⁻¹' S = E ∩ f ⁻¹' ((Finset.univ.filter (· ∈ S)) : Set α) by ext x; simp,
    measure_inter_preimage_finset_eq_sum hE hf]

private lemma measure_preimage_set_eq_sum {X α : Type*} [MeasurableSpace X] {μ : Measure X}
    [Fintype α] {f : X → α} (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (S : Set α)
    [DecidablePred (· ∈ S)] : μ (f ⁻¹' S) = ∑ a ∈ Finset.univ.filter (· ∈ S), μ (f ⁻¹' {a}) := by
  simpa only [univ_inter] using measure_inter_preimage_set_eq_sum MeasurableSet.univ hf S

private lemma measurableSet_pi_singleton {X ι A : Type*} [MeasurableSpace X] [Finite ι]
    {f : ι → X → A} (hf : ∀ r a, MeasurableSet (f r ⁻¹' {a})) (w : ι → A) :
    MeasurableSet ((fun x r ↦ f r x) ⁻¹' {w}) := by
  cases nonempty_fintype ι
  rw [show (fun x r ↦ f r x) ⁻¹' {w} = ⋂ r, f r ⁻¹' {w r} by ext x; simp [funext_iff]]
  exact MeasurableSet.iInter fun r ↦ hf r (w r)

private lemma measurableSet_prod_singleton {X α β : Type*} [MeasurableSpace X] {f : X → α}
    {g : X → β} (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (hg : ∀ b, MeasurableSet (g ⁻¹' {b}))
    (p : α × β) : MeasurableSet ((fun x ↦ (f x, g x)) ⁻¹' {p}) := by
  rw [show (fun x ↦ (f x, g x)) ⁻¹' {p} = f ⁻¹' {p.1} ∩ g ⁻¹' {p.2} by ext x; simp [Prod.ext_iff]]
  exact (hf p.1).inter (hg p.2)

private noncomputable def prodWeight {A : Type*} (p : A → ℝ≥0∞) (k : ℕ) (w : Fin k → A) : ℝ≥0∞ :=
  ∏ r : Fin k, p (w r)

private lemma sum_prodWeight {A : Type*} [Fintype A] {p : A → ℝ≥0∞}
    (hp : ∑ a : A, p a = 1) (k : ℕ) : ∑ w : Fin k → A, prodWeight p k w = 1 := by
  unfold prodWeight; rw [← Fintype.prod_sum (fun (_ : Fin k) (a : A) ↦ p a)]; simp [hp]

private lemma sum_prodWeight_filter_mem {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → ℝ≥0∞} (k : ℕ) (S : Fin k → Finset A) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin k → A ↦ ∀ r, w r ∈ S r), prodWeight p k w =
      ∏ r : Fin k, ∑ a ∈ S r, p a := by
  have h1 : ∀ w : Fin k → A, (if ∀ r, w r ∈ S r then prodWeight p k w else 0) =
      ∏ r : Fin k, (if w r ∈ S r then p (w r) else 0) := fun w ↦ by
    by_cases hw : ∀ r, w r ∈ S r
    · simp [hw, prodWeight]
    · simp only [hw, ↓reduceIte]; push Not at hw; obtain ⟨r₀, hr₀⟩ := hw
      exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])).symm
  rw [Finset.sum_filter]; simp_rw [h1]
  rw [← Fintype.prod_sum (fun (r : Fin k) (a : A) ↦ if a ∈ S r then p a else 0)]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [← Finset.sum_filter]; congr 1; ext a; simp

private lemma sum_prodWeight_filter_comp {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → ℝ≥0∞} (hp : ∑ a : A, p a = 1) {n k : ℕ} (e : Fin n ↪ Fin k) (u : Fin n → A) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin k → A ↦ w ∘ e = u), prodWeight p k w =
      prodWeight p n u := by
  let S : Fin k → Finset A := fun r ↦
    if h : ∃ j : Fin n, e j = r then {u (Classical.choose h)} else Finset.univ
  have hmem : ∀ w : Fin k → A, w ∘ e = u ↔ ∀ r : Fin k, w r ∈ S r := fun w ↦ by
    refine ⟨fun hw r ↦ ?_, fun hw ↦ funext fun j ↦ ?_⟩
    · simp only [S]; split_ifs with h
      · have hval := congrFun hw (Classical.choose h)
        rw [Function.comp_apply, Classical.choose_spec h] at hval; simpa using hval
      · exact Finset.mem_univ _
    · have hj : ∃ j' : Fin n, e j' = e j := ⟨j, rfl⟩; have hmem' := hw (e j)
      simp only [S, hj, ↓reduceDIte, e.injective (Classical.choose_spec hj),
        Finset.mem_singleton] at hmem'; exact hmem'
  rw [show Finset.univ.filter (fun w : Fin k → A ↦ w ∘ e = u) =
      Finset.univ.filter (fun w : Fin k → A ↦ ∀ r : Fin k, w r ∈ S r) by ext w; simp [hmem],
    sum_prodWeight_filter_mem]
  have hterm : ∀ r : Fin k, (∑ a ∈ S r, p a) =
      if h : ∃ j : Fin n, e j = r then p (u (Classical.choose h)) else 1 := fun r ↦ by
    simp only [S]; split_ifs with h; exacts [by simp, hp]
  simp_rw [hterm]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e)) (fun r _ hr ↦ by
    have hnot : ¬ ∃ j : Fin n, e j = r := fun ⟨j, hj⟩ ↦
      hr (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩)
    simp [hnot]), Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : ∃ j' : Fin n, e j' = e j := ⟨j, rfl⟩
  exact (dite_eq_left_of_eq_true (eq_true hj)).trans
    (by rw [e.injective (Classical.choose_spec hj)])

private def glueWord {A : Type*} (m d : ℕ) (u : Fin m → A) (v : Fin d → A) (w : Fin m → A)
    (r : Fin (2 * m + d)) : A :=
  if h1 : r.val < m then u ⟨r.val, h1⟩ else if h2 : r.val < m + d then v ⟨r.val - m, by omega⟩
  else w ⟨r.val - (m + d), by omega⟩

private lemma glueWord_eq_iff {A : Type*} (m d : ℕ) (u : Fin m → A) (v : Fin d → A)
    (w : Fin m → A) (W : Fin (2 * m + d) → A) :
    glueWord m d u v w = W ↔ u = (fun r : Fin m ↦ W ⟨r.val, by omega⟩) ∧
      v = (fun r : Fin d ↦ W ⟨m + r.val, by omega⟩) ∧
      w = (fun r : Fin m ↦ W ⟨m + d + r.val, by omega⟩) := by
  refine ⟨fun h ↦ ⟨funext fun r ↦ ?_, funext fun r ↦ ?_, funext fun r ↦ ?_⟩, ?_⟩
  · simpa [glueWord, r.isLt] using congrFun h ⟨r.val, by omega⟩
  · simpa [glueWord, show ¬ m + r.val < m by omega, show m + r.val < m + d by omega] using
      congrFun h ⟨m + r.val, by omega⟩
  · simpa [glueWord, show ¬ m + d + r.val < m by omega, show ¬ m + d + r.val < m + d by omega] using
      congrFun h ⟨m + d + r.val, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩; funext r; unfold glueWord; split_ifs with h1 h2
    exacts [rfl, congrArg W (Fin.ext (by dsimp only; omega)),
      congrArg W (Fin.ext (by dsimp only; omega))]

private lemma prodWeight_glue {A : Type*} (p : A → ℝ≥0∞) (m d : ℕ) (W : Fin (2 * m + d) → A) :
    prodWeight p (2 * m + d) W = prodWeight p m (fun r : Fin m ↦ W ⟨r.val, by omega⟩) *
      prodWeight p d (fun r : Fin d ↦ W ⟨m + r.val, by omega⟩) *
      prodWeight p m (fun r : Fin m ↦ W ⟨m + d + r.val, by omega⟩) := by
  unfold prodWeight; let W' : Fin ((m + d) + m) → A := fun r ↦ W ⟨r.val, by omega⟩
  rw [Fintype.prod_equiv (finCongr (by omega : 2 * m + d = (m + d) + m)) _
    (fun r ↦ p (W' r)) (fun r ↦ by simp [W']), Fin.prod_univ_add, Fin.prod_univ_add]; rfl

private lemma prodWeight_split {A : Type*} (p : A → ℝ≥0∞) {m k : ℕ} (hk : k ≤ m + 1)
    (w : Fin (m + 1) → A) :
    prodWeight p (m + 1) w = prodWeight p k (fun r : Fin k ↦ w ⟨r.val, by omega⟩) *
      prodWeight p (m + 1 - k) (fun r : Fin (m + 1 - k) ↦ w ⟨k + r.val, by omega⟩) := by
  unfold prodWeight; let w' : Fin (k + (m + 1 - k)) → A := fun r ↦ w ⟨r.val, by omega⟩
  rw [Fintype.prod_equiv (finCongr (by omega : m + 1 = k + (m + 1 - k))) _
    (fun r ↦ p (w' r)) (fun r ↦ by simp [w']), Fin.prod_univ_add]; rfl

end Helpers

section AlpernFromKakutani

variable {X : Type*} [MeasurableSpace X]

/-- Every aperiodic invertible finite-measure-preserving transformation on a countably separated
space admits an Alpern `(N, N + 1)` multitower for every `1 ≤ N`. -/
theorem exists_alpernMultitower_of_isAperiodic [MeasurableSpace.CountablySeparated X]
    {T : X ≃ᵐ X} {μ : Measure X} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    [IsAperiodic T μ] {N : ℕ} (hN : 1 ≤ N) :
    ∃ B_N B_succ : Set X, IsAlpernMultitower T μ N B_N B_succ := by
  let K : ℕ := N * (N + 1)
  obtain ⟨S, hS_exh, hS_ret⟩ := hT.exists_isExhaustiveSet_le_firstReturnTime K
  let a : ℕ → ℕ := fun r ↦ r / N - r % N; let b : ℕ → ℕ := fun r ↦ r % N
  have hdecomp : ∀ r, K ≤ r → a r * N + b r * (N + 1) = r := fun r hr ↦ by
    have hdiv : N ≤ r / N := (Nat.le_div_iff_mul_le (by omega)).mpr
      (le_trans (Nat.mul_le_mul_left N (by omega)) hr)
    have hmod : r % N < N := Nat.mod_lt r (by omega)
    have hdm : (r / N) * N + r % N = r := by rw [mul_comm, Nat.div_add_mod]
    have : (r % N) * N ≤ (r / N) * N := Nat.mul_le_mul_right N (by omega)
    dsimp only [a, b]; rw [Nat.sub_mul, mul_add, mul_one]; omega
  let cell : ℕ → ℕ → Set X := fun r m ↦ (T : X → X)^[m] '' returnTimeSlice T S r
  have hcell_m : ∀ r m, MeasurableSet (cell r m) := fun r m ↦
    (measurableEmbedding_iterate T.measurableEmbedding m).measurableSet_image.mpr
      (measurableSet_returnTimeSlice T.measurable hS_exh.1 r)
  let B_N : Set X := ⋃ r, ⋃ (_ : K ≤ r), ⋃ i : Fin (a r), cell r (i.val * N)
  let B_succ : Set X := ⋃ r, ⋃ (_ : K ≤ r), ⋃ i : Fin (b r), cell r (a r * N + i.val * (N + 1))
  have hBN_m : MeasurableSet B_N := MeasurableSet.iUnion fun r ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hcell_m r _
  have hBs_m : MeasurableSet B_succ := MeasurableSet.iUnion fun r ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hcell_m r _
  have himg_N : ∀ j : Fin N, (T : X → X)^[j.val] '' B_N =
      ⋃ r, ⋃ (_ : K ≤ r), ⋃ i : Fin (a r), cell r (i.val * N + j.val) := fun j ↦ by
    simp only [B_N, cell, image_iUnion, ← image_comp, ← iterate_add, add_comm j.val]
  have himg_s : ∀ j : Fin (N + 1), (T : X → X)^[j.val] '' B_succ =
      ⋃ r, ⋃ (_ : K ≤ r), ⋃ i : Fin (b r), cell r (a r * N + i.val * (N + 1) + j.val) := fun j ↦ by
    simp only [B_succ, cell, image_iUnion, ← image_comp, ← iterate_add, add_comm j.val]
  have hpiece_m : ∀ p, MeasurableSet (alpernTowerPiece T N B_N B_succ p) := by
    rintro (j | j)
    exacts [(measurableEmbedding_iterate T.measurableEmbedding j.val).measurableSet_image.mpr hBN_m,
      (measurableEmbedding_iterate T.measurableEmbedding j.val).measurableSet_image.mpr hBs_m]
  have hdisj_cell : ∀ {r₁ r₂ m₁ m₂}, m₁ < r₁ → m₂ < r₂ → (r₁ ≠ r₂ ∨ m₁ ≠ m₂) →
      Disjoint (cell r₁ m₁) (cell r₂ m₂) := fun h1 h2 hne ↦
    pairwise_disjoint_kakutaniTower T.injective S
      (show (⟨_, ⟨_, h1⟩⟩ : Σ l : ℕ, Fin l) ≠ ⟨_, ⟨_, h2⟩⟩ from fun heq ↦ by
        cases heq; exact hne.elim (· rfl) (· rfl))
  have hlt_N : ∀ r, K ≤ r → ∀ (i : Fin (a r)) (j : Fin N), i.val * N + j.val < r :=
      fun r hr i _ ↦ by
    have := hdecomp r hr; have hs : (i.val + 1) * N ≤ a r * N :=
      Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.isLt); rw [Nat.add_mul, one_mul] at hs; omega
  have hlt_s : ∀ r, K ≤ r → ∀ (i : Fin (b r)) (j : Fin (N + 1)),
      a r * N + i.val * (N + 1) + j.val < r := fun r hr i _ ↦ by
    have := hdecomp r hr; have hs : (i.val + 1) * (N + 1) ≤ b r * (N + 1) :=
      Nat.mul_le_mul_right (N +
          1) (Nat.succ_le_of_lt i.isLt); rw [Nat.add_mul, one_mul] at hs; omega
  have hdisj_iU : ∀ (α β : ℕ → Type) (f : ∀ r, α r → ℕ) (g : ∀ r, β r → ℕ),
      (∀ r, K ≤ r → ∀ i, f r i < r) → (∀ r, K ≤ r → ∀ i, g r i < r) →
      (∀ r, K ≤ r → ∀ i₁ i₂, f r i₁ ≠ g r i₂) →
      Disjoint (⋃ r, ⋃ (_ : K ≤ r), ⋃ i : α r, cell r (f r i))
        (⋃ r, ⋃ (_ : K ≤ r), ⋃ i : β r, cell r (g r i)) := fun _ _ _ _ hf hg hne_idx ↦
    Set.disjoint_iUnion_left.mpr fun r₁ ↦ Set.disjoint_iUnion_left.mpr fun hr₁ ↦
      Set.disjoint_iUnion_left.mpr fun i₁ ↦ Set.disjoint_iUnion_right.mpr fun r₂ ↦
        Set.disjoint_iUnion_right.mpr fun hr₂ ↦ Set.disjoint_iUnion_right.mpr fun i₂ ↦ by
          by_cases hrr : r₁ = r₂
          · subst hrr; exact hdisj_cell (hf r₁ hr₁ i₁) (hg r₁ hr₂ i₂) (Or.inr (hne_idx _ hr₁ _ _))
          · exact hdisj_cell (hf r₁ hr₁ i₁) (hg r₂ hr₂ i₂) (Or.inl hrr)
  have hdisj_Ns : ∀ (j₁ : Fin N) (j₂ : Fin (N + 1)),
      Disjoint ((T : X → X)^[j₁.val] '' B_N) ((T : X → X)^[j₂.val] '' B_succ) := fun j₁ j₂ ↦ by
    rw [himg_N j₁, himg_s j₂]
    refine hdisj_iU _ _ _ _ (fun r hr i ↦ hlt_N r hr i j₁) (fun r hr i ↦ hlt_s r hr i j₂)
      fun r _ i₁ _ ↦ ?_
    have hs : (i₁.val + 1) * N ≤ a r * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt i₁.isLt)
    rw [Nat.add_mul, one_mul] at hs; omega
  have hdisj : Pairwise (Disjoint on alpernTowerPiece T N B_N B_succ) := by
    rintro (j₁ | j₁) (j₂ | j₂) hne
    · change Disjoint ((T : X → X)^[j₁.val] '' B_N) ((T : X → X)^[j₂.val] '' B_N)
      rw [himg_N j₁, himg_N j₂]
      refine hdisj_iU _ _ _ _ (fun r hr i ↦ hlt_N r hr i j₁) (fun r hr i ↦ hlt_N r hr i j₂)
        fun _ _ _ _ heq ↦ hne (congrArg Sum.inl (Fin.ext ?_))
      have hm := congrArg (· % N) heq
      rwa [Nat.mul_add_mod_of_lt j₁.isLt, Nat.mul_add_mod_of_lt j₂.isLt] at hm
    · exact hdisj_Ns j₁ j₂
    · exact (hdisj_Ns j₂ j₁).symm
    · change Disjoint ((T : X → X)^[j₁.val] '' B_succ) ((T : X → X)^[j₂.val] '' B_succ)
      rw [himg_s j₁, himg_s j₂]
      refine hdisj_iU _ _ _ _ (fun r hr i ↦ hlt_s r hr i j₁) (fun r hr i ↦ hlt_s r hr i j₂)
        fun _ _ i₁ i₂ heq ↦ hne (congrArg Sum.inr (Fin.ext ?_))
      have hm : (i₁.val * (N + 1) + j₁.val) % (N + 1) = (i₂.val * (N + 1) + j₂.val) % (N + 1) :=
        congrArg (· % (N + 1)) (by omega)
      rwa [Nat.mul_add_mod_of_lt j₁.isLt, Nat.mul_add_mod_of_lt j₂.isLt] at hm
  have hcov : (⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.val] '' returnTimeSlice T S p.1) ⊆
      ⋃ p : Fin N ⊕ Fin (N + 1), alpernTowerPiece T N B_N B_succ p := by
    intro x hx; rcases mem_iUnion.mp hx with ⟨⟨r, m⟩, y, hy, rfl⟩
    have hr : K ≤ r := Nat.cast_le.mp (hy.2 ▸ hS_ret y hy.1)
    have hxm : (T : X → X)^[m.val] y ∈ (T : X → X)^[m.val] '' returnTimeSlice T S r := ⟨y, hy, rfl⟩
    by_cases hm : m.val < a r * N
    · refine mem_iUnion.mpr ⟨Sum.inl ⟨m.val % N, Nat.mod_lt m.val (by omega)⟩, ?_⟩
      rw [alpernTowerPiece_inl, himg_N]; refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hr,
        mem_iUnion.mpr ⟨⟨m.val / N, (Nat.div_lt_iff_lt_mul (by omega)).mpr hm⟩, ?_⟩⟩⟩
      have hdm : (m.val / N) * N + m.val % N = m.val := by rw [mul_comm, Nat.div_add_mod]
      simpa only [cell, hdm] using hxm
    · have hd_lt : m.val - a r * N < b r * (N + 1) := by have := hdecomp r hr; omega
      refine mem_iUnion.mpr
        ⟨Sum.inr ⟨(m.val - a r * N) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩, ?_⟩
      rw [alpernTowerPiece_inr, himg_s]; refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hr,
        mem_iUnion.mpr ⟨⟨(m.val - a r * N) / (N + 1),
          (Nat.div_lt_iff_lt_mul (Nat.succ_pos N)).mpr hd_lt⟩, ?_⟩⟩⟩
      have h1 : ((m.val - a r * N) / (N + 1)) * (N + 1) + (m.val - a r * N) % (N + 1) =
          m.val - a r * N := by rw [mul_comm, Nat.div_add_mod]
      simpa only [cell, show a r * N + ((m.val - a r * N) / (N + 1)) * (N + 1) +
        (m.val - a r * N) % (N + 1) = m.val by omega] using hxm
  exact ⟨B_N, B_succ, hBN_m, hBs_m, hpiece_m, fun _ _ hij ↦ (hdisj hij).aedisjoint,
    measure_mono_null (sdiff_subset_sdiff_right hcov)
      (hT.measure_compl_iUnion_kakutaniTower_eq_zero hS_exh)⟩

end AlpernFromKakutani

section CollarCopying

variable {X : Type*} [MeasurableSpace X]

private lemma exists_measurable_indep_of_finite_fun {α β : Type*}
    {μ : Measure X} [IsAtomless μ] [IsFiniteMeasure μ] [Finite α] [Fintype β] [Nonempty β]
    {E : Set X} (hE : MeasurableSet E) {g : X → α} (hg : ∀ a, MeasurableSet (g ⁻¹' {a}))
    {p : β → ℝ≥0∞} (hp : ∑ b : β, p b = 1) :
    ∃ φ : X → β, (∀ b, MeasurableSet (φ ⁻¹' {b})) ∧
      ∀ a b, μ (E ∩ g ⁻¹' {a} ∩ φ ⁻¹' {b}) = p b * μ (E ∩ g ⁻¹' {a}) := by
  classical
  have hsplit : ∀ a : α, ∃ C : β → Set X, (∀ b, MeasurableSet (C b)) ∧
      Pairwise (Disjoint on C) ∧ (⋃ b, C b) = E ∩ g ⁻¹' {a} ∧
      ∀ b, μ (C b) = p b * μ (E ∩ g ⁻¹' {a}) := fun a ↦ by
    obtain ⟨C, hCm, hCdisj, hCun, hCmeas⟩ :=
      IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq (hE.inter (hg a)) (measure_lt_top μ _)
        Finset.univ_nonempty (show ∑ b ∈ (Finset.univ : Finset β), p b * μ (E ∩ g ⁻¹' {a}) =
          μ (E ∩ g ⁻¹' {a}) by rw [← Finset.sum_mul, hp, one_mul])
    exact ⟨C, fun b ↦ hCm b (Finset.mem_univ b), fun b₁ b₂ hne ↦
      hCdisj (Finset.mem_coe.mpr (Finset.mem_univ b₁))
        (Finset.mem_coe.mpr (Finset.mem_univ b₂)) hne, by simpa using hCun,
      fun b ↦ hCmeas b (Finset.mem_univ b)⟩
  choose C hCm hCdisj hCun hCmeas using hsplit
  have hCsub : ∀ a b, C a b ⊆ E ∩ g ⁻¹' {a} := fun a b ↦ (subset_iUnion (C a) b).trans_eq (hCun a)
  let D : β → Set X := fun b ↦ ⋃ a : α, C a b
  have hDm : ∀ b, MeasurableSet (D b) := fun b ↦ MeasurableSet.iUnion fun a ↦ hCm a b
  have hDdisj : Pairwise (Disjoint on D) := fun b₁ b₂ hne ↦
    Set.disjoint_iUnion_left.mpr fun a₁ ↦ Set.disjoint_iUnion_right.mpr fun a₂ ↦
      if ha : a₁ = a₂ then ha ▸ hCdisj a₁ hne
      else Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ha
        ((mem_singleton_iff.mp (hCsub a₁ b₁ hx₁).2).symm.trans
          (mem_singleton_iff.mp (hCsub a₂ b₂ hx₂).2))
  have hDun : (⋃ b : β, D b) = E := by
    ext x; simp only [D, mem_iUnion]; refine ⟨fun ⟨b, a, hx⟩ ↦ (hCsub a b hx).1, fun hxE ↦ ?_⟩
    rcases mem_iUnion.mp (by rw [hCun (g x)]; exact ⟨hxE, rfl⟩) with ⟨b, hxb⟩; exact ⟨b, g x, hxb⟩
  let b₀ : β := Classical.arbitrary β
  let φ : X → β := fun x ↦ if hx : ∃ b, x ∈ D b then Classical.choose hx else b₀
  have hφ_on_D : ∀ {b : β} {x : X}, x ∈ D b → φ x = b := fun {b x} hxb ↦ by
    have hex : ∃ b', x ∈ D b' := ⟨b, hxb⟩
    simp [φ, hex, show Classical.choose hex = b from by_contra fun hne ↦
      Set.disjoint_left.mp (hDdisj hne) (Classical.choose_spec hex) hxb]
  have hφ_pre : ∀ b : β, φ ⁻¹' {b} = if b = b₀ then D b₀ ∪ Eᶜ else D b := fun b ↦ by
    ext x; simp only [mem_preimage, mem_singleton_iff]
    by_cases hxE : x ∈ E
    · rcases mem_iUnion.mp (hDun.symm ▸ hxE) with ⟨b', hxb'⟩; rw [hφ_on_D hxb']
      have hiff : b' = b ↔ x ∈ D b := ⟨fun h ↦ h ▸ hxb',
        fun hxb ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hDdisj hne) hxb' hxb⟩
      split_ifs with hbb₀; exacts [by subst hbb₀; simp [hxE, hiff], hiff]
    · have hnot : ¬ ∃ b', x ∈ D b' := fun h ↦ hxE (hDun ▸ mem_iUnion.mpr h)
      rw [show φ x = b₀ by simp [φ, hnot]]; split_ifs with hbb₀
      exacts [by subst hbb₀; simp [hxE],
        ⟨fun h ↦ (hbb₀ h.symm).elim, fun hxb ↦ (hnot ⟨b, hxb⟩).elim⟩]
  refine ⟨φ, fun b ↦ ?_, fun a b ↦ ?_⟩
  · rw [hφ_pre b]; split_ifs; exacts [(hDm b₀).union hE.compl, hDm b]
  · rw [show E ∩ g ⁻¹' {a} ∩ φ ⁻¹' {b} = C a b by
      ext x; have hmemD : x ∈ E → (x ∈ φ ⁻¹' {b} ↔ x ∈ D b) := fun hxE ↦ by
        rw [hφ_pre b]; split_ifs with hbb₀; exacts [by subst hbb₀; simp [hxE], Iff.rfl]
      refine ⟨fun ⟨⟨hxE, hxg⟩, hxφ⟩ ↦ ?_, fun hxC ↦
        ⟨hCsub a b hxC, (hmemD (hCsub a b hxC).1).mpr (mem_iUnion.mpr ⟨a, hxC⟩)⟩⟩
      rcases mem_iUnion.mp ((hmemD hxE).mp hxφ) with ⟨a', hxa'⟩
      exact ((mem_singleton_iff.mp (hCsub a' b hxa').2).symm.trans (mem_singleton_iff.mp hxg)) ▸
        hxa', hCmeas a b]

private lemma measure_inter_preimage_finset_eq {α β : Type*}
    {μ : Measure X} [Finite α] {E : Set X} (hE : MeasurableSet E)
    {g : X → α} (hg : ∀ a, MeasurableSet (g ⁻¹' {a}))
    {φ : X → β} (hφ : ∀ b, MeasurableSet (φ ⁻¹' {b})) {p : β → ℝ≥0∞}
    (h : ∀ a b, μ (E ∩ g ⁻¹' {a} ∩ φ ⁻¹' {b}) = p b * μ (E ∩ g ⁻¹' {a}))
    (S : Set α) (sU : Finset β) :
    μ (E ∩ g ⁻¹' S ∩ φ ⁻¹' (sU : Set β)) = (∑ b ∈ sU, p b) * μ (E ∩ g ⁻¹' S) := by
  cases nonempty_fintype α; classical
  rw [measure_inter_preimage_finset_eq_sum (hE.inter (measurableSet_preimage_set_of_finite hg S))
    hφ sU, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [show E ∩ g ⁻¹' S ∩ φ ⁻¹' {b} = (E ∩ φ ⁻¹' {b}) ∩ g ⁻¹' S by
      ext x; simp only [mem_inter_iff]; tauto,
    measure_inter_preimage_set_eq_sum (hE.inter (hφ b)) hg S,
    measure_inter_preimage_set_eq_sum hE hg S, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [show (E ∩ φ ⁻¹' {b}) ∩ g ⁻¹' {a} = E ∩ g ⁻¹' {a} ∩ φ ⁻¹' {b} by
      ext x; simp only [mem_inter_iff]; tauto, h a b]

private lemma iterate_image_sdiff_orbitSaturation {T : X ≃ᵐ X} (Z₀ B : Set X) (n : ℕ) :
    (T : X → X)^[n] '' (B \ orbitSaturation T Z₀) =
      ((T : X → X)^[n] '' B) \ orbitSaturation T Z₀ := by
  have hpre : (T.symm : X → X)^[n] ⁻¹' orbitSaturation T Z₀ = orbitSaturation T Z₀ := by
    rw [← equiv_iterate_image_eq_preimage]
    exact Nat.rec (by simp)
      (fun _ ih ↦ by rw [iterate_succ', image_comp, ih, image_orbitSaturation]) n
  rw [equiv_iterate_image_eq_preimage, Set.preimage_sdiff, hpre, ← equiv_iterate_image_eq_preimage]

private lemma exists_strict_alpernMultitower {T : X ≃ᵐ X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) {N : ℕ} (hN : 1 ≤ N) {B_N B_succ : Set X}
    (hAlpern : IsAlpernMultitower T μ N B_N B_succ) :
    ∃ Z B_N' B_succ' : Set X, MeasurableSet Z ∧ μ Z = 0 ∧
      MeasurableSet B_N' ∧ MeasurableSet B_succ' ∧ Disjoint B_N' B_succ' ∧
      (∀ p, MeasurableSet (alpernTowerPiece T N B_N' B_succ' p)) ∧
      Pairwise (Disjoint on alpernTowerPiece T N B_N' B_succ') ∧
      (⋃ p, alpernTowerPiece T N B_N' B_succ' p) = Set.univ \ Z ∧
      Disjoint ((T : X → X)^[N] '' B_N') ((T : X → X)^[N + 1] '' B_succ') ∧
      ((T : X → X)^[N] '' B_N') ∪ ((T : X → X)^[N + 1] '' B_succ') = B_N' ∪ B_succ' := by
  obtain ⟨hBN_m, hBs_m, hAlp_part⟩ := isAlpernMultitower_iff.mp hAlpern
  obtain ⟨hP_m, hP_disj, hP_cov⟩ := isMeasurableModZeroPartition_iff.mp hAlp_part
  let P := alpernTowerPiece T N B_N B_succ
  let Z₀ : Set X := (Set.univ \ ⋃ i, P i) ∪ ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), P i ∩ P j
  have hZ₀_meas : MeasurableSet Z₀ := (MeasurableSet.univ.diff (MeasurableSet.iUnion hP_m)).union
    (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ (hP_m i).inter (hP_m j))
  have hZ₀_0 : μ Z₀ = 0 := measure_union_null hP_cov (measure_iUnion_null fun _ ↦
    measure_iUnion_null fun _ ↦ measure_iUnion_null fun hij ↦ (hP_disj hij).eq)
  let Z : Set X := orbitSaturation T Z₀
  have hZ₀_sub : Z₀ ⊆ Z := subset_orbitSaturation T Z₀
  have hZ_meas : MeasurableSet Z := measurableSet_orbitSaturation T hZ₀_meas
  have hZ_null : μ Z = 0 := by
    dsimp only [Z]; rw [orbitSaturation_def]
    exact measure_union_null
      (measure_iUnion_null fun n ↦ by rw [measurePreserving_image_iterate hT hZ₀_meas n, hZ₀_0])
      (measure_iUnion_null fun n ↦ by
        rw [measurePreserving_symm_image_iterate hT hZ₀_meas n, hZ₀_0])
  let B_N' : Set X := B_N \ Z; let B_succ' : Set X := B_succ \ Z
  let P' : Fin N ⊕ Fin (N + 1) → Set X := alpernTowerPiece T N B_N' B_succ'
  have hP'_eq : ∀ p, P' p = P p \ Z := by
    rintro (j | j)
    exacts [iterate_image_sdiff_orbitSaturation Z₀ B_N j.val,
      iterate_image_sdiff_orbitSaturation Z₀ B_succ j.val]
  have hP'_meas : ∀ p, MeasurableSet (P' p) := fun p ↦ (hP'_eq p) ▸ (hP_m p).diff hZ_meas
  have hP'_disj : Pairwise (Disjoint on P') := fun p q hpq ↦ by
    change Disjoint (P' p) (P' q); rw [hP'_eq p, hP'_eq q]
    exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 <| hZ₀_sub <| Or.inr <|
      mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hpq, hx₁.1, hx₂.1⟩⟩⟩
  have hP'_cov : (⋃ p, P' p) = Set.univ \ Z := by
    ext x; simp only [mem_iUnion, hP'_eq, Set.mem_sdiff, mem_univ, true_and]
    refine ⟨fun ⟨_, _, hxZ⟩ ↦ hxZ, fun hxZ ↦ ?_⟩
    have hxU : x ∈ ⋃ p, P p := by_contra fun hnot ↦ hxZ (hZ₀_sub (Or.inl ⟨trivial, hnot⟩))
    rcases mem_iUnion.mp hxU with ⟨p, hxp⟩; exact ⟨p, hxp, hxZ⟩
  have hBNs'_disj : Disjoint B_N' B_succ' := by
    have hd : Disjoint (P' (Sum.inl ⟨0, by omega⟩)) (P' (Sum.inr ⟨0, by omega⟩)) :=
      hP'_disj Sum.inl_ne_inr
    simpa [P', alpernTowerPiece_inl, alpernTowerPiece_inr] using hd
  have hroof_N : T '' P' (Sum.inl ⟨N - 1, by omega⟩) = (T : X → X)^[N] '' B_N' := by
    rw [show P' (Sum.inl ⟨N - 1, by omega⟩) = (T : X → X)^[N - 1] '' B_N' from rfl,
      ← image_comp, ← iterate_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hN]
  have hroof_s : T '' P' (Sum.inr ⟨N, by omega⟩) = (T : X → X)^[N + 1] '' B_succ' := by
    rw [show P' (Sum.inr ⟨N, by omega⟩) = (T : X → X)^[N] '' B_succ' from rfl,
      ← image_comp, ← iterate_succ']
  have htop_disj : Disjoint ((T : X → X)^[N] '' B_N') ((T : X → X)^[N + 1] '' B_succ') := by
    rw [← hroof_N, ← hroof_s]
    exact Set.disjoint_image_of_injective T.injective (hP'_disj Sum.inl_ne_inr)
  let Rest : Set X := (⋃ j : Fin (N - 1), P' (Sum.inl ⟨j.val + 1, by omega⟩)) ∪
    (⋃ j : Fin N, P' (Sum.inr ⟨j.val + 1, by omega⟩))
  let NonRoof : Set X := (⋃ j : Fin (N - 1), P' (Sum.inl ⟨j.val, by omega⟩)) ∪
    (⋃ j : Fin N, P' (Sum.inr ⟨j.val, by omega⟩))
  let Roof : Set X := P' (Sum.inl ⟨N - 1, by omega⟩) ∪ P' (Sum.inr ⟨N, by omega⟩)
  have hNR_cov : NonRoof ∪ Roof = Set.univ \ Z := by
    rw [← hP'_cov]; ext x; simp only [NonRoof, Roof, mem_union, mem_iUnion]; refine ⟨?_, ?_⟩
    · rintro ((⟨j, hx⟩ | ⟨j, hx⟩) | (hx | hx)) <;> exact ⟨_, hx⟩
    · rintro ⟨⟨j, hj⟩ | ⟨j, hj⟩, hx⟩
      · exact if htop : j = N - 1 then Or.inr (Or.inl (htop ▸ hx))
          else Or.inl (Or.inl ⟨⟨j, by omega⟩, hx⟩)
      · exact if htop : j = N then Or.inr (Or.inr (htop ▸ hx))
          else Or.inl (Or.inr ⟨⟨j, by omega⟩, hx⟩)
  have hBR_cov : (B_N' ∪ B_succ') ∪ Rest = Set.univ \ Z := by
    rw [← hP'_cov]; ext x; simp only [Rest, mem_union, mem_iUnion]; refine ⟨?_, ?_⟩
    · rintro ((hx | hx) | (⟨j, hx⟩ | ⟨j, hx⟩))
      exacts [⟨Sum.inl ⟨0, by omega⟩, by simpa [P'] using hx⟩,
        ⟨Sum.inr ⟨0, by omega⟩, by simpa [P'] using hx⟩, ⟨_, hx⟩, ⟨_, hx⟩]
    · rintro ⟨⟨_ | k, hj⟩ | ⟨_ | k, hj⟩, hx⟩
      exacts [Or.inl (Or.inl (by simpa [P'] using hx)), Or.inr (Or.inl ⟨⟨k, by omega⟩, hx⟩),
        Or.inl (Or.inr (by simpa [P'] using hx)), Or.inr (Or.inr ⟨⟨k, by omega⟩, hx⟩)]
  have hNR_disj : Disjoint NonRoof Roof := by
    refine Disjoint.union_left (Set.disjoint_iUnion_left.mpr fun j ↦
      Disjoint.union_right (hP'_disj fun h ↦ by
        have hv := Fin.val_eq_of_eq (Sum.inl.inj h); dsimp only at hv; omega)
        (hP'_disj Sum.inl_ne_inr))
      (Set.disjoint_iUnion_left.mpr fun j ↦ Disjoint.union_right (hP'_disj Sum.inr_ne_inl)
        (hP'_disj fun h ↦ by have hv := Fin.val_eq_of_eq (Sum.inr.inj h); dsimp only at hv; omega))
  have hBR_disj : Disjoint (B_N' ∪ B_succ') Rest := by
    rw [show B_N' = P' (Sum.inl ⟨0, by omega⟩) by simp [P'],
      show B_succ' = P' (Sum.inr ⟨0, by omega⟩) by simp [P']]
    refine Disjoint.union_left
      (Disjoint.union_right (Set.disjoint_iUnion_right.mpr fun j ↦ hP'_disj fun h ↦ by
          have hv := Fin.val_eq_of_eq (Sum.inl.inj h); dsimp only at hv; omega)
        (Set.disjoint_iUnion_right.mpr fun _ ↦ hP'_disj Sum.inl_ne_inr))
      (Disjoint.union_right (Set.disjoint_iUnion_right.mpr fun _ ↦ hP'_disj Sum.inr_ne_inl)
        (Set.disjoint_iUnion_right.mpr fun j ↦ hP'_disj fun h ↦ by
          have hv := Fin.val_eq_of_eq (Sum.inr.inj h); dsimp only at hv; omega))
  have hT_NR : T '' NonRoof = Rest := by
    simp only [NonRoof, Rest, image_union, image_iUnion, P', alpernTowerPiece_inl,
      alpernTowerPiece_inr, ← image_comp, ← iterate_succ']
  have hT_R : T '' Roof = ((T : X → X)^[N] '' B_N') ∪ ((T : X → X)^[N + 1] '' B_succ') := by
    rw [image_union, hroof_N, hroof_s]
  have hT_UZ : T '' (Set.univ \ Z) = Set.univ \ Z := by
    ext x; simp only [mem_image, Set.mem_sdiff, mem_univ, true_and]
    refine ⟨fun ⟨y, hyZ, hEq⟩ ↦ hEq ▸ fun hZ ↦ hyZ (by
        have : y ∈ T ⁻¹' Z := hZ; rwa [preimage_orbitSaturation] at this),
      fun hxZ ↦ ⟨T.symm x, fun hZ ↦ hxZ ?_, T.apply_symm_apply x⟩⟩
    have : T (T.symm x) ∈ T '' Z := ⟨T.symm x, hZ, rfl⟩
    rwa [T.apply_symm_apply, image_orbitSaturation] at this
  have hTR_disj : Disjoint Rest
      (((T : X → X)^[N] '' B_N') ∪ ((T : X → X)^[N + 1] '' B_succ')) := by
    rw [← hT_NR, ← hT_R]; exact Set.disjoint_image_of_injective T.injective hNR_disj
  have hTR_cov : (((T : X → X)^[N] '' B_N') ∪ ((T : X → X)^[N + 1] '' B_succ')) ∪ Rest =
      (B_N' ∪ B_succ') ∪ Rest := by
    rw [union_comm, ← hT_NR, ← hT_R, ← image_union, hNR_cov, hT_UZ, ← hBR_cov, hT_NR]
  refine ⟨Z, B_N', B_succ', hZ_meas, hZ_null, hBN_m.diff hZ_meas, hBs_m.diff hZ_meas, hBNs'_disj,
    hP'_meas, hP'_disj, hP'_cov, htop_disj, ext fun x ↦ ?_⟩
  exact ⟨fun hx ↦ ((Set.ext_iff.mp hTR_cov x).mp (Or.inl hx)).resolve_right
      (Set.disjoint_right.mp hTR_disj hx),
    fun hx ↦ ((Set.ext_iff.mp hTR_cov x).mpr (Or.inl hx)).resolve_right
      (Set.disjoint_left.mp hBR_disj hx)⟩

private lemma fin_sum_split_top {m d : ℕ} (φ : Fin (2 * m + d) → ℝ≥0∞) :
    ∑ j : Fin (2 * m + d), φ j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + d) ↦ j.val < m + d), φ j) +
      ∑ t : Fin m, φ ⟨2 * m + d - (t.val + 1), by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * m + d) ↦ j.val < m + d)]
  congr 1; symm
  refine Finset.sum_nbij (fun t : Fin m ↦ (⟨2 * m + d - (t.val + 1), by omega⟩ : Fin _))
    (fun t _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega)
    (fun _ _ _ _ hEq ↦ Fin.ext (by have hv := Fin.val_eq_of_eq hEq; dsimp only at hv; omega))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
  exact ⟨⟨2 * m + d - 1 - j.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
    Fin.ext (by dsimp only; omega)⟩

private def trajPair {B : Type*} (T : X ≃ᵐ X) (g : X → B) (m : ℕ) (x : X) :
    (Fin (m + 1) → B) × (Fin (2 * m + 3) → B) :=
  (fun r ↦ g ((T.symm : X → X)^[r.val] x), fun r ↦ g ((T : X → X)^[r.val] x))

private lemma exists_branch_column_word {T : X ≃ᵐ X} {μ : Measure X}
    [IsAtomless μ] [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {B A : Type*} [Finite B] [Fintype A] [Nonempty A]
    {g : X → B} {p : A → ℝ≥0∞} (hp : ∑ a : A, p a = 1) {m d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    {B' Bh : Set X} (hBh_m : MeasurableSet Bh) (hBh_ret : (T : X → X)^[2 * m + d] '' Bh ⊆ B')
    {φ_bot : X → Fin m → A} (hbot_m : ∀ u, MeasurableSet (φ_bot ⁻¹' {u}))
    (hgXi_m : ∀ v, MeasurableSet (trajPair T g m ⁻¹' {v}))
    (hbot_law : ∀ v u, μ (Bh ∩ trajPair T g m ⁻¹' {v} ∩ φ_bot ⁻¹' {u}) =
      prodWeight p m u * μ (Bh ∩ trajPair T g m ⁻¹' {v})) :
    ∃ wh : X → Fin (2 * m + d) → A, (∀ W, MeasurableSet (wh ⁻¹' {W})) ∧
      (∀ b, ∀ r : Fin m, wh b ⟨r.val, by omega⟩ = φ_bot b r) ∧
      ∀ {f : X → A},
        (∀ {y}, y ∈ B' → ∀ r : Fin m, f ((T : X → X)^[r.val] y) = φ_bot y r) →
        (∀ {b}, b ∈ Bh → ∀ r : Fin (2 * m + d), f ((T : X → X)^[r.val] b) = wh b r) →
        (∀ (j : Fin (2 * m + d)) (_ : j.val < m + d) (w : Fin (m + 1) → A) (b₀ : B),
          μ (((T : X → X)^[j.val] '' Bh) ∩
              (fun x (r : Fin (m + 1)) ↦ f ((T : X → X)^[r.val] x)) ⁻¹' {w} ∩ g ⁻¹' {b₀}) =
            prodWeight p (m + 1) w * μ (((T : X → X)^[j.val] '' Bh) ∩ g ⁻¹' {b₀})) ∧
        (∀ {k : ℕ} (_ : 1 ≤ k) (_ : k ≤ m) (w : Fin (m + 1) → A) (b₀ : B),
          μ (((T : X → X)^[2 * m + d - k] '' Bh) ∩
              (fun x (r : Fin (m + 1)) ↦ f ((T : X → X)^[r.val] x)) ⁻¹' {w} ∩ g ⁻¹' {b₀}) =
            prodWeight p k (fun r : Fin k ↦ w ⟨r.val, by omega⟩) *
              μ (((T : X → X)^[2 * m + d] '' Bh) ∩ {y : X |
                (∀ r : Fin (m + 1 - k), φ_bot y ⟨r.val, by omega⟩ = w ⟨k + r.val, by omega⟩) ∧
                  g ((T.symm : X → X)^[k] y) = b₀})) := by
  classical
  let gXi := trajPair T g m
  let g₂ := fun x ↦ ((gXi x, φ_bot x), φ_bot ((T : X → X)^[2 * m + d] x))
  have hg₂_m : ∀ c, MeasurableSet (g₂ ⁻¹' {c}) :=
    measurableSet_prod_singleton (measurableSet_prod_singleton hgXi_m hbot_m)
      fun u ↦ (T.measurable.iterate (2 * m + d)) (hbot_m u)
  obtain ⟨φ_top, htop_m, htop_law⟩ :=
    exists_measurable_indep_of_finite_fun (μ := μ) hBh_m hg₂_m (sum_prodWeight hp m)
  obtain ⟨φ_mid, hmid_m, hmid_law⟩ := exists_measurable_indep_of_finite_fun (μ := μ)
    hBh_m (measurableSet_prod_singleton hgXi_m (measurableSet_prod_singleton hbot_m htop_m))
    (sum_prodWeight hp d)
  let wh : X → Fin (2 * m + d) → A := fun b ↦ glueWord m d (φ_bot b) (φ_mid b) (φ_top b)
  have hwh_m : ∀ W, MeasurableSet (wh ⁻¹' {W}) := fun W ↦ by
    rw [show wh ⁻¹' {W} = φ_bot ⁻¹' {fun r : Fin m ↦ W ⟨r.val, by omega⟩} ∩
        φ_mid ⁻¹' {fun r : Fin d ↦ W ⟨m + r.val, by omega⟩} ∩
        φ_top ⁻¹' {fun r : Fin m ↦ W ⟨m + d + r.val, by omega⟩} by
      ext b; simp only [wh, mem_preimage, mem_singleton_iff, mem_inter_iff, glueWord_eq_iff]; tauto]
    exact ((hbot_m _).inter (hmid_m _)).inter (htop_m _)
  have hwh_law : ∀ v W, μ (Bh ∩ gXi ⁻¹' {v} ∩ wh ⁻¹' {W}) =
      prodWeight p (2 * m + d) W * μ (Bh ∩ gXi ⁻¹' {v}) := fun v W ↦ by
    let Wb : Fin m → A := fun r ↦ W ⟨r.val, by omega⟩
    let Wm : Fin d → A := fun r ↦ W ⟨m + r.val, by omega⟩
    let Wt : Fin m → A := fun r ↦ W ⟨m + d + r.val, by omega⟩
    rw [show Bh ∩ gXi ⁻¹' {v} ∩ wh ⁻¹' {W} =
        Bh ∩ (fun x ↦ (gXi x, (φ_bot x, φ_top x))) ⁻¹' {(v, (Wb, Wt))} ∩ φ_mid ⁻¹' {Wm} by
        ext b; simp only [wh, mem_inter_iff, mem_preimage, mem_singleton_iff, glueWord_eq_iff,
          Prod.mk.injEq]; tauto, hmid_law (v, (Wb, Wt)) Wm,
      show Bh ∩ (fun x ↦ (gXi x, (φ_bot x, φ_top x))) ⁻¹' {(v, (Wb, Wt))} =
        Bh ∩ g₂ ⁻¹' {c | c.1 = (v, Wb)} ∩ φ_top ⁻¹' (({Wt} : Finset (Fin m → A)) : Set _) by
        ext b; simp only [g₂, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
          Finset.coe_singleton, Prod.mk.injEq]; tauto,
      measure_inter_preimage_finset_eq hBh_m hg₂_m htop_m htop_law, Finset.sum_singleton,
      show Bh ∩ g₂ ⁻¹' {c | c.1 = (v, Wb)} = Bh ∩ gXi ⁻¹' {v} ∩ φ_bot ⁻¹' {Wb} by
        ext b; simp only [g₂, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_singleton_iff,
          Prod.mk.injEq]; tauto, hbot_law v Wb, prodWeight_glue p m d W]; ring
  refine ⟨wh, hwh_m, fun b r ↦ by simp [wh, glueWord, r.isLt], fun {f} hf_bot hf_h ↦ ⟨?_, ?_⟩⟩
  · intro j hj w b₀
    let e : Fin (m + 1) ↪ Fin (2 * m + d) := ⟨fun r ↦ ⟨j.val + r.val, by omega⟩,
      fun _ _ hEq ↦ Fin.ext (by have := Fin.val_eq_of_eq hEq; dsimp only at this; omega)⟩
    let S : Set ((Fin (m + 1) → B) × (Fin (2 * m + 3) → B)) := {v | v.2 ⟨j.val, by omega⟩ = b₀}
    let sW : Finset (Fin (2 * m + d) → A) := Finset.univ.filter (fun W ↦ W ∘ e = w)
    have hpre_lhs : (T : X → X)^[j.val] '' (Bh ∩ (gXi ⁻¹' S ∩ wh ⁻¹' (sW : Set _))) =
        ((T : X → X)^[j.val] '' Bh) ∩
          ((fun x (r : Fin (m + 1)) ↦ f ((T : X → X)^[r.val] x)) ⁻¹' {w} ∩ g ⁻¹' {b₀}) :=
      image_iterate_inter_iff T j.val Bh _ _ fun b hb ↦ by
        simp only [S, gXi, trajPair, sW, mem_inter_iff, mem_preimage, mem_ofPred_eq,
          Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_singleton_iff,
          funext_iff, Function.comp_apply, and_comm]
        exact and_congr_right' <| forall_congr' fun r ↦ by
          rw [← hf_h hb (e r), show (e r).val =
              r.val + j.val from add_comm j.val r.val, iterate_add_apply]
    have hpre_rhs : (T : X → X)^[j.val] '' (Bh ∩ gXi ⁻¹' S) =
        ((T : X → X)^[j.val] '' Bh) ∩ g ⁻¹' {b₀} :=
      image_iterate_inter_iff T j.val Bh _ _ fun _ _ ↦ Iff.rfl
    have hm₁ : MeasurableSet (Bh ∩ gXi ⁻¹' S) :=
      hBh_m.inter (measurableSet_preimage_set_of_finite hgXi_m _)
    rw [inter_assoc, ← hpre_lhs, ← inter_assoc, ← hpre_rhs, measurePreserving_image_iterate hT
        (hm₁.inter (measurableSet_preimage_set_of_finite hwh_m _)) j.val,
      measurePreserving_image_iterate hT hm₁ j.val,
      measure_inter_preimage_finset_eq hBh_m hgXi_m hwh_m hwh_law,
      sum_prodWeight_filter_comp hp e w]
  · intro k hk1 hkm w b₀
    have hf_top : ∀ {b}, b ∈ Bh → ∀ r : Fin m, f ((T : X → X)^[m + d + r.val] b) = φ_top b r :=
      fun {b} hb r ↦ by
        rw [hf_h hb ⟨m + d + r.val, by omega⟩]
        simp [wh, glueWord, show ¬ m + d + r.val < m by omega, show ¬ m + d + r.val < m +
            d by omega]
    let ePref : Fin k ↪ Fin m := ⟨fun r ↦ ⟨m - k + r.val, by omega⟩,
      fun _ _ hEq ↦ Fin.ext (by have := Fin.val_eq_of_eq hEq; dsimp only at this; omega)⟩
    let uPref : Fin k → A := fun r ↦ w ⟨r.val, by omega⟩
    let G : Set X := {y : X |
      (∀ r : Fin (m + 1 - k), φ_bot y ⟨r.val, by omega⟩ = w ⟨k + r.val, by omega⟩) ∧
      g ((T.symm : X → X)^[k] y) = b₀}
    let S₂ : Set ((((Fin (m + 1) → B) × (Fin (2 * m + 3) → B)) × (Fin m → A)) × (Fin m → A)) :=
      {c | c.1.1.2 ⟨2 * m + d - k, by omega⟩ = b₀ ∧
        ∀ r : Fin (m + 1 - k), c.2 ⟨r.val, by omega⟩ = w ⟨k + r.val, by omega⟩}
    let sPref : Finset (Fin m → A) := Finset.univ.filter (fun u ↦ u ∘ ePref = uPref)
    have hpre : (T : X → X)^[2 * m + d - k] '' (Bh ∩ (g₂ ⁻¹' S₂ ∩ φ_top ⁻¹' (sPref : Set _))) =
        ((T : X → X)^[2 * m + d - k] '' Bh) ∩
          ((fun x (r : Fin (m + 1)) ↦ f ((T : X → X)^[r.val] x)) ⁻¹' {w} ∩ g ⁻¹' {b₀}) :=
      image_iterate_inter_iff T (2 * m + d - k) Bh _ _ fun b hb ↦ by
        have hTb : (T : X → X)^[2 * m + d] b ∈ B' := hBh_ret ⟨b, hb, rfl⟩
        simp only [S₂, g₂, gXi, trajPair, sPref, uPref, mem_inter_iff, mem_preimage, mem_ofPred_eq,
          Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_singleton_iff,
          funext_iff, Function.comp_apply]
        have h1 : ∀ r : Fin (m + 1 - k),
            φ_bot ((T : X → X)^[2 * m + d] b) ⟨r.val, by omega⟩ = w ⟨k + r.val, by omega⟩ ↔
              f ((T : X → X)^[k + r.val] ((T : X →
                  X)^[2 * m + d - k] b)) = w ⟨k + r.val, by omega⟩ :=
          fun r ↦ by
            have := r.isLt; rw [← hf_bot hTb ⟨r.val, by omega⟩, ← iterate_add_apply,
              ← iterate_add_apply, show r.val + (2 * m + d) =
                  (k + r.val) + (2 * m + d - k) by omega]
        have h2 : ∀ r : Fin k, φ_top b (ePref r) = w ⟨r.val, by omega⟩ ↔
            f ((T : X → X)^[r.val] ((T : X → X)^[2 * m + d - k] b)) = w ⟨r.val, by omega⟩ :=
                fun r ↦ by
          have := r.isLt; rw [← hf_top hb (ePref r), show (ePref r).val = m - k + r.val from rfl,
            show m + d + (m - k + r.val) = r.val + (2 * m + d - k) by omega, iterate_add_apply]
        simp_rw [h1, h2]; refine ⟨fun ⟨⟨hgb, hbot⟩, htop⟩ ↦ ⟨fun r ↦ ?_, hgb⟩,
          fun ⟨hw, hgb⟩ ↦ ⟨⟨hgb, fun r ↦ hw ⟨k + r.val, by omega⟩⟩, fun r ↦ hw ⟨r.val, by omega⟩⟩⟩
        by_cases hr : r.val < k
        · exact htop ⟨r.val, hr⟩
        · have := r.isLt
          simpa [show k + (r.val - k) = r.val by omega] using hbot ⟨r.val - k, by omega⟩
    have hpush : (T : X → X)^[2 * m + d] '' (Bh ∩ g₂ ⁻¹' S₂) =
        ((T : X → X)^[2 * m + d] '' Bh) ∩ G :=
      image_iterate_inter_iff T (2 * m + d) Bh _ _ fun b _ ↦ by
        simp [S₂, G, g₂, gXi, trajPair, equiv_iterate_sub_apply T (by omega : k ≤ 2 * m + d),
          and_comm]
    have hmS : MeasurableSet (Bh ∩ g₂ ⁻¹' S₂) :=
      hBh_m.inter (measurableSet_preimage_set_of_finite hg₂_m S₂)
    rw [inter_assoc, ← hpre, ← inter_assoc, measurePreserving_image_iterate hT
        (hmS.inter (measurableSet_preimage_set_of_finite htop_m _)) (2 * m + d - k),
      measure_inter_preimage_finset_eq hBh_m hg₂_m htop_m htop_law,
      sum_prodWeight_filter_comp hp ePref uPref,
      ← measurePreserving_image_iterate hT hmS (2 * m + d), hpush]

private lemma exists_tower_observable {T : X ≃ᵐ X} {N : ℕ} {Z B_N' B_succ' : Set X}
    (hZ_meas : MeasurableSet Z)
    (hP'_meas : ∀ p, MeasurableSet (alpernTowerPiece T N B_N' B_succ' p))
    (hP'_disj : Pairwise (Disjoint on alpernTowerPiece T N B_N' B_succ'))
    (hP'_cov : (⋃ p, alpernTowerPiece T N B_N' B_succ' p) = Set.univ \ Z)
    {A : Type*} [Finite A] [Nonempty A] [MeasurableSpace A]
    {word_N : X → Fin N → A} {word_s : X → Fin (N + 1) → A}
    (hwN : ∀ W, MeasurableSet (word_N ⁻¹' {W})) (hws : ∀ W, MeasurableSet (word_s ⁻¹' {W})) :
    ∃ f : X → A, Measurable f ∧
      (∀ {b : X}, b ∈ B_N' → ∀ j : Fin N, f ((T : X → X)^[j.val] b) = word_N b j) ∧
      (∀ {b : X}, b ∈ B_succ' → ∀ j : Fin (N + 1), f ((T : X → X)^[j.val] b) = word_s b j) := by
  classical
  let P' := alpernTowerPiece T N B_N' B_succ'; let a₀ : A := Classical.arbitrary A
  let pv : Fin N ⊕ Fin (N + 1) → X → A :=
    Sum.elim (fun j x ↦ word_N ((T.symm : X → X)^[j.val] x) j)
             (fun j x ↦ word_s ((T.symm : X → X)^[j.val] x) j)
  let f : X → A := fun x ↦ if hx : ∃ p, x ∈ P' p then pv (Classical.choose hx) x else a₀
  have hf_P' : ∀ {p} {x : X}, x ∈ P' p → f x = pv p x := fun {p x} hxp ↦ by
    have hex : ∃ p', x ∈ P' p' := ⟨p, hxp⟩
    exact (dite_eq_left_of_eq_true (eq_true hex)).trans (by
      rw [show Classical.choose hex = p from by_contra fun hne ↦
        Set.disjoint_left.mp (hP'_disj hne) (Classical.choose_spec hex) hxp])
  refine ⟨f, measurable_of_finite_singleton_preimage fun a ↦ ?_, fun hb j ↦ ?_, fun hb j ↦ ?_⟩
  · have hpv : ∀ p, MeasurableSet (pv p ⁻¹' {a}) := by
      rintro (j | j); exacts [(T.symm.measurable.iterate j.val)
        (measurableSet_preimage_set_of_finite hwN {W | W j = a}),
        (T.symm.measurable.iterate j.val) (measurableSet_preimage_set_of_finite hws {W | W j = a})]
    rw [show f ⁻¹' {a} = (⋃ p, P' p ∩ pv p ⁻¹' {a}) ∪ (if a = a₀ then Z else ∅) by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion, mem_inter_iff]
      by_cases hxZ : x ∈ Z
      · have hnot : ∀ p, x ∉ P' p := fun p hxp ↦ (hP'_cov ▸ mem_iUnion.mpr ⟨p, hxp⟩).2 hxZ
        rw [show f x = a₀ from dite_eq_right_of_eq_false (eq_false fun ⟨p, hp⟩ ↦ hnot p hp)]
        split_ifs with ha
        exacts [by subst ha; simp [hnot, hxZ], ⟨fun h ↦ (ha h.symm).elim,
          fun h ↦ h.elim (fun ⟨p, hp, _⟩ ↦ (hnot p hp).elim) False.elim⟩]
      · rcases mem_iUnion.mp (by rw [hP'_cov]; exact ⟨trivial, hxZ⟩ : x ∈ ⋃ p, P' p) with ⟨p, hxp⟩
        rw [hf_P' hxp]
        have hright : x ∉ (if a = a₀ then Z else ∅) := by split_ifs <;> simp [hxZ]
        simp only [hright, or_false]; exact ⟨fun h ↦ ⟨p, hxp, h⟩, fun ⟨p', hxp', hp'⟩ ↦
          (by_contra fun hne ↦ Set.disjoint_left.mp (hP'_disj hne) hxp' hxp : p' = p) ▸ hp'⟩]
    refine (MeasurableSet.iUnion fun p ↦ (hP'_meas p).inter (hpv p)).union ?_
    split_ifs; exacts [hZ_meas, MeasurableSet.empty]
  · rw [hf_P' (p := Sum.inl j) ⟨_, hb, rfl⟩]; simp [pv, equiv_symm_iterate_apply]
  · rw [hf_P' (p := Sum.inr j) ⟨_, hb, rfl⟩]; simp [pv, equiv_symm_iterate_apply]

private lemma exists_measurable_copying_word_law
    {T : X ≃ᵐ X} {μ : Measure X} [IsAtomless μ] [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ)
    {B : Type*} [Finite B] {g : X → B} (hg_m : ∀ b : B, MeasurableSet (g ⁻¹' {b}))
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : A → ℝ≥0∞} (hp : ∑ a : A, p a = 1) {m : ℕ} {B_N B_succ : Set X}
    (hAlpern : IsAlpernMultitower T μ (2 * m + 2) B_N B_succ) :
    ∃ f : X → A, Measurable f ∧ ∀ (w : Fin (m + 1) → A) (b₀ : B),
      μ ((fun x (r : Fin (m + 1)) ↦ f ((T : X → X)^[r.val] x)) ⁻¹' {w} ∩ g ⁻¹' {b₀}) =
        prodWeight p (m + 1) w * μ (g ⁻¹' {b₀}) := by
  classical
  obtain ⟨Z, B_N', B_succ', hZ_meas, hZ_null, hBN'_meas, hBs'_meas, hBNs'_disj, hP'_meas,
    hP'_disj, hP'_cov, htop_disj, htop_eq_B'⟩ :=
    exists_strict_alpernMultitower hT (by omega : 1 ≤ 2 * m + 2) hAlpern
  let B' : Set X := B_N' ∪ B_succ'; have hB'_meas : MeasurableSet B' := hBN'_meas.union hBs'_meas
  let P' := alpernTowerPiece T (2 * m + 2) B_N' B_succ'
  have hP'_notZ : ∀ q {x}, x ∈ P' q → x ∉ Z := fun q {x} hxp ↦ (hP'_cov ▸ mem_iUnion.mpr ⟨q, hxp⟩).2
  let gXi := trajPair T g m
  have hgXi_meas : ∀ v, MeasurableSet (gXi ⁻¹' {v}) := measurableSet_prod_singleton
    (measurableSet_pi_singleton fun r b ↦ (T.symm.measurable.iterate r.val) (hg_m b))
    (measurableSet_pi_singleton fun r b ↦ (T.measurable.iterate r.val) (hg_m b))
  let g₁ := fun x ↦ (gXi x, decide (x ∈ B_N'))
  have hg₁_meas : ∀ c, MeasurableSet (g₁ ⁻¹' {c}) := measurableSet_prod_singleton hgXi_meas
    fun b ↦ by
      cases b; exacts [by convert hBN'_meas.compl using 1; ext x; simp,
        by convert hBN'_meas using 1; ext x; simp]
  obtain ⟨φ_bot, hφ_bot_meas, hφ_bot_law⟩ := exists_measurable_indep_of_finite_fun (μ := μ)
    hB'_meas hg₁_meas (p := prodWeight p m) (sum_prodWeight hp m)
  have hret_N : (T : X → X)^[2 * m + 2] '' B_N' ⊆ B' := fun _ hx ↦ by
    change _ ∈ B_N' ∪ B_succ'; rw [← htop_eq_B']; exact Or.inl hx
  have hret_s : (T : X → X)^[2 * m + 3] '' B_succ' ⊆ B' := fun _ hx ↦ by
    change _ ∈ B_N' ∪ B_succ'; rw [← htop_eq_B']; exact Or.inr hx
  have hbot_N : ∀ v u,
      μ (B_N' ∩ gXi ⁻¹' {v} ∩ φ_bot ⁻¹' {u}) = prodWeight p m u * μ (B_N' ∩ gXi ⁻¹' {v}) :=
    fun v u ↦ by
      have hEq : B' ∩ g₁ ⁻¹' {(v, true)} = B_N' ∩ gXi ⁻¹' {v} := by
        ext x; simp only [B', g₁, mem_inter_iff, mem_union, mem_preimage, mem_singleton_iff,
          Prod.mk.injEq, decide_eq_true_eq]; tauto
      simpa [hEq] using hφ_bot_law (v, true) u
  have hbot_s : ∀ v u,
      μ (B_succ' ∩ gXi ⁻¹' {v} ∩ φ_bot ⁻¹' {u}) = prodWeight p m u * μ (B_succ' ∩ gXi ⁻¹' {v}) :=
    fun v u ↦ by
      have hEq : B' ∩ g₁ ⁻¹' {(v, false)} = B_succ' ∩ gXi ⁻¹' {v} := by
        ext x; simp only [B', g₁, mem_inter_iff, mem_union, mem_preimage, mem_singleton_iff,
          Prod.mk.injEq, decide_eq_false_iff_not]
        exact ⟨fun ⟨hxB, hv, hxN⟩ ↦ ⟨hxB.resolve_left hxN, hv⟩, fun ⟨hxs, hv⟩ ↦
          ⟨Or.inr hxs, hv, fun hxN ↦ Set.disjoint_left.mp hBNs'_disj hxN hxs⟩⟩
      simpa [hEq] using hφ_bot_law (v, false) u
  obtain ⟨word_N, hword_N_m, hbot_N_eq, hlaw_N⟩ :=
    exists_branch_column_word (d := 2) hT hp le_rfl (by omega) hBN'_meas hret_N hφ_bot_meas
      hgXi_meas hbot_N
  obtain ⟨word_s, hword_s_m, hbot_s_eq, hlaw_s⟩ :=
    exists_branch_column_word (d := 3) hT hp (by omega) le_rfl hBs'_meas hret_s hφ_bot_meas
      hgXi_meas hbot_s
  obtain ⟨f, hf_meas, hf_on_N, hf_on_s⟩ :=
    exists_tower_observable hZ_meas hP'_meas hP'_disj hP'_cov hword_N_m hword_s_m
  have hf_on_bot : ∀ {y}, y ∈ B' → ∀ r : Fin m, f ((T : X → X)^[r.val] y) = φ_bot y r := by
    rintro y (hyN | hys) r
    exacts [(hf_on_N hyN ⟨r.val, by omega⟩).trans (hbot_N_eq y r),
      (hf_on_s hys ⟨r.val, by omega⟩).trans (hbot_s_eq y r)]
  obtain ⟨hnc_N, hcr_N⟩ := hlaw_N hf_on_bot hf_on_N
  obtain ⟨hnc_s, hcr_s⟩ := hlaw_s hf_on_bot hf_on_s
  refine ⟨f, hf_meas, fun w b₀ ↦ ?_⟩
  let F : X → Fin (m + 1) → A := fun x r ↦ f ((T : X → X)^[r.val] x)
  have hF_m : MeasurableSet (F ⁻¹' {w}) := measurableSet_pi_singleton
    (fun r a ↦ (T.measurable.iterate r.val) (hf_meas (measurableSet_singleton a))) w
  have hCaseB : ∀ t : Fin m,
      μ (((T : X → X)^[2 * m + 2 - (t.val + 1)] '' B_N') ∩ F ⁻¹' {w} ∩ g ⁻¹' {b₀}) +
        μ (((T : X → X)^[2 * m + 3 - (t.val + 1)] '' B_succ') ∩ F ⁻¹' {w} ∩ g ⁻¹' {b₀}) =
      prodWeight p (m + 1) w *
        (μ (((T : X → X)^[2 * m + 2 - (t.val + 1)] '' B_N') ∩ g ⁻¹' {b₀}) +
          μ (((T : X → X)^[2 * m + 3 - (t.val + 1)] '' B_succ') ∩ g ⁻¹' {b₀})) := fun t ↦ by
    let k : ℕ := t.val + 1; have hk1 : 1 ≤ k := Nat.le_add_left 1 t.val; have hkm : k ≤ m := t.isLt
    let eSuff : Fin (m + 1 - k) ↪ Fin m := ⟨fun r ↦ ⟨r.val, by omega⟩,
      fun _ _ hEq ↦ Fin.ext (by have := Fin.val_eq_of_eq hEq; dsimp only at this; omega)⟩
    let uSuff : Fin (m + 1 - k) → A := fun r ↦ w ⟨k + r.val, by omega⟩
    let G : Set X := {y : X |
      (∀ r : Fin (m + 1 - k), φ_bot y ⟨r.val, by omega⟩ = w ⟨k + r.val, by omega⟩) ∧
      g ((T.symm : X → X)^[k] y) = b₀}
    have hG_meas : MeasurableSet G :=
      (measurableSet_preimage_set_of_finite hφ_bot_meas
        {u | ∀ r : Fin (m + 1 - k), u ⟨r.val, by omega⟩ = w ⟨k + r.val, by omega⟩}).inter
        ((T.symm.measurable.iterate k) (hg_m b₀))
    have hsum_G : μ (((T : X → X)^[2 * m + 2] '' B_N') ∩ G) +
        μ (((T : X → X)^[2 * m + 3] '' B_succ') ∩ G) = μ (B' ∩ G) := by
      rw [← measure_union (htop_disj.mono inter_subset_left inter_subset_left)
          (((measurableEmbedding_iterate T.measurableEmbedding (2 * m + 3)).measurableSet_image.mpr
            hBs'_meas).inter hG_meas), ← union_inter_distrib_right]
      exact congrArg (fun S ↦ μ (S ∩ G)) htop_eq_B'
    let sSuff : Finset (Fin m → A) := Finset.univ.filter (fun u ↦ u ∘ eSuff = uSuff)
    have hB'_G : μ (B' ∩ G) = prodWeight p (m + 1 - k) uSuff *
        μ (B' ∩ g₁ ⁻¹' {c | c.1.1 ⟨k, by omega⟩ = b₀}) := by
      rw [show B' ∩ G = B' ∩ g₁ ⁻¹' {c | c.1.1 ⟨k, by omega⟩ = b₀} ∩
          φ_bot ⁻¹' (sSuff : Set (Fin m → A)) by
        ext y; simp only [G, g₁, gXi, trajPair, sSuff, eSuff, uSuff, mem_inter_iff, mem_ofPred_eq,
          mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
          Function.comp_apply]; tauto,
        measure_inter_preimage_finset_eq hB'_meas hg₁_meas hφ_bot_meas hφ_bot_law,
        sum_prodWeight_filter_comp hp eSuff uSuff]
    have hpull_B' : (T.symm : X → X)^[k] '' B' =
        P' (Sum.inl ⟨2 * m + 2 - k, by omega⟩) ∪ P' (Sum.inr ⟨2 * m + 3 - k, by omega⟩) := by
      have hsub_im : ∀ {h : ℕ} (_ : k ≤ h) (S : Set X),
          (T.symm : X → X)^[k] '' ((T : X → X)^[h] '' S) = (T : X → X)^[h - k] '' S :=
        fun hk S ↦ by rw [← image_comp]; exact image_congr fun b _ ↦ equiv_iterate_sub_apply T hk b
      dsimp only [B']
      rw [htop_eq_B'.symm, image_union, hsub_im (by omega), hsub_im (by omega)]; rfl
    have hpull : (T.symm : X → X)^[k] '' (B' ∩ g₁ ⁻¹' {c | c.1.1 ⟨k, by omega⟩ = b₀}) =
        (P' (Sum.inl ⟨2 * m + 2 - k, by omega⟩) ∩ g ⁻¹' {b₀}) ∪
          (P' (Sum.inr ⟨2 * m + 3 - k, by omega⟩) ∩ g ⁻¹' {b₀}) := by
      rw [image_iterate_inter_iff T.symm k B' _ (g ⁻¹' {b₀}) fun _ _ ↦ Iff.rfl, hpull_B',
        union_inter_distrib_right]
    have hB'_g : μ (B' ∩ g₁ ⁻¹' {c | c.1.1 ⟨k, by omega⟩ = b₀}) =
        μ (((T : X → X)^[2 * m + 2 - k] '' B_N') ∩ g ⁻¹' {b₀}) +
          μ (((T : X → X)^[2 * m + 3 - k] '' B_succ') ∩ g ⁻¹' {b₀}) := by
      rw [← measurePreserving_symm_image_iterate hT
          (hB'_meas.inter (measurableSet_preimage_set_of_finite hg₁_meas _)) k, hpull,
        measure_union ((hP'_disj Sum.inl_ne_inr).mono inter_subset_left inter_subset_left)
          ((hP'_meas _).inter (hg_m b₀))]
      rfl
    exact (_root_.congrArg₂ (· + ·) (hcr_N hk1 hkm w b₀) (hcr_s hk1 hkm w b₀)).trans <| by
      rw [← mul_add, hsum_G, hB'_G, hB'_g, ← mul_assoc,
        ← prodWeight_split p (by omega : k ≤ m + 1) w]
  have hsum_P' : ∀ {E : Set X}, MeasurableSet E →
      μ E = (∑ j : Fin (2 * m + 2), μ (P' (Sum.inl j) ∩ E)) +
        (∑ j : Fin (2 * m + 3), μ (P' (Sum.inr j) ∩ E)) := fun {E} hE ↦ by
    rw [← measure_sdiff_null hZ_null,
      show E \ Z = ⋃ q : Fin (2 * m + 2) ⊕ Fin (2 * m + 3), (P' q ∩ E) by
        ext x; simp only [Set.mem_sdiff, mem_iUnion, mem_inter_iff]
        refine ⟨fun ⟨hxE, hxZ⟩ ↦ ?_, fun ⟨q, hxp, hxE⟩ ↦ ⟨hxE, hP'_notZ q hxp⟩⟩
        rcases mem_iUnion.mp (by rw [hP'_cov]; exact ⟨trivial, hxZ⟩ : x ∈ ⋃ q, P' q) with ⟨q, hxp⟩
        exact ⟨q, hxp, hxE⟩,
      measure_iUnion (fun _ _ hne ↦ (hP'_disj hne).mono inter_subset_left inter_subset_left)
        (fun q ↦ (hP'_meas q).inter hE), tsum_fintype, Fintype.sum_sum_type]
  have hsplit_sum : ∀ (φN : Fin (2 * m + 2) → ℝ≥0∞) (φs : Fin (2 * m + 3) → ℝ≥0∞),
      (∑ j : Fin (2 * m + 2), φN j) + (∑ j : Fin (2 * m + 3), φs j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 2) ↦ j.val < m + 2), φN j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 3) ↦ j.val < m + 3), φs j) +
        ∑ t : Fin m, (φN ⟨2 * m + 2 - (t.val + 1), by omega⟩ +
          φs ⟨2 * m + 3 - (t.val + 1), by omega⟩) := fun φN φs ↦ by
    rw [fin_sum_split_top (d := 2) φN, fin_sum_split_top (d := 3) φs, Finset.sum_add_distrib]; ring
  change μ (F ⁻¹' {w} ∩ g ⁻¹' {b₀}) = prodWeight p (m + 1) w * μ (g ⁻¹' {b₀})
  rw [hsum_P' (hF_m.inter (hg_m b₀)), hsum_P' (hg_m b₀), hsplit_sum, hsplit_sum]
  simp_rw [show ∀ q, P' q ∩ (F ⁻¹' {w} ∩ g ⁻¹' {b₀}) = P' q ∩ F ⁻¹' {w} ∩ g ⁻¹' {b₀} from
    fun _ ↦ (inter_assoc _ _ _).symm]
  dsimp only [P', alpernTowerPiece_inl, alpernTowerPiece_inr]
  rw [Finset.sum_congr rfl fun j hj ↦ hnc_N j (Finset.mem_filter.mp hj).2 w b₀,
    Finset.sum_congr rfl fun j hj ↦ hnc_s j (Finset.mem_filter.mp hj).2 w b₀,
    Finset.sum_congr rfl fun t _ ↦ hCaseB t]
  simp_rw [← Finset.mul_sum, ← mul_add]

/-- **Three-Stage Collar-and-Interior PMF Copying on an Alpern Multitower**: on an atomless
probability space `(X, μ)` with a measure-preserving measurable automorphism `T : X ≃ᵐ X` and an
Alpern `(2 * m + 2, 2 * m + 3)` multitower `(B_N, B_succ)`, for any finite-valued measurable
observable `g : X → B` and any probability mass function `p : A → ℝ≥0∞` (`∑ a, p a = 1`) on a
nonempty finite alphabet `A` with measurable singletons, there exists a measurable `f : X → A`
whose orbit block `(f ∘ T^[j])_{j < m + 1}` is mutually independent with coordinate marginal `p`
and independent of `g`. -/
theorem exists_measurable_blockCopying_pmf_of_isAlpernMultitower
    {T : X ≃ᵐ X} {μ : Measure X} [IsAtomless μ] [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ)
    {B : Type*} [Finite B] [MeasurableSpace B] [DiscreteMeasurableSpace B]
    {g : X → B} (hg : Measurable g)
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : A → ℝ≥0∞} (hp : ∑ a : A, p a = 1) {m : ℕ} {B_N B_succ : Set X}
    (hAlpern : IsAlpernMultitower T μ (2 * m + 2) B_N B_succ) :
    ∃ f : X → A, Measurable f ∧
      iIndepFun (fun j : Fin (m + 1) ↦ fun x ↦ f ((T : X → X)^[j.val] x)) μ ∧
      (∀ (j : Fin (m + 1)) (a : A), μ {x : X | f ((T : X → X)^[j.val] x) = a} = p a) ∧
      IndepFun (fun x (j : Fin (m + 1)) ↦ f ((T : X → X)^[j.val] x)) g μ := by
  cases nonempty_fintype B; classical
  have hg_m : ∀ b : B, MeasurableSet (g ⁻¹' {b}) := fun _ ↦ hg MeasurableSet.of_discrete
  obtain ⟨f, hf_meas, hlaw⟩ := exists_measurable_copying_word_law hT hg_m hp hAlpern
  let F : X → Fin (m + 1) → A := fun x r ↦ f ((T : X → X)^[r.val] x)
  have hF_m : ∀ w, MeasurableSet (F ⁻¹' {w}) := measurableSet_pi_singleton
    fun r a ↦ (T.measurable.iterate r.val) (hf_meas (measurableSet_singleton a))
  have hF_single : ∀ w : Fin (m + 1) → A, μ (F ⁻¹' {w}) = prodWeight p (m + 1) w := fun w ↦ by
    have hU : F ⁻¹' {w} = F ⁻¹' {w} ∩ g ⁻¹' ((Finset.univ : Finset B) : Set B) := by ext x; simp
    have hgU : ∑ b : B, μ (g ⁻¹' {b}) = 1 := by
      rw [← measure_preimage_finset_eq_sum hg_m Finset.univ]; simp
    rw [hU, measure_inter_preimage_finset_eq_sum (hF_m w) hg_m Finset.univ]
    dsimp only [F]; simp_rw [hlaw w, ← Finset.mul_sum]; rw [hgU, mul_one]
  have hmarg : ∀ (j : Fin (m + 1)) (a : A),
      μ {x : X | f ((T : X → X)^[j.val] x) = a} = p a := fun j a ↦ by
    let e : Fin 1 ↪ Fin (m + 1) := ⟨fun _ ↦ j, fun r s _ ↦ Subsingleton.elim r s⟩
    let u : Fin 1 → A := fun _ ↦ a
    rw [show {x : X | f ((T : X → X)^[j.val] x) = a} =
        F ⁻¹' ((Finset.univ.filter (fun w : Fin (m + 1) → A ↦ w ∘ e = u)) : Set _) by
      ext x; simp only [mem_ofPred_eq, mem_preimage, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ funext fun _ ↦ hx, fun hw ↦ congrFun hw 0⟩,
      measure_preimage_finset_eq_sum hF_m]
    simp_rw [hF_single]; rw [sum_prodWeight_filter_comp hp e u, prodWeight]; simp [u]
  have hiindep : iIndepFun (fun j : Fin (m + 1) ↦ fun x ↦ f ((T : X → X)^[j.val] x)) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets _
    let S : Fin (m + 1) → Finset A := fun r ↦
      if r ∈ s then Finset.univ.filter (· ∈ sets r) else Finset.univ
    rw [show (⋂ r ∈ s, (fun x ↦ f ((T : X → X)^[r.val] x)) ⁻¹' sets r) =
        F ⁻¹' ((Finset.univ.filter (fun w : Fin (m + 1) → A ↦ ∀ r, w r ∈ S r)) : Set _) by
      ext x; simp only [mem_iInter, mem_preimage, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, S]
      refine ⟨fun h r ↦ ?_, fun hw r hrs ↦ by simpa [hrs] using hw r⟩
      split_ifs with hrs
      exacts [Finset.mem_filter.mpr ⟨Finset.mem_univ _, h r hrs⟩, Finset.mem_univ _],
      measure_preimage_finset_eq_sum hF_m]; simp_rw [hF_single]
    rw [sum_prodWeight_filter_mem (m + 1) S,
      ← Finset.prod_subset (Finset.subset_univ s) (fun r _ hrs ↦ by simp [S, hrs, hp])]
    refine Finset.prod_congr rfl fun r hrs ↦ ?_; simp only [S, hrs, ↓reduceIte]
    rw [measure_preimage_set_eq_sum (f := fun x ↦ f ((T : X → X)^[r.val] x))
      (fun a ↦ (T.measurable.iterate r.val) (hf_meas (measurableSet_singleton a))) (sets r)]
    exact Finset.sum_congr rfl fun a _ ↦ (hmarg r a).symm
  refine ⟨f, hf_meas, hiindep, hmarg,
    indepFun_iff_measure_inter_preimage_eq_mul.mpr fun U V _ _ ↦ ?_⟩
  rw [measure_inter_preimage_set_eq_sum (measurableSet_preimage_set_of_finite hF_m U) hg_m V,
    measure_preimage_set_eq_sum hF_m U, measure_preimage_set_eq_sum hg_m V, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [inter_comm, measure_inter_preimage_set_eq_sum (hg_m b) hF_m U, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [inter_comm]; exact (hlaw w b).trans (by rw [hF_single w])

end CollarCopying

section BlockSequences

variable {X : Type*} [MeasurableSpace X]

/-- **Unconditional PMF Block-Copying Theorem**: for any aperiodic invertible
probability-preserving transformation `T : X ≃ᵐ X` on a countably separated probability space
`(X, μ)`, any finite-valued measurable observable `g : X → B`, any nonempty finite alphabet `A`
with measurable singletons, any probability mass function `p : A → ℝ≥0∞` (`∑ a, p a = 1`), and
any block length `l : ℕ`, there exists a measurable `f : X → A` such that `(f ∘ T^[j])_{j < l}` is
mutually independent with coordinate marginal `p` and independent of `g`. -/
theorem exists_measurable_blockCopying_indepFun_pmf
    [MeasurableSpace.CountablySeparated X] {T : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) [IsAperiodic T μ]
    {B : Type*} [Finite B] [MeasurableSpace B] [DiscreteMeasurableSpace B]
    {g : X → B} (hg : Measurable g)
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : A → ℝ≥0∞} (hp : ∑ a : A, p a = 1) (l : ℕ) :
    ∃ f : X → A, Measurable f ∧
      iIndepFun (fun j : Fin l ↦ fun x ↦ f ((T : X → X)^[j.val] x)) μ ∧
      (∀ (j : Fin l) (a : A), μ {x : X | f ((T : X → X)^[j.val] x) = a} = p a) ∧
      IndepFun (fun x (j : Fin l) ↦ f ((T : X → X)^[j.val] x)) g μ := by
  cases l with
  | zero =>
    let a₀ : A := Classical.arbitrary A
    refine ⟨fun _ ↦ a₀, measurable_const,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s _ _ ↦ by
        simp [Finset.eq_empty_of_isEmpty s],
      fun j ↦ j.elim0,
      indepFun_iff_measure_inter_preimage_eq_mul.mpr fun U V _ _ ↦ ?_⟩
    by_cases hU : (fun _ : Fin 0 ↦ a₀) ∈ U
    · rw [show (fun (_ : X) (_ : Fin 0) ↦ a₀) ⁻¹' U = Set.univ from
        eq_univ_of_forall fun _ ↦ hU, univ_inter, measure_univ, one_mul]
    · rw [show (fun (_ : X) (_ : Fin 0) ↦ a₀) ⁻¹' U = ∅ from
        eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hU hx, empty_inter, measure_empty, zero_mul]
  | succ m =>
    have : IsAtomless μ := IsAperiodic.isAtomless hT
    obtain ⟨B_N, B_succ, hAlpern⟩ :=
      exists_alpernMultitower_of_isAperiodic hT (N := 2 * m + 2) (by omega)
    exact exists_measurable_blockCopying_pmf_of_isAlpernMultitower hT hg hp hAlpern

/-- **Identical-Distribution Block-Copying Theorem**: given `l` mutually independent identically
distributed `A`-valued random variables `Y : Fin l → Ω → A` on a probability space `(Ω, P)`, any
countably separated aperiodic invertible probability-preserving system `(X, μ, T)` admits a
measurable `f : X → A` such that `(f ∘ T^[j])_{j < l}` has the same joint distribution as `Y` and
is independent of any given finite-valued measurable observable `g : X → B`. -/
theorem exists_measurable_blockCopying_identDistrib
    [MeasurableSpace.CountablySeparated X] {T : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) [IsAperiodic T μ]
    {B : Type*} [Finite B] [MeasurableSpace B] [DiscreteMeasurableSpace B]
    {g : X → B} (hg : Measurable g)
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : ℕ} {Y : Fin l → Ω → A} (hY_meas : ∀ j : Fin l, Measurable (Y j))
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ i j : Fin l, IdentDistrib (Y i) (Y j) P P) :
    ∃ f : X → A, Measurable f ∧
      IdentDistrib (fun x (j : Fin l) ↦ f ((T : X → X)^[j.val] x))
        (fun ω (j : Fin l) ↦ Y j ω) μ P ∧
      IndepFun (fun x (j : Fin l) ↦ f ((T : X → X)^[j.val] x)) g μ := by
  cases nonempty_fintype A; classical
  let p : A → ℝ≥0∞ := if hl : 0 < l then fun a ↦ P (Y ⟨0, hl⟩ ⁻¹' {a})
    else fun a ↦ if a = Classical.arbitrary A then 1 else 0
  have hp : ∑ a : A, p a = 1 := by
    by_cases hl : 0 < l
    · simp only [p, hl, ↓reduceDIte]
      rw [← measure_preimage_finset_eq_sum
        (fun a ↦ hY_meas ⟨0, hl⟩ (measurableSet_singleton a)) Finset.univ]; simp
    · simp [p, hl]
  obtain ⟨f, hf_meas, hf_iindep, hf_marg, hf_indep⟩ :=
    exists_measurable_blockCopying_indepFun_pmf hT hg hp l
  let F : X → Fin l → A := fun x j ↦ f ((T : X → X)^[j.val] x)
  let G : Ω → Fin l → A := fun ω j ↦ Y j ω
  have hF_meas : Measurable F :=
      Measurable.of_eval fun j ↦ hf_meas.comp (T.measurable.iterate j.val)
  have hG_meas : Measurable G := Measurable.of_eval hY_meas
  have hF_m : ∀ w, MeasurableSet (F ⁻¹' {w}) := measurableSet_pi_singleton
    fun j a ↦ (T.measurable.iterate j.val) (hf_meas (measurableSet_singleton a))
  have hG_m : ∀ w, MeasurableSet (G ⁻¹' {w}) := measurableSet_pi_singleton
    fun j a ↦ hY_meas j (measurableSet_singleton a)
  have hF_single : ∀ w : Fin l → A, μ (F ⁻¹' {w}) = ∏ j : Fin l, p (w j) := fun w ↦ by
    rw [show F ⁻¹' {w} = ⋂ j ∈ (Finset.univ : Finset (Fin l)),
        (fun x ↦ f ((T : X → X)^[j.val] x)) ⁻¹' {w j} by ext x; simp [F, funext_iff],
      hf_iindep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ measurableSet_singleton _)]
    exact Finset.prod_congr rfl fun j _ ↦ hf_marg j (w j)
  have hG_single : ∀ w : Fin l → A, P (G ⁻¹' {w}) = ∏ j : Fin l, p (w j) := fun w ↦ by
    cases l with
    | zero =>
      rw [show G ⁻¹' {w} = Set.univ from eq_univ_of_forall fun _ ↦ funext fun r ↦ r.elim0]; simp
    | succ m =>
      have hl : 0 < m + 1 := Nat.succ_pos m
      rw [show G ⁻¹' {w} = ⋂ j ∈ (Finset.univ : Finset (Fin (m + 1))), Y j ⁻¹' {w j} by
          ext ω; simp [G, funext_iff],
        hY_indep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ measurableSet_singleton _)]
      exact Finset.prod_congr rfl fun j _ ↦ by
        simpa [p, hl] using (hY_ident j ⟨0, hl⟩).measure_mem_eq (measurableSet_singleton (w j))
  refine ⟨f, hf_meas, ⟨hF_meas.aemeasurable, hG_meas.aemeasurable, Measure.ext fun S hS ↦ ?_⟩,
    hf_indep⟩
  rw [Measure.map_apply hF_meas hS, Measure.map_apply hG_meas hS,
    measure_preimage_set_eq_sum hF_m S, measure_preimage_set_eq_sum hG_m S]
  exact Finset.sum_congr rfl fun w _ ↦ (hF_single w).trans (hG_single w).symm

/-- **Inductive Multi-Scale Block-Sequence Construction**: for any sequence of window lengths
`L : ℕ → ℕ` and probability mass functions `p : ℕ → A → ℝ≥0∞` (`∀ k, ∑ a, p k a = 1`) on a
nonempty finite alphabet `A` with measurable singletons, any countably separated aperiodic
invertible probability-preserving system `(X, μ, T)` admits measurable observables
`g : ℕ → X → A` such that at each scale `k : ℕ`, `(g k ∘ T^[j])_{j < L k}` is mutually independent
with marginal `p k` and independent of `(g q.1 ∘ T^[q.2])_{q : Fin k × Fin (L k)}`. -/
theorem exists_indep_kvBlockSeq_pmf [MeasurableSpace.CountablySeparated X]
    {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    [IsAperiodic T μ]
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (L : ℕ → ℕ) (p : ℕ → A → ℝ≥0∞) (hp : ∀ k, ∑ a : A, p k a = 1) :
    ∃ g : ℕ → X → A,
      (∀ k, Measurable (g k)) ∧
      (∀ k, iIndepFun (fun j : Fin (L k) ↦ fun x ↦ g k ((T : X → X)^[j.val] x)) μ) ∧
      (∀ k (j : Fin (L k)) (a : A), μ {x : X | g k ((T : X → X)^[j.val] x) = a} = p k a) ∧
      (∀ k, IndepFun (fun x (j : Fin (L k)) ↦ g k ((T : X → X)^[j.val] x))
        (fun x (q : Fin k × Fin (L k)) ↦ g q.1.val ((T : X → X)^[q.2.val] x)) μ) := by
  classical
  let Step (k : ℕ) := {h : Fin k → X → A // (∀ l : Fin k, Measurable (h l)) ∧
      (∀ l : Fin k, iIndepFun (fun j : Fin (L l.val) ↦ fun x ↦ h l ((T : X → X)^[j.val] x)) μ) ∧
      (∀ (l : Fin k) (j : Fin (L l.val)) (a : A),
        μ {x : X | h l ((T : X → X)^[j.val] x) = a} = p l.val a) ∧
      (∀ l : Fin k, IndepFun (fun x (j : Fin (L l.val)) ↦ h l ((T : X → X)^[j.val] x))
        (fun x (q : Fin l.val × Fin (L l.val)) ↦
          h ⟨q.1.val, lt_trans q.1.isLt l.isLt⟩ ((T : X → X)^[q.2.val] x)) μ)}
  have hstep : ∀ k (s : Step k),
      ∃ s' : Step (k + 1), ∀ l : Fin k, s'.val l.castSucc = s.val l := fun k s ↦ by
    let past : X → (Fin k × Fin (L k) → A) := fun x q ↦ s.val q.1 ((T : X → X)^[q.2.val] x)
    have : DiscreteMeasurableSpace (Fin k × Fin (L k) → A) := ⟨fun U ↦ by
      rw [show U = ⋃ w ∈ Finset.univ.filter (· ∈ U), ({w} : Set _) by ext w; simp]
      exact Finset.measurableSet_biUnion _ fun w _ ↦ by
        rw [show ({w} : Set _) = ⋂ q, (fun h : Fin k × Fin (L k) → A ↦ h q) ⁻¹' {w q} by
          ext h; simp [funext_iff]]
        exact MeasurableSet.iInter fun q ↦
          (measurable_pi_apply q) (measurableSet_singleton (w q))⟩
    obtain ⟨fk, hfk_meas, hfk_iindep, hfk_marg, hfk_indep⟩ :=
      exists_measurable_blockCopying_indepFun_pmf hT
        (Measurable.of_eval fun q ↦ (s.property.1 q.1).comp (T.measurable.iterate q.2.val) :
          Measurable past) (hp k) (L k)
    let h' : Fin (k + 1) → X → A := Fin.snoc s.val fk
    have hh'_cast : ∀ l : Fin k, h' l.castSucc = s.val l := fun l ↦ Fin.snoc_castSucc _ _ _
    have hh'_last : h' (Fin.last k) = fk := Fin.snoc_last _ _
    refine ⟨⟨h',
      fun l ↦ Fin.lastCases (by simpa [hh'_last] using hfk_meas)
        (fun i ↦ by simpa [hh'_cast] using s.property.1 i) l,
      fun l ↦ Fin.lastCases (by simpa [hh'_last] using hfk_iindep)
        (fun i ↦ by simpa [hh'_cast] using s.property.2.1 i) l,
      fun l ↦ Fin.lastCases (by simpa [hh'_last] using hfk_marg)
        (fun i ↦ by simpa [hh'_cast] using s.property.2.2.1 i) l,
      fun l ↦ Fin.lastCases ?_ (fun i ↦ ?_) l⟩, hh'_cast⟩
    · have hpast_eq : (fun x (q : Fin k × Fin (L k)) ↦
          h' ⟨q.1.val, lt_trans q.1.isLt (Fin.last k).isLt⟩ ((T : X → X)^[q.2.val] x)) = past :=
        funext fun _ ↦ funext fun q ↦ congrFun (hh'_cast q.1) _
      simpa [hh'_last, hpast_eq] using hfk_indep
    · have heq : (fun x (q : Fin i.val × Fin (L i.val)) ↦
          h' ⟨q.1.val, lt_trans q.1.isLt i.castSucc.isLt⟩ ((T : X → X)^[q.2.val] x)) =
          (fun x (q : Fin i.val × Fin (L i.val)) ↦
            s.val ⟨q.1.val, lt_trans q.1.isLt i.isLt⟩ ((T : X → X)^[q.2.val] x)) :=
        funext fun _ ↦ funext fun q ↦ congrFun (hh'_cast ⟨q.1.val, lt_trans q.1.isLt i.isLt⟩) _
      simpa [hh'_cast, heq] using s.property.2.2.2 i
  let seq : ∀ k : ℕ, Step k :=
    Nat.rec ⟨Fin.elim0, fun l ↦ l.elim0, fun l ↦ l.elim0, fun l ↦ l.elim0,
      fun l ↦ l.elim0⟩ fun k ih ↦ Classical.choose (hstep k ih)
  have hseq_compat : ∀ {k n : ℕ} (hkn : k < n),
      (seq n).val ⟨k, hkn⟩ = (seq (k + 1)).val (Fin.last k) := by
    intro k n hkn; induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkn) with rfl | hlt
      exacts [rfl, (Classical.choose_spec (hstep m (seq m)) ⟨k, hlt⟩).trans (ih hlt)]
  let g : ℕ → X → A := fun k ↦ (seq (k + 1)).val (Fin.last k)
  refine ⟨g, fun k ↦ (seq (k + 1)).property.1 (Fin.last k),
    fun k ↦ (seq (k + 1)).property.2.1 (Fin.last k),
    fun k ↦ (seq (k + 1)).property.2.2.1 (Fin.last k), fun k ↦ ?_⟩
  have heq : (fun x (q : Fin k × Fin (L k)) ↦
      (seq (k + 1)).val ⟨q.1.val, lt_trans q.1.isLt (Fin.last k).isLt⟩ ((T : X → X)^[q.2.val] x)) =
      (fun x (q : Fin k × Fin (L k)) ↦ g q.1.val ((T : X → X)^[q.2.val] x)) :=
    funext fun _ ↦ funext fun q ↦ congrFun (hseq_compat (lt_trans q.1.isLt (Nat.lt_succ_self k))) _
  simpa [g, heq] using (seq (k + 1)).property.2.2.2 (Fin.last k)

end BlockSequences

section Witnesses

private noncomputable def ietMap (a x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) (1 - a) then x + a
  else if x ∈ Set.Ico (1 - a) 1 then x + (a - 1) else x

private lemma ietMap_comp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (x : ℝ) :
    ietMap b (ietMap a x) = x := by
  unfold ietMap
  by_cases hx1 : x ∈ Set.Ico (0 : ℝ) (1 - a)
  · rcases hx1 with ⟨hx0, hxu⟩
    have hA : x + a ∉ Set.Ico (0 : ℝ) (1 - b) := fun h ↦ by linarith [h.2]
    have hB : x + a ∈ Set.Ico (1 - b) 1 := ⟨by linarith, by linarith⟩
    simp [hx0, hxu, hA, hB]; linarith
  · by_cases hx2 : x ∈ Set.Ico (1 - a) 1
    · rcases hx2 with ⟨hxl, hx1'⟩
      have hA : x + (a - 1) ∈ Set.Ico (0 : ℝ) (1 - b) := ⟨by linarith, by linarith⟩
      simp [hx1, hxl, hx1', hA]; linarith
    · have hA : x ∉ Set.Ico (0 : ℝ) (1 - b) := fun ⟨h0, hu⟩ ↦
        if hlt : x < 1 - a then hx1 ⟨h0, hlt⟩ else hx2 ⟨not_lt.mp hlt, by linarith⟩
      have hB : x ∉ Set.Ico (1 - b) 1 := fun ⟨hl, hu⟩ ↦
        if hlt : x < 1 - a then hx1 ⟨by linarith, hlt⟩ else hx2 ⟨not_lt.mp hlt, hu⟩
      simp [hx1, hx2, hA, hB]

private lemma one_lt_sqrt_two_and_lt_two : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 :=
  ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
       exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private noncomputable def sqrtTwoIETEquiv : ℝ ≃ᵐ ℝ where
  toFun := ietMap (Real.sqrt 2 - 1)
  invFun := ietMap (2 - Real.sqrt 2)
  left_inv x := by
    obtain ⟨h1, h2⟩ := one_lt_sqrt_two_and_lt_two
    exact ietMap_comp (by linarith) (by linarith) (by ring) x
  right_inv y := by
    obtain ⟨h1, h2⟩ := one_lt_sqrt_two_and_lt_two
    exact ietMap_comp (by linarith) (by linarith) (by ring) y
  measurable_toFun := Measurable.ite measurableSet_Ico (measurable_id.add_const _)
    (Measurable.ite measurableSet_Ico (measurable_id.add_const _) measurable_id)
  measurable_invFun := Measurable.ite measurableSet_Ico (measurable_id.add_const _)
    (Measurable.ite measurableSet_Ico (measurable_id.add_const _) measurable_id)

/-- Concrete positive realization on `(ℝ, volume.restrict [0, 1))`: irrational interval translation
modulo `1` (`x ↦ fract (x + (√2 - 1))` on `[0, 1)`) is an aperiodic invertible
probability-preserving Borel automorphism, so for every block length `l : ℕ` there exists a
measurable `f : ℝ → Bool` whose orbit block `(f ∘ T^[j])_{j < l}` consists of mutually independent
fair coins under `volume.restrict (Set.Ico (0 : ℝ) 1)`. -/
private theorem exists_blockCopying_bool_real_witness (l : ℕ) :
    ∃ T : ℝ ≃ᵐ ℝ,
      MeasurePreserving T (volume.restrict (Set.Ico (0 : ℝ) 1))
        (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
      IsAperiodic T (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
      ∃ f : ℝ → Bool, Measurable f ∧
        iIndepFun (fun j : Fin l ↦ fun x ↦ f ((T : ℝ → ℝ)^[j.val] x))
          (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
        ∀ (j : Fin l) (b : Bool),
          (volume.restrict (Set.Ico (0 : ℝ) 1)) {x : ℝ | f ((T : ℝ → ℝ)^[j.val] x) = b} =
            (2 : ℝ≥0∞)⁻¹ := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt_two_and_lt_two
  let a : ℝ := Real.sqrt 2 - 1
  let μ₀ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩
  have hmp : MeasurePreserving sqrtTwoIETEquiv μ₀ μ₀ := by
    refine ⟨sqrtTwoIETEquiv.measurable, Measure.ext fun S hS ↦ ?_⟩
    rw [Measure.map_apply sqrtTwoIETEquiv.measurable hS,
      Measure.restrict_apply (sqrtTwoIETEquiv.measurable hS), Measure.restrict_apply hS]
    let I₁ : Set ℝ := Set.Ico 0 (1 - a); let I₂ : Set ℝ := Set.Ico (1 - a) 1
    let J₁ : Set ℝ := Set.Ico a 1; let J₂ : Set ℝ := Set.Ico 0 a
    have hsplit_I : Set.Ico (0 : ℝ) 1 = I₁ ∪ I₂ :=
      (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
    have hsplit_J : Set.Ico (0 : ℝ) 1 = J₂ ∪ J₁ :=
      (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
    have hdisj_I : Disjoint I₁ I₂ := Set.disjoint_left.mpr fun _ ha hb ↦ not_lt_of_ge hb.1 ha.2
    have hdisj_J : Disjoint J₂ J₁ := Set.disjoint_left.mpr fun _ ha hb ↦ not_lt_of_ge hb.1 ha.2
    have hleft_eq : ∀ {x : ℝ}, x ∈ I₁ → ietMap a x = x + a :=
      fun ⟨hx0, hxu⟩ ↦ by simp [ietMap, hx0, hxu]
    have hright_eq : ∀ {x : ℝ}, x ∈ I₂ → ietMap a x = x + (a - 1) := fun {x} ⟨hxl, hxu⟩ ↦ by
      have hn : ¬ x < 1 - a := not_lt_of_ge hxl; simp [ietMap, hn, hxl, hxu]
    have hpre₁ : sqrtTwoIETEquiv ⁻¹' S ∩ I₁ = (fun x ↦ x + a) ⁻¹' (S ∩ J₁) := by
      ext x; change (ietMap a x ∈ S ∧ x ∈ I₁) ↔ x + a ∈ S ∧ x + a ∈ J₁
      exact ⟨fun hx ↦ ⟨hleft_eq hx.2 ▸ hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩, fun hx ↦
        have hxI : x ∈ I₁ := ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
        ⟨(hleft_eq hxI).symm ▸ hx.1, hxI⟩⟩
    have hpre₂ : sqrtTwoIETEquiv ⁻¹' S ∩ I₂ = (fun x ↦ x + (a - 1)) ⁻¹' (S ∩ J₂) := by
      ext x; change (ietMap a x ∈ S ∧ x ∈ I₂) ↔ x + (a - 1) ∈ S ∧ x + (a - 1) ∈ J₂
      exact ⟨fun hx ↦ ⟨hright_eq hx.2 ▸ hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩, fun hx ↦
        have hxI : x ∈ I₂ := ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
        ⟨(hright_eq hxI).symm ▸ hx.1, hxI⟩⟩
    conv_lhs => rw [hsplit_I, inter_union_distrib_left]
    rw [measure_union (hdisj_I.mono inter_subset_right inter_subset_right)
        ((sqrtTwoIETEquiv.measurable hS).inter measurableSet_Ico),
      hpre₁, hpre₂, measure_preimage_add_right, measure_preimage_add_right, add_comm,
      ← measure_union (hdisj_J.mono inter_subset_right inter_subset_right)
        (hS.inter measurableSet_Ico), ← inter_union_distrib_left, ← hsplit_J]
  have hap : IsAperiodic sqrtTwoIETEquiv μ₀ := by
    rw [isAperiodic_iff]
    have hstep : ∀ y ∈ Set.Ico (0 : ℝ) 1, ietMap a y ∈ Set.Ico (0 : ℝ) 1 ∧
        ∃ k : ℤ, ietMap a y = y + a - (k : ℝ) := fun y hy ↦ by
      by_cases hy1 : y ∈ Set.Ico (0 : ℝ) (1 - a)
      · have hv : ietMap a y = y + a := by simp [ietMap, hy1.1, hy1.2]
        exact ⟨by rw [hv]; exact ⟨by linarith [hy1.1], by linarith [hy1.2]⟩, 0, by rw [hv]; simp⟩
      · have hy2 : y ∈ Set.Ico (1 - a) 1 := ⟨not_lt.mp fun hlt ↦ hy1 ⟨hy.1, hlt⟩, hy.2⟩
        have hv : ietMap a y = y + (a - 1) := by
          simp [ietMap, show ¬ (0 ≤ y ∧ y < 1 - a) from hy1, hy2.1, hy2.2]
        exact ⟨by rw [hv]; exact ⟨by linarith [hy2.1], by linarith [hy2.2]⟩,
          1, by rw [hv]; push_cast; ring⟩
    have hiter : ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Ico (0 : ℝ) 1 →
        (ietMap a)^[n] x ∈ Set.Ico (0 : ℝ) 1 ∧
          ∃ m : ℤ, (ietMap a)^[n] x = x + (n : ℝ) * a - (m : ℝ) := by
      intro n; induction n with
      | zero => exact fun hx ↦ ⟨hx, 0, by simp⟩
      | succ n ih =>
        intro x hx; obtain ⟨hxn, m, hm⟩ := ih hx
        obtain ⟨hx1, k, hk⟩ := hstep ((ietMap a)^[n] x) hxn
        exact ⟨by simpa only [iterate_succ_apply'] using hx1, m + k,
          by rw [iterate_succ_apply', hk, hm]; push_cast; ring⟩
    have hsub : {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (sqrtTwoIETEquiv : ℝ → ℝ)^[n] x = x} ⊆
        (Set.Ico (0 : ℝ) 1)ᶜ := fun x ⟨n, hn, hnx⟩ hxI ↦ by
      obtain ⟨_, m, hm⟩ := hiter n hxI
      change (ietMap a)^[n] x = x at hnx; rw [hnx] at hm
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsqrt : Real.sqrt 2 = (((m + (n : ℤ)) : ℚ) / (n : ℚ) : ℚ) := by
        push_cast; rw [eq_div_iff hn_ne]; dsimp [a] at hm; linarith
      exact irrational_sqrt_two ⟨((m + (n : ℤ)) : ℚ) / (n : ℚ), hsqrt.symm⟩
    exact measure_mono_null hsub (by
      rw [Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty])
  have hp_bool : ∑ _b : Bool, (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  obtain ⟨f, hf_meas, hf_iindep, hf_marg, _⟩ :=
    exists_measurable_blockCopying_indepFun_pmf hmp (g := fun _ : ℝ ↦ ()) measurable_const
      hp_bool l
  exact ⟨sqrtTwoIETEquiv, hmp, hap, f, hf_meas, hf_iindep, hf_marg⟩

/-- **Sharpness of `[MeasurableSpace.CountablySeparated X]`**: on Dieudonné's cocountable
probability space `(ℝ, countableCocountable ℝ, cocountableMeasure ℝ)`, unit translation
`x ↦ x + 1` is an aperiodic invertible probability-preserving transformation, yet no measurable
`f : ℝ → Bool` satisfies `cocountableMeasure ℝ {x | f x = true} = 1 / 2`. -/
theorem not_exists_measurable_fair_coin_cocountable :
    @MeasurePreserving ℝ ℝ (MeasurableSpace.countableCocountable ℝ)
      (MeasurableSpace.countableCocountable ℝ) (fun x : ℝ ↦ x + 1)
      (cocountableMeasure ℝ) (cocountableMeasure ℝ) ∧
    @IsAperiodic ℝ (MeasurableSpace.countableCocountable ℝ)
      (fun x : ℝ ↦ x + 1) (cocountableMeasure ℝ) ∧
    ¬ ∃ f : ℝ → Bool,
      @Measurable ℝ Bool (MeasurableSpace.countableCocountable ℝ) inferInstance f ∧
      cocountableMeasure ℝ {x : ℝ | f x = true} = (2 : ℝ≥0∞)⁻¹ := by
  refine ⟨measurePreserving_cocountable_add_one, isAperiodic_cocountable_add_one, ?_⟩
  rintro ⟨f, hf_meas, hhalf⟩
  have hS : MeasurableSet[MeasurableSpace.countableCocountable ℝ] {x : ℝ | f x = true} :=
    hf_meas (measurableSet_singleton true)
  rcases MeasurableSpace.measurableSet_countableCocountable_iff.mp hS with hcnt | hcc
  · rw [cocountableMeasure_apply_of_countable hcnt] at hhalf
    exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) hhalf.symm
  · rw [cocountableMeasure_apply_of_compl_countable hcc] at hhalf
    have hmul : (2 : ℝ≥0∞) * 1 = (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := congrArg ((2 : ℝ≥0∞) * ·) hhalf
    rw [mul_one, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] at hmul
    exact (by norm_num : (2 : ℝ≥0∞) ≠ 1) hmul

end Witnesses

end PaperLib.Dynamics
