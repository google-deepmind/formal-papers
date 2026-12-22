module

public import PaperLib.Dynamics.Circle.ConvergentError

/-!
# Three-Distance Theorem for Irrational Circle Rotations

This module establishes a general circle-partition successor principle for finite subsets of
`[0, 1)` equipped with a step permutation modulo `1`, and applies it together with Ostrowski
numeration (`PaperLib.Dynamics.Circle.Ostrowski`) and continued-fraction linear-form errors
(`PaperLib.Dynamics.Circle.ConvergentError`) to prove the Steinhaus–Sós three-distance theorem
for irrational circle rotations `j ↦ Int.fract (j * α)` (`0 ≤ j ≤ n`), including exact gap lengths,
pairwise distinctness, exact multiplicities, and sharp `Real.distInt` formulations.

## Main declarations

- `Dynamics.sortedImageIso`, `Dynamics.sortedPt`, `Dynamics.strictMono_sortedPt`,
  `Dynamics.sortPerm`, `Dynamics.apply_sortPerm`, `Dynamics.sortedPt_symm_sortPerm`,
  `Dynamics.circlePartitionGap`: canonical increasing enumeration, sorting permutation, and
  circular gap lengths on `[0, 1)`.
- `Dynamics.sortPerm_conj_eq_add_one`, `Dynamics.sortPerm_conj_eq_sub_one`,
  `Dynamics.circlePartitionGap_sortedPt_eq_apply_sortPerm`,
  `Dynamics.circlePartitionGap_sortedPt_eq_symm_sortPerm`,
  `Dynamics.exists_equiv_circlePartitionGap_sortedPt_eq`,
  `Dynamics.not_lt_and_lt_of_lt_apply`, `Dynamics.le_and_le_of_apply_lt`: general circle-partition
  successor principle and adjacent-pair gap lemmas.
- `Dynamics.fractOrbitPt`, `Dynamics.fractOrbitFinset`, `Dynamics.injective_fractOrbitPt`,
  `Dynamics.sortedOrbitPt`, `Dynamics.orbitPartitionGap`: finite rotation orbit `{0, {α}, …, {nα}}`
  and its circular partition gaps.
- `Dynamics.threeDistGapOne`, `Dynamics.threeDistGapTwo`, `Dynamics.threeDistGapThree`,
  `Dynamics.threeDistGapOne_ne_two`, `Dynamics.threeDistGapOne_ne_three`,
  `Dynamics.threeDistGapTwo_ne_three`: the three Steinhaus–Sós gap lengths, positivity, and
  pairwise distinctness for irrational `α`.
- `Dynamics.ostrowskiStepFun`, `Dynamics.ostrowskiStepInvFun`, `Dynamics.ostrowskiStepEquiv`,
  `Dynamics.ostrowskiStepLen`: explicit three-piece Ostrowski successor permutation and step
  lengths.
- `Dynamics.exists_equiv_orbitPartitionGap_eq_ostrowskiStepLen`,
  `Dynamics.orbitPartitionGap_mem_threeDist`, `Dynamics.card_orbitPartitionGap_eq_threeDistGapOne`,
  `Dynamics.card_orbitPartitionGap_eq_threeDistGapTwo`,
  `Dynamics.card_orbitPartitionGap_eq_threeDistGapThree`,
  `Dynamics.card_orbitPartitionGap_distInt_one`, `Dynamics.card_orbitPartitionGap_distInt_two`,
  `Dynamics.card_orbitPartitionGap_distInt_three`, `Dynamics.threeDist_witness_sqrt_two`:
  unconditional three-distance theorem, exact gap multiplicities, sharp `Real.distInt` bridges, and
  concrete witness at `√2`.

## References

* J. Beck, W. W. L. Chen, *Generalization of a density theorem of Khinchin and diophantine
  approximation*, arXiv:2104.09089 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics

/-! ### General Circle-Partition Successor Principle -/

section CirclePartition

variable {n : ℕ}

/-- Canonical order isomorphism enumerating the image of an injective family `x : Fin (n + 1) → ℝ`
in strictly increasing order. -/
noncomputable def sortedImageIso (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) :
    Fin (n + 1) ≃o (Finset.univ.image x) :=
  (Finset.univ.image x).orderIsoOfFin (by rw [Finset.card_image_of_injective _ hx, Finset.card_fin])

theorem sortedImageIso_def (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) :
    sortedImageIso x hx = (Finset.univ.image x).orderIsoOfFin
      (by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]) := rfl

/-- The `i`-th point in the strictly increasing enumeration of an injective family
`x : Fin (n + 1) → ℝ`. -/
noncomputable def sortedPt (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) (i : Fin (n + 1)) :
    ℝ := (sortedImageIso x hx i : ℝ)

theorem sortedPt_def (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) (i : Fin (n + 1)) :
    sortedPt x hx i = (sortedImageIso x hx i : ℝ) := rfl

/-- The sorted enumeration `sortedPt x hx` is strictly increasing. -/
theorem strictMono_sortedPt (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) :
    StrictMono (sortedPt x hx) := fun _ _ h ↦ (sortedImageIso x hx).strictMono h

/-- Every sorted point `sortedPt x hx i` lies in the finite image of `x`. -/
theorem sortedPt_mem_image (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) (i : Fin (n + 1)) :
    sortedPt x hx i ∈ Finset.univ.image x := (sortedImageIso x hx i).property

/-- Permutation `π : Equiv.Perm (Fin (n + 1))` placing an injective family `x : Fin (n + 1) → ℝ` in
strictly increasing order, satisfying `x (π i) = sortedPt x hx i`. -/
noncomputable def sortPerm (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) :
    Equiv.Perm (Fin (n + 1)) :=
  (sortedImageIso x hx).toEquiv.trans
    (Equiv.ofBijective
      (fun j : Fin (n + 1) ↦
        (⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩ : Finset.univ.image x))
      ⟨fun _ _ h ↦ hx (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩).symm

theorem sortPerm_def (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) :
    sortPerm x hx = (sortedImageIso x hx).toEquiv.trans
      (Equiv.ofBijective
        (fun j : Fin (n + 1) ↦
          (⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩ : Finset.univ.image x))
        ⟨fun _ _ h ↦ hx (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩).symm := rfl

/-- Evaluating `x` at `sortPerm x hx i` recovers the `i`-th sorted point `sortedPt x hx i`. -/
theorem apply_sortPerm (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) (i : Fin (n + 1)) :
    x (sortPerm x hx i) = sortedPt x hx i := by
  let e : Fin (n + 1) ≃ Finset.univ.image x :=
    Equiv.ofBijective (fun j ↦ ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩)
      ⟨fun _ _ h ↦ hx (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩
  change (e (e.symm (sortedImageIso x hx i)) : ℝ) = (sortedImageIso x hx i : ℝ)
  rw [e.apply_symm_apply]

@[simp, grind =]
theorem sortedPt_symm_sortPerm (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) (j : Fin (n + 1)) :
    sortedPt x hx ((sortPerm x hx).symm j) = x j := by
  rw [← apply_sortPerm x hx, Equiv.apply_symm_apply]

/-- Circular gap length between consecutive points of a tuple `s : Fin (n + 1) → ℝ` on `[0, 1)`:
`s_{i+1} - s_i` for `i < n`, and `1 + s_0 - s_n` at the wrap-around index `i = n`. -/
def circlePartitionGap (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : i.val < n then s ⟨i.val + 1, Nat.succ_lt_succ h⟩ - s i else 1 + s 0 - s i

theorem circlePartitionGap_def (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    circlePartitionGap s i =
      if h : i.val < n then s ⟨i.val + 1, Nat.succ_lt_succ h⟩ - s i else 1 + s 0 - s i := rfl

@[simp, grind =]
theorem circlePartitionGap_of_lt (s : Fin (n + 1) → ℝ) {i : Fin (n + 1)} (hi : i.val < n) :
    circlePartitionGap s i = s ⟨i.val + 1, Nat.succ_lt_succ hi⟩ - s i := dite_eq_left hi

@[simp, grind =]
theorem circlePartitionGap_last (s : Fin (n + 1) → ℝ) :
    circlePartitionGap s (Fin.last n) = 1 + s 0 - s (Fin.last n) := dite_eq_right (lt_irrefl n)

/-- The circular gaps of any tuple `s : Fin (n + 1) → ℝ` sum to `1`. -/
theorem sum_circlePartitionGap (s : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), circlePartitionGap s i = 1 := by
  rw [Fin.sum_univ_castSucc, circlePartitionGap_last]
  have hcast : ∀ i : Fin n, circlePartitionGap s i.castSucc = s i.succ - s i.castSucc :=
    fun i ↦ by rw [circlePartitionGap_of_lt s i.isLt]; rfl
  simp_rw [hcast]
  have htel : ∀ m (f : Fin (m + 1) → ℝ),
      ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
    intro m; induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f; rw [Fin.sum_univ_castSucc]
      simp_rw [show ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc from fun _ ↦ Fin.ext rfl]
      rw [ih (fun i ↦ f i.castSucc),
        show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext rfl, Fin.castSucc_zero]; ring
  linarith [htel n s]

private noncomputable def circStep (a b : ℝ) : ℝ := if a < b then b - a else 1 + b - a

private lemma circStep_eq_of_mod_one {a b d : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hd0 : 0 < d) (hd1 : d < 1)
    (hmod : ∃ m : ℤ, b - a = d + m) : circStep a b = d := by
  obtain ⟨m, hm⟩ := hmod; unfold circStep
  split_ifs with hlt
  · have hm0 : m = 0 := by
      have : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
      have : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      omega
    subst hm0; push_cast at hm; linarith
  · have hm1 : m = -1 := by
      have : (-2 : ℤ) < m := by exact_mod_cast (by linarith : (-2 : ℝ) < m)
      have : m < (0 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 0)
      omega
    subst hm1; push_cast at hm; linarith

private lemma circStep_ge_gap {s : Fin (n + 1) → ℝ} (hs : StrictMono s)
    (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i < 1) (i j : Fin (n + 1)) (hij : i ≠ j) :
    circlePartitionGap s i ≤ circStep (s i) (s j) := by
  unfold circStep
  by_cases hi : i.val < n
  · rw [circlePartitionGap_of_lt s hi]
    split_ifs with hlt
    · exact sub_le_sub_right (hs.monotone
        (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (hs.lt_iff_lt.mp hlt)))) _
    · linarith [hs.monotone (Fin.zero_le j), hs1 ⟨i.val + 1, Nat.succ_lt_succ hi⟩, hs0 0]
  · obtain rfl : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    rw [circlePartitionGap_last,
      ite_eq_right (not_lt.mpr (hs (lt_of_le_of_ne (Fin.le_last j) hij.symm)).le)]
    linarith [hs.monotone (Fin.zero_le j)]

private lemma eq_next_of_circStep_eq_gap {s : Fin (n + 1) → ℝ} (hs : StrictMono s)
    (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i < 1) {i j : Fin (n + 1)} (hij : i ≠ j)
    (heq : circStep (s i) (s j) = circlePartitionGap s i) : j = i + 1 := by
  unfold circStep at heq
  by_cases hi : i.val < n
  · rw [circlePartitionGap_of_lt s hi] at heq
    have hnext : i + 1 = ⟨i.val + 1, Nat.succ_lt_succ hi⟩ := by
      ext; rw [Fin.val_add_one_of_lt (by simpa [Fin.lt_def] using hi)]
    split_ifs at heq with hlt
    · exact (hs.injective (by linarith : s j = s ⟨i.val + 1, Nat.succ_lt_succ hi⟩)).trans hnext.symm
    · linarith [hs.monotone (Fin.zero_le j), hs0 0, hs1 ⟨i.val + 1, Nat.succ_lt_succ hi⟩]
  · obtain rfl : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    rw [circlePartitionGap_last,
      ite_eq_right (not_lt.mpr (hs (lt_of_le_of_ne (Fin.le_last j) hij.symm)).le)] at heq
    rw [hs.injective (by linarith : s j = s 0)]; ext; simp [Fin.val_add, Fin.last]

/-- General circle-partition successor principle (positive orientation): if an injective family
`x : Fin (n + 1) → ℝ` in `[0, 1)` admits a permutation `σ` and step lengths `d j ∈ (0, 1)` summing
to `1` with `x (σ j) - x j ≡ d j (mod 1)`, then conjugating `σ` by `sortPerm x hx` yields the
cyclic successor `i ↦ i + 1` on `Fin (n + 1)`. -/
theorem sortPerm_conj_eq_add_one {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    {σ : Equiv.Perm (Fin (n + 1))} {d : Fin (n + 1) → ℝ}
    (hd0 : ∀ j, 0 < d j) (hd1 : ∀ j, d j < 1) (hsum : ∑ j, d j = 1)
    (hstep : ∀ j, ∃ m : ℤ, x (σ j) - x j = d j + m) :
    ∀ i : Fin (n + 1), (sortPerm x hx).symm (σ (sortPerm x hx i)) = i + 1 := by
  let π := sortPerm x hx; let s := sortedPt x hx
  let τ : Fin (n + 1) → Fin (n + 1) := fun i ↦ π.symm (σ (π i))
  have hs := strictMono_sortedPt x hx
  have hs0 : ∀ i, 0 ≤ s i := fun i ↦ by
    change 0 ≤ sortedPt x hx i; rw [← apply_sortPerm x hx i]; exact hx0 _
  have hs1 : ∀ i, s i < 1 := fun i ↦ by
    change sortedPt x hx i < 1; rw [← apply_sortPerm x hx i]; exact hx1 _
  have hstep_circ : ∀ i, circStep (s i) (s (τ i)) = d (π i) := fun i ↦ by
    rw [show s i = x (π i) from (apply_sortPerm x hx i).symm,
      show s (τ i) = x (σ (π i)) from sortedPt_symm_sortPerm x hx (σ (π i))]
    exact circStep_eq_of_mod_one (hx0 _) (hx1 _) (hx0 _) (hx1 _) (hd0 _) (hd1 _) (hstep _)
  have hne : ∀ i, i ≠ τ i := fun i heq ↦ by
    have hcirc := hstep_circ i; rw [← heq] at hcirc
    have : circStep (s i) (s i) = 1 := by unfold circStep; simp
    linarith [hd1 (π i)]
  have hle : ∀ i, circlePartitionGap s i ≤ d (π i) := fun i ↦
    (hstep_circ i) ▸ circStep_ge_gap hs hs0 hs1 i (τ i) (hne i)
  have hsum_eq : ∑ i : Fin (n + 1), circlePartitionGap s i = ∑ i : Fin (n + 1), d (π i) := by
    rw [sum_circlePartitionGap, Equiv.sum_comp π d, hsum]
  intro i
  have heq := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hle k)).mp hsum_eq i (Finset.mem_univ i)
  exact eq_next_of_circStep_eq_gap hs hs0 hs1 (hne i) ((hstep_circ i).trans heq.symm)

/-- General circle-partition gap identification (positive orientation): under the hypotheses of
`sortPerm_conj_eq_add_one`, the `i`-th circular gap equals `d (sortPerm x hx i)`. -/
theorem circlePartitionGap_sortedPt_eq_apply_sortPerm {x : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    {σ : Equiv.Perm (Fin (n + 1))} {d : Fin (n + 1) → ℝ}
    (hd0 : ∀ j, 0 < d j) (hd1 : ∀ j, d j < 1) (hsum : ∑ j, d j = 1)
    (hstep : ∀ j, ∃ m : ℤ, x (σ j) - x j = d j + m) (i : Fin (n + 1)) :
    circlePartitionGap (sortedPt x hx) i = d (sortPerm x hx i) := by
  have hconj := sortPerm_conj_eq_add_one hx hx0 hx1 hd0 hd1 hsum hstep i
  have hσ : x (σ (sortPerm x hx i)) = sortedPt x hx (i + 1) := by
    rw [← hconj, sortedPt_symm_sortPerm]
  have hcirc := circStep_eq_of_mod_one (hx0 _) (hx1 _) (hx0 _) (hx1 _)
    (hd0 _) (hd1 _) (hstep (sortPerm x hx i))
  rw [apply_sortPerm x hx i, hσ] at hcirc; rw [← hcirc]; unfold circStep
  by_cases hi : i.val < n
  · rw [circlePartitionGap_of_lt _ hi]
    have hnext : i + 1 = ⟨i.val + 1, Nat.succ_lt_succ hi⟩ := by
      ext; rw [Fin.val_add_one_of_lt (by simpa [Fin.lt_def] using hi)]
    rw [hnext, ite_eq_left (strictMono_sortedPt x hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)))]
  · obtain rfl : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    rw [circlePartitionGap_last,
      show Fin.last n + 1 = (0 : Fin (n + 1)) by ext; simp [Fin.val_add, Fin.last],
      ite_eq_right (not_lt.mpr ((strictMono_sortedPt x hx).monotone (Fin.zero_le _)))]

private lemma inv_step_of_neg {x d : Fin (n + 1) → ℝ} {σ : Equiv.Perm (Fin (n + 1))}
    (hstep : ∀ j, ∃ m : ℤ, x (σ j) - x j = -d j + m) :
    ∀ j, ∃ m : ℤ, x (σ.symm j) - x j = d (σ.symm j) + m := fun j ↦ by
  obtain ⟨m, hm⟩ := hstep (σ.symm j); rw [Equiv.apply_symm_apply] at hm
  exact ⟨-m, by push_cast; linarith⟩

/-- General circle-partition successor principle (negative orientation): if `x (σ j) - x j ≡ -d j`
mod `1` with `d j ∈ (0, 1)` summing to `1`, then conjugating `σ` by `sortPerm x hx` yields the
cyclic predecessor `i ↦ i - 1` on `Fin (n + 1)`. -/
theorem sortPerm_conj_eq_sub_one {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    {σ : Equiv.Perm (Fin (n + 1))} {d : Fin (n + 1) → ℝ}
    (hd0 : ∀ j, 0 < d j) (hd1 : ∀ j, d j < 1) (hsum : ∑ j, d j = 1)
    (hstep : ∀ j, ∃ m : ℤ, x (σ j) - x j = -d j + m) :
    ∀ i : Fin (n + 1), (sortPerm x hx).symm (σ (sortPerm x hx i)) = i - 1 := by
  have hpos := sortPerm_conj_eq_add_one hx hx0 hx1 (fun _ ↦ hd0 _) (fun _ ↦ hd1 _)
    (by rw [Equiv.sum_comp σ.symm d, hsum]) (inv_step_of_neg hstep)
  intro i; have h := hpos (i - 1); rw [sub_add_cancel] at h
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    congrArg (fun k ↦ (sortPerm x hx).symm (σ (sortPerm x hx k))) h.symm

/-- General circle-partition gap identification (negative orientation): under the hypotheses of
`sortPerm_conj_eq_sub_one`, the `i`-th circular gap equals `d (σ.symm (sortPerm x hx i))`. -/
theorem circlePartitionGap_sortedPt_eq_symm_sortPerm {x : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    {σ : Equiv.Perm (Fin (n + 1))} {d : Fin (n + 1) → ℝ}
    (hd0 : ∀ j, 0 < d j) (hd1 : ∀ j, d j < 1) (hsum : ∑ j, d j = 1)
    (hstep : ∀ j, ∃ m : ℤ, x (σ j) - x j = -d j + m) (i : Fin (n + 1)) :
    circlePartitionGap (sortedPt x hx) i = d (σ.symm (sortPerm x hx i)) :=
  circlePartitionGap_sortedPt_eq_apply_sortPerm hx hx0 hx1 (fun _ ↦ hd0 _) (fun _ ↦ hd1 _)
    (by rw [Equiv.sum_comp σ.symm d, hsum]) (inv_step_of_neg hstep) i

/-- Unified circle-partition gap bijection: for either orientation (`x (σ j) - x j ≡ ± d j` mod
`1`), there exists `e : Equiv.Perm (Fin (n + 1))` with
`circlePartitionGap (sortedPt x hx) i = d (e i)` for all `i`. -/
theorem exists_equiv_circlePartitionGap_sortedPt_eq {x : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    {σ : Equiv.Perm (Fin (n + 1))} {d : Fin (n + 1) → ℝ}
    (hd0 : ∀ j, 0 < d j) (hd1 : ∀ j, d j < 1) (hsum : ∑ j, d j = 1)
    (hstep : (∀ j, ∃ m : ℤ, x (σ j) - x j = d j + m) ∨
      (∀ j, ∃ m : ℤ, x (σ j) - x j = -d j + m)) :
    ∃ e : Equiv.Perm (Fin (n + 1)), ∀ i, circlePartitionGap (sortedPt x hx) i = d (e i) := by
  rcases hstep with hpos | hneg
  · exact ⟨sortPerm x hx,
      circlePartitionGap_sortedPt_eq_apply_sortPerm hx hx0 hx1 hd0 hd1 hsum hpos⟩
  · exact ⟨(sortPerm x hx).trans σ.symm, fun i ↦
      circlePartitionGap_sortedPt_eq_symm_sortPerm hx hx0 hx1 hd0 hd1 hsum hneg i⟩

/-- Adjacent-pair separation (interior case): under the positive-orientation circle-partition
successor hypotheses, if `x j < x (σ j)` then no point `x l` lies strictly between `x j` and
`x (σ j)`. -/
theorem not_lt_and_lt_of_lt_apply {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    {σ : Equiv.Perm (Fin (n + 1))} {d : Fin (n + 1) → ℝ}
    (hd0 : ∀ j, 0 < d j) (hd1 : ∀ j, d j < 1) (hsum : ∑ j, d j = 1)
    (hstep : ∀ j, ∃ m : ℤ, x (σ j) - x j = d j + m)
    {j : Fin (n + 1)} (hlt : x j < x (σ j)) (l : Fin (n + 1)) :
    ¬ (x j < x l ∧ x l < x (σ j)) := by
  rintro ⟨h1, h2⟩
  let π := sortPerm x hx; have hs := strictMono_sortedPt x hx
  have hconj := sortPerm_conj_eq_add_one hx hx0 hx1 hd0 hd1 hsum hstep (π.symm j)
  rw [Equiv.apply_symm_apply] at hconj
  have hlt' : π.symm j < π.symm (σ j) := by
    rwa [← hs.lt_iff_lt, sortedPt_symm_sortPerm, sortedPt_symm_sortPerm]
  have h1v : (π.symm j).val < (π.symm l).val := by
    change π.symm j < π.symm l
    rwa [← hs.lt_iff_lt, sortedPt_symm_sortPerm, sortedPt_symm_sortPerm]
  have h2v : (π.symm l).val < (π.symm j + 1).val := by
    change π.symm l < π.symm j + 1; rw [← hconj]
    rwa [← hs.lt_iff_lt, sortedPt_symm_sortPerm, sortedPt_symm_sortPerm]
  have hlt_n : (π.symm j).val < n := by
    by_contra hge
    have hlast : π.symm j = Fin.last n :=
      Fin.ext (by have := (π.symm j).isLt; simp [Fin.last]; omega)
    have h0 : Fin.last n + 1 = (0 : Fin (n + 1)) := by ext; simp [Fin.val_add, Fin.last]
    rw [hconj, hlast, h0] at hlt'; exact not_lt_of_ge (Fin.zero_le _) hlt'
  have hval : (π.symm j + 1).val = (π.symm j).val + 1 :=
    Fin.val_add_one_of_lt (by simpa [Fin.lt_def] using hlt_n)
  omega

/-- Adjacent-pair extremality (wrap-around case): under the positive-orientation circle-partition
successor hypotheses, if `x (σ j) < x j` then `x (σ j)` is the minimum and `x j` is the maximum of
the entire family `x`. -/
theorem le_and_le_of_apply_lt {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    {σ : Equiv.Perm (Fin (n + 1))} {d : Fin (n + 1) → ℝ}
    (hd0 : ∀ j, 0 < d j) (hd1 : ∀ j, d j < 1) (hsum : ∑ j, d j = 1)
    (hstep : ∀ j, ∃ m : ℤ, x (σ j) - x j = d j + m)
    {j : Fin (n + 1)} (hlt : x (σ j) < x j) (l : Fin (n + 1)) :
    x (σ j) ≤ x l ∧ x l ≤ x j := by
  let π := sortPerm x hx; have hs := strictMono_sortedPt x hx
  have hconj := sortPerm_conj_eq_add_one hx hx0 hx1 hd0 hd1 hsum hstep (π.symm j)
  rw [Equiv.apply_symm_apply] at hconj
  have hlt_idx : π.symm j + 1 < π.symm j := hconj ▸ by
    rwa [← hs.lt_iff_lt, sortedPt_symm_sortPerm, sortedPt_symm_sortPerm]
  have hlast : π.symm j = Fin.last n := by
    by_contra hne
    have hlt_n : (π.symm j).val < n :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (π.symm j).isLt) fun h ↦ hne (Fin.ext h)
    have hval : (π.symm j + 1).val = (π.symm j).val + 1 :=
      Fin.val_add_one_of_lt (by simpa [Fin.lt_def] using hlt_n)
    have hlt_v : (π.symm j + 1).val < (π.symm j).val := hlt_idx
    omega
  have hzero : π.symm (σ j) = 0 := by rw [hconj, hlast]; ext; simp [Fin.val_add, Fin.last]
  refine ⟨?_, ?_⟩
  · rw [← sortedPt_symm_sortPerm x hx (σ j), ← sortedPt_symm_sortPerm x hx l, hzero]
    exact hs.monotone (Fin.zero_le _)
  · rw [← sortedPt_symm_sortPerm x hx l, ← sortedPt_symm_sortPerm x hx j, hlast]
    exact hs.monotone (Fin.le_last _)

end CirclePartition

/-! ### Finite Rotation Orbit and Three-Distance Gap Lengths -/

section OrbitAndGaps

/-- The `j`-th fractional rotation orbit point `{j * α} ∈ [0, 1)` for `j : Fin (n + 1)`. -/
noncomputable def fractOrbitPt (α : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ := Int.fract ((j : ℝ) * α)

theorem fractOrbitPt_def (α : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    fractOrbitPt α n j = Int.fract ((j : ℝ) * α) := rfl

@[simp, grind =]
theorem fractOrbitPt_zero (α : ℝ) (n : ℕ) : fractOrbitPt α n 0 = 0 := by simp [fractOrbitPt_def]

/-- Nonnegativity `0 ≤ fractOrbitPt α n j`. -/
theorem fractOrbitPt_nonneg (α : ℝ) (n : ℕ) (j : Fin (n + 1)) : 0 ≤ fractOrbitPt α n j :=
  Int.fract_nonneg _

/-- Upper bound `fractOrbitPt α n j < 1`. -/
theorem fractOrbitPt_lt_one (α : ℝ) (n : ℕ) (j : Fin (n + 1)) : fractOrbitPt α n j < 1 :=
  Int.fract_lt_one _

/-- For irrational `α`, the finite orbit map `fractOrbitPt α n : Fin (n + 1) → ℝ` is injective. -/
theorem injective_fractOrbitPt {α : ℝ} (hα : Irrational α) (n : ℕ) :
    Function.Injective (fractOrbitPt α n) := fun j₁ j₂ h ↦ by
  by_contra hne
  have hne' := fract_intCast_mul_ne_of_ne hα
    (show (j₁.val : ℤ) ≠ (j₂.val : ℤ) from fun heq ↦ hne (Fin.ext (by exact_mod_cast heq)))
  simp only [Int.cast_natCast] at hne'; exact hne' h

/-- Finite set `{0, {α}, …, {nα}} ⊂ [0, 1)` of the first `n + 1` rotation orbit points. -/
noncomputable def fractOrbitFinset (α : ℝ) (n : ℕ) : Finset ℝ :=
  Finset.univ.image (fractOrbitPt α n)

theorem fractOrbitFinset_def (α : ℝ) (n : ℕ) :
    fractOrbitFinset α n = Finset.univ.image (fractOrbitPt α n) := rfl

@[simp, grind =]
theorem mem_fractOrbitFinset {α : ℝ} {n : ℕ} {y : ℝ} :
    y ∈ fractOrbitFinset α n ↔ ∃ j : Fin (n + 1), fractOrbitPt α n j = y := by
  simp [fractOrbitFinset_def]

/-- For irrational `α`, `fractOrbitFinset α n` has cardinality `n + 1`. -/
theorem card_fractOrbitFinset {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (fractOrbitFinset α n).card = n + 1 := by
  rw [fractOrbitFinset_def, Finset.card_image_of_injective _ (injective_fractOrbitPt hα n),
    Finset.card_fin]

/-- The `i`-th point in the strictly increasing enumeration of `{0, {α}, …, {nα}}`. -/
noncomputable def sortedOrbitPt {α : ℝ} (hα : Irrational α) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  sortedPt (fractOrbitPt α n) (injective_fractOrbitPt hα n) i

theorem sortedOrbitPt_def {α : ℝ} (hα : Irrational α) (n : ℕ) (i : Fin (n + 1)) :
    sortedOrbitPt hα n i = sortedPt (fractOrbitPt α n) (injective_fractOrbitPt hα n) i := rfl

/-- Strict monotonicity of `sortedOrbitPt hα n`. -/
theorem strictMono_sortedOrbitPt {α : ℝ} (hα : Irrational α) (n : ℕ) :
    StrictMono (sortedOrbitPt hα n) := strictMono_sortedPt _ _

/-- The `i`-th circular gap length of the orbit partition `{0, {α}, …, {nα}}` on `[0, 1)`. -/
noncomputable def orbitPartitionGap {α : ℝ} (hα : Irrational α) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  circlePartitionGap (sortedOrbitPt hα n) i

theorem orbitPartitionGap_def {α : ℝ} (hα : Irrational α) (n : ℕ) (i : Fin (n + 1)) :
    orbitPartitionGap hα n i = circlePartitionGap (sortedOrbitPt hα n) i := rfl

/-- First Steinhaus–Sós gap length `g₁(α, k) = D_k(α)`. -/
noncomputable def threeDistGapOne (α : ℝ) (k : ℕ) : ℝ := cfApproxDist α k

theorem threeDistGapOne_def (α : ℝ) (k : ℕ) : threeDistGapOne α k = cfApproxDist α k := rfl

/-- Second Steinhaus–Sós gap length `g₂(α, k, μ) = D_{k-1}(α) - μ * D_k(α)`. -/
noncomputable def threeDistGapTwo (α : ℝ) (k μ : ℕ) : ℝ :=
  cfApproxDistPred α k - (μ : ℝ) * cfApproxDist α k

theorem threeDistGapTwo_def (α : ℝ) (k μ : ℕ) :
    threeDistGapTwo α k μ = cfApproxDistPred α k - (μ : ℝ) * cfApproxDist α k := rfl

/-- Third Steinhaus–Sós gap length `g₃(α, k, μ) = D_{k-1}(α) - (μ - 1) * D_k(α)`. -/
noncomputable def threeDistGapThree (α : ℝ) (k μ : ℕ) : ℝ :=
  cfApproxDistPred α k - ((μ : ℝ) - 1) * cfApproxDist α k

theorem threeDistGapThree_def (α : ℝ) (k μ : ℕ) :
    threeDistGapThree α k μ = cfApproxDistPred α k - ((μ : ℝ) - 1) * cfApproxDist α k := rfl

@[simp, grind =]
theorem threeDistGapThree_eq_two_add_one (α : ℝ) (k μ : ℕ) :
    threeDistGapThree α k μ = threeDistGapTwo α k μ + threeDistGapOne α k := by
  rw [threeDistGapThree_def, threeDistGapTwo_def, threeDistGapOne_def]; ring

/-- Rewriting `g₂(α, k, μ)` in terms of `D_{k+1}` and `(a_{k+1} - μ) * D_k`. -/
theorem threeDistGapTwo_eq_sub_mul_add {α : ℝ} (hα : Irrational α) (k μ : ℕ) :
    threeDistGapTwo α k μ =
      cfApproxDist α (k + 1) + ((cfPartQuotNat α (k + 1) : ℝ) - μ) * cfApproxDist α k := by
  rw [threeDistGapTwo_def, ← cfApproxDist_succ_add_mul_eq hα k]; ring

/-- Rewriting `g₃(α, k, μ)` in terms of `D_{k+1}` and `(a_{k+1} - μ + 1) * D_k`. -/
theorem threeDistGapThree_eq_sub_mul_add {α : ℝ} (hα : Irrational α) (k μ : ℕ) :
    threeDistGapThree α k μ =
      cfApproxDist α (k + 1) + ((cfPartQuotNat α (k + 1) : ℝ) - μ + 1) * cfApproxDist α k := by
  rw [threeDistGapThree_def, ← cfApproxDist_succ_add_mul_eq hα k]; ring

/-- Strict positivity `0 < threeDistGapOne α k` for irrational `α`. -/
theorem threeDistGapOne_pos {α : ℝ} (hα : Irrational α) (k : ℕ) : 0 < threeDistGapOne α k :=
  cfApproxDist_pos hα k

/-- Strict upper bound `threeDistGapOne α k < 1` for irrational `α`. -/
theorem threeDistGapOne_lt_one {α : ℝ} (hα : Irrational α) (k : ℕ) : threeDistGapOne α k < 1 := by
  rw [threeDistGapOne_def]
  have h1 : (1 : ℝ) ≤ (convDen α (k + 1) : ℝ) := by exact_mod_cast one_le_convDen hα (k + 1)
  exact (cfApproxDist_lt_one_div_convDen hα k).trans_le (by rw [div_le_one (by linarith)]; exact h1)

/-- Strict positivity `0 < threeDistGapTwo α k μ` for irrational `α` and `μ ≤ a_{k+1}(α)`. -/
theorem threeDistGapTwo_pos {α : ℝ} (hα : Irrational α) {k μ : ℕ}
    (hμ : μ ≤ cfPartQuotNat α (k + 1)) : 0 < threeDistGapTwo α k μ := by
  rw [threeDistGapTwo_eq_sub_mul_add hα k μ]
  have h1 := cfApproxDist_pos hα (k + 1)
  have h2 : (μ : ℝ) ≤ (cfPartQuotNat α (k + 1) : ℝ) := by exact_mod_cast hμ
  nlinarith [cfApproxDist_nonneg α k]

/-- Strict upper bound `threeDistGapTwo α k μ < 1` for irrational `α` and `1 ≤ μ`. -/
theorem threeDistGapTwo_lt_one {α : ℝ} (hα : Irrational α) {k μ : ℕ} (hμ : 1 ≤ μ) :
    threeDistGapTwo α k μ < 1 := by
  rw [threeDistGapTwo_def]
  have hpred : cfApproxDistPred α k ≤ 1 := by
    cases k with | zero => simp | succ m => exact (threeDistGapOne_lt_one hα m).le
  linarith [mul_pos (by exact_mod_cast hμ : (0 : ℝ) < μ) (cfApproxDist_pos hα k)]

/-- Strict positivity `0 < threeDistGapThree α k μ` for irrational `α` and `μ ≤ a_{k+1}(α)`. -/
theorem threeDistGapThree_pos {α : ℝ} (hα : Irrational α) {k μ : ℕ}
    (hμ : μ ≤ cfPartQuotNat α (k + 1)) : 0 < threeDistGapThree α k μ := by
  rw [threeDistGapThree_eq_two_add_one]
  linarith [threeDistGapTwo_pos hα hμ, threeDistGapOne_pos hα k]

/-- Strict upper bound `threeDistGapThree α k μ < 1` for irrational `α` and `1 ≤ μ` whenever
`1 ≤ k` or `2 ≤ μ`. -/
theorem threeDistGapThree_lt_one {α : ℝ} (hα : Irrational α) {k μ : ℕ} (hμ : 1 ≤ μ)
    (hcase : 1 ≤ k ∨ 2 ≤ μ) : threeDistGapThree α k μ < 1 := by
  rw [threeDistGapThree_def]
  rcases hcase with hk | hμ2
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [cfApproxDistPred_succ]
    have hμ' : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
    have hnn : 0 ≤ ((μ : ℝ) - 1) * cfApproxDist α (m + 1) :=
      mul_nonneg (by linarith) (cfApproxDist_nonneg α _)
    have hlt : cfApproxDist α m < 1 := threeDistGapOne_lt_one hα m; linarith
  · have hpred : cfApproxDistPred α k ≤ 1 := by
      cases k with | zero => simp | succ m => exact (threeDistGapOne_lt_one hα m).le
    have hμ' : (2 : ℝ) ≤ μ := by exact_mod_cast hμ2
    linarith [mul_pos (by linarith : (0 : ℝ) < (μ : ℝ) - 1) (cfApproxDist_pos hα k)]

/-- Pairwise distinctness `g₁ ≠ g₂` for irrational `α`, any `k`, and any `μ`. -/
theorem threeDistGapOne_ne_two {α : ℝ} (hα : Irrational α) (k μ : ℕ) :
    threeDistGapOne α k ≠ threeDistGapTwo α k μ := by
  intro heq; rw [threeDistGapOne_def, threeDistGapTwo_eq_sub_mul_add hα k μ] at heq
  set m : ℤ := (1 + μ : ℤ) - (cfPartQuotNat α (k + 1) : ℤ)
  have h1 : cfApproxDist α (k + 1) = (m : ℝ) * cfApproxDist α k := by push_cast [m]; linarith
  have hpos1 := cfApproxDist_pos hα (k + 1); have hpos0 := cfApproxDist_pos hα k
  have hlt := cfApproxDist_succ_lt hα k
  have hm1 : (0 : ℤ) < m := by exact_mod_cast (by nlinarith : (0 : ℝ) < m)
  have hm2 : m < (1 : ℤ) := by exact_mod_cast (by nlinarith : (m : ℝ) < 1)
  omega

/-- Pairwise distinctness `g₁ ≠ g₃` for irrational `α` and `μ ≤ a_{k+1}(α)`. -/
theorem threeDistGapOne_ne_three {α : ℝ} (hα : Irrational α) {k μ : ℕ}
    (hμ : μ ≤ cfPartQuotNat α (k + 1)) : threeDistGapOne α k ≠ threeDistGapThree α k μ := by
  rw [threeDistGapThree_eq_two_add_one]; linarith [threeDistGapTwo_pos hα hμ]

/-- Pairwise distinctness `g₂ ≠ g₃` for irrational `α`. -/
theorem threeDistGapTwo_ne_three {α : ℝ} (hα : Irrational α) (k μ : ℕ) :
    threeDistGapTwo α k μ ≠ threeDistGapThree α k μ := by
  rw [threeDistGapThree_eq_two_add_one]; linarith [threeDistGapOne_pos hα k]

end OrbitAndGaps

/-! ### Explicit Ostrowski Three-Piece Successor Permutation -/

section OstrowskiStep

/-- Forward map of the three-piece Ostrowski successor permutation on `Fin (n + 1)`:
`j ↦ j + q_k` if `j + q_k ≤ n`, `j ↦ j - (μ q_k + q_{k-1})` if `j ≥ μ q_k + q_{k-1}`, and
`j ↦ j - ((μ - 1) q_k + q_{k-1})` otherwise. -/
noncomputable def ostrowskiStepFun (α : ℝ) (n k μ : ℕ) (j : Fin (n + 1)) : Fin (n + 1) :=
  if h1 : j.val + convDen α k ≤ n then ⟨j.val + convDen α k, Nat.lt_succ_of_le h1⟩
  else if μ * convDen α k + convDenPred α k ≤ j.val then
    ⟨j.val - (μ * convDen α k + convDenPred α k), by omega⟩
  else ⟨j.val - ((μ - 1) * convDen α k + convDenPred α k), by omega⟩

theorem ostrowskiStepFun_def (α : ℝ) (n k μ : ℕ) (j : Fin (n + 1)) :
    ostrowskiStepFun α n k μ j =
      if h1 : j.val + convDen α k ≤ n then ⟨j.val + convDen α k, Nat.lt_succ_of_le h1⟩
      else if μ * convDen α k + convDenPred α k ≤ j.val then
        ⟨j.val - (μ * convDen α k + convDenPred α k), by omega⟩
      else ⟨j.val - ((μ - 1) * convDen α k + convDenPred α k), by omega⟩ := rfl

/-- Inverse map of the three-piece Ostrowski successor permutation on `Fin (n + 1)` associated to
`IsOstrowskiRep α n k μ r`. -/
noncomputable def ostrowskiStepInvFun {α : ℝ} {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) (j : Fin (n + 1)) : Fin (n + 1) :=
  if h1 : j.val ≤ r then
    ⟨j.val + (μ * convDen α k + convDenPred α k), by rcases hrep with ⟨hn, -, -, -⟩; omega⟩
  else if h2 : j.val < convDen α k then
    ⟨j.val + ((μ - 1) * convDen α k + convDenPred α k), by
      rcases hrep with ⟨hn, hμ1, -, -⟩
      have : (μ - 1) * convDen α k + convDen α k = μ * convDen α k := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hμ1]
      omega⟩
  else ⟨j.val - convDen α k, by omega⟩

theorem ostrowskiStepInvFun_def {α : ℝ} {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) (j : Fin (n + 1)) :
    (ostrowskiStepInvFun hrep j).val =
      if j.val ≤ r then j.val + (μ * convDen α k + convDenPred α k)
      else if j.val < convDen α k then j.val + ((μ - 1) * convDen α k + convDenPred α k)
      else j.val - convDen α k := by
  unfold ostrowskiStepInvFun; split_ifs <;> rfl

/-- The explicit three-piece Ostrowski successor permutation on `Fin (n + 1)` associated to an
Ostrowski numeration representation `IsOstrowskiRep α n k μ r`. -/
noncomputable def ostrowskiStepEquiv {α : ℝ} {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) : Equiv.Perm (Fin (n + 1)) where
  toFun := ostrowskiStepFun α n k μ
  invFun := ostrowskiStepInvFun hrep
  left_inv j := by
    have hn := hrep.1; have hμ1 := hrep.2.1; have hr := hrep.2.2.2
    have hmul : (μ - 1) * convDen α k + convDen α k = μ * convDen α k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hμ1]
    ext; rw [ostrowskiStepInvFun_def hrep, ostrowskiStepFun_def]
    split_ifs <;> dsimp only at * <;> omega
  right_inv j := by
    have hn := hrep.1; have hμ1 := hrep.2.1; have hr := hrep.2.2.2
    have hmul : (μ - 1) * convDen α k + convDen α k = μ * convDen α k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hμ1]
    ext; rw [ostrowskiStepFun_def]; have hv := ostrowskiStepInvFun_def hrep j
    split_ifs at hv ⊢ <;> dsimp only at * <;> omega

@[simp, grind =]
theorem ostrowskiStepEquiv_apply {α : ℝ} {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) (j : Fin (n + 1)) :
    ostrowskiStepEquiv hrep j = ostrowskiStepFun α n k μ j := rfl

@[simp, grind =]
theorem ostrowskiStepEquiv_symm_apply {α : ℝ} {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) (j : Fin (n + 1)) :
    (ostrowskiStepEquiv hrep).symm j = ostrowskiStepInvFun hrep j := rfl

/-- Step length assigned to each index `j : Fin (n + 1)` under the Ostrowski three-piece
decomposition. -/
noncomputable def ostrowskiStepLen (α : ℝ) (n k μ : ℕ) (j : Fin (n + 1)) : ℝ :=
  if j.val + convDen α k ≤ n then threeDistGapOne α k
  else if μ * convDen α k + convDenPred α k ≤ j.val then threeDistGapTwo α k μ
  else threeDistGapThree α k μ

theorem ostrowskiStepLen_def (α : ℝ) (n k μ : ℕ) (j : Fin (n + 1)) :
    ostrowskiStepLen α n k μ j =
      if j.val + convDen α k ≤ n then threeDistGapOne α k
      else if μ * convDen α k + convDenPred α k ≤ j.val then threeDistGapTwo α k μ
      else threeDistGapThree α k μ := rfl

@[simp, grind =]
theorem ostrowskiStepLen_of_add_le {α : ℝ} {n k μ : ℕ} {j : Fin (n + 1)}
    (h : j.val + convDen α k ≤ n) : ostrowskiStepLen α n k μ j = threeDistGapOne α k :=
  ite_eq_left h

theorem ostrowskiStepLen_of_mul_add_le {α : ℝ} {n k μ : ℕ} {j : Fin (n + 1)}
    (h1 : ¬ j.val + convDen α k ≤ n) (h2 : μ * convDen α k + convDenPred α k ≤ j.val) :
    ostrowskiStepLen α n k μ j = threeDistGapTwo α k μ := by
  rw [ostrowskiStepLen_def, ite_eq_right h1, ite_eq_left h2]

theorem ostrowskiStepLen_of_lt {α : ℝ} {n k μ : ℕ} {j : Fin (n + 1)}
    (h1 : ¬ j.val + convDen α k ≤ n) (h2 : ¬ μ * convDen α k + convDenPred α k ≤ j.val) :
    ostrowskiStepLen α n k μ j = threeDistGapThree α k μ := by
  rw [ostrowskiStepLen_def, ite_eq_right h1, ite_eq_right h2]

private lemma card_fin_Ico {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦ a ≤ j.val ∧ j.val < b).card = b - a := by
  let f : Fin (b - a) → Fin (n + 1) := fun i ↦ ⟨a + i.val, by omega⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  have hset : (Finset.univ.filter fun j : Fin (n + 1) ↦ a ≤ j.val ∧ j.val < b) =
      Finset.univ.image f := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨j.val - a, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩,
      fun ⟨i, hi⟩ ↦ by subst hi; dsimp [f]; omega⟩
  rw [hset, Finset.card_image_of_injective _ hf, Finset.card_fin]

private lemma card_piece_one {α : ℝ} {n k μ r : ℕ} (hrep : IsOstrowskiRep α n k μ r) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦ j.val + convDen α k ≤ n).card =
      n + 1 - convDen α k := by
  rcases hrep with ⟨hn, hμ1, -, hr⟩
  have hqk : convDen α k ≤ μ * convDen α k := by simpa using Nat.mul_le_mul_right _ hμ1
  rw [show (Finset.univ.filter fun j : Fin (n + 1) ↦ j.val + convDen α k ≤ n) =
        Finset.univ.filter fun j : Fin (n + 1) ↦ 0 ≤ j.val ∧ j.val < n + 1 - convDen α k by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
    card_fin_Ico (Nat.zero_le _) (by omega), Nat.sub_zero]

private lemma card_piece_two {α : ℝ} {n k μ r : ℕ} (hrep : IsOstrowskiRep α n k μ r) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦
      ¬ j.val + convDen α k ≤ n ∧ μ * convDen α k + convDenPred α k ≤ j.val).card = r + 1 := by
  rcases hrep with ⟨hn, -, -, hr⟩
  rw [show (Finset.univ.filter fun j : Fin (n + 1) ↦
        ¬ j.val + convDen α k ≤ n ∧ μ * convDen α k + convDenPred α k ≤ j.val) =
        Finset.univ.filter fun j : Fin (n + 1) ↦
          μ * convDen α k + convDenPred α k ≤ j.val ∧ j.val < n + 1 by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.isLt; omega,
    card_fin_Ico (by omega) le_rfl]; omega

private lemma card_piece_three {α : ℝ} {n k μ r : ℕ} (hrep : IsOstrowskiRep α n k μ r) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦
      ¬ j.val + convDen α k ≤ n ∧ ¬ μ * convDen α k + convDenPred α k ≤ j.val).card =
      convDen α k - r - 1 := by
  rcases hrep with ⟨hn, hμ1, -, hr⟩
  have hqk : convDen α k ≤ μ * convDen α k := by simpa using Nat.mul_le_mul_right _ hμ1
  rw [show (Finset.univ.filter fun j : Fin (n + 1) ↦
        ¬ j.val + convDen α k ≤ n ∧ ¬ μ * convDen α k + convDenPred α k ≤ j.val) =
        Finset.univ.filter fun j : Fin (n + 1) ↦
          n + 1 - convDen α k ≤ j.val ∧ j.val < μ * convDen α k + convDenPred α k by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
    card_fin_Ico (by omega) (by omega)]; omega

/-- Weighted Bézout identity `q_k * D_{k-1} + q_{k-1} * D_k = 1` for irrational `α` and all
`k : ℕ`. -/
theorem convDen_mul_cfApproxDistPred_add {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (convDen α k : ℝ) * cfApproxDistPred α k + (convDenPred α k : ℝ) * cfApproxDist α k = 1 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [cfApproxDistPred_succ, convDenPred_succ,
      cfApproxDist_eq_neg_one_pow_mul hα k, cfApproxDist_eq_neg_one_pow_mul hα (k + 1)]
    have hdet : (convNum α k : ℝ) * (convDen α (k + 1) : ℝ) -
        (convDen α k : ℝ) * (convNum α (k + 1) : ℝ) = (-1 : ℝ) ^ (k + 1) := by
      exact_mod_cast convNumPred_mul_convDen_sub hα (k + 1)
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [pow_succ] at hdet ⊢; linear_combination -(-1 : ℝ) ^ k * hdet + hsq

/-- For irrational `α` and an Ostrowski representation `IsOstrowskiRep α n k μ r`, the Ostrowski
step lengths `ostrowskiStepLen α n k μ j` sum to `1`. -/
theorem sum_ostrowskiStepLen {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) :
    ∑ j : Fin (n + 1), ostrowskiStepLen α n k μ j = 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (n + 1) ↦ j.val + convDen α k ≤ n),
    ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun j : Fin (n + 1) ↦ ¬ j.val + convDen α k ≤ n)
      (fun j : Fin (n + 1) ↦ μ * convDen α k + convDenPred α k ≤ j.val)]
  simp only [Finset.filter_filter]
  rw [Finset.sum_congr rfl fun j hj ↦ ostrowskiStepLen_of_add_le (Finset.mem_filter.mp hj).2,
    Finset.sum_congr rfl fun j hj ↦
      ostrowskiStepLen_of_mul_add_le (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2,
    Finset.sum_congr rfl fun j hj ↦
      ostrowskiStepLen_of_lt (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
    card_piece_one hrep, card_piece_two hrep, card_piece_three hrep,
    threeDistGapOne_def, threeDistGapTwo_def, threeDistGapThree_def]
  rcases hrep with ⟨hn, hμ1, -, hr⟩
  have hqk : convDen α k ≤ μ * convDen α k := by simpa using Nat.mul_le_mul_right _ hμ1
  have hc1 : ((n + 1 - convDen α k : ℕ) : ℝ) = (n : ℝ) + 1 - (convDen α k : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc3 : ((convDen α k - r - 1 : ℕ) : ℝ) = (convDen α k : ℝ) - (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hnr : (n : ℝ) = (μ : ℝ) * (convDen α k : ℝ) + (convDenPred α k : ℝ) + (r : ℝ) := by
    exact_mod_cast hn
  rw [hc1, hc3, hnr]; push_cast
  linear_combination convDen_mul_cfApproxDistPred_add hα k

private lemma ostrowskiStepLen_pos_and_lt_one {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) (j : Fin (n + 1)) :
    0 < ostrowskiStepLen α n k μ j ∧ ostrowskiStepLen α n k μ j < 1 := by
  rcases hrep with ⟨hn, hμ1, hμ2, hr⟩; rw [ostrowskiStepLen_def]
  split_ifs with h1 h2
  · exact ⟨threeDistGapOne_pos hα k, threeDistGapOne_lt_one hα k⟩
  · exact ⟨threeDistGapTwo_pos hα hμ2, threeDistGapTwo_lt_one hα hμ1⟩
  · refine ⟨threeDistGapThree_pos hα hμ2, threeDistGapThree_lt_one hα hμ1 ?_⟩
    by_cases hk : 1 ≤ k
    · exact Or.inl hk
    · obtain rfl : k = 0 := by omega
      simp only [convDen_zero, convDenPred_zero, mul_one, add_zero] at h1 h2 hn hr; omega

private lemma cfApproxDistPred_eq_neg_one_pow_mul {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfApproxDistPred α k =
      -((-1 : ℝ) ^ k * ((convDenPred α k : ℝ) * α - (convNumPred α k : ℝ))) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [cfApproxDistPred_succ, convDenPred_succ, convNumPred_succ,
      cfApproxDist_eq_neg_one_pow_mul hα k, pow_succ]; ring

private lemma fractOrbitPt_ostrowskiStep_mod_one {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) (j : Fin (n + 1)) :
    ∃ m : ℤ, fractOrbitPt α n (ostrowskiStepEquiv hrep j) - fractOrbitPt α n j =
      (-1 : ℝ) ^ k * ostrowskiStepLen α n k μ j + m := by
  rw [ostrowskiStepEquiv_apply]; rcases hrep with ⟨hn, hμ1, -, hr⟩
  have hD := cfApproxDist_eq_neg_one_pow_mul hα k
  have hDp := cfApproxDistPred_eq_neg_one_pow_mul hα k
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hdiff : ∀ (u v : Fin (n + 1)), ∃ m : ℤ,
      fractOrbitPt α n u - fractOrbitPt α n v = ((u.val : ℝ) - (v.val : ℝ)) * α + m :=
    fun u v ↦ ⟨⌊(v.val : ℝ) * α⌋ - ⌊(u.val : ℝ) * α⌋, by
      rw [fractOrbitPt_def, fractOrbitPt_def, Int.fract, Int.fract]; push_cast; ring⟩
  obtain ⟨m₀, hm₀⟩ := hdiff (ostrowskiStepFun α n k μ j) j
  rw [ostrowskiStepFun_def] at hm₀ ⊢; rw [ostrowskiStepLen_def]
  split_ifs at hm₀ ⊢ with h1 h2
  · dsimp only at hm₀; refine ⟨m₀ + convNum α k, ?_⟩
    rw [hm₀, threeDistGapOne_def, hD]; push_cast
    linear_combination -((convDen α k : ℝ) * α - (convNum α k : ℝ)) * hsq
  · dsimp only at hm₀
    have hsub : ((j.val - (μ * convDen α k + convDenPred α k) : ℕ) : ℝ) - (j.val : ℝ) =
        -((μ : ℝ) * (convDen α k : ℝ) + (convDenPred α k : ℝ)) := by
      rw [Nat.cast_sub h2]; push_cast; ring
    refine ⟨m₀ - ((μ : ℤ) * convNum α k + convNumPred α k), ?_⟩
    rw [hm₀, hsub, threeDistGapTwo_def, hD, hDp]; push_cast
    linear_combination ((convDenPred α k : ℝ) * α - (convNumPred α k : ℝ) +
      (μ : ℝ) * ((convDen α k : ℝ) * α - (convNum α k : ℝ))) * hsq
  · dsimp only at hm₀
    have hge : (μ - 1) * convDen α k + convDenPred α k ≤ j.val := by
      have : (μ - 1) * convDen α k + convDen α k = μ * convDen α k := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hμ1]
      omega
    have hsub : ((j.val - ((μ - 1) * convDen α k + convDenPred α k) : ℕ) : ℝ) - (j.val : ℝ) =
        -(((μ : ℝ) - 1) * (convDen α k : ℝ) + (convDenPred α k : ℝ)) := by
      rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hμ1]; push_cast; ring
    refine ⟨m₀ - (((μ : ℤ) - 1) * convNum α k + convNumPred α k), ?_⟩
    rw [hm₀, hsub, threeDistGapThree_def, hD, hDp]; push_cast
    linear_combination ((convDenPred α k : ℝ) * α - (convNumPred α k : ℝ) +
      ((μ : ℝ) - 1) * ((convDen α k : ℝ) * α - (convNum α k : ℝ))) * hsq

end OstrowskiStep

/-! ### Steinhaus–Sós Three-Distance Theorem -/

section ThreeDistanceTheorem

/-- Main bijection of the Steinhaus–Sós three-distance theorem: for irrational `α` and an Ostrowski
representation `IsOstrowskiRep α n k μ r`, there exists `e : Equiv.Perm (Fin (n + 1))`
identifying `orbitPartitionGap hα n i` with `ostrowskiStepLen α n k μ (e i)`. -/
theorem exists_equiv_orbitPartitionGap_eq_ostrowskiStepLen {α : ℝ} (hα : Irrational α)
    {n k μ r : ℕ} (hrep : IsOstrowskiRep α n k μ r) :
    ∃ e : Equiv.Perm (Fin (n + 1)),
      ∀ i : Fin (n + 1), orbitPartitionGap hα n i = ostrowskiStepLen α n k μ (e i) := by
  have hstep : (∀ j, ∃ m : ℤ, fractOrbitPt α n (ostrowskiStepEquiv hrep j) - fractOrbitPt α n j =
        ostrowskiStepLen α n k μ j + m) ∨
      (∀ j, ∃ m : ℤ, fractOrbitPt α n (ostrowskiStepEquiv hrep j) - fractOrbitPt α n j =
        -ostrowskiStepLen α n k μ j + m) := by
    rcases Nat.even_or_odd k with hev | hodd
    · exact Or.inl fun j ↦ by
        obtain ⟨m, hm⟩ := fractOrbitPt_ostrowskiStep_mod_one hα hrep j
        rw [hev.neg_one_pow, one_mul] at hm; exact ⟨m, hm⟩
    · exact Or.inr fun j ↦ by
        obtain ⟨m, hm⟩ := fractOrbitPt_ostrowskiStep_mod_one hα hrep j
        rw [hodd.neg_one_pow, neg_one_mul] at hm; exact ⟨m, hm⟩
  exact exists_equiv_circlePartitionGap_sortedPt_eq (injective_fractOrbitPt hα n)
    (fractOrbitPt_nonneg α n) (fractOrbitPt_lt_one α n)
    (fun j ↦ (ostrowskiStepLen_pos_and_lt_one hα hrep j).1)
    (fun j ↦ (ostrowskiStepLen_pos_and_lt_one hα hrep j).2)
    (sum_ostrowskiStepLen hα hrep) hstep

/-- Steinhaus–Sós three-distance theorem (value membership): every circular gap of the orbit
partition `{0, {α}, …, {nα}}` equals one of `threeDistGapOne α k`, `threeDistGapTwo α k μ`, or
`threeDistGapThree α k μ`. -/
theorem orbitPartitionGap_mem_threeDist {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) (i : Fin (n + 1)) :
    orbitPartitionGap hα n i ∈
      ({threeDistGapOne α k, threeDistGapTwo α k μ, threeDistGapThree α k μ} : Set ℝ) := by
  obtain ⟨e, he⟩ := exists_equiv_orbitPartitionGap_eq_ostrowskiStepLen hα hrep
  rw [he i, ostrowskiStepLen_def]; split_ifs <;> simp

private lemma card_filter_orbitPartitionGap_eq {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) (g : ℝ) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ orbitPartitionGap hα n i = g).card =
      (Finset.univ.filter fun j : Fin (n + 1) ↦ ostrowskiStepLen α n k μ j = g).card := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_orbitPartitionGap_eq_ostrowskiStepLen hα hrep
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rwa [← he i]
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨e.symm j, by simp [he, hj], e.apply_symm_apply j⟩

/-- Exact multiplicity of `threeDistGapOne α k = D_k(α)`: it occurs precisely `n + 1 - q_k(α)`
times in the orbit partition `{0, {α}, …, {nα}}`. -/
theorem card_orbitPartitionGap_eq_threeDistGapOne {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      orbitPartitionGap hα n i = threeDistGapOne α k).card = n + 1 - convDen α k := by
  classical
  rw [card_filter_orbitPartitionGap_eq hα hrep]
  have h12 := threeDistGapOne_ne_two hα k μ
  have h13 := threeDistGapOne_ne_three hα hrep.2.2.1
  rw [show (Finset.univ.filter fun j : Fin (n + 1) ↦
        ostrowskiStepLen α n k μ j = threeDistGapOne α k) =
        Finset.univ.filter fun j : Fin (n + 1) ↦ j.val + convDen α k ≤ n by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [ostrowskiStepLen_def]
      split_ifs with h1 _
      · exact iff_of_true rfl h1
      · exact iff_of_false h12.symm h1
      · exact iff_of_false h13.symm h1,
    card_piece_one hrep]

/-- Exact multiplicity of `threeDistGapTwo α k μ = D_{k-1}(α) - μ D_k(α)`: it occurs precisely
`r + 1` times in the orbit partition `{0, {α}, …, {nα}}`. -/
theorem card_orbitPartitionGap_eq_threeDistGapTwo {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      orbitPartitionGap hα n i = threeDistGapTwo α k μ).card = r + 1 := by
  classical
  rw [card_filter_orbitPartitionGap_eq hα hrep]
  have h12 := threeDistGapOne_ne_two hα k μ
  have h23 := threeDistGapTwo_ne_three hα k μ
  rw [show (Finset.univ.filter fun j : Fin (n + 1) ↦
        ostrowskiStepLen α n k μ j = threeDistGapTwo α k μ) =
        Finset.univ.filter fun j : Fin (n + 1) ↦
          ¬ j.val + convDen α k ≤ n ∧ μ * convDen α k + convDenPred α k ≤ j.val by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [ostrowskiStepLen_def]
      split_ifs with h1 h2
      · exact iff_of_false h12 (fun h ↦ h.1 h1)
      · exact iff_of_true rfl ⟨h1, h2⟩
      · exact iff_of_false h23.symm (fun h ↦ h2 h.2),
    card_piece_two hrep]

/-- Exact multiplicity of `threeDistGapThree α k μ = D_{k-1}(α) - (μ-1) D_k(α)`: it occurs
precisely `q_k(α) - r - 1` times in the orbit partition `{0, {α}, …, {nα}}`. -/
theorem card_orbitPartitionGap_eq_threeDistGapThree {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      orbitPartitionGap hα n i = threeDistGapThree α k μ).card = convDen α k - r - 1 := by
  classical
  rw [card_filter_orbitPartitionGap_eq hα hrep]
  have h13 := threeDistGapOne_ne_three hα hrep.2.2.1
  have h23 := threeDistGapTwo_ne_three hα k μ
  rw [show (Finset.univ.filter fun j : Fin (n + 1) ↦
        ostrowskiStepLen α n k μ j = threeDistGapThree α k μ) =
        Finset.univ.filter fun j : Fin (n + 1) ↦
          ¬ j.val + convDen α k ≤ n ∧ ¬ μ * convDen α k + convDenPred α k ≤ j.val by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [ostrowskiStepLen_def]
      split_ifs with h1 h2
      · exact iff_of_false h13 (fun h ↦ h.1 h1)
      · exact iff_of_false h23 (fun h ↦ h.2 h2)
      · exact iff_of_true rfl ⟨h1, h2⟩,
    card_piece_three hrep]

/-! ### Sharp `Real.distInt` Formulations and Concrete Witness -/

/-- Sharp `Real.distInt` formulation for the first Steinhaus–Sós gap multiplicity under
`2 ≤ convDen α (k + 1)`. -/
theorem card_orbitPartitionGap_distInt_one {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) (hq : 2 ≤ convDen α (k + 1)) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      orbitPartitionGap hα n i = Real.distInt ((convDen α k : ℝ) * α)).card =
      n + 1 - convDen α k := by
  rw [distInt_convDen_eq_cfApproxDist hα hq]
  exact card_orbitPartitionGap_eq_threeDistGapOne hα hrep

/-- Sharp `Real.distInt` formulation for the second Steinhaus–Sós gap multiplicity under
`1 ≤ k` and `2 ≤ convDen α k`. -/
theorem card_orbitPartitionGap_distInt_two {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) (hk : 1 ≤ k) (hq : 2 ≤ convDen α k) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      orbitPartitionGap hα n i =
        Real.distInt ((convDen α (k - 1) : ℝ) * α) -
          (μ : ℝ) * Real.distInt ((convDen α k : ℝ) * α)).card = r + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, distInt_convDen_eq_cfApproxDist hα hq,
    distInt_convDen_succ_eq_cfApproxDist hα m]
  exact card_orbitPartitionGap_eq_threeDistGapTwo hα hrep

/-- Sharp `Real.distInt` formulation for the third Steinhaus–Sós gap multiplicity under
`1 ≤ k` and `2 ≤ convDen α k`. -/
theorem card_orbitPartitionGap_distInt_three {α : ℝ} (hα : Irrational α) {n k μ r : ℕ}
    (hrep : IsOstrowskiRep α n k μ r) (hk : 1 ≤ k) (hq : 2 ≤ convDen α k) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      orbitPartitionGap hα n i =
        Real.distInt ((convDen α (k - 1) : ℝ) * α) -
          ((μ : ℝ) - 1) * Real.distInt ((convDen α k : ℝ) * α)).card =
      convDen α k - r - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, distInt_convDen_eq_cfApproxDist hα hq,
    distInt_convDen_succ_eq_cfApproxDist hα m]
  exact card_orbitPartitionGap_eq_threeDistGapThree hα hrep

/-- Concrete witness at `α = √2`, `n = 1`, `(k, μ, r) = (0, 1, 0)`: the orbit partition
`{0, {√2}}` has one gap of length `threeDistGapOne (√2) 0 = √2 - 1` and one gap of length
`threeDistGapTwo (√2) 0 1 = 2 - √2`, with zero occurrences of the third gap length. -/
theorem threeDist_witness_sqrt_two :
    (Finset.univ.filter fun i : Fin 2 ↦
      orbitPartitionGap irrational_sqrt_two 1 i = threeDistGapOne (√2) 0).card = 1 ∧
    (Finset.univ.filter fun i : Fin 2 ↦
      orbitPartitionGap irrational_sqrt_two 1 i = threeDistGapTwo (√2) 0 1).card = 1 ∧
    (Finset.univ.filter fun i : Fin 2 ↦
      orbitPartitionGap irrational_sqrt_two 1 i = threeDistGapThree (√2) 0 1).card = 0 :=
  ⟨by simpa using card_orbitPartitionGap_eq_threeDistGapOne irrational_sqrt_two
        isOstrowskiRep_sqrt_two_one,
   by simpa using card_orbitPartitionGap_eq_threeDistGapTwo irrational_sqrt_two
        isOstrowskiRep_sqrt_two_one,
   by simpa using card_orbitPartitionGap_eq_threeDistGapThree irrational_sqrt_two
        isOstrowskiRep_sqrt_two_one⟩

end ThreeDistanceTheorem

end Dynamics
