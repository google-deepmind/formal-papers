module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import PaperLib.RepresentationTheory.SymmetricGroup.CharacterPolynomial

import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Joint Cycle-Count Vectors, Short-Cycle Avoidance, and Binomial Moments

Joint cycle-count distribution on a finite type `V` under `Equiv.Perm.uniformMeasure V`:

1. **Cycle counts, truncated cycle vectors, and weighted sums**: orbit-filter and point-filter
   characterizations of `Equiv.Perm.cycleCount`, truncated cycle vectors `Equiv.Perm.cycleVec`,
   and weighted cycle sums `Equiv.Perm.cycleSum`.
2. **Short-cycle avoidance and Buchstab recurrence**: `Equiv.Perm.noShortCyclesProb` giving the
   uniform probability on `Perm (Fin m)` of having no cycle of length in `{1, …, b}`, transport to
   any finite type `V`, and the exact recurrence `m * d_b(m) = ∑_{j < m - b} d_b(j)` for `b < m`.
3. **Exact joint PMF and Cauchy binomial moments**: exact joint point mass of `cycleVec b` under
   `uniformMeasure V` (Arratia–Tavaré, *Ann. Probab.* 20(3), 1992, Eq. (5)), Cauchy's exact joint
   binomial-moment identity `integral_prod_choose_cycleCount_uniformMeasure`, unconditional upper
   tail bound `uniformMeasure_real_forall_le_cycleCount_le`, and `Fin 3` witnesses.

## Main declarations

- `Equiv.Perm.cycleCount_eq_card_cycleOrbit_filter`,
  `Equiv.Perm.mul_cycleCount_eq_card_filter`,
  `Equiv.Perm.cycleCount_eq_card_filter_cycleLength_div`,
  `Equiv.Perm.sum_Icc_mul_cycleCount_eq_card`,
  `Equiv.Perm.cycleCount_eq_zero_of_lt`, `Equiv.Perm.one_cycleCount`.
- `Equiv.Perm.cycleVec`, `Equiv.Perm.cycleVec_def`, `Equiv.Perm.cycleVec_apply`,
  `Equiv.Perm.cycleVec_eq_zero_iff`, `Equiv.Perm.cycleSum`, `Equiv.Perm.cycleSum_def`,
  `Equiv.Perm.cycleSum_zero`, `Equiv.Perm.cycleSum_cycleVec_eq`,
  `Equiv.Perm.cycleSum_cycleVec_le_card`, `Equiv.Perm.sum_mul_cycleVec_le_card`.
- `Equiv.Perm.noShortCyclesProb`, `Equiv.Perm.noShortCyclesProb_def`,
  `Equiv.Perm.noShortCyclesProb_nonneg`, `Equiv.Perm.noShortCyclesProb_le_one`,
  `Equiv.Perm.noShortCyclesProb_zero`, `Equiv.Perm.noShortCyclesProb_zero_left`,
  `Equiv.Perm.noShortCyclesProb_eq_zero_of_le`, `Equiv.Perm.uniformMeasure_real_noShortCycles`,
  `Equiv.Perm.mul_noShortCyclesProb_eq_sum`.
- `Equiv.Perm.uniformMeasure_real_cycleVec_eq_of_le`,
  `Equiv.Perm.uniformMeasure_real_cycleVec_eq_zero_of_lt`,
  `Equiv.Perm.integral_prod_choose_cycleCount_uniformMeasure`,
  `Equiv.Perm.uniformMeasure_real_forall_le_cycleCount_le`.
- `Equiv.Perm.cycleCount_one_fin_three`, `Equiv.Perm.cycleCount_finRotate_three`,
  `Equiv.Perm.noShortCyclesProb_one_fin_three`.

## References

* Yihong Wu, Jiaming Xu, Sophie H. Yu, *Testing correlation of unlabeled random graphs*,
  arXiv:2008.10097 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Finset BigOperators

namespace Equiv.Perm

/-! ### 1. Cycle counts, truncated cycle vectors, and weighted cycle sums -/

private lemma cycleLength_permCongr {V W : Type*} (e : V ≃ W) (σ : Perm V) (x : V) :
    (e.permCongr σ).cycleLength (e x) = σ.cycleLength x := by
  have hiff (m : ℕ) : (e.permCongr σ).cycleLength (e x) ∣ m ↔ σ.cycleLength x ∣ m := by
    rw [← pow_apply_eq_self_iff_cycleLength_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd,
      show (e.permCongr σ) ^ m = e.permCongr (σ ^ m) by
        simpa using (map_pow (Equiv.permCongrHom e) σ m).symm,
      Equiv.permCongr_apply, e.symm_apply_apply]
    exact e.injective.eq_iff
  exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)

section CycleCount

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cycleCount_one_eq_fixedPointCount (σ : Perm V) :
    σ.cycleCount 1 = σ.fixedPointCount := by
  rw [cycleCount_one, fixedPointCount_eq_card_sub_card_support]

/-- `σ.cycleCount ℓ` equals the number of cycle orbits of $\sigma$ having cardinality $\ell$. -/
theorem cycleCount_eq_card_cycleOrbit_filter (σ : Perm V) (ℓ : ℕ) :
    σ.cycleCount ℓ = #((univ.image σ.cycleOrbit).filter fun c ↦ #c = ℓ) := by
  rcases ℓ with _ | _ | ℓ
  · rw [cycleCount_zero, eq_comm, card_eq_zero, filter_eq_empty_iff]
    intro c hc; obtain ⟨x, -, rfl⟩ := mem_image.mp hc
    rw [card_cycleOrbit]; exact (σ.cycleLength_pos x).ne'
  · rw [cycleCount_one_eq_fixedPointCount, fixedPointCount_def]
    refine card_bij (fun x _ ↦ σ.cycleOrbit x) (fun x hx ↦ mem_filter.mpr
        ⟨mem_image_of_mem _ (mem_univ x), by
          rw [card_cycleOrbit, cycleLength_eq_one_iff]; exact mem_fixedPointFinset_iff.mp hx⟩)
      (fun x hx _ _ hxy ↦ (cycleOrbit_eq_iff_sameCycle.mp hxy).eq_of_left
        (mem_fixedPointFinset_iff.mp hx)) (fun c hc ↦ ?_)
    obtain ⟨hc_im, hcard⟩ := mem_filter.mp hc
    obtain ⟨x, -, rfl⟩ := mem_image.mp hc_im
    exact ⟨x, mem_fixedPointFinset_iff.mpr
      ((cycleLength_eq_one_iff σ x).mp ((card_cycleOrbit σ x).symm.trans hcard)), rfl⟩
  · rw [cycleCount_of_two_le σ (by omega), cycleType_def, Multiset.count_map]
    have hcard_eq : (Multiset.filter (fun c ↦ ℓ + 1 + 1 = (card ∘ supportFinset) c)
        σ.cycleFactorsFinset.val).card =
        #(σ.cycleFactorsFinset.filter fun c ↦ #c.supportFinset = ℓ + 2) := by
      change #(σ.cycleFactorsFinset.filter fun c ↦ ℓ + 1 + 1 = #c.supportFinset) = _
      congr 1; ext c; simp [eq_comm]
    rw [hcard_eq]
    have hso (x : V) (hx : x ∈ σ.supportFinset) :
        (σ.cycleOf x).supportFinset = σ.cycleOrbit x := by
      ext y; rw [mem_cycleOrbit_iff, mem_supportFinset_cycleOf_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
    refine card_bij (fun c hc ↦ σ.cycleOrbit (mem_cycleFactorsFinset_iff.mp
        (mem_filter.mp hc).1).1.nonempty_supportFinset.choose)
      (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨hf, hsupp⟩ := mem_filter.mp hc
      have ha := (mem_cycleFactorsFinset_iff.mp hf).1.nonempty_supportFinset.choose_spec
      refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
      rw [← hso _ (mem_cycleFactorsFinset_supportFinset_le hf ha),
        ← cycle_is_cycleOf ha hf, hsupp]
    · obtain ⟨hf₁, -⟩ := mem_filter.mp hc₁; obtain ⟨hf₂, -⟩ := mem_filter.mp hc₂
      rw [cycle_is_cycleOf
            (mem_cycleFactorsFinset_iff.mp hf₁).1.nonempty_supportFinset.choose_spec hf₁,
        cycle_is_cycleOf
            (mem_cycleFactorsFinset_iff.mp hf₂).1.nonempty_supportFinset.choose_spec hf₂]
      exact (cycleOrbit_eq_iff_sameCycle.mp heq).cycleOf_eq
    · obtain ⟨hs_im, hcard⟩ := mem_filter.mp hs
      obtain ⟨x, -, rfl⟩ := mem_image.mp hs_im
      have hx : x ∈ σ.supportFinset := mem_supportFinset_iff.mpr fun hfix ↦ by
        have := (cycleLength_eq_one_iff σ x).mpr hfix; rw [card_cycleOrbit] at hcard; omega
      have hf := cycleOf_mem_cycleFactorsFinset_iff.mpr hx
      refine ⟨σ.cycleOf x, mem_filter.mpr ⟨hf, by rw [hso x hx, hcard]⟩, ?_⟩
      set a := (mem_cycleFactorsFinset_iff.mp hf).1.nonempty_supportFinset.choose
      have ha : a ∈ (σ.cycleOf x).supportFinset :=
        (mem_cycleFactorsFinset_iff.mp hf).1.nonempty_supportFinset.choose_spec
      rw [hso x hx, mem_cycleOrbit_iff] at ha
      exact cycleOrbit_eq_iff_sameCycle.mpr ha.symm

/-- Multiplying `σ.cycleCount ℓ` by $\ell$ counts the points whose cycle length equals $\ell$. -/
theorem mul_cycleCount_eq_card_filter (σ : Perm V) (ℓ : ℕ) :
    ℓ * σ.cycleCount ℓ = #(univ.filter fun x : V ↦ σ.cycleLength x = ℓ) := by
  rw [cycleCount_eq_card_cycleOrbit_filter]
  let Oℓ := (univ.image σ.cycleOrbit).filter fun c ↦ #c = ℓ
  have hmaps : _root_.Set.MapsTo σ.cycleOrbit
      (univ.filter fun x : V ↦ σ.cycleLength x = ℓ) Oℓ := fun x hx ↦
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x), by
      rw [card_cycleOrbit]; exact (mem_filter.mp hx).2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ c ∈ Oℓ, #(filter (fun x : V ↦ σ.cycleOrbit x = c)
      (univ.filter fun x : V ↦ σ.cycleLength x = ℓ)) = ℓ := fun c hc ↦ by
    obtain ⟨hc_im, hcard⟩ := mem_filter.mp hc
    obtain ⟨x, -, rfl⟩ := mem_image.mp hc_im
    have heq : filter (fun y : V ↦ σ.cycleOrbit y = σ.cycleOrbit x)
        (univ.filter fun y : V ↦ σ.cycleLength y = ℓ) = σ.cycleOrbit x := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_cycleOrbit_iff,
        cycleOrbit_eq_iff_sameCycle, sameCycle_comm]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [← h.cycleLength_eq, ← card_cycleOrbit, hcard], h⟩⟩
    rw [heq, hcard]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

/-- `σ.cycleCount ℓ` equals the number of points with cycle length $\ell$, divided by $\ell$. -/
theorem cycleCount_eq_card_filter_cycleLength_div (σ : Perm V) (ℓ : ℕ) :
    σ.cycleCount ℓ = #(univ.filter fun x : V ↦ σ.cycleLength x = ℓ) / ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · rw [← mul_cycleCount_eq_card_filter, Nat.mul_div_cancel_left _ hℓ]

/-- Partition-size identity: $\sum_{\ell = 1}^{|V|} \ell\, c_\ell(\sigma) = |V|$. -/
theorem sum_Icc_mul_cycleCount_eq_card (σ : Perm V) :
    ∑ ℓ ∈ Icc 1 (Fintype.card V), ℓ * σ.cycleCount ℓ = Fintype.card V :=
  sum_Icc_mul_cycleCount σ

/-- No permutation on $V$ has a cycle of length strictly exceeding $|V|$. -/
theorem cycleCount_eq_zero_of_lt (σ : Perm V) {ℓ : ℕ} (hℓ : Fintype.card V < ℓ) :
    σ.cycleCount ℓ = 0 := by
  rw [cycleCount_eq_card_filter_cycleLength_div]
  have hempty : univ.filter (fun x : V ↦ σ.cycleLength x = ℓ) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (not_le_of_gt hℓ) ((mem_filter.mp hx).2 ▸ σ.cycleLength_le_card x)
  rw [hempty, card_empty, Nat.zero_div]

/-- Cycle counts of the identity permutation $1 \in \mathrm{Perm}(V)$. -/
theorem one_cycleCount (ℓ : ℕ) :
    (1 : Perm V).cycleCount ℓ = if ℓ = 1 then Fintype.card V else 0 := by
  rcases ℓ with _ | _ | ℓ <;> simp [cycleCount_of_two_le, cycleType_one]

private lemma cycleCount_permCongr {W : Type*} [Fintype W] [DecidableEq W] (e : V ≃ W)
    (σ : Perm V) (ℓ : ℕ) : (e.permCongr σ).cycleCount ℓ = σ.cycleCount ℓ := by
  rw [cycleCount_eq_card_filter_cycleLength_div, cycleCount_eq_card_filter_cycleLength_div]
  congr 1
  refine card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun x hx ↦ ⟨e x, ?_, by simp⟩) <;>
    simp only [mem_filter, mem_univ, true_and] at *
  · have h := cycleLength_permCongr e σ (e.symm y); rw [e.apply_symm_apply, hy] at h; exact h.symm
  · rwa [cycleLength_permCongr]

/-- The vector `(σ.cycleCount 1, ..., σ.cycleCount k)` of counts of cycles of length at most $k$.
-/
def cycleVec (k : ℕ) (σ : Perm V) : Fin k → ℕ := fun j ↦ σ.cycleCount (j.val + 1)

/-- Definitional unfolding of `Equiv.Perm.cycleVec`. -/
theorem cycleVec_def (k : ℕ) (σ : Perm V) :
    cycleVec k σ = fun j : Fin k ↦ σ.cycleCount (j.val + 1) := (rfl)

/-- Coordinate evaluation of `Equiv.Perm.cycleVec`. -/
@[simp, grind =]
theorem cycleVec_apply (k : ℕ) (σ : Perm V) (j : Fin k) :
    cycleVec k σ j = σ.cycleCount (j.val + 1) := (rfl)

/-- `cycleVec b σ = 0` iff $\sigma$ has no cycle of length in $\{1, \dots, b\}$. -/
theorem cycleVec_eq_zero_iff (b : ℕ) (σ : Perm V) :
    cycleVec b σ = 0 ↔ ∀ ℓ ∈ Icc 1 b, σ.cycleCount ℓ = 0 := by
  refine ⟨fun h ℓ hℓ ↦ ?_, fun h ↦ funext fun j ↦ h _ (mem_Icc.mpr ⟨by omega, j.isLt⟩)⟩
  have ⟨h1, h2⟩ := mem_Icc.mp hℓ
  simpa [cycleVec_apply, Nat.sub_add_cancel h1] using congrFun h ⟨ℓ - 1, by omega⟩

end CycleCount

/-- The weighted cycle-length sum $\sum_{j : \mathrm{Fin}\,b} (j + 1)\, a_j$ of a truncated
cycle-count vector $a : \mathrm{Fin}\,b \to \mathbb{N}$. -/
def cycleSum (b : ℕ) (a : Fin b → ℕ) : ℕ := ∑ j : Fin b, (j.val + 1) * a j

/-- Definitional unfolding of `Equiv.Perm.cycleSum`. -/
theorem cycleSum_def (b : ℕ) (a : Fin b → ℕ) :
    cycleSum b a = ∑ j : Fin b, (j.val + 1) * a j := (rfl)

/-- The weighted cycle sum of the zero vector vanishes. -/
@[simp, grind =]
theorem cycleSum_zero (b : ℕ) : cycleSum b 0 = 0 := by
  simp [cycleSum_def]

section CycleSumVec

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Evaluating `cycleSum k` on `cycleVec k σ` recovers $\sum_{\ell = 1}^k \ell\, c_\ell(\sigma)$.
-/
theorem cycleSum_cycleVec_eq (k : ℕ) (σ : Perm V) :
    cycleSum k (cycleVec k σ) = ∑ ℓ ∈ Icc 1 k, ℓ * σ.cycleCount ℓ := by
  simp only [cycleSum_def, cycleVec_apply,
    Fin.sum_univ_eq_sum_range (fun i ↦ (i + 1) * σ.cycleCount (i + 1)),
    range_eq_Ico, sum_Ico_add' (fun ℓ ↦ ℓ * σ.cycleCount ℓ) 0 k (c := 1),
    Ico_add_one_right_eq_Icc, zero_add]

/-- For any $k \in \mathbb{N}$ and $\sigma \in \mathrm{Perm}(V)$,
`cycleSum k (cycleVec k σ) ≤ Fintype.card V`. -/
theorem cycleSum_cycleVec_le_card (k : ℕ) (σ : Perm V) :
    cycleSum k (cycleVec k σ) ≤ Fintype.card V := by
  rw [cycleSum_cycleVec_eq, ← sum_Icc_mul_cycleCount_eq_card σ]
  have hsplit : ∑ ℓ ∈ Icc 1 k, ℓ * σ.cycleCount ℓ =
      ∑ ℓ ∈ (Icc 1 k).filter (· ≤ Fintype.card V), ℓ * σ.cycleCount ℓ :=
    (sum_filter_of_ne fun ℓ _ hne ↦ by
      by_contra hlt; push Not at hlt
      exact hne (by rw [cycleCount_eq_zero_of_lt σ hlt, mul_zero])).symm
  rw [hsplit]
  exact sum_le_sum_of_subset fun ℓ hℓ ↦ by
    simp only [mem_filter, mem_Icc] at hℓ ⊢; exact ⟨hℓ.1.1, hℓ.2⟩

/-- Explicit coordinate-sum form of `cycleSum_cycleVec_le_card`:
$\sum_{j : \mathrm{Fin}\,k} (j + 1)\, c_{j + 1}(\sigma) \le |V|$. -/
theorem sum_mul_cycleVec_le_card (k : ℕ) (σ : Perm V) :
    ∑ j : Fin k, (j.val + 1) * σ.cycleCount (j.val + 1) ≤ Fintype.card V :=
  cycleSum_cycleVec_le_card k σ

end CycleSumVec

/-! ### 2. Partition weights, short-cycle avoidance, exact joint PMF, and binomial moments -/

section PartitionWeightsAndJointPMF

private def cycleBox (b m : ℕ) : Finset (Fin b → ℕ) :=
  (Fintype.piFinset fun _ : Fin b ↦ range (m + 1)).filter fun a ↦ cycleSum b a ≤ m

private lemma mem_cycleBox {b m : ℕ} {a : Fin b → ℕ} : a ∈ cycleBox b m ↔ cycleSum b a ≤ m := by
  simp only [cycleBox, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro hle j
  have hj : (j.val + 1) * a j ≤ cycleSum b a :=
    single_le_sum (f := fun i : Fin b ↦ (i.val + 1) * a i)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  have h1 : a j ≤ (j.val + 1) * a j := Nat.le_mul_of_pos_left _ (Nat.succ_pos j.val)
  omega

private noncomputable def partWeight (P : Multiset ℕ) : ℝ :=
  ((P.prod : ℝ) * ∏ k ∈ P.toFinset, ((P.count k).factorial : ℝ))⁻¹

private lemma partWeight_den_ne_zero {P : Multiset ℕ} (hP : ∀ x ∈ P, 1 ≤ x) :
    (P.prod : ℝ) * ∏ k ∈ P.toFinset, ((P.count k).factorial : ℝ) ≠ 0 := by
  have h1 : (0 : ℝ) < (P.prod : ℝ) := Nat.cast_pos.mpr (Multiset.prod_pos fun x hx ↦ hP x hx)
  have h2 : (0 : ℝ) < ∏ k ∈ P.toFinset, ((P.count k).factorial : ℝ) :=
    prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

private lemma prod_factorial_count_of_subset {P : Multiset ℕ} {s : Finset ℕ}
    (hs : P.toFinset ⊆ s) :
    ∏ k ∈ P.toFinset, ((P.count k).factorial : ℝ) = ∏ k ∈ s, ((P.count k).factorial : ℝ) :=
  prod_subset hs fun k _ hk ↦ by
    rw [Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hk),
      Nat.factorial_zero, Nat.cast_one]

private lemma multiset_split_one {P : Multiset ℕ} (hpos : ∀ x ∈ P, 1 ≤ x) :
    P = P.filter (2 ≤ ·) + Multiset.replicate (P.count 1) 1 := by
  have hM1 : (P.filter (2 ≤ ·)).count 1 = 0 :=
    Multiset.count_eq_zero.mpr fun h ↦ by have := (Multiset.mem_filter.mp h).2; omega
  ext x; rw [Multiset.count_add, Multiset.count_replicate]
  by_cases hx1 : x = 1
  · subst hx1; rw [ite_eq_left rfl, hM1, zero_add]
  · rw [ite_eq_right (Ne.symm hx1), add_zero]
    by_cases hx0 : x = 0
    · subst hx0
      rw [Multiset.count_eq_zero.mpr (fun h ↦ by have := hpos 0 h; omega),
        Multiset.count_eq_zero.mpr (fun h ↦ by have := (Multiset.mem_filter.mp h).2; omega)]
    · exact (Multiset.count_filter_of_pos (by omega)).symm

private lemma card_filter_partition_eq {V : Type*} [Fintype V] [DecidableEq V]
    (P : Multiset ℕ) (hsum : P.sum = Fintype.card V) (hpos : ∀ x ∈ P, 1 ≤ x) :
    (#(univ.filter fun σ : Perm V ↦ σ.partition.parts = P) : ℝ) /
        ((Fintype.card V).factorial : ℝ) = partWeight P := by
  set M := P.filter (2 ≤ ·)
  have hM_ge : ∀ x ∈ M, 2 ≤ x := fun x hx ↦ (Multiset.mem_filter.mp hx).2
  have hP_split : P = M + Multiset.replicate (P.count 1) 1 := multiset_split_one hpos
  have hM_sum : M.sum + P.count 1 = Fintype.card V := by
    have hs := congrArg Multiset.sum hP_split
    rw [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs; exact hs.symm
  have hsub : Fintype.card V - M.sum = P.count 1 := by omega
  have hfilt : univ.filter (fun σ : Perm V ↦ σ.partition.parts = P) =
      univ.filter (fun σ : Perm V ↦ σ.cycleType = M) := by
    ext σ; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ by rw [← filter_parts_partition_eq_cycleType, h],
      fun h ↦ by rw [parts_partition, h, hP_split, ← sum_cycleType, h, hsub]⟩
  rw [hfilt]
  have hmul := card_of_cycleType_mul_eq V M; rw [ite_eq_left ⟨by omega, hM_ge⟩] at hmul
  have hmulR : (#(univ.filter fun σ : Perm V ↦ σ.cycleType = M) : ℝ) *
      (((Fintype.card V - M.sum).factorial : ℝ) * (M.prod : ℝ) *
        ∏ k ∈ M.toFinset, ((M.count k).factorial : ℝ)) = ((Fintype.card V).factorial : ℝ) := by
    exact_mod_cast hmul
  have hprod_eq : (P.prod : ℝ) = (M.prod : ℝ) := by
    have hp := congrArg Multiset.prod hP_split
    rw [Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one] at hp; exact_mod_cast hp
  have hfac_eq : ((Fintype.card V - M.sum).factorial : ℝ) *
      ∏ k ∈ M.toFinset, ((M.count k).factorial : ℝ) =
      ∏ k ∈ P.toFinset, ((P.count k).factorial : ℝ) := by
    have h1M : (1 : ℕ) ∉ M.toFinset := fun h ↦ by
      have := hM_ge 1 (Multiset.mem_toFinset.mp h); omega
    have hsubP : P.toFinset ⊆ insert 1 M.toFinset := fun k hk ↦ by
      rw [mem_insert, Multiset.mem_toFinset]
      rw [Multiset.mem_toFinset, hP_split, Multiset.mem_add, Multiset.mem_replicate] at hk
      exact hk.elim Or.inr (fun h ↦ Or.inl h.2)
    rw [prod_factorial_count_of_subset hsubP, prod_insert h1M, hsub]
    exact congrArg _ (prod_congr rfl fun k hk ↦ by
      rw [Multiset.count_filter_of_pos (hM_ge k (Multiset.mem_toFinset.mp hk))])
  unfold partWeight
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ← hmulR]
  have hring : ((Fintype.card V - M.sum).factorial : ℝ) * (M.prod : ℝ) *
      ∏ k ∈ M.toFinset, ((M.count k).factorial : ℝ) =
      (P.prod : ℝ) * ∏ k ∈ P.toFinset, ((P.count k).factorial : ℝ) := by
    rw [hprod_eq, ← hfac_eq]; ring
  rw [hring, mul_comm, mul_inv_cancel_right₀ (partWeight_den_ne_zero hpos)]

private lemma mul_count_mul_partWeight_eq_erase {P : Multiset ℕ} (hP : ∀ x ∈ P, 1 ≤ x)
    {ℓ : ℕ} (hℓ : ℓ ∈ P) :
    (ℓ : ℝ) * (P.count ℓ : ℝ) * partWeight P = partWeight (P.erase ℓ) := by
  have hP' : ∀ x ∈ P.erase ℓ, 1 ≤ x := fun x hx ↦ hP x (Multiset.mem_of_mem_erase hx)
  have hprod : (P.prod : ℝ) = (ℓ : ℝ) * ((P.erase ℓ).prod : ℝ) := by
    have hp := congrArg Multiset.prod (Multiset.cons_erase hℓ)
    rw [Multiset.prod_cons] at hp; exact_mod_cast hp.symm
  have hcnt : P.count ℓ = (P.erase ℓ).count ℓ + 1 := by
    have hc := congrArg (Multiset.count ℓ) (Multiset.cons_erase hℓ)
    rw [Multiset.count_cons_self] at hc; exact hc.symm
  have hfac_rel : ∏ k ∈ P.toFinset, ((P.count k).factorial : ℝ) =
      (P.count ℓ : ℝ) * ∏ k ∈ (P.erase ℓ).toFinset, (((P.erase ℓ).count k).factorial : ℝ) := by
    have hsub : (P.erase ℓ).toFinset ⊆ P.toFinset := fun k hk ↦
      Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase (Multiset.mem_toFinset.mp hk))
    have hℓm : ℓ ∈ P.toFinset := Multiset.mem_toFinset.mpr hℓ
    rw [prod_factorial_count_of_subset hsub, ← mul_prod_erase P.toFinset _ hℓm,
      ← mul_prod_erase P.toFinset _ hℓm, ← mul_assoc]
    congr 1
    · rw [hcnt, Nat.factorial_succ]; push_cast; ring
    · exact prod_congr rfl fun k hk ↦ by
        rw [Multiset.count_erase_of_ne (mem_erase.mp hk).1]
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hP ℓ hℓ; omega)
  have hcntR : (P.count ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold partWeight; rw [hprod, hfac_rel]; field_simp [hℓR, hcntR, partWeight_den_ne_zero hP']

private lemma validPartitions_mem_image (m : ℕ) (P : Multiset ℕ) :
    P ∈ (univ : Finset (Perm (Fin m))).image (fun σ ↦ σ.partition.parts) ↔
      P.sum = m ∧ ∀ x ∈ P, 1 ≤ x := by
  refine ⟨fun h ↦ ?_, fun ⟨hsum, hpos⟩ ↦ ?_⟩
  · obtain ⟨σ, -, rfl⟩ := mem_image.mp h
    exact ⟨by simpa [Fintype.card_fin] using σ.partition.parts_sum,
      fun x hx ↦ σ.partition.parts_pos hx⟩
  · set M := P.filter (2 ≤ ·)
    have hP_split : P = M + Multiset.replicate (P.count 1) 1 := multiset_split_one hpos
    have hsum_eq : m = M.sum + P.count 1 := by
      have hs := congrArg Multiset.sum hP_split
      rw [hsum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs; exact hs
    obtain ⟨σ, hσ⟩ := (exists_with_cycleType_iff (Fin m) (m := M)).mpr
      ⟨by rw [Fintype.card_fin]; omega, fun x hx ↦ (Multiset.mem_filter.mp hx).2⟩
    refine mem_image.mpr ⟨σ, mem_univ σ, ?_⟩
    rw [parts_partition, hσ, hP_split, ← sum_cycleType, hσ, Fintype.card_fin]; congr 2; omega

private noncomputable def cyclePredProb (S : ℕ → Prop) [DecidablePred S] (m : ℕ) : ℝ :=
  (#(univ.filter fun σ : Perm (Fin m) ↦ ∀ ℓ ∈ σ.partition.parts, S ℓ) : ℝ) /
    (m.factorial : ℝ)

private lemma cyclePredProb_eq_sum_partWeight (S : ℕ → Prop) [DecidablePred S] (m : ℕ) :
    cyclePredProb S m =
      ∑ P ∈ ((univ : Finset (Perm (Fin m))).image (fun σ ↦ σ.partition.parts)).filter
        (fun P ↦ ∀ ℓ ∈ P, S ℓ), partWeight P := by
  unfold cyclePredProb
  set F := univ.filter fun σ : Perm (Fin m) ↦ ∀ ℓ ∈ σ.partition.parts, S ℓ
  set G := ((univ : Finset (Perm (Fin m))).image (fun σ ↦ σ.partition.parts)).filter
    (fun P ↦ ∀ ℓ ∈ P, S ℓ)
  have hmaps : _root_.Set.MapsTo (fun σ : Perm (Fin m) ↦ σ.partition.parts) F G := fun σ hσ ↦
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ σ), (mem_filter.mp hσ).2⟩
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun P hP ↦ ?_
  obtain ⟨hP_im, hP_S⟩ := mem_filter.mp hP
  obtain ⟨hsum, hpos⟩ := (validPartitions_mem_image m P).mp hP_im
  have hfib : filter (fun σ : Perm (Fin m) ↦ σ.partition.parts = P) F =
      univ.filter (fun σ : Perm (Fin m) ↦ σ.partition.parts = P) := by
    ext σ; simp only [mem_filter, mem_univ, true_and, F]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hP_S, h⟩⟩
  rw [hfib]
  simpa [Fintype.card_fin] using card_filter_partition_eq (V := Fin m) P (by simpa using hsum) hpos

private lemma mul_cyclePredProb_eq_sum (S : ℕ → Prop) [DecidablePred S] (m : ℕ) :
    (m : ℝ) * cyclePredProb S m =
      ∑ ℓ ∈ (Icc 1 m).filter S, cyclePredProb S (m - ℓ) := by
  let G (k : ℕ) := ((univ : Finset (Perm (Fin k))).image (fun σ ↦ σ.partition.parts)).filter
    (fun P ↦ ∀ x ∈ P, S x)
  have hG (k : ℕ) (P : Multiset ℕ) : P ∈ G k ↔ P.sum = k ∧ (∀ x ∈ P, 1 ≤ x) ∧ ∀ x ∈ P, S x := by
    simp only [G, mem_filter, validPartitions_mem_image]; tauto
  rw [cyclePredProb_eq_sum_partWeight, mul_sum]
  have hterm : ∀ P ∈ G m,
      (m : ℝ) * partWeight P = ∑ ℓ ∈ P.toFinset, partWeight (P.erase ℓ) := fun P hP ↦ by
    obtain ⟨hsum, hpos, -⟩ := (hG m P).mp hP
    have hmsum : (m : ℝ) = ∑ ℓ ∈ P.toFinset, (ℓ : ℝ) * (P.count ℓ : ℝ) := by
      have hnat : P.sum = ∑ ℓ ∈ P.toFinset, ℓ * P.count ℓ := by
        conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq P]
        rw [Multiset.sum_sum]; exact sum_congr rfl fun ℓ _ ↦ by
          rw [Multiset.sum_nsmul, Multiset.sum_singleton, smul_eq_mul, mul_comm]
      rw [← hsum, hnat, Nat.cast_sum]; exact sum_congr rfl fun _ _ ↦ by push_cast; rfl
    rw [hmsum, sum_mul]
    exact sum_congr rfl fun ℓ hℓ ↦
      mul_count_mul_partWeight_eq_erase hpos (Multiset.mem_toFinset.mp hℓ)
  rw [sum_congr rfl hterm]; simp_rw [cyclePredProb_eq_sum_partWeight]
  change ∑ P ∈ G m, ∑ ℓ ∈ P.toFinset, partWeight (P.erase ℓ) =
    ∑ ℓ ∈ (Icc 1 m).filter S, ∑ Q ∈ G (m - ℓ), partWeight Q
  rw [sum_sigma' (G m) Multiset.toFinset (fun P ℓ ↦ partWeight (P.erase ℓ)),
    sum_sigma' ((Icc 1 m).filter S) (fun ℓ ↦ G (m - ℓ)) (fun _ Q ↦ partWeight Q)]
  refine sum_bij (fun p _ ↦ ⟨p.2, p.1.erase p.2⟩) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hP, hℓ⟩ := mem_sigma.mp hp; obtain ⟨hsum, hpos, hS⟩ := (hG m p.1).mp hP
    have hℓm : p.2 ∈ p.1 := Multiset.mem_toFinset.mp hℓ
    have hℓle : p.2 ≤ m := hsum ▸ Multiset.le_sum_of_mem hℓm
    refine mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hpos p.2 hℓm, hℓle⟩, hS p.2 hℓm⟩,
      (hG _ _).mpr ⟨?_, fun x hx ↦ hpos x (Multiset.mem_of_mem_erase hx),
        fun x hx ↦ hS x (Multiset.mem_of_mem_erase hx)⟩⟩
    have hs := congrArg Multiset.sum (Multiset.cons_erase hℓm)
    rw [Multiset.sum_cons, hsum] at hs; dsimp only; omega
  · obtain ⟨-, hℓ₁⟩ := mem_sigma.mp hp₁; obtain ⟨-, hℓ₂⟩ := mem_sigma.mp hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst h
    have her : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := congrArg Sigma.snd h
    exact Sigma.ext (by rw [← Multiset.cons_erase (Multiset.mem_toFinset.mp hℓ₁),
      ← Multiset.cons_erase (Multiset.mem_toFinset.mp hℓ₂), her, h2]) (heq_of_eq h2)
  · obtain ⟨hℓ, hQ⟩ := mem_sigma.mp hq
    obtain ⟨hℓ_Icc, hℓ_S⟩ := mem_filter.mp hℓ; obtain ⟨hℓ1, hℓm⟩ := mem_Icc.mp hℓ_Icc
    obtain ⟨hQ_sum, hQ_pos, hQ_S⟩ := (hG (m - q.1) q.2).mp hQ
    refine ⟨⟨q.1 ::ₘ q.2, q.1⟩, mem_sigma.mpr ⟨(hG m _).mpr ⟨?_, ?_, ?_⟩,
      Multiset.mem_toFinset.mpr (Multiset.mem_cons_self _ _)⟩,
      Sigma.ext rfl (heq_of_eq (Multiset.erase_cons_head q.1 q.2))⟩
    · rw [Multiset.sum_cons, hQ_sum]; omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx' <;> [exact hℓ1; exact hQ_pos x hx']
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx' <;> [exact hℓ_S; exact hQ_S x hx']

/-- The probability under the uniform distribution on $\mathrm{Perm}(\mathrm{Fin}\,m)$ that a
permutation has no cycle of length in $\{1, \dots, b\}$ (equivalently, `cycleVec b σ = 0`). -/
noncomputable def noShortCyclesProb (b m : ℕ) : ℝ :=
  (#(univ.filter fun σ : Perm (Fin m) ↦ cycleVec b σ = 0) : ℝ) / (m.factorial : ℝ)

/-- Definitional unfolding of `Equiv.Perm.noShortCyclesProb`. -/
theorem noShortCyclesProb_def (b m : ℕ) :
    noShortCyclesProb b m =
      (#(univ.filter fun σ : Perm (Fin m) ↦ cycleVec b σ = 0) : ℝ) / (m.factorial : ℝ) :=
  (rfl)

private lemma noShortCyclesProb_eq_cyclePredProb (b m : ℕ) :
    noShortCyclesProb b m = cyclePredProb (fun ℓ ↦ b < ℓ) m := by
  unfold noShortCyclesProb cyclePredProb; congr 2; refine congrArg card ?_
  ext σ; simp only [mem_filter, mem_univ, true_and, cycleVec_eq_zero_iff]
  refine ⟨fun h ℓ hℓ ↦ ?_, fun h ℓ hℓ ↦ ?_⟩
  · by_contra hle; push Not at hle
    have h0 := h ℓ (mem_Icc.mpr ⟨σ.partition.parts_pos hℓ, hle⟩)
    rw [cycleCount_eq_count_parts_partition, Multiset.count_eq_zero] at h0; exact h0 hℓ
  · rw [cycleCount_eq_count_parts_partition, Multiset.count_eq_zero]
    intro hmem; have := h ℓ hmem; have := (mem_Icc.mp hℓ).2; omega

/-- `noShortCyclesProb b m` is always nonnegative. -/
theorem noShortCyclesProb_nonneg (b m : ℕ) : 0 ≤ noShortCyclesProb b m := by
  unfold noShortCyclesProb; positivity

/-- `noShortCyclesProb b m` is always at most $1$. -/
theorem noShortCyclesProb_le_one (b m : ℕ) : noShortCyclesProb b m ≤ 1 := by
  rw [noShortCyclesProb_def, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos m))]
  have hle : #(univ.filter fun σ : Perm (Fin m) ↦ cycleVec b σ = 0) ≤
      Fintype.card (Perm (Fin m)) := card_le_univ _
  rw [Fintype.card_perm, Fintype.card_fin] at hle; exact_mod_cast hle

/-- On the empty set ($m = 0$), every permutation vacuously has no short cycles: $d_b(0) = 1$. -/
@[simp, grind =]
theorem noShortCyclesProb_zero (b : ℕ) : noShortCyclesProb b 0 = 1 := by
  rw [noShortCyclesProb_def]
  have hfilt : univ.filter (fun σ : Perm (Fin 0) ↦ cycleVec b σ = 0) = univ := by
    ext σ; simp only [mem_filter, mem_univ, true_and, cycleVec_eq_zero_iff, iff_true]
    intro ℓ hℓ; exact cycleCount_eq_zero_of_lt σ
      (by have := (mem_Icc.mp hℓ).1; rw [Fintype.card_fin]; omega)
  rw [hfilt, card_univ, Fintype.card_perm, Fintype.card_fin]; simp

/-- When $b = 0$, the interval $\{1, \dots, 0\}$ is empty, so $d_0(m) = 1$ for every $m$. -/
@[simp, grind =]
theorem noShortCyclesProb_zero_left (m : ℕ) : noShortCyclesProb 0 m = 1 := by
  rw [noShortCyclesProb_def]
  have hfilt : univ.filter (fun σ : Perm (Fin m) ↦ cycleVec 0 σ = 0) = univ := by
    ext σ; simp only [mem_filter, mem_univ, true_and, iff_true]
    funext j; exact Fin.elim0 j
  rw [hfilt, card_univ, Fintype.card_perm, Fintype.card_fin,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- For $1 \le m \le b$, no permutation of $\mathrm{Fin}\,m$ can avoid cycles of length $\le b$,
so $d_b(m) = 0$. -/
theorem noShortCyclesProb_eq_zero_of_le {b m : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) :
    noShortCyclesProb b m = 0 := by
  rw [noShortCyclesProb_def]
  have hempty : univ.filter (fun σ : Perm (Fin m) ↦ cycleVec b σ = 0) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro σ hσ
    have h0 := (cycleVec_eq_zero_iff b σ).mp (mem_filter.mp hσ).2
    have hsum := sum_Icc_mul_cycleCount_eq_card σ; rw [Fintype.card_fin] at hsum
    have hzero : ∑ ℓ ∈ Icc 1 m, ℓ * σ.cycleCount ℓ = 0 :=
      sum_eq_zero fun ℓ hℓ ↦ by
        rw [h0 ℓ (mem_Icc.mpr ⟨(mem_Icc.mp hℓ).1,
          (mem_Icc.mp hℓ).2.trans hmb⟩), mul_zero]
    omega
  rw [hempty, card_empty, Nat.cast_zero, zero_div]

/-- Exact short-cycle avoidance probability on any finite type $V$ under `uniformMeasure V`. -/
theorem uniformMeasure_real_noShortCycles (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Perm V)] [MeasurableSingletonClass (Perm V)] (b : ℕ) :
    (uniformMeasure V).real {σ : Perm V | ∀ ℓ ∈ Icc 1 b, σ.cycleCount ℓ = 0} =
      noShortCyclesProb b (Fintype.card V) := by
  have heq : {σ : Perm V | ∀ ℓ ∈ Icc 1 b, σ.cycleCount ℓ = 0} =
      {σ : Perm V | cycleVec b σ = 0} := by ext σ; exact (cycleVec_eq_zero_iff b σ).symm
  rw [heq, uniformMeasure_real_setOf, noShortCyclesProb_def]; congr 1
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine congrArg Nat.cast (card_bij (fun σ _ ↦ e.permCongr σ) (fun σ hσ ↦ ?_)
    (fun _ _ _ _ h ↦ (Equiv.permCongr e).injective h)
    (fun τ hτ ↦ ⟨e.symm.permCongr τ, ?_, by ext x; simp⟩))
  · simp only [mem_filter, mem_univ, true_and, cycleVec_eq_zero_iff] at hσ ⊢
    intro ℓ hℓ; rw [cycleCount_permCongr]; exact hσ ℓ hℓ
  · simp only [mem_filter, mem_univ, true_and, cycleVec_eq_zero_iff] at hτ ⊢
    intro ℓ hℓ; rw [cycleCount_permCongr]; exact hτ ℓ hℓ

/-- Exact recurrence for $d_b(m) = \mathrm{noShortCyclesProb}\ b\ m$: for every $m > b$,
$m\, d_b(m) = \sum_{j = 0}^{m - b - 1} d_b(j)$. -/
theorem mul_noShortCyclesProb_eq_sum {b m : ℕ} (hbm : b < m) :
    (m : ℝ) * noShortCyclesProb b m = ∑ j ∈ range (m - b), noShortCyclesProb b j := by
  simp_rw [noShortCyclesProb_eq_cyclePredProb]
  rw [mul_cyclePredProb_eq_sum (fun ℓ ↦ b < ℓ) m]
  refine sum_bij (fun ℓ _ ↦ m - ℓ) (fun ℓ hℓ ↦ ?_) (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ h ↦ ?_)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_filter, mem_Icc] at hℓ; exact mem_range.mpr (by omega)
  · simp only [mem_filter, mem_Icc] at hℓ₁ hℓ₂; omega
  · rw [mem_range] at hj
    exact ⟨m - j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩

private def shortMultiset {b : ℕ} (a : Fin b → ℕ) : Multiset ℕ :=
  ∑ j : Fin b, Multiset.replicate (a j) (j.val + 1)

private lemma shortMultiset_props {b : ℕ} (a : Fin b → ℕ) :
    (∀ ℓ : ℕ, (shortMultiset a).count ℓ =
        if h : 1 ≤ ℓ ∧ ℓ ≤ b then a ⟨ℓ - 1, by omega⟩ else 0) ∧
    (shortMultiset a).sum = cycleSum b a ∧
    (∀ x ∈ shortMultiset a, 1 ≤ x ∧ x ≤ b) ∧
    partWeight (shortMultiset a) =
      ∏ j : Fin b, 1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ)) := by
  have hcnt (ℓ : ℕ) : (shortMultiset a).count ℓ =
      if h : 1 ≤ ℓ ∧ ℓ ≤ b then a ⟨ℓ - 1, by omega⟩ else 0 := by
    rw [shortMultiset, Multiset.count_sum']
    split_ifs with h
    · rw [sum_eq_single ⟨ℓ - 1, by omega⟩ (fun j _ hne ↦ by
        rw [Multiset.count_replicate, ite_eq_right]
        intro heq; apply hne; ext; simp only []; omega)
        (fun habs ↦ absurd (mem_univ _) habs)]
      simp [Nat.sub_add_cancel h.1]
    · exact sum_eq_zero fun j _ ↦ by
        rw [Multiset.count_replicate, ite_eq_right]; intro heq; apply h; omega
  have hsum : (shortMultiset a).sum = cycleSum b a := by
    rw [shortMultiset, Multiset.sum_sum, cycleSum_def]
    exact sum_congr rfl fun j _ ↦ by rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hmem {x : ℕ} (hx : x ∈ shortMultiset a) : 1 ≤ x ∧ x ≤ b := by
    have hne := Multiset.count_ne_zero.mpr hx; rw [hcnt] at hne
    split_ifs at hne with h <;> [exact h; exact absurd rfl hne]
  have hwt : partWeight (shortMultiset a) =
      ∏ j : Fin b, 1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ)) := by
    have hprod : ((shortMultiset a).prod : ℝ) = ∏ j : Fin b, (j.val + 1 : ℝ) ^ a j := by
      rw [shortMultiset, Multiset.prod_sum, Nat.cast_prod]
      exact prod_congr rfl fun j _ ↦ by
        rw [Multiset.prod_replicate, Nat.cast_pow]; push_cast; rfl
    have hfac : ∏ k ∈ (shortMultiset a).toFinset, (((shortMultiset a).count k).factorial : ℝ) =
        ∏ j : Fin b, ((a j).factorial : ℝ) := by
      rw [prod_factorial_count_of_subset
        (fun k hk ↦ mem_Icc.mpr (hmem (Multiset.mem_toFinset.mp hk)))]
      refine prod_bij (fun k hk ↦ ⟨k - 1, by
          have := (mem_Icc.mp hk).1; have := (mem_Icc.mp hk).2; omega⟩)
        (fun _ _ ↦ mem_univ _) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
        (fun j _ ↦ ⟨j.val + 1, mem_Icc.mpr ⟨by omega, j.isLt⟩, by ext; simp⟩)
        (fun k hk ↦ by rw [hcnt, dite_eq_left (mem_Icc.mp hk)])
      have := (mem_Icc.mp hk₁).1; have := (mem_Icc.mp hk₂).1
      have hval := congrArg Fin.val h; dsimp only at hval; omega
    unfold partWeight; rw [hprod, hfac, ← prod_mul_distrib, ← prod_inv_distrib]
    exact prod_congr rfl fun _ _ ↦ (one_div _).symm
  exact ⟨hcnt, hsum, fun _ ↦ hmem, hwt⟩

/-- Exact joint point mass of `cycleVec b` under `uniformMeasure V` when the weighted cycle sum
$r = \sum_{j : \mathrm{Fin}\,b} (j + 1) a_j$ satisfies $r \le |V|$. -/
theorem uniformMeasure_real_cycleVec_eq_of_le (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Perm V)] [MeasurableSingletonClass (Perm V)] {b : ℕ} {a : Fin b → ℕ}
    (hr : ∑ j : Fin b, (j.val + 1) * a j ≤ Fintype.card V) :
    (uniformMeasure V).real {σ : Perm V | cycleVec b σ = a} =
      (∏ j : Fin b, 1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ))) *
        noShortCyclesProb b (Fintype.card V - ∑ j : Fin b, (j.val + 1) * a j) := by
  set r := ∑ j : Fin b, (j.val + 1) * a j
  obtain ⟨hcnt, hsum_Ps, hmem_Ps, hwt_Ps⟩ := shortMultiset_props a
  set Ps := shortMultiset a
  rw [uniformMeasure_real_setOf, noShortCyclesProb_eq_cyclePredProb,
    cyclePredProb_eq_sum_partWeight, ← hwt_Ps, mul_sum]
  set Gl := ((univ : Finset (Perm (Fin (Fintype.card V - r)))).image
    (fun σ ↦ σ.partition.parts)).filter (fun Q ↦ ∀ ℓ ∈ Q, b < ℓ)
  have hGl (Q : Multiset ℕ) : Q ∈ Gl ↔ Q.sum = Fintype.card V - r ∧ ∀ ℓ ∈ Q, b < ℓ := by
    simp only [Gl, mem_filter, validPartitions_mem_image]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
      fun ⟨h1, h3⟩ ↦ ⟨⟨h1, fun x hx ↦ by have := h3 x hx; omega⟩, h3⟩⟩
  have hsplit (σ : Perm V) (hvec : cycleVec b σ = a) :
      σ.partition.parts = Ps + σ.partition.parts.filter (b < ·) := by
    ext ℓ; rw [Multiset.count_add, hcnt]
    by_cases hℓ : b < ℓ
    · rw [dite_eq_right (by omega), zero_add, Multiset.count_filter_of_pos hℓ]
    · rw [Multiset.count_filter_of_neg hℓ, add_zero]
      rcases eq_or_ne ℓ 0 with rfl | hℓ0
      · rw [dite_eq_right (by omega), ← cycleCount_eq_count_parts_partition, cycleCount_zero]
      · rw [dite_eq_left ⟨by omega, by omega⟩, ← cycleCount_eq_count_parts_partition]
        simpa [cycleVec_apply, Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] using
          congrFun hvec ⟨ℓ - 1, by omega⟩
  set Fp := univ.filter fun σ : Perm V ↦ cycleVec b σ = a
  have hmaps : _root_.Set.MapsTo (fun σ : Perm V ↦ σ.partition.parts.filter (b < ·)) Fp Gl :=
    fun σ hσ ↦ by
      have hs := congrArg Multiset.sum (hsplit σ (mem_filter.mp hσ).2)
      rw [σ.partition.parts_sum, Multiset.sum_add, hsum_Ps] at hs
      refine (hGl _).mpr ⟨?_, fun ℓ hℓ ↦ (Multiset.mem_filter.mp hℓ).2⟩
      rw [cycleSum_def] at hs; dsimp only [r] at hs ⊢; omega
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun Q hQ ↦ ?_
  obtain ⟨hQ_sum, hQ_gt⟩ := (hGl Q).mp hQ
  have hdisj : _root_.Disjoint Ps.toFinset Q.toFinset := disjoint_left.mpr fun x hP hQ' ↦ by
    have := (hmem_Ps x (Multiset.mem_toFinset.mp hP)).2
    have := hQ_gt x (Multiset.mem_toFinset.mp hQ'); omega
  have hwt_add : partWeight (Ps + Q) = partWeight Ps * partWeight Q := by
    have h1 : ∏ k ∈ Ps.toFinset, (((Ps + Q).count k).factorial : ℝ) =
        ∏ k ∈ Ps.toFinset, ((Ps.count k).factorial : ℝ) :=
      prod_congr rfl fun k hk ↦ by
        rw [Multiset.count_add, Multiset.count_eq_zero.mpr (fun h ↦
          disjoint_left.mp hdisj hk (Multiset.mem_toFinset.mpr h)), add_zero]
    have h2 : ∏ k ∈ Q.toFinset, (((Ps + Q).count k).factorial : ℝ) =
        ∏ k ∈ Q.toFinset, ((Q.count k).factorial : ℝ) :=
      prod_congr rfl fun k hk ↦ by
        rw [Multiset.count_add, Multiset.count_eq_zero.mpr (fun h ↦
          disjoint_right.mp hdisj hk (Multiset.mem_toFinset.mpr h)), zero_add]
    unfold partWeight
    rw [Multiset.prod_add, Nat.cast_mul, Multiset.toFinset_add, prod_union hdisj,
      h1, h2, ← mul_inv]
    congr 1; ring
  have hfib : filter (fun σ : Perm V ↦ σ.partition.parts.filter (b < ·) = Q) Fp =
      univ.filter (fun σ : Perm V ↦ σ.partition.parts = Ps + Q) := by
    ext σ; simp only [mem_filter, mem_univ, true_and, Fp]
    refine ⟨fun ⟨hv, hf⟩ ↦ by rw [hsplit σ hv, hf], fun hp ↦ ⟨?_, ?_⟩⟩
    · ext j; rw [cycleVec_apply, cycleCount_eq_count_parts_partition, hp, Multiset.count_add, hcnt,
        dite_eq_left ⟨by omega, j.isLt⟩,
        Multiset.count_eq_zero.mpr (fun h ↦ by have := hQ_gt _ h; omega), add_zero]; simp
    · rw [hp, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun x hx ↦ not_lt_of_ge (hmem_Ps x hx).2),
        Multiset.filter_eq_self.mpr hQ_gt, zero_add]
  rw [hfib, ← hwt_add]
  refine card_filter_partition_eq (Ps + Q)
    (by rw [Multiset.sum_add, hsum_Ps, hQ_sum, cycleSum_def]; dsimp only [r] at *; omega)
    fun x hx ↦ (Multiset.mem_add.mp hx).elim (fun h ↦ (hmem_Ps x h).1)
      (fun h ↦ by have := hQ_gt x h; omega)

/-- Out-of-range joint PMF: if $\sum_{j : \mathrm{Fin}\,b} (j + 1) a_j > |V|$, the event
`cycleVec b σ = a` has probability $0$. -/
theorem uniformMeasure_real_cycleVec_eq_zero_of_lt (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Perm V)] {b : ℕ} {a : Fin b → ℕ}
    (hr : Fintype.card V < ∑ j : Fin b, (j.val + 1) * a j) :
    (uniformMeasure V).real {σ : Perm V | cycleVec b σ = a} = 0 := by
  have hempty : {σ : Perm V | cycleVec b σ = a} = ∅ := by
    ext σ; simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_empty_iff_false, iff_false]
    intro h; have hle := sum_mul_cycleVec_le_card b σ
    have heq : ∑ j : Fin b, (j.val + 1) * σ.cycleCount (j.val + 1) =
        ∑ j : Fin b, (j.val + 1) * a j :=
      sum_congr rfl fun j _ ↦ by rw [← cycleVec_apply b σ j, h]
    omega
  rw [hempty, measureReal_empty]

/-- **Cauchy / Arratia–Tavaré exact joint binomial-moment identity**: whenever
$\sum_{j : \mathrm{Fin}\,k} (j + 1) a_j \le |V|$,
$$\int \prod_{j : \mathrm{Fin}\,k} \binom{c_{j + 1}(\sigma)}{a_j}\, d\mathrm{uniformMeasure}_V
= \prod_{j : \mathrm{Fin}\,k} \frac{1}{(j + 1)^{a_j} a_j!}.$$ -/
theorem integral_prod_choose_cycleCount_uniformMeasure (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Perm V)] [MeasurableSingletonClass (Perm V)] {k : ℕ} {a : Fin k → ℕ}
    (hr : ∑ j : Fin k, (j.val + 1) * a j ≤ Fintype.card V) :
    ∫ σ, (∏ j : Fin k, ((σ.cycleCount (j.val + 1)).choose (a j) : ℝ)) ∂uniformMeasure V =
      ∏ j : Fin k, 1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ)) := by
  set n := Fintype.card V; set ra := ∑ j : Fin k, (j.val + 1) * a j
  rw [integral_uniformMeasure, smul_eq_mul]
  have hmaps : _root_.Set.MapsTo (cycleVec k) (univ : Finset (Perm V)) (cycleBox k n) :=
    fun σ _ ↦ mem_cycleBox.mpr (cycleSum_cycleVec_le_card k σ)
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  have hfib (c : Fin k → ℕ) :
      ((n.factorial : ℝ)⁻¹) * ∑ σ ∈ univ.filter (fun σ : Perm V ↦ cycleVec k σ = c),
        (∏ j : Fin k, ((σ.cycleCount (j.val + 1)).choose (a j) : ℝ)) =
      (uniformMeasure V).real {σ : Perm V | cycleVec k σ = c} *
        ∏ j : Fin k, ((c j).choose (a j) : ℝ) := by
    rw [sum_congr rfl fun σ hσ ↦ prod_congr rfl fun j _ ↦ by
        rw [← cycleVec_apply k σ j, (mem_filter.mp hσ).2],
      sum_const, nsmul_eq_mul, uniformMeasure_real_setOf, div_eq_inv_mul, mul_assoc]
  rw [sum_congr rfl fun c _ ↦ hfib c,
    (sum_filter_of_ne (p := fun c ↦ ∀ j : Fin k, a j ≤ c j) fun c _ hne ↦ by
      by_contra hnot; push Not at hnot; obtain ⟨j, hj⟩ := hnot
      exact hne (by rw [prod_eq_zero (mem_univ j)
        (by rw [Nat.choose_eq_zero_of_lt hj]; simp), mul_zero])).symm]
  let instMS : MeasurableSpace (Perm (Fin (n - ra))) := ⊤
  have instMSC : MeasurableSingletonClass (Perm (Fin (n - ra))) := ⟨fun _ ↦ trivial⟩
  have hadd_sub {c : Fin k → ℕ} (hle : ∀ j, a j ≤ c j) :
      ∑ j : Fin k, (j.val + 1) * (c j - a j) + ra = ∑ j : Fin k, (j.val + 1) * c j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [← mul_add, Nat.sub_add_cancel (hle j)]
  have hbij : ∑ c ∈ (cycleBox k n).filter (fun c ↦ ∀ j : Fin k, a j ≤ c j),
        (uniformMeasure V).real {σ : Perm V | cycleVec k σ = c} *
          ∏ j : Fin k, ((c j).choose (a j) : ℝ) =
      (∏ j : Fin k, 1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ))) *
        ∑ d ∈ cycleBox k (n - ra),
          (uniformMeasure (Fin (n - ra))).real {σ : Perm (Fin (n - ra)) | cycleVec k σ = d} := by
    rw [mul_sum]
    refine sum_bij (fun c _ j ↦ c j - a j) (fun c hc ↦ ?_)
      (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) (fun d hd ↦ ?_) (fun c hc ↦ ?_)
    · obtain ⟨hb, hle⟩ := mem_filter.mp hc
      rw [mem_cycleBox, cycleSum_def]
      have := hadd_sub hle
      have hcs : ∑ j : Fin k, (j.val + 1) * c j ≤ n := by
        simpa [cycleSum_def] using mem_cycleBox.mp hb
      omega
    · obtain ⟨-, h1⟩ := mem_filter.mp hc₁; obtain ⟨-, h2⟩ := mem_filter.mp hc₂
      ext j; have := congrFun h j; have := h1 j; have := h2 j; omega
    · have hds : ∑ j : Fin k, (j.val + 1) * d j ≤ n - ra := by
        simpa [cycleSum_def] using mem_cycleBox.mp hd
      refine ⟨fun j ↦ a j + d j, mem_filter.mpr
        ⟨mem_cycleBox.mpr ?_, fun j ↦ Nat.le_add_right (a j) (d j)⟩,
        by ext j; exact Nat.add_sub_cancel_left (a j) (d j)⟩
      rw [cycleSum_def]
      have hsum : ∑ j : Fin k, (j.val + 1) * (a j + d j) =
          ra + ∑ j : Fin k, (j.val + 1) * d j := by simp_rw [mul_add, sum_add_distrib]; rfl
      omega
    · obtain ⟨hb, hle⟩ := mem_filter.mp hc
      have hcs : ∑ j : Fin k, (j.val + 1) * c j ≤ n := by
        simpa [cycleSum_def] using mem_cycleBox.mp hb
      have had := hadd_sub hle
      rw [uniformMeasure_real_cycleVec_eq_of_le V hcs,
        uniformMeasure_real_cycleVec_eq_of_le (Fin (n - ra)) (by rw [Fintype.card_fin]; omega),
        Fintype.card_fin, show n - ∑ j : Fin k, (j.val + 1) * c j =
          (n - ra) - ∑ j : Fin k, (j.val + 1) * (c j - a j) by omega]
      have hp : (∏ j : Fin k, 1 / ((j.val + 1 : ℝ) ^ c j * ((c j).factorial : ℝ))) *
            (∏ j : Fin k, ((c j).choose (a j) : ℝ)) =
          (∏ j : Fin k, 1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ))) *
            (∏ j : Fin k, 1 / ((j.val + 1 : ℝ) ^ (c j - a j) * (((c j - a j).factorial : ℝ)))) := by
        rw [← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun j _ ↦ ?_
        have hch : (((c j).choose (a j) : ℝ) * ((a j).factorial : ℝ) *
            ((c j - a j).factorial : ℝ)) = ((c j).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hle j)
        have hpow : (j.val + 1 : ℝ) ^ c j =
            (j.val + 1 : ℝ) ^ a j * (j.val + 1 : ℝ) ^ (c j - a j) := by
          rw [← pow_add, Nat.add_sub_of_le (hle j)]
        have hne0 : ((c j).choose (a j) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (hle j)).ne'
        have hne3 : ((a j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne4 : ((c j - a j).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hpow, ← hch]; field_simp [hne0, hne3, hne4]
      linear_combination
        noShortCyclesProb k ((n - ra) - ∑ j : Fin k, (j.val + 1) * (c j - a j)) * hp
  rw [hbij]
  have hsum1 : ∑ d ∈ cycleBox k (n - ra),
      (uniformMeasure (Fin (n - ra))).real {σ : Perm (Fin (n - ra)) | cycleVec k σ = d} = 1 := by
    simp_rw [uniformMeasure_real_setOf]; rw [← sum_div]
    have hmaps' : _root_.Set.MapsTo (cycleVec k)
        (univ : Finset (Perm (Fin (n - ra)))) (cycleBox k (n - ra)) :=
      fun σ _ ↦ mem_cycleBox.mpr
        (by simpa [Fintype.card_fin] using cycleSum_cycleVec_le_card (V := Fin (n - ra)) k σ)
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise hmaps', card_univ,
      Fintype.card_perm, Fintype.card_fin,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rw [hsum1, mul_one]

/-- Unconditional upper-tail joint cycle-count bound (for all $k \in \mathbb{N}$ and all
$a : \mathrm{Fin}\,k \to \mathbb{N}$, without assuming $\sum (j + 1) a_j \le |V|$):
$$\mathbb{P}\bigl(\forall j : \mathrm{Fin}\,k,\, a_j \le c_{j + 1}(\sigma)\bigr)
\le \prod_{j : \mathrm{Fin}\,k} \frac{1}{(j + 1)^{a_j} a_j!}.$$ -/
theorem uniformMeasure_real_forall_le_cycleCount_le (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Perm V)] [MeasurableSingletonClass (Perm V)] (k : ℕ) (a : Fin k → ℕ) :
    (uniformMeasure V).real {σ : Perm V | ∀ j : Fin k, a j ≤ σ.cycleCount (j.val + 1)} ≤
      ∏ j : Fin k, 1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ)) := by
  by_cases hr : ∑ j : Fin k, (j.val + 1) * a j ≤ Fintype.card V
  · rw [← integral_prod_choose_cycleCount_uniformMeasure V hr,
      ← integral_indicator_one (_root_.Set.Finite.measurableSet (_root_.Set.toFinite _))]
    refine integral_mono (integrable_uniformMeasure _) (integrable_uniformMeasure _) fun σ ↦ ?_
    set E : _root_.Set (Perm V) := {σ : Perm V | ∀ j : Fin k, a j ≤ σ.cycleCount (j.val + 1)}
    by_cases hσ : σ ∈ E
    · rw [_root_.Set.indicator_of_mem hσ, Pi.one_apply]
      change (1 : ℝ) ≤ ∏ j : Fin k, ((σ.cycleCount (j.val + 1)).choose (a j) : ℝ)
      rw [← Nat.cast_prod]
      exact_mod_cast one_le_prod fun j _ ↦
        Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos (hσ j)).ne'
    · rw [_root_.Set.indicator_of_notMem hσ]
      exact prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · push Not at hr
    have hempty : {σ : Perm V | ∀ j : Fin k, a j ≤ σ.cycleCount (j.val + 1)} = ∅ := by
      ext σ; simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_empty_iff_false, iff_false]
      intro hσ
      have h1 : ∑ j : Fin k, (j.val + 1) * a j ≤
          ∑ j : Fin k, (j.val + 1) * σ.cycleCount (j.val + 1) :=
        sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hσ j)
      have h2 := sum_mul_cycleVec_le_card k σ; omega
    rw [hempty, measureReal_empty]; exact prod_nonneg fun _ _ ↦ by positivity

end PartitionWeightsAndJointPMF

/-! ### 3. Concrete `Fin 3` witnesses -/

section FinThreeWitnesses

/-- On `Fin 3`, the identity permutation has $3$ fixed points ($1$-cycles) and $0$ $3$-cycles. -/
theorem cycleCount_one_fin_three :
    (1 : Perm (Fin 3)).cycleCount 1 = 3 ∧ (1 : Perm (Fin 3)).cycleCount 3 = 0 := by
  simp [one_cycleCount]

/-- On `Fin 3`, `finRotate 3` has $0$ fixed points and $1$ $3$-cycle. -/
theorem cycleCount_finRotate_three :
    (finRotate 3).cycleCount 1 = 0 ∧ (finRotate 3).cycleCount 3 = 1 := by
  refine ⟨by rw [cycleCount_one_eq_fixedPointCount, fixedPointCount_eq_card_filter]; decide, ?_⟩
  rw [cycleCount_eq_card_filter_cycleLength_div]
  have hall : ∀ x : Fin 3, (finRotate 3).cycleLength x = 3 := fun x ↦ by
    rw [cycleLength_eq_iff (by norm_num)]
    exact ⟨by fin_cases x <;> decide, fun m _ _ ↦ by interval_cases m <;> fin_cases x <;> decide⟩
  simp [hall]

/-- On `Fin 3`, the derangement probability $d_1(3) = \mathrm{noShortCyclesProb}\ 1\ 3 = 1 / 3$. -/
theorem noShortCyclesProb_one_fin_three : noShortCyclesProb 1 3 = 1 / 3 := by
  have h1 : noShortCyclesProb 1 1 = 0 := noShortCyclesProb_eq_zero_of_le le_rfl le_rfl
  have h3 := mul_noShortCyclesProb_eq_sum (b := 1) (m := 3) (by omega)
  rw [show 3 - 1 = 2 from rfl, sum_range_succ, sum_range_one, noShortCyclesProb_zero, h1] at h3
  norm_num at h3; linarith

end FinThreeWitnesses

end Equiv.Perm
