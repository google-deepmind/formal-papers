module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.UniformSpace.Real

import Mathlib.Analysis.Real.Cardinality

/-!
# The Hewitt–Marczewski–Pondiczery Theorem

This module proves the **Hewitt–Marczewski–Pondiczery theorem** and its converse on the
separability of topological product spaces:

1. For every index type `ι` with `#ι ≤ Cardinal.continuum`, the discrete natural-number power
   `ι → ℕ` is separable (`TopologicalSpace.separableSpace_pi_nat_of_card_le_continuum`), proved by
   embedding `ι` into `ℝ` and encoding finite families of pairwise disjoint rational open intervals
   with prescribed values in `ℕ`.
2. Any product `∀ i, X i` of separable topological spaces indexed by `#ι ≤ Cardinal.continuum` is
   separable (`TopologicalSpace.separableSpace_pi_of_card_le_continuum`), with specializations to
   `#ι = Cardinal.continuum`, constant-fiber powers `ι → Y`, `ℝ → Y`, and `ℝ → ℝ`.
3. Conversely, if `∀ i, X i` is separable and every factor `X i` is a nontrivial Hausdorff space,
   then `#ι ≤ Cardinal.continuum` (`TopologicalSpace.card_le_continuum_of_separableSpace_pi`),
   yielding the exact characterization `TopologicalSpace.separableSpace_pi_iff_card_le_continuum`
   and the concrete sharpness witness `TopologicalSpace.not_separableSpace_set_real_fun_bool` on
   `Set ℝ → Bool`.

## Main declarations

- `TopologicalSpace.separableSpace_pi_nat_of_card_le_continuum`:
  `SeparableSpace (ι → ℕ)` whenever `#ι ≤ Cardinal.continuum`.
- `TopologicalSpace.separableSpace_pi_of_card_le_continuum`:
  the Hewitt–Marczewski–Pondiczery theorem for arbitrary products of separable spaces over index
  types with `#ι ≤ Cardinal.continuum`.
- `TopologicalSpace.separableSpace_pi_of_card_eq_continuum`:
  specialization of the Hewitt–Marczewski–Pondiczery theorem to `#ι = Cardinal.continuum`.
- `TopologicalSpace.separableSpace_fun_of_card_le_continuum`:
  separability of function powers `ι → Y` for separable `Y` and `#ι ≤ Cardinal.continuum`.
- `TopologicalSpace.separableSpace_fun_real`, `TopologicalSpace.separableSpace_real_fun_real`:
  separability of `ℝ → Y` (for separable `Y`) and `ℝ → ℝ`.
- `TopologicalSpace.card_le_continuum_of_separableSpace_pi`:
  converse bound `#ι ≤ Cardinal.continuum` for separable products of nontrivial Hausdorff spaces.
- `TopologicalSpace.separableSpace_pi_iff_card_le_continuum`:
  exact equivalence `SeparableSpace (∀ i, X i) ↔ #ι ≤ Cardinal.continuum` for nontrivial separable
  Hausdorff factors.
- `TopologicalSpace.not_separableSpace_set_real_fun_bool`:
  sharpness witness `¬ SeparableSpace (Set ℝ → Bool)`.

## References

* Sagarmoy Bag, Ram Chandra Manna, Sourav Kanti Patra, *Almost separable spaces*,
  arXiv:2002.05078 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Cardinal Set Filter Topology

section Pondiczery

universe u v

private noncomputable def evalRatIntervals {ι : Type u} (φ : ι → ℝ) :
    List (ℚ × ℚ × ℕ) → ι → ℕ
  | [], _ => 0
  | (p, q, n) :: l, i =>
    if (p : ℝ) < φ i ∧ φ i < (q : ℝ) then n else evalRatIntervals φ l i

private lemma evalRatIntervals_map_eq {ι : Type u} {φ : ι → ℝ} {p q : ι → ℚ} {x : ι → ℕ}
    {l : List ι} (hl : l.Nodup)
    (hmem : ∀ j ∈ l, (p j : ℝ) < φ j ∧ φ j < (q j : ℝ))
    (hdisj : ∀ j ∈ l, ∀ k ∈ l, j ≠ k → ¬ ((p j : ℝ) < φ k ∧ φ k < (q j : ℝ)))
    {i : ι} (hi : i ∈ l) :
    evalRatIntervals φ (l.map fun j ↦ (p j, q j, x j)) i = x i := by
  induction l with
  | nil => cases hi
  | cons j l' ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hi with rfl | hi'
    · have hj := hmem i List.mem_cons_self
      simp [evalRatIntervals, hj]
    · have hji : j ≠ i := fun h ↦ hl.1 (h ▸ hi')
      have hnot := hdisj j List.mem_cons_self i (List.mem_cons_of_mem j hi') hji
      simp only [List.map_cons, evalRatIntervals, ite_eq_right hnot]
      exact ih hl.2 (fun a ha ↦ hmem a (List.mem_cons_of_mem j ha))
        (fun a ha b hb hab ↦
          hdisj a (List.mem_cons_of_mem j ha) b (List.mem_cons_of_mem j hb) hab) hi'

/-- If `#ι ≤ Cardinal.continuum`, then the product power `ι → ℕ` (with the discrete topology on
`ℕ`) is separable. -/
theorem separableSpace_pi_nat_of_card_le_continuum {ι : Type u}
    (hι : #ι ≤ Cardinal.continuum) : SeparableSpace (ι → ℕ) := by
  have hι_ulift : Nonempty (ι ↪ ULift.{u} ℝ) := by
    rw [← Cardinal.le_def]
    simpa [Cardinal.mk_uLift, Cardinal.mk_real] using hι
  obtain ⟨e⟩ := hι_ulift
  let φ : ι → ℝ := fun i ↦ (e i).down
  have hφ : Function.Injective φ := ULift.down_injective.comp e.injective
  refine SeparableSpace.of_denseRange (evalRatIntervals φ) ?_
  rw [DenseRange, dense_iff_inter_open]
  intro W hW ⟨x, hxW⟩
  obtain ⟨F, u, hu_open, huW⟩ := isOpen_pi_iff.mp hW x hxW
  obtain ⟨U, hU, hU_disj⟩ := (F.finite_toSet.image φ).t2_separation
  have hex_pq : ∀ i : ι, ∃ pq : ℚ × ℚ,
      ((pq.1 : ℝ) < φ i ∧ φ i < (pq.2 : ℝ)) ∧ Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U (φ i) := by
    intro i
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hU (φ i)).2.mem_nhds (hU (φ i)).1)
    obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn (sub_lt_self (φ i) hδ)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right (φ i) hδ)
    refine ⟨(p, q), ⟨hp₂, hq₁⟩, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  choose pq hpq_mem hpq_sub using hex_pq
  let c : List (ℚ × ℚ × ℕ) := F.toList.map fun j ↦ ((pq j).1, (pq j).2, x j)
  refine ⟨evalRatIntervals φ c, huW fun i hiF ↦ ?_, Set.mem_range_self c⟩
  have heq : evalRatIntervals φ c i = x i := by
    refine evalRatIntervals_map_eq F.nodup_toList (fun j _ ↦ hpq_mem j)
      (fun j hj k hk hjk hk_in ↦ ?_) (Finset.mem_toList.mpr hiF)
    have hjF : j ∈ (F : Set ι) := Finset.mem_coe.mpr (Finset.mem_toList.mp hj)
    have hkF : k ∈ (F : Set ι) := Finset.mem_coe.mpr (Finset.mem_toList.mp hk)
    have hdisj_jk := hU_disj (Set.mem_image_of_mem φ hjF) (Set.mem_image_of_mem φ hkF) (hφ.ne hjk)
    exact Set.disjoint_left.mp hdisj_jk (hpq_sub j hk_in) (hU (φ k)).1
  rw [heq]
  exact (hu_open i hiF).2

/-- **Hewitt–Marczewski–Pondiczery Theorem**: the product `∀ i, X i` of separable topological
spaces indexed by `ι` is separable whenever `#ι ≤ Cardinal.continuum`. -/
theorem separableSpace_pi_of_card_le_continuum {ι : Type u} {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, SeparableSpace (X i)]
    (hι : #ι ≤ Cardinal.continuum) : SeparableSpace (∀ i, X i) := by
  rcases isEmpty_or_nonempty (∀ i, X i) with hempty | ⟨⟨x₀⟩⟩
  · have : IsEmpty (∀ i, X i) := hempty
    infer_instance
  · have hne : ∀ i, Nonempty (X i) := fun i ↦ ⟨x₀ i⟩
    let d : ∀ i, ℕ → X i := fun i ↦ denseSeq (X i)
    have hd : DenseRange (Pi.map d) := DenseRange.piMap fun i ↦ denseRange_denseSeq (X i)
    have hcont : Continuous (Pi.map d) :=
      continuous_pi fun i ↦ (continuous_of_discreteTopology (f := d i)).comp (continuous_apply i)
    have : SeparableSpace (ι → ℕ) := separableSpace_pi_nat_of_card_le_continuum hι
    exact hd.separableSpace hcont

/-- Specialization of the Hewitt–Marczewski–Pondiczery theorem to index types of cardinality equal
to `Cardinal.continuum`. -/
theorem separableSpace_pi_of_card_eq_continuum {ι : Type u} {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, SeparableSpace (X i)]
    (hι : #ι = Cardinal.continuum) : SeparableSpace (∀ i, X i) :=
  separableSpace_pi_of_card_le_continuum hι.le

/-- Any product power `ι → Y` of a separable topological space `Y` over an index type `ι` with
`#ι ≤ Cardinal.continuum` is separable. -/
theorem separableSpace_fun_of_card_le_continuum {ι : Type u} {Y : Type v}
    [TopologicalSpace Y] [SeparableSpace Y]
    (hι : #ι ≤ Cardinal.continuum) : SeparableSpace (ι → Y) :=
  separableSpace_pi_of_card_le_continuum hι

/-- For every separable topological space `Y`, the function space `ℝ → Y` equipped with the product
topology is separable. -/
theorem separableSpace_fun_real {Y : Type v} [TopologicalSpace Y] [SeparableSpace Y] :
    SeparableSpace (ℝ → Y) :=
  separableSpace_fun_of_card_le_continuum Cardinal.mk_real.le

/-- The product space `ℝ → ℝ` of all functions from `ℝ` to `ℝ` equipped with the topology of
pointwise convergence is separable. -/
theorem separableSpace_real_fun_real : SeparableSpace (ℝ → ℝ) :=
  separableSpace_fun_real

/-- Converse of the Hewitt–Marczewski–Pondiczery theorem: if the product `∀ i, X i` of nontrivial
Hausdorff topological spaces is separable, then `#ι ≤ Cardinal.continuum`. -/
theorem card_le_continuum_of_separableSpace_pi {ι : Type u} {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, Nontrivial (X i)]
    [SeparableSpace (∀ i, X i)] : #ι ≤ Cardinal.continuum := by
  classical
  obtain ⟨D, hD_count, hD_dense⟩ := exists_countable_dense (∀ i, X i)
  choose a b hab using fun i ↦ exists_pair_ne (X i)
  choose U V hUo hVo haU hbV hdisj using fun i ↦ t2_separation (hab i)
  let ψ : ι → Set ↥D := fun i ↦ {d : ↥D | d.val i ∈ U i}
  have hψ : Function.Injective ψ := by
    intro i j hij_eq
    by_contra hij
    let W : Set (∀ k, X k) := {x | x i ∈ U i ∧ x j ∈ V j}
    have hWo : IsOpen W :=
      ((hUo i).preimage (continuous_apply i)).inter ((hVo j).preimage (continuous_apply j))
    have hWne : W.Nonempty :=
      ⟨Function.update a j (b j), by simp [W, Function.update_of_ne hij, haU i, hbV j]⟩
    obtain ⟨y, hyW, hyD⟩ := hD_dense.inter_open_nonempty W hWo hWne
    have hmem_i : (⟨y, hyD⟩ : ↥D) ∈ ψ i := hyW.1
    have hmem_j : (⟨y, hyD⟩ : ↥D) ∈ ψ j := hij_eq ▸ hmem_i
    exact Set.disjoint_left.mp (hdisj j) hmem_j hyW.2
  have hle : Cardinal.lift.{max u v} #ι ≤ Cardinal.continuum := by
    calc
      Cardinal.lift.{max u v} #ι
        ≤ Cardinal.lift.{u} #(Set ↥D) := Cardinal.lift_mk_le'.mpr ⟨⟨ψ, hψ⟩⟩
      _ = #(Set ↥D) := Cardinal.lift_id'.{u, max u v} #(Set ↥D)
      _ = 2 ^ #D := Cardinal.mk_set
      _ ≤ 2 ^ ℵ₀ := power_le_power_left two_ne_zero hD_count.le_aleph0
      _ = Cardinal.continuum := Cardinal.two_power_aleph0
  exact Cardinal.lift_le_continuum.mp hle

/-- A product `∀ i, X i` of nontrivial separable Hausdorff topological spaces is separable if and
only if `#ι ≤ Cardinal.continuum`. -/
theorem separableSpace_pi_iff_card_le_continuum {ι : Type u} {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, SeparableSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, Nontrivial (X i)] :
    SeparableSpace (∀ i, X i) ↔ #ι ≤ Cardinal.continuum :=
  ⟨fun h ↦ @card_le_continuum_of_separableSpace_pi ι X _ _ _ h,
    separableSpace_pi_of_card_le_continuum⟩

/-- Sharpness witness for the continuum threshold: the product space `Set ℝ → Bool` is not
separable. -/
theorem not_separableSpace_set_real_fun_bool : ¬ SeparableSpace (Set ℝ → Bool) := by
  intro h
  have hle : #(Set ℝ) ≤ Cardinal.continuum :=
    @card_le_continuum_of_separableSpace_pi (Set ℝ) (fun _ ↦ Bool) _ _ _ h
  have hgt : Cardinal.continuum < #(Set ℝ) := by
    rw [Cardinal.mk_set, Cardinal.mk_real]
    exact Cardinal.cantor Cardinal.continuum
  exact not_le_of_gt hgt hle

end Pondiczery

end TopologicalSpace
