/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.GleasonMetric

import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

/-!
# Escape-Scale Kuratowski Limits and One-Sided Gleason Smoothing

This module develops the analytical core of Yamabe's small-subgroup trapping theorem on
second-countable locally compact Hausdorff groups:

1. **Operator-norm NSS and Tietze extension**: elementary Cesàro-telescoping proof that any bounded
   linear operator `A` on `EuclideanSpace ℝ (Fin d)` with `‖A ^ k - 1‖ ≤ 1 / 4` for all `k : ℕ`
   equals `1`, together with coordinatewise Tietze extension of continuous maps from closed subsets
   of normal spaces into `EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)`.
2. **Kuratowski convergence**: diagonal subsequence extraction over a countable topological basis
   yielding compact Kuratowski limits of sequences of subsets inside a compact ambient set.
3. **One-sided Gleason weight and escape-limit subgroup theorem**: using the right-sided Gleason
   weight `rightWeight` and `abs_convLeft_leftTrans_sub_le`, proves that along any sequence of
   shrinking small-power sets `smallPowSet (V n)` whose generated subgroups escape a compact
   symmetric identity neighborhood `U`, the minimal escaping powers accumulate onto a compact
   subgroup `K ⊆ U` meeting `U \ interior U`.

## Main Results

- `TopologicalGroup.eq_one_of_norm_pow_sub_one_le`: Cesàro operator-norm NSS lemma.
- `TopologicalGroup.exists_continuous_extension_clm`: Tietze extension for finite-dimensional
  endomorphisms.
- `TopologicalGroup.exists_subseq_kuratowski_limit`: Kuratowski subsequence extraction.
- `TopologicalGroup.smallPowSet`: elements all of whose integer powers stay inside a set `V`.
- `TopologicalGroup.rightWeight`: one-sided right Gleason weight function.
- `TopologicalGroup.exists_subseq_compact_subgroup_escape_limit`: minimal escaping powers of
  shrinking small-power sets have a subsequence converging in Kuratowski sense to a compact
  subgroup touching the boundary of `U`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Pointwise Topology NNReal ENNReal

namespace TopologicalGroup

section OperatorNSSAndTietze

/-- Elementary Cesàro telescoping NSS lemma in `EuclideanSpace ℝ (Fin d) →L[ℝ] _`: if every
nonnegative power of `A` lies within operator-norm distance `1 / 4` of `1`, then `A = 1`. -/
theorem eq_one_of_norm_pow_sub_one_le {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ∀ k : ℕ, ‖A ^ k - 1‖ ≤ (1 : ℝ) / 4) : A = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  set w : EuclideanSpace ℝ (Fin d) := (A - 1) v
  suffices hw : ‖w‖ = 0 by
    have h0 : A v - v = 0 := by simpa [w] using norm_eq_zero.mp hw
    exact sub_eq_zero.mp h0
  by_contra hw_ne
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw_ne)
  have hbound : ∀ N : ℕ, 3 * (N : ℝ) * ‖w‖ ≤ ‖v‖ := fun N ↦ by
    have htele : (∑ k ∈ Finset.range N, (A ^ k) w) = (A ^ N - 1) v := by
      have hterm : ∀ k : ℕ, (A ^ k) w = (A ^ (k + 1)) v - (A ^ k) v := fun k ↦ by
        change (A ^ k) (A v - v) = (A ^ (k + 1)) v - (A ^ k) v
        rw [map_sub, pow_succ]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun k ↦ (A ^ k) v) N]
      simp
    have hdiff : (N : ℝ) • w - ∑ k ∈ Finset.range N, (A ^ k) w =
        ∑ k ∈ Finset.range N, (1 - A ^ k) w := by
      have hsum_const : ∑ _k ∈ Finset.range N, w = (N : ℝ) • w := by
        rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
      rw [← hsum_const, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    have hnorm_diff : ‖(N : ℝ) • w - ∑ k ∈ Finset.range N, (A ^ k) w‖ ≤
        (N : ℝ) * ((1 / 4 : ℝ) * ‖w‖) := by
      rw [hdiff]
      calc ‖∑ k ∈ Finset.range N, (1 - A ^ k) w‖
          ≤ ∑ k ∈ Finset.range N, ‖(1 - A ^ k) w‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, ((1 / 4 : ℝ) * ‖w‖) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 : ‖1 - A ^ k‖ ≤ 1 / 4 := by
              rw [norm_sub_rev]
              exact hA k
            exact ((1 - A ^ k).le_opNorm w).trans
              (mul_le_mul_of_nonneg_right h1 (norm_nonneg w))
        _ = (N : ℝ) * ((1 / 4 : ℝ) * ‖w‖) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hrev : (N : ℝ) * ‖w‖ - ‖(A ^ N - 1) v‖ ≤
        ‖(N : ℝ) • w - ∑ k ∈ Finset.range N, (A ^ k) w‖ := by
      rw [htele]
      have htri := norm_sub_norm_le ((N : ℝ) • w) ((A ^ N - 1) v)
      rwa [norm_smul, Real.norm_natCast] at htri
    have hpow : ‖(A ^ N - 1) v‖ ≤ (1 / 4 : ℝ) * ‖v‖ :=
      ((A ^ N - 1).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hA N) (norm_nonneg v))
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (‖v‖ / (3 * ‖w‖))
  have h1 : ‖v‖ < 3 * (N : ℝ) * ‖w‖ := by
    have h3w : 0 < 3 * ‖w‖ := by positivity
    have hmul := (div_lt_iff₀ h3w).mp hN
    linarith
  linarith [hbound N]

/-- Coordinatewise Tietze extension for continuous maps from a closed subset of a normal space
into finite-dimensional real linear endomorphisms. -/
theorem exists_continuous_extension_clm {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {K : Set X} (hK : IsClosed K) {d : ℕ}
    {f : K → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hf : Continuous f) :
    ∃ F : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      Continuous F ∧ ∀ x (hx : x ∈ K), F x = f ⟨x, hx⟩ := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let p : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun k ↦ EuclideanSpace.proj k
  have hcoord : ∀ i j : Fin d, ∃ g : C(X, ℝ),
      ∀ x : K, g x.val = p i (f x (e j)) := fun i j ↦ by
    let c : C(K, ℝ) :=
      ⟨fun x ↦ p i (f x (e j)),
        (p i).continuous.comp ((ContinuousLinearMap.apply ℝ _ (e j)).continuous.comp hf)⟩
    obtain ⟨g, hg⟩ := c.exists_extension hK.isClosedEmbedding_subtypeVal
    refine ⟨g, fun x ↦ ?_⟩
    have h := congr_fun (congr_arg DFunLike.coe hg) x
    simpa [c] using h
  choose g hg using hcoord
  let F : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun x ↦ ∑ i : Fin d, ∑ j : Fin d, g i j x • (p j).smulRight (e i)
  have hsum_cont : ∀ (s : Finset (Fin d))
      (u : Fin d → X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      (∀ i ∈ s, Continuous (u i)) → Continuous (fun x ↦ ∑ i ∈ s, u i x) := by
    classical
    intro s
    refine Finset.induction_on s (fun _ _ ↦ by simpa using continuous_const) ?_
    intro a s ha ih u hu
    have heq : (fun x ↦ ∑ i ∈ insert a s, u i x) = fun x ↦ u a x + ∑ i ∈ s, u i x := by
      funext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih u fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
  have hF_cont : Continuous F :=
    hsum_cont Finset.univ _ fun i _ ↦
      hsum_cont Finset.univ _ fun j _ ↦
        (g i j).continuous.smul continuous_const
  refine ⟨F, hF_cont, fun x hx ↦ ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  ext k
  have hv : v = ∑ j : Fin d, p j v • e j := by
    ext m
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, p, e,
      PiLp.single_apply]
    simp [mul_comm]
  have hmap : f ⟨x, hx⟩ v = ∑ j : Fin d, p j v • f ⟨x, hx⟩ (e j) := by
    conv_lhs => rw [hv]
    simp [map_sum, map_smul]
  simp only [F, FunLike.coe_sum, FunLike.coe_smul,
    ContinuousLinearMap.smulRight_apply, Finset.sum_apply, Pi.smul_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul]
  rw [hmap, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hinner : ∀ i : Fin d,
      (∑ j : Fin d, g i j x * (p j v * (e i).ofLp k)) =
        if k = i then ∑ j : Fin d, p j v * (f ⟨x, hx⟩ (e j)).ofLp k else 0 := fun i ↦ by
    have hek : (e i).ofLp k = if k = i then (1 : ℝ) else 0 := by
      simp [e, PiLp.single_apply]
    by_cases hki : k = i
    · subst hki
      simp only [hek, ↓reduceIte, mul_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hg k j ⟨x, hx⟩]
      change (f ⟨x, hx⟩ (e j)).ofLp k * p j v = p j v * (f ⟨x, hx⟩ (e j)).ofLp k
      ring
    · simp only [hek, hki, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hinner]
  simp

end OperatorNSSAndTietze

section KuratowskiLimit

/-- Diagonal stabilization of a countable family of predicates on `ℕ`: extracts a strictly
increasing subsequence along which every predicate is eventually constant. -/
private theorem exists_strictMono_stabilize (P : ℕ → ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, (∀ᶠ l in atTop, P m (φ l)) ∨
      (∀ᶠ l in atTop, ¬ P m (φ l)) := by
  have hstep : ∀ (m : ℕ) (f : ℕ → ℕ), StrictMono f →
      ∃ g : ℕ → ℕ, StrictMono g ∧
        ((∀ k, P m (f (g k))) ∨ (∀ k, ¬ P m (f (g k)))) := fun m f _ ↦ by
    by_cases hinf : ∀ N : ℕ, ∃ k ≥ N, P m (f k)
    · let g : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0))
        (fun _ prev ↦ Classical.choose (hinf (prev + 1)))
      have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Classical.choose_spec (hinf (g k + 1))).1
      have hg_prop : ∀ k, P m (f (g k)) := fun k ↦ by
        cases k with
        | zero => exact (Classical.choose_spec (hinf 0)).2
        | succ k => exact (Classical.choose_spec (hinf (g k + 1))).2
      exact ⟨g, hg_mono, Or.inl hg_prop⟩
    · push Not at hinf
      obtain ⟨N, hN⟩ := hinf
      exact ⟨fun k ↦ k + N, fun _ _ h ↦ Nat.add_lt_add_right h N,
        Or.inr fun k ↦ hN (k + N) (Nat.le_add_left N k)⟩
  let S := {f : ℕ → ℕ // StrictMono f}
  let next : ℕ → S → S := fun m s ↦
    let h := hstep m s.val s.property
    ⟨s.val ∘ Classical.choose h, s.property.comp (Classical.choose_spec h).1⟩
  let seq : ℕ → S := Nat.rec ⟨id, strictMono_id⟩ next
  have hstab : ∀ m : ℕ, (∀ k, P m ((seq (m + 1)).val k)) ∨ (∀ k, ¬ P m ((seq (m + 1)).val k)) :=
    fun m ↦ (Classical.choose_spec (hstep m (seq m).val (seq m).property)).2
  have hstep_rel : ∀ m k, ∃ j, k ≤ j ∧ (seq (m + 1)).val k = (seq m).val j := fun m k ↦ by
    let h := hstep m (seq m).val (seq m).property
    refine ⟨Classical.choose h k, (Classical.choose_spec h).1.id_le k, rfl⟩
  have hle_rel : ∀ m n, m ≤ n → ∀ k, ∃ j, k ≤ j ∧ (seq n).val k = (seq m).val j := by
    intro m n hmn
    induction hmn with
    | refl => intro k; exact ⟨k, le_rfl, rfl⟩
    | @step n' _ ih =>
        intro k
        obtain ⟨j₁, hk₁, heq₁⟩ := hstep_rel n' k
        obtain ⟨j₂, hk₂, heq₂⟩ := ih j₁
        exact ⟨j₂, hk₁.trans hk₂, heq₁.trans heq₂⟩
  let φ : ℕ → ℕ := fun l ↦ (seq l).val l
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun l ↦ by
    obtain ⟨j, hj, heq⟩ := hstep_rel l (l + 1)
    change (seq l).val l < (seq (l + 1)).val (l + 1)
    rw [heq]
    exact (seq l).property (Nat.lt_of_lt_of_le (Nat.lt_succ_self l) hj)
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  rcases hstab m with htrue | hfalse
  · refine Or.inl (Filter.eventually_atTop.mpr ⟨m + 1, fun l hl ↦ ?_⟩)
    obtain ⟨j, _, heq⟩ := hle_rel (m + 1) l hl l
    change P m ((seq l).val l)
    rw [heq]
    exact htrue j
  · refine Or.inr (Filter.eventually_atTop.mpr ⟨m + 1, fun l hl ↦ ?_⟩)
    obtain ⟨j, _, heq⟩ := hle_rel (m + 1) l hl l
    change ¬ P m ((seq l).val l)
    rw [heq]
    exact hfalse j

private def lastLeIdx (N : ℕ → ℕ) (l : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => if N k ≤ l then some k else lastLeIdx N l k

private theorem lastLeIdx_le (N : ℕ → ℕ) (l m k : ℕ) (h : lastLeIdx N l m = some k) :
    N k ≤ l := by
  induction m with
  | zero => cases h
  | succ m ih =>
      simp only [lastLeIdx] at h
      split_ifs at h with hle
      · cases h; exact hle
      · exact ih h

private theorem lastLeIdx_ge (N : ℕ → ℕ) (l m j : ℕ) (hj : j < m) (hNj : N j ≤ l) :
    ∃ k, j ≤ k ∧ lastLeIdx N l m = some k := by
  induction m with
  | zero => omega
  | succ m ih =>
      simp only [lastLeIdx]
      split_ifs with hle
      · exact ⟨m, Nat.le_of_lt_succ hj, rfl⟩
      · have hlt : j < m := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · exact hlt
          · exact absurd hNj hle
        exact ih hlt

private def findEqIdx (f : ℕ → ℕ) (l : ℕ) : ℕ → Option ℕ
  | 0 => none
  | r + 1 => if f r = l then some r else findEqIdx f l r

private theorem findEqIdx_eq (f : ℕ → ℕ) (l m r : ℕ) (h : findEqIdx f l m = some r) :
    f r = l := by
  induction m with
  | zero => cases h
  | succ m ih =>
      simp only [findEqIdx] at h
      split_ifs at h with heq
      · cases h; exact heq
      · exact ih h

private theorem findEqIdx_some {f : ℕ → ℕ} (hf : StrictMono f) (m r : ℕ) (hr : r < m) :
    findEqIdx f (f r) m = some r := by
  induction m with
  | zero => omega
  | succ m ih =>
      simp only [findEqIdx]
      split_ifs with heq
      · exact congrArg some (hf.injective heq)
      · have hlt : r < m := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
          · exact hlt
          · exact absurd rfl heq
        exact ih hlt

/-- **Kuratowski subsequence extraction**: in a second-countable Hausdorff space, every sequence
of nonempty subsets `E n ⊆ C` inside a compact set `C` admits a subsequence converging in the
Kuratowski sense to a compact subset `K ⊆ C`. -/
theorem exists_subseq_kuratowski_limit {G : Type*} [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] {C : Set G} (hC : IsCompact C) {E : ℕ → Set G}
    (hEC : ∀ n, E n ⊆ C) (hEne : ∀ n, (E n).Nonempty) :
    ∃ (φ : ℕ → ℕ) (K : Set G), StrictMono φ ∧ IsCompact K ∧ K ⊆ C ∧
      (∀ x ∈ K, ∃ seq : ℕ → G, (∀ l, seq l ∈ E (φ l)) ∧ Tendsto seq atTop (𝓝 x)) ∧
      (∀ O : Set G, IsOpen O → K ⊆ O → ∀ᶠ l in atTop, E (φ l) ⊆ O) ∧
      (∀ y : G, (∃ (seq : ℕ → G) (ψ : ℕ → ℕ), (∀ l, seq l ∈ E (φ l)) ∧ StrictMono ψ ∧
        Tendsto (seq ∘ ψ) atTop (𝓝 y)) → y ∈ K) := by
  obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis G
  have hb_ne : b.Nonempty := by
    obtain ⟨x₀, _⟩ := hEne 0
    obtain ⟨U, hUb, _, _⟩ := hb_basis.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
    exact ⟨U, hUb⟩
  obtain ⟨B, hB_range⟩ := hb_count.exists_eq_range hb_ne
  have hB_open : ∀ m, IsOpen (B m) := fun m ↦ hb_basis.isOpen (hB_range ▸ Set.mem_range_self m)
  obtain ⟨φ, hφ_mono, hφ_stab⟩ :=
    exists_strictMono_stabilize (fun m n ↦ (E n ∩ B m).Nonempty)
  let K : Set G := {x ∈ C | ∀ m : ℕ, x ∈ B m → ∀ᶠ l in atTop, (E (φ l) ∩ B m).Nonempty}
  have hKC : K ⊆ C := fun _ hx ↦ hx.1
  have hK_closed : IsClosed K := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxC : x ∈ C
    · have hnot : ∃ m : ℕ, x ∈ B m ∧ ¬ (∀ᶠ l in atTop, (E (φ l) ∩ B m).Nonempty) := by
        by_contra h
        push Not at h
        exact hx ⟨hxC, h⟩
      obtain ⟨m, hxm, hm_not⟩ := hnot
      exact ⟨B m, fun y hy hyK ↦ hm_not (hyK.2 m hy), hB_open m, hxm⟩
    · exact ⟨Cᶜ, fun y hy hyK ↦ hy hyK.1, hC.isClosed.isOpen_compl, hxC⟩
  have hK_comp : IsCompact K := hC.of_isClosed_subset hK_closed hKC
  have hK_approx : ∀ x ∈ K, ∃ seq : ℕ → G,
      (∀ l, seq l ∈ E (φ l)) ∧ Tendsto seq atTop (𝓝 x) := fun x hx ↦ by
    obtain ⟨W, hW_basis, hW_anti⟩ := Filter.exists_antitone_basis (𝓝 x)
    have hW_hit : ∀ k : ℕ, ∃ N : ℕ, ∀ l ≥ N, (E (φ l) ∩ W k).Nonempty := fun k ↦ by
      obtain ⟨O, hOW, hO_open, hxO⟩ := mem_nhds_iff.mp (hW_basis.mem_of_mem trivial)
      obtain ⟨U, hUb, hxU, hUO⟩ := hb_basis.exists_subset_of_mem_open hxO hO_open
      rw [hB_range] at hUb
      obtain ⟨m, rfl⟩ := hUb
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hx.2 m hxU)
      exact ⟨N, fun l hl ↦ (hN l hl).mono (Set.inter_subset_inter_right _ (hUO.trans hOW))⟩
    choose N₀ hN₀ using hW_hit
    let N : ℕ → ℕ := Nat.rec (N₀ 0) (fun k prev ↦ max (prev + 1) (N₀ (k + 1)))
    have hN_mono : StrictMono N :=
      strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hN_ge : ∀ k, N₀ k ≤ N k := fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    let pick : ℕ → G := fun l ↦
      match h : lastLeIdx N l (l + 1) with
      | some k => Classical.choose (hN₀ k l ((hN_ge k).trans (lastLeIdx_le N l (l + 1) k h)))
      | none => Classical.choose (hEne (φ l))
    have hpick_mem : ∀ l, pick l ∈ E (φ l) := fun l ↦ by
      dsimp only [pick]
      split
      · rename_i k hk
        exact (Classical.choose_spec (hN₀ k l ((hN_ge k).trans (lastLeIdx_le N l (l + 1) k hk)))).1
      · exact Classical.choose_spec (hEne (φ l))
    have hpick_tend : Tendsto pick atTop (𝓝 x) := by
      rw [hW_basis.tendsto_right_iff]
      intro k _
      refine Filter.eventually_atTop.mpr ⟨N k, fun l hl ↦ ?_⟩
      obtain ⟨j, hkj, hj_eq⟩ := lastLeIdx_ge N l (l + 1) k
        (Nat.lt_succ_of_le ((hN_mono.id_le k).trans hl)) hl
      dsimp only [pick]
      split
      · rename_i j' hj'
        have heq : j' = j := Option.some.inj (hj'.symm.trans hj_eq)
        have hkj' : k ≤ j' := heq ▸ hkj
        have hle : N₀ j' ≤ l := (hN_ge j').trans (lastLeIdx_le N l (l + 1) j' hj')
        exact hW_anti hkj' (Classical.choose_spec (hN₀ j' l hle)).2
      · rename_i hnone
        exact absurd (hnone.symm.trans hj_eq) (by simp)
    exact ⟨pick, hpick_mem, hpick_tend⟩
  have hK_cluster : ∀ y : G, (∃ (seq : ℕ → G) (ψ : ℕ → ℕ),
      (∀ l, seq l ∈ E (φ l)) ∧ StrictMono ψ ∧ Tendsto (seq ∘ ψ) atTop (𝓝 y)) → y ∈ K := by
    rintro y ⟨seq, ψ, hseq, hψ, htend⟩
    refine ⟨hC.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun r ↦
        hEC _ (hseq (ψ r))), fun m hym ↦ ?_⟩
    rcases hφ_stab m with htrue | hfalse
    · exact htrue
    · exfalso
      have h1 : ∀ᶠ r in atTop, seq (ψ r) ∈ B m := htend.eventually ((hB_open m).mem_nhds hym)
      have h2 : ∀ᶠ r in atTop, ¬ (E (φ (ψ r)) ∩ B m).Nonempty :=
        hψ.tendsto_atTop.eventually hfalse
      obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
      exact hr2 ⟨seq (ψ r), hseq (ψ r), hr1⟩
  have hK_open : ∀ O : Set G, IsOpen O → K ⊆ O → ∀ᶠ l in atTop, E (φ l) ⊆ O := by
    intro O hO_open hKO
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∀ N : ℕ, ∃ l ≥ N, ∃ x ∈ E (φ l), x ∉ O := fun N ↦ by
      obtain ⟨l, hlN, hl⟩ := (Filter.frequently_atTop.mp hnot) N
      rw [Set.not_subset] at hl
      exact ⟨l, hlN, hl⟩
    let stepIdx : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0))
      (fun _ prev ↦ Classical.choose (hfreq (prev + 1)))
    have hψ_mono : StrictMono stepIdx := strictMono_nat_of_lt_succ fun r ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Classical.choose_spec (hfreq (stepIdx r + 1))).1
    have hpt : ∀ r, ∃ x ∈ E (φ (stepIdx r)), x ∉ O := fun r ↦ by
      cases r with
      | zero => exact (Classical.choose_spec (hfreq 0)).2
      | succ r => exact (Classical.choose_spec (hfreq (stepIdx r + 1))).2
    choose x hxE hxO using hpt
    have hCO : IsCompact (C \ O) := hC.diff hO_open
    obtain ⟨y, hyCO, τ, hτ_mono, hy_tend⟩ :=
      hCO.tendsto_subseq (fun r ↦ ⟨hEC _ (hxE r), hxO r⟩)
    let extSeq : ℕ → G := fun l ↦
      match findEqIdx stepIdx l (l + 1) with
      | some r => x r
      | none => Classical.choose (hEne (φ l))
    have hext_mem : ∀ l, extSeq l ∈ E (φ l) := fun l ↦ by
      dsimp only [extSeq]
      cases h : findEqIdx stepIdx l (l + 1) with
      | none => exact Classical.choose_spec (hEne (φ l))
      | some r =>
          have hrl : stepIdx r = l := findEqIdx_eq stepIdx l (l + 1) r h
          simpa [hrl] using hxE r
    have hext_comp : extSeq ∘ (stepIdx ∘ τ) = x ∘ τ := by
      funext r
      dsimp only [Function.comp, extSeq]
      rw [findEqIdx_some hψ_mono (stepIdx (τ r) + 1) (τ r)
        (Nat.lt_succ_of_le (hψ_mono.id_le (τ r)))]
    have hyK : y ∈ K :=
      hK_cluster y ⟨extSeq, stepIdx ∘ τ, hext_mem, hψ_mono.comp hτ_mono, by rwa [hext_comp]⟩
    exact hyCO.2 (hKO hyK)
  exact ⟨φ, K, hφ_mono, hK_comp, hKC, hK_approx, hK_open, hK_cluster⟩

end KuratowskiLimit

section SmallPowAndRightWeight

variable {G : Type*} [Group G]

/-- The set of elements of `G` all of whose integer powers remain inside `V`. -/
def smallPowSet (V : Set G) : Set G :=
  {g : G | ∀ z : ℤ, g ^ z ∈ V}

@[simp]
theorem mem_smallPowSet {V : Set G} {g : G} : g ∈ smallPowSet V ↔ ∀ z : ℤ, g ^ z ∈ V := Iff.rfl

theorem one_mem_smallPowSet {V : Set G} (h1 : (1 : G) ∈ V) : (1 : G) ∈ smallPowSet V := by
  intro z
  simpa using h1

theorem smallPowSet_subset {V : Set G} : smallPowSet V ⊆ V := fun g hg ↦ by
  simpa using hg 1

theorem smallPowSet_mono {V W : Set G} (h : V ⊆ W) : smallPowSet V ⊆ smallPowSet W :=
  fun _ hg z ↦ h (hg z)

theorem smallPowSet_inv {V : Set G} : (smallPowSet V)⁻¹ = smallPowSet V := by
  ext g
  simp only [Set.mem_inv, mem_smallPowSet]
  constructor
  · intro hg z
    have h := hg (-z)
    simpa [zpow_neg, inv_inv] using h
  · intro hg z
    have h := hg (-z)
    simpa [zpow_neg] using h

theorem zpow_mem_smallPowSet {V : Set G} {g : G} (hg : g ∈ smallPowSet V) (k : ℤ) :
    g ^ k ∈ smallPowSet V := fun z ↦ by
  rw [← zpow_mul]
  exact hg (k * z)

theorem subgroupClosure_subset_iUnion_setPow {S : Set G} (hsym : S⁻¹ = S) :
    (Subgroup.closure S : Set G) ⊆ ⋃ n : ℕ, setPow S n := by
  let H : Subgroup G :=
    { carrier := ⋃ n : ℕ, setPow S n
      mul_mem' := fun {a b} ha hb ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨m + n, setPow_mul_mem hm hn⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, rfl⟩
      inv_mem' := fun {a} ha ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨m, inv_mem_setPow hsym hm⟩ }
  have hSH : S ⊆ (H : Set G) := fun s hs ↦ Set.mem_iUnion.mpr ⟨1, by simpa [setPow_one] using hs⟩
  have hle : Subgroup.closure S ≤ H := (Subgroup.closure_le H).mpr hSH
  exact hle

theorem isCompact_smallPowSet [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {V : Set G} (hV : IsCompact V) : IsCompact (smallPowSet V) := by
  have hcl : IsClosed (smallPowSet V) := by
    have heq : smallPowSet V = ⋂ z : ℤ, (fun g : G ↦ g ^ z) ⁻¹' V := by
      ext g
      simp
    rw [heq]
    exact isClosed_iInter fun z ↦ hV.isClosed.preimage (continuous_zpow z)
  exact hV.of_isClosed_subset hcl smallPowSet_subset

theorem modularCharacter_eq_one_of_mem_smallPowSet [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {V : Set G} (hV : IsCompact V) (h1V : (1 : G) ∈ V)
    {g : G} (hg : g ∈ smallPowSet V) : Measure.modularCharacter g = 1 := by
  obtain ⟨CΔ, hCΔ_nn, hCΔ⟩ := exists_modularCharacter_sub_one_le hV h1V
  have hreal : (Measure.modularCharacter g : ℝ) = 1 := by
    by_contra hne
    have hpos : 0 < |(Measure.modularCharacter g : ℝ) - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨m, hm⟩ := exists_nat_gt (CΔ / |(Measure.modularCharacter g : ℝ) - 1|)
    have hle := hCΔ g (m + 1) (Nat.succ_pos m) (fun j _ ↦ hg j)
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) + 1 := by positivity
    have hlt : CΔ / ((m + 1 : ℕ) + 1 : ℝ) < |(Measure.modularCharacter g : ℝ) - 1| := by
      rw [div_lt_iff₀ hm_pos]
      have h1 : CΔ < (m : ℝ) * |(Measure.modularCharacter g : ℝ) - 1| :=
        (div_lt_iff₀ hpos).mp hm
      have h2 : (m : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
      nlinarith
    linarith
  exact NNReal.coe_injective (by simpa using hreal)

/-- One-sided right Gleason weight function for a subset `S ⊆ G`, horizon `m : ℕ`, and bump `ψ`:
`rightWeight S m ψ g = sup { (1 - k / m) * ψ (g * z⁻¹) | k ≤ m, z ∈ setPow S k }`. -/
noncomputable def rightWeight (S : Set G) (m : ℕ) (ψ : G → ℝ) (g : G) : ℝ :=
  sSup {r : ℝ | r = 0 ∨ ∃ (k : ℕ), k ≤ m ∧ ∃ z ∈ setPow S k,
    r = (1 - (k : ℝ) / (m : ℝ)) * ψ (g * z⁻¹)}

theorem rightWeight_bddAbove {S : Set G} {m : ℕ} (hm : 1 ≤ m) {ψ : G → ℝ}
    (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (g : G) :
    BddAbove {r : ℝ | r = 0 ∨ ∃ (k : ℕ), k ≤ m ∧ ∃ z ∈ setPow S k,
      r = (1 - (k : ℝ) / (m : ℝ)) * ψ (g * z⁻¹)} := by
  refine ⟨1, ?_⟩
  rintro r (rfl | ⟨k, hk, z, _, rfl⟩)
  · exact zero_le_one
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hfrac_nn : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
    have hcoeff_le1 : 1 - (k : ℝ) / (m : ℝ) ≤ 1 := by linarith
    have hψ_nn : 0 ≤ ψ (g * z⁻¹) := (hψ_Icc _).1
    have hψ_le1 : ψ (g * z⁻¹) ≤ 1 := (hψ_Icc _).2
    calc (1 - (k : ℝ) / (m : ℝ)) * ψ (g * z⁻¹)
        ≤ 1 * 1 := mul_le_mul hcoeff_le1 hψ_le1 hψ_nn zero_le_one
      _ = 1 := one_mul 1

theorem rightWeight_mem_Icc {S : Set G} {m : ℕ} (hm : 1 ≤ m) {ψ : G → ℝ}
    (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (g : G) :
    rightWeight S m ψ g ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_csSup (rightWeight_bddAbove hm hψ_Icc g) (Or.inl rfl),
    csSup_le ⟨0, Or.inl rfl⟩ ?_⟩
  rintro r (rfl | ⟨k, hk, z, _, rfl⟩)
  · exact zero_le_one
  · have hfrac_nn : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
    have hcoeff_le1 : 1 - (k : ℝ) / (m : ℝ) ≤ 1 := by linarith
    calc (1 - (k : ℝ) / (m : ℝ)) * ψ (g * z⁻¹)
        ≤ 1 * 1 := mul_le_mul hcoeff_le1 (hψ_Icc _).2 (hψ_Icc _).1 zero_le_one
      _ = 1 := one_mul 1

theorem le_rightWeight {S : Set G} {m : ℕ} (hm : 1 ≤ m) {ψ : G → ℝ}
    (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (g : G) :
    ψ g ≤ rightWeight S m ψ g := by
  refine le_csSup (rightWeight_bddAbove hm hψ_Icc g)
    (Or.inr ⟨0, Nat.zero_le m, 1, rfl, ?_⟩)
  simp

theorem support_rightWeight_subset {S W : Set G} (h1S : (1 : G) ∈ S) {m : ℕ} (hm : 1 ≤ m)
    {ψ : G → ℝ} (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (hψ_supp : Function.support ψ ⊆ W) :
    Function.support (rightWeight S m ψ) ⊆ W * setPow S m := by
  intro g hg
  by_contra hg_not
  have hle0 : rightWeight S m ψ g ≤ 0 := by
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨k, hk, z, hz, rfl⟩)
    · exact le_rfl
    · have hz_m : z ∈ setPow S m := setPow_mono_le h1S hk hz
      have harg_not : g * z⁻¹ ∉ Function.support ψ := fun hmem ↦ by
        have hw : g * z⁻¹ ∈ W := hψ_supp hmem
        have hdecomp : g = (g * z⁻¹) * z := by group
        rw [hdecomp] at hg_not
        exact hg_not (Set.mul_mem_mul hw hz_m)
      rw [Function.notMem_support.mp harg_not, mul_zero]
  exact hg (le_antisymm hle0 (rightWeight_mem_Icc hm hψ_Icc g).1)

theorem continuous_rightWeight [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] {S : Set G} {m : ℕ} (hm : 1 ≤ m) {ψ : G → ℝ} (hψ_cont : Continuous ψ)
    (hψ_comp : HasCompactSupport ψ) (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) :
    Continuous (rightWeight S m ψ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro η hη
  obtain ⟨M, hM_nhds, hM_left, _⟩ :=
    exists_nhds_one_abs_sub_le_of_hasCompactSupport hψ_cont hψ_comp (η := η / 2) (by positivity)
  have hmem_nhds : (fun v ↦ v * x₀) '' (M ∩ M⁻¹) ∈ 𝓝 x₀ := by
    have hsym : M ∩ M⁻¹ ∈ 𝓝 (1 : G) :=
      Filter.inter_mem hM_nhds (by simpa using inv_mem_nhds_one G hM_nhds)
    have hmap := (Homeomorph.mulRight x₀).map_nhds_eq (1 : G)
    simp only [Homeomorph.coe_mulRight, one_mul] at hmap
    rw [← hmap]
    exact Filter.image_mem_map hsym
  filter_upwards [hmem_nhds] with x hx
  rcases hx with ⟨v, ⟨hv, hvinv⟩, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hstep : ∀ a b : G, (∃ u ∈ M, a = u * b) →
      rightWeight S m ψ a ≤ rightWeight S m ψ b + η / 2 := by
    rintro a b ⟨u, hu, rfl⟩
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨k, hk, z, hz, rfl⟩)
    · linarith [(rightWeight_mem_Icc (S := S) hm hψ_Icc b).1]
    · have hcoeff_nn : 0 ≤ 1 - (k : ℝ) / (m : ℝ) := by
        have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
        have : (k : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hk_le
        linarith
      have hcoeff_le1 : 1 - (k : ℝ) / (m : ℝ) ≤ 1 := by
        have : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
        linarith
      have hdiff : |ψ (u * (b * z⁻¹)) - ψ (b * z⁻¹)| < η / 2 := hM_left (b * z⁻¹) u hu
      have hψ_le : ψ (u * b * z⁻¹) ≤ ψ (b * z⁻¹) + η / 2 := by
        rw [mul_assoc]
        linarith [(abs_le.mp hdiff.le).2]
      have hle_b : (1 - (k : ℝ) / (m : ℝ)) * ψ (b * z⁻¹) ≤ rightWeight S m ψ b :=
        le_csSup (rightWeight_bddAbove hm hψ_Icc b) (Or.inr ⟨k, hk, z, hz, rfl⟩)
      calc (1 - (k : ℝ) / (m : ℝ)) * ψ (u * b * z⁻¹)
          ≤ (1 - (k : ℝ) / (m : ℝ)) * (ψ (b * z⁻¹) + η / 2) :=
              mul_le_mul_of_nonneg_left hψ_le hcoeff_nn
        _ = (1 - (k : ℝ) / (m : ℝ)) * ψ (b * z⁻¹) + (1 - (k : ℝ) / (m : ℝ)) * (η / 2) := by
              ring
        _ ≤ rightWeight S m ψ b + 1 * (η / 2) :=
              add_le_add hle_b (mul_le_mul_of_nonneg_right hcoeff_le1 (by positivity))
        _ = rightWeight S m ψ b + η / 2 := by ring
  rw [Real.dist_eq, abs_lt]
  have h1 := hstep (v * x₀) x₀ ⟨v, hv, rfl⟩
  have h2 := hstep x₀ (v * x₀) ⟨v⁻¹, hvinv, by group⟩
  constructor <;> linarith

theorem abs_rightWeight_mul_inv_sub_le {S : Set G} (hS_sym : S⁻¹ = S) {m : ℕ} (hm : 1 ≤ m)
    {ψ : G → ℝ} (hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) {h : G} (hh : h ∈ S) (g : G) :
    |rightWeight S m ψ (g * h⁻¹) - rightWeight S m ψ g| ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hstep : ∀ x s : G, s ∈ S →
      rightWeight S m ψ (x * s) ≤ rightWeight S m ψ x + 1 / (m : ℝ) := fun x s hs ↦ by
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨k, hk, z, hz, rfl⟩)
    · have h0 := (rightWeight_mem_Icc (S := S) hm hψ_Icc x).1
      have h1 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
      linarith
    · by_cases hkm : k = m
      · rw [hkm, div_self hm_pos.ne', sub_self, zero_mul]
        have h0 := (rightWeight_mem_Icc (S := S) hm hψ_Icc x).1
        have h1 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
        linarith
      · have hk1 : k + 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk hkm)
        have hsinv : s⁻¹ ∈ S := by rw [← hS_sym]; exact Set.inv_mem_inv.mpr hs
        have hz' : z * s⁻¹ ∈ setPow S (k + 1) := by
          rw [setPow_succ]
          exact Set.mul_mem_mul hz hsinv
        have harg : x * s * z⁻¹ = x * (z * s⁻¹)⁻¹ := by group
        have hcoeff : 1 - (k : ℝ) / (m : ℝ) = (1 - ((k + 1 : ℕ) : ℝ) / (m : ℝ)) + 1 / (m : ℝ) := by
          push_cast
          field_simp [hm_pos.ne']
          ring
        have hle_x : (1 - ((k + 1 : ℕ) : ℝ) / (m : ℝ)) * ψ (x * (z * s⁻¹)⁻¹) ≤
            rightWeight S m ψ x :=
          le_csSup (rightWeight_bddAbove hm hψ_Icc x) (Or.inr ⟨k + 1, hk1, z * s⁻¹, hz', rfl⟩)
        rw [harg, hcoeff, add_mul]
        have htail : 1 / (m : ℝ) * ψ (x * (z * s⁻¹)⁻¹) ≤ 1 / (m : ℝ) := by
          simpa using mul_le_mul_of_nonneg_left (hψ_Icc _).2 (show (0 : ℝ) ≤ 1 / (m : ℝ) by
            positivity)
        linarith
  have hhinv : h⁻¹ ∈ S := by rw [← hS_sym]; exact Set.inv_mem_inv.mpr hh
  have h1 := hstep g h⁻¹ hhinv
  have h2 := hstep (g * h⁻¹) h hh
  rw [inv_mul_cancel_right] at h2
  rw [abs_le]
  constructor <;> linarith

end SmallPowAndRightWeight

section EscapeLimitSubgroup

/-- **Sub-Theorem A (Escape-limit subgroup theorem)**: given a decreasing compact neighborhood
basis `V n` of `1` in a second-countable locally compact Hausdorff group `G`, a compact
neighborhood `U` of `1`, and a strictly increasing index sequence `idx` along which
`Subgroup.closure (smallPowSet (V (idx j)))` escapes `U`, the minimal escaping powers
`setPow (smallPowSet (V (idx j))) (a j)` admit a subsequence converging in the Kuratowski sense
to a compact subgroup `K ⊆ U` touching `U \ interior U`. -/
theorem exists_subseq_compact_subgroup_escape_limit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {V : ℕ → Set G} (hV_anti : Antitone V)
    (hV_basis : (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True) V)
    (hV_comp : ∀ n, IsCompact (V n))
    {U : Set G} (hU_comp : IsCompact U) (hU_nhds : U ∈ 𝓝 (1 : G))
    {idx : ℕ → ℕ} (hidx_mono : StrictMono idx)
    (hesc : ∀ j, ¬ (Subgroup.closure (smallPowSet (V (idx j))) : Set G) ⊆ U) :
    ∃ (a : ℕ → ℕ),
      (∀ j, 1 ≤ a j ∧ ¬ setPow (smallPowSet (V (idx j))) (a j) ⊆ U ∧
        ∀ k < a j, setPow (smallPowSet (V (idx j))) k ⊆ U) ∧
      ∃ (φ : ℕ → ℕ) (K : Subgroup G),
        StrictMono φ ∧ CompactSpace K ∧ (K : Set G) ⊆ U ∧
        (∃ y ∈ K, y ∉ interior U) ∧
        (∀ x ∈ K, ∃ seq : ℕ → G,
          (∀ l, seq l ∈ setPow (smallPowSet (V (idx (φ l)))) (a (φ l))) ∧
          Tendsto seq atTop (𝓝 x)) ∧
        (∀ O : Set G, IsOpen O → (K : Set G) ⊆ O →
          ∀ᶠ l in atTop, setPow (smallPowSet (V (idx (φ l)))) (a (φ l)) ⊆ O) := by
  classical
  have h1V : ∀ n, (1 : G) ∈ V n := fun n ↦ mem_of_mem_nhds (hV_basis.mem_of_mem trivial)
  have h1U : (1 : G) ∈ U := mem_of_mem_nhds hU_nhds
  let F : ℕ → Set G := fun n ↦ smallPowSet (V n)
  have h1F : ∀ n, (1 : G) ∈ F n := fun n ↦ one_mem_smallPowSet (h1V n)
  have hF_sym : ∀ n, (F n)⁻¹ = F n := fun _ ↦ smallPowSet_inv
  have hF_sub : ∀ n, F n ⊆ V n := fun _ ↦ smallPowSet_subset
  have hex_k : ∀ j, ∃ k : ℕ, ¬ setPow (F (idx j)) k ⊆ U := fun j ↦ by
    by_contra hall
    push Not at hall
    apply hesc j
    exact (subgroupClosure_subset_iUnion_setPow (hF_sym _)).trans
      (Set.iUnion_subset hall)
  let a : ℕ → ℕ := fun j ↦ Nat.find (hex_k j)
  have ha_not : ∀ j, ¬ setPow (F (idx j)) (a j) ⊆ U := fun j ↦ Nat.find_spec (hex_k j)
  have ha_min : ∀ j, ∀ k < a j, setPow (F (idx j)) k ⊆ U := fun j k hk ↦
    not_not.mp (Nat.find_min (hex_k j) hk)
  have ha_ge1 : ∀ j, 1 ≤ a j := fun j ↦ by
    by_contra h0
    have ha0 : a j = 0 := by omega
    apply ha_not j
    rw [ha0, setPow_zero]
    exact Set.singleton_subset_iff.mpr h1U
  -- Find `N₀` such that `V (idx j) ⊆ U` (hence `a j ≥ 2` and `E j ⊆ U * V 0`) for all `j ≥ N₀`.
  obtain ⟨N₀, -, hN₀_sub⟩ := hV_basis.mem_iff.mp hU_nhds
  have ha_ge2 : ∀ j ≥ N₀, 2 ≤ a j := fun j hj ↦ by
    by_contra hlt
    have ha1 : a j = 1 := by have := ha_ge1 j; omega
    apply ha_not j
    rw [ha1, setPow_one]
    exact (hF_sub _).trans ((hV_anti (hj.trans (hidx_mono.id_le j))).trans hN₀_sub)
  let E : ℕ → Set G := fun j ↦ setPow (F (idx j)) (a j)
  have hE_sym : ∀ j, (E j)⁻¹ = E j := fun j ↦ by
    ext x
    simp only [Set.mem_inv]
    exact ⟨fun hx ↦ by simpa using inv_mem_setPow (hF_sym _) hx,
      fun hx ↦ inv_mem_setPow (hF_sym _) hx⟩
  have hE_sub_UV : ∀ j ≥ N₀, E j ⊆ U * V (idx j) := fun j hj ↦ by
    have hge2 := ha_ge2 j hj
    have heq : a j = (a j - 1) + 1 := by omega
    change setPow (F (idx j)) (a j) ⊆ U * V (idx j)
    rw [heq, setPow_succ]
    exact Set.mul_subset_mul (ha_min j (a j - 1) (by omega)) (hF_sub _)
  let C : Set G := U * V 0
  have hC_comp : IsCompact C := hU_comp.mul (hV_comp 0)
  -- Apply Kuratowski extraction to the shifted sequence `j ↦ E (j + N₀)`.
  obtain ⟨φ₀, Kset, hφ₀_mono, hK_comp, hKC, hK_approx₀, hK_open₀, hK_cluster₀⟩ :=
    exists_subseq_kuratowski_limit hC_comp
      (E := fun j ↦ E (j + N₀))
      (fun j ↦ (hE_sub_UV (j + N₀) (Nat.le_add_left N₀ j)).trans
        (Set.mul_subset_mul_left (hV_anti (Nat.zero_le _))))
      (fun j ↦ ⟨1, one_mem_setPow (h1F _) _⟩)
  let φ : ℕ → ℕ := fun l ↦ φ₀ l + N₀
  have hφ_mono : StrictMono φ := fun _ _ h ↦ Nat.add_lt_add_right (hφ₀_mono h) N₀
  have hφ_ge : ∀ l, N₀ ≤ φ l := fun l ↦ Nat.le_add_left N₀ (φ₀ l)
  -- Basic properties of `Kset`: `1 ∈ Kset`, `Kset⁻¹ = Kset`, `Kset ⊆ U`, `Kset \ interior U ≠ ∅`.
  have h1K : (1 : G) ∈ Kset :=
    hK_cluster₀ 1 ⟨fun _ ↦ 1, id, fun _ ↦ one_mem_setPow (h1F _) _, strictMono_id,
      tendsto_const_nhds⟩
  have hK_inv : ∀ x ∈ Kset, x⁻¹ ∈ Kset := fun x hx ↦ by
    obtain ⟨seq, hseq, htend⟩ := hK_approx₀ x hx
    refine hK_cluster₀ x⁻¹ ⟨fun l ↦ (seq l)⁻¹, id, fun l ↦ ?_, strictMono_id, htend.inv⟩
    exact inv_mem_setPow (hF_sym _) (hseq l)
  have hK_sub_U : Kset ⊆ U := fun x hx ↦ by
    obtain ⟨seq, hseq, htend⟩ := hK_approx₀ x hx
    have hdecomp : ∀ l, ∃ u ∈ U, ∃ v ∈ V (idx (φ l)), seq l = u * v := fun l ↦ by
      rcases Set.mem_mul.mp (hE_sub_UV (φ l) (hφ_ge l) (hseq l)) with ⟨u, hu, v, hv, heq⟩
      exact ⟨u, hu, v, hv, heq.symm⟩
    choose u hu v hv hseq_eq using hdecomp
    have hv_tend : Tendsto v atTop (𝓝 (1 : G)) := by
      rw [hV_basis.tendsto_right_iff]
      intro m _
      refine Filter.eventually_atTop.mpr ⟨m, fun l hl ↦ ?_⟩
      exact hV_anti (hl.trans ((hφ_mono.id_le l).trans (hidx_mono.id_le (φ l)))) (hv l)
    have hu_tend : Tendsto u atTop (𝓝 x) := by
      have heq : u = fun l ↦ seq l * (v l)⁻¹ := by
        funext l
        rw [hseq_eq l, mul_inv_cancel_right]
      rw [heq]
      simpa using htend.mul hv_tend.inv
    exact hU_comp.isClosed.mem_of_tendsto hu_tend (Filter.Eventually.of_forall hu)
  have hK_bdry : ∃ y ∈ Kset, y ∉ interior U := by
    have hpick : ∀ l, ∃ y ∈ E (φ l), y ∉ U := fun l ↦ Set.not_subset.mp (ha_not (φ l))
    choose y hyE hyU using hpick
    have hC_diff : IsCompact (C \ interior U) := hC_comp.diff isOpen_interior
    obtain ⟨y₀, hy₀, ψ, hψ_mono, hy_tend⟩ := hC_diff.tendsto_subseq fun l ↦
      ⟨(hE_sub_UV (φ l) (hφ_ge l) (hyE l)) |>
        (Set.mul_subset_mul_left (hV_anti (Nat.zero_le _))),
        fun hint ↦ hyU l (interior_subset hint)⟩
    exact ⟨y₀, hK_cluster₀ y₀ ⟨y, ψ, hyE, hψ_mono, hy_tend⟩, hy₀.2⟩
  -- Key step: `Kset` is closed under multiplication using one-sided Gleason smoothing.
  have hK_mul : ∀ x ∈ Kset, ∀ y ∈ Kset, x * y ∈ Kset := by
    intro x hx y hy
    -- Equip `G` with Borel σ-algebra and left Haar measure `μ`.
    let _ : MeasurableSpace G := borel G
    have _ : BorelSpace G := ⟨rfl⟩
    let μ : Measure G := Measure.haar
    -- Show `x * y ∈ Kset * (W * W * W)` for every compact symmetric neighborhood `W` of `1`.
    have happrox_mul : ∀ W : Set G, IsCompact W → W ∈ 𝓝 (1 : G) → W⁻¹ = W →
        x * y ∈ Kset * (W * W * W) := by
      intro W hW_comp hW_nhds hW_sym
      obtain ⟨ψ, hψ1, hψIcc, hψsym, hψ_comp, hψ_tsupp, hψ_pos⟩ :=
        exists_symm_bump_nhds_one μ hW_nhds
      let Iψ : ℝ := ∫ g, ψ g ∂μ
      have hIψ_pos : 0 < Iψ := hψ_pos
      let M_big : ℝ := (μ (W * U * V 0)).toReal
      have hWUV_comp : IsCompact (W * U * V 0) := (hW_comp.mul hU_comp).mul (hV_comp 0)
      have hWU_comp : IsCompact (W * U) := hW_comp.mul hU_comp
      have hWU_lt_top : μ (W * U) < ⊤ := hWU_comp.measure_lt_top
      have hWUV_lt_top : μ (W * U * V 0) < ⊤ := hWUV_comp.measure_lt_top
      have hWU_pos : 0 < (μ (W * U)).toReal := by
        have hWU_nhds : W * U ∈ 𝓝 (1 : G) :=
          Filter.mem_of_superset hW_nhds fun w hw ↦ by
            simpa using Set.mul_mem_mul hw h1U
        obtain ⟨O, hOWU, hO_open, h1O⟩ := mem_nhds_iff.mp hWU_nhds
        have hO_pos : 0 < μ O := hO_open.measure_pos μ ⟨1, h1O⟩
        have hpos_enn : 0 < μ (W * U) := lt_of_lt_of_le hO_pos (measure_mono hOWU)
        exact ENNReal.toReal_pos hpos_enn.ne' hWU_lt_top.ne
      have hψsq_pos : 0 < ∫ g, ψ g * ψ g ∂μ :=
        (ψ.continuous.mul ψ.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
          hψ_comp.mul_left (fun g ↦ mul_nonneg (hψIcc g).1 (hψIcc g).1) (x := (1 : G))
          (by simp [hψ1])
      let c₀ : ℝ := (∫ g, ψ g * ψ g ∂μ) / (μ (W * U)).toReal
      have hc₀_pos : 0 < c₀ := div_pos hψsq_pos hWU_pos
      let Cconst : ℝ := M_big / Iψ
      have hCconst_nn : 0 ≤ Cconst := div_nonneg ENNReal.toReal_nonneg hIψ_pos.le
      -- For each `l`, build the normalized one-sided right Gleason weight `u l`.
      let m : ℕ → ℕ := fun l ↦ a (φ l) - 1
      have hm_ge1 : ∀ l, 1 ≤ m l := fun l ↦ by
        have h2 := ha_ge2 (φ l) (hφ_ge l)
        dsimp only [m]
        omega
      have ha_eq : ∀ l, a (φ l) = m l + 1 := fun l ↦ by
        have h2 := ha_ge2 (φ l) (hφ_ge l)
        dsimp only [m]
        omega
      let f : ℕ → G → ℝ := fun l ↦ rightWeight (F (idx (φ l))) (m l) ψ
      have hf_cont : ∀ l, Continuous (f l) := fun l ↦
        continuous_rightWeight (hm_ge1 l) ψ.continuous hψ_comp hψIcc
      have hf_Icc : ∀ l g, f l g ∈ Icc (0 : ℝ) 1 := fun l g ↦
        rightWeight_mem_Icc (hm_ge1 l) hψIcc g
      have hf_supp_E : ∀ l, Function.support (f l) ⊆ W * setPow (F (idx (φ l))) (m l) :=
        fun l ↦ support_rightWeight_subset (h1F _) (hm_ge1 l) hψIcc
          (subset_closure.trans hψ_tsupp)
      have hf_supp_WU : ∀ l, Function.support (f l) ⊆ W * U := fun l ↦
        (hf_supp_E l).trans (Set.mul_subset_mul_left (ha_min (φ l) (m l) (by
          have := ha_eq l; omega)))
      have hf_comp : ∀ l, HasCompactSupport (f l) := fun l ↦
        HasCompactSupport.of_support_subset_isCompact hWU_comp (hf_supp_WU l)
      have hf_int : ∀ l, Integrable (f l) μ := fun l ↦
        (hf_cont l).integrable_of_hasCompactSupport (hf_comp l)
      let I : ℕ → ℝ := fun l ↦ ∫ g, f l g ∂μ
      have hI_ge : ∀ l, Iψ ≤ I l := fun l ↦
        integral_mono (ψ.continuous.integrable_of_hasCompactSupport hψ_comp) (hf_int l)
          (fun g ↦ le_rightWeight (hm_ge1 l) hψIcc g)
      have hI_pos : ∀ l, 0 < I l := fun l ↦ lt_of_lt_of_le hIψ_pos (hI_ge l)
      have hI_le : ∀ l, I l ≤ (μ (W * U)).toReal := fun l ↦ by
        have hind_int : Integrable ((W * U).indicator (1 : G → ℝ)) μ := by
          rw [integrable_indicator_iff hWU_comp.isClosed.measurableSet]
          exact integrableOn_const (hs := hWU_lt_top.ne)
        have hpw : ∀ g : G, f l g ≤ (W * U).indicator (1 : G → ℝ) g := fun g ↦ by
          by_cases hg : g ∈ W * U
          · rw [Set.indicator_of_mem hg]
            exact (hf_Icc l g).2
          · rw [Set.indicator_of_notMem hg]
            have hf0 : f l g = 0 := by
              by_contra hne
              exact hg (hf_supp_WU l hne)
            rw [hf0]
        calc I l = ∫ g, f l g ∂μ := rfl
          _ ≤ ∫ g, (W * U).indicator (1 : G → ℝ) g ∂μ :=
              integral_mono (hf_int l) hind_int hpw
          _ = (μ (W * U)).toReal := by
              rw [integral_indicator_one hWU_comp.isClosed.measurableSet]
              rfl
      -- Normalized density `u l = f l / I l`.
      let u : ℕ → G → ℝ := fun l g ↦ f l g / I l
      have hu_cont : ∀ l, Continuous (u l) := fun l ↦ (hf_cont l).div_const (I l)
      have hu_comp : ∀ l, HasCompactSupport (u l) := fun l ↦
        HasCompactSupport.of_support_subset_isCompact hWU_comp fun g hg ↦
          hf_supp_WU l fun h0 ↦ hg (by simp [u, h0])
      have hu_nn : ∀ l g, 0 ≤ u l g := fun l g ↦ div_nonneg (hf_Icc l g).1 (hI_pos l).le
      have hu_int_abs : ∀ l, ∫ g, |u l g| ∂μ = 1 := fun l ↦ by
        have heq : (fun g ↦ |u l g|) = fun g ↦ f l g / I l := by
          funext g
          exact abs_of_nonneg (hu_nn l g)
        rw [heq, integral_div, div_self (hI_pos l).ne']
      -- Lower bound `c₀ ≤ convLeft μ (u l) ψ 1`.
      have hconv_lower : ∀ l, c₀ ≤ convLeft μ (u l) ψ 1 := fun l ↦ by
        rw [convLeft_apply]
        have hrew : (∫ g, u l g * ψ (g⁻¹ * 1) ∂μ) = (∫ g, f l g * ψ g ∂μ) / I l := by
          simp_rw [u, mul_one, hψsym, div_mul_eq_mul_div, integral_div]
        rw [hrew]
        have hnum : ∫ g, ψ g * ψ g ∂μ ≤ ∫ g, f l g * ψ g ∂μ := by
          refine integral_mono
            ((ψ.continuous.mul ψ.continuous).integrable_of_hasCompactSupport hψ_comp.mul_left)
            (((hf_cont l).mul ψ.continuous).integrable_of_hasCompactSupport (hf_comp l).mul_right)
            (fun g ↦ mul_le_mul_of_nonneg_right (le_rightWeight (hm_ge1 l) hψIcc g)
              (hψIcc g).1)
        have h1 : (∫ g, ψ g * ψ g ∂μ) / (μ (W * U)).toReal ≤
            (∫ g, ψ g * ψ g ∂μ) / I l :=
          div_le_div_of_nonneg_left hψsq_pos.le (hI_pos l) (hI_le l)
        have h2 : (∫ g, ψ g * ψ g ∂μ) / I l ≤ (∫ g, f l g * ψ g ∂μ) / I l :=
          div_le_div_of_nonneg_right hnum (hI_pos l).le
        exact h1.trans h2
      -- L¹ bound on `modRightTrans h (u l) - u l` for `h ∈ F (idx (φ l))`.
      have hmod_L1 : ∀ l, ∀ h ∈ F (idx (φ l)),
          ∫ g, |modRightTrans h (u l) g - u l g| ∂μ ≤ Cconst / (m l : ℝ) := by
        intro l h hh
        have hmod1 : Measure.modularCharacter h = 1 :=
          modularCharacter_eq_one_of_mem_smallPowSet (hV_comp 0) (h1V 0)
            (smallPowSet_mono (hV_anti (Nat.zero_le _)) hh)
        have hpw : ∀ g : G, |modRightTrans h (u l) g - u l g| ≤
            (1 / ((m l : ℝ) * Iψ)) * (W * U * V 0).indicator (1 : G → ℝ) g := fun g ↦ by
          rw [modRightTrans_apply, hmod1, NNReal.coe_one, one_mul]
          by_cases hg : g ∈ W * U * V 0
          · rw [Set.indicator_of_mem hg, Pi.one_apply, mul_one]
            have hsub : u l (g * h⁻¹) - u l g = (f l (g * h⁻¹) - f l g) / I l := by
              simp [u, sub_div]
            rw [hsub, abs_div, abs_of_pos (hI_pos l)]
            have hlip := abs_rightWeight_mul_inv_sub_le (hF_sym _) (hm_ge1 l) hψIcc hh g
            have hm_pos : (0 : ℝ) < (m l : ℝ) := by
              exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hm_ge1 l))
            calc |f l (g * h⁻¹) - f l g| / I l
                ≤ (1 / (m l : ℝ)) / I l := div_le_div_of_nonneg_right hlip (hI_pos l).le
              _ ≤ (1 / (m l : ℝ)) / Iψ :=
                  div_le_div_of_nonneg_left (by positivity) hIψ_pos (hI_ge l)
              _ = 1 / ((m l : ℝ) * Iψ) := by rw [div_div]
          · rw [Set.indicator_of_notMem hg, mul_zero]
            have h1 : f l g = 0 := by
              by_contra hne
              have hgWU : g ∈ W * U := hf_supp_WU l hne
              exact hg (by simpa using Set.mul_mem_mul hgWU (h1V 0))
            have h2 : f l (g * h⁻¹) = 0 := by
              by_contra hne
              have hgWU : g * h⁻¹ ∈ W * U := hf_supp_WU l hne
              have hhV0 : h ∈ V 0 := hV_anti (Nat.zero_le _) (hF_sub _ hh)
              have hdecomp : g = (g * h⁻¹) * h := by group
              rw [hdecomp] at hg
              exact hg (Set.mul_mem_mul hgWU hhV0)
            simp [u, h1, h2]
        have hind_int : Integrable (fun g : G ↦
            (1 / ((m l : ℝ) * Iψ)) * (W * U * V 0).indicator (1 : G → ℝ) g) μ := by
          refine Integrable.const_mul ?_ _
          rw [integrable_indicator_iff hWUV_comp.isClosed.measurableSet]
          exact integrableOn_const (hs := hWUV_lt_top.ne)
        have hdu_cont : Continuous (fun g ↦ |modRightTrans h (u l) g - u l g|) :=
          ((continuous_const.mul ((hu_cont l).comp (continuous_id.mul continuous_const))).sub
            (hu_cont l)).abs
        have hdu_comp : HasCompactSupport (fun g ↦ |modRightTrans h (u l) g - u l g|) :=
          ((HasCompactSupport.mul_left ((hu_comp l).comp_homeomorph (Homeomorph.mulRight h⁻¹))).sub
            (hu_comp l)).abs
        calc ∫ g, |modRightTrans h (u l) g - u l g| ∂μ
            ≤ ∫ g, (1 / ((m l : ℝ) * Iψ)) *
                (W * U * V 0).indicator (1 : G → ℝ) g ∂μ :=
              integral_mono (hdu_cont.integrable_of_hasCompactSupport hdu_comp) hind_int hpw
          _ = (1 / ((m l : ℝ) * Iψ)) *
                ∫ g, (W * U * V 0).indicator (1 : G → ℝ) g ∂μ :=
              integral_const_mul _ _
          _ = (1 / ((m l : ℝ) * Iψ)) * M_big := by
              rw [integral_indicator_one hWUV_comp.isClosed.measurableSet]
              rfl
          _ = Cconst / (m l : ℝ) := by
              dsimp only [Cconst]
              ring
      -- Word-telescoping estimate for continuous compactly supported test functions `φf`.
      have hword_est : ∀ (φf : G → ℝ), Continuous φf → HasCompactSupport φf →
          ∀ ε > 0, ∀ᶠ l in atTop, ∀ w ∈ E (φ l),
            |convLeft μ (u l) (leftTrans w φf) 1 - convLeft μ (u l) φf 1| ≤
              2 * Cconst * ε := by
        intro φf hφf_cont hφf_comp ε hε
        obtain ⟨Mφ, hMφ_nhds, hMφ_left, _⟩ :=
          exists_nhds_one_abs_sub_le_of_hasCompactSupport hφf_cont hφf_comp hε
        obtain ⟨Wφ, hWφ_nhds, hWφ_conj⟩ :=
          exists_nhds_one_conj_subset_of_isCompact hU_comp hMφ_nhds
        obtain ⟨Nφ, -, hNφ_sub⟩ := hV_basis.mem_iff.mp hWφ_nhds
        refine Filter.eventually_atTop.mpr ⟨Nφ, fun l hl ↦ ?_⟩
        have hFl_sub : F (idx (φ l)) ⊆ Wφ :=
          (hF_sub _).trans
            ((hV_anti (hl.trans ((hφ_mono.id_le l).trans (hidx_mono.id_le (φ l))))).trans hNφ_sub)
        -- Single step bound for `h ∈ F (idx (φ l))` and `q ∈ U`.
        have hstep_single : ∀ h ∈ F (idx (φ l)), ∀ q ∈ U,
            |convLeft μ (u l) (leftTrans (h * q) φf) 1 -
              convLeft μ (u l) (leftTrans q φf) 1| ≤ (Cconst / (m l : ℝ)) * ε := by
          intro h hh q hq
          let χ : G → ℝ := leftTrans q φf
          have hχ_cont : Continuous χ :=
            hφf_cont.comp (continuous_const.mul continuous_id)
          have hχ_bound : ∀ j : ℕ, ∀ z : G, |χ ((h ^ j)⁻¹ * z) - χ z| ≤ ε := fun j z ↦ by
            have hpow_mem : (h ^ j)⁻¹ ∈ Wφ := by
              have hz : h ^ (-(j : ℤ)) ∈ F (idx (φ l)) := zpow_mem_smallPowSet hh (-(j : ℤ))
              rw [zpow_neg, zpow_natCast] at hz
              exact hFl_sub hz
            have hconj : q⁻¹ * (h ^ j)⁻¹ * q ∈ Mφ := hWφ_conj q hq _ hpow_mem
            have hrew : q⁻¹ * ((h ^ j)⁻¹ * z) = (q⁻¹ * (h ^ j)⁻¹ * q) * (q⁻¹ * z) := by group
            change |φf (q⁻¹ * ((h ^ j)⁻¹ * z)) - φf (q⁻¹ * z)| ≤ ε
            rw [hrew]
            exact (hMφ_left (q⁻¹ * z) _ hconj).le
          have hconv_eq : convLeft μ (u l) (fun z ↦ leftTrans h χ z - χ z) 1 =
              convLeft μ (u l) (leftTrans (h * q) φf) 1 -
              convLeft μ (u l) (leftTrans q φf) 1 := by
            have hcomp : leftTrans h χ = leftTrans (h * q) φf := by
              funext z
              simp [χ, leftTrans_apply, mul_inv_rev, mul_assoc]
            rw [hcomp]
            refine convLeft_sub μ ?_ ?_
            · exact ((hu_cont l).mul ((hφf_cont.comp (continuous_const.mul continuous_id)).comp
                (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
                (hu_comp l).mul_right
            · exact ((hu_cont l).mul (hχ_cont.comp
                (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
                (hu_comp l).mul_right
          -- Apply `abs_convLeft_leftTrans_sub_le` for all `k ≥ 1` and let `k → ∞`.
          have hall_k : ∀ k : ℕ, 0 < k →
              |convLeft μ (u l) (leftTrans (h * q) φf) 1 -
                convLeft μ (u l) (leftTrans q φf) 1| ≤
                (1 / (k : ℝ)) * ε + (Cconst / (m l : ℝ)) * ε := fun k hk ↦ by
            have htele := abs_convLeft_leftTrans_sub_le μ (hu_cont l) (hu_comp l) hχ_cont h hk
              (M_k := ε) (M_max := ε) (hχ_bound k) (fun j _ ↦ hχ_bound j) 1
            rw [hconv_eq, hu_int_abs l, mul_one] at htele
            have hmod := hmod_L1 l h hh
            nlinarith
          by_contra hgt
          push Not at hgt
          set δ : ℝ := |convLeft μ (u l) (leftTrans (h * q) φf) 1 -
            convLeft μ (u l) (leftTrans q φf) 1| - (Cconst / (m l : ℝ)) * ε
          have hδ_pos : 0 < δ := sub_pos.mpr hgt
          obtain ⟨k, hk⟩ := exists_nat_gt (ε / δ)
          have hk_pos : 0 < k + 1 := Nat.succ_pos k
          have hle_k := hall_k (k + 1) hk_pos
          have hk_real : (0 : ℝ) < (k + 1 : ℕ) := by positivity
          have hlt_δ : (1 / ((k + 1 : ℕ) : ℝ)) * ε < δ := by
            rw [one_div, inv_mul_eq_div, div_lt_iff₀ hk_real]
            have h1 : ε < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
            have h2 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
            nlinarith
          linarith
        -- Induction on word length `r ≤ m l + 1`.
        have hind : ∀ r : ℕ, r ≤ m l + 1 → ∀ w ∈ setPow (F (idx (φ l))) r,
            |convLeft μ (u l) (leftTrans w φf) 1 - convLeft μ (u l) φf 1| ≤
              (r : ℝ) * ((Cconst / (m l : ℝ)) * ε) := by
          intro r
          induction r with
          | zero =>
              intro _ w hw
              simp only [setPow_zero, mem_singleton_iff] at hw
              subst hw
              have h1 : leftTrans (1 : G) φf = φf := by funext z; simp [leftTrans_apply]
              rw [h1, sub_self, abs_zero]
              simp
          | succ r ih =>
              intro hr w hw
              rw [show r + 1 = 1 + r by omega, setPow_add, setPow_one] at hw
              rcases Set.mem_mul.mp hw with ⟨h, hh, q, hq, rfl⟩
              have hq_U : q ∈ U :=
                ha_min (φ l) r (by have := ha_eq l; omega) hq
              have h1 := hstep_single h hh q hq_U
              have h2 := ih (Nat.le_of_succ_le hr) q hq
              have htri : |convLeft μ (u l) (leftTrans (h * q) φf) 1 - convLeft μ (u l) φf 1| ≤
                  |convLeft μ (u l) (leftTrans (h * q) φf) 1 -
                    convLeft μ (u l) (leftTrans q φf) 1| +
                  |convLeft μ (u l) (leftTrans q φf) 1 - convLeft μ (u l) φf 1| :=
                abs_sub_le _ _ _
              push_cast
              linarith
        intro w hw
        have hw' : w ∈ setPow (F (idx (φ l))) (m l + 1) := by rwa [← ha_eq l]
        have hbound := hind (m l + 1) le_rfl w hw'
        have hm_ge1_r : (1 : ℝ) ≤ (m l : ℝ) := by exact_mod_cast hm_ge1 l
        have hm_pos : (0 : ℝ) < (m l : ℝ) := lt_of_lt_of_le zero_lt_one hm_ge1_r
        have hratio : ((m l + 1 : ℕ) : ℝ) / (m l : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hm_pos]
          push_cast
          linarith
        calc |convLeft μ (u l) (leftTrans w φf) 1 - convLeft μ (u l) φf 1|
            ≤ ((m l + 1 : ℕ) : ℝ) * ((Cconst / (m l : ℝ)) * ε) := hbound
          _ = (((m l + 1 : ℕ) : ℝ) / (m l : ℝ)) * (Cconst * ε) := by ring
          _ ≤ 2 * (Cconst * ε) :=
              mul_le_mul_of_nonneg_right hratio (mul_nonneg hCconst_nn hε.le)
          _ = 2 * Cconst * ε := by ring
      -- Continuity under shifting `leftTrans` along a convergent sequence `gseq l → g`.
      have hshift_small : ∀ (φf : G → ℝ), Continuous φf → HasCompactSupport φf →
          ∀ (g : G) (gseq : ℕ → G), Tendsto gseq atTop (𝓝 g) → ∀ δ > 0,
            ∀ᶠ l in atTop,
              |convLeft μ (u l) (leftTrans (gseq l) φf) 1 -
                convLeft μ (u l) (leftTrans g φf) 1| ≤ δ := by
        intro φf hφf_cont hφf_comp g gseq hgtend δ hδ
        obtain ⟨Mδ, hMδ_nhds, hMδ_left, _⟩ :=
          exists_nhds_one_abs_sub_le_of_hasCompactSupport hφf_cont hφf_comp hδ
        have hprod : Tendsto (fun l ↦ (gseq l)⁻¹ * g) atTop (𝓝 (1 : G)) := by
          simpa using hgtend.inv.mul (tendsto_const_nhds (x := g))
        filter_upwards [hprod.eventually hMδ_nhds] with l hl
        have hsub : convLeft μ (u l) (fun z ↦ leftTrans (gseq l) φf z - leftTrans g φf z) 1 =
            convLeft μ (u l) (leftTrans (gseq l) φf) 1 -
              convLeft μ (u l) (leftTrans g φf) 1 := by
          refine convLeft_sub μ ?_ ?_
          · exact ((hu_cont l).mul ((hφf_cont.comp (continuous_const.mul continuous_id)).comp
              (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
              (hu_comp l).mul_right
          · exact ((hu_cont l).mul ((hφf_cont.comp (continuous_const.mul continuous_id)).comp
              (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
              (hu_comp l).mul_right
        rw [← hsub]
        have hle := abs_convLeft_le μ
          (φ := fun z ↦ leftTrans (gseq l) φf z - leftTrans g φf z) (M := δ)
          ((hu_cont l).abs.integrable_of_hasCompactSupport (hu_comp l).abs)
          (fun z ↦ by
            simp only [leftTrans_apply]
            have hrew : (gseq l)⁻¹ * z = ((gseq l)⁻¹ * g) * (g⁻¹ * z) := by group
            rw [hrew]
            exact (hMδ_left (g⁻¹ * z) _ hl).le) 1
        rwa [hu_int_abs l, one_mul] at hle
      -- Combine the four bounds along `xseq l → x` and `yseq l → y`!
      obtain ⟨xseq, hxseq_mem, hxseq_tend⟩ := hK_approx₀ x hx
      obtain ⟨yseq, hyseq_mem, hyseq_tend⟩ := hK_approx₀ y hy
      let ε : ℝ := c₀ / (12 * (Cconst + 1))
      have hε_pos : 0 < ε := by positivity
      have h2Cε : 2 * Cconst * ε < c₀ / 6 := by
        dsimp only [ε]
        have hden : 0 < 12 * (Cconst + 1) := by positivity
        rw [mul_div_assoc', div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 6)]
        nlinarith
      have h1_ev := hword_est ψ ψ.continuous hψ_comp ε hε_pos
      have h2_ev := hshift_small ψ ψ.continuous hψ_comp y yseq hyseq_tend (c₀ / 6) (by positivity)
      let ψy : G → ℝ := leftTrans y ψ
      have hψy_cont : Continuous ψy := ψ.continuous.comp (continuous_const.mul continuous_id)
      have hψy_comp : HasCompactSupport ψy :=
        hψ_comp.comp_homeomorph (Homeomorph.mulLeft y⁻¹)
      have h3_ev := hword_est ψy hψy_cont hψy_comp ε hε_pos
      have h4_ev := hshift_small ψ ψ.continuous hψ_comp (x * y) (fun l ↦ xseq l * y)
        (hxseq_tend.mul tendsto_const_nhds) (c₀ / 6) (by positivity)
      have hKW_open : IsOpen (Kset * interior W) := by
        have heq : Kset * interior W = ⋃ k ∈ Kset, (fun w ↦ k * w) '' interior W := by
          ext z
          simp only [Set.mem_mul, Set.mem_iUnion, Set.mem_image]
          constructor
          · rintro ⟨k, hk, w, hw, rfl⟩; exact ⟨k, hk, w, hw, rfl⟩
          · rintro ⟨k, hk, w, hw, rfl⟩; exact ⟨k, hk, w, hw, rfl⟩
        rw [heq]
        exact isOpen_biUnion fun k _ ↦ (Homeomorph.mulLeft k).isOpenMap _ isOpen_interior
      have hKW_sub : Kset ⊆ Kset * interior W := fun k hk ↦ by
        simpa using Set.mul_mem_mul hk (mem_interior_iff_mem_nhds.mpr hW_nhds)
      have h5_ev := hK_open₀ (Kset * interior W) hKW_open hKW_sub
      obtain ⟨l, h1l, h2l, h3l, h4l, h5l⟩ :=
        (h1_ev.and (h2_ev.and (h3_ev.and (h4_ev.and h5_ev)))).exists
      have hstep1 : |convLeft μ (u l) (leftTrans (yseq l) ψ) 1 - convLeft μ (u l) ψ 1| < c₀ / 6 :=
        lt_of_le_of_lt (h1l (yseq l) (hyseq_mem l)) h2Cε
      have hstep3 : |convLeft μ (u l) (leftTrans (xseq l * y) ψ) 1 -
          convLeft μ (u l) (leftTrans y ψ) 1| < c₀ / 6 := by
        have hcomp : leftTrans (xseq l) ψy = leftTrans (xseq l * y) ψ := by
          funext z; simp [ψy, leftTrans_apply, mul_inv_rev, mul_assoc]
        have h := h3l (xseq l) (hxseq_mem l)
        rw [hcomp] at h
        exact lt_of_le_of_lt h h2Cε
      have hpos_conv : 0 < convLeft μ (u l) (leftTrans (x * y) ψ) 1 := by
        have hlow := hconv_lower l
        have hdiff : |convLeft μ (u l) (leftTrans (x * y) ψ) 1 - convLeft μ (u l) ψ 1| <
            4 * (c₀ / 6) := by
          have t1 := abs_sub_le (convLeft μ (u l) (leftTrans (x * y) ψ) 1)
            (convLeft μ (u l) (leftTrans (xseq l * y) ψ) 1) (convLeft μ (u l) ψ 1)
          have t2 := abs_sub_le (convLeft μ (u l) (leftTrans (xseq l * y) ψ) 1)
            (convLeft μ (u l) (leftTrans y ψ) 1) (convLeft μ (u l) ψ 1)
          have t3 := abs_sub_le (convLeft μ (u l) (leftTrans y ψ) 1)
            (convLeft μ (u l) (leftTrans (yseq l) ψ) 1) (convLeft μ (u l) ψ 1)
          rw [abs_sub_comm] at h2l h4l
          linarith
        linarith [(abs_lt.mp hdiff).1]
      -- Extract `g` where `u l g * ψ ((x * y)⁻¹ * g⁻¹) > 0`.
      have hex_g : ∃ g : G, 0 < u l g * ψ ((x * y)⁻¹ * g⁻¹) := by
        by_contra hno
        push Not at hno
        have hle0 : convLeft μ (u l) (leftTrans (x * y) ψ) 1 ≤ 0 := by
          rw [convLeft_apply]
          refine integral_nonpos fun g ↦ ?_
          simpa [leftTrans_apply] using hno g
        linarith
      obtain ⟨g, hg_pos⟩ := hex_g
      have hfg_ne : f l g ≠ 0 := fun h0 ↦ by simp [u, h0] at hg_pos
      have hψg_ne : ψ ((x * y)⁻¹ * g⁻¹) ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hg_pos
        exact lt_irrefl 0 hg_pos
      have hg_mem : g ∈ W * E (φ l) :=
        (hf_supp_E l hfg_ne) |>
          (Set.mul_subset_mul_left (setPow_mono_le (h1F _) (by have := ha_eq l; omega)))
      rcases Set.mem_mul.mp hg_mem with ⟨w₁, hw₁, e, he, rfl⟩
      have he_inv : e⁻¹ ∈ E (φ l) := by rw [← hE_sym (φ l)]; exact Set.inv_mem_inv.mpr he
      have he_KW : e⁻¹ ∈ Kset * W :=
        (Set.mul_subset_mul_left interior_subset) (h5l he_inv)
      rcases Set.mem_mul.mp he_KW with ⟨k, hk, w₀, hw₀, he_eq⟩
      have hw₂ : (x * y)⁻¹ * (w₁ * e)⁻¹ ∈ W := hψ_tsupp (subset_closure hψg_ne)
      have hw₁_inv : w₁⁻¹ ∈ W := by rw [← hW_sym]; exact Set.inv_mem_inv.mpr hw₁
      have hw₂_inv : ((x * y)⁻¹ * (w₁ * e)⁻¹)⁻¹ ∈ W := by
        rw [← hW_sym]; exact Set.inv_mem_inv.mpr hw₂
      have hxy_eq : x * y = k * (w₀ * w₁⁻¹ * ((x * y)⁻¹ * (w₁ * e)⁻¹)⁻¹) := by
        calc x * y = (w₁ * e)⁻¹ * ((x * y)⁻¹ * (w₁ * e)⁻¹)⁻¹ := by group
          _ = (e⁻¹ * w₁⁻¹) * ((x * y)⁻¹ * (w₁ * e)⁻¹)⁻¹ := by rw [mul_inv_rev]
          _ = ((k * w₀) * w₁⁻¹) * ((x * y)⁻¹ * (w₁ * e)⁻¹)⁻¹ := by rw [he_eq]
          _ = k * (w₀ * w₁⁻¹ * ((x * y)⁻¹ * (w₁ * e)⁻¹)⁻¹) := by group
      rw [hxy_eq]
      exact Set.mul_mem_mul hk (Set.mul_mem_mul (Set.mul_mem_mul hw₀ hw₁_inv) hw₂_inv)
    -- Since `Kset` is closed and `W` is arbitrary, `x * y ∈ Kset`.
    by_contra hnot
    have hopen : IsOpen (Ksetᶜ : Set G) := hK_comp.isClosed.isOpen_compl
    have hcont_mul : Continuous (fun g : G ↦ (x * y) * g) := continuous_const.mul continuous_id
    have hpre : (fun g : G ↦ (x * y) * g) ⁻¹' Ksetᶜ ∈ 𝓝 (1 : G) :=
      (hopen.preimage hcont_mul).mem_nhds (by simpa using hnot)
    obtain ⟨W, hW_comp, hW_nhds, hW_sym, hW_pow⟩ :=
      exists_compact_symm_nhds_one_pow_subset hpre 3
    have hmem := happrox_mul W hW_comp hW_nhds hW_sym
    rcases Set.mem_mul.mp hmem with ⟨k, hk, w, hw, heq⟩
    have hw3 : w ∈ setPow W 3 := by
      simpa [setPow_succ, setPow_one, mul_assoc] using hw
    have hw3_inv : w⁻¹ ∈ setPow W 3 := inv_mem_setPow hW_sym hw3
    have hk_not : (x * y) * w⁻¹ ∉ Kset := hW_pow hw3_inv
    have hk_eq : (x * y) * w⁻¹ = k := by rw [← heq, mul_inv_cancel_right]
    exact hk_not (hk_eq ▸ hk)
  let K : Subgroup G :=
    { carrier := Kset
      mul_mem' := fun ha hb ↦ hK_mul _ ha _ hb
      one_mem' := h1K
      inv_mem' := fun ha ↦ hK_inv _ ha }
  refine ⟨a, fun j ↦ ⟨ha_ge1 j, ha_not j, ha_min j⟩, φ, K, hφ_mono,
    isCompact_iff_compactSpace.mp hK_comp, hK_sub_U, hK_bdry, hK_approx₀, hK_open₀⟩

end EscapeLimitSubgroup

end TopologicalGroup
