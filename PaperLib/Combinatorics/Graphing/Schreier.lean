module

public import PaperLib.Combinatorics.Graphing.BalancedOrientation
public import PaperLib.Dynamics.OrbitEquivalence.Profinite
public import PaperLib.SetTheory.Descriptive.BorelDistinguishing
public import Mathlib.GroupTheory.FreeGroup.Basic

import PaperLib.Combinatorics.Graphing.MassTransport
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.MeasureTheory.Group.Action

/-!
# Schreier Decorations and Free-Group Treeings

Schreier decorations, free-group graphing actions, $L^2$-circulation obstructions, and treeing
realizations on bounded-degree Borel graphings, following Lovász (*Flows on measurable spaces*,
GAFA 2021) and Kun–Tóth.

## Main declarations

* `SimpleGraph.Graphing.IsSchreierDecoration`, `SimpleGraph.Graphing.GeneratesByFreeGroup`,
  `SimpleGraph.Graphing.schreierGeneratorCirc`:
  $d$-element Schreier decorations, $F_d$-generated graphings, and canonical generator
  circulations.
* `SimpleGraph.Graphing.IsSchreierDecoration.toLp_linearIndependent`,
  `SimpleGraph.Graphing.IsSchreierDecoration.le_finrank_circulationSubspace`,
  `SimpleGraph.Graphing.not_isSchreierDecoration_of_circulationSubspace_le_span_singleton`,
  `SimpleGraph.Graphing.not_exists_freeGroupAction_of_circulationSubspace_le_span_singleton`:
  orthogonal `d⁻¹`-norm classes in `G.circulationSubspace` and $L^2$-dimension obstruction.
* `SimpleGraph.Graphing.exists_essentiallyFree_freeGroupAction_of_isSchreierDecoration`:
  Kun–Tóth treeing realization by an essentially free pmp `FreeGroup (Fin d)`-action.

## References

* Gábor Kun, László Márton Tóth, *Graphings with few circulations*, arXiv:2512.17071 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace SimpleGraph

namespace Graphing

section WalkAndBijectionHelpers

private lemma ae_forall_pair_of_ne {J : Type*} [MeasurableSpace J] {G : Graphing J} {ι : Type*}
    [Countable ι] {P : ι → ι → J → Prop}
    (hP : ∀ ⦃i j : ι⦄, i ≠ j → ∀ᵐ x ∂G.measure, P i j x) :
    ∀ᵐ x ∂G.measure, ∀ i j : ι, i ≠ j → P i j x := by
  have hp : ∀ q : ι × ι, ∀ᵐ x ∂G.measure, q.1 ≠ q.2 → P q.1 q.2 x := fun ⟨i, j⟩ ↦ by
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ False.elim (h hij)
    · exact (hP hij).mono fun _ hx _ ↦ hx
  exact (ae_all_iff.mpr hp).mono fun x hx i j hij ↦ hx (i, j) hij

private lemma walk_getVert_copy {V : Type*} {H : SimpleGraph V} {u v u' v' : V}
    (p : H.Walk u v) (hu : u = u') (hv : v = v') (k : ℕ) :
    (p.copy hu hv).getVert k = p.getVert k := by subst hu hv; rfl

private lemma exists_getVert_mem_cycleVertexSet_of_nonBacktracking {V : Type*}
    {H : SimpleGraph V} :
    ∀ (n : ℕ) {x : V} (w : H.Walk x x), w.length = n → 1 ≤ w.length →
      (∀ k : ℕ, k + 2 ≤ w.length → w.getVert k ≠ w.getVert (k + 2)) →
      ∃ k : ℕ, k < w.length ∧ ∃ c : H.Walk (w.getVert k) (w.getVert k), c.IsCycle := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x w hlen h1 hnb
    by_cases hnd : w.support.tail.Nodup
    · have h3 : 3 ≤ w.length := by
        by_contra hlt
        rcases (by omega : w.length = 1 ∨ w.length = 2) with h1' | h2'
        · cases w with
          | nil => simp at h1'
          | cons hadj w0 => cases w0 with
            | nil => exact H.loopless.irrefl x hadj
            | cons _ _ => simp at h1'
        · have hv : w.getVert 2 = x := by rw [← h2']; exact w.getVert_length
          exact hnb 0 (by omega) (w.getVert_zero.trans hv.symm)
      have hcyc : w.IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def,
          Walk.support_tail_of_not_nil w (Walk.not_nil_iff_lt_length.mpr (by omega))]
        exact ⟨hnd, h3⟩
      exact ⟨0, h1, w.copy w.getVert_zero.symm w.getVert_zero.symm,
        (Walk.isCycle_copy w w.getVert_zero.symm).mpr hcyc⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at hnd
      push Not at hnd
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hnd
      have htail_len : w.support.tail.length = w.length := by
        rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
      have hget_eq : ∀ {m : ℕ} (hm : m < w.support.tail.length),
          w.support.tail[m]'hm = w.getVert (m + 1) := fun {m} hm ↦ by
        have hm1 : m + 1 < w.support.length := by rw [Walk.length_support, ← htail_len]; omega
        rw [List.getElem_tail, Walk.support_getElem_eq_getVert w hm1]
      rw [hget_eq ha, hget_eq hb] at heq
      let i := a + 1; let j := b + 1
      have hj_le : j ≤ w.length := by omega
      let w' : H.Walk (w.getVert i) (w.getVert i) := ((w.take j).drop i).copy
        (by rw [Walk.take_getVert, Nat.min_eq_right (by omega : i ≤ j)]) heq.symm
      have hw'_len : w'.length = j - i := by
        rw [Walk.length_copy, Walk.drop_length, Walk.take_length, Nat.min_eq_left hj_le]
      have hw'_get : ∀ m ≤ w'.length, w'.getVert m = w.getVert (i + m) := fun m hm ↦ by
        dsimp only [w']
        rw [walk_getVert_copy, Walk.drop_getVert, Walk.take_getVert,
          Nat.min_eq_right (by rw [hw'_len] at hm; omega)]
      obtain ⟨m, hm, c, hc⟩ := ih w'.length (by rw [← hlen, hw'_len]; omega) w' rfl
        (by rw [hw'_len]; omega) fun k hk ↦ by
          rw [hw'_get k (by omega), hw'_get (k + 2) hk]
          simpa only [add_assoc] using hnb (i + k) (by rw [hw'_len] at hk; omega)
      refine ⟨i + m, by rw [hw'_len] at hm; omega, ?_⟩
      exact ⟨c.copy (hw'_get m hm.le) (hw'_get m hm.le), (Walk.isCycle_copy _ _).mpr hc⟩

private lemma measurePreserving_symm_of_perm {J : Type*} [MeasurableSpace J] (μ : Measure J)
    (T : Equiv.Perm J) (hm_symm : Measurable T.symm) (hmp : MeasurePreserving T μ μ) :
    MeasurePreserving T.symm μ μ := by
  refine ⟨hm_symm, Measure.ext fun A hA ↦ ?_⟩
  have hpre : T.symm ⁻¹' A = T '' A := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨T.symm x, hx, T.apply_symm_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, T.symm_apply_apply]⟩
  have hImg : MeasurableSet (T '' A) := hpre ▸ hm_symm hA
  rw [Measure.map_apply hm_symm hA, hpre, ← hmp.measure_preimage hImg.nullMeasurableSet]
  congr 1; ext x; simp

private def prefixWalk {J : Type*} (m : ℕ) (step : Fin m → Equiv.Perm J) (x : J) : ℕ → J
  | 0 => x
  | k + 1 =>
      if hk : k < m then step ⟨k, hk⟩ (prefixWalk m step x k) else prefixWalk m step x k

private lemma prefixWalk_zero {J : Type*} (m : ℕ) (step : Fin m → Equiv.Perm J) (x : J) :
    prefixWalk m step x 0 = x := rfl

private lemma prefixWalk_succ {J : Type*} {m : ℕ} (step : Fin m → Equiv.Perm J) (x : J)
    {k : ℕ} (hk : k < m) :
    prefixWalk m step x (k + 1) = step ⟨k, hk⟩ (prefixWalk m step x k) := by simp [prefixWalk, hk]

private lemma prefixWalk_congr {J : Type*} {m₁ m₂ : ℕ} (s₁ : Fin m₁ → Equiv.Perm J)
    (s₂ : Fin m₂ → Equiv.Perm J) (x : J) (k : ℕ) (hk₁ : k ≤ m₁) (hk₂ : k ≤ m₂)
    (hs : ∀ (j : ℕ) (hj₁ : j < m₁) (hj₂ : j < m₂), j < k → s₁ ⟨j, hj₁⟩ = s₂ ⟨j, hj₂⟩) :
    prefixWalk m₁ s₁ x k = prefixWalk m₂ s₂ x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixWalk_succ s₁ x (by omega), prefixWalk_succ s₂ x (by omega),
      hs k (by omega) (by omega) (Nat.lt_succ_self k),
      ih (by omega) (by omega) fun j hj₁ hj₂ hj ↦ hs j hj₁ hj₂ (Nat.lt_succ_of_lt hj)]

private lemma prefixWalk_reverse_prod {J : Type*} (P : List (Equiv.Perm J)) (x : J) :
    prefixWalk P.length (fun k : Fin P.length ↦ P.reverse[k.val]'(by simp))
      x P.length = P.prod x := by
  induction P with
  | nil => rfl
  | cons a P' ih =>
    let s : Fin (a :: P').length → Equiv.Perm J :=
      fun k ↦ (a :: P').reverse[k.val]'(by rw [List.length_reverse]; exact k.isLt)
    let s' : Fin P'.length → Equiv.Perm J :=
      fun k ↦ P'.reverse[k.val]'(by rw [List.length_reverse]; exact k.isLt)
    have hpre : prefixWalk (a :: P').length s x P'.length =
        prefixWalk P'.length s' x P'.length :=
      prefixWalk_congr s s' x P'.length (by simp) le_rfl fun j hj₁ hj₂ hj ↦ by
        dsimp [s, s']; simp only [List.reverse_cons]
        rw [List.getElem_append_left (by simp [hj])]
    have hsucc : prefixWalk (a :: P').length s x (P'.length + 1) =
        s ⟨P'.length, Nat.lt_succ_self P'.length⟩
          (prefixWalk (a :: P').length s x P'.length) :=
      prefixWalk_succ s x (Nat.lt_succ_self P'.length)
    change prefixWalk (a :: P').length s x (P'.length + 1) = (a :: P').prod x
    rw [hsucc, hpre, ih, List.prod_cons, Equiv.Perm.mul_apply]
    congr 1; dsimp [s]; simp [List.reverse_cons]

private lemma measurePreserving_prefixWalk {J : Type*} [MeasurableSpace J] (G : Graphing J)
    {m : ℕ} (step : Fin m → Equiv.Perm J)
    (hmp : ∀ k : Fin m, MeasurePreserving (step k) G.measure G.measure) :
    ∀ k : ℕ, MeasurePreserving (fun x ↦ prefixWalk m step x k) G.measure G.measure
  | 0 => MeasurePreserving.id G.measure
  | k + 1 => by
    by_cases hk : k < m
    · rw [show (fun x ↦ prefixWalk m step x (k + 1)) =
        (step ⟨k, hk⟩) ∘ (fun x ↦ prefixWalk m step x k) by ext x; exact prefixWalk_succ step x hk]
      exact (hmp ⟨k, hk⟩).comp (measurePreserving_prefixWalk G step hmp k)
    · rw [show (fun x ↦ prefixWalk m step x (k + 1)) = fun x ↦ prefixWalk m step x k by
        ext x; simp [prefixWalk, hk]]
      exact measurePreserving_prefixWalk G step hmp k

private def walkOfSteps {V : Type*} {H : SimpleGraph V} (m : ℕ) (v : ℕ → V)
    (hadj : ∀ k : ℕ, k < m → H.Adj (v k) (v (k + 1))) :
    ∀ k : ℕ, k ≤ m → H.Walk (v k) (v m)
  | k, hk =>
      if hlt : k < m then Walk.cons (hadj k hlt) (walkOfSteps m v hadj (k + 1) hlt)
      else Walk.nil.copy (congrArg v (by omega : m = k)) rfl
termination_by k => m - k

private lemma walkOfSteps_length {V : Type*} {H : SimpleGraph V} (m : ℕ) (v : ℕ → V)
    (hadj : ∀ k : ℕ, k < m → H.Adj (v k) (v (k + 1))) (k : ℕ) (hk : k ≤ m) :
    (walkOfSteps m v hadj k hk).length = m - k := by
  induction hd : m - k generalizing k with
  | zero =>
    have hlt : ¬ k < m := by omega
    rw [walkOfSteps, dite_eq_right hlt, Walk.length_copy, Walk.length_nil]
  | succ d ih =>
    have hlt : k < m := by omega
    rw [walkOfSteps, dite_eq_left hlt, Walk.length_cons, ih (k + 1) hlt (by omega)]

private lemma walkOfSteps_getVert {V : Type*} {H : SimpleGraph V} (m : ℕ) (v : ℕ → V)
    (hadj : ∀ k : ℕ, k < m → H.Adj (v k) (v (k + 1))) :
    ∀ (r k : ℕ) (hk : k ≤ m), k + r ≤ m → (walkOfSteps m v hadj k hk).getVert r = v (k + r)
  | 0, k, hk, _ => by simp [Walk.getVert_zero]
  | r + 1, k, hk, hkr => by
    have hlt : k < m := by omega
    rw [walkOfSteps, dite_eq_left hlt, Walk.getVert_cons_succ,
      walkOfSteps_getVert m v hadj r (k + 1) hlt (by omega)]
    congr 1; omega

private lemma measure_fixedBy_permList_eq_zero {J : Type*} [MeasurableSpace J]
    [StandardBorelSpace J] (G : Graphing J) (htree : G.IsTreeing) {X₀ : Set J}
    (hX₀ : G.measure X₀ᶜ = 0) (P : List (Equiv.Perm J)) (hP : P ≠ [])
    (hmp : ∀ k : Fin P.length,
      MeasurePreserving (P.reverse[k.val]'(by simp)) G.measure G.measure)
    (hadj : ∀ x ∈ X₀, ∀ k : Fin P.length,
      G.graph.Adj
        (prefixWalk P.length (fun i ↦ P.reverse[i.val]'(by simp)) x k.val)
        (prefixWalk P.length (fun i ↦ P.reverse[i.val]'(by simp)) x (k.val + 1)))
    (hnb : ∀ x ∈ X₀, ∀ k : ℕ, k + 2 ≤ P.length →
      prefixWalk P.length (fun i ↦ P.reverse[i.val]'(by simp)) x k ≠
        prefixWalk P.length (fun i ↦ P.reverse[i.val]'(by simp)) x (k + 2)) :
    G.measure {x : J | P.prod x = x} = 0 := by
  let step : Fin P.length → Equiv.Perm J := fun i ↦ P.reverse[i.val]'(by simp)
  let pre : Fin P.length → Set J :=
    fun k ↦ (fun x ↦ prefixWalk P.length step x k.val) ⁻¹' G.cycleVertexSet
  have hpre_zero : ∀ k : Fin P.length, G.measure (pre k) = 0 := fun k ↦ by
    dsimp [pre]
    rw [(measurePreserving_prefixWalk G step hmp k.val).measure_preimage
      G.measurableSet_cycleVertexSet.nullMeasurableSet]
    exact htree
  refine measure_mono_null (fun x hfix ↦ ?_)
    (measure_union_null hX₀ (measure_iUnion_null hpre_zero))
  by_cases hx : x ∈ X₀
  · refine Or.inr ?_
    have hfx : prefixWalk P.length step x P.length = x := by
      rw [prefixWalk_reverse_prod]; exact hfix
    let w : G.graph.Walk x x :=
      (walkOfSteps P.length (prefixWalk P.length step x) (fun k hk ↦ hadj x hx ⟨k, hk⟩) 0
        (Nat.zero_le _)).copy (prefixWalk_zero P.length step x) hfx
    have hw_len : w.length = P.length := by
      dsimp [w]; rw [Walk.length_copy, walkOfSteps_length, Nat.sub_zero]
    have hw_get : ∀ k ≤ P.length, w.getVert k = prefixWalk P.length step x k := fun k hk ↦ by
      dsimp [w]; rw [walk_getVert_copy, walkOfSteps_getVert P.length (prefixWalk P.length step x) _
        k 0 (Nat.zero_le _) (by simpa using hk), Nat.zero_add]
    obtain ⟨k, hkm, c, hc⟩ := exists_getVert_mem_cycleVertexSet_of_nonBacktracking P.length w hw_len
      (hw_len ▸ Nat.pos_of_ne_zero (List.length_eq_zero_iff.not.mpr hP)) fun k hk ↦ by
        rw [hw_len] at hk; rw [hw_get k (by omega), hw_get (k + 2) hk]; exact hnb x hx k hk
    rw [hw_len] at hkm
    exact Set.mem_iUnion.mpr ⟨⟨k, hkm⟩,
      ⟨c.copy (hw_get k hkm.le) (hw_get k hkm.le), (Walk.isCycle_copy _ _).mpr hc⟩⟩
  · exact Or.inl hx

private lemma exists_perm_of_unique_relation {J : Type*} [MeasurableSpace J]
    [StandardBorelSpace J] (G : Graphing J) {X₀ : Set J} (hX₀ : MeasurableSet X₀)
    (hX₀_null : G.measure X₀ᶜ = 0) (hX₀_inv : ∀ ⦃x y : J⦄, G.graph.Adj x y → x ∈ X₀ → y ∈ X₀)
    {R : Set (J × J)} (hR_meas : MeasurableSet R) (hR_sub : R ⊆ G.graph.adjSet)
    (hR_fwd : ∀ x ∈ X₀, ∃! y : J, (x, y) ∈ R) (hR_bwd : ∀ y ∈ X₀, ∃! x : J, (x, y) ∈ R) :
    ∃ T : Equiv.Perm J, Measurable T ∧ Measurable T.symm ∧
      MeasurePreserving T G.measure G.measure ∧ (∀ x ∈ X₀, (x, T x) ∈ R) ∧
      (∀ x ∉ X₀, T x = x) := by
  classical
  have _ : Nonempty J := G.nonempty
  let R' := R ∩ (X₀ ×ˢ X₀)
  let R'rev := Prod.swap ⁻¹' R'
  have hR'_meas : MeasurableSet R' := hR_meas.inter (hX₀.prod hX₀)
  have hR'_card : ∀ x : J, (Descriptive.verticalSection R' x).encard ≤ (1 : ℕ) := fun x ↦ by
    by_cases hx : x ∈ X₀
    · obtain ⟨y, _, hyu⟩ := hR_fwd x hx
      refine (Set.encard_le_encard (t := {y}) fun z hz ↦ Set.mem_singleton_iff.mpr ?_).trans
        (by rw [Set.encard_singleton, Nat.cast_one])
      exact hyu z (Descriptive.mem_verticalSection.mp hz).1
    · rw [show Descriptive.verticalSection R' x = ∅ by ext z; simp [R', hx], Set.encard_empty]
      exact bot_le
  have hR'rev_card : ∀ y : J, (Descriptive.verticalSection R'rev y).encard ≤ (1 : ℕ) := fun y ↦ by
    by_cases hy : y ∈ X₀
    · obtain ⟨x, _, hxu⟩ := hR_bwd y hy
      refine (Set.encard_le_encard (t := {x}) fun z hz ↦ Set.mem_singleton_iff.mpr ?_).trans
        (by rw [Set.encard_singleton, Nat.cast_one])
      exact hxu z (Descriptive.mem_verticalSection.mp hz).1
    · rw [show Descriptive.verticalSection R'rev y = ∅ by ext z; simp [R'rev, R', hy],
        Set.encard_empty]
      exact bot_le
  let f : J → J := fun x ↦ if x ∈ X₀ then Descriptive.borelSectionSelector R' x else x
  let g : J → J := fun y ↦ if y ∈ X₀ then Descriptive.borelSectionSelector R'rev y else y
  have hf_meas : Measurable f :=
    (hR'_meas.measurable_borelSectionSelector hR'_card).ite hX₀ measurable_id
  have hg_meas : Measurable g :=
    ((measurable_swap hR'_meas).measurable_borelSectionSelector hR'rev_card).ite hX₀ measurable_id
  have hf_mem : ∀ {x : J}, x ∈ X₀ → (x, f x) ∈ R' := fun {x} hx ↦ by
    obtain ⟨y, hyR, _⟩ := hR_fwd x hx
    simpa [f, hx] using Descriptive.mk_borelSectionSelector_mem hR'_card
      ⟨(x, y), ⟨hyR, hx, hX₀_inv (hR_sub hyR) hx⟩, rfl⟩
  have hg_mem : ∀ {y : J}, y ∈ X₀ → (y, g y) ∈ R'rev := fun {y} hy ↦ by
    obtain ⟨x, hxR, _⟩ := hR_bwd y hy
    simpa [g, hy] using Descriptive.mk_borelSectionSelector_mem hR'rev_card
      ⟨(y, x), ⟨hxR, hX₀_inv (hR_sub hxR).symm hy, hy⟩, rfl⟩
  let T : Equiv.Perm J := ⟨f, g,
    fun x ↦ by
      by_cases hx : x ∈ X₀
      · have hfx := hf_mem hx; obtain ⟨_, _, hzu⟩ := hR_bwd (f x) hfx.2.2
        exact (hzu (g (f x)) (hg_mem hfx.2.2).1).trans (hzu x hfx.1).symm
      · simp [f, g, hx],
    fun y ↦ by
      by_cases hy : y ∈ X₀
      · have hgy := hg_mem hy; obtain ⟨_, _, hzu⟩ := hR_fwd (g y) hgy.2.1
        exact (hzu (f (g y)) (hf_mem hgy.2.1).1).trans (hzu y hgy.1).symm
      · simp [f, g, hy]⟩
  have hmp : MeasurePreserving T G.measure G.measure := by
    refine ⟨hf_meas, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply (show Measurable T from hf_meas) hA]
    let φ : PartialEquiv J J :=
      { toFun := f, invFun := g, source := X₀, target := X₀,
        map_source' := fun _ hx ↦ (hf_mem hx).2.2,
        map_target' := fun _ hy ↦ (hg_mem hy).2.1,
        left_inv' := fun x _ ↦ T.left_inv x,
        right_inv' := fun y _ ↦ T.right_inv y }
    have himg : φ '' (T ⁻¹' A ∩ X₀) = A ∩ X₀ := by
      ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨by rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, (hf_mem h2).2.2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨T.symm y, ⟨by simpa [T.apply_symm_apply] using h1, (hg_mem h2).2.1⟩,
          T.apply_symm_apply y⟩⟩
    have h1 : G.measure (T ⁻¹' A ∩ X₀) = G.measure (A ∩ X₀) := by
      rw [← himg]
      exact (G.measure_image_eq_of_isBorelPartialBijection
        ((G.graph.isBorelPartialBijection_iff (φ := φ)).mpr
          ⟨hX₀, hX₀, hf_meas, hg_meas, fun _ hx ↦ hR_sub (hf_mem hx).1⟩)
        ((hf_meas hA).inter hX₀) Set.inter_subset_right).symm
    rw [← measure_inter_add_sdiff (T ⁻¹' A) hX₀, ← measure_inter_add_sdiff A hX₀]
    change G.measure (T ⁻¹' A ∩ X₀) + G.measure (T ⁻¹' A ∩ X₀ᶜ) =
      G.measure (A ∩ X₀) + G.measure (A ∩ X₀ᶜ)
    rw [h1, measure_mono_null Set.inter_subset_right hX₀_null,
      measure_mono_null Set.inter_subset_right hX₀_null]
  refine ⟨T, hf_meas, hg_meas, hmp, fun x hx ↦ (hf_mem hx).1, fun x hx ↦ ?_⟩
  dsimp [T, f]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)

private lemma sum_neighborFinset_two_eq {J : Type*} [MeasurableSpace J] {G : Graphing J}
    {x y₁ y₂ : J} (hne : y₁ ≠ y₂) (h1 : G.graph.Adj x y₁) (h2 : G.graph.Adj x y₂)
    (f : J × J → ℝ) (a b : ℝ) (hf1 : f (x, y₁) = a) (hf2 : f (x, y₂) = b)
    (hf0 : ∀ y : J, G.graph.Adj x y → y ≠ y₁ → y ≠ y₂ → f (x, y) = 0) :
    G.vertexSum f x = a + b := by
  classical
  have hpt : ∀ y ∈ (G.finite_neighborSet x).toFinset,
      f (x, y) = (if y = y₁ then a else 0) + (if y = y₂ then b else 0) := fun y hy ↦ by
    have hadj := (G.finite_neighborSet x).mem_toFinset.mp hy
    by_cases hy1 : y = y₁
    · subst hy1; simp [hf1, hne]
    · by_cases hy2 : y = y₂
      · subst hy2; simp [hf2, hne.symm]
      · simp [hf0 y hadj hy1 hy2, hy1, hy2]
  rw [vertexSum_def, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp [(G.finite_neighborSet x).mem_toFinset.mpr h1,
    (G.finite_neighborSet x).mem_toFinset.mpr h2]

end WalkAndBijectionHelpers

section SchreierDecorations

section BasicDefs

variable {J : Type*} [MeasurableSpace J]

/-- A measurable `FreeGroup (Fin d)`-action **generates** a graphing `G` if it acts measurably and
measure-preservingly on `(J, G.measure)` and `G.graph` agrees `G.measure`-a.e. with the Schreier
graph of the canonical generators `Set.range FreeGroup.of`. -/
@[expose] def GeneratesByFreeGroup (G : Graphing J) (d : ℕ) [MulAction (FreeGroup (Fin d)) J] :
    Prop :=
  MeasurableConstSMul (FreeGroup (Fin d)) J ∧
  SMulInvariantMeasure (FreeGroup (Fin d)) J G.measure ∧
  ∀ᵐ x ∂G.measure, ∀ y : J,
    G.graph.Adj x y ↔
      (MulAction.schreierGraph (FreeGroup (Fin d)) (Set.range FreeGroup.of) J).Adj x y

/-- Unfolding lemma for `SimpleGraph.Graphing.GeneratesByFreeGroup`. -/
lemma generatesByFreeGroup_def (G : Graphing J) (d : ℕ) [MulAction (FreeGroup (Fin d)) J] :
    G.GeneratesByFreeGroup d =
      (MeasurableConstSMul (FreeGroup (Fin d)) J ∧
        SMulInvariantMeasure (FreeGroup (Fin d)) J G.measure ∧
        ∀ᵐ x ∂G.measure, ∀ y : J,
          G.graph.Adj x y ↔
            (MulAction.schreierGraph (FreeGroup (Fin d)) (Set.range FreeGroup.of) J).Adj x y) :=
  rfl

/-- Characterization of `SimpleGraph.Graphing.GeneratesByFreeGroup`. -/
@[simp, grind =] lemma generatesByFreeGroup_iff {G : Graphing J} {d : ℕ}
    [MulAction (FreeGroup (Fin d)) J] :
    G.GeneratesByFreeGroup d ↔
      MeasurableConstSMul (FreeGroup (Fin d)) J ∧
      SMulInvariantMeasure (FreeGroup (Fin d)) J G.measure ∧
      ∀ᵐ x ∂G.measure, ∀ y : J,
        G.graph.Adj x y ↔
          (MulAction.schreierGraph (FreeGroup (Fin d)) (Set.range FreeGroup.of) J).Adj x y :=
  Iff.rfl

/-- A `FreeGroup (Fin d)`-action generating `G` satisfies `MeasurableConstSMul`. -/
theorem GeneratesByFreeGroup.measurableConstSMul {G : Graphing J} {d : ℕ}
    [MulAction (FreeGroup (Fin d)) J] (hgen : G.GeneratesByFreeGroup d) :
    MeasurableConstSMul (FreeGroup (Fin d)) J := hgen.1

/-- A `FreeGroup (Fin d)`-action generating `G` preserves `G.measure`. -/
theorem GeneratesByFreeGroup.smulInvariantMeasure {G : Graphing J} {d : ℕ}
    [MulAction (FreeGroup (Fin d)) J] (hgen : G.GeneratesByFreeGroup d) :
    SMulInvariantMeasure (FreeGroup (Fin d)) J G.measure := hgen.2.1

/-- Adjacency equivalence against `MulAction.schreierGraph` for `GeneratesByFreeGroup`. -/
theorem GeneratesByFreeGroup.ae_adj_iff_schreierGraph {G : Graphing J} {d : ℕ}
    [MulAction (FreeGroup (Fin d)) J] (hgen : G.GeneratesByFreeGroup d) :
    ∀ᵐ x ∂G.measure, ∀ y : J,
      G.graph.Adj x y ↔
        (MulAction.schreierGraph (FreeGroup (Fin d)) (Set.range FreeGroup.of) J).Adj x y :=
  hgen.2.2

/-- Explicit generator adjacency equivalence for `GeneratesByFreeGroup`. -/
theorem GeneratesByFreeGroup.ae_adj_iff {G : Graphing J} {d : ℕ}
    [MulAction (FreeGroup (Fin d)) J] (hgen : G.GeneratesByFreeGroup d) :
    ∀ᵐ x ∂G.measure, ∀ y : J,
      G.graph.Adj x y ↔ x ≠ y ∧ ∃ i : Fin d, FreeGroup.of i • x = y ∨ FreeGroup.of i • y = x :=
  hgen.2.2.mono fun _ hx y ↦ by simp [hx y, MulAction.schreierGraph_adj]

/-- Canonical edge orientation/circulation associated to generator `i : Fin d` of a
`FreeGroup (Fin d)`-action on `G`. -/
@[expose] noncomputable def schreierGeneratorCirc (G : Graphing J) (d : ℕ)
    [MulAction (FreeGroup (Fin d)) J] (i : Fin d) (p : J × J) : ℝ := by
  classical
  exact if p ∈ G.graph.adjSet then
    if FreeGroup.of i • p.1 = p.2 ∧ FreeGroup.of i • p.2 ≠ p.1 then 1
    else if FreeGroup.of i • p.2 = p.1 ∧ FreeGroup.of i • p.1 ≠ p.2 then -1 else 0
  else 0

/-- Unfolding lemma for `SimpleGraph.Graphing.schreierGeneratorCirc`. -/
lemma schreierGeneratorCirc_def (G : Graphing J) (d : ℕ) [MulAction (FreeGroup (Fin d)) J]
    (i : Fin d) (p : J × J) :
    G.schreierGeneratorCirc d i p = by
      classical
      exact if p ∈ G.graph.adjSet then
        if FreeGroup.of i • p.1 = p.2 ∧ FreeGroup.of i • p.2 ≠ p.1 then 1
        else if FreeGroup.of i • p.2 = p.1 ∧ FreeGroup.of i • p.1 ≠ p.2 then -1 else 0
      else 0 := rfl

/-- `G.schreierGeneratorCirc d i` is everywhere antisymmetric under `Prod.swap`. -/
theorem schreierGeneratorCirc_swap (G : Graphing J) (d : ℕ) [MulAction (FreeGroup (Fin d)) J]
    (i : Fin d) (p : J × J) :
    G.schreierGeneratorCirc d i p.swap = -G.schreierGeneratorCirc d i p := by
  rcases p with ⟨x, y⟩
  simp only [schreierGeneratorCirc_def, Prod.swap_prod_mk, SimpleGraph.mem_adjSet]
  by_cases hadj : G.graph.Adj x y
  · have hadj' : G.graph.Adj y x := hadj.symm
    split_ifs <;> simp_all
  · have hadj' : ¬ G.graph.Adj y x := fun h ↦ hadj h.symm
    split_ifs <;> simp_all

variable [StandardBorelSpace J]

/-- A family `α : Fin d → J × J → ℝ` is a **Schreier decoration** on `G` if each `α i` is a
circulation taking values in `{1, -1, 0}` `G.edgeMeasure`-a.e., the supports are pairwise
`G.edgeMeasure`-a.e. disjoint, `∑ i, α i` takes values in `{1, -1}` `G.edgeMeasure`-a.e., and at
`G.measure`-a.e. vertex `x`, each `α i` has a unique `1`-neighbor and a unique `-1`-neighbor. -/
@[expose] def IsSchreierDecoration (G : Graphing J) (d : ℕ) (α : Fin d → J × J → ℝ) : Prop :=
  (∀ i : Fin d, G.IsCirculation (α i)) ∧
  (∀ i : Fin d, ∀ᵐ p ∂G.edgeMeasure, α i p = 1 ∨ α i p = -1 ∨ α i p = 0) ∧
  (∀ ⦃i j : Fin d⦄, i ≠ j → ∀ᵐ p ∂G.edgeMeasure, α i p = 0 ∨ α j p = 0) ∧
  (∀ᵐ p ∂G.edgeMeasure, (∑ i : Fin d, α i p) = 1 ∨ (∑ i : Fin d, α i p) = -1) ∧
  (∀ᵐ x ∂G.measure, ∀ i : Fin d,
    (∃! y : J, G.graph.Adj x y ∧ α i (x, y) = 1) ∧
    (∃! y : J, G.graph.Adj x y ∧ α i (x, y) = -1))

/-- Unfolding lemma for `SimpleGraph.Graphing.IsSchreierDecoration`. -/
lemma isSchreierDecoration_def (G : Graphing J) (d : ℕ) (α : Fin d → J × J → ℝ) :
    G.IsSchreierDecoration d α =
      ((∀ i : Fin d, G.IsCirculation (α i)) ∧
        (∀ i : Fin d, ∀ᵐ p ∂G.edgeMeasure, α i p = 1 ∨ α i p = -1 ∨ α i p = 0) ∧
        (∀ ⦃i j : Fin d⦄, i ≠ j → ∀ᵐ p ∂G.edgeMeasure, α i p = 0 ∨ α j p = 0) ∧
        (∀ᵐ p ∂G.edgeMeasure, (∑ i : Fin d, α i p) = 1 ∨ (∑ i : Fin d, α i p) = -1) ∧
        (∀ᵐ x ∂G.measure, ∀ i : Fin d,
          (∃! y : J, G.graph.Adj x y ∧ α i (x, y) = 1) ∧
          (∃! y : J, G.graph.Adj x y ∧ α i (x, y) = -1))) := rfl

/-- Characterization of `SimpleGraph.Graphing.IsSchreierDecoration`. -/
@[simp, grind =] lemma isSchreierDecoration_iff {G : Graphing J} {d : ℕ}
    {α : Fin d → J × J → ℝ} :
    G.IsSchreierDecoration d α ↔
      (∀ i : Fin d, G.IsCirculation (α i)) ∧
      (∀ i : Fin d, ∀ᵐ p ∂G.edgeMeasure, α i p = 1 ∨ α i p = -1 ∨ α i p = 0) ∧
      (∀ ⦃i j : Fin d⦄, i ≠ j → ∀ᵐ p ∂G.edgeMeasure, α i p = 0 ∨ α j p = 0) ∧
      (∀ᵐ p ∂G.edgeMeasure, (∑ i : Fin d, α i p) = 1 ∨ (∑ i : Fin d, α i p) = -1) ∧
      (∀ᵐ x ∂G.measure, ∀ i : Fin d,
        (∃! y : J, G.graph.Adj x y ∧ α i (x, y) = 1) ∧
        (∃! y : J, G.graph.Adj x y ∧ α i (x, y) = -1)) := Iff.rfl

/-- Each component `α i` of a Schreier decoration is a circulation on `G`. -/
theorem IsSchreierDecoration.isCirculation {G : Graphing J} {d : ℕ} {α : Fin d → J × J → ℝ}
    (hα : G.IsSchreierDecoration d α) (i : Fin d) : G.IsCirculation (α i) := hα.1 i

end BasicDefs

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- Constructor for `IsSchreierDecoration` from `AEStronglyMeasurable` and a.e. antisymmetry
(deducing integrability and `vertexSum = 0` automatically). -/
theorem IsSchreierDecoration.of_aestronglyMeasurable (G : Graphing J) {d : ℕ}
    {α : Fin d → J × J → ℝ} (hmeas : ∀ i : Fin d, AEStronglyMeasurable (α i) G.edgeMeasure)
    (hanti : ∀ i : Fin d, ∀ᵐ p ∂G.edgeMeasure, α i p.swap = -α i p)
    (hval : ∀ i : Fin d, ∀ᵐ p ∂G.edgeMeasure, α i p = 1 ∨ α i p = -1 ∨ α i p = 0)
    (hdisj : ∀ ⦃i j : Fin d⦄, i ≠ j → ∀ᵐ p ∂G.edgeMeasure, α i p = 0 ∨ α j p = 0)
    (hsum : ∀ᵐ p ∂G.edgeMeasure, (∑ i : Fin d, α i p) = 1 ∨ (∑ i : Fin d, α i p) = -1)
    (huniq : ∀ᵐ x ∂G.measure, ∀ i : Fin d,
      (∃! y : J, G.graph.Adj x y ∧ α i (x, y) = 1) ∧
      (∃! y : J, G.graph.Adj x y ∧ α i (x, y) = -1)) :
    G.IsSchreierDecoration d α := by
  refine ⟨fun i ↦ ?_, hval, hdisj, hsum, huniq⟩
  have hmem : MemLp (α i) 2 G.edgeMeasure := MemLp.of_bound (hmeas i) 1 (by
    filter_upwards [hval i] with p hp
    rw [Real.norm_eq_abs]; rcases hp with hp | hp | hp <;> norm_num [hp])
  refine ⟨hmeas i, hmem.integrable one_le_two, hanti i, ?_⟩
  filter_upwards [ae_forall_neighbor_of_ae_edgeMeasure G (hval i), huniq] with x hxval hxuniq
  obtain ⟨⟨y₁, ⟨h1a, h1v⟩, h1u⟩, ⟨y₂, ⟨h2a, h2v⟩, h2u⟩⟩ := hxuniq i
  have hne : y₁ ≠ y₂ := fun h ↦ by subst h; norm_num [h1v] at h2v
  rw [sum_neighborFinset_two_eq hne h1a h2a (α i) 1 (-1) h1v h2v fun y hadj hn1 hn2 ↦ ?_]
  · norm_num
  · rcases hxval y hadj with h | h | h
    · exact False.elim (hn1 (h1u y ⟨hadj, h⟩))
    · exact False.elim (hn2 (h2u y ⟨hadj, h⟩))
    · exact h

/-- The sum `fun p ↦ ∑ i, α i p` of a Schreier decoration is a balanced orientation on `G`. -/
theorem IsSchreierDecoration.isBalancedOrientation_sum {G : Graphing J} {d : ℕ}
    {α : Fin d → J × J → ℝ} (hα : G.IsSchreierDecoration d α) :
    G.IsBalancedOrientation (fun p ↦ ∑ i : Fin d, α i p) := by
  have hint := integrable_finsetSum Finset.univ fun i _ ↦ (hα.isCirculation i).2.1
  refine ⟨⟨hint.aestronglyMeasurable, hint, ?_, ?_⟩, hα.2.2.2.1⟩
  · filter_upwards [ae_all_iff.mpr fun i ↦ (hα.isCirculation i).2.2.1] with p hp
    simp_rw [hp, Finset.sum_neg_distrib]
  · filter_upwards [ae_all_iff.mpr fun i ↦ (hα.isCirculation i).2.2.2] with x hx
    rw [vertexSum_def]
    simp_rw [Finset.sum_comm (s := (G.finite_neighborSet x).toFinset) (t := Finset.univ)]
    exact Finset.sum_eq_zero fun i _ ↦ by simpa [vertexSum_def] using hx i

/-- Every graphing admitting a `d`-element Schreier decoration is a.e. `(2 * d)`-regular. -/
theorem IsSchreierDecoration.isRegular {G : Graphing J} {d : ℕ} {α : Fin d → J × J → ℝ}
    (hα : G.IsSchreierDecoration d α) : G.IsRegular (2 * d) := by
  classical
  have h1 := ae_all_iff.mpr fun i ↦ ae_forall_neighbor_of_ae_edgeMeasure G (hα.2.1 i)
  have h2 := ae_forall_pair_of_ne (G := G) fun i j hij ↦
    ae_forall_neighbor_of_ae_edgeMeasure G (hα.2.2.1 hij)
  filter_upwards [h1, h2, ae_forall_neighbor_of_ae_edgeMeasure G hα.2.2.2.1, hα.2.2.2.2]
    with x hxval hxdisj hxsum hxuniq
  let f : Fin d × Bool → J := fun q ↦ if q.2 then (hxuniq q.1).1.choose else (hxuniq q.1).2.choose
  have hf_adj : ∀ q : Fin d × Bool, G.graph.Adj x (f q) := fun ⟨i, b⟩ ↦ by
    cases b <;> [exact (hxuniq i).2.choose_spec.1.1; exact (hxuniq i).1.choose_spec.1.1]
  have hf_val : ∀ q : Fin d × Bool, α q.1 (x, f q) = if q.2 then 1 else -1 := fun ⟨i, b⟩ ↦ by
    cases b <;> [exact (hxuniq i).2.choose_spec.1.2; exact (hxuniq i).1.choose_spec.1.2]
  have hf_inj : Function.Injective f := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ heq
    by_cases hij : i = j
    · subst hij
      have h1' := hf_val (i, b₁); have h2' := hf_val (i, b₂); rw [heq] at h1'
      cases b₁ <;> cases b₂
      · rfl
      · simp at h1' h2'; linarith
      · simp at h1' h2'; linarith
      · rfl
    · rcases hxdisj i j hij (f (i, b₁)) (hf_adj (i, b₁)) with h0 | h0
      · have h1' := hf_val (i, b₁); cases b₁ <;> norm_num [h0] at h1'
      · have h2' := hf_val (j, b₂); rw [← heq] at h2'; cases b₂ <;> norm_num [h0] at h2'
  have hrange : Set.range f = G.graph.neighborSet x := by
    ext y; refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ hf_adj q, fun hy ↦ ?_⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin d, α i (x, y) ≠ 0 := by
      by_contra hno; push Not at hno
      rcases hxsum y hy with hs | hs <;> simp [hno] at hs
    rcases hxval i y hy with hv | hv | hv
    · exact ⟨(i, true), ((hxuniq i).1.choose_spec.2 y ⟨hy, hv⟩).symm⟩
    · exact ⟨(i, false), ((hxuniq i).2.choose_spec.2 y ⟨hy, hv⟩).symm⟩
    · exact False.elim (hi hv)
  rw [deg_def, ← hrange, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
    Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Each component `α i` of a Schreier decoration belongs to `L²(G.edgeMeasure)`. -/
theorem IsSchreierDecoration.memLp {G : Graphing J} {d : ℕ} {α : Fin d → J × J → ℝ}
    (hα : G.IsSchreierDecoration d α) (i : Fin d) : MemLp (α i) 2 G.edgeMeasure := by
  refine MemLp.of_bound (hα.isCirculation i).1 (1 : ℝ) ?_
  filter_upwards [hα.2.1 i] with p hp
  rw [Real.norm_eq_abs]; rcases hp with hp | hp | hp <;> norm_num [hp]

/-- The $L^2$ class of each component `α i` of a Schreier decoration lies in
`G.circulationSubspace`. -/
theorem IsSchreierDecoration.toLp_mem_circulationSubspace {G : Graphing J} {d : ℕ}
    {α : Fin d → J × J → ℝ} (hα : G.IsSchreierDecoration d α) (i : Fin d) :
    (hα.memLp i).toLp (α i) ∈ G.circulationSubspace := by
  rw [mem_circulationSubspace_iff]
  have hae := (hα.memLp i).coeFn_toLp.symm
  have hmp : MeasurePreserving Prod.swap G.edgeMeasure G.edgeMeasure :=
    ⟨measurable_swap, G.edgeMeasure_map_swap⟩
  refine ⟨Lp.aestronglyMeasurable _, (Lp.memLp _).integrable one_le_two, ?_, ?_⟩
  · filter_upwards [hae, hmp.quasiMeasurePreserving.ae_eq_comp hae, (hα.isCirculation i).2.2.1]
      with p h1 h2 h3
    simp only [Function.comp_apply] at h2; rw [← h2, ← h1, h3]
  · filter_upwards [vertexSum_congr_ae_edgeMeasure G hae, (hα.isCirculation i).2.2.2]
      with x h1 h2; rw [← h1, h2]

/-- When `1 ≤ d`, each component of a `d`-element Schreier decoration has $L^2$ inner product
`d⁻¹` with itself. -/
theorem IsSchreierDecoration.toLp_inner_self {G : Graphing J} {d : ℕ} {α : Fin d → J × J → ℝ}
    (hα : G.IsSchreierDecoration d α) (hd : 1 ≤ d) (i : Fin d) :
    inner ℝ ((hα.memLp i).toLp (α i)) ((hα.memLp i).toLp (α i)) = (d : ℝ)⁻¹ := by
  let F : J × J → ℝ := fun p ↦ α i p * α i p
  have h2d : 0 < 2 * d := by omega
  have hdef := hα.isRegular.edgeMeasure_eq h2d
  have hF_int : Integrable F G.edgeMeasure :=
    (MemLp.of_bound ((hα.isCirculation i).1.mul (hα.isCirculation i).1) 1 (by
      filter_upwards [hα.2.1 i] with p hp
      rw [Real.norm_eq_abs]; rcases hp with hp | hp | hp <;> norm_num [F, hp])).integrable
      one_le_two
  have hF_unnorm : Integrable F G.unnormEdgeMeasure :=
    (integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr h2d)).ne')).mp
      (hdef ▸ hF_int)
  have hinner_eq : inner ℝ ((hα.memLp i).toLp (α i)) ((hα.memLp i).toLp (α i)) =
      ∫ p, F p ∂G.edgeMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hα.memLp i).coeFn_toLp.mono fun p hp ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, hp]
  have hsum_ae : (fun x ↦ G.vertexSum F x) =ᵐ[G.measure] fun _ ↦ (2 : ℝ) := by
    filter_upwards [ae_forall_neighbor_of_ae_edgeMeasure G (hα.2.1 i), hα.2.2.2.2]
      with x hxval hxuniq
    obtain ⟨⟨y₁, ⟨h1a, h1v⟩, h1u⟩, ⟨y₂, ⟨h2a, h2v⟩, h2u⟩⟩ := hxuniq i
    have hne : y₁ ≠ y₂ := fun h ↦ by subst h; norm_num [h1v] at h2v
    rw [sum_neighborFinset_two_eq hne h1a h2a F 1 1 (by dsimp [F]; rw [h1v]; norm_num)
      (by dsimp [F]; rw [h2v]; norm_num) fun y hadj hn1 hn2 ↦ ?_]
    · norm_num
    · rcases hxval y hadj with h | h | h
      · exact False.elim (hn1 (h1u y ⟨hadj, h⟩))
      · exact False.elim (hn2 (h2u y ⟨hadj, h⟩))
      · simp [F, h]
  rw [hinner_eq, hdef, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Nat.cast_nonneg _), smul_eq_mul,
    G.integral_unnormEdgeMeasure_eq_integral_vertexSum hF_unnorm, integral_congr_ae hsum_ae,
    integral_const]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-- When `1 ≤ d`, each component of a `d`-element Schreier decoration has $L^2$ norm squared
equal to `d⁻¹`. -/
theorem IsSchreierDecoration.toLp_norm_sq {G : Graphing J} {d : ℕ} {α : Fin d → J × J → ℝ}
    (hα : G.IsSchreierDecoration d α) (hd : 1 ≤ d) (i : Fin d) :
    ‖(hα.memLp i).toLp (α i)‖ ^ 2 = (d : ℝ)⁻¹ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, hα.toLp_inner_self hd i]

/-- When `1 ≤ d`, each component of a `d`-element Schreier decoration has nonzero $L^2$ class. -/
theorem IsSchreierDecoration.toLp_ne_zero {G : Graphing J} {d : ℕ} {α : Fin d → J × J → ℝ}
    (hα : G.IsSchreierDecoration d α) (hd : 1 ≤ d) (i : Fin d) :
    (hα.memLp i).toLp (α i) ≠ 0 := fun h0 ↦ by
  have hnorm := hα.toLp_norm_sq hd i; rw [h0, norm_zero, zero_pow (by decide)] at hnorm
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hnorm.symm

/-- Distinct components of a Schreier decoration are orthogonal in `L²(G.edgeMeasure)`. -/
theorem IsSchreierDecoration.toLp_inner_eq_zero {G : Graphing J} {d : ℕ}
    {α : Fin d → J × J → ℝ} (hα : G.IsSchreierDecoration d α) {i j : Fin d} (hij : i ≠ j) :
    inner ℝ ((hα.memLp i).toLp (α i)) ((hα.memLp j).toLp (α j)) = 0 := by
  rw [L2.inner_def]
  have hae : (fun p ↦ @inner ℝ ℝ _ ((hα.memLp i).toLp (α i) p)
      ((hα.memLp j).toLp (α j) p)) =ᵐ[G.edgeMeasure] 0 := by
    filter_upwards [(hα.memLp i).coeFn_toLp, (hα.memLp j).coeFn_toLp, hα.2.2.1 hij]
      with p hi hj hd
    rw [RCLike.inner_apply, conj_trivial, hi, hj, Pi.zero_apply]
    rcases hd with hd | hd <;> simp [hd]
  rw [integral_congr_ae hae]; simp

/-- When `1 ≤ d`, the $L^2$ classes of a `d`-element Schreier decoration are linearly independent
in `G.circulationSubspace`. -/
theorem IsSchreierDecoration.toLp_linearIndependent {G : Graphing J} {d : ℕ}
    {α : Fin d → J × J → ℝ} (hα : G.IsSchreierDecoration d α) (hd : 1 ≤ d) :
    LinearIndependent ℝ (fun i : Fin d ↦
      (⟨(hα.memLp i).toLp (α i), hα.toLp_mem_circulationSubspace i⟩ : G.circulationSubspace)) :=
  linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun i h ↦ hα.toLp_ne_zero hd i (congrArg Subtype.val h))
    fun _ _ hij ↦ hα.toLp_inner_eq_zero hij

/-- When `1 ≤ d` and `G.circulationSubspace` is finite-dimensional, any `d`-element Schreier
decoration yields `d ≤ Module.finrank ℝ G.circulationSubspace`. -/
theorem IsSchreierDecoration.le_finrank_circulationSubspace {G : Graphing J} {d : ℕ}
    {α : Fin d → J × J → ℝ} (hα : G.IsSchreierDecoration d α)
    [FiniteDimensional ℝ G.circulationSubspace] (hd : 1 ≤ d) :
    d ≤ Module.finrank ℝ G.circulationSubspace := by
  simpa using (hα.toLp_linearIndependent hd).fintype_card_le_finrank

private lemma freeGen_injective {d : ℕ} :
    Function.Injective (fun q : Fin d × Bool ↦
      if q.2 then FreeGroup.of q.1 else (FreeGroup.of q.1)⁻¹) := by
  rintro ⟨i, b₁⟩ ⟨j, b₂⟩ h
  have hw := congrArg FreeGroup.toWord h
  cases b₁ <;> cases b₂ <;> simp [FreeGroup.invRev] at hw <;> simp [hw]

private lemma freeGen_ne_one {d : ℕ} (q : Fin d × Bool) :
    (if q.2 then FreeGroup.of q.1 else (FreeGroup.of q.1)⁻¹) ≠ 1 := fun h ↦ by
  have hw := congrArg FreeGroup.toWord h
  rcases q with ⟨i, b⟩; cases b <;> simp [FreeGroup.invRev] at hw

private lemma eq_of_stabilizer_bot {G X : Type*} [Group G] [MulAction G X] {x : X}
    (hx : MulAction.stabilizer G x = ⊥) {g : G} (hg : g • x = x) : g = 1 :=
  Subgroup.mem_bot.mp (hx ▸ MulAction.mem_stabilizer_iff.mpr hg)

omit [StandardBorelSpace J] in
/-- An essentially free `FreeGroup (Fin d)`-action generating `G` forces `G.IsRegular (2 * d)`. -/
theorem GeneratesByFreeGroup.isRegular_of_isEssentiallyFree {G : Graphing J} {d : ℕ}
    [MulAction (FreeGroup (Fin d)) J] (hgen : G.GeneratesByFreeGroup d)
    (hfree : MulAction.IsEssentiallyFree (FreeGroup (Fin d)) J G.measure) :
    G.IsRegular (2 * d) := by
  classical
  let gen : Fin d × Bool → FreeGroup (Fin d) := fun q ↦
    if q.2 then FreeGroup.of q.1 else (FreeGroup.of q.1)⁻¹
  filter_upwards [ae_iff.mpr hfree.measure_compl_stabilizer_eq_zero, hgen.ae_adj_iff]
    with x hxstab hxadj
  let f : Fin d × Bool → J := fun q ↦ gen q • x
  have hf_inj : Function.Injective f := fun q₁ q₂ heq ↦
    freeGen_injective (eq_of_inv_mul_eq_one (eq_of_stabilizer_bot hxstab (by
      dsimp only [f, gen] at heq
      rw [mul_smul, ← heq, inv_smul_smul])))
  have hrange : Set.range f = G.graph.neighborSet x := by
    ext y; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨⟨i, b⟩, rfl⟩
      have hne : gen (i, b) • x ≠ x := fun h ↦
        freeGen_ne_one (i, b) (eq_of_stabilizer_bot hxstab h)
      rw [SimpleGraph.mem_neighborSet, hxadj]
      cases b
      · exact ⟨hne.symm, i, Or.inr (by simp [f, gen])⟩
      · exact ⟨hne.symm, i, Or.inl (by simp [f, gen])⟩
    · rw [SimpleGraph.mem_neighborSet, hxadj] at hy
      rcases hy with ⟨_, i, h | h⟩
      · exact ⟨(i, true), h⟩
      · exact ⟨(i, false), by simp [f, gen, ← h]⟩
  rw [deg_def, ← hrange, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
    Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- An essentially free `FreeGroup (Fin d)`-action generating `G` induces a canonical Schreier
decoration via `G.schreierGeneratorCirc d`. -/
theorem GeneratesByFreeGroup.isSchreierDecoration_schreierGeneratorCirc {G : Graphing J}
    {d : ℕ} [MulAction (FreeGroup (Fin d)) J] (hgen : G.GeneratesByFreeGroup d)
    (hfree : MulAction.IsEssentiallyFree (FreeGroup (Fin d)) J G.measure) :
    G.IsSchreierDecoration d (G.schreierGeneratorCirc d) := by
  have _ : MeasurableConstSMul (FreeGroup (Fin d)) J := hgen.measurableConstSMul
  have hmeas : ∀ i : Fin d, Measurable (G.schreierGeneratorCirc d i) := fun i ↦ by
    have hm1 : MeasurableSet {p : J × J | FreeGroup.of i • p.1 = p.2} :=
      ((measurable_const_smul (FreeGroup.of i)).comp
        measurable_fst).measurableSet_eq_of_standardBorel measurable_snd
    have hm2 : MeasurableSet {p : J × J | FreeGroup.of i • p.2 = p.1} :=
      ((measurable_const_smul (FreeGroup.of i)).comp
        measurable_snd).measurableSet_eq_of_standardBorel measurable_fst
    exact Measurable.ite G.isBorelGraph.measurableSet_adjSet
      (Measurable.ite (hm1.inter hm2.compl) measurable_const
        (Measurable.ite (hm2.inter hm1.compl) measurable_const measurable_const)) measurable_const
  have hval : ∀ i : Fin d, ∀ᵐ p ∂G.edgeMeasure,
      G.schreierGeneratorCirc d i p = 1 ∨ G.schreierGeneratorCirc d i p = -1 ∨
        G.schreierGeneratorCirc d i p = 0 := fun i ↦ ae_of_all _ fun p ↦ by
    dsimp [schreierGeneratorCirc]; split_ifs <;> simp
  have hpt : ∀ᵐ x ∂G.measure,
      (∀ y : J, G.graph.Adj x y → ∃ i : Fin d,
        (G.schreierGeneratorCirc d i (x, y) = 1 ∨ G.schreierGeneratorCirc d i (x, y) = -1) ∧
        ∀ j ≠ i, G.schreierGeneratorCirc d j (x, y) = 0) ∧
      (∀ i : Fin d, (∃! y : J, G.graph.Adj x y ∧ G.schreierGeneratorCirc d i (x, y) = 1) ∧
        (∃! y : J, G.graph.Adj x y ∧ G.schreierGeneratorCirc d i (x, y) = -1)) := by
    filter_upwards [ae_iff.mpr hfree.measure_compl_stabilizer_eq_zero, hgen.ae_adj_iff]
      with x hxstab hxadj
    have hxinj : ∀ {g₁ g₂ : FreeGroup (Fin d)}, g₁ • x = g₂ • x → g₁ = g₂ := fun heq ↦
      eq_of_inv_mul_eq_one (eq_of_stabilizer_bot hxstab (by rw [mul_smul, ← heq, inv_smul_smul]))
    have hinv_ne : ∀ i : Fin d, FreeGroup.of i • x ≠ (FreeGroup.of i)⁻¹ • x := fun i h ↦ by
      have hc := @freeGen_injective d (i, true) (i, false) (hxinj h); simp at hc
    have hnot_fwd : ∀ i : Fin d, FreeGroup.of i • (FreeGroup.of i • x) ≠ x := fun i h ↦
      hinv_ne i (by conv_rhs => rw [← h, inv_smul_smul])
    have hpos_val : ∀ i : Fin d, ∀ y : J, G.graph.Adj x y →
        (G.schreierGeneratorCirc d i (x, y) = 1 ↔ FreeGroup.of i • x = y) := fun i y hy ↦ by
      simp only [schreierGeneratorCirc_def, SimpleGraph.mem_adjSet, hy, ↓reduceIte]
      split_ifs with hA hB
      · exact ⟨fun _ ↦ hA.1, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ by norm_num at h, fun h ↦ False.elim (hnot_fwd i (by rw [h, hB.1]))⟩
      · exact ⟨fun h ↦ by norm_num at h, fun h ↦
          False.elim (hA ⟨h, fun hyx ↦ hnot_fwd i (h ▸ hyx)⟩)⟩
    have hneg_val : ∀ i : Fin d, ∀ y : J, G.graph.Adj x y →
        (G.schreierGeneratorCirc d i (x, y) = -1 ↔ (FreeGroup.of i)⁻¹ • x = y) := fun i y hy ↦ by
      simp only [schreierGeneratorCirc_def, SimpleGraph.mem_adjSet, hy, ↓reduceIte]
      split_ifs with hA hB
      · exact ⟨fun h ↦ by norm_num at h, fun h ↦ False.elim (hinv_ne i (hA.1.trans h.symm))⟩
      · exact ⟨fun _ ↦ by rw [← hB.1, inv_smul_smul], fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ by norm_num at h, fun h ↦
          False.elim (hB ⟨by rw [← h, smul_inv_smul], fun hxy ↦ hinv_ne i (hxy.trans h.symm)⟩)⟩
    have hother : ∀ (i j : Fin d) (y : J), i ≠ j → G.graph.Adj x y →
        (FreeGroup.of i • x = y ∨ (FreeGroup.of i)⁻¹ • x = y) →
        G.schreierGeneratorCirc d j (x, y) = 0 := fun i j y hij hy hmem ↦ by
      have hn1 : FreeGroup.of j • x ≠ y := fun h ↦ by
        rcases hmem with h1 | h1
        · exact hij (congrArg Prod.fst
            (@freeGen_injective d (i, true) (j, true) (hxinj (h1.trans h.symm))))
        · have hc := @freeGen_injective d (i, false) (j, true) (hxinj (h1.trans h.symm))
          simp at hc
      have hn2 : FreeGroup.of j • y ≠ x := fun h ↦ by
        have h' : (FreeGroup.of j)⁻¹ • x = y := by rw [← h, inv_smul_smul]
        rcases hmem with h1 | h1
        · have hc := @freeGen_injective d (i, true) (j, false) (hxinj (h1.trans h'.symm))
          simp at hc
        · exact hij (congrArg Prod.fst
            (@freeGen_injective d (i, false) (j, false) (hxinj (h1.trans h'.symm))))
      simp only [schreierGeneratorCirc_def, SimpleGraph.mem_adjSet, hy, ↓reduceIte]
      split_ifs with hA hB <;> [exact False.elim (hn1 hA.1); exact False.elim (hn2 hB.1); rfl]
    refine ⟨fun y hy ↦ ?_, fun i ↦ ?_⟩
    · rcases (hxadj y).mp hy with ⟨_, i, hi | hi⟩
      · exact ⟨i, Or.inl ((hpos_val i y hy).mpr hi),
          fun j hji ↦ hother i j y hji.symm hy (Or.inl hi)⟩
      · have hi' : (FreeGroup.of i)⁻¹ • x = y := by rw [← hi, inv_smul_smul]
        exact ⟨i, Or.inr ((hneg_val i y hy).mpr hi'),
          fun j hji ↦ hother i j y hji.symm hy (Or.inr hi')⟩
    · have ha1 : G.graph.Adj x (FreeGroup.of i • x) := (hxadj _).mpr
        ⟨fun h ↦ @freeGen_ne_one d (i, true) (hxinj (by rw [one_smul]; exact h.symm)),
          i, Or.inl rfl⟩
      have ha2 : G.graph.Adj x ((FreeGroup.of i)⁻¹ • x) := (hxadj _).mpr
        ⟨fun h ↦ @freeGen_ne_one d (i, false) (hxinj (by rw [one_smul]; exact h.symm)),
          i, Or.inr (by simp)⟩
      exact ⟨⟨FreeGroup.of i • x, ⟨ha1, (hpos_val i _ ha1).mpr rfl⟩,
          fun y ⟨hya, hy1⟩ ↦ ((hpos_val i y hya).mp hy1).symm⟩,
        ⟨(FreeGroup.of i)⁻¹ • x, ⟨ha2, (hneg_val i _ ha2).mpr rfl⟩,
          fun y ⟨hya, hy1⟩ ↦ ((hneg_val i y hya).mp hy1).symm⟩⟩
  refine IsSchreierDecoration.of_aestronglyMeasurable G (fun i ↦ (hmeas i).aestronglyMeasurable)
    (fun i ↦ ae_of_all _ (G.schreierGeneratorCirc_swap d i)) hval ?_ ?_ (hpt.mono fun _ hx ↦ hx.2)
  · intro i j hij
    refine ae_edgeMeasure_of_ae_forall_neighbor G (hpt.mono fun x hx y hy ↦ ?_)
    obtain ⟨k, _, hk⟩ := hx.1 y hy
    by_cases hki : i = k <;> [exact Or.inr (hk j (hki ▸ hij.symm)); exact Or.inl (hk i hki)]
  · refine ae_edgeMeasure_of_ae_forall_neighbor G (hpt.mono fun x hx y hy ↦ ?_)
    obtain ⟨k, hkval, hk⟩ := hx.1 y hy
    rwa [Finset.sum_eq_single k (fun j _ hjk ↦ hk j hjk)
      (fun h ↦ False.elim (h (Finset.mem_univ k)))]

/-- **Circulation-dimension obstruction for Schreier decorations**: if `2 ≤ d` and
`G.circulationSubspace` has dimension at most `1`, then `G` admits no `d`-element Schreier
decoration. -/
theorem not_isSchreierDecoration_of_circulationSubspace_le_span_singleton (G : Graphing J)
    {d : ℕ} (hd : 2 ≤ d) (o₀ : Lp ℝ 2 G.edgeMeasure)
    (hspan : G.circulationSubspace ≤ Submodule.span ℝ ({o₀} : Set (Lp ℝ 2 G.edgeMeasure))) :
    ¬ ∃ α : Fin d → J × J → ℝ, G.IsSchreierDecoration d α := by
  rintro ⟨α, hα⟩
  have _ : FiniteDimensional ℝ (Submodule.span ℝ ({o₀} : Set (Lp ℝ 2 G.edgeMeasure))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton o₀)
  let _ : FiniteDimensional ℝ G.circulationSubspace :=
    FiniteDimensional.of_injective (Submodule.inclusion hspan) (Submodule.inclusion_injective hspan)
  have hle_span : Module.finrank ℝ (Submodule.span ℝ ({o₀} : Set (Lp ℝ 2 G.edgeMeasure))) ≤ 1 := by
    by_cases h0 : o₀ = 0
    · subst h0; rw [Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · rw [finrank_span_singleton h0]
  have hle1 := (Submodule.finrank_mono hspan).trans hle_span
  have hle2 := hα.le_finrank_circulationSubspace (by omega : 1 ≤ d)
  omega

/-- **Circulation-dimension obstruction for free-group actions**: if `2 ≤ d` and
`G.circulationSubspace` has dimension at most `1`, then no essentially free pmp
`FreeGroup (Fin d)`-action generates `G`. -/
theorem not_exists_freeGroupAction_of_circulationSubspace_le_span_singleton (G : Graphing J)
    {d : ℕ} (hd : 2 ≤ d) (o₀ : Lp ℝ 2 G.edgeMeasure)
    (hspan : G.circulationSubspace ≤ Submodule.span ℝ ({o₀} : Set (Lp ℝ 2 G.edgeMeasure))) :
    ¬ ∃ (_ : MulAction (FreeGroup (Fin d)) J),
        G.GeneratesByFreeGroup d ∧ MulAction.IsEssentiallyFree (FreeGroup (Fin d)) J G.measure := by
  rintro ⟨inst, hgen, hfree⟩
  exact not_isSchreierDecoration_of_circulationSubspace_le_span_singleton G hd o₀ hspan
    ⟨G.schreierGeneratorCirc d, hgen.isSchreierDecoration_schreierGeneratorCirc hfree⟩

private lemma freeGroup_toWord_reduced_pair {α : Type*} [DecidableEq α] (w : FreeGroup α)
    {k : ℕ} (hk : k + 1 < w.toWord.length) :
    ¬ (w.toWord[k].1 = w.toWord[k + 1].1 ∧ w.toWord[k].2 = !(w.toWord[k + 1].2)) := by
  rintro ⟨h1, h2⟩
  let L := w.toWord
  have hkL : k + 1 < L.length := hk
  have hsplit : L = L.take k ++ L[k] :: L[k + 1] :: L.drop (k + 2) := by
    have h1' := List.take_concat_get' L k (by omega)
    have h2' := List.take_concat_get' L (k + 1) hkL
    have hfull := List.take_append_drop (k + 2) L
    rw [← h2', ← h1', List.append_assoc, List.append_assoc] at hfull; exact hfull.symm
  have hred : FreeGroup.reduce w.toWord =
      L.take k ++ (L[k].1, L[k].2) :: (L[k].1, !L[k].2) :: L.drop (k + 2) := by
    rw [FreeGroup.reduce_toWord]
    calc L = L.take k ++ L[k] :: L[k + 1] :: L.drop (k + 2) := hsplit
      _ = L.take k ++ (L[k].1, L[k].2) :: (L[k].1, !L[k].2) :: L.drop (k + 2) := by
        rw [show L[k + 1] = (L[k].1, !L[k].2) from
          Prod.ext h1.symm (by
            change L[k + 1].2 = !L[k].2; rw [show L[k].2 = !L[k + 1].2 from h2, Bool.not_not])]
  exact FreeGroup.reduce.not hred

/-- **Kun–Tóth treeing realization**: every `d`-element Schreier decoration on a treeing `G`
is realized `G.edgeMeasure`-a.e. by an essentially free pmp action of `FreeGroup (Fin d)`
generating `G`. -/
theorem exists_essentiallyFree_freeGroupAction_of_isSchreierDecoration (G : Graphing J) {d : ℕ}
    (htree : G.IsTreeing) {α : Fin d → J × J → ℝ} (hα : G.IsSchreierDecoration d α) :
    ∃ (_ : MulAction (FreeGroup (Fin d)) J),
      G.GeneratesByFreeGroup d ∧
      MulAction.IsEssentiallyFree (FreeGroup (Fin d)) J G.measure ∧
      ∀ i : Fin d, G.schreierGeneratorCirc d i =ᵐ[G.edgeMeasure] α i := by
  classical
  let α' : Fin d → J × J → ℝ := fun i ↦ (hα.isCirculation i).1.mk (α i)
  have hα'_meas : ∀ i, Measurable (α' i) :=
    fun i ↦ (hα.isCirculation i).1.stronglyMeasurable_mk.measurable
  have hα'_ae : ∀ i, α i =ᵐ[G.edgeMeasure] α' i := fun i ↦ (hα.isCirculation i).1.ae_eq_mk
  have hα' : G.IsSchreierDecoration d α' := by
    refine IsSchreierDecoration.of_aestronglyMeasurable G
      (fun i ↦ (hα'_meas i).aestronglyMeasurable) ?_ ?_ ?_ ?_ ?_
    · intro i
      have hsw := (⟨measurable_swap, G.edgeMeasure_map_swap⟩ :
        MeasurePreserving Prod.swap G.edgeMeasure G.edgeMeasure).quasiMeasurePreserving.ae_eq_comp
        (hα'_ae i)
      filter_upwards [hα'_ae i, hsw, (hα.isCirculation i).2.2.1] with p h1 h2 h3
      simp only [Function.comp_apply] at h2; rw [← h2, ← h1, h3]
    · exact fun i ↦ by filter_upwards [hα'_ae i, hα.2.1 i] with p h1 h2; rwa [← h1]
    · exact fun i j hij ↦ by
        filter_upwards [hα'_ae i, hα'_ae j, hα.2.2.1 hij] with p h1 h2 h3; rwa [← h1, ← h2]
    · filter_upwards [ae_all_iff.mpr hα'_ae, hα.2.2.2.1] with p hp hs
      simp_rw [← hp]; exact hs
    · filter_upwards [ae_all_iff.mpr fun i ↦ ae_forall_neighbor_of_ae_edgeMeasure G (hα'_ae i),
        hα.2.2.2.2] with x hxnb hxuniq i
      obtain ⟨⟨y₁, ⟨h1a, h1v⟩, h1u⟩, ⟨y₂, ⟨h2a, h2v⟩, h2u⟩⟩ := hxuniq i
      exact ⟨⟨y₁, ⟨h1a, (hxnb i y₁ h1a).symm.trans h1v⟩,
          fun y ⟨hya, hyv⟩ ↦ h1u y ⟨hya, (hxnb i y hya).trans hyv⟩⟩,
        ⟨y₂, ⟨h2a, (hxnb i y₂ h2a).symm.trans h2v⟩,
          fun y ⟨hya, hyv⟩ ↦ h2u y ⟨hya, (hxnb i y hya).trans hyv⟩⟩⟩
  have hae_anti : ∀ᵐ x ∂G.measure, ∀ i : Fin d, ∀ y : J, G.graph.Adj x y →
      α' i (y, x) = -α' i (x, y) := ae_all_iff.mpr fun i ↦ ae_forall_neighbor_of_ae_edgeMeasure G
    ((hα'.isCirculation i).2.2.1.mono fun _ h ↦ by simpa using h)
  have hae_val : ∀ᵐ x ∂G.measure, ∀ i : Fin d, ∀ y : J, G.graph.Adj x y →
      α' i (x, y) = 1 ∨ α' i (x, y) = -1 ∨ α' i (x, y) = 0 :=
    ae_all_iff.mpr fun i ↦ ae_forall_neighbor_of_ae_edgeMeasure G (hα'.2.1 i)
  have hP : ∀ᵐ x ∂G.measure,
      (∀ i : Fin d, (∃! y : J, G.graph.Adj x y ∧ α' i (x, y) = 1) ∧
        (∃! y : J, G.graph.Adj x y ∧ α' i (x, y) = -1)) ∧
      (∀ i : Fin d, ∀ y : J, G.graph.Adj x y → α' i (y, x) = -α' i (x, y)) ∧
      (∀ i : Fin d, ∀ y : J, G.graph.Adj x y →
        α' i (x, y) = 1 ∨ α' i (x, y) = -1 ∨ α' i (x, y) = 0) ∧
      (∀ i j : Fin d, i ≠ j → ∀ y : J, G.graph.Adj x y → α' i (x, y) = 0 ∨ α' j (x, y) = 0) ∧
      (∀ y : J, G.graph.Adj x y → (∑ i : Fin d, α' i (x, y)) = 1 ∨
        (∑ i : Fin d, α' i (x, y)) = -1) := by
    filter_upwards [hα'.2.2.2.2, hae_anti, hae_val,
      ae_forall_pair_of_ne (G := G) fun i j hij ↦
        ae_forall_neighbor_of_ae_edgeMeasure G (hα'.2.2.1 hij),
      ae_forall_neighbor_of_ae_edgeMeasure G hα'.2.2.2.1] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨X₀, hX₀_meas, hX₀_null, hX₀_prop, hX₀_inv⟩ := saturate_conull_graph_invariant G hP
  have hperm : ∀ i : Fin d, ∃ T : Equiv.Perm J, Measurable T ∧ Measurable T.symm ∧
      MeasurePreserving T G.measure G.measure ∧
      (∀ x ∈ X₀, G.graph.Adj x (T x) ∧ α' i (x, T x) = 1) ∧ (∀ x ∉ X₀, T x = x) := fun i ↦
    exists_perm_of_unique_relation G hX₀_meas hX₀_null hX₀_inv
      (G.isBorelGraph.measurableSet_adjSet.inter ((hα'_meas i) (measurableSet_singleton 1)))
      (fun _ h ↦ h.1) (fun x hx ↦ by simpa using ((hX₀_prop x hx).1 i).1) fun y hy ↦ by
        obtain ⟨x, ⟨hadj, hval⟩, hu⟩ := ((hX₀_prop y hy).1 i).2
        have hxX₀ : x ∈ X₀ := hX₀_inv hadj hy
        have h1 : α' i (x, y) = 1 := by linarith [(hX₀_prop x hxX₀).2.1 i y hadj.symm]
        refine ⟨x, ⟨hadj.symm, h1⟩, fun z hz ↦ ?_⟩
        simp only [Set.mem_inter_iff, SimpleGraph.mem_adjSet, Set.mem_preimage,
          Set.mem_singleton_iff] at hz
        have ha := (hX₀_prop y hy).2.1 i z hz.1.symm
        exact hu z ⟨hz.1.symm, by linarith [hz.2]⟩
  let T : Fin d → Equiv.Perm J := fun i ↦ (hperm i).choose
  have hT_meas : ∀ i, Measurable (T i) := fun i ↦ (hperm i).choose_spec.1
  have hT_symm_meas : ∀ i, Measurable (T i).symm := fun i ↦ (hperm i).choose_spec.2.1
  have hT_mp : ∀ i, MeasurePreserving (T i) G.measure G.measure :=
    fun i ↦ (hperm i).choose_spec.2.2.1
  have hT_mem : ∀ i, ∀ x ∈ X₀, G.graph.Adj x (T i x) ∧ α' i (x, T i x) = 1 :=
    fun i ↦ (hperm i).choose_spec.2.2.2.1
  have hT_out : ∀ i, ∀ x ∉ X₀, T i x = x := fun i ↦ (hperm i).choose_spec.2.2.2.2
  have hT_inv_mp : ∀ i, MeasurePreserving (T i).symm G.measure G.measure :=
    fun i ↦ measurePreserving_symm_of_perm G.measure (T i) (hT_symm_meas i) (hT_mp i)
  have hT_inv_mem : ∀ i, ∀ y ∈ X₀, G.graph.Adj y ((T i).symm y) ∧ α' i (y, (T i).symm y) = -1 := by
    intro i y hy
    have hy' : (T i).symm y ∈ X₀ := by
      by_contra hnot
      have heq := hT_out i ((T i).symm y) hnot
      rw [Equiv.apply_symm_apply] at heq; exact hnot (heq ▸ hy)
    obtain ⟨hadj, hval⟩ := hT_mem i ((T i).symm y) hy'
    rw [Equiv.apply_symm_apply] at hadj hval
    exact ⟨hadj.symm, by linarith [(hX₀_prop ((T i).symm y) hy').2.1 i y hadj]⟩
  let act : FreeGroup (Fin d) →* Equiv.Perm J := FreeGroup.lift T
  let instMul : MulAction (FreeGroup (Fin d)) J := MulAction.compHom J act
  have hsmul_of : ∀ (i : Fin d) (x : J), @HSMul.hSMul (FreeGroup (Fin d)) J J _
      (FreeGroup.of i) x = T i x := fun _ _ ↦ by change act (FreeGroup.of _) _ = _; simp [act]
  have hact_prop : ∀ g : FreeGroup (Fin d),
      Measurable (fun x : J ↦ @HSMul.hSMul (FreeGroup (Fin d)) J J _ g x) ∧
      MeasurePreserving (fun x : J ↦ @HSMul.hSMul (FreeGroup (Fin d)) J J _ g x)
        G.measure G.measure := fun g ↦ by
    induction g using FreeGroup.induction_on with
    | one => exact ⟨measurable_id, MeasurePreserving.id G.measure⟩
    | of i => simpa only [hsmul_of] using ⟨hT_meas i, hT_mp i⟩
    | inv_of i _ =>
      have heq : (fun x : J ↦ @HSMul.hSMul (FreeGroup (Fin d)) J J _ (FreeGroup.of i)⁻¹ x) =
          (T i).symm := by
        ext x; change (act (FreeGroup.of i)⁻¹) x = _; simp [act, Equiv.Perm.inv_def]
      rw [heq]; exact ⟨hT_symm_meas i, hT_inv_mp i⟩
    | mul g₁ g₂ ih₁ ih₂ =>
      have heq : (fun x : J ↦ @HSMul.hSMul (FreeGroup (Fin d)) J J _ (g₁ * g₂) x) =
          (fun x ↦ @HSMul.hSMul (FreeGroup (Fin d)) J J _ g₁ x) ∘
          (fun x ↦ @HSMul.hSMul (FreeGroup (Fin d)) J J _ g₂ x) := by
        ext x; simp [mul_smul]
      rw [heq]; exact ⟨ih₁.1.comp ih₂.1, ih₁.2.comp ih₂.2⟩
  have hgen : @GeneratesByFreeGroup J _ G d instMul := by
    refine ⟨⟨fun g ↦ (hact_prop g).1⟩,
      ⟨fun g _ hA ↦ (hact_prop g).2.measure_preimage hA.nullMeasurableSet⟩, ?_⟩
    filter_upwards [ae_iff.mpr hX₀_null] with x hxX₀ y
    rw [MulAction.schreierGraph_adj]
    refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, ?_⟩
    · have hyX₀ : y ∈ X₀ := hX₀_inv hadj hxX₀
      obtain ⟨i, hi⟩ : ∃ i : Fin d, α' i (x, y) ≠ 0 := by
        by_contra hno; push Not at hno
        rcases (hX₀_prop x hxX₀).2.2.2.2 y hadj with hs | hs <;> simp [hno] at hs
      rcases (hX₀_prop x hxX₀).2.2.1 i y hadj with h1 | h1 | h1
      · refine ⟨FreeGroup.of i, ⟨i, rfl⟩, Or.inl ?_⟩
        rw [hsmul_of]
        exact (((hX₀_prop x hxX₀).1 i).1.choose_spec.2 (T i x) (hT_mem i x hxX₀)).trans
          (((hX₀_prop x hxX₀).1 i).1.choose_spec.2 y ⟨hadj, h1⟩).symm
      · refine ⟨FreeGroup.of i, ⟨i, rfl⟩, Or.inr ?_⟩
        rw [hsmul_of]
        have h1' : α' i (y, x) = 1 := by linarith [(hX₀_prop y hyX₀).2.1 i x hadj.symm]
        exact (((hX₀_prop y hyX₀).1 i).1.choose_spec.2 (T i y) (hT_mem i y hyX₀)).trans
          (((hX₀_prop y hyX₀).1 i).1.choose_spec.2 x ⟨hadj.symm, h1'⟩).symm
      · exact False.elim (hi h1)
    · rintro ⟨hne, s, ⟨i, rfl⟩, h | h⟩
      · rw [← h, hsmul_of]; exact (hT_mem i x hxX₀).1
      · by_cases hyX₀ : y ∈ X₀
        · rw [← h, hsmul_of]; exact (hT_mem i y hyX₀).1.symm
        · rw [hsmul_of, hT_out i y hyX₀] at h; exact False.elim (hne h.symm)
  have hcnt : Countable (FreeGroup (Fin d)) := Function.Injective.countable
    (f := FreeGroup.toWord) fun a b h ↦ by
      rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b), h]
  have hfree : @MulAction.IsEssentiallyFree (FreeGroup (Fin d)) J _ _ instMul G.measure := by
    rw [@MulAction.isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero (FreeGroup (Fin d)) J
      _ hcnt _ instMul G.measure]
    intro w hw
    let P : List (Equiv.Perm J) := w.toWord.map fun q ↦ if q.2 then T q.1 else (T q.1).symm
    let R := w.toWord.reverse
    let step : Fin P.length → Equiv.Perm J := fun i ↦ P.reverse[i.val]'(by simp)
    have hP_ne : P ≠ [] := fun h ↦
      hw (FreeGroup.toWord_eq_nil_iff.mp (List.map_eq_nil_iff.mp h))
    have hstep_def : ∀ {j : ℕ} (hj : j < P.length),
        step ⟨j, hj⟩ =
          if (R[j]'(by simpa [R, P] using hj)).2 then
            T (R[j]'(by simpa [R, P] using hj)).1
          else (T (R[j]'(by simpa [R, P] using hj)).1).symm := fun hj ↦ by
      dsimp [step, P]; simp only [← List.map_reverse, List.getElem_map]; rfl
    have hmp_step : ∀ k : Fin P.length, MeasurePreserving (step k) G.measure G.measure := fun k ↦ by
      rw [show step k = step ⟨k.val, k.isLt⟩ from rfl, hstep_def k.isLt]
      split_ifs <;> [exact hT_mp _; exact hT_inv_mp _]
    have hwalk_X₀ : ∀ x ∈ X₀, ∀ k ≤ P.length, prefixWalk P.length step x k ∈ X₀ := by
      intro x hx k hk; induction k with
      | zero => exact hx
      | succ k ih =>
        rw [prefixWalk_succ step x hk]; have hkX₀ := ih (by omega)
        rw [hstep_def hk]
        split_ifs
        · exact hX₀_inv (hT_mem _ _ hkX₀).1 hkX₀
        · exact hX₀_inv (hT_inv_mem _ _ hkX₀).1 hkX₀
    have hadj_step : ∀ x ∈ X₀, ∀ k : Fin P.length,
        G.graph.Adj (prefixWalk P.length step x k.val) (prefixWalk P.length step x (k.val +
            1)) := by
      intro x hx k; have hkX₀ := hwalk_X₀ x hx k.val k.isLt.le
      rw [prefixWalk_succ step x k.isLt, hstep_def k.isLt]
      split_ifs <;> [exact (hT_mem _ _ hkX₀).1; exact (hT_inv_mem _ _ hkX₀).1]
    have hnb_step : ∀ x ∈ X₀, ∀ k : ℕ, k + 2 ≤ P.length →
        prefixWalk P.length step x k ≠ prefixWalk P.length step x (k + 2) := by
      intro x hx k hk hloop
      let v := prefixWalk P.length step x k; let u := prefixWalk P.length step x (k + 1)
      have hvX₀ : v ∈ X₀ := hwalk_X₀ x hx k (by omega)
      have huX₀ : u ∈ X₀ := hwalk_X₀ x hx (k + 1) (by omega)
      have huv_adj : G.graph.Adj u v := (hadj_step x hx ⟨k, by omega⟩).symm
      have hu_eq : u = step ⟨k, by omega⟩ v := prefixWalk_succ step x (by omega)
      have hv_eq : v = step ⟨k + 1, hk⟩ u := hloop.trans (prefixWalk_succ step x hk)
      have hkW : k + 2 ≤ w.toWord.length := by simpa [P] using hk
      have hkR : k + 1 < R.length := by
        simp only [R, List.length_reverse]
        exact Nat.lt_of_succ_le hkW
      let q₁ := R[k]; let q₂ := R[k + 1]
      have hval1 : α' q₁.1 (u, v) = if q₁.2 then -1 else 1 := by
        rw [hstep_def (by omega)] at hu_eq
        change u = (if q₁.2 then T q₁.1 else (T q₁.1).symm) v at hu_eq
        by_cases hq1 : q₁.2
        · simp only [hq1, ↓reduceIte] at hu_eq ⊢
          have h1 := (hT_mem q₁.1 v hvX₀).2; rw [← hu_eq] at h1
          linarith [(hX₀_prop v hvX₀).2.1 q₁.1 u huv_adj.symm]
        · simp only [eq_false hq1, ↓reduceIte] at hu_eq ⊢
          have h1 := (hT_inv_mem q₁.1 v hvX₀).2; rw [← hu_eq] at h1
          linarith [(hX₀_prop v hvX₀).2.1 q₁.1 u huv_adj.symm]
      have hval2 : α' q₂.1 (u, v) = if q₂.2 then 1 else -1 := by
        rw [hstep_def hk] at hv_eq
        change v = (if q₂.2 then T q₂.1 else (T q₂.1).symm) u at hv_eq
        by_cases hq2 : q₂.2
        · simp only [hq2, ↓reduceIte] at hv_eq ⊢
          have h2 := (hT_mem q₂.1 u huX₀).2; rw [← hv_eq] at h2; exact h2
        · simp only [eq_false hq2, ↓reduceIte] at hv_eq ⊢
          have h2 := (hT_inv_mem q₂.1 u huX₀).2; rw [← hv_eq] at h2; exact h2
      by_cases hij : q₁.1 = q₂.1
      · have hj1 : w.toWord.length - 1 - (k + 1) + 1 < w.toWord.length := by omega
        have hred := freeGroup_toWord_reduced_pair w hj1
        have hq1e : q₁ = w.toWord[w.toWord.length - 1 - (k + 1) + 1] := by
          dsimp [q₁, R]; rw [List.getElem_reverse]; congr 1; omega
        have hq2e : q₂ = w.toWord[w.toWord.length - 1 - (k + 1)] := by
          dsimp [q₂, R]; rw [List.getElem_reverse]
        rw [← hq1e, ← hq2e] at hred
        have hb : q₁.2 = q₂.2 := by revert hred; cases q₁.2 <;> cases q₂.2 <;> simp [hij]
        rw [hij, hb] at hval1
        by_cases hq : q₂.2
        · simp only [hq, ↓reduceIte] at hval1 hval2; linarith
        · simp only [eq_false hq, ↓reduceIte] at hval1 hval2; linarith
      · rcases (hX₀_prop u huX₀).2.2.2.1 q₁.1 q₂.1 hij v huv_adj with h0 | h0
        · rw [h0] at hval1; by_cases hq : q₁.2 <;> simp [hq] at hval1
        · rw [h0] at hval2; by_cases hq : q₂.2 <;> simp [hq] at hval2
    have hfix_eq : @MulAction.fixedBy (FreeGroup (Fin d)) J _ instMul w =
        {x : J | P.prod x = x} := by
      ext x; change act w x = x ↔ _
      have hwact : act w = P.prod := by
        conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
        dsimp [act]; congr 1
        refine List.map_congr_left fun q _ ↦ ?_; cases q.2 <;> simp [Equiv.Perm.inv_def]
      rw [hwact]; rfl
    rw [hfix_eq]
    exact measure_fixedBy_permList_eq_zero G htree hX₀_null P hP_ne hmp_step hadj_step hnb_step
  refine ⟨instMul, hgen, hfree, fun i ↦ ?_⟩
  refine EventuallyEq.trans (ae_edgeMeasure_of_ae_forall_neighbor G
    (P := fun p ↦ @schreierGeneratorCirc J _ G d instMul i p = α' i p) ?_) (hα'_ae i).symm
  filter_upwards [ae_iff.mpr hX₀_null] with x hxX₀ y hadj
  have hyX₀ : y ∈ X₀ := hX₀_inv hadj hxX₀
  simp only [schreierGeneratorCirc_def, SimpleGraph.mem_adjSet, hadj, ↓reduceIte, hsmul_of]
  rcases (hX₀_prop x hxX₀).2.2.1 i y hadj with hv | hv | hv
  · have heq : T i x = y :=
      (((hX₀_prop x hxX₀).1 i).1.choose_spec.2 (T i x) (hT_mem i x hxX₀)).trans
        (((hX₀_prop x hxX₀).1 i).1.choose_spec.2 y ⟨hadj, hv⟩).symm
    have hne : T i y ≠ x := fun h ↦ by
      have h1 := (hT_mem i y hyX₀).2; rw [h] at h1
      linarith [(hX₀_prop x hxX₀).2.1 i y hadj, hv]
    simp [heq, hne, hv]
  · have h1y : α' i (y, x) = 1 := by linarith [(hX₀_prop x hxX₀).2.1 i y hadj]
    have heq : T i y = x :=
      (((hX₀_prop y hyX₀).1 i).1.choose_spec.2 (T i y) (hT_mem i y hyX₀)).trans
        (((hX₀_prop y hyX₀).1 i).1.choose_spec.2 x ⟨hadj.symm, h1y⟩).symm
    have hne : T i x ≠ y := fun h ↦ by
      have h1 := (hT_mem i x hxX₀).2; rw [h] at h1; linarith
    simp [heq, hne, hv]
  · have hne1 : T i x ≠ y := fun h ↦ by have h1 := (hT_mem i x hxX₀).2; rw [h] at h1; linarith
    have hne2 : T i y ≠ x := fun h ↦ by
      have h1 := (hT_mem i y hyX₀).2; rw [h] at h1
      linarith [(hX₀_prop x hxX₀).2.1 i y hadj, hv]
    simp [hne1, hne2, hv]

end SchreierDecorations

end Graphing

end SimpleGraph
