/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPair

import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.OverlapCoincidence
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.PisotNativeBridge
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativePerronExistence
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds for the balanced-pair algorithm

For a fixed pair, inflate both rows by a common number of steps so that every
upper parent has a positioned match somewhere inside its image. Equality of
population vectors gives a balanced cut. No irreducible factor can straddle
such a cut, so two maximal parent images bound its length.
-/

open _root_.SymbolicDynamics.Substitution
open PaperLib.Pisot.Native PaperLib.Pisot.Bridge

namespace PaperLib.SymbolicDynamics.Substitution

section Words

variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem perm_decompose_append {v w p q : List α} (h : v.Perm w) (g : p.Perm q) :
    decomposeBalancedPair (v ++ p, w ++ q) =
      decomposeBalancedPair (v, w) ++ decomposeBalancedPair (p, q) := by
  by_cases hv : v = []
  · have hw : w = [] := List.length_eq_zero_iff.mp (h.length_eq.symm.trans (by simp [hv]))
    subst v w
    rw [decomposeBalancedPair_of_not_isBalancedPair
      (p := ([], [])) (fun ha ↦ ha.1 rfl)]
    rfl
  by_cases hp : p = []
  · have hq : q = [] := List.length_eq_zero_iff.mp (g.length_eq.symm.trans (by simp [hp]))
    subst p q
    rw [decomposeBalancedPair_of_not_isBalancedPair
      (p := ([], [])) (fun ha ↦ ha.1 rfl)]
    simp
  exact decomposeBalancedPair_append (p := (v, w)) (q := (p, q))
    ⟨hv, fun (hw : w = []) ↦ hv (List.length_eq_zero_iff.mp (h.length_eq.trans (by simp [hw]))),
      List.perm_iff_count.mp h⟩
    ⟨hp, fun (hq : q = []) ↦ hp (List.length_eq_zero_iff.mp (g.length_eq.trans (by simp [hq]))),
      List.perm_iff_count.mp g⟩

private theorem match_mem_decomposition {v w p q : List α} (a : α)
    (h : v.Perm w) (g : (v ++ a :: p).Perm (w ++ a :: q)) :
    ([a], [a]) ∈ decomposeBalancedPair (v ++ a :: p, w ++ a :: q) := by
  have ht : p.Perm q := by
    apply List.perm_iff_count.mpr
    intro b
    have he := List.perm_iff_count.mp g b
    simp only [List.count_append, List.count_cons, List.perm_iff_count.mp h b] at he
    omega
  have hc : IsCoincidence ([a], [a]) := ⟨a, rfl⟩
  rw [perm_decompose_append h (ht.cons a)]
  apply List.mem_append_right
  change _ ∈ decomposeBalancedPair ([a] ++ p, [a] ++ q)
  rw [perm_decompose_append (List.Perm.refl [a]) ht,
    decomposeBalancedPair_of_isIrreducibleBalancedPair hc.isIrreducibleBalancedPair]
  exact List.mem_append_left _ (List.mem_singleton_self _)

private theorem prefix_before_factor {v w : List α} {q : List α × List α}
    (hp : IsBalancedPair (v, w)) (hq : q ∈ decomposeBalancedPair (v, w)) :
    ∃ x y s t : List α, v = x ++ (q.1 ++ s) ∧ w = y ++ (q.2 ++ t) ∧ x.Perm y := by
  obtain ⟨hirr, hf, hs⟩ := decomposeBalancedPair_spec hp
  obtain ⟨l, r, he⟩ := List.append_of_mem hq
  have hperm (L : List (List α × List α))
      (h : ∀ a ∈ L, IsIrreducibleBalancedPair a) :
      (L.flatMap Prod.fst).Perm (L.flatMap Prod.snd) := by
    induction L with
    | nil => exact List.Perm.refl _
    | cons a t ih =>
      exact (h a (List.mem_cons_self ..)).1.perm.append
        (ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)))
  refine ⟨_, _, r.flatMap Prod.fst, r.flatMap Prod.snd, ?_, ?_,
    hperm l (fun a ha ↦ hirr a (he.symm ▸ List.mem_append_left _ ha))⟩
  · simpa only [he, List.flatMap_append, List.flatMap_cons] using hf.symm
  · simpa only [he, List.flatMap_append, List.flatMap_cons] using hs.symm

omit [Fintype α] in
private theorem no_interior_cut {q : List α × List α} (hq : IsIrreducibleBalancedPair q)
    {x y s t : List α} (hxy : x.Perm y) {k : ℕ}
    (hcut : ((x ++ (q.1 ++ s)).take k).Perm ((y ++ (q.2 ++ t)).take k))
    (hlo : x.length < k) (hhi : k < x.length + q.1.length) : False := by
  let n := k - x.length
  have hn : 0 < n := by dsimp [n]; omega
  have hn' : n < q.1.length := by dsimp [n]; omega
  have ht (x a b : List α) (he : k = x.length + n) (hb : n ≤ a.length) :
      (x ++ (a ++ b)).take k = x ++ a.take n := by
    rw [he, List.take_append, Nat.add_sub_cancel_left, List.take_append_of_le_length hb,
      List.take_of_length_le (by omega)]
  have hl := hq.1.length_eq
  have hlen := hxy.length_eq
  rw [ht x q.1 s (by dsimp [n]; omega) hn'.le,
      ht y q.2 t (by dsimp [n]; omega) (by omega)] at hcut
  apply (isIrreducibleBalancedPair_iff_no_proper_prefix.mp hq).2 n hn hn'
  refine ⟨List.ne_nil_of_length_pos (by simp; omega),
    List.ne_nil_of_length_pos (by simp; omega), fun a ↦ ?_⟩
  have ha := List.perm_iff_count.mp hcut a
  simp only [List.count_append, List.perm_iff_count.mp hxy a] at ha
  exact Nat.add_left_cancel ha

end Words

section Inflation

variable {n : ℕ} [AlphabetSize n]

private theorem pop_perm {x y : Word} (h : population x = population y) : x.Perm y := by
  apply List.perm_iff_count.mpr
  intro a
  have ha := congrFun h a
  rw [population_apply_count, population_apply_count] at ha
  exact_mod_cast ha

private theorem iter_cons (σ : Substitution) (m : ℕ) (a : Letter) (w : Word) :
    iterWord σ m (a :: w) = iterWord σ m [a] ++ iterWord σ m w :=
  iterWord_append σ m [a] w

private theorem iter_add (σ : Substitution) (m k : ℕ) (w : Word) :
    iterWord σ (m + k) w = iterWord σ m (iterWord σ k w) := by
  simp only [native_iterWord_eq, Function.iterate_add_apply]

private theorem height_nonneg {ℓ : Letter → ℝ} (h : ∀ i, 0 < ℓ i) (w : Word) :
    0 ≤ physicalHeight ℓ (population w) := by
  induction w with
  | nil => simp [population_nil]
  | cons i w ih =>
    rw [population_cons, map_add, physicalHeight_step]
    exact add_nonneg (h i).le ih

private theorem covering_tile {ℓ : Letter → ℝ}
    (w : Word) (t : ℝ) (ht : 0 ≤ t) (hw : t < physicalHeight ℓ (population w)) :
    ∃ (q : Word) (j : Letter) (s : Word), w = q ++ j :: s ∧
      physicalHeight ℓ (population q) ≤ t ∧ t < physicalHeight ℓ (population q) + ℓ j := by
  induction w generalizing t with
  | nil =>
    rw [population_nil, map_zero] at hw
    exact (not_lt_of_ge ht hw).elim
  | cons i w ih =>
    rw [population_cons, map_add, physicalHeight_step] at hw
    by_cases hi : t < ℓ i
    · exact ⟨[], i, w, rfl, by simpa [population_nil] using ht, by simpa [population_nil]⟩
    obtain ⟨q, j, s, he, hq, hj⟩ := ih (t - ℓ i) (by linarith) (by linarith)
    refine ⟨i :: q, j, s, by rw [he]; rfl, ?_⟩
    rw [population_cons, map_add, physicalHeight_step]
    constructor <;> linarith

private def MatchesAt (σ : Substitution) (m : ℕ) (i j : Letter) (z : Population) : Prop :=
  ∃ (x y : Word) (a : Letter) (s t : Word),
    iterWord σ m [i] = x ++ a :: s ∧ iterWord σ m [j] = y ++ a :: t ∧
    population x = (pushPopulation σ)^[m] z + population y

private theorem matches_succ {σ : Substitution} (hσ : IsNonErasing σ) {m : ℕ}
    {i j : Letter} {z : Population} (h : MatchesAt σ m i j z) : MatchesAt σ (m + 1) i j z := by
  obtain ⟨x, y, a, s, t, hx, hy, he⟩ := h
  obtain ⟨b, r, hb⟩ := List.exists_cons_of_ne_nil (hσ a)
  refine ⟨substitute σ x, substitute σ y, b, r ++ substitute σ s, r ++ substitute σ t, ?_, ?_, ?_⟩
  · simp [iterWord_succ, hx, substitute_def, hb]
  · simp [iterWord_succ, hy, substitute_def, hb]
  · rw [population_substitute, population_substitute, he, map_add,
      Function.iterate_succ_apply']

private theorem uniform_depth [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hσ : IsNonErasing σ)
    (hp : PaperLib.Pisot.Native.IsPrimitive σ)
    (hP : PaperLib.Pisot.Native.IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (D : Set Population) (hD : D.Finite) :
    ∃ m : ℕ, ∀ i j z, z ∈ D → PositiveParentOverlap ℓ i j z → MatchesAt σ m i j z := by
  classical
  let : Fintype D := hD.fintype
  have each (t : Letter × Letter × D) :
      ∃ k : ℕ, PositiveParentOverlap ℓ t.1 t.2.1 t.2.2 → MatchesAt σ k t.1 t.2.1 t.2.2 := by
    by_cases h : PositiveParentOverlap ℓ t.1 t.2.1 t.2.2
    · obtain ⟨k, ⟨v, a⟩, h₁, h₂⟩ := exists_common_descendant_of_overlap σ β ℓ hp hP hl _ _ _ h
      obtain ⟨x, r, hx, he⟩ := (mem_occurrences_iff ..).mp h₁
      obtain ⟨y, s, hy, hf⟩ := (mem_occurrences_iff ..).mp h₂
      rw [zero_add] at he
      exact ⟨k, fun _ ↦ ⟨x, y, a, r, s, hx, hy, he.symm.trans hf⟩⟩
    exact ⟨0, fun ho ↦ (h ho).elim⟩
  choose k hk using each
  refine ⟨Finset.univ.sup k, ?_⟩
  intro i j z hz ho
  let t : Letter × Letter × D := (i, j, ⟨z, hz⟩)
  have h : k t ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ t)
  suffices ∀ l, k t ≤ l → MatchesAt σ l i j z from this _ h
  intro l hl
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction r with
  | zero => exact hk t ho
  | succ r ih => exact matches_succ hσ ih

private theorem next_parent (σ : Substitution) (m B : ℕ)
    (hB : ∀ i, (iterWord σ m [i]).length ≤ B) (w : Word) (k : ℕ)
    (hw : k + B < (iterWord σ m w).length) :
    ∃ (p : Word) (i : Letter) (r : Word), w = p ++ i :: r ∧
      k ≤ (iterWord σ m p).length ∧ (iterWord σ m p).length ≤ k + B := by
  have he : iterWord σ m [] = [] := by rw [native_iterWord_eq, applyWord_iterate_nil]
  induction w generalizing k with
  | nil => simp [he] at hw
  | cons i w ih =>
    rw [iter_cons, List.length_append] at hw
    by_cases hk : k = 0
    · exact ⟨[], i, w, rfl, by simp [hk], by simp [he]⟩
    let l := (iterWord σ m [i]).length
    have hl : l ≤ B := hB i
    by_cases hkl : k ≤ l
    · cases w with
      | nil => rw [he, List.length_nil] at hw; omega
      | cons j t => exact ⟨[i], j, t, rfl, hkl, hl.trans (by omega)⟩
    obtain ⟨p, j, r, hp, h₁, h₂⟩ := ih (k - l) (by dsimp [l] at *; omega)
    refine ⟨i :: p, j, r, by rw [hp]; rfl, ?_⟩
    rw [iter_cons, List.length_append]
    dsimp [l] at *
    omega

private theorem inside_parent (σ : Substitution) (m : ℕ) (ℓ : Letter → ℝ)
    (hl : ∀ i, 0 < ℓ i) (v w : Word) (hvw : population v = population w)
    (h : ∀ (p q : Word) (i j : Letter) (r s : Word), v = p ++ i :: r → w = q ++ j :: s →
      PositiveParentOverlap ℓ i j (population q - population p) →
      MatchesAt σ m i j (population q - population p))
    (p : Word) (i : Letter) (r : Word) (hv : v = p ++ i :: r) :
    ∃ (x y : Word) (a : Letter) (s t : Word),
      iterWord σ m v = x ++ a :: s ∧ iterWord σ m w = y ++ a :: t ∧ x.Perm y ∧
      (iterWord σ m p).length ≤ x.length ∧
      x.length < (iterWord σ m p).length + (iterWord σ m [i]).length := by
  have ht : physicalHeight ℓ (population p) < physicalHeight ℓ (population w) := by
    rw [← hvw, hv, population_append, population_cons, map_add, map_add, physicalHeight_step]
    linarith [hl i, height_nonneg hl r]
  obtain ⟨q, j, u, hw, hq, hj⟩ := covering_tile w _ (height_nonneg hl p) ht
  let z := population q - population p
  have hle : physicalHeight ℓ z ≤ 0 := by dsimp [z]; rw [map_sub]; linarith
  have hpos : 0 < physicalHeight ℓ z + ℓ j := by dsimp [z]; rw [map_sub]; linarith
  have ho : PositiveParentOverlap ℓ i j z :=
    ⟨0, min (ℓ i) (physicalHeight ℓ z + ℓ j), lt_min (hl i) hpos, le_rfl,
      min_le_left _ _, hle, min_le_right _ _⟩
  obtain ⟨x, y, a, s, t, hx, hy, he⟩ := h p q i j r u hv hw ho
  refine ⟨iterWord σ m p ++ x, iterWord σ m q ++ y, a, s ++ iterWord σ m r,
    t ++ iterWord σ m u, ?_, ?_, pop_perm ?_, ?_, ?_⟩
  · rw [hv, iterWord_append, iter_cons, hx]; simp only [List.append_assoc, List.cons_append]
  · rw [hw, iterWord_append, iter_cons, hy]; simp only [List.append_assoc, List.cons_append]
  · rw [population_append, population_append, population_iterWord, population_iterWord, he,
      ← add_assoc, ← iterate_pushPopulation_add, add_sub_cancel]
  · simp
  · rw [hx]; simp

private theorem bounded_and_matching [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : PaperLib.Pisot.Native.IsPrimitive σ)
    (hP : PaperLib.Pisot.Native.IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (hσ : IsNonErasing σ) (v w : Word) (hb : IsBalancedPair (v, w)) :
    (∃ B : ℕ, ∀ k : ℕ, ∀ q ∈ decomposeBalancedPair (iterWord σ k v, iterWord σ k w),
      q.1.length ≤ B) ∧
    ∃ k : ℕ, ∃ q ∈ decomposeBalancedPair (iterWord σ k v, iterWord σ k w), IsCoincidence q := by
  classical
  let R := ∑ i, ℓ i
  have hR (i : Letter) : ℓ i ≤ R :=
    Finset.single_le_sum (f := ℓ) (fun j _ ↦ (hl.1 j).le) (Finset.mem_univ i)
  obtain ⟨D, hD, hd⟩ := finite_prefix_offsets σ β ℓ hp hP hl v w R
  obtain ⟨m, hm⟩ := uniform_depth σ β ℓ hσ hp hP hl D hD
  let B := Finset.univ.sup (fun i ↦ (iterWord σ m [i]).length)
  have hB (i : Letter) : (iterWord σ m [i]).length ≤ B :=
    Finset.le_sup (f := fun a ↦ (iterWord σ m [a]).length) (Finset.mem_univ i)
  have hBpos : 0 < B := by
    apply lt_of_lt_of_le _ (hB 0)
    rw [native_iterWord_eq]
    exact List.length_pos_of_ne_nil (hσ.applyWord_iterate_ne_nil m (List.cons_ne_nil 0 []))
  have balanced (k : ℕ) : IsBalancedPair (iterWord σ k v, iterWord σ k w) := by
    rw [native_iterWord_eq, native_iterWord_eq, ← mapPair_iterate σ k (v, w)]
    induction k with
    | zero => exact hb
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.mapPair hσ
  have matchAt (k : ℕ) (p : Word) (i : Letter) (r : Word) (hv : iterWord σ k v = p ++ i :: r) :
      ∃ (x y : Word) (a : Letter) (s t : Word),
        iterWord σ (m + k) v = x ++ a :: s ∧ iterWord σ (m + k) w = y ++ a :: t ∧
        x.Perm y ∧ (iterWord σ m p).length ≤ x.length ∧
        x.length < (iterWord σ m p).length + (iterWord σ m [i]).length := by
    rw [iter_add, iter_add]
    refine inside_parent σ m ℓ hl.1 _ _ ?_ ?_ p i r hv
    · ext a
      rw [population_apply_count, population_apply_count]
      exact_mod_cast (balanced k).2.2 a
    intro x y a b s t hx hy ho
    apply hm _ _ _ (hd k x y a b s t hx hy ?_) ho
    obtain ⟨c, d, hcd, hc, hda, hzc, hdz⟩ := ho
    exact abs_le.mpr ⟨by linarith [hR b], by linarith [hR a]⟩
  constructor
  · let A := (Finset.range m).sup (fun k ↦ (iterWord σ k v).length)
    refine ⟨max A (2 * B), ?_⟩
    intro l q hq
    obtain ⟨x, y, s, t, hx, hy, hxy⟩ := prefix_before_factor (balanced l) hq
    by_cases hlm : l < m
    · apply le_max_of_le_left
      have hle : (iterWord σ l v).length ≤ A :=
        Finset.le_sup (f := fun k ↦ (iterWord σ k v).length) (Finset.mem_range.mpr hlm)
      rw [hx, List.length_append, List.length_append] at hle
      omega
    apply le_max_of_le_right
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlm)
    by_contra! hlong
    have hlen : x.length + 1 + B < (iterWord σ m (iterWord σ k v)).length := by
      rw [← iter_add, hx, List.length_append, List.length_append]
      omega
    obtain ⟨p, i, r, hv, hlo, hhi⟩ := next_parent σ m B hB _ _ hlen
    obtain ⟨u, z, a, s', t', hu, hz, huz, hu₁, hu₂⟩ := matchAt k p i r hv
    have hcut : ((iterWord σ (m + k) v).take u.length).Perm
        ((iterWord σ (m + k) w).take u.length) := by
      rw [hu, hz, List.take_left, huz.length_eq, List.take_left]
      exact huz
    rw [hx, hy] at hcut
    exact no_interior_cut ((decomposeBalancedPair_spec (balanced _)).1 q hq) hxy hcut
      (by omega) (by have := hB i; omega)
  · obtain ⟨i, r, hv⟩ := List.exists_cons_of_ne_nil hb.1
    obtain ⟨x, y, a, s, t, hx, hy, hxy, _, _⟩ := matchAt 0 [] i r hv
    have h := (balanced (m + 0)).perm
    change (iterWord σ (m + 0) v).Perm (iterWord σ (m + 0) w) at h
    rw [hx, hy] at h
    refine ⟨m + 0, ([a], [a]), ?_, a, rfl⟩
    rw [hx, hy]
    exact match_mem_decomposition a hxy h

end Inflation

/-- On a nontrivial numbered alphabet, the irreducible factors generated by any balanced
seed have bounded lengths, and an iterate has a singleton coincidence. -/
public theorem bounded_lifts_of_isIrreduciblePisot (n : ℕ) (hn : 2 ≤ n) (σ : Fin n → List (Fin n))
    (hσ : _root_.SymbolicDynamics.Substitution.IsIrreduciblePisot σ)
    (p : List (Fin n) × List (Fin n)) (hp : IsBalancedPair p) :
    (∃ B : ℕ, ∀ k : ℕ, ∀ q ∈ decomposeBalancedPair ((mapPair σ)^[k] p), q.1.length ≤ B) ∧
    ∃ k : ℕ, ∃ q ∈ decomposeBalancedPair ((mapPair σ)^[k] p), IsCoincidence q := by
  let : AlphabetSize n := ⟨by omega⟩
  let : Nat.AtLeastTwo n := ⟨hn⟩
  obtain ⟨β, hP⟩ := native_pisot_data hσ
  have hprim := native_primitive hσ
  obtain ⟨ℓ, hl⟩ := exists_native_perron_length σ β hprim hP
  simp only [mapPair_iterate, ← native_iterWord_eq]
  exact bounded_and_matching σ β ℓ hprim hP hl hσ.isPrimitive.isNonErasing p.1 p.2 hp

end PaperLib.SymbolicDynamics.Substitution
