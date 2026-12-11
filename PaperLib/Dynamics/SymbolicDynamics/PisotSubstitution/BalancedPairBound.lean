/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPair

import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.OverlapCoincidence
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.PisotNativeBridge
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativePerronExistence
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds for the balanced-pair algorithm

Let `σ` be an irreducible Pisot substitution on a finite alphabet. For any balanced pair of
words, the lengths of the irreducible factors of all its iterates are uniformly bounded.
At least one iterate contains a pair of identical single letters in its decomposition.

After a fixed number of inflation steps every upper parent contains a positioned match.
Equality of population vectors gives a balanced cut, which no irreducible factor can cross.
Twice the longest parent image therefore bounds the lengths at all subsequent levels.

## Main results

* `exists_length_bound_and_coincidence_of_isIrreduciblePisot` gives the uniform length bound
  and the existence of a coincidence for each balanced seed.

## References

The following sources describe the classical criterion relating coincidence to pure
discrete spectrum.

* M. Hollander and B. Solomyak, *Two-symbol Pisot substitutions have pure discrete spectrum*,
  Ergodic Theory Dynam. Systems **23** (2003), no. 2, 533–540. DOI 10.1017/S0143385702001384.
* S. Akiyama, M. Barge, V. Berthé, J.-Y. Lee and A. Siegel, *On the Pisot Substitution
  Conjecture*, in *Mathematics of Aperiodic Order*, Progr. Math. **309** (2015), 33–72,
  Theorem 5.3. DOI 10.1007/978-3-0348-0903-0_2.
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
      (p := ([], [])) (fun ⟨ha, _, _⟩ ↦ ha rfl)]
    rfl
  by_cases hp : p = []
  · have hq : q = [] := List.length_eq_zero_iff.mp (g.length_eq.symm.trans (by simp [hp]))
    subst p q
    rw [decomposeBalancedPair_of_not_isBalancedPair
      (p := ([], [])) (fun ⟨ha, _, _⟩ ↦ ha rfl)]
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
  rw [← List.singleton_append (l := p), ← List.singleton_append (l := q),
    perm_decompose_append (List.Perm.refl [a]) ht,
    decomposeBalancedPair_of_isIrreducibleBalancedPair hc.isIrreducibleBalancedPair]
  exact List.mem_append_left _ (List.mem_singleton_self _)

private theorem prefix_before_factor {v w : List α} {q : List α × List α}
    (hp : IsBalancedPair (v, w)) (hq : q ∈ decomposeBalancedPair (v, w)) :
    ∃ x y s t : List α, v = x ++ (q.fst ++ s) ∧ w = y ++ (q.snd ++ t) ∧ x.Perm y := by
  obtain ⟨hirr, hf, hs⟩ := decomposeBalancedPair_spec hp
  obtain ⟨l, r, he⟩ := List.append_of_mem hq
  have hperm (L : List (List α × List α))
      (h : ∀ a ∈ L, IsIrreducibleBalancedPair a) :
      (L.flatMap Prod.fst).Perm (L.flatMap Prod.snd) := by
    induction L with
    | nil => exact List.Perm.refl _
    | cons a t ih =>
      exact (h a (List.mem_cons_self ..)).isBalancedPair.perm.append
        (ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)))
  refine ⟨_, _, r.flatMap Prod.fst, r.flatMap Prod.snd, ?_, ?_,
    hperm l (fun a ha ↦ hirr a (he.symm ▸ List.mem_append_left _ ha))⟩
  · simpa only [he, List.flatMap_append, List.flatMap_cons] using hf.symm
  · simpa only [he, List.flatMap_append, List.flatMap_cons] using hs.symm

omit [Fintype α] in
private theorem no_interior_cut {q : List α × List α} (hq : IsIrreducibleBalancedPair q)
    {x y s t : List α} (hxy : x.Perm y) {k : ℕ}
    (hcut : ((x ++ (q.fst ++ s)).take k).Perm ((y ++ (q.snd ++ t)).take k))
    (hlo : x.length < k) (hhi : k < x.length + q.fst.length) : False := by
  let n := k - x.length
  have hn : 0 < n := by dsimp only [n]; omega
  have hn' : n < q.fst.length := by dsimp only [n]; omega
  have ht (x a b : List α) (he : k = x.length + n) (hb : n ≤ a.length) :
      (x ++ (a ++ b)).take k = x ++ a.take n := by
    rw [he, List.take_append, Nat.add_sub_cancel_left, List.take_append_of_le_length hb,
      List.take_of_length_le (by omega)]
  have hl := hq.isBalancedPair.length_eq
  have hlen := hxy.length_eq
  rw [ht x q.fst s (by dsimp only [n]; omega) hn'.le,
      ht y q.snd t (by dsimp only [n]; omega) (by omega)] at hcut
  obtain ⟨_, hprefix⟩ := isIrreducibleBalancedPair_iff_no_proper_prefix.mp hq
  apply hprefix n hn hn'
  refine ⟨List.ne_nil_of_length_pos (by simp only [List.length_take]; omega),
    List.ne_nil_of_length_pos (by simp only [List.length_take]; omega), fun a ↦ ?_⟩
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

private theorem uniform_depth
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hσ : IsNonErasing σ)
    (hp : PaperLib.Pisot.Native.IsPrimitive σ)
    (hP : PaperLib.Pisot.Native.IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (D : Set Population) (hD : D.Finite) :
    ∃ m : ℕ, ∀ i j z, z ∈ D → PositiveParentOverlap ℓ i j z → MatchesAt σ m i j z := by
  classical
  let : Fintype D := hD.fintype
  have each (i j : Letter) (z : D) :
      ∃ k : ℕ, PositiveParentOverlap ℓ i j z → MatchesAt σ k i j z := by
    by_cases h : PositiveParentOverlap ℓ i j z
    · obtain ⟨k, ⟨v, a⟩, h₁, h₂⟩ := exists_common_descendant_of_overlap σ β ℓ hp hP hl _ _ _ h
      obtain ⟨x, r, hx, he⟩ := (mem_occurrences_iff ..).mp h₁
      obtain ⟨y, s, hy, hf⟩ := (mem_occurrences_iff ..).mp h₂
      rw [zero_add] at he
      exact ⟨k, fun _ ↦ ⟨x, y, a, r, s, hx, hy, he.symm.trans hf⟩⟩
    exact ⟨0, fun ho ↦ (h ho).elim⟩
  choose k hk using each
  let depth : Letter × Letter × D → ℕ := fun (i, j, z) ↦ k i j z
  refine ⟨Finset.univ.sup depth, ?_⟩
  intro i j z hz ho
  let d : D := ⟨z, hz⟩
  have h : k i j d ≤ Finset.univ.sup depth :=
    Finset.le_sup (f := depth) (Finset.mem_univ (i, j, d))
  suffices ∀ l, k i j d ≤ l → MatchesAt σ l i j z from this _ h
  intro l hl
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction r with
  | zero => exact hk i j d ho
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
    obtain ⟨p, j, r, hp, h₁, h₂⟩ := ih (k - l) (by dsimp only [l] at *; omega)
    refine ⟨i :: p, j, r, by rw [hp]; rfl, ?_⟩
    rw [iter_cons, List.length_append]
    dsimp only [l] at *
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
  have hle : physicalHeight ℓ z ≤ 0 := by dsimp only [z]; rw [map_sub]; linarith
  have hpos : 0 < physicalHeight ℓ z + ℓ j := by dsimp only [z]; rw [map_sub]; linarith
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

-- The same inflation depth works for every parent at every level.
private def MatchesEveryParent (σ : Substitution) (v w : Word) (m : ℕ) : Prop :=
  ∀ (k : ℕ) (p : Word) (i : Letter) (r : Word), iterWord σ k v = p ++ i :: r →
    ∃ (x y : Word) (a : Letter) (s t : Word),
      iterWord σ (m + k) v = x ++ a :: s ∧ iterWord σ (m + k) w = y ++ a :: t ∧
      x.Perm y ∧ (iterWord σ m p).length ≤ x.length ∧
      x.length < (iterWord σ m p).length + (iterWord σ m [i]).length

private theorem exists_depth_matching_every_parent
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : PaperLib.Pisot.Native.IsPrimitive σ)
    (hP : PaperLib.Pisot.Native.IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (hσ : IsNonErasing σ) (v w : Word)
    (balanced : ∀ k, IsBalancedPair (iterWord σ k v, iterWord σ k w)) :
    ∃ m, MatchesEveryParent σ v w m := by
  let R := ∑ i, ℓ i
  have ⟨hpos, _⟩ := hl
  have hR (i : Letter) : ℓ i ≤ R :=
    Finset.single_le_sum (f := ℓ) (fun j _ ↦ (hpos j).le) (Finset.mem_univ i)
  obtain ⟨D, hD, hd⟩ := finite_prefix_offsets σ β ℓ hp hP hpos v w R
  obtain ⟨m, hm⟩ := uniform_depth σ β ℓ hσ hp hP hl D hD
  refine ⟨m, ?_⟩
  intro k p i r hv
  rw [iter_add, iter_add]
  refine inside_parent σ m ℓ hpos _ _ ?_ ?_ p i r hv
  · ext a
    rw [population_apply_count, population_apply_count]
    exact_mod_cast List.perm_iff_count.mp (balanced k).perm a
  intro x y a b s t hx hy ho
  apply hm _ _ _ (hd k x y a b s t hx hy ?_) ho
  obtain ⟨c, d, hcd, hc, hda, hzc, hdz⟩ := ho
  exact abs_le.mpr ⟨by linarith [hR b], by linarith [hR a]⟩

private theorem length_bound_of_parent_matches {σ : Substitution} (hσ : IsNonErasing σ)
    {v w : Word} {m : ℕ} (balanced : ∀ k, IsBalancedPair (iterWord σ k v, iterWord σ k w))
    (matchAt : MatchesEveryParent σ v w m) :
    ∃ B : ℕ, ∀ k : ℕ, ∀ q ∈ decomposeBalancedPair (iterWord σ k v, iterWord σ k w),
      q.fst.length ≤ B := by
  classical
  let B := Finset.univ.sup (fun i ↦ (iterWord σ m [i]).length)
  have hB (i : Letter) : (iterWord σ m [i]).length ≤ B :=
    Finset.le_sup (f := fun a ↦ (iterWord σ m [a]).length) (Finset.mem_univ i)
  have hBpos : 0 < B := by
    apply lt_of_lt_of_le _ (hB 0)
    rw [native_iterWord_eq]
    exact List.length_pos_of_ne_nil (hσ.applyWord_iterate_ne_nil m (List.cons_ne_nil 0 []))
  let A := (Finset.range m).sup (fun k ↦ (iterWord σ k v).length)
  refine ⟨max A (2 * B), ?_⟩
  intro l q hq
  obtain ⟨x, y, s, t, hx, hy, hxy⟩ := prefix_before_factor (balanced l) hq
  -- Levels below the common depth contribute only finitely many lengths.
  by_cases hlm : l < m
  · apply le_max_of_le_left
    have hle : (iterWord σ l v).length ≤ A :=
      Finset.le_sup (f := fun k ↦ (iterWord σ k v).length) (Finset.mem_range.mpr hlm)
    rw [hx, List.length_append, List.length_append] at hle
    omega
  -- A longer factor contains a whole parent image strictly after its left endpoint.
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
  obtain ⟨hirr, _, _⟩ := decomposeBalancedPair_spec (balanced (m + k))
  exact no_interior_cut (hirr q hq) hxy hcut
    (by omega) (by have := hB i; omega)

private theorem coincidence_of_parent_matches {σ : Substitution} {v w : Word} {m : ℕ}
    (hb : IsBalancedPair (v, w))
    (balanced : ∀ k, IsBalancedPair (iterWord σ k v, iterWord σ k w))
    (matchAt : MatchesEveryParent σ v w m) :
    ∃ k : ℕ, ∃ q ∈ decomposeBalancedPair (iterWord σ k v, iterWord σ k w), IsCoincidence q := by
  obtain ⟨hv, _, _⟩ := hb
  obtain ⟨i, r, hr⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨x, y, a, s, t, hx, hy, hxy, _, _⟩ := matchAt 0 [] i r hr
  have h : (iterWord σ (m + 0) v).Perm (iterWord σ (m + 0) w) := (balanced (m + 0)).perm
  rw [hx, hy] at h
  refine ⟨m + 0, ([a], [a]), ?_, a, rfl⟩
  rw [hx, hy]
  exact match_mem_decomposition a hxy h

private theorem length_bound_and_coincidence_fin {σ : Fin n → List (Fin n)}
    (hσ : _root_.SymbolicDynamics.Substitution.IsIrreduciblePisot σ)
    {p : List (Fin n) × List (Fin n)} (hp : IsBalancedPair p) :
    (∃ B : ℕ, ∀ k : ℕ, ∀ q ∈ decomposeBalancedPair ((mapPair σ)^[k] p), q.fst.length ≤ B) ∧
    ∃ k : ℕ, ∃ q ∈ decomposeBalancedPair ((mapPair σ)^[k] p), IsCoincidence q := by
  obtain ⟨β, hP⟩ := native_pisot_data hσ
  have hprim := native_primitive hσ
  obtain ⟨ℓ, hl⟩ := exists_native_perron_length σ β hprim hP
  have hne := hσ.isPrimitive.isNonErasing
  have balanced (k : ℕ) : IsBalancedPair (iterWord σ k p.fst, iterWord σ k p.snd) := by
    rw [native_iterWord_eq, native_iterWord_eq, ← mapPair_iterate σ k p]
    exact isBalancedPair_mapPair_iterate hne hp k
  obtain ⟨m, hm⟩ := exists_depth_matching_every_parent σ β ℓ hprim hP hl hne _ _ balanced
  simp only [mapPair_iterate, ← native_iterWord_eq]
  exact ⟨length_bound_of_parent_matches hne balanced hm,
    coincidence_of_parent_matches hp balanced hm⟩

end Inflation

section Relabeling

variable {α β : Type*}

private def renamePair (e : α ≃ β) (p : List α × List α) : List β × List β :=
  (p.fst.map e, p.snd.map e)

private theorem balanced_rename [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {p : List α × List α} : IsBalancedPair (renamePair e p) ↔ IsBalancedPair p := by
  have hc (w : List α) (a : α) := List.count_map_of_injective w e e.injective a
  constructor
  · rintro ⟨h₁, h₂, hcount⟩
    refine ⟨fun h ↦ h₁ (by simp [renamePair, h]), fun h ↦ h₂ (by simp [renamePair, h]), ?_⟩
    intro a
    simpa only [renamePair, hc] using hcount (e a)
  · rintro ⟨h₁, h₂, hcount⟩
    refine ⟨by simpa [renamePair] using h₁, by simpa [renamePair] using h₂, ?_⟩
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    simpa only [renamePair, hc] using hcount a

private theorem irreducible_rename [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {p : List α × List α} (hp : IsIrreducibleBalancedPair p) :
    IsIrreducibleBalancedPair (renamePair e p) := by
  rw [isIrreducibleBalancedPair_iff_no_proper_prefix] at hp ⊢
  obtain ⟨hbal, hprefix⟩ := hp
  refine ⟨(balanced_rename e).mpr hbal, fun k hk hk' htake ↦ ?_⟩
  apply hprefix k hk (by simpa [renamePair] using hk')
  apply (balanced_rename e).mp
  simpa only [renamePair, List.map_take] using htake

private theorem decompose_rename [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {p : List α × List α} (hp : IsBalancedPair p) :
    (decomposeBalancedPair p).map (renamePair e) = decomposeBalancedPair (renamePair e p) := by
  obtain ⟨hirr, hfst, hsnd⟩ := decomposeBalancedPair_spec hp
  apply decomposeBalancedPair_unique
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact irreducible_rename e (hirr r hr)
  · simpa [renamePair, List.flatMap_map, List.map_flatMap, Function.comp_def] using
      congrArg (List.map e) hfst
  · simpa [renamePair, List.flatMap_map, List.map_flatMap, Function.comp_def] using
      congrArg (List.map e) hsnd

private theorem rename_semiconj (e : α ≃ β) (φ : α → List α) :
    Function.Semiconj (renamePair e) (mapPair φ) (mapPair (renameSubstitution e φ)) :=
  fun p ↦ Prod.ext (map_applyWord_eq_applyWord_renameSubstitution e φ p.fst)
    (map_applyWord_eq_applyWord_renameSubstitution e φ p.snd)

private theorem singleton_mem_of_subsingleton [Fintype α] [DecidableEq α] [Subsingleton α]
    {p : List α × List α} (hp : IsBalancedPair p) :
    ∃ a, ([a], [a]) ∈ decomposeBalancedPair p := by
  rcases p with ⟨v, w⟩
  have hvw : v.Perm w := hp.perm
  obtain ⟨hv, hw, _⟩ : v ≠ [] ∧ w ≠ [] ∧ ∀ i, v.count i = w.count i := hp
  obtain ⟨a, s, hs⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨b, t, ht⟩ := List.exists_cons_of_ne_nil hw
  have hba : b = a := Subsingleton.elim _ _
  subst v w b
  exact ⟨a, match_mem_decomposition (v := []) (w := []) (p := s) (q := t) a
    (List.Perm.refl []) hvw⟩

/-- Let `σ` be an irreducible Pisot substitution on a finite alphabet and `p` a balanced pair.
The lengths of the irreducible factors in `decomposeBalancedPair` of the successive iterates
of `p` have a common bound. Some iterate has a factor satisfying `IsCoincidence`. -/
public theorem exists_length_bound_and_coincidence_of_isIrreduciblePisot
    [Fintype α] [DecidableEq α] {σ : α → List α}
    (hσ : _root_.SymbolicDynamics.Substitution.IsIrreduciblePisot σ)
    {p : List α × List α} (hp : IsBalancedPair p) :
    (∃ B : ℕ, ∀ k : ℕ, ∀ q ∈ decomposeBalancedPair ((mapPair σ)^[k] p), q.fst.length ≤ B) ∧
    ∃ k : ℕ, ∃ q ∈ decomposeBalancedPair ((mapPair σ)^[k] p), IsCoincidence q := by
  have hne := hσ.isPrimitive.isNonErasing
  -- The empty alphabet admits no balanced pair. On one letter each factor is a coincidence.
  rcases subsingleton_or_nontrivial α with h | h
  · obtain ⟨a, ha⟩ := singleton_mem_of_subsingleton hp
    refine ⟨⟨1, ?_⟩, 0, ([a], [a]), ha, a, rfl⟩
    intro k q hq
    obtain ⟨hirr, _, _⟩ := decomposeBalancedPair_spec (isBalancedPair_mapPair_iterate hne hp k)
    have hqirr := hirr q hq
    obtain ⟨b, hb⟩ := singleton_mem_of_subsingleton hqirr.isBalancedPair
    rw [decomposeBalancedPair_of_isIrreducibleBalancedPair hqirr, List.mem_singleton] at hb
    subst q
    exact le_rfl
  -- Transport the whole decomposition at every level, preserving both lengths and coincidences.
  let e := Fintype.equivFin α
  let : AlphabetSize (Fintype.card α) := ⟨Fintype.card_pos⟩
  have hlevels (k : ℕ) := (decompose_rename e (isBalancedPair_mapPair_iterate hne hp k)).trans
    (congrArg decomposeBalancedPair ((rename_semiconj e σ).iterate_right k p))
  obtain ⟨⟨B, hB⟩, k, q, hq, hc⟩ := length_bound_and_coincidence_fin
    (isIrreduciblePisot_renameSubstitution e hσ) ((balanced_rename e).mpr hp)
  constructor
  · refine ⟨B, fun j r hr ↦ ?_⟩
    have hm := List.mem_map_of_mem (f := renamePair e) hr
    rw [hlevels j] at hm
    simpa [renamePair] using hB j _ hm
  · rw [← hlevels k] at hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hirr, _, _⟩ := decomposeBalancedPair_spec (isBalancedPair_mapPair_iterate hne hp k)
    obtain ⟨_, hlen⟩ := isCoincidence_iff_isBalancedPair_length_one.mp hc
    refine ⟨k, r, hr, isCoincidence_iff_isBalancedPair_length_one.mpr
      ⟨(hirr r hr).isBalancedPair, ?_⟩⟩
    simpa [renamePair] using hlen

end Relabeling

end PaperLib.SymbolicDynamics.Substitution
