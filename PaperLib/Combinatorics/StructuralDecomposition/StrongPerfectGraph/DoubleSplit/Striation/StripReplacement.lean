/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.LongPathAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.StriationComplement
import Mathlib.Tactic.TypeStar

/-!
# Replacing a strip by a larger one

This file gives the tools for enlarging one strip of a striation. Replacing a strip by another strip
keeps the striation if the new strip is disjoint from the other parts, anticomplete to the other
strips, and parallel or co-parallel to each antistrip as the old one was. The new rungs are odd,
because each closes into a hole through private neighbours on two antistrips. Old rungs stay rungs
when the three sets grow and the end sets gain no old vertices. Copying the neighbours of old ends,
and adding middle vertices with no neighbours on an antistrip, keeps the parallel and co-parallel
relations. Finally, a path off a maximal striation whose ends copy, on every antistrip, a vertex of
each end set of the strip `Sᵢ` gives a contradiction, since the path could be added to `Sᵢ`.

## Main results

* `isStriation_update_strip`: replacing a strip
* `isStrip_insert_path_ends`: adding a path to a strip
* `false_of_path_copying_both_rung_ends`: a path copying both ends contradicts maximality

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- Let the strip `U` be parallel or co-parallel to the antistrip `T`, and let `p` be a rung of `U`.
Then `p` runs from `a` in the first end set to `b` in the last end set, and `T` has vertices `x` and
`y` such that `a` is the only neighbour of `x` on `p` and `b` is the only neighbour of `y` on `p`.
-/
theorem exists_rung_end_private_neighbours {U T : Set V × Set V × Set V}
    (hT : IsAntistrip G T)
    (hpar : ParallelStripAntistrip G U T ∨ CoParallel G U T)
    {p : List V} (hp : IsSRung G U p) :
    ∃ a b x y : V, IsPathFrom G p a b ∧ a ∈ U.1 ∧ b ∈ U.2.2 ∧
      x ∈ stripVertices T ∧ y ∈ stripVertices T ∧
      (∀ z ∈ p, G.Adj x z ↔ z = a) ∧ (∀ z ∈ p, G.Adj y z ↔ z = b) := by
  obtain ⟨A, C, B⟩ := U
  obtain ⟨X, Z, Y⟩ := T
  obtain ⟨a, b, hp', ha, hb, htail, hlast, hint⟩ := hp
  obtain ⟨-, -, -, ⟨x, hx⟩, ⟨y, hy⟩, -⟩ := hT
  have step {X Z Y : Set V} {x y : V}
      (hpar : ParallelStripAntistrip G (A, C, B) (X, Z, Y))
      (hx : x ∈ X) (hy : y ∈ Y) :
      (∀ z ∈ p, G.Adj x z ↔ z = a) ∧ (∀ z ∈ p, G.Adj y z ↔ z = b) := by
    constructor
    · intro z hz
      constructor
      · intro hadj
        by_contra hza
        by_cases hzb : z = b
        · exact hpar.2.1 hx (Or.inl (hzb ▸ hb)) hadj
        · exact hpar.2.1 hx (Or.inr
            (hint z ((mem_interior_iff_of_pathFrom hp').mpr ⟨hz, hza, hzb⟩))) hadj
      · intro hza
        simpa only [hza] using (hpar.1.1 ha (Or.inl hx)).symm
    · intro z hz
      constructor
      · intro hadj
        by_contra hzb
        by_cases hza : z = a
        · exact hpar.2.2 hy (Or.inl (hza ▸ ha)) hadj
        · exact hpar.2.2 hy (Or.inr
            (hint z ((mem_interior_iff_of_pathFrom hp').mpr ⟨hz, hza, hzb⟩))) hadj
      · intro hzb
        simpa only [hzb] using (hpar.1.2 hb (Or.inl hy)).symm
  rcases hpar with hpar | hpar
  · exact ⟨a, b, x, y, hp', ha, hb, Or.inl (Or.inl hx), Or.inl (Or.inr hy),
      step hpar hx hy⟩
  · exact ⟨a, b, y, x, hp', ha, hb, Or.inl (Or.inr hy), Or.inl (Or.inl hx),
      step hpar hy hx⟩

/-- Every rung of a strip parallel or co-parallel to at least two complete antistrips is odd. -/
private theorem odd_rungs {n : ℕ} {T : Fin n → Set V × Set V × Set V}
    {U : Set V × Set V × Set V} (hG : IsBerge G) (hn : 2 ≤ n)
    (hU : IsStrip G U) (hT : ∀ j, IsAntistrip G (T j))
    (hdisj : ∀ j, Disjoint (stripVertices U) (stripVertices (T j)))
    (hcomp : ∀ j j', j < j' → G.IsCompleteBetween (stripVertices (T j)) (stripVertices (T j')))
    (hpar : ∀ j, ParallelStripAntistrip G U (T j) ∨ CoParallel G U (T j))
    {p : List V} (hp : IsSRung G U p) : Odd (pathLength p) := by
  let j : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  obtain ⟨a, b, x, _, hpath, ha, hb, hx, _, hxa, _⟩ :=
    exists_rung_end_private_neighbours (hT j) (hpar j) hp
  obtain ⟨a', b', _, y, hpath', _, _, _, hy, _, hyb⟩ :=
    exists_rung_end_private_neighbours (hT k) (hpar k) hp
  have hb' : b' = b := Option.some.inj (hpath'.2.2.symm.trans hpath.2.2)
  subst b'
  have hab : a ≠ b := by
    obtain ⟨A, C, B⟩ := U
    exact fun heq => Set.disjoint_left.mp hU.1 ha (heq ▸ hb)
  have hlen : 1 ≤ pathLength p := by
    have hp0 := length_eq_pathLength_add_one hpath.1
    have hhead := getElem_zero_of_head? hpath.2.1 (by omega)
    have hlast := getElem_last_of_getLast? hpath.2.2 (by omega)
    by_contra h
    have heq : p.length - 1 = 0 := by unfold pathLength at h; omega
    have hlast' : p[0] = b := by simpa only [heq] using hlast
    exact hab (hhead.symm.trans hlast')
  exact odd_of_two_attachments hG hpath hlen
    (fun hx' => Set.disjoint_left.mp (hdisj j)
      (mem_stripVertices_of_isSRung hp hx') hx)
    (fun hy' => Set.disjoint_left.mp (hdisj k)
      (mem_stripVertices_of_isSRung hp hy') hy)
    (hcomp j k (Fin.mk_lt_mk.mpr (by omega)) hx hy) hxa hyb

/-- Let `G` be Berge with a striation `(S, T)`, and let `U` be a strip. Suppose `U` is disjoint from
every other strip and from every antistrip, anticomplete to every other strip, and parallel or
co-parallel to each antistrip whenever `Sᵢ` is. Then replacing `Sᵢ` by `U` gives a striation. -/
theorem isStriation_update_strip {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hG : IsBerge G) (hL : IsStriation G S T) (i : Fin m)
    (U : Set V × Set V × Set V) (hU : IsStrip G U)
    (hdS : ∀ k, k ≠ i → Disjoint (stripVertices U) (stripVertices (S k)))
    (hdT : ∀ j, Disjoint (stripVertices U) (stripVertices (T j)))
    (haS : ∀ k, k ≠ i → G.IsAntiCompleteBetween (stripVertices U) (stripVertices (S k)))
    (hp : ∀ j, ParallelStripAntistrip G (S i) (T j) → ParallelStripAntistrip G U (T j))
    (hc : ∀ j, CoParallel G (S i) (T j) → CoParallel G U (T j)) :
    IsStriation G (Function.update S i U) T := by
  classical
  obtain ⟨hS, hT, hSS, hTT, hST, hSo, hTo, hm, hn, hSa, hTc, hpc, htwS, htwT⟩ := hL
  have hup (k : Fin m) (j : Fin n) :
      (ParallelStripAntistrip G (S k) (T j) →
        ParallelStripAntistrip G (Function.update S i U k) (T j)) ∧
      (CoParallel G (S k) (T j) → CoParallel G (Function.update S i U k) (T j)) := by
    by_cases hki : k = i
    · subst k
      simpa using And.intro (hp j) (hc j)
    · simp [Function.update_of_ne hki]
  have htw (k l : Fin m) (j j' : Fin n)
      (h : IsTwist G (S k) (S l) (T j) (T j')) :
      IsTwist G (Function.update S i U k) (Function.update S i U l) (T j) (T j') := by
    have h1 := hup k j
    have h2 := hup l j
    have h3 := hup k j'
    have h4 := hup l j'
    have ag (j : Fin n) : AgreeOn G (S k) (S l) (T j) →
        AgreeOn G (Function.update S i U k) (Function.update S i U l) (T j) :=
      fun h => h.imp (fun h => ⟨(hup k j).1 h.1, (hup l j).1 h.2⟩)
        (fun h => ⟨(hup k j).2 h.1, (hup l j).2 h.2⟩)
    rcases h with ⟨hag, hd⟩ | ⟨hag, hd⟩
    · exact Or.inl ⟨ag j hag, hd.imp (fun h => ⟨h3.1 h.1, h4.2 h.2⟩)
        (fun h => ⟨h3.2 h.1, h4.1 h.2⟩)⟩
    · exact Or.inr ⟨ag j' hag, hd.imp (fun h => ⟨h1.1 h.1, h2.2 h.2⟩)
        (fun h => ⟨h1.2 h.1, h2.1 h.2⟩)⟩
  refine ⟨?_, hT, ?_, hTT, ?_, ?_, hTo, hm, hn, ?_, hTc, ?_, ?_, ?_⟩
  · intro k
    by_cases hki : k = i
    · subst k; simpa using hU
    · simpa [Function.update_of_ne hki] using hS k
  · intro k l hkl
    by_cases hki : k = i
    · subst k
      simpa [Function.update_of_ne hkl.symm] using hdS l hkl.symm
    · by_cases hli : l = i
      · subst l
        simpa [Function.update_of_ne hki] using (hdS k hki).symm
      · simpa [Function.update_of_ne hki, Function.update_of_ne hli] using hSS k l hkl
  · intro k j
    by_cases hki : k = i
    · subst k; simpa using hdT j
    · simpa [Function.update_of_ne hki] using hST k j
  · intro k p hr
    by_cases hki : k = i
    · subst k
      simp only [Function.update_self] at hr
      exact odd_rungs hG hn hU hT hdT hTc
        (fun j => (hpc i j).imp (hp j) (hc j)) hr
    · simp only [Function.update_of_ne hki] at hr
      exact hSo k p hr
  · intro k l hkl
    by_cases hki : k = i
    · subst k
      simpa [Function.update_of_ne (ne_of_gt hkl)] using haS l (ne_of_gt hkl)
    · by_cases hli : l = i
      · subst l
        simp only [Function.update_self, Function.update_of_ne hki]
        exact fun x hx y hy hadj => haS k hki hy hx hadj.symm
      · simpa [Function.update_of_ne hki, Function.update_of_ne hli] using hSa k l hkl
  · intro k j
    exact (hpc k j).imp (hup k j).1 (hup k j).2
  · intro k l hkl
    obtain ⟨j, j', hjj', ht⟩ := htwS k l hkl
    exact ⟨j, j', hjj', htw k l j j' ht⟩
  · intro j j' hjj'
    obtain ⟨k, l, hkl, ht⟩ := htwT j j' hjj'
    exact ⟨k, l, hkl, htw k l j j' ht⟩

/-- A replacement containing the old strip and a new vertex strictly enlarges the striation. -/
private theorem vertices_ssubset_update {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {i : Fin m} {U : Set V × Set V × Set V}
    (hsub : stripVertices (S i) ⊆ stripVertices U)
    {r : V} (hr : r ∈ stripVertices U) (hrout : r ∉ striationVertices S T) :
    striationVertices S T ⊂ striationVertices (Function.update S i U) T := by
  classical
  constructor
  · intro v hv
    rcases hv with hv | hv
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
      refine Or.inl (Set.mem_iUnion_of_mem k ?_)
      by_cases hki : k = i
      · subst k; simpa using hsub hk
      · simpa [Function.update_of_ne hki] using hk
    · exact Or.inr hv
  · intro hback
    apply hrout
    exact hback (Or.inl (Set.mem_iUnion_of_mem i (by simpa using hr)))

/-- The strip extension contradicts maximality as soon as it adds a vertex outside L. -/
private theorem maximal_absurd {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hG : IsBerge G) (hmax : MaximalStriation G S T) {F : Set V}
    (hF : F ⊆ (striationVertices S T)ᶜ) (i : Fin m)
    (hanti : ∀ k, k ≠ i → G.IsAntiCompleteBetween F (stripVertices (S k)))
    (U : Set V × Set V × Set V) (hU : IsStrip G U)
    (hsub : stripVertices (S i) ⊆ stripVertices U)
    (hsupport : stripVertices U ⊆ stripVertices (S i) ∪ F)
    {r : V} (hrF : r ∈ F) (hrU : r ∈ stripVertices U)
    (hp : ∀ j, ParallelStripAntistrip G (S i) (T j) → ParallelStripAntistrip G U (T j))
    (hc : ∀ j, CoParallel G (S i) (T j) → CoParallel G U (T j)) : False := by
  obtain ⟨-, -, hdisjS, -, hdisjST, -, -, -, -, hantiS_L, -⟩ := id hmax.1
  have hdS : ∀ k, k ≠ i → Disjoint (stripVertices U) (stripVertices (S k)) := by
    intro k hki
    refine Set.disjoint_left.mpr ?_
    intro v hv hk
    rcases hsupport hv with hi | hf
    · exact Set.disjoint_left.mp (hdisjS i k hki.symm) hi hk
    · exact hF hf (stripVertices_S_subset S T k hk)
  have hdT : ∀ j, Disjoint (stripVertices U) (stripVertices (T j)) := by
    intro j
    refine Set.disjoint_left.mpr ?_
    intro v hv hj
    rcases hsupport hv with hi | hf
    · exact Set.disjoint_left.mp (hdisjST i j) hi hj
    · exact hF hf (stripVertices_T_subset S T j hj)
  have haS : ∀ k, k ≠ i → G.IsAntiCompleteBetween (stripVertices U) (stripVertices (S k)) := by
    intro k hki v hv w hw hadj
    rcases hsupport hv with hi | hf
    · rcases lt_or_gt_of_ne hki with hlt | hlt
      · exact hantiS_L k i hlt hw hi hadj.symm
      · exact hantiS_L i k hlt hi hw hadj
    · exact hanti k hki hf hw hadj
  exact hmax.2 ⟨m, n, Function.update S i U, T,
    isStriation_update_strip hG hmax.1 i U hU hdS hdT haS hp hc,
    vertices_ssubset_update hsub hrU (hF hrF)⟩

/-- Let `A ⊆ A'`, `C ⊆ C'` and `B ⊆ B'`, and suppose every vertex of `A ∪ B ∪ C` that lies in `A'`
lies in `A`, and every one that lies in `B'` lies in `B`. Then every rung of `(A, C, B)` is a rung
of `(A', C', B')`. -/
theorem isSRung_of_enlarged_strip {A C B A' C' B' : Set V}
    (ha : A ⊆ A') (hc : C ⊆ C') (hb : B ⊆ B')
    (hA : ∀ v ∈ A ∪ B ∪ C, v ∈ A' → v ∈ A)
    (hB : ∀ v ∈ A ∪ B ∪ C, v ∈ B' → v ∈ B)
    {p : List V} (hp : IsSRung G (A, C, B) p) : IsSRung G (A', C', B') p := by
  obtain ⟨a, b, hpath, haA, hbB, htail, hlast, hint⟩ := id hp
  have hmem : ∀ {v}, v ∈ p → v ∈ A ∪ B ∪ C := fun hv =>
    mem_stripVertices_of_isSRung hp hv
  refine ⟨a, b, hpath, ha haA, hb hbB, ?_, ?_, fun v hv => hc (hint v hv)⟩
  · intro v hv hvA
    exact htail v hv (hA v (hmem (List.mem_of_mem_tail hv)) hvA)
  · intro v hv hvB
    exact hlast v hv (hB v (hmem (List.mem_of_mem_dropLast hv)) hvB)

/-- Reversing a strip does not change its vertex set. -/
theorem stripVertices_reverseStrip_eq (S : Set V × Set V × Set V) :
    stripVertices (reverseStrip S) = stripVertices S := by
  obtain ⟨A, C, B⟩ := S
  exact congrArg (· ∪ C) (Set.union_comm B A)

/-- Let `G` be Berge with a maximal striation `(S, T)`, and let `F` lie off it with no neighbours in
strips other than `Sᵢ`. Let `S₀` be `Sᵢ` or its reverse, and let `U` be a strip whose vertex set
contains that of `S₀`, lies in it together with `F`, and contains a vertex of `F`. If `U` is
parallel to every antistrip that `S₀` is parallel to, and co-parallel to every antistrip that `S₀`
is co-parallel to, then we get a contradiction. -/
theorem false_of_larger_strip_of_maximal {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hG : IsBerge G) (hmax : MaximalStriation G S T) {F : Set V}
    (hF : F ⊆ (striationVertices S T)ᶜ) (i : Fin m)
    (hanti : ∀ k, k ≠ i → G.IsAntiCompleteBetween F (stripVertices (S k)))
    (S₀ U : Set V × Set V × Set V) (hor : S₀ = S i ∨ S₀ = reverseStrip (S i))
    (hU : IsStrip G U) (hsub : stripVertices S₀ ⊆ stripVertices U)
    (hsupport : stripVertices U ⊆ stripVertices S₀ ∪ F)
    {r : V} (hrF : r ∈ F) (hrU : r ∈ stripVertices U)
    (hp : ∀ j, ParallelStripAntistrip G S₀ (T j) → ParallelStripAntistrip G U (T j))
    (hc : ∀ j, CoParallel G S₀ (T j) → CoParallel G U (T j)) : False := by
  rcases hor with hor | hor <;> subst S₀
  · exact maximal_absurd hG hmax hF i hanti U hU hsub hsupport hrF hrU hp hc
  · apply maximal_absurd hG hmax hF i hanti (reverseStrip U)
      (isStrip_reverseStrip hU)
    · simpa only [stripVertices_reverseStrip_eq] using hsub
    · simpa only [stripVertices_reverseStrip_eq] using hsupport
    · exact hrF
    · simpa only [stripVertices_reverseStrip_eq] using hrU
    · intro j hpar
      exact (parallel_reverseStrip_left U (T j)).mpr
        (hc j ((coParallel_reverseStrip_left (S i) (T j)).mpr hpar))
    · intro j hcop
      exact (coParallel_reverseStrip_left U (T j)).mpr
        (hp j ((parallel_reverseStrip_left (S i) (T j)).mpr hcop))

/-- A vertex in the tail of a path from `a` to `b` is different from `a`. -/
theorem ne_of_mem_tail_of_isPathFrom {p : List V} {a b : V} (hp : IsPathFrom G p a b)
    {v : V} (hv : v ∈ p.tail) : v ≠ a := by
  obtain ⟨⟨hne, hnd, -⟩, hhd, -⟩ := hp
  cases p with
  | nil => exact (hne rfl).elim
  | cons c q =>
    have hca : c = a := Option.some.inj hhd
    have hvq : v ∈ q := hv
    intro hva
    exact (List.nodup_cons.mp hnd).1 (hca.symm ▸ hva ▸ hvq)

/-- A vertex of a path from `a` to `b` other than its last entry is different from `b`. -/
theorem ne_of_mem_dropLast_of_isPathFrom {p : List V} {a b : V} (hp : IsPathFrom G p a b)
    {v : V} (hv : v ∈ p.dropLast) : v ≠ b := by
  obtain ⟨⟨hne, hnd, -⟩, -, hlt⟩ := hp
  have hv' := (mem_dropLast_iff hnd hne).mp hv
  have hb : p.getLast hne = b :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlt)
  simpa only [hb] using hv'.2

/-- Let `(A, C, B)` be a strip, and let `R` be a path from `r` to `s ≠ r` that misses `A ∪ B ∪ C`.
Then adding `r` to `A`, the interior of `R` to `C` and `s` to `B` gives a strip. -/
theorem isStrip_insert_path_ends {A C B : Set V} (hS : IsStrip G (A, C, B))
    {R : List V} {r s : V} (hR : IsPathFrom G R r s) (hrs : r ≠ s)
    (hout : ∀ v ∈ R, v ∉ A ∪ B ∪ C) :
    IsStrip G (insert r A, C ∪ {v | v ∈ interior R}, insert s B) := by
  obtain ⟨hdAB, hdAC, hdBC, -, -, hcov⟩ := hS
  have hr := mem_of_head?_eq_some hR.2.1
  have hs := mem_of_getLast?_eq_some hR.2.2
  have hrout := hout r hr
  have hsout := hout s hs
  have hdisj : Disjoint (insert r A) (insert s B) ∧
      Disjoint (insert r A) (C ∪ {v | v ∈ interior R}) ∧
      Disjoint (insert s B) (C ∪ {v | v ∈ interior R}) := by
    refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
    · intro v hv hw
      rcases hv with heq | hv <;> rcases hw with heq' | hw
      · exact hrs (heq.symm.trans heq')
      · exact hrout (Or.inl (Or.inr (heq ▸ hw)))
      · exact hsout (Or.inl (Or.inl (heq' ▸ hv)))
      · exact Set.disjoint_left.mp hdAB hv hw
    · intro v hv hw
      rcases hv with heq | hv <;> rcases hw with hw | hw
      · exact hrout (Or.inr (heq ▸ hw))
      · exact ((mem_interior_iff_of_pathFrom hR).mp hw).2.1 heq
      · exact Set.disjoint_left.mp hdAC hv hw
      · exact hout v (interior_subset hw) (Or.inl (Or.inl hv))
    · intro v hv hw
      rcases hv with heq | hv <;> rcases hw with hw | hw
      · exact hsout (Or.inr (heq ▸ hw))
      · exact ((mem_interior_iff_of_pathFrom hR).mp hw).2.2 heq
      · exact Set.disjoint_left.mp hdBC hv hw
      · exact hout v (interior_subset hw) (Or.inl (Or.inr hv))
  have hnew : IsSRung G (insert r A, C ∪ {v | v ∈ interior R}, insert s B) R := by
    refine ⟨r, s, hR, Or.inl rfl, Or.inl rfl, ?_, ?_, fun v hv => Or.inr hv⟩
    · intro v hv hvA
      rcases hvA with hvA | hvA
      · exact ne_of_mem_tail_of_isPathFrom hR hv hvA
      · exact hout v (List.mem_of_mem_tail hv) (Or.inl (Or.inl hvA))
    · intro v hv hvB
      rcases hvB with hvB | hvB
      · exact ne_of_mem_dropLast_of_isPathFrom hR hv hvB
      · exact hout v (List.mem_of_mem_dropLast hv) (Or.inl (Or.inr hvB))
  have hold {p : List V} (hp : IsSRung G (A, C, B) p) :
      IsSRung G (insert r A, C ∪ {v | v ∈ interior R}, insert s B) p := by
    apply isSRung_of_enlarged_strip (fun _ => Or.inr) (fun _ => Or.inl) (fun _ => Or.inr) ?_ ?_ hp
    · intro v hv hvA
      rcases hvA with heq | hvA
      · exact (hrout (heq ▸ hv)).elim
      · exact hvA
    · intro v hv hvB
      rcases hvB with heq | hvB
      · exact (hsout (heq ▸ hv)).elim
      · exact hvB
  refine ⟨hdisj.1, hdisj.2.1, hdisj.2.2, ⟨r, Or.inl rfl⟩, ⟨s, Or.inl rfl⟩, ?_⟩
  intro v hv
  by_cases hvold : v ∈ A ∪ B ∪ C
  · obtain ⟨p, hp, hvp⟩ := hcov v hvold
    exact ⟨p, hold hp, hvp⟩
  · refine ⟨R, hnew, ?_⟩
    rcases hv with ((heq | hA) | (heq | hB)) | (hC | hI)
    · exact heq ▸ hr
    · exact (hvold (Or.inl (Or.inl hA))).elim
    · exact heq ▸ hs
    · exact (hvold (Or.inl (Or.inr hB))).elim
    · exact (hvold (Or.inr hC)).elim
    · exact interior_subset hI

/-- Let `(A, C, B)` be parallel to `T`. Suppose every vertex of `A'` has the same neighbours in `T`
as some vertex of `A`, every vertex of `B'` has the same neighbours in `T` as some vertex of `B`,
and every vertex of `C'` lies in `C` or has no neighbour in `T`. Then `(A', C', B')` is parallel to
`T`. -/
theorem parallelStripAntistrip_of_copied_ends {A C B A' C' B' : Set V} {T : Set V × Set V × Set V}
    (hpar : ParallelStripAntistrip G (A, C, B) T)
    (ha : ∀ v ∈ A', ∃ a ∈ A, ∀ w ∈ stripVertices T, G.Adj v w ↔ G.Adj a w)
    (hb : ∀ v ∈ B', ∃ b ∈ B, ∀ w ∈ stripVertices T, G.Adj v w ↔ G.Adj b w)
    (hc : ∀ v ∈ C', v ∈ C ∨ VertexAnticomplete G v (stripVertices T)) :
    ParallelStripAntistrip G (A', C', B') T := by
  obtain ⟨X, Z, Y⟩ := T
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro v hv w hw
    obtain ⟨a, haA, hcopy⟩ := ha v hv
    have hwT : w ∈ stripVertices (X, Z, Y) := hw.elim (fun h => Or.inl (Or.inl h)) Or.inr
    exact (hcopy w hwT).mpr (hpar.1.1 haA hw)
  · intro v hv w hw
    obtain ⟨b, hbB, hcopy⟩ := hb v hv
    have hwT : w ∈ stripVertices (X, Z, Y) := hw.elim (fun h => Or.inl (Or.inr h)) Or.inr
    exact (hcopy w hwT).mpr (hpar.1.2 hbB hw)
  · intro x hx v hv hadj
    rcases hv with hv | hv
    · obtain ⟨b, hbB, hcopy⟩ := hb v hv
      exact hpar.2.1 hx (Or.inl hbB)
        ((hcopy x (Or.inl (Or.inl hx))).mp hadj.symm).symm
    · rcases hc v hv with hvC | hanti
      · exact hpar.2.1 hx (Or.inr hvC) hadj
      · exact hanti x (Or.inl (Or.inl hx)) hadj.symm
  · intro y hy v hv hadj
    rcases hv with hv | hv
    · obtain ⟨a, haA, hcopy⟩ := ha v hv
      exact hpar.2.2 hy (Or.inl haA)
        ((hcopy y (Or.inl (Or.inr hy))).mp hadj.symm).symm
    · rcases hc v hv with hvC | hanti
      · exact hpar.2.2 hy (Or.inr hvC) hadj
      · exact hanti y (Or.inl (Or.inr hy)) hadj.symm

/-- Let `(A, C, B)` be co-parallel to `T`. Suppose every vertex of `A'` has the same neighbours in
`T` as some vertex of `A`, every vertex of `B'` has the same neighbours in `T` as some vertex of
`B`, and every vertex of `C'` lies in `C` or has no neighbour in `T`. Then `(A', C', B')` is
co-parallel to `T`. -/
theorem coParallel_of_copied_ends {A C B A' C' B' : Set V} {T : Set V × Set V × Set V}
    (hpar : CoParallel G (A, C, B) T)
    (ha : ∀ v ∈ A', ∃ a ∈ A, ∀ w ∈ stripVertices T, G.Adj v w ↔ G.Adj a w)
    (hb : ∀ v ∈ B', ∃ b ∈ B, ∀ w ∈ stripVertices T, G.Adj v w ↔ G.Adj b w)
    (hc : ∀ v ∈ C', v ∈ C ∨ VertexAnticomplete G v (stripVertices T)) :
    CoParallel G (A', C', B') T := by
  have heq : stripVertices (reverseStrip T) = stripVertices T := by
    obtain ⟨X, Z, Y⟩ := T
    exact congrArg (· ∪ Z) (Set.union_comm Y X)
  apply parallelStripAntistrip_of_copied_ends hpar
  · simpa only [heq] using ha
  · simpa only [heq] using hb
  · simpa only [heq] using hc

/-- Let `G` be Berge with a maximal striation `(S, T)`, and let `F` lie off it with no neighbours in
strips other than `Sᵢ`. Let `R` be a path in `F` from `r` to `s ≠ r`, let `a` lie in the first end
set of `Sᵢ`, and let `b` lie in its last end set. Suppose that on every antistrip `r` has the same
neighbours as `a`, `s` has the same neighbours as `b`, and the interior of `R` has no neighbours.
Then we get a contradiction. -/
theorem false_of_path_copying_both_rung_ends {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hG : IsBerge G) (hmax : MaximalStriation G S T) {F : Set V}
    (hF : F ⊆ (striationVertices S T)ᶜ) (i : Fin m)
    (hantiS : ∀ k, k ≠ i → G.IsAntiCompleteBetween F (stripVertices (S k)))
    {R : List V} {r s a b : V} (hR : IsPathFrom G R r s) (hrs : r ≠ s)
    (hRF : ∀ v ∈ R, v ∈ F) (ha : a ∈ (S i).1) (hb : b ∈ (S i).2.2)
    (hra : ∀ j w, w ∈ stripVertices (T j) → (G.Adj r w ↔ G.Adj a w))
    (hsb : ∀ j w, w ∈ stripVertices (T j) → (G.Adj s w ↔ G.Adj b w))
    (hantiT : ∀ j, G.IsAntiCompleteBetween {v | v ∈ interior R} (stripVertices (T j))) : False := by
  rcases hSi : S i with ⟨A, C, B⟩
  have haA : a ∈ A := by simpa only [hSi] using ha
  have hbB : b ∈ B := by simpa only [hSi] using hb
  have hS : IsStrip G (A, C, B) := by simpa only [hSi] using hmax.1.1 i
  have hout : ∀ v ∈ R, v ∉ A ∪ B ∪ C := by
    intro v hv hvS
    apply hF (hRF v hv)
    exact stripVertices_S_subset S T i (by rw [hSi]; exact hvS)
  let U : Set V × Set V × Set V := (insert r A, C ∪ {v | v ∈ interior R}, insert s B)
  have hU : IsStrip G U := isStrip_insert_path_ends hS hR hrs hout
  have hcopyA : ∀ j v, v ∈ U.1 →
      ∃ a ∈ A, ∀ w ∈ stripVertices (T j), G.Adj v w ↔ G.Adj a w := by
    intro j v hv
    rcases hv with heq | hv
    · subst v
      exact ⟨a, haA, hra j⟩
    · exact ⟨v, hv, fun _ _ => Iff.rfl⟩
  have hcopyB : ∀ j v, v ∈ U.2.2 →
      ∃ b ∈ B, ∀ w ∈ stripVertices (T j), G.Adj v w ↔ G.Adj b w := by
    intro j v hv
    rcases hv with heq | hv
    · subst v
      exact ⟨b, hbB, hsb j⟩
    · exact ⟨v, hv, fun _ _ => Iff.rfl⟩
  have hcopyC : ∀ j v, v ∈ U.2.1 → v ∈ C ∨ VertexAnticomplete G v (stripVertices (T j)) := by
    intro j v hv
    exact hv.imp id (fun hv => hantiT j hv)
  apply maximal_absurd hG hmax hF i hantiS U hU
    (r := r) (hrF := hRF r (mem_of_head?_eq_some hR.2.1))
  · rw [hSi]
    intro v hv
    rcases hv with (hv | hv) | hv
    · exact Or.inl (Or.inl (Or.inr hv))
    · exact Or.inl (Or.inr (Or.inr hv))
    · exact Or.inr (Or.inl hv)
  · intro v hv
    rw [hSi]
    rcases hv with ((heq | hv) | (heq | hv)) | (hv | hv)
    · exact Or.inr (heq ▸ hRF r (mem_of_head?_eq_some hR.2.1))
    · exact Or.inl (Or.inl (Or.inl hv))
    · exact Or.inr (heq ▸ hRF s (mem_of_getLast?_eq_some hR.2.2))
    · exact Or.inl (Or.inl (Or.inr hv))
    · exact Or.inl (Or.inr hv)
    · exact Or.inr (hRF v (interior_subset hv))
  · exact Or.inl (Or.inl (Or.inl rfl))
  · intro j hp
    rw [hSi] at hp
    exact parallelStripAntistrip_of_copied_ends hp (hcopyA j) (hcopyB j) (hcopyC j)
  · intro j hc
    rw [hSi] at hc
    exact coParallel_of_copied_ends hc (hcopyA j) (hcopyB j) (hcopyC j)

end PaperLib.PerfectGraph
