/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.CrossAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.FromAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungSymmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ZeroRungOfDegenerate
import Mathlib.Tactic.TypeStar

/-!
# A degenerate appearance of `K₄` is a knot

An appearance of `K₄` in `G` consists of six paths of `G`, one for each edge of `K₄`. If it is
degenerate, then the paths of the four edges of a four-cycle of `K₄` have a single vertex. This file
shows that `G` then contains a knot. Its two paths are the paths of the two other edges, which have
no common end. An antipath consists of the vertices of two opposite edges of the four-cycle.

## Main results

* `IsAppearance.nonempty_knot_of_degenerate`: the knot

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If a `uv`-rung has length zero, then its vertex lies in `N u` and in `N v`. -/
private theorem exists_mem_of_zero_rung {U : Type*} {J : SimpleGraph U} {S : U → U → Set V}
    {N : U → Set V} {u v : U} {R : List V} (hR : IsUVRung G J S N u v R) (h0 : pathLength R = 0) :
    ∃ x ∈ S u v, x ∈ N u ∧ x ∈ N v := by
  obtain ⟨x, hx, hxS, hxu, -⟩ := hR.exists_head
  obtain ⟨y, hy, -, hyv, -⟩ := hR.exists_last
  obtain ⟨z, rfl⟩ : ∃ z, R = [z] := by
    obtain ⟨_, _, hpath, -⟩ := hR.exists_isPathFrom
    exact List.length_eq_one_iff.mp
      (hpath.isPathList.length_eq_pathLength_add_one.trans (congrArg (· + 1) h0))
  rw [List.mem_singleton] at hx hy
  exact ⟨x, hxS, hxu, hx.trans hy.symm ▸ hyv⟩

/-- Let `R` be a rung of positive length for the edge between `d 0` and `d 1`. Then its ends `f 0`
and `f 1` are different, and the only vertices of `R` in the sets `N w` are `f 0 ∈ N (d 0)` and
`f 1 ∈ N (d 1)`. -/
private theorem exists_ends_of_rung {U : Type*} {J : SimpleGraph U} {S : U → U → Set V}
    {N : U → Set V} (h : IsJStripSystem G J S N) {d : Fin 2 → U} {R : List V}
    (hR : IsUVRung G J S N (d 0) (d 1) R) (hpos : 1 ≤ pathLength R) :
    ∃ f : Fin 2 → V, IsPathFrom G R (f 0) (f 1) ∧ Function.Injective f ∧
      ∀ v ∈ R, ∀ w, (v ∈ N w ↔ ∃ s, w = d s ∧ v = f s) := by
  obtain ⟨a, b, hab, ha, hb⟩ := hR.exists_isPathFrom
  have hne := hab.ends_ne hpos
  refine ⟨![a, b], hab, fun s s' h' => ?_, fun v hv w => ⟨fun hw => ?_, ?_⟩⟩
  · fin_cases s <;> fin_cases s'
    exacts [rfl, absurd h' hne, absurd h'.symm hne, rfl]
  · rcases h.eq_or_eq_of_mem_strip_of_mem_N hR.adj (hR.mem_strip v hv) hw with rfl | rfl
    exacts [⟨0, rfl, (ha v hv).mp hw⟩, ⟨1, rfl, (hb v hv).mp hw⟩]
  · rintro ⟨s, rfl, hs⟩
    fin_cases s
    exacts [(ha v hv).mpr hs, (hb v hv).mpr hs]

/-- Let `c 0 0, c 0 1, c 1 0, c 1 1` be different. The pairs `c 0 0, c 0 1` and `c 1 0, c 1 1` are
different, they differ from all pairs `c 0 a, c 1 b`, and these four pairs are different. -/
private theorem ne_edges_of_corners {U : Type*} {c : Fin 2 → Fin 2 → U}
    (hc : ∀ {i s i' s'}, c i s = c i' s' → i = i' ∧ s = s') :
    (∀ i, s(c i 0, c i 1) ≠ s(c (i + 1) 0, c (i + 1) 1)) ∧
      (∀ i a b, s(c i 0, c i 1) ≠ s(c 0 a, c 1 b)) ∧
        ∀ {a b a' b'}, s(c 0 a, c 1 b) = s(c 0 a', c 1 b') → a = a' ∧ b = b' := by
  refine ⟨fun i h => ?_, fun i a b h => ?_, fun {a b a' b'} h => ?_⟩
  · rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact absurd (hc h).1 ((by decide : ∀ i : Fin 2, i ≠ i + 1) i)
  · rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      exact absurd ((hc h₁).1.symm.trans (hc h₂).1) (by decide)
  · rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    exacts [⟨(hc h₁).2, (hc h₂).2⟩, absurd (hc h₁).1 (by decide)]

/-- Suppose that the rung between `c 0 (t + σ 0 j)` and `c 1 (t + σ 1 j)` has length zero for all
`j` and `t`. Then its vertex `q j t` lies in the sets `N w` for the two ends `w` of this edge, and
in no other set `N w`. -/
private theorem exists_vertices_of_zero_rungs {U : Type*} {S : U → U → Set V} {N : U → Set V}
    {R : U → U → List V} (h : IsJStripSystem G ⊤ S N)
    (hR : ∀ u v, u ≠ v → IsUVRung G ⊤ S N u v (R u v)) {c : Fin 2 → Fin 2 → U}
    (hc : ∀ a b, c 0 a ≠ c 1 b) {σ : Fin 2 → Fin 2 → Fin 2}
    (hzero : ∀ j t, pathLength (R (c 0 (t + σ 0 j)) (c 1 (t + σ 1 j))) = 0) :
    ∃ q : Fin 2 → Fin 2 → V, ∀ j t, q j t ∈ S (c 0 (t + σ 0 j)) (c 1 (t + σ 1 j)) ∧
      ∀ w, (q j t ∈ N w ↔ ∃ i, w = c i (t + σ i j)) := by
  have hq : ∀ j t, ∃ x, x ∈ S (c 0 (t + σ 0 j)) (c 1 (t + σ 1 j)) ∧
      ∀ w, (x ∈ N w ↔ ∃ i, w = c i (t + σ i j)) := by
    intro j t
    obtain ⟨x, hxS, hx⟩ := exists_mem_of_zero_rung (hR _ _ (hc _ _)) (hzero j t)
    refine ⟨x, hxS, fun w => ⟨fun hw => ?_, ?_⟩⟩
    · rcases h.eq_or_eq_of_mem_strip_of_mem_N (hc _ _) hxS hw with h' | h'
      exacts [⟨0, h'⟩, ⟨1, h'⟩]
    · rintro ⟨i, rfl⟩
      exact (Fin.forall_fin_two (p := fun i => x ∈ N (c i (t + σ i j)))).mpr hx i
  choose q hq using hq
  exact ⟨q, hq⟩

/-- Let `R` be the vertices of a path in the strip of the edge between `c i 0` and `c i 1`, whose
only vertex in `N (c i s)` is `p s`. Let `x` lie in the strip of the edge between `c 0 (t + τ 0)`
and `c 1 (t + τ 1)`, and in the sets `N w` for the two ends `w` of this edge. Then `p (t + τ i)` is
the only neighbour of `x` on the path. -/
private theorem adj_iff_eq_end {U : Type*} {S : U → U → Set V} {N : U → Set V}
    (h : IsJStripSystem G ⊤ S N) {c : Fin 2 → Fin 2 → U}
    (hc : ∀ {i s i' s'}, c i s = c i' s' → i = i' ∧ s = s') {i : Fin 2} {R : Set V} {p : Fin 2 → V}
    (hRS : R ⊆ S (c i 0) (c i 1)) (hp : ∀ v ∈ R, ∀ w, (v ∈ N w ↔ ∃ s, w = c i s ∧ v = p s))
    {τ : Fin 2 → Fin 2} {t : Fin 2} {x : V} (hxS : x ∈ S (c 0 (t + τ 0)) (c 1 (t + τ 1)))
    (hx : ∀ w, (x ∈ N w ↔ ∃ i, w = c i (t + τ i))) {v : V} (hv : v ∈ R) :
    G.Adj v x ↔ v = p (t + τ i) := by
  rw [h.adj_iff_exists_mem_N_of_ne_edges (fun h' => absurd (hc h').2 (by decide))
    (fun h' => absurd (hc h').1 (by decide)) ((ne_edges_of_corners hc).2.1 i _ _) (hRS hv) hxS]
  constructor
  · rintro ⟨w, hw, hw'⟩
    obtain ⟨s, rfl, rfl⟩ := (hp v hv _).mp hw
    obtain ⟨i', h'⟩ := (hx _).mp hw'
    obtain ⟨rfl, rfl⟩ := hc h'
    rfl
  · rintro rfl
    exact ⟨_, (hp _ hv _).mpr ⟨_, rfl, rfl⟩, (hx _).mpr ⟨i, rfl⟩⟩

/-- Let `(S, N)` be a strip system for a complete graph, with a rung `R u v` for every edge. Let
`c 0 0, c 0 1, c 1 0, c 1 1` be different vertices of the complete graph, and let `σ` be a sign
function with odd sum. Suppose that the rungs between `c 0 0` and `c 0 1` and between `c 1 0` and
`c 1 1` have positive length, and that the rung between `c 0 (t + σ 0 j)` and `c 1 (t + σ 1 j)` has
length zero for all `j` and `t`. Then `G` contains a knot. -/
private theorem nonempty_knot_of_rungs {U : Type*} {S : U → U → Set V} {N : U → Set V}
    {R : U → U → List V} (h : IsJStripSystem G ⊤ S N)
    (hR : ∀ u v, u ≠ v → IsUVRung G ⊤ S N u v (R u v)) {c : Fin 2 → Fin 2 → U}
    (hc : ∀ {i s i' s'}, c i s = c i' s' → i = i' ∧ s = s') {σ : Fin 2 → Fin 2 → Fin 2}
    (hσ : σ 0 0 + σ 0 1 + σ 1 0 + σ 1 1 = 1)
    (hzero : ∀ j t, pathLength (R (c 0 (t + σ 0 j)) (c 1 (t + σ 1 j))) = 0)
    (hpos : ∀ i, 1 ≤ pathLength (R (c i 0) (c i 1))) : Nonempty (Knot G) := by
  have hc₁ : ∀ i, c i 0 ≠ c i 1 := fun i h' => absurd (hc h').2 (by decide)
  have hc₂ : ∀ a b, c 0 a ≠ c 1 b := fun a b h' => absurd (hc h').1 (by decide)
  obtain ⟨hPP, hPQ, hQQ⟩ := ne_edges_of_corners hc
  have hadj : ∀ {a b a' b' x y}, a ≠ b → a' ≠ b' → s(a, b) ≠ s(a', b') → x ∈ S a b → y ∈ S a' b' →
      (G.Adj x y ↔ ∃ w, x ∈ N w ∧ y ∈ N w) := fun h₁ h₂ hne hx hy =>
    h.adj_iff_exists_mem_N_of_ne_edges h₁ h₂ hne hx hy
  -- the ends of the two paths
  choose p hp hpinj hpw using fun i => exists_ends_of_rung h (d := c i) (hR _ _ (hc₁ i)) (hpos i)
  have hpS : ∀ {i v}, v ∈ R (c i 0) (c i 1) → v ∈ S (c i 0) (c i 1) := fun hv =>
    (hR _ _ (hc₁ _)).mem_strip _ hv
  have hpmem : ∀ i s, p i s ∈ R (c i 0) (c i 1) := fun i =>
    Fin.forall_fin_two.mpr (hp i).ends_mem
  -- the ends of the two antipaths
  obtain ⟨q, hq⟩ := exists_vertices_of_zero_rungs h hR hc₂ hzero
  have hqS := fun j t => (hq j t).1
  have hqN : ∀ j t i, q j t ∈ N (c i (t + σ i j)) := fun j t i => ((hq j t).2 _).mpr ⟨i, rfl⟩
  have hqw : ∀ {j t w}, q j t ∈ N w → ∃ i, w = c i (t + σ i j) := fun hw => ((hq _ _).2 _).mp hw
  have hqne : ∀ {j t j' t'}, q j t = q j' t' → t + σ 0 j = t' + σ 0 j' ∧ t + σ 1 j = t' + σ 1 j' :=
    fun h' => hQQ (h.edge_eq_of_mem_strips (hc₂ _ _) (hc₂ _ _) (hqS _ _) (h' ▸ hqS _ _))
  have hqinj : ∀ j, Function.Injective (q j) := fun j t t' h' => add_right_cancel (hqne h').1
  -- the edges between a path and the ends of the antipaths
  have hpq : ∀ i j t, ∀ v ∈ R (c i 0) (c i 1), (G.Adj v (q j t) ↔ v = p i (t + σ i j)) :=
    fun i j t v hv => adj_iff_eq_end h hc (R := {v | v ∈ R (c i 0) (c i 1)}) (fun _ => hpS) (hpw i)
      (τ := (σ · j)) (hqS j t) (hq j t).2 hv
  -- the signs at the two antipaths agree for exactly one of the two paths
  have hsign : ∀ σ : Fin 2 → Fin 2 → Fin 2, σ 0 0 + σ 0 1 + σ 1 0 + σ 1 1 = 1 → ∀ j t t',
      (∃ i, t + σ i j = t' + σ i (j + 1)) ∧
        ¬ (t + σ 0 j = t' + σ 0 (j + 1) ∧ t + σ 1 j = t' + σ 1 (j + 1)) := by decide
  exact ⟨{
    P := fun i => R (c i 0) (c i 1)
    Q := fun j => [q j 0, q j 1]
    p := p
    q := q
    sign := σ
    isPathFrom := hp
    isAntipathFrom := fun j => by
      have hne : q j 0 ≠ q j 1 := (hqinj j).ne (by decide)
      refine isPathFrom_pair ⟨hne, fun h' => ?_⟩
      rw [hadj (hc₂ _ _) (hc₂ _ _) (fun h' => absurd (add_right_cancel (hQQ h').1) (by decide))
        (hqS j 0) (hqS j 1)] at h'
      obtain ⟨w, hw, hw'⟩ := h'
      obtain ⟨i, rfl⟩ := hqw hw
      obtain ⟨i', h'⟩ := hqw hw'
      obtain ⟨rfl, h'⟩ := hc h'
      exact absurd (add_right_cancel h') (by decide)
    one_le_P := hpos
    one_le_Q := fun j => le_rfl
    disjoint_P := fun i v hv hv' =>
      hPP i (h.edge_eq_of_mem_strips (hc₁ _) (hc₁ _) (hpS hv) (hpS hv'))
    disjoint := fun i j v hv hv' => by
      rcases List.mem_pair.mp hv' with rfl | rfl <;>
        exact hPQ i _ _ (h.edge_eq_of_mem_strips (hc₁ _) (hc₂ _ _) (hpS hv) (hqS _ _))
    anticomplete := fun i u hu w hw h' => by
      obtain ⟨x, hx, hx'⟩ := (hadj (hc₁ _) (hc₁ _) (hPP i) (hpS hu) (hpS hw)).mp h'
      obtain ⟨s, rfl, -⟩ := (hpw i u hu x).mp hx
      obtain ⟨s', h', -⟩ := (hpw _ w hw _).mp hx'
      exact absurd (hc h').1 ((by decide : ∀ i : Fin 2, i ≠ i + 1) i)
    complete := fun j u hu w hw => by
      have key : ∀ t t', G.Adj (q j t) (q (j + 1) t') := fun t t' => by
        obtain ⟨⟨i, hi⟩, hne⟩ := hsign σ hσ j t t'
        exact (hadj (hc₂ _ _) (hc₂ _ _) (fun h' => hne (hQQ h')) (hqS j t) (hqS _ t')).mpr
          ⟨_, hqN j t i, hi ▸ hqN (j + 1) t' i⟩
      rcases List.mem_pair.mp hu with rfl | rfl <;> rcases List.mem_pair.mp hw with rfl | rfl <;>
        exact key _ _
    adj_iff := hpq
    not_adj_iff := fun i j s w hw => by
      obtain ⟨t, rfl⟩ : ∃ t, w = q j t := by
        rcases List.mem_pair.mp hw with rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      rw [hpq i j t _ (hpmem i s), (hpinj i).eq_iff, (hqinj j).eq_iff]
      exact (by decide : ∀ s t a : Fin 2, ¬ s = t + a ↔ t = s + a + 1) s t _
    sign_sum := hσ }⟩

/-- If `G` contains a degenerate appearance of `K₄`, then `G` contains a knot. -/
theorem IsAppearance.nonempty_knot_of_degenerate {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K) (hdeg : DegenerateK4Appearance H) :
    Nonempty (Knot G) := by
  obtain ⟨S, N, R, hSN, hforms, -⟩ := happ.exists_stripSystem
  obtain ⟨u₁, u₂, u₃, u₄, hu, -, ⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩ :=
    exists_zero_four_cycle_of_degenerate (by norm_num) hSN hforms ⟨SimpleGraph.Iso.refl⟩ hdeg
  have hR := rungChoice_of_formsLineGraph (by norm_num) hSN hforms
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or, not_false_eq_true] at hu
  obtain ⟨⟨h₁₂, h₁₃, h₁₄⟩, ⟨h₂₃, h₂₄⟩, h₃₄⟩ := hu
  refine nonempty_knot_of_rungs hSN (fun u v h => hforms.isUVRung u v h)
    (c := ![![u₁, u₃], ![u₂, u₄]])
    (σ := ![![0, 1], ![0, 0]]) ?_ (by decide) ?_ ?_
  · intro i s i' s' h
    fin_cases i <;> fin_cases s <;> fin_cases i' <;> fin_cases s' <;> simp_all
  · refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨h₁, h₃⟩,
      Fin.forall_fin_two.mpr ⟨(hR.pathLength_symm h₂₃).trans h₂,
        (hR.pathLength_symm (Ne.symm h₁₄)).trans h₄⟩⟩
  · exact Fin.forall_fin_two.mpr ⟨Nat.one_le_iff_ne_zero.mpr h₅, Nat.one_le_iff_ne_zero.mpr h₆⟩

end PaperLib.PerfectGraph
