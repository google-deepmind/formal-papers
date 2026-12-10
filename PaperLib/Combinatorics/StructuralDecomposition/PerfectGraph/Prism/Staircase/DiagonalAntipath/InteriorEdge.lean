/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.AntipathAcrossPath
import Mathlib.Tactic.TypeStar

/-!
# An interior edge near the right banister end

When `q₁` sees `a₀`, `q_k` misses `b₀`, and `q_k` sees `a₁` for a step, the theorem on an antipath
across a path gives two adjacent vertices `t, u` in the interior of the banister with `u` adjacent
to `b₀`. The vertex `t` is complete to the antipath, and `u` is complete to it except for `q₁`.

## Main results

* `exists_interior_edge_of_diagonal_antipath`: the edge `t-u`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Dropping `k` vertices from a path yields a path starting at the `k`-th vertex. -/
private theorem drop_pathFrom {G : SimpleGraph V} {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) {k : ℕ} (hk : k < p.length) :
    IsPathFrom G (p.drop k) (p[k]'hk) w :=
  ⟨isPathList_drop hp.isPathList hk,
   by rw [List.head?_drop, List.getElem?_eq_getElem hk],
   by rw [List.getLast?_drop, ite_eq_right (by omega)]; exact hp.getLast?_eq⟩

/-- An index in `[d, d + n)` lies in `(l.drop d).take n`. -/
private theorem getElem_mem_drop_take {alpha : Type*} (l : List alpha)
    {d r n : ℕ} (hdr : d ≤ r) (hrn : r - d < n) (hr : r < l.length) :
    l[r]'hr ∈ (l.drop d).take n := by
  have hk : r - d < ((l.drop d).take n).length := by
    simp only [List.length_take, List.length_drop]
    exact Nat.lt_min.mpr ⟨hrn, by omega⟩
  have hm := List.getElem_mem hk
  rw [List.getElem_take, List.getElem_drop] at hm
  have he : l[d + (r - d)]'(by omega) = l[r]'hr :=
    getElem_eq_index l _ _ (Nat.add_sub_of_le hdr)
  rwa [he] at hm

omit [Fintype V] [DecidableEq V] in
/-- If an interior vertex of a banister is complete to `Q` and `b₀` is not, there is a last
`Q`-complete index `i` in the interior of `R₀`. -/
private theorem exists_last_complete_index
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} {Q : Set V}
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (hcomplete : ∃ t' ∈ interior R₀, VertexComplete G t' Q)
    (hb₀notQ : ¬ VertexComplete G b₀ Q) :
    ∃ (i : ℕ) (hi : i < R₀.length),
      0 < i ∧ i < R₀.length - 1 ∧
      R₀[i]'hi ∈ interior R₀ ∧
      VertexComplete G (R₀[i]'hi) Q ∧
      (∀ x ∈ R₀.drop i, VertexComplete G x Q → x = R₀[i]'hi) := by
  classical
  obtain ⟨t', ht'int, ht'Q⟩ := hcomplete
  obtain ⟨it, hit, hitt⟩ := List.getElem_of_mem (interior_subset ht'int)
  have hitQ : VertexComplete G (R₀[it]'hit) Q := by simpa [hitt] using ht'Q
  have hrevComplete : ∃ j : ℕ, ∃ hj : j < R₀.length,
      VertexComplete G (R₀[R₀.length - 1 - j]'(by omega)) Q := by
    refine ⟨R₀.length - 1 - it, by omega, ?_⟩
    have he : R₀.length - 1 - (R₀.length - 1 - it) = it := by omega
    simpa [he] using hitQ
  let j : ℕ := Nat.find hrevComplete
  obtain ⟨hj, hjQ⟩ := Nat.find_spec hrevComplete
  let i : ℕ := R₀.length - 1 - j
  have hi : i < R₀.length := by omega
  have hiQ : VertexComplete G (R₀[i]'hi) Q := by simpa [i] using hjQ
  have hiMax : ∀ k : ℕ, ∀ hk : k < R₀.length, i < k →
      ¬ VertexComplete G (R₀[k]'hk) Q := by
    intro k hk hik hkQ
    refine Nat.find_min hrevComplete (m := R₀.length - 1 - k)
      (by simp only [j, i] at hik; omega) ⟨by omega, ?_⟩
    have he : R₀.length - 1 - (R₀.length - 1 - k) = k := by omega
    simpa [he] using hkQ
  have hiLast : i < R₀.length - 1 := by
    by_contra hc
    have hilast : i = R₀.length - 1 := by omega
    have hlast : R₀[R₀.length - 1]'(by omega) = b₀ :=
      getElem_last_of_getLast? hban.isPathFrom.getLast?_eq (by omega)
    exact hb₀notQ (by simpa [hilast, hlast] using hiQ)
  have hitPos : 0 < it := by
    by_contra hc
    have hi0 : it = 0 := by omega
    have hzero : R₀[0]'(by omega) = a₀ :=
      getElem_zero_of_head? hban.isPathFrom.head?_eq (by omega)
    have ht'a₀ : t' = a₀ :=
      hitt.symm.trans ((getElem_eq_index R₀ hit (by omega) hi0).trans hzero)
    exact ((mem_interior_iff_of_pathFrom hban.isPathFrom).1 ht'int).2.1 ht'a₀
  have hitLe : it ≤ i := by
    by_contra hc
    exact hiMax it hit (by omega) hitQ
  have hiPos : 0 < i := lt_of_lt_of_le hitPos hitLe
  refine ⟨i, hi, hiPos, hiLast, getElem_mem_interior hban.isPathFrom.isPathList hi hiPos (by omega),
    hiQ, ?_⟩
  intro x hx hxQ
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
  have hik : i + k < R₀.length := by
    have hk' : k < R₀.length - i := by simpa only [List.length_drop] using hk
    omega
  have hget : (R₀.drop i)[k]'hk = R₀[i + k]'hik := List.getElem_drop
  by_cases hk0 : k = 0
  · subst k
    exact hkx.symm.trans (by simpa only [Nat.add_zero] using hget)
  · exact (hiMax (i + k) hik (by omega) (by rw [← hget, hkx]; exact hxQ)).elim

omit [Fintype V] [DecidableEq V] in
/-- Gluing a proper suffix of a banister avoiding `a₀` with the reverse of a step rung forms a
path from the start of the suffix to `a₁`. -/
private theorem isPathFrom_suffix_append_rung_reverse
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {i : ℕ} (hi : i < R₀.length) (ha₀T : a₀ ∉ R₀.drop i) :
    IsPathFrom G (R₀.drop i ++ R₁.reverse) (R₀[i]'hi) a₁ := by
  have hT : IsPathFrom G (R₀.drop i) (R₀[i]'hi) b₀ := drop_pathFrom hban.isPathFrom hi
  have hR₁rev : IsPathFrom G R₁.reverse b₁ a₁ := isPathFrom_reverse hstep.rung₁.isPathFrom
  obtain ⟨_, _, _, _, _, _, _, hcross₁₀, _⟩ := formPrism_of_banister_and_step hban hstep
  have hTRdisj : ∀ x ∈ R₀.drop i, x ∉ R₁.reverse := by
    intro x hxT hxR
    exact hban.notMem x (List.mem_of_mem_drop hxT)
      (forall_mem_rung_mem_strip hstep.rung₁ x (List.mem_reverse.1 hxR))
  have hTRcross : ∀ x ∈ R₀.drop i, ∀ y ∈ R₁.reverse,
      (G.Adj x y ↔ x = b₀ ∧ y = b₁) := by
    intro x hxT y hyR
    rw [SimpleGraph.adj_comm, hcross₁₀ y (List.mem_reverse.1 hyR) x (List.mem_of_mem_drop hxT)]
    constructor
    · rintro (⟨-, hxa⟩ | h)
      · have hxa' : x = a₀ := by simpa using hxa
        exact (ha₀T (hxa' ▸ hxT)).elim
      · exact ⟨h.2, h.1⟩
    · rintro ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, rfl⟩
  exact glue_path hT hR₁rev hTRdisj hTRcross

omit [Fintype V] [DecidableEq V] in
/-- Prepending `b₀` and appending `b₁` to the reverse of the diagonal antipath `q` gives an
antipath from `b₀` to `b₁`. -/
private theorem isAntipathFrom_diagonal_bridge
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {q : List V} {q₁ qk : V} (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧ ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧ ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hleft : IsLeftStar G A C B q₁)
    (hqkb₀ : ¬ G.Adj qk b₀) :
    IsAntipathFrom G (b₀ :: (q.reverse ++ [b₁])) b₀ b₁ := by
  have hqr : IsAntipathFrom G q.reverse qk q₁ := isPathFrom_reverse hq
  have hb₀qkc : Gᶜ.Adj b₀ qk := (G.compl_adj b₀ qk).2
    ⟨fun he => not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1
      (mem_of_getLast?_eq_some hq.getLast?_eq)
      (Or.inl (he ▸ mem_of_getLast?_eq_some hban.isPathFrom.getLast?_eq)),
      fun h => hqkb₀ h.symm⟩
  have hb₁q₁c : Gᶜ.Adj b₁ q₁ := (G.compl_adj b₁ q₁).2
    ⟨fun he => hleft.notMem (Or.inl (Or.inr (he.symm ▸ hstep.rung₁.right_mem))),
      fun h => hleft.anticomplete b₁ (Or.inl hstep.rung₁.right_mem) h.symm⟩
  have hb₀b₁ : G.Adj b₀ b₁ := hban.isRightStar.complete b₁ hstep.rung₁.right_mem
  have hb₀qr : b₀ ∉ q.reverse := fun h =>
    not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 (List.mem_reverse.1 h)
      (Or.inl (mem_of_getLast?_eq_some hban.isPathFrom.getLast?_eq))
  have hb₁qr : b₁ ∉ q.reverse := fun h =>
    not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 (List.mem_reverse.1 h)
      (Or.inr (Or.inl (Or.inr hstep.rung₁.right_mem)))
  have hb₀other : ∀ x ∈ q.reverse, x ≠ qk → ¬ Gᶜ.Adj b₀ x := fun x hx hxk hc =>
    hc.2 ((leftDiagonal_of_mem_ne_last hq hqint hq₁.1 (List.mem_reverse.1 hx) hxk).2 b₀
      (Or.inr rfl)).symm
  have hb₁other : ∀ x ∈ q.reverse, x ≠ q₁ → ¬ Gᶜ.Adj b₁ x := fun x hx hx₁ hc =>
    hc.2 ((rightDiagonal_of_mem_ne_first hq hqint hqk.1 (List.mem_reverse.1 hx) hx₁).2 b₁
      (Or.inl hstep.rung₁.right_mem)).symm
  exact isPathFrom_cons_concat hqr hb₀qkc hb₁q₁c
    (fun hc => hc.2 hb₀b₁) hb₀b₁.ne hb₀qr hb₁qr hb₀other hb₁other

omit [Fintype V] [DecidableEq V] in
/-- A vertex `p[r]` in the left five-vertex window whose index differs from `s - 2`, `s - 1`, and
`s` is complete to `q`. -/
private theorem vertexComplete_of_left_window_ne
    {G : SimpleGraph V} {p q : List V} {t a₁ : V} {s r : ℕ}
    (hp : IsPathFrom G p t a₁) (hq2 : 2 ≤ q.length) (hs3 : 3 ≤ s) (hsm : s < p.length)
    (hr : r < p.length) (hr1 : s - 3 ≤ r) (hr2 : r - (s - 3) < 5)
    (hrne : r ≠ s - 2 ∧ r ≠ s - 1 ∧ r ≠ s)
    (hrel : ∀ x ∈ (p.drop (s - 3)).take 5, ∀ y ∈ q.reverse,
      ¬ G.Adj x y ↔
        (x = p[s - 2]'(by omega) ∧
          y = q.reverse[q.length - 1]'(by simp only [List.length_reverse]; omega)) ∨
        (x = p[s - 1]'(by omega) ∧
          y = q.reverse[0]'(by simp only [List.length_reverse]; omega)) ∨
        (x = p[s]'hsm ∧
          y = q.reverse[q.length - 1]'(by simp only [List.length_reverse]; omega))) :
    VertexComplete G (p[r]'hr) {z : V | z ∈ q} := by
  intro z hzq
  have hxwin : p[r]'hr ∈ (p.drop (s - 3)).take 5 := getElem_mem_drop_take p hr1 hr2 hr
  have hzqr : z ∈ q.reverse := List.mem_reverse.2 hzq
  by_contra hn
  rcases (hrel (p[r]'hr) hxwin z hzqr).1 hn with h | h | h
  · exact hrne.1 (hp.nodup.getElem_inj_iff.mp h.1)
  · exact hrne.2.1 (hp.nodup.getElem_inj_iff.mp h.1)
  · exact hrne.2.2 (hp.nodup.getElem_inj_iff.mp h.1)

omit [Fintype V] [DecidableEq V] in
/-- In the left-window outcome, the vertex right after `b₁` is `q`-complete, forcing `R₁` to have
length two. -/
private theorem length_R1_eq_two_of_left_window
    {G : SimpleGraph V} {A C B : Set V} {a₁ b₁ a₂ b₂ : V} {T R₁ R₂ : List V} {t : V}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {q : List V} {q₁ qk : V} (hq : IsAntipathFrom G q q₁ qk)
    (hleft : IsLeftStar G A C B q₁) (hq2 : 2 ≤ q.length)
    (hp : IsPathFrom G (T ++ R₁.reverse) t a₁)
    (hs2 : T.length ≤ (T ++ R₁.reverse).length - 2) (hs3 : 3 ≤ T.length)
    (hrel : ∀ x ∈ ((T ++ R₁.reverse).drop (T.length - 3)).take 5, ∀ y ∈ q.reverse,
      ¬ G.Adj x y ↔
        (x = (T ++ R₁.reverse)[T.length - 2]'(by omega) ∧
          y = q.reverse[q.length - 1]'(by simp only [List.length_reverse]; omega)) ∨
        (x = (T ++ R₁.reverse)[T.length - 1]'(by omega) ∧
          y = q.reverse[0]'(by simp only [List.length_reverse]; omega)) ∨
        (x = (T ++ R₁.reverse)[T.length]'(by omega) ∧
          y = q.reverse[q.length - 1]'(by simp only [List.length_reverse]; omega))) :
    R₁.length = 2 := by
  set p : List V := T ++ R₁.reverse
  set s : ℕ := T.length
  have hslt : s < p.length := by omega
  have hs1lt : s + 1 < p.length := by omega
  have hx₄Q : VertexComplete G (p[s + 1]'hs1lt) {z : V | z ∈ q} :=
    vertexComplete_of_left_window_ne hp hq2 hs3 hslt hs1lt (by omega) (by omega)
      ⟨by omega, by omega, by omega⟩ hrel
  have hx₄R₁ : p[s + 1]'hs1lt ∈ R₁ := by
    have hRrev : 1 < R₁.reverse.length := by
      simp only [p, s, List.length_append] at hs1lt; omega
    have hx₄rev : p[s + 1]'hs1lt ∈ R₁.reverse := by
      dsimp [p, s]; rw [List.getElem_append_right (by omega)]
      simpa only [Nat.add_sub_cancel_left] using List.getElem_mem hRrev
    exact List.mem_reverse.1 hx₄rev
  have hpS : p[s]'hslt = b₁ := by
    have hR₁rev : IsPathFrom G R₁.reverse b₁ a₁ := isPathFrom_reverse hstep.rung₁.isPathFrom
    have h0 : R₁.reverse[0]'(by simp only [p, s, List.length_append] at hslt; omega) = b₁ :=
      getElem_zero_of_head? hR₁rev.head?_eq _
    dsimp [p, s]; rw [List.getElem_append_right (le_refl T.length)]
    simpa only [Nat.sub_self] using h0
  have hx₄b₁ : p[s + 1]'hs1lt ≠ b₁ := fun he => by
    have := hp.nodup.getElem_inj_iff.mp (he.trans hpS.symm); omega
  have hx₄a₁ : p[s + 1]'hs1lt = a₁ := by
    by_contra hne₄
    have hxint : p[s + 1]'hs1lt ∈ interior R₁ :=
      (mem_interior_iff_of_pathFrom hstep.rung₁.isPathFrom).2 ⟨hx₄R₁, hne₄, hx₄b₁⟩
    exact hleft.anticomplete _ (Or.inr (hstep.rung₁.interior_mem _ hxint))
      (hx₄Q q₁ (mem_of_head?_eq_some hq.head?_eq)).symm
  have hplast : p[p.length - 1]'(by omega) = a₁ :=
    getElem_last_of_getLast? hp.getLast?_eq (by omega)
  have hlastIdx : s + 1 = p.length - 1 := hp.nodup.getElem_inj_iff.mp (hx₄a₁.trans hplast.symm)
  simp only [p, s, List.length_append, List.length_reverse] at hlastIdx; omega

omit [Fintype V] [DecidableEq V] in
/-- The left-shifted window outcome of the antipath-across-path theorem produces the interior edge
`t-u` and shows `pathLength R₁ = 1`. -/
private theorem exists_interior_edge_of_left_window
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {q : List V} {q₁ qk : V} (hq : IsAntipathFrom G q q₁ qk)
    (hleft : IsLeftStar G A C B q₁) (hq2 : 2 ≤ q.length)
    {i : ℕ} (hi : i < R₀.length) (hiPos : 0 < i)
    (htint : R₀[i]'hi ∈ interior R₀) (htQ : VertexComplete G (R₀[i]'hi) {z : V | z ∈ q})
    (hTuniq : ∀ x ∈ R₀.drop i, VertexComplete G x {z : V | z ∈ q} → x = R₀[i]'hi)
    (hp : IsPathFrom G (R₀.drop i ++ R₁.reverse) (R₀[i]'hi) a₁)
    (hs2 : (R₀.drop i).length ≤ (R₀.drop i ++ R₁.reverse).length - 2)
    (hs3 : 3 ≤ (R₀.drop i).length)
    (hrel : ∀ x ∈ ((R₀.drop i ++ R₁.reverse).drop ((R₀.drop i).length - 3)).take 5,
      ∀ y ∈ q.reverse,
        ¬ G.Adj x y ↔
          (x = (R₀.drop i ++ R₁.reverse)[(R₀.drop i).length - 2]'(by omega) ∧
            y = q.reverse[q.length - 1]'(by simp only [List.length_reverse]; omega)) ∨
          (x = (R₀.drop i ++ R₁.reverse)[(R₀.drop i).length - 1]'(by omega) ∧
            y = q.reverse[0]'(by simp only [List.length_reverse]; omega)) ∨
          (x = (R₀.drop i ++ R₁.reverse)[(R₀.drop i).length]'(by omega) ∧
            y = q.reverse[q.length - 1]'(by simp only [List.length_reverse]; omega))) :
    ∃ t u : V,
      t ∈ interior R₀ ∧ u ∈ interior R₀ ∧ G.Adj t u ∧ G.Adj u b₀ ∧
      ¬ G.Adj t b₀ ∧ VertexComplete G t {z : V | z ∈ q} ∧
      VertexComplete G u {z : V | z ∈ q ∧ z ≠ q₁} ∧ ¬ G.Adj u q₁ ∧
      pathLength R₁ = 1 := by
  let t : V := R₀[i]'hi
  set T : List V := R₀.drop i
  set p : List V := T ++ R₁.reverse
  set s : ℕ := T.length
  have hT : IsPathFrom G T t b₀ := drop_pathFrom hban.isPathFrom hi
  have hslt : s < p.length := by omega
  have hsm3lt : s - 3 < p.length := by omega
  have hsm2lt : s - 2 < p.length := by omega
  have hx₀Q : VertexComplete G (p[s - 3]'hsm3lt) {z : V | z ∈ q} :=
    vertexComplete_of_left_window_ne hp hq2 hs3 hslt hsm3lt (le_refl _) (by omega)
      ⟨by omega, by omega, by omega⟩ hrel
  have hx₀T : p[s - 3]'hsm3lt ∈ T := by
    dsimp [p, s]; rw [List.getElem_append_left (by omega)]; exact List.getElem_mem (by omega)
  have hp0 : p[0]'(by omega) = t := getElem_zero_of_head? hp.head?_eq (by omega)
  have hsEq : s = 3 := by
    have he : p[s - 3]'hsm3lt = p[0]'(by omega) := (hTuniq _ hx₀T hx₀Q).trans hp0.symm
    have := hp.nodup.getElem_inj_iff.mp he; omega
  have hR₁len : R₁.length = 2 :=
    length_R1_eq_two_of_left_window hstep hq hleft hq2 hp hs2 hs3 hrel
  let u : V := p[s - 2]'hsm2lt
  have huwin : u ∈ (p.drop (s - 3)).take 5 := getElem_mem_drop_take p (by omega) (by omega) hsm2lt
  have hqr : IsAntipathFrom G q.reverse qk q₁ := isPathFrom_reverse hq
  have hqrLast : q.reverse[q.length - 1]'(by simp only [List.length_reverse]; omega) = q₁ :=
    (getElem_eq_index q.reverse _ _ (by simp only [List.length_reverse])).trans
      (getElem_last_of_getLast? hqr.getLast?_eq (by simp only [List.length_reverse]; omega))
  have hq₁qr : q₁ ∈ q.reverse := List.mem_reverse.2 (mem_of_head?_eq_some hq.head?_eq)
  have huq₁ : ¬ G.Adj u q₁ := (hrel u huwin q₁ hq₁qr).2 (Or.inl ⟨rfl, hqrLast.symm⟩)
  have huQ : VertexComplete G u {z : V | z ∈ q ∧ z ≠ q₁} := by
    intro z hz; by_contra hn
    rcases (hrel u huwin z (List.mem_reverse.2 hz.1)).1 hn with h | h | h
    · exact hz.2 (h.2.trans hqrLast)
    · have := hp.nodup.getElem_inj_iff.mp h.1; omega
    · have := hp.nodup.getElem_inj_iff.mp h.1; omega
  have huT : u = T[1]'(by dsimp [s] at hsEq; omega) := by
    dsimp [u, p, s]; rw [List.getElem_append_left (by omega)]
    exact getElem_eq_index T _ _ (by omega)
  have hTlen : T.length = R₀.length - i := List.length_drop
  have hi1 : i + 1 < R₀.length := by dsimp [s] at hsEq; omega
  have huR₀ : u = R₀[i + 1]'hi1 := huT.trans List.getElem_drop
  have huit : u ∈ interior R₀ :=
    huR₀ ▸ getElem_mem_interior hban.isPathFrom.isPathList hi1 (by omega)
      (by dsimp [s] at hsEq; omega)
  have hT0 : T[0]'(by dsimp [s] at hsEq; omega) = t :=
    getElem_zero_of_head? hT.head?_eq (by dsimp [s] at hsEq; omega)
  have hTlast : T[T.length - 1]'(by dsimp [s] at hsEq; omega) = b₀ :=
    getElem_last_of_getLast? hT.getLast?_eq (by dsimp [s] at hsEq; omega)
  have hT2 : T[2]'(by dsimp [s] at hsEq; omega) = b₀ :=
    (getElem_eq_index T _ _ (by dsimp [s] at hsEq; omega)).trans hTlast
  have htu : G.Adj t u := by
    have ha := path_adj_succ hT.isPathList (i := 0) (by dsimp [s] at hsEq; omega)
    rwa [hT0, ← huT] at ha
  have hub₀ : G.Adj u b₀ := by
    have ha := path_adj_succ hT.isPathList (i := 1) (by dsimp [s] at hsEq; omega)
    rwa [← huT, hT2] at ha
  have htb₀ : ¬ G.Adj t b₀ := by
    have hn := path_ends_not_adj hT.isPathList (by dsimp [s] at hsEq; omega)
    rwa [hT0, hTlast] at hn
  exact ⟨t, u, htint, huit, htu, hub₀, htb₀, htQ, huQ, huq₁, by rw [pathLength.eq_1, hR₁len]⟩

omit [Fintype V] [DecidableEq V] in
/-- The right-shifted window outcome of the antipath-across-path theorem is impossible because
`q₁` is a left-star and cannot see an interior vertex of `R₁`. -/
private theorem false_of_right_window
    {G : SimpleGraph V} {A C B : Set V} {a₁ b₁ a₂ b₂ : V} {T R₁ R₂ : List V} {t : V}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {q : List V} {q₁ qk : V} (hq : IsAntipathFrom G q q₁ qk)
    (hleft : IsLeftStar G A C B q₁) (hne : q₁ ≠ qk) (hq2 : 2 ≤ q.length)
    (hp : IsPathFrom G (T ++ R₁.reverse) t a₁)
    (hs1 : 2 ≤ T.length)
    (hsm3 : T.length ≤ (T ++ R₁.reverse).length - 3)
    (hrel : ∀ x ∈ ((T ++ R₁.reverse).drop (T.length - 2)).take 5, ∀ y ∈ q.reverse,
      ¬ G.Adj x y ↔
        (x = (T ++ R₁.reverse)[T.length - 1]'(by omega) ∧
          y = q.reverse[0]'(by simp only [List.length_reverse]; omega)) ∨
        (x = (T ++ R₁.reverse)[T.length]'(by omega) ∧
          y = q.reverse[q.length - 1]'(by simp only [List.length_reverse]; omega)) ∨
        (x = (T ++ R₁.reverse)[T.length + 1]'(by omega) ∧
          y = q.reverse[0]'(by simp only [List.length_reverse]; omega))) :
    False := by
  set p : List V := T ++ R₁.reverse
  set s : ℕ := T.length
  have hs1p : s + 1 < p.length := by omega
  let x : V := p[s + 1]'hs1p
  have hxwin : x ∈ (p.drop (s - 2)).take 5 :=
    getElem_mem_drop_take p (by omega) (by omega) hs1p
  have hxR₁ : x ∈ R₁ := by
    have hRrev : 1 < R₁.reverse.length := by
      simp only [p, s, List.length_append] at hsm3
      omega
    have hxrev : x ∈ R₁.reverse := by
      dsimp [x, p, s]
      rw [List.getElem_append_right (by omega)]
      simpa only [Nat.add_sub_cancel_left] using List.getElem_mem hRrev
    exact List.mem_reverse.1 hxrev
  have hpS : p[s]'(by omega) = b₁ := by
    have hR₁rev : IsPathFrom G R₁.reverse b₁ a₁ := isPathFrom_reverse hstep.rung₁.isPathFrom
    have h0 : R₁.reverse[0]'(by simp only [p, s, List.length_append] at hsm3; omega) = b₁ :=
      getElem_zero_of_head? hR₁rev.head?_eq _
    dsimp [p, s]
    rw [List.getElem_append_right (le_refl T.length)]
    simpa only [Nat.sub_self] using h0
  have hplast : p[p.length - 1]'(by omega) = a₁ :=
    getElem_last_of_getLast? hp.getLast?_eq (by omega)
  have hxb₁ : x ≠ b₁ := fun he => by
    have := hp.nodup.getElem_inj_iff.mp (he.trans hpS.symm)
    omega
  have hxa₁ : x ≠ a₁ := fun he => by
    have := hp.nodup.getElem_inj_iff.mp (he.trans hplast.symm)
    omega
  have hxC : x ∈ C := hstep.rung₁.interior_mem x
    ((mem_interior_iff_of_pathFrom hstep.rung₁.isPathFrom).2 ⟨hxR₁, hxa₁, hxb₁⟩)
  have hqr : IsAntipathFrom G q.reverse qk q₁ := isPathFrom_reverse hq
  have hqr0 : q.reverse[0]'(by simp only [List.length_reverse]; omega) = qk :=
    getElem_zero_of_head? hqr.head?_eq (by simp only [List.length_reverse]; omega)
  have hxq₁ : G.Adj x q₁ := by
    by_contra hn
    rcases (hrel x hxwin q₁ (List.mem_reverse.2 (mem_of_head?_eq_some hq.head?_eq))).1 hn with
      h | h | h
    · have := hp.nodup.getElem_inj_iff.mp h.1; omega
    · have := hp.nodup.getElem_inj_iff.mp h.1; omega
    · exact hne (h.2.trans hqr0)
  exact hleft.anticomplete x (Or.inr hxC) hxq₁.symm

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and the staircase strongly maximal. Let `q` be an antipath from `q₁` to `q_k`
with the diagonal pattern, with `q₁` adjacent to `a₀` and `q_k` not adjacent to `b₀`, and let `q_k`
see `a₁` for a step `a₁-R₁-b₁`, `a₂-R₂-b₂`. Then there are adjacent vertices `t, u` in the interior
of the banister such that `u` sees `b₀`, `t` misses `b₀`, `t` is complete to `q`, `u` is complete to
`q` except `q₁`, `u` misses `q₁`, and `R₁` has length one. -/
theorem exists_interior_edge_of_diagonal_antipath [Finite V]
    (G : SimpleGraph V)
    (hG : IsBerge G)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (q : List V) (q₁ qk : V) (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧
      ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧
      ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hleft : IsLeftStar G A C B q₁)
    (hqa₀ : G.Adj q₁ a₀)
    (hqodd : Odd q.length)
    (hcomplete : ∃ t ∈ interior R₀, VertexComplete G t {z : V | z ∈ q})
    (hqkb₀ : ¬ G.Adj qk b₀)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hqka₁ : G.Adj qk a₁) :
    ∃ t u : V,
      t ∈ interior R₀ ∧ u ∈ interior R₀ ∧ G.Adj t u ∧ G.Adj u b₀ ∧
      ¬ G.Adj t b₀ ∧ VertexComplete G t {z : V | z ∈ q} ∧
      VertexComplete G u {z : V | z ∈ q ∧ z ≠ q₁} ∧ ¬ G.Adj u q₁ ∧
      pathLength R₁ = 1 := by
  have := Fintype.ofFinite V
  classical
  let Q : Set V := {z : V | z ∈ q}
  have hS := hK.1.1.stepConnected
  have hban := hK.1.1.isBanister
  have hne : q₁ ≠ qk := endpoint_ne hq₁ hqk
  have hq2 : 2 ≤ q.length := two_le_length_of_ne hq hne
  have hb₀notQ : ¬ VertexComplete G b₀ Q := fun hbQ =>
    hqkb₀ (hbQ qk (mem_of_getLast?_eq_some hq.getLast?_eq)).symm
  obtain ⟨i, hi, hiPos, hiLast, htint, htQ, hTuniq⟩ :=
    exists_last_complete_index hban hcomplete hb₀notQ
  let t : V := R₀[i]'hi
  let T : List V := R₀.drop i
  have ha₀T : a₀ ∉ T := by
    intro haT
    have haQ : VertexComplete G a₀ Q := by
      intro z hz
      by_cases hz₁ : z = q₁
      · exact hz₁ ▸ hqa₀.symm
      · exact ((rightDiagonal_of_mem_ne_first hq hqint hqk.1 hz hz₁).2 a₀ (Or.inr rfl)).symm
    exact ((mem_interior_iff_of_pathFrom hban.isPathFrom).1 htint).2.1 (hTuniq a₀ haT haQ).symm
  let p : List V := T ++ R₁.reverse
  have hp : IsPathFrom G p t a₁ := isPathFrom_suffix_append_rung_reverse hban hstep hi ha₀T
  let s : ℕ := T.length
  have hR₁len2 : 2 ≤ R₁.length :=
    two_le_length_of_ne hstep.rung₁.isPathFrom fun he =>
      Set.disjoint_left.mp hS.disjoint.1 hstep.rung₁.left_mem (he ▸ hstep.rung₁.right_mem)
  have hs1 : 2 ≤ s := by simp only [s, T, List.length_drop]; omega
  have hs2 : s ≤ p.length - 2 := by
    simp only [s, p, List.length_append, List.length_reverse]; omega
  have hpSm1 : p[s - 1]'(by omega) = b₀ := by
    have hT : IsPathFrom G T t b₀ := drop_pathFrom hban.isPathFrom hi
    dsimp [p, s]
    rw [List.getElem_append_left (by omega)]
    exact getElem_last_of_getLast? hT.getLast?_eq (by omega)
  have hpS : p[s]'(by omega) = b₁ := by
    have hR₁rev : IsPathFrom G R₁.reverse b₁ a₁ := isPathFrom_reverse hstep.rung₁.isPathFrom
    dsimp [p, s]
    rw [List.getElem_append_right (le_refl T.length)]
    simpa only [Nat.sub_self] using
      getElem_zero_of_head? hR₁rev.head?_eq (by simp only [List.length_reverse]; omega)
  have hantiIdx : IsAntipathFrom G (p[s - 1] :: (q.reverse ++ [p[s]])) p[s - 1] p[s] := by
    simpa only [hpSm1, hpS] using
      isAntipathFrom_diagonal_bridge hban hstep hq hqint hq₁ hqk hleft hqkb₀
  have ha₁Q : VertexComplete G a₁ Q := by
    intro z hz
    by_cases hzk : z = qk
    · exact hzk ▸ hqka₁.symm
    · exact ((leftDiagonal_of_mem_ne_last hq hqint hq₁.1 hz hzk).2 a₁
        (Or.inl hstep.rung₁.left_mem)).symm
  have htTake : t ∈ p.take (s - 1) := mem_of_head?_eq_some <| by
    rw [List.head?_take, ite_eq_right (by omega)]
    exact hp.head?_eq
  have ha₁Drop : a₁ ∈ p.drop (s + 1) := by
    have hR₁rev : IsPathFrom G R₁.reverse b₁ a₁ := isPathFrom_reverse hstep.rung₁.isPathFrom
    have haMem : a₁ ∈ R₁.reverse := mem_of_getLast?_eq_some hR₁rev.getLast?_eq
    have hcons : b₁ :: R₁.reverse.tail = R₁.reverse :=
      List.cons_head?_tail (by rw [hR₁rev.head?_eq]; exact Option.mem_def.mpr rfl)
    have haRev : a₁ ∈ R₁.reverse.tail := by
      rw [← hcons, List.mem_cons] at haMem
      exact haMem.resolve_left fun he =>
        Set.disjoint_left.mp hS.disjoint.1 hstep.rung₁.left_mem (he ▸ hstep.rung₁.right_mem)
    have hdropT : T.drop (T.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
    simpa [p, s, List.drop_append, hdropT] using haRev
  have hqleft : ∀ x ∈ q.reverse, ∃ y ∈ p.take (s - 1), G.Adj x y := fun x hx =>
    ⟨t, htTake, (htQ x (List.mem_reverse.1 hx)).symm⟩
  have hqright : ∀ x ∈ q.reverse, ∃ y ∈ p.drop (s + 1), G.Adj x y := fun x hx =>
    ⟨a₁, ha₁Drop, (ha₁Q x (List.mem_reverse.1 hx)).symm⟩
  rcases antipath_across_path_nonedges G hG p.length q.length s p q.reverse hp.isPathList rfl
      hs1 hs2 (by simp) hq2 hqodd hantiIdx hqleft hqright with
    ⟨hs3, hrel⟩ | ⟨hsm3, hrel⟩
  · exact exists_interior_edge_of_left_window hban hstep hq hleft hq2 hi hiPos htint htQ
      hTuniq hp hs2 hs3 hrel
  · exact (false_of_right_window hstep hq hleft hne hq2 hp hs1 hsm3 hrel).elim

end PaperLib.PerfectGraph
