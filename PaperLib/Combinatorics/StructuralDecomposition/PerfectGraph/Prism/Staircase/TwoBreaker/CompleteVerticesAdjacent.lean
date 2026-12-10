/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# The first and last `Q`-complete vertices are adjacent

Let `s` and `t` be the first and last vertices of the banister complete to `Q`. If they were not
adjacent, the segment between them would be odd and would contain another `Q`-complete vertex `u`.
Then the path through `s`, `a₀`, the second rung, `b₀` and `t` is odd, and `u` contradicts the
attachment parity lemma.

## Main results

* `adj_first_last_complete`: `s` and `t` are adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- If the first and last `Q`-complete vertices on `R₀` are not adjacent, then some vertex strictly
between them on `R₀` is also complete to `Q`. -/
private theorem exists_strictly_between_complete [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G) {Q : Set V} (hQanti : AnticonnectedSet G Q)
    {a₀ a₁ b₀ : V} {R₀ : List V} (hR₀ : IsPathFrom G R₀ a₀ b₀)
    (ha₁R₀ : ∀ (k : ℕ) (hk : k < R₀.length), G.Adj a₁ (R₀[k]'hk) ↔ k = 0)
    (hR₀Q : ∀ w ∈ R₀, w ∉ Q) (ha₁Q : VertexComplete G a₁ Q)
    {iS iT : ℕ} (hiS : iS < R₀.length) (hiT : iT < R₀.length)
    (hlt : iS < iT) (hgap : iS + 2 ≤ iT)
    (hsQ : VertexComplete G (R₀[iS]'hiS) Q) (htQ : VertexComplete G (R₀[iT]'hiT) Q)
    (hoddS : Odd iS) (hoddT : Odd (R₀.length - 1 - iT)) (hoddR₀ : Odd (pathLength R₀)) :
    ∃ (m : ℕ) (hm : m < R₀.length), iS < m ∧ m < iT ∧ VertexComplete G (R₀[m]'hm) Q := by
  have := Fintype.ofFinite V
  classical
  have hoddD : Odd (iT - iS) := by
    obtain ⟨p, hp⟩ := hoddS
    obtain ⟨q, hq⟩ := hoddT
    obtain ⟨r, hr⟩ := hoddR₀
    rw [pathLength.eq_1] at hr
    exact ⟨r - p - q - 1, by omega⟩
  let M : List V := (R₀.drop iS).take (iT - iS + 1)
  have hMlen : M.length = iT - iS + 1 := length_slice R₀ (by omega) hiT
  have hMfrom : IsPathFrom G M (R₀[iS]'hiS) (R₀[iT]'hiT) := isPathFrom_slice hR₀.isPathList hlt hiT
  have hMmem : ∀ x ∈ M, ∃ (k : ℕ) (hk : k < R₀.length), iS ≤ k ∧ k ≤ iT ∧ R₀[k]'hk = x :=
    fun x hx => (mem_slice_iff R₀ (le_of_lt hlt) hiT).mp hx
  have hMQ : ∀ x ∈ M, x ∉ Q := fun x hx => by
    obtain ⟨k, hk, -, -, rfl⟩ := hMmem x hx
    exact hR₀Q _ (List.getElem_mem hk)
  have hMedge : ∃ u ∈ M, ∃ v ∈ M, EdgeComplete G Q u v := by
    by_contra hno
    obtain ⟨w, hwint, hadj⟩ := exists_interior_adj_of_vertexComplete G hG Q hQanti M
      (R₀[iS]'hiS) (R₀[iT]'hiT) hMfrom hMQ (by rw [pathLength.eq_1, hMlen]; simpa using hoddD)
      hsQ htQ hno a₁ ha₁Q
    obtain ⟨k, hk, hk1, _, rfl⟩ := (mem_interior_slice_iff hR₀.isPathList hlt hiT).mp hwint
    have := (ha₁R₀ k hk).mp hadj
    omega
  obtain ⟨u, huM, v, hvM, hadjuv, huQ, hvQ⟩ := hMedge
  obtain ⟨p, hp, hp1, hp2, rfl⟩ := hMmem u huM
  obtain ⟨q, hq, hq1, hq2, rfl⟩ := hMmem v hvM
  have hpq : p + 1 = q ∨ q + 1 = p := (path_adj_iff hR₀.isPathList hp hq).mp hadjuv
  by_cases hp' : iS < p ∧ p < iT
  · exact ⟨p, hp, hp'.1, hp'.2, huQ⟩
  · exact ⟨q, hq, by omega, by omega, hvQ⟩

/-- Gluing the reversed prefix of `R₀` up to `iS`, the rung `R₂`, and the reversed suffix of `R₀`
from `iT` yields an induced path from `R₀[iS]` to `R₀[iT]`. -/
private theorem isPathFrom_detour_via_second_rung
    {G : SimpleGraph V} {a₀ a₂ b₀ b₂ : V} {R₀ R₂ : List V}
    (hR₀ : IsPathFrom G R₀ a₀ b₀) (hR₂ : IsPathFrom G R₂ a₂ b₂)
    (hc02 : ∀ u ∈ R₀, ∀ v ∈ R₂, G.Adj u v ↔ (u = a₀ ∧ v = a₂) ∨ (u = b₀ ∧ v = b₂))
    (hdisj : ∀ x ∈ R₀, x ∉ R₂)
    {iS iT : ℕ} (hiS : iS < R₀.length) (hiT : iT < R₀.length)
    (hiS0 : 0 < iS) (hiTlast : iT < R₀.length - 1) (hgap : iS + 2 ≤ iT) :
    let W₁ : List V := ((R₀.drop 0).take (iS - 0 + 1)).reverse
    let W₃ : List V := ((R₀.drop iT).take (R₀.length - 1 - iT + 1)).reverse
    IsPathFrom G ((W₁ ++ R₂) ++ W₃) (R₀[iS]'hiS) (R₀[iT]'hiT) := by
  intro W₁ W₃
  have hlen0 : 0 < R₀.length := path_length_pos hR₀.isPathList
  have hlen2 : 0 < R₂.length := path_length_pos hR₂.isPathList
  have h00 : R₀[0]'hlen0 = a₀ := getElem_zero_of_head? hR₀.head?_eq hlen0
  have h0last : R₀[R₀.length - 1]'(by omega) = b₀ := getElem_last_of_getLast? hR₀.getLast?_eq hlen0
  have h2last : R₂[R₂.length - 1]'(by omega) = b₂ := getElem_last_of_getLast? hR₂.getLast?_eq hlen2
  have hW₁from : IsPathFrom G W₁ (R₀[iS]'hiS) a₀ := by
    have h := isPathFrom_reverse (isPathFrom_slice hR₀.isPathList hiS0 hiS)
    rwa [h00] at h
  have hW₃from : IsPathFrom G W₃ b₀ (R₀[iT]'hiT) := by
    have h := isPathFrom_reverse (isPathFrom_slice hR₀.isPathList hiTlast (by omega))
    rwa [h0last] at h
  have hW₁mem : ∀ x ∈ W₁, ∃ (k : ℕ) (hk : k < R₀.length), k ≤ iS ∧ R₀[k]'hk = x := fun x hx =>
    let ⟨k, hk, _, h2, h3⟩ := (mem_slice_iff R₀ (by omega) hiS).mp (List.mem_reverse.mp hx)
    ⟨k, hk, h2, h3⟩
  have hW₃mem : ∀ x ∈ W₃, ∃ (k : ℕ) (hk : k < R₀.length), iT ≤ k ∧ R₀[k]'hk = x := fun x hx =>
    let ⟨k, hk, h1, _, h3⟩ := (mem_slice_iff R₀ (by omega) (by omega)).mp (List.mem_reverse.mp hx)
    ⟨k, hk, h1, h3⟩
  have hglue1 : IsPathFrom G (W₁ ++ R₂) (R₀[iS]'hiS) b₂ := by
    refine glue_path hW₁from hR₂
      (fun x hx => let ⟨_, hk, _, hkx⟩ := hW₁mem x hx; hkx ▸ hdisj _ (List.getElem_mem hk)) ?_
    intro x hx y hy
    obtain ⟨k, hk, hkS, rfl⟩ := hW₁mem x hx
    rw [hc02 _ (List.getElem_mem hk) y hy]
    exact ⟨fun h => h.elim id (fun ⟨h1, _⟩ => absurd (h1.trans h0last.symm)
      (path_ne_of_ne_index hR₀.isPathList hk (by omega) (by omega))), Or.inl⟩
  refine glue_path hglue1 hW₃from ?_ ?_
  · intro x hx hxW₃
    rcases List.mem_append.mp hx with hx1 | hx2
    · obtain ⟨k, hk, hkS, rfl⟩ := hW₁mem x hx1
      obtain ⟨l, hl, hlT, hlx⟩ := hW₃mem _ hxW₃
      exact path_ne_of_ne_index hR₀.isPathList hl hk (by omega) hlx
    · obtain ⟨l, hl, -, rfl⟩ := hW₃mem x hxW₃
      exact hdisj _ (List.getElem_mem hl) hx2
  · intro x hx y hy
    obtain ⟨l, hl, hlT, rfl⟩ := hW₃mem y hy
    rcases List.mem_append.mp hx with hx1 | hx2
    · obtain ⟨k, hk, hkS, rfl⟩ := hW₁mem x hx1
      refine ⟨fun hadj => by have := (path_adj_iff hR₀.isPathList hk hl).mp hadj; omega,
        fun ⟨h1, _⟩ => absurd (h1.trans h2last.symm)
          (fun he => hdisj _ (List.getElem_mem hk) (he ▸ List.getElem_mem (by omega)))⟩
    · refine ⟨fun hadj => ?_,
        fun ⟨h1, h2⟩ => ((hc02 _ (List.getElem_mem hl) x hx2).mpr (Or.inr ⟨h2, h1⟩)).symm⟩
      rcases (hc02 _ (List.getElem_mem hl) x hx2).mp hadj.symm with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd (h1.trans h00.symm) (path_ne_of_ne_index hR₀.isPathList hl hlen0 (by omega))
      · exact ⟨h2, h1⟩

/-- Let `G` be Berge and `Q` anticonnected. Let `R₀` be an odd path from `a₀` to `b₀` and `R₂` an
odd path from `a₂` to `b₂` joined to it only by `a₀a₂` and `b₀b₂`. Let `s` be the first and `t` the
last `Q`-complete vertex of `R₀`, with odd end segments, and let the second rung and `a₁` satisfy
the conditions of the step. Then `s` and `t` are adjacent. -/
theorem adj_first_last_complete [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (Q : Set V) (hQanti : AnticonnectedSet G Q)
    (a₀ a₁ a₂ b₀ b₂ : V) (R₀ R₂ : List V)
    (hR₀ : IsPathFrom G R₀ a₀ b₀) (hR₂ : IsPathFrom G R₂ a₂ b₂)
    (hc02 : ∀ u ∈ R₀, ∀ v ∈ R₂, (G.Adj u v ↔ (u = a₀ ∧ v = a₂) ∨ (u = b₀ ∧ v = b₂)))
    (ha₁R₀ : ∀ (k : ℕ) (hk : k < R₀.length), (G.Adj a₁ (R₀[k]'hk) ↔ k = 0))
    (hdisj : ∀ x ∈ R₀, x ∉ R₂)
    (hR₀Q : ∀ w ∈ R₀, w ∉ Q) (hR₂Q : ∀ w ∈ R₂, w ∉ Q)
    (hR₂nc : ∀ w ∈ R₂, ¬ VertexComplete G w Q)
    (ha₁Q : VertexComplete G a₁ Q)
    (iS iT : ℕ) (hiS : iS < R₀.length) (hiT : iT < R₀.length)
    (hiS0 : 0 < iS) (hiTlast : iT < R₀.length - 1) (hlt : iS < iT)
    (hminS : ∀ (k : ℕ) (hk : k < R₀.length), k < iS → ¬ VertexComplete G (R₀[k]'hk) Q)
    (hmaxT : ∀ (k : ℕ) (hk : k < R₀.length), iT < k → ¬ VertexComplete G (R₀[k]'hk) Q)
    (hsQ : VertexComplete G (R₀[iS]'hiS) Q) (htQ : VertexComplete G (R₀[iT]'hiT) Q)
    (hoddS : Odd iS) (hoddT : Odd (R₀.length - 1 - iT)) (hoddR₀ : Odd (pathLength R₀))
    (hoddR₂ : Odd (pathLength R₂)) :
    G.Adj (R₀[iS]'hiS) (R₀[iT]'hiT) := by
  have := Fintype.ofFinite V
  classical
  by_contra hst
  have hlen0 : 0 < R₀.length := path_length_pos hR₀.isPathList
  have h00 : R₀[0]'hlen0 = a₀ := getElem_zero_of_head? hR₀.head?_eq hlen0
  have h0last : R₀[R₀.length - 1]'(by omega) = b₀ := getElem_last_of_getLast? hR₀.getLast?_eq hlen0
  have hget0 : ∀ (k l : ℕ) (hk : k < R₀.length) (hl : l < R₀.length),
      k = l → R₀[k]'hk = R₀[l]'hl := by rintro k l hk hl rfl; rfl
  have hgap : iS + 2 ≤ iT := by
    by_contra hcon
    have h := path_adj_succ hR₀.isPathList (i := iS) (by omega)
    exact hst (hget0 iT (iS + 1) hiT (by omega) (by omega) ▸ h)
  obtain ⟨m, hm, hm1, hm2, hmQ⟩ := exists_strictly_between_complete hG hQanti hR₀ ha₁R₀ hR₀Q ha₁Q
    hiS hiT hlt hgap hsQ htQ hoddS hoddT hoddR₀
  let W₁ : List V := ((R₀.drop 0).take (iS - 0 + 1)).reverse
  let W₃ : List V := ((R₀.drop iT).take (R₀.length - 1 - iT + 1)).reverse
  let W : List V := (W₁ ++ R₂) ++ W₃
  have hW : IsPathFrom G W (R₀[iS]'hiS) (R₀[iT]'hiT) :=
    isPathFrom_detour_via_second_rung hR₀ hR₂ hc02 hdisj hiS hiT hiS0 hiTlast hgap
  have hW₁mem : ∀ x ∈ W₁, ∃ (k : ℕ) (hk : k < R₀.length), k ≤ iS ∧ R₀[k]'hk = x := fun x hx =>
    let ⟨k, hk, _, h2, h3⟩ := (mem_slice_iff R₀ (by omega) hiS).mp (List.mem_reverse.mp hx)
    ⟨k, hk, h2, h3⟩
  have hW₃mem : ∀ x ∈ W₃, ∃ (k : ℕ) (hk : k < R₀.length), iT ≤ k ∧ R₀[k]'hk = x := fun x hx =>
    let ⟨k, hk, h1, _, h3⟩ := (mem_slice_iff R₀ (by omega) (by omega)).mp (List.mem_reverse.mp hx)
    ⟨k, hk, h1, h3⟩
  have hWmem : ∀ x ∈ W, x ∈ W₁ ∨ x ∈ R₂ ∨ x ∈ W₃ := fun x hx =>
    (List.mem_append.mp hx).elim (fun h => (List.mem_append.mp h).imp id Or.inl) (Or.inr ∘ Or.inr)
  have hWQ : ∀ x ∈ W, x ∉ Q := fun x hx => by
    rcases hWmem x hx with h | h | h
    · obtain ⟨_, hk, -, rfl⟩ := hW₁mem x h; exact hR₀Q _ (List.getElem_mem hk)
    · exact hR₂Q x h
    · obtain ⟨_, hk, -, rfl⟩ := hW₃mem x h; exact hR₀Q _ (List.getElem_mem hk)
  have hWcomplete : ∀ x ∈ W, VertexComplete G x Q → x = R₀[iS]'hiS ∨ x = R₀[iT]'hiT := by
    intro x hx hxQ
    rcases hWmem x hx with h | h | h
    · obtain ⟨k, hk, hkS, rfl⟩ := hW₁mem x h
      exact (lt_or_eq_of_le hkS).elim (fun h' => absurd hxQ (hminS k hk h'))
        (fun h' => Or.inl (hget0 _ _ hk hiS h'))
    · exact absurd hxQ (hR₂nc x h)
    · obtain ⟨k, hk, hkT, rfl⟩ := hW₃mem x h
      exact (lt_or_eq_of_le hkT).elim (fun h' => absurd hxQ (hmaxT k hk h'))
        (fun h' => Or.inr (hget0 _ _ hk hiT h'.symm))
  have hWnoedge : ¬ ∃ x ∈ W, ∃ y ∈ W, EdgeComplete G Q x y := by
    rintro ⟨x, hx, y, hy, hadj, hxQ, hyQ⟩
    rcases hWcomplete x hx hxQ with rfl | rfl <;> rcases hWcomplete y hy hyQ with rfl | rfl
    · exact G.irrefl hadj
    · exact hst hadj
    · exact hst hadj.symm
    · exact G.irrefl hadj
  have hWodd : Odd (pathLength W) := by
    have hW₁len : W₁.length = iS + 1 := by
      rw [List.length_reverse, length_slice R₀ (by omega) hiS]; omega
    have hW₃len : W₃.length = R₀.length - 1 - iT + 1 :=
      (List.length_reverse).trans
        (length_slice R₀ (by omega) (by omega : R₀.length - 1 < R₀.length))
    have h2 : R₂.length = pathLength R₂ + 1 := length_eq_pathLength_add_one hR₂.isPathList
    obtain ⟨p', hp'⟩ := hoddS; obtain ⟨q', hq'⟩ := hoddT; obtain ⟨r', hr'⟩ := hoddR₂
    refine ⟨p' + q' + r' + 2, ?_⟩
    rw [pathLength.eq_1]
    simp only [W, List.length_append, hW₁len, hW₃len, h2]
    omega
  obtain ⟨w, hwint, hadjw⟩ := exists_interior_adj_of_vertexComplete G hG Q hQanti W
    (R₀[iS]'hiS) (R₀[iT]'hiT) hW hWQ hWodd hsQ htQ hWnoedge (R₀[m]'hm) hmQ
  obtain ⟨hwW, hws, hwt⟩ := (mem_interior_iff_of_pathFrom hW).mp hwint
  rcases hWmem w hwW with h | h | h
  · obtain ⟨k, hk, hkS, rfl⟩ := hW₁mem w h
    have := (path_adj_iff hR₀.isPathList hm hk).mp hadjw
    exact hws (hget0 k iS hk hiS (by omega))
  · rcases (hc02 _ (List.getElem_mem hm) w h).mp hadjw with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd (h1.trans h00.symm) (path_ne_of_ne_index hR₀.isPathList hm hlen0 (by omega))
    · exact absurd (h1.trans h0last.symm)
        (path_ne_of_ne_index hR₀.isPathList hm (by omega) (by omega))
  · obtain ⟨k, hk, hkT, rfl⟩ := hW₃mem w h
    have := (path_adj_iff hR₀.isPathList hm hk).mp hadjw
    exact hwt (hget0 k iT hk hiT (by omega))

end PaperLib.PerfectGraph
