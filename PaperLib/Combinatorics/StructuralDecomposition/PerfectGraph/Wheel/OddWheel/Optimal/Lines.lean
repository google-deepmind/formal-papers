/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.FewestCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteRuns
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.OppositeNeighbours
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Lines of the rim

Let `(C, Y)` be an odd wheel in a graph in `F₆`, chosen with `Y` maximal and then with as few
`Y`-complete rim edges as possible. The first step of the proof that `G` has a balanced skew
partition shows that no vertex `v` off `C ∪ Y`, not `Y`-complete, has nonadjacent rim neighbours of
opposite wheel parity. This file proves the second half of the first step, assuming there is no odd
`(Y ∪ {v})`-segment. A line is a maximal subpath of `C` with no interior vertex adjacent to `v`, and
every rim edge lies in exactly one line. An odd `Y`-segment contains an odd number of edges that are
not `(Y ∪ {v})`-complete, so some line has an odd number of `Y`-complete edges. Its ends have
opposite wheel parity, and the result on rim paths then gives a wheel with fewer complete edges,
contrary to optimality.

## Main results

* `no_bad_vertex_of_no_odd_ext_segment`: the second half of the first step

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

attribute [local instance] Classical.propDecidable

/-! ### Parity of consecutive pairs in a flanked block -/

/-- The indicator that positions `t` and `t + 1` both satisfy `w`. -/
private noncomputable def pairInd (w : ℕ → Prop) (t : ℕ) : ℕ := if w t ∧ w (t + 1) then 1 else 0

private theorem pairInd_eq_zero_left {w : ℕ → Prop} {t : ℕ} (h : ¬ w t) : pairInd w t = 0 := by
  simp only [pairInd]
  exact ite_eq_right (fun hc => h hc.1)

private theorem pairInd_eq_zero_right {w : ℕ → Prop} {t : ℕ} (h : ¬ w (t + 1)) :
    pairInd w t = 0 := by
  simp only [pairInd]
  exact ite_eq_right (fun hc => h hc.2)

private theorem pairInd_eq_one {w : ℕ → Prop} {t : ℕ} (h1 : w t) (h2 : w (t + 1)) :
    pairInd w t = 1 := by
  simp only [pairInd]
  exact ite_eq_left ⟨h1, h2⟩

private theorem pair_parity_aux (w : ℕ → Prop) :
    ∀ (d a b : ℕ), b - a ≤ d → a ≤ b → ¬ w a → ¬ w b →
      (∀ k M : ℕ, a < k → 1 ≤ M → k + M ≤ b → (∀ t, t < M → w (k + t)) → ¬ w (k + M) →
        ¬ w (k - 1) → Odd M) →
      Even (∑ t ∈ Finset.Ico a b, pairInd w t) := by
  intro d
  induction d with
  | zero =>
      intro a b hd hab ha hb hodd
      have hE : a = b := by omega
      subst hE
      simp
  | succ d ih =>
      intro a b hd hab ha hb hodd
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      have hsplit1 : ∑ t ∈ Finset.Ico a b, pairInd w t
          = pairInd w a + ∑ t ∈ Finset.Ico (a + 1) b, pairInd w t :=
        Finset.sum_eq_sum_Ico_succ_bot hlt _
      by_cases h1 : w (a + 1)
      · -- a maximal run starts at `a+1`
        have hb2 : a + 2 ≤ b := by
          rcases Nat.lt_or_ge (a + 1) b with h | h
          · omega
          · exact absurd (show w b by rw [show b = a + 1 from by omega]; exact h1) hb
        have hex : ∃ j, ¬ w (a + 1 + (j + 1)) := by
          refine ⟨b - a - 2, ?_⟩
          have he : a + 1 + (b - a - 2 + 1) = b := by omega
          rw [he]; exact hb
        classical
        obtain ⟨M, hM1, hrun, hstop⟩ :
            ∃ M : ℕ, 1 ≤ M ∧ (∀ t, t < M → w (a + 1 + t)) ∧ ¬ w (a + 1 + M) := by
          refine ⟨Nat.find hex + 1, by omega, ?_, Nat.find_spec hex⟩
          intro t ht
          rcases Nat.eq_zero_or_pos t with rfl | hpos
          · simpa using h1
          · obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
            have hj : j < Nat.find hex := by omega
            exact not_not.mp (Nat.find_min hex hj)
        have hMle : a + 1 + M ≤ b := by
          by_contra hcon
          have hlt2 : b - (a + 1) < M := by omega
          have hw : w (a + 1 + (b - (a + 1))) := hrun _ hlt2
          rw [show a + 1 + (b - (a + 1)) = b from by omega] at hw
          exact hb hw
        have hoddM : Odd M :=
          hodd (a + 1) M (by omega) hM1 hMle hrun hstop (by simpa using ha)
        obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        -- the block `[a, a+1+M)` contributes `M'`, which is even
        have hblock : ∑ t ∈ Finset.Ico a (a + 1 + (M' + 1)), pairInd w t = M' := by
          have hre : ∑ t ∈ Finset.Ico a (a + 1 + (M' + 1)), pairInd w t
              = ∑ i ∈ Finset.range (M' + 2), pairInd w (a + i) := by
            rw [Finset.sum_Ico_eq_sum_range, show a + 1 + (M' + 1) - a = M' + 2 from by omega]
          rw [hre, Finset.sum_range_succ' (fun i => pairInd w (a + i)) (M' + 1),
            Finset.sum_range_succ (fun i => pairInd w (a + (i + 1))) M']
          have e0 : pairInd w (a + 0) = 0 := pairInd_eq_zero_left (by simpa using ha)
          have e2 : pairInd w (a + (M' + 1)) = 0 := by
            refine pairInd_eq_zero_right ?_
            have he : a + (M' + 1) + 1 = a + 1 + (M' + 1) := by omega
            rw [he]; exact hstop
          have e1 : ∀ i ∈ Finset.range M', pairInd w (a + (i + 1)) = 1 := by
            intro i hi
            rw [Finset.mem_range] at hi
            refine pairInd_eq_one ?_ ?_
            · have he : a + (i + 1) = a + 1 + i := by omega
              rw [he]; exact hrun i (by omega)
            · have he : a + (i + 1) + 1 = a + 1 + (i + 1) := by omega
              rw [he]; exact hrun (i + 1) (by omega)
          rw [Finset.sum_congr rfl e1, e0, e2]
          simp
        have hrest : Even (∑ t ∈ Finset.Ico (a + 1 + (M' + 1)) b, pairInd w t) := by
          refine ih (a + 1 + (M' + 1)) b (by omega) hMle hstop hb ?_
          intro k Mk hk hM1' hkb hkrun hkstop hkprev
          exact hodd k Mk (by omega) hM1' hkb hkrun hkstop hkprev
        have hcons : ∑ t ∈ Finset.Ico a (a + 1 + (M' + 1)), pairInd w t
            + ∑ t ∈ Finset.Ico (a + 1 + (M' + 1)) b, pairInd w t
            = ∑ t ∈ Finset.Ico a b, pairInd w t :=
          Finset.sum_Ico_consecutive _ (by omega) hMle
        rw [← hcons, hblock]
        have hM'even : Even M' := by
          rcases hoddM with ⟨r, hr⟩
          exact ⟨r, by omega⟩
        exact hM'even.add hrest
      · -- nothing starts at `a+1`
        rw [hsplit1, pairInd_eq_zero_left ha, Nat.zero_add]
        refine ih (a + 1) b (by omega) (by omega) h1 hb ?_
        intro k Mk hk hM1 hkb hkrun hkstop hkprev
        exact hodd k Mk (by omega) hM1 hkb hkrun hkstop hkprev

/-- In a block whose two ends fail `w`, if every maximal run of `w` inside the block has odd
length, then an even number of positions `t` of the block have both `t` and `t + 1` satisfying `w`.
-/
private theorem pair_parity (w : ℕ → Prop) (a b : ℕ) (hab : a ≤ b)
    (ha : ¬ w a) (hb : ¬ w b)
    (hodd : ∀ k M : ℕ, a < k → 1 ≤ M → k + M ≤ b → (∀ t, t < M → w (k + t)) → ¬ w (k + M) →
      ¬ w (k - 1) → Odd M) :
    Even (∑ t ∈ Finset.Ico a b, pairInd w t) :=
  pair_parity_aux w (b - a) a b le_rfl hab ha hb hodd

/-- An odd consecutive-pair count in a flanked block forces a maximal run of even length. -/
private theorem exists_even_run (w : ℕ → Prop) (a b : ℕ) (hab : a ≤ b)
    (ha : ¬ w a) (hb : ¬ w b)
    (hsum : ¬ Even (∑ t ∈ Finset.Ico a b, pairInd w t)) :
    ∃ k M : ℕ, a < k ∧ 1 ≤ M ∧ k + M ≤ b ∧ (∀ t, t < M → w (k + t)) ∧ ¬ w (k + M) ∧
      ¬ w (k - 1) ∧ Even M := by
  by_contra hcon
  refine hsum (pair_parity w a b hab ha hb ?_)
  intro k M hk hM1 hkb hrun hstop hprev
  rw [Nat.odd_iff, ← Nat.not_even_iff]
  intro hev
  exact hcon ⟨k, M, hk, hM1, hkb, hrun, hstop, hprev, hev⟩

/-! ### Tiling a window by lines -/

private theorem exists_line_odd_aux (Nbr : ℕ → Prop) (f : ℕ → ℕ) (B : ℕ) (hB : Nbr B)
    (hnext : ∀ k : ℕ, ∃ M : ℕ, 1 ≤ M ∧ Nbr (k + M) ∧ ∀ t, 0 < t → t < M → ¬ Nbr (k + t)) :
    ∀ (d c : ℕ), B - c ≤ d → Nbr c → c ≤ B → ¬ Even (∑ t ∈ Finset.Ico c B, f t) →
      ∃ c' M : ℕ, c ≤ c' ∧ 1 ≤ M ∧ c' + M ≤ B ∧ Nbr c' ∧ Nbr (c' + M) ∧
        (∀ t, 0 < t → t < M → ¬ Nbr (c' + t)) ∧ ¬ Even (∑ t ∈ Finset.Ico c' (c' + M), f t) := by
  intro d
  induction d with
  | zero =>
      intro c hd hc hcB hsum
      have : c = B := by omega
      subst this
      simp at hsum
  | succ d ih =>
      intro c hd hc hcB hsum
      rcases eq_or_lt_of_le hcB with rfl | hlt
      · simp at hsum
      obtain ⟨M, hM1, hNb, hint⟩ := hnext c
      have hMB : c + M ≤ B := by
        by_contra hcon
        exact hint (B - c) (by omega) (by omega) (by
          have he : c + (B - c) = B := by omega
          rw [he]; exact hB)
      have hcons : ∑ t ∈ Finset.Ico c (c + M), f t + ∑ t ∈ Finset.Ico (c + M) B, f t
          = ∑ t ∈ Finset.Ico c B, f t :=
        Finset.sum_Ico_consecutive _ (by omega) hMB
      by_cases hfirst : Even (∑ t ∈ Finset.Ico c (c + M), f t)
      · have hsecond : ¬ Even (∑ t ∈ Finset.Ico (c + M) B, f t) := by
          intro hev
          exact hsum (by rw [← hcons]; exact hfirst.add hev)
        obtain ⟨c', M', hle, hM1', hMB', hNb', hNbM', hint', hodd'⟩ :=
          ih (c + M) (by omega) hNb hMB hsecond
        exact ⟨c', M', by omega, hM1', hMB', hNb', hNbM', hint', hodd'⟩
      · exact ⟨c, M, le_rfl, hM1, hMB, hc, hNb, hint, hfirst⟩

/-- A window whose two ends are `Nbr` positions is tiled by lines, so if a weight function has odd
total over the window then some line inside it carries an odd total. -/
private theorem exists_line_odd (Nbr : ℕ → Prop) (f : ℕ → ℕ) (c₀ B : ℕ)
    (hc₀ : Nbr c₀) (hB : Nbr B) (hle : c₀ ≤ B)
    (hnext : ∀ k : ℕ, ∃ M : ℕ, 1 ≤ M ∧ Nbr (k + M) ∧ ∀ t, 0 < t → t < M → ¬ Nbr (k + t))
    (hsum : ¬ Even (∑ t ∈ Finset.Ico c₀ B, f t)) :
    ∃ c M : ℕ, c₀ ≤ c ∧ 1 ≤ M ∧ c + M ≤ B ∧ Nbr c ∧ Nbr (c + M) ∧
      (∀ t, 0 < t → t < M → ¬ Nbr (c + t)) ∧ ¬ Even (∑ t ∈ Finset.Ico c (c + M), f t) :=
  exists_line_odd_aux Nbr f B hB hnext (B - c₀) c₀ le_rfl hc₀ hle hsum

/-! ### A sum over one full period does not depend on where the period starts -/

private theorem periodic_sum_shift_one {g : ℕ → ℕ} {n : ℕ} (hper : ∀ t, g (t + n) = g t)
    (K : ℕ) : ∑ s ∈ Finset.range n, g (K + s) = ∑ s ∈ Finset.range n, g (K + 1 + s) := by
  have h1 : ∑ s ∈ Finset.range (n + 1), g (K + s)
      = ∑ s ∈ Finset.range n, g (K + s) + g (K + n) := Finset.sum_range_succ _ _
  have h2 : ∑ s ∈ Finset.range (n + 1), g (K + s)
      = (∑ s ∈ Finset.range n, g (K + (s + 1))) + g (K + 0) := Finset.sum_range_succ' _ _
  have h3 : ∀ s, g (K + (s + 1)) = g (K + 1 + s) := by intro s; congr 1; omega
  rw [Finset.sum_congr rfl (fun s _ => h3 s)] at h2
  have h4 : g (K + n) = g K := by rw [show K + n = K + n from rfl]; exact hper K
  rw [h4] at h1
  simp only [Nat.add_zero] at h2
  omega

private theorem periodic_sum_shift {g : ℕ → ℕ} {n : ℕ} (hper : ∀ t, g (t + n) = g t) :
    ∀ (j K : ℕ), ∑ s ∈ Finset.range n, g (K + s) = ∑ s ∈ Finset.range n, g (K + j + s) := by
  intro j
  induction j with
  | zero => intro K; simp
  | succ j ih =>
      intro K
      rw [ih K, periodic_sum_shift_one hper (K + j)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      congr 1

/-- The sum of a `n`-periodic weight over any window of length `n` is the same. -/
private theorem periodic_window_sum {g : ℕ → ℕ} {n : ℕ} (hper : ∀ t, g (t + n) = g t)
    (K K' : ℕ) :
    ∑ s ∈ Finset.range n, g (K + s) = ∑ s ∈ Finset.range n, g (K' + s) := by
  rcases le_total K K' with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, K' = K + j := ⟨K' - K, by omega⟩
    exact periodic_sum_shift hper j K
  · obtain ⟨j, rfl⟩ : ∃ j, K = K' + j := ⟨K - K', by omega⟩
    exact (periodic_sum_shift hper j K').symm

/-! ### Positions of the rim adjacent to `v` -/

section Rim

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {v : V}

/-- The vertex at cyclic position `m` of `C` is adjacent to `v`. -/
private def Nbr (G : SimpleGraph V) (C : List V) (v : V) (m : ℕ) : Prop :=
  CycVert G ({v} : Set V) C m

private theorem vertexComplete_singleton {u : V} :
    VertexComplete G u ({v} : Set V) ↔ G.Adj u v := by
  constructor
  · intro h; exact h v rfl
  · intro h x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h

private theorem vertexComplete_union' {u : V} :
    VertexComplete G u (Y ∪ {v}) ↔ (VertexComplete G u Y ∧ G.Adj u v) := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), h v (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact h2

private theorem nbr_congr {m m' : ℕ} (h : m % C.length = m' % C.length) :
    Nbr G C v m ↔ Nbr G C v m' :=
  cycVert_congr (G := G) (Y := ({v} : Set V)) (C := C) h

private theorem nbr_periodic (m : ℕ) : Nbr G C v (m + C.length) ↔ Nbr G C v m :=
  nbr_congr (Nat.add_mod_right _ _)

/-- The `Y ∪ {v}`-complete positions are exactly the `Y`-complete positions adjacent to `v`. -/
private theorem cycVert_union_iff (m : ℕ) :
    CycVert G (Y ∪ {v}) C m ↔
      (CycVert G Y C m ∧ Nbr G C v m) := by
  constructor
  · rintro ⟨u, hu, hcu⟩
    rw [vertexComplete_union'] at hcu
    exact ⟨⟨u, hu, hcu.1⟩, ⟨u, hu, vertexComplete_singleton.mpr hcu.2⟩⟩
  · rintro ⟨⟨u, hu, hcu⟩, ⟨u', hu', hcu'⟩⟩
    refine ⟨u, hu, vertexComplete_union'.mpr ⟨hcu, ?_⟩⟩
    have : u' = u := Option.some_injective _ (hu'.symm.trans hu)
    subst this
    exact vertexComplete_singleton.mp hcu'

/-- Reading `Nbr` off the list. -/
private theorem nbr_getElem_iff (hn : 0 < C.length) (m : ℕ) :
    Nbr G C v m ↔ G.Adj (C[m % C.length]'(Nat.mod_lt _ hn)) v := by
  constructor
  · rintro ⟨u, hu, hcu⟩
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hu
    rw [Option.some_injective _ hu]
    exact vertexComplete_singleton.mp hcu
  · intro h
    exact ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ hn), vertexComplete_singleton.mpr h⟩

/-- **The next `Nbr` position after `k`.**  Every position has one, since `v` has at least one
neighbour on the rim and `Nbr` is periodic; taking the least such gives the line starting at
`k` when `k` is itself a `Nbr` position. -/
private theorem exists_next_nbr (hn : 0 < C.length) {i₀ : ℕ} (hi₀ : Nbr G C v i₀) (k : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ Nbr G C v (k + M) ∧ ∀ t, 0 < t → t < M → ¬ Nbr G C v (k + t) := by
  classical
  have hex : ∃ j : ℕ, Nbr G C v (k + (j + 1)) := by
    have hT : k + 1 ≤ i₀ + C.length * (k + 1) := by
      have : k + 1 ≤ C.length * (k + 1) := Nat.le_mul_of_pos_left _ hn
      omega
    refine ⟨i₀ + C.length * (k + 1) - k - 1, ?_⟩
    have he : k + (i₀ + C.length * (k + 1) - k - 1 + 1) = i₀ + C.length * (k + 1) := by omega
    rw [he]
    refine (nbr_congr ?_).mp hi₀
    rw [Nat.add_mul_mod_self_left]
  refine ⟨Nat.find hex + 1, by omega, Nat.find_spec hex, ?_⟩
  intro t ht0 htM
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  exact Nat.find_min hex (by omega)

/-- Every `Nbr` position is congruent to `c + t` for a unique `t < C.length`. Inside a line
starting at `c`, that `t` is either `0` or at least the length of the line. -/
private theorem nbr_offset_of_line (hn : 0 < C.length) {c M : ℕ}
    (hint : ∀ t, 0 < t → t < M → ¬ Nbr G C v (c + t))
    {i : ℕ} (hi : Nbr G C v i) :
    ∃ t, t < C.length ∧ (t = 0 ∨ M ≤ t) ∧ (c + t) % C.length = i % C.length := by
  have hcm : c % C.length < C.length := Nat.mod_lt _ hn
  have hkey : (c + (i + C.length - c % C.length) % C.length) % C.length = i % C.length := by
    have s1 : (c + (i + C.length - c % C.length) % C.length) % C.length
        = (c % C.length + (i + C.length - c % C.length) % C.length) % C.length :=
      (Nat.mod_add_mod c C.length _).symm
    have s2 : (c % C.length + (i + C.length - c % C.length) % C.length) % C.length
        = (c % C.length + (i + C.length - c % C.length)) % C.length :=
      Nat.add_mod_mod _ _ _
    have s3 : c % C.length + (i + C.length - c % C.length) = i + C.length := by omega
    rw [s1, s2, s3, Nat.add_mod_right]
  refine ⟨(i + C.length - c % C.length) % C.length, Nat.mod_lt _ hn, ?_, hkey⟩
  by_contra hcon
  push Not at hcon
  exact hint _ (by omega) (by omega) ((nbr_congr hkey).mpr hi)

/-- A line is shorter than the whole rim: a line of length `C.length` would contain, strictly
inside, a position congruent to the second of the two `Nbr` residues. -/
private theorem line_length_lt (hn : 0 < C.length) {c M : ℕ} (hc : Nbr G C v c)
    (hint : ∀ t, 0 < t → t < M → ¬ Nbr G C v (c + t))
    {i₁ i₂ : ℕ} (h₁ : Nbr G C v i₁) (h₂ : Nbr G C v i₂)
    (hne : i₁ % C.length ≠ i₂ % C.length) :
    M < C.length := by
  have hMle : M ≤ C.length := by
    by_contra hcon
    exact hint C.length hn (by omega) ((nbr_periodic c).mpr hc)
  rcases Nat.lt_or_ge M C.length with h | h
  · exact h
  have hM : M = C.length := by omega
  obtain ⟨t₁, ht₁, hc₁, he₁⟩ := nbr_offset_of_line hn hint h₁
  obtain ⟨t₂, ht₂, hc₂, he₂⟩ := nbr_offset_of_line hn hint h₂
  have e₁ : t₁ = 0 := by rcases hc₁ with h' | h' <;> omega
  have e₂ : t₂ = 0 := by rcases hc₂ with h' | h' <;> omega
  subst e₁; subst e₂
  exact absurd (he₁.symm.trans he₂) hne

/-! ### The segment `S`, read as a set of cyclic positions -/

/-- Position `m` of the rim lies on the segment whose run is `kS, …, kS+LS-1`. -/
private def InSeg (C : List V) (kS LS m : ℕ) : Prop :=
  ∃ s, s < LS ∧ (kS + s) % C.length = m % C.length

/-- The cyclic edge at position `m` is an edge of that segment. -/
private def SegEdge (C : List V) (kS LS m : ℕ) : Prop :=
  ∃ s, s + 1 < LS ∧ (kS + s) % C.length = m % C.length

private noncomputable def segEdgeInd (C : List V) (kS LS m : ℕ) : ℕ :=
  if SegEdge C kS LS m then 1 else 0

private noncomputable def lineWeight (G : SimpleGraph V) (C : List V) (Y : Set V) (v : V)
    (kS LS m : ℕ) : ℕ :=
  if SegEdge C kS LS m ∧ ¬ CycEdge G (Y ∪ {v}) C m then 1 else 0

private theorem segEdge_congr {kS LS m m' : ℕ} (h : m % C.length = m' % C.length) :
    SegEdge C kS LS m ↔ SegEdge C kS LS m' := by
  simp only [SegEdge, h]

private theorem inSeg_congr {kS LS m m' : ℕ} (h : m % C.length = m' % C.length) :
    InSeg C kS LS m ↔ InSeg C kS LS m' := by
  simp only [InSeg, h]

/-- An edge of the segment is a pair of consecutive positions of the segment. -/
private theorem segEdge_iff_inSeg {kS LS m : ℕ} (hLS : LS + 1 ≤ C.length) :
    SegEdge C kS LS m ↔ (InSeg C kS LS m ∧ InSeg C kS LS (m + 1)) := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨⟨s, by omega, he⟩, ⟨s + 1, by omega, by
      rw [show kS + (s + 1) = (kS + s) + 1 from by omega]
      exact add_mod_congr he 1⟩⟩
  · rintro ⟨⟨s, hs, he⟩, ⟨s', hs', he'⟩⟩
    refine ⟨s, ?_, he⟩
    have h1 : (kS + s + 1) % C.length = (m + 1) % C.length := add_mod_congr he 1
    have h2 : (kS + s') % C.length = (kS + s + 1) % C.length := he'.trans h1.symm
    have h3 : (kS + s') % C.length = (kS + (s + 1)) % C.length := h2
    have hcancel : s' % C.length = (s + 1) % C.length := Nat.ModEq.add_left_cancel' kS h3
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcancel
    omega

/-- A position of the segment is `Y`-complete. -/
private theorem cycVert_of_inSeg {kS LS m : ℕ}
    (hallS : ∀ t, t < LS → CycVert G Y C (kS + t))
    (h : InSeg C kS LS m) : CycVert G Y C m := by
  obtain ⟨s, hs, he⟩ := h
  exact (cycVert_congr he).mp (hallS s hs)

/-- The position just past the right end of the segment is not `Y`-complete. -/
private theorem not_cycVert_of_inSeg_right {kS LS m : ℕ}
    (hnextS : ¬ CycVert G Y C (kS + LS))
    (h1 : InSeg C kS LS m) (h2 : ¬ InSeg C kS LS (m + 1)) :
    ¬ CycVert G Y C (m + 1) := by
  obtain ⟨s, hs, he⟩ := h1
  have hstep : (kS + (s + 1)) % C.length = (m + 1) % C.length := by
    rw [show kS + (s + 1) = (kS + s) + 1 from by omega]
    exact add_mod_congr he 1
  have hsLS : s + 1 = LS := by
    by_contra hcon
    exact h2 ⟨s + 1, by omega, hstep⟩
  intro hcv
  refine hnextS ((cycVert_congr ?_).mpr hcv)
  rw [← hsLS]
  exact hstep

/-- The position just before the left end of the segment is not `Y`-complete. -/
private theorem not_cycVert_of_inSeg_left (hn : 0 < C.length) {kS LS m : ℕ}
    (hprevS : ¬ CycVert G Y C (kS + (C.length - 1)))
    (h1 : InSeg C kS LS (m + 1)) (h2 : ¬ InSeg C kS LS m) :
    ¬ CycVert G Y C m := by
  obtain ⟨s, hs, he⟩ := h1
  have hs0 : s = 0 := by
    by_contra hcon
    refine h2 ⟨s - 1, by omega, ?_⟩
    have hstep : (kS + (s - 1) + 1) % C.length = (m + 1) % C.length := by
      rw [show kS + (s - 1) + 1 = kS + s from by omega]
      exact he
    exact Nat.ModEq.add_right_cancel' 1 hstep
  subst hs0
  intro hcv
  refine hprevS ((cycVert_congr ?_).mpr hcv)
  have he0 : kS % C.length = (m + 1) % C.length := by simpa using he
  have hstep : (kS + (C.length - 1)) % C.length = (m + 1 + (C.length - 1)) % C.length :=
    add_mod_congr he0 (C.length - 1)
  rw [hstep, show m + 1 + (C.length - 1) = m + C.length from by omega, Nat.add_mod_right]

/-- Position `j` of the hole `H = v-p-L-q-v` (whose length is `M + 2`, with `v` last) lies on
the segment `S`. -/
private def OnSegH (C : List V) (kS LS c M j : ℕ) : Prop :=
  j % (M + 2) ≠ M + 1 ∧ InSeg C kS LS (c + j % (M + 2))

/-- Reading a `Y`-complete cyclic edge as an `EdgeComplete` fact about the two vertices. -/
private theorem edgeComplete_of_cycEdge (hn : 0 < C.length) {W : Set V} {m : ℕ}
    (h : CycEdge G W C m) :
    EdgeComplete G W (C[m % C.length]'(Nat.mod_lt _ hn))
      (C[(m + 1) % C.length]'(Nat.mod_lt _ hn)) := by
  obtain ⟨x, y, hx, hy, hE⟩ := h
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hx hy
  rw [Option.some_injective _ hx, Option.some_injective _ hy]
  exact hE

/-- `pairInd` of the `Y`-completeness predicate is the indicator of a `Y`-complete cyclic
edge. -/
private theorem pairInd_cycVert (hC : IsHoleList G C) (W : Set V) (m : ℕ) :
    pairInd (CycVert G W C) m = if CycEdge G W C m then 1 else 0 := by
  by_cases h : CycEdge G W C m
  · obtain ⟨h1, h2⟩ := (cycEdge_iff hC).mp h
    rw [pairInd_eq_one h1 h2, ite_eq_left h]
  · have hn : ¬ (CycVert G W C m ∧ CycVert G W C (m + 1)) :=
      fun hc => h ((cycEdge_iff hC).mpr hc)
    simp only [pairInd, ite_eq_right hn, ite_eq_right h]

/-- In an odd `Y`-segment when there is no odd `(Y ∪ {v})`-segment, an odd number of segment edges
are not `(Y ∪ {v})`-complete. -/
private theorem odd_nonext_edges_of_odd_segment
    (hC : IsHoleList G C)
    (hnoseg : ¬ ∃ S : List V, IsSegment G C (Y ∪ {v}) S ∧ Odd (pathLength S))
    {kS LS' : ℕ} (hLS2 : LS' + 1 + 1 ≤ C.length) (hLSeven : Even (LS' + 1))
    (hnextS : ¬ CycVert G Y C (kS + (LS' + 1)))
    (hprevS : ¬ CycVert G Y C (kS + (C.length - 1))) :
    ¬ Even (∑ s ∈ Finset.range LS',
      (if ¬ CycEdge G (Y ∪ {v}) C (kS + s) then 1 else 0)) := by
  classical
  have hn4 : 4 ≤ C.length := hC.1
  have hAw : ¬ CycVert G (Y ∪ {v}) C (kS + (C.length - 1)) :=
    fun h => hprevS ((cycVert_union_iff _).mp h).1
  have hBw : ¬ CycVert G (Y ∪ {v}) C (kS + (C.length - 1) + (LS' + 1 + 1)) := by
    intro h
    refine hnextS ((cycVert_union_iff _).mp ((cycVert_congr ?_).mp h)).1
    rw [show kS + (C.length - 1) + (LS' + 1 + 1) = (kS + (LS' + 1)) + C.length from by omega,
      Nat.add_mod_right]
  have hpar : Even (∑ t ∈ Finset.Ico (kS + (C.length - 1))
      (kS + (C.length - 1) + (LS' + 1 + 1)),
      pairInd (CycVert G (Y ∪ {v}) C) t) := by
    refine pair_parity _ _ _ (by omega) hAw hBw ?_
    intro k M hk hM1 hkb hrun hstop hprev
    have hMn : M + 1 ≤ C.length := by omega
    have hprev' : ¬ CycVert G (Y ∪ {v}) C (k + (C.length - 1)) := by
      intro h
      refine hprev ((cycVert_congr ?_).mp h)
      rw [show k + (C.length - 1) = (k - 1) + C.length from by omega, Nat.add_mod_right]
    have hseg := isSegment_of_run (Y := (Y ∪ {v} : Set V)) hC hM1 hMn hrun hstop hprev'
    have hlen : ((C.rotate k).take M).length = M := by
      simp only [List.length_take, List.length_rotate]; omega
    rw [Nat.odd_iff, ← Nat.not_even_iff]
    intro hev
    refine hnoseg ⟨(C.rotate k).take M, hseg, ?_⟩
    rw [odd_pathLength_iff_even_length (by rw [hlen]; exact hM1), hlen]
    exact hev
  have hsumB : ∑ t ∈ Finset.Ico (kS + (C.length - 1)) (kS + (C.length - 1) + (LS' + 1 + 1)),
        pairInd (CycVert G (Y ∪ {v}) C) t
      = ∑ s ∈ Finset.range LS',
          (if CycEdge G (Y ∪ {v}) C (kS + s) then 1 else 0) := by
    have hdiff : kS + (C.length - 1) + (LS' + 1 + 1) - (kS + (C.length - 1)) = LS' + 2 := by omega
    rw [Finset.sum_Ico_eq_sum_range, hdiff,
      Finset.sum_range_succ'
        (fun s => pairInd (CycVert G (Y ∪ {v}) C) (kS + (C.length - 1) + s))
        (LS' + 1),
      Finset.sum_range_succ
        (fun s => pairInd (CycVert G (Y ∪ {v}) C) (kS + (C.length - 1) + (s + 1)))
        LS']
    have e0 : pairInd (CycVert G (Y ∪ {v}) C) (kS + (C.length - 1) + 0) = 0 :=
      pairInd_eq_zero_left (by simpa using hAw)
    have e2 : pairInd (CycVert G (Y ∪ {v}) C)
        (kS + (C.length - 1) + (LS' + 1)) = 0 := by
      refine pairInd_eq_zero_right ?_
      rw [show kS + (C.length - 1) + (LS' + 1) + 1 = kS + (C.length - 1) + (LS' + 1 + 1)
        from by omega]
      exact hBw
    have e1 : ∀ s ∈ Finset.range LS',
        pairInd (CycVert G (Y ∪ {v}) C) (kS + (C.length - 1) + (s + 1))
          = (if CycEdge G (Y ∪ {v}) C (kS + s) then 1 else 0) := by
      intro s _
      have hiff : CycEdge G (Y ∪ {v}) C (kS + (C.length - 1) + (s + 1))
          ↔ CycEdge G (Y ∪ {v}) C (kS + s) := by
        rw [show kS + (C.length - 1) + (s + 1) = (kS + s) + C.length from by omega]
        exact cycEdge_periodic (kS + s)
      rw [pairInd_cycVert hC]
      by_cases h : CycEdge G (Y ∪ {v}) C (kS + s)
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]
    rw [Finset.sum_congr rfl e1, e0, e2]
    simp
  have hsplit : (∑ s ∈ Finset.range LS',
        (if ¬ CycEdge G (Y ∪ {v}) C (kS + s) then 1 else 0))
      + (∑ s ∈ Finset.range LS',
        (if CycEdge G (Y ∪ {v}) C (kS + s) then 1 else 0)) = LS' := by
    have hone : ∀ s ∈ Finset.range LS',
        (if ¬ CycEdge G (Y ∪ {v}) C (kS + s) then 1 else 0)
          + (if CycEdge G (Y ∪ {v}) C (kS + s) then 1 else 0) = 1 := by
      intro s _
      by_cases h : CycEdge G (Y ∪ {v}) C (kS + s)
      · rw [ite_eq_right (not_not_intro h), ite_eq_left h]
      · rw [ite_eq_left h, ite_eq_right h]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hone]
    simp
  have hWeven : Even (∑ s ∈ Finset.range LS',
      (if CycEdge G (Y ∪ {v}) C (kS + s) then 1 else 0)) := by
    rw [← hsumB]; exact hpar
  obtain ⟨r, hr⟩ := hWeven
  obtain ⟨q, hq⟩ := hLSeven
  intro hev
  obtain ⟨p, hp⟩ := hev
  omega

/-- Summing `lineWeight` over one full period recovers the count of non-`(Y ∪ {v})`-complete edges
of the segment. -/
private theorem lineWeight_window_sum {ia kS LS' : ℕ} (hLS2 : LS' + 1 + 1 ≤ C.length) :
    ∑ t ∈ Finset.Ico ia (ia + C.length), lineWeight G C Y v kS (LS' + 1) t
      = ∑ s ∈ Finset.range LS',
        (if ¬ CycEdge G (Y ∪ {v}) C (kS + s) then 1 else 0) := by
  classical
  have hper : ∀ t, lineWeight G C Y v kS (LS' + 1) (t + C.length)
      = lineWeight G C Y v kS (LS' + 1) t := by
    intro t
    have h1 : SegEdge C kS (LS' + 1) (t + C.length) ↔ SegEdge C kS (LS' + 1) t :=
      segEdge_congr (Nat.add_mod_right _ _)
    have h2 : CycEdge G (Y ∪ {v}) C (t + C.length)
        ↔ CycEdge G (Y ∪ {v}) C t := cycEdge_periodic t
    have hb : (SegEdge C kS (LS' + 1) (t + C.length) ∧
          ¬ CycEdge G (Y ∪ {v}) C (t + C.length))
        ↔ (SegEdge C kS (LS' + 1) t ∧ ¬ CycEdge G (Y ∪ {v}) C t) :=
      and_congr h1 (not_congr h2)
    simp only [lineWeight]
    by_cases h : SegEdge C kS (LS' + 1) t ∧ ¬ CycEdge G (Y ∪ {v}) C t
    · rw [ite_eq_left (hb.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc => h (hb.mp hc)), ite_eq_right h]
  rw [Finset.sum_Ico_eq_sum_range, show ia + C.length - ia = C.length from by omega,
    periodic_window_sum hper ia kS]
  have hsub : Finset.range LS' ⊆ Finset.range C.length := fun x hx =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (by omega))
  have hzero : ∀ x ∈ Finset.range C.length, x ∉ Finset.range LS' →
      lineWeight G C Y v kS (LS' + 1) (kS + x) = 0 := by
    intro x hx hxn
    rw [Finset.mem_range] at hx hxn
    push Not at hxn
    simp only [lineWeight]
    refine ite_eq_right ?_
    rintro ⟨⟨s, hs, hseq⟩, -⟩
    have hcancel : s % C.length = x % C.length := Nat.ModEq.add_left_cancel' kS hseq
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcancel
    omega
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl ?_
  intro s hs
  rw [Finset.mem_range] at hs
  have hse : SegEdge C kS (LS' + 1) (kS + s) := ⟨s, by omega, rfl⟩
  simp only [lineWeight]
  by_cases h : CycEdge G (Y ∪ {v}) C (kS + s)
  · rw [ite_eq_right (fun hc => hc.2 h), ite_eq_right (not_not_intro h)]
  · rw [ite_eq_left ⟨hse, h⟩, ite_eq_left h]

/-- There is a line of length at least `2` carrying an odd number of edges of the odd `Y`-segment.
-/
private theorem exists_odd_line
    (hC : IsHoleList G C)
    {ia ib : ℕ} (hia : Nbr G C v ia) (hib : Nbr G C v ib)
    (hres : ia % C.length ≠ ib % C.length)
    (hnoseg : ¬ ∃ S : List V, IsSegment G C (Y ∪ {v}) S ∧ Odd (pathLength S))
    {kS LS : ℕ} (hLS1 : 1 ≤ LS) (hLS2 : LS + 1 ≤ C.length) (hLSeven : Even LS)
    (hallS : ∀ t, t < LS → CycVert G Y C (kS + t))
    (hnextS : ¬ CycVert G Y C (kS + LS))
    (hprevS : ¬ CycVert G Y C (kS + (C.length - 1))) :
    ∃ c M : ℕ, 2 ≤ M ∧ M < C.length ∧ Nbr G C v c ∧ Nbr G C v (c + M) ∧
      (∀ t, 0 < t → t < M → ¬ Nbr G C v (c + t)) ∧
      ¬ Even (∑ t ∈ Finset.Ico c (c + M), segEdgeInd C kS LS t) := by
  classical
  have hn4 : 4 ≤ C.length := hC.1
  have hn : 0 < C.length := by omega
  obtain ⟨LS', rfl⟩ : ∃ LS', LS = LS' + 1 := ⟨LS - 1, by omega⟩
  have hnonW := odd_nonext_edges_of_odd_segment hC hnoseg hLS2 hLSeven hnextS hprevS
  have hwin := lineWeight_window_sum (G := G) (C := C) (Y := Y) (v := v) (ia := ia) (kS := kS) hLS2
  have hodd : ¬ Even (∑ t ∈ Finset.Ico ia (ia + C.length),
      lineWeight G C Y v kS (LS' + 1) t) := by rw [hwin]; exact hnonW
  obtain ⟨c, M, hle, hM1, hMB, hNc, hNcM, hint, hoddline⟩ :=
    exists_line_odd (Nbr G C v) (lineWeight G C Y v kS (LS' + 1)) ia (ia + C.length) hia
      ((nbr_periodic ia).mpr hia) (by omega) (exists_next_nbr hn hia) hodd
  have hsegY : ∀ m, SegEdge C kS (LS' + 1) m →
      CycVert G Y C m ∧ CycVert G Y C (m + 1) := by
    rintro m ⟨s, hs, hm⟩
    refine ⟨(cycVert_congr hm).mp (hallS s (by omega)), ?_⟩
    refine (cycVert_congr (add_mod_congr hm 1)).mp ?_
    rw [show kS + s + 1 = kS + (s + 1) from by omega]
    exact hallS (s + 1) (by omega)
  have hM2 : 2 ≤ M := by
    by_contra hcon
    have hM : M = 1 := by omega
    subst hM
    have hIco : Finset.Ico c (c + 1) = {c} := by ext x; simp
    rw [hIco, Finset.sum_singleton] at hoddline
    have hcase : SegEdge C kS (LS' + 1) c ∧ ¬ CycEdge G (Y ∪ {v}) C c := by
      by_contra hcw
      simp only [lineWeight, ite_eq_right hcw] at hoddline
      exact hoddline ⟨0, rfl⟩
    obtain ⟨hse, hnce⟩ := hcase
    obtain ⟨hy0, hy1⟩ := hsegY c hse
    exact hnce ((cycEdge_iff hC).mpr
      ⟨(cycVert_union_iff c).mpr ⟨hy0, hNc⟩,
        (cycVert_union_iff (c + 1)).mpr ⟨hy1, hNcM⟩⟩)
  have hsumeq : ∑ t ∈ Finset.Ico c (c + M), lineWeight G C Y v kS (LS' + 1) t
      = ∑ t ∈ Finset.Ico c (c + M), segEdgeInd C kS (LS' + 1) t := by
    refine Finset.sum_congr rfl ?_
    intro t ht
    rw [Finset.mem_Ico] at ht
    have hnoW : ¬ CycEdge G (Y ∪ {v}) C t := by
      intro hce
      obtain ⟨h1, h2⟩ := (cycEdge_iff hC).mp hce
      have hb1 : Nbr G C v t := ((cycVert_union_iff t).mp h1).2
      have hb2 : Nbr G C v (t + 1) := ((cycVert_union_iff (t + 1)).mp h2).2
      obtain ⟨t', rfl⟩ : ∃ t', t = c + t' := ⟨t - c, by omega⟩
      have ht'0 : t' = 0 := by
        by_contra hcon
        exact hint t' (by omega) (by omega) hb1
      subst ht'0
      exact hint 1 (by omega) (by omega) (by simpa using hb2)
    simp only [lineWeight, segEdgeInd]
    by_cases h : SegEdge C kS (LS' + 1) t
    · rw [ite_eq_left ⟨h, hnoW⟩, ite_eq_left h]
    · rw [ite_eq_right (fun hc => h hc.1), ite_eq_right h]
  exact ⟨c, M, hM2, line_length_lt hn hNc hint hia hib hres, hNc, hNcM, hint,
    by rw [← hsumeq]; exact hoddline⟩

end Rim

/-! ### The main statement -/

section Main

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {v a b : V}

/-- A line cannot have length `C.length - 1` when `v` has nonadjacent rim neighbours `a` and `b`. -/
private theorem line_length_add_two_le
    (hhole : IsHoleList G C) {c M ia ib : ℕ}
    (hMlt : M < C.length) (hint : ∀ t, 0 < t → t < M → ¬ Nbr G C v (c + t))
    (hia_lt : ia < C.length) (hib_lt : ib < C.length)
    (hia_eq : (C[ia]'hia_lt) = a) (hib_eq : (C[ib]'hib_lt) = b)
    (hres : ia % C.length ≠ ib % C.length)
    (hNia : Nbr G C v ia) (hNib : Nbr G C v ib) (hnadj : ¬ G.Adj a b) :
    M + 2 ≤ C.length := by
  have hn : 0 < C.length := by omega
  rcases Nat.lt_or_ge M (C.length - 1) with h | h
  · omega
  exfalso
  have hMeq : M = C.length - 1 := by omega
  obtain ⟨t₁, ht₁, hc₁, he₁⟩ := nbr_offset_of_line hn hint hNia
  obtain ⟨t₂, ht₂, hc₂, he₂⟩ := nbr_offset_of_line hn hint hNib
  have ht₁' : t₁ = 0 ∨ t₁ = C.length - 1 := by rcases hc₁ with h' | h' <;> omega
  have ht₂' : t₂ = 0 ∨ t₂ = C.length - 1 := by rcases hc₂ with h' | h' <;> omega
  have htne : t₁ ≠ t₂ := by
    intro hcon; subst hcon; exact hres (he₁.symm.trans he₂)
  have key : ∀ (u₁ u₂ : ℕ) (hu₁ : u₁ < C.length) (hu₂ : u₂ < C.length),
      (c + 0) % C.length = u₁ % C.length →
      (c + (C.length - 1)) % C.length = u₂ % C.length →
      G.Adj (C[u₂]'hu₂) (C[u₁]'hu₁) := by
    intro u₁ u₂ hu₁ hu₂ e₁ e₂
    refine (hole_adj_iff hhole hu₂ hu₁).mpr (Or.inl ?_)
    have hstep : (u₂ + 1) % C.length = u₁ % C.length := by
      have hadd : c + (C.length - 1) + 1 = c + C.length := by omega
      rw [← Nat.mod_add_mod u₂ C.length 1, ← e₂, Nat.mod_add_mod, hadd, Nat.add_mod_right]
      simpa using e₁
    rw [Nat.mod_eq_of_lt hu₁] at hstep
    exact hstep.symm
  rcases ht₁' with rfl | rfl
  · rcases ht₂' with rfl | rfl
    · exact htne rfl
    · have hkey := key ia ib hia_lt hib_lt he₁ he₂
      rw [hia_eq, hib_eq] at hkey
      exact hnadj hkey.symm
  · rcases ht₂' with rfl | rfl
    · have hkey := key ib ia hib_lt hia_lt he₂ he₁
      rw [hia_eq, hib_eq] at hkey
      exact hnadj hkey
    · exact htne rfl

/-- A line whose ends are nonadjacent contains no `(Y ∪ {v})`-complete edge. -/
private theorem false_of_extEdge_on_line {L : List V} {pp qq x y : V}
    (hLadjv : ∀ u ∈ L, (G.Adj u v ↔ (u = qq ∨ u = pp))) (hpqnadj : ¬ G.Adj pp qq)
    (hxL : x ∈ L) (hyL : y ∈ L) (hExy : EdgeComplete G (Y ∪ {v}) x y) : False := by
  have hx' := (hLadjv x hxL).mp (vertexComplete_union'.mp hExy.2.1).2
  have hy' := (hLadjv y hyL).mp (vertexComplete_union'.mp hExy.2.2).2
  have hxyne : x ≠ y := hExy.1.ne
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact hxyne rfl
  · exact hpqnadj hExy.1.symm
  · exact hpqnadj hExy.1
  · exact hxyne rfl

/-- A line of length at least `2` with no internal neighbours of `v` has ends of the same wheel
parity, hence contains an even number of `Y`-complete edges. -/
private theorem even_yEdges_on_line [Finite V]
    (hBerge : IsBerge G) (hG : InF6 G) (hw : IsWheel G C Y)
    (hvC : v ∉ C) (hvY : v ∉ Y) (hvnY : ¬ VertexComplete G v Y)
    {c M : ℕ} (hM2 : 2 ≤ M) (hMn : M + 2 ≤ C.length)
    (hNc : Nbr G C v c) (hNcM : Nbr G C v (c + M))
    (hLadjv : ∀ x ∈ (C.rotate c).take (M + 1), G.Adj x v ↔
      (x = C[(c + M) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) ∨
        x = C[c % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)))) :
    Even (∑ t ∈ Finset.Ico c (c + M), (if CycEdge G Y C t then 1 else 0)) := by
  have := Fintype.ofFinite V
  classical
  have hhole : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  have heven : Even (cycCount G Y C C.length) := even_cycCount_of_wheel hBerge hw
  set L : List V := (C.rotate c).take (M + 1)
  set pp : V := C[c % C.length]'(Nat.mod_lt _ hn)
  set qq : V := C[(c + M) % C.length]'(Nat.mod_lt _ hn)
  have hLlen : L.length = M + 1 := by simp only [L, List.length_take, List.length_rotate]; omega
  have hLfrom : IsPathFrom G L pp qq :=
    isPathFrom_rotate_take hhole (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (by omega) (by omega) rfl
      (by rw [show c + (M + 1) - 1 = c + M from by omega])
  have hrlt : c % C.length < C.length := Nat.mod_lt _ hn
  have hcM : (c + M) % C.length
      = if c % C.length + M < C.length then c % C.length + M
        else c % C.length + M - C.length := by
    rw [← Nat.mod_add_mod]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hEq : c % C.length + M = (c % C.length + M - C.length) + C.length := by omega
      conv_lhs => rw [hEq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hppqq : pp ≠ qq :=
    hole_ne_of_ne_index hhole (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
      (by rw [hcM]; split_ifs <;> omega)
  have hpqnadj : ¬ G.Adj pp qq := by
    have hLlen3 : 3 ≤ L.length := by rw [hLlen]; omega
    have hnn := path_ends_not_adj hLfrom.1 hLlen3
    rw [getElem_zero_of_head? hLfrom.2.1 (by omega),
      getElem_last_of_getLast? hLfrom.2.2 (by omega)] at hnn
    exact hnn
  have hsame : SameWheelParity G C Y pp qq := by
    by_contra hcon
    have h161 := (rim_neighbours_of_opposite_parity G hG C Y hw v hvC hvY hvnY pp qq
      ((nbr_getElem_iff hn c).mp hNc).symm ((nbr_getElem_iff hn (c + M)).mp hNcM).symm
      ⟨hppqq, List.getElem_mem _, List.getElem_mem _, hcon⟩).1
    obtain ⟨x, hxL, y, hyL, hExy⟩ :=
      h161 L hLfrom.1 ⟨c, Or.inl (List.take_prefix _ _)⟩ (Or.inl hLfrom)
    exact false_of_extEdge_on_line hLadjv hpqnadj hxL hyL hExy
  have hpar1 : cycCount G Y C c % 2 = cycCount G Y C (c + M) % 2 := by
    have h1 := cycCount_mod_two heven c
    have h2 := cycCount_mod_two heven (c + M)
    have h3 := (sameWheelParity_iff hhole heven (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
      (by rw [hcM]; split_ifs <;> omega)).mp hsame
    omega
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.even_iff]
  have hadd := cycCount_add (G := G) (Y := Y) (C := C) c M
  omega

/-- The hole `L ++ [v]` formed by a line `L` with an odd number of edges of `S` forms a wheel with
hub `Y`. -/
private theorem isWheel_line_hole [Finite V]
    (hBerge : IsBerge G) (hG : InF6 G) (hw : IsWheel G C Y)
    (hvC : v ∉ C) (hvY : v ∉ Y) (hvnY : ¬ VertexComplete G v Y)
    {kS LS c M : ℕ} (hSle : LS + 1 ≤ C.length)
    (hallS : ∀ t, t < LS → CycVert G Y C (kS + t))
    (hnextS : ¬ CycVert G Y C (kS + LS))
    (hprevS : ¬ CycVert G Y C (kS + (C.length - 1)))
    (hM2 : 2 ≤ M) (hMn : M + 2 ≤ C.length)
    (hNc : Nbr G C v c) (hNcM : Nbr G C v (c + M))
    (hoddSE : ¬ Even (∑ t ∈ Finset.Ico c (c + M), segEdgeInd C kS LS t))
    (hLadjv : ∀ x ∈ (C.rotate c).take (M + 1), G.Adj x v ↔
      (x = C[(c + M) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) ∨
        x = C[c % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega))))
    (hHhole : IsHoleList G ((C.rotate c).take (M + 1) ++ [v])) :
    IsWheel G ((C.rotate c).take (M + 1) ++ [v]) Y := by
  have := Fintype.ofFinite V
  classical
  have hhole : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  set L : List V := (C.rotate c).take (M + 1)
  have hLlen : L.length = M + 1 := by simp only [L, List.length_take, List.length_rotate]; omega
  have hHlen : (L ++ [v]).length = M + 2 := by simp [hLlen]
  have hLmem : ∀ x : V, x ∈ L ↔ OnArc C c (M + 1) x := fun x => mem_rotate_take_iff hn (by omega)
  have hLsubC : ∀ x ∈ L, x ∈ C := fun x hx =>
    let ⟨_, _, hxt⟩ := (hLmem x).mp hx; mem_of_pos hn hxt
  have hYeven : Even (∑ t ∈ Finset.Ico c (c + M), (if CycEdge G Y C t then 1 else 0)) :=
    even_yEdges_on_line hBerge hG hw hvC hvY hvnY hM2 hMn hNc hNcM hLadjv
  obtain ⟨t₀, ht₀a, ht₀b, ht₀SE⟩ : ∃ t, c ≤ t ∧ t < c + M ∧ SegEdge C kS LS t := by
    by_contra hcon
    push Not at hcon
    refine hoddSE ?_
    have hz : ∀ t ∈ Finset.Ico c (c + M), segEdgeInd C kS LS t = 0 := by
      intro t ht; rw [Finset.mem_Ico] at ht
      simp only [segEdgeInd]; exact ite_eq_right (hcon t ht.1 ht.2)
    rw [Finset.sum_congr rfl hz]; simp
  obtain ⟨t₁, ht₁a, ht₁b, ht₁Y, ht₁nS⟩ :
      ∃ t, c ≤ t ∧ t < c + M ∧ CycEdge G Y C t ∧ ¬ SegEdge C kS LS t := by
    by_contra hcon
    push Not at hcon
    refine hoddSE ?_
    have hz : ∀ t ∈ Finset.Ico c (c + M), segEdgeInd C kS LS t
        = (if CycEdge G Y C t then 1 else 0) := by
      intro t ht; rw [Finset.mem_Ico] at ht; simp only [segEdgeInd]
      by_cases hse : SegEdge C kS LS t
      · have hce : CycEdge G Y C t := (cycEdge_iff hhole).mpr
          (((segEdge_iff_inSeg hSle).mp hse).imp (cycVert_of_inSeg hallS) (cycVert_of_inSeg hallS))
        rw [ite_eq_left hse, ite_eq_left hce]
      · have hce : ¬ CycEdge G Y C t := fun hcc => hse (hcon t ht.1 ht.2 hcc)
        rw [ite_eq_right hse, ite_eq_right hce]
    rw [Finset.sum_congr rfl hz]; exact hYeven
  have ht₀InS : InSeg C kS LS t₀ ∧ InSeg C kS LS (t₀ + 1) := (segEdge_iff_inSeg hSle).mp ht₀SE
  have ht₁nInS : ¬ InSeg C kS LS t₁ := by
    intro hin
    by_cases hin2 : InSeg C kS LS (t₁ + 1)
    · exact ht₁nS ((segEdge_iff_inSeg hSle).mpr ⟨hin, hin2⟩)
    · exact not_cycVert_of_inSeg_right hnextS hin hin2 ((cycEdge_iff hhole).mp ht₁Y).2
  have ht₁nInS' : ¬ InSeg C kS LS (t₁ + 1) := fun hin2 =>
    not_cycVert_of_inSeg_left hn hprevS hin2 ht₁nInS ((cycEdge_iff hhole).mp ht₁Y).1
  have hne₁ : t₀ % C.length ≠ t₁ % C.length := fun he => ht₁nInS ((inSeg_congr he).mp ht₀InS.1)
  have hne₂ : t₀ % C.length ≠ (t₁ + 1) % C.length := fun he =>
    ht₁nInS' ((inSeg_congr he).mp ht₀InS.1)
  have hne₃ : (t₀ + 1) % C.length ≠ t₁ % C.length := fun he =>
    ht₁nInS ((inSeg_congr he).mp ht₀InS.2)
  have hne₄ : (t₀ + 1) % C.length ≠ (t₁ + 1) % C.length := fun he =>
    ht₁nInS' ((inSeg_congr he).mp ht₀InS.2)
  have hmemH : ∀ t : ℕ, c ≤ t → t ≤ c + M →
      (C[t % C.length]'(Nat.mod_lt _ hn)) ∈ L ++ [v] := by
    intro t h1 h2
    refine List.mem_append_left _ ((hLmem _).mpr ⟨t - c, by omega, ?_⟩)
    rw [show c + (t - c) = t from by omega]
    exact List.getElem?_eq_getElem (Nat.mod_lt _ hn)
  have hHevenLen : Even ((L ++ [v]).length) := hBerge.even_of_isHoleList hHhole
  have hM4 : 4 ≤ M := by
    have : t₀ ≠ t₁ := fun he => hne₁ (by rw [he])
    have : t₀ ≠ t₁ + 1 := fun he => hne₂ (by rw [he])
    have : t₁ ≠ t₀ + 1 := fun he => hne₃ (by rw [he])
    rw [hHlen] at hHevenLen; obtain ⟨r, hr⟩ := hHevenLen; omega
  have hHY : ∀ u ∈ L ++ [v], u ∉ Y := by
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact hw.notMem u (hLsubC u h)
    · rw [List.mem_singleton.mp h]; exact hvY
  exact ⟨hHhole, by rw [holeLength, hHlen]; omega, hw.nonempty, hw.anticonnected, hHY,
    C[t₀ % C.length]'(Nat.mod_lt _ hn), C[(t₀ + 1) % C.length]'(Nat.mod_lt _ hn),
    C[t₁ % C.length]'(Nat.mod_lt _ hn), C[(t₁ + 1) % C.length]'(Nat.mod_lt _ hn),
    hmemH t₀ ht₀a (by omega), hmemH (t₀ + 1) (by omega) (by omega),
    hmemH t₁ ht₁a (by omega), hmemH (t₁ + 1) (by omega) (by omega),
    edgeComplete_of_cycEdge hn ((cycEdge_iff hhole).mpr
      (ht₀InS.imp (cycVert_of_inSeg hallS) (cycVert_of_inSeg hallS))),
    edgeComplete_of_cycEdge hn ht₁Y,
    hole_ne_of_ne_index hhole _ _ hne₁, hole_ne_of_ne_index hhole _ _ hne₂,
    hole_ne_of_ne_index hhole _ _ hne₃, hole_ne_of_ne_index hhole _ _ hne₄⟩

/-- Summing `pairInd (OnSegH C kS LS c M)` around the line hole equals the number of `S`-edges on
the line arc `[c, c + M)`. -/
private theorem sum_onSegH_eq_sum_segEdgeInd {kS LS c M : ℕ} (hSle : LS + 1 ≤ C.length) :
    ∑ jj ∈ Finset.Ico (M + 1) (M + 1 + (M + 2)), pairInd (OnSegH C kS LS c M) jj
      = ∑ t ∈ Finset.Ico c (c + M), segEdgeInd C kS LS t := by
  classical
  have hMod : ∀ i : ℕ, i < M + 2 → (M + 2 + i) % (M + 2) = i := fun i hi => by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hModM1 : (M + 1) % (M + 2) = M + 1 := Nat.mod_eq_of_lt (by omega)
  have hu2 : (2 * M + 3) % (M + 2) = M + 1 := by
    rw [show 2 * M + 3 = (M + 2) + (M + 1) from by omega, Nat.add_mod_left, hModM1]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    Finset.sum_range_succ' (fun i => pairInd (OnSegH C kS LS c M) (M + 1 + i)) (M + 1),
    Finset.sum_range_succ
      (fun i => pairInd (OnSegH C kS LS c M) (M + 1 + (i + 1))) M]
  have e0 : pairInd (OnSegH C kS LS c M) (M + 1 + 0) = 0 :=
    pairInd_eq_zero_left (fun ⟨hne, _⟩ => hne hModM1)
  have e2 : pairInd (OnSegH C kS LS c M) (M + 1 + (M + 1)) = 0 :=
    pairInd_eq_zero_right (fun ⟨hne, _⟩ =>
      hne (by rw [show M + 1 + (M + 1) + 1 = 2 * M + 3 from by omega]; exact hu2))
  have e1 : ∀ i ∈ Finset.range M,
      pairInd (OnSegH C kS LS c M) (M + 1 + (i + 1)) = segEdgeInd C kS LS (c + i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hA : (M + 1 + (i + 1)) % (M + 2) = i := by
      rw [show M + 1 + (i + 1) = M + 2 + i from by omega]; exact hMod i (by omega)
    have hB : (M + 1 + (i + 1) + 1) % (M + 2) = i + 1 := by
      rw [show M + 1 + (i + 1) + 1 = M + 2 + (i + 1) from by omega]
      exact hMod (i + 1) (by omega)
    have hP : OnSegH C kS LS c M (M + 1 + (i + 1)) ↔ InSeg C kS LS (c + i) := by
      simp only [OnSegH, hA]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have hQ : OnSegH C kS LS c M (M + 1 + (i + 1) + 1) ↔ InSeg C kS LS (c + i + 1) := by
      simp only [OnSegH, hB, show c + (i + 1) = c + i + 1 from by omega]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    simp only [pairInd, segEdgeInd]
    by_cases hse : SegEdge C kS LS (c + i)
    · have hin := (segEdge_iff_inSeg hSle).mp hse
      rw [ite_eq_left ⟨hP.mpr hin.1, hQ.mpr hin.2⟩, ite_eq_left hse]
    · have hnot : ¬ (OnSegH C kS LS c M (M + 1 + (i + 1)) ∧
          OnSegH C kS LS c M (M + 1 + (i + 1) + 1)) := fun ⟨h1, h2⟩ =>
        hse ((segEdge_iff_inSeg hSle).mpr ⟨hP.mp h1, hQ.mp h2⟩)
      rw [ite_eq_right hnot, ite_eq_right hse]
  rw [Finset.sum_congr rfl e1, e0, e2, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp

/-- The wheel `((C.rotate c).take (M + 1) ++ [v], Y)` has an odd `Y`-segment. -/
private theorem isOddWheel_line_hole
    {kS LS c M : ℕ} (hn : 0 < C.length) (hSle : LS + 1 ≤ C.length) (hMn : M + 2 ≤ C.length)
    (hallS : ∀ t, t < LS → CycVert G Y C (kS + t))
    (hnextS : ¬ CycVert G Y C (kS + LS))
    (hprevS : ¬ CycVert G Y C (kS + (C.length - 1)))
    (hoddSE : ¬ Even (∑ t ∈ Finset.Ico c (c + M), segEdgeInd C kS LS t))
    (hHwheel : IsWheel G ((C.rotate c).take (M + 1) ++ [v]) Y)
    (hHcyc : ∀ j, j ≤ M →
      (CycVert G Y ((C.rotate c).take (M + 1) ++ [v]) j ↔ CycVert G Y C (c + j)))
    (hHcycv : ¬ CycVert G Y ((C.rotate c).take (M + 1) ++ [v]) (M + 1)) :
    IsOddWheel G ((C.rotate c).take (M + 1) ++ [v]) Y := by
  classical
  set L : List V := (C.rotate c).take (M + 1)
  have hLlen : L.length = M + 1 := by simp only [L, List.length_take, List.length_rotate]; omega
  have hHlen : (L ++ [v]).length = M + 2 := by simp [hLlen]
  have hMod : ∀ i : ℕ, i < M + 2 → (M + 2 + i) % (M + 2) = i := fun i hi => by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hModM1 : (M + 1) % (M + 2) = M + 1 := Nat.mod_eq_of_lt (by omega)
  have hu2 : (2 * M + 3) % (M + 2) = M + 1 := by
    rw [show 2 * M + 3 = (M + 2) + (M + 1) from by omega, Nat.add_mod_left, hModM1]
  have hsumH := sum_onSegH_eq_sum_segEdgeInd (C := C) (kS := kS) (LS := LS) (c := c) (M := M) hSle
  obtain ⟨kH, MH, hkHa, hMH1, hkHb, hHrun, hHnext, hHprev, hMHeven⟩ :=
    exists_even_run (OnSegH C kS LS c M) (M + 1) (M + 1 + (M + 2)) (by omega)
      (fun ⟨hne, _⟩ => hne hModM1)
      (fun ⟨hne, _⟩ =>
        hne (by rw [show M + 1 + (M + 2) = 2 * M + 3 from by omega]; exact hu2))
      (by rw [hsumH]; exact hoddSE)
  obtain ⟨j, rfl⟩ : ∃ j, kH = M + 2 + j := ⟨kH - (M + 2), by omega⟩
  have hjMH : j + MH ≤ M + 1 := by omega
  have hmodj : ∀ i, i ≤ M + 1 → (M + 2 + i) % (M + 2) = i := fun i hi => hMod i (by omega)
  have hHrun' : ∀ t, t < MH → InSeg C kS LS (c + j + t) := by
    intro t ht
    obtain ⟨-, hin⟩ := hHrun t ht
    have he : (M + 2 + j + t) % (M + 2) = j + t := by
      rw [show M + 2 + j + t = M + 2 + (j + t) from by omega]; exact hmodj (j + t) (by omega)
    rw [he] at hin
    rw [show c + j + t = c + (j + t) from by omega]
    exact hin
  have hallH : ∀ t, t < MH → CycVert G Y (L ++ [v]) (j + t) := fun t ht =>
    (hHcyc (j + t) (by omega)).mpr (by
      rw [show c + (j + t) = c + j + t from by omega]
      exact cycVert_of_inSeg hallS (hHrun' t ht))
  have hnextH : ¬ CycVert G Y (L ++ [v]) (j + MH) := by
    rcases Nat.eq_or_lt_of_le hjMH with heq | hlt
    · rw [heq]; exact hHcycv
    · have he : (M + 2 + j + MH) % (M + 2) = j + MH := by
        rw [show M + 2 + j + MH = M + 2 + (j + MH) from by omega]
        exact hmodj (j + MH) (by omega)
      have hnot : ¬ InSeg C kS LS (c + (j + MH)) := fun hin =>
        hHnext ⟨by rw [he]; omega, by rw [he]; exact hin⟩
      have hprevIn : InSeg C kS LS (c + j + (MH - 1)) := hHrun' (MH - 1) (by omega)
      have hstep : c + j + (MH - 1) + 1 = c + (j + MH) := by omega
      intro hcv
      exact not_cycVert_of_inSeg_right hnextS hprevIn (by rw [hstep]; exact hnot)
        (by rw [hstep]; exact (hHcyc (j + MH) (by omega)).mp hcv)
  have hprevH : ¬ CycVert G Y (L ++ [v]) (j + ((L ++ [v]).length - 1)) := by
    rw [hHlen]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa using hHcycv
    · have hmodp : (j + (M + 2 - 1)) % (M + 2) = j - 1 := by
        rw [show j + (M + 2 - 1) = M + 2 + (j - 1) from by omega]
        exact hmodj (j - 1) (by omega)
      have hcong : CycVert G Y (L ++ [v]) (j + (M + 2 - 1)) ↔ CycVert G Y (L ++ [v]) (j - 1) :=
        cycVert_congr (by
          rw [hHlen, hmodp, Nat.mod_eq_of_lt (by omega : j - 1 < M + 2)])
      rw [hcong]
      intro hcv
      have he : (M + 2 + j - 1) % (M + 2) = j - 1 := by
        rw [show M + 2 + j - 1 = M + 2 + (j - 1) from by omega]
        exact hmodj (j - 1) (by omega)
      have hnot : ¬ InSeg C kS LS (c + (j - 1)) := fun hin =>
        hHprev ⟨by rw [he]; omega, by rw [he]; exact hin⟩
      have hinj : InSeg C kS LS (c + j) := by simpa using hHrun' 0 (by omega)
      exact not_cycVert_of_inSeg_left hn hprevS
        (by rw [show c + (j - 1) + 1 = c + j from by omega]; exact hinj)
        hnot ((hHcyc (j - 1) (by omega)).mp hcv)
  have hsegH : IsSegment G (L ++ [v]) Y (((L ++ [v]).rotate j).take MH) :=
    isSegment_of_run hHwheel.isHoleList hMH1 (by rw [hHlen]; omega) hallH hnextH hprevH
  have hsegHlen : (((L ++ [v]).rotate j).take MH).length = MH := by
    simp only [List.length_take, List.length_rotate, hHlen]; omega
  refine ⟨hHwheel, _, hsegH, ?_⟩
  rw [odd_pathLength_iff_even_length (by rw [hsegHlen]; omega), hsegHlen]
  exact hMHeven

/-- Rotating `C` to `ia` and taking the arc to a nonadjacent vertex at `ib` yields an induced path
from `a` to `b` whose vertices all lie on `C`. -/
private theorem isPathFrom_arc_between_nonadj {G : SimpleGraph V} {C : List V} {a b : V}
    {ia ib : ℕ} (hhole : IsHoleList G C) (hn : 0 < C.length) (hnadj : ¬ G.Adj a b)
    (hia_lt : ia < C.length) (hib_lt : ib < C.length)
    (hia_eq : (C[ia]'hia_lt) = a) (hib_eq : (C[ib]'hib_lt) = b) (hiab : ia ≠ ib) :
    let P := (C.rotate ia).take ((ib + C.length - ia) % C.length + 1)
    IsPathFrom G P a b ∧ ∀ z ∈ P, z ∈ C := by
  intro P
  have hdd : (ib + C.length - ia) % C.length
      = if ia ≤ ib then ib - ia else ib + C.length - ia := by
    split_ifs with h
    · rw [show ib + C.length - ia = (ib - ia) + C.length from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hdd0 : (ib + C.length - ia) % C.length ≠ 0 := by rw [hdd]; split_ifs <;> omega
  have hddn : (ib + C.length - ia) % C.length ≠ C.length - 1 := by
    intro hcon
    rw [hdd] at hcon
    refine hnadj ?_
    rw [← hia_eq, ← hib_eq]
    refine (hole_adj_iff hhole hia_lt hib_lt).mpr (Or.inr ?_)
    split_ifs at hcon with h
    · have hia0 : ia = 0 := by omega
      have hibn : ib = C.length - 1 := by omega
      have hstep : C.length - 1 + 1 = C.length := by omega
      rw [hia0, hibn, hstep, Nat.mod_self]
    · have hia1 : ia = ib + 1 := by omega
      rw [hia1, Nat.mod_eq_of_lt (by omega)]
  have hddlt : (ib + C.length - ia) % C.length < C.length := Nat.mod_lt _ hn
  have hkq : (ia + ((ib + C.length - ia) % C.length + 1) - 1) % C.length = ib := by
    have h1 : ia + ((ib + C.length - ia) % C.length + 1) - 1 =
        ia + (ib + C.length - ia) % C.length := by omega
    have h2 : ia + (ib + C.length - ia) = ib + C.length := by omega
    rw [h1, Nat.add_mod_mod, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hib_lt]
  refine ⟨?_, fun z hz =>
    let ⟨_, _, hzt⟩ := (mem_rotate_take_iff hn (by omega)).mp hz; mem_of_pos hn hzt⟩
  have hh := isPathFrom_rotate_take hhole hia_lt hib_lt (by omega) (by omega)
    (Nat.mod_eq_of_lt hia_lt) hkq
  rw [hia_eq, hib_eq] at hh; exact hh

/-- The hole `L ++ [v]` has strictly fewer `Y`-complete edges than `C`. -/
private theorem yEdgeCount_line_hole_lt [Finite V]
    (hG : InF6 G) (hw : IsWheel G C Y)
    (hvC : v ∉ C) (hvY : v ∉ Y) (hvnY : ¬ VertexComplete G v Y)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hnadj : ¬ G.Adj a b)
    (hab : OppositeWheelParity G C Y a b)
    {c M ia ib : ℕ} (hM2 : 2 ≤ M) (hMn : M + 2 ≤ C.length)
    (hia_lt : ia < C.length) (hib_lt : ib < C.length)
    (hia_eq : (C[ia]'hia_lt) = a) (hib_eq : (C[ib]'hib_lt) = b) (hiab : ia ≠ ib)
    (hLadjv : ∀ x ∈ (C.rotate c).take (M + 1), G.Adj x v ↔
      (x = C[(c + M) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) ∨
        x = C[c % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)))) :
    yEdgeCount G Y ((C.rotate c).take (M + 1) ++ [v]) < yEdgeCount G Y C := by
  have := Fintype.ofFinite V
  classical
  have hhole : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  set L : List V := (C.rotate c).take (M + 1)
  set pp : V := C[c % C.length]'(Nat.mod_lt _ hn)
  set qq : V := C[(c + M) % C.length]'(Nat.mod_lt _ hn)
  have hLlen : L.length = M + 1 := by simp only [L, List.length_take, List.length_rotate]; omega
  have hLsubC : ∀ x ∈ L, x ∈ C := fun x hx =>
    let ⟨_, _, hxt⟩ := (mem_rotate_take_iff hn (by omega)).mp hx; mem_of_pos hn hxt
  have hLfrom : IsPathFrom G L pp qq :=
    isPathFrom_rotate_take hhole (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (by omega) (by omega) rfl
      (by rw [show c + (M + 1) - 1 = c + M from by omega])
  have hpqnadj : ¬ G.Adj pp qq := by
    have hLlen3 : 3 ≤ L.length := by rw [hLlen]; omega
    have hnn := path_ends_not_adj hLfrom.1 hLlen3
    rw [getElem_zero_of_head? hLfrom.2.1 (by omega),
      getElem_last_of_getLast? hLfrom.2.2 (by omega)] at hnn
    exact hnn
  obtain ⟨hPfrom, hPsubC⟩ :=
    isPathFrom_arc_between_nonadj hhole hn hnadj hia_lt hib_lt hia_eq hib_eq hiab
  obtain ⟨x, hxP, y, hyP, hExy⟩ :=
    (rim_neighbours_of_opposite_parity G hG C Y hw v hvC hvY hvnY a b hva hvb hab).1
      ((C.rotate ia).take ((ib + C.length - ia) % C.length + 1)) hPfrom.1
      ⟨ia, Or.inl (List.take_prefix _ _)⟩ (Or.inl hPfrom)
  have hExyY : EdgeComplete G Y x y :=
    ⟨hExy.1, (vertexComplete_union'.mp hExy.2.1).1, (vertexComplete_union'.mp hExy.2.2).1⟩
  have hsubset :
      {e : Sym2 V | ∃ u ∈ L ++ [v], ∃ w ∈ L ++ [v], e = s(u, w) ∧ EdgeComplete G Y u w}
        ⊆ {e : Sym2 V | ∃ u ∈ C, ∃ w ∈ C, e = s(u, w) ∧ EdgeComplete G Y u w} := by
    rintro e ⟨u, hu, w, hw, rfl, hE⟩
    have huL : u ∈ L := (List.mem_append.mp hu).elim id
      (fun h => (hvnY (List.mem_singleton.mp h ▸ hE.2.1)).elim)
    have hwL : w ∈ L := (List.mem_append.mp hw).elim id
      (fun h => (hvnY (List.mem_singleton.mp h ▸ hE.2.2)).elim)
    exact ⟨u, hLsubC u huL, w, hLsubC w hwL, rfl, hE⟩
  have hnotmem : s(x, y) ∉
      {e : Sym2 V | ∃ u ∈ L ++ [v], ∃ w ∈ L ++ [v], e = s(u, w) ∧ EdgeComplete G Y u w} := by
    rintro ⟨u, hu, w, hw, heq, _⟩
    have hxyH : x ∈ L ++ [v] ∧ y ∈ L ++ [v] := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hu, h2 ▸ hw⟩
      · exact ⟨h1 ▸ hw, h2 ▸ hu⟩
    have hxv : G.Adj x v := (vertexComplete_union'.mp hExy.2.1).2
    have hyv : G.Adj y v := (vertexComplete_union'.mp hExy.2.2).2
    have hxL : x ∈ L := (List.mem_append.mp hxyH.1).elim id
      (fun h => (G.irrefl (List.mem_singleton.mp h ▸ hxv)).elim)
    have hyL : y ∈ L := (List.mem_append.mp hxyH.2).elim id
      (fun h => (G.irrefl (List.mem_singleton.mp h ▸ hyv)).elim)
    exact false_of_extEdge_on_line hLadjv hpqnadj hxL hyL hExy
  rw [yEdgeCount_def, yEdgeCount_def]
  exact Set.ncard_lt_ncard
    ⟨hsubset, fun hsup => hnotmem (hsup ⟨x, hPsubC x hxP, y, hPsubC y hyP, rfl, hExyY⟩)⟩
    (Set.toFinite _)

/-- Closing the line arc `L = (C.rotate c).take (M + 1)` with `v` gives a hole whose cyclic
`Y`-completeness matches `C` on positions `0..M` and fails at `M + 1`. -/
private theorem line_hole_cycVert_facts {G : SimpleGraph V} {C : List V} {Y : Set V} {v : V}
    {c M : ℕ} (hhole : IsHoleList G C) (hn : 0 < C.length) (hvC : v ∉ C)
    (hvnY : ¬ VertexComplete G v Y) (hM2 : 2 ≤ M) (hMn : M + 2 ≤ C.length)
    (hLadjv : ∀ x ∈ (C.rotate c).take (M + 1), G.Adj x v ↔
      (x = C[(c + M) % C.length]'(Nat.mod_lt _ hn) ∨ x = C[c % C.length]'(Nat.mod_lt _ hn))) :
    let L := (C.rotate c).take (M + 1)
    IsHoleList G (L ++ [v]) ∧
      (∀ j, j ≤ M → (CycVert G Y (L ++ [v]) j ↔ CycVert G Y C (c + j))) ∧
      ¬ CycVert G Y (L ++ [v]) (M + 1) := by
  intro L
  have hLlen : L.length = M + 1 := by simp only [L, List.length_take, List.length_rotate]; omega
  have hLsubC : ∀ x ∈ L, x ∈ C := fun x hx =>
    let ⟨_, _, hxt⟩ := (mem_rotate_take_iff hn (by omega)).mp hx; mem_of_pos hn hxt
  have hLfrom : IsPathFrom G L (C[c % C.length]'(Nat.mod_lt _ hn))
      (C[(c + M) % C.length]'(Nat.mod_lt _ hn)) :=
    isPathFrom_rotate_take hhole (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (by omega) (by omega) rfl
      (by rw [show c + (M + 1) - 1 = c + M from by omega])
  have hHlen : (L ++ [v]).length = M + 2 := by simp [hLlen]
  refine ⟨?_, ?_, ?_⟩
  · refine glue_hole hLfrom ⟨isPathList_singleton G v, rfl, rfl⟩
      (fun x hx hmem => hvC (hLsubC v (by rwa [List.mem_singleton.mp hmem] at hx))) ?_
      (by simp only [hLlen, List.length_singleton]; omega)
    intro x hx y hy
    rw [List.mem_singleton] at hy; subst hy; rw [hLadjv x hx]
    exact ⟨fun h => h.imp (fun h' => ⟨h', rfl⟩) (fun h' => ⟨h', rfl⟩),
      fun h => h.imp (fun h' => h'.1) (fun h' => h'.1)⟩
  · intro j hj
    have hjlt' : j < L.length := by rw [hLlen]; omega
    have hjlt : j < (L ++ [v]).length := by rw [hHlen]; omega
    have h2 : (L ++ [v])[j % (L ++ [v]).length]? = C[(c + j) % C.length]? := by
      rw [show j % (L ++ [v]).length = j by rw [hHlen]; exact Nat.mod_eq_of_lt (by omega),
        List.getElem?_eq_getElem hjlt, List.getElem?_eq_getElem (Nat.mod_lt _ hn)]
      congr 1; rw [List.getElem_append_left hjlt']; exact getElem_rotate_take hn hjlt'
    simp only [CycVert, h2]
  · rintro ⟨u, hu, hcu⟩
    have hjlt : M + 1 < (L ++ [v]).length := by rw [hHlen]; omega
    rw [show (M + 1) % (L ++ [v]).length = M + 1 by rw [hHlen]; exact Nat.mod_eq_of_lt (by omega),
      List.getElem?_eq_getElem hjlt, List.getElem_append_right (by rw [hLlen])] at hu
    simp only [hLlen, Nat.sub_self, List.getElem_cons_zero] at hu
    exact hvnY (by rw [Option.some_injective _ hu]; exact hcu)

/-- Let `G` be Berge in `F₆` and `(C, Y)` an odd wheel with the fewest `Y`-complete rim edges among
odd wheels with hub `Y`. Let `v` be off `C ∪ Y`, not `Y`-complete, with nonadjacent rim neighbours
`a, b` of opposite wheel parity. If there is no odd `(Y ∪ {v})`-segment in `C`, we get a
contradiction. -/
theorem no_bad_vertex_of_no_odd_ext_segment [Finite V]
    (hBerge : IsBerge G) (hG : InF6 G) (hw : IsWheel G C Y) (hodd : IsOddWheel G C Y)
    (hmin : ∀ C', IsOddWheel G C' Y →
      yEdgeCount G Y C ≤ yEdgeCount G Y C')
    (hvC : v ∉ C) (hvY : v ∉ Y) (hvnY : ¬ VertexComplete G v Y)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hnadj : ¬ G.Adj a b)
    (hab : OppositeWheelParity G C Y a b)
    (hnoseg : ¬ ∃ S, IsSegment G C (Y ∪ {v}) S ∧ Odd (pathLength S)) : False := by
  have := Fintype.ofFinite V
  classical
  have hhole : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  have hnd : C.Nodup := hhole.2.1
  have hCeven : Even C.length := hBerge.even_of_isHoleList hhole
  obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem hab.left_mem
  obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem hab.right_mem
  have hia_mod : ia % C.length = ia := Nat.mod_eq_of_lt hia_lt
  have hib_mod : ib % C.length = ib := Nat.mod_eq_of_lt hib_lt
  have hiab : ia ≠ ib := fun hcon =>
    hab.ne (by rw [← hia_eq, ← hib_eq]; exact (List.Nodup.getElem_inj_iff hnd).mpr hcon)
  have hres : ia % C.length ≠ ib % C.length := by rw [hia_mod, hib_mod]; exact hiab
  have hNia : Nbr G C v ia := by
    have hxe : (C[ia % C.length]'(Nat.mod_lt _ hn)) = (C[ia]'hia_lt) :=
      (List.Nodup.getElem_inj_iff hnd).mpr hia_mod
    rw [nbr_getElem_iff hn, hxe, hia_eq]; exact hva.symm
  have hNib : Nbr G C v ib := by
    have hxe : (C[ib % C.length]'(Nat.mod_lt _ hn)) = (C[ib]'hib_lt) :=
      (List.Nodup.getElem_inj_iff hnd).mpr hib_mod
    rw [nbr_getElem_iff hn, hxe, hib_eq]; exact hvb.symm
  obtain ⟨S, hS, hSodd⟩ := hodd.2
  have ⟨hSpath, hSarc, _⟩ := hS.1
  have hSlen1 : 1 ≤ S.length := path_length_pos hSpath
  have hSeven : Even S.length := (odd_pathLength_iff_even_length hSlen1).mp hSodd
  have hSle : S.length + 1 ≤ C.length := by
    obtain ⟨k, h | h⟩ := hSarc
    · exact length_le_of_path_prefix hhole hSpath h
    · simpa using length_le_of_path_prefix hhole (isPathList_reverse hSpath) h
  have hSle2 : S.length + 2 ≤ C.length := by
    obtain ⟨r, hr⟩ := hSeven; obtain ⟨r', hr'⟩ := hCeven; omega
  obtain ⟨kS, -, hallS, hnextS, hprevS, -⟩ := isSegment_run hhole hS hSle2
  obtain ⟨c, M, hM2, hMlt, hNc, hNcM, hint, hoddSE⟩ :=
    exists_odd_line hhole hNia hNib hres hnoseg hSlen1 hSle hSeven hallS hnextS hprevS
  have hMn := line_length_add_two_le hhole hMlt hint hia_lt hib_lt hia_eq hib_eq hres hNia hNib
    hnadj
  set L : List V := (C.rotate c).take (M + 1)
  set pp : V := C[c % C.length]'(Nat.mod_lt _ hn)
  set qq : V := C[(c + M) % C.length]'(Nat.mod_lt _ hn)
  have hLlen : L.length = M + 1 := by simp only [L, List.length_take, List.length_rotate]; omega
  have hLmem : ∀ x : V, x ∈ L ↔ OnArc C c (M + 1) x := fun x => mem_rotate_take_iff hn (by omega)
  have hLsubC : ∀ x ∈ L, x ∈ C := fun x hx =>
    let ⟨_, _, hxt⟩ := (hLmem x).mp hx; mem_of_pos hn hxt
  have hLfrom : IsPathFrom G L pp qq :=
    isPathFrom_rotate_take hhole (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (by omega) (by omega) rfl
      (by rw [show c + (M + 1) - 1 = c + M from by omega])
  have hLadjv : ∀ x ∈ L, (G.Adj x v ↔ (x = qq ∨ x = pp)) := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := (hLmem x).mp hx
    have hxeq : (C[(c + t) % C.length]'(Nat.mod_lt _ hn)) = x := by
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hxt; exact Option.some_injective _ hxt
    constructor
    · intro hadjx
      have hNbt : Nbr G C v (c + t) :=
        (nbr_getElem_iff hn (c + t)).mpr (by rw [hxeq]; exact hadjx)
      have ht0 : t = 0 ∨ t = M := by
        by_contra hcon; push Not at hcon; exact hint t (by omega) (by omega) hNbt
      rcases ht0 with rfl | rfl
      · exact Or.inr hxeq.symm
      · exact Or.inl hxeq.symm
    · rintro (rfl | rfl)
      · exact (nbr_getElem_iff hn (c + M)).mp hNcM
      · exact (nbr_getElem_iff hn c).mp hNc
  obtain ⟨hHhole, hHcyc, hHcycv⟩ :=
    line_hole_cycVert_facts hhole hn hvC hvnY hM2 hMn hLadjv
  have hHwheel := isWheel_line_hole hBerge hG hw hvC hvY hvnY hSle hallS hnextS hprevS hM2 hMn hNc
    hNcM hoddSE hLadjv hHhole
  have hHodd := isOddWheel_line_hole hn hSle hMn hallS hnextS hprevS hoddSE hHwheel hHcyc hHcycv
  have hstrict := yEdgeCount_line_hole_lt hG hw hvC hvY hvnY hva hvb hnadj hab hM2 hMn hia_lt
    hib_lt hia_eq hib_eq hiab hLadjv
  have hminH : yEdgeCount G Y C ≤ yEdgeCount G Y ((C.rotate c).take (M + 1) ++ [v]) :=
    hmin _ hHodd
  omega

end Main

end PaperLib.PerfectGraph
