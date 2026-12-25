/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Recoloring
public import PaperLib.Probability.MarkovChain.Glauber.GlauberGridHeight

/-!
# The Recoloring Distance on Grid $3$-Colorings

The single-site recoloring graph `SimpleGraph.recoloringGraph` joins two proper $3$-colorings
of `Combinatorics.Grid.rectGridGraph` $m$ $n$ that differ at exactly one cell; these are the
transitions of single-site Glauber dynamics. Following [GMP2004], distances in
this graph are read off height lifts: for lifts $h$, $h^*$ of two colorings whose difference is
even, the colorings are joined by a walk of length exactly $\frac12 \sum_u |h(u) - h^*(u)|$
([GMP2004, Lemma 4.3]), every walk of length $k$ lifts to a pair of lifts at $\ell^1$ distance at
most $2k$
([GMP2004, Lemma 4.5]), and so the recoloring graph is connected ([GMP2004, Lemma 4.4]) with
diameter at most
$m n (m + n)$ ([GMP2004, Lemma 4.6]).

## Main definitions

- `SimpleGraph.recoloringGraph`: colorings differing at exactly one cell.
- `ProbabilityTheory.heightDist`: the $\ell^1$ distance between two integer functions on the grid.

## Main results

- `ProbabilityTheory.recoloringGraph_adj_iff_exists_isGlauberMove`: adjacency is a Glauber move.
- `ProbabilityTheory.exists_walk_of_isHeightLift`: [GMP2004, Lemma 4.3], a walk of length half the
  height
  distance.
- `ProbabilityTheory.exists_isHeightLift_of_walk`: a walk of length $k$ moves a lift by at most
  $2 k$.
- `ProbabilityTheory.recoloringGraph_rectGridGraph_connected`: [GMP2004, Lemma 4.4].
- `ProbabilityTheory.exists_isHeightLift_two_mul_dist_eq`: [GMP2004, Lemma 4.5], the distance is
  half the
  height distance of suitable lifts.
- `ProbabilityTheory.dist_recoloringGraph_rectGridGraph_le`: [GMP2004, Lemma 4.6], the diameter
  bound $m n (m + n)$.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

namespace ProbabilityTheory

open Combinatorics.Grid

variable {m n : ℕ}

/-! ### 1. The single-site recoloring graph -/

section Graph

/-- Adjacency in `SimpleGraph.recoloringGraph`: the colorings differ at exactly one vertex. -/
theorem _root_.SimpleGraph.recoloringGraph_adj_iff_exists_ne {V α : Type*} {G : SimpleGraph V}
    {c c' : G.Coloring α} :
    (G.recoloringGraph α).Adj c c' ↔ ∃ v, c v ≠ c' v ∧ ∀ u, u ≠ v → c u = c' u := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, hu⟩ ↦ SimpleGraph.recoloringGraph_adj_of_ne v hv hu⟩
  obtain ⟨v, hv, huniq⟩ := SimpleGraph.recoloringGraph_adj_iff_existsUnique.mp h
  exact ⟨v, hv, fun u hu ↦ by_contra fun hne ↦ hu (huniq u hne)⟩

/-- A Glauber move joins the coloring to the coloring after the move. -/
theorem IsGlauberMove.recoloringGraph_adj {c : (rectGridGraph m n).Coloring (Fin 3)}
    {v : Fin m × Fin n} {k : Fin 3} (hmv : IsGlauberMove c v k) :
    ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj c (glauberStep c v k) := by
  refine SimpleGraph.recoloringGraph_adj_of_ne v ?_ fun u huv ↦ ?_
  · rw [hmv.glauberStep_apply, ite_eq_left rfl]
    exact hmv.ne_self.symm
  · rw [hmv.glauberStep_apply, ite_eq_right huv]

/-- Adjacent colorings in `SimpleGraph.recoloringGraph` are exactly those related by a Glauber
move. -/
theorem recoloringGraph_adj_iff_exists_isGlauberMove
    {c c' : (rectGridGraph m n).Coloring (Fin 3)} :
    ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj c c' ↔
      ∃ v k, IsGlauberMove c v k ∧ glauberStep c v k = c' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨v, hv, hu⟩ := SimpleGraph.recoloringGraph_adj_iff_exists_ne.mp h
    refine ⟨v, c' v, ⟨fun w hadj heq ↦ ?_, hv.symm⟩, ?_⟩
    · have hwv : w ≠ v := ((rectGridGraph m n).ne_of_adj hadj).symm
      rw [hu w hwv] at heq
      exact c'.valid hadj heq
    · have hmv : IsGlauberMove c v (c' v) := ⟨fun w hadj heq ↦ by
        have hwv : w ≠ v := ((rectGridGraph m n).ne_of_adj hadj).symm
        rw [hu w hwv] at heq
        exact c'.valid hadj heq, hv.symm⟩
      ext u
      rw [hmv.glauberStep_apply]
      split_ifs with huv
      · rw [huv]
      · rw [hu u huv]
  · rintro ⟨v, k, hmv, rfl⟩
    exact hmv.recoloringGraph_adj

end Graph

/-! ### 2. The height distance -/

section HeightDist

/-- The $\ell^1$ distance $\sum_u |h(u) - h'(u)|$ between two integer functions on the
$m \times n$ grid. -/
@[expose] def heightDist (h h' : Fin m × Fin n → ℤ) : ℕ := ∑ u, (h u - h' u).natAbs

/-- Definitional unfolding of `ProbabilityTheory.heightDist`. -/
lemma heightDist_def (h h' : Fin m × Fin n → ℤ) :
    heightDist h h' = ∑ u, (h u - h' u).natAbs := rfl

/-- `ProbabilityTheory.heightDist` is symmetric. -/
lemma heightDist_comm (h h' : Fin m × Fin n → ℤ) : heightDist h h' = heightDist h' h := by
  simp only [heightDist_def]
  exact Finset.sum_congr rfl fun u _ ↦ by omega

/-- A function is at height distance $0$ from itself. -/
@[simp] lemma heightDist_self (h : Fin m × Fin n → ℤ) : heightDist h h = 0 := by
  simp [heightDist_def]

/-- The triangle inequality for `ProbabilityTheory.heightDist`. -/
lemma heightDist_triangle (h h' h'' : Fin m × Fin n → ℤ) :
    heightDist h h'' ≤ heightDist h h' + heightDist h' h'' := by
  simp only [heightDist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ ↦ by omega

/-- Changing one value of $h$ to $x$ changes the height distance only through that cell. -/
lemma heightDist_update (h h' : Fin m × Fin n → ℤ) (v : Fin m × Fin n) (x : ℤ) :
    heightDist (Function.update h v x) h' + (h v - h' v).natAbs =
      heightDist h h' + (x - h' v).natAbs := by
  simp only [heightDist_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ v), Function.update_self]
  have hrest : ∑ u ∈ Finset.univ.erase v, (Function.update h v x u - h' u).natAbs =
      ∑ u ∈ Finset.univ.erase v, (h u - h' u).natAbs :=
    Finset.sum_congr rfl fun u hu ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  rw [hrest]
  ring

end HeightDist

/-! ### 3. Lifts along the recoloring graph -/

section Lifts

/-- Shifting a height lift by a multiple of $3$ gives another height lift of the same coloring. -/
theorem IsHeightLift.add_three_mul {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (t : ℤ) :
    IsHeightLift c (fun u ↦ h u + 3 * t) := by
  refine ⟨hl.isHeightFn.add_const (3 * t), fun u ↦ ?_⟩
  have hu := hl.emod_three u
  -- beta-reduce the shifted lift at `u`
  change (h u + 3 * t) % 3 = _
  rw [← hu]
  omega

/-- One step of the recoloring graph moves a height lift at one cell by $\pm 2$: the new coloring
has a lift at height distance $2$ whose difference from the old lift is even. -/
theorem exists_isHeightLift_of_adj {c c' : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (hadj : ((rectGridGraph m n).recoloringGraph
        (Fin 3)).Adj c c') :
    ∃ h', IsHeightLift c' h' ∧ heightDist h h' = 2 ∧ ∀ u, (h u - h' u) % 2 = 0 := by
  obtain ⟨v, k, hmv, rfl⟩ := recoloringGraph_adj_iff_exists_isGlauberMove.mp hadj
  refine ⟨Function.update h v (flipHeight (h v) k), hmv.isHeightLift_glauberStep hl, ?_,
    fun u ↦ ?_⟩
  · have hupd := heightDist_update h h v (flipHeight (h v) k)
    have habs := abs_flipHeight_sub (h v) k
    have hnat := Int.natCast_natAbs (flipHeight (h v) k - h v)
    rw [heightDist_self, sub_self, Int.natAbs_zero, add_zero, zero_add] at hupd
    rw [heightDist_comm, hupd]
    omega
  · rcases eq_or_ne u v with rfl | huv
    · rw [Function.update_self, flipHeight_def]
      split_ifs <;> omega
    · rw [Function.update_of_ne huv, sub_self]
      rfl

/-- A walk of length $k$ in the recoloring graph lifts: the endpoint has a lift at height distance
at most $2 k$ from the given lift, with even difference. -/
theorem exists_isHeightLift_of_walk {c c' : (rectGridGraph m n).Coloring (Fin 3)}
    (p : ((rectGridGraph m n).recoloringGraph (Fin 3)).Walk c c') {h : Fin m × Fin n → ℤ} (hl :
        IsHeightLift c h) :
    ∃ h', IsHeightLift c' h' ∧ heightDist h h' ≤ 2 * p.length ∧
      ∀ u, (h u - h' u) % 2 = 0 := by
  induction p generalizing h with
  | nil => exact ⟨h, hl, by simp, fun u ↦ by simp⟩
  | @cons a b _ hadj _ ih =>
    obtain ⟨h₁, hl₁, hd₁, hp₁⟩ := exists_isHeightLift_of_adj hl hadj
    obtain ⟨h₂, hl₂, hd₂, hp₂⟩ := ih hl₁
    refine ⟨h₂, hl₂, ?_, fun u ↦ ?_⟩
    · have htri := heightDist_triangle h h₁ h₂
      rw [SimpleGraph.Walk.length_cons]
      omega
    · have := hp₁ u
      have := hp₂ u
      omega

/-- Every coloring has a height lift whose difference from a given lift of another coloring is
even. -/
theorem exists_isHeightLift_even_sub {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (c' : (rectGridGraph m n).Coloring (Fin 3)) :
    ∃ h', IsHeightLift c' h' ∧ ∀ u, (h u - h' u) % 2 = 0 := by
  have hl' := isHeightLift_heightLift c'
  by_cases hall : ∀ u, (h u - heightLift c' u) % 2 = 0
  · exact ⟨heightLift c', hl', hall⟩
  · push Not at hall
    obtain ⟨u₀, hu₀⟩ := hall
    refine ⟨fun u ↦ heightLift c' u + 3 * 1, IsHeightLift.add_three_mul hl' 1, fun u ↦ ?_⟩
    have hsame := hl.isHeightFn.emod_two_sub_eq (preconnected_rectGridGraph m n) hl'.isHeightFn u u₀
    -- beta-reduce the shifted lift at `u`
    change (h u - (heightLift c' u + 3 * 1)) % 2 = 0
    omega

end Lifts

/-! ### 4. Geodesics through height flips ([GMP2004, Lemma 4.3]) -/

section Geodesics

/-- One step of [GMP2004, Lemma 4.3]: if a lift $h$ lies strictly above a height function $h^*$ of
the same
parity somewhere, then a highest such cell is a local maximum of $h$, and flipping it down by $2$
is a Glauber move that brings the lift $2$ closer to $h^*$. -/
theorem exists_adj_heightDist_add_two {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h hs : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (hhs : IsHeightFn (rectGridGraph m n) hs)
    (hpar : ∀ u, (h u - hs u) % 2 = 0) (habove : ∃ v, hs v < h v) :
    ∃ c' h', ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj c c' ∧ IsHeightLift c' h' ∧
      (∀ u, (h' u - hs u) % 2 = 0) ∧ heightDist h' hs + 2 = heightDist h hs := by
  classical
  have hne : (Finset.univ.filter fun v ↦ hs v < h v).Nonempty := by
    obtain ⟨v, hv⟩ := habove
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  obtain ⟨v, hvS, hmax⟩ := Finset.exists_max_image _ h hne
  have hv : hs v < h v := (Finset.mem_filter.mp hvS).right
  have hnb : ∀ w, (rectGridGraph m n).Adj v w → h w = h v + -1 := by
    intro w hadj
    rcases hl.isHeightFn.sub_eq_one_or hadj with h1 | h1
    · omega
    · by_cases hw : hs w < h w
      · have := hmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
        omega
      · have := hhs.sub_eq_one_or hadj
        omega
  obtain ⟨hmv, hflip⟩ := isGlauberMove_of_forall_adj_height_eq hl (Or.inr rfl) hnb
  refine ⟨_, _, hmv.recoloringGraph_adj, hmv.isHeightLift_glauberStep hl, fun u ↦ ?_, ?_⟩
  · rcases eq_or_ne u v with rfl | huv
    · rw [Function.update_self, hflip]
      have := hpar u
      omega
    · rw [Function.update_of_ne huv]
      exact hpar u
  · have hupd := heightDist_update h hs v (h v + 2 * -1)
    rw [hflip]
    have := hpar v
    omega

/-- **[GMP2004, Lemma 4.3]**: if $h$ and $h^*$ are height lifts of colorings $c$
and $c^*$ with even difference, then $c$ and $c^*$ are joined in the recoloring graph by a walk of
length exactly $\frac12 \sum_u |h(u) - h^*(u)|$. -/
theorem exists_walk_of_isHeightLift {c cs : (rectGridGraph m n).Coloring (Fin 3)}
    {h hs : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (hls : IsHeightLift cs hs)
    (hpar : ∀ u, (h u - hs u) % 2 = 0) :
    ∃ p : ((rectGridGraph m n).recoloringGraph (Fin 3)).Walk c cs, 2 * p.length = heightDist h hs :=
        by
  suffices H : ∀ d (c cs : (rectGridGraph m n).Coloring (Fin 3)) (h hs : Fin m × Fin n → ℤ),
      IsHeightLift c h → IsHeightLift cs hs → (∀ u, (h u - hs u) % 2 = 0) →
      heightDist h hs = d → ∃ p : ((rectGridGraph m n).recoloringGraph (Fin 3)).Walk c cs, 2 *
          p.length = heightDist h hs from
    H _ c cs h hs hl hls hpar rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro c cs h hs hl hls hpar hd
    by_cases habove : ∃ v, hs v < h v
    · obtain ⟨c', h', hadj, hl', hpar', hd'⟩ :=
        exists_adj_heightDist_add_two hl hls.isHeightFn hpar habove
      obtain ⟨p, hp⟩ := ih (heightDist h' hs) (by omega) c' cs h' hs hl' hls hpar' rfl
      exact ⟨.cons hadj p, by rw [SimpleGraph.Walk.length_cons]; omega⟩
    · by_cases hbelow : ∃ v, h v < hs v
      · have hpar_s : ∀ u, (hs u - h u) % 2 = 0 := fun u ↦ by have := hpar u; omega
        obtain ⟨c', h', hadj, hl', hpar', hd'⟩ :=
          exists_adj_heightDist_add_two hls hl.isHeightFn hpar_s hbelow
        have hpar'' : ∀ u, (h u - h' u) % 2 = 0 := fun u ↦ by have := hpar' u; omega
        have hcomm := heightDist_comm h' h
        have hcomm' := heightDist_comm hs h
        obtain ⟨p, hp⟩ := ih (heightDist h h') (by omega) c c' h h' hl hl' hpar'' rfl
        exact ⟨p.concat hadj.symm, by rw [SimpleGraph.Walk.length_concat]; omega⟩
      · push Not at habove hbelow
        have heq : h = hs := funext fun u ↦ le_antisymm (habove u) (hbelow u)
        subst heq
        have hc : c = cs := hl.heightColoring_eq.symm.trans hls.heightColoring_eq
        subst hc
        exact ⟨.nil, by simp⟩

end Geodesics

/-! ### 5. Connectivity, distance and diameter (Lemmas 4.4–4.6) -/

section Distance

/-- The recoloring graph is preconnected. -/
theorem recoloringGraph_rectGridGraph_preconnected : ((rectGridGraph m n).recoloringGraph (Fin
    3)).Preconnected := by
  intro c cs
  obtain ⟨hs, hls, hpar⟩ := exists_isHeightLift_even_sub (isHeightLift_heightLift c) cs
  obtain ⟨p, -⟩ := exists_walk_of_isHeightLift (isHeightLift_heightLift c) hls hpar
  exact p.reachable

/-- **[GMP2004, Lemma 4.4]**: the recoloring graph on proper $3$-colorings of
the $m \times n$ grid is connected. -/
theorem recoloringGraph_rectGridGraph_connected : ((rectGridGraph m n).recoloringGraph (Fin
    3)).Connected :=
  have : Nonempty ((rectGridGraph m n).Coloring (Fin 3)) :=
    ⟨heightColoring (RectGridHeightFn.standard m n) (RectGridHeightFn.standard m n).isHeight⟩
  ⟨recoloringGraph_rectGridGraph_preconnected⟩

/-- The recoloring distance is at most half the height distance of any two lifts with even
difference. -/
theorem two_mul_dist_le_heightDist {c cs : (rectGridGraph m n).Coloring (Fin 3)}
    {h hs : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (hls : IsHeightLift cs hs)
    (hpar : ∀ u, (h u - hs u) % 2 = 0) :
    2 * ((rectGridGraph m n).recoloringGraph (Fin 3)).dist c cs ≤ heightDist h hs := by
  obtain ⟨p, hp⟩ := exists_walk_of_isHeightLift hl hls hpar
  have := SimpleGraph.dist_le p
  omega

/-- **[GMP2004, Lemma 4.5]**: for any lift $h$ of $c$, the coloring $c^*$ has a
lift $h^*$ with even difference such that the recoloring distance from $c$ to $c^*$ is exactly
$\frac12 \sum_u |h(u) - h^*(u)|$. -/
theorem exists_isHeightLift_two_mul_dist_eq {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (cs : (rectGridGraph m n).Coloring (Fin 3)) :
    ∃ hs, IsHeightLift cs hs ∧ (∀ u, (h u - hs u) % 2 = 0) ∧
      2 * ((rectGridGraph m n).recoloringGraph (Fin 3)).dist c cs = heightDist h hs := by
  obtain ⟨p, hp⟩ := (recoloringGraph_rectGridGraph_preconnected c cs).exists_walk_length_eq_dist
  obtain ⟨hs, hls, hd, hpar⟩ := exists_isHeightLift_of_walk p hl
  have := two_mul_dist_le_heightDist hl hls hpar
  exact ⟨hs, hls, hpar, by omega⟩

/-- A height function on the grid stays within the grid distance of its value at the corner. -/
lemma natAbs_sub_gridCorner_le_of_isHeightFn {h : Fin m × Fin n → ℤ}
    (hh : IsHeightFn (rectGridGraph m n) h) (hm : 0 < m) (hn : 0 < n) (u : Fin m × Fin n) :
    (h u - h (gridCorner hm hn)).natAbs ≤ (m - 1) + (n - 1) := by
  have hle := hh.natAbs_sub_le_dist (reachable_rectGridGraph u (gridCorner hm hn))
  rw [rectGridGraph_dist, rectGridDist_def] at hle
  have hz₁ : ((gridCorner hm hn).fst : ℕ) = 0 := rfl
  have hz₂ : ((gridCorner hm hn).snd : ℕ) = 0 := rfl
  rw [hz₁, hz₂, Nat.cast_zero, sub_zero, sub_zero, Int.natAbs_natCast,
    Int.natAbs_natCast] at hle
  have hu₁ := u.fst.isLt
  have hu₂ := u.snd.isLt
  omega

/-- **[GMP2004, Lemma 4.6]**: any two proper $3$-colorings of the $m \times n$
grid are at recoloring distance at most $m n (m + n)$. -/
theorem dist_recoloringGraph_rectGridGraph_le (c cs : (rectGridGraph m n).Coloring (Fin 3)) :
    ((rectGridGraph m n).recoloringGraph (Fin 3)).dist c cs ≤ m * n * (m + n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hc : c = cs := by
      ext u
      exact u.fst.elim0
    simp [hc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : c = cs := by
      ext u
      exact u.snd.elim0
    simp [hc]
  obtain ⟨h₀, hl₀, hpar₀⟩ := exists_isHeightLift_even_sub (isHeightLift_heightLift c) cs
  set h := heightLift c
  have hl : IsHeightLift c h := isHeightLift_heightLift c
  set z := gridCorner hm hn
  set t := (h z - h₀ z + 3) / 6
  have hls := IsHeightLift.add_three_mul hl₀ (2 * t)
  have hpar : ∀ u, (h u - (h₀ u + 3 * (2 * t))) % 2 = 0 := fun u ↦ by
    have := hpar₀ u
    omega
  have hz : (h z - (h₀ z + 3 * (2 * t))).natAbs ≤ 2 := by
    have := hpar₀ z
    omega
  have hpt : ∀ u, (h u - (h₀ u + 3 * (2 * t))).natAbs ≤ 2 * (m + n) := fun u ↦ by
    have h1 : (h u - h z).natAbs ≤ (m - 1) + (n - 1) :=
      natAbs_sub_gridCorner_le_of_isHeightFn hl.isHeightFn hm hn u
    have h2 : ((h₀ u + 3 * (2 * t)) - (h₀ z + 3 * (2 * t))).natAbs ≤ (m - 1) + (n - 1) :=
      natAbs_sub_gridCorner_le_of_isHeightFn hls.isHeightFn hm hn u
    omega
  have hsum : heightDist h (fun u ↦ h₀ u + 3 * (2 * t)) ≤ m * n * (2 * (m + n)) := by
    rw [heightDist_def]
    calc ∑ u, (h u - (h₀ u + 3 * (2 * t))).natAbs
        ≤ ∑ _u : Fin m × Fin n, 2 * (m + n) := Finset.sum_le_sum fun u _ ↦ hpt u
      _ = m * n * (2 * (m + n)) := by simp
  have := two_mul_dist_le_heightDist hl hls hpar
  have hring : m * n * (2 * (m + n)) = 2 * (m * n * (m + n)) := by ring
  omega

end Distance

end ProbabilityTheory
