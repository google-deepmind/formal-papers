/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalBanister
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalLength
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.FirstMiss
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.InitialBanisterNotOptimal
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.OptimalBanister
import Mathlib.Tactic.TypeStar

/-!
# The optimal banister and its trajectory

Starting from the first term that misses `a₀`, this file chooses an optimal banister to `b₀`, its
left end `r` and the trajectory of `r`. It records the order facts used later.

## Main definitions

* `OptimalTrajectoryData`: an optimal banister to `b₀` with the trajectory of its left end

## Main results

* `exists_optimalTrajectoryData`: the data exist

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An optimal banister `r-R-b₀` of length one, with `r` born at a known index before `x[i]`,
together with the trajectory `r :: w` of `r` and its basic properties. -/
structure OptimalTrajectoryData (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V)
    (R₀ x : List V) (i : ℕ) where
  /-- The left endpoint of the optimal replacement banister. -/
  r : V
  /-- The optimal replacement banister path from `r` to `b₀`. -/
  R : List V
  /-- The zero-based index in `x` of the birth vertex of `r`. -/
  birthIndex : ℕ
  birthIndex_lt : birthIndex < x.length
  optimal : BOptimalBanister G A C B x r R b₀
  birth_r : IsBirth G A C B x r x[birthIndex]
  R_length_one : pathLength R = 1
  birth_before_bad : birthIndex < i
  /-- The vertices after `r` in the trajectory `r :: w` of `r` through `x`. -/
  w : List V
  trajectory : IsTrajectoryOfVertex G A x r (r :: w)
  /-- The last vertex of the trajectory antipath `r :: w`. -/
  last : V
  trajectory_antipath : IsAntipathFrom G (r :: w) r last
  last_misses_A : ∃ a ∈ A, ¬ G.Adj last a
  before_last_A_complete : ∀ z ∈ w, z ≠ last → VertexComplete G z A
  w_indices : ∀ z ∈ w, ∃ (k : ℕ) (hk : k < x.length),
    k ≤ birthIndex ∧ x[k] = z
  w_B_complete : ∀ z ∈ w, VertexComplete G z B
  w_odd : Odd w.length
  a₀_complete_w : VertexComplete G a₀ {z : V | z ∈ w}

omit [DecidableEq V] [Fintype V] in
/-- The birth index of a left-star in a duplicate-free list is unique. -/
private theorem birth_index_eq_of_isBirth {G : SimpleGraph V} {A C B : Set V} {x : List V}
    {a : V} (hnd : x.Nodup) {p q : ℕ} (hp : p < x.length) (hq : q < x.length)
    (hbp : IsBirth G A C B x a x[p]) (hbq : IsBirth G A C B x a x[q]) : p = q := by
  have hbp' := hbp
  have hbq' := hbq
  obtain ⟨-, -, p', hp', hp'eq, hp'non, -⟩ := hbp'
  obtain ⟨-, -, q', hq', hq'eq, hq'non, -⟩ := hbq'
  have hp'p : p' = p := (List.Nodup.getElem_inj_iff hnd).mp hp'eq
  have hq'q : q' = q := (List.Nodup.getElem_inj_iff hnd).mp hq'eq
  have hp'q' := isBirth_index_unique hnd hbp hbq hp' hq' hp'eq hp'non hq'eq hq'non
  omega

omit [DecidableEq V] [Fintype V] in
/-- A witness born earlier than `a₀` (born at `x[i]`) has a birth index strictly below `i`. -/
private theorem exists_birth_index_lt_of_earlier {G : SimpleGraph V} {A C B : Set V} {x : List V}
    {a₀ a' u u' : V} {i : ℕ} (hnd : x.Nodup) (hi : i < x.length)
    (ha_birth : IsBirth G A C B x a₀ x[i]) (hbirthOld : IsBirth G A C B x a₀ u)
    (hbirth' : IsBirth G A C B x a' u') (hearlier : Earlier x u' u) :
    ∃ (p : ℕ) (hp : p < x.length), IsBirth G A C B x a' x[p] ∧ p < i := by
  have hbirth'' := hbirth'
  obtain ⟨-, -, p, hp, hpeq, -, -⟩ := hbirth''
  obtain ⟨ep, eq, hep, heq, hepu, hequ, hepq⟩ := hearlier
  have hpep : p = ep := (List.Nodup.getElem_inj_iff hnd).mp (hpeq.trans hepu.symm)
  have hbirthOld' := hbirthOld
  obtain ⟨-, -, q, hq, hqeq, -, -⟩ := hbirthOld'
  have hqi : q = i := birth_index_eq_of_isBirth hnd hq hi (hqeq ▸ hbirthOld) ha_birth
  have heqq : eq = q := (List.Nodup.getElem_inj_iff hnd).mp (hequ.trans hqeq.symm)
  exact ⟨p, hp, hpeq ▸ hbirth', by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- The last vertex of a trajectory tail misses `A`, and every earlier vertex of the tail is
complete to `A`. -/
private theorem trajectory_tail_last_misses_and_prefix_complete
    {G : SimpleGraph V} {A : Set V} {x w : List V} {r wn : V}
    (htraj : IsTrajectoryOfVertex G A x r (r :: w))
    (hanti : IsAntipathFrom G (r :: w) r wn) :
    (∃ a ∈ A, ¬ G.Adj wn a) ∧ (∀ z ∈ w, z ≠ wn → VertexComplete G z A) := by
  obtain ⟨-, _, -, wt, -, hwtraj, hshape⟩ := htraj
  have hwt : wt = w := (List.cons.inj hshape).2.symm
  subst wt
  obtain ⟨⟨hwone, -⟩, ⟨u, huLast, aLast, haLast, hlastmiss⟩, hstep⟩ := hwtraj
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hwnLast : w.getLast? = some wn := by
    have hc := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at hc
    exact hc
  have huwn : u = wn := Option.some.inj (huLast.symm.trans hwnLast)
  refine ⟨⟨aLast, haLast, huwn ▸ hlastmiss⟩, ?_⟩
  intro z hz hzne
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz
  have hklast : k ≠ w.length - 1 := by
    intro heq
    have hlastElem : w[w.length - 1]'(by omega) = wn :=
      getElem_last_of_getLast? hwnLast (by omega)
    subst k
    exact hzne (hkz.symm.trans hlastElem)
  have hkstep : k + 1 < w.length := by omega
  rw [← hkz]
  exact (hstep k hkstep).1

omit [DecidableEq V] [Fintype V] in
/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker,
the staircase is strongly maximal, and the result holds for shorter right-sequences. If `x[i]` is
the first term not adjacent to `a₀`, then the data of `OptimalTrajectoryData` exist. -/
theorem exists_optimalTrajectoryData [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    (h2br : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x)
    (i : ℕ) (hi : i < x.length)
    (hprev : ∀ (j : ℕ) (hj : j < i), G.Adj x[j] a₀)
    (hbad : ¬ G.Adj x[i] a₀)
    (hIH : ∀ y : List V, y.length < x.length → IsRightSequence G A C B y →
      ∀ (a' b' : V) (R' : List V), StronglyMaximalStaircase G A C B a' R' b' →
      ∀ v ∈ y, G.Adj v a') :
    Nonempty (OptimalTrajectoryData G A C B a₀ b₀ R₀ x i) := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hStair, _⟩, _⟩ := hK
  have ⟨⟨hnd, hB⟩, _, _⟩ := hx
  have hP : IsBanister G A C B a₀ R₀ b₀ := hStair.isBanister
  have ha_not_complete : ¬ VertexComplete G a₀ {z : V | z ∈ x} := fun hc =>
    hbad (hc x[i] (List.getElem_mem hi)).symm
  have ha_birth : IsBirth G A C B x a₀ x[i] :=
    ⟨hP.isLeftStar, ha_not_complete, i, hi, rfl,
      fun hadj => hbad hadj.symm, fun k hk => (hprev k hk).symm⟩
  have hvstar := isRightStar_of_first_nonadj_left_end hG hK4 heven h1br h2br hK hx i hi hprev hbad
  have hnotopt := initial_banister_not_optimal hG hK4 heven h1br hK hx
    i hi hprev hbad hvstar
  have hearlierCandidate : ∃ (a' : V) (R' : List V),
      IsBanister G A C B a' R' b₀ ∧
      ¬ VertexComplete G a' {z : V | z ∈ x} ∧
      ∃ u' u : V, IsBirth G A C B x a' u' ∧
        IsBirth G A C B x a₀ u ∧ Earlier x u' u := by
    by_contra hn
    exact hnotopt ⟨hP, ha_not_complete, hn⟩
  obtain ⟨r, R, j, hj, hopt, hbirth, hminimal⟩ :=
    exists_optimalBanister hx ⟨a₀, R₀, hP, ha_not_complete⟩
  have ⟨hoptBan, hoptNC, _⟩ := hopt
  -- The witness to non-optimality of the old banister is born before `x[i]`;
  -- the minimising banister is born no later than that witness.
  obtain ⟨a', R', hban', hanc', u', u, hbirth', hbirthOld, hearlier⟩ := hearlierCandidate
  obtain ⟨p, hp, hbirthP, hpi⟩ :=
    exists_birth_index_lt_of_earlier hnd hi ha_birth hbirthOld hbirth' hearlier
  have hji : j < i := lt_of_le_of_lt (hminimal a' R' p hp hban' hanc' hbirthP) hpi
  have hRone := optimal_banister_length_one hG heven hK hx hopt j hj hbirth
    (by omega) hIH
  obtain ⟨w, q, hq, zidx, hzidx, htraj, hbirthQ, hanti, hwidx⟩ :=
    exists_isTrajectoryOfVertex_of_isLeftStar hStair.stepConnected hx hoptBan.isLeftStar hoptNC
  have hqj : q = j := birth_index_eq_of_isBirth hnd hq hj hbirthQ hbirth
  subst q
  have ha₀W : VertexComplete G a₀ {z : V | z ∈ w} := by
    intro z hz
    obtain ⟨k, hk, hkj, hkz⟩ := hwidx z hz
    rw [← hkz]
    exact (hprev k (lt_of_le_of_lt hkj hji)).symm
  have ⟨hlastA, hbeforeA⟩ := trajectory_tail_last_misses_and_prefix_complete htraj hanti
  have hwB : ∀ z ∈ w, VertexComplete G z B := by
    intro z hz
    obtain ⟨k, hk, -, hkz⟩ := hwidx z hz
    rw [← hkz]
    exact hB x[k] (List.getElem_mem hk)
  have h13 := trajectoryConclusion_of_optimal_banister G hG hK4 heven h1br
    A C B a₀ b₀ R₀ hK x hx b₀ hP.isRightStar r R hopt w htraj
  exact ⟨{
    r := r
    R := R
    birthIndex := j
    birthIndex_lt := hj
    optimal := hopt
    birth_r := hbirth
    R_length_one := hRone
    birth_before_bad := hji
    w := w
    trajectory := htraj
    last := x[zidx]
    trajectory_antipath := hanti
    last_misses_A := hlastA
    before_last_A_complete := hbeforeA
    w_indices := hwidx
    w_B_complete := hwB
    w_odd := h13.1
    a₀_complete_w := ha₀W
  }⟩

end PaperLib.PerfectGraph
