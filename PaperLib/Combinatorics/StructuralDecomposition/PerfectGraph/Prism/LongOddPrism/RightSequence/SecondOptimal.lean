/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.OptimalTrajectoryData
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalBanister
import Mathlib.Tactic.TypeStar

/-!
# A second optimal banister

If the single trajectory vertex is a right star, it has an optimal banister whose left end is born
strictly before `r`.

## Main results

* `exists_second_optimal`: the second optimal banister exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- A right-star which is the sole term of the first trajectory has an
optimal banister whose left end is born strictly before the first left end. -/
theorem exists_second_optimal [Finite V]
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i : ℕ}
    (hx : IsRightSequence G A C B x)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hlast : IsRightStar G A C B d.last)
    (hwone : d.w.length = 1) :
    ∃ (r' : V) (R' : List V) (j : ℕ) (hj : j < x.length),
      BOptimalBanister G A C B x r' R' d.last ∧
      IsBirth G A C B x r' x[j] ∧ j < d.birthIndex := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hnd, -⟩, -, hantiBan⟩ := id hx
  have hwne : d.w ≠ [] := by rw [List.ne_nil_iff_length_pos, hwone]; omega
  have hlastMem : d.last ∈ d.w := by
    have hc := d.trajectory_antipath.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at hc
    exact mem_of_getLast?_eq_some hc
  obtain ⟨k, hk, hkBirth, hkLast⟩ := d.w_indices d.last hlastMem
  have hantiA : VertexAnticomplete G x[k] A := by
    intro z hz
    rw [hkLast]
    exact hlast.anticomplete z (Or.inl hz)
  obtain ⟨a, P, hP, y, hy, hay⟩ := hantiBan k hk hantiA
  have haNot : ¬ VertexComplete G a {z : V | z ∈ x} := fun hac =>
    hay (hac y (List.mem_of_mem_take hy))
  obtain ⟨a', P', j, hj, hopt, hbirth, hminimal⟩ :=
    exists_optimalBanister hx ⟨a, P, hP, haNot⟩
  obtain ⟨ℓ, hℓ, hℓy⟩ := List.mem_iff_getElem.mp hy
  have hℓk : ℓ < k := by
    have := hℓ
    rw [List.length_take] at this
    omega
  have hℓx : ℓ < x.length := by omega
  have hℓval : x[ℓ] = y := List.getElem_take.symm.trans hℓy
  have hnonℓ : ¬ G.Adj a x[ℓ] := hℓval.symm ▸ hay
  obtain ⟨p, hp, hpBirth⟩ := exists_isBirth hP.isLeftStar haNot
  obtain ⟨-, -, p', hp', hpval, -, hpBefore⟩ := id hpBirth
  have hpp : p' = p := (List.Nodup.getElem_inj_iff hnd (hi := hp') (hj := hp)).mp hpval
  subst p'
  have hpℓ : p ≤ ℓ := by
    by_contra hn
    exact hnonℓ (hpBefore ℓ (by omega))
  have hjp : j ≤ p := hminimal a P p hp hP haNot hpBirth
  exact ⟨a', P', j, hj, hkLast ▸ hopt, hbirth, by omega⟩

end PaperLib.PerfectGraph
