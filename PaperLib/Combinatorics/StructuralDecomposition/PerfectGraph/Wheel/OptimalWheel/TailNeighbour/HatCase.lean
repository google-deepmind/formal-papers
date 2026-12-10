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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.MinimalSegment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No hat on the least hole

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. Let
`uₖ` be the first of `u₁, …, uₙ₋₁` adjacent to `x_{t+1}`, and let `H` be the hole
`z-y-u₁-⋯-uₖ-x_{t+1}-z`. A hat in `X_t` for `H` at the edge `zy` gives a set that catches the
triangle on `z`, `y` and the hat, which is impossible.

## Main results

* `false_of_hat_on_least_hole`: no hat

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The three vertices of a triangle are pairwise distinct. -/
private theorem triangle_ne
    {V : Type*} {G : SimpleGraph V} {b₁ b₂ b₃ : V}
    (h : IsTriangle G ({b₁, b₂, b₃} : Set V)) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ := by
  have hpair : ∀ a b : V, ({a, b} : Set V).ncard ≤ 2 := by
    intro a b
    have hle := Set.ncard_insert_le a ({b} : Set V)
    simpa using hle
  have hcard := h.1
  refine ⟨?_, ?_, ?_⟩ <;> intro he
  · have hs : ({b₁, b₂, b₃} : Set V) = ({b₂, b₃} : Set V) := by
      ext v
      simp [he]
    rw [hs] at hcard
    exact (by have := hpair b₂ b₃; omega)
  · have hs : ({b₁, b₂, b₃} : Set V) = ({b₂, b₃} : Set V) := by
      ext v
      simp [he]
    rw [hs] at hcard
    exact (by have := hpair b₂ b₃; omega)
  · have hs : ({b₁, b₂, b₃} : Set V) = ({b₁, b₃} : Set V) := by
      ext v
      simp [he]
    rw [hs] at hcard
    exact (by have := hpair b₁ b₃; omega)

/-- Two distinct vertices of a triangle have adjacent partners in any reflection. -/
private theorem reflection_pair
    {V : Type*} {G : SimpleGraph V} {a₁ a₂ a₃ b₁ b₂ b₃ u v : V}
    (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃)
    (hu : u ∈ ({a₁, a₂, a₃} : Set V))
    (hv : v ∈ ({a₁, a₂, a₃} : Set V)) (huv : u ≠ v) :
    ∃ bu ∈ ({b₁, b₂, b₃} : Set V), ∃ bv ∈ ({b₁, b₂, b₃} : Set V),
      G.Adj u bu ∧ G.Adj v bv ∧ G.Adj bu bv := by
  obtain ⟨hA, hB, hdisj, hiff⟩ := h
  obtain ⟨hb12, hb13, hb23⟩ := triangle_ne hB
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact ⟨b₁, by simp, b₂, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hb12⟩
  · exact ⟨b₁, by simp, b₃, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hb13⟩
  · exact ⟨b₂, by simp, b₁, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      hB.2 _ (by simp) _ (by simp) hb12.symm⟩
  · exact absurd rfl huv
  · exact ⟨b₂, by simp, b₃, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hb23⟩
  · exact ⟨b₃, by simp, b₁, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      hB.2 _ (by simp) _ (by simp) hb13.symm⟩
  · exact ⟨b₃, by simp, b₂, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hb23.symm⟩
  · exact absurd rfl huv

/-- A vertex anticomplete to a connected set of size at least two does not belong to it. -/
private theorem notMem_of_connected_anticomplete_pair {V : Type*} {G : SimpleGraph V}
    {A : Set V} {a b v : V} (hAconn : ConnectedSet G A) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hvanti : VertexAnticomplete G v A) : v ∉ A := by
  intro hvA
  obtain ⟨c, hc, hcv⟩ : ∃ c ∈ A, c ≠ v := by
    by_cases hva : v = a
    · exact ⟨b, hb, by simpa [hva] using hab.symm⟩
    · exact ⟨a, ha, fun hav => hva hav.symm⟩
  obtain ⟨L, hL, hLmem⟩ := exists_isPathFrom_of_connected hAconn hvA hc
  have hLtwo : 2 ≤ L.length := by
    have hLpos := path_length_pos hL.1
    by_contra hlt
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (by omega : L.length = 1)
    exact hcv ((by simpa using hL.2.2 : d = c).symm.trans (by simpa using hL.2.1))
  have hedge := path_adj_succ hL.1 (i := 0) (by omega)
  rw [getElem_zero_of_head? hL.2.1 (by omega)] at hedge
  exact hvanti _ (hLmem _ (List.getElem_mem (show 1 < L.length by omega))) hedge

/-- Every vertex of `(A ∪ {v | v ∈ u}) ∪ {q}` has at most one neighbour in `{z, y, h}`. -/
private theorem hat_catching_set_le_one_nbr {V : Type*} [Finite V] {G : SimpleGraph V}
    {A : Set V} {z y h q u₁ : V} {u : List V}
    (hzA : VertexAnticomplete G z A) (hzu : VertexAnticomplete G z {v : V | v ∈ u})
    (hcon : VertexAnticomplete G y (A ∪ {q}))
    (hyu : ∀ v ∈ u, G.Adj y v ↔ u.head? = some v) (hu₁head : u.head? = some u₁)
    (hhu₁ : ¬ G.Adj h u₁) (hhq : ¬ G.Adj h q) :
    ∀ f ∈ (A ∪ {v : V | v ∈ u}) ∪ {q}, (G.neighborSet f ∩ ({z, y, h} : Set V)).ncard ≤ 1 := by
  have := Fintype.ofFinite V
  classical
  have bound : ∀ (f w : V), (G.neighborSet f ∩ ({z, y, h} : Set V)) ⊆ ({w} : Set V) →
      (G.neighborSet f ∩ ({z, y, h} : Set V)).ncard ≤ 1 := fun _ w hsub => by
    simpa using Set.ncard_le_ncard hsub (Set.finite_singleton w)
  intro f hf
  rcases hf with (hfA | hfU) | hfq
  · refine bound f h ?_
    rintro v ⟨hfv, hvK⟩
    have hfv' : G.Adj f v := by simpa only [SimpleGraph.mem_neighborSet] using hfv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvK
    rcases hvK with rfl | rfl | rfl
    · exact (hzA f hfA hfv'.symm).elim
    · exact (hcon f (Or.inl hfA) hfv'.symm).elim
    · rfl
  · refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
    rintro v ⟨hfv, hvK⟩ w ⟨hfw, hwK⟩
    have hfv' : G.Adj f v := by simpa only [SimpleGraph.mem_neighborSet] using hfv
    have hfw' : G.Adj f w := by simpa only [SimpleGraph.mem_neighborSet] using hfw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvK hwK
    rcases hvK with rfl | rfl | rfl <;> rcases hwK with rfl | rfl | rfl
    · rfl
    · exact (hzu f hfU hfv'.symm).elim
    · exact (hzu f hfU hfv'.symm).elim
    · exact (hzu f hfU hfw'.symm).elim
    · rfl
    · have hfu₁ : f = u₁ :=
        (Option.some.inj (hu₁head.symm.trans ((hyu f hfU).mp hfv'.symm))).symm
      exact (hhu₁ (hfu₁ ▸ hfw').symm).elim
    · exact (hzu f hfU hfw'.symm).elim
    · have hfu₁ : f = u₁ :=
        (Option.some.inj (hu₁head.symm.trans ((hyu f hfU).mp hfw'.symm))).symm
      exact (hhu₁ (hfu₁ ▸ hfv').symm).elim
    · rfl
  · refine bound f z ?_
    rw [Set.mem_singleton_iff.mp hfq]
    rintro v ⟨hqv, hvK⟩
    have hqv' : G.Adj q v := by simpa only [SimpleGraph.mem_neighborSet] using hqv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvK
    rcases hvK with rfl | rfl | rfl
    · rfl
    · exact (hcon q (Or.inr rfl) hqv'.symm).elim
    · exact (hhq hqv'.symm).elim

/-- The set `(A ∪ {v | v ∈ u}) ∪ {q}` is connected and catches the triangle `{z, y, h}`. -/
private theorem hat_catching_set_catches {V : Type*} {G : SimpleGraph V}
    {A : Set V} {z y h q u₁ a b : V} {x : ℕ → V} {t : ℕ} {u : List V}
    (hAconn : ConnectedSet G A) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hzA : VertexAnticomplete G z A) (hzu : VertexAnticomplete G z {v : V | v ∈ u})
    (hcon : VertexAnticomplete G y (A ∪ {q})) (hxNbr : ∀ j ≤ t + 1, ∃ c ∈ A, G.Adj (x j) c)
    (hpath : IsPathList G (z :: y :: u)) (hyu : ∀ v ∈ u, G.Adj y v ↔ u.head? = some v)
    (hu₁u : u₁ ∈ u) (hu₁head : u.head? = some u₁) (hunonnil : u ≠ [])
    (hulastA : ∃ c ∈ A, G.Adj (u.getLast hunonnil) c)
    (hhX : h ∈ wheelSystemX x t) (hzy : G.Adj z y) (hhz : G.Adj h z) (hhy : G.Adj h y)
    (hzq : G.Adj z q) (hqeq : q = x (t + 1)) (hqneY : q ≠ y) (hqneH : q ≠ h) :
    IsTriangle G ({z, y, h} : Set V) ∧
      Catches G ((A ∪ {v : V | v ∈ u}) ∪ {q}) ({z, y, h} : Set V) := by
  have huPos : 0 < u.length := List.length_pos_of_ne_nil hunonnil
  have huPath : IsPathList G u := by
    have hp := isPathList_drop hpath (k := 2) (by simp only [List.length_cons]; omega)
    simpa using hp
  have hUconn : ConnectedSet G {v : V | v ∈ u} := connectedSet_of_isPathList huPath
  have hAUconn : ConnectedSet G (A ∪ {v : V | v ∈ u}) := by
    obtain ⟨c, hcA, hunc⟩ := hulastA
    refine connectedSet_union hAconn hUconn (Or.inr ⟨c, hcA, u.getLast hunonnil, ?_, hunc.symm⟩)
    exact mem_of_getLast?_eq_some (List.getLast?_eq_some_getLast hunonnil)
  have hFconn : ConnectedSet G ((A ∪ {v : V | v ∈ u}) ∪ {q}) := by
    obtain ⟨c, hcA, hqc⟩ := hxNbr (t + 1) le_rfl
    exact connectedSet_union_singleton hAUconn ⟨c, Or.inl hcA, hqeq.symm ▸ hqc⟩
  have hzNotF : z ∉ (A ∪ {v : V | v ∈ u}) ∪ {q} := by
    have hzA' := notMem_of_connected_anticomplete_pair hAconn ha hb hab hzA
    have hzU' : z ∉ u := fun hzU => (List.nodup_cons.mp (path_nodup hpath)).1
      (List.mem_cons_of_mem y hzU)
    simp [hzA', hzU', hzq.ne]
  have hyNotF : y ∉ (A ∪ {v : V | v ∈ u}) ∪ {q} := by
    have hyA' := notMem_of_connected_anticomplete_pair hAconn ha hb hab
      (fun v hv => hcon v (Or.inl hv))
    have hyU' : y ∉ u := (List.nodup_cons.mp (List.nodup_cons.mp (path_nodup hpath)).2).1
    simp [hyA', hyU', hqneY.symm]
  have hhNotF : h ∉ (A ∪ {v : V | v ∈ u}) ∪ {q} := by
    have hhA' : h ∉ A := fun hhA => hzA h hhA hhz.symm
    have hhU' : h ∉ u := fun hhU => hzu h hhU hhz.symm
    simp [hhA', hhU', hqneH.symm]
  have hKtri : IsTriangle G ({z, y, h} : Set V) := by
    refine ⟨Set.ncard_eq_three.mpr ⟨z, y, h, hzy.ne, hhz.ne.symm, hhy.ne.symm, rfl⟩, ?_⟩
    intro v hv w hw hvw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact (hvw rfl).elim
    · exact hzy
    · exact hhz.symm
    · exact hzy.symm
    · exact (hvw rfl).elim
    · exact hhy.symm
    · exact hhz
    · exact hhy
    · exact (hvw rfl).elim
  refine ⟨hKtri, hKtri, hFconn, Set.disjoint_left.mpr ?_, ?_⟩
  · intro v hvF hvK
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvK
    rcases hvK with rfl | rfl | rfl
    · exact hzNotF hvF
    · exact hyNotF hvF
    · exact hhNotF hvF
  · intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨q, Or.inr rfl, hzq⟩
    · exact ⟨u₁, Or.inl (Or.inr hu₁u), (hyu u₁ hu₁u).mpr hu₁head⟩
    · obtain ⟨j, hj, hhj⟩ := hhX
      obtain ⟨c, hcA, hjc⟩ := hxNbr j (by omega)
      exact ⟨c, Or.inl (Or.inl hcA), by simpa [hhj] using hjc⟩

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. Let
`uₖ` be the first of `u₁, …, uₙ₋₁` adjacent to `x_{t+1}`, and suppose `H = z-y-u₁-⋯-uₖ-x_{t+1}-z` is
a hole of length at least six off `X_t` whose only `X_t`-complete vertices are `z` and `y`. Then no
vertex of `X_t` is a hat for `H` at `zy`. -/
theorem false_of_hat_on_least_hole
    {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InF8 G)
    {C T R u : List V} {Y A₀ : Set V} {z y : V} {x : ℕ → V} {t : ℕ}
    (hT : IsTail G C Y z (x 0) (x 1) T)
    (hTshape : T = z :: y :: R)
    (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    (hu : IsMinimalTailSegment G z A₀ x t Y T y u)
    {k : ℕ} (hk : k < u.dropLast.length)
    (hleast : ∀ (j : ℕ) (hj : j < k),
      ¬ G.Adj (x (t + 1)) (u.dropLast[j]'(lt_trans hj hk)))
    (hH :
      let H := [z, y] ++ u.take (k + 1) ++ [x (t + 1)]
      IsHoleList G H ∧
      6 ≤ holeLength H ∧
      (∀ w ∈ H, w ∉ wheelSystemX x t) ∧
      (∀ w ∈ H, VertexComplete G w (wheelSystemX x t) ↔ w = z ∨ w = y)) :
    let H := [z, y] ++ u.take (k + 1) ++
        [x (t + 1)]
    ∀ h ∈ wheelSystemX x t, IsHatForHole G H z y h → False := by
  have := Fintype.ofFinite V
  classical
  dsimp only
  intro h hhX hhat
  obtain ⟨-, h6, -, -⟩ := hH
  obtain ⟨-, -, -, hzy, hhz, hhy, hhonly⟩ := hhat
  have ⟨_, huNonnil, huLast, _, _⟩ := hu
  let q := x (t + 1)
  let A := wheelSystemA G z A₀ x t
  let U : Set V := {v : V | v ∈ u}
  let H := [z, y] ++ u.take (k + 1) ++ [q]
  let F := (A ∪ U) ∪ {q}
  let K : Set V := {z, y, h}
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, -, hA₀sub, -, hAconn, hzA, -, hxNbr, -, -, -, -, hqX, hqYy, -, hzXq,
      -, -, -, -, hpath, hzu, hyu, a, ha, b, hb, hab, -⟩ := hcons
  have hdl : u.dropLast.length = u.length - 1 := List.length_dropLast
  have htakeLen : (u.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  have hHlen : H.length = k + 4 := by
    simp only [H, q, List.length_append, List.length_cons, List.length_nil, htakeLen]; omega
  have hk2 : 2 ≤ k := by rw [holeLength] at h6; change 6 ≤ H.length at h6; omega
  have huPos : 0 < u.length := by omega
  have hdropPos : 0 < u.dropLast.length := by omega
  let u₁ := u[0]'huPos
  have hu₁u : u₁ ∈ u := List.getElem_mem huPos
  have hu₁head : u.head? = some u₁ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem huPos]
  have htakePos : 0 < (u.take (k + 1)).length := by rw [htakeLen]; omega
  have hu₁take : u₁ ∈ u.take (k + 1) := by
    have he : (u.take (k + 1))[0]'htakePos = u₁ := by simp [u₁]
    exact he ▸ List.getElem_mem htakePos
  have hzq : G.Adj z q := hzXq q (Or.inr rfl)
  have hqneY : q ≠ y := fun he => hqYy (by simp [q, he])
  have hu₁neZ : u₁ ≠ z := fun he =>
    (List.nodup_cons.mp (path_nodup hpath)).1 (List.mem_cons_of_mem y (he ▸ hu₁u))
  have hu₁neY : u₁ ≠ y := fun he =>
    (List.nodup_cons.mp (List.nodup_cons.mp (path_nodup hpath)).2).1 (he ▸ hu₁u)
  have hhu₁ : ¬ G.Adj h u₁ := hhonly u₁ (by simp [hu₁take]) hu₁neZ hu₁neY
  have hhq : ¬ G.Adj h q := hhonly q (by simp [q]) hzq.ne.symm hqneY
  have hqneH : q ≠ h := fun he => hqX (by simpa [q, he] using hhX)
  have hqU₁ : ¬ G.Adj q u₁ := by
    have h0 := hleast 0 (by omega)
    have he : (u.dropLast)[0]'hdropPos = u₁ := by simp [u₁]
    simpa [q, he] using h0
  have hunopt : u.getLast huNonnil ∈ u.getLast? := by
    simp [List.getLast?_eq_some_getLast huNonnil]
  obtain ⟨hKtri, hcatch⟩ := hat_catching_set_catches hAconn (hA₀sub ha) (hA₀sub hb)
    hab hzA hzu hcon hxNbr hpath hyu hu₁u hu₁head huNonnil (huLast _ hunopt).1 hhX hzy hhz hhy
    hzq rfl hqneY hqneH
  have hncard := hat_catching_set_le_one_nbr hzA hzu hcon hyu hu₁head hhu₁ hhq
  rcases reflection_or_two_neighbours_of_catches G hG.1 K hKtri F hcatch with href | htwo
  · obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hKeq, hbF, href⟩ := href
    obtain ⟨bz, hbz, by', hby, hzbz, hyby, hbzby⟩ :=
      reflection_pair href (by rw [← hKeq]; simp [K]) (by rw [← hKeq]; simp [K]) hzy.ne
    have hbzq : bz = q := by
      rcases hbF hbz with (hfA | hfU) | hfq
      · exact (hzA bz hfA hzbz).elim
      · exact (hzu bz hfU hzbz).elim
      · exact Set.mem_singleton_iff.mp hfq
    have hbyu : by' = u₁ := by
      rcases hbF hby with (hfA | hfU) | hfq
      · exact (hcon by' (Or.inl hfA) hyby).elim
      · exact (Option.some.inj (hu₁head.symm.trans ((hyu by' hfU).mp hyby))).symm
      · exact (hcon q (Or.inr rfl) (Set.mem_singleton_iff.mp hfq ▸ hyby)).elim
    exact hqU₁ (by simpa [hbzq, hbyu] using hbzby)
  · obtain ⟨f, hfF, hf2⟩ := htwo
    have hf1 : (G.neighborSet f ∩ K).ncard ≤ 1 := hncard f hfF
    omega

end PaperLib.PerfectGraph
