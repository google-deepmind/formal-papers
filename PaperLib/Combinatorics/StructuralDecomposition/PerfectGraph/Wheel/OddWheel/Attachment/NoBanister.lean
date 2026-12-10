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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.TwoCompleteEdges.CrossingPath
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No clean path between two tracks

Two anticomplete tracks of a hole, each containing exactly one `Y`-complete edge, cannot have their
ends joined by a path with no `Y`-complete vertex and no other edges to the tracks. The cycle
through both tracks would contradict the theorem on holes with one complete edge.

## Main results

* `no_banister`: no such path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-- A one-vertex list is a path from that vertex to itself. -/
private theorem singleton_path (G : SimpleGraph V) (x : V) : IsPathFrom G [x] x x :=
  ⟨isPathList_singleton G x, rfl, rfl⟩

/-- Two adjacent vertices of an induced path occupy consecutive positions. -/
private theorem adjacent_pair_positions {G : SimpleGraph V} {Q : List V} {c d : V}
    (hQ : IsPathList G Q) (hc : c ∈ Q) (hd : d ∈ Q) (hcd : G.Adj c d) :
    ∃ (t : ℕ) (ht : t + 1 < Q.length),
      ((Q[t]'(by omega) = c ∧ Q[t + 1]'ht = d) ∨
        (Q[t]'(by omega) = d ∧ Q[t + 1]'ht = c)) := by
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hc
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hd
  have hij := (path_adj_iff hQ hi hj).mp (by simpa [hie, hje] using hcd)
  rcases hij with hij | hij
  · refine ⟨i, by omega, Or.inl ⟨hie, ?_⟩⟩
    simpa [hij] using hje
  · refine ⟨j, by omega, Or.inr ⟨hje, ?_⟩⟩
    simpa [hij] using hie

/-- Bundled hypotheses for the no-banister contradiction. -/
private structure BanisterCtx (G : SimpleGraph V) (Y : Set V) (S Q R : List V)
    (f₁ fk q₁ q₂ r₁ r₂ c d e g : V) : Prop where
  hG : InF6 G
  hYanti : AnticonnectedSet G Y
  hS : IsPathFrom G S f₁ fk
  hS2 : 2 ≤ S.length
  hQ : IsPathFrom G Q q₁ q₂
  hQ2 : 2 ≤ Q.length
  hR : IsPathFrom G R r₁ r₂
  hR2 : 2 ≤ R.length
  hSQdisj : ∀ x ∈ S, x ∉ Q
  hSRdisj : ∀ x ∈ S, x ∉ R
  hQRdisj : ∀ x ∈ Q, x ∉ R
  hSQ : ∀ x ∈ S, ∀ y ∈ Q, (G.Adj x y ↔ (x = f₁ ∧ y = q₁) ∨ (x = fk ∧ y = q₂))
  hSR : ∀ x ∈ S, ∀ y ∈ R, (G.Adj x y ↔ (x = f₁ ∧ y = r₁) ∨ (x = fk ∧ y = r₂))
  hQR : ∀ x ∈ Q, ∀ y ∈ R, ¬ G.Adj x y
  hSY : ∀ x ∈ S, x ∉ Y
  hQY : ∀ x ∈ Q, x ∉ Y
  hRY : ∀ x ∈ R, x ∉ Y
  hSnc : ∀ x ∈ S, ¬ VertexComplete G x Y
  hQc : {x : V | x ∈ Q ∧ VertexComplete G x Y} = {c, d}
  hcdadj : G.Adj c d
  hRc : {x : V | x ∈ R ∧ VertexComplete G x Y} = {e, g}
  hegadj : G.Adj e g

section BanisterHelpers

variable {G : SimpleGraph V} {Y : Set V} {S Q R : List V} {f₁ fk q₁ q₂ r₁ r₂ c d e g : V}

/-- The two ends of `S` are distinct. -/
private theorem BanisterCtx.hfne (ctx : BanisterCtx G Y S Q R f₁ fk q₁ q₂ r₁ r₂ c d e g) :
    f₁ ≠ fk := by
  have hS2 := ctx.hS2
  intro he
  have h0 : S[0]'(by omega) = f₁ := getElem_zero_of_head? ctx.hS.2.1 (by omega)
  have hl : S[S.length - 1]'(by omega) = fk := getElem_last_of_getLast? ctx.hS.2.2 (by omega)
  have hi := (List.Nodup.getElem_inj_iff (path_nodup ctx.hS.1)).mp (h0.trans (he.trans hl.symm))
  omega

/-- The first half `[f₁] ++ Q` of the combined cycle is an induced path from `f₁` to `q₂`. -/
private theorem BanisterCtx.sideA_path (ctx : BanisterCtx G Y S Q R f₁ fk q₁ q₂ r₁ r₂ c d e g) :
    IsPathFrom G ([f₁] ++ Q) f₁ q₂ := by
  have hf₁S := (isPathFrom_ends_mem ctx.hS).1
  refine glue_path (singleton_path G f₁) ctx.hQ ?_ ?_
  · intro x hx hxQ
    rw [List.mem_singleton] at hx
    exact ctx.hSQdisj f₁ hf₁S (hx ▸ hxQ)
  · intro x hx y hy
    rw [List.mem_singleton] at hx; subst x
    rw [ctx.hSQ f₁ hf₁S y hy]
    constructor
    · rintro (⟨-, rfl⟩ | ⟨he, -⟩)
      · exact ⟨rfl, rfl⟩
      · exact absurd he ctx.hfne
    · rintro ⟨-, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩

/-- The second half `[fk] ++ R.reverse` of the combined cycle is an induced path from `fk` to
`r₁`. -/
private theorem BanisterCtx.sideB_path (ctx : BanisterCtx G Y S Q R f₁ fk q₁ q₂ r₁ r₂ c d e g) :
    IsPathFrom G ([fk] ++ R.reverse) fk r₁ := by
  have hfkS := (isPathFrom_ends_mem ctx.hS).2
  refine glue_path (singleton_path G fk) (isPathFrom_reverse ctx.hR) ?_ ?_
  · intro x hx hxR
    rw [List.mem_singleton] at hx
    exact ctx.hSRdisj fk hfkS (hx ▸ List.mem_reverse.mp hxR)
  · intro x hx y hy
    rw [List.mem_singleton] at hx; subst x
    rw [List.mem_reverse] at hy
    rw [ctx.hSR fk hfkS y hy]
    constructor
    · rintro (⟨he, -⟩ | ⟨-, rfl⟩)
      · exact absurd he ctx.hfne.symm
      · exact ⟨rfl, rfl⟩
    · rintro ⟨-, rfl⟩
      exact Or.inr ⟨rfl, rfl⟩

/-- The two halves `[f₁] ++ Q` and `[fk] ++ R.reverse` are disjoint. -/
private theorem BanisterCtx.sides_disjoint
    (ctx : BanisterCtx G Y S Q R f₁ fk q₁ q₂ r₁ r₂ c d e g) :
    ∀ x ∈ [f₁] ++ Q, x ∉ [fk] ++ R.reverse := by
  have hf₁S := (isPathFrom_ends_mem ctx.hS).1
  have hfkS := (isPathFrom_ends_mem ctx.hS).2
  intro x hxA hxB
  rcases List.mem_append.mp hxA with hx | hxQ
  · have hxf := List.mem_singleton.mp hx; subst x
    rcases List.mem_append.mp hxB with hx | hxR
    · exact ctx.hfne (List.mem_singleton.mp hx)
    · exact ctx.hSRdisj f₁ hf₁S (List.mem_reverse.mp hxR)
  · rcases List.mem_append.mp hxB with hx | hxR
    · exact ctx.hSQdisj fk hfkS (List.mem_singleton.mp hx ▸ hxQ)
    · exact ctx.hQRdisj x hxQ (List.mem_reverse.mp hxR)

/-- Any edge between the two halves `[f₁] ++ Q` and `[fk] ++ R.reverse` joins `q₂` to `fk`, `f₁`
to `r₁`, or `f₁` to `fk`. -/
private theorem BanisterCtx.sides_cross_adj
    (ctx : BanisterCtx G Y S Q R f₁ fk q₁ q₂ r₁ r₂ c d e g) :
    ∀ x ∈ [f₁] ++ Q, ∀ y ∈ [fk] ++ R.reverse, G.Adj x y →
      (x = q₂ ∧ y = fk) ∨ (x = f₁ ∧ y = r₁) ∨ (x = f₁ ∧ y = fk) := by
  have hf₁S := (isPathFrom_ends_mem ctx.hS).1
  have hfkS := (isPathFrom_ends_mem ctx.hS).2
  intro x hxA y hyB hxy
  rcases List.mem_append.mp hxA with hx | hxQ
  · have hxf := List.mem_singleton.mp hx; subst x
    rcases List.mem_append.mp hyB with hy | hyR
    · exact Or.inr (Or.inr ⟨rfl, List.mem_singleton.mp hy⟩)
    · rw [List.mem_reverse] at hyR
      rcases (ctx.hSR f₁ hf₁S y hyR).mp hxy with ⟨-, hyr⟩ | ⟨he, -⟩
      · exact Or.inr (Or.inl ⟨rfl, hyr⟩)
      · exact absurd he ctx.hfne
  · rcases List.mem_append.mp hyB with hy | hyR
    · have hyf := List.mem_singleton.mp hy; subst y
      rcases (ctx.hSQ fk hfkS x hxQ).mp hxy.symm with ⟨he, -⟩ | ⟨-, hxq⟩
      · exact absurd he ctx.hfne.symm
      · exact Or.inl ⟨hxq, rfl⟩
    · exact absurd hxy (ctx.hQR x hxQ y (List.mem_reverse.mp hyR))

/-- Cyclically consecutive vertices of `([f₁] ++ Q) ++ ([fk] ++ R.reverse)` are adjacent. -/
private theorem BanisterCtx.cycle_adj_of_consecutive
    (ctx : BanisterCtx G Y S Q R f₁ fk q₁ q₂ r₁ r₂ c d e g)
    (i j : ℕ) (hi : i < (([f₁] ++ Q) ++ ([fk] ++ R.reverse)).length)
    (hj : j < (([f₁] ++ Q) ++ ([fk] ++ R.reverse)).length)
    (hij : j = (i + 1) % (([f₁] ++ Q) ++ ([fk] ++ R.reverse)).length ∨
      i = (j + 1) % (([f₁] ++ Q) ++ ([fk] ++ R.reverse)).length) :
    G.Adj ((([f₁] ++ Q) ++ ([fk] ++ R.reverse))[i]'hi)
      ((([f₁] ++ Q) ++ ([fk] ++ R.reverse))[j]'hj) := by
  set A := [f₁] ++ Q; set B := [fk] ++ R.reverse; set D := A ++ B
  have hA := ctx.sideA_path; have hB := ctx.sideB_path
  have hQ2 := ctx.hQ2; have hR2 := ctx.hR2
  have hAlen : A.length = Q.length + 1 := by simp [A]
  have hBlen : B.length = R.length + 1 := by simp [B]
  have hA2 : 3 ≤ A.length := by omega
  have hB2 : 3 ≤ B.length := by omega
  have hApos : 0 < ([f₁] ++ Q).length := by simp
  have hBpos : 0 < ([fk] ++ R.reverse).length := by simp
  have hABstep : ∀ (i j : ℕ) (hi : i < D.length) (hj : j < D.length),
      i < A.length → A.length ≤ j →
      (j = (i + 1) % D.length ∨ i = (j + 1) % D.length) → G.Adj D[i] D[j] := by
    intro i j hi hj hiA hjA hij
    have hiL : i < A.length + B.length := by simpa [D] using hi
    have hjL : j < A.length + B.length := by simpa [D] using hj
    have hjB : j - A.length < B.length := by omega
    have hcases : (i = A.length - 1 ∧ j = A.length) ∨ (i = 0 ∧ j = A.length + B.length - 1) := by
      simp only [D, List.length_append] at hij
      rw [succ_mod_eq hiL, succ_mod_eq hjL] at hij
      split_ifs at hij <;> omega
    have hDi : D[i]'hi = A[i]'hiA := by simp only [D]; exact List.getElem_append_left hiA
    have hDj : D[j]'hj = B[j - A.length]'hjB := by
      simp only [D]; exact List.getElem_append_right hjA
    rw [hDi, hDj]
    rcases hcases with ⟨hiLast, hjFirst⟩ | ⟨hiFirst, hjLast⟩
    · have hAi : A[i]'hiA = q₂ := by simpa [A, hiLast] using getElem_last_of_getLast? hA.2.2 hApos
      have hBj : B[j - A.length]'hjB = fk := by
        simp [B, hjFirst]
      rw [hAi, hBj]
      exact ((ctx.hSQ fk (isPathFrom_ends_mem ctx.hS).2 q₂ (isPathFrom_ends_mem ctx.hQ).2).mpr
        (Or.inr ⟨rfl, rfl⟩)).symm
    · have hAi : A[i]'hiA = f₁ := by simp [A, hiFirst]
      have hBj : B[j - A.length]'hjB = r₁ := by
        have he : j - A.length = B.length - 1 := by omega
        simpa [B, he] using getElem_last_of_getLast? hB.2.2 hBpos
      rw [hAi, hBj]
      exact (ctx.hSR f₁ (isPathFrom_ends_mem ctx.hS).1 r₁ (isPathFrom_ends_mem ctx.hR).1).mpr
        (Or.inl ⟨rfl, rfl⟩)
  have hiL : i < A.length + B.length := by simpa [D] using hi
  have hjL : j < A.length + B.length := by simpa [D] using hj
  rcases lt_or_ge i A.length with hiA | hiA <;> rcases lt_or_ge j A.length with hjA | hjA
  · have hDi : D[i]'hi = A[i]'hiA := by simp only [D]; exact List.getElem_append_left hiA
    have hDj : D[j]'hj = A[j]'hjA := by simp only [D]; exact List.getElem_append_left hjA
    rw [hDi, hDj, path_adj_iff hA.1 hiA hjA]
    simp only [D, List.length_append] at hij
    rw [succ_mod_eq hiL, succ_mod_eq hjL] at hij
    split_ifs at hij <;> omega
  · exact hABstep i j hi hj hiA hjA hij
  · exact (hABstep j i hj hi hjA hiA hij.symm).symm
  · have hiB : i - A.length < B.length := by omega
    have hjB : j - A.length < B.length := by omega
    have hDi : D[i]'hi = B[i - A.length]'hiB := by
      simp only [D]; exact List.getElem_append_right hiA
    have hDj : D[j]'hj = B[j - A.length]'hjB := by
      simp only [D]; exact List.getElem_append_right hjA
    rw [hDi, hDj, path_adj_iff hB.1 hiB hjB]
    simp only [D, List.length_append] at hij
    rw [succ_mod_eq hiL, succ_mod_eq hjL] at hij
    split_ifs at hij <;> omega

/-- Any edge between two positions of `([f₁] ++ Q) ++ ([fk] ++ R.reverse)` is either a cycle
edge or the chord between `0` and `([f₁] ++ Q).length`. -/
private theorem BanisterCtx.cycle_adj_implies_consecutive_or_chord
    (ctx : BanisterCtx G Y S Q R f₁ fk q₁ q₂ r₁ r₂ c d e g)
    (i j : ℕ) (hi : i < (([f₁] ++ Q) ++ ([fk] ++ R.reverse)).length)
    (hj : j < (([f₁] ++ Q) ++ ([fk] ++ R.reverse)).length)
    (hadj : G.Adj ((([f₁] ++ Q) ++ ([fk] ++ R.reverse))[i]'hi)
      ((([f₁] ++ Q) ++ ([fk] ++ R.reverse))[j]'hj)) :
    (j = (i + 1) % (([f₁] ++ Q) ++ ([fk] ++ R.reverse)).length ∨
      i = (j + 1) % (([f₁] ++ Q) ++ ([fk] ++ R.reverse)).length) ∨
      ((i = 0 ∧ j = ([f₁] ++ Q).length) ∨ (j = 0 ∧ i = ([f₁] ++ Q).length)) := by
  set A := [f₁] ++ Q; set B := [fk] ++ R.reverse; set D := A ++ B
  have hA := ctx.sideA_path; have hB := ctx.sideB_path
  have hQ2 := ctx.hQ2; have hR2 := ctx.hR2
  have hAlen : A.length = Q.length + 1 := by simp [A]
  have hBlen : B.length = R.length + 1 := by simp [B]
  have hA2 : 3 ≤ A.length := by omega
  have hB2 : 3 ≤ B.length := by omega
  have hApos : 0 < ([f₁] ++ Q).length := by simp
  have hBpos : 0 < ([fk] ++ R.reverse).length := by simp
  have hABstep : ∀ (i j : ℕ) (hi : i < D.length) (hj : j < D.length),
      i < A.length → A.length ≤ j → G.Adj D[i] D[j] →
      (j = (i + 1) % D.length ∨ i = (j + 1) % D.length) ∨ (i = 0 ∧ j = A.length) := by
    intro i j hi hj hiA hjA hadj
    have hiL : i < A.length + B.length := by simpa [D] using hi
    have hjL : j < A.length + B.length := by simpa [D] using hj
    have hjB : j - A.length < B.length := by omega
    have hAi : D[i]'hi = A[i]'hiA := by simp only [D]; exact List.getElem_append_left hiA
    have hBj : D[j]'hj = B[j - A.length]'hjB := by
      simp only [D]; exact List.getElem_append_right hjA
    have h0A : A[0]'(by omega) = f₁ := getElem_zero_of_head? hA.2.1 hApos
    have hlA : A[A.length - 1]'(by omega) = q₂ := getElem_last_of_getLast? hA.2.2 hApos
    have h0B : B[0]'(by omega) = fk := getElem_zero_of_head? hB.2.1 hBpos
    have hlB : B[B.length - 1]'(by omega) = r₁ := getElem_last_of_getLast? hB.2.2 hBpos
    rcases ctx.sides_cross_adj (A[i]'hiA) (List.getElem_mem hiA) (B[j - A.length]'hjB)
        (List.getElem_mem hjB) (by simpa [hAi, hBj] using hadj) with
        ⟨hqi, hfj⟩ | ⟨hfi, hrj⟩ | ⟨hfi, hfj⟩
    · have hiLast : i = A.length - 1 :=
        (List.Nodup.getElem_inj_iff (path_nodup hA.1)).mp (hqi.trans hlA.symm)
      have hjFirst : j - A.length = 0 :=
        (List.Nodup.getElem_inj_iff (path_nodup hB.1)).mp (hfj.trans h0B.symm)
      left; left; simp only [D, List.length_append]; rw [succ_mod_eq hiL]; split_ifs <;> omega
    · have hiFirst : i = 0 :=
        (List.Nodup.getElem_inj_iff (path_nodup hA.1)).mp (hfi.trans h0A.symm)
      have hjLast : j - A.length = B.length - 1 :=
        (List.Nodup.getElem_inj_iff (path_nodup hB.1)).mp (hrj.trans hlB.symm)
      left; right; simp only [D, List.length_append]; rw [succ_mod_eq hjL]; split_ifs <;> omega
    · have hiFirst : i = 0 :=
        (List.Nodup.getElem_inj_iff (path_nodup hA.1)).mp (hfi.trans h0A.symm)
      have hjFirst : j - A.length = 0 :=
        (List.Nodup.getElem_inj_iff (path_nodup hB.1)).mp (hfj.trans h0B.symm)
      right; omega
  have hiL : i < A.length + B.length := by simpa [D] using hi
  have hjL : j < A.length + B.length := by simpa [D] using hj
  rcases lt_or_ge i A.length with hiA | hiA <;> rcases lt_or_ge j A.length with hjA | hjA
  · left
    have hDi : D[i]'hi = A[i]'hiA := by simp only [D]; exact List.getElem_append_left hiA
    have hDj : D[j]'hj = A[j]'hjA := by simp only [D]; exact List.getElem_append_left hjA
    rw [hDi, hDj, path_adj_iff hA.1 hiA hjA] at hadj
    simp only [D, List.length_append]; rw [succ_mod_eq hiL, succ_mod_eq hjL]; split_ifs <;> omega
  · rcases hABstep i j hi hj hiA hjA hadj with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hABstep j i hj hi hjA hiA hadj.symm with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
  · have hiB : i - A.length < B.length := by omega
    have hjB : j - A.length < B.length := by omega
    left
    have hDi : D[i]'hi = B[i - A.length]'hiB := by
      simp only [D]; exact List.getElem_append_right hiA
    have hDj : D[j]'hj = B[j - A.length]'hjB := by
      simp only [D]; exact List.getElem_append_right hjA
    rw [hDi, hDj, path_adj_iff hB.1 hiB hjB] at hadj
    simp only [D, List.length_append]; rw [succ_mod_eq hiL, succ_mod_eq hjL]; split_ifs <;> omega

/-- Positions of `f₁`, `fk`, `Q`, and `R` inside `([f₁] ++ Q) ++ ([fk] ++ R.reverse)`. -/
private theorem cycle_index_positions (Q R : List V) (f₁ fk : V) :
    (([f₁] ++ Q) ++ ([fk] ++ R.reverse))[0]'(by simp) = f₁ ∧
    (([f₁] ++ Q) ++ ([fk] ++ R.reverse))[([f₁] ++ Q).length]'(by simp) = fk ∧
    (∀ (u : ℕ) (hu : u < Q.length),
      (([f₁] ++ Q) ++ ([fk] ++ R.reverse))[1 + u]'(by
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]
        omega) = Q[u]'hu) ∧
    (∀ (u : ℕ) (hu : u < R.length),
      (([f₁] ++ Q) ++ ([fk] ++ R.reverse))[(([f₁] ++ Q) ++ ([fk] ++ R.reverse)).length - 1 - u]'(by
        simp) = R[u]'hu) := by
  set A := [f₁] ++ Q; set B := [fk] ++ R.reverse; set D := A ++ B
  have hAlen : A.length = Q.length + 1 := by simp [A]
  have hBlen : B.length = R.length + 1 := by simp [B]
  have hDlen : D.length = Q.length + R.length + 2 := by
    simp only [D, List.length_append, hAlen, hBlen]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro u hu
    have h1 : 1 + u < A.length := by omega
    have hDA' : D[1 + u]'(by omega) = A[1 + u]'h1 := by
      simp only [D]; exact List.getElem_append_left h1
    have heA := getElem_congr_idx A h1 (by omega) (show 1 + u = u + 1 by omega)
    have heQ : A[u + 1]'(by omega) = Q[u]'hu := by
      simpa only [A, List.singleton_append] using
        List.getElem_cons_succ f₁ Q u (Nat.succ_lt_succ hu)
    exact hDA'.trans (heA.trans heQ)
  · intro u hu
    have hidx : D.length - 1 - u - A.length = 1 + (R.length - 1 - u) := by omega
    have hgeA : A.length ≤ D.length - 1 - u := by omega
    have hDB' : D[D.length - 1 - u]'(by omega) = B[D.length - 1 - u - A.length]'(by omega) := by
      simp only [D]; exact List.getElem_append_right hgeA
    have heB := getElem_congr_idx B (by omega) (by rw [hBlen]; omega) hidx
    have heB' := getElem_congr_idx B (by rw [hBlen]; omega) (by rw [hBlen]; omega)
      (show 1 + (R.length - 1 - u) = (R.length - 1 - u) + 1 by omega)
    have hrevlen : R.length - 1 - u < R.reverse.length := by rw [List.length_reverse]; omega
    have hecons : B[(R.length - 1 - u) + 1]'(by rw [hBlen]; omega) =
        R.reverse[R.length - 1 - u]'hrevlen := by
      simpa only [B, List.singleton_append] using
        List.getElem_cons_succ fk R.reverse (R.length - 1 - u) (Nat.succ_lt_succ hrevlen)
    have herev : R.reverse[R.length - 1 - u]'hrevlen =
        R[R.length - 1 - (R.length - 1 - u)]'(by omega) := List.getElem_reverse hrevlen
    have heidx : R[R.length - 1 - (R.length - 1 - u)]'(by omega) = R[u]'hu :=
      getElem_congr_idx R (by omega) hu (by omega)
    exact hDB'.trans (heB.trans (heB'.trans (hecons.trans (herev.trans heidx))))

/-- Locate the unique `Y`-complete edges on `Q` and `R` and characterize all `Y`-complete
vertices on the combined cycle `D = ([f₁] ++ Q) ++ ([fk] ++ R.reverse)`. -/
private theorem BanisterCtx.cycle_complete_vertices
    (ctx : BanisterCtx G Y S Q R f₁ fk q₁ q₂ r₁ r₂ c d e g) :
    let D := ([f₁] ++ Q) ++ ([fk] ++ R.reverse)
    ∃ (t : ℕ) (ht : t + 1 < Q.length) (v : ℕ) (hv : v + 1 < R.length),
      ∀ x ∈ D, VertexComplete G x Y ↔
        x = Q[t]'(by omega) ∨ x = Q[t + 1]'ht ∨ x = R[v]'(by omega) ∨ x = R[v + 1]'hv := by
  have hf₁S := (isPathFrom_ends_mem ctx.hS).1
  have hfkS := (isPathFrom_ends_mem ctx.hS).2
  have hcQ : c ∈ Q ∧ VertexComplete G c Y := by
    have hm : c ∈ {x : V | x ∈ Q ∧ VertexComplete G x Y} := by rw [ctx.hQc]; simp
    exact hm
  have hdQ : d ∈ Q ∧ VertexComplete G d Y := by
    have hm : d ∈ {x : V | x ∈ Q ∧ VertexComplete G x Y} := by rw [ctx.hQc]; simp
    exact hm
  have heR : e ∈ R ∧ VertexComplete G e Y := by
    have hm : e ∈ {x : V | x ∈ R ∧ VertexComplete G x Y} := by rw [ctx.hRc]; simp
    exact hm
  have hgR : g ∈ R ∧ VertexComplete G g Y := by
    have hm : g ∈ {x : V | x ∈ R ∧ VertexComplete G x Y} := by rw [ctx.hRc]; simp
    exact hm
  obtain ⟨t, ht, hQt⟩ := adjacent_pair_positions ctx.hQ.1 hcQ.1 hdQ.1 ctx.hcdadj
  obtain ⟨v, hv, hRv⟩ := adjacent_pair_positions ctx.hR.1 heR.1 hgR.1 ctx.hegadj
  have hQexact : {x : V | x ∈ Q ∧ VertexComplete G x Y} = {Q[t]'(by omega), Q[t + 1]'ht} := by
    rw [ctx.hQc]
    rcases hQt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Set.pair_comm]
  have hRexact : {x : V | x ∈ R ∧ VertexComplete G x Y} = {R[v]'(by omega), R[v + 1]'hv} := by
    rw [ctx.hRc]
    rcases hRv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Set.pair_comm]
  have hQcomplete : ∀ x ∈ Q, VertexComplete G x Y ↔ x = Q[t]'(by omega) ∨ x = Q[t + 1]'ht :=
    fun x hx => by simpa [hx] using Set.ext_iff.mp hQexact x
  have hRcomplete : ∀ x ∈ R, VertexComplete G x Y ↔ x = R[v]'(by omega) ∨ x = R[v + 1]'hv :=
    fun x hx => by simpa [hx] using Set.ext_iff.mp hRexact x
  refine ⟨t, ht, v, hv, fun x hxD => ?_⟩
  rcases List.mem_append.mp hxD with hxA | hxB
  · rcases List.mem_append.mp hxA with hx | hxQ
    · have hxf := List.mem_singleton.mp hx; subst x
      refine ⟨fun hc => absurd hc (ctx.hSnc f₁ hf₁S), ?_⟩
      rintro (he | he | he | he)
      · exact absurd (he ▸ List.getElem_mem (by omega)) (ctx.hSQdisj f₁ hf₁S)
      · exact absurd (he ▸ List.getElem_mem ht) (ctx.hSQdisj f₁ hf₁S)
      · exact absurd (he ▸ List.getElem_mem (by omega)) (ctx.hSRdisj f₁ hf₁S)
      · exact absurd (he ▸ List.getElem_mem hv) (ctx.hSRdisj f₁ hf₁S)
    · rw [hQcomplete x hxQ]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (by simp [h]) (ctx.hQRdisj x hxQ)
        · exact absurd (by simp [h]) (ctx.hQRdisj x hxQ)
  · rcases List.mem_append.mp hxB with hx | hxR
    · have hxf := List.mem_singleton.mp hx; subst x
      refine ⟨fun hc => absurd hc (ctx.hSnc fk hfkS), ?_⟩
      rintro (he | he | he | he)
      · exact absurd (he ▸ List.getElem_mem (by omega)) (ctx.hSQdisj fk hfkS)
      · exact absurd (he ▸ List.getElem_mem ht) (ctx.hSQdisj fk hfkS)
      · exact absurd (he ▸ List.getElem_mem (by omega)) (ctx.hSRdisj fk hfkS)
      · exact absurd (he ▸ List.getElem_mem hv) (ctx.hSRdisj fk hfkS)
    · have hxR' : x ∈ R := List.mem_reverse.mp hxR
      rw [hRcomplete x hxR']
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | h | h)
        · exact absurd (h ▸ hxR') (ctx.hQRdisj _ (List.getElem_mem (Nat.lt_of_succ_lt ht)))
        · exact absurd (h ▸ hxR') (ctx.hQRdisj _ (List.getElem_mem ht))
        · exact Or.inl h
        · exact Or.inr h

/-- Key vertex positions inside the rotated cycle `D.rotate (D.length - 1 - v)`, where
`D = ([f₁] ++ Q) ++ ([fk] ++ R.reverse)`. -/
private theorem rotated_cycle_positions (Q R : List V) (f₁ fk : V)
    (t : ℕ) (ht : t + 1 < Q.length) (v : ℕ) (hv : v + 1 < R.length) :
    let D := ([f₁] ++ Q) ++ ([fk] ++ R.reverse)
    let E := D.rotate (D.length - 1 - v)
    E[D.length - 1]'(by simp only [E, List.length_rotate, D, List.length_append,
        List.length_cons, List.length_nil, List.length_reverse]; omega) = R[v + 1]'hv ∧
    E[0]'(by simp only [E, List.length_rotate, D, List.length_append,
        List.length_cons, List.length_nil, List.length_reverse]; omega) = R[v]'(by omega) ∧
    E[v + 1]'(by simp only [E, List.length_rotate, D, List.length_append,
        List.length_cons, List.length_nil, List.length_reverse]; omega) = f₁ ∧
    E[v + t + 2]'(by simp only [E, List.length_rotate, D, List.length_append,
        List.length_cons, List.length_nil, List.length_reverse]; omega) = Q[t]'(by omega) ∧
    E[v + t + 3]'(by simp only [E, List.length_rotate, D, List.length_append,
        List.length_cons, List.length_nil, List.length_reverse]; omega) = Q[t + 1]'ht ∧
    E[v + Q.length + 2]'(by simp only [E, List.length_rotate, D, List.length_append,
        List.length_cons, List.length_nil, List.length_reverse]; omega) = fk := by
  let A := [f₁] ++ Q; let B := [fk] ++ R.reverse; let D := A ++ B
  have hAlen : A.length = Q.length + 1 := by simp [A]
  have hBlen : B.length = R.length + 1 := by simp [B]
  have hDlen : D.length = Q.length + R.length + 2 := by
    simp only [D, List.length_append, hAlen, hBlen]; omega
  obtain ⟨hD0, hDA, hDQ, hDR⟩ := cycle_index_positions Q R f₁ fk
  let base : ℕ := D.length - 1 - v
  let E : List V := D.rotate base
  have hElen : E.length = D.length := by simp [E]
  have hEold : ∀ (z old : ℕ) (hz : z < E.length) (hold : old < D.length),
      (z + base) % D.length = old → E[z]'hz = D[old]'hold := fun z old hz hold he =>
    (by simpa only [E] using List.getElem_rotate D base z hz :
      E[z]'hz = D[(z + base) % D.length]'(Nat.mod_lt _ (by omega))).trans
      (getElem_congr_idx D (by omega) hold he)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm : (D.length - 1 + base) % D.length = D.length - 1 - (v + 1) := by
      have heq : D.length - 1 + base = (D.length - 1 - (v + 1)) + D.length := by
        dsimp only [base]; omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact (hEold _ _ (by omega) (by omega) hm).trans (hDR (v + 1) hv)
  · have hm : (0 + base) % D.length = D.length - 1 - v := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by dsimp only [base]; omega)
    exact (hEold _ _ (by omega) (by omega) hm).trans (hDR v (by omega))
  · have hm : (v + 1 + base) % D.length = 0 := by
      have heq : v + 1 + base = D.length := by dsimp only [base]; omega
      rw [heq, Nat.mod_self]
    exact (hEold _ 0 (by omega) (by omega) hm).trans hD0
  · have hm : (v + t + 2 + base) % D.length = 1 + t := by
      have heq : v + t + 2 + base = (1 + t) + D.length := by dsimp only [base]; omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact (hEold _ _ (by omega) (by omega) hm).trans (hDQ t (by omega))
  · have hm : (v + t + 3 + base) % D.length = 1 + (t + 1) := by
      have heq : v + t + 3 + base = (1 + (t + 1)) + D.length := by dsimp only [base]; omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact (hEold _ _ (by omega) (by omega) hm).trans (hDQ (t + 1) ht)
  · have hm : (v + Q.length + 2 + base) % D.length = A.length := by
      have heq : v + Q.length + 2 + base = (Q.length + 1) + D.length := by dsimp only [base]; omega
      rw [hAlen, heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact (hEold _ _ (by omega) (by omega) hm).trans hDA

/-- Cyclic adjacency and the single chord `f₁ - f_k` transfer to the rotated cycle `D.rotate base`.
-/
private theorem BanisterCtx.rotated_cycle_edges
    (ctx : BanisterCtx G Y S Q R f₁ fk q₁ q₂ r₁ r₂ c d e g)
    (v : ℕ) (hv : v + 1 < R.length) :
    let D := ([f₁] ++ Q) ++ ([fk] ++ R.reverse)
    let E := D.rotate (D.length - 1 - v)
    (∀ (a b : ℕ) (ha : a < E.length) (hb : b < E.length),
      (b = (a + 1) % E.length ∨ a = (b + 1) % E.length) → G.Adj E[a] E[b]) ∧
    (∀ (a b : ℕ) (ha : a < E.length) (hb : b < E.length), G.Adj E[a] E[b] →
      (b = (a + 1) % E.length ∨ a = (b + 1) % E.length) ∨
        ((a = v + 1 ∧ b = v + Q.length + 2) ∨ (a = v + Q.length + 2 ∧ b = v + 1))) := by
  intro D E
  have hQ2 := ctx.hQ2; have hR2 := ctx.hR2
  have hAlen : ([f₁] ++ Q).length = Q.length + 1 := by simp
  have hBlen : ([fk] ++ R.reverse).length = R.length + 1 := by simp
  have hDlen : D.length = Q.length + R.length + 2 := by
    simp only [D, List.length_append, hAlen, hBlen]; omega
  have hDnd : D.Nodup :=
    List.nodup_append.mpr ⟨path_nodup ctx.sideA_path.1, path_nodup ctx.sideB_path.1,
      fun a ha b hb he => ctx.sides_disjoint a ha (he ▸ hb)⟩
  obtain ⟨hD0, hDA, -, -⟩ := cycle_index_positions Q R f₁ fk
  let base : ℕ := D.length - 1 - v
  have hElen : E.length = D.length := by simp [E]
  have hEnd : E.Nodup := by simpa [E] using (List.nodup_rotate.mpr hDnd : (D.rotate base).Nodup)
  have hEget : ∀ (z : ℕ) (hz : z < E.length),
      E[z]'hz = D[(z + base) % D.length]'(Nat.mod_lt _ (by omega)) :=
    fun z hz => by simpa only [E, base] using List.getElem_rotate D base z hz
  obtain ⟨-, -, hEf₁, -, -, hEfk⟩ := rotated_cycle_positions Q R f₁ fk 0 (by omega) v hv
  have rotate_succ : ∀ {a b : ℕ}, a < D.length → b < D.length → b = (a + 1) % D.length →
      (b + base) % D.length = (((a + base) % D.length) + 1) % D.length := by
    intro a b _ _ hab
    have hadd : a + 1 + base = a + base + 1 := by omega
    rw [hab, Nat.mod_add_mod, hadd, ← Nat.mod_add_mod]
  have unrotate_succ : ∀ {a b : ℕ}, a < D.length → b < D.length →
      (b + base) % D.length = (((a + base) % D.length) + 1) % D.length →
      b = (a + 1) % D.length := by
    intro a b _ hb hab
    have hadd : a + base + 1 = base + (a + 1) := by omega
    have hm : base + b ≡ base + (a + 1) [MOD D.length] := by
      rw [Nat.ModEq, Nat.add_comm base b, hab, Nat.mod_add_mod, hadd]
    have hc := Nat.ModEq.add_left_cancel' base hm
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hb] at hc
  refine ⟨fun a b ha hb hab => ?_, fun a b ha hb hab => ?_⟩
  · rw [hEget a ha, hEget b hb]; apply ctx.cycle_adj_of_consecutive; rw [hElen] at ha hb hab
    rcases hab with hab | hab
    · exact Or.inl (rotate_succ ha hb hab)
    · exact Or.inr (rotate_succ hb ha hab)
  · have haD : a < D.length := by omega
    have hbD : b < D.length := by omega
    rcases ctx.cycle_adj_implies_consecutive_or_chord ((a + base) % D.length)
        ((b + base) % D.length) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        (by simpa only [hEget a ha, hEget b hb] using hab) with hold | ⟨ha0, hbA⟩ | ⟨hb0, haA⟩
    · left; rw [hElen]
      rcases hold with hold | hold
      · exact Or.inl (unrotate_succ haD hbD hold)
      · exact Or.inr (unrotate_succ hbD haD hold)
    · right; left
      exact ⟨(List.Nodup.getElem_inj_iff hEnd).mp
          (((hEget a ha).trans ((getElem_congr_idx D (by omega) (by omega) ha0).trans hD0)).trans
            hEf₁.symm),
        (List.Nodup.getElem_inj_iff hEnd).mp
          (((hEget b hb).trans ((getElem_congr_idx D (by omega) (by omega) hbA).trans hDA)).trans
            hEfk.symm)⟩
    · right; right
      exact ⟨(List.Nodup.getElem_inj_iff hEnd).mp
          (((hEget a ha).trans ((getElem_congr_idx D (by omega) (by omega) haA).trans hDA)).trans
            hEfk.symm),
        (List.Nodup.getElem_inj_iff hEnd).mp
          (((hEget b hb).trans ((getElem_congr_idx D (by omega) (by omega) hb0).trans hD0)).trans
            hEf₁.symm)⟩

/-- Rotating `D = ([f₁] ++ Q) ++ ([fk] ++ R.reverse)` so the complete edge of `R` wraps across the
ends produces a crossing-path configuration that contradicts `crossing_path_hits_yComplete`. -/
private theorem BanisterCtx.rotated_crossing_absurd [Finite V]
    (ctx : BanisterCtx G Y S Q R f₁ fk q₁ q₂ r₁ r₂ c d e g) : False := by
  have := Fintype.ofFinite V
  classical
  let A := [f₁] ++ Q; let B := [fk] ++ R.reverse; let D := A ++ B
  have hQ2 := ctx.hQ2; have hR2 := ctx.hR2
  have hAlen : A.length = Q.length + 1 := by simp [A]
  have hBlen : B.length = R.length + 1 := by simp [B]
  have hDlen : D.length = Q.length + R.length + 2 := by
    simp only [D, List.length_append, hAlen, hBlen]; omega
  have hD6 : 6 ≤ D.length := by omega
  have hDnd : D.Nodup :=
    List.nodup_append.mpr ⟨path_nodup ctx.sideA_path.1, path_nodup ctx.sideB_path.1,
      fun a ha b hb he => ctx.sides_disjoint a ha (he ▸ hb)⟩
  obtain ⟨t, ht, v, hv, hDcomplete⟩ := ctx.cycle_complete_vertices
  let base : ℕ := D.length - 1 - v
  let hh : ℕ := v + 2
  let ii : ℕ := v + t + 3
  let jj : ℕ := v + Q.length + 3
  let E : List V := D.rotate base
  have hElen : E.length = D.length := by simp [E]
  have hEnd : E.Nodup := by simpa [E] using (List.nodup_rotate.mpr hDnd : (D.rotate base).Nodup)
  obtain ⟨hElast, hEzero, hEf₁, hEq0, hEq1, hEfk⟩ := rotated_cycle_positions Q R f₁ fk t ht v hv
  obtain ⟨hEcycle, hEinduced⟩ := ctx.rotated_cycle_edges v hv
  have hEf₁' : E[hh - 1]'(by omega) = f₁ := hEf₁
  have hEq0' : E[ii - 1]'(by omega) = Q[t]'(by omega) := hEq0
  have hEq1' : E[ii]'(by omega) = Q[t + 1]'ht := hEq1
  have hEfk' : E[jj - 1]'(by omega) = fk := hEfk
  have hEY : ∀ y ∈ Y, y ∉ E := by
    intro y hy hyE
    rcases List.mem_append.mp (by simpa only [E, List.mem_rotate] using hyE) with hyA | hyB
    · rcases List.mem_append.mp hyA with h' | hyQ
      · exact ctx.hSY y (List.mem_singleton.mp h' ▸ (isPathFrom_ends_mem ctx.hS).1) hy
      · exact ctx.hQY y hyQ hy
    · rcases List.mem_append.mp hyB with h' | hyR
      · exact ctx.hSY y (List.mem_singleton.mp h' ▸ (isPathFrom_ends_mem ctx.hS).2) hy
      · exact ctx.hRY y (List.mem_reverse.mp hyR) hy
  have hEYcomplete : ∀ w ∈ E, VertexComplete G w Y ↔
      (w = E[D.length - 1]'(by omega) ∨ w = E[0]'(by omega) ∨
        w = E[ii - 1]'(by omega) ∨ w = E[ii]'(by omega)) := by
    intro w hw
    rw [hDcomplete w (by simpa only [E, List.mem_rotate] using hw), hElast, hEzero, hEq0', hEq1']
    tauto
  have hSE : ∀ x ∈ interior S, ∀ w ∈ E,
      w ≠ E[hh - 1]'(by omega) → w ≠ E[jj - 1]'(by omega) → ¬ G.Adj x w := by
    intro x hx w hwE hwf hwk hxw
    obtain ⟨hxS, hxf, hxk⟩ := (mem_interior_iff_of_pathFrom ctx.hS).mp hx
    rcases List.mem_append.mp (by simpa only [E, List.mem_rotate] using hwE) with hwA | hwB
    · rcases List.mem_append.mp hwA with hw | hwQ
      · exact hwf (by rw [hEf₁']; exact List.mem_singleton.mp hw)
      · rcases (ctx.hSQ x hxS w hwQ).mp hxw with ⟨he, -⟩ | ⟨he, -⟩
        · exact hxf he
        · exact hxk he
    · rcases List.mem_append.mp hwB with hw | hwR
      · exact hwk (by rw [hEfk']; exact List.mem_singleton.mp hw)
      · rcases (ctx.hSR x hxS w (List.mem_reverse.mp hwR)).mp hxw with ⟨he, -⟩ | ⟨he, -⟩
        · exact hxf he
        · exact hxk he
  obtain ⟨x, hxS, hxc⟩ := crossing_path_hits_yComplete G ctx.hG E D.length hh ii jj
    hElen hD6 (by dsimp only [hh]; omega) (by dsimp only [hh, ii]; omega)
    (by dsimp only [ii, jj]; omega) (by dsimp only [jj]; omega)
    hEnd hEcycle hEinduced Y hEY ctx.hYanti hEYcomplete S
    (by simpa only [hEf₁', hEfk'] using ctx.hS) ctx.hSY hSE
  exact ctx.hSnc x hxS hxc

end BanisterHelpers

/-- Let `G` be in `F₆` and `Y` anticonnected. Let `Q` and `R` be disjoint anticomplete paths, each
containing exactly the two ends of one `Y`-complete edge. Let `S` be a path from `f₁` to `f_k` with
at least two vertices and no `Y`-complete vertex, such that `f₁` sees the first ends of `Q` and `R`,
`f_k` sees their last ends, and no other edges join `S` to the tracks. Then we get a contradiction.
-/
theorem no_banister [Finite V] {G : SimpleGraph V} (hG : InF6 G) {Y : Set V}
    (hYanti : AnticonnectedSet G Y)
    {S Q R : List V} {f₁ fk q₁ q₂ r₁ r₂ : V}
    (hS : IsPathFrom G S f₁ fk) (hS2 : 2 ≤ S.length)
    (hQ : IsPathFrom G Q q₁ q₂) (hQ2 : 2 ≤ Q.length)
    (hR : IsPathFrom G R r₁ r₂) (hR2 : 2 ≤ R.length)
    (hSQdisj : ∀ x ∈ S, x ∉ Q) (hSRdisj : ∀ x ∈ S, x ∉ R)
    (hQRdisj : ∀ x ∈ Q, x ∉ R)
    (hSQ : ∀ x ∈ S, ∀ y ∈ Q,
      (G.Adj x y ↔ (x = f₁ ∧ y = q₁) ∨ (x = fk ∧ y = q₂)))
    (hSR : ∀ x ∈ S, ∀ y ∈ R,
      (G.Adj x y ↔ (x = f₁ ∧ y = r₁) ∨ (x = fk ∧ y = r₂)))
    (hQR : ∀ x ∈ Q, ∀ y ∈ R, ¬ G.Adj x y)
    (hSY : ∀ x ∈ S, x ∉ Y) (hQY : ∀ x ∈ Q, x ∉ Y)
    (hRY : ∀ x ∈ R, x ∉ Y)
    (hSnc : ∀ x ∈ S, ¬ VertexComplete G x Y)
    {c d e g : V}
    (hQc : {x : V | x ∈ Q ∧ VertexComplete G x Y} = {c, d})
    (hcdadj : G.Adj c d)
    (hRc : {x : V | x ∈ R ∧ VertexComplete G x Y} = {e, g})
    (hegadj : G.Adj e g) : False :=
  BanisterCtx.rotated_crossing_absurd
    ⟨hG, hYanti, hS, hS2, hQ, hQ2, hR, hR2, hSQdisj, hSRdisj, hQRdisj, hSQ, hSR, hQR,
      hSY, hQY, hRY, hSnc, hQc, hcdadj, hRc, hegadj⟩

end PaperLib.PerfectGraph
