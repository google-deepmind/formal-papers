/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.Replication.VertexBlowup
import Mathlib.Tactic.TypeStar

/-!
# Colouring a side with control on one boundary

Let `K` be a graph containing a set `X` and a path `P` from `p_A` to `p_B` off `X`, where `p_A` sees
exactly the vertices of `A ⊆ X`, `p_B` sees exactly those of `B ⊆ X`, and the interior of `P` has no
neighbour in `X`. Suppose `K` restricted to `X` and `P` is perfect. This is how one side of a 2-join
looks after the other side is replaced by a path. This file shows that for `C = A` or `C = B`, and
`n` at least the clique numbers of `K` on `T` and on `C ∩ T`, there is a colouring of `K` on `T`
with `n` colours that uses exactly `ω(C ∩ T)` colours on `C ∩ T`. It blows up a marker vertex into a
clique to force the colours on `C` to be few.

## Main results

* `exists_colouring_one_boundary`: the colouring

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The clique bound for the blown-up graph in `exists_colouring_one_boundary`. Let `η` embed `K[T]`
into `K'` as an induced subgraph, and let the other vertices of `K'` form a set `Z` of `n - c`
vertices, each adjacent to exactly the copies of the vertices of `C`, where `c = ω(K[C ∩ T])`. If
`ω(K[T]) ≤ n` and `c ≤ n`, then `ω(K') ≤ n`. A clique of `K'` that misses `Z` is a copy of a clique
of `K[T]`. A clique that meets `Z` has its other vertices in the copy of `C ∩ T`. -/
private theorem cliqueNum_blowup_le {W W' : Type*} [Finite W] [Finite W']
    (K : SimpleGraph W) (K' : SimpleGraph W') (T C : Set W) (Z : Set W') (n : ℕ)
    (η : ↥T → W') (hηadj : ∀ s t : ↥T, K'.Adj (η s) (η t) ↔ K.Adj (s : W) (t : W))
    (hηinj : Function.Injective η) (hηnotZ : ∀ t : ↥T, η t ∉ Z)
    (hηsurj : ∀ w : W', w ∉ Z → ∃ t : ↥T, η t = w)
    (hZη : ∀ w ∈ Z, ∀ t : ↥T, (K'.Adj w (η t) ↔ (t : W) ∈ C))
    (hTn : (K.induce T).cliqueNum ≤ n) (hc : (K.induce (C ∩ T)).cliqueNum ≤ n)
    (hZncard : Z.ncard = n - (K.induce (C ∩ T)).cliqueNum) :
    K'.cliqueNum ≤ n := by
  have := Fintype.ofFinite W
  have := Fintype.ofFinite W'
  classical
  set c : ℕ := (K.induce (C ∩ T)).cliqueNum with hcdef
  obtain ⟨Q, hQ⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := K')
  have hQclique : K'.IsClique (↑Q : Set W') := hQ.isClique
  have hQcard : Q.card = K'.cliqueNum := hQ.card_eq
  set QZ : Finset W' := Q.filter (fun w => w ∈ Z) with hQZ
  set QT : Finset W' := Q.filter (fun w => w ∉ Z) with hQT
  have hsplit : QZ.card + QT.card = Q.card :=
    Finset.card_filter_add_card_filter_not _
  -- the `T`-part
  set TQ : Finset ↥T := Finset.univ.filter (fun t => η t ∈ Q) with hTQ
  have himg : TQ.image η = QT := by
    ext w
    simp only [hTQ, hQT, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, hηnotZ t⟩
    · rintro ⟨hwQ, hwZ⟩
      obtain ⟨t, rfl⟩ := hηsurj w hwZ
      exact ⟨t, hwQ, rfl⟩
  have hTQcard : TQ.card = QT.card := by
    rw [← himg, Finset.card_image_of_injective _ hηinj]
  set QW : Finset W := TQ.image (Subtype.val : ↥T → W) with hQW
  have hQWiff : ∀ x : W, x ∈ QW ↔ ∃ t : ↥T, t ∈ TQ ∧ (t : W) = x := by
    intro x
    rw [hQW, Finset.mem_image]
  have hQWcard : QW.card = TQ.card := by
    rw [hQW]
    exact Finset.card_image_of_injective TQ Subtype.val_injective
  have hQWmem : ∀ t : ↥T, t ∈ TQ → η t ∈ Q := by
    intro t ht
    rw [hTQ, Finset.mem_filter] at ht
    exact ht.2
  have hQWT : (↑QW : Set W) ⊆ T := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := (hQWiff x).mp (Finset.mem_coe.mp hx)
    exact t.property
  have hQWclique : K.IsClique (↑QW : Set W) := by
    rintro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := (hQWiff x).mp (Finset.mem_coe.mp hx)
    obtain ⟨t, ht, rfl⟩ := (hQWiff y).mp (Finset.mem_coe.mp hy)
    have hst : η s ≠ η t := fun h => hxy (congrArg Subtype.val (hηinj h))
    have := hQclique (Finset.mem_coe.mpr (hQWmem s hs))
      (Finset.mem_coe.mpr (hQWmem t ht)) hst
    exact (hηadj s t).mp this
  rcases Finset.eq_empty_or_nonempty QZ with hQZe | ⟨w0, hw0⟩
  · -- no vertex of `Z` in the clique
    have h1 : Q.card = QT.card := by rw [← hsplit, hQZe, Finset.card_empty]; omega
    have h2 : QW.card ≤ (K.induce T).cliqueNum :=
      card_le_cliqueNum_induce K hQWT hQWclique
    omega
  · -- the clique meets `Z`, so its `T`-part lies inside `C`
    rw [hQZ, Finset.mem_filter] at hw0
    have hw0Q : w0 ∈ Q := hw0.1
    have hw0Z : w0 ∈ Z := hw0.2
    have hQWC : (↑QW : Set W) ⊆ C ∩ T := by
      intro x hx
      refine ⟨?_, hQWT hx⟩
      obtain ⟨t, ht, rfl⟩ := (hQWiff x).mp (Finset.mem_coe.mp hx)
      have hnew : η t ≠ w0 := fun h => (hηnotZ t) (h ▸ hw0Z)
      have hadj : K'.Adj w0 (η t) :=
        hQclique (Finset.mem_coe.mpr hw0Q)
          (Finset.mem_coe.mpr (hQWmem t ht)) (fun h => hnew h.symm)
      exact (hZη w0 hw0Z t).mp hadj
    have h2 : QW.card ≤ c :=
      card_le_cliqueNum_induce K hQWC hQWclique
    have h3 : QZ.card ≤ n - c := by
      have hsub : (↑QZ : Set W') ⊆ Z := by
        intro x hx
        simpa [hQZ] using (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_coe_finset, hZncard] at this
    omega

/-- Blows up a single boundary vertex `z ∉ T` adjacent to `C ∩ T` into a clique of size `n - c`
to obtain an `n`-colouring of `K[T]` using exactly `c = ω(C ∩ T)` colours on `C ∩ T`. -/
private theorem exists_colouring_one_boundary_lt {W : Type*} [Finite W]
    (K : SimpleGraph W) (T C : Set W) (z : W) (hzT : z ∉ T)
    (hzC : ∀ x ∈ T, K.Adj z x ↔ x ∈ C)
    (hperfTz : (K.induce (T ∪ {z})).IsPerfect) (n : ℕ)
    (hTn : (K.induce T).cliqueNum ≤ n)
    (hclt : (K.induce (C ∩ T)).cliqueNum < n) :
    ∃ col : (K.induce T).Coloring (Fin n),
      (col '' {v : T | (v : W) ∈ C}).ncard = (K.induce (C ∩ T)).cliqueNum := by
  classical
  set c : ℕ := (K.induce (C ∩ T)).cliqueNum
  have hzz : z ∈ T ∪ {z} := Or.inr rfl
  obtain ⟨W', hFin, hDec, K', Z, ζ, hinj, hdisj, hcover, hncard, hZclique,
    hζadj, hZadj, hperf⟩ :=
    exists_blowup (K.induce (T ∪ {z})) (⟨z, hzz⟩ : ↥(T ∪ {z})) (n - c)
  let : Fintype W' := hFin
  let : DecidableEq W' := hDec
  have hne : ∀ t : ↥T, (⟨(t : W), Or.inl t.property⟩ : ↥(T ∪ {z})) ≠ ⟨z, hzz⟩ := fun t h => by
    have h2 : (t : W) = z := congrArg Subtype.val h
    exact hzT (h2 ▸ t.property)
  set η : ↥T → W' := fun t => ζ ⟨⟨(t : W), Or.inl t.property⟩, hne t⟩
  have hηadj : ∀ s t : ↥T, K'.Adj (η s) (η t) ↔ K.Adj (s : W) (t : W) := fun _ _ => hζadj _ _
  have hηinj : Function.Injective η := fun s t h =>
    Subtype.ext (congrArg (fun u : ↥(T ∪ {z}) => (u : W)) (congrArg Subtype.val (hinj h)))
  have hηnotZ : ∀ t : ↥T, η t ∉ Z := fun _ => Set.disjoint_left.mp hdisj ⟨_, rfl⟩
  have hηsurj : ∀ w : W', w ∉ Z → ∃ t : ↥T, η t = w := fun w hw => by
    rcases (hcover ▸ Set.mem_univ w : w ∈ Set.range ζ ∪ Z) with ⟨a, rfl⟩ | h
    · have hne' : (a : ↥(T ∪ {z})).val ≠ z := fun h => a.property (Subtype.ext h)
      have hinT : ((a : ↥(T ∪ {z})) : W) ∈ T :=
        (a : ↥(T ∪ {z})).property.resolve_right fun h => hne' h
      exact ⟨⟨_, hinT⟩, congrArg ζ (Subtype.ext (Subtype.ext rfl))⟩
    · exact absurd h hw
  have hZη : ∀ w ∈ Z, ∀ t : ↥T, (K'.Adj w (η t) ↔ (t : W) ∈ C) := fun w hw t => by
    rw [hZadj w hw _]; exact hzC (t : W) t.property
  have hK'ω : K'.cliqueNum ≤ n :=
    cliqueNum_blowup_le K K' T C Z n η hηadj hηinj hηnotZ hηsurj hZη hTn hclt.le hncard
  obtain ⟨col'⟩ : K'.Colorable n :=
    SimpleGraph.Colorable.mono hK'ω (colorable_cliqueNum_of_isPerfect K' (hperf hperfTz))
  let col : (K.induce T).Coloring (Fin n) :=
    SimpleGraph.Coloring.mk (fun t => col' (η t)) (fun {s t} h => col'.valid ((hηadj s t).mpr h))
  refine ⟨col, le_antisymm ?_ (cliqueNum_induce_le_ncard_image K T C col)⟩
  have hZCcard : (col' '' Z).ncard = n - c := by
    rw [Set.InjOn.ncard_image, hncard]
    intro a ha b hb hab; by_contra hne'
    exact col'.valid (hZclique ha hb hne') hab
  have hdisj2 : Disjoint (col '' {v : T | (v : W) ∈ C}) (col' '' Z) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hxw⟩
    exact col'.valid ((hZη w hw v).mpr hv) hxw
  have hun := (Set.ncard_union_eq hdisj2 (Set.toFinite _) (Set.toFinite _)).symm
  have hle : ((col '' {v : T | (v : W) ∈ C}) ∪ (col' '' Z)).ncard ≤
      (Set.univ : Set (Fin n)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

/-- Let `K` restricted to `X` and the path `P` be perfect, where the ends of `P` see exactly `A` and
`B` in `X`. Let `T ⊆ X`, let `C` be `A` or `B`, and let `n` be at least the clique numbers of `K` on
`T` and on `C ∩ T`. Then `K` on `T` has a colouring with `n` colours that uses exactly `ω(C ∩ T)`
colours on `C ∩ T`. -/
theorem exists_colouring_one_boundary
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (X A B : Set W)
    (hA : A ⊆ X) (hB : B ⊆ X) (hAB : Disjoint A B)
    (P : List W) (pA pB : W)
    (hP : IsPathFrom K P pA pB)
    (hPX : Disjoint X {v : W | v ∈ P})
    (hpA : ∀ x ∈ X, K.Adj pA x ↔ x ∈ A)
    (hpB : ∀ x ∈ X, K.Adj pB x ↔ x ∈ B)
    (hperfect : (K.induce (X ∪ {v : W | v ∈ P})).IsPerfect)
    (T : Set W) (hT : T ⊆ X) (n : ℕ)
    (C : Set W) (hC : C = A ∨ C = B)
    (hc : (K.induce (C ∩ T)).cliqueNum ≤ n)
    (hTn : (K.induce T).cliqueNum ≤ n) :
    ∃ col : (K.induce T).Coloring (Fin n),
      (col '' {v : T | (v : W) ∈ C}).ncard = (K.induce (C ∩ T)).cliqueNum := by
  classical
  obtain ⟨z, hzP, hzC⟩ : ∃ z : W, z ∈ P ∧ ∀ x ∈ T, K.Adj z x ↔ x ∈ C := by
    rcases hC with rfl | rfl
    · exact ⟨pA, (isPathFrom_ends_mem hP).1, fun x hx => hpA x (hT hx)⟩
    · exact ⟨pB, (isPathFrom_ends_mem hP).2, fun x hx => hpB x (hT hx)⟩
  have hzT : z ∉ T := fun h => (Set.disjoint_left.mp hPX (hT h)) hzP
  have hsubTz : T ∪ {z} ⊆ X ∪ {v : W | v ∈ P} := fun _ hx =>
    hx.elim (fun h => Or.inl (hT h))
      (fun h => Or.inr (by simpa [Set.mem_singleton_iff] using h ▸ hzP))
  have hperfTz : (K.induce (T ∪ {z})).IsPerfect :=
    (SimpleGraph.induceHomOfLE (G := K) hsubTz).isPerfect hperfect
  have hperfT : (K.induce T).IsPerfect :=
    (SimpleGraph.induceHomOfLE (G := K) (fun _ hx => Or.inl (hT hx))).isPerfect hperfect
  rcases eq_or_lt_of_le hc with hceq | hclt
  · have : Fintype ↥T := Fintype.ofFinite ↥T
    obtain ⟨col⟩ : (K.induce T).Colorable n :=
      SimpleGraph.Colorable.mono hTn (colorable_cliqueNum_of_isPerfect (K.induce T) hperfT)
    refine ⟨col, le_antisymm ?_ (cliqueNum_induce_le_ncard_image K T C col)⟩
    have hle : (col '' {v : T | (v : W) ∈ C}).ncard ≤ (Set.univ : Set (Fin n)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    omega
  · exact exists_colouring_one_boundary_lt K T C z hzT hzC hperfTz n hTn hclt

end PaperLib.PerfectGraph
