/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import Mathlib.Tactic.TypeStar

/-!
# Two choices of rungs that differ on one edge

Let `(S, N)` be a `J`-strip system in a Berge graph, with `J` 3-connected, and let `X` be a set of
vertices. Call a choice of rungs saturated if `X` saturates the line graph it forms. This file first
shows that this depends only on the rungs. The set `X` saturates the line graph exactly when, for
every vertex `u` of `J`, at most one neighbour `v` of `u` has the `u`-end of `R u v` outside `X`.
Then, if one symmetric choice is saturated and another is not, changing the rungs one edge at a time
from the first to the second gives two choices that differ on one edge only, with the first
saturated and the second not.

## Main results

* `saturatesLineGraph_iff_rung_ends`: saturation depends on rung ends
* `exists_adjacent_choices_saturated_unsaturated`: two choices differing on one edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)` through `φ`. Then `X` saturates `L(H)` exactly when, for every vertex `u` of `J`, at most one
neighbour `v` of `u` has the first vertex of `R u v` outside `X`. -/
theorem saturatesLineGraph_iff_rung_ends [Finite V] {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V) (hForms : FormsLineGraph G J S N R H)
    (φ : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}))
    (X : Set V) :
    SaturatesLineGraph H {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X}
      ↔ ∀ u v v' : U, J.Adj u v → J.Adj u v' →
          (∀ s : V, (R u v).head? = some s → s ∉ X) →
          (∀ s : V, (R u v').head? = some s → s ∉ X) → v = v' := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  obtain ⟨ι, E, hιinj, hrange, hEedge, hincid, hEinj, hEφ⟩ :=
    exists_rung_end_dictionary_of_iso G J hJ S N hSN H R hForms φ
  -- `φ` sends the edge of `δ_H(ι u)` indexed by `v` to the head of the rung `R u v`
  have hφhead : ∀ (u v : U) (huv : J.Adj u v) (he : E u v ∈ H.edgeSet),
      (R u v).head? = some (↑(φ ⟨E u v, he⟩) : V) := by
    intro u v huv he
    obtain ⟨-, s, t, hp, -, -, -⟩ := hForms.1 u v huv
    rw [hEφ u v huv he s t hp]
    exact hp.head?_eq
  have hmemX : ∀ (u v : U), J.Adj u v →
      ((∀ s : V, (R u v).head? = some s → s ∉ X) ↔
        E u v ∉ {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X}) := by
    intro u v huv
    constructor
    · rintro hno ⟨he, hx⟩
      exact hno _ (hφhead u v huv he) hx
    · intro hno s hs hx
      refine hno ⟨hEedge u v huv, ?_⟩
      have hh := hφhead u v huv (hEedge u v huv)
      rw [hs] at hh
      have hseq : s = (↑(φ ⟨E u v, hEedge u v huv⟩) : V) := Option.some_injective _ hh
      rw [← hseq]
      exact hx
  constructor
  · intro hsat u v v' huv huv' hnv hnv'
    have hbr : ι u ∈ branchVertices H := by rw [← hrange]; exact ⟨u, rfl⟩
    have h1 : E u v ∈ incidentEdges H (ι u) \
        {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X} := by
      refine ⟨?_, (hmemX u v huv).mp hnv⟩
      rw [hincid u]; exact ⟨v, huv, rfl⟩
    have h2 : E u v' ∈ incidentEdges H (ι u) \
        {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X} := by
      refine ⟨?_, (hmemX u v' huv').mp hnv'⟩
      rw [hincid u]; exact ⟨v', huv', rfl⟩
    exact hEinj u v v' huv huv' (hsat (ι u) hbr h1 h2)
  · intro hfam w hw e₁ he₁ e₂ he₂
    obtain ⟨u, rfl⟩ : w ∈ Set.range ι := by rw [hrange]; exact hw
    have h1 := he₁.1
    rw [hincid u] at h1
    obtain ⟨v, huv, rfl⟩ := h1
    have h2 := he₂.1
    rw [hincid u] at h2
    obtain ⟨v', huv', rfl⟩ := h2
    rw [hfam u v v' huv huv' ((hmemX u v huv).mpr he₁.2) ((hmemX u v' huv').mpr he₂.2)]

omit [DecidableEq V] [Fintype V] in
/-- Interpolating edge-by-edge between a saturated and an unsaturated symmetric choice of rungs
produces two symmetric choices differing on one edge `ab` of `J`, the first saturated and the
second not. -/
private theorem exists_adjacent_rung_families [Finite V] {U : Type*} [Finite U]
    {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} {X : Set V}
    {R₀ R₁ : U → U → List V}
    (hrung₀ : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R₀ u v))
    (hsym₀ : ∀ u v : U, J.Adj u v → R₀ v u = (R₀ u v).reverse)
    (hfam₀ : ∀ u v v' : U, J.Adj u v → J.Adj u v' →
      (∀ s : V, (R₀ u v).head? = some s → s ∉ X) →
      (∀ s : V, (R₀ u v').head? = some s → s ∉ X) → v = v')
    (hrung₁ : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R₁ u v))
    (hsym₁ : ∀ u v : U, J.Adj u v → R₁ v u = (R₁ u v).reverse)
    (hnfam₁ : ¬ ∀ u v v' : U, J.Adj u v → J.Adj u v' →
      (∀ s : V, (R₁ u v).head? = some s → s ∉ X) →
      (∀ s : V, (R₁ u v').head? = some s → s ∉ X) → v = v') :
    ∃ (a b : U) (R R' : U → U → List V),
      J.Adj a b ∧
      (∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v)) ∧
      (∀ u v : U, J.Adj u v → R v u = (R u v).reverse) ∧
      (∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R' u v)) ∧
      (∀ u v : U, J.Adj u v → R' v u = (R' u v).reverse) ∧
      (∀ u v v' : U, J.Adj u v → J.Adj u v' →
        (∀ s : V, (R u v).head? = some s → s ∉ X) →
        (∀ s : V, (R u v').head? = some s → s ∉ X) → v = v') ∧
      (¬ ∀ u v v' : U, J.Adj u v → J.Adj u v' →
        (∀ s : V, (R' u v).head? = some s → s ∉ X) →
        (∀ s : V, (R' u v').head? = some s → s ∉ X) → v = v') ∧
      (∀ u v : U, J.Adj u v → s(u, v) ≠ s(a, b) → R u v = R' u v) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  let es : List (Sym2 U) := (Finset.univ : Finset (Sym2 U)).toList
  have hesMem : ∀ e : Sym2 U, e ∈ es := fun e => by simp [es]
  let F : ℕ → U → U → List V := fun k u v => if s(u, v) ∈ es.take k then R₁ u v else R₀ u v
  have hFrung : ∀ k u v, J.Adj u v → IsUVRung G J S N u v (F k u v) := fun k u v huv => by
    dsimp only [F]; split_ifs
    · exact hrung₁ u v huv
    · exact hrung₀ u v huv
  have hFsym : ∀ k u v, J.Adj u v → F k v u = (F k u v).reverse := fun k u v huv => by
    dsimp only [F]; rw [Sym2.eq_swap]; split_ifs
    · exact hsym₁ u v huv
    · exact hsym₀ u v huv
  have hFstep : ∀ (k : ℕ) (hk : k < es.length) (u v : U),
      s(u, v) ≠ es[k]'hk → F k u v = F (k + 1) u v := by
    intro k hk u v hne
    have hsplit : (s(u, v) ∈ es.take (k + 1)) ↔ (s(u, v) ∈ es.take k) := by
      rw [List.take_add_one, List.mem_append, List.getElem?_eq_getElem hk]
      simp only [Option.toList_some, List.mem_singleton, hne, or_false]
    dsimp only [F]
    by_cases hc : s(u, v) ∈ es.take k
    · rw [ite_eq_left hc, ite_eq_left (hsplit.mpr hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hsplit.mp h))]
  let Sat : ℕ → Prop := fun k => ∀ u v v' : U, J.Adj u v → J.Adj u v' →
    (∀ s : V, (F k u v).head? = some s → s ∉ X) →
    (∀ s : V, (F k u v').head? = some s → s ∉ X) → v = v'
  have hSat0 : Sat 0 := by simpa [Sat, F] using hfam₀
  have hSatm : ¬ Sat es.length := by simpa [Sat, F, hesMem] using hnfam₁
  have hkey : ∀ m : ℕ, ¬ Sat m → ∃ k : ℕ, k < m ∧ Sat k ∧ ¬ Sat (k + 1) := by
    intro m
    induction m with
    | zero => exact fun h => absurd hSat0 h
    | succ n ih =>
      intro h
      by_cases hn : Sat n
      · exact ⟨n, by omega, hn, h⟩
      · obtain ⟨k, hk, h1, h2⟩ := ih hn
        exact ⟨k, by omega, h1, h2⟩
  obtain ⟨k, hklt, hSatk, hnSatk⟩ := hkey es.length hSatm
  obtain ⟨a, b, hab⟩ : ∃ a b : U, es[k]'hklt = s(a, b) :=
    Sym2.ind (fun a b => ⟨a, b, rfl⟩) (es[k]'hklt)
  have hJab : J.Adj a b := by
    by_contra hnadj
    refine hnSatk fun u v v' huv huv' h1 h2 => ?_
    have hne : ∀ p q : U, J.Adj p q → s(p, q) ≠ es[k]'hklt := fun p q hpq hcon => by
      rw [hab] at hcon
      rcases Sym2.eq_iff.mp hcon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnadj hpq
      · exact hnadj hpq.symm
    exact hSatk u v v' huv huv'
      (by rwa [hFstep k hklt u v (hne u v huv)]) (by rwa [hFstep k hklt u v' (hne u v' huv')])
  exact ⟨a, b, F k, F (k + 1), hJab, hFrung k, hFsym k, hFrung (k + 1), hFsym (k + 1),
    hSatk, hnSatk, fun u v _ hne => hFstep k hklt u v (fun hcon => hne (hab ▸ hcon))⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system in a Berge graph, with `J` 3-connected. Suppose a symmetric
choice of rungs forms a line graph that `X` saturates, and another symmetric choice forms a line
graph that `X` does not saturate. Then there are an edge `ab` of `J` and two symmetric choices of
rungs, forming line graphs, such that `X` saturates the first and not the second, and the two
choices agree on every edge other than `ab`. -/
theorem exists_adjacent_choices_saturated_unsaturated [Finite V] {U : Type*} [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (X : Set V)
    (n₀ : ℕ) (H₀ : SimpleGraph (Fin n₀)) (R₀ : U → U → List V)
    (hForms₀ : FormsLineGraph G J S N R₀ H₀)
    (hsym₀ : ∀ u v : U, J.Adj u v → R₀ v u = (R₀ u v).reverse)
    (φ₀ : H₀.lineGraph ≃g
      G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R₀ u v}))
    (hSat₀ : SaturatesLineGraph H₀
      {e : Sym2 (Fin n₀) | ∃ he : e ∈ H₀.edgeSet, (↑(φ₀ ⟨e, he⟩) : V) ∈ X})
    (n₁ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (R₁ : U → U → List V)
    (hForms₁ : FormsLineGraph G J S N R₁ H₁)
    (hsym₁ : ∀ u v : U, J.Adj u v → R₁ v u = (R₁ u v).reverse)
    (φ₁ : H₁.lineGraph ≃g
      G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R₁ u v}))
    (hUnsat₁ : ¬ SaturatesLineGraph H₁
      {e : Sym2 (Fin n₁) | ∃ he : e ∈ H₁.edgeSet, (↑(φ₁ ⟨e, he⟩) : V) ∈ X}) :
    ∃ (a b : U) (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V)
      (φ : H.lineGraph ≃g
        G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}))
      (n' : ℕ) (H' : SimpleGraph (Fin n')) (R' : U → U → List V)
      (φ' : H'.lineGraph ≃g
        G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R' u v})),
      J.Adj a b ∧
      FormsLineGraph G J S N R H ∧
      (∀ u v : U, J.Adj u v → R v u = (R u v).reverse) ∧
      FormsLineGraph G J S N R' H' ∧
      (∀ u v : U, J.Adj u v → R' v u = (R' u v).reverse) ∧
      SaturatesLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X} ∧
      ¬ SaturatesLineGraph H'
        {e : Sym2 (Fin n') | ∃ he : e ∈ H'.edgeSet, (↑(φ' ⟨e, he⟩) : V) ∈ X} ∧
      (∀ u v : U, J.Adj u v → s(u, v) ≠ s(a, b) → R u v = R' u v) := by
  have hfam₀ := (saturatesLineGraph_iff_rung_ends G J hJ S N hSN H₀ R₀ hForms₀ φ₀ X).mp hSat₀
  have hnfam₁ : ¬ ∀ u v v' : U, J.Adj u v → J.Adj u v' →
      (∀ s : V, (R₁ u v).head? = some s → s ∉ X) →
      (∀ s : V, (R₁ u v').head? = some s → s ∉ X) → v = v' :=
    fun h => hUnsat₁ ((saturatesLineGraph_iff_rung_ends G J hJ S N hSN H₁ R₁ hForms₁ φ₁ X).mpr h)
  obtain ⟨a, b, R, R', hJab, hRrung, hRsym, hR'rung, hR'sym, hSatR, hnSatR', hagree⟩ :=
    exists_adjacent_rung_families hForms₀.1 hsym₀ hfam₀ hForms₁.1 hsym₁ hnfam₁
  obtain ⟨n, H, hForms⟩ := exists_formsLineGraph_of_rungs G hG J hJ S N hSN R hRrung hRsym
  obtain ⟨φ⟩ := hForms.2.2
  obtain ⟨n', H', hForms'⟩ := exists_formsLineGraph_of_rungs G hG J hJ S N hSN R' hR'rung hR'sym
  obtain ⟨φ'⟩ := hForms'.2.2
  refine ⟨a, b, n, H, R, φ, n', H', R', φ', hJab, hForms, hRsym, hForms', hR'sym, ?_, ?_, hagree⟩
  · exact (saturatesLineGraph_iff_rung_ends G J hJ S N hSN H R hForms φ X).mpr hSatR
  · exact fun hc => hnSatR'
      ((saturatesLineGraph_iff_rung_ends G J hJ S N hSN H' R' hForms' φ' X).mp hc)

end PaperLib.PerfectGraph
