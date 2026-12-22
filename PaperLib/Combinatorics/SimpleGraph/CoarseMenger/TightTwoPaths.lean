module

public import PaperLib.Combinatorics.SimpleGraph.CoarseMenger.Basic

import PaperLib.Combinatorics.SimpleGraph.CoarseMenger.TightSupercomponent
import Mathlib.Tactic.FinCases

/-!
# The Coarse Menger Theorem for Two Paths at Radius `128`

This module establishes the tightened two-path coarse Menger theorem at separation `d = 3` with
singleton ball radius `128` (improving the `(c, ℓ) = (7, 19)` radius `161` to `(c, ℓ) = (6, 15)`
radius `8 * 15 + 6 + 2 = 128`), together with all-distance consequences at radii `128 * d` and
`129 * d` and concrete dichotomy examples, under standard Lean axioms:

1. **Alternating supercomponent chains with close bridge vertices**:
   by tracking that every non-endpoint vertex `z` of a shortest bridge walk `A` from a
   supercomponent `F` to `r_k` satisfies `G.dist z r_k ≤ c` (rather than merely `≤ c + 1`),
   pairwise bridge-to-bridge and bridge-to-walk distances remain `≥ 3` for all `6 ≤ c` and
   `2 * c + 3 ≤ ℓ`.
2. **Parametric and `128`-radius two-path coarse Menger theorems**:
   `SimpleGraph.exists_distSeparatedPaths_two_or_singleton_separator_tight`,
   `SimpleGraph.exists_distSeparatedPaths_two_or_singleton_128`,
   `SimpleGraph.hasCoarseMengerProp_two_three_param_tight`, and
   `SimpleGraph.hasCoarseMengerProp_two_three_128`.
3. **All-distance `128 * d` and `129 * d` dichotomies**:
   `SimpleGraph.exists_distSeparatedPaths_two_add_one_or_singleton_128_mul` and
   `SimpleGraph.exists_distSeparatedPaths_two_or_singleton_129_mul`.

## Main declarations

* `SimpleGraph.exists_distSeparatedPaths_two_or_singleton_separator_tight`: parametric two-path
  coarse Menger theorem on nonempty graphs for `6 ≤ c` and `2 * c + 3 ≤ ℓ` with radius
  `8 * ℓ + c + 2`.
* `SimpleGraph.exists_distSeparatedPaths_two_or_singleton_128`: specialization at `(c, ℓ) =
  (6, 15)` yielding radius `128` at separation `3`.
* `SimpleGraph.exists_distSeparatedPaths_two_add_one_or_singleton_128_mul`: all-distance dichotomy
  for `1 ≤ d` between two paths at distance `≥ d + 1` and a singleton separator of radius
  `128 * d`.
* `SimpleGraph.exists_distSeparatedPaths_two_or_singleton_129_mul`: all-distance dichotomy for
  every `d : ℕ` between two paths at distance `≥ d` and a singleton separator of radius `129 * d`.
* `SimpleGraph.hasCoarseMengerProp_two_three_param_tight`,
  `SimpleGraph.hasCoarseMengerProp_two_three_128`: unconditional `(2, 3, 1, 8 * ℓ + c + 2)` and
  `(2, 3, 1, 128)` coarse Menger properties without nonemptiness hypotheses.

## References

* Júlia Baligács, Václav Blažej, Jadwiga Czyżewska, Michał Pilipczuk, Evangelos Protopapas, *A
  coarse block-cut tree theorem*, arXiv:2607.07111 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Connected-Component Reduction Helpers -/

section TightTwoPathHelpers

private lemma walk_induce_support_subset {V : Type*} {G : SimpleGraph V} {s : Set V}
    {u v : V} {w : G.Walk u v} (hw : ∀ x ∈ w.support, x ∈ s) {x : s}
    (hx : x ∈ (w.induce s hw).support) : x.val ∈ w.support := by
  induction w with
  | nil =>
      simp only [Walk.induce_nil, Walk.support_nil, List.mem_singleton] at hx ⊢
      exact congrArg Subtype.val hx
  | cons hadj w ih =>
      simp only [Walk.induce_cons, Walk.support_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (ih _ hx)

private lemma edist_induce_eq {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {a b : {v : V | G.Reachable u₀ v}} :
    (G.induce {v : V | G.Reachable u₀ v}).edist a b = G.edist a.val b.val := by
  classical
  let C₀ := {v : V | G.Reachable u₀ v}
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf fun d hd ↦ ?_
    rcases hd with ⟨p, rfl⟩
    have hp : ∀ x ∈ p.support, x ∈ C₀ := fun x hx ↦
      a.property.trans (Walk.reachable (p.takeUntil x hx))
    have hlen : ((p.induce C₀ hp).length : ℕ∞) = p.length := by
      have hm := congrArg Walk.length (Walk.map_induce p hp)
      rw [Walk.length_map] at hm
      exact congrArg Nat.cast hm
    exact (p.induce C₀ hp).edist_le.trans (le_of_eq hlen)
  · exact Hom.edist_le (Embedding.induce C₀).toHom a b

private lemma induce_reachableComponent_connected {V : Type*} (G : SimpleGraph V) (u₀ : V) :
    (G.induce {v : V | G.Reachable u₀ v}).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨u₀, Reachable.refl u₀⟩, fun a ↦ ?_⟩
  classical
  obtain ⟨p⟩ := a.property
  have hp : ∀ x ∈ p.support, x ∈ {v : V | G.Reachable u₀ v} := fun x hx ↦
    Walk.reachable (p.takeUntil x hx)
  exact Walk.reachable (p.induce {v : V | G.Reachable u₀ v} hp)

private lemma not_hasDistSeparatedPaths_component {V : Type*} {G : SimpleGraph V}
    {S T : Set V} {u₀ : V} (hno2 : ¬ G.HasDistSeparatedPaths S T 2 3) :
    ¬ (G.induce {v : V | G.Reachable u₀ v}).HasDistSeparatedPaths
        (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T) 2 3 := by
  let C₀ := {v : V | G.Reachable u₀ v}
  let φ : G.induce C₀ →g G := (Embedding.induce C₀).toHom
  intro h2
  rw [hasDistSeparatedPaths_iff] at h2
  obtain ⟨a, b, P, ha, hb, _, hpair⟩ := h2
  refine hno2 (hasDistSeparatedPaths_iff_exists_walks.mpr
    ⟨fun i ↦ (a i).val, fun i ↦ (b i).val, fun i ↦ (P i).map φ, ha, hb, fun i j hij ↦ ?_⟩)
  dsimp only; rw [le_edistSets_iff]; intro x hx y hy
  change x ∈ ((P i).map φ).support at hx
  change y ∈ ((P j).map φ).support at hy
  rw [Walk.support_map, List.mem_map] at hx hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  change (3 : ℕ∞) ≤ G.edist x'.val y'.val
  rw [← edist_induce_eq (u₀ := u₀)]
  exact le_edistSets_iff.mp (hpair hij) x' hx' y' hy'

private lemma not_isCoarseSeparator_component {V : Type*} {G : SimpleGraph V}
    {S T : Set V} {rad : ℕ} {u₀ v₀ : V} (hu₀ : u₀ ∈ S) (hv₀ : v₀ ∈ T) (p₀ : G.Walk u₀ v₀)
    (hno2 : ¬ G.HasDistSeparatedPaths S T 2 3)
    (hnoSep : ∀ x : V, ¬ G.IsCoarseSeparator S T rad {x}) :
    ∀ x : {v : V | G.Reachable u₀ v},
      ¬ (G.induce {v : V | G.Reachable u₀ v}).IsCoarseSeparator
          (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T) rad {x} := by
  classical
  let C₀ := {v : V | G.Reachable u₀ v}
  intro x hsep
  have hnx := hnoSep x.val
  rw [isCoarseSeparator_iff] at hnx
  push Not at hnx
  obtain ⟨u, hu, v, hv, p, _, hfar⟩ := hnx
  have huC : u ∈ C₀ := by
    by_contra hnr
    refine hno2 (hasDistSeparatedPaths_iff_exists_walks.mpr ?_)
    let a : Fin 2 → V := fun i ↦ if i = 0 then u₀ else u
    let b : Fin 2 → V := fun i ↦ if i = 0 then v₀ else v
    let P : ∀ i : Fin 2, G.Walk (a i) (b i)
      | ⟨0, _⟩ => p₀
      | ⟨1, _⟩ => p
    refine ⟨a, b, P, fun i ↦ by fin_cases i <;> simp [a, hu₀, hu],
      fun i ↦ by fin_cases i <;> simp [b, hv₀, hv], fun i j hij ↦ ?_⟩
    dsimp only; rw [le_edistSets_iff]; intro y hy z hz
    have hnotr : ¬ G.Reachable y z := by
      intro hyz
      have hsub_reach : ∀ {q : G.Walk u₀ v₀} {r : G.Walk u v},
          y ∈ q.support → z ∈ r.support → False := fun {q r} hyq hzr ↦
        hnr ((Walk.reachable (q.takeUntil y hyq)).trans
          (hyz.trans (Walk.reachable (r.takeUntil z hzr)).symm))
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact False.elim (hsub_reach (by simpa [P] using hy) (by simpa [P] using hz))
      · exact False.elim (by
          have h1 : G.Reachable u₀ z := Walk.reachable (p₀.takeUntil z (by simpa [P] using hz))
          have h2 : G.Reachable u y := Walk.reachable (p.takeUntil y (by simpa [P] using hy))
          exact hnr (h1.trans (hyz.symm.trans h2.symm)))
      · exact absurd rfl hij
    rw [edist_eq_top_of_not_reachable hnotr]; exact le_top
  have hpC : ∀ w ∈ p.support, w ∈ C₀ := fun w hw ↦
    huC.trans (Walk.reachable (p.takeUntil w hw))
  let q := p.induce C₀ hpC
  rw [isCoarseSeparator_iff_forall_walk] at hsep
  obtain ⟨y, hy, w, hw, hdist⟩ := hsep ⟨u, huC⟩ hu ⟨v, hpC v p.end_mem_support⟩ hv q
  have hyx : y = x := Set.mem_singleton_iff.mp hy
  rw [hyx] at hdist
  have hw' : w.val ∈ p.support := walk_induce_support_subset hpC hw
  have hle : G.edist x.val w.val ≤ rad := by rwa [← edist_induce_eq (u₀ := u₀)]
  exact (hfar x.val rfl w.val hw').not_ge hle

end TightTwoPathHelpers

/-! ### 2. Connected Supercomponent Chain Construction (`c ≥ 6`, `ℓ ≥ 2 * c + 3`) -/

section TightConnectedTwoPaths

open PaperLib.SimpleGraph

private noncomputable def walkSegment {V : Type*} {G : SimpleGraph V} {u v : V}
    (R : G.Walk u v) (k₁ k₂ : ℤ) : G.Walk (G.walkVertex R k₁) (G.walkVertex R k₂) :=
  let i₁ := (k₁ - 1).toNat
  let i₂ := (k₂ - 1).toNat
  if h : i₁ ≤ i₂ then
    ((R.drop i₁).take (i₂ - i₁)).copy (walkVertex_def G R k₁).symm
      (by rw [walkVertex_def, Walk.drop_getVert, Nat.add_sub_of_le h])
  else
    ((R.drop i₂).take (i₁ - i₂)).reverse.copy
      (by rw [walkVertex_def, Walk.drop_getVert, Nat.add_sub_of_le (Nat.le_of_not_ge h)])
      (walkVertex_def G R k₂).symm

private lemma mem_walkSegment_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (R : G.Walk u v) {k₁ k₂ : ℤ} (h1a : 1 ≤ k₁) (h1b : k₁ ≤ (R.length : ℤ) + 1)
    (h2a : 1 ≤ k₂) (h2b : k₂ ≤ (R.length : ℤ) + 1) {z : V}
    (hz : z ∈ (walkSegment R k₁ k₂).support) :
    ∃ k : ℤ, 1 ≤ k ∧ k ≤ (R.length : ℤ) + 1 ∧ min k₁ k₂ ≤ k ∧ k ≤ max k₁ k₂ ∧
      z = G.walkVertex R k := by
  let i₁ := (k₁ - 1).toNat
  let i₂ := (k₂ - 1).toNat
  have htake_mem : ∀ {a b : ℕ} (hab : a ≤ b),
      z ∈ ((R.drop a).take (b - a)).support →
      ∃ m : ℕ, a ≤ m ∧ m ≤ b ∧ z = R.getVert m := fun {a b} hab hzm ↦ by
    obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hzm
    have hlen : ((R.drop a).take (b - a)).length ≤ b - a := by
      rw [Walk.take_length]; exact Nat.min_le_left _ _
    have hr' : r ≤ b - a := hr.trans hlen
    exact ⟨a + r, Nat.le_add_right a r, by omega, by
      rw [Walk.take_getVert, Walk.drop_getVert, Nat.min_eq_right hr']⟩
  rw [walkSegment] at hz
  dsimp only at hz
  split_ifs at hz with hle
  · rw [Walk.support_copy] at hz
    obtain ⟨m, hm1, hm2, rfl⟩ := htake_mem hle hz
    refine ⟨(m : ℤ) + 1, by omega, by omega, min_le_of_left_le (by omega),
      le_max_of_le_right (by omega), (walkVertex_eq_getVert R m).symm⟩
  · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
    obtain ⟨m, hm1, hm2, rfl⟩ := htake_mem (Nat.le_of_not_ge hle) hz
    refine ⟨(m : ℤ) + 1, by omega, by omega, min_le_of_right_le (by omega),
      le_max_of_le_left (by omega), (walkVertex_eq_getVert R m).symm⟩

private lemma exists_walk_to_walkVertex_le {V : Type*} {G : SimpleGraph V} {u v : V}
    (R : G.Walk u v) (hconn : G.Connected) {c t : ℕ}
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    {F : (G.induce
      (walkJointSet G R c t D 2 3 3 8 ∪ offWalkCompUnion G R c t D)).ConnectedComponent}
    {k : ℤ} {x : V} (hxF : x ∈ Subtype.val '' F.supp)
    (hx_core : x ∈ offWalkCompUnion G R c t D ∪ {y : V | G.walkDist R y ≤ c})
    (hdist : G.dist x (G.walkVertex R k) = G.walkDist R x) :
    ∃ f ∈ Subtype.val '' F.supp, ∃ A : G.Walk f (G.walkVertex R k),
      A.length ≤ c + 1 ∧ ∀ z ∈ A.support, z = f ∨ G.dist z (G.walkVertex R k) ≤ c := by
  classical
  let Wset : Set V := {y : V | G.walkDist R y ≤ c}
  obtain ⟨P, hP⟩ := (hconn x (G.walkVertex R k)).exists_walk_length_eq_dist
  by_cases hdx : G.walkDist R x ≤ c
  · refine ⟨x, hxF, P, by rw [hP, hdist]; omega, fun z hz ↦ Or.inr ?_⟩
    have hdl : (P.dropUntil z hz).length ≤ P.length := by
      have hl := congrArg Walk.length (P.take_spec hz)
      rw [Walk.length_append] at hl; omega
    exact (G.dist_le (P.dropUntil z hz)).trans (hdl.trans (by rw [hP, hdist]; exact hdx))
  · have hnotW : x ∉ Wset := hdx
    have hxΔ : x ∈ offWalkCompUnion G R c t D := hx_core.resolve_right hnotW
    obtain ⟨j, hj⟩ := (mem_offWalkCompUnion_iff R c t D).mp hxΔ
    have hDjF : Subtype.val '' (D j).supp ⊆ Subtype.val '' F.supp :=
      offWalkComp_subset_superComp R hj hxF
    have hrendW : G.walkVertex R k ∈ Wset := by
      change G.walkDist R (G.walkVertex R k) ≤ c
      rw [walkDist_eq_zero_of_mem_support R (walkVertex_mem_support R k)]
      exact Nat.zero_le c
    obtain ⟨f, w, q₁, hadj, q₂, hde, hf, hw, hq₁⟩ :=
      exists_first_crossing (fun z ↦ z ∉ Wset) P hnotW (not_not.mpr hrendW)
    have hf_Dj : f ∈ Subtype.val '' (D j).supp := by
      obtain ⟨⟨x', hxW⟩, hx_supp, hxeq⟩ := hj
      dsimp only at hxeq; subst hxeq
      have hreach : (G.induce Wsetᶜ).Reachable ⟨x', hxW⟩ ⟨f, hf⟩ :=
        Walk.reachable (q₁.induce Wsetᶜ hq₁)
      have hmk1 : (G.induce Wsetᶜ).connectedComponentMk ⟨x', hxW⟩ = D j :=
        (ConnectedComponent.mem_supp_iff _ _).mp hx_supp
      have hmk2 : (G.induce Wsetᶜ).connectedComponentMk ⟨f, hf⟩ = D j :=
        (ConnectedComponent.sound hreach.symm).trans hmk1
      exact ⟨⟨f, hf⟩, (ConnectedComponent.mem_supp_iff _ _).mpr hmk2, rfl⟩
    have hdf : G.walkDist R f = c + 1 :=
      (offWalkSurface_adj R hconn (not_not.mp hw) hf hadj.symm).2
    have hd_tri := walkDist_le_add_dist R hconn x f
    have hqf := G.dist_le q₁
    have hP_len : P.length = q₁.length + (Walk.cons hadj q₂).length := by
      rw [hde, Walk.length_append]
    have hq2_len : q₂.length ≤ c := by rw [Walk.length_cons] at hP_len; omega
    refine ⟨f, hDjF hf_Dj, Walk.cons hadj q₂, by rw [Walk.length_cons]; omega, fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz2
    · exact Or.inl rfl
    · have hdl : (q₂.dropUntil z hz2).length ≤ q₂.length := by
        have hl := congrArg Walk.length (q₂.take_spec hz2)
        rw [Walk.length_append] at hl; omega
      exact Or.inr ((G.dist_le (q₂.dropUntil z hz2)).trans (hdl.trans hq2_len))

private lemma exists_superComp_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (R : G.Walk u v) {c t : ℕ}
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    {F : (G.induce
      (walkJointSet G R c t D 2 3 3 8 ∪ offWalkCompUnion G R c t D)).ConnectedComponent}
    {x y : V} (hx : x ∈ Subtype.val '' F.supp) (hy : y ∈ Subtype.val '' F.supp) :
    ∃ Q : G.Walk x y, ∀ z ∈ Q.support, z ∈ Subtype.val '' F.supp := by
  classical
  let U := walkJointSet G R c t D 2 3 3 8 ∪ offWalkCompUnion G R c t D
  obtain ⟨⟨x', hxU⟩, hxS, rfl⟩ := hx
  obtain ⟨⟨y', hyU⟩, hyS, rfl⟩ := hy
  have hreach : (G.induce U).Reachable ⟨x', hxU⟩ ⟨y', hyU⟩ :=
    ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff _ _).mp hxS).trans
      ((ConnectedComponent.mem_supp_iff _ _).mp hyS).symm)
  obtain ⟨p⟩ := hreach
  refine ⟨p.map (Embedding.induce U).toHom, fun z hz ↦ ?_⟩
  have hmem : z ∈ List.map (Embedding.induce U).toHom p.support :=
    (congrArg (z ∈ ·) (Walk.support_map (Embedding.induce U).toHom p)).mp hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
  have hwS : w ∈ F.supp := by
    have heq : (G.induce U).connectedComponentMk w = (G.induce U).connectedComponentMk
        ⟨x', hxU⟩ := ConnectedComponent.sound (Walk.reachable (p.takeUntil w hw)).symm
    exact (ConnectedComponent.mem_supp_iff _ _).mpr
      (heq.trans ((ConnectedComponent.mem_supp_iff _ _).mp hxS))
  exact ⟨w, hwS, rfl⟩

private def IsBridgeEndpoint {s : ℕ} (aH bH : Fin s → ℤ) (i : Fin s) (k : ℤ) : Prop :=
  (0 < (i : ℕ) ∧ k = aH i) ∨ ((i : ℕ) + 1 < s ∧ k = bH i)

private def InRSeg {s : ℕ} (aH bH : Fin s → ℤ) (hs : 2 ≤ s) (p : Fin 2) (k : ℤ) : Prop :=
  (p = 1 ∧ k ≤ aH ⟨1, by omega⟩) ∨
    (∃ i : Fin s, (i : ℕ) % 2 = (p : ℕ) ∧ ∃ hnext : (i : ℕ) + 2 < s,
      min (bH i) (aH ⟨(i : ℕ) + 2, hnext⟩) ≤ k ∧
        k ≤ max (bH i) (aH ⟨(i : ℕ) + 2, hnext⟩)) ∨
    ((s - 2) % 2 = (p : ℕ) ∧ bH ⟨s - 2, by omega⟩ ≤ k)

private lemma signed_endpoint_abs_ge {s : ℕ} {ℓ : ℤ} {aH bH : Fin s → ℤ}
    (ha_sep : ∀ i j : Fin s, i < j → ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1) → ℓ ≤ aH j - aH i)
    (hb_sep : ∀ i j : Fin s, i < j → ¬ ((i : ℕ) + 2 = s ∧ (j : ℕ) + 1 = s) → ℓ ≤ bH j - bH i)
    (hba_le : ∀ i j : Fin s, (j : ℕ) ≤ (i : ℕ) + 1 → ℓ ≤ bH i - aH j)
    (hab_ge : ∀ i j : Fin s, (i : ℕ) + 3 ≤ (j : ℕ) → ℓ ≤ aH j - bH i)
    {i j : Fin s} (hpar : (i : ℕ) % 2 ≠ (j : ℕ) % 2) {k₁ k₂ : ℤ}
    (hk₁ : IsBridgeEndpoint aH bH i k₁) (hk₂ : IsBridgeEndpoint aH bH j k₂) :
    ℓ ≤ Int.natAbs (k₁ - k₂) := by
  have hij_ne : i ≠ j := fun heq ↦ hpar (congrArg (fun x : Fin s ↦ (x : ℕ) % 2) heq)
  rcases hk₁ with ⟨hi0, rfl⟩ | ⟨his, rfl⟩ <;> rcases hk₂ with ⟨hj0, rfl⟩ | ⟨hjs, rfl⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have h := ha_sep i j hij (fun ⟨hi, _⟩ ↦ by omega); omega
    · exact absurd rfl hij_ne
    · have h := ha_sep j i hji (fun ⟨hj, _⟩ ↦ by omega); omega
  · have hno : (i : ℕ) ≠ (j : ℕ) + 2 := fun h ↦ hpar (by omega)
    by_cases hle : (i : ℕ) ≤ (j : ℕ) + 1
    · have h := hba_le j i hle; omega
    · have h := hab_ge j i (by omega); omega
  · have hno : (j : ℕ) ≠ (i : ℕ) + 2 := fun h ↦ hpar (by omega)
    by_cases hle : (j : ℕ) ≤ (i : ℕ) + 1
    · have h := hba_le i j hle; omega
    · have h := hab_ge i j (by omega); omega
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have h := hb_sep i j hij (fun ⟨_, hj⟩ ↦ by omega); omega
    · exact absurd rfl hij_ne
    · have h := hb_sep j i hji (fun ⟨_, hi⟩ ↦ by omega); omega

private lemma bridge_rSeg_abs_ge {s : ℕ} (hs : 2 ≤ s) {ℓ : ℤ} {aH bH : Fin s → ℤ}
    (ha_mono : StrictMono aH) (hb_mono : StrictMono bH)
    (ha_sep : ∀ i j : Fin s, i < j → ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1) → ℓ ≤ aH j - aH i)
    (hb_sep : ∀ i j : Fin s, i < j → ¬ ((i : ℕ) + 2 = s ∧ (j : ℕ) + 1 = s) → ℓ ≤ bH j - bH i)
    (hba_le : ∀ i j : Fin s, (j : ℕ) ≤ (i : ℕ) + 1 → ℓ ≤ bH i - aH j)
    (hab_ge : ∀ i j : Fin s, (i : ℕ) + 3 ≤ (j : ℕ) → ℓ ≤ aH j - bH i)
    {p q : Fin 2} (hpq : p ≠ q) {i : Fin s} (hi : (i : ℕ) % 2 = (p : ℕ))
    {k₁ k₂ : ℤ} (hk₁ : IsBridgeEndpoint aH bH i k₁) (hk₂ : InRSeg aH bH hs q k₂) :
    ℓ ≤ Int.natAbs (k₁ - k₂) := by
  have hpq' : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Fin.ext h)
  rcases hk₁ with ⟨hi0, rfl⟩ | ⟨his, rfl⟩
  · rcases hk₂ with ⟨rfl, hk₂⟩ | ⟨j, hj, hnext, hmin, hmax⟩ | ⟨hlast, hk₂⟩
    · have hi_ge2 : 2 ≤ (i : ℕ) := by omega
      have h := ha_sep ⟨1, by omega⟩ i (Fin.mk_lt_mk.mpr (by omega)) (by simp)
      omega
    · have hne : (i : ℕ) ≠ (j : ℕ) + 2 := fun h ↦ hpq' (by omega)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (i : ℕ) ≤ (j : ℕ) + 1 := by omega
        have hb := hba_le j i hle
        have ha := ha_sep i ⟨(j : ℕ) + 2, hnext⟩ (Fin.mk_lt_mk.mpr hlt) (fun ⟨h, _⟩ ↦ by omega)
        have hlo : aH i + ℓ ≤ min (bH j) (aH ⟨(j : ℕ) + 2, hnext⟩) := le_min (by omega) (by omega)
        omega
      · have hij3 : (j : ℕ) + 3 ≤ (i : ℕ) := by omega
        have hb := hab_ge j i hij3
        have ha := ha_sep ⟨(j : ℕ) + 2, hnext⟩ i (Fin.mk_lt_mk.mpr hgt) (by simp)
        have hhi : max (bH j) (aH ⟨(j : ℕ) + 2, hnext⟩) ≤ aH i - ℓ := max_le (by omega) (by omega)
        omega
    · have ha_last : aH i ≤ aH ⟨s - 1, by omega⟩ :=
        ha_mono.monotone (Fin.le_def.mpr (Nat.le_pred_of_lt i.is_lt))
      have hb := hba_le ⟨s - 2, by omega⟩ ⟨s - 1, by omega⟩ (by simp; omega)
      omega
  · rcases hk₂ with ⟨rfl, hk₂⟩ | ⟨j, hj, hnext, hmin, hmax⟩ | ⟨hlast, hk₂⟩
    · have hb0 : bH ⟨0, by omega⟩ ≤ bH i := hb_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hb := hba_le ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      omega
    · have hne : i ≠ j := fun heq ↦ hpq' (by omega)
      rcases lt_or_gt_of_ne hne with hij | hji
      · have hb := hb_sep i j hij (fun ⟨_, h⟩ ↦ by change (j : ℕ) + 1 = s at h; omega)
        have ha := hab_ge i ⟨(j : ℕ) + 2, hnext⟩ (by
          change (i : ℕ) < (j : ℕ) at hij; change (i : ℕ) + 3 ≤ (j : ℕ) + 2; omega)
        have hlo : bH i + ℓ ≤ min (bH j) (aH ⟨(j : ℕ) + 2, hnext⟩) := le_min (by omega) (by omega)
        omega
      · have hb := hb_sep j i hji (fun ⟨_, h⟩ ↦ by change (i : ℕ) + 1 = s at h; omega)
        have hle : (j : ℕ) + 2 ≤ (i : ℕ) + 1 := by
          change (j : ℕ) < (i : ℕ) at hji; omega
        have ha := hba_le i ⟨(j : ℕ) + 2, hnext⟩ hle
        have hhi : max (bH j) (aH ⟨(j : ℕ) + 2, hnext⟩) ≤ bH i - ℓ := max_le (by omega) (by omega)
        omega
    · have his_lt : (i : ℕ) < s - 2 := by have := i.is_lt; omega
      have hb := hb_sep i ⟨s - 2, by omega⟩ (Fin.mk_lt_mk.mpr his_lt) (by simp; omega)
      omega

private lemma rSeg_rSeg_abs_ge {s : ℕ} (hs : 2 ≤ s) {ℓ : ℤ} {aH bH : Fin s → ℤ}
    (ha_mono : StrictMono aH) (hb_mono : StrictMono bH)
    (ha_sep : ∀ i j : Fin s, i < j → ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1) → ℓ ≤ aH j - aH i)
    (hb_sep : ∀ i j : Fin s, i < j → ¬ ((i : ℕ) + 2 = s ∧ (j : ℕ) + 1 = s) → ℓ ≤ bH j - bH i)
    (hba_le : ∀ i j : Fin s, (j : ℕ) ≤ (i : ℕ) + 1 → ℓ ≤ bH i - aH j)
    (hab_ge : ∀ i j : Fin s, (i : ℕ) + 3 ≤ (j : ℕ) → ℓ ≤ aH j - bH i)
    {p q : Fin 2} (hpq : p ≠ q) {k₁ k₂ : ℤ}
    (hk₁ : InRSeg aH bH hs p k₁) (hk₂ : InRSeg aH bH hs q k₂) :
    ℓ ≤ Int.natAbs (k₁ - k₂) := by
  wlog hswap : (p : ℕ) = 1 ∧ (q : ℕ) = 0 generalizing p q k₁ k₂
  · have hp0 : (p : ℕ) = 0 := by omega
    have hq1 : (q : ℕ) = 1 := by omega
    have h := this hpq.symm hk₂ hk₁ ⟨hq1, hp0⟩
    omega
  rcases hswap with ⟨hp1, hq0⟩
  have h1 : ∀ {i : Fin s} {kb kp : ℤ}, (i : ℕ) % 2 = (q : ℕ) →
      IsBridgeEndpoint aH bH i kb → InRSeg aH bH hs p kp → ℓ ≤ Int.natAbs (kb - kp) :=
    fun hi hkb hkp ↦ bridge_rSeg_abs_ge hs ha_mono hb_mono ha_sep hb_sep hba_le hab_ge
      hpq.symm hi hkb hkp
  have hp_eq : p = 1 := Fin.ext hp1
  rcases hk₁ with ⟨_, hk₁⟩ | ⟨i, hi, hnext1, hmin1, hmax1⟩ | ⟨hlast1, hk₁⟩
  · have hb := h1 (show (⟨0, by omega⟩ : Fin s).val % 2 = (q : ℕ) by simp [hq0])
      (Or.inr ⟨by dsimp only; omega, rfl⟩) (Or.inl ⟨hp_eq, hk₁⟩)
    rcases hk₂ with ⟨hq_one, _⟩ | ⟨j, hj, hnext2, hmin2, hmax2⟩ | ⟨hlast2, hk₂⟩
    · omega
    · have hb0 : bH ⟨0, by omega⟩ ≤ bH j := hb_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have ha2 : aH ⟨2, by omega⟩ ≤ aH ⟨(j : ℕ) + 2, hnext2⟩ :=
        ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_add_left 2 _))
      have ha12 := ha_sep ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (by simp)
      have hb01 := hba_le ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      have hlo : aH ⟨1, by omega⟩ + ℓ ≤ min (bH j) (aH ⟨(j : ℕ) + 2, hnext2⟩) :=
        le_min (by omega) (by omega)
      omega
    · have hb0 : bH ⟨0, by omega⟩ ≤ bH ⟨s - 2, by omega⟩ :=
        hb_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hb01 := hba_le ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      omega
  · rcases hk₂ with ⟨hq_one, _⟩ | ⟨j, hj, hnext2, hmin2, hmax2⟩ | ⟨hlast2, hk₂⟩
    · omega
    · have hij_ne : i ≠ j := fun heq ↦ by omega
      rcases lt_or_gt_of_ne hij_ne with hij | hji
      · have hmin_ge : k₁ + ℓ ≤ min (bH j) (aH ⟨(j : ℕ) + 2, hnext2⟩) := by
          have hb_i := hb_sep i j hij (fun ⟨_, h⟩ ↦ by change (j : ℕ) + 1 = s at h; omega)
          have ha_i := ha_sep ⟨(i : ℕ) + 2, hnext1⟩ ⟨(j : ℕ) + 2, hnext2⟩
            (Fin.mk_lt_mk.mpr (by change (i : ℕ) < (j : ℕ) at hij; omega)) (by simp)
          have hba_ij := hab_ge i ⟨(j : ℕ) + 2, hnext2⟩
            (by change (i : ℕ) < (j : ℕ) at hij; dsimp only; omega)
          have hba_ji := hba_le j ⟨(i : ℕ) + 2, hnext1⟩
            (by change (i : ℕ) < (j : ℕ) at hij; dsimp only; omega)
          exact le_min (by omega) (by omega)
        omega
      · have hmax_le : max (bH j) (aH ⟨(j : ℕ) + 2, hnext2⟩) ≤ k₁ - ℓ := by
          have hb_j := hb_sep j i hji (fun ⟨_, h⟩ ↦ by change (i : ℕ) + 1 = s at h; omega)
          have ha_j := ha_sep ⟨(j : ℕ) + 2, hnext2⟩ ⟨(i : ℕ) + 2, hnext1⟩
            (Fin.mk_lt_mk.mpr (by change (j : ℕ) < (i : ℕ) at hji; omega)) (by simp)
          have hba_ji := hab_ge j ⟨(i : ℕ) + 2, hnext1⟩
            (by change (j : ℕ) < (i : ℕ) at hji; dsimp only; omega)
          have hba_ij := hba_le i ⟨(j : ℕ) + 2, hnext2⟩
            (by change (j : ℕ) < (i : ℕ) at hji; dsimp only; omega)
          exact max_le (by omega) (by omega)
        omega
    · have hi_le : (i : ℕ) ≤ s - 3 := by omega
      have hb := hb_sep i ⟨s - 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (by simp; omega)
      have ha := hba_le ⟨s - 2, by omega⟩ ⟨(i : ℕ) + 2, hnext1⟩ (by simp; omega)
      omega
  · rcases hk₂ with ⟨hq_one, _⟩ | ⟨j, hj, hnext2, hmin2, hmax2⟩ | ⟨hlast2, hk₂⟩
    · omega
    · have hj_le : (j : ℕ) ≤ s - 3 := by omega
      have hb := hb_sep j ⟨s - 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (by simp; omega)
      have ha := hba_le ⟨s - 2, by omega⟩ ⟨(j : ℕ) + 2, hnext2⟩ (by simp; omega)
      omega
    · omega

private def InChain {V : Type*} (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (c t s : ℕ)
    (hs : 2 ≤ s)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (H : Fin s →
      (G.induce (walkJointSet G R c t D 2 3 3 8 ∪ offWalkCompUnion G R c t D)).ConnectedComponent)
    (aH bH : Fin s → ℤ) (p : Fin 2) (z : V) : Prop :=
  (∃ i : Fin s, (i : ℕ) % 2 = (p : ℕ) ∧ z ∈ Subtype.val '' (H i).supp) ∨
  (∃ i : Fin s, (i : ℕ) % 2 = (p : ℕ) ∧ ∃ k : ℤ, 1 ≤ k ∧ k ≤ (R.length : ℤ) + 1 ∧
    IsBridgeEndpoint aH bH i k ∧ ∃ f ∈ Subtype.val '' (H i).supp,
    ∃ A : G.Walk f (G.walkVertex R k), A.length ≤ c + 1 ∧ z ∈ A.support ∧
      G.dist z (G.walkVertex R k) ≤ c) ∨
  (∃ k : ℤ, 1 ≤ k ∧ k ≤ (R.length : ℤ) + 1 ∧ z = G.walkVertex R k ∧ InRSeg aH bH hs p k)

private lemma twoPaths_of_single_superComp {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {S T : Set V} {u v : V} (R : G.Walk u v) (hu : u ∈ S) (hv : v ∈ T)
    {c s t : ℕ} (hc : 6 ≤ c) (hno2 : ¬ G.HasDistSeparatedPaths S T 2 3)
    {D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {H : Fin s →
      (G.induce (walkJointSet G R c t D 2 3 3 8 ∪ offWalkCompUnion G R c t D)).ConnectedComponent}
    (hs0 : 0 < s) (hs1 : s = 1)
    {v₀ w_end : V} (hv₀_S : v₀ ∈ S) (hw_T : w_end ∈ T)
    (hv₀_H0 : v₀ ∈ Subtype.val '' (H ⟨0, hs0⟩).supp)
    (hw_Hs : w_end ∈ Subtype.val '' (H ⟨s - 1, Nat.sub_lt hs0 Nat.one_pos⟩).supp) : False := by
  obtain ⟨Q₀, hQ₀⟩ := exists_superComp_walk R D hv₀_H0 (by
    have hidx : (⟨0, hs0⟩ : Fin s) = ⟨s - 1, Nat.sub_lt hs0 Nat.one_pos⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [hidx])
  refine hno2 (hasDistSeparatedPaths_iff_exists_walks.mpr ?_)
  let a : Fin 2 → V := fun i ↦ if i = 0 then u else v₀
  let b : Fin 2 → V := fun i ↦ if i = 0 then v else w_end
  let P : ∀ i : Fin 2, G.Walk (a i) (b i)
    | ⟨0, _⟩ => R
    | ⟨1, _⟩ => Q₀
  refine ⟨a, b, P, fun i ↦ by fin_cases i <;> simp [a, hu, hv₀_S],
    fun i ↦ by fin_cases i <;> simp [b, hv, hw_T], fun i j hij ↦ ?_⟩
  wlog hij0 : (i : ℕ) < (j : ℕ) generalizing i j
  · have hji : (j : ℕ) < (i : ℕ) := lt_of_le_of_ne (le_of_not_gt hij0) (Fin.val_ne_of_ne hij).symm
    have hres := this j i hij.symm hji
    dsimp only at hres ⊢; rw [le_edistSets_iff] at hres ⊢
    intro x hx y hy; rw [edist_comm]; exact hres y hy x hx
  have hi0 : i = 0 := Fin.ext (by omega)
  have hj1 : j = 1 := Fin.ext (by omega)
  subst hi0; subst hj1
  rw [le_edistSets_iff]; intro x hx y hy
  have hxR : x ∈ R.support := by simpa [P] using hx
  have hyQ : y ∈ Q₀.support := by simpa [P] using hy
  obtain ⟨⟨y', hyU⟩, _, hyeq⟩ := hQ₀ y hyQ
  dsimp only at hyeq; subst hyeq
  have h4 : c - 3 ≤ G.walkDist R y' := superCompUnion_walkDist_ge R hconn hyU
  have hdx : G.walkDist R y' ≤ G.dist y' x := walkDist_le_dist_of_mem_support R y' hxR
  have h3 : (3 : ℕ) ≤ G.dist y' x := by omega
  change (3 : ℕ∞) ≤ G.edist x y'
  rw [← (hconn x y').coe_dist_eq_edist, dist_comm]
  exact Nat.cast_le.mpr h3

private lemma exists_inChain_walk_from {V : Type*} {G : SimpleGraph V} {T : Set V} {u v : V}
    (R : G.Walk u v) (hv : v ∈ T) {c t s : ℕ} (hs2 : 2 ≤ s)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (H : Fin s →
      (G.induce (walkJointSet G R c t D 2 3 3 8 ∪ offWalkCompUnion G R c t D)).ConnectedComponent)
    {aH bH : Fin s → ℤ}
    {aVert : ∀ (i : Fin s), 0 < (i : ℕ) → V}
    (aVert_H : ∀ (i : Fin s) (hi : 0 < (i : ℕ)), aVert i hi ∈ Subtype.val '' (H i).supp)
    {aWalk : ∀ (i : Fin s) (hi : 0 < (i : ℕ)), G.Walk (G.walkVertex R (aH i)) (aVert i hi)}
    (aWalk_len : ∀ (i : Fin s) (hi : 0 < (i : ℕ)), (aWalk i hi).length ≤ c + 1)
    (aWalk_close : ∀ (i : Fin s) (hi : 0 < (i : ℕ)),
      ∀ z ∈ (aWalk i hi).support, z = aVert i hi ∨ G.dist z (G.walkVertex R (aH i)) ≤ c)
    (aH_lo : ∀ (i : Fin s), 0 < (i : ℕ) → 1 ≤ aH i)
    (aH_hi : ∀ (i : Fin s), 0 < (i : ℕ) → aH i ≤ (R.length : ℤ) + 1)
    {bVert : ∀ (i : Fin s), (i : ℕ) + 1 < s → V}
    (bVert_H : ∀ (i : Fin s) (hi : (i : ℕ) + 1 < s), bVert i hi ∈ Subtype.val '' (H i).supp)
    {bWalk : ∀ (i : Fin s) (hi : (i : ℕ) + 1 < s), G.Walk (bVert i hi) (G.walkVertex R (bH i))}
    (bWalk_len : ∀ (i : Fin s) (hi : (i : ℕ) + 1 < s), (bWalk i hi).length ≤ c + 1)
    (bWalk_close : ∀ (i : Fin s) (hi : (i : ℕ) + 1 < s),
      ∀ z ∈ (bWalk i hi).support, z = bVert i hi ∨ G.dist z (G.walkVertex R (bH i)) ≤ c)
    (bH_lo : ∀ (i : Fin s), (i : ℕ) + 1 < s → 1 ≤ bH i)
    (bH_hi : ∀ (i : Fin s), (i : ℕ) + 1 < s → bH i ≤ (R.length : ℤ) + 1)
    {v₀ w_end : V} (hv₀_H0 : v₀ ∈ Subtype.val '' (H ⟨0, by omega⟩).supp)
    (hw_Hs : w_end ∈ Subtype.val '' (H ⟨s - 1, by omega⟩).supp) (hw_T : w_end ∈ T)
    (p : Fin 2) (i : Fin s) (hi : (i : ℕ) % 2 = (p : ℕ)) :
    let startVert : Fin s → V := fun j ↦ if hj0 : 0 < (j : ℕ) then aVert j hj0 else v₀
    ∃ (t' : V) (_ : t' ∈ T) (W : G.Walk (startVert i) t'),
      ∀ z ∈ W.support, InChain G R c t s hs2 D H aH bH p z := by
  let startVert : Fin s → V := fun j ↦ if hj0 : 0 < (j : ℕ) then aVert j hj0 else v₀
  have hstartVert_H : ∀ j : Fin s, startVert j ∈ Subtype.val '' (H j).supp := fun j ↦ by
    dsimp only [startVert]; split_ifs with hj0
    · exact aVert_H j hj0
    · have h0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [h0]
  let endVert : Fin s → V := fun j ↦ if hjs : (j : ℕ) + 1 < s then bVert j hjs else w_end
  have hendVert_H : ∀ j : Fin s, endVert j ∈ Subtype.val '' (H j).supp := fun j ↦ by
    dsimp only [endVert]; split_ifs with hjs
    · exact bVert_H j hjs
    · have hs' : j = ⟨s - 1, by omega⟩ := Fin.ext (by have := j.is_lt; dsimp only; omega)
      rwa [hs']
  have hQ_ex : ∀ j : Fin s, ∃ Q : G.Walk (startVert j) (endVert j),
      ∀ z ∈ Q.support, z ∈ Subtype.val '' (H j).supp :=
    fun j ↦ exists_superComp_walk R D (hstartVert_H j) (hendVert_H j)
  choose Q_walk hQ_sup using hQ_ex
  suffices ∀ (d : ℕ) (i : Fin s), s - (i : ℕ) = d → (i : ℕ) % 2 = (p : ℕ) →
      ∃ (t' : V) (_ : t' ∈ T) (W : G.Walk (startVert i) t'),
        ∀ z ∈ W.support, InChain G R c t s hs2 D H aH bH p z from
    this (s - (i : ℕ)) i rfl hi
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hd hi
    by_cases hlast : (i : ℕ) + 1 = s
    · have he : endVert i = w_end := by dsimp only [endVert]; exact dite_eq_right (by omega)
      refine ⟨w_end, hw_T, (Q_walk i).copy rfl he, fun z hz ↦ ?_⟩
      rw [Walk.support_copy] at hz
      exact Or.inl ⟨i, hi, hQ_sup i z hz⟩
    · have his : (i : ℕ) + 1 < s := by have := i.is_lt; omega
      have he : endVert i = bVert i his := by dsimp only [endVert]; exact dite_eq_left his
      let Q1 := (Q_walk i).copy rfl he
      let B1 := bWalk i his
      by_cases hpen : (i : ℕ) + 2 = s
      · have hev : G.walkVertex R ((R.length : ℤ) + 1) = v := walkVertex_length_add_one R
        let R1 := (walkSegment R (bH i) ((R.length : ℤ) + 1)).copy rfl hev
        refine ⟨v, hv, Q1.append (B1.append R1), fun z hz ↦ ?_⟩
        rw [Walk.mem_support_append_iff] at hz
        rcases hz with hzQ | hzBR
        · exact Or.inl ⟨i, hi, hQ_sup i z (by simpa [Q1] using hzQ)⟩
        · rw [Walk.mem_support_append_iff] at hzBR
          rcases hzBR with hzB | hzR
          · rcases bWalk_close i his z hzB with rfl | hzc
            · exact Or.inl ⟨i, hi, bVert_H i his⟩
            · exact Or.inr (Or.inl ⟨i, hi, bH i, bH_lo i his, bH_hi i his, Or.inr ⟨his, rfl⟩,
                bVert i his, bVert_H i his, bWalk i his, bWalk_len i his, hzB, hzc⟩)
          · rw [Walk.support_copy] at hzR
            obtain ⟨k, hk1, hk2, hkmin, _, rfl⟩ :=
              mem_walkSegment_support R (bH_lo i his) (bH_hi i his) (by omega) (by omega) hzR
            have hmin_eq : bH i ≤ k := le_trans (le_min le_rfl (bH_hi i his)) hkmin
            have hidx : i = ⟨s - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            exact Or.inr (Or.inr ⟨k, hk1, hk2, rfl, Or.inr (Or.inr ⟨by omega, hidx ▸ hmin_eq⟩)⟩)
      · have hnext : (i : ℕ) + 2 < s := by omega
        let i2 : Fin s := ⟨(i : ℕ) + 2, hnext⟩
        have hi2_pos : 0 < (i2 : ℕ) := by simp [i2]
        have hi2_mod : (i2 : ℕ) % 2 = (p : ℕ) := by simp [i2]; omega
        obtain ⟨t', ht', W2, hW2⟩ := ih (s - (i2 : ℕ)) (by simp [i2]; omega) i2 rfl hi2_mod
        let R1 := walkSegment R (bH i) (aH i2)
        let A2 : G.Walk (G.walkVertex R (aH i2)) (startVert i2) :=
          (aWalk i2 hi2_pos).copy rfl
            (by dsimp only [startVert]; exact (dite_eq_left hi2_pos).symm)
        refine ⟨t', ht', Q1.append (B1.append (R1.append (A2.append W2))), fun z hz ↦ ?_⟩
        rw [Walk.mem_support_append_iff] at hz
        rcases hz with hzQ | hz1
        · exact Or.inl ⟨i, hi, hQ_sup i z (by simpa [Q1] using hzQ)⟩
        · rw [Walk.mem_support_append_iff] at hz1
          rcases hz1 with hzB | hz2
          · rcases bWalk_close i his z hzB with rfl | hzc
            · exact Or.inl ⟨i, hi, bVert_H i his⟩
            · exact Or.inr (Or.inl ⟨i, hi, bH i, bH_lo i his, bH_hi i his, Or.inr ⟨his, rfl⟩,
                bVert i his, bVert_H i his, bWalk i his, bWalk_len i his, hzB, hzc⟩)
          · rw [Walk.mem_support_append_iff] at hz2
            rcases hz2 with hzR | hz3
            · obtain ⟨k, hk1, hk2, hkmin, hkmax, rfl⟩ := mem_walkSegment_support R
                (bH_lo i his) (bH_hi i his) (aH_lo i2 hi2_pos) (aH_hi i2 hi2_pos) hzR
              exact Or.inr (Or.inr ⟨k, hk1, hk2, rfl, Or.inr (Or.inl ⟨i, hi, hnext, hkmin, hkmax⟩)⟩)
            · rw [Walk.mem_support_append_iff] at hz3
              rcases hz3 with hzA | hzW
              · have hcopy : z ∈ (aWalk i2 hi2_pos).support := by simpa [A2] using hzA
                rcases aWalk_close i2 hi2_pos z hcopy with rfl | hzc
                · exact Or.inl ⟨i2, hi2_mod, aVert_H i2 hi2_pos⟩
                · refine Or.inr (Or.inl ⟨i2, hi2_mod, aH i2, aH_lo i2 hi2_pos, aH_hi i2 hi2_pos,
                    Or.inl ⟨hi2_pos, rfl⟩, aVert i2 hi2_pos, aVert_H i2 hi2_pos,
                    (aWalk i2 hi2_pos).reverse, ?_, ?_, hzc⟩)
                  · rw [Walk.length_reverse]; exact aWalk_len i2 hi2_pos
                  · rwa [Walk.support_reverse, List.mem_reverse]
              · exact hW2 z hzW

private lemma inChain_dist_ge_three {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S T : Set V} {u v : V} (R : G.Walk u v)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c ℓ t s : ℕ} (hc : 6 ≤ c) (hℓ : 2 * c + 3 ≤ ℓ)
    (hST : Disjoint S T) (hs2 : 2 ≤ s) (aD bD : Fin t → ℤ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (hD_eq : ∀ i, G.walkIntervalMin R S c (Subtype.val '' (D i).supp) = aD i ∧
      G.walkIntervalMax R T c (Subtype.val '' (D i).supp) = bD i)
    (hD_sep : ∀ i j : Fin t, (i : ℕ) + 3 ≤ (j : ℕ) → 4 * (ℓ : ℤ) ≤ aD j - bD i)
    (H : Fin s →
      (G.induce (walkJointSet G R c t D 2 3 3 8 ∪ offWalkCompUnion G R c t D)).ConnectedComponent)
    (hH_inj : Function.Injective H) {aH bH : Fin s → ℤ}
    (ha_mono : StrictMono aH) (hb_mono : StrictMono bH)
    (ha_sep : ∀ i j : Fin s, i < j → ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1) → (ℓ : ℤ) ≤ aH j - aH i)
    (hb_sep : ∀ i j : Fin s, i < j → ¬ ((i : ℕ) + 2 = s ∧ (j : ℕ) + 1 = s) →
      (ℓ : ℤ) ≤ bH j - bH i)
    (hba_le : ∀ i j : Fin s, (j : ℕ) ≤ (i : ℕ) + 1 → (ℓ : ℤ) ≤ bH i - aH j)
    (hab_ge : ∀ i j : Fin s, (i : ℕ) + 3 ≤ (j : ℕ) → (ℓ : ℤ) ≤ aH j - bH i)
    {p q : Fin 2} (hpq : p ≠ q) {z₁ z₂ : V}
    (hz₁ : InChain G R c t s hs2 D H aH bH p z₁)
    (hz₂ : InChain G R c t s hs2 D H aH bH q z₂) :
    3 ≤ G.dist z₁ z₂ := by
  have hB_B : ∀ (p q : Fin 2), p ≠ q → ∀ {i j : Fin s}, (i : ℕ) % 2 = (p : ℕ) →
      (j : ℕ) % 2 = (q : ℕ) → ∀ {k₁ k₂ : ℤ},
      1 ≤ k₁ → k₁ ≤ (R.length : ℤ) + 1 → 1 ≤ k₂ → k₂ ≤ (R.length : ℤ) + 1 →
      IsBridgeEndpoint aH bH i k₁ → IsBridgeEndpoint aH bH j k₂ →
      ∀ {z₁ z₂ : V}, G.dist z₁ (G.walkVertex R k₁) ≤ c →
      G.dist z₂ (G.walkVertex R k₂) ≤ c → 3 ≤ G.dist z₁ z₂ := by
    intro p q hpq i j hi hj k₁ k₂ h1a h1b h2a h2b hk₁ hk₂ z₁ z₂ hd₁ hd₂
    have hpar : (i : ℕ) % 2 ≠ (j : ℕ) % 2 :=
      fun heq ↦ hpq (Fin.ext (hi.symm.trans (heq.trans hj)))
    have habs := signed_endpoint_abs_ge ha_sep hb_sep hba_le hab_ge hpar hk₁ hk₂
    have hr := dist_walkVertex_walkVertex R hRdist hu hv h1a h1b h2a h2b
    have htri : G.dist (G.walkVertex R k₁) (G.walkVertex R k₂) ≤
        G.dist (G.walkVertex R k₁) z₁ + (G.dist z₁ z₂ + G.dist z₂ (G.walkVertex R k₂)) := calc
      G.dist (G.walkVertex R k₁) (G.walkVertex R k₂)
          ≤ G.dist (G.walkVertex R k₁) z₁ + G.dist z₁ (G.walkVertex R k₂) := hconn.dist_triangle
      _ ≤ G.dist (G.walkVertex R k₁) z₁ + (G.dist z₁ z₂ + G.dist z₂ (G.walkVertex R k₂)) :=
          Nat.add_le_add_left hconn.dist_triangle _
    rw [dist_comm (u := G.walkVertex R k₁) (v := z₁), hr] at htri
    omega
  have h_sym_B_R : ∀ {p q : Fin 2}, p ≠ q → ∀ {i : Fin s}, (i : ℕ) % 2 = (p : ℕ) →
      ∀ {k₁ : ℤ}, 1 ≤ k₁ → k₁ ≤ (R.length : ℤ) + 1 → IsBridgeEndpoint aH bH i k₁ →
      ∀ {z₁ : V}, G.dist z₁ (G.walkVertex R k₁) ≤ c →
      ∀ {k₂ : ℤ}, 1 ≤ k₂ → k₂ ≤ (R.length : ℤ) + 1 → InRSeg aH bH hs2 q k₂ →
      3 ≤ G.dist z₁ (G.walkVertex R k₂) := by
    intro p q hpq i hi k₁ h1a h1b hk₁ z₁ hd₁ k₂ h2a h2b hk₂
    have habs := bridge_rSeg_abs_ge hs2 ha_mono hb_mono ha_sep hb_sep hba_le hab_ge hpq hi hk₁ hk₂
    have hr := dist_walkVertex_walkVertex R hRdist hu hv h1a h1b h2a h2b
    have htri : G.dist (G.walkVertex R k₁) (G.walkVertex R k₂) ≤
        G.dist (G.walkVertex R k₁) z₁ + G.dist z₁ (G.walkVertex R k₂) := hconn.dist_triangle
    rw [dist_comm (u := G.walkVertex R k₁) (v := z₁), hr] at htri
    omega
  rcases hz₁ with ⟨i, hi, hz₁H⟩ | ⟨i, hi, k₁, h1a, h1b, hk₁, f₁, hf₁, A₁, hA₁, hz₁A, hd₁⟩ |
      ⟨k₁, h1a, h1b, rfl, hk₁⟩
  · rcases hz₂ with ⟨j, hj, hz₂H⟩ | ⟨j, hj, k₂, h2a, h2b, hk₂, f₂, hf₂, A₂, hA₂, hz₂A, _⟩ |
        ⟨k₂, h2a, h2b, rfl, hk₂⟩
    · have hne : H i ≠ H j := fun heq ↦ by
        have := hH_inj heq; subst this; exact hpq (Fin.ext (hi.symm.trans hj))
      obtain ⟨q, hq⟩ := (hconn z₁ z₂).exists_walk_length_eq_dist
      have h5 := (superComp_dist_ge_tight R hconn hRdist hu hv hc hℓ hST aD bD D hD_eq hD_sep
        hne hz₁H hz₂H q).1
      omega
    · have hne : H i ≠ H j := fun heq ↦ by
        have := hH_inj heq; subst this; exact hpq (Fin.ext (hi.symm.trans hj))
      exact superComp_to_walk_dist_ge_tight R hconn hRdist hu hv hc hℓ hST aD bD D hD_eq hD_sep
        hne hz₁H hf₂ (walkVertex_mem_support R k₂) A₂ hA₂ hz₂A
    · obtain ⟨⟨z₁', hz₁U⟩, _, hz₁eq⟩ := hz₁H
      dsimp only at hz₁eq; subst hz₁eq
      have h4 : c - 3 ≤ G.walkDist R z₁' := superCompUnion_walkDist_ge R hconn hz₁U
      have hdx := walkDist_le_dist_of_mem_support R z₁' (walkVertex_mem_support R k₂)
      omega
  · rcases hz₂ with ⟨j, hj, hz₂H⟩ | ⟨j, hj, k₂, h2a, h2b, hk₂, f₂, hf₂, A₂, hA₂, hz₂A, hd₂⟩ |
        ⟨k₂, h2a, h2b, rfl, hk₂⟩
    · have hne : H j ≠ H i := fun heq ↦ by
        have := hH_inj heq; subst this; exact hpq (Fin.ext (hi.symm.trans hj))
      rw [dist_comm]
      exact superComp_to_walk_dist_ge_tight R hconn hRdist hu hv hc hℓ hST aD bD D hD_eq hD_sep
        hne hz₂H hf₁ (walkVertex_mem_support R k₁) A₁ hA₁ hz₁A
    · exact hB_B p q hpq hi hj h1a h1b h2a h2b hk₁ hk₂ hd₁ hd₂
    · exact h_sym_B_R hpq hi h1a h1b hk₁ hd₁ h2a h2b hk₂
  · rcases hz₂ with ⟨j, hj, hz₂H⟩ | ⟨j, hj, k₂, h2a, h2b, hk₂, f₂, hf₂, A₂, hA₂, hz₂A, hd₂⟩ |
        ⟨k₂, h2a, h2b, rfl, hk₂⟩
    · obtain ⟨⟨z₂', hz₂U⟩, _, hz₂eq⟩ := hz₂H
      dsimp only at hz₂eq; subst hz₂eq
      have h4 : c - 3 ≤ G.walkDist R z₂' := superCompUnion_walkDist_ge R hconn hz₂U
      have hdx := walkDist_le_dist_of_mem_support R z₂' (walkVertex_mem_support R k₁)
      rw [dist_comm]; omega
    · rw [dist_comm]
      exact h_sym_B_R hpq.symm hj h2a h2b hk₂ hd₂ h1a h1b hk₁
    · have habs := rSeg_rSeg_abs_ge hs2 ha_mono hb_mono ha_sep hb_sep hba_le hab_ge hpq hk₁ hk₂
      rw [dist_walkVertex_walkVertex R hRdist hu hv h1a h1b h2a h2b]
      omega

private lemma twoPaths_of_two_le_superComp {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {S T : Set V} {u v : V} (R : G.Walk u v)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c ℓ t s : ℕ} (hc : 6 ≤ c) (hℓ : 2 * c + 3 ≤ ℓ)
    (hST : Disjoint S T) (hs2 : 2 ≤ s) (hno2 : ¬ G.HasDistSeparatedPaths S T 2 3)
    (aD bD : Fin t → ℤ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (hD_eq : ∀ i, G.walkIntervalMin R S c (Subtype.val '' (D i).supp) = aD i ∧
      G.walkIntervalMax R T c (Subtype.val '' (D i).supp) = bD i)
    (hD_sep : ∀ i j : Fin t, (i : ℕ) + 3 ≤ (j : ℕ) → 4 * (ℓ : ℤ) ≤ aD j - bD i)
    (H : Fin s →
      (G.induce (walkJointSet G R c t D 2 3 3 8 ∪ offWalkCompUnion G R c t D)).ConnectedComponent)
    (hH_inj : Function.Injective H) {aH bH : Fin s → ℤ}
    (Fcore : (G.induce
      (walkJointSet G R c t D 2 3 3 8 ∪ offWalkCompUnion G R c t D)).ConnectedComponent → Set V)
    (hFcore_sub : ∀ F, Fcore F ⊆ Subtype.val '' F.supp)
    (hFcore_ne : ∀ F, (Fcore F).Nonempty)
    (hFcore_mem : ∀ F, Fcore F ⊆ offWalkCompUnion G R c t D ∪ {x : V | G.walkDist R x ≤ c})
    (hH_eq : ∀ i : Fin s, G.walkIntervalMin R S c (Fcore (H i)) = aH i ∧
      G.walkIntervalMax R T c (Fcore (H i)) = bH i)
    (ha_mono : StrictMono aH) (hb_mono : StrictMono bH)
    (hb_all : ∀ i : Fin s, aH i ≤ bH i ∧ bH i ≤ (R.length : ℤ) + 2)
    (ha0 : aH ⟨0, by omega⟩ = 0) (hbs : bH ⟨s - 1, by omega⟩ = (R.length : ℤ) + 2)
    (ha_sep : ∀ i j : Fin s, i < j → ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1) → (ℓ : ℤ) ≤ aH j - aH i)
    (hb_sep : ∀ i j : Fin s, i < j → ¬ ((i : ℕ) + 2 = s ∧ (j : ℕ) + 1 = s) →
      (ℓ : ℤ) ≤ bH j - bH i)
    (hba_le : ∀ i j : Fin s, (j : ℕ) ≤ (i : ℕ) + 1 → (ℓ : ℤ) ≤ bH i - aH j)
    (hab_ge : ∀ i j : Fin s, (i : ℕ) + 3 ≤ (j : ℕ) → (ℓ : ℤ) ≤ aH j - bH i)
    {v₀ w_end : V} (hv₀_S : v₀ ∈ S) (hw_T : w_end ∈ T)
    (hv₀_H0 : v₀ ∈ Subtype.val '' (H ⟨0, by omega⟩).supp)
    (hw_Hs : w_end ∈ Subtype.val '' (H ⟨s - 1, by omega⟩).supp) : False := by
  have hA_ex : ∀ (i : Fin s), 0 < (i : ℕ) →
      ∃ aV ∈ Subtype.val '' (H i).supp, ∃ A : G.Walk (G.walkVertex R (aH i)) aV,
        A.length ≤ c + 1 ∧ (∀ z ∈ A.support, z = aV ∨ G.dist z (G.walkVertex R (aH i)) ≤ c) ∧
        1 ≤ aH i ∧ aH i ≤ (R.length : ℤ) + 1 := fun i hi0 ↦ by
    have hi1 : 1 ≤ aH i := by
      have hlt := ha_mono (Fin.lt_def.mpr hi0 : (⟨0, by omega⟩ : Fin s) < i)
      rw [ha0] at hlt; omega
    have hi2 : aH i ≤ (R.length : ℤ) + 1 := by
      have hba := hba_le i i (by omega); have hle := (hb_all i).2; omega
    obtain ⟨x, hxC, hax⟩ := exists_mem_eq_walkIntervalMin R c hST (hFcore_ne (H i))
    have hdx : G.walkLeftCoord R S c x = aH i := hax.trans (hH_eq i).1
    obtain ⟨_, _, hdist⟩ := walkLeftCoord_pos_imp R c (by omega : 1 ≤ G.walkLeftCoord R S c x)
    obtain ⟨f, hfH, Af, hAlen, hAclose⟩ := exists_walk_to_walkVertex_le R hconn D
      (hFcore_sub _ hxC) (hFcore_mem _ hxC) (hdx ▸ hdist)
    refine ⟨f, hfH, Af.reverse, by rw [Walk.length_reverse]; exact hAlen, fun z hz ↦ ?_, hi1, hi2⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hAclose z hz
  have hB_ex : ∀ (i : Fin s), (i : ℕ) + 1 < s →
      ∃ bV ∈ Subtype.val '' (H i).supp, ∃ B : G.Walk bV (G.walkVertex R (bH i)),
        B.length ≤ c + 1 ∧ (∀ z ∈ B.support, z = bV ∨ G.dist z (G.walkVertex R (bH i)) ≤ c) ∧
        1 ≤ bH i ∧ bH i ≤ (R.length : ℤ) + 1 := fun i his ↦ by
    have hi2 : bH i ≤ (R.length : ℤ) + 1 := by
      have hlt := hb_mono (Fin.lt_def.mpr (by dsimp only; omega) : i < ⟨s - 1, by omega⟩)
      rw [hbs] at hlt; omega
    have hi1 : 1 ≤ bH i := by have hba := hba_le i ⟨0, by omega⟩ (by dsimp only; omega); omega
    obtain ⟨x, hxC, hbx⟩ := exists_mem_eq_walkIntervalMax R c hST (hFcore_ne (H i))
    have hdx : G.walkRightCoord R T c x = bH i := hbx.trans (hH_eq i).2
    obtain ⟨_, _, hdist⟩ := walkRightCoord_lt_top_imp R c
      (by omega : G.walkRightCoord R T c x ≤ (R.length : ℤ) + 1)
    obtain ⟨f, hfH, Bf, hBlen, hBclose⟩ := exists_walk_to_walkVertex_le R hconn D
      (hFcore_sub _ hxC) (hFcore_mem _ hxC) (hdx ▸ hdist)
    exact ⟨f, hfH, Bf, hBlen, hBclose, hi1, hi2⟩
  choose aVert aVert_H aWalk aWalk_len aWalk_close aH_lo aH_hi using hA_ex
  choose bVert bVert_H bWalk bWalk_len bWalk_close bH_lo bH_hi using hB_ex
  let startVert : Fin s → V := fun i ↦ if hi0 : 0 < (i : ℕ) then aVert i hi0 else v₀
  have hbuild := exists_inChain_walk_from R hv hs2 D H aVert_H aWalk_len aWalk_close aH_lo aH_hi
    bVert_H bWalk_len bWalk_close bH_lo bH_hi hv₀_H0 hw_Hs hw_T
  obtain ⟨t₀, ht₀, W₀, hW₀⟩ := hbuild 0 ⟨0, by omega⟩ (by simp)
  let W₀' : G.Walk v₀ t₀ :=
    W₀.copy (by dsimp only [startVert]; exact dite_eq_right (Nat.not_lt_zero _)) rfl
  have hW₀' : ∀ z ∈ W₀'.support, InChain G R c t s hs2 D H aH bH 0 z := fun z hz ↦
    hW₀ z (by rw [Walk.support_copy] at hz; exact hz)
  let i1 : Fin s := ⟨1, hs2⟩
  obtain ⟨t₁, ht₁, W₁_tail, hW₁_tail⟩ := hbuild 1 i1 (by simp [i1])
  have hi1_pos : 0 < (i1 : ℕ) := by simp [i1]
  have hw1 : G.walkVertex R 1 = u := by
    rw [walkVertex_def]; exact R.getVert_zero
  let R0 := (walkSegment R 1 (aH i1)).copy hw1 rfl
  let A1 : G.Walk (G.walkVertex R (aH i1)) (startVert i1) :=
    (aWalk i1 hi1_pos).copy rfl (by dsimp only [startVert]; exact (dite_eq_left hi1_pos).symm)
  let W₁ := R0.append (A1.append W₁_tail)
  have hW₁ : ∀ z ∈ W₁.support, InChain G R c t s hs2 D H aH bH 1 z := fun z hz ↦ by
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hzR | hzAW
    · rw [Walk.support_copy] at hzR
      obtain ⟨k, hk1, hk2, _, hkmax, rfl⟩ := mem_walkSegment_support R
        le_rfl (by omega) (aH_lo i1 hi1_pos) (aH_hi i1 hi1_pos) hzR
      exact Or.inr (Or.inr ⟨k, hk1, hk2, rfl,
        Or.inl ⟨rfl, le_trans hkmax (max_le (aH_lo i1 hi1_pos) le_rfl)⟩⟩)
    · rw [Walk.mem_support_append_iff] at hzAW
      rcases hzAW with hzA | hzW
      · have hcopy : z ∈ (aWalk i1 hi1_pos).support := by simpa [A1] using hzA
        rcases aWalk_close i1 hi1_pos z hcopy with rfl | hzc
        · exact Or.inl ⟨i1, by simp [i1], aVert_H i1 hi1_pos⟩
        · refine Or.inr (Or.inl ⟨i1, by simp [i1], aH i1, aH_lo i1 hi1_pos, aH_hi i1 hi1_pos,
            Or.inl ⟨hi1_pos, rfl⟩, aVert i1 hi1_pos, aVert_H i1 hi1_pos,
            (aWalk i1 hi1_pos).reverse, by rw [Walk.length_reverse]; exact aWalk_len i1 hi1_pos,
            ?_, hzc⟩)
          rwa [Walk.support_reverse, List.mem_reverse]
      · exact hW₁_tail z hzW
  refine hno2 (hasDistSeparatedPaths_iff_exists_walks.mpr ?_)
  let a : Fin 2 → V := fun i ↦ if i = 0 then v₀ else u
  let b : Fin 2 → V := fun i ↦ if i = 0 then t₀ else t₁
  let P : ∀ i : Fin 2, G.Walk (a i) (b i)
    | ⟨0, _⟩ => W₀'
    | ⟨1, _⟩ => W₁
  refine ⟨a, b, P, fun i ↦ by fin_cases i <;> simp [a, hv₀_S, hu],
    fun i ↦ by fin_cases i <;> simp [b, ht₀, ht₁], fun i j hij ↦ ?_⟩
  dsimp only; rw [le_edistSets_iff]; intro z₁ hz₁ z₂ hz₂
  have hin1 : InChain G R c t s hs2 D H aH bH i z₁ := by
    fin_cases i
    · exact hW₀' z₁ (by simpa [P] using hz₁)
    · exact hW₁ z₁ (by simpa [P] using hz₁)
  have hin2 : InChain G R c t s hs2 D H aH bH j z₂ := by
    fin_cases j
    · exact hW₀' z₂ (by simpa [P] using hz₂)
    · exact hW₁ z₂ (by simpa [P] using hz₂)
  have h3 := inChain_dist_ge_three hconn R hRdist hu hv hc hℓ hST hs2 aD bD D hD_eq hD_sep H hH_inj
    ha_mono hb_mono ha_sep hb_sep hba_le hab_ge hij hin1 hin2
  change (3 : ℕ∞) ≤ G.edist z₁ z₂
  rw [← (hconn z₁ z₂).coe_dist_eq_edist]
  exact Nat.cast_le.mpr h3

private theorem exists_distSeparatedPaths_two_or_singleton_connected {V : Type*}
    (G : SimpleGraph V) (hconn : G.Connected) (S T : Set V) {c ℓ : ℕ}
    (hc : 6 ≤ c) (hℓ : 2 * c + 3 ≤ ℓ)
    (hno2 : ¬ G.HasDistSeparatedPaths S T 2 3)
    (hnoSep : ∀ x : V, ¬ G.IsCoarseSeparator S T (8 * ℓ + c + 2) {x}) : False := by
  classical
  obtain ⟨x₀⟩ := hconn.nonempty
  have hnx₀ := hnoSep x₀
  rw [isCoarseSeparator_iff] at hnx₀
  push Not at hnx₀
  obtain ⟨u₀, hu₀, v₀, hv₀, p₀, _, _⟩ := hnx₀
  have hex_len : ∃ n : ℕ, ∃ u ∈ S, ∃ v ∈ T, ∃ R : G.Walk u v, R.length = n :=
    ⟨p₀.length, u₀, hu₀, v₀, hv₀, p₀, rfl⟩
  obtain ⟨u, hu, v, hv, R, hR_len⟩ := Nat.find_spec hex_len
  have hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length := fun x hx y hy p ↦ by
    rw [hR_len]; exact Nat.find_min' hex_len ⟨x, hx, y, hy, p, rfl⟩
  have hL : 16 * ℓ ≤ R.length + 2 := walkLength_add_two_ge R hconn hRdist hu hv hno2 hnoSep
  have hST : Disjoint S T := Set.disjoint_left.mpr fun x hxS hxT ↦ by
    have h0 := hRdist x hxS x hxT Walk.nil
    simp only [Walk.length_nil] at h0; omega
  let Wset : Set V := {x : V | G.walkDist R x ≤ c}
  let ℋ₀ := (fun C : (G.induce Wsetᶜ).ConnectedComponent ↦
    (G.walkIntervalMin R S c (Subtype.val '' C.supp),
      G.walkIntervalMax R T c (Subtype.val '' C.supp))) '' Set.univ
  have hℋ₀ : ℋ₀.IsPowerfulIntervalSet (16 * (ℓ : ℤ)) ((R.length : ℤ) + 2) :=
    offWalkBall_isPowerfulIntervalSet_tight R hconn hRdist hu hv hc hℓ hL hnoSep
  have h16 : (16 : ℤ) * (ℓ : ℤ) = 4 * (4 * (ℓ : ℤ)) := by ring
  obtain ⟨ℋ_D, t, aD, bD, hsub_D, hpow_D, hstd_D, _, _, _, hD_sep⟩ :=
    (h16 ▸ hℋ₀).exists_standardForm_quarter_powerful_signed
      (by omega : (0 : ℤ) < 4 * (ℓ : ℤ)) (by omega)
  have hpow_D' := (Set.isPowerfulIntervalSet_iff ℋ_D (4 * (ℓ : ℤ)) ((R.length : ℤ) + 2)).mp hpow_D
  have hstd_D' := (Set.isIntervalStandardForm_iff ℋ_D ((R.length : ℤ) + 2) t aD bD).mp hstd_D
  have hD_ex : ∀ i : Fin t, ∃ C : (G.induce Wsetᶜ).ConnectedComponent,
      G.walkIntervalMin R S c (Subtype.val '' C.supp) = aD i ∧
      G.walkIntervalMax R T c (Subtype.val '' C.supp) = bD i := fun i ↦ by
    obtain ⟨C, _, hC⟩ := hsub_D (hstd_D'.2.1 ▸ Set.mem_range_self i)
    exact ⟨C, congrArg Prod.fst hC, congrArg Prod.snd hC⟩
  choose D hD_eq using hD_ex
  let Uset : Set V := walkJointSet G R c t D 2 3 3 8 ∪ offWalkCompUnion G R c t D
  let Fcore : (G.induce Uset).ConnectedComponent → Set V :=
    fun F ↦ Subtype.val '' F.supp ∩ (offWalkCompUnion G R c t D ∪ Wset)
  have hFcore_sub : ∀ F, Fcore F ⊆ Subtype.val '' F.supp := fun _ ↦ Set.inter_subset_left
  have hFcore_mem : ∀ F, Fcore F ⊆ offWalkCompUnion G R c t D ∪ Wset :=
    fun _ ↦ Set.inter_subset_right
  have hFcore_ne : ∀ F, (Fcore F).Nonempty := fun F ↦ by
    obtain ⟨y, hyF, hyΔ⟩ :=
      exists_offWalkCompUnion_mem_superComp R D (by decide : 0 < 2) (by decide : 0 < 3) F
    exact ⟨y, hyF, Or.inl hyΔ⟩
  let ℋ_F := (fun F : (G.induce Uset).ConnectedComponent ↦
    (G.walkIntervalMin R S c (Fcore F), G.walkIntervalMax R T c (Fcore F))) '' Set.univ
  have hℋ_F : ℋ_F.IsPowerfulIntervalSet (4 * (ℓ : ℤ)) ((R.length : ℤ) + 2) := by
    rw [Set.isPowerfulIntervalSet_iff]
    refine ⟨by omega, by omega, ?_, fun h hh0 hhn ↦ ?_⟩
    · rintro _ ⟨F, _, rfl⟩
      exact walkIntervalMin_le_walkIntervalMax R c hST (hFcore_ne F)
    · obtain ⟨p, hp, hcap⟩ := (Set.setCapturesInterval_iff _ _).mp (hpow_D'.2.2.2 h hh0 hhn)
      rw [hstd_D'.2.1] at hp
      obtain ⟨i, rfl⟩ := hp
      obtain ⟨⟨x₀', hx₀W⟩, hx₀_supp⟩ := (D i).nonempty_supp
      have hx₀Δ : x₀' ∈ offWalkCompUnion G R c t D :=
        (mem_offWalkCompUnion_iff R c t D).mpr ⟨i, ⟨x₀', hx₀W⟩, hx₀_supp, rfl⟩
      let F := (G.induce Uset).connectedComponentMk ⟨x₀', Or.inr hx₀Δ⟩
      have hx₀F : x₀' ∈ Subtype.val '' F.supp := ⟨⟨x₀', Or.inr hx₀Δ⟩, rfl, rfl⟩
      have hsub_core : Subtype.val '' (D i).supp ⊆ Fcore F := fun z hz ↦
        ⟨offWalkComp_subset_superComp R ⟨⟨x₀', hx₀W⟩, hx₀_supp, rfl⟩ hx₀F hz,
          Or.inl ((mem_offWalkCompUnion_iff R c t D).mpr ⟨i, hz⟩)⟩
      have hmono := walkInterval_bounds_mono R c hST
        ((D i).nonempty_supp.image Subtype.val) hsub_core
      have heqi := hD_eq i
      refine ⟨(G.walkIntervalMin R S c (Fcore F), G.walkIntervalMax R T c (Fcore F)),
        ⟨F, Set.mem_univ _, rfl⟩, ?_⟩
      rw [Set.intervalCaptures_mk] at hcap ⊢
      exact ⟨by omega, hcap.2.1, by omega⟩
  obtain ⟨ℋ_H, s, aH, bH, hsub_H, hpow_H, hstd_H, ha_sep, hb_sep, hba_le, hab_ge⟩ :=
    hℋ_F.exists_standardForm_quarter_powerful_signed (by omega : (0 : ℤ) < ℓ) (by omega)
  have hstd_H' := (Set.isIntervalStandardForm_iff ℋ_H ((R.length : ℤ) + 2) s aH bH).mp hstd_H
  have hH_ex : ∀ i : Fin s, ∃ F : (G.induce Uset).ConnectedComponent,
      G.walkIntervalMin R S c (Fcore F) = aH i ∧ G.walkIntervalMax R T c (Fcore F) = bH i :=
    fun i ↦ by
      obtain ⟨F, _, hF⟩ := hsub_H (hstd_H'.2.1 ▸ Set.mem_range_self i)
      exact ⟨F, congrArg Prod.fst hF, congrArg Prod.snd hF⟩
  choose H hH_eq using hH_ex
  have hH_inj : Function.Injective H := fun i j hij ↦ by
    have hai := (hH_eq i).1
    rw [hij] at hai
    exact hstd_H'.2.2.1.injective (hai.symm.trans (hH_eq j).1)
  have ha0 : aH ⟨0, hstd_H'.1⟩ = 0 := hpow_H.first_eq_zero hstd_H
  have hbs : bH ⟨s - 1, Nat.sub_lt hstd_H'.1 Nat.one_pos⟩ = (R.length : ℤ) + 2 :=
    hpow_H.last_eq_n hstd_H
  obtain ⟨v₀', hv₀'_C, hv₀_S, _⟩ := exists_mem_source_of_walkIntervalMin_eq_zero R c hST
    (hFcore_ne (H ⟨0, hstd_H'.1⟩)) ((hH_eq ⟨0, hstd_H'.1⟩).1.trans ha0)
  obtain ⟨w_end, hw_C, hw_T, _⟩ := exists_mem_target_of_walkIntervalMax_eq_add_two R c hST
    (hFcore_ne (H ⟨s - 1, Nat.sub_lt hstd_H'.1 Nat.one_pos⟩))
    ((hH_eq ⟨s - 1, Nat.sub_lt hstd_H'.1 Nat.one_pos⟩).2.trans hbs)
  rcases Nat.eq_or_lt_of_le hstd_H'.1 with hs1 | hs2
  · exact twoPaths_of_single_superComp hconn R hu hv hc hno2 hstd_H'.1 hs1.symm
      hv₀_S hw_T (hFcore_sub _ hv₀'_C) (hFcore_sub _ hw_C)
  · exact twoPaths_of_two_le_superComp hconn R hRdist hu hv hc hℓ hST hs2 hno2 aD bD D hD_eq
      hD_sep H hH_inj Fcore hFcore_sub hFcore_ne hFcore_mem hH_eq hstd_H'.2.2.1 hstd_H'.2.2.2.1
      (fun i ↦ ⟨(hstd_H'.2.2.2.2 i).2.1, (hstd_H'.2.2.2.2 i).2.2⟩)
      ha0 hbs ha_sep hb_sep hba_le hab_ge hv₀_S hw_T (hFcore_sub _ hv₀'_C) (hFcore_sub _ hw_C)

end TightConnectedTwoPaths

/-! ### 3. Public `k = 2` Theorems at Radius `128`, All-Distance Corollaries, and Witnesses -/

section PublicTightTwoPaths

/-- **Parametric two-path coarse Menger theorem (tightened thresholds)**: on any nonempty simple
graph `G` and vertex sets `S, T ⊆ V`, for all `c ≥ 6` and `ℓ ≥ 2 * c + 3`, either `G` contains two
`S`–`T` paths at distance at least `3`, or some single closed ball of radius `8 * ℓ + c + 2`
separates `S` from `T`. -/
theorem exists_distSeparatedPaths_two_or_singleton_separator_tight {V : Type*} [Nonempty V]
    (G : SimpleGraph V) (S T : Set V) {c ℓ : ℕ} (hc : 6 ≤ c) (hℓ : 2 * c + 3 ≤ ℓ) :
    G.HasDistSeparatedPaths S T 2 3 ∨
      ∃ x : V, G.IsCoarseSeparator S T (8 * ℓ + c + 2) {x} := by
  by_contra hbad
  rw [not_or] at hbad
  rcases hbad with ⟨hno2, hnoSep⟩
  push Not at hnoSep
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hnx₀ := hnoSep x₀
  rw [isCoarseSeparator_iff] at hnx₀
  push Not at hnx₀
  obtain ⟨u₀, hu₀, v₀, hv₀, p₀, _, _⟩ := hnx₀
  exact exists_distSeparatedPaths_two_or_singleton_connected
    (G.induce {v : V | G.Reachable u₀ v})
    (induce_reachableComponent_connected G u₀)
    (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T) hc hℓ
    (not_hasDistSeparatedPaths_component hno2)
    (not_isCoarseSeparator_component hu₀ hv₀ p₀ hno2 hnoSep)

/-- **Two-path coarse Menger theorem at radius `128`**: on any nonempty simple graph `G`, either `G`
contains two `S`–`T` paths at distance at least `3`, or some single closed ball of radius `128`
separates `S` from `T`. -/
theorem exists_distSeparatedPaths_two_or_singleton_128 {V : Type*} [Nonempty V]
    (G : SimpleGraph V) (S T : Set V) :
    G.HasDistSeparatedPaths S T 2 3 ∨ ∃ x : V, G.IsCoarseSeparator S T 128 {x} :=
  exists_distSeparatedPaths_two_or_singleton_separator_tight G S T (c := 6) (ℓ := 15)
    (by decide) (by decide)

/-- **All-distance two-path coarse Menger dichotomy (`d ≥ 1`, radius `128 * d`, separation
`d + 1`)**: on any nonempty simple graph `G` and any `d ≥ 1`, either `G` contains two `S`–`T` paths
at distance at least `d + 1`, or some single closed ball of radius `128 * d` separates `S` from
`T`. -/
theorem exists_distSeparatedPaths_two_add_one_or_singleton_128_mul {V : Type*} [Nonempty V]
    (G : SimpleGraph V) (S T : Set V) {d : ℕ} (hd : 1 ≤ d) :
    G.HasDistSeparatedPaths S T 2 (d + 1) ∨
      ∃ x : V, G.IsCoarseSeparator S T (128 * d) {x} := by
  rcases exists_distSeparatedPaths_two_or_singleton_128 (G.graphPower d) S T with
    hpaths | ⟨x, hsep⟩
  · exact Or.inl hpaths.of_graphPower_three
  · refine Or.inr ⟨x, ?_⟩
    rw [mul_comm]
    exact hsep.of_graphPower hd

/-- **All-distance two-path coarse Menger dichotomy (`d : ℕ`, radius `129 * d`)**: on any nonempty
simple graph `G` and any `d : ℕ`, either `G` contains two `S`–`T` paths at distance at least `d`,
or some single closed ball of radius `129 * d` separates `S` from `T`. -/
theorem exists_distSeparatedPaths_two_or_singleton_129_mul {V : Type*} [Nonempty V]
    (G : SimpleGraph V) (S T : Set V) (d : ℕ) :
    G.HasDistSeparatedPaths S T 2 d ∨
      ∃ x : V, G.IsCoarseSeparator S T (129 * d) {x} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_cases hex : ∃ u ∈ S, ∃ v ∈ T, Nonempty (G.Walk u v)
    · classical
      obtain ⟨u, hu, v, hv, ⟨p⟩⟩ := hex
      refine Or.inl ⟨fun _ ↦ u, fun _ ↦ v, fun _ ↦ p.toPath, fun _ ↦ hu, fun _ ↦ hv,
        fun _ ↦ p.toPath.isPath, fun _ _ _ ↦ ?_⟩
      dsimp only
      simp
    · obtain ⟨x⟩ := ‹Nonempty V›
      exact Or.inr ⟨x, isCoarseSeparator_zero_iff.mpr fun u hu v hv p _ ↦
        False.elim (hex ⟨u, hu, v, hv, ⟨p⟩⟩)⟩
  · rcases exists_distSeparatedPaths_two_add_one_or_singleton_128_mul G S T hd with
      hpaths | ⟨x, hsep⟩
    · exact Or.inl (hpaths.anti_dist (Nat.le_succ d))
    · exact Or.inr ⟨x, hsep.mono_radius (Nat.mul_le_mul_right d (by decide))⟩

/-- Object-wise `(2, 3, 1, 8 * ℓ + c + 2)` coarse Menger property on arbitrary simple graphs
(including empty vertex types), for all `c ≥ 6` and `ℓ ≥ 2 * c + 3`. -/
theorem hasCoarseMengerProp_two_three_param_tight {V : Type*} (G : SimpleGraph V) (S T : Set V)
    {c ℓ : ℕ} (hc : 6 ≤ c) (hℓ : 2 * c + 3 ≤ ℓ) :
    G.HasCoarseMengerProp S T 2 3 1 (8 * ℓ + c + 2) := by
  rcases isEmpty_or_nonempty V with hemp | hne
  · refine Or.inr ⟨∅, by simp, fun u _ _ _ _ _ ↦ False.elim (hemp.false u)⟩
  · rcases exists_distSeparatedPaths_two_or_singleton_separator_tight G S T hc hℓ with h2 | ⟨x, hx⟩
    · exact Or.inl h2
    · exact Or.inr ⟨{x}, by simp, hx⟩

/-- Unconditional object-wise `(2, 3, 1, 128)` coarse Menger property on arbitrary simple graphs
`G : SimpleGraph V` and all vertex subsets `S, T ⊆ V`. -/
theorem hasCoarseMengerProp_two_three_128 {V : Type*} (G : SimpleGraph V) (S T : Set V) :
    G.HasCoarseMengerProp S T 2 3 1 128 :=
  hasCoarseMengerProp_two_three_param_tight G S T (c := 6) (ℓ := 15) (by decide) (by decide)

private lemma walk_val_diff_le_length_pathGraph_six {u v : Fin 6}
    (p : (pathGraph 6).Walk u v) : (u : ℕ) ≤ (v : ℕ) + p.length ∧ (v : ℕ) ≤ (u : ℕ) + p.length := by
  induction p with
  | nil => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | @cons _ _ _ hadj _ _ => rw [pathGraph_adj] at hadj; rw [Walk.length_cons]; omega

-- Path-branch dichotomy witness for `hasCoarseMengerProp_two_three_128`: on `pathGraph 6`, the
-- paths `0 — 1` and `5 — 4` between `{0, 5}` and `{1, 4}` lie at pairwise distance at least `3`,
-- precluding any `1`-ball separator of radius `1`.
example :
    (pathGraph 6).HasDistSeparatedPaths ({0, 5} : Set (Fin 6)) ({1, 4} : Set (Fin 6)) 2 3 ∧
      ¬ (pathGraph 6).HasCoarseSeparatorCardLe
          ({0, 5} : Set (Fin 6)) ({1, 4} : Set (Fin 6)) 1 1 ∧
      (pathGraph 6).HasCoarseMengerProp
          ({0, 5} : Set (Fin 6)) ({1, 4} : Set (Fin 6)) 2 3 1 128 := by
  have h01 : (pathGraph 6).Adj 0 1 := by simp [pathGraph_adj]
  have h54 : (pathGraph 6).Adj 5 4 := by simp [pathGraph_adj]
  have hed_ge : ∀ u v : Fin 6, (((u : ℕ) - (v : ℕ) : ℕ) : ℕ∞) ≤ (pathGraph 6).edist u v ∧
      (((v : ℕ) - (u : ℕ) : ℕ) : ℕ∞) ≤ (pathGraph 6).edist u v := fun u v ↦ by
    by_cases htop : (pathGraph 6).edist u v = ⊤
    · rw [htop]; exact ⟨le_top, le_top⟩
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
      have hdiff := walk_val_diff_le_length_pathGraph_six p
      rw [← hp]; exact ⟨Nat.cast_le.mpr (by omega), Nat.cast_le.mpr (by omega)⟩
  let a : Fin 2 → Fin 6 := fun i ↦ if i = 0 then 0 else 5
  let b : Fin 2 → Fin 6 := fun i ↦ if i = 0 then 1 else 4
  let P : ∀ i : Fin 2, (pathGraph 6).Walk (a i) (b i)
    | ⟨0, _⟩ => h01.toWalk
    | ⟨1, _⟩ => h54.toWalk
  have hpaths :
      (pathGraph 6).HasDistSeparatedPaths ({0, 5} : Set (Fin 6)) ({1, 4} : Set (Fin 6)) 2 3 := by
    refine ⟨a, b, P, fun i ↦ by fin_cases i <;> simp [a], fun i ↦ by fin_cases i <;> simp [b],
      fun i ↦ by fin_cases i <;> exact Adj.isPath_toWalk _, fun i j hij ↦ ?_⟩
    dsimp only; rw [le_edistSets_iff]; intro x hx y hy
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have hx' : x = 0 ∨ x = 1 := by simpa [P, a, b] using hx
      have hy' : y = 5 ∨ y = 4 := by simpa [P, a, b] using hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact (by norm_num : (3 : ℕ∞) ≤ ((5 - 0 : ℕ) : ℕ∞)).trans (hed_ge 0 5).2
      · exact (by norm_num : (3 : ℕ∞) ≤ ((4 - 0 : ℕ) : ℕ∞)).trans (hed_ge 0 4).2
      · exact (by norm_num : (3 : ℕ∞) ≤ ((5 - 1 : ℕ) : ℕ∞)).trans (hed_ge 1 5).2
      · exact (by norm_num : (3 : ℕ∞) ≤ ((4 - 1 : ℕ) : ℕ∞)).trans (hed_ge 1 4).2
    · have hx' : x = 5 ∨ x = 4 := by simpa [P, a, b] using hx
      have hy' : y = 0 ∨ y = 1 := by simpa [P, a, b] using hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact (by norm_num : (3 : ℕ∞) ≤ ((5 - 0 : ℕ) : ℕ∞)).trans (hed_ge 5 0).1
      · exact (by norm_num : (3 : ℕ∞) ≤ ((5 - 1 : ℕ) : ℕ∞)).trans (hed_ge 5 1).1
      · exact (by norm_num : (3 : ℕ∞) ≤ ((4 - 0 : ℕ) : ℕ∞)).trans (hed_ge 4 0).1
      · exact (by norm_num : (3 : ℕ∞) ≤ ((4 - 1 : ℕ) : ℕ∞)).trans (hed_ge 4 1).1
    · exact absurd rfl hij
  exact ⟨hpaths,
    not_hasCoarseSeparatorCardLe_of_hasDistSeparatedPaths hpaths (by decide) (by decide),
    Or.inl hpaths⟩

-- Separator-branch dichotomy witness for `hasCoarseMengerProp_two_three_128`: on
-- `completeBipartiteGraph (Fin 3) (Fin 3)`, no two `S`–`T` paths lie at distance at least `3`,
-- whereas the single ball centered at `Sum.inl 0` separates `S` from `T` at radius `128`.
example :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).HasDistSeparatedPaths
        (Set.range Sum.inl) (Set.range Sum.inr) 2 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).HasCoarseSeparatorCardLe
        (Set.range Sum.inl) (Set.range Sum.inr) 1 128 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).HasCoarseMengerProp
        (Set.range Sum.inl) (Set.range Sum.inr) 2 3 1 128 := by
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  have hno : ¬ G.HasDistSeparatedPaths (Set.range Sum.inl) (Set.range Sum.inr) 2 3 := by
    rintro ⟨a, b, P, ha, hb, _, hpair⟩
    obtain ⟨x₀, hx₀⟩ := ha 0
    obtain ⟨y₁, hy₁⟩ := hb 1
    have hadj : G.Adj (a 0) (b 1) := by rw [← hx₀, ← hy₁]; simp [G]
    have h3 := le_edistSets_iff.mp (hpair (by decide : (0 : Fin 2) ≠ 1))
      (a 0) (P 0).start_mem_support (b 1) (P 1).end_mem_support
    rw [edist_eq_one_iff_adj.mpr hadj] at h3
    exact (by norm_num : ¬ (3 : ℕ∞) ≤ 1) h3
  have hsep : G.HasCoarseSeparatorCardLe (Set.range Sum.inl) (Set.range Sum.inr) 1 128 := by
    refine ⟨{Sum.inl 0}, by simp, fun u hu v _ p _ ↦ ?_⟩
    obtain ⟨x₀, rfl⟩ := hu
    refine ⟨Sum.inl 0, Set.mem_singleton _, Sum.inl x₀, p.start_mem_support, ?_⟩
    have hle2 : G.edist (Sum.inl 0) (Sum.inl x₀) ≤ 2 := by
      calc G.edist (Sum.inl 0) (Sum.inl x₀)
          ≤ G.edist (Sum.inl 0) (Sum.inr 0) + G.edist (Sum.inr 0) (Sum.inl x₀) :=
              G.edist_triangle
        _ = 1 + 1 := by
            rw [edist_eq_one_iff_adj.mpr (by simp [G]),
              edist_eq_one_iff_adj.mpr (by simp [G])]
        _ = 2 := by norm_num
    exact hle2.trans (by norm_num)
  exact ⟨hno, hsep, Or.inr hsep⟩

end PublicTightTwoPaths

end SimpleGraph
