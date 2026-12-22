module

public import PaperLib.Probability.SpinGlassConformalKPZ.TriangularArm

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Circle.AddCircle

/-!
# Three-Arc Hexagonal Domains and `ZMod 2` Dual-Cut Potentials

This module develops three-arc corner configurations and `ZMod 2` dual-potential theory on a
hexagonal Jordan domain `D`:
1. `IsThreeArcCorners` and its cyclic rotation `IsThreeArcCorners.rot`, together with the
   6-edge CCW cycle `faceEdge` around every triangular face `f : ℤ × ℤ` and dual-graph
   connectivity (`inDomStep_connected`) on `domVerts D`.
2. Simply-connected `ZMod 2` cohomology vanishing (`exists_dualPotential_of_even_face_deg` and
   `dualPotential_unique`): every symmetric dual-edge cocycle `C : HexDirEdge → ZMod 2` with
   vanishing face sums on `D` is the coboundary of a potential `ψ : HexVertex → ZMod 2` with
   `ψ e₀.1 = 0`, unique on `domVerts D`.
-/

@[expose] public section

namespace ProbabilityTheory

open Set Finset

/-! ### Section 1: Three-Arc Corners and Face-Boundary Cycles -/

section ThreeArcAndFaces

/-- Convex three-arc corner configuration on a hexagonal Jordan domain `D` with boundary cycle
starting at `e₀ ∈ bdryEdges D`: the three CCW boundary arcs are `arcA = [0, k₁)`,
`arcB = [k₁, k₂)`, and `arcC = [k₂, N)`, meeting at convex corners `0, k₁, k₂`. -/
structure IsThreeArcCorners (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) : Prop where
  k1_pos : 0 < k₁
  k1_lt_k2 : k₁ < k₂
  k2_lt_N : k₂ < bdryOrbitLen D e₀
  corner0 : hexLeft ((bdryNext D)^[bdryOrbitLen D e₀ - 1] e₀) = hexLeft e₀
  corner1 : hexLeft ((bdryNext D)^[k₁ - 1] e₀) = hexLeft ((bdryNext D)^[k₁] e₀)
  corner2 : hexLeft ((bdryNext D)^[k₂ - 1] e₀) = hexLeft ((bdryNext D)^[k₂] e₀)

/-- Cyclic rotation of a three-arc configuration shifting `(A, B, C) ↦ (B, C, A)`. -/
theorem IsThreeArcCorners.rot {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) :
    IsThreeArcCorners D ((bdryNext D)^[k₁] e₀) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) := by
  set N := bdryOrbitLen D e₀
  have hN : bdryOrbitLen D ((bdryNext D)^[k₁] e₀) = N := bdryOrbitLen_shift he₀ k₁
  have h1 := hc.k1_pos
  have h12 := hc.k1_lt_k2
  have h2N := hc.k2_lt_N
  refine ⟨by omega, by omega, by rw [hN]; omega, ?_, ?_, ?_⟩
  · rw [hN, ← Function.iterate_add_apply, show N - 1 + k₁ = (k₁ - 1) + N by omega,
      Function.iterate_add_apply, (bdryOrbitLen_spec he₀).2.1]
    exact hc.corner1
  · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show k₂ - k₁ - 1 + k₁ = k₂ - 1 by omega, show k₂ - k₁ + k₁ = k₂ by omega]
    exact hc.corner2
  · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show N - k₁ - 1 + k₁ = N - 1 by omega, show N - k₁ + k₁ = N by omega,
      (bdryOrbitLen_spec he₀).2.1]
    exact hc.corner0

theorem bdryArc_rot_A {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (_he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) :
    bdryArc D ((bdryNext D)^[k₁] e₀) 0 (k₂ - k₁) = bdryArc D e₀ k₁ k₂ := by
  have := bdryArc_shift_add (D := D) (e₀ := e₀) (s := k₁) (a := 0) (b := k₂ - k₁)
  have h1 := hc.k1_lt_k2
  rw [zero_add, show k₂ - k₁ + k₁ = k₂ by omega] at this
  exact this

theorem bdryArc_rot_B {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (_he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) :
    bdryArc D ((bdryNext D)^[k₁] e₀) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) =
      bdryArc D e₀ k₂ (bdryOrbitLen D e₀) := by
  have := bdryArc_shift_add (D := D) (e₀ := e₀) (s := k₁) (a := k₂ - k₁)
    (b := bdryOrbitLen D e₀ - k₁)
  have h1 := hc.k1_lt_k2; have h2 := hc.k2_lt_N
  rw [show k₂ - k₁ + k₁ = k₂ by omega,
      show bdryOrbitLen D e₀ - k₁ + k₁ = bdryOrbitLen D e₀ by omega] at this
  exact this

theorem bdryArc_rot_C {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {k₁ k₂ : ℕ} (hc : IsThreeArcCorners D e₀ k₁ k₂) :
    bdryArc D ((bdryNext D)^[k₁] e₀) (bdryOrbitLen D e₀ - k₁)
        (bdryOrbitLen D ((bdryNext D)^[k₁] e₀)) =
      bdryArc D e₀ 0 k₁ := by
  rw [bdryOrbitLen_shift he₀ k₁]
  have hle := le_of_lt (hc.k1_lt_k2.trans hc.k2_lt_N)
  have := bdryArc_shift_wrap he₀ (a := 0) (b := k₁) hle
  rw [add_zero, show bdryOrbitLen D e₀ - k₁ + k₁ = bdryOrbitLen D e₀ by omega] at this
  exact this

/-- The 6 directed dual edges forming the CCW boundary of face `f : ℤ × ℤ` (all with `hexLeft = f`).
-/
def faceEdge (f : ℤ × ℤ) : Fin 6 → HexDirEdge
  | ⟨0, _⟩ => ((f, true), 1)
  | ⟨1, _⟩ => ((f, false), 2)
  | ⟨2, _⟩ => ((f + (-1, 0), true), 2)
  | ⟨3, _⟩ => ((f + (-1, -1), false), 0)
  | ⟨4, _⟩ => ((f + (-1, -1), true), 0)
  | ⟨5, _⟩ => ((f + (0, -1), false), 1)

@[simp]
theorem hexLeft_faceEdge (f : ℤ × ℤ) (i : Fin 6) : hexLeft (faceEdge f i) = f := by
  rcases f with ⟨m, n⟩
  fin_cases i <;> simp [faceEdge, hexLeft_def]

theorem hexTarget_faceEdge (f : ℤ × ℤ) (i : Fin 6) :
    hexTarget (faceEdge f i) = (faceEdge f (i + 1)).1 := by
  rcases f with ⟨m, n⟩
  fin_cases i <;> simp [faceEdge, hexTarget_def]

theorem hexRight_faceEdge_injective (f : ℤ × ℤ) :
    Function.Injective (fun i : Fin 6 ↦ hexRight (faceEdge f i)) := by
  intro i j h
  rcases f with ⟨m, n⟩
  fin_cases i <;> fin_cases j <;> simp [faceEdge, hexRight_def] at h ⊢

theorem faceEdge_injective (f : ℤ × ℤ) : Function.Injective (faceEdge f) :=
  fun _ _ h ↦ hexRight_faceEdge_injective f (congrArg hexRight h)

theorem exists_faceEdge_of_hexLeft {e : HexDirEdge} {f : ℤ × ℤ} (h : hexLeft e = f) :
    ∃ i : Fin 6, faceEdge f i = e := by
  rcases e with ⟨⟨⟨m, n⟩, b⟩, j⟩
  subst h
  cases b <;> fin_cases j
  · refine ⟨3, ?_⟩; simp [faceEdge, hexLeft_def]
  · refine ⟨5, ?_⟩; simp [faceEdge, hexLeft_def]
  · refine ⟨1, ?_⟩; simp [faceEdge, hexLeft_def]
  · refine ⟨4, ?_⟩; simp [faceEdge, hexLeft_def]
  · refine ⟨0, ?_⟩; simp [faceEdge, hexLeft_def]
  · refine ⟨2, ?_⟩; simp [faceEdge, hexLeft_def]

theorem exists_faceEdge_of_adj {u v : ℤ × ℤ}
    (h : SimpleGraph.triangularLatticeGraph.Adj u v) :
    ∃ i : Fin 6, hexRight (faceEdge u i) = v := by
  rcases u with ⟨m, n⟩; rcases v with ⟨a, b⟩
  have hmem := adj_sub_mem (m, n) (a, b) h
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨5, ?_⟩; simp [faceEdge, hexRight_def, Prod.ext_iff]; omega
  · refine ⟨2, ?_⟩; simp [faceEdge, hexRight_def, Prod.ext_iff]; omega
  · refine ⟨1, ?_⟩; simp [faceEdge, hexRight_def, Prod.ext_iff]; omega
  · refine ⟨4, ?_⟩; simp [faceEdge, hexRight_def, Prod.ext_iff]; omega
  · refine ⟨0, ?_⟩; simp [faceEdge, hexRight_def, Prod.ext_iff]; omega
  · refine ⟨3, ?_⟩; simp [faceEdge, hexRight_def, Prod.ext_iff]; omega

/-- All dual vertices incident to at least one face in `D`. -/
def domVerts (D : Finset (ℤ × ℤ)) : Finset HexVertex :=
  (inDomEdges D).image Prod.fst

theorem mem_domVerts_iff {D : Finset (ℤ × ℤ)} {z : HexVertex} :
    z ∈ domVerts D ↔ ∃ j : Fin 3, hexFace z j ∈ D := by
  simp only [domVerts, Finset.mem_image, mem_inDomEdges_iff]
  constructor
  · rintro ⟨⟨w, j⟩, hL | hR, rfl⟩
    · exact ⟨j, hL⟩
    · exact ⟨j + 2, hR⟩
  · rintro ⟨j, hj⟩
    exact ⟨(z, j), Or.inl hj, rfl⟩

theorem mem_domVerts_of_inDomEdges {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ inDomEdges D) :
    e.1 ∈ domVerts D ∧ hexTarget e ∈ domVerts D := by
  refine ⟨Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨hexRev e, hexRev_mem_inDomEdges_iff.mpr he, rfl⟩

theorem faceEdge_mem_inDomEdges {D : Finset (ℤ × ℤ)} {f : ℤ × ℤ} (hf : f ∈ D) (i : Fin 6) :
    faceEdge f i ∈ inDomEdges D :=
  mem_inDomEdges_iff.mpr (Or.inl (by rw [hexLeft_faceEdge]; exact hf))

/-- Dual walk relation on `domVerts D` using edges in `inDomEdges D`. -/
def InDomStep (D : Finset (ℤ × ℤ)) (z₁ z₂ : HexVertex) : Prop :=
  ∃ j : Fin 3, hexNeighbor z₁ j = z₂ ∧ (z₁, j) ∈ inDomEdges D

theorem inDomStep_symm {D : Finset (ℤ × ℤ)} {z₁ z₂ : HexVertex} (h : InDomStep D z₁ z₂) :
    InDomStep D z₂ z₁ := by
  obtain ⟨j, rfl, hin⟩ := h
  exact ⟨hexRevIdx z₁ j, hexNeighbor_rev z₁ j, hexRev_mem_inDomEdges_iff.mpr hin⟩

/-- Around any face `f ∈ D`, all 6 dual vertices are mutually reachable via `InDomStep D`. -/
theorem inDomStep_faceEdge_reach {D : Finset (ℤ × ℤ)} {f : ℤ × ℤ} (hf : f ∈ D) (i k : Fin 6) :
    Relation.ReflTransGen (InDomStep D) (faceEdge f i).1 (faceEdge f k).1 := by
  have hstep : ∀ a : Fin 6, InDomStep D (faceEdge f a).1 (faceEdge f (a + 1)).1 := fun a ↦
    ⟨(faceEdge f a).2, hexTarget_faceEdge f a, faceEdge_mem_inDomEdges hf a⟩
  have hiter : ∀ (n : ℕ) (a : Fin 6),
      Relation.ReflTransGen (InDomStep D) (faceEdge f a).1
        (faceEdge f ((fun x : Fin 6 ↦ x + 1)^[n] a)).1 := by
    intro n
    induction n with
    | zero => intro a; exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro a
      rw [Function.iterate_succ_apply']
      exact (ih a).tail (hstep _)
  have hdiff : ∀ (d a : Fin 6), (fun x : Fin 6 ↦ x + 1)^[d.val] a = a + d := by
    intro d a; fin_cases d <;> simp [add_assoc]
  have hreach := hiter (k - i).val i
  rw [hdiff (k - i) i, add_sub_cancel] at hreach
  exact hreach

/-- On any primal-connected finite set `D`, `InDomStep D` is connected on `domVerts D`. -/
theorem inDomStep_connected {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {z₁ z₂ : HexVertex} (hz₁ : z₁ ∈ domVerts D) (hz₂ : z₂ ∈ domVerts D) :
    Relation.ReflTransGen (InDomStep D) z₁ z₂ := by
  obtain ⟨j₁, hj₁⟩ := mem_domVerts_iff.mp hz₁
  obtain ⟨j₂, hj₂⟩ := mem_domVerts_iff.mp hz₂
  obtain ⟨i₁, hi₁⟩ := exists_faceEdge_of_hexLeft (e := (z₁, j₁)) rfl
  obtain ⟨i₂, hi₂⟩ := exists_faceEdge_of_hexLeft (e := (z₂, j₂)) rfl
  have hz₁_eq : z₁ = (faceEdge (hexFace z₁ j₁) i₁).1 := by
    change faceEdge (hexFace z₁ j₁) i₁ = (z₁, j₁) at hi₁; rw [hi₁]
  have hz₂_eq : z₂ = (faceEdge (hexFace z₂ j₂) i₂).1 := by
    change faceEdge (hexFace z₂ j₂) i₂ = (z₂, j₂) at hi₂; rw [hi₂]
  rw [hz₁_eq, hz₂_eq]
  obtain ⟨w, hw⟩ := hD.connected _ hj₁ _ hj₂
  have hwalk : ∀ {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v),
      (∀ p ∈ w.support, p ∈ D) → ∀ (a b : Fin 6),
        Relation.ReflTransGen (InDomStep D) (faceEdge u a).1 (faceEdge v b).1 := by
    intro u v w
    induction w with
    | @nil u =>
      intro hw a b
      exact inDomStep_faceEdge_reach (hw u (by simp)) a b
    | @cons u v x hadj w ih =>
      intro hw a b
      have huD : u ∈ D := hw u (by simp)
      have hvD : v ∈ D := hw v (by simp [SimpleGraph.Walk.start_mem_support])
      obtain ⟨k, hk⟩ := exists_faceEdge_of_adj hadj
      have hrev_L : hexLeft (hexRev (faceEdge u k)) = v := by rw [hexLeft_hexRev, hk]
      obtain ⟨m, hm⟩ := exists_faceEdge_of_hexLeft hrev_L
      have h1 := inDomStep_faceEdge_reach huD a k
      have hstep : InDomStep D (faceEdge u k).1 (faceEdge v m).1 := by
        refine ⟨(faceEdge u k).2, ?_, faceEdge_mem_inDomEdges huD k⟩
        rw [hm]; rfl
      have h2 := ih (fun p hp ↦ hw p (by simp [hp])) m b
      exact (h1.tail hstep).trans h2
  exact hwalk w hw i₁ i₂

end ThreeArcAndFaces

/-! ### Section 2: `ZMod 2` Cohomology Vanishing on Hexagonal Jordan Domains -/

section DualPotential

/-- Summing a symmetric `ZMod 2` edge function over the 6 boundary edges of each face in `S`
equals summing it over `bdryEdges S`. -/
theorem sum_faceEdge_eq_sum_bdryEdges (S : Finset (ℤ × ℤ)) (C : HexDirEdge → ZMod 2)
    (hrev : ∀ e, C (hexRev e) = C e) :
    ∑ f ∈ S, ∑ i : Fin 6, C (faceEdge f i) = ∑ e ∈ bdryEdges S, C e := by
  let L : Finset HexDirEdge := (domDirEdges S).filter fun e ↦ hexLeft e ∈ S
  have hbij : ∑ f ∈ S, ∑ i : Fin 6, C (faceEdge f i) = ∑ e ∈ L, C e := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun p : (ℤ × ℤ) × Fin 6 ↦ faceEdge p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨f, i⟩ hp
      have hf : f ∈ S := (Finset.mem_product.mp hp).1
      have hL : hexLeft (faceEdge f i) ∈ S := by rw [hexLeft_faceEdge]; exact hf
      exact Finset.mem_filter.mpr ⟨mem_domDirEdges_of_left hL, hL⟩
    · rintro ⟨f₁, i₁⟩ _ ⟨f₂, i₂⟩ _ heq
      have hf : f₁ = f₂ := by
        have := congrArg hexLeft heq; simpa only [hexLeft_faceEdge] using this
      subst hf
      exact Prod.ext rfl (faceEdge_injective f₁ heq)
    · intro e he
      have hL : hexLeft e ∈ S := (Finset.mem_filter.mp he).2
      obtain ⟨i, hi⟩ := exists_faceEdge_of_hexLeft (e := e) rfl
      exact ⟨(hexLeft e, i), Finset.mem_product.mpr ⟨hL, Finset.mem_univ i⟩, hi⟩
  rw [hbij]
  let I : Finset HexDirEdge := L.filter fun e ↦ hexRight e ∈ S
  let B : Finset HexDirEdge := L.filter fun e ↦ hexRight e ∉ S
  have hsplit : ∑ e ∈ L, C e = ∑ e ∈ I, C e + ∑ e ∈ B, C e :=
    (Finset.sum_filter_add_sum_filter_not L (fun e ↦ hexRight e ∈ S) C).symm
  have hBeq : B = bdryEdges S := by
    ext e
    simp only [B, L, Finset.mem_filter, mem_bdryEdges_iff]
    exact ⟨fun ⟨⟨_, hL⟩, hR⟩ ↦ ⟨hL, hR⟩, fun ⟨hL, hR⟩ ↦ ⟨⟨mem_domDirEdges_of_left hL, hL⟩, hR⟩⟩
  have hIzero : ∑ e ∈ I, C e = 0 := by
    have hinv : ∀ e ∈ I, hexRev e ∈ I := by
      intro e he
      simp only [I, L, Finset.mem_filter] at he ⊢
      refine ⟨⟨mem_domDirEdges_of_left ?_, ?_⟩, ?_⟩
      · rw [hexLeft_hexRev]; exact he.2
      · rw [hexLeft_hexRev]; exact he.2
      · rw [hexRight_hexRev]; exact he.1.2
    have hflip : ∀ e : HexDirEdge, (hexRev e).1.2 = !e.1.2 := by
      rintro ⟨⟨p, b⟩, j⟩
      cases b <;> fin_cases j <;> simp [hexRev_def]
    have hsum_eq : ∑ e ∈ I, C e = ∑ e ∈ I.filter (fun e ↦ e.1.2 = true), (C e + C (hexRev e)) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not I (fun e ↦ e.1.2 = true) C).symm
      rw [hpart, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_nbij hexRev ?_ ?_ ?_ (fun x _ ↦ by rw [hexRev_hexRev])
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨hinv e he.1, ?_⟩
        rw [hflip e]
        cases hb : e.1.2
        · rfl
        · exact absurd hb he.2
      · intro e₁ _ e₂ _ h
        have := congrArg hexRev h; simpa only [hexRev_hexRev] using this
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter] at he
        refine ⟨hexRev e, ?_, hexRev_hexRev e⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨hinv e he.1, by rw [hflip e, he.2]; decide⟩
    rw [hsum_eq]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [hrev e]
    exact CharTwo.add_self_eq_zero (C e)
  rw [hsplit, hIzero, zero_add, hBeq]

/-- A simple closed dual cycle of edges in `inDomEdges D` (length `≥ 3`, chained targets, distinct
source vertices). -/
structure IsSimpleDualCycle (D : Finset (ℤ × ℤ)) (L : List HexDirEdge) : Prop where
  len_ge : 3 ≤ L.length
  mem_inDom : ∀ e ∈ L, e ∈ inDomEdges D
  chain : ∀ i : Fin L.length,
    hexTarget (L[i.val]) = (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))).1
  nodup_src : (L.map Prod.fst).Nodup

theorem IsSimpleDualCycle.src_inj {D : Finset (ℤ × ℤ)} {L : List HexDirEdge}
    (hL : IsSimpleDualCycle D L) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (heq : (L[i]'hi).1 = (L[j]'hj).1) : i = j := by
  have h := List.nodup_iff_injective_getElem.mp hL.nodup_src
  have h1 : (L.map Prod.fst)[i]'(by simpa using hi) = (L.map Prod.fst)[j]'(by simpa using hj) := by
    simpa using heq
  exact Fin.mk.inj (h (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) h1)

theorem IsSimpleDualCycle.ne_rev {D : Finset (ℤ × ℤ)} {L : List HexDirEdge}
    (hL : IsSimpleDualCycle D L) {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    L[i]'hi ≠ hexRev (L[j]'hj) := by
  intro heq
  have hlen := hL.len_ge
  have h1 : (L[i]'hi).1 = (L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))).1 := by
    rw [← hL.chain ⟨j, hj⟩, heq]; rfl
  have hi_eq : i = (j + 1) % L.length := hL.src_inj hi (Nat.mod_lt _ (by omega)) h1
  have hrev : L[j]'hj = hexRev (L[i]'hi) := by rw [heq, hexRev_hexRev]
  have h2 : (L[j]'hj).1 = (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))).1 := by
    rw [← hL.chain ⟨i, hi⟩, hrev]; rfl
  have hj_eq : j = (i + 1) % L.length := hL.src_inj hj (Nat.mod_lt _ (by omega)) h2
  have hmod : (j + 2) % L.length = j := by
    calc (j + 2) % L.length = ((j + 1) + 1) % L.length := rfl
      _ = ((j + 1) % L.length + 1) % L.length := by rw [Nat.mod_add_mod]
      _ = (i + 1) % L.length := by rw [← hi_eq]
      _ = j := hj_eq.symm
  have hlt : j + 2 < L.length ∨ L.length ≤ j + 2 := lt_or_ge (j + 2) L.length
  rcases hlt with h | h
  · rw [Nat.mod_eq_of_lt h] at hmod; omega
  · have hsub : (j + 2) % L.length = j + 2 - L.length := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hmod; omega

/-- Piecewise-linear parametrization of a simple closed dual cycle `L`. -/
noncomputable def dualCycleParam (L : List HexDirEdge) (hL : 0 < L.length) (t : ℝ) : ℂ :=
  let k := (Int.floor t).natMod L.length
  let s := t - (Int.floor t : ℝ)
  let ek := L[k]'(Int.natMod_lt hL.ne')
  ((1 - s : ℝ) : ℂ) * hexEmbed ek.1 + (s : ℂ) * hexEmbed (hexTarget ek)

/-- Geometric image curve of a simple closed dual cycle `L`. -/
noncomputable def dualCycleCurve (L : List HexDirEdge) (hL : 0 < L.length) : Set ℂ :=
  dualCycleParam L hL '' Icc 0 (L.length : ℝ)

private theorem dualCycleParam_apply_Ico {L : List HexDirEdge} (hL : 0 < L.length)
    {k : ℕ} (hk : k < L.length) {t : ℝ} (ht1 : (k : ℝ) ≤ t) (ht2 : t < (k : ℝ) + 1) :
    dualCycleParam L hL t =
      ((1 - (t - k) : ℝ) : ℂ) * hexEmbed (L[k]'hk).1 +
      ((t - k : ℝ) : ℂ) * hexEmbed (hexTarget (L[k]'hk)) := by
  have hfl : Int.floor t = (k : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht1, by exact_mod_cast ht2⟩
  have hmod : (k : ℤ).natMod L.length = k := by
    rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hk]
  simp only [dualCycleParam, hfl, hmod, Int.cast_natCast]

private theorem dualCycleParam_at_nat {L : List HexDirEdge} (hL : 0 < L.length) (k : ℕ) :
    dualCycleParam L hL (k : ℝ) = hexEmbed (L[k % L.length]'(Nat.mod_lt k hL)).1 := by
  have hfl : Int.floor (k : ℝ) = (k : ℤ) := Int.floor_natCast k
  have hmod : (k : ℤ).natMod L.length = k % L.length := by
    rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast]
  simp only [dualCycleParam, hfl, hmod, Int.cast_natCast, sub_self, sub_zero, Complex.ofReal_one,
    one_mul, Complex.ofReal_zero, zero_mul, add_zero]

/-- Every simple closed dual cycle in `inDomEdges D` embeds as a `TauCeti.IsJordanCurve`. -/
theorem isJordanCurve_dualCycleCurve {D : Finset (ℤ × ℤ)} {L : List HexDirEdge}
    (hL : IsSimpleDualCycle D L) :
    TauCeti.IsJordanCurve (dualCycleCurve L (by have := hL.len_ge; omega)) ∧
    dualCycleCurve L (by have := hL.len_ge; omega) =
      ⋃ i : Fin L.length, dualSeg (L[i.val]) := by
  have hpos : 0 < L.length := by have := hL.len_ge; omega
  set N : ℝ := (L.length : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hpos
  have : Fact (0 < N) := ⟨hNpos⟩
  have hper : dualCycleParam L hpos 0 = dualCycleParam L hpos N := by
    have h0 := dualCycleParam_at_nat hpos 0
    have hN := dualCycleParam_at_nat hpos L.length
    simp only [Nat.cast_zero, Nat.zero_mod] at h0
    simp only [Nat.mod_self] at hN
    exact h0.trans hN.symm
  have hcont : ContinuousOn (dualCycleParam L hpos) (Icc 0 N) := by
    have hstep : ∀ k : ℕ, (hk : k < L.length) →
        ContinuousOn (dualCycleParam L hpos) (Icc (k : ℝ) ((k : ℝ) + 1)) := by
      intro k hk
      let f : ℝ → ℂ := fun t ↦
        ((1 - (t - k) : ℝ) : ℂ) * hexEmbed (L[k]'hk).1 +
        ((t - k : ℝ) : ℂ) * hexEmbed (hexTarget (L[k]'hk))
      have hf : ContinuousOn f (Icc (k : ℝ) ((k : ℝ) + 1)) := by fun_prop
      refine hf.congr fun t ht ↦ ?_
      rcases ht.2.eq_or_lt with rfl | hlt
      · have hk1 : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hk1, dualCycleParam_at_nat hpos (k + 1), ← hL.chain ⟨k, hk⟩]
        simp [f]
      · exact dualCycleParam_apply_Ico hpos hk ht.1 hlt
    have hcover : ∀ m : ℕ, m ≤ L.length → ContinuousOn (dualCycleParam L hpos) (Icc 0 (m : ℝ)) := by
      intro m hm
      induction m with
      | zero => simp [continuousOn_singleton]
      | succ m ih =>
        have hU : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) = Icc 0 (m : ℝ) ∪ Icc (m : ℝ) ((m : ℝ) + 1) := by
          ext t; simp only [Set.mem_Icc, Set.mem_union, Nat.cast_succ]
          constructor
          · intro h
            by_cases htm : t ≤ (m : ℝ)
            · exact Or.inl ⟨h.1, htm⟩
            · exact Or.inr ⟨le_of_not_ge htm, h.2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
        rw [hU]
        exact (ih (Nat.le_of_succ_le hm)).union_of_isClosed (hstep m hm) isClosed_Icc isClosed_Icc
    exact hcover L.length le_rfl
  have hinj : Set.InjOn (dualCycleParam L hpos) (Ico 0 N) := by
    intro t₁ ht₁ t₂ ht₂ heq
    set k₁ := Int.toNat (Int.floor t₁)
    set k₂ := Int.toNat (Int.floor t₂)
    have h01 : 0 ≤ Int.floor t₁ := Int.floor_nonneg.mpr ht₁.1
    have h02 : 0 ≤ Int.floor t₂ := Int.floor_nonneg.mpr ht₂.1
    have hk₁_lt : k₁ < L.length := by
      have : Int.floor t₁ < (L.length : ℤ) := Int.floor_lt.mpr ht₁.2; omega
    have hk₂_lt : k₂ < L.length := by
      have : Int.floor t₂ < (L.length : ℤ) := Int.floor_lt.mpr ht₂.2; omega
    have hk₁_le : (k₁ : ℝ) ≤ t₁ := by
      have : (k₁ : ℤ) = Int.floor t₁ := Int.toNat_of_nonneg h01
      exact_mod_cast (this ▸ Int.floor_le t₁)
    have hk₁_gt : t₁ < (k₁ : ℝ) + 1 := by
      have : (k₁ : ℤ) = Int.floor t₁ := Int.toNat_of_nonneg h01
      have hlt := Int.lt_floor_add_one t₁; rw [← this] at hlt; exact_mod_cast hlt
    have hk₂_le : (k₂ : ℝ) ≤ t₂ := by
      have : (k₂ : ℤ) = Int.floor t₂ := Int.toNat_of_nonneg h02
      exact_mod_cast (this ▸ Int.floor_le t₂)
    have hk₂_gt : t₂ < (k₂ : ℝ) + 1 := by
      have : (k₂ : ℤ) = Int.floor t₂ := Int.toNat_of_nonneg h02
      have hlt := Int.lt_floor_add_one t₂; rw [← this] at hlt; exact_mod_cast hlt
    rw [dualCycleParam_apply_Ico hpos hk₁_lt hk₁_le hk₁_gt,
        dualCycleParam_apply_Ico hpos hk₂_lt hk₂_le hk₂_gt] at heq
    set e₁ := L[k₁]'hk₁_lt
    set e₂ := L[k₂]'hk₂_lt
    set s₁ := t₁ - k₁
    set s₂ := t₂ - k₂
    have hs₁ : 0 ≤ s₁ ∧ s₁ < 1 := ⟨by linarith, by linarith⟩
    have hs₂ : 0 ≤ s₂ ∧ s₂ < 1 := ⟨by linarith, by linarith⟩
    have hvec1 : hexEmbed (hexTarget e₁) - hexEmbed e₁.1 ≠ 0 := fun h0 ↦
      hexGraph.loopless.irrefl e₁.1 ⟨e₁.2, hexEmbed_injective (sub_eq_zero.mp h0)⟩
    have hvec2 : hexEmbed (hexTarget e₂) - hexEmbed e₂.1 ≠ 0 := fun h0 ↦
      hexGraph.loopless.irrefl e₂.1 ⟨e₂.2, hexEmbed_injective (sub_eq_zero.mp h0)⟩
    by_cases hk : k₁ = k₂
    · have he12 : e₂ = e₁ := by simp only [e₁, e₂, hk]
      rw [he12] at heq
      have hsub : ((s₁ - s₂ : ℝ) : ℂ) * (hexEmbed (hexTarget e₁) - hexEmbed e₁.1) = 0 := by
        have := sub_eq_zero.mpr heq; push_cast at this ⊢; linear_combination this
      have hs_r : s₁ = s₂ := sub_eq_zero.mp
        (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hvec1))
      have hkr : (k₁ : ℝ) = (k₂ : ℝ) := by exact_mod_cast hk
      linarith
    · exfalso
      have hene : e₁ ≠ e₂ := fun h ↦ hk (hL.src_inj hk₁_lt hk₂_lt (congrArg Prod.fst h))
      have hrev : e₁ ≠ hexRev e₂ := hL.ne_rev hk₁_lt hk₂_lt
      have hp₁ : ((1 - s₁ : ℝ) : ℂ) * hexEmbed e₁.1 + (s₁ : ℂ) * hexEmbed (hexTarget e₁) ∈
          dualSeg e₁ :=
        ⟨1 - s₁, s₁, by linarith, hs₁.1, by ring, by simp [Complex.real_smul]⟩
      have hp₂ : ((1 - s₁ : ℝ) : ℂ) * hexEmbed e₁.1 + (s₁ : ℂ) * hexEmbed (hexTarget e₁) ∈
          dualSeg e₂ := by
        rw [heq]; exact ⟨1 - s₂, s₂, by linarith, hs₂.1, by ring, by simp [Complex.real_smul]⟩
      obtain ⟨h1, h2⟩ := dualSeg_inter_subset_endpoints hene hrev hp₁ hp₂
      have hs1_0 : s₁ = 0 := by
        rcases h1 with h1 | h1
        · have : (s₁ : ℂ) * (hexEmbed (hexTarget e₁) - hexEmbed e₁.1) = 0 := by
            push_cast at h1 ⊢; linear_combination h1
          exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hvec1)
        · have : ((1 - s₁ : ℝ) : ℂ) * (hexEmbed (hexTarget e₁) - hexEmbed e₁.1) = 0 := by
            push_cast at h1 ⊢; linear_combination -h1
          have : 1 - s₁ = 0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hvec1)
          linarith
      have hs2_0 : s₂ = 0 := by
        rw [heq] at h2
        rcases h2 with h2 | h2
        · have : (s₂ : ℂ) * (hexEmbed (hexTarget e₂) - hexEmbed e₂.1) = 0 := by
            push_cast at h2 ⊢; linear_combination h2
          exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hvec2)
        · have : ((1 - s₂ : ℝ) : ℂ) * (hexEmbed (hexTarget e₂) - hexEmbed e₂.1) = 0 := by
            push_cast at h2 ⊢; linear_combination -h2
          have : 1 - s₂ = 0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hvec2)
          linarith
      rw [hs1_0, hs2_0] at heq
      simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
        zero_mul, add_zero] at heq
      exact hk (hL.src_inj hk₁_lt hk₂_lt (hexEmbed_injective heq))
  have hbiU : dualCycleCurve L hpos = ⋃ i : Fin L.length, dualSeg (L[i.val]) := by
    ext z
    simp only [dualCycleCurve, Set.mem_image, Set.mem_Icc, mem_iUnion]
    constructor
    · rintro ⟨t, ⟨ht0, htN⟩, rfl⟩
      rcases htN.eq_or_lt with rfl | hlt
      · refine ⟨⟨0, hpos⟩, ?_⟩
        rw [← hper]
        have h0 := dualCycleParam_at_nat hpos 0
        simp only [Nat.cast_zero, Nat.zero_mod] at h0
        rw [h0]; exact left_mem_segment ℝ _ _
      · set k := Int.toNat (Int.floor t)
        have h0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
        have hk_lt : k < L.length := by
          have : Int.floor t < (L.length : ℤ) := Int.floor_lt.mpr hlt; omega
        have hk_le : (k : ℝ) ≤ t := by
          have : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg h0
          exact_mod_cast (this ▸ Int.floor_le t)
        have hk_gt : t < (k : ℝ) + 1 := by
          have hkz : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg h0
          have hlt1 := Int.lt_floor_add_one t; rw [← hkz] at hlt1; exact_mod_cast hlt1
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        rw [dualCycleParam_apply_Ico hpos hk_lt hk_le hk_gt]
        exact ⟨1 - (t - k), t - k, by linarith, by linarith, by ring, by simp [Complex.real_smul]⟩
    · rintro ⟨⟨k, hk⟩, a, b, ha, hb, hab, rfl⟩
      refine ⟨(k : ℝ) + b, ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩, ?_⟩
      · have hsucc : ((k + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.succ_le_of_lt hk)
        push_cast at hsucc
        linarith
      · rcases (show b ≤ 1 by linarith).eq_or_lt with rfl | hblt
        · have ha0 : a = 0 := by linarith
          have hk1 : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hk1, dualCycleParam_at_nat hpos (k + 1), ← hL.chain ⟨k, hk⟩,
            ha0, zero_smul, zero_add, one_smul]
        · rw [dualCycleParam_apply_Ico hpos hk (by linarith) (by linarith)]
          have hae : a = 1 - b := by linarith
          simp [hae, Complex.real_smul]
  refine ⟨?_, hbiU⟩
  let g : AddCircle N → ℂ := AddCircle.liftIco N 0 (dualCycleParam L hpos)
  have hg_cont : Continuous g := AddCircle.liftIco_zero_continuous hper hcont
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hx : (AddCircle.equivIco N 0 x : ℝ) ∈ Ico 0 N := by
      simpa using (AddCircle.equivIco N 0 x).property
    have hy : (AddCircle.equivIco N 0 y : ℝ) ∈ Ico 0 N := by
      simpa using (AddCircle.equivIco N 0 y).property
    exact (AddCircle.equivIco N 0).injective (Subtype.ext (hinj hx hy hxy))
  have hg_range : Set.range g = dualCycleCurve L hpos := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hx : (AddCircle.equivIco N 0 x : ℝ) ∈ Ico 0 N := by
        simpa using (AddCircle.equivIco N 0 x).property
      exact ⟨(AddCircle.equivIco N 0 x : ℝ), ⟨hx.1, hx.2.le⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, htN⟩, rfl⟩
      rcases htN.eq_or_lt with rfl | hlt
      · refine ⟨(0 : ℝ), ?_⟩
        dsimp only [g]; rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hNpos⟩, hper]
      · refine ⟨(t : AddCircle N), AddCircle.liftIco_zero_coe_apply ⟨ht0, hlt⟩⟩
  let fFun : AddCircle N → dualCycleCurve L hpos := fun x ↦ ⟨g x, hg_range ▸ Set.mem_range_self x⟩
  have hf_bij : Function.Bijective fFun :=
    ⟨fun x y h ↦ hg_inj (congrArg Subtype.val h),
     fun ⟨z, hz⟩ ↦ by obtain ⟨x, hx⟩ := hg_range.symm ▸ hz; exact ⟨x, Subtype.ext hx⟩⟩
  have hhomeo : AddCircle N ≃ₜ dualCycleCurve L hpos :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fFun hf_bij)
      (hg_cont.subtype_mk fun x ↦ hg_range ▸ Set.mem_range_self x)
  exact TauCeti.isJordanCurve_iff.mpr ⟨hhomeo.symm.trans (AddCircle.homeomorphCircle hNpos.ne')⟩

private theorem exists_third_fin3 {a b : Fin 3} (h : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> dsimp only at h ⊢
  · exact absurd rfl h
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact absurd rfl h
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact absurd rfl h

private theorem fin3_xor_iff {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P : Fin 3 → Prop) (hc : P c ↔ P (c + 2)) :
    (P a ↔ ¬ P (a + 2)) ↔ (P b ↔ ¬ P (b + 2)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc |
      (dsimp only at hc ⊢; tauto)

/-- Every simple closed dual cycle `L` in `inDomEdges D` bounds a subset `S ⊆ D` whose boundary
edges match `L` up to edge reversal, so `∑ e ∈ L, C e = ∑ e ∈ bdryEdges S, C e`. -/
theorem sum_simpleDualCycle_eq_zero {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {L : List HexDirEdge} (hL : IsSimpleDualCycle D L)
    (C : HexDirEdge → ZMod 2) (hrev : ∀ e, C (hexRev e) = C e)
    (hface : ∀ f ∈ D, ∑ i : Fin 6, C (faceEdge f i) = 0) :
    (L.map C).sum = 0 := by
  have hpos : 0 < L.length := by have := hL.len_ge; omega
  obtain ⟨hJ_L, hbiU⟩ := isJordanCurve_dualCycleCurve hL
  set JL := dualCycleCurve L hpos
  obtain ⟨-, hfillD, -, houtD⟩ := bdryEdges_single_cycle hD he₀
  have hJL_sub : JL ⊆ TauCeti.filledHull (hexCycleCurve D e₀) := by
    rw [hbiU, hfillD]
    intro p hp
    rw [mem_iUnion] at hp
    obtain ⟨i, hpi⟩ := hp
    have hin := hL.mem_inDom _ (List.getElem_mem (l := L) i.isLt)
    rw [mem_iUnion]
    rcases mem_inDomEdges_iff.mp hin with hLeft | hRight
    · exact ⟨hexLeft L[i.val], mem_iUnion.mpr ⟨hLeft, dualSeg_subset_voronoi_left _ hpi⟩⟩
    · exact ⟨hexRight L[i.val], mem_iUnion.mpr ⟨hRight, dualSeg_subset_voronoi_right _ hpi⟩⟩
  have hfill_sub : TauCeti.filledHull JL ⊆ TauCeti.filledHull (hexCycleCurve D e₀) := by
    intro p hp
    by_contra hpout
    have hJD_bdd : Bornology.IsBounded (hexCycleCurve D e₀) :=
      (isJordanCurve_hexCycleCurve he₀).isCompact.isBounded
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
    have hconn := TauCeti.isConnected_compl_filledHull hrank hJD_bdd
    have hsub_compl : (TauCeti.filledHull (hexCycleCurve D e₀))ᶜ ⊆ JLᶜ :=
      Set.compl_subset_compl.mpr hJL_sub
    have hcomp_sub : (TauCeti.filledHull (hexCycleCurve D e₀))ᶜ ⊆ connectedComponentIn JLᶜ p :=
      hconn.isPreconnected.subset_connectedComponentIn hpout hsub_compl
    have hbnd : Bornology.IsBounded (connectedComponentIn JLᶜ p) :=
      (TauCeti.mem_filledHull_iff.mp hp)
    have hunb : ¬ Bornology.IsBounded (TauCeti.filledHull (hexCycleCurve D e₀))ᶜ := by
      intro hb
      have huniv : Bornology.IsBounded (Set.univ : Set ℂ) := by
        rw [← Set.union_compl_self (TauCeti.filledHull (hexCycleCurve D e₀))]
        exact (TauCeti.isBounded_filledHull.mpr hJD_bdd).union hb
      exact NormedSpace.unbounded_univ ℝ ℂ huniv
    exact hunb (hbnd.subset hcomp_sub)
  classical
  let S : Finset (ℤ × ℤ) := D.filter fun v ↦ triangularEmbed v ∈ TauCeti.filledHull JL
  have hS_iff : ∀ v : ℤ × ℤ, v ∈ S ↔ triangularEmbed v ∈ TauCeti.filledHull JL := by
    intro v
    simp only [S, Finset.mem_filter, and_iff_right_iff_imp]
    intro hv
    by_contra hvD
    exact houtD v hvD (hfill_sub hv)
  have hS_ne : S.Nonempty := by
    obtain ⟨p, hp⟩ := hJ_L.nonempty_filledHull_sdiff
    obtain ⟨v, hv⟩ := exists_mem_triangularVoronoiCell p
    have hseg_disj : segment ℝ p (triangularEmbed v) ⊆ JLᶜ := by
      rintro q ⟨a, b, ha, hb, hab, rfl⟩ hqJ
      rcases hb.eq_or_lt with rfl | hbpos
      · rw [show a = 1 by linarith, one_smul, zero_smul, add_zero] at hqJ
        exact hp.2 hqJ
      · rw [hbiU, mem_iUnion] at hqJ
        obtain ⟨i, hi⟩ := hqJ
        have hae : a = 1 - b := by linarith
        rw [hae] at hi
        exact convex_toward_center_notMem_dualSeg hv ⟨hbpos, by linarith⟩ _ hi
    have hcomp := (convex_segment p (triangularEmbed v)).isPreconnected.subset_connectedComponentIn
      (right_mem_segment ℝ p (triangularEmbed v)) hseg_disj
      (left_mem_segment ℝ p (triangularEmbed v))
    exact ⟨v, (hS_iff v).mpr
      ((TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hcomp).mp hp.1)⟩
  have hbdry_sub : ∀ e ∈ bdryEdges S, e ∈ L ∨ hexRev e ∈ L := by
    intro e he
    rw [mem_bdryEdges_iff] at he
    have hL_in := (hS_iff (hexLeft e)).mp he.1
    have hR_out : triangularEmbed (hexRight e) ∉ TauCeti.filledHull JL :=
      fun h ↦ he.2 ((hS_iff (hexRight e)).mpr h)
    have hnot_sub : ¬ (primalSeg (hexLeft e) (hexRight e) ⊆ JLᶜ) := by
      intro hsub
      have hc := (convex_segment _ _).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ _ _) hsub (right_mem_segment ℝ _ _)
      exact hR_out ((TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hc).mpr hL_in)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨q, hq_seg, hq_not_compl⟩ := hnot_sub
    have hqJ : q ∈ JL := not_not.mp hq_not_compl
    rw [hbiU, mem_iUnion] at hqJ
    obtain ⟨i, hqi⟩ := hqJ
    have hfaces : ({hexLeft L[i.val], hexRight L[i.val]} : Set (ℤ × ℤ)) =
        {hexLeft e, hexRight e} := by
      by_contra hne
      exact Set.disjoint_left.mp
        (primalSeg_disjoint_dualSeg (hexLeft_adj_hexRight e) L[i.val] hne) hq_seg hqi
    rcases hexDirEdge_eq_or_rev_of_faces_eq hfaces with h1 | h1
    · exact Or.inl (h1 ▸ List.getElem_mem (l := L) i.isLt)
    · exact Or.inr (h1 ▸ List.getElem_mem (l := L) i.isLt)
  -- Define predicate `P i` = `L[i]` or `hexRev L[i]` is in `bdryEdges S`.
  let P : Fin L.length → Prop := fun i ↦ L[i.val] ∈ bdryEdges S ∨ hexRev L[i.val] ∈ bdryEdges S
  have hP_step : ∀ i : Fin L.length,
      P i ↔ P ⟨(i.val + 1) % L.length, Nat.mod_lt _ hpos⟩ := by
    intro i
    set e₁ := L[i.val]
    set j : Fin L.length := ⟨(i.val + 1) % L.length, Nat.mod_lt _ hpos⟩
    set e₂ := L[j.val]
    have hconn : hexTarget e₁ = e₂.1 := hL.chain i
    set v := e₂.1
    set r₁ := hexRevIdx e₁.1 e₁.2
    have hrev1 : hexRev e₁ = (v, r₁) := by
      change (hexTarget e₁, hexRevIdx e₁.1 e₁.2) = (v, r₁); rw [hconn]
    set r₂ := e₂.2
    have he₂_eq : e₂ = (v, r₂) := by rfl
    have hr12 : r₁ ≠ r₂ := by
      intro h
      have : hexRev e₁ = e₂ := by rw [hrev1, he₂_eq, h]
      exact hL.ne_rev j.isLt i.isLt this.symm
    obtain ⟨r₃, hr31, hr32⟩ := exists_third_fin3 hr12
    have hmod_inj : ∀ {k : ℕ}, k < L.length → (k + 1) % L.length = j.val → k = i.val := by
      intro k hk hmod
      change (k + 1) % L.length = (i.val + 1) % L.length at hmod
      rcases (show k + 1 < L.length ∨ k + 1 = L.length by omega) with h1 | h1 <;>
        rcases (show i.val + 1 < L.length ∨ i.val + 1 = L.length by omega) with h2 | h2
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
      · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at hmod; omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
      · omega
    -- Show `(v, r₃)` is neither in `L` nor `L.map hexRev`, hence not a boundary edge of `S`.
    have hnot3 : (v, r₃) ∉ bdryEdges S ∧ hexRev (v, r₃) ∉ bdryEdges S := by
      constructor <;> intro hmem
      · rcases hbdry_sub _ hmem with hin | hin
        · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hin
          have hk_eq : k = j.val := hL.src_inj hk j.isLt (by rw [hkeq])
          have : L[k]'hk = e₂ := by simp only [e₂, hk_eq]
          rw [this] at hkeq
          exact hr32 (congrArg Prod.snd hkeq).symm
        · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hin
          have ht : hexTarget (L[k]'hk) = v := by rw [hkeq, hexTarget_hexRev]
          have hsrc : (L[(k + 1) % L.length]'(Nat.mod_lt _ hpos)).1 = v := by
            rw [← hL.chain ⟨k, hk⟩, ht]
          have hk_eq : k = i.val := hmod_inj hk (hL.src_inj (Nat.mod_lt _ hpos) j.isLt hsrc)
          have : L[k]'hk = e₁ := by simp only [e₁, hk_eq]
          rw [this] at hkeq
          have : (v, r₃) = hexRev e₁ := by rw [hkeq, hexRev_hexRev]
          rw [hrev1] at this
          exact hr31 (congrArg Prod.snd this)
      · rcases hbdry_sub _ hmem with hin | hin
        · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hin
          have ht : hexTarget (L[k]'hk) = v := by rw [hkeq, hexTarget_hexRev]
          have hsrc : (L[(k + 1) % L.length]'(Nat.mod_lt _ hpos)).1 = v := by
            rw [← hL.chain ⟨k, hk⟩, ht]
          have hk_eq : k = i.val := hmod_inj hk (hL.src_inj (Nat.mod_lt _ hpos) j.isLt hsrc)
          have : L[k]'hk = e₁ := by simp only [e₁, hk_eq]
          rw [this] at hkeq
          have : (v, r₃) = hexRev e₁ := by rw [hkeq, hexRev_hexRev]
          rw [hrev1] at this
          exact hr31 (congrArg Prod.snd this)
        · rw [hexRev_hexRev] at hin
          obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hin
          have hk_eq : k = j.val := hL.src_inj hk j.isLt (by rw [hkeq])
          have : L[k]'hk = e₂ := by simp only [e₂, hk_eq]
          rw [this] at hkeq
          exact hr32 (congrArg Prod.snd hkeq).symm
    let Q : Fin 3 → Prop := fun r ↦ hexFace v r ∈ S
    have hPi : P i ↔ (Q r₁ ↔ ¬ Q (r₁ + 2)) := by
      dsimp only [P, Q]
      rw [show L[i.val] = hexRev (v, r₁) by rw [← hrev1, hexRev_hexRev], hexRev_hexRev,
        mem_bdryEdges_iff, mem_bdryEdges_iff, hexLeft_hexRev, hexRight_hexRev,
        hexLeft_def, hexRight_def]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨fun ha ↦ absurd ha h2, fun hna ↦ absurd h1 hna⟩
        · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · intro h
        by_cases h1 : hexFace v r₁ ∈ S
        · exact Or.inr ⟨h1, h.mp h1⟩
        · exact Or.inl ⟨by_contra fun h2 ↦ h1 (h.mpr h2), h1⟩
    have hPj : P j ↔ (Q r₂ ↔ ¬ Q (r₂ + 2)) := by
      dsimp only [P, Q]
      rw [show L[j.val] = (v, r₂) from he₂_eq, mem_bdryEdges_iff, mem_bdryEdges_iff,
        hexLeft_hexRev, hexRight_hexRev, hexLeft_def, hexRight_def]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
        · exact ⟨fun ha ↦ absurd ha h2, fun hna ↦ absurd h1 hna⟩
      · intro h
        by_cases h1 : hexFace v r₂ ∈ S
        · exact Or.inl ⟨h1, h.mp h1⟩
        · exact Or.inr ⟨by_contra fun h2 ↦ h1 (h.mpr h2), h1⟩
    have h3eq : Q r₃ ↔ Q (r₃ + 2) := by
      dsimp only [Q]
      obtain ⟨h3a, h3b⟩ := hnot3
      rw [mem_bdryEdges_iff, hexLeft_def, hexRight_def] at h3a
      rw [mem_bdryEdges_iff, hexLeft_hexRev, hexRight_hexRev, hexLeft_def, hexRight_def] at h3b
      exact ⟨fun h ↦ by_contra fun h' ↦ h3a ⟨h, h'⟩, fun h ↦ by_contra fun h' ↦ h3b ⟨h, h'⟩⟩
    rw [hPi, hPj]
    exact fin3_xor_iff hr12 hr31.symm hr32.symm Q h3eq
  have hP_ex : ∃ i : Fin L.length, P i := by
    obtain ⟨e, he⟩ := bdryEdges_nonempty hS_ne
    rcases hbdry_sub e he with hin | hin
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hin; exact ⟨⟨k, hk⟩, Or.inl he⟩
    · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hin
      exact ⟨⟨k, hk⟩, Or.inr (by rw [hkeq, hexRev_hexRev]; exact he)⟩
  have hP_all : ∀ i : Fin L.length, P i := by
    obtain ⟨i₀, hi₀⟩ := hP_ex
    have hiter : ∀ n : ℕ, P ⟨(i₀.val + n) % L.length, Nat.mod_lt _ hpos⟩ := by
      intro n
      induction n with
      | zero => simpa [Nat.mod_eq_of_lt i₀.isLt] using hi₀
      | succ n ih =>
        have hstep := (hP_step ⟨(i₀.val + n) % L.length, Nat.mod_lt _ hpos⟩).mp ih
        have heq : ((i₀.val + n) % L.length + 1) % L.length = (i₀.val + (n + 1)) % L.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        simpa only [heq] using hstep
    intro i
    have hmod : (i₀.val + (L.length + i.val - i₀.val)) % L.length = i.val := by
      have hi₀lt := i₀.isLt; have hilt := i.isLt
      rw [show i₀.val + (L.length + i.val - i₀.val) = i.val + L.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
    simpa only [hmod] using hiter (L.length + i.val - i₀.val)
  -- Biject `Fin L.length` with `bdryEdges S` via `i ↦ L[i]` or `hexRev L[i]`.
  let φ : Fin L.length → HexDirEdge := fun i ↦
    if L[i.val] ∈ bdryEdges S then L[i.val] else hexRev L[i.val]
  have hsum_L : ∀ l : List HexDirEdge, (l.map C).sum = ∑ i : Fin l.length, C (l[i.val]) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
  rw [hsum_L L]
  have hsum_eq : ∑ i : Fin L.length, C (L[i.val]) = ∑ e ∈ bdryEdges S, C e := by
    refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
    · intro i _
      dsimp only [φ]
      split_ifs with h
      · exact h
      · exact (hP_all i).resolve_left h
    · intro i _ j _ heq
      dsimp only [φ] at heq
      split_ifs at heq with hi hj
      · exact Fin.ext (hL.src_inj i.isLt j.isLt (congrArg Prod.fst heq))
      · exact absurd heq (hL.ne_rev i.isLt j.isLt)
      · exact absurd heq.symm (hL.ne_rev j.isLt i.isLt)
      · have hrev_eq : L[i.val] = L[j.val] := by
          have := congrArg hexRev heq; simpa only [hexRev_hexRev] using this
        exact Fin.ext (hL.src_inj i.isLt j.isLt (congrArg Prod.fst hrev_eq))
    · intro e he
      rw [Finset.mem_coe] at he
      rcases hbdry_sub e he with hin | hin
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hin
        exact ⟨⟨k, hk⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by simp only [φ, he, ↓reduceIte]⟩
      · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hin
        refine ⟨⟨k, hk⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        have hnot : L[k]'hk ∉ bdryEdges S := by
          intro hmem
          rw [mem_bdryEdges_iff] at hmem he
          rw [hkeq, hexLeft_hexRev] at hmem
          exact he.2 hmem.1
        dsimp only [φ]
        split_ifs with h
        · exact absurd h hnot
        · rw [hkeq, hexRev_hexRev]
    · intro i _
      dsimp only [φ]
      split_ifs with h
      · rfl
      · exact (hrev _).symm
  rw [hsum_eq, ← sum_faceEdge_eq_sum_bdryEdges S C hrev]
  refine Finset.sum_eq_zero fun f hf ↦ hface f (Finset.mem_filter.mp hf).1

/-- Any closed dual walk `W` in `inDomEdges D` has vanishing `ZMod 2` sum under a symmetric
face-balanced cocycle `C`. -/
theorem sum_closedDualWalk_eq_zero {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    (C : HexDirEdge → ZMod 2) (hrev : ∀ e, C (hexRev e) = C e)
    (hface : ∀ f ∈ D, ∑ i : Fin 6, C (faceEdge f i) = 0)
    (W : List HexDirEdge)
    (hW_in : ∀ e ∈ W, e ∈ inDomEdges D)
    (hW_chain : ∀ i : Fin W.length,
      hexTarget (W[i.val]) =
        (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))).1) :
    (W.map C).sum = 0 := by
  -- Strong induction on `W.length`.
  suffices ∀ n : ℕ, ∀ W : List HexDirEdge, W.length = n →
      (∀ e ∈ W, e ∈ inDomEdges D) →
      (∀ i : Fin W.length,
        hexTarget (W[i.val]) =
          (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt
              (Nat.zero_le _) i.isLt))).1) →
      (W.map C).sum = 0 from this W.length W rfl hW_in hW_chain
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hlen hWin hWch
    by_cases hnd : (W.map Prod.fst).Nodup
    · rcases (show W.length = 0 ∨ W.length = 1 ∨ W.length = 2 ∨ 3 ≤ W.length by omega) with
        h0 | h1 | h2 | h3
      · cases W with
        | nil => simp
        | cons _ _ => simp at h0
      · rcases W with _ | ⟨e, _ | ⟨_, _⟩⟩
        · simp at h1
        · exfalso
          have hc := hWch ⟨0, by simp⟩
          simp only [List.length_singleton, Nat.mod_self, List.getElem_cons_zero] at hc
          exact hexGraph.loopless.irrefl e.1 ⟨e.2, hc⟩
        · simp at h1
      · rcases W with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨_, _⟩⟩⟩
        · simp at h2
        · simp at h2
        · have hc0 := hWch ⟨0, by simp⟩
          have hc1 := hWch ⟨1, by simp⟩
          have hc0' : hexTarget e₁ = e₂.1 := by simpa using hc0
          have hc1' : hexTarget e₂ = e₁.1 := by simpa using hc1
          have he2 : e₂ = hexRev e₁ := by
            rcases e₂ with ⟨w, j⟩
            dsimp only at hc0' hc1'
            subst hc0'
            have hj : j = hexRevIdx e₁.1 e₁.2 :=
              hexNeighbor_injective (hexTarget e₁) (hc1'.trans (hexNeighbor_rev e₁.1 e₁.2).symm)
            rw [hj]; rfl
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            he2, hrev]
          exact CharTwo.add_self_eq_zero (C e₁)
        · simp at h2
      · exact sum_simpleDualCycle_eq_zero hD he₀ ⟨h3, hWin, hWch, hnd⟩ C hrev hface
    · -- Repeated source vertex: split `W` into two strictly shorter closed walks!
      rw [List.nodup_iff_injective_getElem] at hnd
      unfold Function.Injective at hnd
      push Not at hnd
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnd
      have hiW : i < W.length := by simpa using hi
      have hjW : j < W.length := by simpa using hj
      have hij_ne : i ≠ j := fun h ↦ hne (Fin.ext h)
      have heq' : (W[i]'hiW).1 = (W[j]'hjW).1 := by simpa using heq
      wlog hij : i < j generalizing i j
      · exact this j hj i hi heq.symm hne.symm hjW hiW hij_ne.symm heq'.symm
          (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
      let W₁ := (W.drop i).take (j - i)
      let W₂ := W.take i ++ W.drop j
      have hW₁_len : W₁.length = j - i := by simp [W₁]; omega
      have hW₂_len : W₂.length = i + (W.length - j) := by simp [W₂]; omega
      have hW₁_get : ∀ k (hk : k < W₁.length), W₁[k]'hk = W[i + k]'(by omega) := by
        intro k hk; simp [W₁]
      have hW₂_get : ∀ k (hk : k < W₂.length),
          W₂[k]'hk = if hk' : k < i then W[k]'(by omega) else W[j + (k - i)]'(by omega) := by
        intro k hk
        simp only [W₂, List.getElem_append, List.length_take, min_eq_left (by omega : i ≤ W.length)]
        split_ifs with hki
        · simp
        · simp
      have hW₁_in : ∀ e ∈ W₁, e ∈ inDomEdges D := fun e he ↦ by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
        rw [hW₁_get k hk]; exact hWin _ (List.getElem_mem _)
      have hW₂_in : ∀ e ∈ W₂, e ∈ inDomEdges D := fun e he ↦ by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
        rw [hW₂_get k hk]; split_ifs <;> exact hWin _ (List.getElem_mem _)
      have hW₁_ch : ∀ k : Fin W₁.length,
          hexTarget W₁[k.val] = (W₁[(k.val + 1) % W₁.length]'(Nat.mod_lt _ (by omega))).1 := by
        intro k
        have hW₁_pos : 0 < W₁.length := by omega
        have hmod_lt : (k.val + 1) % W₁.length < W₁.length := Nat.mod_lt _ hW₁_pos
        have hget_m : ∀ (m : ℕ) (hm : m < W₁.length), m = (k.val + 1) % W₁.length →
            (W₁[(k.val + 1) % W₁.length]'hmod_lt).1 = (W[i + m]'(by omega)).1 := by
          intro m hm hmeq
          have : W₁[(k.val + 1) % W₁.length]'hmod_lt = W₁[m]'hm := by congr 1; exact hmeq.symm
          rw [this, hW₁_get m hm]
        rw [hW₁_get k.val k.isLt]
        rcases (show k.val + 1 < j - i ∨ k.val + 1 = j - i by omega) with hlt | heq1
        · rw [hget_m (k.val + 1) (by omega) (Nat.mod_eq_of_lt (by omega)).symm]
          have hc := hWch ⟨i + k.val, by omega⟩
          have hmod' : (i + k.val + 1) % W.length = i + (k.val + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simpa only [hmod'] using hc
        · rw [hget_m 0 hW₁_pos (by rw [heq1, ← hW₁_len, Nat.mod_self])]
          simp only [add_zero]
          have hc := hWch ⟨i + k.val, by omega⟩
          have hmod' : (i + k.val + 1) % W.length = j := by
            rw [show i + k.val + 1 = j by omega, Nat.mod_eq_of_lt hjW]
          have hc' : hexTarget (W[i + k.val]'(by omega)) = (W[j]'hjW).1 := by
            simpa only [hmod'] using hc
          exact hc'.trans heq'.symm
      have hW₂_ch : ∀ k : Fin W₂.length,
          hexTarget W₂[k.val] = (W₂[(k.val + 1) % W₂.length]'(Nat.mod_lt _ (by omega))).1 := by
        intro k
        have hW₂_pos : 0 < W₂.length := by omega
        have hmod_lt : (k.val + 1) % W₂.length < W₂.length := Nat.mod_lt _ hW₂_pos
        have hget_m : ∀ (m : ℕ) (hm : m < W₂.length), m = (k.val + 1) % W₂.length →
            (W₂[(k.val + 1) % W₂.length]'hmod_lt).1 =
              (if m < i then W[m]'(by omega) else W[j + (m - i)]'(by omega)).1 := by
          intro m hm hmeq
          have : W₂[(k.val + 1) % W₂.length]'hmod_lt = W₂[m]'hm := by congr 1; exact hmeq.symm
          rw [this, hW₂_get m hm]
          split_ifs <;> rfl
        rw [hW₂_get k.val k.isLt]
        by_cases hki : k.val < i
        · simp only [hki, ↓reduceDIte]
          have hlt2 : k.val + 1 < W₂.length := by omega
          rw [hget_m (k.val + 1) hlt2 (Nat.mod_eq_of_lt hlt2).symm]
          by_cases hk1i : k.val + 1 < i
          · simp only [hk1i, ↓reduceIte]
            have hc := hWch ⟨k.val, by omega⟩
            simpa only [Nat.mod_eq_of_lt (by omega : k.val + 1 < W.length)] using hc
          · simp only [hk1i, ↓reduceIte]
            have hkeq : k.val + 1 = i := by omega
            have hc := hWch ⟨k.val, by omega⟩
            have hmod' : (k.val + 1) % W.length = i := by rw [hkeq, Nat.mod_eq_of_lt hiW]
            have hc' : hexTarget (W[k.val]'(by omega)) = (W[i]'hiW).1 := by
              simpa only [hmod'] using hc
            simpa only [hkeq, Nat.sub_self, add_zero] using hc'.trans heq'
        · simp only [hki, ↓reduceDIte]
          rcases (show k.val + 1 < W₂.length ∨ k.val + 1 = W₂.length by omega) with hlt2 | hlast
          · rw [hget_m (k.val + 1) hlt2 (Nat.mod_eq_of_lt hlt2).symm]
            have hnot : ¬ (k.val + 1 < i) := by omega
            simp only [hnot, ↓reduceIte]
            have hc := hWch ⟨j + (k.val - i), by omega⟩
            have hmod' : (j + (k.val - i) + 1) % W.length = j + (k.val + 1 - i) := by
              rw [Nat.mod_eq_of_lt (by omega : j + (k.val - i) + 1 < W.length)]; omega
            simpa only [hmod'] using hc
          · rw [hget_m 0 hW₂_pos (by rw [hlast, Nat.mod_self])]
            have hc := hWch ⟨j + (k.val - i), by omega⟩
            have hmod' : (j + (k.val - i) + 1) % W.length = 0 := by
              rw [show j + (k.val - i) + 1 = W.length by omega, Nat.mod_self]
            have hc' : hexTarget (W[j + (k.val - i)]'(by omega)) = (W[0]'(by omega)).1 := by
              simpa only [hmod'] using hc
            by_cases hi0 : 0 < i
            · simp only [hi0, ↓reduceIte]; exact hc'
            · simp only [hi0, ↓reduceIte, Nat.zero_sub, add_zero]
              have hi_eq0 : i = 0 := by omega
              have h0eq : (W[0]'(by omega)).1 = (W[j]'hjW).1 := by simpa only [hi_eq0] using heq'
              exact hc'.trans h0eq
      have hsum_split : (W.map C).sum = (W₁.map C).sum + (W₂.map C).sum := by
        have hW_eq : W = W.take i ++ (W₁ ++ W.drop j) := by
          have h1 := (List.take_append_drop i W).symm
          have h2 : W.drop i = W₁ ++ W.drop j := by
            have := (List.take_append_drop (j - i) (W.drop i)).symm
            simpa only [W₁, List.drop_drop, show i + (j - i) = j by omega] using this
          rw [h2] at h1; exact h1
        conv_lhs => rw [hW_eq]
        simp only [W₂, List.map_append, List.sum_append]
        abel
      have h1z := ih W₁.length (by omega) W₁ rfl hW₁_in hW₁_ch
      have h2z := ih W₂.length (by omega) W₂ rfl hW₂_in hW₂_ch
      rw [hsum_split, h1z, h2z, add_zero]

/-- **Simply-Connected `ZMod 2` Potential Theorem**: on any hexagonal Jordan domain `D`, every
symmetric dual-edge cocycle `C : HexDirEdge → ZMod 2` whose 6-edge face sum vanishes on every
`f ∈ D` is the coboundary of a potential `ψ : HexVertex → ZMod 2` with `ψ e₀.1 = 0`. -/
theorem exists_dualPotential_of_even_face_deg {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    (C : HexDirEdge → ZMod 2) (hrev : ∀ e, C (hexRev e) = C e)
    (hface : ∀ f ∈ D, ∑ i : Fin 6, C (faceEdge f i) = 0) :
    ∃ ψ : HexVertex → ZMod 2, ψ e₀.1 = 0 ∧
      ∀ e ∈ inDomEdges D, ψ (hexTarget e) + ψ e.1 = C e := by
  classical
  -- A valid dual path from `a` to `b` in `inDomEdges D`.
  let ValidPath : HexVertex → HexVertex → List HexDirEdge → Prop := fun a b W ↦
    (∀ e ∈ W, e ∈ inDomEdges D) ∧
    (W = [] → a = b) ∧
    ∀ hne : W ≠ [], (W.head hne).1 = a ∧ hexTarget (W.getLast hne) = b ∧
      ∀ k (hk : k + 1 < W.length), hexTarget (W[k]'(by omega)) = (W[k + 1]'hk).1
  have hpath_ex : ∀ z ∈ domVerts D, ∃ W, ValidPath e₀.1 z W := by
    intro z hz
    have he₀_v : e₀.1 ∈ domVerts D := (mem_domVerts_of_inDomEdges
      (mem_inDomEdges_iff.mpr (Or.inl (mem_bdryEdges_iff.mp he₀).1))).1
    have hreach := inDomStep_connected hD he₀_v hz
    clear hz
    induction hreach with
    | refl => exact ⟨[], by simp [ValidPath]⟩
    | @tail b c _ hstep ih =>
      obtain ⟨W, hWin, hWnil, hWne⟩ := ih
      obtain ⟨j, rfl, hbj⟩ := hstep
      refine ⟨W ++ [(b, j)], fun e he ↦ ?_, fun h ↦ by simp at h, fun _ ↦ ?_⟩
      · rcases List.mem_append.mp he with h1 | h2
        · exact hWin e h1
        · simp only [List.mem_singleton] at h2; exact h2 ▸ hbj
      · refine ⟨?_, by simp [hexTarget_def], fun k hk ↦ ?_⟩
        · cases W with
          | nil => simp [hWnil rfl]
          | cons e rest => simpa using (hWne (List.cons_ne_nil e rest)).1
        · have hlen : (W ++ [(b, j)]).length = W.length + 1 := by simp
          rcases (show k + 1 < W.length ∨ k + 1 = W.length by omega) with hlt | heqk
          · simp only [List.getElem_append_left (by omega : k < W.length),
              List.getElem_append_left hlt]
            cases W with
            | nil => simp at hlt
            | cons e rest => exact (hWne (List.cons_ne_nil e rest)).2.2 k hlt
          · have hklt : k < W.length := by omega
            simp only [List.getElem_append_left hklt,
              List.getElem_append_right (by omega : W.length ≤ k + 1),
              show k + 1 - W.length = 0 by omega, List.getElem_cons_zero]
            cases W with
            | nil => simp at hklt
            | cons e rest =>
              have hne' := List.cons_ne_nil e rest
              have hlast := (hWne hne').2.1
              rw [List.getLast_eq_getElem hne'] at hlast
              have hidx : (e :: rest).length - 1 = k := by simp at heqk ⊢; omega
              simpa only [hidx] using hlast
  have hpath_rev : ∀ {a b W}, ValidPath a b W → ValidPath b a (W.reverse.map hexRev) := by
    intro a b W ⟨hWin, hWnil, hWne⟩
    refine ⟨fun e he ↦ ?_, fun h ↦ (hWnil (by simpa using h)).symm, fun hne ↦ ?_⟩
    · rw [List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact hexRev_mem_inDomEdges_iff.mpr (hWin e' (List.mem_reverse.mp he'))
    · have hWne' : W ≠ [] := by intro h; simp [h] at hne
      have hlen : (W.reverse.map hexRev).length = W.length := by simp
      have hget : ∀ k (hk : k < W.length),
          (W.reverse.map hexRev)[k]'(by omega) = hexRev (W[W.length - 1 - k]'(by omega)) := by
        intro k hk; simp [List.getElem_reverse]
      refine ⟨?_, ?_, fun k hk ↦ ?_⟩
      · rw [List.head_eq_getElem_zero, hget 0 (List.length_pos_iff.mpr hWne')]
        have := (hWne hWne').2.1
        rw [List.getLast_eq_getElem hWne'] at this
        simpa [hexRev_def, hexTarget_def] using this
      · rw [List.getLast_eq_getElem hne]
        have hidx : (W.reverse.map hexRev).length - 1 = W.length - 1 := by omega
        simp only [hidx, hget (W.length - 1) (by have := List.length_pos_iff.mpr hWne'; omega),
          Nat.sub_self, hexTarget_hexRev]
        have := (hWne hWne').1
        rwa [List.head_eq_getElem_zero] at this
      · have hk' : k < W.length := by omega
        have hk1' : k + 1 < W.length := by omega
        rw [hget k hk', hget (k + 1) hk1', hexTarget_hexRev]
        have hc := (hWne hWne').2.2 (W.length - 1 - (k + 1)) (by omega)
        have hidx : W.length - 1 - (k + 1) + 1 = W.length - 1 - k := by omega
        simpa only [hidx, hexRev_def, hexTarget_def] using hc.symm
  have hpath_append : ∀ {a b c W₁ W₂}, ValidPath a b W₁ → ValidPath b c W₂ →
      ValidPath a c (W₁ ++ W₂) := by
    intro a b c W₁ W₂ h₁ h₂
    refine ⟨fun e he ↦ ?_, fun h ↦ ?_, fun hne ↦ ?_⟩
    · rcases List.mem_append.mp he with h1 | h2
      · exact h₁.1 e h1
      · exact h₂.1 e h2
    · rw [List.append_eq_nil_iff] at h
      exact (h₁.2.1 h.1).trans (h₂.2.1 h.2)
    · by_cases h1e : W₁ = []
      · subst h1e
        have hab := h₁.2.1 rfl; subst hab
        simpa using h₂.2.2 (by simpa using hne)
      · by_cases h2e : W₂ = []
        · subst h2e
          have hbc := h₂.2.1 rfl; subst hbc
          simpa using h₁.2.2 h1e
        · refine ⟨?_, ?_, fun k hk ↦ ?_⟩
          · rw [List.head_append_of_ne_nil h1e]; exact (h₁.2.2 h1e).1
          · rw [List.getLast_append_of_ne_nil _ h2e]; exact (h₂.2.2 h2e).2.1
          · rcases (show k + 1 < W₁.length ∨ k + 1 = W₁.length ∨ W₁.length ≤ k by omega) with
              hlt | heq | hge
            · simp only [List.getElem_append_left (by omega : k < W₁.length),
                List.getElem_append_left hlt]
              exact (h₁.2.2 h1e).2.2 k hlt
            · simp only [List.getElem_append_left (by omega : k < W₁.length),
                List.getElem_append_right (by omega : W₁.length ≤ k + 1),
                show k + 1 - W₁.length = 0 by omega]
              have h1l := (h₁.2.2 h1e).2.1
              have h2h := (h₂.2.2 h2e).1
              rw [List.getLast_eq_getElem h1e] at h1l
              rw [List.head_eq_getElem_zero] at h2h
              have hidx : W₁.length - 1 = k := by omega
              have h1l' : hexTarget (W₁[k]'(by omega)) = b := by simpa only [hidx] using h1l
              exact h1l'.trans h2h.symm
            · simp only [List.getElem_append_right hge,
                List.getElem_append_right (by omega : W₁.length ≤ k + 1)]
              have hk' : k - W₁.length + 1 < W₂.length := by simp at hk; omega
              have hidx : k + 1 - W₁.length = k - W₁.length + 1 := by omega
              have hstep := (h₂.2.2 h2e).2.2 (k - W₁.length) hk'
              simpa only [hidx] using hstep
  have hclosed_zero : ∀ {a W}, ValidPath a a W → (W.map C).sum = 0 := by
    intro a W ⟨hWin, _, hWne⟩
    cases W with
    | nil => simp
    | cons e rest =>
      have hne := List.cons_ne_nil e rest
      refine sum_closedDualWalk_eq_zero hD he₀ C hrev hface (e :: rest) hWin fun i ↦ ?_
      rcases (show i.val + 1 < (e :: rest).length ∨ i.val + 1 = (e :: rest).length by omega) with
        hlt | hlast
      · simpa only [Nat.mod_eq_of_lt hlt] using (hWne hne).2.2 i.val hlt
      · have hmod0 : (i.val + 1) % (e :: rest).length = 0 := by rw [hlast, Nat.mod_self]
        have h1 := (hWne hne).2.1
        have h2 := (hWne hne).1
        rw [List.getLast_eq_getElem hne] at h1
        rw [List.head_eq_getElem_zero] at h2
        have hidx : (e :: rest).length - 1 = i.val := by omega
        have h1' : hexTarget ((e :: rest)[i.val]'i.isLt) = a := by simpa only [hidx] using h1
        simpa only [hmod0] using h1'.trans h2.symm
  let ψ : HexVertex → ZMod 2 := fun z ↦
    if hz : z ∈ domVerts D then ((Classical.choose (hpath_ex z hz)).map C).sum else 0
  have hψ_path : ∀ z (hz : z ∈ domVerts D) W, ValidPath e₀.1 z W → ψ z = (W.map C).sum := by
    intro z hz W hW
    simp only [ψ, hz, ↓reduceDIte]
    set W₀ := Classical.choose (hpath_ex z hz)
    have hW₀ : ValidPath e₀.1 z W₀ := Classical.choose_spec (hpath_ex z hz)
    have hcl := hclosed_zero (hpath_append hW₀ (hpath_rev hW))
    rw [List.map_append, List.sum_append, List.map_map] at hcl
    have hrev_sum : (W.reverse.map (C ∘ hexRev)).sum = (W.map C).sum := by
      have hfn : C ∘ hexRev = C := funext hrev
      rw [hfn, List.map_reverse, List.sum_reverse]
    rw [hrev_sum] at hcl
    have := congrArg (· + (W.map C).sum) hcl
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this
  refine ⟨ψ, ?_, fun e he ↦ ?_⟩
  · have he₀_v : e₀.1 ∈ domVerts D := (mem_domVerts_of_inDomEdges
      (mem_inDomEdges_iff.mpr (Or.inl (mem_bdryEdges_iff.mp he₀).1))).1
    have hnil : ValidPath e₀.1 e₀.1 [] := by simp [ValidPath]
    simpa using hψ_path e₀.1 he₀_v [] hnil
  · obtain ⟨hv1, hv2⟩ := mem_domVerts_of_inDomEdges he
    set W₁ := Classical.choose (hpath_ex e.1 hv1)
    have hW₁ : ValidPath e₀.1 e.1 W₁ := Classical.choose_spec (hpath_ex e.1 hv1)
    have hsingle : ValidPath e.1 (hexTarget e) [e] :=
      ⟨fun x hx ↦ by simp only [List.mem_singleton] at hx; exact hx ▸ he,
       fun h ↦ by simp at h, fun _ ↦ ⟨rfl, rfl, fun k hk ↦ by simp at hk⟩⟩
    have hψ1 : ψ e.1 = (W₁.map C).sum := hψ_path e.1 hv1 W₁ hW₁
    have hψ2 : ψ (hexTarget e) = ((W₁ ++ [e]).map C).sum :=
      hψ_path (hexTarget e) hv2 (W₁ ++ [e]) (hpath_append hW₁ hsingle)
    rw [hψ2, hψ1, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-- Uniqueness of `ZMod 2` potentials on `domVerts D`. -/
theorem dualPotential_unique {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {ψ₁ ψ₂ : HexVertex → ZMod 2} (h0 : ψ₁ e₀.1 = ψ₂ e₀.1)
    (heq : ∀ e ∈ inDomEdges D, ψ₁ (hexTarget e) + ψ₁ e.1 = ψ₂ (hexTarget e) + ψ₂ e.1)
    {z : HexVertex} (hz : z ∈ domVerts D) : ψ₁ z = ψ₂ z := by
  have he₀_v : e₀.1 ∈ domVerts D := (mem_domVerts_of_inDomEdges
    (mem_inDomEdges_iff.mpr (Or.inl (mem_bdryEdges_iff.mp he₀).1))).1
  have hreach := inDomStep_connected hD he₀_v hz
  clear hz
  induction hreach with
  | refl => exact h0
  | @tail b c _ hstep ih =>
    obtain ⟨j, rfl, hin⟩ := hstep
    have h := heq (b, j) hin
    rw [ih] at h
    exact add_right_cancel h

end DualPotential

end ProbabilityTheory
