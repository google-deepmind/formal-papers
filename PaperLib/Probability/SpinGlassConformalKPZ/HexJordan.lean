module

public import PaperLib.Probability.SpinGlassConformalKPZ.HexPlanarity
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Complex.Circle.CharacterExtension
import TauCeti.Analysis.Complex.Circle.Conj
import TauCeti.Analysis.Complex.Circle.HalfAngle
import TauCeti.Analysis.Complex.Circle.Path
import TauCeti.Analysis.Complex.Circle.PolarCurve
import TauCeti.Analysis.Complex.Circle.PowerRecurrence
import TauCeti.Analysis.Complex.Circle.Rotation
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.Circle.AddCircle

/-!
# Hexagonal Jordan Domains and the Single Boundary Cycle Theorem

This module introduces `IsHexJordanDomain`, proves the cut-subdomain lemma
`isHexJordanDomain_primalComp`, develops the CCW dual boundary bijection `bdryNext`/`bdryPrev`,
proves that every boundary cycle embeds as a `TauCeti.IsJordanCurve`, and establishes the single
boundary cycle and Voronoi filled-hull characterization `bdryEdges_single_cycle`.
-/

@[expose] public section

namespace ProbabilityTheory

open Set Metric Topology Filter Complex
open scoped Real

private lemma sqrt3_pos_hj : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_sq_hj : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-! ### Section 2: Hexagonal Jordan domains and single boundary cycle -/

section HexJordanDomain

/-- Primal connectivity of a subset of `ℤ × ℤ` in `SimpleGraph.triangularLatticeGraph`. -/
def IsPrimalConnected (S : Set (ℤ × ℤ)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S,
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v, ∀ p ∈ w.support, p ∈ S

/-- A finite nonempty primal-connected set `D` of triangular-lattice sites whose complement `Dᶜ`
is also primal-connected. -/
structure IsHexJordanDomain (D : Finset (ℤ × ℤ)) : Prop where
  nonempty : D.Nonempty
  connected : IsPrimalConnected (D : Set (ℤ × ℤ))
  compl_connected : IsPrimalConnected ((D : Set (ℤ × ℤ))ᶜ)

/-- Connected component of `w₀` inside a finite set `S` of triangular-lattice sites. -/
noncomputable def primalComp (S : Finset (ℤ × ℤ)) (w₀ : ℤ × ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact S.filter fun v ↦
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk w₀ v, ∀ p ∈ w.support, p ∈ S

theorem mem_primalComp_iff {S : Finset (ℤ × ℤ)} {w₀ v : ℤ × ℤ} :
    v ∈ primalComp S w₀ ↔
      v ∈ S ∧ ∃ w : SimpleGraph.triangularLatticeGraph.Walk w₀ v, ∀ p ∈ w.support, p ∈ S := by
  classical simp [primalComp]

/-- **Cut-subdomain lemma**: if `D` is a hexagonal Jordan domain and `P ⊆ D` is a set of sites
every one of which can reach `Dᶜ` inside `P ∪ Dᶜ`, then every connected component `K` of `D \ P`
is again a hexagonal Jordan domain. -/
theorem isHexJordanDomain_primalComp {D P : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    (_hP : P ⊆ D)
    (hP_reach : ∀ u ∈ P, ∃ v ∉ D, ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
      ∀ x ∈ w.support, x ∈ P ∨ x ∉ D)
    {w₀ : ℤ × ℤ} (hw₀ : w₀ ∈ D \ P) :
    IsHexJordanDomain (primalComp (D \ P) w₀) := by
  set K := primalComp (D \ P) w₀
  have hK_sub : K ⊆ D \ P := fun v hv ↦ (mem_primalComp_iff.mp hv).1
  have hw₀K : w₀ ∈ K := mem_primalComp_iff.mpr ⟨hw₀, .nil, fun p hp ↦ by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp; rwa [hp]⟩
  have hK_conn : IsPrimalConnected (K : Set (ℤ × ℤ)) := by
    intro u hu v hv
    obtain ⟨_, wu, hwu⟩ := mem_primalComp_iff.mp hu
    obtain ⟨_, wv, hwv⟩ := mem_primalComp_iff.mp hv
    refine ⟨wu.reverse.append wv, fun p hp ↦ ?_⟩
    have hmem : p ∈ wu.support ∨ p ∈ wv.support := by
      have := SimpleGraph.Walk.support_append wu.reverse wv
      rw [this] at hp
      rcases List.mem_append.mp hp with h1 | h2
      · left; exact List.mem_reverse.mp (SimpleGraph.Walk.support_reverse wu ▸ h1)
      · right; exact List.mem_of_mem_tail h2
    rcases hmem with h1 | h2
    · exact mem_primalComp_iff.mpr ⟨hwu p h1, wu.takeUntil p h1,
        fun q hq ↦ hwu q (SimpleGraph.Walk.support_takeUntil_subset_support wu h1 hq)⟩
    · exact mem_primalComp_iff.mpr ⟨hwv p h2, wv.takeUntil p h2,
        fun q hq ↦ hwv q (SimpleGraph.Walk.support_takeUntil_subset_support wv h2 hq)⟩
  -- Pick a boundary site in `D` with max first coordinate, adjacent to `Dᶜ`.
  obtain ⟨u_max, hu_max, hmax⟩ := D.exists_max_image Prod.fst hD.nonempty
  have hv_out : u_max + (1, 0) ∉ D := by
    intro hmem
    have hle := hmax _ hmem
    simp at hle
  have hadj_out : SimpleGraph.triangularLatticeGraph.Adj u_max (u_max + (1, 0)) := by
    rw [← SimpleGraph.mem_triangularNeighbors, SimpleGraph.triangularNeighbors_def]
    simp [Prod.ext_iff]
  -- Every `x ∉ K` reaches some `v ∉ D` inside `Kᶜ`.
  have hreach_out : ∀ x, x ∉ K → ∃ v ∉ D, ∃ w : SimpleGraph.triangularLatticeGraph.Walk x v,
      ∀ q ∈ w.support, q ∉ K := by
    intro x hx
    by_cases hxD : x ∈ D
    · by_cases hxP : x ∈ P
      · obtain ⟨v, hv, w, hw⟩ := hP_reach x hxP
        refine ⟨v, hv, w, fun q hq hqK ↦ ?_⟩
        have hqDP := Finset.mem_sdiff.mp (hK_sub hqK)
        rcases hw q hq with hqP | hqD
        · exact hqDP.2 hqP
        · exact hqD hqDP.1
      · -- `x ∈ D \ P` and `x ∉ K`: walk in `D` from `x` to `u_max`, stop at first hit of `P ∪ Dᶜ`.
        obtain ⟨w, hw⟩ := hD.connected x hxD u_max hu_max
        let wfull : SimpleGraph.triangularLatticeGraph.Walk x (u_max + (1, 0)) :=
          w.append (.cons hadj_out .nil)
        have hfirst : ∀ (a b : ℤ × ℤ) (p : SimpleGraph.triangularLatticeGraph.Walk a b),
            (∀ q ∈ p.support, q ∈ D ∨ q = u_max + (1, 0)) →
            (b ∈ P ∨ b ∉ D) →
            ∃ y, (y ∈ P ∨ y ∉ D) ∧ ∃ p' : SimpleGraph.triangularLatticeGraph.Walk a y,
              ∀ q ∈ p'.support, q ∈ K → a ∈ K := by
          intro a b p hp hb
          induction p with
          | @nil u =>
            refine ⟨u, hb, .nil, fun q hq hqK ↦ ?_⟩
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
            rwa [← hq]
          | @cons a₁ a₂ b₁ hadj p' ih =>
            by_cases ha₁ : a₁ ∈ P ∨ a₁ ∉ D
            · refine ⟨a₁, ha₁, .nil, fun q hq hqK ↦ ?_⟩
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
              rwa [← hq]
            · push Not at ha₁
              obtain ⟨y, hy, q', hq'⟩ := ih (fun q hq ↦ hp q (by simp [hq])) hb
              refine ⟨y, hy, .cons hadj q', fun q hq hqK ↦ ?_⟩
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
              rcases hq with rfl | hq
              · exact hqK
              · have ha₂K : a₂ ∈ K := hq' q hq hqK
                obtain ⟨_, w₀a₂, hw₀a₂⟩ := mem_primalComp_iff.mp ha₂K
                have ha₁DP : a₁ ∈ D \ P := Finset.mem_sdiff.mpr ⟨ha₁.2, ha₁.1⟩
                exact mem_primalComp_iff.mpr ⟨ha₁DP, w₀a₂.append (.cons hadj.symm .nil),
                  fun r hr ↦ by
                    rw [SimpleGraph.Walk.support_append] at hr
                    rcases List.mem_append.mp hr with h1 | h2
                    · exact hw₀a₂ r h1
                    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                        List.tail_cons, List.mem_singleton] at h2
                      rwa [h2]⟩
        obtain ⟨y, hy, w₁, hw₁⟩ := hfirst x (u_max + (1, 0)) wfull
          (fun q hq ↦ by
            rw [SimpleGraph.Walk.support_append] at hq
            rcases List.mem_append.mp hq with h1 | h2
            · exact Or.inl (hw q h1)
            · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.tail_cons, List.mem_singleton] at h2
              exact Or.inr h2) (Or.inr hv_out)
        have hw₁_notK : ∀ q ∈ w₁.support, q ∉ K := fun q hq hqK ↦ hx (hw₁ q hq hqK)
        rcases hy with hyP | hyD
        · obtain ⟨v, hv, w₂, hw₂⟩ := hP_reach y hyP
          refine ⟨v, hv, w₁.append w₂, fun q hq hqK ↦ ?_⟩
          rw [SimpleGraph.Walk.support_append] at hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hw₁_notK q h1 hqK
          · have hqDP := Finset.mem_sdiff.mp (hK_sub hqK)
            rcases hw₂ q (List.mem_of_mem_tail h2) with hqP | hqD
            · exact hqDP.2 hqP
            · exact hqD hqDP.1
        · exact ⟨y, hyD, w₁, hw₁_notK⟩
    · exact ⟨x, hxD, .nil, fun q hq ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq; rwa [hq]⟩
  refine ⟨⟨w₀, hw₀K⟩, hK_conn, ?_⟩
  intro u hu v hv
  obtain ⟨u', hu', wu, hwu⟩ := hreach_out u hu
  obtain ⟨v', hv', wv, hwv⟩ := hreach_out v hv
  obtain ⟨wmid, hwmid⟩ := hD.compl_connected u' hu' v' hv'
  refine ⟨(wu.append wmid).append wv.reverse, fun q hq ↦ ?_⟩
  rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append] at hq
  rcases List.mem_append.mp hq with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact hwu q h1a
    · intro hqK; exact hwmid q (List.mem_of_mem_tail h1b) (Finset.mem_sdiff.mp (hK_sub hqK)).1
  · exact hwv q
      (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse wv ▸ List.mem_of_mem_tail h2))

/-- All directed dual edges incident to at least one face of `D`. -/
def domDirEdges (D : Finset (ℤ × ℤ)) : Finset HexDirEdge :=
  D.biUnion fun p ↦
    ({((p, true), (0 : Fin 3)), ((p, true), 1), ((p, true), 2),
      ((p, false), 0), ((p, false), 1), ((p, false), 2),
      ((p + (-1, 0), true), 0), ((p + (-1, 0), true), 1), ((p + (-1, 0), true), 2),
      ((p + (-1, -1), true), 0), ((p + (-1, -1), true), 1), ((p + (-1, -1), true), 2),
      ((p + (0, -1), false), 0), ((p + (0, -1), false), 1), ((p + (0, -1), false), 2),
      ((p + (-1, -1), false), 0), ((p + (-1, -1), false), 1), ((p + (-1, -1), false), 2)} :
      Finset HexDirEdge)

theorem mem_domDirEdges_of_left {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (h : hexLeft e ∈ D) :
    e ∈ domDirEdges D := by
  rw [domDirEdges, Finset.mem_biUnion]
  refine ⟨hexLeft e, h, ?_⟩
  rcases e with ⟨⟨⟨m, n⟩, b⟩, j⟩
  cases b <;> fin_cases j <;>
    simp [hexLeft_def, Prod.ext_iff]

theorem mem_domDirEdges_of_right {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (h : hexRight e ∈ D) :
    e ∈ domDirEdges D := by
  rw [domDirEdges, Finset.mem_biUnion]
  refine ⟨hexRight e, h, ?_⟩
  rcases e with ⟨⟨⟨m, n⟩, b⟩, j⟩
  cases b <;> fin_cases j <;>
    simp [hexRight_def, Prod.ext_iff]

/-- The CCW directed boundary edges of a finite domain `D` (`hexLeft e ∈ D`, `hexRight e ∉ D`). -/
def bdryEdges (D : Finset (ℤ × ℤ)) : Finset HexDirEdge :=
  (domDirEdges D).filter fun e ↦ hexLeft e ∈ D ∧ hexRight e ∉ D

@[simp]
theorem mem_bdryEdges_iff {D : Finset (ℤ × ℤ)} {e : HexDirEdge} :
    e ∈ bdryEdges D ↔ hexLeft e ∈ D ∧ hexRight e ∉ D := by
  simp only [bdryEdges, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ mem_domDirEdges_of_left h.1

/-- Every dual vertex starts at most one CCW boundary edge of `D`. -/
theorem bdryEdges_source_inj {D : Finset (ℤ × ℤ)} {e₁ e₂ : HexDirEdge}
    (h₁ : e₁ ∈ bdryEdges D) (h₂ : e₂ ∈ bdryEdges D) (hs : e₁.1 = e₂.1) : e₁ = e₂ := by
  rcases e₁ with ⟨z₁, j₁⟩
  rcases e₂ with ⟨z₂, j₂⟩
  dsimp only at hs; subst hs
  rw [mem_bdryEdges_iff] at h₁ h₂
  suffices j₁ = j₂ by rw [this]
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all [hexLeft_def, hexRight_def]

/-- Next CCW boundary edge along `∂D`. -/
def bdryNext (D : Finset (ℤ × ℤ)) (e : HexDirEdge) : HexDirEdge :=
  let w := hexTarget e
  let r := hexRevIdx e.1 e.2
  if hexFace w (r + 1) ∈ D then (w, r + 1) else (w, r + 2)

/-- Previous CCW boundary edge along `∂D`. -/
def bdryPrev (D : Finset (ℤ × ℤ)) (e : HexDirEdge) : HexDirEdge :=
  if hexFace e.1 (e.2 + 1) ∈ D then hexRev (e.1, e.2 + 2) else hexRev (e.1, e.2 + 1)

theorem bdryNext_def (D : Finset (ℤ × ℤ)) (e : HexDirEdge) :
    bdryNext D e =
      if hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∈ D then
        (hexTarget e, hexRevIdx e.1 e.2 + 1)
      else (hexTarget e, hexRevIdx e.1 e.2 + 2) := rfl

theorem bdryPrev_def (D : Finset (ℤ × ℤ)) (e : HexDirEdge) :
    bdryPrev D e =
      if hexFace e.1 (e.2 + 1) ∈ D then hexRev (e.1, e.2 + 2) else hexRev (e.1, e.2 + 1) := rfl

theorem bdryNext_mem {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    bdryNext D e ∈ bdryEdges D := by
  rw [mem_bdryEdges_iff] at he ⊢
  have hlr := hexFace_rev_left_right e.1 e.2
  dsimp only [bdryNext]
  split_ifs with h
  · refine ⟨h, ?_⟩
    change hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1 + 2) ∉ D
    have : hexRevIdx e.1 e.2 + 1 + 2 = hexRevIdx e.1 e.2 := by
      generalize hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
    rw [this, hexTarget_def, hlr.1]; exact he.2
  · refine ⟨?_, ?_⟩
    · change hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 2) ∈ D
      rw [hexTarget_def, hlr.2]; exact he.1
    · change hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 2 + 2) ∉ D
      have : hexRevIdx e.1 e.2 + 2 + 2 = hexRevIdx e.1 e.2 + 1 := by
        generalize hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
      rw [this]; exact h

theorem bdryPrev_mem {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    bdryPrev D e ∈ bdryEdges D := by
  rw [mem_bdryEdges_iff] at he ⊢
  dsimp only [bdryPrev]
  split_ifs with h
  · rw [hexLeft_hexRev, hexRight_hexRev]
    refine ⟨?_, ?_⟩
    · change hexFace e.1 (e.2 + 2 + 2) ∈ D
      have : e.2 + 2 + 2 = e.2 + 1 := by generalize e.2 = j; fin_cases j <;> decide
      rw [this]; exact h
    · exact he.2
  · rw [hexLeft_hexRev, hexRight_hexRev]
    refine ⟨?_, ?_⟩
    · change hexFace e.1 (e.2 + 1 + 2) ∈ D
      have : e.2 + 1 + 2 = e.2 := by generalize e.2 = j; fin_cases j <;> decide
      rw [this]; exact he.1
    · exact h

theorem bdryPrev_bdryNext {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    bdryPrev D (bdryNext D e) = e := by
  rw [mem_bdryEdges_iff] at he
  have hlr := hexFace_rev_left_right e.1 e.2
  dsimp only [bdryNext, bdryPrev]
  split_ifs with h1 h2 h3
  · have : hexRevIdx e.1 e.2 + 1 + 2 = hexRevIdx e.1 e.2 := by
      generalize hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
    rw [this]; exact hexRev_hexRev e
  · exfalso; apply h2
    have : hexRevIdx e.1 e.2 + 1 + 1 = hexRevIdx e.1 e.2 + 2 := by
      generalize hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
    rw [this, hexTarget_def, hlr.2]; exact he.1
  · exfalso
    have : hexRevIdx e.1 e.2 + 2 + 1 = hexRevIdx e.1 e.2 := by
      generalize hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
    rw [this, hexTarget_def, hlr.1] at h3; exact he.2 h3
  · have : hexRevIdx e.1 e.2 + 2 + 1 = hexRevIdx e.1 e.2 := by
      generalize hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
    rw [this]; exact hexRev_hexRev e

theorem bdryNext_bdryPrev {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    bdryNext D (bdryPrev D e) = e := by
  have hmem := bdryPrev_mem he
  rw [mem_bdryEdges_iff] at he
  dsimp only [bdryPrev]
  split_ifs with h
  · dsimp only [bdryNext]
    have ht : hexTarget (hexRev (e.1, e.2 + 2)) = e.1 := hexTarget_hexRev (e.1, e.2 + 2)
    have hr : hexRevIdx (hexRev (e.1, e.2 + 2)).1 (hexRev (e.1, e.2 + 2)).2 = e.2 + 2 := by
      have := hexRev_hexRev (e.1, e.2 + 2)
      exact congrArg Prod.snd this
    rw [ht, hr]
    have h21 : e.2 + 2 + 1 = e.2 := by generalize e.2 = j; fin_cases j <;> decide
    rw [h21]; simp [show hexFace e.1 e.2 ∈ D from he.1]
  · dsimp only [bdryNext]
    have ht : hexTarget (hexRev (e.1, e.2 + 1)) = e.1 := hexTarget_hexRev (e.1, e.2 + 1)
    have hr : hexRevIdx (hexRev (e.1, e.2 + 1)).1 (hexRev (e.1, e.2 + 1)).2 = e.2 + 1 := by
      have := hexRev_hexRev (e.1, e.2 + 1)
      exact congrArg Prod.snd this
    rw [ht, hr]
    have h11 : e.2 + 1 + 1 = e.2 + 2 := by generalize e.2 = j; fin_cases j <;> decide
    have h12 : e.2 + 1 + 2 = e.2 := by generalize e.2 = j; fin_cases j <;> decide
    rw [h11, h12]; simp [show hexFace e.1 (e.2 + 2) ∉ D from he.2]

theorem bdryNext_source (D : Finset (ℤ × ℤ)) (e : HexDirEdge) :
    (bdryNext D e).1 = hexTarget e := by
  dsimp only [bdryNext]; split_ifs <;> rfl

/-- Orbit length of a boundary edge `e ∈ bdryEdges D` under `bdryNext D`. -/
noncomputable def bdryOrbitLen (D : Finset (ℤ × ℤ)) (e : HexDirEdge) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 0 < n ∧ (bdryNext D)^[n] e = e then Nat.find h else 1

theorem bdryNext_iterate_mem {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    ∀ n : ℕ, (bdryNext D)^[n] e ∈ bdryEdges D
  | 0 => he
  | n + 1 => by rw [Function.iterate_succ_apply']; exact bdryNext_mem (bdryNext_iterate_mem he n)

theorem bdryNext_exists_return {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    ∃ n : ℕ, 0 < n ∧ (bdryNext D)^[n] e = e := by
  have hmaps : Set.MapsTo (fun k : ℕ ↦ (bdryNext D)^[k] e)
      (Finset.range ((bdryEdges D).card + 1) : Set ℕ) (bdryEdges D : Set HexDirEdge) :=
    fun k _ ↦ bdryNext_iterate_mem he k
  have hcard : (bdryEdges D).card < (Finset.range ((bdryEdges D).card + 1)).card := by simp
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k hk ↦ hmaps hk)
  wlog hij : i < j generalizing i j
  · exact this j hj i hi hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
  refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
  have hcancel : ∀ k (x y : HexDirEdge), x ∈ bdryEdges D → y ∈ bdryEdges D →
      (bdryNext D)^[k] x = (bdryNext D)^[k] y → x = y := by
    intro k
    induction k with
    | zero => intro x y _ _ h; exact h
    | succ k ih =>
      intro x y hx hy h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have h1 := congrArg (bdryPrev D) h
      rw [bdryPrev_bdryNext (bdryNext_iterate_mem hx k),
          bdryPrev_bdryNext (bdryNext_iterate_mem hy k)] at h1
      exact ih x y hx hy h1
  apply hcancel i _ _ (bdryNext_iterate_mem he (j - i)) he
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hij)]
  exact heq.symm

theorem bdryOrbitLen_spec {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    0 < bdryOrbitLen D e ∧ (bdryNext D)^[bdryOrbitLen D e] e = e ∧
    ∀ k : ℕ, 0 < k → k < bdryOrbitLen D e → (bdryNext D)^[k] e ≠ e := by
  classical
  have hex := bdryNext_exists_return he
  simp only [bdryOrbitLen, hex, ↓reduceDIte]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun k hk hlt h ↦ Nat.find_min hex hlt ⟨hk, h⟩⟩

theorem bdryOrbit_injOn {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    Set.InjOn (fun k : ℕ ↦ (bdryNext D)^[k] e) (Iio (bdryOrbitLen D e)) := by
  intro i hi j hj heq
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this hj hi heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm hne))
  have hspec := bdryOrbitLen_spec he
  have hcancel : ∀ k (x y : HexDirEdge), x ∈ bdryEdges D → y ∈ bdryEdges D →
      (bdryNext D)^[k] x = (bdryNext D)^[k] y → x = y := by
    intro k
    induction k with
    | zero => intro x y _ _ h; exact h
    | succ k ih =>
      intro x y hx hy h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have h1 := congrArg (bdryPrev D) h
      rw [bdryPrev_bdryNext (bdryNext_iterate_mem hx k),
          bdryPrev_bdryNext (bdryNext_iterate_mem hy k)] at h1
      exact ih x y hx hy h1
  have hret : (bdryNext D)^[j - i] e = e := by
    apply hcancel i _ _ (bdryNext_iterate_mem he (j - i)) he
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hij)]
    exact heq.symm
  exact hspec.2.2 (j - i) (Nat.sub_pos_of_lt hij) (lt_of_le_of_lt (Nat.sub_le j i) hj) hret

theorem bdryOrbitLen_ge_three {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    3 ≤ bdryOrbitLen D e := by
  have hspec := bdryOrbitLen_spec he
  have h1 : (bdryNext D)^[1] e ≠ e := by
    intro h
    have hs : (bdryNext D e).1 = e.1 := congrArg Prod.fst h
    rw [bdryNext_source, hexTarget_def] at hs
    exact hexGraph.loopless.irrefl e.1 ⟨e.2, hs⟩
  have h2 : (bdryNext D)^[2] e ≠ e := by
    intro h
    have h1m := bdryNext_mem he
    have hs : (bdryNext D (bdryNext D e)).1 = e.1 := congrArg Prod.fst h
    rw [bdryNext_source] at hs
    have hrev : bdryNext D e = hexRev e := by
      have hsrc : (bdryNext D e).1 = hexTarget e := bdryNext_source D e
      rcases hbn : bdryNext D e with ⟨w, j⟩
      rw [hbn] at hsrc hs
      dsimp only at hsrc hs
      subst hsrc
      have hj : hexNeighbor (hexTarget e) j = e.1 := hs
      have hrev_eq : j = hexRevIdx e.1 e.2 :=
        hexNeighbor_injective (hexTarget e) (hj.trans (hexNeighbor_rev e.1 e.2).symm)
      rw [hrev_eq]; rfl
    rw [mem_bdryEdges_iff] at he h1m
    rw [hrev, hexLeft_hexRev] at h1m
    exact he.2 h1m.1
  by_contra hlt
  have hpos := hspec.1
  have : bdryOrbitLen D e = 1 ∨ bdryOrbitLen D e = 2 := by omega
  rcases this with h | h
  · exact h1 (h ▸ hspec.2.1)
  · exact h2 (h ▸ hspec.2.1)

/-- Piecewise-linear parametrization on `[0, N]` of the boundary cycle starting at `e`. -/
noncomputable def hexCycleParam (D : Finset (ℤ × ℤ)) (e : HexDirEdge) (t : ℝ) : ℂ :=
  let N := bdryOrbitLen D e
  let k := (Int.floor t).natMod N
  let s := t - (Int.floor t : ℝ)
  let ek := (bdryNext D)^[k] e
  ((1 - s : ℝ) : ℂ) * hexEmbed ek.1 + (s : ℂ) * hexEmbed (hexTarget ek)

/-- Helper: periodicity of `(bdryNext D)^[k] e` mod `bdryOrbitLen D e`. -/
theorem bdryNext_iterate_mod {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) (k : ℕ) :
    (bdryNext D)^[k % bdryOrbitLen D e] e = (bdryNext D)^[k] e := by
  set N := bdryOrbitLen D e
  have hper : ∀ q : ℕ, (bdryNext D)^[q * N] e = e := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, (bdryOrbitLen_spec he).2.1, ih]
  conv_rhs => rw [← Nat.div_add_mod k N, add_comm, Function.iterate_add_apply, mul_comm, hper]

theorem hexCycleParam_apply_Ico {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (_he : e ∈ bdryEdges D)
    {k : ℕ} (hk : k < bdryOrbitLen D e) {t : ℝ} (ht1 : (k : ℝ) ≤ t) (ht2 : t < (k : ℝ) + 1) :
    hexCycleParam D e t =
      ((1 - (t - k) : ℝ) : ℂ) * hexEmbed ((bdryNext D)^[k] e).1 +
      ((t - k : ℝ) : ℂ) * hexEmbed (hexTarget ((bdryNext D)^[k] e)) := by
  have hfl : Int.floor t = (k : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht1, by exact_mod_cast ht2⟩
  have hmod : (k : ℤ).natMod (bdryOrbitLen D e) = k := by
    rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hk]
  simp only [hexCycleParam, hfl, hmod, Int.cast_natCast]

theorem hexCycleParam_at_nat {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) (k : ℕ) :
    hexCycleParam D e (k : ℝ) = hexEmbed ((bdryNext D)^[k] e).1 := by
  have hfl : Int.floor (k : ℝ) = (k : ℤ) := Int.floor_natCast k
  have hmod : (k : ℤ).natMod (bdryOrbitLen D e) = k % bdryOrbitLen D e := by
    rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast]
  simp only [hexCycleParam, hfl, hmod, Int.cast_natCast, sub_self, sub_zero, Complex.ofReal_one,
    one_mul, Complex.ofReal_zero, zero_mul, add_zero, bdryNext_iterate_mod he]

theorem hexCycleParam_zero_eq_len {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    hexCycleParam D e 0 = hexCycleParam D e (bdryOrbitLen D e : ℝ) := by
  have h0 : hexCycleParam D e 0 = hexEmbed e.1 := by
    simpa only [Nat.cast_zero, Function.iterate_zero_apply] using hexCycleParam_at_nat he 0
  rw [h0, hexCycleParam_at_nat he (bdryOrbitLen D e), (bdryOrbitLen_spec he).2.1]

theorem continuousOn_hexCycleParam {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    ContinuousOn (hexCycleParam D e) (Icc 0 (bdryOrbitLen D e : ℝ)) := by
  set N := bdryOrbitLen D e
  have hstep : ∀ k : ℕ, k < N →
      ContinuousOn (hexCycleParam D e) (Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro k hk
    let f : ℝ → ℂ := fun t ↦
      ((1 - (t - k) : ℝ) : ℂ) * hexEmbed ((bdryNext D)^[k] e).1 +
      ((t - k : ℝ) : ℂ) * hexEmbed (hexTarget ((bdryNext D)^[k] e))
    have hf : ContinuousOn f (Icc (k : ℝ) ((k : ℝ) + 1)) :=
      (((Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_id.sub continuous_const))).mul
        continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul
        continuous_const)).continuousOn
    refine hf.congr fun t ht ↦ ?_
    rcases ht.2.eq_or_lt with rfl | hlt
    · have hk1 : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hk1, hexCycleParam_at_nat he (k + 1), Function.iterate_succ_apply', bdryNext_source]
      simp [f]
    · exact hexCycleParam_apply_Ico he hk ht.1 hlt
  have hcover : ∀ m : ℕ, m ≤ N → ContinuousOn (hexCycleParam D e) (Icc 0 (m : ℝ)) := by
    intro m hm
    induction m with
    | zero =>
      simp [continuousOn_singleton]
    | succ m ih =>
      have hU : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) = Icc 0 (m : ℝ) ∪ Icc (m : ℝ) ((m : ℝ) + 1) := by
        ext t; simp only [mem_Icc, mem_union, Nat.cast_succ]
        constructor
        · intro h
          by_cases htm : t ≤ (m : ℝ)
          · exact Or.inl ⟨h.1, htm⟩
          · exact Or.inr ⟨le_of_not_ge htm, h.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [hU]
      exact (ih (Nat.le_of_succ_le hm)).union_of_isClosed (hstep m hm) isClosed_Icc isClosed_Icc
  exact hcover N le_rfl

theorem injOn_hexCycleParam {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    Set.InjOn (hexCycleParam D e) (Ico 0 (bdryOrbitLen D e : ℝ)) := by
  set N := bdryOrbitLen D e
  intro t₁ ht₁ t₂ ht₂ heq
  set k₁ := Int.toNat (Int.floor t₁)
  set k₂ := Int.toNat (Int.floor t₂)
  have hk₁_lt : k₁ < N := by
    have : Int.floor t₁ < (N : ℤ) := Int.floor_lt.mpr ht₁.2
    have h0 : 0 ≤ Int.floor t₁ := Int.floor_nonneg.mpr ht₁.1
    omega
  have hk₂_lt : k₂ < N := by
    have : Int.floor t₂ < (N : ℤ) := Int.floor_lt.mpr ht₂.2
    have h0 : 0 ≤ Int.floor t₂ := Int.floor_nonneg.mpr ht₂.1
    omega
  have hk₁_le : (k₁ : ℝ) ≤ t₁ := by
    have h0 : 0 ≤ Int.floor t₁ := Int.floor_nonneg.mpr ht₁.1
    have : (k₁ : ℤ) = Int.floor t₁ := Int.toNat_of_nonneg h0
    exact_mod_cast (this ▸ Int.floor_le t₁)
  have hk₁_gt : t₁ < (k₁ : ℝ) + 1 := by
    have h0 : 0 ≤ Int.floor t₁ := Int.floor_nonneg.mpr ht₁.1
    have : (k₁ : ℤ) = Int.floor t₁ := Int.toNat_of_nonneg h0
    have hlt := Int.lt_floor_add_one t₁
    rw [← this] at hlt; exact_mod_cast hlt
  have hk₂_le : (k₂ : ℝ) ≤ t₂ := by
    have h0 : 0 ≤ Int.floor t₂ := Int.floor_nonneg.mpr ht₂.1
    have : (k₂ : ℤ) = Int.floor t₂ := Int.toNat_of_nonneg h0
    exact_mod_cast (this ▸ Int.floor_le t₂)
  have hk₂_gt : t₂ < (k₂ : ℝ) + 1 := by
    have h0 : 0 ≤ Int.floor t₂ := Int.floor_nonneg.mpr ht₂.1
    have : (k₂ : ℤ) = Int.floor t₂ := Int.toNat_of_nonneg h0
    have hlt := Int.lt_floor_add_one t₂
    rw [← this] at hlt; exact_mod_cast hlt
  rw [hexCycleParam_apply_Ico he hk₁_lt hk₁_le hk₁_gt,
      hexCycleParam_apply_Ico he hk₂_lt hk₂_le hk₂_gt] at heq
  set e₁ := (bdryNext D)^[k₁] e
  set e₂ := (bdryNext D)^[k₂] e
  set s₁ := t₁ - k₁
  set s₂ := t₂ - k₂
  have hs₁ : 0 ≤ s₁ ∧ s₁ < 1 := ⟨by linarith, by linarith⟩
  have hs₂ : 0 ≤ s₂ ∧ s₂ < 1 := ⟨by linarith, by linarith⟩
  by_cases hk : k₁ = k₂
  · have he12 : e₂ = e₁ := by simp only [e₁, e₂, hk]
    rw [he12] at heq
    have hsub : ((s₁ - s₂ : ℝ) : ℂ) * (hexEmbed (hexTarget e₁) - hexEmbed e₁.1) = 0 := by
      have : ((1 - s₁ : ℝ) : ℂ) * hexEmbed e₁.1 + (s₁ : ℂ) * hexEmbed (hexTarget e₁) -
          (((1 - s₂ : ℝ) : ℂ) * hexEmbed e₁.1 + (s₂ : ℂ) * hexEmbed (hexTarget e₁)) = 0 :=
        sub_eq_zero.mpr heq
      push_cast at this ⊢; linear_combination this
    have hvec_ne : hexEmbed (hexTarget e₁) - hexEmbed e₁.1 ≠ 0 := by
      intro h0
      have := hexEmbed_injective (sub_eq_zero.mp h0)
      exact hexGraph.loopless.irrefl e₁.1 ⟨e₁.2, this⟩
    have hs_eq : ((s₁ - s₂ : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hsub).resolve_right hvec_ne
    have hs_r : s₁ = s₂ := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hs_eq)
    have hkr : (k₁ : ℝ) = (k₂ : ℝ) := by exact_mod_cast hk
    linarith
  · exfalso
    have hene : e₁ ≠ e₂ := fun h ↦ hk (bdryOrbit_injOn he hk₁_lt hk₂_lt h)
    have hrev : e₁ ≠ hexRev e₂ := by
      intro h
      have h1m : hexLeft e₁ ∈ D ∧ hexRight e₁ ∉ D :=
        mem_bdryEdges_iff.mp (bdryNext_iterate_mem he k₁)
      have h2m : hexLeft e₂ ∈ D ∧ hexRight e₂ ∉ D :=
        mem_bdryEdges_iff.mp (bdryNext_iterate_mem he k₂)
      rw [h, hexLeft_hexRev] at h1m
      exact h2m.2 h1m.1
    have hp₁ : ((1 - s₁ : ℝ) : ℂ) * hexEmbed e₁.1 + (s₁ : ℂ) * hexEmbed (hexTarget e₁) ∈
        dualSeg e₁ :=
      ⟨1 - s₁, s₁, by linarith, hs₁.1, by ring, by simp [Complex.real_smul]⟩
    have hp₂ : ((1 - s₁ : ℝ) : ℂ) * hexEmbed e₁.1 + (s₁ : ℂ) * hexEmbed (hexTarget e₁) ∈
        dualSeg e₂ := by
      rw [heq]; exact ⟨1 - s₂, s₂, by linarith, hs₂.1, by ring, by simp [Complex.real_smul]⟩
    obtain ⟨h1, h2⟩ := dualSeg_inter_subset_endpoints hene hrev hp₁ hp₂
    have hvec1 : hexEmbed (hexTarget e₁) - hexEmbed e₁.1 ≠ 0 := fun h0 ↦
      hexGraph.loopless.irrefl e₁.1 ⟨e₁.2, hexEmbed_injective (sub_eq_zero.mp h0)⟩
    have hvec2 : hexEmbed (hexTarget e₂) - hexEmbed e₂.1 ≠ 0 := fun h0 ↦
      hexGraph.loopless.irrefl e₂.1 ⟨e₂.2, hexEmbed_injective (sub_eq_zero.mp h0)⟩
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
    have hsrc : e₁.1 = e₂.1 := hexEmbed_injective heq
    exact hene (bdryEdges_source_inj (bdryNext_iterate_mem he k₁) (bdryNext_iterate_mem he k₂) hsrc)

/-- The geometric curve traced by the boundary cycle starting at `e`. -/
noncomputable def hexCycleCurve (D : Finset (ℤ × ℤ)) (e : HexDirEdge) : Set ℂ :=
  hexCycleParam D e '' Icc 0 (bdryOrbitLen D e : ℝ)

theorem hexCycleCurve_eq_biUnion {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    hexCycleCurve D e = ⋃ k : Fin (bdryOrbitLen D e), dualSeg ((bdryNext D)^[k.val] e) := by
  ext z
  simp only [hexCycleCurve, mem_image, mem_Icc, mem_iUnion]
  constructor
  · rintro ⟨t, ⟨ht0, htN⟩, rfl⟩
    rcases htN.eq_or_lt with rfl | hlt
    · refine ⟨⟨0, (bdryOrbitLen_spec he).1⟩, ?_⟩
      have h0 : hexCycleParam D e 0 = hexEmbed e.1 := by
        simpa only [Nat.cast_zero, Function.iterate_zero_apply] using hexCycleParam_at_nat he 0
      rw [← hexCycleParam_zero_eq_len he, h0]
      exact left_mem_segment ℝ _ _
    · set k := Int.toNat (Int.floor t)
      have h0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
      have hk_lt : k < bdryOrbitLen D e := by
        have : Int.floor t < (bdryOrbitLen D e : ℤ) := Int.floor_lt.mpr hlt
        omega
      have hk_le : (k : ℝ) ≤ t := by
        have : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg h0
        exact_mod_cast (this ▸ Int.floor_le t)
      have hk_gt : t < (k : ℝ) + 1 := by
        have hkz : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg h0
        have hlt1 := Int.lt_floor_add_one t
        rw [← hkz] at hlt1; exact_mod_cast hlt1
      refine ⟨⟨k, hk_lt⟩, ?_⟩
      rw [hexCycleParam_apply_Ico he hk_lt hk_le hk_gt]
      exact ⟨1 - (t - k), t - k, by linarith, by linarith, by ring, by simp [Complex.real_smul]⟩
  · rintro ⟨⟨k, hk⟩, a, b, ha, hb, hab, rfl⟩
    refine ⟨(k : ℝ) + b, ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩, ?_⟩
    · have : (k : ℝ) + 1 ≤ (bdryOrbitLen D e : ℝ) := by exact_mod_cast hk
      linarith
    · rcases (show b ≤ 1 by linarith).eq_or_lt with rfl | hblt
      · have ha0 : a = 0 := by linarith
        have hk1 : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hk1, hexCycleParam_at_nat he (k + 1), Function.iterate_succ_apply', bdryNext_source,
          ha0, zero_smul, zero_add, one_smul]
      · rw [hexCycleParam_apply_Ico he hk (by linarith) (by linarith)]
        have hae : a = 1 - b := by linarith
        simp [hae, Complex.real_smul]

/-- The lifted homeomorphism from `AddCircle (bdryOrbitLen D e : ℝ)` onto `hexCycleCurve D e`. -/
noncomputable def hexCycleAddCircleHomeo {D : Finset (ℤ × ℤ)} {e : HexDirEdge}
    (he : e ∈ bdryEdges D) :
    AddCircle (bdryOrbitLen D e : ℝ) ≃ₜ hexCycleCurve D e := by
  set N : ℝ := (bdryOrbitLen D e : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr (bdryOrbitLen_spec he).1
  have : Fact (0 < N) := ⟨hNpos⟩
  let g : AddCircle N → ℂ := AddCircle.liftIco N 0 (hexCycleParam D e)
  have hg_cont : Continuous g :=
    AddCircle.liftIco_zero_continuous (hexCycleParam_zero_eq_len he)
      (continuousOn_hexCycleParam he)
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hx : (AddCircle.equivIco N 0 x : ℝ) ∈ Ico 0 N := by
      simpa using (AddCircle.equivIco N 0 x).property
    have hy : (AddCircle.equivIco N 0 y : ℝ) ∈ Ico 0 N := by
      simpa using (AddCircle.equivIco N 0 y).property
    have heq : hexCycleParam D e (AddCircle.equivIco N 0 x : ℝ) =
        hexCycleParam D e (AddCircle.equivIco N 0 y : ℝ) := hxy
    have hval := injOn_hexCycleParam he hx hy heq
    exact (AddCircle.equivIco N 0).injective (Subtype.ext hval)
  have hg_range : Set.range g = hexCycleCurve D e := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hx : (AddCircle.equivIco N 0 x : ℝ) ∈ Ico 0 N := by
        simpa using (AddCircle.equivIco N 0 x).property
      exact ⟨(AddCircle.equivIco N 0 x : ℝ), ⟨hx.1, hx.2.le⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, htN⟩, rfl⟩
      rcases htN.eq_or_lt with rfl | hlt
      · refine ⟨(0 : ℝ), ?_⟩
        dsimp only [g]
        rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hNpos⟩, hexCycleParam_zero_eq_len he]
      · refine ⟨(t : AddCircle N), ?_⟩
        exact AddCircle.liftIco_zero_coe_apply ⟨ht0, hlt⟩
  let fFun : AddCircle N → hexCycleCurve D e := fun x ↦ ⟨g x, hg_range ▸ Set.mem_range_self x⟩
  have hf_bij : Function.Bijective fFun :=
    ⟨fun x y h ↦ hg_inj (congrArg Subtype.val h),
     fun ⟨z, hz⟩ ↦ by
       obtain ⟨x, hx⟩ := hg_range.symm ▸ hz
       exact ⟨x, Subtype.ext hx⟩⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fFun hf_bij)
    (hg_cont.subtype_mk fun x ↦ hg_range ▸ Set.mem_range_self x)

theorem hexCycleAddCircleHomeo_coe_apply {D : Finset (ℤ × ℤ)} {e : HexDirEdge}
    (he : e ∈ bdryEdges D) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (bdryOrbitLen D e : ℝ)) :
    (hexCycleAddCircleHomeo he (t : AddCircle (bdryOrbitLen D e : ℝ)) : ℂ) =
      hexCycleParam D e t := by
  have : Fact (0 < (bdryOrbitLen D e : ℝ)) := ⟨Nat.cast_pos.mpr (bdryOrbitLen_spec he).1⟩
  change AddCircle.liftIco (bdryOrbitLen D e : ℝ) 0 (hexCycleParam D e)
    (t : AddCircle (bdryOrbitLen D e : ℝ)) = hexCycleParam D e t
  exact AddCircle.liftIco_zero_coe_apply ht

/-- Every boundary cycle of a finite set `D` embeds as a `TauCeti.IsJordanCurve`. -/
theorem isJordanCurve_hexCycleCurve {D : Finset (ℤ × ℤ)} {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    TauCeti.IsJordanCurve (hexCycleCurve D e) := by
  have hNne : (bdryOrbitLen D e : ℝ) ≠ 0 := by
    exact_mod_cast (bdryOrbitLen_spec he).1.ne'
  exact TauCeti.isJordanCurve_iff.mpr
    ⟨(hexCycleAddCircleHomeo he).symm.trans (AddCircle.homeomorphCircle hNne)⟩

/-- Helper: every point in `ℂ` lies in some unit Voronoi cell `triangularVoronoiCell 1 u`. -/
theorem exists_mem_triangularVoronoiCell (z : ℂ) :
    ∃ u : ℤ × ℤ, z ∈ triangularVoronoiCell 1 u := by
  -- Use finite search on a bounded box around `triangularCoords z`.
  set cx := Int.floor (triangularCoords z).1
  set cy := Int.floor (triangularCoords z).2
  set R : ℕ := 10
  let B : Finset (ℤ × ℤ) :=
    (Finset.Icc (cx - R) (cx + R)) ×ˢ (Finset.Icc (cy - R) (cy + R))
  have hBne : B.Nonempty := ⟨(cx, cy), Finset.mem_product.mpr ⟨by simp, by simp⟩⟩
  obtain ⟨u, huB, hmin⟩ := B.exists_min_image (fun v ↦ dist z (triangularEmbed v)) hBne
  refine ⟨u, fun v ↦ ?_⟩
  simp only [Complex.ofReal_one, one_mul]
  by_cases hvB : v ∈ B
  · exact hmin v hvB
  · -- Compare `dist z (c_u) ≤ dist z (c_(cx, cy)) ≤ 2` against `dist z (c_v)`.
    have h0_le : dist z (triangularEmbed (cx, cy)) ≤ 2 := by
      have h1 : (triangularCoords z).1 - (cx : ℝ) ∈ Ico 0 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
      have h2 : (triangularCoords z).2 - (cy : ℝ) ∈ Ico 0 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
      have hsub : z - triangularEmbed (cx, cy) =
          (((triangularCoords z).1 - cx : ℝ) : ℂ) +
          (((triangularCoords z).2 - cy : ℝ) : ℂ) * ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ := by
        have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_hj.ne'
        apply Complex.ext
        · simp only [triangularCoords_def, sub_re, add_re, mul_re, Complex.ofReal_re,
            Complex.ofReal_im, re_triangularEmbed, zero_mul, sub_zero]
          field_simp; ring
        · simp only [triangularCoords_def, sub_im, add_im, mul_im, Complex.ofReal_re,
            Complex.ofReal_im, im_triangularEmbed, zero_mul, add_zero, zero_add]
          field_simp
      rw [dist_eq_norm, hsub]
      calc ‖(((triangularCoords z).1 - cx : ℝ) : ℂ) +
              (((triangularCoords z).2 - cy : ℝ) : ℂ) * ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩‖
          ≤ ‖(((triangularCoords z).1 - cx : ℝ) : ℂ)‖ +
              ‖(((triangularCoords z).2 - cy : ℝ) : ℂ) * ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩‖ :=
            norm_add_le _ _
        _ = |(triangularCoords z).1 - cx| + |(triangularCoords z).2 - cy| * 1 := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            congr 2
            have hsq : ‖(⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ : ℂ)‖ ^ 2 = 1 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [sqrt3_sq_hj]
            nlinarith [norm_nonneg (⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ : ℂ)]
        _ ≤ 1 + 1 * 1 := by
            rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]; linarith [h1.2, h2.2]
        _ = 2 := by norm_num
    have hu_le : dist z (triangularEmbed u) ≤ 2 :=
      (hmin (cx, cy) (Finset.mem_product.mpr ⟨by simp, by simp⟩)).trans h0_le
    have hv_far : 2 ≤ dist z (triangularEmbed v) := by
      have hcoord : 10 < |(v.1 : ℝ) - (cx : ℝ)| ∨ 10 < |(v.2 : ℝ) - (cy : ℝ)| := by
        simp only [B, R, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hvB
        rcases hvB with (h | h) | (h | h)
        · left; rw [abs_of_neg (by exact_mod_cast (show v.1 - cx < 0 by omega))]
          have : (v.1 : ℝ) < (cx : ℝ) - 10 := by exact_mod_cast h
          linarith
        · left; rw [abs_of_pos (by exact_mod_cast (show 0 < v.1 - cx by omega))]
          have : (cx : ℝ) + 10 < (v.1 : ℝ) := by exact_mod_cast h
          linarith
        · right; rw [abs_of_neg (by exact_mod_cast (show v.2 - cy < 0 by omega))]
          have : (v.2 : ℝ) < (cy : ℝ) - 10 := by exact_mod_cast h
          linarith
        · right; rw [abs_of_pos (by exact_mod_cast (show 0 < v.2 - cy by omega))]
          have : (cy : ℝ) + 10 < (v.2 : ℝ) := by exact_mod_cast h
          linarith
      have hlip : ∀ w : ℂ,
          |(triangularCoords w).1| ≤ 2 * ‖w‖ ∧ |(triangularCoords w).2| ≤ 2 * ‖w‖ := by
        intro w
        have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
        have him : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
        have hs1 : 1 ≤ Real.sqrt 3 := by nlinarith [sqrt3_sq_hj, sqrt3_pos_hj]
        have hs2 : 1 / Real.sqrt 3 ≤ 1 := (div_le_one sqrt3_pos_hj).mpr hs1
        have hs3 : 2 / Real.sqrt 3 ≤ 2 := by
          rw [show (2 : ℝ) / Real.sqrt 3 = 2 * (1 / Real.sqrt 3) by ring]; linarith
        constructor
        · calc |w.re + w.im / Real.sqrt 3| ≤ |w.re| + |w.im / Real.sqrt 3| := abs_add_le _ _
            _ = |w.re| + |w.im| / Real.sqrt 3 := by rw [abs_div, abs_of_pos sqrt3_pos_hj]
            _ ≤ |w.re| + |w.im| * 1 := by
                rw [div_eq_mul_inv]; gcongr; rwa [← one_div]
            _ ≤ 2 * ‖w‖ := by linarith
        · calc |2 * w.im / Real.sqrt 3| = (2 / Real.sqrt 3) * |w.im| := by
                rw [mul_div_right_comm, abs_mul, abs_of_pos (by positivity)]
            _ ≤ 2 * ‖w‖ := by nlinarith [abs_nonneg w.im]
      have hdiff_c : triangularCoords (triangularEmbed v - z) =
          ((v.1 : ℝ) - (triangularCoords z).1, (v.2 : ℝ) - (triangularCoords z).2) := by
        have := triangularCoords_add (triangularEmbed v) (-z)
        have hneg : triangularCoords (-z) = (-(triangularCoords z).1, -(triangularCoords z).2) := by
          simpa using triangularCoords_smul (-1) z
        rw [sub_eq_add_neg, this, hneg, triangularCoords_triangularEmbed]
        ext <;> simp [sub_eq_add_neg]
      have h1 := hlip (triangularEmbed v - z)
      rw [hdiff_c] at h1
      have hf1 : |(triangularCoords z).1 - cx| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith [Int.lt_floor_add_one (triangularCoords z).1]
      have hf2 : |(triangularCoords z).2 - cy| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith [Int.lt_floor_add_one (triangularCoords z).2]
      rw [dist_comm, dist_eq_norm]
      rcases hcoord with hx | hy
      · have : |(v.1 : ℝ) - cx| ≤ |(v.1 : ℝ) - (triangularCoords z).1| +
            |(triangularCoords z).1 - cx| := by
          have h := abs_add_le ((v.1 : ℝ) - (triangularCoords z).1) ((triangularCoords z).1 - cx)
          simpa using h
        linarith [h1.1]
      · have : |(v.2 : ℝ) - cy| ≤ |(v.2 : ℝ) - (triangularCoords z).2| +
            |(triangularCoords z).2 - cy| := by
          have h := abs_add_le ((v.2 : ℝ) - (triangularCoords z).2) ((triangularCoords z).2 - cy)
          simpa using h
        linarith [h1.2]
    exact hu_le.trans hv_far

/-- Every nonempty finite set `D` has at least one boundary edge. -/
theorem bdryEdges_nonempty {D : Finset (ℤ × ℤ)} (hD : D.Nonempty) :
    (bdryEdges D).Nonempty := by
  obtain ⟨u, hu, hmax⟩ := D.exists_max_image Prod.fst hD
  have hv : u + (1, 0) ∉ D := fun hm ↦ by have := hmax _ hm; simp at this
  refine ⟨hexRev ((u, true), 2), ?_⟩
  rw [mem_bdryEdges_iff, hexLeft_hexRev, hexRight_hexRev]
  exact ⟨by simpa [hexRight_def] using hu, by simpa [hexLeft_def] using hv⟩

/-- **Single Boundary Cycle Theorem** and **Voronoi Filled-Hull Characterization** for any
hexagonal Jordan domain `D`. -/
theorem bdryEdges_single_cycle {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) :
    (∀ e ∈ bdryEdges D, ∃ k < bdryOrbitLen D e₀, (bdryNext D)^[k] e₀ = e) ∧
    TauCeti.filledHull (hexCycleCurve D e₀) = ⋃ v ∈ D, triangularVoronoiCell 1 v ∧
    (∀ v ∈ D, triangularEmbed v ∈ TauCeti.filledHull (hexCycleCurve D e₀) \ hexCycleCurve D e₀) ∧
    (∀ v ∉ D, triangularEmbed v ∈ (TauCeti.filledHull (hexCycleCurve D e₀))ᶜ) := by
  set J := hexCycleCurve D e₀
  have hJ : TauCeti.IsJordanCurve J := isJordanCurve_hexCycleCurve he₀
  have hJ_eq : J = ⋃ k : Fin (bdryOrbitLen D e₀), dualSeg ((bdryNext D)^[k.val] e₀) :=
    hexCycleCurve_eq_biUnion he₀
  -- Step 1: No lattice center `triangularEmbed v` lies on `J`.
  have hcenter_notJ : ∀ v : ℤ × ℤ, triangularEmbed v ∉ J := by
    intro v hv
    rw [hJ_eq, mem_iUnion] at hv
    obtain ⟨k, hk⟩ := hv
    have hmem := convex_toward_center_notMem_dualSeg
      (left_mem_segment ℝ (triangularEmbed v) (triangularEmbed v) |> fun _ ↦
        (by intro w; simp [dist_eq_norm] : triangularEmbed v ∈ triangularVoronoiCell 1 v))
      (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Ioc 0 1) ((bdryNext D)^[k.val] e₀)
    simp only [sub_self, zero_smul, zero_add, one_smul] at hmem
    exact hmem hk
  -- Step 2: Any point `p ∈ V₁(v) \ J` is in the same component of `Jᶜ` as `triangularEmbed v`.
  have hsame_comp : ∀ v : ℤ × ℤ, ∀ p ∈ triangularVoronoiCell 1 v, p ∉ J →
      p ∈ connectedComponentIn Jᶜ (triangularEmbed v) := by
    intro v p hp hpJ
    have hseg_disj : segment ℝ p (triangularEmbed v) ⊆ Jᶜ := by
      rintro q ⟨a, b, ha, hb, hab, rfl⟩ hqJ
      rcases hb.eq_or_lt with rfl | hbpos
      · rw [show a = 1 by linarith, one_smul, zero_smul, add_zero] at hqJ
        exact hpJ hqJ
      · rw [hJ_eq, mem_iUnion] at hqJ
        obtain ⟨k, hk⟩ := hqJ
        have hae : a = 1 - b := by linarith
        rw [hae] at hk
        exact convex_toward_center_notMem_dualSeg hp ⟨hbpos, by linarith⟩ _ hk
    exact (convex_segment p (triangularEmbed v)).isPreconnected.subset_connectedComponentIn
      (right_mem_segment ℝ p (triangularEmbed v)) hseg_disj
      (left_mem_segment ℝ p (triangularEmbed v))
  -- Step 3: Adjacent sites both in `D`, or both in `Dᶜ`, lie in the same component of `Jᶜ`.
  have hadj_same : ∀ u v : ℤ × ℤ, SimpleGraph.triangularLatticeGraph.Adj u v →
      ((u ∈ D ∧ v ∈ D) ∨ (u ∉ D ∧ v ∉ D)) →
      triangularEmbed v ∈ connectedComponentIn Jᶜ (triangularEmbed u) := by
    intro u v hadj hboth
    have hdisj : primalSeg u v ⊆ Jᶜ := by
      intro q hq hqJ
      rw [hJ_eq, mem_iUnion] at hqJ
      obtain ⟨k, hk⟩ := hqJ
      have hkm := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k.val)
      have hne : ({hexLeft ((bdryNext D)^[k.val] e₀), hexRight ((bdryNext D)^[k.val] e₀)} :
          Set (ℤ × ℤ)) ≠ {u, v} := by
        intro heq
        have hL : hexLeft ((bdryNext D)^[k.val] e₀) ∈ ({u, v} : Set (ℤ × ℤ)) :=
          heq ▸ mem_insert _ _
        have hR : hexRight ((bdryNext D)^[k.val] e₀) ∈ ({u, v} : Set (ℤ × ℤ)) :=
          heq ▸ mem_insert_of_mem _ rfl
        rcases hboth with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rcases hR with hR | hR <;> simp_all
        · rcases hL with hL | hL <;> simp_all
      exact Set.disjoint_left.mp (primalSeg_disjoint_dualSeg hadj _ hne) hq hk
    exact (convex_segment _ _).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) hdisj (right_mem_segment ℝ _ _)
  -- Lift `hadj_same` to walks in `D` and walks in `Dᶜ`.
  have hwalk_same_D : ∀ u ∈ D, ∀ v ∈ D,
      triangularEmbed v ∈ connectedComponentIn Jᶜ (triangularEmbed u) := by
    intro u hu v hv
    obtain ⟨w, hw⟩ := hD.connected u hu v hv
    induction w with
    | @nil a => exact mem_connectedComponentIn (hcenter_notJ a)
    | @cons a b c hadj w ih =>
      have ha : a ∈ D := hw a (by simp)
      have hb : b ∈ D := hw b (by simp [SimpleGraph.Walk.start_mem_support])
      have h1 := hadj_same a b hadj (Or.inl ⟨ha, hb⟩)
      have h2 := ih hb hv (fun p hp ↦ hw p (by simp [hp]))
      exact (connectedComponentIn_eq h1).symm ▸ h2
  have hwalk_same_compl : ∀ u ∉ D, ∀ v ∉ D,
      triangularEmbed v ∈ connectedComponentIn Jᶜ (triangularEmbed u) := by
    intro u hu v hv
    obtain ⟨w, hw⟩ := hD.compl_connected u hu v hv
    induction w with
    | @nil a => exact mem_connectedComponentIn (hcenter_notJ a)
    | @cons a b c hadj w ih =>
      have ha : a ∉ D := hw a (by simp)
      have hb : b ∉ D := hw b (by simp [SimpleGraph.Walk.start_mem_support])
      have h1 := hadj_same a b hadj (Or.inr ⟨ha, hb⟩)
      have h2 := ih hb hv (fun p hp ↦ hw p (by simp [hp]))
      exact (connectedComponentIn_eq h1).symm ▸ h2
  -- Step 4: Every `v ∉ D` has `triangularEmbed v ∈ (filledHull J)ᶜ`.
  have hout_all : ∀ v ∉ D, triangularEmbed v ∈ (TauCeti.filledHull J)ᶜ := by
    obtain ⟨R, hR⟩ := (TauCeti.isBounded_filledHull.mpr hJ.isCompact.isBounded).subset_closedBall 0
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (max R 0)
    let M₂ : ℕ := D.sup (fun q ↦ q.1.natAbs) + 1
    let v₀ : ℤ × ℤ := (((max M₁ M₂ : ℕ) : ℤ), (0 : ℤ))
    have hv₀_notD : v₀ ∉ D := by
      intro hvD'
      have hle := Finset.le_sup (f := fun q : ℤ × ℤ ↦ q.1.natAbs) hvD'
      simp [v₀, M₂] at hle; omega
    have hv₀_out : triangularEmbed v₀ ∈ (TauCeti.filledHull J)ᶜ := by
      intro hvF
      have hle := mem_closedBall_zero_iff.mp (hR hvF)
      have hnorm : ‖triangularEmbed v₀‖ = ((max M₁ M₂ : ℕ) : ℝ) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [v₀, re_triangularEmbed, im_triangularEmbed, Int.cast_natCast,
          Int.cast_zero, mul_zero, zero_div, sub_zero, add_zero]
        exact Real.sqrt_mul_self (Nat.cast_nonneg _)
      have h1 : (M₁ : ℝ) ≤ ((max M₁ M₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left M₁ M₂
      have h2 : R ≤ max R 0 := le_max_left R 0
      linarith
    intro v hv
    have hcomp := hwalk_same_compl v₀ hv₀_notD v hv
    intro hvF
    exact hv₀_out ((TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hcomp).mp hvF)
  -- Step 5: Every `v ∈ D` has `triangularEmbed v ∈ filledHull J \ J`.
  have hin_all : ∀ v ∈ D, triangularEmbed v ∈ TauCeti.filledHull J \ J := by
    obtain ⟨p, hp⟩ := hJ.nonempty_filledHull_sdiff
    obtain ⟨v₀, hv₀⟩ := exists_mem_triangularVoronoiCell p
    have hcomp := hsame_comp v₀ p hv₀ hp.2
    have hv₀_in : triangularEmbed v₀ ∈ TauCeti.filledHull J :=
      (TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hcomp).mp hp.1
    have hv₀_D : v₀ ∈ D := by
      by_contra hnot; exact hout_all v₀ hnot hv₀_in
    intro v hv
    have hcv := hwalk_same_D v₀ hv₀_D v hv
    exact ⟨(TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hcv).mpr hv₀_in, hcenter_notJ v⟩
  -- Step 6: Single cycle! Every `e ∈ bdryEdges D` lies in the orbit of `e₀`.
  have hsingle : ∀ e ∈ bdryEdges D, ∃ k < bdryOrbitLen D e₀, (bdryNext D)^[k] e₀ = e := by
    intro e he
    have he' := mem_bdryEdges_iff.mp he
    have hL_in := hin_all (hexLeft e) he'.1
    have hR_out := hout_all (hexRight e) he'.2
    -- The primal segment `[c_L, c_R]` connects inside `J` to outside `J`, so it must meet `J`.
    have hnot_sub : ¬(primalSeg (hexLeft e) (hexRight e) ⊆ Jᶜ) := by
      intro hsub
      have hc := (convex_segment _ _).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ _ _) hsub (right_mem_segment ℝ _ _)
      exact hR_out ((TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hc).mpr hL_in.1)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨q, hq_seg, hq_not_compl⟩ := hnot_sub
    have hqJ : q ∈ J := not_not.mp hq_not_compl
    rw [hJ_eq, mem_iUnion] at hqJ
    obtain ⟨⟨k, hk⟩, hq_dual⟩ := hqJ
    set ek := (bdryNext D)^[k] e₀
    have hfaces : ({hexLeft ek, hexRight ek} : Set (ℤ × ℤ)) = {hexLeft e, hexRight e} := by
      by_contra hne
      exact Set.disjoint_left.mp
        (primalSeg_disjoint_dualSeg (hexLeft_adj_hexRight e) ek hne) hq_seg hq_dual
    rcases hexDirEdge_eq_or_rev_of_faces_eq hfaces with heq | hrev
    · exact ⟨k, hk, heq⟩
    · exfalso
      have hkm : hexLeft ek ∈ D ∧ hexRight ek ∉ D :=
        mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)
      rw [hrev, hexLeft_hexRev] at hkm
      exact he'.2 hkm.1
  -- Step 7: `filledHull J = ⋃ v ∈ D, triangularVoronoiCell 1 v`.
  have hfill : TauCeti.filledHull J = ⋃ v ∈ D, triangularVoronoiCell 1 v := by
    ext p
    simp only [mem_iUnion]
    constructor
    · intro hpF
      by_cases hpJ : p ∈ J
      · rw [hJ_eq, mem_iUnion] at hpJ
        obtain ⟨⟨k, _⟩, hqk⟩ := hpJ
        exact ⟨hexLeft ((bdryNext D)^[k] e₀),
          (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)).1,
          dualSeg_subset_voronoi_left _ hqk⟩
      · obtain ⟨v, hv⟩ := exists_mem_triangularVoronoiCell p
        have hcomp := hsame_comp v p hv hpJ
        have hvF : triangularEmbed v ∈ TauCeti.filledHull J :=
          (TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hcomp).mp hpF
        have hvD : v ∈ D := by by_contra hnot; exact hout_all v hnot hvF
        exact ⟨v, hvD, hv⟩
    · rintro ⟨v, hvD, hpv⟩
      by_cases hpJ : p ∈ J
      · exact TauCeti.subset_filledHull hpJ
      · have hcomp := hsame_comp v p hpv hpJ
        exact (TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hcomp).mpr (hin_all v hvD).1
  exact ⟨hsingle, hfill, hin_all, hout_all⟩

end HexJordanDomain

end ProbabilityTheory
