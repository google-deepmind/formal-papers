module

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.WedgeGenus
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# One-Point Powers, Cut-Vertex Separations, and the Block-Sum Theorem

This module derives the Battle–Harary–Kodama–Youngs (1962) power, cut-vertex separation, and
block-decomposition theorems for the combinatorial orientable genus `SimpleGraph.graphGenus` from
one-point union additivity (`SimpleGraph.graphGenus_onePointUnionPair`):

1. **Powers**: `SimpleGraph.graphGenus_onePointUnionPower` establishes
   `(onePointUnionPower n G x).graphGenus = n * G.graphGenus` for every `n : ℕ`.
2. **Cut-vertex separations**: `SimpleGraph.graphGenus_eq_add_of_inter_subset_singleton` proves
   exact additivity `G.graphGenus = (G.induce U₁).graphGenus + (G.induce U₂).graphGenus`
   across any $1$-vertex separation `U₁ ∪ U₂ = Set.univ`, `U₁ ∩ U₂ ⊆ {v}` with `v ∈ U₁ ∩ U₂`
   and no edges between `U₁ \ U₂` and `U₂ \ U₁`.
3. **Block-sum theorem**: `SimpleGraph.graphGenus_eq_sum_blocks` proves by strong induction on
   vertex cardinality that
   `G.graphGenus = ∑ B : {B : Set V // G.IsBlock B}, (G.induce B.1).graphGenus` for every
   finite simple graph `G`.

## Main declarations

* `SimpleGraph.graphGenus_onePointUnionPower`
* `SimpleGraph.graphGenus_eq_add_of_inter_subset_singleton`
* `SimpleGraph.graphGenus_eq_sum_blocks`

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Powers, Cut-Vertex Separations, and Block Additivity -/

section PowersSeparationsAndBlocks

private def onePointUnionPowerSuccIso {V : Type*} (m : ℕ) (G : SimpleGraph V) (x : V) :
    onePointUnionPower (m + 2) G x ≃g
      onePointUnionPair (onePointUnionPower (m + 1) G x) G
        (onePointUnionMk (fun _ : Fin (m + 1) ↦ x) 0 x) x := by
  let xM : Fin (m + 1) → V := fun _ ↦ x
  let xS : Fin (m + 2) → V := fun _ ↦ x
  let x₀ := onePointUnionMk xM 0 x
  let φ := onePointUnionPairIso (onePointUnionPower (m + 1) G x) G x₀ x
  let e : OnePointUnionVertex xS ≃ GluingVertex φ :=
    { toFun := Quotient.lift
        (fun ⟨i, v⟩ ↦
          Fin.lastCases (gluingInr φ v) (fun j ↦ gluingInl φ (onePointUnionMk xM j v)) i)
        fun ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ h ↦ by
          change (onePointUnionSetoid xS).r ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ at h
          rw [onePointUnionSetoid_r_mk] at h
          rcases h with ⟨rfl, he⟩ | ⟨hv₁, hv₂⟩
          · obtain rfl := eq_of_heq he; rfl
          · dsimp only [xS] at hv₁ hv₂
            rw [hv₁, hv₂]
            have hcenter : ∀ i : Fin (m + 2),
                Fin.lastCases (gluingInr φ x) (fun j ↦ gluingInl φ (onePointUnionMk xM j x)) i =
                  gluingInl φ x₀ := fun i ↦ by
              cases i using Fin.lastCases with
              | last =>
                rw [Fin.lastCases_last]
                exact (gluingInl_onePointUnionPair_basepoint _ G x₀ x).symm
              | cast j =>
                rw [Fin.lastCases_castSucc]
                exact congrArg (gluingInl φ) (onePointUnionMk_center_eq xM j 0)
            exact (hcenter i₁).trans (hcenter i₂).symm
      invFun := onePointUnionPairLift
        (Quotient.lift (fun ⟨j, v⟩ ↦ onePointUnionMk xS (Fin.castSucc j) v)
          fun ⟨j₁, v₁⟩ ⟨j₂, v₂⟩ h ↦ by
            change (onePointUnionSetoid xM).r ⟨j₁, v₁⟩ ⟨j₂, v₂⟩ at h
            rw [onePointUnionSetoid_r_mk] at h
            rcases h with ⟨rfl, he⟩ | ⟨hv₁, hv₂⟩
            · obtain rfl := eq_of_heq he; rfl
            · dsimp only [xM] at hv₁ hv₂
              rw [hv₁, hv₂]
              exact onePointUnionMk_center_eq xS (Fin.castSucc j₁) (Fin.castSucc j₂))
        (fun v ↦ onePointUnionMk xS (Fin.last (m + 1)) v)
        (onePointUnionMk_center_eq xS (Fin.castSucc 0) (Fin.last (m + 1)))
      left_inv := fun u ↦ Quotient.inductionOn u fun ⟨i, v⟩ ↦ by
        cases i using Fin.lastCases with
        | last =>
          change onePointUnionPairLift _ _ _ (Fin.lastCases _ _ (Fin.last (m + 1))) = _
          rw [Fin.lastCases_last]; rfl
        | cast j =>
          change onePointUnionPairLift _ _ _ (Fin.lastCases _ _ (Fin.castSucc j)) = _
          rw [Fin.lastCases_castSucc]; rfl
      right_inv := fun w ↦ by
        obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr φ w
        · refine Quotient.inductionOn a fun ⟨j, v⟩ ↦ ?_
          change Fin.lastCases (motive := fun _ ↦ GluingVertex φ) (gluingInr φ v)
              (fun j' ↦ gluingInl φ (onePointUnionMk xM j' v)) (Fin.castSucc j) =
            gluingInl φ (onePointUnionMk xM j v)
          rw [Fin.lastCases_castSucc]
        · change Fin.lastCases (motive := fun _ ↦ GluingVertex φ) (gluingInr φ b)
              (fun j' ↦ gluingInl φ (onePointUnionMk xM j' b)) (Fin.last (m + 1)) =
            gluingInr φ b
          rw [Fin.lastCases_last] }
  refine { toEquiv := e, map_rel_iff' := fun {u v} ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ }
  · rw [glue_adj_def] at h
    rcases h with ⟨a₁, a₂, h1, h2, i, b₁, b₂, hb₁, hb₂, hadj⟩ | ⟨c₁, c₂, h1, h2, hadj⟩
    · have hu : u = onePointUnionMk xS (Fin.castSucc i) b₁ := by
        calc u = e.symm (e u) := (e.left_inv u).symm
          _ = e.symm (gluingInl φ (onePointUnionMk xM i b₁)) := by rw [← h1, ← hb₁]
          _ = onePointUnionMk xS (Fin.castSucc i) b₁ := rfl
      have hv : v = onePointUnionMk xS (Fin.castSucc i) b₂ := by
        calc v = e.symm (e v) := (e.left_inv v).symm
          _ = e.symm (gluingInl φ (onePointUnionMk xM i b₂)) := by rw [← h2, ← hb₂]
          _ = onePointUnionMk xS (Fin.castSucc i) b₂ := rfl
      exact ⟨Fin.castSucc i, b₁, b₂, hu.symm, hv.symm, hadj⟩
    · have hu : u = onePointUnionMk xS (Fin.last (m + 1)) c₁ := by
        calc u = e.symm (e u) := (e.left_inv u).symm
          _ = e.symm (gluingInr φ c₁) := congrArg e.symm h1.symm
          _ = onePointUnionMk xS (Fin.last (m + 1)) c₁ := rfl
      have hv : v = onePointUnionMk xS (Fin.last (m + 1)) c₂ := by
        calc v = e.symm (e v) := (e.left_inv v).symm
          _ = e.symm (gluingInr φ c₂) := congrArg e.symm h2.symm
          _ = onePointUnionMk xS (Fin.last (m + 1)) c₂ := rfl
      exact ⟨Fin.last (m + 1), c₁, c₂, hu.symm, hv.symm, hadj⟩
  · rcases h with ⟨i, a, b, rfl, rfl, hadj⟩
    cases i using Fin.lastCases with
    | last =>
      change (onePointUnionPair (onePointUnionPower (m + 1) G x) G x₀ x).Adj
        (e (onePointUnionMk xS (Fin.last (m + 1)) a))
        (e (onePointUnionMk xS (Fin.last (m + 1)) b))
      dsimp only [e, Equiv.coe_fn_mk]; erw [Quotient.lift_mk, Quotient.lift_mk]
      rw [Fin.lastCases_last, Fin.lastCases_last, glue_adj_inr_inr]; exact hadj
    | cast j =>
      change (onePointUnionPair (onePointUnionPower (m + 1) G x) G x₀ x).Adj
        (e (onePointUnionMk xS (Fin.castSucc j) a))
        (e (onePointUnionMk xS (Fin.castSucc j) b))
      dsimp only [e, Equiv.coe_fn_mk]; erw [Quotient.lift_mk, Quotient.lift_mk]
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, glue_adj_inl_inl,
        onePointUnion_adj_mk_mk]; exact hadj

/-- **Homogeneous one-point power genus**: the orientable combinatorial genus of the $n$-fold
one-point union `onePointUnionPower n G x` equals `n * G.graphGenus` for every `n : ℕ`. -/
theorem graphGenus_onePointUnionPower {V : Type*} [Finite V] (n : ℕ)
    (G : SimpleGraph V) (x : V) :
    (onePointUnionPower n G x).graphGenus = n * G.graphGenus := by
  induction n with
  | zero =>
    have hempty : IsEmpty (OnePointUnionVertex (fun _ : Fin 0 ↦ x)) :=
      ⟨fun u ↦ Quotient.inductionOn u fun ⟨i, _⟩ ↦ i.elim0⟩
    rw [graphGenus_eq_zero_of_isEmpty_dart ⟨fun d ↦ hempty.elim d.fst⟩, zero_mul]
  | succ n ih =>
    cases n with
    | zero => simp [(onePointUnionPowerOneIso G x).graphGenus_eq]
    | succ m =>
      have _ : Finite (OnePointUnionVertex (fun _ : Fin (m + 1) ↦ x)) := Quotient.finite _
      rw [(onePointUnionPowerSuccIso m G x).graphGenus_eq, graphGenus_onePointUnionPair, ih]
      ring

private noncomputable def onePointUnionPairInduceIso {V : Type*} (G : SimpleGraph V)
    {U₁ U₂ : Set V} {v : V} (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) (hv₁ : v ∈ U₁) (hv₂ : v ∈ U₂) :
    onePointUnionPair (G.induce U₁) (G.induce U₂) ⟨v, hv₁⟩ ⟨v, hv₂⟩ ≃g G := by
  classical
  let φ := onePointUnionPairIso (G.induce U₁) (G.induce U₂) ⟨v, hv₁⟩ ⟨v, hv₂⟩
  let toFun : GluingVertex φ → V := onePointUnionPairLift Subtype.val Subtype.val rfl
  let invFun : V → GluingVertex φ := fun w ↦
    if hw : w ∈ U₁ then gluingInl φ ⟨w, hw⟩
    else gluingInr φ ⟨w, (hcov.symm ▸ Set.mem_univ w).resolve_left hw⟩
  have hleft : Function.LeftInverse invFun toFun := fun p ↦ by
    obtain ⟨⟨a, ha⟩, rfl⟩ | ⟨⟨b, hb⟩, rfl⟩ := gluingVertex_eq_inl_or_inr φ p
    · change invFun a = _; simp [invFun, ha]
    · change invFun b = _; dsimp only [invFun]
      split_ifs with hb₁
      · have hbv : b = v := hinter ⟨hb₁, hb⟩
        cases hbv; exact gluingInl_onePointUnionPair_basepoint _ _ _ _
      · rfl
  have hright : Function.RightInverse invFun toFun := fun w ↦ by
    dsimp only [invFun]; split_ifs with hw <;> rfl
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {p q} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩ }
  · obtain ⟨⟨a₁, ha₁⟩, rfl⟩ | ⟨⟨b₁, hb₁⟩, rfl⟩ := gluingVertex_eq_inl_or_inr φ p <;>
      obtain ⟨⟨a₂, ha₂⟩, rfl⟩ | ⟨⟨b₂, hb₂⟩, rfl⟩ := gluingVertex_eq_inl_or_inr φ q
    · exact (glue_adj_inl_inl φ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩).mpr hadj
    · change G.Adj a₁ b₂ at hadj
      by_cases ha₁₂ : a₁ ∈ U₂
      · have ha₁v : a₁ = v := hinter ⟨ha₁, ha₁₂⟩; cases ha₁v
        rw [gluingInl_onePointUnionPair_basepoint, glue_adj_inr_inr]; exact hadj
      · by_cases hb₂₁ : b₂ ∈ U₁
        · have hb₂v : b₂ = v := hinter ⟨hb₂₁, hb₂⟩; cases hb₂v
          rw [← gluingInl_onePointUnionPair_basepoint, glue_adj_inl_inl]; exact hadj
        · exact False.elim (hno a₁ ⟨ha₁, ha₁₂⟩ b₂ ⟨hb₂, hb₂₁⟩ hadj)
    · change G.Adj b₁ a₂ at hadj
      by_cases hb₁₁ : b₁ ∈ U₁
      · have hb₁v : b₁ = v := hinter ⟨hb₁₁, hb₁⟩; cases hb₁v
        rw [← gluingInl_onePointUnionPair_basepoint, glue_adj_inl_inl]; exact hadj
      · by_cases ha₂₂ : a₂ ∈ U₂
        · have ha₂v : a₂ = v := hinter ⟨ha₂, ha₂₂⟩; cases ha₂v
          rw [gluingInl_onePointUnionPair_basepoint, glue_adj_inr_inr]; exact hadj
        · exact False.elim (hno a₂ ⟨ha₂, ha₂₂⟩ b₁ ⟨hb₁, hb₁₁⟩ hadj.symm)
    · exact (glue_adj_inr_inr φ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩).mpr hadj
  · rw [glue_adj_def] at hadj
    rcases hadj with ⟨_, _, rfl, rfl, h12⟩ | ⟨_, _, rfl, rfl, h12⟩ <;> exact h12

/-- **Cut-vertex separation additivity**: if `U₁` and `U₂` cover `Set.univ`, intersect inside
`{v}` with `v ∈ U₁ ∩ U₂`, and have no edges between `U₁ \ U₂` and `U₂ \ U₁`, then
`G.graphGenus = (G.induce U₁).graphGenus + (G.induce U₂).graphGenus`. -/
theorem graphGenus_eq_add_of_inter_subset_singleton {V : Type*} [Finite V] (G : SimpleGraph V)
    {U₁ U₂ : Set V} {v : V} (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) (hv₁ : v ∈ U₁) (hv₂ : v ∈ U₂) :
    G.graphGenus = (G.induce U₁).graphGenus + (G.induce U₂).graphGenus := by
  have hiso := onePointUnionPairInduceIso G hcov hinter hno hv₁ hv₂
  rw [← hiso.graphGenus_eq, graphGenus_onePointUnionPair]

private def induceUnivIso' {V : Type*} (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toFun v := v.val
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def induceSubsetIso {V : Type*} (G : SimpleGraph V) {U : Set V} (B : Set V)
    (hBU : B ⊆ U) : (G.induce U).induce (Subtype.val ⁻¹' B) ≃g G.induce B where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, hBU x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def induceImageIso {V : Type*} (G : SimpleGraph V) (U : Set V) (B₁ : Set U) :
    (G.induce U).induce B₁ ≃g G.induce (Subtype.val '' B₁) where
  toFun x := ⟨x.val.val, x.val, x.property, rfl⟩
  invFun x := let hxU : x.val ∈ U := let ⟨y, _, hy⟩ := x.property; hy ▸ y.property
    ⟨⟨x.val, hxU⟩, (Subtype.val_injective.mem_set_image (a := ⟨x.val, hxU⟩)).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma isBlock_univ_of_isBiconnected {V : Type*} {G : SimpleGraph V}
    (hbi : G.IsBiconnected) : G.IsBlock Set.univ := by
  have hiso := induceUnivIso' G
  rw [isBlock_iff]
  refine ⟨hiso.connected_iff.mpr hbi.connected, fun v hv ↦ ?_, fun {C} _ _ hC ↦ ?_⟩
  · exact ((Iso.isBiconnected_iff hiso).mp hbi).not_isCutVertex v hv
  · exact (Set.eq_univ_of_univ_subset hC).symm

private lemma unique_isBlock_of_isBiconnected {V : Type*} {G : SimpleGraph V}
    (hbi : G.IsBiconnected) {B : Set V} (hB : G.IsBlock B) : B = Set.univ :=
  hB.eq_of_subset (isBlock_univ_of_isBiconnected hbi).connected
    (isBlock_univ_of_isBiconnected hbi).not_isCutVertex (Set.subset_univ B)

private lemma subset_of_connected_of_no_cross {V : Type*} {G : SimpleGraph V} {U C : Set V}
    (hno : ∀ x ∈ U, ∀ y ∈ Uᶜ, ¬ G.Adj x y) (hC : (G.induce C).Connected)
    (hne : (C ∩ U).Nonempty) : C ⊆ U := by
  obtain ⟨u₀, hu₀C, hu₀U⟩ := hne
  intro w hwC
  obtain ⟨p⟩ := hC.preconnected ⟨u₀, hu₀C⟩ ⟨w, hwC⟩
  have hwalk : ∀ {a b : ↥C}, (G.induce C).Walk a b → a.val ∈ U → b.val ∈ U := fun q haU ↦ by
    induction q with
    | nil => exact haU
    | @cons a c _ hac _ ih =>
      exact ih (by_contra fun hcU ↦ hno a.val haU c.val hcU hac)
  exact hwalk p hu₀U

private lemma walk_mem_sdiff_of_ne {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Set V} {v : V}
    (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y)
    {a b : V} (q : G.Walk a b) (ha : a ∈ U₁ \ U₂) (hnev : ∀ z ∈ q.support, z ≠ v) :
    b ∈ U₁ \ U₂ := by
  induction q with
  | nil => exact ha
  | @cons a c b hac q' ih =>
    have hcv : c ≠ v := hnev c (by simp)
    have hc : c ∈ U₁ \ U₂ := by
      rcases hcov.symm ▸ Set.mem_univ c with hc₁ | hc₂
      · exact ⟨hc₁, fun hc₂ ↦ hcv (hinter ⟨hc₁, hc₂⟩)⟩
      · by_cases hc₁ : c ∈ U₁
        · exact (hcv (hinter ⟨hc₁, hc₂⟩)).elim
        · exact (hno a ha c ⟨hc₂, hc₁⟩ hac).elim
    exact ih hc (fun z hz ↦ hnev z (by simp [hz]))

private lemma not_both_sdiff_of_no_cutVertex {V : Type*} {G : SimpleGraph V} {U₁ U₂ C : Set V}
    {v : V} (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) (hv₁ : v ∈ U₁) (hv₂ : v ∈ U₂)
    (hc : (G.induce C).Connected) (hcut : ∀ w, ¬ (G.induce C).IsCutVertex w) :
    ¬ ((C ∩ (U₁ \ U₂)).Nonempty ∧ (C ∩ (U₂ \ U₁)).Nonempty) := by
  rintro ⟨⟨x, hxC, hx₁, hx₂⟩, ⟨y, hyC, hy₂, hy₁⟩⟩
  obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne hc hcut hxC hyC
    (fun h ↦ hx₂ (h ▸ hv₂)) (fun h ↦ hy₁ (h ▸ hv₁))
  exact hy₁ (walk_mem_sdiff_of_ne hcov hinter hno p ⟨hx₁, hx₂⟩ (fun z hz ↦ (hp z hz).2)).1

private lemma exists_edge_sdiff_to_inter_of_walk {V : Type*} {G : SimpleGraph V}
    {U₁ U₂ : Set V} (hcov : U₁ ∪ U₂ = Set.univ)
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y)
    {a b : V} (p : G.Walk a b) (ha : a ∈ U₁ \ U₂) (hb : b ∉ U₁ \ U₂) :
    ∃ x ∈ U₁ \ U₂, ∃ y ∈ U₁ ∩ U₂, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a c b hac q ih =>
    by_cases hc : c ∈ U₁ \ U₂
    · exact ih hc hb
    · refine ⟨a, ha, c, ?_, hac⟩
      rcases hcov.symm ▸ Set.mem_univ c with hc₁ | hc₂
      · exact ⟨hc₁, by_contra fun hc₂ ↦ hc ⟨hc₁, hc₂⟩⟩
      · by_cases hc₁ : c ∈ U₁
        · exact ⟨hc₁, hc₂⟩
        · exact (hno a ha c ⟨hc₂, hc₁⟩ hac).elim

private lemma isBlock_induce_of_subset {V : Type*} {G : SimpleGraph V} {U B : Set V}
    (hBU : B ⊆ U) (hB : G.IsBlock B) : (G.induce U).IsBlock (Subtype.val ⁻¹' B) := by
  have hiso := induceSubsetIso G B hBU
  rw [isBlock_iff]
  refine ⟨hiso.connected_iff.mpr hB.connected, fun w hw ↦ ?_, fun {C₁} hc₁ hcut₁ hBC₁ ↦ ?_⟩
  · exact ((Iso.isBiconnected_iff hiso).mp ⟨hB.connected, hB.not_isCutVertex⟩).not_isCutVertex w hw
  · have hisoC := induceImageIso G U C₁
    have heq := hB.eq_of_subset (hisoC.connected_iff.mp hc₁)
      (fun w hw ↦ ((Iso.isBiconnected_iff hisoC).mpr ⟨hc₁, hcut₁⟩).not_isCutVertex w hw)
      (fun x hx ↦ ⟨⟨x, hBU hx⟩, hBC₁ hx, rfl⟩)
    ext ⟨x, hxU⟩
    exact ⟨fun hx ↦ hBC₁ hx, fun hxC ↦ by
      have hmem : x ∈ Subtype.val '' C₁ := ⟨⟨x, hxU⟩, hxC, rfl⟩
      rwa [← heq] at hmem⟩

private lemma isBlock_image_of_clopen {V : Type*} {G : SimpleGraph V} {U : Set V}
    (hno : ∀ x ∈ U, ∀ y ∈ Uᶜ, ¬ G.Adj x y) {B₁ : Set U} (hB₁ : (G.induce U).IsBlock B₁) :
    G.IsBlock (Subtype.val '' B₁) := by
  have hiso := induceImageIso G U B₁
  rw [isBlock_iff]
  refine ⟨hiso.connected_iff.mp hB₁.connected, fun w hw ↦ ?_, fun {C} hcC hcutC hBC ↦ ?_⟩
  · exact ((Iso.isBiconnected_iff hiso).mpr
      ⟨hB₁.connected, hB₁.not_isCutVertex⟩).not_isCutVertex w hw
  · obtain ⟨⟨b, hbU⟩, hbB⟩ := hB₁.nonempty
    have hCU : C ⊆ U := subset_of_connected_of_no_cross hno hcC ⟨b, hBC ⟨⟨b, hbU⟩, hbB, rfl⟩, hbU⟩
    have hisoC := induceSubsetIso G C hCU
    have heq := hB₁.eq_of_subset (hisoC.connected_iff.mpr hcC)
      (fun w hw ↦ ((Iso.isBiconnected_iff hisoC).mp ⟨hcC, hcutC⟩).not_isCutVertex w hw)
      (fun y hy ↦ hBC ⟨y, hy, rfl⟩)
    ext z
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hBC ⟨y, hy, rfl⟩, fun hzC ↦ by
      have hz' : (⟨z, hCU hzC⟩ : ↥U) ∈ Subtype.val ⁻¹' C := hzC
      rw [← heq] at hz'; exact ⟨⟨z, hCU hzC⟩, hz', rfl⟩⟩

private lemma isBlock_image_of_separation {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Set V} {v : V}
    (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) (hv₁ : v ∈ U₁) (hv₂ : v ∈ U₂)
    (hnotiso₁ : ¬ (G.induce U₁).IsIsolated ⟨v, hv₁⟩) {B₁ : Set U₁}
    (hB₁ : (G.induce U₁).IsBlock B₁) :
    G.IsBlock (Subtype.val '' B₁) := by
  have hiso := induceImageIso G U₁ B₁
  have hne_sing : B₁ ≠ ({⟨v, hv₁⟩} : Set U₁) := fun h ↦
    hnotiso₁ (((G.induce U₁).isBlock_singleton_iff_isIsolated ⟨v, hv₁⟩).mp (h ▸ hB₁))
  obtain ⟨⟨x₀, hx₀U⟩, hx₀B⟩ := hB₁.nonempty
  have hx₀_ne : ∃ x ∈ Subtype.val '' B₁, x ∈ U₁ \ U₂ := by
    by_cases hxv : x₀ = v
    · have hne : ∃ y : U₁, y ∈ B₁ ∧ y ≠ ⟨v, hv₁⟩ := by
        by_contra hall; push Not at hall; apply hne_sing; ext y
        exact ⟨fun hy ↦ hall y hy, fun hy ↦ by
          rw [Set.mem_singleton_iff.mp hy]; subst hxv; exact hx₀B⟩
      obtain ⟨⟨y, hyU⟩, hyB, hyne⟩ := hne
      exact ⟨y, ⟨⟨y, hyU⟩, hyB, rfl⟩, hyU, fun hy₂ ↦ hyne (Subtype.ext (hinter ⟨hyU, hy₂⟩))⟩
    · exact ⟨x₀, ⟨⟨x₀, hx₀U⟩, hx₀B, rfl⟩, hx₀U, fun hx₂ ↦ hxv (hinter ⟨hx₀U, hx₂⟩)⟩
  rw [isBlock_iff]
  refine ⟨hiso.connected_iff.mp hB₁.connected, fun w hw ↦ ?_, fun {C} hcC hcutC hBC ↦ ?_⟩
  · exact ((Iso.isBiconnected_iff hiso).mpr
      ⟨hB₁.connected, hB₁.not_isCutVertex⟩).not_isCutVertex w hw
  · obtain ⟨x, hxB, hx_sdiff⟩ := hx₀_ne
    have hCU₁ : C ⊆ U₁ := fun z hzC ↦ by
      rcases hcov.symm ▸ Set.mem_univ z with hz₁ | hz₂
      · exact hz₁
      · by_contra hz₁
        exact not_both_sdiff_of_no_cutVertex hcov hinter hno hv₁ hv₂ hcC hcutC
          ⟨⟨x, hBC hxB, hx_sdiff⟩, ⟨z, hzC, hz₂, hz₁⟩⟩
    have hisoC := induceSubsetIso G C hCU₁
    have heq := hB₁.eq_of_subset (hisoC.connected_iff.mpr hcC)
      (fun w hw ↦ ((Iso.isBiconnected_iff hisoC).mp ⟨hcC, hcutC⟩).not_isCutVertex w hw)
      (fun y hy ↦ hBC ⟨y, hy, rfl⟩)
    ext z
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hBC ⟨y, hy, rfl⟩, fun hzC ↦ by
      have hz' : (⟨z, hCU₁ hzC⟩ : ↥U₁) ∈ Subtype.val ⁻¹' C := hzC
      rw [← heq] at hz'; exact ⟨⟨z, hCU₁ hzC⟩, hz', rfl⟩⟩

private lemma sum_blocks_eq_add_of_partition {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fintype {B : Set V // G.IsBlock B}] {U₁ U₂ : Set V}
    [Fintype {B₁ : Set U₁ // (G.induce U₁).IsBlock B₁}]
    [Fintype {B₂ : Set U₂ // (G.induce U₂).IsBlock B₂}]
    (hsub_or : ∀ {B : Set V}, G.IsBlock B → B ⊆ U₁ ∨ B ⊆ U₂)
    (himg₁ : ∀ {B₁ : Set U₁}, (G.induce U₁).IsBlock B₁ → G.IsBlock (Subtype.val '' B₁))
    (himg₂ : ∀ {B₂ : Set U₂}, (G.induce U₂).IsBlock B₂ →
      G.IsBlock (Subtype.val '' B₂) ∧ ¬ Subtype.val '' B₂ ⊆ U₁) :
    (∑ B : {B : Set V // G.IsBlock B}, (G.induce B.val).graphGenus) =
      (∑ B₁ : {B₁ : Set U₁ // (G.induce U₁).IsBlock B₁},
        ((G.induce U₁).induce B₁.val).graphGenus) +
      (∑ B₂ : {B₂ : Set U₂ // (G.induce U₂).IsBlock B₂},
        ((G.induce U₂).induce B₂.val).graphGenus) := by
  classical
  let e : {B : Set V // G.IsBlock B} ≃
      {B₁ : Set U₁ // (G.induce U₁).IsBlock B₁} ⊕
        {B₂ : Set U₂ // (G.induce U₂).IsBlock B₂} :=
    { toFun := fun ⟨B, hB⟩ ↦
        if hB₁ : B ⊆ U₁ then Sum.inl ⟨Subtype.val ⁻¹' B, isBlock_induce_of_subset hB₁ hB⟩
        else Sum.inr ⟨Subtype.val ⁻¹' B,
          isBlock_induce_of_subset ((hsub_or hB).resolve_left hB₁) hB⟩
      invFun := fun
        | Sum.inl ⟨B₁, hB₁⟩ => ⟨Subtype.val '' B₁, himg₁ hB₁⟩
        | Sum.inr ⟨B₂, hB₂⟩ => ⟨Subtype.val '' B₂, (himg₂ hB₂).1⟩
      left_inv := fun ⟨B, hB⟩ ↦ by
        dsimp only; split_ifs with hB₁
        · exact Subtype.ext (Set.image_preimage_eq_iff.mpr (by simpa using hB₁))
        · exact Subtype.ext (Set.image_preimage_eq_iff.mpr (by
            simpa using (hsub_or hB).resolve_left hB₁))
      right_inv := by
        rintro (⟨B₁, hB₁⟩ | ⟨B₂, hB₂⟩)
        · have himg : Subtype.val '' B₁ ⊆ U₁ := fun x ⟨y, _, hy⟩ ↦ hy ▸ y.property
          simp [himg, Subtype.val_injective.preimage_image]
        · simp [(himg₂ hB₂).2, Subtype.val_injective.preimage_image] }
  rw [Fintype.sum_equiv e _ (Sum.elim
    (fun B₁ ↦ ((G.induce U₁).induce B₁.val).graphGenus)
    (fun B₂ ↦ ((G.induce U₂).induce B₂.val).graphGenus)) (by
      rintro ⟨B, hB⟩
      dsimp only [e, Equiv.coe_fn_mk]
      split_ifs with hBU₁
      · exact (induceSubsetIso G B hBU₁).graphGenus_eq.symm
      · exact (induceSubsetIso G B ((hsub_or hB).resolve_left hBU₁)).graphGenus_eq.symm),
    Fintype.sum_sum_type]
  rfl

/-- **Battle–Harary–Kodama–Youngs (1962) Block-Sum Theorem**: the orientable combinatorial genus of
any finite simple graph equals the sum of the genera of its blocks. -/
theorem graphGenus_eq_sum_blocks.{u} {V : Type u} [Finite V] (G : SimpleGraph V)
    [Fintype {B : Set V // G.IsBlock B}] :
    G.graphGenus = ∑ B : {B : Set V // G.IsBlock B}, (G.induce B.val).graphGenus := by
  classical
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] (H : SimpleGraph W)
      [Fintype {B : Set W // H.IsBlock B}], Nat.card W = n →
      H.graphGenus = ∑ B : {B : Set W // H.IsBlock B}, (H.induce B.val).graphGenus from
    h (Nat.card V) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hn
    rcases isEmpty_or_nonempty W with hW | hW
    · have hempty : IsEmpty {B : Set W // H.IsBlock B} :=
        ⟨fun ⟨_, hB⟩ ↦ let ⟨w, _⟩ := hB.nonempty; IsEmpty.false w⟩
      rw [graphGenus_eq_zero_of_isEmpty_dart ⟨fun d ↦ IsEmpty.false d.fst⟩, Fintype.sum_empty]
    · by_cases hconn : H.Connected
      · by_cases hbi : H.IsBiconnected
        · let _ : Unique {B : Set W // H.IsBlock B} :=
            ⟨⟨⟨Set.univ, isBlock_univ_of_isBiconnected hbi⟩⟩,
              fun ⟨_, hB⟩ ↦ Subtype.ext (unique_isBlock_of_isBiconnected hbi hB)⟩
          rw [Fintype.sum_unique]
          change H.graphGenus = (H.induce Set.univ).graphGenus
          rw [(induceUnivIso' H).graphGenus_eq]
        · have hcut : ∃ v : W, H.IsCutVertex v := by
            by_contra hno; push Not at hno; exact hbi ⟨hconn, hno⟩
          obtain ⟨v, hv⟩ := hcut
          obtain ⟨U₁, U₂, hcov, hinter, hno, hc₁, hc₂⟩ :=
            exists_cutVertex_separation_of_isCutVertex hconn hv
          have hcov' : U₂ ∪ U₁ = Set.univ := Set.union_comm U₁ U₂ ▸ hcov
          have hinter' : U₂ ∩ U₁ ⊆ {v} := Set.inter_comm U₁ U₂ ▸ hinter
          have hno' : ∀ x ∈ U₂ \ U₁, ∀ y ∈ U₁ \ U₂, ¬ H.Adj x y :=
            fun x hx y hy hadj ↦ hno y hy x hx hadj.symm
          obtain ⟨y₀, hy₀⟩ := (Set.ne_univ_iff_exists_notMem U₁).mp (fun heq ↦ by
            rw [heq, Nat.card_coe_set_eq, Set.ncard_univ] at hc₁; exact Nat.lt_irrefl _ hc₁)
          obtain ⟨x₀, hx₀⟩ := (Set.ne_univ_iff_exists_notMem U₂).mp (fun heq ↦ by
            rw [heq, Nat.card_coe_set_eq, Set.ncard_univ] at hc₂; exact Nat.lt_irrefl _ hc₂)
          obtain ⟨p⟩ := hconn.preconnected x₀ y₀
          obtain ⟨a₁, ha₁, z₁, hz₁, hadj₁⟩ := exists_edge_sdiff_to_inter_of_walk hcov hno p
            ⟨(hcov.symm ▸ Set.mem_univ x₀).resolve_right hx₀, hx₀⟩ (fun h ↦ hy₀ h.1)
          have hz₁v : z₁ = v := hinter hz₁
          rw [hz₁v] at hz₁ hadj₁
          have hv₁ : v ∈ U₁ := hz₁.1
          have hv₂ : v ∈ U₂ := hz₁.2
          obtain ⟨a₂, ha₂, z₂, hz₂, hadj₂⟩ :=
            exists_edge_sdiff_to_inter_of_walk hcov' hno' p.reverse
              ⟨(hcov.symm ▸ Set.mem_univ y₀).resolve_left hy₀, hy₀⟩ (fun h ↦ hx₀ h.1)
          have hz₂v : z₂ = v := hinter ⟨hz₂.2, hz₂.1⟩; rw [hz₂v] at hadj₂
          have hnotiso₁ : ¬ (H.induce U₁).IsIsolated ⟨v, hv₁⟩ := fun hiso ↦
            hiso (w := ⟨a₁, ha₁.1⟩) hadj₁.symm
          have hnotiso₂ : ¬ (H.induce U₂).IsIsolated ⟨v, hv₂⟩ := fun hiso ↦
            hiso (w := ⟨a₂, ha₂.1⟩) hadj₂.symm
          let _ : Fintype {B₁ : Set U₁ // (H.induce U₁).IsBlock B₁} := Fintype.ofFinite _
          let _ : Fintype {B₂ : Set U₂ // (H.induce U₂).IsBlock B₂} := Fintype.ofFinite _
          have ih₁ := ih (Nat.card U₁) (hn ▸ hc₁) (H.induce U₁) rfl
          have ih₂ := ih (Nat.card U₂) (hn ▸ hc₂) (H.induce U₂) rfl
          have hsep := graphGenus_eq_add_of_inter_subset_singleton H hcov hinter hno hv₁ hv₂
          have hsum := sum_blocks_eq_add_of_partition
            (fun {B} hB ↦ by
              by_contra hnot; push Not at hnot
              obtain ⟨y, hyB, hy₁⟩ := Set.not_subset.mp hnot.1
              obtain ⟨x, hxB, hx₂⟩ := Set.not_subset.mp hnot.2
              exact not_both_sdiff_of_no_cutVertex hcov hinter hno hv₁ hv₂ hB.connected
                hB.not_isCutVertex
                ⟨⟨x, hxB, (hcov.symm ▸ Set.mem_univ x).resolve_right hx₂, hx₂⟩,
                 ⟨y, hyB, (hcov.symm ▸ Set.mem_univ y).resolve_left hy₁, hy₁⟩⟩)
            (isBlock_image_of_separation hcov hinter hno hv₁ hv₂ hnotiso₁)
            (fun {B₂} hB₂ ↦ ⟨isBlock_image_of_separation hcov' hinter' hno' hv₂ hv₁ hnotiso₂ hB₂,
              fun hsub ↦ by
                have hne_sing : B₂ ≠ ({⟨v, hv₂⟩} : Set U₂) := fun h ↦
                  hnotiso₂ (((H.induce U₂).isBlock_singleton_iff_isIsolated ⟨v, hv₂⟩).mp
                    (h ▸ hB₂))
                obtain ⟨⟨x, hx₂⟩, hxB⟩ := hB₂.nonempty
                by_cases hxv : x = v
                · have hne : ∃ y : U₂, y ∈ B₂ ∧ y.val ≠ v := by
                    by_contra hall; push Not at hall; apply hne_sing; ext y
                    exact ⟨fun hy ↦ Subtype.ext (hall y hy), fun hy ↦ by
                      rw [Set.mem_singleton_iff.mp hy]; subst hxv; exact hxB⟩
                  obtain ⟨⟨y, hy₂⟩, hyB, hyv⟩ := hne
                  exact hyv (hinter ⟨hsub ⟨⟨y, hy₂⟩, hyB, rfl⟩, hy₂⟩)
                · exact hxv (hinter ⟨hsub ⟨⟨x, hx₂⟩, hxB, rfl⟩, hx₂⟩)⟩)
          omega
      · obtain ⟨U₁, U₂, hcov, hdisj, hno, hc₁, hc₂⟩ :=
          exists_disjoint_separation_of_not_preconnected (fun hpre ↦ hconn ⟨hpre⟩)
        have hiso : H ≃g (H.induce U₁) ⊕g (H.induce U₂) :=
          { toFun := fun x ↦ if hx : x ∈ U₁ then Sum.inl ⟨x, hx⟩
              else Sum.inr ⟨x, (hcov.symm ▸ Set.mem_univ x).resolve_left hx⟩
            invFun := Sum.elim Subtype.val Subtype.val
            left_inv := fun x ↦ by by_cases hx : x ∈ U₁ <;> simp [hx]
            right_inv := by
              rintro (⟨x, hx⟩ | ⟨x, hx⟩)
              · simp [hx]
              · simp [Set.disjoint_right.mp hdisj hx]
            map_rel_iff' := fun {x y} ↦ by
              dsimp only [Equiv.coe_fn_mk]
              by_cases hx : x ∈ U₁ <;> by_cases hy : y ∈ U₁ <;> simp only [hx, hy, ↓reduceDIte]
              · exact sum_adj_inl
              · exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h), fun h ↦
                  False.elim (hno x hx y ((hcov.symm ▸ Set.mem_univ y).resolve_left hy) h)⟩
              · exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h.symm), fun h ↦
                  False.elim (hno y hy x ((hcov.symm ▸ Set.mem_univ x).resolve_left hx) h.symm)⟩
              · exact sum_adj_inr }
        have hno₁ : ∀ x ∈ U₁, ∀ y ∈ U₁ᶜ, ¬ H.Adj x y := fun x hx y hy ↦
          hno x hx y ((hcov.symm ▸ Set.mem_univ y).resolve_left hy)
        have hno₂ : ∀ x ∈ U₂, ∀ y ∈ U₂ᶜ, ¬ H.Adj x y := fun x hx y hy hadj ↦
          hno y ((hcov.symm ▸ Set.mem_univ y).resolve_right hy) x hx hadj.symm
        let _ : Fintype {B₁ : Set U₁ // (H.induce U₁).IsBlock B₁} := Fintype.ofFinite _
        let _ : Fintype {B₂ : Set U₂ // (H.induce U₂).IsBlock B₂} := Fintype.ofFinite _
        have ih₁ := ih (Nat.card U₁) (hn ▸ hc₁) (H.induce U₁) rfl
        have ih₂ := ih (Nat.card U₂) (hn ▸ hc₂) (H.induce U₂) rfl
        have hsum_gen : H.graphGenus = (H.induce U₁).graphGenus + (H.induce U₂).graphGenus := by
          rw [hiso.graphGenus_eq, graphGenus_sum]
        have hsum := sum_blocks_eq_add_of_partition
          (fun {B} hB ↦ by
            obtain ⟨b, hb⟩ := hB.nonempty
            rcases hcov.symm ▸ Set.mem_univ b with hb₁ | hb₂
            · exact Or.inl (subset_of_connected_of_no_cross hno₁ hB.connected ⟨b, hb, hb₁⟩)
            · exact Or.inr (subset_of_connected_of_no_cross hno₂ hB.connected ⟨b, hb, hb₂⟩))
          (isBlock_image_of_clopen hno₁)
          (fun {B₂} hB₂ ↦ ⟨isBlock_image_of_clopen hno₂ hB₂, fun hsub ↦ by
            obtain ⟨⟨x, hx₂⟩, hxB⟩ := hB₂.nonempty
            exact Set.disjoint_left.mp hdisj (hsub ⟨⟨x, hx₂⟩, hxB, rfl⟩) hx₂⟩)
        omega

end PowersSeparationsAndBlocks

end SimpleGraph

end
