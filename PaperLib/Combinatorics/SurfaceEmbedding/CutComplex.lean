/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.CutGraph

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Combinatorial Capped Complex and Cut-and-Cap Euler Characteristic

Building on `PaperLib.Combinatorics.SurfaceEmbedding.CutGraph`, this module attaches one new
polygonal disc along each cyclic boundary component `q : K.BComp` of the cut one-skeleton
`K.cutGraph` to form `CycleCut.capComplex : TauCeti.PolygonalComplex`, and proves:

1. **Two-sided edge incidence (`capComplex_sideCount_eq_two`)**: every geometric edge of
   `K.cutGraph` lies on two face sides in `K.capComplex`.
2. **Surface vertex links (`capComplex_hasSurfaceLink`)**: every vertex of `K.cutGraph` (both
   unsplit non-cycle vertices and split boundary vertices) has a closed circle link in
   `K.capComplex`.
3. **Euler characteristic shift (`capComplex_eulerChar`)**:
   `K.capComplex.eulerChar = Φ.eulerChar + Nat.card K.BComp`.

## Main declarations

* `SimpleGraph.SurfaceEmbedding.CycleCut.capComplex`: the capped `TauCeti.PolygonalComplex`.
* `SimpleGraph.SurfaceEmbedding.CycleCut.capComplex_sideCount_eq_two`,
  `SimpleGraph.SurfaceEmbedding.CycleCut.capComplex_hasSurfaceLink`,
  `SimpleGraph.SurfaceEmbedding.CycleCut.capComplex_eulerChar`.
-/

public section

universe u w

namespace SimpleGraph.SurfaceEmbedding

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

namespace CycleCut

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
variable {ι : Type*} [Fintype ι] {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}

section CapComplex

variable (K : CycleCut Φ base cyc)
include K

/-- The polygonal complex obtained by gluing one cap face onto each boundary component of
`K.cutGraph`. -/
@[expose] noncomputable def capComplex : PolygonalComplex.{u, max u w, w} where
  graph := K.cutGraph
  Face := Φ.Face ⊕ K.BComp
  sides := fun f ↦ match f with | .inl f₀ => Φ.sides f₀ | .inr q => K.lenB q
  sides_pos := fun f ↦ match f with | .inl f₀ => Φ.sides_pos f₀ | .inr q => K.lenB_pos q
  side := fun f ↦ match f with
    | .inl f₀ => fun k ↦ K.liftOut ⟨f₀, k⟩
    | .inr q => fun k ↦ .inr ((K.bStep ^ (k : ℕ)) (K.repB q))
  tgt_side := fun f k ↦ by
    rcases f with f₀ | q
    · have hnc : Φ.toSurfaceModel.nextCorner ⟨f₀, k⟩ = ⟨f₀, finRotate (Φ.sides f₀) k⟩ :=
        Φ.toSurfaceModel.nextCorner_def ⟨f₀, k⟩
      exact (K.liftOut_tgt ⟨f₀, k⟩).trans
        (hnc ▸ (K.liftOut_src (Φ.toSurfaceModel.nextCorner ⟨f₀, k⟩)).symm)
    · have hpos : 0 < K.lenB q := K.lenB_pos q
      have hrot : (K.bStep ^ ((finRotate (K.lenB q) k : Fin (K.lenB q)) : ℕ)) (K.repB q) =
          K.bStep ((K.bStep ^ (k : ℕ)) (K.repB q)) := by
        have _ : NeZero (K.lenB q) := ⟨hpos.ne'⟩
        have hval : ((finRotate (K.lenB q) k : Fin (K.lenB q)) : ℕ) = (k.val + 1) % K.lenB q := by
          rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        rw [hval, K.bStep_pow_eq_iterate, K.lenB_def]
        rw [Function.iterate_mod_minimalPeriod_eq, ← K.bStep_pow_eq_iterate, pow_succ',
          Equiv.Perm.mul_apply]
      change K.cutGraph.src (.inr (K.bRev ((K.bStep ^ (k : ℕ)) (K.repB q)))) =
        K.cutGraph.src (.inr ((K.bStep ^ ((finRotate (K.lenB q) k : Fin (K.lenB q)) : ℕ))
          (K.repB q)))
      rw [hrot, bStep_apply, K.cutGraph_src_inr, K.cutGraph_src_inr, K.bSrc_bPartner]

instance : Finite K.capComplex.Face := inferInstanceAs (Finite (Φ.Face ⊕ K.BComp))

/-- Every dart of `K.cutGraph` lies on exactly two face sides in `K.capComplex`. -/
theorem capComplex_sideCount_eq_two (e : K.capComplex.graph.E) :
    K.capComplex.sideCount (K.capComplex.graph.rev e) + K.capComplex.sideCount e = 2 := by
  classical
  let S := Φ.toSurfaceModel
  rw [K.capComplex.sideCount_def, K.capComplex.sideCount_def]
  rcases e with ⟨d, hd⟩ | target
  · have heq_side : ∀ (x : G.Dart) (hx : x.edge ∉ K.ce),
        let ex : K.capComplex.graph.E := Sum.inl ⟨x, hx⟩
        let xS : Φ.toSurfaceModel.graph.E := x
        Nat.card {c : K.capComplex.Corner // K.capComplex.outgoing c = ex} =
          Φ.toSurfaceModel.sideCount xS := by
      intro x hx ex xS
      rw [Φ.toSurfaceModel.sideCount_def]
      refine Nat.card_congr
        { toFun := fun ⟨c, hc⟩ ↦ match c with
            | ⟨.inl f₀, k⟩ => ⟨⟨f₀, k⟩, by
                have hout : K.capComplex.outgoing ⟨.inl f₀, k⟩ = K.liftOut ⟨f₀, k⟩ :=
                  K.capComplex.outgoing_def ⟨.inl f₀, k⟩
                rw [hout] at hc
                by_cases hCE : (S.outgoing ⟨f₀, k⟩).edge ∈ K.ce
                · rw [K.liftOut_of_mem hCE] at hc; exact (Sum.inr_ne_inl hc).elim
                · rw [K.liftOut_of_notMem hCE] at hc
                  exact congrArg Subtype.val (Sum.inl.inj hc)⟩
            | ⟨.inr q, k⟩ => False.elim (by
                rw [K.capComplex.outgoing_def] at hc
                exact Sum.inr_ne_inl hc)
          invFun := fun ⟨⟨f₀, k⟩, h⟩ ↦ ⟨⟨.inl f₀, k⟩, by
            rw [K.capComplex.outgoing_def]
            change K.liftOut ⟨f₀, k⟩ = Sum.inl ⟨x, hx⟩
            have hnot : (S.outgoing ⟨f₀, k⟩).edge ∉ K.ce := h.symm ▸ hx
            rw [K.liftOut_of_notMem hnot]
            exact congrArg Sum.inl (Subtype.ext h)⟩
          left_inv := fun ⟨c, hc⟩ ↦ by
            rcases c with ⟨f₀ | q, k⟩
            · rfl
            · rw [K.capComplex.outgoing_def] at hc
              exact (Sum.inr_ne_inl hc).elim
          right_inv := fun _ ↦ rfl }
    have hd_symm : d.symm.edge ∉ K.ce := by rwa [d.edge_symm]
    let edRev : K.capComplex.graph.E := Sum.inl ⟨d.symm, hd_symm⟩
    let ed : K.capComplex.graph.E := Sum.inl ⟨d, hd⟩
    change Nat.card {c : K.capComplex.Corner // K.capComplex.outgoing c = edRev} +
      Nat.card {c : K.capComplex.Corner // K.capComplex.outgoing c = ed} = 2
    rw [heq_side d.symm hd_symm, heq_side d hd]
    exact isClosed_iff_forall_sideCount_eq_two.mp Φ.toSurfaceModel_isClosed d
  · rcases target with ⟨c₀, b₀⟩
    let eqvSum : {c : K.capComplex.Corner //
          K.capComplex.outgoing c = K.capComplex.graph.rev (Sum.inr (c₀, b₀))} ⊕
        {c : K.capComplex.Corner //
          K.capComplex.outgoing c = (Sum.inr (c₀, b₀) : K.capComplex.graph.E)} ≃
        {c : K.capComplex.Corner //
          K.capComplex.outgoing c = (Sum.inr (K.bRev (c₀, b₀)) : K.capComplex.graph.E) ∨
          K.capComplex.outgoing c = (Sum.inr (c₀, b₀) : K.capComplex.graph.E)} :=
      { toFun := fun s ↦ match s with | .inl ⟨c, hc⟩ => ⟨c, .inl hc⟩ | .inr ⟨c, hc⟩ => ⟨c, .inr hc⟩
        invFun := fun ⟨c, hc⟩ ↦
          if h : K.capComplex.outgoing c = (Sum.inr (c₀, b₀) : K.capComplex.graph.E) then
            .inr ⟨c, h⟩
          else .inl ⟨c, hc.resolve_right h⟩
        left_inv := fun s ↦ by
          rcases s with ⟨c, hc⟩ | ⟨c, hc⟩
          · have hne : K.capComplex.outgoing c ≠ (Sum.inr (c₀, b₀) : K.capComplex.graph.E) :=
              fun h ↦ K.bRev_ne (c₀, b₀) (Sum.inr.inj (hc.symm.trans h))
            dsimp only; rw [dite_eq_right hne]
          · dsimp only; rw [dite_eq_left hc]
        right_inv := fun ⟨c, hc⟩ ↦ by dsimp only; split_ifs <;> rfl }
    rw [← Nat.card_sum, Nat.card_congr eqvSum]
    let eqvSplit : {c : K.capComplex.Corner //
          K.capComplex.outgoing c = (Sum.inr (K.bRev (c₀, b₀)) : K.capComplex.graph.E) ∨
          K.capComplex.outgoing c = (Sum.inr (c₀, b₀) : K.capComplex.graph.E)} ≃
        Unit ⊕ {p : Σ q : K.BComp, Fin (K.lenB q) //
          (K.bStep ^ (p.2 : ℕ)) (K.repB p.1) = K.bRev (c₀, b₀) ∨
          (K.bStep ^ (p.2 : ℕ)) (K.repB p.1) = (c₀, b₀)} :=
      { toFun := fun ⟨c, hc⟩ ↦ match c with
          | ⟨.inl _, _⟩ => .inl ()
          | ⟨.inr q, k⟩ => .inr ⟨⟨q, k⟩, by
              have hout := K.capComplex.outgoing_def ⟨.inr q, k⟩
              rcases hc with h | h
              · exact .inl (Sum.inr.inj (hout.symm.trans h))
              · exact .inr (Sum.inr.inj (hout.symm.trans h))⟩
        invFun := fun s ↦ match s with
          | .inl () => ⟨⟨.inl c₀.val.1, c₀.val.2⟩, by
              have hout : K.capComplex.outgoing ⟨.inl c₀.val.1, c₀.val.2⟩ =
                  (Sum.inr (c₀, false) : K.capComplex.graph.E) :=
                (K.capComplex.outgoing_def ⟨.inl c₀.val.1, c₀.val.2⟩).trans
                    (K.liftOut_of_mem c₀.property)
              cases b₀
              · exact .inr hout
              · exact .inl hout⟩
          | .inr ⟨⟨q, k⟩, hp⟩ => ⟨⟨.inr q, k⟩, by
              have hout := K.capComplex.outgoing_def ⟨.inr q, k⟩
              rcases hp with h | h
              · exact .inl (hout.trans (congrArg Sum.inr h))
              · exact .inr (hout.trans (congrArg Sum.inr h))⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          rcases c with ⟨f₀ | q, k⟩
          · apply Subtype.ext
            have hout : K.capComplex.outgoing ⟨.inl f₀, k⟩ = K.liftOut ⟨f₀, k⟩ :=
              K.capComplex.outgoing_def ⟨.inl f₀, k⟩
            rw [hout] at hc
            by_cases hCE : (S.outgoing ⟨f₀, k⟩).edge ∈ K.ce
            · rw [K.liftOut_of_mem hCE] at hc
              have hc_eq : (⟨f₀, k⟩ : S.Corner) = c₀.val := by
                rcases hc with h | h
                · exact congrArg Subtype.val (congrArg Prod.fst (Sum.inr.inj h))
                · exact congrArg Subtype.val (congrArg Prod.fst (Sum.inr.inj h))
              rcases c₀ with ⟨⟨fc, kc⟩, hfc⟩
              have hf : f₀ = fc := congrArg Sigma.fst hc_eq
              subst hf
              have hk : k = kc := eq_of_heq (Sigma.mk.inj_iff.mp hc_eq).2
              subst hk; rfl
            · rw [K.liftOut_of_notMem hCE] at hc
              rcases hc with h | h <;> exact (Sum.inl_ne_inr h).elim
          · rfl
        right_inv := fun s ↦ by rcases s with ⟨⟩ | ⟨⟨q, k⟩, hp⟩ <;> rfl }
    rw [Nat.card_congr eqvSplit, Nat.card_sum, Nat.card_unique]
    obtain ⟨p₀, hp₀, hp₀_uniq⟩ := K.existsUnique_capSide (c₀, b₀)
    have _ : Unique {p : Σ q : K.BComp, Fin (K.lenB q) //
        (K.bStep ^ (p.2 : ℕ)) (K.repB p.1) = K.bRev (c₀, b₀) ∨
        (K.bStep ^ (p.2 : ℕ)) (K.repB p.1) = (c₀, b₀)} :=
      ⟨⟨⟨p₀, hp₀.symm⟩⟩, fun ⟨p, hp⟩ ↦ Subtype.ext (hp₀_uniq p hp.symm)⟩
    rw [Nat.card_unique]

/-- Every vertex of `K.cutGraph` has a closed circle link in `K.capComplex`. -/
theorem capComplex_hasSurfaceLink (u : K.capComplex.graph.V) : K.capComplex.HasSurfaceLink u := by
  classical
  let S := Φ.toSurfaceModel
  have _ : Finite K.capComplex.Corner := inferInstance
  rw [K.capComplex.hasSurfaceLink_iff]
  refine ⟨inferInstance, ?_, .inl fun e _ ↦ by
    rw [K.capComplex.linkDegree_eq_sideCount_rev_add_sideCount, K.capComplex_sideCount_eq_two e]⟩
  rcases u with ⟨v, hv⟩ | ⟨v, s⟩
  · obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
    have hnotCE_v : ∀ d : G.Dart, d.fst = v → d.edge ∉ K.ce := fun d hd hCE ↦
      hv (hd ▸ K.fst_mem_cv hCE)
    have hcv_notMem : ∀ (f₀ : Φ.Face) (k : Fin (Φ.sides f₀)),
        S.cornerVertex ⟨f₀, k⟩ = v →
        K.capComplex.cornerVertex ⟨.inl f₀, k⟩ = (Sum.inl ⟨v, hv⟩ : K.capComplex.graph.V) := by
      intro f₀ k hc
      have h1 : K.capComplex.cornerVertex ⟨.inl f₀, k⟩ = K.vOfCorner ⟨f₀, k⟩ :=
        (K.capComplex.src_outgoing ⟨.inl f₀, k⟩).symm.trans
          ((congrArg K.cutGraph.src (K.capComplex.outgoing_def ⟨.inl f₀, k⟩)).trans
            (K.liftOut_src ⟨f₀, k⟩))
      rw [h1, K.vOfCorner_of_notMem (hc.symm ▸ hv)]
      exact congrArg Sum.inl (Subtype.ext hc)
    let hom : (S.vertexLink v).Hom (K.capComplex.vertexLink (Sum.inl ⟨v, hv⟩)) :=
      { mapV := fun ⟨d, hd⟩ ↦ ⟨(Sum.inl ⟨d, hnotCE_v d hd⟩ : K.capComplex.graph.E), by
          change (if h : d.fst ∈ K.cv then _ else _) = (Sum.inl ⟨v, hv⟩ : K.cutGraph.V)
          have hdv : d.fst = v := hd
          have hnot : d.fst ∉ K.cv := hdv.symm ▸ hv
          rw [dite_eq_right hnot]
          exact congrArg Sum.inl (Subtype.ext hdv)⟩
        mapE := fun ⟨⟨⟨f₀, k⟩, hc⟩, b⟩ ↦
          (⟨⟨.inl f₀, k⟩, hcv_notMem f₀ k hc⟩, b)
        map_src := fun ⟨⟨⟨f₀, k⟩, hc⟩, b⟩ ↦ by
          apply Subtype.ext
          cases b
          · have h1 := K.capComplex.vertexLink_src_false ⟨⟨.inl f₀, k⟩, hcv_notMem f₀ k hc⟩
            have h2 : ((S.vertexLink v).src (⟨⟨f₀, k⟩, hc⟩, false)).val =
                (S.incoming ⟨f₀, k⟩ : G.Dart).symm := S.vertexLink_src_false ⟨⟨f₀, k⟩, hc⟩
            refine h1.trans ?_
            have hinc : K.capComplex.incoming ⟨.inl f₀, k⟩ = K.liftOut (S.prevCorner ⟨f₀, k⟩) := by
              rw [K.capComplex.incoming_def]
              change K.liftOut ⟨f₀, (finRotate (Φ.sides f₀))⁻¹ k⟩ = _
              rw [S.prevCorner_def]; rfl
            rw [hinc]
            have hnot : (S.outgoing (S.prevCorner ⟨f₀, k⟩)).edge ∉ K.ce := by
              let di : G.Dart := S.incoming ⟨f₀, k⟩
              have hEq : (S.outgoing (S.prevCorner ⟨f₀, k⟩) : G.Dart) = di :=
                (S.incoming_eq_outgoing_prevCorner ⟨f₀, k⟩).symm
              change (S.outgoing (S.prevCorner ⟨f₀, k⟩) : G.Dart).edge ∉ K.ce
              rw [hEq, ← di.edge_symm]
              have hv_eq : di.symm.fst = v := by
                have hsrc_fst :
                    (((S.vertexLink v).src (⟨⟨f₀, k⟩, hc⟩, false)).val : G.Dart).fst = v :=
                  ((S.vertexLink v).src (⟨⟨f₀, k⟩, hc⟩, false)).property
                exact (congrArg (fun z : G.Dart ↦ z.fst) h2).symm.trans hsrc_fst
              exact hnotCE_v _ hv_eq
            rw [K.liftOut_of_notMem hnot]
            apply congrArg Sum.inl; apply Subtype.ext
            exact (congrArg Dart.symm (S.incoming_eq_outgoing_prevCorner ⟨f₀, k⟩)).symm.trans
              h2.symm
          · have h1 := K.capComplex.vertexLink_src_true ⟨⟨.inl f₀, k⟩, hcv_notMem f₀ k hc⟩
            have h2 := S.vertexLink_src_true ⟨⟨f₀, k⟩, hc⟩
            refine h1.trans ?_
            have hout : K.capComplex.outgoing ⟨.inl f₀, k⟩ = K.liftOut ⟨f₀, k⟩ :=
              K.capComplex.outgoing_def ⟨.inl f₀, k⟩
            rw [hout]
            have hnot : (S.outgoing ⟨f₀, k⟩).edge ∉ K.ce :=
              hnotCE_v _ ((S.src_outgoing ⟨f₀, k⟩).trans hc)
            rw [K.liftOut_of_notMem hnot]
            exact congrArg Sum.inl (Subtype.ext h2.symm)
        map_rev := fun _ ↦ rfl }
    refine hom.connected_of_surjective ?_ hconn
    rintro ⟨e, he⟩
    rcases e with ⟨d, hd⟩ | b
    · have hdv : d.fst = v := by
        change (if h : d.fst ∈ K.cv then _ else _) = (Sum.inl ⟨v, hv⟩ : K.cutGraph.V) at he
        by_cases hCV : d.fst ∈ K.cv
        · rw [dite_eq_left hCV] at he; exact (Sum.inr_ne_inl he).elim
        · rw [dite_eq_right hCV] at he; exact congrArg Subtype.val (Sum.inl.inj he)
      exact ⟨⟨d, hdv⟩, Subtype.ext rfl⟩
    · change (Sum.inr (K.bSrc b) : K.cutGraph.V) = Sum.inl ⟨v, hv⟩ at he
      exact (Sum.inr_ne_inl he).elim
  · obtain ⟨d₁, _, _, hd₁_src, _, _⟩ := K.exists_bDart_pair (v, s)
    let uB : K.capComplex.graph.V := Sum.inr (v, s)
    let baseG : (K.capComplex.vertexLink uB).V :=
      ⟨(Sum.inr d₁ : K.capComplex.graph.E), congrArg Sum.inr hd₁_src⟩
    let _ : Quiver (K.capComplex.vertexLink uB).V := (K.capComplex.vertexLink uB).toQuiver
    refine (K.capComplex.vertexLink uB).connected_iff.mpr ⟨⟨baseG⟩,
      (K.capComplex.vertexLink uB).preconnected_of_forall_nonempty_path baseG ?_⟩
    let projG : (K.capComplex.vertexLink uB).V → (S.vertexLink v.val).V := fun ⟨e, he⟩ ↦
      match e with
      | .inl ⟨d, hd⟩ => ⟨d, by
          change (if h : d.fst ∈ K.cv then _ else _) = (Sum.inr (v, s) : K.cutGraph.V) at he
          by_cases hCV : d.fst ∈ K.cv
          · rw [dite_eq_left hCV] at he
            exact congrArg Subtype.val (congrArg Prod.fst (Sum.inr.inj he))
          · rw [dite_eq_right hCV] at he; exact (Sum.inl_ne_inr he).elim⟩
      | .inr bd => ⟨K.bDartVal bd,
          (K.bDartVal_fst bd).trans (congrArg (fun p : K.BVert ↦ p.1.val) (Sum.inr.inj he))⟩
    have hprojG_inj : Function.Injective projG := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
      apply Subtype.ext
      have hval := congrArg Subtype.val hEq
      rcases e₁ with ⟨d₁', hd₁'⟩ | bd₁ <;> rcases e₂ with ⟨d₂', hd₂'⟩ | bd₂
      · exact congrArg Sum.inl (Subtype.ext hval)
      · exact False.elim (hd₁' (by
          have h1 : d₁'.edge = (K.bDartVal bd₂).edge := congrArg Dart.edge hval
          rw [h1]; exact K.bDartVal_edge_mem bd₂))
      · exact False.elim (hd₂' (by
          have h1 : d₂'.edge = (K.bDartVal bd₁).edge := congrArg Dart.edge hval.symm
          rw [h1]; exact K.bDartVal_edge_mem bd₁))
      · exact congrArg Sum.inr
          (K.bDart_eq_of_bDartVal_eq (Sum.inr.inj he₁) (Sum.inr.inj he₂) hval)
    have hcorner_v : ∀ (c : S.Corner) (hc : S.cornerVertex c = v.val),
        K.side v ⟨c, hc⟩ = s → K.capComplex.cornerVertex ⟨.inl c.1, c.2⟩ = uB := by
      intro c hc hcs
      have h1 : K.capComplex.cornerVertex ⟨.inl c.1, c.2⟩ = K.vOfCorner c :=
        (K.capComplex.src_outgoing ⟨.inl c.1, c.2⟩).symm.trans
          ((congrArg K.cutGraph.src (K.capComplex.outgoing_def ⟨.inl c.1, c.2⟩)).trans
            (K.liftOut_src c))
      rw [h1, K.vOfCorner_of_mem hc, hcs]
    have hproj_old : ∀ (c : S.Corner) (hc : S.cornerVertex c = v.val) (hcs : K.side v ⟨c, hc⟩ = s)
        (ep : Bool),
        projG ((K.capComplex.vertexLink uB).src
          (⟨⟨.inl c.1, c.2⟩, hcorner_v c hc hcs⟩, ep)) =
              (S.vertexLink v.val).src (⟨c, hc⟩, ep) := by
      intro c hc hcs ep
      apply Subtype.ext
      cases ep
      · have hsrc := K.capComplex.vertexLink_src_false ⟨⟨.inl c.1, c.2⟩, hcorner_v c hc hcs⟩
        have hS := S.vertexLink_src_false ⟨c, hc⟩
        have hinc : K.capComplex.incoming ⟨.inl c.1, c.2⟩ = K.liftOut (S.prevCorner c) := by
          rw [K.capComplex.incoming_def]
          rcases c with ⟨f₀, k⟩
          change K.liftOut ⟨f₀, (finRotate (Φ.sides f₀))⁻¹ k⟩ = _
          rw [S.prevCorner_def]; rfl
        have hrev : ((K.capComplex.vertexLink uB).src
            (⟨⟨.inl c.1, c.2⟩, hcorner_v c hc hcs⟩, false)).val =
            K.cutGraph.rev (K.liftOut (S.prevCorner c)) := hsrc.trans (congrArg K.cutGraph.rev hinc)
        have hproj_val : ∀ (x : (K.capComplex.vertexLink uB).V),
            x.val = K.cutGraph.rev (K.liftOut (S.prevCorner c)) →
            (projG x).val = (S.incoming c : G.Dart).symm := by
          rintro ⟨e0, he0⟩ h0; dsimp only at h0
          by_cases hCE : (S.outgoing (S.prevCorner c)).edge ∈ K.ce
          · rw [K.liftOut_of_mem hCE] at h0; subst h0
            exact (congrArg Dart.symm (S.incoming_eq_outgoing_prevCorner c)).symm
          · rw [K.liftOut_of_notMem hCE] at h0; subst h0
            exact (congrArg Dart.symm (S.incoming_eq_outgoing_prevCorner c)).symm
        exact (hproj_val _ hrev).trans hS.symm
      · have hsrc := K.capComplex.vertexLink_src_true ⟨⟨.inl c.1, c.2⟩, hcorner_v c hc hcs⟩
        have hS := S.vertexLink_src_true ⟨c, hc⟩
        have hout : ((K.capComplex.vertexLink uB).src
            (⟨⟨.inl c.1, c.2⟩, hcorner_v c hc hcs⟩, true)).val = K.liftOut c :=
          hsrc.trans (K.capComplex.outgoing_def ⟨.inl c.1, c.2⟩)
        have hproj_val : ∀ (x : (K.capComplex.vertexLink uB).V),
            x.val = K.liftOut c → (projG x).val = S.outgoing c := by
          rintro ⟨e0, he0⟩ h0; dsimp only at h0
          by_cases hCE : (S.outgoing c).edge ∈ K.ce
          · rw [K.liftOut_of_mem hCE] at h0; subst h0; rfl
          · rw [K.liftOut_of_notMem hCE] at h0; subst h0; rfl
        exact (hproj_val _ hout).trans hS.symm
    let Rs := (S.vertexLink v.val).restrict {d : (S.vertexLink v.val).E | K.side v d.1 = s}
      fun _ hd ↦ hd
    have hlift_path : ∀ {a₀ b₀ : Rs.V} (p : Rs.Path a₀ b₀)
        (xa xb : (K.capComplex.vertexLink uB).V),
        projG xa = a₀ → projG xb = b₀ →
        Nonempty ((K.capComplex.vertexLink uB).Path xa xb) := by
      intro a₀ b₀ p
      induction p with
      | nil => intro xa xb ha hb; rw [hprojG_inj (ha.trans hb.symm)]; exact ⟨.nil⟩
      | @cons m n q edge ih =>
        intro xa xb ha hb
        rcases edge with ⟨⟨⟨⟨c, hc⟩, ep⟩, hcs⟩, hsrc, htgt⟩
        let eCap : (K.capComplex.vertexLink uB).E :=
          (⟨⟨.inl c.1, c.2⟩, hcorner_v c hc hcs⟩, ep)
        let xm : (K.capComplex.vertexLink uB).V := (K.capComplex.vertexLink uB).src eCap
        have hxm : projG xm = m := (hproj_old c hc hcs ep).trans hsrc
        have hxb : (K.capComplex.vertexLink uB).tgt eCap = xb := by
          have ht : projG ((K.capComplex.vertexLink uB).tgt eCap) = n :=
            (hproj_old c hc hcs (!ep)).trans htgt
          exact hprojG_inj (ht.trans hb.symm)
        obtain ⟨p₁⟩ := ih xa xm ha hxm
        exact ⟨p₁.comp (Quiver.Hom.toPath (⟨eCap, rfl, hxb⟩ : Quiver.Hom xm xb))⟩
    have hgerm_on_arc : ∀ x : (K.capComplex.vertexLink uB).V,
        ∃ (c : {c : S.Corner // S.cornerVertex c = v.val}) (ep : Bool),
          K.side v c = s ∧ projG x = (S.vertexLink v.val).src (c, ep) := by
      rintro ⟨e, he⟩
      rcases e with ⟨d, hd⟩ | bd
      · have hdv : d.fst = v.val := by
          change (if h : d.fst ∈ K.cv then _ else _) = (Sum.inr (v, s) : K.cutGraph.V) at he
          by_cases hCV : d.fst ∈ K.cv
          · rw [dite_eq_left hCV] at he
            exact congrArg Subtype.val (congrArg Prod.fst (Sum.inr.inj he))
          · rw [dite_eq_right hCV] at he; exact (Sum.inl_ne_inr he).elim
        have hs_eq : K.noncycleGermSide v d hdv hd = s := by
          change (if h : d.fst ∈ K.cv then _ else _) = (Sum.inr (v, s) : K.cutGraph.V) at he
          have hCV : d.fst ∈ K.cv := hdv.symm ▸ v.property
          rw [dite_eq_left hCV] at he
          have hveq : (⟨d.fst, hCV⟩ : K.cv) = v := Subtype.ext hdv
          have hcast : ∀ {w₁ w₂ : K.cv} (hw : w₁ = w₂) (h₁ : d.fst = w₁.val) (h₂ : d.fst = w₂.val),
              K.noncycleGermSide w₁ d h₁ hd = K.noncycleGermSide w₂ d h₂ hd := by
            intro w₁ w₂ hw h₁ h₂; subst hw; rfl
          exact (hcast hveq.symm hdv rfl).trans (congrArg Prod.snd (Sum.inr.inj he))
        let d' : S.graph.E := d
        have hdeg := isClosed_iff_forall_linkDegree_eq_two.mp Φ.toSurfaceModel_isClosed d'
        have hpos : 0 < Nat.card {e' : (S.vertexLink (S.graph.src d')).E //
            ((S.vertexLink (S.graph.src d')).src e').val = d'} := by
          rw [← S.linkDegree_def d', hdeg]; omega
        obtain ⟨⟨e₀, he₀⟩⟩ := (Nat.card_pos_iff.mp hpos).1
        have hex_e : ∃ e₁ : (S.vertexLink v.val).E, ((S.vertexLink v.val).src e₁).val = d' := by
          rcases v with ⟨v0, hv0⟩
          change S.graph.src d' = v0 at hdv
          subst hdv; exact ⟨e₀, he₀⟩
        obtain ⟨e₁, he₁⟩ := hex_e
        exact ⟨e₁.1, e₁.2,
          (K.noncycleGermSide_spec v d hdv hd e₁ (Subtype.ext he₁)).trans hs_eq,
          Subtype.ext he₁.symm⟩
      · let e₁ := K.bDartToLink bd (Sum.inr.inj he)
        exact ⟨e₁.1, e₁.2, K.bDartToLink_side bd (Sum.inr.inj he),
          Subtype.ext (K.bDartToLink_src bd (Sum.inr.inj he)).symm⟩
    obtain ⟨⟨eA, heA_src, heA_side⟩, _⟩ := Nat.card_eq_one_iff_exists.mp (K.card_germA_side v s)
    let gA : (K.capComplex.vertexLink uB).V :=
      (K.capComplex.vertexLink uB).src
        (⟨⟨.inl eA.1.val.1, eA.1.val.2⟩, hcorner_v eA.1.val eA.1.property heA_side⟩, eA.2)
    have hgA_proj : projG gA = K.germA v :=
      (hproj_old eA.1.val eA.1.property heA_side eA.2).trans heA_src
    have hfrom_gA : ∀ x : (K.capComplex.vertexLink uB).V,
        Nonempty ((K.capComplex.vertexLink uB).Path gA x) := fun x ↦ by
      obtain ⟨c, ep, hcs, hpx⟩ := hgerm_on_arc x
      obtain ⟨p⟩ := K.arc_connected v s c hcs ep
      exact hlift_path p gA x hgA_proj hpx
    intro x
    obtain ⟨p1⟩ := hfrom_gA baseG
    obtain ⟨p2⟩ := hfrom_gA x
    exact ⟨p1.reverse.comp p2⟩

/-- Cutting along pairwise vertex-disjoint simple cycles and capping each boundary circle increases
the Euler characteristic by `Nat.card K.BComp`. -/
theorem capComplex_eulerChar :
    K.capComplex.eulerChar = Φ.eulerChar + (Nat.card K.BComp : ℤ) := by
  classical
  have _ : Finite V := Φ.finite_vertex
  have _ : Finite G.Dart := Φ.finite_dart
  have _ : Finite K.cv := inferInstance
  have _ : Finite K.ce := inferInstance
  have _ : Finite K.CutCorner := inferInstance
  have _ : Fintype K.ce := Fintype.ofFinite K.ce
  have hcyc_uniq : ∀ v : K.cv, ∃! i : ι, v.val ∈ (cyc i).support := by
    rintro ⟨v, hv⟩
    obtain ⟨i, _, hvi⟩ := mem_cycleFamilyVertices_iff.mp hv
    exact ⟨i, hvi, fun j hvj ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (K.pairwise_disjoint hne) hvj hvi⟩
  have hcard_Vcut : Nat.card K.cutGraph.V = Nat.card V + Nat.card K.cv := by
    have hV_split : V ≃ {v : V // v ∉ K.cv} ⊕ K.cv :=
      { toFun := fun v ↦ if h : v ∈ K.cv then .inr ⟨v, h⟩ else .inl ⟨v, h⟩
        invFun := fun s ↦ match s with | .inl x => x.val | .inr x => x.val
        left_inv := fun v ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with ⟨v, hv⟩ | ⟨v, hv⟩
          · dsimp only; rw [dite_eq_right hv]
          · dsimp only; rw [dite_eq_left hv] }
    change Nat.card ({v : V // v ∉ K.cv} ⊕ (K.cv × Bool)) = _
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_congr hV_split, Nat.card_sum]
    omega
  have hcard_Ecut :
      Nat.card K.cutGraph.GeomEdge = Nat.card G.toSerreGraph.GeomEdge + Nat.card K.ce := by
    have h2cut := K.cutGraph.natCard_dart_eq_two_mul_geomEdge
    have h2G := G.toSerreGraph.natCard_dart_eq_two_mul_geomEdge
    have hD_split : G.Dart ≃ {d : G.Dart // d.edge ∉ K.ce} ⊕ {d : G.Dart // d.edge ∈ K.ce} :=
      { toFun := fun d ↦ if h : d.edge ∈ K.ce then .inr ⟨d, h⟩ else .inl ⟨d, h⟩
        invFun := fun s ↦ match s with | .inl x => x.val | .inr x => x.val
        left_inv := fun d ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with ⟨d, hd⟩ | ⟨d, hd⟩
          · dsimp only; rw [dite_eq_right hd]
          · dsimp only; rw [dite_eq_left hd] }
    have hcard_CE_dart : Nat.card {d : G.Dart // d.edge ∈ K.ce} = 2 * Nat.card K.ce := by
      let ΓCE := G.toSerreGraph.restrict {d : G.Dart | d.edge ∈ K.ce} fun d hd ↦ by
        change d.symm.edge ∈ K.ce; rwa [d.edge_symm]
      have h1 := ΓCE.natCard_dart_eq_two_mul_geomEdge
      let eqvCE : ΓCE.GeomEdge ≃ K.ce :=
        { toFun := SerreGraph.GeomEdge.lift ΓCE (fun d ↦ ⟨d.val.edge, d.property⟩)
            (fun d ↦ Subtype.ext d.val.edge_symm)
          invFun := fun ⟨e, he⟩ ↦
            have hout : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
            let d : G.Dart := ⟨Quot.out e,
              G.mem_edgeSet.mp (hout.symm ▸ cycleFamilyEdges_subset_edgeSet base cyc Set.univ he)⟩
            have hdCE : d.edge ∈ K.ce := by
              change s((Quot.out e).1, (Quot.out e).2) ∈ K.ce; rwa [hout]
            ΓCE.toGeomEdge ⟨d, hdCE⟩
          left_inv := fun x ↦ by
            obtain ⟨⟨d, hd⟩, rfl⟩ := ΓCE.toGeomEdge_surjective x
            rw [SerreGraph.GeomEdge.lift_toGeomEdge, ΓCE.toGeomEdge_eq_toGeomEdge_iff]
            have hp : s((Quot.out d.edge).1, (Quot.out d.edge).2) = s(d.fst, d.snd) :=
              Quot.out_eq d.edge
            rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact Subtype.ext (Dart.ext _ _ (Prod.ext h1.symm h2.symm))
            · right; exact Subtype.ext (Dart.ext _ _ (Prod.ext h2.symm h1.symm))
          right_inv := fun ⟨e, he⟩ ↦ by
            dsimp only; rw [SerreGraph.GeomEdge.lift_toGeomEdge]
            exact Subtype.ext (Quot.out_eq e) }
      rw [← Nat.card_congr eqvCE]; exact h1
    have hcard_CutCorner : Nat.card K.CutCorner = 2 * Nat.card K.ce := by
      have hfib : Nat.card K.CutCorner = ∑ e : K.ce,
          Nat.card {c : Φ.toSurfaceModel.Corner // (Φ.toSurfaceModel.outgoing c).edge = e.val} := by
        let proj : K.CutCorner → K.ce :=
            fun c ↦ ⟨(Φ.toSurfaceModel.outgoing c.val).edge, c.property⟩
        rw [← Nat.card_congr (Equiv.sigmaFiberEquiv proj), Nat.card_sigma]
        refine Finset.sum_congr rfl fun e _ ↦ Nat.card_congr
          { toFun := fun ⟨⟨c, _⟩, hc⟩ ↦ ⟨c, congrArg Subtype.val hc⟩
            invFun := fun ⟨c, hc⟩ ↦ ⟨⟨c, hc.symm ▸ e.property⟩, Subtype.ext hc⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hfib]
      have h2 : ∀ e : K.ce,
          Nat.card {c : Φ.toSurfaceModel.Corner // (Φ.toSurfaceModel.outgoing c).edge = e.val} =
              2 :=
        fun e ↦ Φ.natCard_corners_edge_eq_two
          (cycleFamilyEdges_subset_edgeSet base cyc Set.univ e.property)
      rw [Finset.sum_congr rfl fun e _ ↦ h2 e, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
    have hEcut_card : Nat.card K.cutGraph.E =
        Nat.card {d : G.Dart // d.edge ∉ K.ce} + 2 * Nat.card K.CutCorner := by
      change Nat.card ({d : G.Dart // d.edge ∉ K.ce} ⊕ (K.CutCorner × Bool)) = _
      rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
        mul_comm]
    have hG_card : Nat.card G.toSerreGraph.E =
        Nat.card {d : G.Dart // d.edge ∉ K.ce} + Nat.card {d : G.Dart // d.edge ∈ K.ce} := by
      change Nat.card G.Dart = _
      rw [Nat.card_congr hD_split, Nat.card_sum]
    omega
  have hcard_CV_eq_CE : Nat.card K.cv = Nat.card K.ce := by
    have hCV_sum : Nat.card K.cv = ∑ i : ι, (cyc i).length := by
      have hv_drop : ∀ (i : ι) {v : V}, v ∈ (cyc i).support → v ∈ (cyc i).support.dropLast := by
        intro i v hvi
        have hlen3 := (K.isCycle i).three_le_length
        have hsupp_len := Walk.length_support (cyc i)
        have hdrop_len : (cyc i).support.dropLast.length = (cyc i).length := by
          rw [List.length_dropLast, hsupp_len]; omega
        have hsupp : (cyc i).support = (cyc i).support.dropLast ++ [base i] := by
          have hne : (cyc i).support ≠ [] := Walk.support_ne_nil (cyc i)
          have hlast : (cyc i).support.getLast hne = base i := Walk.getLast_support (cyc i)
          conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
        rw [hsupp, List.mem_append, List.mem_singleton] at hvi
        rcases hvi with h | rfl
        · exact h
        · exact List.mem_iff_getElem.mpr ⟨0, by omega, by
            rw [List.getElem_dropLast, ← Walk.getVert_eq_support_getElem (cyc i) (by omega),
              Walk.getVert_zero]⟩
      have hbij : K.cv ≃ Σ i : ι, Fin (cyc i).length :=
        { toFun := fun v ↦
            let i := (hcyc_uniq v).choose
            have hdrop := hv_drop i (hcyc_uniq v).choose_spec.1
            have hdl : (cyc i).support.dropLast.length = (cyc i).length := by
              rw [List.length_dropLast, Walk.length_support]; omega
            ⟨i, ⟨(List.mem_iff_getElem.mp hdrop).choose,
              hdl ▸ (List.mem_iff_getElem.mp hdrop).choose_spec.choose⟩⟩
          invFun := fun ⟨i, k⟩ ↦
            ⟨(cyc i).getVert k.val,
              mem_cycleFamilyVertices_iff.mpr ⟨i, trivial, Walk.getVert_mem_support (cyc i) k.val⟩⟩
          left_inv := fun v ↦ by
            apply Subtype.ext; dsimp only
            set i := (hcyc_uniq v).choose
            have hdrop := hv_drop i (hcyc_uniq v).choose_spec.1
            have hdl : (cyc i).support.dropLast.length = (cyc i).length := by
              rw [List.length_dropLast, Walk.length_support]; omega
            have hlt : (List.mem_iff_getElem.mp hdrop).choose < (cyc i).support.dropLast.length :=
              (List.mem_iff_getElem.mp hdrop).choose_spec.choose
            have hk_eq := (List.mem_iff_getElem.mp hdrop).choose_spec.choose_spec
            rw [List.getElem_dropLast] at hk_eq
            rw [Walk.getVert_eq_support_getElem (cyc i) (by omega)]
            exact hk_eq
          right_inv := fun ⟨i, k⟩ ↦ by
            dsimp only
            set v : K.cv := ⟨(cyc i).getVert k.val,
              mem_cycleFamilyVertices_iff.mpr ⟨i, trivial, Walk.getVert_mem_support (cyc i) k.val⟩⟩
            have hi_eq : (hcyc_uniq v).choose = i :=
              ((hcyc_uniq v).choose_spec.2 i (Walk.getVert_mem_support (cyc i) k.val)).symm
            have hnodup := (K.isCycle i).nodup_dropLast_support
            have hdl : (cyc i).support.dropLast.length = (cyc i).length := by
              rw [List.length_dropLast, Walk.length_support]; omega
            have hget_k : (cyc i).support.dropLast[k.val]'(by omega) = v.val := by
              rw [List.getElem_dropLast, ← Walk.getVert_eq_support_getElem (cyc i) (by omega)]
            have hsig : ∀ (j : ι) (hj : j = i) (m : ℕ)
                (hm : m < (cyc j).support.dropLast.length) (hm' : m < (cyc j).length)
                (hval : (cyc j).support.dropLast[m]'hm = v.val),
                (⟨j, ⟨m, hm'⟩⟩ : Σ a : ι, Fin (cyc a).length) = ⟨i, k⟩ := by
              intro j hj m hm hm' hval; subst hj
              have hmk : m = k.val :=
                (List.Nodup.getElem_inj_iff hnodup).mp (hval.trans hget_k.symm)
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hmk))
            let hdrop := hv_drop (hcyc_uniq v).choose (hcyc_uniq v).choose_spec.1
            exact hsig (hcyc_uniq v).choose hi_eq (List.mem_iff_getElem.mp hdrop).choose
              (List.mem_iff_getElem.mp hdrop).choose_spec.choose _
              (List.mem_iff_getElem.mp hdrop).choose_spec.choose_spec }
      rw [Nat.card_congr hbij, Nat.card_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.card_fin _
    have hCE_sum : Nat.card K.ce = ∑ i : ι, (cyc i).length := by
      have huniq_e : ∀ e : K.ce, ∃! i : ι, e.val ∈ (cyc i).edges := by
        rintro ⟨e, he⟩
        obtain ⟨i, _, hi⟩ := mem_cycleFamilyEdges_iff.mp he
        refine ⟨i, hi, fun j hj ↦ ?_⟩
        by_contra hne
        obtain ⟨u, w, rfl⟩ : ∃ u w, e = s(u, w) := by
          induction e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
        exact Set.disjoint_left.mp (K.pairwise_disjoint hne)
          ((cyc j).mem_support_of_mem_edges hj (Sym2.mem_mk_left u w))
          ((cyc i).mem_support_of_mem_edges hi (Sym2.mem_mk_left u w))
      have hbij : K.ce ≃ Σ i : ι, Fin (cyc i).length :=
        { toFun := fun e ↦
            let i := (huniq_e e).choose
            have hei : e.val ∈ (cyc i).edges := (huniq_e e).choose_spec.1
            ⟨i, ⟨(List.mem_iff_getElem.mp hei).choose, by
              rw [← Walk.length_edges]; exact (List.mem_iff_getElem.mp hei).choose_spec.choose⟩⟩
          invFun := fun ⟨i, k⟩ ↦
            ⟨(cyc i).edges[k.val]'(by rw [Walk.length_edges]; exact k.isLt),
              mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, List.getElem_mem _⟩⟩
          left_inv := fun e ↦ by
            apply Subtype.ext; dsimp only
            exact (List.mem_iff_getElem.mp (huniq_e e).choose_spec.1).choose_spec.choose_spec
          right_inv := fun ⟨i, k⟩ ↦ by
            dsimp only
            set e : K.ce := ⟨(cyc i).edges[k.val]'(by rw [Walk.length_edges]; exact k.isLt),
              mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, List.getElem_mem _⟩⟩
            have hi_eq : (huniq_e e).choose = i :=
              ((huniq_e e).choose_spec.2 i (List.getElem_mem _)).symm
            have hnodup := (K.isCycle i).edges_nodup
            have hsig : ∀ (j : ι) (hj : j = i) (m : ℕ)
                (hm : m < (cyc j).edges.length) (hm' : m < (cyc j).length)
                (hval : (cyc j).edges[m]'hm = e.val),
                (⟨j, ⟨m, hm'⟩⟩ : Σ a : ι, Fin (cyc a).length) = ⟨i, k⟩ := by
              intro j hj m hm hm' hval; subst hj
              have hmk : m = k.val := (List.Nodup.getElem_inj_iff hnodup).mp hval
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hmk))
            let hei := (huniq_e e).choose_spec.1
            exact hsig (huniq_e e).choose hi_eq (List.mem_iff_getElem.mp hei).choose
              (List.mem_iff_getElem.mp hei).choose_spec.choose _
              (List.mem_iff_getElem.mp hei).choose_spec.choose_spec }
      rw [Nat.card_congr hbij, Nat.card_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.card_fin _
    exact hCV_sum.trans hCE_sum.symm
  rw [K.capComplex.eulerChar_def, Φ.eulerChar_def, Φ.toSurfaceModel.eulerChar_def]
  have hF_cap : Nat.card K.capComplex.Face = Nat.card Φ.Face + Nat.card K.BComp := Nat.card_sum
  change (Nat.card K.cutGraph.V : ℤ) - Nat.card K.cutGraph.GeomEdge + Nat.card K.capComplex.Face =
    (Nat.card V : ℤ) - Nat.card G.toSerreGraph.GeomEdge + Nat.card Φ.Face + Nat.card K.BComp
  rw [hcard_Vcut, hcard_Ecut, hF_cap, hcard_CV_eq_CE]
  push_cast; ring

/-! ### Cycle Assignment and General Boundary-Component Lower Bound -/

private theorem existsUnique_cycle_of_bDart (d : K.BDart) :
    ∃! i : ι, (Φ.toSurfaceModel.outgoing d.1.val).edge ∈ (cyc i).edges := by
  obtain ⟨i, _, hi⟩ := mem_cycleFamilyEdges_iff.mp d.1.property
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (K.pairwise_disjoint hne)
    (Walk.fst_mem_support_of_mem_edges (cyc j) hj)
    (Walk.fst_mem_support_of_mem_edges (cyc i) hi)

/-- The unique cycle index `i : ι` to which a boundary dart belongs. -/
noncomputable def cycOfB (d : K.BDart) : ι := (K.existsUnique_cycle_of_bDart d).choose

theorem cycOfB_mem (d : K.BDart) :
    (Φ.toSurfaceModel.outgoing d.1.val).edge ∈ (cyc (K.cycOfB d)).edges :=
  (K.existsUnique_cycle_of_bDart d).choose_spec.1

theorem cycOfB_eq_of_mem {d : K.BDart} {i : ι}
    (h : (Φ.toSurfaceModel.outgoing d.1.val).edge ∈ (cyc i).edges) : K.cycOfB d = i :=
  ((K.existsUnique_cycle_of_bDart d).choose_spec.2 i h).symm

theorem cycOfB_bRev (d : K.BDart) : K.cycOfB (K.bRev d) = K.cycOfB d :=
  K.cycOfB_eq_of_mem (K.cycOfB_mem d)

theorem cycOfB_bDartVal_mem (d : K.BDart) : (K.bDartVal d).edge ∈ (cyc (K.cycOfB d)).edges := by
  rcases d with ⟨c, false | true⟩
  · exact K.cycOfB_mem (c, false)
  · let dout : G.Dart := Φ.toSurfaceModel.outgoing c.val
    change dout.symm.edge ∈ (cyc (K.cycOfB (c, true))).edges
    rw [dout.edge_symm]
    exact K.cycOfB_mem (c, true)

theorem cycOfB_bPartner (d : K.BDart) : K.cycOfB (K.bPartner d) = K.cycOfB d := by
  have hsame_v : (K.bSrc (K.bPartner d)).1.val = (K.bSrc d).1.val :=
    congrArg (fun p : K.BVert ↦ p.1.val) (K.bSrc_bPartner d)
  have hsrc_in : ∀ x : K.BDart, (K.bSrc x).1.val ∈ (cyc (K.cycOfB x)).support := fun x ↦
    K.bDartVal_fst x ▸ Walk.fst_mem_support_of_mem_edges _ (K.cycOfB_bDartVal_mem x)
  by_contra hne
  exact Set.disjoint_left.mp (K.pairwise_disjoint hne)
    (hsrc_in (K.bPartner d)) (hsame_v ▸ hsrc_in d)

theorem cycOfB_bStep (d : K.BDart) : K.cycOfB (K.bStep d) = K.cycOfB d :=
  (K.cycOfB_bPartner (K.bRev d)).trans (K.cycOfB_bRev d)

theorem cycOfB_bStep_zpow (k : ℤ) (d : K.BDart) : K.cycOfB ((K.bStep ^ k) d) = K.cycOfB d := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply,
      K.cycOfB_bStep, ih]
  | pred m ih =>
    rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by omega, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
    have hinv : K.cycOfB (K.bStep⁻¹ ((K.bStep ^ (-(m : ℤ))) d)) =
        K.cycOfB ((K.bStep ^ (-(m : ℤ))) d) := by
      rw [← K.cycOfB_bStep (K.bStep⁻¹ _)]
      have h1 : K.bStep (K.bStep⁻¹ ((K.bStep ^ (-(m : ℤ))) d)) = (K.bStep ^ (-(m : ℤ))) d := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [h1]
    exact hinv.trans ih

/-- Every cut cycle contributes at least one boundary component:
`Fintype.card ι ≤ Nat.card K.BComp`. -/
theorem card_le_natCard_BComp : Fintype.card ι ≤ Nat.card K.BComp := by
  let compCycle : K.BComp → ι := Quotient.lift K.cycOfB (by
    intro d₁ d₂ hrel
    rcases (hrel : K.bCompSetoid.r d₁ d₂) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← hk, K.cycOfB_bStep_zpow]
    · rw [← hk, K.cycOfB_bStep_zpow, K.cycOfB_bRev])
  have hsurj : Function.Surjective compCycle := by
    intro i
    have hlen : 0 < (cyc i).edges.length := by
      rw [Walk.length_edges]; have := (K.isCycle i).three_le_length; omega
    let e := (cyc i).edges[0]'hlen
    have he_mem : e ∈ (cyc i).edges := List.getElem_mem hlen
    have heG : e ∈ G.edgeSet := Walk.edges_subset_edgeSet (cyc i) he_mem
    have hpos :
        0 < Nat.card {c : Φ.toSurfaceModel.Corner // (Φ.toSurfaceModel.outgoing c).edge = e} := by
      rw [Φ.natCard_corners_edge_eq_two heG]; omega
    obtain ⟨⟨c, hc⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    let d : K.BDart := (⟨c, mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, hc.symm ▸ he_mem⟩⟩, false)
    exact ⟨Quotient.mk K.bCompSetoid d, K.cycOfB_eq_of_mem (hc.symm ▸ he_mem)⟩
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective compCycle hsurj

end CapComplex

end CycleCut

end SimpleGraph.SurfaceEmbedding
