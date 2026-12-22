module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarComm

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure

/-!
# Dimension-Guarded Ball Boundaries and Generalized Collar Stellar Equivalence

Dimension-guarded boundaries `ballBoundary D m` on `PreAbstractSimplicialComplex κ` and the
generalized collar stellar equivalence `genCollar_stellarEquivalent`, proved by outer strong
induction on the ball dimension `m` and inner induction along intrinsic stellar equivalence to a
standard simplex inside an infinite ambient vertex type `κ`.

## Main declarations

- `PreAbstractSimplicialComplex.ballBoundary`,
  `PreAbstractSimplicialComplex.ballBoundary_zero`,
  `PreAbstractSimplicialComplex.ballBoundary_of_ne_zero`,
  `PreAbstractSimplicialComplex.ballBoundary_le`,
  `PreAbstractSimplicialComplex.ballBoundary_simplex`,
  `PreAbstractSimplicialComplex.ballBoundary_stellarSubdivision`:
  dimension-guarded boundary of an $m$-ball (`⊥` at $m = 0$, `D.pseudomanifoldBoundary m` at
  $1 \le m$) and its commutation with standard simplices and stellar subdivisions.
- `PreAbstractSimplicialComplex.genCollar_stellarEquivalent`,
  `PreAbstractSimplicialComplex.genCollar_point_witness`:
  the generalized collar stellar equivalence over combinatorial $m$-balls in an infinite vertex
  supply, together with a concrete witness on `ℕ`.
-/

@[expose] public section

open Finset
open PaperLib.PreAbstractSimplicialComplex
  (link_pseudomanifoldBoundary_eq map_pseudomanifoldBoundary
    pseudomanifoldBoundary_stellarSubdivision)
open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold
  (mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link)

namespace PreAbstractSimplicialComplex

/-! ### 1. Dimension-guarded ball boundaries -/

section BallBoundary

/-- Dimension-guarded boundary of an `m`-ball: `⊥` when `m = 0` (modeling the empty `(-1)`-sphere)
and `D.pseudomanifoldBoundary m` when `1 ≤ m`. -/
def ballBoundary {κ : Type*} (D : PreAbstractSimplicialComplex κ) (m : ℕ) :
    PreAbstractSimplicialComplex κ :=
  if m = 0 then ⊥ else D.pseudomanifoldBoundary m

/-- Definitional equation for `PreAbstractSimplicialComplex.ballBoundary`. -/
theorem ballBoundary_def {κ : Type*} (D : PreAbstractSimplicialComplex κ) (m : ℕ) :
    ballBoundary D m = if m = 0 then ⊥ else D.pseudomanifoldBoundary m := by
  rfl

/-- At dimension `0`, `ballBoundary` is `⊥`. -/
@[simp]
theorem ballBoundary_zero {κ : Type*} (D : PreAbstractSimplicialComplex κ) :
    ballBoundary D 0 = ⊥ := by
  rfl

/-- In positive dimension `m ≠ 0`, `ballBoundary D m` is `D.pseudomanifoldBoundary m`. -/
theorem ballBoundary_of_ne_zero {κ : Type*} (D : PreAbstractSimplicialComplex κ) {m : ℕ}
    (hm : m ≠ 0) : ballBoundary D m = D.pseudomanifoldBoundary m := by
  rw [ballBoundary_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hm

/-- `ballBoundary D m` is always a subcomplex of `D`. -/
theorem ballBoundary_le {κ : Type*} (D : PreAbstractSimplicialComplex κ) (m : ℕ) :
    ballBoundary D m ≤ D := by
  by_cases hm : m = 0
  · simp [ballBoundary_def, hm]
  · rw [ballBoundary_of_ne_zero D hm]
    exact pseudomanifoldBoundary_le D m

/-- For `V.card = m + 1`, `ballBoundary (simplex V) m` equals `simplexBoundary V` for all `m : ℕ`
(including `m = 0`). -/
theorem ballBoundary_simplex {κ : Type*} {V : Finset κ} {m : ℕ} (hV : V.card = m + 1) :
    ballBoundary (simplex V) m = simplexBoundary V := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨v, rfl⟩ := card_eq_one.mp hV
    rw [ballBoundary_zero, simplexBoundary_singleton]
  · rw [ballBoundary_of_ne_zero _ (by omega), pseudomanifoldBoundary_simplex hm hV]

/-- For any pure `m`-complex `D` (`m : ℕ`) and fresh vertex `z`, `ballBoundary` commutes with
stellar subdivision. -/
theorem ballBoundary_stellarSubdivision {κ : Type*} [DecidableEq κ]
    {D : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ} {m : ℕ}
    (hpure : D.IsPure m) (hz : ({z} : Finset κ) ∉ D) :
    ballBoundary (stellarSubdivision D τ z) m = stellarSubdivision (ballBoundary D m) τ z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ballBoundary_zero, ballBoundary_zero]
    refine SetLike.ext fun ω ↦ ⟨False.elim, fun hω ↦ ?_⟩
    exact (mem_stellarSubdivision_iff.mp hω).elim (fun h ↦ h.2.1) (fun h ↦ h.2.2)
  · rw [ballBoundary_of_ne_zero _ (by omega), ballBoundary_of_ne_zero _ (by omega)]
    exact PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision
      hm hpure hz

end BallBoundary

/-! ### 2. Generalized collar stellar equivalence -/

section GeneralizedCollar

private lemma inf_eq_bot_symm {κ : Type*} {X Y : PreAbstractSimplicialComplex κ}
    (h : X ⊓ Y = ⊥) : Y ⊓ X = ⊥ :=
  (inf_comm Y X).trans h

private lemma inf_eq_bot_mono {κ : Type*} {X₁ X₂ Y₁ Y₂ : PreAbstractSimplicialComplex κ}
    (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) (h : X₂ ⊓ Y₂ = ⊥) : X₁ ⊓ Y₁ = ⊥ :=
  eq_bot_iff.mpr ((inf_le_inf hX hY).trans h.le)

private lemma sup_inf_eq_bot_iff {κ : Type*}
    {X₁ X₂ Y : PreAbstractSimplicialComplex κ} :
    (X₁ ⊔ X₂) ⊓ Y = ⊥ ↔ X₁ ⊓ Y = ⊥ ∧ X₂ ⊓ Y = ⊥ := by
  simp only [inf_eq_bot_iff_forall_singleton, mem_sup]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨h1, h2⟩ x hx ↦ hx.elim (h1 x) (h2 x)⟩

private lemma finite_faces_sup {κ : Type*} {X Y : PreAbstractSimplicialComplex κ}
    (hX : X.faces.Finite) (hY : Y.faces.Finite) : (X ⊔ Y).faces.Finite :=
  (hX.union hY).subset fun _ h ↦ mem_sup.mp h

private lemma finite_faces_point {κ : Type*} (v : κ) : (point v).faces.Finite := by
  rw [← simplex_singleton]
  exact finite_faces_simplex {v}

private lemma map_sup_collar {α β : Type*} [DecidableEq β]
    (K L : PreAbstractSimplicialComplex α) (f : α → β) :
    (K ⊔ L).map f = K.map f ⊔ L.map f := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_sup, mem_map_iff]
  exact ⟨fun ⟨σ, hσ, hEq⟩ ↦ hσ.elim (fun h ↦ Or.inl ⟨σ, h, hEq⟩) (fun h ↦ Or.inr ⟨σ, h, hEq⟩),
    fun h ↦ h.elim (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inl h, hEq⟩) (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inr h, hEq⟩)⟩

private lemma stellarSubdivision_cone_disjJoin {κ : Type*} [DecidableEq κ]
    {K A B D : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ}
    (hτ : τ ∈ D) (hBD : B ≤ D) (hKD : K ⊓ D = ⊥) (hAD : A ⊓ D = ⊥) (hKA : K ⊓ A = ⊥)
    (hzK : ({z} : Finset κ) ∉ K) (hzA : ({z} : Finset κ) ∉ A) :
    stellarSubdivision (disjJoin K (disjJoin A B)) τ z =
      disjJoin K (disjJoin A (stellarSubdivision B τ z)) := by
  have hτne : τ.Nonempty := (D.isRelLowerSet_faces hτ).1
  have hτ_le_D : simplex τ ≤ D := simplex_le_iff.mpr fun _ ↦ hτ
  have hτK : simplex τ ⊓ K = ⊥ := inf_eq_bot_mono hτ_le_D le_rfl (inf_eq_bot_symm hKD)
  have hτA : simplex τ ⊓ A = ⊥ := inf_eq_bot_mono hτ_le_D le_rfl (inf_eq_bot_symm hAD)
  have hAB : A ⊓ B = ⊥ := inf_eq_bot_mono le_rfl hBD hAD
  have hKAB : K ⊓ disjJoin A B = ⊥ :=
    inf_eq_bot_symm (disjJoin_inf_eq_bot_iff.mpr
      ⟨inf_eq_bot_symm hKA, inf_eq_bot_symm (inf_eq_bot_mono le_rfl hBD hKD)⟩)
  rw [stellarSubdivision_disjJoin_right hKAB hτne hτK hzK,
    stellarSubdivision_disjJoin_right hAB hτne hτA hzA]

private lemma stellarSubdivision_cone_point {κ : Type*} [DecidableEq κ]
    {K B D : PreAbstractSimplicialComplex κ} {τ : Finset κ} {v z : κ}
    (hτ : τ ∈ D) (hBD : B ≤ D) (hKD : K ⊓ D = ⊥)
    (hvK : ({v} : Finset κ) ∉ K) (hvD : ({v} : Finset κ) ∉ D)
    (hzK : ({z} : Finset κ) ∉ K) (hzv : z ≠ v) :
    stellarSubdivision (disjJoin K (disjJoin (point v) B)) τ z =
      disjJoin K (disjJoin (point v) (stellarSubdivision B τ z)) :=
  stellarSubdivision_cone_disjJoin hτ hBD hKD (point_inf_eq_bot_iff.mpr hvD)
    (inf_eq_bot_symm (point_inf_eq_bot_iff.mpr hvK)) hzK
    (fun h ↦ hzv (singleton_inj.mp (mem_point.mp h)))

private lemma stellarSubdivision_simplex_triple {κ : Type*} [DecidableEq κ]
    {z q w w₂ q₂ : κ} (hzq : z ≠ q) (hzw : z ≠ w) (hqw : q ≠ w)
    (hw₂ : w₂ ∉ ({z, q, w} : Finset κ)) (hq₂ : q₂ ∉ ({z, q, w, w₂} : Finset κ)) :
    stellarSubdivision (stellarSubdivision (simplex {z, q, w}) {z, w} w₂) {z, q} q₂ =
      disjJoin (point z ⊔ point q) (simplex {q₂, w₂}) ⊔
        disjJoin (simplex {q, w}) (point w₂) := by
  have hqz : q ≠ z := hzq.symm
  have hw₂_zw : w₂ ∉ ({z, w} : Finset κ) := fun h ↦ hw₂ (by simp_all)
  have hw₂_q : w₂ ≠ q := fun e ↦ hw₂ (by simp [e])
  have hw₂_z : w₂ ≠ z := fun e ↦ hw₂ (by simp [e])
  have hq₂_zq : q₂ ∉ ({z, q} : Finset κ) := fun h ↦ hq₂ (by simp_all)
  have hq₂_w₂ : q₂ ≠ w₂ := fun e ↦ hq₂ (by simp [e])
  have htri : simplex ({z, q, w} : Finset κ) = disjJoin (point q) (simplex {z, w}) := by
    rw [disjJoin_point_simplex]
    congr 1
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  have hdis1 : point q ⊓ simplex ({z, w} : Finset κ) = ⊥ :=
    point_inf_eq_bot_iff.mpr (by simp [hqz, hqw])
  have hstep1 : stellarSubdivision (simplex {z, q, w}) {z, w} w₂ =
      disjJoin (simplex {z, q}) (point w₂) ⊔ disjJoin (simplex {q, w}) (point w₂) := by
    rw [htri, stellarSubdivision_disjJoin_right hdis1 (insert_nonempty z {w})
        (inf_eq_bot_symm hdis1) (fun h ↦ hw₂_q (singleton_inj.mp (mem_point.mp h))),
      stellarSubdivision_simplex_self (insert_nonempty z {w}) hw₂_zw,
      simplexBoundary_pair_eq_sup_point hzw, disjJoin_sup_left, disjJoin_sup_right,
      ← disjJoin_assoc, ← disjJoin_assoc, disjJoin_point_point q z, pair_comm q z,
      disjJoin_point_point q w]
  have hz_not_second : ({z} : Finset κ) ∉ disjJoin (simplex {q, w}) (point w₂) := by
    rw [singleton_mem_disjJoin_iff, singleton_mem_simplex, mem_point, singleton_inj]
    simp [hzq, hzw, hw₂_z.symm]
  have hzq_not_second : ({z, q} : Finset κ) ∉ disjJoin (simplex {q, w}) (point w₂) :=
    fun h ↦ hz_not_second (singleton_mem_of_mem h (mem_insert_self z {q}))
  have hdis2 : simplex ({z, q} : Finset κ) ⊓ point w₂ = ⊥ :=
    inf_eq_bot_symm (point_inf_eq_bot_iff.mpr (by simp [hw₂_q, hw₂_z]))
  rw [hstep1, stellarSubdivision_sup,
    stellarSubdivision_eq_self_of_notMem
      (by rw [singleton_mem_disjJoin_iff, singleton_mem_simplex, mem_point, singleton_inj]
          simp [hq₂_w₂, show q₂ ≠ q from fun e ↦ hq₂ (by simp [e]),
            show q₂ ≠ w from fun e ↦ hq₂ (by simp [e])])
      (insert_nonempty z {q}) hzq_not_second,
    stellarSubdivision_disjJoin_left hdis2 (insert_nonempty z {q}) hdis2
      (fun h ↦ hq₂_w₂ (singleton_inj.mp (mem_point.mp h))),
    stellarSubdivision_simplex_self (insert_nonempty z {q}) hq₂_zq,
    simplexBoundary_pair_eq_sup_point hzq, disjJoin_assoc, disjJoin_point_point q₂ w₂]

private def collarLHS {κ : Type*} [DecidableEq κ]
    (D Fixed K₁ K₂ : PreAbstractSimplicialComplex κ) (m : ℕ) (w : κ) :
    PreAbstractSimplicialComplex κ :=
  Fixed ⊔ disjJoin K₁ (disjJoin (point w) D) ⊔
    disjJoin K₂ (disjJoin (point w) (ballBoundary D m))

private def collarRHS {κ : Type*} [DecidableEq κ]
    (D Fixed K₁ K₂ : PreAbstractSimplicialComplex κ) (m : ℕ) (w q : κ) :
    PreAbstractSimplicialComplex κ :=
  Fixed ⊔
    disjJoin K₁ (disjJoin (point q) D ⊔ disjJoin (simplex {q, w}) (ballBoundary D m)) ⊔
    disjJoin K₂ (disjJoin (point w) (ballBoundary D m))

private lemma singleton_notMem_collarLHS {κ : Type*} [DecidableEq κ]
    {D Fixed K₁ K₂ : PreAbstractSimplicialComplex κ} {m : ℕ} {w v : κ}
    (hDF : D ≤ Fixed) (hvF : ({v} : Finset κ) ∉ Fixed)
    (hv1 : ({v} : Finset κ) ∉ K₁) (hv2 : ({v} : Finset κ) ∉ K₂) (hvw : v ≠ w) :
    ({v} : Finset κ) ∉ collarLHS D Fixed K₁ K₂ m w := by
  simp only [collarLHS, mem_sup, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
  rintro ((hF | (h1 | hw' | hd)) | (h2 | hw' | hb))
  · exact hvF hF
  · exact hv1 h1
  · exact hvw hw'
  · exact hvF (hDF hd)
  · exact hv2 h2
  · exact hvw hw'
  · exact hvF (hDF (ballBoundary_le D m hb))

private lemma singleton_notMem_collarRHS {κ : Type*} [DecidableEq κ]
    {D Fixed K₁ K₂ : PreAbstractSimplicialComplex κ} {m : ℕ} {w q v : κ}
    (hDF : D ≤ Fixed) (hvF : ({v} : Finset κ) ∉ Fixed)
    (hv1 : ({v} : Finset κ) ∉ K₁) (hv2 : ({v} : Finset κ) ∉ K₂)
    (hvw : v ≠ w) (hvq : v ≠ q) :
    ({v} : Finset κ) ∉ collarRHS D Fixed K₁ K₂ m w q := by
  simp only [collarRHS, mem_sup, singleton_mem_disjJoin_iff, mem_point, singleton_mem_simplex,
    mem_insert, mem_singleton, singleton_inj]
  rintro ((hF | (h1 | (hq' | hd) | ((hq' | hw') | hb))) | (h2 | hw' | hb))
  · exact hvF hF
  · exact hv1 h1
  · exact hvq hq'
  · exact hvF (hDF hd)
  · exact hvq hq'
  · exact hvw hw'
  · exact hvF (hDF (ballBoundary_le D m hb))
  · exact hv2 h2
  · exact hvw hw'
  · exact hvF (hDF (ballBoundary_le D m hb))

private def CollarProp {κ : Type*} [DecidableEq κ] (m : ℕ)
    (D : PreAbstractSimplicialComplex κ) : Prop :=
  ∀ (Fixed K₁ K₂ : PreAbstractSimplicialComplex κ) (w q : κ),
    Fixed.faces.Finite → K₁.faces.Finite → K₂.faces.Finite →
    disjJoin K₁ D ⊔ disjJoin K₂ (ballBoundary D m) ≤ Fixed →
    K₁ ⊓ D = ⊥ → K₂ ⊓ D = ⊥ →
    ({w} : Finset κ) ∉ Fixed ⊔ K₁ ⊔ K₂ →
    ({q} : Finset κ) ∉ Fixed ⊔ K₁ ⊔ K₂ →
    w ≠ q →
    StellarEquivalent (collarLHS D Fixed K₁ K₂ m w) (collarRHS D Fixed K₁ K₂ m w q)

private lemma map_ballBoundary {α β : Type*} [DecidableEq β]
    (D : PreAbstractSimplicialComplex α) (m : ℕ) {f : α → β} (hf : Function.Injective f) :
    (ballBoundary D m).map f = ballBoundary (D.map f) m := by
  by_cases hm : m = 0
  · simp only [ballBoundary_def, hm, ↓reduceIte]
    exact SetLike.ext fun _ ↦ ⟨fun h ↦ (mem_map_iff.mp h).choose_spec.1, False.elim⟩
  · rw [ballBoundary_of_ne_zero D hm, ballBoundary_of_ne_zero (D.map f) hm]
    exact PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary D m hf

private lemma collarProp_map_equiv {κ : Type*} [DecidableEq κ] {m : ℕ}
    {D : PreAbstractSimplicialComplex κ} (e : κ ≃ κ) (h : CollarProp m D) :
    CollarProp m (D.map e) := by
  intro Fixed K₁ K₂ w q hFf hK₁f hK₂f hsub hK₁D hK₂D hw hq hwq
  have hmap_fwd : ∀ X : PreAbstractSimplicialComplex κ, (X.map e.symm).map e = X := fun X ↦ by
    rw [map_map, e.self_comp_symm, map_id]
  have hsub' : disjJoin (K₁.map e.symm) D ⊔ disjJoin (K₂.map e.symm) (ballBoundary D m) ≤
      Fixed.map e.symm := by
    intro σ hσ
    have himg : σ.image e ∈ disjJoin K₁ (D.map e) ⊔ disjJoin K₂ (ballBoundary (D.map e) m) := by
      have hmem : σ.image e ∈ (disjJoin (K₁.map e.symm) D ⊔
          disjJoin (K₂.map e.symm) (ballBoundary D m)).map e := mem_map_iff.mpr ⟨σ, hσ, rfl⟩
      rwa [map_sup_collar, map_disjJoin, map_disjJoin, hmap_fwd, hmap_fwd,
        map_ballBoundary D m e.injective] at hmem
    obtain ⟨τ, hτ, hEq⟩ := mem_map_iff.mp (mem_map_iff.mpr ⟨σ.image e, hsub himg, rfl⟩ :
      (σ.image e).image e.symm ∈ Fixed.map e.symm)
    have hστ : (σ.image e).image e.symm = σ := by simp [image_image]
    exact mem_map_iff.mpr ⟨τ, hτ, hEq.trans hστ⟩
  have hdis' : ∀ X : PreAbstractSimplicialComplex κ,
      X ⊓ D.map e = ⊥ → X.map e.symm ⊓ D = ⊥ := fun X hX ↦ by
    refine inf_eq_bot_iff_forall_singleton.mpr fun x hxX hxD ↦ ?_
    obtain ⟨τ, hτX, hEq⟩ := mem_map_iff.mp hxX
    obtain ⟨y, hyτ, hyx⟩ := mem_image.mp (hEq.symm ▸ mem_singleton_self x)
    have hy : e x = y := (e.symm_apply_eq.mp hyx).symm
    exact inf_eq_bot_iff_forall_singleton.mp hX (e x)
      (hy ▸ singleton_mem_of_mem hτX hyτ)
      (mem_map_iff.mpr ⟨{x}, hxD, image_singleton e x⟩)
  have hnot' : ∀ v : κ, ({v} : Finset κ) ∉ Fixed ⊔ K₁ ⊔ K₂ →
      ({e.symm v} : Finset κ) ∉ Fixed.map e.symm ⊔ K₁.map e.symm ⊔ K₂.map e.symm :=
    fun v hv hm ↦ by
      have hmem : ({v} : Finset κ) ∈
          (Fixed.map e.symm ⊔ K₁.map e.symm ⊔ K₂.map e.symm).map e :=
        mem_map_iff.mpr ⟨{e.symm v}, hm, by simp⟩
      rw [map_sup_collar, map_sup_collar, hmap_fwd, hmap_fwd, hmap_fwd] at hmem
      exact hv hmem
  have hse := (h (Fixed.map e.symm) (K₁.map e.symm) (K₂.map e.symm) (e.symm w) (e.symm q)
    ((finite_faces_map_iff_of_injOn _ e.symm.injective.injOn).mpr hFf)
    ((finite_faces_map_iff_of_injOn _ e.symm.injective.injOn).mpr hK₁f)
    ((finite_faces_map_iff_of_injOn _ e.symm.injective.injOn).mpr hK₂f)
    hsub' (hdis' K₁ hK₁D) (hdis' K₂ hK₂D) (hnot' w hw) (hnot' q hq)
    (e.symm.injective.ne hwq)).map e e.injective
  have hpair : ({e.symm q, e.symm w} : Finset κ).image e = {q, w} := by
    ext x
    simp [e.apply_symm_apply]
  simpa only [collarLHS, collarRHS, map_sup_collar, map_disjJoin, map_point,
    map_simplex, hpair, e.apply_symm_apply, hmap_fwd, map_ballBoundary D m e.injective] using hse

private lemma collarProp_simplex {κ : Type*} [DecidableEq κ] {V₀ : Finset κ} {m : ℕ}
    (hV₀ : V₀.card = m + 1) : CollarProp m (simplex V₀) := by
  intro Fixed K₁ K₂ w q _ _ _ hsub hK₁D hK₂D hw hq hwq
  have hV₀ne : V₀.Nonempty := card_pos.mp (by omega)
  have hD_le_F : simplex V₀ ≤ Fixed :=
    (right_le_disjJoin K₁ (simplex V₀)).trans (le_sup_left.trans hsub)
  have hwF : ({w} : Finset κ) ∉ Fixed := fun h ↦ hw (Or.inl (Or.inl h))
  have hwK₁ : ({w} : Finset κ) ∉ K₁ := fun h ↦ hw (Or.inl (Or.inr h))
  have hwK₂ : ({w} : Finset κ) ∉ K₂ := fun h ↦ hw (Or.inr h)
  have hqF : ({q} : Finset κ) ∉ Fixed := fun h ↦ hq (Or.inl (Or.inl h))
  have hqK₁ : ({q} : Finset κ) ∉ K₁ := fun h ↦ hq (Or.inl (Or.inr h))
  have hqK₂ : ({q} : Finset κ) ∉ K₂ := fun h ↦ hq (Or.inr h)
  have hwV₀ : w ∉ V₀ := fun h ↦ hwF (hD_le_F (singleton_mem_simplex.mpr h))
  have hqV₀ : q ∉ V₀ := fun h ↦ hqF (hD_le_F (singleton_mem_simplex.mpr h))
  have hq_not_U : q ∉ insert w V₀ := fun h ↦ (mem_insert.mp h).elim hwq.symm hqV₀
  have hU_mem : insert w V₀ ∈ collarLHS (simplex V₀) Fixed K₁ K₂ m w := by
    refine Or.inl (Or.inr (right_le_disjJoin K₁ _ ?_))
    rw [disjJoin_point_simplex]
    exact self_mem_simplex.mpr (insert_nonempty w V₀)
  have hq_not_LHS : ({q} : Finset κ) ∉ collarLHS (simplex V₀) Fixed K₁ K₂ m w :=
    singleton_notMem_collarLHS hD_le_F hqF hqK₁ hqK₂ hwq.symm
  have hU_not_F : insert w V₀ ∉ Fixed :=
    fun h ↦ hwF (singleton_mem_of_mem h (mem_insert_self w V₀))
  have hU_not_K₂part : insert w V₀ ∉
      disjJoin K₂ (disjJoin (point w) (ballBoundary (simplex V₀) m)) := by
    have hUK₂ : simplex (insert w V₀) ⊓ K₂ = ⊥ := by
      rw [← disjJoin_point_simplex, disjJoin_inf_eq_bot_iff]
      exact ⟨point_inf_eq_bot_iff.mpr hwK₂, inf_eq_bot_symm hK₂D⟩
    refine notMem_disjJoin_of_inf_eq_bot (insert_nonempty w V₀) hUK₂ ?_
    rw [ballBoundary_simplex hV₀]
    intro hmem
    rcases mem_disjJoin_iff.mp hmem with hpw | hsb | ⟨α, hα, β, hβ, hEq⟩
    · obtain ⟨x, hx⟩ := hV₀ne
      have hx_in : x ∈ ({w} : Finset κ) := mem_point.mp hpw ▸ mem_insert_of_mem hx
      exact hwV₀ (mem_singleton.mp hx_in ▸ hx)
    · exact hwV₀ ((mem_simplexBoundary.mp hsb).2.subset (mem_insert_self w V₀))
    · have hβ_eq : β = V₀ := Subset.antisymm (mem_simplexBoundary.mp hβ).2.subset
        fun x hxV₀ ↦ (mem_union.mp (hEq.symm ▸ mem_insert_of_mem hxV₀)).resolve_left
          fun hxα ↦ by
            have hxw : x = w := mem_singleton.mp (mem_point.mp hα ▸ hxα)
            exact hwV₀ (hxw ▸ hxV₀)
      exact self_notMem_simplexBoundary (hβ_eq ▸ hβ)
  have hK₁_dis_U : K₁ ⊓ simplex (insert w V₀) = ⊥ := by
    rw [← disjJoin_point_simplex, inf_comm, disjJoin_inf_eq_bot_iff]
    exact ⟨point_inf_eq_bot_iff.mpr hwK₁, inf_eq_bot_symm hK₁D⟩
  have hEq : stellarSubdivision (collarLHS (simplex V₀) Fixed K₁ K₂ m w) (insert w V₀) q =
      collarRHS (simplex V₀) Fixed K₁ K₂ m w q := by
    rw [collarLHS, collarRHS, stellarSubdivision_sup, stellarSubdivision_sup,
      stellarSubdivision_eq_self_of_notMem hqF (insert_nonempty w V₀) hU_not_F,
      stellarSubdivision_eq_self_of_notMem
        (by rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
            exact fun h ↦ h.elim hqK₂ fun h' ↦ h'.elim hwq.symm
              fun hb ↦ hqF (hD_le_F (ballBoundary_le _ m hb)))
        (insert_nonempty w V₀) hU_not_K₂part,
      disjJoin_point_simplex,
      stellarSubdivision_disjJoin_right hK₁_dis_U (insert_nonempty w V₀)
        (inf_eq_bot_symm hK₁_dis_U) hqK₁,
      stellarSubdivision_simplex_self (insert_nonempty w V₀) hq_not_U,
      simplexBoundary_insert_eq_sup_disjJoin hV₀ne hwV₀, ← ballBoundary_simplex hV₀,
      disjJoin_sup_left, disjJoin_comm (simplex V₀) (point q),
      disjJoin_comm (disjJoin (point w) _) (point q), ← disjJoin_assoc (point q) (point w),
      disjJoin_point_point]
  exact hEq ▸ stellarEquivalent_stellarSubdivision hU_mem hq_not_LHS

private lemma collarProp_of_stellarSubdivision {κ : Type*} [DecidableEq κ] [Infinite κ]
    {D : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ} {m : ℕ}
    (hD : IsCombinatorialBall D m) (hτ : τ ∈ D) (hz : ({z} : Finset κ) ∉ D)
    (ih : CollarProp m (stellarSubdivision D τ z)) : CollarProp m D := by
  intro Fixed K₁ K₂ w q hFf hK₁f hK₂f hsub hK₁D hK₂D hw hq hwq
  have hτne : τ.Nonempty := (D.isRelLowerSet_faces hτ).1
  have hD_le_F : D ≤ Fixed := (right_le_disjJoin K₁ D).trans (le_sup_left.trans hsub)
  have hτ_le_D : simplex τ ≤ D := simplex_le_iff.mpr fun _ ↦ hτ
  obtain ⟨z', hz'_avoid, hz'_not⟩ := exists_fresh_vertex
    (finite_faces_sup (finite_faces_sup (finite_faces_sup hFf hK₁f) hK₂f)
      (finite_faces_stellarSubdivision (σ := τ) (v := z) hD.finite_faces)) {z, w, q}
  have hwz' : w ≠ z' := fun e ↦ hz'_avoid (by simp [e])
  have hqz' : q ≠ z' := fun e ↦ hz'_avoid (by simp [e])
  have hz'F : ({z'} : Finset κ) ∉ Fixed := fun h ↦ hz'_not (Or.inl (Or.inl (Or.inl h)))
  have hz'K₁ : ({z'} : Finset κ) ∉ K₁ := fun h ↦ hz'_not (Or.inl (Or.inl (Or.inr h)))
  have hz'K₂ : ({z'} : Finset κ) ∉ K₂ := fun h ↦ hz'_not (Or.inl (Or.inr h))
  have hz'D : ({z'} : Finset κ) ∉ D := fun h ↦ hz'F (hD_le_F h)
  have hswap_D : (stellarSubdivision D τ z).map (Equiv.swap z z') = stellarSubdivision D τ z' := by
    rw [map_stellarSubdivision (Equiv.swap z z') (Equiv.swap z z').injective,
      Equiv.swap_apply_left,
      show D.map (Equiv.swap z z') = D from
        (map_congr (g := id) fun x hx ↦ Equiv.swap_apply_of_ne_of_ne
          (fun e : x = z ↦ hz (e ▸ hx)) (fun e : x = z' ↦ hz'D (e ▸ hx))).trans map_id,
      show τ.image (Equiv.swap z z') = τ from
        (image_congr (g := id) fun x hx ↦ Equiv.swap_apply_of_ne_of_ne
          (fun e : x = z ↦ notMem_of_singleton_notMem hz hτ (e ▸ hx))
          (fun e : x = z' ↦ notMem_of_singleton_notMem hz'D hτ (e ▸ hx))).trans image_id]
  have ih' : CollarProp m (stellarSubdivision D τ z') :=
    hswap_D ▸ collarProp_map_equiv (Equiv.swap z z') ih
  let D' := stellarSubdivision D τ z'
  let Fixed' := stellarSubdivision Fixed τ z'
  have hwF : ({w} : Finset κ) ∉ Fixed := fun h ↦ hw (Or.inl (Or.inl h))
  have hwK₁ : ({w} : Finset κ) ∉ K₁ := fun h ↦ hw (Or.inl (Or.inr h))
  have hwK₂ : ({w} : Finset κ) ∉ K₂ := fun h ↦ hw (Or.inr h)
  have hqF : ({q} : Finset κ) ∉ Fixed := fun h ↦ hq (Or.inl (Or.inl h))
  have hqK₁ : ({q} : Finset κ) ∉ K₁ := fun h ↦ hq (Or.inl (Or.inr h))
  have hqK₂ : ({q} : Finset κ) ∉ K₂ := fun h ↦ hq (Or.inr h)
  have hwD : ({w} : Finset κ) ∉ D := fun h ↦ hwF (hD_le_F h)
  have hqD : ({q} : Finset κ) ∉ D := fun h ↦ hqF (hD_le_F h)
  have hτK₁ : simplex τ ⊓ K₁ = ⊥ := inf_eq_bot_mono hτ_le_D le_rfl (inf_eq_bot_symm hK₁D)
  have hτK₂ : simplex τ ⊓ K₂ = ⊥ := inf_eq_bot_mono hτ_le_D le_rfl (inf_eq_bot_symm hK₂D)
  have hK₂_bdry : K₂ ⊓ ballBoundary D m = ⊥ := inf_eq_bot_mono le_rfl (ballBoundary_le D m) hK₂D
  have hLHS_sd : stellarSubdivision (collarLHS D Fixed K₁ K₂ m w) τ z' =
      collarLHS D' Fixed' K₁ K₂ m w := by
    rw [collarLHS, collarLHS, stellarSubdivision_sup, stellarSubdivision_sup,
      stellarSubdivision_cone_point hτ le_rfl hK₁D hwK₁ hwD hz'K₁ hwz'.symm,
      stellarSubdivision_cone_point hτ (ballBoundary_le D m) hK₂D hwK₂ hwD hz'K₂ hwz'.symm,
      ← ballBoundary_stellarSubdivision hD.isPure hz'D]
  have hRHS_sd : stellarSubdivision (collarRHS D Fixed K₁ K₂ m w q) τ z' =
      collarRHS D' Fixed' K₁ K₂ m w q := by
    have hqw_D : simplex {q, w} ⊓ D = ⊥ := by
      rw [← disjJoin_point_point, disjJoin_inf_eq_bot_iff]
      exact ⟨point_inf_eq_bot_iff.mpr hqD, point_inf_eq_bot_iff.mpr hwD⟩
    have hK₁_qw : K₁ ⊓ simplex {q, w} = ⊥ := by
      rw [← disjJoin_point_point, inf_comm, disjJoin_inf_eq_bot_iff]
      exact ⟨point_inf_eq_bot_iff.mpr hqK₁, point_inf_eq_bot_iff.mpr hwK₁⟩
    rw [collarRHS, collarRHS, disjJoin_sup_right K₁, disjJoin_sup_right K₁,
      stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
      stellarSubdivision_cone_point hτ le_rfl hK₁D hqK₁ hqD hz'K₁ hqz'.symm,
      stellarSubdivision_cone_disjJoin hτ (ballBoundary_le D m) hK₁D hqw_D hK₁_qw hz'K₁
        (by simp [hqz'.symm, hwz'.symm]),
      stellarSubdivision_cone_point hτ (ballBoundary_le D m) hK₂D hwK₂ hwD hz'K₂ hwz'.symm,
      ← ballBoundary_stellarSubdivision hD.isPure hz'D]
  have hsub' : disjJoin K₁ D' ⊔ disjJoin K₂ (ballBoundary D' m) ≤ Fixed' := by
    rw [ballBoundary_stellarSubdivision hD.isPure hz'D,
      ← stellarSubdivision_disjJoin_right hK₁D hτne hτK₁ hz'K₁,
      ← stellarSubdivision_disjJoin_right hK₂_bdry hτne hτK₂ hz'K₂,
      ← stellarSubdivision_sup]
    exact stellarSubdivision_mono hsub
  have hdis_D' : ∀ X : PreAbstractSimplicialComplex κ,
      X ⊓ D = ⊥ → ({z'} : Finset κ) ∉ X → X ⊓ D' = ⊥ := fun X hXD hz'X ↦
    inf_eq_bot_iff_forall_singleton.mpr fun x hxX hxD' ↦ by
      by_cases hxz' : x = z'
      · exact hz'X (hxz' ▸ hxX)
      · exact inf_eq_bot_iff_forall_singleton.mp hXD x hxX
          ((mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using hxz')).mp hxD').1
  have hz'_not_LHS : ({z'} : Finset κ) ∉ collarLHS D Fixed K₁ K₂ m w :=
    singleton_notMem_collarLHS hD_le_F hz'F hz'K₁ hz'K₂ hwz'.symm
  have hz'_not_RHS : ({z'} : Finset κ) ∉ collarRHS D Fixed K₁ K₂ m w q :=
    singleton_notMem_collarRHS hD_le_F hz'F hz'K₁ hz'K₂ hwz'.symm hqz'.symm
  have hw' : ({w} : Finset κ) ∉ Fixed' ⊔ K₁ ⊔ K₂ := fun h ↦ h.elim
    (fun h' ↦ h'.elim
      (fun hF' ↦ hwF ((mem_stellarSubdivision_iff_of_notMem (by simpa using hwz'.symm)).mp hF').1)
      hwK₁) hwK₂
  have hq' : ({q} : Finset κ) ∉ Fixed' ⊔ K₁ ⊔ K₂ := fun h ↦ h.elim
    (fun h' ↦ h'.elim
      (fun hF' ↦ hqF ((mem_stellarSubdivision_iff_of_notMem (by simpa using hqz'.symm)).mp hF').1)
      hqK₁) hqK₂
  have hmid := ih' Fixed' K₁ K₂ w q (finite_faces_stellarSubdivision hFf) hK₁f hK₂f
    hsub' (hdis_D' K₁ hK₁D hz'K₁) (hdis_D' K₂ hK₂D hz'K₂) hw' hq' hwq
  exact (hLHS_sd ▸ stellarEquivalent_stellarSubdivision
    (Or.inl (Or.inl (hD_le_F hτ))) hz'_not_LHS).trans
    (hmid.trans (hRHS_sd ▸ stellarEquivalent_stellarSubdivision
      (Or.inl (Or.inl (hD_le_F hτ))) hz'_not_RHS).symm)

private lemma stellarSubdivision_pair_cone_decomp {κ : Type*} [DecidableEq κ]
    {X A B : PreAbstractSimplicialComplex κ} {z v w₂ : κ}
    (hXB : X ⊓ B = ⊥) (hzv : z ≠ v)
    (hz_not : ({z} : Finset κ) ∉ X ⊔ A ⊔ B)
    (hv_not : ({v} : Finset κ) ∉ X ⊔ A ⊔ B)
    (hw₂_not : ({w₂} : Finset κ) ∉ X ⊔ A ⊔ B)
    (hw₂z : w₂ ≠ z) (hw₂v : w₂ ≠ v) :
    stellarSubdivision (disjJoin X (disjJoin (point v) (A ⊔ disjJoin (point z) B))) {z, v} w₂ =
      disjJoin X (disjJoin (point v) (A ⊔ disjJoin (point w₂) B)) ⊔
        disjJoin X (disjJoin (point z) (disjJoin (point w₂) B)) := by
  have hzX : ({z} : Finset κ) ∉ X := fun h ↦ hz_not (Or.inl (Or.inl h))
  have hzA : ({z} : Finset κ) ∉ A := fun h ↦ hz_not (Or.inl (Or.inr h))
  have hzB : ({z} : Finset κ) ∉ B := fun h ↦ hz_not (Or.inr h)
  have hvX : ({v} : Finset κ) ∉ X := fun h ↦ hv_not (Or.inl (Or.inl h))
  have hvB : ({v} : Finset κ) ∉ B := fun h ↦ hv_not (Or.inr h)
  have hw₂X : ({w₂} : Finset κ) ∉ X := fun h ↦ hw₂_not (Or.inl (Or.inl h))
  have hw₂A : ({w₂} : Finset κ) ∉ A := fun h ↦ hw₂_not (Or.inl (Or.inr h))
  have hw₂B : ({w₂} : Finset κ) ∉ B := fun h ↦ hw₂_not (Or.inr h)
  have hz_not_XvA : ({z} : Finset κ) ∉ disjJoin X (disjJoin (point v) A) := by
    rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
    exact fun h ↦ h.elim hzX (fun h' ↦ h'.elim hzv hzA)
  have hzv_not_XvA : ({z, v} : Finset κ) ∉ disjJoin X (disjJoin (point v) A) :=
    fun h ↦ hz_not_XvA (singleton_mem_of_mem h (mem_insert_self z {v}))
  have hw₂_not_XvA : ({w₂} : Finset κ) ∉ disjJoin X (disjJoin (point v) A) := by
    rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
    exact fun h ↦ h.elim hw₂X (fun h' ↦ h'.elim hw₂v hw₂A)
  have hzv_X : simplex ({z, v} : Finset κ) ⊓ X = ⊥ := by
    rw [← disjJoin_point_point, disjJoin_inf_eq_bot_iff]
    exact ⟨point_inf_eq_bot_iff.mpr hzX, point_inf_eq_bot_iff.mpr hvX⟩
  have hzv_B : simplex ({z, v} : Finset κ) ⊓ B = ⊥ := by
    rw [← disjJoin_point_point, disjJoin_inf_eq_bot_iff]
    exact ⟨point_inf_eq_bot_iff.mpr hzB, point_inf_eq_bot_iff.mpr hvB⟩
  have hX_zvB : X ⊓ disjJoin (simplex {z, v}) B = ⊥ := by
    rw [inf_comm, disjJoin_inf_eq_bot_iff]
    exact ⟨hzv_X, inf_eq_bot_symm hXB⟩
  have hw₂_zv : w₂ ∉ ({z, v} : Finset κ) := by simp [hw₂z, hw₂v]
  rw [disjJoin_sup_right (point v), disjJoin_sup_right X,
    ← disjJoin_assoc (point v) (point z) B, disjJoin_point_point v z, pair_comm v z,
    stellarSubdivision_sup,
    stellarSubdivision_eq_self_of_notMem hw₂_not_XvA (insert_nonempty z {v}) hzv_not_XvA,
    stellarSubdivision_disjJoin_right hX_zvB (insert_nonempty z {v}) hzv_X hw₂X,
    stellarSubdivision_disjJoin_left hzv_B (insert_nonempty z {v}) hzv_B hw₂B,
    stellarSubdivision_simplex_self (insert_nonempty z {v}) hw₂_zv,
    simplexBoundary_pair_eq_sup_point hzv, disjJoin_assoc (point z ⊔ point v),
    disjJoin_sup_left (point z) (point v), disjJoin_sup_right X,
    sup_comm (disjJoin X (disjJoin (point z) _)), ← sup_assoc,
    ← disjJoin_sup_right X, ← disjJoin_sup_right (point v)]

private lemma collarProp_stellarSubdivision_of_disjoint {κ : Type*} [DecidableEq κ] [Infinite κ]
    {D : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ} {m : ℕ}
    (hD : IsCombinatorialBall D m) (hτ : τ ∈ D) (hz : ({z} : Finset κ) ∉ D)
    (outer_ih : ∀ m' < m, ∀ E : PreAbstractSimplicialComplex κ,
      IsCombinatorialBall E m' → CollarProp m' E)
    (inner_ih : CollarProp m D)
    {Fixed' K₁ K₂ : PreAbstractSimplicialComplex κ} {w q : κ}
    (hF'f : Fixed'.faces.Finite) (hK₁f : K₁.faces.Finite) (hK₂f : K₂.faces.Finite)
    (hsub' : disjJoin K₁ (stellarSubdivision D τ z) ⊔
      disjJoin K₂ (ballBoundary (stellarSubdivision D τ z) m) ≤ Fixed')
    (hK₁D' : K₁ ⊓ stellarSubdivision D τ z = ⊥)
    (hK₂D' : K₂ ⊓ stellarSubdivision D τ z = ⊥)
    (hK₁D : K₁ ⊓ D = ⊥) (hK₂D : K₂ ⊓ D = ⊥)
    (hw : ({w} : Finset κ) ∉ Fixed' ⊔ K₁ ⊔ K₂)
    (hq : ({q} : Finset κ) ∉ Fixed' ⊔ K₁ ⊔ K₂)
    (hwD : ({w} : Finset κ) ∉ D) (hqD : ({q} : Finset κ) ∉ D) (hwq : w ≠ q) :
    StellarEquivalent
      (collarLHS (stellarSubdivision D τ z) Fixed' K₁ K₂ m w)
      (collarRHS (stellarSubdivision D τ z) Fixed' K₁ K₂ m w q) := by
  let D' := stellarSubdivision D τ z
  let E := closedStar D τ ⊓ deletion D τ
  have hτne : τ.Nonempty := (D.isRelLowerSet_faces hτ).1
  have hzτ : z ∉ τ := notMem_of_singleton_notMem hz hτ
  have hτ_not_D' : τ ∉ D' := self_notMem_stellarSubdivision hzτ
  have hD'_eq : D' = deletion D τ ⊔ disjJoin (point z) E :=
    stellarSubdivision_eq_deletion_sup_disjJoin hτ hz
  have hz_D' : ({z} : Finset κ) ∈ D' := singleton_mem_stellarSubdivision_iff.mpr hτ
  have hτ_le_D : simplex τ ≤ D := simplex_le_iff.mpr fun _ ↦ hτ
  have hE_le_del : E ≤ deletion D τ := inf_le_right
  have hE_le_D : E ≤ D := hE_le_del.trans deletion_le
  have hD'_le_F' : D' ≤ Fixed' := (right_le_disjJoin K₁ D').trans (le_sup_left.trans hsub')
  have hwF' : ({w} : Finset κ) ∉ Fixed' := fun h ↦ hw (Or.inl (Or.inl h))
  have hwK₁ : ({w} : Finset κ) ∉ K₁ := fun h ↦ hw (Or.inl (Or.inr h))
  have hwK₂ : ({w} : Finset κ) ∉ K₂ := fun h ↦ hw (Or.inr h)
  have hqF' : ({q} : Finset κ) ∉ Fixed' := fun h ↦ hq (Or.inl (Or.inl h))
  have hqK₁ : ({q} : Finset κ) ∉ K₁ := fun h ↦ hq (Or.inl (Or.inr h))
  have hqK₂ : ({q} : Finset κ) ∉ K₂ := fun h ↦ hq (Or.inr h)
  have hzw : z ≠ w := fun e ↦ hwF' (hD'_le_F' (e ▸ hz_D'))
  have hzq : z ≠ q := fun e ↦ hqF' (hD'_le_F' (e ▸ hz_D'))
  have hzK₁ : ({z} : Finset κ) ∉ K₁ :=
    fun h ↦ inf_eq_bot_iff_forall_singleton.mp hK₁D' z h hz_D'
  have hzK₂ : ({z} : Finset κ) ∉ K₂ :=
    fun h ↦ inf_eq_bot_iff_forall_singleton.mp hK₂D' z h hz_D'
  have hbdry'_le_D' : ballBoundary D' m ≤ D' := ballBoundary_le D' m
  have hτ_avoid : ∀ X Y : PreAbstractSimplicialComplex κ,
      X ⊓ D = ⊥ → Y ≤ D' → τ ∉ disjJoin X Y := fun X Y hXD hYD' ↦
    notMem_disjJoin_of_inf_eq_bot hτne (inf_eq_bot_mono hτ_le_D le_rfl (inf_eq_bot_symm hXD))
      (fun hY ↦ hτ_not_D' (hYD' hY))
  -- Pre-step: clear `τ` from `Fixed'` at a fresh vertex `t₀`.
  obtain ⟨t₀, ht₀_avoid, ht₀_not⟩ := exists_fresh_vertex
    (finite_faces_sup (finite_faces_sup (finite_faces_sup hF'f hK₁f) hK₂f)
      (finite_faces_sup hD.finite_faces
        (finite_faces_stellarSubdivision (σ := τ) (v := z) hD.finite_faces)))
    {z, w, q}
  have ht₀F' : ({t₀} : Finset κ) ∉ Fixed' := fun h ↦ ht₀_not (Or.inl (Or.inl (Or.inl h)))
  have ht₀K₁ : ({t₀} : Finset κ) ∉ K₁ := fun h ↦ ht₀_not (Or.inl (Or.inl (Or.inr h)))
  have ht₀K₂ : ({t₀} : Finset κ) ∉ K₂ := fun h ↦ ht₀_not (Or.inl (Or.inr h))
  have ht₀D : ({t₀} : Finset κ) ∉ D := fun h ↦ ht₀_not (Or.inr (Or.inl h))
  have ht₀w : t₀ ≠ w := fun e ↦ ht₀_avoid (by simp [e])
  have ht₀q : t₀ ≠ q := fun e ↦ ht₀_avoid (by simp [e])
  let Fixed'' := stellarSubdivision Fixed' τ t₀
  have hτ_not_F'' : τ ∉ Fixed'' :=
    self_notMem_stellarSubdivision (notMem_of_singleton_notMem ht₀D hτ)
  have hK₁w_D : disjJoin K₁ (point w) ⊓ D = ⊥ :=
    disjJoin_inf_eq_bot_iff.mpr ⟨hK₁D, point_inf_eq_bot_iff.mpr hwD⟩
  have hK₂w_D : disjJoin K₂ (point w) ⊓ D = ⊥ :=
    disjJoin_inf_eq_bot_iff.mpr ⟨hK₂D, point_inf_eq_bot_iff.mpr hwD⟩
  have hK₁q_D : disjJoin K₁ (point q) ⊓ D = ⊥ :=
    disjJoin_inf_eq_bot_iff.mpr ⟨hK₁D, point_inf_eq_bot_iff.mpr hqD⟩
  have hK₁qw_D : disjJoin K₁ (simplex {q, w}) ⊓ D = ⊥ := by
    rw [disjJoin_inf_eq_bot_iff, ← disjJoin_point_point, disjJoin_inf_eq_bot_iff]
    exact ⟨hK₁D, point_inf_eq_bot_iff.mpr hqD, point_inf_eq_bot_iff.mpr hwD⟩
  have ht₀_not_LHS : ({t₀} : Finset κ) ∉ collarLHS D' Fixed' K₁ K₂ m w :=
    singleton_notMem_collarLHS hD'_le_F' ht₀F' ht₀K₁ ht₀K₂ ht₀w
  have ht₀_not_RHS : ({t₀} : Finset κ) ∉ collarRHS D' Fixed' K₁ K₂ m w q :=
    singleton_notMem_collarRHS hD'_le_F' ht₀F' ht₀K₁ ht₀K₂ ht₀w ht₀q
  have hLHS_t₀ : stellarSubdivision (collarLHS D' Fixed' K₁ K₂ m w) τ t₀ =
      collarLHS D' Fixed'' K₁ K₂ m w := by
    rw [collarLHS, collarLHS, stellarSubdivision_sup, stellarSubdivision_sup,
      ← disjJoin_assoc K₁, ← disjJoin_assoc K₂,
      stellarSubdivision_eq_self_of_notMem
        (fun h ↦ ht₀_not_LHS (Or.inl (Or.inr (by rwa [disjJoin_assoc] at h))))
        hτne (hτ_avoid _ _ hK₁w_D le_rfl),
      stellarSubdivision_eq_self_of_notMem
        (fun h ↦ ht₀_not_LHS (Or.inr (by rwa [disjJoin_assoc] at h)))
        hτne (hτ_avoid _ _ hK₂w_D hbdry'_le_D'),
      disjJoin_assoc K₁, disjJoin_assoc K₂]
  have hRHS_t₀ : stellarSubdivision (collarRHS D' Fixed' K₁ K₂ m w q) τ t₀ =
      collarRHS D' Fixed'' K₁ K₂ m w q := by
    rw [collarRHS, collarRHS, disjJoin_sup_right K₁, stellarSubdivision_sup,
      stellarSubdivision_sup, stellarSubdivision_sup, ← disjJoin_assoc K₁ (point q),
      ← disjJoin_assoc K₁ (simplex {q, w}), ← disjJoin_assoc K₂,
      stellarSubdivision_eq_self_of_notMem
        (fun h ↦ ht₀_not_RHS (Or.inl (Or.inr (by
          rw [disjJoin_sup_right K₁]
          exact Or.inl (by rwa [disjJoin_assoc] at h)))))
        hτne (hτ_avoid _ _ hK₁q_D le_rfl),
      stellarSubdivision_eq_self_of_notMem
        (fun h ↦ ht₀_not_RHS (Or.inl (Or.inr (by
          rw [disjJoin_sup_right K₁]
          exact Or.inr (by rwa [disjJoin_assoc] at h)))))
        hτne (hτ_avoid _ _ hK₁qw_D hbdry'_le_D'),
      stellarSubdivision_eq_self_of_notMem
        (fun h ↦ ht₀_not_RHS (Or.inr (by rwa [disjJoin_assoc] at h)))
        hτne (hτ_avoid _ _ hK₂w_D hbdry'_le_D'),
      disjJoin_assoc K₁ (point q), disjJoin_assoc K₁ (simplex {q, w}),
      ← disjJoin_sup_right K₁, disjJoin_assoc K₂]
  have hsub'' : disjJoin K₁ D' ⊔ disjJoin K₂ (ballBoundary D' m) ≤ Fixed'' := by
    have hsame : stellarSubdivision (disjJoin K₁ D' ⊔ disjJoin K₂ (ballBoundary D' m)) τ t₀ =
        disjJoin K₁ D' ⊔ disjJoin K₂ (ballBoundary D' m) := by
      rw [stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem (fun h ↦ ht₀F' (hsub' (Or.inl h)))
          hτne (hτ_avoid K₁ D' hK₁D le_rfl),
        stellarSubdivision_eq_self_of_notMem (fun h ↦ ht₀F' (hsub' (Or.inr h)))
          hτne (hτ_avoid K₂ _ hK₂D hbdry'_le_D')]
    exact hsame ▸ stellarSubdivision_mono hsub'
  have hred_t₀ : StellarEquivalent (collarLHS D' Fixed'' K₁ K₂ m w)
        (collarRHS D' Fixed'' K₁ K₂ m w q) →
      StellarEquivalent (collarLHS D' Fixed' K₁ K₂ m w) (collarRHS D' Fixed' K₁ K₂ m w q) := by
    intro hmid
    by_cases hτF' : τ ∈ Fixed'
    · exact (hLHS_t₀ ▸ stellarEquivalent_stellarSubdivision (Or.inl (Or.inl hτF'))
        ht₀_not_LHS).trans (hmid.trans
          (hRHS_t₀ ▸ stellarEquivalent_stellarSubdivision (Or.inl (Or.inl hτF')) ht₀_not_RHS).symm)
    · have hF_eq : Fixed'' = Fixed' := stellarSubdivision_eq_self_of_notMem ht₀F' hτne hτF'
      rwa [hF_eq] at hmid
  apply hred_t₀
  have hF''f : Fixed''.faces.Finite := finite_faces_stellarSubdivision hF'f
  have hwF'' : ({w} : Finset κ) ∉ Fixed'' := fun h ↦
    hwF' ((mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using ht₀w)).mp h).1
  have hqF'' : ({q} : Finset κ) ∉ Fixed'' := fun h ↦
    hqF' ((mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using ht₀q)).mp h).1
  have hD'_le_F'' : D' ≤ Fixed'' := (right_le_disjJoin K₁ D').trans (le_sup_left.trans hsub'')
  -- Fresh subdivision vertices `w₂ ≠ q₂` for Steps 1–4.
  have hall_fin := finite_faces_sup (finite_faces_sup (finite_faces_sup hF''f hK₁f) hK₂f)
    (finite_faces_sup hD.finite_faces
      (finite_faces_stellarSubdivision (σ := τ) (v := z) hD.finite_faces))
  obtain ⟨w₂, hw₂_avoid, hw₂_not⟩ := exists_fresh_vertex hall_fin {z, w, q}
  obtain ⟨q₂, hq₂_avoid, hq₂_not⟩ := exists_fresh_vertex hall_fin {z, w, q, w₂}
  have hw₂z : w₂ ≠ z := fun e ↦ hw₂_avoid (by simp [e])
  have hw₂w : w₂ ≠ w := fun e ↦ hw₂_avoid (by simp [e])
  have hw₂q : w₂ ≠ q := fun e ↦ hw₂_avoid (by simp [e])
  have hq₂z : q₂ ≠ z := fun e ↦ hq₂_avoid (by simp [e])
  have hq₂w : q₂ ≠ w := fun e ↦ hq₂_avoid (by simp [e])
  have hq₂q : q₂ ≠ q := fun e ↦ hq₂_avoid (by simp [e])
  have hw₂q₂ : w₂ ≠ q₂ := fun e ↦ hq₂_avoid (by simp [e.symm])
  have hw₂F'' : ({w₂} : Finset κ) ∉ Fixed'' := fun h ↦ hw₂_not (Or.inl (Or.inl (Or.inl h)))
  have hw₂K₁ : ({w₂} : Finset κ) ∉ K₁ := fun h ↦ hw₂_not (Or.inl (Or.inl (Or.inr h)))
  have hw₂K₂ : ({w₂} : Finset κ) ∉ K₂ := fun h ↦ hw₂_not (Or.inl (Or.inr h))
  have hw₂D : ({w₂} : Finset κ) ∉ D := fun h ↦ hw₂_not (Or.inr (Or.inl h))
  have hq₂F'' : ({q₂} : Finset κ) ∉ Fixed'' := fun h ↦ hq₂_not (Or.inl (Or.inl (Or.inl h)))
  have hq₂K₁ : ({q₂} : Finset κ) ∉ K₁ := fun h ↦ hq₂_not (Or.inl (Or.inl (Or.inr h)))
  have hq₂K₂ : ({q₂} : Finset κ) ∉ K₂ := fun h ↦ hq₂_not (Or.inl (Or.inr h))
  have hq₂D : ({q₂} : Finset κ) ∉ D := fun h ↦ hq₂_not (Or.inr (Or.inl h))
  -- Common `Z_Base` for Step 1 and Step 2.
  classical
  let Z_extra : PreAbstractSimplicialComplex κ :=
    if τ ∈ ballBoundary D m then
      disjJoin K₂ (disjJoin (point z) (closedStar (ballBoundary D m) τ))
    else ⊥
  let Z_Base : PreAbstractSimplicialComplex κ :=
    Fixed'' ⊔ disjJoin K₁ (disjJoin (point z) (closedStar D τ)) ⊔ Z_extra
  have hZ_Base_def : Z_Base =
      Fixed'' ⊔ disjJoin K₁ (disjJoin (point z) (closedStar D τ)) ⊔ Z_extra := rfl
  have hZ_Base_fin : Z_Base.faces.Finite := by
    refine finite_faces_sup (finite_faces_sup hF''f
      (finite_faces_disjJoin hK₁f
        (finite_faces_disjJoin (finite_faces_point z) (hD.finite_faces.subset closedStar_le)))) ?_
    dsimp only [Z_extra]
    split_ifs
    · exact finite_faces_disjJoin hK₂f (finite_faces_disjJoin (finite_faces_point z)
        ((hD.finite_faces.subset (ballBoundary_le D m)).subset closedStar_le))
    · exact Set.finite_empty
  have hsub_Z : disjJoin K₁ D ⊔ disjJoin K₂ (ballBoundary D m) ≤ Z_Base := by
    refine sup_le ?_ ?_
    · rw [← closedStar_sup_deletion (K := D) (σ := τ), disjJoin_sup_right]
      refine sup_le ?_ ?_
      · exact (disjJoin_mono le_rfl (right_le_disjJoin (point z) _)).trans
          (le_sup_right.trans le_sup_left)
      · exact (disjJoin_mono le_rfl (hD'_eq ▸ le_sup_left : deletion D τ ≤ D')).trans
          (le_sup_left.trans (hsub''.trans (le_sup_left.trans le_sup_left)))
    · by_cases hτb : τ ∈ ballBoundary D m
      · rw [← closedStar_sup_deletion (K := ballBoundary D m) (σ := τ), disjJoin_sup_right]
        refine sup_le ?_ ?_
        · have hZ_eq : Z_extra =
              disjJoin K₂ (disjJoin (point z) (closedStar (ballBoundary D m) τ)) := by
            simp [Z_extra, hτb]
          exact (disjJoin_mono le_rfl (right_le_disjJoin (point z) _)).trans
            (hZ_eq ▸ le_sup_right)
        · have hbdry'_eq : ballBoundary D' m =
              deletion (ballBoundary D m) τ ⊔
                disjJoin (point z)
                  (closedStar (ballBoundary D m) τ ⊓ deletion (ballBoundary D m) τ) := by
            rw [ballBoundary_stellarSubdivision hD.isPure hz]
            exact stellarSubdivision_eq_deletion_sup_disjJoin hτb fun h ↦ hz (ballBoundary_le D m h)
          exact (disjJoin_mono le_rfl (hbdry'_eq ▸ le_sup_left)).trans
            (le_sup_right.trans (hsub''.trans (le_sup_left.trans le_sup_left)))
      · have hbdry'_eq : ballBoundary D' m = ballBoundary D m := by
          rw [ballBoundary_stellarSubdivision hD.isPure hz]
          exact stellarSubdivision_eq_self_of_notMem
            (fun h ↦ hz (ballBoundary_le D m h)) hτne hτb
        exact (disjJoin_mono le_rfl hbdry'_eq.symm.le).trans
          (le_sup_right.trans (hsub''.trans (le_sup_left.trans le_sup_left)))
  have hD_le_Z : D ≤ Z_Base := (right_le_disjJoin K₁ D).trans (le_sup_left.trans hsub_Z)
  have hzBase_not : ∀ v : κ, ({v} : Finset κ) ∉ Fixed'' → ({v} : Finset κ) ∉ K₁ →
      ({v} : Finset κ) ∉ K₂ → ({v} : Finset κ) ∉ D → v ≠ z → ({v} : Finset κ) ∉ Z_Base := by
    rintro v hvF hv1 hv2 hvD hvz ((hF | h1z) | hze)
    · exact hvF hF
    · exact (singleton_mem_disjJoin_iff.mp h1z).elim hv1 fun hzc ↦
        (singleton_mem_disjJoin_iff.mp hzc).elim
          (fun hp ↦ hvz (singleton_inj.mp (mem_point.mp hp)))
          (fun hcs ↦ hvD (closedStar_le hcs))
    · dsimp only [Z_extra] at hze
      split_ifs at hze
      · exact (singleton_mem_disjJoin_iff.mp hze).elim hv2 fun hzc ↦
          (singleton_mem_disjJoin_iff.mp hzc).elim
            (fun hp ↦ hvz (singleton_inj.mp (mem_point.mp hp)))
            (fun hcs ↦ hvD (ballBoundary_le D m (closedStar_le hcs)))
      · exact hze
  have hwZ : ({w} : Finset κ) ∉ Z_Base ⊔ K₁ ⊔ K₂ := fun h ↦
    h.elim (fun h' ↦ h'.elim (hzBase_not w hwF'' hwK₁ hwK₂ hwD hzw.symm) hwK₁) hwK₂
  have hqZ : ({q} : Finset κ) ∉ Z_Base ⊔ K₁ ⊔ K₂ := fun h ↦
    h.elim (fun h' ↦ h'.elim (hzBase_not q hqF'' hqK₁ hqK₂ hqD hzq.symm) hqK₁) hqK₂
  have hτ_Z_LHS : τ ∈ collarLHS D Z_Base K₁ K₂ m w :=
    Or.inl (Or.inl (Or.inl (Or.inr (right_le_disjJoin K₁ _
      (right_le_disjJoin (point z) _ (mem_closedStar.mpr ⟨hτ, by rwa [union_self]⟩))))))
  have hτ_Z_RHS : τ ∈ collarRHS D Z_Base K₁ K₂ m w q :=
    Or.inl (Or.inl (Or.inl (Or.inr (right_le_disjJoin K₁ _
      (right_le_disjJoin (point z) _ (mem_closedStar.mpr ⟨hτ, by rwa [union_self]⟩))))))
  have hw₂_not_Z_LHS : ({w₂} : Finset κ) ∉ collarLHS D Z_Base K₁ K₂ m w :=
    singleton_notMem_collarLHS hD_le_Z (hzBase_not w₂ hw₂F'' hw₂K₁ hw₂K₂ hw₂D hw₂z)
      hw₂K₁ hw₂K₂ hw₂w
  have hw₂_not_Z_RHS : ({w₂} : Finset κ) ∉ collarRHS D Z_Base K₁ K₂ m w q :=
    singleton_notMem_collarRHS hD_le_Z (hzBase_not w₂ hw₂F'' hw₂K₁ hw₂K₂ hw₂D hw₂z)
      hw₂K₁ hw₂K₂ hw₂w hw₂q
  have hse_step2 : StellarEquivalent
      (stellarSubdivision (collarLHS D Z_Base K₁ K₂ m w) τ w₂)
      (stellarSubdivision (collarRHS D Z_Base K₁ K₂ m w q) τ w₂) :=
    (stellarEquivalent_stellarSubdivision hτ_Z_LHS hw₂_not_Z_LHS).symm.trans
      ((inner_ih Z_Base K₁ K₂ w q hZ_Base_fin hK₁f hK₂f hsub_Z hK₁D hK₂D hwZ hqZ hwq).trans
        (stellarEquivalent_stellarSubdivision hτ_Z_RHS hw₂_not_Z_RHS))
  have hzw_mem_LHS : ({z, w} : Finset κ) ∈ collarLHS D' Fixed'' K₁ K₂ m w :=
    Or.inl (Or.inr (right_le_disjJoin K₁ _ (mem_disjJoin_iff.mpr
      (Or.inr (Or.inr ⟨{w}, mem_point.mpr rfl, {z}, hz_D', by rw [singleton_union, pair_comm]⟩)))))
  have hw₂_not_LHS' : ({w₂} : Finset κ) ∉ collarLHS D' Fixed'' K₁ K₂ m w :=
    singleton_notMem_collarLHS hD'_le_F'' hw₂F'' hw₂K₁ hw₂K₂ hw₂w
  have hzw_not_F'' : ({z, w} : Finset κ) ∉ Fixed'' :=
    fun h ↦ hwF'' (singleton_mem_of_mem h (mem_insert_of_mem (mem_singleton_self w)))
  have hzq_not_F'' : ({z, q} : Finset κ) ∉ Fixed'' :=
    fun h ↦ hqF'' (singleton_mem_of_mem h (mem_insert_of_mem (mem_singleton_self q)))
  have hτK₁ : simplex τ ⊓ K₁ = ⊥ := inf_eq_bot_mono hτ_le_D le_rfl (inf_eq_bot_symm hK₁D)
  have hτK₂ : simplex τ ⊓ K₂ = ⊥ := inf_eq_bot_mono hτ_le_D le_rfl (inf_eq_bot_symm hK₂D)
  have hτ_pw : simplex τ ⊓ point w = ⊥ :=
    inf_eq_bot_symm (point_inf_eq_bot_iff.mpr fun h ↦ hwD (hτ_le_D h))
  have hτ_pq : simplex τ ⊓ point q = ⊥ :=
    inf_eq_bot_symm (point_inf_eq_bot_iff.mpr fun h ↦ hqD (hτ_le_D h))
  have hτ_pqw : simplex τ ⊓ simplex {q, w} = ⊥ := by
    rw [← disjJoin_point_point, inf_comm, disjJoin_inf_eq_bot_iff]
    exact ⟨inf_eq_bot_symm hτ_pq, inf_eq_bot_symm hτ_pw⟩
  have hK₁_E : K₁ ⊓ E = ⊥ := inf_eq_bot_mono le_rfl hE_le_D hK₁D
  have hK₂_bdry : K₂ ⊓ ballBoundary D m = ⊥ := inf_eq_bot_mono le_rfl (ballBoundary_le D m) hK₂D
  have hsd_K₁zcs : stellarSubdivision (disjJoin K₁ (disjJoin (point z) (closedStar D τ))) τ w₂ =
      disjJoin K₁ (disjJoin (point z) (disjJoin (point w₂) E)) := by
    rw [stellarSubdivision_cone_point hτ closedStar_le hK₁D hzK₁ hz hw₂K₁ hw₂z,
      stellarSubdivision_closedStar_self hτ hw₂D]
  have hsd_K₁wD : stellarSubdivision (disjJoin K₁ (disjJoin (point w) D)) τ w₂ =
      disjJoin K₁ (disjJoin (point w) (deletion D τ ⊔ disjJoin (point w₂) E)) := by
    rw [stellarSubdivision_cone_point hτ le_rfl hK₁D hwK₁ hwD hw₂K₁ hw₂w,
      stellarSubdivision_eq_deletion_sup_disjJoin hτ hw₂D]
  have hsd_K₁qD : stellarSubdivision (disjJoin K₁ (disjJoin (point q) D)) τ w₂ =
      disjJoin K₁ (disjJoin (point q) (deletion D τ ⊔ disjJoin (point w₂) E)) := by
    rw [stellarSubdivision_cone_point hτ le_rfl hK₁D hqK₁ hqD hw₂K₁ hw₂q,
      stellarSubdivision_eq_deletion_sup_disjJoin hτ hw₂D]
  have hnot_delE : ∀ v : κ, ({v} : Finset κ) ∉ K₁ → ({v} : Finset κ) ∉ D →
      ({v} : Finset κ) ∉ K₁ ⊔ deletion D τ ⊔ E :=
    fun _ hv1 hvD h ↦ h.elim (fun h' ↦ h'.elim hv1 fun hd ↦ hvD (deletion_le hd))
      fun hE ↦ hvD (hE_le_D hE)
  have hzq_mem_RHS : ({z, q} : Finset κ) ∈ collarRHS D' Fixed'' K₁ K₂ m w q :=
    Or.inl (Or.inr (right_le_disjJoin K₁ _ (Or.inl (mem_disjJoin_iff.mpr
      (Or.inr (Or.inr ⟨{q}, mem_point.mpr rfl, {z}, hz_D', by rw [singleton_union, pair_comm]⟩))))))
  have hw₂_not_RHS' : ({w₂} : Finset κ) ∉ collarRHS D' Fixed'' K₁ K₂ m w q :=
    singleton_notMem_collarRHS hD'_le_F'' hw₂F'' hw₂K₁ hw₂K₂ hw₂w hw₂q
  -- Split into Step 4 (`τ ∈ ballBoundary D m`) and Step 3 (`τ ∉ ballBoundary D m`).
  by_cases hτb : τ ∈ ballBoundary D m
  · -- Step 4: `τ ∈ ballBoundary D m` (`m ≥ 1`).
    have hm : 1 ≤ m := by
      by_contra hm0
      have h0 : m = 0 := by omega
      exact (h0 ▸ hτb : τ ∈ ballBoundary D 0)
    let bdryD := ballBoundary D m
    let bdryE := closedStar bdryD τ ⊓ deletion bdryD τ
    have hz_bdryD : ({z} : Finset κ) ∉ bdryD := fun h ↦ hz (ballBoundary_le D m h)
    have hbdry'_eq : ballBoundary D' m = deletion bdryD τ ⊔ disjJoin (point z) bdryE := by
      rw [ballBoundary_stellarSubdivision hD.isPure hz]
      exact stellarSubdivision_eq_deletion_sup_disjJoin hτb hz_bdryD
    have hZ_eq : Z_extra = disjJoin K₂ (disjJoin (point z) (closedStar bdryD τ)) := by
      simp [Z_extra, bdryD, hτb]
    have hK₂_bdryE : K₂ ⊓ bdryE = ⊥ :=
      inf_eq_bot_mono le_rfl (inf_le_right.trans deletion_le) hK₂_bdry
    have hnot_delb : ∀ v : κ, ({v} : Finset κ) ∉ K₂ → ({v} : Finset κ) ∉ D →
        ({v} : Finset κ) ∉ K₂ ⊔ deletion bdryD τ ⊔ bdryE :=
      fun _ hv2 hvD h ↦ h.elim
        (fun h' ↦ h'.elim hv2 fun hd ↦ hvD (ballBoundary_le D m (deletion_le hd)))
        fun hbe ↦ hvD (ballBoundary_le D m (deletion_le (mem_inf.mp hbe).2))
    have hsd_K₂zcs : stellarSubdivision
          (disjJoin K₂ (disjJoin (point z) (closedStar bdryD τ))) τ w₂ =
        disjJoin K₂ (disjJoin (point z) (disjJoin (point w₂) bdryE)) := by
      rw [stellarSubdivision_cone_point hτb closedStar_le hK₂_bdry hzK₂ hz_bdryD hw₂K₂ hw₂z,
        stellarSubdivision_closedStar_self hτb fun h ↦ hw₂D (ballBoundary_le D m h)]
    have hsd_K₂wb : stellarSubdivision (disjJoin K₂ (disjJoin (point w) bdryD)) τ w₂ =
        disjJoin K₂ (disjJoin (point w) (deletion bdryD τ ⊔ disjJoin (point w₂) bdryE)) := by
      rw [stellarSubdivision_cone_point hτb le_rfl hK₂_bdry hwK₂
          (fun h ↦ hwD (ballBoundary_le D m h)) hw₂K₂ hw₂w,
        stellarSubdivision_eq_deletion_sup_disjJoin hτb fun h ↦ hw₂D (ballBoundary_le D m h)]
    have hsd_K₁qwb : stellarSubdivision (disjJoin K₁ (disjJoin (simplex {q, w}) bdryD)) τ w₂ =
        disjJoin K₁ (disjJoin (simplex {q, w}) (deletion bdryD τ ⊔ disjJoin (point w₂) bdryE)) := by
      have hqw_D : simplex {q, w} ⊓ D = ⊥ := by
        rw [← disjJoin_point_point, disjJoin_inf_eq_bot_iff]
        exact ⟨point_inf_eq_bot_iff.mpr hqD, point_inf_eq_bot_iff.mpr hwD⟩
      have hK₁_qw : K₁ ⊓ simplex {q, w} = ⊥ := by
        rw [← disjJoin_point_point, inf_comm, disjJoin_inf_eq_bot_iff]
        exact ⟨point_inf_eq_bot_iff.mpr hqK₁, point_inf_eq_bot_iff.mpr hwK₁⟩
      rw [stellarSubdivision_cone_disjJoin hτ (ballBoundary_le D m) hK₁D hqw_D hK₁_qw hw₂K₁
          (by simp [hw₂q, hw₂w]),
        stellarSubdivision_eq_deletion_sup_disjJoin hτb fun h ↦ hw₂D (ballBoundary_le D m h)]
    have hStep1_eq : stellarSubdivision (collarLHS D' Fixed'' K₁ K₂ m w) {z, w} w₂ =
        stellarSubdivision (collarLHS D Z_Base K₁ K₂ m w) τ w₂ := by
      rw [collarLHS, collarLHS, hZ_Base_def, hZ_eq, hbdry'_eq, hD'_eq,
        stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw₂F'' (insert_nonempty z {w}) hzw_not_F'',
        stellarSubdivision_pair_cone_decomp hK₁_E hzw
          (hnot_delE z hzK₁ hz) (hnot_delE w hwK₁ hwD) (hnot_delE w₂ hw₂K₁ hw₂D) hw₂z hw₂w,
        stellarSubdivision_pair_cone_decomp hK₂_bdryE hzw
          (hnot_delb z hzK₂ hz) (hnot_delb w hwK₂ hwD) (hnot_delb w₂ hw₂K₂ hw₂D) hw₂z hw₂w,
        stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_sup, stellarSubdivision_eq_self_of_notMem hw₂F'' hτne hτ_not_F'',
        hsd_K₁zcs, hsd_K₂zcs, hsd_K₁wD, hsd_K₂wb]
      ac_rfl
    -- Identify `E = link D' {z}` as an `(m - 1)`-ball with `ballBoundary E (m - 1) = bdryE`.
    have hDp_ball : IsCombinatorialBall D' m := hD.stellarSubdivision hτ hz
    have hlink_D' : link D' {z} = E := link_stellarSubdivision_singleton hz
    have hz_bdry' : ({z} : Finset κ) ∈ D'.pseudomanifoldBoundary m := by
      rw [pseudomanifoldBoundary_stellarSubdivision hm hD.isPure hz]
      exact singleton_mem_stellarSubdivision_iff.mpr
        (by rwa [← ballBoundary_of_ne_zero D (by omega)])
    have hE_ball : IsCombinatorialBall E (m - 1) := by
      rw [← hlink_D']
      have hDp_man := hDp_ball.isCombinatorialManifold
      have hiff := mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link
        hDp_man hm hz_D' (by simp [hm])
      simpa using hiff.mp hz_bdry'
    have hbdryE_eq : ballBoundary E (m - 1) = bdryE := by
      have hlink_bdry : link (D'.pseudomanifoldBoundary m) {z} = bdryE := by
        rw [pseudomanifoldBoundary_stellarSubdivision hm hD.isPure hz,
          ← ballBoundary_of_ne_zero D (by omega)]
        exact link_stellarSubdivision_singleton hz_bdryD
      rcases eq_or_lt_of_le hm with rfl | hm2
      · rw [Nat.sub_self, ballBoundary_zero, ← hlink_bdry]
        exact (((isPure_pseudomanifoldBoundary D' le_rfl).link_eq_bot_iff hz_bdry').mpr
          (card_singleton z)).symm
      · have hz_card : ({z} : Finset κ).card + 1 ≤ m := by
          rw [card_singleton]
          omega
        rw [ballBoundary_of_ne_zero E (by omega), ← hlink_D', ← card_singleton z,
          ← link_pseudomanifoldBoundary_eq D' hz_card, hlink_bdry]
    -- Outer IH setup on `E`.
    let K₁_next := disjJoin K₁ (point z ⊔ point q)
    let K₂_next := disjJoin K₁ (simplex {q, w}) ⊔ disjJoin K₂ (point z ⊔ point w)
    let Fixed_core := Fixed'' ⊔ disjJoin K₁ (disjJoin (point q) (deletion D τ)) ⊔
      disjJoin K₁ (disjJoin (simplex {q, w}) (deletion bdryD τ)) ⊔
      disjJoin K₂ (disjJoin (point w) (deletion bdryD τ))
    have hMid_eq : stellarSubdivision (collarRHS D Z_Base K₁ K₂ m w q) τ w₂ =
        collarLHS E Fixed_core K₁_next K₂_next (m - 1) w₂ := by
      rw [collarRHS, hZ_Base_def, hZ_eq, disjJoin_sup_right K₁,
        stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw₂F'' hτne hτ_not_F'',
        hsd_K₁zcs, hsd_K₂zcs, hsd_K₁qD, hsd_K₁qwb, hsd_K₂wb,
        collarLHS, hbdryE_eq]
      simp only [Fixed_core, K₁_next, K₂_next, disjJoin_sup_left, disjJoin_sup_right,
        disjJoin_assoc]
      ac_rfl
    have hRHS_sub2_eq :
        stellarSubdivision
          (stellarSubdivision (collarRHS D' Fixed'' K₁ K₂ m w q) {z, w} w₂) {z, q} q₂ =
        collarRHS E Fixed_core K₁_next K₂_next (m - 1) w₂ q₂ := by
      have hw_not_qD' : ({w} : Finset κ) ∉ disjJoin K₁ (disjJoin (point q) D') := by
        rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
        exact fun h ↦ h.elim hwK₁ fun h' ↦ h'.elim hwq fun hd ↦ hwF'' (hD'_le_F'' hd)
      have hzw_not_qD' : ({z, w} : Finset κ) ∉ disjJoin K₁ (disjJoin (point q) D') :=
        fun h ↦ hw_not_qD' (singleton_mem_of_mem h (mem_insert_of_mem (mem_singleton_self w)))
      have hw₂_not_qD' : ({w₂} : Finset κ) ∉ disjJoin K₁ (disjJoin (point q) D') := by
        rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
        exact fun h ↦ h.elim hw₂K₁ fun h' ↦ h'.elim hw₂q
          fun hd ↦ hw₂F'' (hD'_le_F'' hd)
      -- Compute the `K₁ * {q, w} * bdryD'` double subdivision separately.
      have hqw_double :
          stellarSubdivision
            (stellarSubdivision
              (disjJoin K₁ (disjJoin (simplex {q, w}) (ballBoundary D' m))) {z, w} w₂)
            {z, q} q₂ =
          disjJoin K₁ (disjJoin (simplex {q, w}) (deletion bdryD τ)) ⊔
            disjJoin K₁_next (disjJoin (simplex {q₂, w₂}) bdryE) ⊔
            disjJoin (disjJoin K₁ (simplex {q, w})) (disjJoin (point w₂) bdryE) := by
        have hnot_qwdel : ∀ v : κ, ({v} : Finset κ) ∉ K₁ → v ≠ q → v ≠ w →
            ({v} : Finset κ) ∉ bdryD →
            ({v} : Finset κ) ∉ disjJoin K₁ (disjJoin (simplex {q, w}) (deletion bdryD τ)) :=
          fun v hv1 hvq hvw hvb h ↦ by
            rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, singleton_mem_simplex,
              mem_insert, mem_singleton] at h
            exact h.elim hv1 fun h' ↦ h'.elim (fun h'' ↦ h''.elim hvq hvw)
              (fun hd ↦ hvb (deletion_le hd))
        have hz_not_qwdel := hnot_qwdel z hzK₁ hzq hzw hz_bdryD
        have hw₂_not_qwdel := hnot_qwdel w₂ hw₂K₁ hw₂q hw₂w fun h ↦ hw₂D (ballBoundary_le D m h)
        have hq₂_not_qwdel := hnot_qwdel q₂ hq₂K₁ hq₂q hq₂w fun h ↦ hq₂D (ballBoundary_le D m h)
        have hqwu_eq : disjJoin (simplex {q, w}) (point z) = simplex {z, q, w} := by
          rw [disjJoin_comm, disjJoin_point_simplex]
        have hK₁_bE : K₁ ⊓ bdryE = ⊥ :=
          inf_eq_bot_mono le_rfl
            (inf_le_right.trans (deletion_le.trans (ballBoundary_le D m))) hK₁D
        have h2_dis : simplex ({z, q, w} : Finset κ) ⊓ bdryE = ⊥ := by
          rw [← hqwu_eq, disjJoin_inf_eq_bot_iff, ← disjJoin_point_point, disjJoin_inf_eq_bot_iff]
          exact ⟨⟨point_inf_eq_bot_iff.mpr
              fun h ↦ hqD (ballBoundary_le D m (deletion_le (mem_inf.mp h).2)),
            point_inf_eq_bot_iff.mpr
              fun h ↦ hwD (ballBoundary_le D m (deletion_le (mem_inf.mp h).2))⟩,
            point_inf_eq_bot_iff.mpr fun h ↦ hz_bdryD (deletion_le (mem_inf.mp h).2)⟩
        have h1_dis : K₁ ⊓ disjJoin (simplex {z, q, w}) bdryE = ⊥ := by
          rw [inf_comm, disjJoin_inf_eq_bot_iff, ← hqwu_eq, disjJoin_inf_eq_bot_iff,
            ← disjJoin_point_point, disjJoin_inf_eq_bot_iff]
          exact ⟨⟨⟨point_inf_eq_bot_iff.mpr hqK₁, point_inf_eq_bot_iff.mpr hwK₁⟩,
            point_inf_eq_bot_iff.mpr hzK₁⟩, inf_eq_bot_symm hK₁_bE⟩
        have hzw_K₁ : simplex ({z, w} : Finset κ) ⊓ K₁ = ⊥ := by
          rw [← disjJoin_point_point, disjJoin_inf_eq_bot_iff]
          exact ⟨point_inf_eq_bot_iff.mpr hzK₁, point_inf_eq_bot_iff.mpr hwK₁⟩
        have hzq_K₁ : simplex ({z, q} : Finset κ) ⊓ K₁ = ⊥ := by
          rw [← disjJoin_point_point, disjJoin_inf_eq_bot_iff]
          exact ⟨point_inf_eq_bot_iff.mpr hzK₁, point_inf_eq_bot_iff.mpr hqK₁⟩
        have hzw_bE : simplex ({z, w} : Finset κ) ⊓ bdryE = ⊥ :=
          inf_eq_bot_mono (simplex_mono (by simp)) le_rfl h2_dis
        have hzq_bE : simplex ({z, q} : Finset κ) ⊓ bdryE = ⊥ :=
          inf_eq_bot_mono (simplex_mono (by simp)) le_rfl h2_dis
        have h1_dis' : K₁ ⊓ disjJoin (stellarSubdivision (simplex {z, q, w}) {z, w} w₂) bdryE =
            ⊥ := by
          rw [inf_comm, disjJoin_inf_eq_bot_iff]
          refine ⟨inf_eq_bot_iff_forall_singleton.mpr fun x hxsd hxK₁ ↦ ?_, inf_eq_bot_symm hK₁_bE⟩
          by_cases hxw₂ : x = w₂
          · exact hw₂K₁ (hxw₂ ▸ hxK₁)
          · have htri := singleton_mem_simplex.mp
              ((mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using hxw₂)).mp hxsd).1
            exact (mem_insert.mp htri).elim (fun e ↦ hzK₁ (e ▸ hxK₁)) fun hqw_x ↦
              (mem_insert.mp hqw_x).elim (fun e ↦ hqK₁ (e ▸ hxK₁))
                (fun e ↦ hwK₁ (mem_singleton.mp e ▸ hxK₁))
        have h2_dis' : stellarSubdivision (simplex {z, q, w}) {z, w} w₂ ⊓ bdryE = ⊥ :=
          inf_eq_bot_iff_forall_singleton.mpr fun x hxsd hxbE ↦ by
            by_cases hxw₂ : x = w₂
            · exact hw₂D (ballBoundary_le D m (deletion_le (mem_inf.mp (hxw₂ ▸ hxbE)).2))
            · exact inf_eq_bot_iff_forall_singleton.mp h2_dis x
                ((mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using hxw₂)).mp hxsd).1
                hxbE
        rw [hbdry'_eq, disjJoin_sup_right (simplex {q, w}), disjJoin_sup_right K₁,
          ← disjJoin_assoc (simplex {q, w}) (point z) bdryE, hqwu_eq,
          stellarSubdivision_sup,
          stellarSubdivision_eq_self_of_notMem hw₂_not_qwdel (insert_nonempty z {w})
            (fun h ↦ hz_not_qwdel (singleton_mem_of_mem h (mem_insert_self z {w}))),
          stellarSubdivision_disjJoin_right h1_dis (insert_nonempty z {w}) hzw_K₁ hw₂K₁,
          stellarSubdivision_disjJoin_left h2_dis (insert_nonempty z {w}) hzw_bE
            (fun h ↦ hw₂D (ballBoundary_le D m (deletion_le (mem_inf.mp h).2))),
          stellarSubdivision_sup,
          stellarSubdivision_eq_self_of_notMem hq₂_not_qwdel (insert_nonempty z {q})
            (fun h ↦ hz_not_qwdel (singleton_mem_of_mem h (mem_insert_self z {q}))),
          stellarSubdivision_disjJoin_right h1_dis' (insert_nonempty z {q}) hzq_K₁ hq₂K₁,
          stellarSubdivision_disjJoin_left h2_dis' (insert_nonempty z {q}) hzq_bE
            (fun h ↦ hq₂D (ballBoundary_le D m (deletion_le (mem_inf.mp h).2))),
          stellarSubdivision_simplex_triple hzq hzw hwq.symm
            (by simp [hw₂z, hw₂q, hw₂w]) (by simp [hq₂z, hq₂q, hq₂w, hw₂q₂.symm]),
          disjJoin_sup_left, disjJoin_sup_right K₁,
          disjJoin_assoc (point z ⊔ point q), disjJoin_assoc K₁ (point z ⊔ point q),
          disjJoin_assoc (simplex {q, w}), disjJoin_assoc K₁ (simplex {q, w}), ← sup_assoc]
      have hnot_K₂side : ∀ v : κ, ({v} : Finset κ) ∉ K₂ → v ≠ w → v ≠ z → v ≠ w₂ →
          ({v} : Finset κ) ∉ D → ({v} : Finset κ) ∉
            disjJoin K₂ (disjJoin (point w) (deletion bdryD τ ⊔ disjJoin (point w₂) bdryE)) ⊔
              disjJoin K₂ (disjJoin (point z) (disjJoin (point w₂) bdryE)) := by
        intro v hv2 hvw hvz hvw₂ hvD h
        simp only [mem_sup, singleton_mem_disjJoin_iff, mem_point, singleton_inj] at h
        rcases h with (h2 | hqw' | (hd | (hw₂' | hbe))) | (h2 | hqz' | (hw₂' | hbe))
        · exact hv2 h2
        · exact hvw hqw'
        · exact hvD (ballBoundary_le D m (deletion_le hd))
        · exact hvw₂ hw₂'
        · exact hvD (ballBoundary_le D m (deletion_le (mem_inf.mp hbe).2))
        · exact hv2 h2
        · exact hvz hqz'
        · exact hvw₂ hw₂'
        · exact hvD (ballBoundary_le D m (deletion_le (mem_inf.mp hbe).2))
      have hq_not_K₂side := hnot_K₂side q hqK₂ hwq.symm hzq.symm hw₂q.symm hqD
      have hq₂_not_K₂side := hnot_K₂side q₂ hq₂K₂ hq₂w hq₂z hw₂q₂.symm hq₂D
      rw [collarRHS, disjJoin_sup_right K₁, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw₂F'' (insert_nonempty z {w}) hzw_not_F'',
        stellarSubdivision_eq_self_of_notMem hq₂F'' (insert_nonempty z {q}) hzq_not_F'',
        stellarSubdivision_eq_self_of_notMem hw₂_not_qD' (insert_nonempty z {w}) hzw_not_qD',
        hqw_double,
        hbdry'_eq, hD'_eq,
        stellarSubdivision_pair_cone_decomp hK₁_E hzq
          (hnot_delE z hzK₁ hz) (hnot_delE q hqK₁ hqD) (hnot_delE q₂ hq₂K₁ hq₂D) hq₂z hq₂q,
        stellarSubdivision_pair_cone_decomp hK₂_bdryE hzw
          (hnot_delb z hzK₂ hz) (hnot_delb w hwK₂ hwD) (hnot_delb w₂ hw₂K₂ hw₂D) hw₂z hw₂w,
        stellarSubdivision_eq_self_of_notMem hq₂_not_K₂side (insert_nonempty z {q})
          (fun h ↦ hq_not_K₂side
            (singleton_mem_of_mem h (mem_insert_of_mem (mem_singleton_self q)))),
        collarRHS, hbdryE_eq]
      simp only [Fixed_core, K₁_next, K₂_next, disjJoin_sup_left, disjJoin_sup_right,
        disjJoin_assoc]
      ac_rfl
    -- Verify outer IH hypotheses for `E`.
    have hFixed_core_fin : Fixed_core.faces.Finite :=
      finite_faces_sup (finite_faces_sup (finite_faces_sup hF''f
        (finite_faces_disjJoin hK₁f (finite_faces_disjJoin (finite_faces_point q)
          (hD.finite_faces.subset deletion_le))))
        (finite_faces_disjJoin hK₁f (finite_faces_disjJoin (finite_faces_simplex {q, w})
          ((hD.finite_faces.subset (ballBoundary_le D m)).subset deletion_le))))
        (finite_faces_disjJoin hK₂f (finite_faces_disjJoin (finite_faces_point w)
          ((hD.finite_faces.subset (ballBoundary_le D m)).subset deletion_le)))
    have hK₁_next_fin : K₁_next.faces.Finite :=
      finite_faces_disjJoin hK₁f (finite_faces_sup (finite_faces_point z) (finite_faces_point q))
    have hK₂_next_fin : K₂_next.faces.Finite :=
      finite_faces_sup (finite_faces_disjJoin hK₁f (finite_faces_simplex {q, w}))
        (finite_faces_disjJoin hK₂f
          (finite_faces_sup (finite_faces_point z) (finite_faces_point w)))
    have hsub_E : disjJoin K₁_next E ⊔ disjJoin K₂_next (ballBoundary E (m - 1)) ≤ Fixed_core := by
      rw [hbdryE_eq]
      refine sup_le ?_ ?_
      · simp only [K₁_next, disjJoin_assoc, disjJoin_sup_left, disjJoin_sup_right]
        refine sup_le ?_ ?_
        · exact (disjJoin_mono le_rfl (hD'_eq ▸ le_sup_right)).trans
            (le_sup_left.trans (hsub''.trans ((le_sup_left.trans le_sup_left).trans le_sup_left)))
        · exact (disjJoin_mono le_rfl (disjJoin_mono le_rfl hE_le_del)).trans
            ((le_sup_right.trans le_sup_left).trans le_sup_left)
      · simp only [K₂_next, disjJoin_sup_left, disjJoin_assoc, disjJoin_sup_right]
        refine sup_le ?_ (sup_le ?_ ?_)
        · exact (disjJoin_mono le_rfl (disjJoin_mono le_rfl inf_le_right)).trans
            (le_sup_right.trans le_sup_left)
        · exact (disjJoin_mono le_rfl (hbdry'_eq ▸ le_sup_right)).trans
            (le_sup_right.trans (hsub''.trans ((le_sup_left.trans le_sup_left).trans le_sup_left)))
        · exact (disjJoin_mono le_rfl (disjJoin_mono le_rfl inf_le_right)).trans le_sup_right
    have hK₁_next_E : K₁_next ⊓ E = ⊥ := by
      rw [disjJoin_inf_eq_bot_iff, sup_inf_eq_bot_iff]
      exact ⟨hK₁_E, point_inf_eq_bot_iff.mpr fun h ↦ hz (hE_le_D h),
        point_inf_eq_bot_iff.mpr fun h ↦ hqD (hE_le_D h)⟩
    have hK₂_next_E : K₂_next ⊓ E = ⊥ := by
      rw [sup_inf_eq_bot_iff, disjJoin_inf_eq_bot_iff, disjJoin_inf_eq_bot_iff,
        ← disjJoin_point_point, disjJoin_inf_eq_bot_iff, sup_inf_eq_bot_iff]
      exact ⟨⟨hK₁_E, point_inf_eq_bot_iff.mpr fun h ↦ hqD (hE_le_D h),
          point_inf_eq_bot_iff.mpr fun h ↦ hwD (hE_le_D h)⟩,
        inf_eq_bot_mono le_rfl hE_le_D hK₂D,
        point_inf_eq_bot_iff.mpr fun h ↦ hz (hE_le_D h),
        point_inf_eq_bot_iff.mpr fun h ↦ hwD (hE_le_D h)⟩
    have hv_not_E_ctx : ∀ v : κ, ({v} : Finset κ) ∉ Fixed'' → ({v} : Finset κ) ∉ K₁ →
        ({v} : Finset κ) ∉ K₂ → ({v} : Finset κ) ∉ D → v ≠ z → v ≠ w → v ≠ q →
        ({v} : Finset κ) ∉ Fixed_core ⊔ K₁_next ⊔ K₂_next := by
      intro v hvF hv1 hv2 hvD hvz hvw hvq
      simp only [Fixed_core, K₁_next, K₂_next, mem_sup, singleton_mem_disjJoin_iff, mem_point,
        singleton_mem_simplex, mem_insert, mem_singleton, singleton_inj]
      rintro ((((((hF | (h1 | hq' | hd)) | (h1 | (hq' | hw') | hd)) | (h2 | hw' | hd)) |
          (h1 | (hz' | hq'))) | ((h1 | (hq' | hw')) | (h2 | (hz' | hw')))))
      · exact hvF hF
      · exact hv1 h1
      · exact hvq hq'
      · exact hvD (deletion_le hd)
      · exact hv1 h1
      · exact hvq hq'
      · exact hvw hw'
      · exact hvD (ballBoundary_le D m (deletion_le hd))
      · exact hv2 h2
      · exact hvw hw'
      · exact hvD (ballBoundary_le D m (deletion_le hd))
      · exact hv1 h1
      · exact hvz hz'
      · exact hvq hq'
      · exact hv1 h1
      · exact hvq hq'
      · exact hvw hw'
      · exact hv2 h2
      · exact hvz hz'
      · exact hvw hw'
    have hse_E := outer_ih (m - 1) (by omega) E hE_ball Fixed_core K₁_next K₂_next w₂ q₂
      hFixed_core_fin hK₁_next_fin hK₂_next_fin hsub_E hK₁_next_E hK₂_next_E
      (hv_not_E_ctx w₂ hw₂F'' hw₂K₁ hw₂K₂ hw₂D hw₂z hw₂w hw₂q)
      (hv_not_E_ctx q₂ hq₂F'' hq₂K₁ hq₂K₂ hq₂D hq₂z hq₂w hq₂q) hw₂q₂
    have hzw_mem_RHS : ({z, w} : Finset κ) ∈ collarRHS D' Fixed'' K₁ K₂ m w q := by
      refine Or.inl (Or.inr (right_le_disjJoin K₁ _ (Or.inr ?_)))
      refine mem_disjJoin_iff.mpr (Or.inr (Or.inr ⟨{w},
        mem_simplex.mpr ⟨singleton_nonempty w, by simp⟩, {z}, ?_, ?_⟩))
      · rwa [ballBoundary_of_ne_zero D' (by omega)]
      · rw [singleton_union, pair_comm]
    have hzq_mem_RHS_sub1 : ({z, q} : Finset κ) ∈
        stellarSubdivision (collarRHS D' Fixed'' K₁ K₂ m w q) {z, w} w₂ := by
      refine (mem_stellarSubdivision_iff_of_notMem (by simp [hw₂z, hw₂q])).mpr
        ⟨hzq_mem_RHS, fun hsub ↦ ?_⟩
      have hw_in : w ∈ ({z, q} : Finset κ) := hsub (mem_insert_of_mem (mem_singleton_self w))
      exact (mem_insert.mp hw_in).elim hzw.symm (fun h ↦ hwq (mem_singleton.mp h))
    have hq₂_not_RHS_sub1 : ({q₂} : Finset κ) ∉
        stellarSubdivision (collarRHS D' Fixed'' K₁ K₂ m w q) {z, w} w₂ := by
      rw [mem_stellarSubdivision_iff_of_notMem (by simp [hw₂q₂])]
      exact fun h ↦ singleton_notMem_collarRHS hD'_le_F'' hq₂F'' hq₂K₁ hq₂K₂ hq₂w hq₂q h.1
    have hRHS_moves : StellarEquivalent (collarRHS D' Fixed'' K₁ K₂ m w q)
        (collarRHS E Fixed_core K₁_next K₂_next (m - 1) w₂ q₂) :=
      (stellarEquivalent_stellarSubdivision hzw_mem_RHS hw₂_not_RHS').trans
        (hRHS_sub2_eq ▸ stellarEquivalent_stellarSubdivision hzq_mem_RHS_sub1 hq₂_not_RHS_sub1)
    exact (hStep1_eq ▸ stellarEquivalent_stellarSubdivision hzw_mem_LHS hw₂_not_LHS').trans
      (hse_step2.trans ((hMid_eq ▸ hse_E).trans hRHS_moves.symm))
  · -- Step 3: `τ ∉ ballBoundary D m`.
    have hbdry'_eq : ballBoundary D' m = ballBoundary D m := by
      rw [ballBoundary_stellarSubdivision hD.isPure hz]
      exact stellarSubdivision_eq_self_of_notMem (fun h ↦ hz (ballBoundary_le D m h)) hτne hτb
    have hZ_eq : Z_extra = ⊥ := by simp [Z_extra, hτb]
    have hz_not_bdry : ({z} : Finset κ) ∉ ballBoundary D m :=
      fun h ↦ hz (ballBoundary_le D m h)
    have hτ_not_K₂wb : τ ∉ disjJoin K₂ (disjJoin (point w) (ballBoundary D m)) :=
      notMem_disjJoin_of_inf_eq_bot hτne hτK₂
        (notMem_disjJoin_of_inf_eq_bot hτne hτ_pw hτb)
    have hτ_not_K₁qwb : τ ∉ disjJoin K₁ (disjJoin (simplex {q, w}) (ballBoundary D m)) :=
      notMem_disjJoin_of_inf_eq_bot hτne hτK₁
        (notMem_disjJoin_of_inf_eq_bot hτne hτ_pqw hτb)
    have hz_not_K₂wb : ({z} : Finset κ) ∉ disjJoin K₂ (disjJoin (point w) (ballBoundary D m)) := by
      rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
      exact fun h ↦ h.elim hzK₂ (fun h' ↦ h'.elim hzw hz_not_bdry)
    have hz_not_K₁qwb : ({z} : Finset κ) ∉
        disjJoin K₁ (disjJoin (simplex {q, w}) (ballBoundary D m)) := by
      rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, singleton_mem_simplex,
        mem_insert, mem_singleton]
      exact fun h ↦ h.elim hzK₁ (fun h' ↦ h'.elim (fun h'' ↦ h''.elim hzq hzw) hz_not_bdry)
    have hw₂_not_K₂wb : ({w₂} : Finset κ) ∉
        disjJoin K₂ (disjJoin (point w) (ballBoundary D m)) := by
      rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
      exact fun h ↦ h.elim hw₂K₂ (fun h' ↦ h'.elim hw₂w fun hb ↦ hw₂D (ballBoundary_le D m hb))
    have hw₂_not_K₁qwb : ({w₂} : Finset κ) ∉
        disjJoin K₁ (disjJoin (simplex {q, w}) (ballBoundary D m)) := by
      rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, singleton_mem_simplex,
        mem_insert, mem_singleton]
      exact fun h ↦ h.elim hw₂K₁ (fun h' ↦ h'.elim (fun h'' ↦ h''.elim hw₂q hw₂w)
        fun hb ↦ hw₂D (ballBoundary_le D m hb))
    have hStep1_eq : stellarSubdivision (collarLHS D' Fixed'' K₁ K₂ m w) {z, w} w₂ =
        stellarSubdivision (collarLHS D Z_Base K₁ K₂ m w) τ w₂ := by
      rw [collarLHS, collarLHS, hZ_Base_def, hZ_eq, sup_bot_eq, hbdry'_eq, hD'_eq,
        stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw₂F'' (insert_nonempty z {w}) hzw_not_F'',
        stellarSubdivision_pair_cone_decomp hK₁_E hzw
          (hnot_delE z hzK₁ hz) (hnot_delE w hwK₁ hwD) (hnot_delE w₂ hw₂K₁ hw₂D) hw₂z hw₂w,
        stellarSubdivision_eq_self_of_notMem hw₂_not_K₂wb (insert_nonempty z {w})
          (fun h ↦ hz_not_K₂wb (singleton_mem_of_mem h (mem_insert_self z {w}))),
        stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw₂F'' hτne hτ_not_F'',
        hsd_K₁zcs, hsd_K₁wD,
        stellarSubdivision_eq_self_of_notMem hw₂_not_K₂wb hτne hτ_not_K₂wb]
      ac_rfl
    have hStep3_eq : stellarSubdivision (collarRHS D Z_Base K₁ K₂ m w q) τ w₂ =
        stellarSubdivision (collarRHS D' Fixed'' K₁ K₂ m w q) {z, q} w₂ := by
      rw [collarRHS, collarRHS, hZ_Base_def, hZ_eq, sup_bot_eq, hbdry'_eq, hD'_eq,
        disjJoin_sup_right K₁, disjJoin_sup_right K₁,
        stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw₂F'' hτne hτ_not_F'',
        hsd_K₁zcs, hsd_K₁qD,
        stellarSubdivision_eq_self_of_notMem hw₂_not_K₁qwb hτne hτ_not_K₁qwb,
        stellarSubdivision_eq_self_of_notMem hw₂_not_K₂wb hτne hτ_not_K₂wb,
        stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw₂F'' (insert_nonempty z {q}) hzq_not_F'',
        stellarSubdivision_pair_cone_decomp hK₁_E hzq
          (hnot_delE z hzK₁ hz) (hnot_delE q hqK₁ hqD) (hnot_delE w₂ hw₂K₁ hw₂D) hw₂z hw₂q,
        stellarSubdivision_eq_self_of_notMem hw₂_not_K₁qwb (insert_nonempty z {q})
          (fun h ↦ hz_not_K₁qwb (singleton_mem_of_mem h (mem_insert_self z {q}))),
        stellarSubdivision_eq_self_of_notMem hw₂_not_K₂wb (insert_nonempty z {q})
          (fun h ↦ hz_not_K₂wb (singleton_mem_of_mem h (mem_insert_self z {q})))]
      ac_rfl
    exact (hStep1_eq ▸ stellarEquivalent_stellarSubdivision hzw_mem_LHS hw₂_not_LHS').trans
      ((hStep3_eq ▸ hse_step2).trans
        (stellarEquivalent_stellarSubdivision hzq_mem_RHS hw₂_not_RHS').symm)

private lemma collarProp_stellarSubdivision {κ : Type*} [DecidableEq κ] [Infinite κ]
    {D : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ} {m : ℕ}
    (hD : IsCombinatorialBall D m) (hτ : τ ∈ D) (hz : ({z} : Finset κ) ∉ D)
    (outer_ih : ∀ m' < m, ∀ E : PreAbstractSimplicialComplex κ,
      IsCombinatorialBall E m' → CollarProp m' E)
    (inner_ih : CollarProp m D) : CollarProp m (stellarSubdivision D τ z) := by
  intro Fixed' K₁ K₂ w q hF'f hK₁f hK₂f hsub' hK₁D' hK₂D' hw hq hwq
  have hD'_le_F' : stellarSubdivision D τ z ≤ Fixed' :=
    (right_le_disjJoin K₁ _).trans (le_sup_left.trans hsub')
  have hτne : τ.Nonempty := (D.isRelLowerSet_faces hτ).1
  by_cases hsingle : ∃ x : κ, τ = {x}
  · obtain ⟨x, rfl⟩ := hsingle
    have hxz : x ≠ z := fun e ↦ hz (e ▸ hτ)
    have hx_not_D' : ({x} : Finset κ) ∉ stellarSubdivision D {x} z :=
      self_notMem_stellarSubdivision (by simpa [eq_comm] using hxz)
    obtain ⟨x', hx'_avoid, hx'_not⟩ := exists_fresh_vertex
      (finite_faces_sup (finite_faces_sup (finite_faces_sup hF'f hK₁f) hK₂f)
        (finite_faces_sup hD.finite_faces
          (finite_faces_stellarSubdivision (σ := {x}) (v := z) hD.finite_faces)))
      {x, z, w, q}
    have hzx' : z ≠ x' := fun e ↦ hx'_avoid (by simp [e])
    have hwx' : w ≠ x' := fun e ↦ hx'_avoid (by simp [e])
    have hqx' : q ≠ x' := fun e ↦ hx'_avoid (by simp [e])
    have hx'K₁ : ({x'} : Finset κ) ∉ K₁ := fun h ↦ hx'_not (Or.inl (Or.inl (Or.inr h)))
    have hx'K₂ : ({x'} : Finset κ) ∉ K₂ := fun h ↦ hx'_not (Or.inl (Or.inr h))
    have hx'D' : ({x'} : Finset κ) ∉ stellarSubdivision D {x} z :=
      fun h ↦ hx'_not (Or.inr (Or.inr h))
    let e := Equiv.swap x x'
    let D₁ := D.map e
    have hD'_eq : stellarSubdivision D {x} z = stellarSubdivision D₁ {x'} z := by
      have hfix : (stellarSubdivision D {x} z).map e = stellarSubdivision D {x} z :=
        (map_congr (g := fun y ↦ y) fun y hy ↦ Equiv.swap_apply_of_ne_of_ne
          (fun eyx ↦ by
            rw [eyx] at hy
            exact hx_not_D' hy)
          (fun eyx' ↦ by
            rw [eyx'] at hy
            exact hx'D' hy)).trans map_id
      rw [← hfix, map_stellarSubdivision e e.injective, image_singleton,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz.symm hzx']
    have hmem_D₁ : ∀ {y : κ}, ({y} : Finset κ) ∈ D₁ → y = x' ∨ ({y} : Finset κ) ∈
        stellarSubdivision D {x} z := fun {y} hy ↦ by
      by_cases hyx' : y = x'
      · exact Or.inl hyx'
      · right
        rw [hD'_eq]
        have hyz : z ∉ ({y} : Finset κ) := by
          simp only [mem_singleton]
          rintro rfl
          obtain ⟨σ, hσD, hEq⟩ := mem_map_iff.mp hy
          obtain ⟨a, haσ, haz⟩ := mem_image.mp (hEq.symm ▸ mem_singleton_self z)
          have ha_eq : a = z := by
            simpa [e, Equiv.swap_apply_of_ne_of_ne hxz.symm hzx'] using congrArg e haz
          exact hz (ha_eq ▸ singleton_mem_of_mem hσD haσ)
        exact (mem_stellarSubdivision_iff_of_notMem hyz).mpr
          ⟨hy, fun hs ↦ hyx' (mem_singleton.mp (hs (mem_singleton_self x'))).symm⟩
    have hK₁D₁ : K₁ ⊓ D₁ = ⊥ := inf_eq_bot_iff_forall_singleton.mpr fun y hyK₁ hyD₁ ↦
      (hmem_D₁ hyD₁).elim (fun ey ↦ hx'K₁ (ey ▸ hyK₁))
        (fun hyD' ↦ inf_eq_bot_iff_forall_singleton.mp hK₁D' y hyK₁ hyD')
    have hK₂D₁ : K₂ ⊓ D₁ = ⊥ := inf_eq_bot_iff_forall_singleton.mpr fun y hyK₂ hyD₁ ↦
      (hmem_D₁ hyD₁).elim (fun ey ↦ hx'K₂ (ey ▸ hyK₂))
        (fun hyD' ↦ inf_eq_bot_iff_forall_singleton.mp hK₂D' y hyK₂ hyD')
    have hwD₁ : ({w} : Finset κ) ∉ D₁ := fun h ↦
      (hmem_D₁ h).elim hwx' (fun h' ↦ hw (Or.inl (Or.inl (hD'_le_F' h'))))
    have hqD₁ : ({q} : Finset κ) ∉ D₁ := fun h ↦
      (hmem_D₁ h).elim hqx' (fun h' ↦ hq (Or.inl (Or.inl (hD'_le_F' h'))))
    have hx'_mem_D₁ : ({x'} : Finset κ) ∈ D₁ := mem_map_iff.mpr ⟨{x}, hτ, by simp [e]⟩
    have hz_not_D₁ : ({z} : Finset κ) ∉ D₁ := fun h ↦ by
      obtain ⟨σ, hσD, hEq⟩ := mem_map_iff.mp h
      obtain ⟨a, haσ, haz⟩ := mem_image.mp (hEq.symm ▸ mem_singleton_self z)
      have ha_eq : a = z := by
        simpa [e, Equiv.swap_apply_of_ne_of_ne hxz.symm hzx'] using congrArg e haz
      exact hz (ha_eq ▸ singleton_mem_of_mem hσD haσ)
    rw [hD'_eq]
    exact collarProp_stellarSubdivision_of_disjoint
      (hD.map e e.injective) hx'_mem_D₁ hz_not_D₁ outer_ih
      (collarProp_map_equiv e inner_ih)
      hF'f hK₁f hK₂f (hD'_eq ▸ hsub') (hD'_eq ▸ hK₁D') (hD'_eq ▸ hK₂D')
      hK₁D₁ hK₂D₁ hw hq hwD₁ hqD₁ hwq
  · have hvert_survives : ∀ {y : κ}, ({y} : Finset κ) ∈ D →
        ({y} : Finset κ) ∈ stellarSubdivision D τ z := fun {y} hyD ↦ by
      have hyz : z ∉ ({y} : Finset κ) := fun h ↦ hz (mem_singleton.mp h ▸ hyD)
      exact (mem_stellarSubdivision_iff_of_notMem hyz).mpr ⟨hyD, fun hs ↦
        hsingle ⟨y, eq_of_subset_of_card_le hs ((card_singleton y).symm ▸ card_pos.mpr hτne)⟩⟩
    exact collarProp_stellarSubdivision_of_disjoint hD hτ hz outer_ih inner_ih
      hF'f hK₁f hK₂f hsub' hK₁D' hK₂D'
      (inf_eq_bot_iff_forall_singleton.mpr fun y hy1 hyD ↦
        inf_eq_bot_iff_forall_singleton.mp hK₁D' y hy1 (hvert_survives hyD))
      (inf_eq_bot_iff_forall_singleton.mpr fun y hy2 hyD ↦
        inf_eq_bot_iff_forall_singleton.mp hK₂D' y hy2 (hvert_survives hyD))
      hw hq
      (fun hyD ↦ hw (Or.inl (Or.inl (hD'_le_F' (hvert_survives hyD)))))
      (fun hyD ↦ hq (Or.inl (Or.inl (hD'_le_F' (hvert_survives hyD)))))
      hwq

private lemma collarProp_of_isCombinatorialBall {κ : Type*} [DecidableEq κ] [Infinite κ] :
    ∀ (m : ℕ) {D : PreAbstractSimplicialComplex κ},
      IsCombinatorialBall D m → CollarProp m D := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m outer_ih =>
    intro D hD
    obtain ⟨V₁, hV₁, he⟩ := hD.exists_simplex_stellarEquivalent
    have hchain := he.induction_on
      (P := fun X Y ↦ (IsCombinatorialBall X m ↔ IsCombinatorialBall Y m) ∧
        ((IsCombinatorialBall X m → CollarProp m X) ↔
          (IsCombinatorialBall Y m → CollarProp m Y)))
      (fun X Y hM ↦ by
        obtain ⟨τ, z, hτ, hz, rfl⟩ := isStellarMove_iff.mp hM
        have hb_iff : IsCombinatorialBall X m ↔
            IsCombinatorialBall (stellarSubdivision X τ z) m :=
          ⟨fun hX ↦ hX.stellarSubdivision hτ hz,
            IsCombinatorialBall.of_stellarEquivalentUpToRelabeling
              (stellarEquivalent_stellarSubdivision hτ hz).stellarEquivalentUpToRelabeling⟩
        refine ⟨hb_iff, ⟨fun hX hY ↦ ?_, fun hY hX ↦ ?_⟩⟩
        · have hXb := hb_iff.mpr hY
          exact collarProp_stellarSubdivision hXb hτ hz (fun m' hm' E hE ↦ outer_ih m' hm' hE)
            (hX hXb)
        · exact collarProp_of_stellarSubdivision hX hτ hz (hY (hb_iff.mp hX)))
      (fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩)
      (fun _ _ ih ↦ ⟨ih.1.symm, ih.2.symm⟩)
      (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩)
    exact (hchain.2.mpr fun _ ↦ collarProp_simplex hV₁) hD

/-- **Generalized Collar Stellar Equivalence**: over an infinite ambient vertex type `κ`, if `D` is
a combinatorial `m`-ball (`m : ℕ`), `Fixed`, `K₁`, `K₂` are finite-face precomplexes with `K₁` and
`K₂` vertex-disjoint from `D` and `disjJoin K₁ D ⊔ disjJoin K₂ (ballBoundary D m) ≤ Fixed`, and
`w ≠ q` are fresh vertices outside `Fixed ⊔ K₁ ⊔ K₂`, then the coned collar complex
`Fixed ⊔ disjJoin K₁ (disjJoin (point w) D) ⊔ disjJoin K₂ (disjJoin (point w) (ballBoundary D m))`
is stellar equivalent to
`Fixed ⊔ disjJoin K₁ (disjJoin (point q) D ⊔ disjJoin (simplex {q, w}) (ballBoundary D m)) ⊔
  disjJoin K₂ (disjJoin (point w) (ballBoundary D m))`. -/
theorem genCollar_stellarEquivalent {κ : Type*} [DecidableEq κ] [Infinite κ]
    {D Fixed K₁ K₂ : PreAbstractSimplicialComplex κ} {m : ℕ} {w q : κ}
    (hD : IsCombinatorialBall D m)
    (hFixed : Fixed.faces.Finite) (hK₁ : K₁.faces.Finite) (hK₂ : K₂.faces.Finite)
    (hsub : disjJoin K₁ D ⊔ disjJoin K₂ (ballBoundary D m) ≤ Fixed)
    (hK₁D : K₁ ⊓ D = ⊥) (hK₂D : K₂ ⊓ D = ⊥)
    (hw : ({w} : Finset κ) ∉ Fixed ⊔ K₁ ⊔ K₂)
    (hq : ({q} : Finset κ) ∉ Fixed ⊔ K₁ ⊔ K₂)
    (hwq : w ≠ q) :
    StellarEquivalent
      (Fixed ⊔ disjJoin K₁ (disjJoin (point w) D) ⊔
        disjJoin K₂ (disjJoin (point w) (ballBoundary D m)))
      (Fixed ⊔
        disjJoin K₁ (disjJoin (point q) D ⊔ disjJoin (simplex {q, w}) (ballBoundary D m)) ⊔
        disjJoin K₂ (disjJoin (point w) (ballBoundary D m))) :=
  collarProp_of_isCombinatorialBall m hD Fixed K₁ K₂ w q hFixed hK₁ hK₂ hsub hK₁D hK₂D hw hq hwq

/-- Concrete `[Nontrivial]` witness on `ℕ`: for the `0`-ball `D = simplex {0}` and fresh cone
vertices `1 ≠ 2`, `simplex {1, 0}` is stellar equivalent to `simplex {2, 0} ⊔ point 1`. -/
theorem genCollar_point_witness :
    StellarEquivalent
      (simplex ({0} : Finset ℕ) ⊔ disjJoin ⊥ (disjJoin (point 1) (simplex {0})) ⊔
        disjJoin ⊥ (disjJoin (point 1) (ballBoundary (simplex {0}) 0)))
      (simplex ({0} : Finset ℕ) ⊔
        disjJoin ⊥ (disjJoin (point 2) (simplex {0}) ⊔
          disjJoin (simplex {2, 1}) (ballBoundary (simplex {0}) 0)) ⊔
        disjJoin ⊥ (disjJoin (point 1) (ballBoundary (simplex {0}) 0))) := by
  refine genCollar_stellarEquivalent (isCombinatorialBall_simplex (by decide))
    (finite_faces_simplex {0}) Set.finite_empty Set.finite_empty ?_ (bot_inf_eq _) (bot_inf_eq _)
    ?_ ?_ (by decide)
  · simp [ballBoundary_zero]
  · simp
  · simp

end GeneralizedCollar

end PreAbstractSimplicialComplex
