module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex

import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Link
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Manifold

/-!
# Side-Collar Stellar Equivalence

Proves `sideCollar_stellarEquivalent`, strengthening `genCollar_stellarEquivalent` when the old
cone apex `w` already participates in the ambient fixed complex `Fixed` along faces over
`ballBoundary D m` (`∀ τ ∈ D, insert w τ ∈ Fixed → τ ∈ ballBoundary D m`).

## Main declarations

- `PreAbstractSimplicialComplex.ballBoundary_bot`:
  the dimension-guarded ball boundary of `⊥` is `⊥` in every dimension.
- `PreAbstractSimplicialComplex.link_ballBoundary_pair`:
  link ball recognition and guarded-boundary commutation at a boundary edge `{x, y} ∈ ballBoundary
  D m` of a combinatorial `m`-ball `D`.
- `PreAbstractSimplicialComplex.sideCollar_stellarEquivalent`:
  intrinsic stellar equivalence shifting a joined cone `disjJoin K₁ (disjJoin (point w) D)` to a
  fresh apex `q` with boundary collar `disjJoin (simplex {q, w}) (ballBoundary D m)` when `w` meets
  `D` inside `Fixed` only over `ballBoundary D m`.
- `PreAbstractSimplicialComplex.sideCollar_nat_witness`:
  concrete `ℕ` witness for `sideCollar_stellarEquivalent` on a `1`-simplex `simplex {0, 1}` with
  boundary-incident apex `2`.
-/

@[expose] public section

open Finset

namespace PreAbstractSimplicialComplex

/-! ### 1. Boundary-edge links for dimension-guarded ball boundaries -/

section BoundaryEdgeLink

/-- The dimension-guarded ball boundary of `⊥` is `⊥` at every dimension `m`. -/
@[simp]
theorem ballBoundary_bot {κ : Type*} (m : ℕ) :
    ballBoundary (⊥ : PreAbstractSimplicialComplex κ) m = ⊥ := by
  by_cases hm : m = 0
  · simp [ballBoundary_def, hm]
  · rw [ballBoundary_of_ne_zero _ hm]
    refine SetLike.ext fun σ ↦ ⟨fun h ↦ ?_, False.elim⟩
    obtain ⟨_, ρ, hρ, _⟩ := mem_pseudomanifoldBoundary_iff.mp h
    exact (isRidge_iff.mp (isBoundaryRidge_iff.mp hρ).1).1

/-- If `D` is a combinatorial `m`-ball and `{x, y}` (`x ≠ y`) belongs to `ballBoundary D m`, then
`2 ≤ m`, `link D {x, y}` is a combinatorial `(m - 2)`-ball, and its guarded `(m - 2)`-boundary
equals `link (ballBoundary D m) {x, y}`. -/
theorem link_ballBoundary_pair {κ : Type*} [DecidableEq κ]
    {D : PreAbstractSimplicialComplex κ} {x y : κ} {m : ℕ}
    (hD : IsCombinatorialBall D m) (hxy : x ≠ y)
    (hmem : ({x, y} : Finset κ) ∈ ballBoundary D m) :
    2 ≤ m ∧ IsCombinatorialBall (link D {x, y}) (m - 2) ∧
      ballBoundary (link D {x, y}) (m - 2) = link (ballBoundary D m) {x, y} := by
  have hm0 : m ≠ 0 := fun e ↦ by
    rw [e, ballBoundary_zero] at hmem
    exact hmem
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hmem_bdry : ({x, y} : Finset κ) ∈ D.pseudomanifoldBoundary m := by
    rwa [ballBoundary_of_ne_zero D hm0] at hmem
  have hcard_xy : ({x, y} : Finset κ).card = 2 := card_pair hxy
  have hm2 : 2 ≤ m := by
    have hle := (isPure_pseudomanifoldBoundary D hm1).card_le hmem_bdry
    omega
  have hxy_D : ({x, y} : Finset κ) ∈ D := pseudomanifoldBoundary_le D m hmem_bdry
  have hball_lk : IsCombinatorialBall (link D {x, y}) (m - 2) := by
    open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold
      (mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link) in
    have hiff := mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link
      hD.isCombinatorialManifold hm1 hxy_D (by omega)
    simpa [hcard_xy] using hiff.mp hmem_bdry
  refine ⟨hm2, hball_lk, ?_⟩
  rw [ballBoundary_of_ne_zero D hm0]
  rcases eq_or_lt_of_le hm2 with rfl | hm3
  · rw [Nat.sub_self, ballBoundary_zero]
    exact (((isPure_pseudomanifoldBoundary D (by omega)).link_eq_bot_iff hmem_bdry).mpr
      hcard_xy).symm
  · have hxy_lt : ({x, y} : Finset κ).card + 1 ≤ m := by omega
    rw [ballBoundary_of_ne_zero _ (by omega), ← hcard_xy,
      ← PaperLib.PreAbstractSimplicialComplex.link_pseudomanifoldBoundary_eq D hxy_lt]

end BoundaryEdgeLink

/-! ### 2. Side-collar stellar equivalence -/

section SideCollar

private lemma inf_eq_bot_symm_sc {κ : Type*} {X Y : PreAbstractSimplicialComplex κ}
    (h : X ⊓ Y = ⊥) : Y ⊓ X = ⊥ :=
  (inf_comm Y X).trans h

private lemma inf_eq_bot_mono_sc {κ : Type*} {X₁ X₂ Y₁ Y₂ : PreAbstractSimplicialComplex κ}
    (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) (h : X₂ ⊓ Y₂ = ⊥) : X₁ ⊓ Y₁ = ⊥ :=
  eq_bot_iff.mpr ((inf_le_inf hX hY).trans h.le)

private lemma sup_inf_eq_bot_iff_sc {κ : Type*}
    {X₁ X₂ Y : PreAbstractSimplicialComplex κ} :
    (X₁ ⊔ X₂) ⊓ Y = ⊥ ↔ X₁ ⊓ Y = ⊥ ∧ X₂ ⊓ Y = ⊥ := by
  simp only [inf_eq_bot_iff_forall_singleton, mem_sup]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨h1, h2⟩ x hx ↦ hx.elim (h1 x) (h2 x)⟩

private lemma finite_faces_sup_sc {κ : Type*} {X Y : PreAbstractSimplicialComplex κ}
    (hX : X.faces.Finite) (hY : Y.faces.Finite) : (X ⊔ Y).faces.Finite :=
  (hX.union hY).subset fun _ h ↦ mem_sup.mp h

private lemma finite_faces_point_sc {κ : Type*} (v : κ) : (point v).faces.Finite := by
  rw [← simplex_singleton]
  exact finite_faces_simplex {v}

private lemma map_sup_sc {α β : Type*} [DecidableEq β]
    (K L : PreAbstractSimplicialComplex α) (f : α → β) :
    (K ⊔ L).map f = K.map f ⊔ L.map f := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_sup, mem_map_iff]
  exact ⟨fun ⟨σ, hσ, hEq⟩ ↦ hσ.elim (fun h ↦ Or.inl ⟨σ, h, hEq⟩) (fun h ↦ Or.inr ⟨σ, h, hEq⟩),
    fun h ↦ h.elim (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inl h, hEq⟩) (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inr h, hEq⟩)⟩

private lemma map_ballBoundary_sc {α β : Type*} [DecidableEq β]
    (D : PreAbstractSimplicialComplex α) (m : ℕ) {f : α → β} (hf : Function.Injective f) :
    (ballBoundary D m).map f = ballBoundary (D.map f) m := by
  by_cases hm : m = 0
  · simp only [ballBoundary_def, hm, ↓reduceIte]
    exact SetLike.ext fun _ ↦ ⟨fun h ↦ (mem_map_iff.mp h).choose_spec.1, False.elim⟩
  · rw [ballBoundary_of_ne_zero D hm, ballBoundary_of_ne_zero (D.map f) hm]
    exact PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary D m hf

private lemma mem_right_of_subset_mem_disjJoin {κ : Type*} [DecidableEq κ]
    {A B D : PreAbstractSimplicialComplex κ} {σ ω : Finset κ}
    (hAD : A ⊓ D = ⊥) (hσD : σ ∈ D) (hω : ω ∈ disjJoin A B) (hsub : σ ⊆ ω) :
    σ ∈ B := by
  have hσne : σ.Nonempty := (D.isRelLowerSet_faces hσD).1
  rcases mem_disjJoin_iff.mp hω with hA | hB | ⟨α, hα, β, hβ, rfl⟩
  · obtain ⟨u, hu⟩ := hσne
    exact False.elim (inf_eq_bot_iff_forall_singleton.mp hAD u
      (singleton_mem_of_mem hA (hsub hu)) (singleton_mem_of_mem hσD hu))
  · exact (B.isRelLowerSet_faces hB).2 hsub hσne
  · have hσβ : σ ⊆ β := fun u huσ ↦
      (mem_union.mp (hsub huσ)).resolve_left fun huα ↦
        inf_eq_bot_iff_forall_singleton.mp hAD u
          (singleton_mem_of_mem hα huα) (singleton_mem_of_mem hσD huσ)
    exact (B.isRelLowerSet_faces hβ).2 hσβ hσne

private lemma stellarSubdivision_cone_disjJoin_sc {κ : Type*} [DecidableEq κ]
    {K A B D : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ}
    (hτ : τ ∈ D) (hBD : B ≤ D) (hKD : K ⊓ D = ⊥) (hAD : A ⊓ D = ⊥) (hKA : K ⊓ A = ⊥)
    (hzK : ({z} : Finset κ) ∉ K) (hzA : ({z} : Finset κ) ∉ A) :
    stellarSubdivision (disjJoin K (disjJoin A B)) τ z =
      disjJoin K (disjJoin A (stellarSubdivision B τ z)) := by
  have hτne : τ.Nonempty := (D.isRelLowerSet_faces hτ).1
  have hτ_le_D : simplex τ ≤ D := simplex_le_iff.mpr fun _ ↦ hτ
  have hτK : simplex τ ⊓ K = ⊥ := inf_eq_bot_mono_sc hτ_le_D le_rfl (inf_eq_bot_symm_sc hKD)
  have hτA : simplex τ ⊓ A = ⊥ := inf_eq_bot_mono_sc hτ_le_D le_rfl (inf_eq_bot_symm_sc hAD)
  have hAB : A ⊓ B = ⊥ := inf_eq_bot_mono_sc le_rfl hBD hAD
  have hKAB : K ⊓ disjJoin A B = ⊥ :=
    inf_eq_bot_symm_sc (disjJoin_inf_eq_bot_iff.mpr
      ⟨inf_eq_bot_symm_sc hKA, inf_eq_bot_symm_sc (inf_eq_bot_mono_sc le_rfl hBD hKD)⟩)
  rw [stellarSubdivision_disjJoin_right hKAB hτne hτK hzK,
    stellarSubdivision_disjJoin_right hAB hτne hτA hzA]

private lemma stellarSubdivision_cone_point_sc {κ : Type*} [DecidableEq κ]
    {K B D : PreAbstractSimplicialComplex κ} {τ : Finset κ} {v z : κ}
    (hτ : τ ∈ D) (hBD : B ≤ D) (hKD : K ⊓ D = ⊥)
    (hvK : ({v} : Finset κ) ∉ K) (hvD : ({v} : Finset κ) ∉ D)
    (hzK : ({z} : Finset κ) ∉ K) (hzv : z ≠ v) :
    stellarSubdivision (disjJoin K (disjJoin (point v) B)) τ z =
      disjJoin K (disjJoin (point v) (stellarSubdivision B τ z)) :=
  stellarSubdivision_cone_disjJoin_sc hτ hBD hKD (point_inf_eq_bot_iff.mpr hvD)
    (inf_eq_bot_symm_sc (point_inf_eq_bot_iff.mpr hvK)) hzK
    (fun h ↦ hzv (singleton_inj.mp (mem_point.mp h)))

private lemma stellarSubdivision_pair_cone_decomp_sc {κ : Type*} [DecidableEq κ]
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
    exact ⟨hzv_X, inf_eq_bot_symm_sc hXB⟩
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

private def sideLHS {κ : Type*} [DecidableEq κ]
    (D Fixed K₁ : PreAbstractSimplicialComplex κ) (w : κ) :
    PreAbstractSimplicialComplex κ :=
  Fixed ⊔ disjJoin K₁ (disjJoin (point w) D)

private def sideRHS {κ : Type*} [DecidableEq κ]
    (D Fixed K₁ : PreAbstractSimplicialComplex κ) (m : ℕ) (w q : κ) :
    PreAbstractSimplicialComplex κ :=
  Fixed ⊔ disjJoin K₁ (disjJoin (point q) D ⊔ disjJoin (simplex {q, w}) (ballBoundary D m))

private lemma singleton_notMem_sideLHS {κ : Type*} [DecidableEq κ]
    {D Fixed K₁ : PreAbstractSimplicialComplex κ} {w v : κ}
    (hDF : D ≤ Fixed) (hvF : ({v} : Finset κ) ∉ Fixed)
    (hv1 : ({v} : Finset κ) ∉ K₁) (hvw : v ≠ w) :
    ({v} : Finset κ) ∉ sideLHS D Fixed K₁ w := by
  simp only [sideLHS, mem_sup, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
  exact fun h ↦ h.elim hvF fun h' ↦ h'.elim hv1 fun h'' ↦ h''.elim hvw (fun hd ↦ hvF (hDF hd))

private lemma singleton_notMem_sideRHS {κ : Type*} [DecidableEq κ]
    {D Fixed K₁ : PreAbstractSimplicialComplex κ} {m : ℕ} {w q v : κ}
    (hDF : D ≤ Fixed) (hvF : ({v} : Finset κ) ∉ Fixed)
    (hv1 : ({v} : Finset κ) ∉ K₁) (hvw : v ≠ w) (hvq : v ≠ q) :
    ({v} : Finset κ) ∉ sideRHS D Fixed K₁ m w q := by
  simp only [sideRHS, mem_sup, singleton_mem_disjJoin_iff, mem_point, singleton_mem_simplex,
    mem_insert, mem_singleton, singleton_inj]
  exact fun h ↦ h.elim hvF fun h1 ↦ h1.elim hv1 fun h2 ↦ h2.elim
    (fun h3 ↦ h3.elim hvq fun hd ↦ hvF (hDF hd))
    (fun h3 ↦ h3.elim (fun h4 ↦ h4.elim hvq hvw) fun hb ↦ hvF (hDF (ballBoundary_le D m hb)))

private def SideCollarProp {κ : Type*} [DecidableEq κ] (m : ℕ)
    (D : PreAbstractSimplicialComplex κ) : Prop :=
  ∀ (Fixed K₁ : PreAbstractSimplicialComplex κ) (w q : κ),
    Fixed.faces.Finite → K₁.faces.Finite → disjJoin K₁ D ≤ Fixed → K₁ ⊓ D = ⊥ →
    ({w} : Finset κ) ∉ K₁ ⊔ D → ({q} : Finset κ) ∉ Fixed ⊔ K₁ → w ≠ q →
    (∀ τ ∈ D, insert w τ ∈ Fixed → τ ∈ ballBoundary D m) →
    StellarEquivalent (sideLHS D Fixed K₁ w) (sideRHS D Fixed K₁ m w q)

private lemma sideCollarProp_map_equiv {κ : Type*} [DecidableEq κ] {m : ℕ}
    {D : PreAbstractSimplicialComplex κ} (e : κ ≃ κ) (h : SideCollarProp m D) :
    SideCollarProp m (D.map e) := by
  intro Fixed K₁ w q hFf hK₁f hsub hK₁D hw hq hwq hw_bdry
  have hmap_fwd : ∀ X : PreAbstractSimplicialComplex κ, (X.map e.symm).map e = X := fun X ↦ by
    rw [map_map, e.self_comp_symm, map_id]
  have hsub' : disjJoin (K₁.map e.symm) D ≤ Fixed.map e.symm := fun σ hσ ↦ by
    have himg : σ.image e ∈ disjJoin K₁ (D.map e) := by
      have hmem : σ.image e ∈ (disjJoin (K₁.map e.symm) D).map e := mem_map_iff.mpr ⟨σ, hσ, rfl⟩
      rwa [map_disjJoin, hmap_fwd] at hmem
    obtain ⟨τ, hτ, hEq⟩ := mem_map_iff.mp (mem_map_iff.mpr ⟨σ.image e, hsub himg, rfl⟩ :
      (σ.image e).image e.symm ∈ Fixed.map e.symm)
    have hστ : (σ.image e).image e.symm = σ := by simp [image_image]
    exact mem_map_iff.mpr ⟨τ, hτ, hEq.trans hστ⟩
  have hK₁D' : K₁.map e.symm ⊓ D = ⊥ := by
    refine inf_eq_bot_iff_forall_singleton.mpr fun x hxX hxD ↦ ?_
    obtain ⟨τ, hτX, hEq⟩ := mem_map_iff.mp hxX
    obtain ⟨y, hyτ, hyx⟩ := mem_image.mp (hEq.symm ▸ mem_singleton_self x)
    have hy : e x = y := (e.symm_apply_eq.mp hyx).symm
    exact inf_eq_bot_iff_forall_singleton.mp hK₁D (e x)
      (hy ▸ singleton_mem_of_mem hτX hyτ)
      (mem_map_iff.mpr ⟨{x}, hxD, image_singleton e x⟩)
  have hw' : ({e.symm w} : Finset κ) ∉ K₁.map e.symm ⊔ D := fun hm ↦ by
    have hmem : ({w} : Finset κ) ∈ (K₁.map e.symm ⊔ D).map e :=
      mem_map_iff.mpr ⟨{e.symm w}, hm, by simp⟩
    rw [map_sup_sc, hmap_fwd] at hmem
    exact hw hmem
  have hq' : ({e.symm q} : Finset κ) ∉ Fixed.map e.symm ⊔ K₁.map e.symm := fun hm ↦ by
    have hmem : ({q} : Finset κ) ∈ (Fixed.map e.symm ⊔ K₁.map e.symm).map e :=
      mem_map_iff.mpr ⟨{e.symm q}, hm, by simp⟩
    rw [map_sup_sc, hmap_fwd, hmap_fwd] at hmem
    exact hq hmem
  have hw_bdry' : ∀ τ ∈ D, insert (e.symm w) τ ∈ Fixed.map e.symm → τ ∈ ballBoundary D m :=
    fun τ hτ hins ↦ by
      have himg_in : insert w (τ.image e) ∈ Fixed := by
        have hmem : (insert (e.symm w) τ).image e ∈ (Fixed.map e.symm).map e :=
          mem_map_iff.mpr ⟨insert (e.symm w) τ, hins, rfl⟩
        rwa [hmap_fwd, image_insert, e.apply_symm_apply] at hmem
      have hres := hw_bdry (τ.image e) (mem_map_iff.mpr ⟨τ, hτ, rfl⟩) himg_in
      rw [← map_ballBoundary_sc D m e.injective] at hres
      obtain ⟨ρ, hρ, hEq⟩ := mem_map_iff.mp hres
      exact image_injective e.injective hEq ▸ hρ
  have hse := (h (Fixed.map e.symm) (K₁.map e.symm) (e.symm w) (e.symm q)
    ((finite_faces_map_iff_of_injOn _ e.symm.injective.injOn).mpr hFf)
    ((finite_faces_map_iff_of_injOn _ e.symm.injective.injOn).mpr hK₁f)
    hsub' hK₁D' hw' hq' (e.symm.injective.ne hwq) hw_bdry').map e e.injective
  have hpair : ({e.symm q, e.symm w} : Finset κ).image e = {q, w} := by
    ext x
    simp [e.apply_symm_apply]
  simpa only [sideLHS, sideRHS, map_sup_sc, map_disjJoin, map_point,
    map_simplex, hpair, e.apply_symm_apply, hmap_fwd, map_ballBoundary_sc D m e.injective]
    using hse

private lemma sideCollarProp_simplex {κ : Type*} [DecidableEq κ] {V₀ : Finset κ} {m : ℕ}
    (hV₀ : V₀.card = m + 1) : SideCollarProp m (simplex V₀) := by
  intro Fixed K₁ w q _ _ hsub hK₁D hw hq hwq hw_bdry
  have hV₀ne : V₀.Nonempty := card_pos.mp (by omega)
  have hD_le_F : simplex V₀ ≤ Fixed := (right_le_disjJoin K₁ (simplex V₀)).trans hsub
  have hwK₁ : ({w} : Finset κ) ∉ K₁ := fun h ↦ hw (Or.inl h)
  have hqF : ({q} : Finset κ) ∉ Fixed := fun h ↦ hq (Or.inl h)
  have hqK₁ : ({q} : Finset κ) ∉ K₁ := fun h ↦ hq (Or.inr h)
  have hwV₀ : w ∉ V₀ := fun h ↦ hw (Or.inr (singleton_mem_simplex.mpr h))
  have hqV₀ : q ∉ V₀ := fun h ↦ hqF (hD_le_F (singleton_mem_simplex.mpr h))
  have hq_not_U : q ∉ insert w V₀ := fun h ↦ (mem_insert.mp h).elim hwq.symm hqV₀
  have hU_mem : insert w V₀ ∈ sideLHS (simplex V₀) Fixed K₁ w := by
    refine Or.inr (right_le_disjJoin K₁ _ ?_)
    rw [disjJoin_point_simplex]
    exact self_mem_simplex.mpr (insert_nonempty w V₀)
  have hq_not_LHS : ({q} : Finset κ) ∉ sideLHS (simplex V₀) Fixed K₁ w :=
    singleton_notMem_sideLHS hD_le_F hqF hqK₁ hwq.symm
  have hU_not_F : insert w V₀ ∉ Fixed := fun h ↦
    self_notMem_simplexBoundary
      (ballBoundary_simplex hV₀ ▸ hw_bdry V₀ (self_mem_simplex.mpr hV₀ne) h)
  have hK₁_dis_U : K₁ ⊓ simplex (insert w V₀) = ⊥ := by
    rw [← disjJoin_point_simplex, inf_comm, disjJoin_inf_eq_bot_iff]
    exact ⟨point_inf_eq_bot_iff.mpr hwK₁, inf_eq_bot_symm_sc hK₁D⟩
  have hEq : stellarSubdivision (sideLHS (simplex V₀) Fixed K₁ w) (insert w V₀) q =
      sideRHS (simplex V₀) Fixed K₁ m w q := by
    rw [sideLHS, sideRHS, stellarSubdivision_sup,
      stellarSubdivision_eq_self_of_notMem hqF (insert_nonempty w V₀) hU_not_F,
      disjJoin_point_simplex,
      stellarSubdivision_disjJoin_right hK₁_dis_U (insert_nonempty w V₀)
        (inf_eq_bot_symm_sc hK₁_dis_U) hqK₁,
      stellarSubdivision_simplex_self (insert_nonempty w V₀) hq_not_U,
      simplexBoundary_insert_eq_sup_disjJoin hV₀ne hwV₀, ← ballBoundary_simplex hV₀,
      disjJoin_sup_left, disjJoin_comm (simplex V₀) (point q),
      disjJoin_comm (disjJoin (point w) _) (point q), ← disjJoin_assoc (point q) (point w),
      disjJoin_point_point]
  exact hEq ▸ stellarEquivalent_stellarSubdivision hU_mem hq_not_LHS

private lemma sideCollarProp_of_stellarSubdivision {κ : Type*} [DecidableEq κ] [Infinite κ]
    {D : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ} {m : ℕ}
    (hD : IsCombinatorialBall D m) (hτ : τ ∈ D) (hz : ({z} : Finset κ) ∉ D)
    (ih : SideCollarProp m (stellarSubdivision D τ z)) : SideCollarProp m D := by
  intro Fixed K₁ w q hFf hK₁f hsub hK₁D hw hq hwq hw_bdry
  have hτne : τ.Nonempty := (D.isRelLowerSet_faces hτ).1
  have hD_le_F : D ≤ Fixed := (right_le_disjJoin K₁ D).trans hsub
  have hτ_le_D : simplex τ ≤ D := simplex_le_iff.mpr fun _ ↦ hτ
  obtain ⟨z', hz'_avoid, hz'_not⟩ := exists_fresh_vertex
    (finite_faces_sup_sc (finite_faces_sup_sc hFf hK₁f)
      (finite_faces_stellarSubdivision (σ := τ) (v := z) hD.finite_faces)) {z, w, q}
  have hwz' : w ≠ z' := fun e ↦ hz'_avoid (by simp [e])
  have hqz' : q ≠ z' := fun e ↦ hz'_avoid (by simp [e])
  have hz'F : ({z'} : Finset κ) ∉ Fixed := fun h ↦ hz'_not (Or.inl (Or.inl h))
  have hz'K₁ : ({z'} : Finset κ) ∉ K₁ := fun h ↦ hz'_not (Or.inl (Or.inr h))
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
  have ih' : SideCollarProp m (stellarSubdivision D τ z') :=
    hswap_D ▸ sideCollarProp_map_equiv (Equiv.swap z z') ih
  let D' := stellarSubdivision D τ z'
  let Fixed' := stellarSubdivision Fixed τ z'
  have hwK₁ : ({w} : Finset κ) ∉ K₁ := fun h ↦ hw (Or.inl h)
  have hwD : ({w} : Finset κ) ∉ D := fun h ↦ hw (Or.inr h)
  have hqF : ({q} : Finset κ) ∉ Fixed := fun h ↦ hq (Or.inl h)
  have hqK₁ : ({q} : Finset κ) ∉ K₁ := fun h ↦ hq (Or.inr h)
  have hqD : ({q} : Finset κ) ∉ D := fun h ↦ hqF (hD_le_F h)
  have hτK₁ : simplex τ ⊓ K₁ = ⊥ := inf_eq_bot_mono_sc hτ_le_D le_rfl (inf_eq_bot_symm_sc hK₁D)
  have hLHS_sd : stellarSubdivision (sideLHS D Fixed K₁ w) τ z' = sideLHS D' Fixed' K₁ w := by
    rw [sideLHS, sideLHS, stellarSubdivision_sup,
      stellarSubdivision_cone_point_sc hτ le_rfl hK₁D hwK₁ hwD hz'K₁ hwz'.symm]
  have hRHS_sd : stellarSubdivision (sideRHS D Fixed K₁ m w q) τ z' =
      sideRHS D' Fixed' K₁ m w q := by
    have hqw_D : simplex {q, w} ⊓ D = ⊥ := by
      rw [← disjJoin_point_point, disjJoin_inf_eq_bot_iff]
      exact ⟨point_inf_eq_bot_iff.mpr hqD, point_inf_eq_bot_iff.mpr hwD⟩
    have hK₁_qw : K₁ ⊓ simplex {q, w} = ⊥ := by
      rw [← disjJoin_point_point, inf_comm, disjJoin_inf_eq_bot_iff]
      exact ⟨point_inf_eq_bot_iff.mpr hqK₁, point_inf_eq_bot_iff.mpr hwK₁⟩
    rw [sideRHS, sideRHS, disjJoin_sup_right K₁, disjJoin_sup_right K₁,
      stellarSubdivision_sup, stellarSubdivision_sup,
      stellarSubdivision_cone_point_sc hτ le_rfl hK₁D hqK₁ hqD hz'K₁ hqz'.symm,
      stellarSubdivision_cone_disjJoin_sc hτ (ballBoundary_le D m) hK₁D hqw_D hK₁_qw hz'K₁
        (by simp [hqz'.symm, hwz'.symm]),
      ← ballBoundary_stellarSubdivision hD.isPure hz'D]
  have hsub' : disjJoin K₁ D' ≤ Fixed' := by
    rw [← stellarSubdivision_disjJoin_right hK₁D hτne hτK₁ hz'K₁]
    exact stellarSubdivision_mono hsub
  have hK₁D' : K₁ ⊓ D' = ⊥ :=
    inf_eq_bot_iff_forall_singleton.mpr fun x hxX hxD' ↦ by
      by_cases hxz' : x = z'
      · exact hz'K₁ (hxz' ▸ hxX)
      · exact inf_eq_bot_iff_forall_singleton.mp hK₁D x hxX
          ((mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using hxz')).mp hxD').1
  have hz'_not_LHS : ({z'} : Finset κ) ∉ sideLHS D Fixed K₁ w :=
    singleton_notMem_sideLHS hD_le_F hz'F hz'K₁ hwz'.symm
  have hz'_not_RHS : ({z'} : Finset κ) ∉ sideRHS D Fixed K₁ m w q :=
    singleton_notMem_sideRHS hD_le_F hz'F hz'K₁ hwz'.symm hqz'.symm
  have hw' : ({w} : Finset κ) ∉ K₁ ⊔ D' := fun h ↦ h.elim hwK₁ fun hD' ↦
    hwD ((mem_stellarSubdivision_iff_of_notMem (by simpa using hwz'.symm)).mp hD').1
  have hq' : ({q} : Finset κ) ∉ Fixed' ⊔ K₁ := fun h ↦ h.elim
    (fun hF' ↦ hqF ((mem_stellarSubdivision_iff_of_notMem (by simpa using hqz'.symm)).mp hF').1)
    hqK₁
  have hw_bdry' : ∀ σ' ∈ D', insert w σ' ∈ Fixed' → σ' ∈ ballBoundary D' m :=
    fun σ' hσ' hins ↦ by
      rw [ballBoundary_stellarSubdivision hD.isPure hz'D]
      by_cases hz'σ : z' ∈ σ'
      · let ρ := σ'.erase z'
        have hz'ρ : z' ∉ ρ := notMem_erase z' σ'
        have hσ'_eq : insert z' ρ = σ' := insert_erase hz'σ
        obtain ⟨hnot_τ, hρτ_D⟩ := (insert_mem_stellarSubdivision_iff hz'ρ).mp (hσ'_eq ▸ hσ')
        have hz'wρ : z' ∉ insert w ρ :=
          fun h ↦ (mem_insert.mp h).elim (fun e ↦ hwz' e.symm) hz'ρ
        have hins_eq : insert w σ' = insert z' (insert w ρ) := by
          rw [← hσ'_eq, insert_comm]
        obtain ⟨_, hwρτ_F⟩ := (insert_mem_stellarSubdivision_iff hz'wρ).mp (hins_eq ▸ hins)
        rw [insert_union] at hwρτ_F
        exact hσ'_eq ▸ (insert_mem_stellarSubdivision_iff hz'ρ).mpr
          ⟨hnot_τ, hw_bdry (ρ ∪ τ) hρτ_D hwρτ_F⟩
      · have hz'wσ : z' ∉ insert w σ' :=
          fun h ↦ (mem_insert.mp h).elim (fun e ↦ hwz' e.symm) hz'σ
        obtain ⟨hσD, hnot_τ⟩ := (mem_stellarSubdivision_iff_of_notMem hz'σ).mp hσ'
        obtain ⟨hwσF, _⟩ := (mem_stellarSubdivision_iff_of_notMem hz'wσ).mp hins
        exact (mem_stellarSubdivision_iff_of_notMem hz'σ).mpr ⟨hw_bdry σ' hσD hwσF, hnot_τ⟩
  have hmid := ih' Fixed' K₁ w q (finite_faces_stellarSubdivision hFf) hK₁f
    hsub' hK₁D' hw' hq' hwq hw_bdry'
  exact (hLHS_sd ▸ stellarEquivalent_stellarSubdivision (Or.inl (hD_le_F hτ)) hz'_not_LHS).trans
    (hmid.trans
      (hRHS_sd ▸ stellarEquivalent_stellarSubdivision (Or.inl (hD_le_F hτ)) hz'_not_RHS).symm)

private lemma stellarSubdivision_simplex_zqw {κ : Type*} [DecidableEq κ]
    {z q w w₂ : κ} (hzq : z ≠ q) (hzw : z ≠ w) (hqw : q ≠ w)
    (hw₂z : w₂ ≠ z) (hw₂q : w₂ ≠ q) (hw₂w : w₂ ≠ w) :
    stellarSubdivision (simplex {q, w}) {z, q} w₂ = simplex {q, w} ∧
      stellarSubdivision (disjJoin (simplex {q, w}) (point z)) {z, q} w₂ =
        disjJoin (point w) (simplex {w₂, z}) ⊔ disjJoin (simplex {q, w}) (point w₂) := by
  have hz_not_qw : ({z} : Finset κ) ∉ simplex {q, w} := by
    rw [singleton_mem_simplex]
    simp [hzq, hzw]
  have hw₂_not_qw : ({w₂} : Finset κ) ∉ simplex {q, w} := by
    rw [singleton_mem_simplex]
    simp [hw₂q, hw₂w]
  refine ⟨stellarSubdivision_eq_self_of_notMem hw₂_not_qw (insert_nonempty z {q})
    (fun h ↦ hz_not_qw (singleton_mem_of_mem h (mem_insert_self z {q}))), ?_⟩
  have htri : disjJoin (simplex {q, w}) (point z) = disjJoin (point w) (simplex {z, q}) := by
    rw [disjJoin_comm (simplex {q, w}) (point z), disjJoin_point_simplex, disjJoin_point_simplex]
    congr 1
    ext u
    simp only [mem_insert, mem_singleton]
    tauto
  have hdis : point w ⊓ simplex ({z, q} : Finset κ) = ⊥ :=
    point_inf_eq_bot_iff.mpr (by
      rw [singleton_mem_simplex]
      simp [hzw.symm, hqw.symm])
  rw [htri, stellarSubdivision_disjJoin_right hdis (insert_nonempty z {q})
      (inf_eq_bot_symm_sc hdis) (fun h ↦ hw₂w (singleton_inj.mp (mem_point.mp h))),
    stellarSubdivision_simplex_self (insert_nonempty z {q}) (by simp [hw₂z, hw₂q]),
    simplexBoundary_pair_eq_sup_point hzq, disjJoin_sup_left, disjJoin_sup_right,
    ← disjJoin_assoc (point w) (point q), disjJoin_point_point w q, pair_comm w q,
    disjJoin_point_point z w₂, pair_comm z w₂]

private lemma disjJoin_left_comm_sc {κ : Type*} [DecidableEq κ]
    (A B C : PreAbstractSimplicialComplex κ) :
    disjJoin A (disjJoin B C) = disjJoin B (disjJoin A C) := by
  rw [← disjJoin_assoc, disjJoin_comm A B, disjJoin_assoc]

private lemma sideCollar_rhs_reassoc {κ : Type*} [DecidableEq κ]
    (F K₁ SB DelD D₁ DelB L₁ Pz Pq Pw Pw₂ Sqw Sw₂z : PreAbstractSimplicialComplex κ) :
    F ⊔ (disjJoin K₁ (disjJoin Pq (DelD ⊔ disjJoin Pw₂ (disjJoin SB D₁))) ⊔
        disjJoin K₁ (disjJoin Pz (disjJoin Pw₂ (disjJoin SB D₁)))) ⊔
      (disjJoin K₁ (disjJoin Sqw DelB) ⊔
        disjJoin (disjJoin K₁ SB)
          (disjJoin (disjJoin Pw Sw₂z ⊔ disjJoin Sqw Pw₂) L₁)) =
    F ⊔ disjJoin K₁ (disjJoin Pz (disjJoin Pw₂ (disjJoin SB D₁))) ⊔
      disjJoin K₁ (disjJoin SB (disjJoin Pw (disjJoin Sw₂z L₁))) ⊔
      (disjJoin K₁ (disjJoin Pq (DelD ⊔ disjJoin Pw₂ (disjJoin SB D₁))) ⊔
        disjJoin K₁ (disjJoin Sqw (DelB ⊔ disjJoin Pw₂ (disjJoin SB L₁)))) := by
  simp only [disjJoin_sup_left, disjJoin_sup_right, disjJoin_assoc]
  rw [disjJoin_left_comm_sc Pw₂ SB L₁, disjJoin_left_comm_sc Sqw SB (disjJoin Pw₂ L₁)]
  ac_rfl

private lemma sideCollar_ml_reassoc {κ : Type*} [DecidableEq κ]
    (F K₁ SB DelD D₁ L₁ Pz Pw Pw₂ Szw : PreAbstractSimplicialComplex κ) :
    F ⊔ disjJoin K₁ (disjJoin Pz (disjJoin Pw₂ (disjJoin SB D₁))) ⊔
      disjJoin K₁ (disjJoin SB (disjJoin (disjJoin Szw Pw₂) L₁)) ⊔
      disjJoin K₁ (disjJoin Pw (DelD ⊔ disjJoin Pw₂ (disjJoin SB D₁))) =
    F ⊔ disjJoin K₁ (disjJoin Pw DelD) ⊔
      disjJoin (disjJoin (disjJoin K₁ SB) (Pz ⊔ Pw)) (disjJoin Pw₂ D₁) ⊔
      disjJoin (disjJoin K₁ SB) (disjJoin Szw (disjJoin Pw₂ L₁)) := by
  simp only [disjJoin_sup_left, disjJoin_sup_right, disjJoin_assoc]
  rw [disjJoin_left_comm_sc Pw₂ SB D₁, disjJoin_left_comm_sc Pz SB (disjJoin Pw₂ D₁),
    disjJoin_left_comm_sc Pw SB (disjJoin Pw₂ D₁)]
  ac_rfl

private lemma sideCollarProp_edge_interior {κ : Type*} [DecidableEq κ]
    {D Fixed'' K₁ : PreAbstractSimplicialComplex κ} {x y z w q w₂ : κ} {m : ℕ}
    (hD : IsCombinatorialBall D m) (_hxy : x ≠ y)
    (hτ : ({x, y} : Finset κ) ∈ D) (hz : ({z} : Finset κ) ∉ D)
    (hτb : ({x, y} : Finset κ) ∉ ballBoundary D m) (inner_ih : SideCollarProp m D)
    (hF''f : Fixed''.faces.Finite) (hK₁f : K₁.faces.Finite)
    (hsub'' : disjJoin K₁ (stellarSubdivision D {x, y} z) ≤ Fixed'')
    (hK₁D : K₁ ⊓ D = ⊥) (hτ_not_F'' : ({x, y} : Finset κ) ∉ Fixed'') (hzK₁ : ({z} : Finset κ) ∉ K₁)
    (hwK₁ : ({w} : Finset κ) ∉ K₁) (hwD : ({w} : Finset κ) ∉ D)
    (hqF'' : ({q} : Finset κ) ∉ Fixed'') (hqK₁ : ({q} : Finset κ) ∉ K₁) (hqD : ({q} : Finset κ) ∉ D)
    (hw₂F'' : ({w₂} : Finset κ) ∉ Fixed'') (hw₂K₁ : ({w₂} : Finset κ) ∉ K₁)
    (hw₂D : ({w₂} : Finset κ) ∉ D) (hwq : w ≠ q) (hzw : z ≠ w) (hzq : z ≠ q)
    (hw₂z : w₂ ≠ z) (hw₂w : w₂ ≠ w) (hw₂q : w₂ ≠ q)
    (hw_bdry'' : ∀ σ' ∈ stellarSubdivision D {x, y} z,
      insert w σ' ∈ Fixed'' → σ' ∈ ballBoundary (stellarSubdivision D {x, y} z) m) :
    StellarEquivalent (sideLHS (stellarSubdivision D {x, y} z) Fixed'' K₁ w)
      (sideRHS (stellarSubdivision D {x, y} z) Fixed'' K₁ m w q) := by
  let τ : Finset κ := {x, y}
  let D' := stellarSubdivision D τ z
  let E := closedStar D τ ⊓ deletion D τ
  have hτne : τ.Nonempty := insert_nonempty x {y}
  have hD'_eq : D' = deletion D τ ⊔ disjJoin (point z) E :=
    stellarSubdivision_eq_deletion_sup_disjJoin hτ hz
  have hz_D' : ({z} : Finset κ) ∈ D' := singleton_mem_stellarSubdivision_iff.mpr hτ
  have hτ_le_D : simplex τ ≤ D := simplex_le_iff.mpr fun _ ↦ hτ
  have hE_le_D : E ≤ D := (inf_le_right : E ≤ deletion D τ).trans deletion_le
  have hD'_le_F'' : D' ≤ Fixed'' := (right_le_disjJoin K₁ D').trans hsub''
  have hK₁_E : K₁ ⊓ E = ⊥ := inf_eq_bot_mono_sc le_rfl hE_le_D hK₁D
  have hτK₁ : simplex τ ⊓ K₁ = ⊥ := inf_eq_bot_mono_sc hτ_le_D le_rfl (inf_eq_bot_symm_sc hK₁D)
  have hτ_pqw : simplex τ ⊓ simplex {q, w} = ⊥ := by
    rw [← disjJoin_point_point q w, inf_comm, disjJoin_inf_eq_bot_iff]
    exact ⟨point_inf_eq_bot_iff.mpr fun h ↦ hqD (hτ_le_D h),
      point_inf_eq_bot_iff.mpr fun h ↦ hwD (hτ_le_D h)⟩
  have hzq_not_F'' : ({z, q} : Finset κ) ∉ Fixed'' :=
    fun h ↦ hqF'' (singleton_mem_of_mem h (mem_insert_of_mem (mem_singleton_self q)))
  have hsd_K₁zcs : stellarSubdivision (disjJoin K₁ (disjJoin (point z) (closedStar D τ))) τ w₂ =
      disjJoin K₁ (disjJoin (point z) (disjJoin (point w₂) E)) := by
    rw [stellarSubdivision_cone_point_sc hτ closedStar_le hK₁D hzK₁ hz hw₂K₁ hw₂z,
      stellarSubdivision_closedStar_self hτ hw₂D]
  have hsd_K₁wD : stellarSubdivision (disjJoin K₁ (disjJoin (point w) D)) τ w₂ =
      disjJoin K₁ (disjJoin (point w) (deletion D τ ⊔ disjJoin (point w₂) E)) := by
    rw [stellarSubdivision_cone_point_sc hτ le_rfl hK₁D hwK₁ hwD hw₂K₁ hw₂w,
      stellarSubdivision_eq_deletion_sup_disjJoin hτ hw₂D]
  have hsd_K₁qD : stellarSubdivision (disjJoin K₁ (disjJoin (point q) D)) τ w₂ =
      disjJoin K₁ (disjJoin (point q) (deletion D τ ⊔ disjJoin (point w₂) E)) := by
    rw [stellarSubdivision_cone_point_sc hτ le_rfl hK₁D hqK₁ hqD hw₂K₁ hw₂q,
      stellarSubdivision_eq_deletion_sup_disjJoin hτ hw₂D]
  have hnot_delE : ∀ v : κ, ({v} : Finset κ) ∉ K₁ → ({v} : Finset κ) ∉ D →
      ({v} : Finset κ) ∉ K₁ ⊔ deletion D τ ⊔ E :=
    fun _ hv1 hvD h ↦ h.elim (fun h' ↦ h'.elim hv1 fun hd ↦ hvD (deletion_le hd))
      fun hE ↦ hvD (hE_le_D hE)
  have hbdry'_eq : ballBoundary D' m = ballBoundary D m := by
    rw [ballBoundary_stellarSubdivision hD.isPure hz]
    exact stellarSubdivision_eq_self_of_notMem (fun h ↦ hz (ballBoundary_le D m h)) hτne hτb
  have hzw_not_F'' : ({z, w} : Finset κ) ∉ Fixed'' := fun hm ↦ by
    have hins : insert w {z} ∈ Fixed'' := by rwa [pair_comm] at hm
    have hz_bdry := hw_bdry'' {z} hz_D' hins
    rw [hbdry'_eq] at hz_bdry
    exact hz (ballBoundary_le D m hz_bdry)
  let Z_Base := Fixed'' ⊔ disjJoin K₁ (disjJoin (point z) (closedStar D τ))
  have hZ_fin : Z_Base.faces.Finite :=
    finite_faces_sup_sc hF''f (finite_faces_disjJoin hK₁f
      (finite_faces_disjJoin (finite_faces_point_sc z) (hD.finite_faces.subset closedStar_le)))
  have hsub_Z : disjJoin K₁ D ≤ Z_Base := by
    rw [← closedStar_sup_deletion (K := D) (σ := τ), disjJoin_sup_right]
    refine sup_le ?_ ?_
    · exact (disjJoin_mono le_rfl (right_le_disjJoin (point z) _)).trans le_sup_right
    · exact (disjJoin_mono le_rfl (hD'_eq ▸ le_sup_left : deletion D τ ≤ D')).trans
        (hsub''.trans le_sup_left)
  have hD_le_Z : D ≤ Z_Base := (right_le_disjJoin K₁ D).trans hsub_Z
  have hv_not_Z : ∀ v : κ, ({v} : Finset κ) ∉ Fixed'' → ({v} : Finset κ) ∉ K₁ →
      ({v} : Finset κ) ∉ D → v ≠ z → ({v} : Finset κ) ∉ Z_Base := by
    rintro v hvF hv1 hvD hvz (hF | h1z)
    · exact hvF hF
    · exact (singleton_mem_disjJoin_iff.mp h1z).elim hv1 fun hzc ↦
        (singleton_mem_disjJoin_iff.mp hzc).elim
          (fun hp ↦ hvz (singleton_inj.mp (mem_point.mp hp)))
          (fun hcs ↦ hvD (closedStar_le hcs))
  have hq_Z : ({q} : Finset κ) ∉ Z_Base ⊔ K₁ := fun h ↦
    h.elim (hv_not_Z q hqF'' hqK₁ hqD hzq.symm) hqK₁
  have hw_bdry_Z : ∀ σ ∈ D, insert w σ ∈ Z_Base → σ ∈ ballBoundary D m :=
    fun σ hσD hins ↦ by
      rcases hins with hF'' | h1z
      · have hnot_τ : ¬ τ ⊆ σ := fun hs ↦
          hτ_not_F'' ((Fixed''.isRelLowerSet_faces hF'').2
            (hs.trans (subset_insert w σ)) hτne)
        have hzσ : z ∉ σ := notMem_of_singleton_notMem hz hσD
        have hσD' : σ ∈ D' := (mem_stellarSubdivision_iff_of_notMem hzσ).mpr ⟨hσD, hnot_τ⟩
        rw [← hbdry'_eq]
        exact hw_bdry'' σ hσD' hF''
      · have hw_in : ({w} : Finset κ) ∈ disjJoin K₁ (disjJoin (point z) (closedStar D τ)) :=
          singleton_mem_of_mem h1z (mem_insert_self w σ)
        exact False.elim ((singleton_mem_disjJoin_iff.mp hw_in).elim hwK₁ fun hzc ↦
          (singleton_mem_disjJoin_iff.mp hzc).elim
            (fun hp ↦ hzw (singleton_inj.mp (mem_point.mp hp)).symm)
            (fun hcs ↦ hwD (closedStar_le hcs)))
  have hτ_Z_LHS : τ ∈ sideLHS D Z_Base K₁ w := Or.inl (hD_le_Z hτ)
  have hτ_Z_RHS : τ ∈ sideRHS D Z_Base K₁ m w q := Or.inl (hD_le_Z hτ)
  have hw₂_not_Z_LHS : ({w₂} : Finset κ) ∉ sideLHS D Z_Base K₁ w :=
    singleton_notMem_sideLHS hD_le_Z (hv_not_Z w₂ hw₂F'' hw₂K₁ hw₂D hw₂z) hw₂K₁ hw₂w
  have hw₂_not_Z_RHS : ({w₂} : Finset κ) ∉ sideRHS D Z_Base K₁ m w q :=
    singleton_notMem_sideRHS hD_le_Z (hv_not_Z w₂ hw₂F'' hw₂K₁ hw₂D hw₂z) hw₂K₁ hw₂w hw₂q
  have hzw_mem_LHS : ({z, w} : Finset κ) ∈ sideLHS D' Fixed'' K₁ w :=
    Or.inr (right_le_disjJoin K₁ _ (mem_disjJoin_iff.mpr
      (Or.inr (Or.inr ⟨{w}, mem_point.mpr rfl, {z}, hz_D', by rw [singleton_union, pair_comm]⟩))))
  have hzq_mem_RHS : ({z, q} : Finset κ) ∈ sideRHS D' Fixed'' K₁ m w q :=
    Or.inr (right_le_disjJoin K₁ _ (Or.inl (mem_disjJoin_iff.mpr
      (Or.inr (Or.inr ⟨{q}, mem_point.mpr rfl, {z}, hz_D', by rw [singleton_union, pair_comm]⟩)))))
  have hw₂_not_LHS' : ({w₂} : Finset κ) ∉ sideLHS D' Fixed'' K₁ w :=
    singleton_notMem_sideLHS hD'_le_F'' hw₂F'' hw₂K₁ hw₂w
  have hw₂_not_RHS' : ({w₂} : Finset κ) ∉ sideRHS D' Fixed'' K₁ m w q :=
    singleton_notMem_sideRHS hD'_le_F'' hw₂F'' hw₂K₁ hw₂w hw₂q
  have hse_step2 : StellarEquivalent
      (stellarSubdivision (sideLHS D Z_Base K₁ w) τ w₂)
      (stellarSubdivision (sideRHS D Z_Base K₁ m w q) τ w₂) :=
    (stellarEquivalent_stellarSubdivision hτ_Z_LHS hw₂_not_Z_LHS).symm.trans
      ((inner_ih Z_Base K₁ w q hZ_fin hK₁f hsub_Z hK₁D (Or.elim · hwK₁ hwD)
        hq_Z hwq hw_bdry_Z).trans
        (stellarEquivalent_stellarSubdivision hτ_Z_RHS hw₂_not_Z_RHS))
  have hz_not_bdry : ({z} : Finset κ) ∉ ballBoundary D m :=
    fun h ↦ hz (ballBoundary_le D m h)
  have hτ_not_K₁qwb : τ ∉ disjJoin K₁ (disjJoin (simplex {q, w}) (ballBoundary D m)) :=
    notMem_disjJoin_of_inf_eq_bot hτne hτK₁
      (notMem_disjJoin_of_inf_eq_bot hτne hτ_pqw hτb)
  have hz_not_K₁qwb : ({z} : Finset κ) ∉
      disjJoin K₁ (disjJoin (simplex {q, w}) (ballBoundary D m)) := by
    rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, singleton_mem_simplex,
      mem_insert, mem_singleton]
    exact fun h ↦ h.elim hzK₁ (fun h' ↦ h'.elim (fun h'' ↦ h''.elim hzq hzw) hz_not_bdry)
  have hw₂_not_K₁qwb : ({w₂} : Finset κ) ∉
      disjJoin K₁ (disjJoin (simplex {q, w}) (ballBoundary D m)) := by
    rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, singleton_mem_simplex,
      mem_insert, mem_singleton]
    exact fun h ↦ h.elim hw₂K₁ (fun h' ↦ h'.elim (fun h'' ↦ h''.elim hw₂q hw₂w)
      fun hb ↦ hw₂D (ballBoundary_le D m hb))
  have hStep1_eq : stellarSubdivision (sideLHS D' Fixed'' K₁ w) {z, w} w₂ =
      stellarSubdivision (sideLHS D Z_Base K₁ w) τ w₂ := by
    dsimp only [sideLHS, Z_Base]
    rw [hD'_eq, stellarSubdivision_sup,
      stellarSubdivision_eq_self_of_notMem hw₂F'' (insert_nonempty z {w}) hzw_not_F'',
      stellarSubdivision_pair_cone_decomp_sc hK₁_E hzw
        (hnot_delE z hzK₁ hz) (hnot_delE w hwK₁ hwD) (hnot_delE w₂ hw₂K₁ hw₂D) hw₂z hw₂w,
      stellarSubdivision_sup, stellarSubdivision_sup,
      stellarSubdivision_eq_self_of_notMem hw₂F'' hτne hτ_not_F'',
      hsd_K₁zcs, hsd_K₁wD]
    ac_rfl
  have hStep3_eq : stellarSubdivision (sideRHS D Z_Base K₁ m w q) τ w₂ =
      stellarSubdivision (sideRHS D' Fixed'' K₁ m w q) {z, q} w₂ := by
    dsimp only [sideRHS, Z_Base]
    rw [hbdry'_eq, hD'_eq, disjJoin_sup_right K₁, disjJoin_sup_right K₁,
      stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
      stellarSubdivision_eq_self_of_notMem hw₂F'' hτne hτ_not_F'',
      hsd_K₁zcs, hsd_K₁qD,
      stellarSubdivision_eq_self_of_notMem hw₂_not_K₁qwb hτne hτ_not_K₁qwb,
      stellarSubdivision_sup, stellarSubdivision_sup,
      stellarSubdivision_eq_self_of_notMem hw₂F'' (insert_nonempty z {q}) hzq_not_F'',
      stellarSubdivision_pair_cone_decomp_sc hK₁_E hzq
        (hnot_delE z hzK₁ hz) (hnot_delE q hqK₁ hqD) (hnot_delE w₂ hw₂K₁ hw₂D) hw₂z hw₂q,
      stellarSubdivision_eq_self_of_notMem hw₂_not_K₁qwb (insert_nonempty z {q})
        (fun h ↦ hz_not_K₁qwb (singleton_mem_of_mem h (mem_insert_self z {q})))]
    ac_rfl
  exact (hStep1_eq ▸ stellarEquivalent_stellarSubdivision hzw_mem_LHS hw₂_not_LHS').trans
    ((hStep3_eq ▸ hse_step2).trans
      (stellarEquivalent_stellarSubdivision hzq_mem_RHS hw₂_not_RHS').symm)

private lemma sideCollarProp_stellarSubdivision_edge {κ : Type*} [DecidableEq κ] [Infinite κ]
    {D : PreAbstractSimplicialComplex κ} {x y z : κ} {m : ℕ}
    (hD : IsCombinatorialBall D m) (hxy : x ≠ y)
    (hτ : ({x, y} : Finset κ) ∈ D) (hz : ({z} : Finset κ) ∉ D)
    (outer_ih : ∀ m' < m, ∀ E : PreAbstractSimplicialComplex κ,
      IsCombinatorialBall E m' → SideCollarProp m' E)
    (inner_ih : SideCollarProp m D) :
    SideCollarProp m (stellarSubdivision D {x, y} z) := by
  intro Fixed' K₁ w q hF'f hK₁f hsub' hK₁D' hw' hq' hwq hw_bdry'
  let τ : Finset κ := {x, y}
  let D' := stellarSubdivision D τ z
  let E := closedStar D τ ⊓ deletion D τ
  have hτne : τ.Nonempty := insert_nonempty x {y}
  have hzτ : z ∉ τ := notMem_of_singleton_notMem hz hτ
  have hτ_not_D' : τ ∉ D' := self_notMem_stellarSubdivision hzτ
  have hD'_eq : D' = deletion D τ ⊔ disjJoin (point z) E :=
    stellarSubdivision_eq_deletion_sup_disjJoin hτ hz
  have hz_D' : ({z} : Finset κ) ∈ D' := singleton_mem_stellarSubdivision_iff.mpr hτ
  have hτ_le_D : simplex τ ≤ D := simplex_le_iff.mpr fun _ ↦ hτ
  have hE_le_del : E ≤ deletion D τ := inf_le_right
  have hE_le_D : E ≤ D := hE_le_del.trans deletion_le
  have hD'_le_F' : D' ≤ Fixed' := (right_le_disjJoin K₁ D').trans hsub'
  have hvert_survives : ∀ {u : κ}, ({u} : Finset κ) ∈ D → ({u} : Finset κ) ∈ D' :=
    fun {u} huD ↦ by
      have huz : z ∉ ({u} : Finset κ) := fun h ↦ hz (mem_singleton.mp h ▸ huD)
      refine (mem_stellarSubdivision_iff_of_notMem huz).mpr ⟨huD, fun hs ↦ ?_⟩
      have hc := card_le_card hs
      rw [card_pair hxy, card_singleton] at hc
      omega
  have hK₁D : K₁ ⊓ D = ⊥ := inf_eq_bot_iff_forall_singleton.mpr fun u hu1 huD ↦
    inf_eq_bot_iff_forall_singleton.mp hK₁D' u hu1 (hvert_survives huD)
  have hwK₁ : ({w} : Finset κ) ∉ K₁ := fun h ↦ hw' (Or.inl h)
  have hwD' : ({w} : Finset κ) ∉ D' := fun h ↦ hw' (Or.inr h)
  have hwD : ({w} : Finset κ) ∉ D := fun h ↦ hwD' (hvert_survives h)
  have hqF' : ({q} : Finset κ) ∉ Fixed' := fun h ↦ hq' (Or.inl h)
  have hqK₁ : ({q} : Finset κ) ∉ K₁ := fun h ↦ hq' (Or.inr h)
  have hqD : ({q} : Finset κ) ∉ D := fun h ↦ hqF' (hD'_le_F' (hvert_survives h))
  have hzw : z ≠ w := fun e ↦ hwD' (e ▸ hz_D')
  have hzq : z ≠ q := fun e ↦ hqF' (hD'_le_F' (e ▸ hz_D'))
  have hzK₁ : ({z} : Finset κ) ∉ K₁ :=
    fun h ↦ inf_eq_bot_iff_forall_singleton.mp hK₁D' z h hz_D'
  have hbdry'_le_D' : ballBoundary D' m ≤ D' := ballBoundary_le D' m
  have hτ_avoid : ∀ X Y : PreAbstractSimplicialComplex κ,
      X ⊓ D = ⊥ → Y ≤ D' → τ ∉ disjJoin X Y := fun X Y hXD hYD' ↦
    notMem_disjJoin_of_inf_eq_bot hτne
      (inf_eq_bot_mono_sc hτ_le_D le_rfl (inf_eq_bot_symm_sc hXD))
      (fun hY ↦ hτ_not_D' (hYD' hY))
  -- Pre-step: clear `τ = {x, y}` from `Fixed'` at a fresh vertex `t₀`.
  obtain ⟨t₀, ht₀_avoid, ht₀_not⟩ := exists_fresh_vertex
    (finite_faces_sup_sc (finite_faces_sup_sc hF'f hK₁f)
      (finite_faces_sup_sc hD.finite_faces
        (finite_faces_stellarSubdivision (σ := τ) (v := z) hD.finite_faces)))
    {z, w, q}
  have ht₀F' : ({t₀} : Finset κ) ∉ Fixed' := fun h ↦ ht₀_not (Or.inl (Or.inl h))
  have ht₀K₁ : ({t₀} : Finset κ) ∉ K₁ := fun h ↦ ht₀_not (Or.inl (Or.inr h))
  have ht₀D : ({t₀} : Finset κ) ∉ D := fun h ↦ ht₀_not (Or.inr (Or.inl h))
  have ht₀D' : ({t₀} : Finset κ) ∉ D' := fun h ↦ ht₀_not (Or.inr (Or.inr h))
  have ht₀w : t₀ ≠ w := fun e ↦ ht₀_avoid (by simp [e])
  have ht₀q : t₀ ≠ q := fun e ↦ ht₀_avoid (by simp [e])
  let Fixed'' := stellarSubdivision Fixed' τ t₀
  have hτ_not_F'' : τ ∉ Fixed'' :=
    self_notMem_stellarSubdivision (notMem_of_singleton_notMem ht₀D hτ)
  have hK₁w_D : disjJoin K₁ (point w) ⊓ D = ⊥ :=
    disjJoin_inf_eq_bot_iff.mpr ⟨hK₁D, point_inf_eq_bot_iff.mpr hwD⟩
  have hK₁q_D : disjJoin K₁ (point q) ⊓ D = ⊥ :=
    disjJoin_inf_eq_bot_iff.mpr ⟨hK₁D, point_inf_eq_bot_iff.mpr hqD⟩
  have hK₁qw_D : disjJoin K₁ (simplex {q, w}) ⊓ D = ⊥ := by
    rw [disjJoin_inf_eq_bot_iff, ← disjJoin_point_point, disjJoin_inf_eq_bot_iff]
    exact ⟨hK₁D, point_inf_eq_bot_iff.mpr hqD, point_inf_eq_bot_iff.mpr hwD⟩
  have ht₀_not_LHS : ({t₀} : Finset κ) ∉ sideLHS D' Fixed' K₁ w :=
    singleton_notMem_sideLHS hD'_le_F' ht₀F' ht₀K₁ ht₀w
  have ht₀_not_RHS : ({t₀} : Finset κ) ∉ sideRHS D' Fixed' K₁ m w q :=
    singleton_notMem_sideRHS hD'_le_F' ht₀F' ht₀K₁ ht₀w ht₀q
  have hLHS_t₀ : stellarSubdivision (sideLHS D' Fixed' K₁ w) τ t₀ = sideLHS D' Fixed'' K₁ w := by
    rw [sideLHS, sideLHS, stellarSubdivision_sup, ← disjJoin_assoc K₁,
      stellarSubdivision_eq_self_of_notMem
        (fun h ↦ ht₀_not_LHS (Or.inr (by rwa [disjJoin_assoc] at h)))
        hτne (hτ_avoid _ _ hK₁w_D le_rfl),
      disjJoin_assoc K₁]
  have hRHS_t₀ : stellarSubdivision (sideRHS D' Fixed' K₁ m w q) τ t₀ =
      sideRHS D' Fixed'' K₁ m w q := by
    rw [sideRHS, sideRHS, disjJoin_sup_right K₁, stellarSubdivision_sup, stellarSubdivision_sup,
      ← disjJoin_assoc K₁ (point q), ← disjJoin_assoc K₁ (simplex {q, w}),
      stellarSubdivision_eq_self_of_notMem
        (fun h ↦ ht₀_not_RHS (Or.inr (by
          rw [disjJoin_sup_right K₁]
          exact Or.inl (by rwa [disjJoin_assoc] at h))))
        hτne (hτ_avoid _ _ hK₁q_D le_rfl),
      stellarSubdivision_eq_self_of_notMem
        (fun h ↦ ht₀_not_RHS (Or.inr (by
          rw [disjJoin_sup_right K₁]
          exact Or.inr (by rwa [disjJoin_assoc] at h))))
        hτne (hτ_avoid _ _ hK₁qw_D hbdry'_le_D'),
      disjJoin_assoc K₁ (point q), disjJoin_assoc K₁ (simplex {q, w}), ← disjJoin_sup_right K₁]
  have hsub'' : disjJoin K₁ D' ≤ Fixed'' := by
    have hsame : stellarSubdivision (disjJoin K₁ D') τ t₀ = disjJoin K₁ D' :=
      stellarSubdivision_eq_self_of_notMem (fun h ↦ ht₀F' (hsub' h)) hτne
        (hτ_avoid K₁ D' hK₁D le_rfl)
    exact hsame ▸ stellarSubdivision_mono hsub'
  have hred_t₀ : StellarEquivalent (sideLHS D' Fixed'' K₁ w) (sideRHS D' Fixed'' K₁ m w q) →
      StellarEquivalent (sideLHS D' Fixed' K₁ w) (sideRHS D' Fixed' K₁ m w q) := fun hmid ↦ by
    by_cases hτF' : τ ∈ Fixed'
    · exact (hLHS_t₀ ▸ stellarEquivalent_stellarSubdivision (Or.inl hτF') ht₀_not_LHS).trans
        (hmid.trans
          (hRHS_t₀ ▸ stellarEquivalent_stellarSubdivision (Or.inl hτF') ht₀_not_RHS).symm)
    · have hF_eq : Fixed'' = Fixed' := stellarSubdivision_eq_self_of_notMem ht₀F' hτne hτF'
      rwa [hF_eq] at hmid
  apply hred_t₀
  have hF''f : Fixed''.faces.Finite := finite_faces_stellarSubdivision hF'f
  have hqF'' : ({q} : Finset κ) ∉ Fixed'' := fun h ↦
    hqF' ((mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using ht₀q)).mp h).1
  have hD'_le_F'' : D' ≤ Fixed'' := (right_le_disjJoin K₁ D').trans hsub''
  have hw_bdry'' : ∀ σ' ∈ D', insert w σ' ∈ Fixed'' → σ' ∈ ballBoundary D' m :=
    fun σ' hσ' hins ↦ by
      have ht₀_not_ins : t₀ ∉ insert w σ' := fun h ↦
        (mem_insert.mp h).elim ht₀w (notMem_of_singleton_notMem ht₀D' hσ')
      exact hw_bdry' σ' hσ' ((mem_stellarSubdivision_iff_of_notMem ht₀_not_ins).mp hins).1
  have hall_fin := finite_faces_sup_sc (finite_faces_sup_sc hF''f hK₁f)
    (finite_faces_sup_sc hD.finite_faces
      (finite_faces_stellarSubdivision (σ := τ) (v := z) hD.finite_faces))
  obtain ⟨w₂, hw₂_avoid, hw₂_not⟩ := exists_fresh_vertex hall_fin {z, w, q}
  obtain ⟨q', hq'_avoid, hq'_not⟩ := exists_fresh_vertex hall_fin {z, w, q, w₂}
  have hw₂z : w₂ ≠ z := fun e ↦ hw₂_avoid (by simp [e])
  have hw₂w : w₂ ≠ w := fun e ↦ hw₂_avoid (by simp [e])
  have hw₂q : w₂ ≠ q := fun e ↦ hw₂_avoid (by simp [e])
  have hq'z : q' ≠ z := fun e ↦ hq'_avoid (by simp [e])
  have hq'w : q' ≠ w := fun e ↦ hq'_avoid (by simp [e])
  have hq'q : q' ≠ q := fun e ↦ hq'_avoid (by simp [e])
  have hw₂q' : w₂ ≠ q' := fun e ↦ hq'_avoid (by simp [e.symm])
  have hw₂F'' : ({w₂} : Finset κ) ∉ Fixed'' := fun h ↦ hw₂_not (Or.inl (Or.inl h))
  have hw₂K₁ : ({w₂} : Finset κ) ∉ K₁ := fun h ↦ hw₂_not (Or.inl (Or.inr h))
  have hw₂D : ({w₂} : Finset κ) ∉ D := fun h ↦ hw₂_not (Or.inr (Or.inl h))
  have hq'F'' : ({q'} : Finset κ) ∉ Fixed'' := fun h ↦ hq'_not (Or.inl (Or.inl h))
  have hq'K₁ : ({q'} : Finset κ) ∉ K₁ := fun h ↦ hq'_not (Or.inl (Or.inr h))
  have hq'D : ({q'} : Finset κ) ∉ D := fun h ↦ hq'_not (Or.inr (Or.inl h))
  by_cases hτb : τ ∈ ballBoundary D m
  · -- Boundary-edge case: `τ = {x, y} ∈ ballBoundary D m`, so `2 ≤ m`.
    have hzq_not_F'' : ({z, q} : Finset κ) ∉ Fixed'' :=
      fun h ↦ hqF'' (singleton_mem_of_mem h (mem_insert_of_mem (mem_singleton_self q)))
    have hK₁_E : K₁ ⊓ E = ⊥ := inf_eq_bot_mono_sc le_rfl hE_le_D hK₁D
    have hsd_K₁zcs :
        stellarSubdivision (disjJoin K₁ (disjJoin (point z) (closedStar D τ))) τ w₂ =
          disjJoin K₁ (disjJoin (point z) (disjJoin (point w₂) E)) := by
      rw [stellarSubdivision_cone_point_sc hτ closedStar_le hK₁D hzK₁ hz hw₂K₁ hw₂z,
        stellarSubdivision_closedStar_self hτ hw₂D]
    have hsd_K₁wD : stellarSubdivision (disjJoin K₁ (disjJoin (point w) D)) τ w₂ =
        disjJoin K₁ (disjJoin (point w) (deletion D τ ⊔ disjJoin (point w₂) E)) := by
      rw [stellarSubdivision_cone_point_sc hτ le_rfl hK₁D hwK₁ hwD hw₂K₁ hw₂w,
        stellarSubdivision_eq_deletion_sup_disjJoin hτ hw₂D]
    have hsd_K₁qD : stellarSubdivision (disjJoin K₁ (disjJoin (point q) D)) τ w₂ =
        disjJoin K₁ (disjJoin (point q) (deletion D τ ⊔ disjJoin (point w₂) E)) := by
      rw [stellarSubdivision_cone_point_sc hτ le_rfl hK₁D hqK₁ hqD hw₂K₁ hw₂q,
        stellarSubdivision_eq_deletion_sup_disjJoin hτ hw₂D]
    have hnot_delE : ∀ v : κ, ({v} : Finset κ) ∉ K₁ → ({v} : Finset κ) ∉ D →
        ({v} : Finset κ) ∉ K₁ ⊔ deletion D τ ⊔ E :=
      fun _ hv1 hvD h ↦ h.elim (fun h' ↦ h'.elim hv1 fun hd ↦ hvD (deletion_le hd))
        fun hE ↦ hvD (hE_le_D hE)
    have hzw_mem_LHS : ({z, w} : Finset κ) ∈ sideLHS D' Fixed'' K₁ w :=
      Or.inr (right_le_disjJoin K₁ _ (mem_disjJoin_iff.mpr (Or.inr
        (Or.inr ⟨{w}, mem_point.mpr rfl, {z}, hz_D', by rw [singleton_union, pair_comm]⟩))))
    have hzq_mem_RHS : ({z, q} : Finset κ) ∈ sideRHS D' Fixed'' K₁ m w q :=
      Or.inr (right_le_disjJoin K₁ _ (Or.inl (mem_disjJoin_iff.mpr (Or.inr
        (Or.inr ⟨{q}, mem_point.mpr rfl, {z}, hz_D', by rw [singleton_union, pair_comm]⟩)))))
    have hw₂_not_RHS' : ({w₂} : Finset κ) ∉ sideRHS D' Fixed'' K₁ m w q :=
      singleton_notMem_sideRHS hD'_le_F'' hw₂F'' hw₂K₁ hw₂w hw₂q
    obtain ⟨hm2, hD₁_ball, hL₁_eq⟩ := link_ballBoundary_pair hD hxy hτb
    let D₁ := link D τ
    let L₁ := ballBoundary D₁ (m - 2)
    let bdryD := ballBoundary D m
    have hE_eq : E = disjJoin (simplexBoundary τ) D₁ := closedStar_inf_deletion_eq_disjJoin hτ
    have hbdryE_eq : closedStar bdryD τ ⊓ deletion bdryD τ = disjJoin (simplexBoundary τ) L₁ :=
      (closedStar_inf_deletion_eq_disjJoin hτb).trans (by rw [← hL₁_eq])
    have hz_bdryD : ({z} : Finset κ) ∉ bdryD := fun h ↦ hz (ballBoundary_le D m h)
    have hbdry'_eq : ballBoundary D' m =
        deletion bdryD τ ⊔ disjJoin (point z) (disjJoin (simplexBoundary τ) L₁) := by
      rw [ballBoundary_stellarSubdivision hD.isPure hz,
        stellarSubdivision_eq_deletion_sup_disjJoin hτb hz_bdryD, hbdryE_eq]
    let P₀ := disjJoin (simplex {x, y, z}) L₁
    let Fixed_new := Fixed'' ⊔ disjJoin K₁ (disjJoin (point z) (closedStar D τ)) ⊔
      disjJoin K₁ (disjJoin (point w) P₀)
    have hxyz_eq : ({x, y, z} : Finset κ) = insert z τ := by
      change insert x (insert y {z}) = insert z {x, y}
      rw [pair_comm y z, insert_comm x z {y}]
    have hP₀_eq : P₀ = disjJoin (simplex τ) (disjJoin (point z) L₁) := by
      dsimp only [P₀]
      rw [hxyz_eq, ← disjJoin_point_simplex, disjJoin_comm (point z) (simplex τ), disjJoin_assoc]
    have hL₁_eq' : L₁ = link bdryD τ := hL₁_eq
    have hL₁_le_bdryD : L₁ ≤ bdryD :=
      hL₁_eq' ▸ (link_le_deletion_of_nonempty hτne).trans deletion_le
    have hL₁_le_D : L₁ ≤ D := hL₁_le_bdryD.trans (ballBoundary_le D m)
    have hP₀_fin : P₀.faces.Finite :=
      finite_faces_disjJoin (finite_faces_simplex {x, y, z}) (hD.finite_faces.subset hL₁_le_D)
    have hFixed_new_fin : Fixed_new.faces.Finite :=
      finite_faces_sup_sc (finite_faces_sup_sc hF''f
        (finite_faces_disjJoin hK₁f
          (finite_faces_disjJoin (finite_faces_point_sc z)
            (hD.finite_faces.subset closedStar_le))))
        (finite_faces_disjJoin hK₁f (finite_faces_disjJoin (finite_faces_point_sc w) hP₀_fin))
    have hsub_new : disjJoin K₁ D ≤ Fixed_new := by
      rw [← closedStar_sup_deletion (K := D) (σ := τ), disjJoin_sup_right]
      refine sup_le ?_ ?_
      · exact (disjJoin_mono le_rfl (right_le_disjJoin (point z) _)).trans
          (le_sup_right.trans le_sup_left)
      · exact (disjJoin_mono le_rfl (hD'_eq ▸ le_sup_left : deletion D τ ≤ D')).trans
          (hsub''.trans (le_sup_left.trans le_sup_left))
    have hD_le_new : D ≤ Fixed_new := (right_le_disjJoin K₁ D).trans hsub_new
    have hv_not_new : ∀ v : κ, ({v} : Finset κ) ∉ Fixed'' → ({v} : Finset κ) ∉ K₁ →
        ({v} : Finset κ) ∉ D → v ≠ z → v ≠ w → ({v} : Finset κ) ∉ Fixed_new :=
      fun v hvF hv1 hvD hvz hvw h ↦ by
        have hv_xyz : v ∉ ({x, y, z} : Finset κ) := fun hm ↦
          (mem_insert.mp (hxyz_eq ▸ hm)).elim hvz (fun h_in ↦ hvD (singleton_mem_of_mem hτ h_in))
        rcases h with (hF | h1z) | h1w
        · exact hvF hF
        · exact (singleton_mem_disjJoin_iff.mp h1z).elim hv1 fun hzc ↦
            (singleton_mem_disjJoin_iff.mp hzc).elim
              (fun hp ↦ hvz (singleton_inj.mp (mem_point.mp hp)))
              (fun hcs ↦ hvD (closedStar_le hcs))
        · exact (singleton_mem_disjJoin_iff.mp h1w).elim hv1 fun hwp ↦
            (singleton_mem_disjJoin_iff.mp hwp).elim
              (fun hp ↦ hvw (singleton_inj.mp (mem_point.mp hp)))
              (fun hp₀ ↦ (singleton_mem_disjJoin_iff.mp hp₀).elim
                (fun hs ↦ hv_xyz (singleton_mem_simplex.mp hs)) (fun hl ↦ hvD (hL₁_le_D hl)))
    have hq_new : ({q} : Finset κ) ∉ Fixed_new ⊔ K₁ := fun h ↦
      h.elim (hv_not_new q hqF'' hqK₁ hqD hzq.symm hwq.symm) hqK₁
    have hw_bdry_new : ∀ σ ∈ D, insert w σ ∈ Fixed_new → σ ∈ ballBoundary D m :=
      fun σ hσD hins ↦ by
        rcases hins with (hF'' | h1z) | h1w
        · have hnot_τ : ¬ τ ⊆ σ := fun hs ↦
            hτ_not_F'' ((Fixed''.isRelLowerSet_faces hF'').2
              (hs.trans (subset_insert w σ)) hτne)
          have hzσ : z ∉ σ := notMem_of_singleton_notMem hz hσD
          have hσD' : σ ∈ D' := (mem_stellarSubdivision_iff_of_notMem hzσ).mpr ⟨hσD, hnot_τ⟩
          have hσ_bdry' := hw_bdry'' σ hσD' hF''
          rw [ballBoundary_stellarSubdivision hD.isPure hz] at hσ_bdry'
          exact ((mem_stellarSubdivision_iff_of_notMem hzσ).mp hσ_bdry').1
        · have hw_in : ({w} : Finset κ) ∈ disjJoin K₁ (disjJoin (point z) (closedStar D τ)) :=
            singleton_mem_of_mem h1z (mem_insert_self w σ)
          exact False.elim ((singleton_mem_disjJoin_iff.mp hw_in).elim hwK₁ fun hzc ↦
            (singleton_mem_disjJoin_iff.mp hzc).elim
              (fun hp ↦ hzw (singleton_inj.mp (mem_point.mp hp)).symm)
              (fun hcs ↦ hwD (closedStar_le hcs)))
        · have h1 := mem_right_of_subset_mem_disjJoin hK₁D hσD h1w (subset_insert w σ)
          have h2 := mem_right_of_subset_mem_disjJoin (point_inf_eq_bot_iff.mpr hwD) hσD h1
            Subset.rfl
          rw [hP₀_eq, ← disjJoin_assoc, disjJoin_comm (simplex τ) (point z), disjJoin_assoc] at h2
          have h3 := mem_right_of_subset_mem_disjJoin (point_inf_eq_bot_iff.mpr hz) hσD h2
            Subset.rfl
          have hσne : σ.Nonempty := (D.isRelLowerSet_faces hσD).1
          rcases mem_disjJoin_iff.mp h3 with hστ | hσL | ⟨α, hα, β, hβ, rfl⟩
          · exact (bdryD.isRelLowerSet_faces hτb).2 (mem_simplex.mp hστ).2 hσne
          · exact hL₁_le_bdryD hσL
          · have hβτ : β ∪ τ ∈ bdryD := (mem_link_nonempty.mp (hL₁_eq' ▸ hβ)).2.2
            have hunion : (α ∪ β) ∪ τ = β ∪ τ := by
              rw [union_right_comm, union_eq_right.mpr (mem_simplex.mp hα).2, union_comm]
            exact (bdryD.isRelLowerSet_faces (hunion ▸ hβτ)).2 subset_union_left hσne
    have hτ_mem_new_LHS : τ ∈ sideLHS D Fixed_new K₁ w := Or.inl (hD_le_new hτ)
    have hτ_mem_new_RHS : τ ∈ sideRHS D Fixed_new K₁ m w q := Or.inl (hD_le_new hτ)
    have hw₂_not_new_LHS : ({w₂} : Finset κ) ∉ sideLHS D Fixed_new K₁ w :=
      singleton_notMem_sideLHS hD_le_new
        (hv_not_new w₂ hw₂F'' hw₂K₁ hw₂D hw₂z hw₂w) hw₂K₁ hw₂w
    have hw₂_not_new_RHS : ({w₂} : Finset κ) ∉ sideRHS D Fixed_new K₁ m w q :=
      singleton_notMem_sideRHS hD_le_new
        (hv_not_new w₂ hw₂F'' hw₂K₁ hw₂D hw₂z hw₂w) hw₂K₁ hw₂w hw₂q
    have hse_inner : StellarEquivalent
        (stellarSubdivision (sideLHS D Fixed_new K₁ w) τ w₂)
        (stellarSubdivision (sideRHS D Fixed_new K₁ m w q) τ w₂) :=
      (stellarEquivalent_stellarSubdivision hτ_mem_new_LHS hw₂_not_new_LHS).symm.trans
        ((inner_ih Fixed_new K₁ w q hFixed_new_fin hK₁f hsub_new hK₁D (Or.elim · hwK₁ hwD)
          hq_new hwq hw_bdry_new).trans
          (stellarEquivalent_stellarSubdivision hτ_mem_new_RHS hw₂_not_new_RHS))
    have hsd_P₀ : stellarSubdivision (disjJoin K₁ (disjJoin (point w) P₀)) τ w₂ =
        disjJoin K₁ (disjJoin (simplexBoundary τ)
          (disjJoin (point w) (disjJoin (simplex {w₂, z}) L₁))) := by
      have hτ_pzL : simplex τ ⊓ disjJoin (point z) L₁ = ⊥ := by
        rw [inf_comm, disjJoin_inf_eq_bot_iff]
        exact ⟨point_inf_eq_bot_iff.mpr fun h ↦ hzτ (singleton_mem_simplex.mp h),
          inf_eq_bot_iff_forall_singleton.mpr fun u huL huτ ↦
            disjoint_left.mp (mem_link.mp (hL₁_eq' ▸ huL)).2.1 (mem_singleton_self u)
              (singleton_mem_simplex.mp huτ)⟩
      have hw₂_not_pzL : ({w₂} : Finset κ) ∉ disjJoin (point z) L₁ := by
        rw [singleton_mem_disjJoin_iff, mem_point, singleton_inj]
        exact fun h ↦ h.elim hw₂z (fun hl ↦ hw₂D (hL₁_le_D hl))
      have hK₁w_P₀ : disjJoin K₁ (point w) ⊓ P₀ = ⊥ := by
        rw [hP₀_eq, inf_comm, disjJoin_inf_eq_bot_iff, disjJoin_inf_eq_bot_iff]
        exact ⟨inf_eq_bot_mono_sc hτ_le_D le_rfl (inf_eq_bot_symm_sc hK₁w_D),
          point_inf_eq_bot_iff.mpr (by
            rw [singleton_mem_disjJoin_iff, mem_point, singleton_inj]
            exact fun h ↦ h.elim hzK₁ hzw),
          inf_eq_bot_mono_sc hL₁_le_D le_rfl (inf_eq_bot_symm_sc hK₁w_D)⟩
      have hw₂_not_K₁w : ({w₂} : Finset κ) ∉ disjJoin K₁ (point w) := by
        rw [singleton_mem_disjJoin_iff, mem_point, singleton_inj]
        exact fun h ↦ h.elim hw₂K₁ hw₂w
      rw [← disjJoin_assoc K₁ (point w) P₀,
        stellarSubdivision_disjJoin_right hK₁w_P₀ hτne
          (inf_eq_bot_mono_sc hτ_le_D le_rfl (inf_eq_bot_symm_sc hK₁w_D)) hw₂_not_K₁w,
        hP₀_eq, stellarSubdivision_disjJoin_left hτ_pzL hτne hτ_pzL hw₂_not_pzL,
        stellarSubdivision_simplex_self hτne (fun h ↦ hw₂D (hτ_le_D (singleton_mem_simplex.mpr h))),
        disjJoin_assoc K₁ (point w),
        disjJoin_assoc (simplexBoundary τ) (point w₂) (disjJoin (point z) L₁),
        ← disjJoin_assoc (point w₂) (point z) L₁, disjJoin_point_point w₂ z,
        disjJoin_left_comm_sc (point w) (simplexBoundary τ)]
    have hsd_K₁qwb : stellarSubdivision (disjJoin K₁ (disjJoin (simplex {q, w}) bdryD)) τ w₂ =
        disjJoin K₁ (disjJoin (simplex {q, w})
          (deletion bdryD τ ⊔ disjJoin (point w₂) (disjJoin (simplexBoundary τ) L₁))) := by
      have hqw_D : simplex {q, w} ⊓ D = ⊥ := by
        rw [← disjJoin_point_point q w, disjJoin_inf_eq_bot_iff]
        exact ⟨point_inf_eq_bot_iff.mpr hqD, point_inf_eq_bot_iff.mpr hwD⟩
      have hK₁_qw : K₁ ⊓ simplex {q, w} = ⊥ := by
        rw [← disjJoin_point_point q w, inf_comm, disjJoin_inf_eq_bot_iff]
        exact ⟨point_inf_eq_bot_iff.mpr hqK₁, point_inf_eq_bot_iff.mpr hwK₁⟩
      rw [stellarSubdivision_cone_disjJoin_sc hτ (ballBoundary_le D m) hK₁D hqw_D hK₁_qw hw₂K₁
          (by simp [hw₂q, hw₂w]),
        stellarSubdivision_eq_deletion_sup_disjJoin hτb (fun h ↦ hw₂D (ballBoundary_le D m h)),
        hbdryE_eq]
    have hw₂_not_K₁sb : ({w₂} : Finset κ) ∉ disjJoin K₁ (simplexBoundary τ) := by
      rw [singleton_mem_disjJoin_iff]
      exact fun h ↦ h.elim hw₂K₁ (fun hs ↦ hw₂D (hτ_le_D (simplexBoundary_le_simplex hs)))
    -- RHS one-move equality: `sd_{{z, q}, w₂}(RHS') = sd_{τ, w₂}(RHS_new)`.
    have hRHS_eq : stellarSubdivision (sideRHS D' Fixed'' K₁ m w q) {z, q} w₂ =
        stellarSubdivision (sideRHS D Fixed_new K₁ m w q) τ w₂ := by
      obtain ⟨_, h_qwz_sd⟩ :=
        stellarSubdivision_simplex_zqw hzq hzw hwq.symm hw₂z hw₂q hw₂w
      have hz_not_qwdel : ({z} : Finset κ) ∉
          disjJoin K₁ (disjJoin (simplex {q, w}) (deletion bdryD τ)) := by
        rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, singleton_mem_simplex,
          mem_insert, mem_singleton]
        exact fun h ↦ h.elim hzK₁ (fun h' ↦ h'.elim (fun h'' ↦ h''.elim hzq hzw)
          (fun hd ↦ hz_bdryD (deletion_le hd)))
      have hw₂_not_qwdel : ({w₂} : Finset κ) ∉
          disjJoin K₁ (disjJoin (simplex {q, w}) (deletion bdryD τ)) := by
        rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, singleton_mem_simplex,
          mem_insert, mem_singleton]
        exact fun h ↦ h.elim hw₂K₁ (fun h' ↦ h'.elim (fun h'' ↦ h''.elim hw₂q hw₂w)
          (fun hd ↦ hw₂D (ballBoundary_le D m (deletion_le hd))))
      have hK₁sb_dis : disjJoin K₁ (simplexBoundary τ) ⊓
          disjJoin (disjJoin (simplex {q, w}) (point z)) L₁ = ⊥ := by
        rw [disjJoin_inf_eq_bot_iff, inf_comm, disjJoin_inf_eq_bot_iff,
          disjJoin_inf_eq_bot_iff, ← disjJoin_point_point q w, disjJoin_inf_eq_bot_iff]
        have hsbL : simplexBoundary τ ⊓ L₁ = ⊥ := inf_eq_bot_iff_forall_singleton.mpr
          fun u husb huL ↦ disjoint_left.mp (mem_link.mp (hL₁_eq' ▸ huL)).2.1
            (mem_singleton_self u) ((mem_simplexBoundary.mp husb).2.subset (mem_singleton_self u))
        exact ⟨⟨⟨⟨point_inf_eq_bot_iff.mpr hqK₁, point_inf_eq_bot_iff.mpr hwK₁⟩,
            point_inf_eq_bot_iff.mpr hzK₁⟩,
            inf_eq_bot_mono_sc hL₁_le_D le_rfl (inf_eq_bot_symm_sc hK₁D)⟩,
          inf_eq_bot_symm_sc (disjJoin_inf_eq_bot_iff.mpr ⟨disjJoin_inf_eq_bot_iff.mpr
            ⟨disjJoin_inf_eq_bot_iff.mpr
              ⟨point_inf_eq_bot_iff.mpr fun h ↦
                hqD (hτ_le_D (simplexBoundary_le_simplex h)),
               point_inf_eq_bot_iff.mpr fun h ↦
                hwD (hτ_le_D (simplexBoundary_le_simplex h))⟩,
             point_inf_eq_bot_iff.mpr fun h ↦
               hz (hτ_le_D (simplexBoundary_le_simplex h))⟩, inf_eq_bot_symm_sc hsbL⟩)⟩
      have hzq_K₁sb : simplex ({z, q} : Finset κ) ⊓ disjJoin K₁ (simplexBoundary τ) = ⊥ := by
        rw [← disjJoin_point_point z q, disjJoin_inf_eq_bot_iff]
        exact ⟨point_inf_eq_bot_iff.mpr (by
            rw [singleton_mem_disjJoin_iff]
            exact fun h ↦ h.elim hzK₁ (fun hs ↦ hz (hτ_le_D (simplexBoundary_le_simplex hs)))),
          point_inf_eq_bot_iff.mpr (by
            rw [singleton_mem_disjJoin_iff]
            exact fun h ↦ h.elim hqK₁ (fun hs ↦ hqD (hτ_le_D (simplexBoundary_le_simplex hs))))⟩
      have hqwz_L₁ : disjJoin (simplex {q, w}) (point z) ⊓ L₁ = ⊥ := by
        rw [disjJoin_inf_eq_bot_iff, ← disjJoin_point_point q w, disjJoin_inf_eq_bot_iff]
        exact ⟨⟨point_inf_eq_bot_iff.mpr fun h ↦ hqD (hL₁_le_D h),
          point_inf_eq_bot_iff.mpr fun h ↦ hwD (hL₁_le_D h)⟩,
          point_inf_eq_bot_iff.mpr fun h ↦ hz (hL₁_le_D h)⟩
      have hzq_L₁ : simplex ({z, q} : Finset κ) ⊓ L₁ = ⊥ := by
        rw [← disjJoin_point_point z q, disjJoin_inf_eq_bot_iff]
        exact ⟨point_inf_eq_bot_iff.mpr fun h ↦ hz (hL₁_le_D h),
          point_inf_eq_bot_iff.mpr fun h ↦ hqD (hL₁_le_D h)⟩
      have hsd_qw_bdry' : stellarSubdivision
          (disjJoin K₁ (disjJoin (simplex {q, w}) (ballBoundary D' m))) {z, q} w₂ =
          disjJoin K₁ (disjJoin (simplex {q, w}) (deletion bdryD τ)) ⊔
            disjJoin (disjJoin K₁ (simplexBoundary τ))
              (disjJoin (disjJoin (point w) (simplex {w₂, z}) ⊔
                disjJoin (simplex {q, w}) (point w₂)) L₁) := by
        have hrew : disjJoin K₁ (disjJoin (simplex {q, w})
            (disjJoin (point z) (disjJoin (simplexBoundary τ) L₁))) =
            disjJoin (disjJoin K₁ (simplexBoundary τ))
              (disjJoin (disjJoin (simplex {q, w}) (point z)) L₁) := by
          rw [disjJoin_left_comm_sc (point z) (simplexBoundary τ) L₁,
            disjJoin_left_comm_sc (simplex {q, w}) (simplexBoundary τ) (disjJoin (point z) L₁),
            ← disjJoin_assoc (simplex {q, w}) (point z) L₁,
            ← disjJoin_assoc K₁ (simplexBoundary τ)]
        rw [hbdry'_eq, disjJoin_sup_right (simplex {q, w}), disjJoin_sup_right K₁,
          stellarSubdivision_sup,
          stellarSubdivision_eq_self_of_notMem hw₂_not_qwdel (insert_nonempty z {q})
            (fun h ↦ hz_not_qwdel (singleton_mem_of_mem h (mem_insert_self z {q}))),
          hrew,
          stellarSubdivision_disjJoin_right hK₁sb_dis (insert_nonempty z {q})
            hzq_K₁sb hw₂_not_K₁sb,
          stellarSubdivision_disjJoin_left hqwz_L₁ (insert_nonempty z {q}) hzq_L₁
            (fun h ↦ hw₂D (hL₁_le_D h)),
          h_qwz_sd]
      rw [sideRHS, sideRHS, disjJoin_sup_right K₁, disjJoin_sup_right K₁,
        stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw₂F'' (insert_nonempty z {q}) hzq_not_F'',
        hsd_qw_bdry', hD'_eq,
        stellarSubdivision_pair_cone_decomp_sc hK₁_E hzq
          (hnot_delE z hzK₁ hz) (hnot_delE q hqK₁ hqD) (hnot_delE w₂ hw₂K₁ hw₂D) hw₂z hw₂q]
      dsimp only [Fixed_new]
      rw [stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw₂F'' hτne hτ_not_F'',
        hsd_K₁zcs, hsd_P₀, hsd_K₁qD, hsd_K₁qwb, hE_eq, ← sup_assoc]
      exact sideCollar_rhs_reassoc Fixed'' K₁ (simplexBoundary τ) (deletion D τ) D₁
        (deletion bdryD τ) L₁ (point z) (point q) (point w) (point w₂)
        (simplex {q, w}) (simplex {w₂, z})
    -- LHS bridge via `{z, w} → q'` and `outer_ih (m - 2)` on `D₁`.
    let K₁_sub := disjJoin K₁ (simplexBoundary τ)
    let K_L := disjJoin K₁_sub (point z ⊔ point w)
    let Fixed_L := stellarSubdivision Fixed'' {z, w} q' ⊔
      disjJoin K₁ (disjJoin (point w) (deletion D τ))
    let M_L := stellarSubdivision (sideLHS D Fixed_new K₁ w) τ w₂
    have hz_not_wdel : ({z} : Finset κ) ∉ disjJoin K₁ (disjJoin (point w) (deletion D τ)) := by
      rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
      exact fun h ↦ h.elim hzK₁ (fun h' ↦ h'.elim hzw (fun hd ↦ hz (deletion_le hd)))
    have hq'_not_wdel : ({q'} : Finset κ) ∉ disjJoin K₁ (disjJoin (point w) (deletion D τ)) := by
      rw [singleton_mem_disjJoin_iff, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
      exact fun h ↦ h.elim hq'K₁ (fun h' ↦ h'.elim hq'w (fun hd ↦ hq'D (deletion_le hd)))
    have hq'_not_LHS' : ({q'} : Finset κ) ∉ sideLHS D' Fixed'' K₁ w :=
      singleton_notMem_sideLHS hD'_le_F'' hq'F'' hq'K₁ hq'w
    have hK₁sb_D₁ : K₁_sub ⊓ D₁ = ⊥ := by
      rw [disjJoin_inf_eq_bot_iff]
      exact ⟨inf_eq_bot_mono_sc le_rfl ((link_le_deletion_of_nonempty hτne).trans deletion_le)
          hK₁D,
        inf_eq_bot_iff_forall_singleton.mpr fun u husb huD₁ ↦
          disjoint_left.mp (mem_link.mp huD₁).2.1 (mem_singleton_self u)
            ((mem_simplexBoundary.mp husb).2.subset (mem_singleton_self u))⟩
    have hzw_K₁sb : simplex ({z, w} : Finset κ) ⊓ K₁_sub = ⊥ := by
      rw [← disjJoin_point_point z w, disjJoin_inf_eq_bot_iff]
      exact ⟨point_inf_eq_bot_iff.mpr (by
          rw [singleton_mem_disjJoin_iff]
          exact fun h ↦ h.elim hzK₁ (fun hs ↦ hz (hτ_le_D (simplexBoundary_le_simplex hs)))),
        point_inf_eq_bot_iff.mpr (by
          rw [singleton_mem_disjJoin_iff]
          exact fun h ↦ h.elim hwK₁ (fun hs ↦ hwD (hτ_le_D (simplexBoundary_le_simplex hs))))⟩
    have hq'_not_K₁sb : ({q'} : Finset κ) ∉ K₁_sub := by
      rw [singleton_mem_disjJoin_iff]
      exact fun h ↦ h.elim hq'K₁ (fun hs ↦ hq'D (hτ_le_D (simplexBoundary_le_simplex hs)))
    have hzw_D₁ : simplex ({z, w} : Finset κ) ⊓ D₁ = ⊥ := by
      rw [← disjJoin_point_point z w, disjJoin_inf_eq_bot_iff]
      exact ⟨point_inf_eq_bot_iff.mpr fun h ↦
          hz (deletion_le (link_le_deletion_of_nonempty hτne h)),
        point_inf_eq_bot_iff.mpr fun h ↦
          hwD (deletion_le (link_le_deletion_of_nonempty hτne h))⟩
    have hLHS_sd1 : stellarSubdivision (sideLHS D' Fixed'' K₁ w) {z, w} q' =
        sideLHS D₁ Fixed_L K_L q' := by
      have hrew : disjJoin K₁ (disjJoin (point w)
          (disjJoin (point z) (disjJoin (simplexBoundary τ) D₁))) =
          disjJoin K₁_sub (disjJoin (simplex {z, w}) D₁) := by
        dsimp only [K₁_sub]
        rw [← disjJoin_assoc (point w) (point z), disjJoin_point_point w z, pair_comm w z,
          disjJoin_assoc K₁ (simplexBoundary τ),
          ← disjJoin_assoc (simplex {z, w}) (simplexBoundary τ) D₁,
          disjJoin_comm (simplex {z, w}) (simplexBoundary τ),
          disjJoin_assoc (simplexBoundary τ) (simplex {z, w}) D₁]
      have hK₁sb_zwD₁ : K₁_sub ⊓ disjJoin (simplex {z, w}) D₁ = ⊥ := by
        rw [inf_comm, disjJoin_inf_eq_bot_iff]
        exact ⟨hzw_K₁sb, inf_eq_bot_symm_sc hK₁sb_D₁⟩
      rw [sideLHS, hD'_eq, hE_eq, disjJoin_sup_right (point w), disjJoin_sup_right K₁,
        ← sup_assoc, hrew, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hq'_not_wdel (insert_nonempty z {w})
          (fun h ↦ hz_not_wdel (singleton_mem_of_mem h (mem_insert_self z {w}))),
        stellarSubdivision_disjJoin_right hK₁sb_zwD₁ (insert_nonempty z {w}) hzw_K₁sb hq'_not_K₁sb,
        stellarSubdivision_disjJoin_left hzw_D₁ (insert_nonempty z {w}) hzw_D₁
          (fun h ↦ hq'D (deletion_le (link_le_deletion_of_nonempty hτne h))),
        stellarSubdivision_simplex_self (insert_nonempty z {w}) (by simp [hq'z, hq'w]),
        simplexBoundary_pair_eq_sup_point hzw, disjJoin_assoc (point z ⊔ point w),
        ← disjJoin_assoc K₁_sub (point z ⊔ point w)]
      rfl
    have hML_expand : M_L = Fixed'' ⊔ disjJoin K₁ (disjJoin (point w) (deletion D τ)) ⊔
        disjJoin K_L (disjJoin (point w₂) D₁) ⊔
        disjJoin K₁_sub (disjJoin (simplex {z, w}) (disjJoin (point w₂) L₁)) := by
      have hset_eq : insert w ({w₂, z} : Finset κ) = insert w₂ {z, w} := by
        rw [insert_comm w w₂ {z}, pair_comm z w]
      have hw_w₂z : disjJoin (point w) (simplex {w₂, z}) =
          disjJoin (simplex {z, w}) (point w₂) := by
        rw [disjJoin_point_simplex, disjJoin_comm (simplex {z, w}) (point w₂),
          disjJoin_point_simplex, hset_eq]
      dsimp only [M_L, sideLHS, Fixed_new, K_L, K₁_sub]
      rw [stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw₂F'' hτne hτ_not_F'',
        hsd_K₁zcs, hsd_P₀, hsd_K₁wD, hE_eq,
        ← disjJoin_assoc (point w) (simplex {w₂, z}) L₁, hw_w₂z]
      exact sideCollar_ml_reassoc Fixed'' K₁ (simplexBoundary τ) (deletion D τ) D₁ L₁
        (point z) (point w) (point w₂) (simplex {z, w})
    have hzw_mem_ML : ({z, w} : Finset κ) ∈ M_L := by
      rw [hML_expand]
      exact Or.inr (right_le_disjJoin K₁_sub _
        (left_le_disjJoin (simplex {z, w}) _ (self_mem_simplex.mpr (insert_nonempty z {w}))))
    have hq'_not_ML : ({q'} : Finset κ) ∉ M_L := by
      rw [mem_stellarSubdivision_iff_of_notMem (by simpa using hw₂q')]
      exact fun h ↦ singleton_notMem_sideLHS hD_le_new
        (hv_not_new q' hq'F'' hq'K₁ hq'D hq'z hq'w) hq'K₁ hq'w h.1
    have hML_sd1 : stellarSubdivision M_L {z, w} q' =
        sideRHS D₁ Fixed_L K_L (m - 2) q' w₂ := by
      have hzw_not_KLw₂D₁ : ({z, w} : Finset κ) ∉ disjJoin K_L (disjJoin (point w₂) D₁) := by
        dsimp only [K_L]
        rw [disjJoin_assoc K₁_sub (point z ⊔ point w),
          disjJoin_sup_left (point z) (point w), disjJoin_sup_right K₁_sub]
        intro hmem
        rcases mem_sup.mp hmem with h1 | h2
        · have hw_in := singleton_mem_of_mem h1 (mem_insert_of_mem (mem_singleton_self w))
          simp only [K₁_sub, singleton_mem_disjJoin_iff, mem_point, singleton_inj] at hw_in
          exact hw_in.elim
            (fun hk ↦ hk.elim hwK₁ (fun hs ↦ hwD (hτ_le_D (simplexBoundary_le_simplex hs))))
            (fun hp ↦ hp.elim hzw.symm fun hm' ↦ hm'.elim hw₂w.symm
              (fun hd ↦ hwD (deletion_le (link_le_deletion_of_nonempty hτne hd))))
        · have hz_in := singleton_mem_of_mem h2 (mem_insert_self z {w})
          simp only [K₁_sub, singleton_mem_disjJoin_iff, mem_point, singleton_inj] at hz_in
          exact hz_in.elim
            (fun hk ↦ hk.elim hzK₁ (fun hs ↦ hz (hτ_le_D (simplexBoundary_le_simplex hs))))
            (fun hp ↦ hp.elim hzw fun hm' ↦ hm'.elim hw₂z.symm
              (fun hd ↦ hz (deletion_le (link_le_deletion_of_nonempty hτne hd))))
      have hq'_not_KLw₂D₁ : ({q'} : Finset κ) ∉ disjJoin K_L (disjJoin (point w₂) D₁) := by
        simp only [K_L, singleton_mem_disjJoin_iff, mem_sup, mem_point, singleton_inj]
        exact fun h ↦ h.elim (fun h1 ↦ h1.elim hq'_not_K₁sb (fun h2 ↦ h2.elim hq'z hq'w))
          (fun h2 ↦ h2.elim hw₂q'.symm
            (fun hd ↦ hq'D (deletion_le (link_le_deletion_of_nonempty hτne hd))))
      have hzw_pw₂L₁ : simplex ({z, w} : Finset κ) ⊓ disjJoin (point w₂) L₁ = ⊥ := by
        rw [← disjJoin_point_point z w, disjJoin_inf_eq_bot_iff]
        exact ⟨point_inf_eq_bot_iff.mpr (by
            rw [singleton_mem_disjJoin_iff, mem_point, singleton_inj]
            exact fun h ↦ h.elim hw₂z.symm (fun hl ↦ hz (hL₁_le_D hl))),
          point_inf_eq_bot_iff.mpr (by
            rw [singleton_mem_disjJoin_iff, mem_point, singleton_inj]
            exact fun h ↦ h.elim hw₂w.symm (fun hl ↦ hwD (hL₁_le_D hl)))⟩
      have hK₁sb_L₁ : K₁_sub ⊓ L₁ = ⊥ :=
        inf_eq_bot_mono_sc le_rfl (ballBoundary_le D₁ (m - 2)) hK₁sb_D₁
      have hK₁sb_zwL₁ : K₁_sub ⊓ disjJoin (simplex {z, w}) (disjJoin (point w₂) L₁) = ⊥ := by
        rw [inf_comm, disjJoin_inf_eq_bot_iff, disjJoin_inf_eq_bot_iff]
        exact ⟨hzw_K₁sb, point_inf_eq_bot_iff.mpr hw₂_not_K₁sb, inf_eq_bot_symm_sc hK₁sb_L₁⟩
      rw [hML_expand, stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hq'_not_wdel (insert_nonempty z {w})
          (fun h ↦ hz_not_wdel (singleton_mem_of_mem h (mem_insert_self z {w}))),
        stellarSubdivision_eq_self_of_notMem hq'_not_KLw₂D₁ (insert_nonempty z {w})
          hzw_not_KLw₂D₁,
        stellarSubdivision_disjJoin_right hK₁sb_zwL₁ (insert_nonempty z {w}) hzw_K₁sb hq'_not_K₁sb,
        stellarSubdivision_disjJoin_left hzw_pw₂L₁ (insert_nonempty z {w}) hzw_pw₂L₁
          (by rw [singleton_mem_disjJoin_iff, mem_point, singleton_inj]
              exact fun h ↦ h.elim (fun e ↦ hw₂q' e.symm)
                (fun hl ↦ hq'D (hL₁_le_D hl))),
        stellarSubdivision_simplex_self (insert_nonempty z {w}) (by simp [hq'z, hq'w]),
        simplexBoundary_pair_eq_sup_point hzw,
        disjJoin_assoc (point z ⊔ point w) (point q'),
        ← disjJoin_assoc (point q') (point w₂) L₁, disjJoin_point_point q' w₂, pair_comm q' w₂,
        ← disjJoin_assoc K₁_sub (point z ⊔ point w),
        sup_assoc (Fixed''.stellarSubdivision {z, w} q' ⊔ _),
        ← disjJoin_sup_right K_L]
      rfl
    -- Verify outer IH hypotheses for `(D₁, Fixed_L, K_L, q', w₂)`.
    have hFixed_L_fin : Fixed_L.faces.Finite :=
      finite_faces_sup_sc (finite_faces_stellarSubdivision hF''f)
        (finite_faces_disjJoin hK₁f
          (finite_faces_disjJoin (finite_faces_point_sc w)
            (hD.finite_faces.subset deletion_le)))
    have hKL_fin : K_L.faces.Finite :=
      finite_faces_disjJoin (finite_faces_disjJoin hK₁f (finite_faces_simplexBoundary τ))
        (finite_faces_sup_sc (finite_faces_point_sc z) (finite_faces_point_sc w))
    have hsub_L : disjJoin K_L D₁ ≤ Fixed_L := by
      dsimp only [K_L, K₁_sub]
      rw [disjJoin_assoc (disjJoin K₁ (simplexBoundary τ)) (point z ⊔ point w) D₁,
        disjJoin_sup_left (point z) (point w) D₁,
        disjJoin_sup_right (disjJoin K₁ (simplexBoundary τ))]
      refine sup_le ?_ ?_
      · have hpart : disjJoin (disjJoin K₁ (simplexBoundary τ)) (disjJoin (point z) D₁) ≤
            disjJoin K₁ D' := by
          rw [disjJoin_assoc K₁, ← disjJoin_assoc (simplexBoundary τ) (point z) D₁,
            disjJoin_comm (simplexBoundary τ) (point z),
            disjJoin_assoc (point z) (simplexBoundary τ) D₁, ← hE_eq, hD'_eq]
          exact disjJoin_mono le_rfl le_sup_right
        have hzw_not_K₁D' : ({z, w} : Finset κ) ∉ disjJoin K₁ D' := fun hm ↦ by
          have hw_in : ({w} : Finset κ) ∈ disjJoin K₁ D' :=
            singleton_mem_of_mem hm (mem_insert_of_mem (mem_singleton_self w))
          exact (singleton_mem_disjJoin_iff.mp hw_in).elim hwK₁ hwD'
        have hq'_not_K₁D' : ({q'} : Finset κ) ∉ disjJoin K₁ D' := fun hm ↦
          hq'F'' (hsub'' hm)
        have hsame : stellarSubdivision (disjJoin K₁ D') {z, w} q' = disjJoin K₁ D' :=
          stellarSubdivision_eq_self_of_notMem hq'_not_K₁D' (insert_nonempty z {w}) hzw_not_K₁D'
        exact hpart.trans ((hsame ▸ stellarSubdivision_mono hsub'').trans le_sup_left)
      · have hpart : disjJoin (disjJoin K₁ (simplexBoundary τ)) (disjJoin (point w) D₁) ≤
            disjJoin K₁ (disjJoin (point w) (deletion D τ)) := by
          rw [disjJoin_assoc K₁, ← disjJoin_assoc (simplexBoundary τ) (point w) D₁,
            disjJoin_comm (simplexBoundary τ) (point w),
            disjJoin_assoc (point w) (simplexBoundary τ) D₁, ← hE_eq]
          exact disjJoin_mono le_rfl (disjJoin_mono le_rfl hE_le_del)
        exact hpart.trans le_sup_right
    have hKL_D₁ : K_L ⊓ D₁ = ⊥ := by
      rw [disjJoin_inf_eq_bot_iff, sup_inf_eq_bot_iff_sc]
      exact ⟨hK₁sb_D₁,
        point_inf_eq_bot_iff.mpr fun h ↦ hz (deletion_le (link_le_deletion_of_nonempty hτne h)),
        point_inf_eq_bot_iff.mpr fun h ↦ hwD (deletion_le (link_le_deletion_of_nonempty hτne h))⟩
    have hq'_KL_D₁ : ({q'} : Finset κ) ∉ K_L ⊔ D₁ := by
      simp only [K_L, mem_sup, singleton_mem_disjJoin_iff, mem_point, singleton_inj]
      exact fun h ↦ h.elim (fun h1 ↦ h1.elim hq'_not_K₁sb (fun h2 ↦ h2.elim hq'z hq'w))
        (fun hd ↦ hq'D (deletion_le (link_le_deletion_of_nonempty hτne hd)))
    have hw₂_FL_KL : ({w₂} : Finset κ) ∉ Fixed_L ⊔ K_L := by
      simp only [Fixed_L, K_L, K₁_sub, mem_sup, singleton_mem_disjJoin_iff, mem_point,
        singleton_inj]
      exact fun h ↦ h.elim
        (fun h1 ↦ h1.elim
          (fun hF ↦ hw₂F''
            ((mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using hw₂q')).mp hF).1)
          (fun h2 ↦ h2.elim hw₂K₁ fun h3 ↦ h3.elim hw₂w fun hd ↦ hw₂D (deletion_le hd)))
        (fun h1 ↦ h1.elim
          (fun h2 ↦ h2.elim hw₂K₁ fun hs ↦ hw₂D (hτ_le_D (simplexBoundary_le_simplex hs)))
          (fun h2 ↦ h2.elim hw₂z hw₂w))
    have hq'_bdry : ∀ τ₁ ∈ D₁, insert q' τ₁ ∈ Fixed_L → τ₁ ∈ ballBoundary D₁ (m - 2) :=
      fun τ₁ hτ₁ hins ↦ by
        have hτ₁_D : τ₁ ∈ D := deletion_le (link_le_deletion_of_nonempty hτne hτ₁)
        rcases hins with hsdF | hwdel
        · obtain ⟨_, hτ₁_zw⟩ :=
            (insert_mem_stellarSubdivision_iff (notMem_of_singleton_notMem hq'D hτ₁_D)).mp hsdF
          rw [union_comm, pair_comm, insert_union, singleton_union] at hτ₁_zw
          have hzτ₁_D' : insert z τ₁ ∈ D' := hD'_eq ▸ Or.inr (mem_disjJoin_iff.mpr (Or.inr
            (Or.inr ⟨{z}, mem_point.mpr rfl, τ₁,
              hE_eq ▸ right_le_disjJoin (simplexBoundary τ) D₁ hτ₁, singleton_union z τ₁⟩)))
          have hzτ₁_bdry := hw_bdry'' (insert z τ₁) hzτ₁_D' hτ₁_zw
          rw [ballBoundary_stellarSubdivision hD.isPure hz] at hzτ₁_bdry
          obtain ⟨_, hτ₁_τ_bdry⟩ :=
            (insert_mem_stellarSubdivision_iff (notMem_of_singleton_notMem hz hτ₁_D)).mp hzτ₁_bdry
          obtain ⟨hne₁, hdis₁, _⟩ := mem_link_nonempty.mp hτ₁
          exact show τ₁ ∈ L₁ from hL₁_eq'.symm ▸ mem_link_nonempty.mpr ⟨hne₁, hdis₁, hτ₁_τ_bdry⟩
        · exact False.elim (hq'_not_wdel (singleton_mem_of_mem hwdel (mem_insert_self q' τ₁)))
    have hse_outer := outer_ih (m - 2) (by omega) D₁ hD₁_ball Fixed_L K_L q' w₂
      hFixed_L_fin hKL_fin hsub_L hKL_D₁ hq'_KL_D₁ hw₂_FL_KL hw₂q'.symm hq'_bdry
    have hse_LHS_bridge : StellarEquivalent (sideLHS D' Fixed'' K₁ w) M_L :=
      (hLHS_sd1 ▸ stellarEquivalent_stellarSubdivision hzw_mem_LHS hq'_not_LHS').trans
        (hse_outer.trans
          (hML_sd1 ▸ stellarEquivalent_stellarSubdivision hzw_mem_ML hq'_not_ML).symm)
    exact hse_LHS_bridge.trans
      (hse_inner.trans
        (hRHS_eq ▸ stellarEquivalent_stellarSubdivision hzq_mem_RHS hw₂_not_RHS').symm)
  · -- Interior-edge case: `τ ∉ ballBoundary D m`.
    exact sideCollarProp_edge_interior hD hxy hτ hz hτb inner_ih hF''f hK₁f hsub'' hK₁D
      hτ_not_F'' hzK₁ hwK₁ hwD hqF'' hqK₁ hqD hw₂F'' hw₂K₁ hw₂D
      hwq hzw hzq hw₂z hw₂w hw₂q hw_bdry''

private lemma sideCollarProp_of_isCombinatorialBall {κ : Type*} [DecidableEq κ] [Infinite κ] :
    ∀ (m : ℕ) {D : PreAbstractSimplicialComplex κ},
      IsCombinatorialBall D m → SideCollarProp m D := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m outer_ih =>
    intro D hD
    obtain ⟨V₁, hV₁, hse⟩ := hD.exists_simplex_stellarEquivalent
    have heqv := (stellarEquivalent_card_le_two hD.finite_faces).mp hse
    have hchain : ∀ A B : PreAbstractSimplicialComplex κ,
        Relation.EqvGen IsEdgeOrVertexStellarMove A B →
        (IsCombinatorialBall A m ↔ IsCombinatorialBall B m) ∧
        ((IsCombinatorialBall A m → SideCollarProp m A) ↔
          (IsCombinatorialBall B m → SideCollarProp m B)) := by
      intro A B hAB
      induction hAB with
      | rel X Y hM =>
        obtain ⟨τ, z, hτ, hcard, hz, rfl⟩ := isEdgeOrVertexStellarMove_iff.mp hM
        have hb_iff : IsCombinatorialBall X m ↔
            IsCombinatorialBall (stellarSubdivision X τ z) m :=
          ⟨fun hX ↦ hX.stellarSubdivision hτ hz,
            IsCombinatorialBall.of_stellarEquivalentUpToRelabeling
              (stellarEquivalent_stellarSubdivision hτ hz).stellarEquivalentUpToRelabeling⟩
        refine ⟨hb_iff, ⟨fun hX hY ↦ ?_, fun hY hX ↦ ?_⟩⟩
        · have hXb := hb_iff.mpr hY
          have hpos : 1 ≤ τ.card := card_pos.mpr (X.isRelLowerSet_faces hτ).1
          rcases eq_or_lt_of_le hpos with hc1 | hc2
          · obtain ⟨x, rfl⟩ := card_eq_one.mp hc1.symm
            rw [stellarSubdivision_singleton_eq_map_swap hτ hz]
            exact sideCollarProp_map_equiv (Equiv.swap x z) (hX hXb)
          · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (le_antisymm hcard hc2)
            exact sideCollarProp_stellarSubdivision_edge hXb hxy hτ hz
              (fun m' hm' E hE ↦ outer_ih m' hm' hE) (hX hXb)
        · exact sideCollarProp_of_stellarSubdivision hX hτ hz (hY (hb_iff.mp hX))
      | refl _ => exact ⟨Iff.rfl, Iff.rfl⟩
      | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
      | trans _ _ _ _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    exact ((hchain D (simplex V₁) heqv).2.mpr fun _ ↦ sideCollarProp_simplex hV₁) hD

/-- **Side-Collar Stellar Equivalence**: over an infinite ambient vertex type `κ`, if `D` is a
combinatorial `m`-ball (`m : ℕ`), `Fixed` and `K₁` are finite-face precomplexes with `K₁ ⊓ D = ⊥`
and `disjJoin K₁ D ≤ Fixed`, `w ≠ q` satisfy `{w} ∉ K₁ ⊔ D` and `{q} ∉ Fixed ⊔ K₁`, and every face
`τ ∈ D` with `insert w τ ∈ Fixed` lies in `ballBoundary D m`, then
`Fixed ⊔ disjJoin K₁ (disjJoin (point w) D)` is intrinsically stellar equivalent to
`Fixed ⊔ disjJoin K₁ (disjJoin (point q) D ⊔ disjJoin (simplex {q, w}) (ballBoundary D m))`. -/
theorem sideCollar_stellarEquivalent {κ : Type*} [DecidableEq κ] [Infinite κ]
    {D Fixed K₁ : PreAbstractSimplicialComplex κ} {m : ℕ} {w q : κ}
    (hD : IsCombinatorialBall D m) (hFixed : Fixed.faces.Finite) (hK₁ : K₁.faces.Finite)
    (hsub : disjJoin K₁ D ≤ Fixed) (hK₁D : K₁ ⊓ D = ⊥)
    (hw : ({w} : Finset κ) ∉ K₁ ⊔ D) (hq : ({q} : Finset κ) ∉ Fixed ⊔ K₁) (hwq : w ≠ q)
    (hw_bdry : ∀ τ ∈ D, insert w τ ∈ Fixed → τ ∈ ballBoundary D m) :
    StellarEquivalent (Fixed ⊔ disjJoin K₁ (disjJoin (point w) D))
      (Fixed ⊔ disjJoin K₁ (disjJoin (point q) D ⊔
        disjJoin (simplex {q, w}) (ballBoundary D m))) :=
  sideCollarProp_of_isCombinatorialBall m hD Fixed K₁ w q hFixed hK₁ hsub hK₁D hw hq hwq hw_bdry

/-- Concrete `[Nontrivial]` witness on `ℕ`: for the `1`-ball `D = simplex {0, 1}` inside
`Fixed = simplex {0, 1} ⊔ simplex {0, 2}` (where apex `w = 2` already forms an edge `{0, 2}` over
the boundary vertex `{0} ∈ ballBoundary D 1`), `sideCollar_stellarEquivalent` shifts the cone apex
from `2` to `3`. -/
theorem sideCollar_nat_witness :
    StellarEquivalent
      ((simplex ({0, 1} : Finset ℕ) ⊔ simplex {0, 2}) ⊔
        disjJoin ⊥ (disjJoin (point 2) (simplex {0, 1})))
      ((simplex ({0, 1} : Finset ℕ) ⊔ simplex {0, 2}) ⊔
        disjJoin ⊥ (disjJoin (point 3) (simplex {0, 1}) ⊔
          disjJoin (simplex {3, 2}) (ballBoundary (simplex {0, 1}) 1))) := by
  have hD : IsCombinatorialBall (simplex ({0, 1} : Finset ℕ)) 1 :=
    isCombinatorialBall_simplex (by decide)
  have hFixed : (simplex ({0, 1} : Finset ℕ) ⊔ simplex {0, 2}).faces.Finite :=
    finite_faces_sup_sc (finite_faces_simplex {0, 1}) (finite_faces_simplex {0, 2})
  have hsub : disjJoin ⊥ (simplex ({0, 1} : Finset ℕ)) ≤
      simplex ({0, 1} : Finset ℕ) ⊔ simplex {0, 2} := by
    rw [disjJoin_bot_left]
    exact le_sup_left
  have hw : ({2} : Finset ℕ) ∉ (⊥ : PreAbstractSimplicialComplex ℕ) ⊔ simplex {0, 1} := by
    simp
  have hq : ({3} : Finset ℕ) ∉
      (simplex ({0, 1} : Finset ℕ) ⊔ simplex {0, 2}) ⊔ ⊥ := by
    simp
  have hw_bdry : ∀ τ ∈ simplex ({0, 1} : Finset ℕ),
      insert 2 τ ∈ simplex ({0, 1} : Finset ℕ) ⊔ simplex {0, 2} →
      τ ∈ ballBoundary (simplex {0, 1}) 1 := by
    intro τ hτ hins
    rw [ballBoundary_simplex (by decide : ({0, 1} : Finset ℕ).card = 1 + 1)]
    obtain ⟨hne, hτ_sub⟩ := mem_simplex.mp hτ
    rcases mem_sup.mp hins with h01 | h02
    · exact absurd ((mem_simplex.mp h01).2 (mem_insert_self 2 τ)) (by decide)
    · have hsub02 := (mem_simplex.mp h02).2
      refine mem_simplexBoundary.mpr ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hτ_sub, fun e ↦ ?_⟩⟩
      have h1 : (1 : ℕ) ∈ insert 2 τ := mem_insert_of_mem (e ▸ by decide)
      exact absurd (hsub02 h1) (by decide)
  exact sideCollar_stellarEquivalent hD hFixed Set.finite_empty hsub (bot_inf_eq _)
    hw hq (by decide) hw_bdry

end SideCollar

end PreAbstractSimplicialComplex
