module

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedCohomology
public import Mathlib.Algebra.DirectSum.Module

/-!
# Order-Free Relative Oriented Simplicial Homology, Disjoint Additivity, and Exactness

Order-free relative oriented simplicial chains and homology with coefficients in any abelian group
`G` for any subcomplex pair `M ≤ K` of `PreAbstractSimplicialComplex α`, injective image and
disjoint `iSup` equivalences, the long exact sequence of `(K, M)`, 1D relative edge bases and the
five-term Euler-rank identity, proved under standard Lean axioms.

## Main declarations

- `PreAbstractSimplicialComplex.orientedInclusionHomologyMap`,
  `PreAbstractSimplicialComplex.iSupOrientedHomologyEquiv`,
  `PreAbstractSimplicialComplex.iSupMapOrientedHomologyEquiv`,
  `PreAbstractSimplicialComplex.finrank_iSupMap_orientedHomology`.
- `PreAbstractSimplicialComplex.OrientedRelHomology`,
  `PreAbstractSimplicialComplex.orientedRelQuotientHomologyMap`,
  `PreAbstractSimplicialComplex.orientedConnectingHomologyMap`.
- `PreAbstractSimplicialComplex.orientedPair_exact_inclusion_quotient`,
  `PreAbstractSimplicialComplex.orientedPair_exact_quotient_connecting`,
  `PreAbstractSimplicialComplex.orientedPair_exact_connecting_inclusion`,
  `PreAbstractSimplicialComplex.euler_finrank_orientedPair_of_vertices_eq_of_card_le_two`.

## References

* Yuto Nakajima, Takayuki Watanabe, *On the topology of the limit sets of non-autonomous
  iterated function systems*, arXiv:2510.23255 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped DirectSum
universe u v w z
namespace PreAbstractSimplicialComplex

/-! ### 1. Order-free subcomplex inclusion and injective image equivalences -/

section InclusionAndImage

variable {α : Type u} {β : Type v}

/-- Push an ordered `q`-simplex along a subcomplex inclusion `M ≤ K`. -/
def OrderedSimplex.ofLE {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K) {q : ℕ}
    (s : M.OrderedSimplex q) : K.OrderedSimplex q where
  toFun := s
  injective' := s.injective
  map_univ_mem' := hMK s.map_univ_mem'
@[simp] theorem OrderedSimplex.coe_ofLE {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    {q : ℕ} (s : M.OrderedSimplex q) : ⇑(s.ofLE hMK) = s := by rfl
@[simp] theorem OrderedSimplex.apply_ofLE {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    {q : ℕ} (s : M.OrderedSimplex q) (i : Fin (q + 1)) : (s.ofLE hMK) i = s i := by rfl
@[simp] theorem OrderedSimplex.faceFinset_ofLE {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    {q : ℕ} (s : M.OrderedSimplex q) : (s.ofLE hMK).faceFinset = s.faceFinset := by
  ext x; simp
@[simp] theorem OrderedSimplex.ofLE_perm {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    {q : ℕ} (s : M.OrderedSimplex q) (σ : Equiv.Perm (Fin (q + 1))) :
    (s.perm σ).ofLE hMK = (s.ofLE hMK).perm σ := by ext i; simp
@[simp] theorem OrderedSimplex.ofLE_face {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    {q : ℕ} (s : M.OrderedSimplex (q + 1)) (j : Fin (q + 2)) :
    (s.face j).ofLE hMK = (s.ofLE hMK).face j := by ext i; simp

/-- Order-free chain inclusion homomorphism `C_q(M; G) → C_q(K; G)` for `M ≤ K`. -/
def orientedInclusionChainMap {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] (q : ℕ) : M.OrientedChain G q →ₗ[ℤ] K.OrientedChain G q :=
  liftOrientedChain
    (fun s ↦ AddMonoidHom.mk' (fun g ↦ K.orientedSimplexChain G (s.ofLE hMK) g)
      (K.orientedSimplexChain_add G _))
    (fun s σ g ↦ by
      change K.orientedSimplexChain G ((s.perm σ).ofLE hMK) g =
        (Equiv.Perm.sign σ : ℤ) • K.orientedSimplexChain G (s.ofLE hMK) g
      rw [OrderedSimplex.ofLE_perm, K.orientedSimplexChain_perm])

@[simp] theorem orientedInclusionChainMap_orientedSimplexChain
    {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K) (G : Type w) [AddCommGroup G] {q : ℕ}
    (s : M.OrderedSimplex q) (g : G) :
    orientedInclusionChainMap hMK G q (M.orientedSimplexChain G s g) =
      K.orientedSimplexChain G (s.ofLE hMK) g :=
  liftOrientedChain_apply _ _ s g

theorem orientedInclusionChainMap_eq_orientedChainMap [DecidableEq α]
    {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedInclusionChainMap hMK G q = orientedChainMap (SimplicialMap.inclusion hMK) G q :=
  orientedChain_ext fun s g ↦ by
    rw [orientedInclusionChainMap_orientedSimplexChain, orientedChainMap_orientedSimplexChain]
    have hcomp : SimplicialMap.inclusion hMK ∘ s = ⇑(s.ofLE hMK) := by ext i; simp
    rw [hcomp, K.orientedTupleChain_coe_orderedSimplex]

theorem orientedInclusionChainMap_comp {L M K : PreAbstractSimplicialComplex α}
    (hLM : L ≤ M) (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (orientedInclusionChainMap hMK G q).comp (orientedInclusionChainMap hLM G q) =
      orientedInclusionChainMap (hLM.trans hMK) G q :=
  orientedChain_ext fun s g ↦ by simp; rfl

/-- Compatibility of `orientedInclusionChainMap` with linear-order face-cell coordinates. -/
theorem orientedChainEquivFaceCell_orientedInclusionChainMap [LinearOrder α]
    {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ)
    (x : M.OrientedChain G q) :
    K.orientedChainEquivFaceCell G q (orientedInclusionChainMap hMK G q x) =
      Finsupp.mapDomain (fun c : M.FaceCell q ↦
          (⟨⟨c.val.val, hMK c.val.property⟩, c.property⟩ : K.FaceCell q))
        (M.orientedChainEquivFaceCell G q x) := by
  have hl : (K.orientedChainEquivFaceCell G q).toLinearMap.comp
      (orientedInclusionChainMap hMK G q) =
      (Finsupp.lmapDomain G ℤ
        (fun c : M.FaceCell q ↦
            (⟨⟨c.val.val, hMK c.val.property⟩, c.property⟩ : K.FaceCell q))).comp
        (M.orientedChainEquivFaceCell G q).toLinearMap :=
    orientedChain_ext fun s g ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        orientedInclusionChainMap_orientedSimplexChain,
        orientedChainEquivFaceCell_orientedSimplexChain, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      congr 1
      apply Subtype.ext; apply Subtype.ext; exact s.faceFinset_ofLE hMK
  exact LinearMap.congr_fun hl x

/-- The chain inclusion homomorphism `C_q(M; G) → C_q(K; G)` is injective for every `M ≤ K`. -/
theorem orientedInclusionChainMap_injective {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    Function.Injective (orientedInclusionChainMap hMK G q) := by
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  intro x y hxy
  apply (M.orientedChainEquivFaceCell G q).injective
  apply Finsupp.mapDomain_injective
    (f := fun c : M.FaceCell q ↦ (⟨⟨c.val.val, hMK c.val.property⟩, c.property⟩ : K.FaceCell q))
    (fun c₁ c₂ hc ↦ Subtype.ext (Subtype.ext (congrArg (fun d : K.FaceCell q ↦ d.val.val) hc)))
  rw [← orientedChainEquivFaceCell_orientedInclusionChainMap hMK G q x,
    ← orientedChainEquivFaceCell_orientedInclusionChainMap hMK G q y, hxy]

/-- Subcomplex chain inclusion commutes with `orientedBoundary`. -/
theorem orientedBoundary_comp_orientedInclusionChainMap {M K : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (K.orientedBoundary G q).comp (orientedInclusionChainMap hMK G (q + 1)) =
      (orientedInclusionChainMap hMK G q).comp (M.orientedBoundary G q) :=
  orientedChain_ext fun s g ↦ by
    simp [map_sum]

theorem map_mem_ker_orientedOutBoundary_inclusion {M K : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] :
    ∀ {q : ℕ} {x : M.OrientedChain G q}, x ∈ LinearMap.ker (M.orientedOutBoundary G q) →
      orientedInclusionChainMap hMK G q x ∈ LinearMap.ker (K.orientedOutBoundary G q)
  | 0, _, _ => LinearMap.mem_ker.mpr rfl
  | r + 1, x, hx => by
    rw [LinearMap.mem_ker, M.orientedOutBoundary_succ] at hx
    have h := LinearMap.congr_fun (orientedBoundary_comp_orientedInclusionChainMap hMK G r) x
    simp only [LinearMap.comp_apply, hx, map_zero] at h
    rw [LinearMap.mem_ker, K.orientedOutBoundary_succ]
    exact h

/-- Induced homology homomorphism `ι_* : H_q(M; G) → H_q(K; G)` for `M ≤ K`. -/
def orientedInclusionHomologyMap {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] (q : ℕ) : M.OrientedHomology G q →ₗ[ℤ] K.OrientedHomology G q :=
  Submodule.mapQ _ _
    ((orientedInclusionChainMap hMK G q).restrict (p := LinearMap.ker (M.orientedOutBoundary G q))
      (q := LinearMap.ker (K.orientedOutBoundary G q)) fun _ hx ↦
        map_mem_ker_orientedOutBoundary_inclusion hMK G hx)
    (fun ⟨_, _⟩ hxb ↦ by
      rcases LinearMap.mem_range.mp hxb with ⟨y, rfl⟩
      simp only [Submodule.mem_comap, LinearMap.mem_range, LinearMap.restrict_apply,
        Submodule.coe_subtype]
      exact ⟨orientedInclusionChainMap hMK G (q + 1) y,
        LinearMap.congr_fun (orientedBoundary_comp_orientedInclusionChainMap hMK G q) y⟩)

@[simp] theorem orientedInclusionHomologyMap_mk {M K : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ)
    (z : LinearMap.ker (M.orientedOutBoundary G q)) :
    orientedInclusionHomologyMap hMK G q (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨orientedInclusionChainMap hMK G q z.val,
        map_mem_ker_orientedOutBoundary_inclusion hMK G z.property⟩ := by rfl

theorem orientedInclusionHomologyMap_eq_orientedHomologyMap [DecidableEq α]
    {M K : PreAbstractSimplicialComplex α} (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedInclusionHomologyMap hMK G q =
      orientedHomologyMap (SimplicialMap.inclusion hMK) G q := by
  apply Submodule.linearMap_qext; apply LinearMap.ext; rintro ⟨z, hz⟩
  change orientedInclusionHomologyMap hMK G q (Submodule.Quotient.mk ⟨z, hz⟩) =
    orientedHomologyMap (SimplicialMap.inclusion hMK) G q (Submodule.Quotient.mk ⟨z, hz⟩)
  rw [orientedInclusionHomologyMap_mk, orientedHomologyMap_mk]
  congr 1; apply Subtype.ext
  exact LinearMap.congr_fun (orientedInclusionChainMap_eq_orientedChainMap hMK G q) z

private def orderedSimplexEquivMap [DecidableEq β] (K : PreAbstractSimplicialComplex α)
    {f : α → β} (hf : Function.Injective f) (q : ℕ) :
    K.OrderedSimplex q ≃ (K.map f).OrderedSimplex q where
  toFun s := ⟨f ∘ s, hf.comp s.injective, by
    rw [PreAbstractSimplicialComplex.mem_map_iff]; refine ⟨s.faceFinset, s.faceFinset_mem, ?_⟩
    ext y; simp only [Finset.mem_image, OrderedSimplex.mem_faceFinset, Finset.mem_map,
      Finset.mem_univ, Function.Embedding.coeFn_mk, Function.comp_apply, true_and]
    exact ⟨fun ⟨x, ⟨i, hi⟩, hxy⟩ ↦ ⟨i, hi ▸ hxy⟩, fun ⟨i, hi⟩ ↦ ⟨s i, ⟨i, rfl⟩, hi⟩⟩⟩
  invFun t :=
    let hmem := PreAbstractSimplicialComplex.mem_map_iff.mp t.faceFinset_mem
    let σ := Classical.choose hmem
    let hσ : σ ∈ K ∧ σ.image f = t.faceFinset := Classical.choose_spec hmem
    have hex : ∀ i : Fin (q + 1), ∃ x ∈ σ, f x = t i := fun i ↦
      Finset.mem_image.mp (hσ.2.symm ▸ t.mem_faceFinset.mpr ⟨i, rfl⟩)
    let u : Fin (q + 1) → α := fun i ↦ Classical.choose (hex i)
    have hu_eq : ∀ i, f (u i) = t i := fun i ↦ (Classical.choose_spec (hex i)).2
    have hu_inj : Function.Injective u := fun i j hij ↦
      t.injective ((hu_eq i).symm.trans ((congrArg f hij).trans (hu_eq j)))
    ⟨u, hu_inj, by
      have himg : (Finset.univ.map ⟨u, hu_inj⟩).image f = σ.image f := by
        rw [hσ.2]; ext y
        simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ,
          Function.Embedding.coeFn_mk, true_and, OrderedSimplex.mem_faceFinset]
        exact ⟨fun ⟨x, ⟨i, hi⟩, hxy⟩ ↦ ⟨i, hxy ▸ (hi ▸ hu_eq i).symm⟩,
          fun ⟨i, hi⟩ ↦ ⟨u i, ⟨i, rfl⟩, (hu_eq i).trans hi⟩⟩
      exact (Finset.image_injective hf himg) ▸ hσ.1⟩
  left_inv s := by
    ext i; apply hf; dsimp only [Function.comp_apply]
    let t : (K.map f).OrderedSimplex q := ⟨f ∘ s, hf.comp s.injective, by
      rw [PreAbstractSimplicialComplex.mem_map_iff]; refine ⟨s.faceFinset, s.faceFinset_mem, ?_⟩
      ext y; simp [OrderedSimplex.mem_faceFinset]⟩
    have hσ := Classical.choose_spec (PreAbstractSimplicialComplex.mem_map_iff.mp t.faceFinset_mem)
    have hex : ∃ x ∈ _, f x = f (s i) :=
      Finset.mem_image.mp (hσ.2.symm ▸ t.mem_faceFinset.mpr ⟨i, rfl⟩)
    exact (Classical.choose_spec hex).2
  right_inv t := by
    ext i
    have hσ := Classical.choose_spec (PreAbstractSimplicialComplex.mem_map_iff.mp t.faceFinset_mem)
    have hex : ∃ x ∈ _, f x = t i :=
      Finset.mem_image.mp (hσ.2.symm ▸ t.mem_faceFinset.mpr ⟨i, rfl⟩)
    exact (Classical.choose_spec hex).2

/-- Canonical `ℤ`-linear isomorphism `C_q(K; G) ≃ₗ[ℤ] C_q(K.map f; G)` induced by an injective
vertex map `f : α → β`. -/
def toImageOrientedChainEquiv [DecidableEq β] (K : PreAbstractSimplicialComplex α)
    {f : α → β} (hf : Function.Injective f) (G : Type w) [AddCommGroup G] (q : ℕ) :
    K.OrientedChain G q ≃ₗ[ℤ] (K.map f).OrientedChain G q :=
  let e := orderedSimplexEquivMap K hf q
  LinearEquiv.ofLinearMap (orientedChainMap (SimplicialMap.toImage K f) G q)
    (liftOrientedChain
      (fun t ↦ AddMonoidHom.mk' (fun g ↦ K.orientedSimplexChain G (e.symm t) g)
        (K.orientedSimplexChain_add G _))
      (fun t σ g ↦ by
        change K.orientedSimplexChain G (e.symm (t.perm σ)) g =
          (Equiv.Perm.sign σ : ℤ) • K.orientedSimplexChain G (e.symm t) g
        have hp : e.symm (t.perm σ) = (e.symm t).perm σ := by
          apply e.injective; rw [e.apply_symm_apply]; ext i
          simpa [e, orderedSimplexEquivMap] using
            (DFunLike.congr_fun (e.apply_symm_apply t) (σ i)).symm
        rw [hp, K.orientedSimplexChain_perm]))
    (orientedChain_ext fun t g ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, liftOrientedChain_apply,
        AddMonoidHom.mk'_apply, orientedChainMap_orientedSimplexChain]
      have hcomp : SimplicialMap.toImage K f ∘ ⇑(e.symm t) = ⇑t := by
        ext i; simpa [e, orderedSimplexEquivMap] using DFunLike.congr_fun (e.apply_symm_apply t) i
      rw [hcomp, (K.map f).orientedTupleChain_coe_orderedSimplex])
    (orientedChain_ext fun s g ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, orientedChainMap_orientedSimplexChain]
      have hcomp : SimplicialMap.toImage K f ∘ ⇑s = ⇑(e s) := by
        ext i; simp [e, orderedSimplexEquivMap]
      rw [hcomp, (K.map f).orientedTupleChain_coe_orderedSimplex, liftOrientedChain_apply,
        AddMonoidHom.mk'_apply, e.symm_apply_apply])

@[simp] theorem toImageOrientedChainEquiv_apply [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) {f : α → β} (hf : Function.Injective f) (G : Type w)
    [AddCommGroup G] (q : ℕ) (x : K.OrientedChain G q) :
    K.toImageOrientedChainEquiv hf G q x =
      orientedChainMap (SimplicialMap.toImage K f) G q x := by rfl

private theorem invChain_comm_boundary [DecidableEq β] (K : PreAbstractSimplicialComplex α)
    {f : α → β} (hf : Function.Injective f) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (K.orientedBoundary G q).comp (K.toImageOrientedChainEquiv hf G (q + 1)).symm.toLinearMap =
      (K.toImageOrientedChainEquiv hf G q).symm.toLinearMap.comp
        ((K.map f).orientedBoundary G q) := by
  refine LinearMap.ext fun y ↦ (K.toImageOrientedChainEquiv hf G q).injective ?_
  have hcomm := LinearMap.congr_fun
    (orientedBoundary_comp_orientedChainMap (SimplicialMap.toImage K f) G q)
    ((K.toImageOrientedChainEquiv hf G (q + 1)).symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcomm ⊢
  rw [K.toImageOrientedChainEquiv_apply hf G q, ← hcomm,
    ← K.toImageOrientedChainEquiv_apply hf G (q + 1),
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Canonical `ℤ`-linear isomorphism `H_q(K; G) ≃ₗ[ℤ] H_q(K.map f; G)` induced by an injective
vertex map `f : α → β`. -/
def toImageOrientedHomologyEquiv [DecidableEq β] (K : PreAbstractSimplicialComplex α)
    {f : α → β} (hf : Function.Injective f) (G : Type w) [AddCommGroup G] (q : ℕ) :
    K.OrientedHomology G q ≃ₗ[ℤ] (K.map f).OrientedHomology G q :=
  let eC := K.toImageOrientedChainEquiv hf G q
  have hker_inv : ∀ w : (K.map f).OrientedChain G q,
      w ∈ LinearMap.ker ((K.map f).orientedOutBoundary G q) →
        eC.symm w ∈ LinearMap.ker (K.orientedOutBoundary G q) := fun w hw ↦ by
    cases q with
    | zero => exact LinearMap.mem_ker.mpr rfl
    | succ r =>
      rw [LinearMap.mem_ker, (K.map f).orientedOutBoundary_succ] at hw
      have hc := LinearMap.congr_fun (invChain_comm_boundary K hf G r) w
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hw, map_zero] at hc
      rw [LinearMap.mem_ker, K.orientedOutBoundary_succ]; exact hc
  let invH : (K.map f).OrientedHomology G q →ₗ[ℤ] K.OrientedHomology G q :=
    Submodule.mapQ _ _
      (eC.symm.toLinearMap.restrict (p := LinearMap.ker ((K.map f).orientedOutBoundary G q))
        (q := LinearMap.ker (K.orientedOutBoundary G q)) fun _ hw ↦ hker_inv _ hw)
      (fun ⟨_, _⟩ hwb ↦ by
        rcases LinearMap.mem_range.mp hwb with ⟨u, rfl⟩
        exact ⟨(K.toImageOrientedChainEquiv hf G (q + 1)).symm u,
          LinearMap.congr_fun (invChain_comm_boundary K hf G q) u⟩)
  LinearEquiv.ofLinearMap (orientedHomologyMap (SimplicialMap.toImage K f) G q) invH
    (Submodule.linearMap_qext _ <| LinearMap.ext fun ⟨w, hw⟩ ↦ by
      change orientedHomologyMap (SimplicialMap.toImage K f) G q
        (invH (Submodule.Quotient.mk ⟨w, hw⟩)) = Submodule.Quotient.mk ⟨w, hw⟩
      dsimp only [invH, Submodule.mapQ_apply, LinearMap.restrict_apply]; rw [orientedHomologyMap_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (eC.apply_symm_apply w)))
    (Submodule.linearMap_qext _ <| LinearMap.ext fun ⟨z, hz⟩ ↦ by
      change invH (orientedHomologyMap (SimplicialMap.toImage K f) G q
        (Submodule.Quotient.mk ⟨z, hz⟩)) = Submodule.Quotient.mk ⟨z, hz⟩
      rw [orientedHomologyMap_mk]; dsimp only [invH, Submodule.mapQ_apply, LinearMap.restrict_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (eC.symm_apply_apply z)))
@[simp] theorem toImageOrientedHomologyEquiv_apply [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) {f : α → β} (hf : Function.Injective f) (G : Type w)
    [AddCommGroup G] (q : ℕ) (x : K.OrientedHomology G q) :
    K.toImageOrientedHomologyEquiv hf G q x =
      orientedHomologyMap (SimplicialMap.toImage K f) G q x := by rfl
end InclusionAndImage
/-! ### 2. Additivity of oriented homology over pairwise vertex-disjoint supremums -/
section DisjointSupremum
variable {α : Type u} {β : Type v} {ι : Type z}
private lemma mem_iSup_faces {L : ι → PreAbstractSimplicialComplex α} {σ : Finset α} :
    σ ∈ ⨆ u : ι, L u ↔ ∃ u : ι, σ ∈ L u := by
  change σ ∈ (⨆ u : ι, L u).faces ↔ _; simp only [iSup, sSup, Set.mem_iUnion, Set.mem_range]
  exact ⟨fun ⟨_, ⟨u, rfl⟩, h⟩ ↦ ⟨u, h⟩, fun ⟨u, h⟩ ↦ ⟨_, ⟨u, rfl⟩, h⟩⟩
private lemma existsUnique_mem_of_disjoint_vertices {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    {σ : Finset α} (hσ : σ ∈ ⨆ u : ι, L u) : ∃! u : ι, σ ∈ L u := by
  obtain ⟨u, hu⟩ := mem_iSup_faces.mp hσ; refine ⟨u, hu, fun v hv ↦ ?_⟩
  by_contra huv; obtain ⟨x, hx⟩ := ((L v).isRelLowerSet_faces hv).1
  exact Set.disjoint_left.mp (hdisj huv)
    (mem_vertices_of_mem (K := L v) hv hx) (mem_vertices_of_mem (K := L u) hu hx)

/-- Canonical `ℤ`-linear isomorphism `(⨁ u, C_q(L u; G)) ≃ₗ[ℤ] C_q(⨆ u, L u; G)` when the
active vertex sets `(L u).vertices` are pairwise disjoint. -/
def iSupOrientedChainEquiv [DecidableEq ι] {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (⨁ u : ι, (L u).OrientedChain G q) ≃ₗ[ℤ] (⨆ u : ι, L u).OrientedChain G q :=
  let S := ⨆ u : ι, L u
  let fwd : (⨁ u : ι, (L u).OrientedChain G q) →ₗ[ℤ] S.OrientedChain G q :=
    DirectSum.toModule ℤ ι (S.OrientedChain G q) fun u ↦
      orientedInclusionChainMap (le_iSup L u) G q
  let bwdGen (t : S.OrderedSimplex q) : G →+ (⨁ u : ι, (L u).OrientedChain G q) :=
    let hex := existsUnique_mem_of_disjoint_vertices hdisj t.map_univ_mem'
    let u := Classical.choose hex.exists
    let hu : Finset.univ.map ⟨t, t.injective⟩ ∈ L u := Classical.choose_spec hex.exists
    let t' : (L u).OrderedSimplex q := ⟨t, t.injective, hu⟩
    AddMonoidHom.mk'
      (fun g ↦ DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedChain G q) u
        ((L u).orientedSimplexChain G t' g))
      (fun a b ↦ by simp)
  have hbwd_perm : ∀ (t : S.OrderedSimplex q) (σ : Equiv.Perm (Fin (q + 1))) (g : G),
      bwdGen (t.perm σ) g = (Equiv.Perm.sign σ : ℤ) • bwdGen t g := fun t σ g ↦ by
    have hex₁ := existsUnique_mem_of_disjoint_vertices hdisj (t.perm σ).map_univ_mem'
    have hex₂ := existsUnique_mem_of_disjoint_vertices hdisj t.map_univ_mem'
    have hu₁ : Finset.univ.map ⟨t.perm σ, (t.perm σ).injective⟩ ∈
        L (Classical.choose hex₁.exists) :=
      Classical.choose_spec hex₁.exists
    have hu₂ : Finset.univ.map ⟨t, t.injective⟩ ∈ L (Classical.choose hex₂.exists) :=
      Classical.choose_spec hex₂.exists
    have hmap_eq : Finset.univ.map ⟨t.perm σ, (t.perm σ).injective⟩ =
        Finset.univ.map ⟨t, t.injective⟩ := by
      rw [← OrderedSimplex.faceFinset_def, ← OrderedSimplex.faceFinset_def, t.faceFinset_perm]
    have hu_eq : Classical.choose hex₁.exists = Classical.choose hex₂.exists :=
      hex₂.unique (hmap_eq ▸ hu₁) hu₂
    change DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedChain G q) (Classical.choose hex₁.exists)
        ((L (Classical.choose hex₁.exists)).orientedSimplexChain G
          ⟨t.perm σ, (t.perm σ).injective, hu₁⟩ g) =
      (Equiv.Perm.sign σ : ℤ) • DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedChain G q)
        (Classical.choose hex₂.exists)
        ((L (Classical.choose hex₂.exists)).orientedSimplexChain G ⟨t, t.injective, hu₂⟩ g)
    generalize Classical.choose hex₁.exists = u₁ at hu_eq hu₁ ⊢
    generalize Classical.choose hex₂.exists = u₂ at hu_eq hu₂ ⊢
    subst hu_eq
    let t₀ : (L u₁).OrderedSimplex q := ⟨t, t.injective, hu₂⟩
    have hperm_eq : (⟨t.perm σ, (t.perm σ).injective, hu₁⟩ : (L u₁).OrderedSimplex q) =
        t₀.perm σ := by
      ext i; simp [t₀]
    rw [hperm_eq, (L u₁).orientedSimplexChain_perm, map_zsmul]
  let bwd : S.OrientedChain G q →ₗ[ℤ] (⨁ u : ι, (L u).OrientedChain G q) :=
    liftOrientedChain bwdGen hbwd_perm
  LinearEquiv.ofLinearMap fwd bwd
    (orientedChain_ext fun t g ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      dsimp only [bwd, fwd]
      rw [liftOrientedChain_apply]
      dsimp only [bwdGen]
      rw [AddMonoidHom.mk'_apply, DirectSum.toModule_lof,
        orientedInclusionChainMap_orientedSimplexChain]
      congr 1)
    (DirectSum.linearMap_ext ℤ fun u ↦ orientedChain_ext fun s g ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      dsimp only [fwd, bwd]
      rw [DirectSum.toModule_lof, orientedInclusionChainMap_orientedSimplexChain,
        liftOrientedChain_apply]
      dsimp only [bwdGen]
      rw [AddMonoidHom.mk'_apply]
      have hex := existsUnique_mem_of_disjoint_vertices hdisj (s.ofLE (le_iSup L u)).map_univ_mem'
      have hu₀ : Finset.univ.map ⟨s.ofLE (le_iSup L u), (s.ofLE (le_iSup L u)).injective⟩ ∈
          L (Classical.choose hex.exists) :=
        Classical.choose_spec hex.exists
      have hmap_s : Finset.univ.map ⟨s.ofLE (le_iSup L u), (s.ofLE (le_iSup L u)).injective⟩ =
          Finset.univ.map ⟨s, s.injective⟩ := by
        ext x; simp
      have hu_eq : Classical.choose hex.exists = u :=
        hex.unique hu₀ (hmap_s.symm ▸ s.map_univ_mem')
      change DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedChain G q) (Classical.choose hex.exists)
        ((L (Classical.choose hex.exists)).orientedSimplexChain G ⟨_, _, hu₀⟩ g) = _
      generalize Classical.choose hex.exists = u₀ at hu_eq hu₀ ⊢
      subst hu_eq
      congr 1)

@[simp] theorem iSupOrientedChainEquiv_lof [DecidableEq ι]
    {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ) (u : ι) (x : (L u).OrientedChain G q) :
    iSupOrientedChainEquiv hdisj G q
        (DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedChain G q) u x) =
      orientedInclusionChainMap (le_iSup L u) G q x := by
  simp [iSupOrientedChainEquiv]

/-- Canonical `ℤ`-linear isomorphism `(⨁ u, H_q(L u; G)) ≃ₗ[ℤ] H_q(⨆ u, L u; G)` when the
active vertex sets `(L u).vertices` are pairwise disjoint. -/
private def iSupOrientedBoundarySum [DecidableEq ι] (L : ι → PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (r : ℕ) :
    (⨁ u : ι, (L u).OrientedChain G (r + 1)) →ₗ[ℤ] (⨁ u : ι, (L u).OrientedChain G r) :=
  DirectSum.toModule ℤ ι _ fun u ↦
    (DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedChain G r) u).comp ((L u).orientedBoundary G r)

private lemma iSupOrientedBoundarySum_apply [DecidableEq ι] (L : ι → PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (r : ℕ) (x : ⨁ u : ι, (L u).OrientedChain G (r + 1)) (u : ι) :
    iSupOrientedBoundarySum L G r x u = (L u).orientedBoundary G r (x u) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i c =>
    change iSupOrientedBoundarySum L G r (DirectSum.lof ℤ ι _ i c) u =
      (L u).orientedBoundary G r (DirectSum.of (fun j ↦ (L j).OrientedChain G (r + 1)) i c u)
    dsimp only [iSupOrientedBoundarySum]
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    by_cases hiu : i = u
    · subst hiu; rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i u _ (Ne.symm hiu),
        DirectSum.of_eq_of_ne i u _ (Ne.symm hiu), map_zero]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma iSupOrientedBoundarySum_comm_symm [DecidableEq ι]
    {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    (G : Type w) [AddCommGroup G] (r : ℕ) :
    (iSupOrientedBoundarySum L G r).comp (iSupOrientedChainEquiv hdisj G (r + 1)).symm.toLinearMap =
      (iSupOrientedChainEquiv hdisj G r).symm.toLinearMap.comp
        ((⨆ u : ι, L u).orientedBoundary G r) := by
  have hd_comm : ((⨆ u : ι, L u).orientedBoundary G r).comp
      (iSupOrientedChainEquiv hdisj G (r + 1)).toLinearMap =
      (iSupOrientedChainEquiv hdisj G r).toLinearMap.comp (iSupOrientedBoundarySum L G r) :=
    DirectSum.linearMap_ext ℤ fun u ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, iSupOrientedChainEquiv_lof,
        iSupOrientedBoundarySum, DirectSum.toModule_lof]
      exact LinearMap.congr_fun (orientedBoundary_comp_orientedInclusionChainMap
        (le_iSup L u) G r) x
  refine LinearMap.ext fun y ↦ (iSupOrientedChainEquiv hdisj G r).injective ?_
  have hc := LinearMap.congr_fun hd_comm ((iSupOrientedChainEquiv hdisj G (r + 1)).symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] at hc ⊢
  exact hc.symm

private lemma iSupOrientedChainEquiv_symm_mem_ker [DecidableEq ι]
    {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ)
    (z : LinearMap.ker ((⨆ u : ι, L u).orientedOutBoundary G q)) (u : ι) :
    (iSupOrientedChainEquiv hdisj G q).symm z.val u ∈
      LinearMap.ker ((L u).orientedOutBoundary G q) := by
  cases q with
  | zero => exact LinearMap.mem_ker.mpr rfl
  | succ r =>
    let zv : (⨆ i : ι, L i).OrientedChain G (r + 1) := z.val
    have hzk : (⨆ i : ι, L i).orientedOutBoundary G (r + 1) zv = 0 :=
        LinearMap.mem_ker.mp z.property
    rw [(⨆ i : ι, L i).orientedOutBoundary_succ] at hzk
    have hc := LinearMap.congr_fun (iSupOrientedBoundarySum_comm_symm hdisj G r) zv
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hzk, map_zero] at hc
    have hdu : iSupOrientedBoundarySum L G r
        ((iSupOrientedChainEquiv hdisj G (r + 1)).symm zv) u = 0 := by
      rw [show iSupOrientedBoundarySum L G r _ = 0 from hc]; rfl
    rw [iSupOrientedBoundarySum_apply] at hdu
    rw [LinearMap.mem_ker, (L u).orientedOutBoundary_succ]; exact hdu

private def iSupOrientedHomologyToSumFun [DecidableEq ι]
    {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ)
    (z : LinearMap.ker ((⨆ u : ι, L u).orientedOutBoundary G q)) :
    ⨁ u : ι, (L u).OrientedHomology G q := by
  classical
  let w := (iSupOrientedChainEquiv hdisj G q).symm z.val
  exact DirectSum.mk (fun u ↦ (L u).OrientedHomology G q) w.support
    fun u ↦ Submodule.Quotient.mk
      ⟨w u.val, iSupOrientedChainEquiv_symm_mem_ker hdisj G q z u.val⟩

private lemma iSupOrientedHomologyToSumFun_apply [DecidableEq ι]
    {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ)
    (z : LinearMap.ker ((⨆ u : ι, L u).orientedOutBoundary G q)) (u : ι) :
    iSupOrientedHomologyToSumFun hdisj G q z u = Submodule.Quotient.mk
      ⟨(iSupOrientedChainEquiv hdisj G q).symm z.val u,
        iSupOrientedChainEquiv_symm_mem_ker hdisj G q z u⟩ := by
  classical
  dsimp only [iSupOrientedHomologyToSumFun]
  by_cases hu : u ∈ ((iSupOrientedChainEquiv hdisj G q).symm z.val).support
  · convert DirectSum.mk_apply_of_mem hu
  · convert DirectSum.mk_apply_of_notMem hu using 1
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [Submodule.mem_comap, Submodule.coe_subtype]
    let w0 : (L u).OrientedChain G q := (iSupOrientedChainEquiv hdisj G q).symm z.val u
    have hw0 : w0 = 0 := DFinsupp.notMem_support_iff.mp hu
    change w0 ∈ _; rw [hw0]; exact zero_mem _

private def iSupOrientedHomologyFwd [DecidableEq ι] (L : ι → PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (⨁ u : ι, (L u).OrientedHomology G q) →ₗ[ℤ] (⨆ u : ι, L u).OrientedHomology G q :=
  DirectSum.toModule ℤ ι ((⨆ u : ι, L u).OrientedHomology G q) fun u ↦
    orientedInclusionHomologyMap (le_iSup L u) G q

private def iSupOrientedHomologyBwd [DecidableEq ι] {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (⨆ u : ι, L u).OrientedHomology G q → (⨁ u : ι, (L u).OrientedHomology G q) :=
  let S := ⨆ u : ι, L u
  let toSumH := (AddMonoidHom.mk' (iSupOrientedHomologyToSumFun hdisj G q) fun z₁ z₂ ↦
    DirectSum.ext fun u ↦ by
      rw [DirectSum.add_apply, iSupOrientedHomologyToSumFun_apply,
        iSupOrientedHomologyToSumFun_apply, iSupOrientedHomologyToSumFun_apply,
        ← Submodule.Quotient.mk_add]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change ((iSupOrientedChainEquiv hdisj G q).symm (z₁.val + z₂.val)) u =
        ((iSupOrientedChainEquiv hdisj G q).symm z₁.val) u +
          ((iSupOrientedChainEquiv hdisj G q).symm z₂.val) u
      rw [map_add, DirectSum.add_apply]).toIntLinearMap
  Submodule.liftQ
    ((LinearMap.range (S.orientedBoundary G q)).comap
      (LinearMap.ker (S.orientedOutBoundary G q)).subtype)
    toSumH
    (fun ⟨z, _⟩ hzb ↦ by
      rw [LinearMap.mem_ker]
      rcases LinearMap.mem_range.mp (Submodule.mem_comap.mp hzb) with ⟨y, hy⟩
      simp only [Submodule.coe_subtype] at hy; subst hy
      apply DirectSum.ext (β := fun u : ι ↦ (L u).OrientedHomology G q); intro u
      change iSupOrientedHomologyToSumFun hdisj G q _ u = 0
      rw [iSupOrientedHomologyToSumFun_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
      have hc := LinearMap.congr_fun (iSupOrientedBoundarySum_comm_symm hdisj G q) y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
      exact ⟨(iSupOrientedChainEquiv hdisj G (q + 1)).symm y u,
        by change (L u).orientedBoundary G q _ = _; rw [← iSupOrientedBoundarySum_apply, hc]⟩)

private lemma iSupOrientedHomology_right_inv [DecidableEq ι]
    {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ) (y : (⨆ u : ι, L u).OrientedHomology G q) :
    iSupOrientedHomologyFwd L G q (iSupOrientedHomologyBwd hdisj G q y) = y := by
  classical
  rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨z, hz⟩, rfl⟩
  dsimp only [iSupOrientedHomologyBwd]
  rw [Submodule.liftQ_apply]
  let w := (iSupOrientedChainEquiv hdisj G q).symm z
  have hdsum_apply : ∀ {M : ι → Type (max u w)} [∀ i, AddCommGroup (M i)] (s : Finset ι)
      (f : ι → ⨁ i : ι, M i) (v : ι), (∑ u ∈ s, f u) v = ∑ u ∈ s, f u v := by
    intro M _ s f v
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, DirectSum.add_apply, ih]
  have hmk_eq : iSupOrientedHomologyToSumFun hdisj G q ⟨z, hz⟩ = ∑ u ∈ w.support,
      DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedHomology G q) u
        (Submodule.Quotient.mk
          ⟨w u, iSupOrientedChainEquiv_symm_mem_ker hdisj G q ⟨z, hz⟩ u⟩) := by
    apply DirectSum.ext; intro v
    rw [iSupOrientedHomologyToSumFun_apply, hdsum_apply]
    by_cases hv : v ∈ w.support
    · rw [Finset.sum_eq_single v
        (fun u _ huv ↦ by rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne u v _ (Ne.symm huv)])
        (fun hnot ↦ False.elim (hnot hv)), DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · rw [Finset.sum_eq_zero fun u hu ↦ by
        have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne u v _ (Ne.symm huv)]]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      rw [Submodule.mem_comap, Submodule.coe_subtype]
      let wv : (L v).OrientedChain G q := w v
      have hwv : wv = 0 := DFinsupp.notMem_support_iff.mp hv
      change wv ∈ _; rw [hwv]; exact zero_mem _
  change iSupOrientedHomologyFwd L G q (iSupOrientedHomologyToSumFun hdisj G q ⟨z, hz⟩) = _
  rw [hmk_eq, map_sum]
  have hsum_chain : ∑ u ∈ w.support, orientedInclusionChainMap (le_iSup L u) G q (w u) = z := by
    have hw_sum : (∑ u ∈ w.support,
        DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedChain G q) u (w u)) = w := by
      apply DirectSum.ext; intro v; rw [hdsum_apply]
      by_cases hv : v ∈ w.support
      · rw [Finset.sum_eq_single v
          (fun u _ huv ↦ by rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne u v _ (Ne.symm huv)])
          (fun hnot ↦ False.elim (hnot hv)), DirectSum.lof_eq_of, DirectSum.of_eq_same]
      · rw [Finset.sum_eq_zero fun u hu ↦ by
          have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne u v _ (Ne.symm huv)]]
        exact (DFinsupp.notMem_support_iff.mp hv).symm
    have happ := congrArg (iSupOrientedChainEquiv hdisj G q) hw_sum
    rw [map_sum, LinearEquiv.apply_symm_apply] at happ
    simpa only [iSupOrientedChainEquiv_lof] using happ
  simp only [iSupOrientedHomologyFwd, DirectSum.toModule_lof, orientedInclusionHomologyMap_mk]
  have hq_sum : ∀ (s : Finset ι)
      (f : ι → LinearMap.ker ((⨆ i : ι, L i).orientedOutBoundary G q)),
      (∑ u ∈ s, (Submodule.Quotient.mk (f u) : (⨆ i : ι, L i).OrientedHomology G q)) =
        Submodule.Quotient.mk ⟨∑ u ∈ s, (f u).val,
          Submodule.sum_mem _ fun u _ ↦ (f u).property⟩ := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s has ih =>
      rw [Finset.sum_cons, ih, ← Submodule.Quotient.mk_add]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (Finset.sum_cons has).symm)
  rw [hq_sum]; congr 1; apply Subtype.ext; exact hsum_chain

private lemma iSupOrientedHomology_left_inv [DecidableEq ι]
    {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ) (x : ⨁ u : ι, (L u).OrientedHomology G q) :
    iSupOrientedHomologyBwd hdisj G q (iSupOrientedHomologyFwd L G q x) = x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; dsimp only [iSupOrientedHomologyBwd]; rw [map_zero]
  | add a b ih₁ ih₂ =>
    rw [map_add]
    dsimp only [iSupOrientedHomologyBwd] at ih₁ ih₂ ⊢
    rw [map_add, ih₁, ih₂]
  | of u c =>
    rcases Submodule.Quotient.mk_surjective _ c with ⟨⟨x, hx⟩, rfl⟩
    have hlof_of : DirectSum.of (fun i ↦ (L i).OrientedHomology G q) u
        (Submodule.Quotient.mk ⟨x, hx⟩) =
        DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedHomology G q) u
          (Submodule.Quotient.mk ⟨x, hx⟩) := rfl
    rw [hlof_of]
    simp only [iSupOrientedHomologyFwd, DirectSum.toModule_lof, orientedInclusionHomologyMap_mk,
      iSupOrientedHomologyBwd, Submodule.liftQ_apply]
    apply DirectSum.ext; intro v
    change iSupOrientedHomologyToSumFun hdisj G q _ v = _
    rw [iSupOrientedHomologyToSumFun_apply]
    have hsymm : (iSupOrientedChainEquiv hdisj G q).symm
        (orientedInclusionChainMap (le_iSup L u) G q x) =
        DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedChain G q) u x := by
      rw [← iSupOrientedChainEquiv_lof hdisj G q u x, LinearEquiv.symm_apply_apply]
    by_cases hvu : v = u
    · subst hvu
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      congr 1; apply Subtype.ext
      change ((iSupOrientedChainEquiv hdisj G q).symm
        (orientedInclusionChainMap (le_iSup L v) G q x)) v = x
      rw [hsymm, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne u v _ hvu]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      rw [Submodule.mem_comap, Submodule.coe_subtype]
      let cv : (L v).OrientedChain G q :=
        (iSupOrientedChainEquiv hdisj G q).symm
          (orientedInclusionChainMap (le_iSup L u) G q x) v
      have hcv : cv = 0 := by
        dsimp only [cv]; rw [hsymm, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne u v _ hvu]
      change cv ∈ _; rw [hcv]; exact zero_mem _

/-- Canonical `ℤ`-linear isomorphism `(⨁ u, H_q(L u; G)) ≃ₗ[ℤ] H_q(⨆ u, L u; G)` when the
active vertex sets `(L u).vertices` are pairwise disjoint. -/
def iSupOrientedHomologyEquiv [DecidableEq ι] {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (⨁ u : ι, (L u).OrientedHomology G q) ≃ₗ[ℤ] (⨆ u : ι, L u).OrientedHomology G q :=
  { iSupOrientedHomologyFwd L G q with
    invFun := iSupOrientedHomologyBwd hdisj G q
    left_inv := fun x ↦ by
      rw [LinearMap.toFun_eq_coe]
      exact iSupOrientedHomology_left_inv hdisj G q x
    right_inv := fun y ↦ by
      rw [LinearMap.toFun_eq_coe]
      exact iSupOrientedHomology_right_inv hdisj G q y }

theorem iSupOrientedHomologyEquiv_lof [DecidableEq ι]
    {L : ι → PreAbstractSimplicialComplex α}
    (hdisj : Pairwise fun u v ↦ Disjoint (L u).vertices (L v).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ) (u : ι) (x : (L u).OrientedHomology G q) :
    iSupOrientedHomologyEquiv hdisj G q
        (DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedHomology G q) u x) =
      orientedInclusionHomologyMap (le_iSup L u) G q x := by
  change iSupOrientedHomologyFwd L G q
      (DirectSum.lof ℤ ι (fun i ↦ (L i).OrientedHomology G q) u x) = _
  dsimp only [iSupOrientedHomologyFwd]
  exact DirectSum.toModule_lof ℤ (M := fun i ↦ (L i).OrientedHomology G q) u x

private def iSupMapOrientedHomologyFwd [DecidableEq ι] [DecidableEq α]
    (K₀ : PreAbstractSimplicialComplex β) {ξ : ι → β → α}
    (hξ : ∀ u : ι, Function.Injective (ξ u)) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (⨁ _ : ι, K₀.OrientedHomology G q) →ₗ[ℤ] (⨆ u : ι, K₀.map (ξ u)).OrientedHomology G q :=
  DirectSum.toModule ℤ ι ((⨆ u : ι, K₀.map (ξ u)).OrientedHomology G q) fun u ↦
    (orientedInclusionHomologyMap (le_iSup (fun i ↦ K₀.map (ξ i)) u) G q).comp
      (K₀.toImageOrientedHomologyEquiv (hξ u) G q).toLinearMap

private def iSupMapOrientedHomologyBwd [DecidableEq ι] [DecidableEq α]
    (K₀ : PreAbstractSimplicialComplex β) {ξ : ι → β → α}
    (hξ : ∀ u : ι, Function.Injective (ξ u))
    (hdisj : Pairwise fun u v ↦ Disjoint (K₀.map (ξ u)).vertices (K₀.map (ξ v)).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (⨆ u : ι, K₀.map (ξ u)).OrientedHomology G q → (⨁ _ : ι, K₀.OrientedHomology G q) :=
  fun z ↦
    (DirectSum.toModule ℤ ι (⨁ _ : ι, K₀.OrientedHomology G q) fun u ↦
      (DirectSum.lof ℤ ι (fun _ : ι ↦ K₀.OrientedHomology G q) u).comp
        (K₀.toImageOrientedHomologyEquiv (hξ u) G q).symm.toLinearMap)
      ((iSupOrientedHomologyEquiv hdisj G q).symm z)

/-- Canonical `ℤ`-linear isomorphism `(⨁ u, H_q(K₀; G)) ≃ₗ[ℤ] H_q(⨆ u, K₀.map (ξ u); G)` for a
family of injective vertex embeddings `ξ u : β → α` with pairwise vertex-disjoint images. -/
def iSupMapOrientedHomologyEquiv [DecidableEq ι] [DecidableEq α]
    (K₀ : PreAbstractSimplicialComplex β) {ξ : ι → β → α}
    (hξ : ∀ u : ι, Function.Injective (ξ u))
    (hdisj : Pairwise fun u v ↦ Disjoint (K₀.map (ξ u)).vertices (K₀.map (ξ v)).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (⨁ _ : ι, K₀.OrientedHomology G q) ≃ₗ[ℤ] (⨆ u : ι, K₀.map (ξ u)).OrientedHomology G q :=
  { iSupMapOrientedHomologyFwd K₀ hξ G q with
    invFun := iSupMapOrientedHomologyBwd K₀ hξ hdisj G q
    left_inv := fun w ↦ by
      rw [LinearMap.toFun_eq_coe]
      induction w using DirectSum.induction_on with
      | zero =>
        rw [(iSupMapOrientedHomologyFwd K₀ hξ G q).map_zero]
        dsimp only [iSupMapOrientedHomologyBwd]
        rw [(iSupOrientedHomologyEquiv hdisj G q).symm.map_zero, LinearMap.map_zero]
      | add a b ih₁ ih₂ =>
        rw [(iSupMapOrientedHomologyFwd K₀ hξ G q).map_add]
        dsimp only [iSupMapOrientedHomologyBwd] at ih₁ ih₂ ⊢
        rw [(iSupOrientedHomologyEquiv hdisj G q).symm.map_add, LinearMap.map_add, ih₁, ih₂]
      | of u x =>
        have hlof_of : DirectSum.of (fun _ : ι ↦ K₀.OrientedHomology G q) u x =
            DirectSum.lof ℤ ι (fun _ : ι ↦ K₀.OrientedHomology G q) u x := rfl
        rw [hlof_of]
        dsimp only [iSupMapOrientedHomologyFwd, iSupMapOrientedHomologyBwd]
        rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hlof : (iSupOrientedHomologyEquiv hdisj G q).symm
            (orientedInclusionHomologyMap (le_iSup (fun i ↦ K₀.map (ξ i)) u) G q
              (K₀.toImageOrientedHomologyEquiv (hξ u) G q x)) =
            DirectSum.lof ℤ ι (fun i ↦ (K₀.map (ξ i)).OrientedHomology G q) u
              (K₀.toImageOrientedHomologyEquiv (hξ u) G q x) := by
          apply (iSupOrientedHomologyEquiv hdisj G q).injective
          rw [LinearEquiv.apply_symm_apply, iSupOrientedHomologyEquiv_lof]
        rw [hlof, DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply]
    right_inv := fun z ↦ by
      rw [LinearMap.toFun_eq_coe]
      let stepInv : (⨁ i : ι, (K₀.map (ξ i)).OrientedHomology G q) →ₗ[ℤ]
          (⨁ _ : ι, K₀.OrientedHomology G q) :=
        DirectSum.toModule ℤ ι (⨁ _ : ι, K₀.OrientedHomology G q) fun u ↦
          (DirectSum.lof ℤ ι (fun _ : ι ↦ K₀.OrientedHomology G q) u).comp
            (K₀.toImageOrientedHomologyEquiv (hξ u) G q).symm.toLinearMap
      have hcomp : (iSupMapOrientedHomologyFwd K₀ hξ G q).comp stepInv =
          (iSupOrientedHomologyEquiv hdisj G q).toLinearMap :=
        DirectSum.linearMap_ext ℤ fun u ↦ LinearMap.ext fun y ↦ by
          simp only [LinearMap.comp_apply, iSupMapOrientedHomologyFwd, stepInv,
            DirectSum.toModule_lof, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
            iSupOrientedHomologyEquiv_lof]
      change ((iSupMapOrientedHomologyFwd K₀ hξ G q).comp stepInv)
          ((iSupOrientedHomologyEquiv hdisj G q).symm z) = z
      rw [hcomp, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] }

theorem iSupMapOrientedHomologyEquiv_lof [DecidableEq ι] [DecidableEq α]
    (K₀ : PreAbstractSimplicialComplex β) {ξ : ι → β → α}
    (hξ : ∀ u : ι, Function.Injective (ξ u))
    (hdisj : Pairwise fun u v ↦ Disjoint (K₀.map (ξ u)).vertices (K₀.map (ξ v)).vertices)
    (G : Type w) [AddCommGroup G] (q : ℕ) (u : ι) (x : K₀.OrientedHomology G q) :
    iSupMapOrientedHomologyEquiv K₀ hξ hdisj G q
        (DirectSum.lof ℤ ι (fun _ : ι ↦ K₀.OrientedHomology G q) u x) =
      orientedHomologyMap
        ((SimplicialMap.toImage K₀ (ξ u)).codomainExtend (le_iSup (fun i ↦ K₀.map (ξ i)) u))
        G q x := by
  change iSupMapOrientedHomologyFwd K₀ hξ G q
      (DirectSum.lof ℤ ι (fun _ : ι ↦ K₀.OrientedHomology G q) u x) = _
  dsimp only [iSupMapOrientedHomologyFwd]
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    toImageOrientedHomologyEquiv_apply, orientedInclusionHomologyMap_eq_orientedHomologyMap,
    ← LinearMap.comp_apply, ← orientedHomologyMap_comp]
  congr 2; exact DFunLike.ext _ _ fun b ↦ by simp

/-- Rank multiplicativity `finrank ℤ H_q(⨆ u, K₀.map (ξ u); ℤ) = |ι| * finrank ℤ H_q(K₀; ℤ)`
when `H_q(K₀; ℤ)` is free and finitely generated over `ℤ`. -/
theorem finrank_iSupMap_orientedHomology [Fintype ι] [DecidableEq α]
    (K₀ : PreAbstractSimplicialComplex β) [Finite K₀.vertices] {ξ : ι → β → α}
    (hξ : ∀ u : ι, Function.Injective (ξ u))
    (hdisj : Pairwise fun u v ↦ Disjoint (K₀.map (ξ u)).vertices (K₀.map (ξ v)).vertices)
    (q : ℕ) [Module.Free ℤ (K₀.OrientedHomology ℤ q)] :
    Module.finrank ℤ ((⨆ u : ι, K₀.map (ξ u)).OrientedHomology ℤ q) =
      Fintype.card ι * Module.finrank ℤ (K₀.OrientedHomology ℤ q) := by
  classical
  rw [← (iSupMapOrientedHomologyEquiv K₀ hξ hdisj ℤ q).finrank_eq]
  let b := Module.Free.chooseBasis ℤ (K₀.OrientedHomology ℤ q)
  let κ := Module.Free.ChooseBasisIndex ℤ (K₀.OrientedHomology ℤ q)
  have _ : Fintype κ := Module.Free.ChooseBasisIndex.fintype ℤ (K₀.OrientedHomology ℤ q)
  let eProd : (⨁ _ : ι, K₀.OrientedHomology ℤ q) ≃ₗ[ℤ] (ι × κ →₀ ℤ) :=
    LinearEquiv.ofLinearMap
      (DirectSum.toModule ℤ ι (ι × κ →₀ ℤ) fun u ↦
        (Finsupp.lmapDomain ℤ ℤ (Prod.mk u)).comp b.repr.toLinearMap)
      (Finsupp.lsum ℤ fun p : ι × κ ↦
        (DirectSum.lof ℤ ι (fun _ : ι ↦ K₀.OrientedHomology ℤ q) p.1).comp
          ({ toFun := fun n : ℤ ↦ n • b p.2
             map_add' := fun m n ↦ add_smul m n (b p.2)
             map_smul' := fun m n ↦ by simp [mul_smul] } : ℤ →ₗ[ℤ] K₀.OrientedHomology ℤ q))
      (Finsupp.lhom_ext fun ⟨u, k⟩ n ↦ by simp [Finsupp.mapDomain_single])
      (DirectSum.linearMap_ext ℤ fun u ↦ b.ext fun k ↦ by simp [Finsupp.mapDomain_single])
  rw [eProd.finrank_eq, Module.finrank_finsupp_self, Fintype.card_prod,
    b.repr.finrank_eq, Module.finrank_finsupp_self]
end DisjointSupremum
/-! ### 3. Relative oriented chains, boundaries, homology, and long exact sequence -/
section RelativeHomology
variable {α : Type u}
/-- The `q`-th relative oriented simplicial chain module `C_q(K, M; G) = C_q(K; G) / C_q(M; G)`
of a subcomplex pair `M ≤ K`. -/
abbrev OrientedRelChain (K M : PreAbstractSimplicialComplex α) (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] (q : ℕ) : Type (max u w) :=
  K.OrientedChain G q ⧸ LinearMap.range (orientedInclusionChainMap hMK G q)
/-- Canonical chain quotient map `p_q : C_q(K; G) → C_q(K, M; G)`. -/
def orientedRelQuotientChainMap {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    K.OrientedChain G q →ₗ[ℤ] OrientedRelChain K M hMK G q :=
  Submodule.mkQ (LinearMap.range (orientedInclusionChainMap hMK G q))
@[simp] theorem orientedRelQuotientChainMap_surjective {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    Function.Surjective (orientedRelQuotientChainMap hMK G q) := Submodule.mkQ_surjective _
@[simp] theorem orientedRelQuotientChainMap_comp_inclusion {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (orientedRelQuotientChainMap hMK G q).comp (orientedInclusionChainMap hMK G q) = 0 := by
  apply LinearMap.ext; intro x; simp [orientedRelQuotientChainMap]
theorem ker_orientedRelQuotientChainMap {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    LinearMap.ker (orientedRelQuotientChainMap hMK G q) =
      LinearMap.range (orientedInclusionChainMap hMK G q) := Submodule.ker_mkQ _
/-- Under a linear order on `α`, `OrientedRelChain K M hMK G q` is canonically isomorphic to
finitely supported functions on `q`-faces of `K` outside `M`. -/
def orientedRelChainEquivRelFaceCell [LinearOrder α] {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    OrientedRelChain K M hMK G q ≃ₗ[ℤ] ({c : K.FaceCell q // c.val.val ∉ M} →₀ G) := by
  classical
  let proj : (K.FaceCell q →₀ G) →ₗ[ℤ] ({c : K.FaceCell q // c.val.val ∉ M} →₀ G) :=
    Finsupp.lsum ℤ fun c : K.FaceCell q ↦
      if hc : c.val.val ∉ M then
        { toFun := fun g ↦ Finsupp.single ⟨c, hc⟩ g, map_add' := Finsupp.single_add _,
          map_smul' := fun n g ↦ by simp [Finsupp.smul_single] }
      else 0
  let toRel : K.OrientedChain G q →ₗ[ℤ] ({c : K.FaceCell q // c.val.val ∉ M} →₀ G) :=
    proj.comp (K.orientedChainEquivFaceCell G q).toLinearMap
  have hvan : LinearMap.range (orientedInclusionChainMap hMK G q) ≤ LinearMap.ker toRel := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]
    dsimp only [toRel, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [orientedChainEquivFaceCell_orientedInclusionChainMap]
    generalize M.orientedChainEquivFaceCell G q x = y
    induction y using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero, map_zero]
    | add _ _ ih₁ ih₂ => rw [Finsupp.mapDomain_add, map_add, ih₁, ih₂, add_zero]
    | single d g =>
      rw [Finsupp.mapDomain_single]; dsimp only [proj]; rw [Finsupp.lsum_single]
      have hdM : ¬ (⟨⟨d.val.val, hMK d.val.property⟩, d.property⟩ : K.FaceCell q).val.val ∉ M :=
          not_not.mpr d.val.property
      rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hdM h)]; rfl
  let fwd : OrientedRelChain K M hMK G q →ₗ[ℤ] ({c : K.FaceCell q // c.val.val ∉ M} →₀ G) :=
    Submodule.liftQ _ toRel hvan
  let bwd : ({c : K.FaceCell q // c.val.val ∉ M} →₀ G) →ₗ[ℤ] OrientedRelChain K M hMK G q :=
    Finsupp.lsum ℤ fun c ↦
      (orientedRelQuotientChainMap hMK G q).comp
        ((K.orientedChainEquivFaceCell G q).symm.toLinearMap.comp
          ({ toFun := fun g ↦ Finsupp.single c.val g
             map_add' := Finsupp.single_add _
             map_smul' := fun n g ↦ by simp [Finsupp.smul_single] } :
            G →ₗ[ℤ] (K.FaceCell q →₀ G)))
  refine LinearEquiv.ofLinearMap fwd bwd
    (Finsupp.lhom_ext fun c g ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]; dsimp only [bwd, fwd]
      rw [Finsupp.lsum_single]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        orientedRelQuotientChainMap, Submodule.mkQ_apply, Submodule.liftQ_apply]
      dsimp only [toRel]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      dsimp only [proj]; rw [Finsupp.lsum_single]; split_ifs with hc
      · exact False.elim (c.property hc)
      · rfl)
    (Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [← (K.orientedChainEquivFaceCell G q).symm_apply_apply x]
      generalize K.orientedChainEquivFaceCell G q x = y
      induction y using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | single c g =>
        by_cases hc : c.val.val ∉ M
        · dsimp only [fwd, bwd]; rw [Submodule.mkQ_apply, Submodule.liftQ_apply]; dsimp only [toRel]
          rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
          dsimp only [proj]; rw [Finsupp.lsum_single]; split_ifs
          change (Finsupp.lsum ℤ _ : _ →ₗ[ℤ] _)
            (Finsupp.single (⟨c, hc⟩ : {c : K.FaceCell q // c.val.val ∉ M}) g) = _
          rw [Finsupp.lsum_single]; rfl
        · let cM : M.FaceCell q := ⟨⟨c.val.val, Decidable.of_not_not hc⟩, c.property⟩
          have himg : (K.orientedChainEquivFaceCell G q).symm (Finsupp.single c g) =
              orientedInclusionChainMap hMK G q
                ((M.orientedChainEquivFaceCell G q).symm (Finsupp.single cM g)) := by
            apply (K.orientedChainEquivFaceCell G q).injective
            rw [LinearEquiv.apply_symm_apply, orientedChainEquivFaceCell_orientedInclusionChainMap,
              LinearEquiv.apply_symm_apply, Finsupp.mapDomain_single]
          rw [himg]
          have hq0 : Submodule.mkQ (LinearMap.range (orientedInclusionChainMap hMK G q))
              (orientedInclusionChainMap hMK G q
                ((M.orientedChainEquivFaceCell G q).symm (Finsupp.single cM g))) = 0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨_, rfl⟩
          rw [hq0, map_zero, map_zero])
/-- If every `q`-face of `K` already lies in `M`, then `C_q(K, M; G) = 0`. -/
theorem subsingleton_orientedRelChain_of_forall_mem {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] {q : ℕ}
    (hmem : ∀ σ ∈ K, σ.card = q + 1 → σ ∈ M) :
    Subsingleton (OrientedRelChain K M hMK G q) := by
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have _ : IsEmpty {c : K.FaceCell q // c.val.val ∉ M} :=
    ⟨fun c ↦ c.property (hmem c.val.val.val c.val.val.property c.val.property)⟩
  exact (orientedRelChainEquivRelFaceCell hMK G q).toEquiv.subsingleton
/-- When `M` and `K` have the same active vertex set, `C_0(K, M; G) = 0`. -/
theorem subsingleton_orientedRelChain_zero_of_vertices_eq {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (hV : M.vertices = K.vertices) (G : Type w) [AddCommGroup G] :
    Subsingleton (OrientedRelChain K M hMK G 0) :=
  subsingleton_orientedRelChain_of_forall_mem hMK G fun σ hσ hcard ↦ by
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    have hvK : v ∈ K.vertices := hσ; rwa [← hV] at hvK
/-- If every face of `K` has cardinality at most `q`, then `C_q(K, M; G) = 0`. -/
theorem subsingleton_orientedRelChain_of_card_le {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] {q : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ q) :
    Subsingleton (OrientedRelChain K M hMK G q) :=
  subsingleton_orientedRelChain_of_forall_mem hMK G fun σ hσ hcard ↦
    False.elim (by have := hdim σ hσ; omega)

/-- Target module family for the outgoing relative boundary in degree `q`. -/
abbrev OrientedRelPrevChain (K M : PreAbstractSimplicialComplex α) (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] : ℕ → Type (max u w)
  | 0 => PUnit.{max u w + 1}
  | r + 1 => OrientedRelChain K M hMK G r
/-- Additive group structure on `OrientedRelPrevChain K M hMK G q`. -/
instance instAddCommGroupOrientedRelPrevChain (K M : PreAbstractSimplicialComplex α)
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] : (q : ℕ) →
    AddCommGroup (OrientedRelPrevChain K M hMK G q)
  | 0 => inferInstance
  | _ + 1 => inferInstance
/-- `ℤ`-module structure on `OrientedRelPrevChain K M hMK G q`. -/
instance instModuleIntOrientedRelPrevChain (K M : PreAbstractSimplicialComplex α)
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] : (q : ℕ) →
    Module ℤ (OrientedRelPrevChain K M hMK G q)
  | 0 => inferInstance
  | _ + 1 => inferInstance
/-- Relative oriented boundary homomorphism `∂_q^{\mathrm{rel}} : C_{q+1}(K, M; G) → C_q(K, M; G)`.
-/
def orientedRelBoundary {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    OrientedRelChain K M hMK G (q + 1) →ₗ[ℤ] OrientedRelChain K M hMK G q :=
  Submodule.mapQ _ _ (K.orientedBoundary G q) fun _ hx ↦ by
    rcases LinearMap.mem_range.mp hx with ⟨m, rfl⟩
    exact Submodule.mem_comap.mpr ⟨M.orientedBoundary G q m,
      (LinearMap.congr_fun (orientedBoundary_comp_orientedInclusionChainMap hMK G q) m).symm⟩
@[simp] theorem orientedRelBoundary_comp_quotient {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (orientedRelBoundary hMK G q).comp (orientedRelQuotientChainMap hMK G (q + 1)) =
      (orientedRelQuotientChainMap hMK G q).comp (K.orientedBoundary G q) := by rfl
@[simp] theorem orientedRelBoundary_mk {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] (q : ℕ) (c : K.OrientedChain G (q + 1)) :
    orientedRelBoundary hMK G q (orientedRelQuotientChainMap hMK G (q + 1) c) =
      orientedRelQuotientChainMap hMK G q (K.orientedBoundary G q c) := by rfl
/-- Composition of consecutive relative oriented boundaries vanishes. -/
@[simp, grind =] theorem orientedRelBoundary_comp_orientedRelBoundary
    {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (orientedRelBoundary hMK G q).comp (orientedRelBoundary hMK G (q + 1)) = 0 := by
  apply Submodule.linearMap_qext; apply LinearMap.ext; intro c
  change orientedRelBoundary hMK G q
    (orientedRelBoundary hMK G (q + 1) (orientedRelQuotientChainMap hMK G (q + 2) c)) = 0
  rw [orientedRelBoundary_mk, orientedRelBoundary_mk, K.orientedBoundary_apply_orientedBoundary,
    map_zero]
/-- Outgoing relative boundary `∂_q^{\mathrm{rel,out}}`: `0` at `0`, `orientedRelBoundary` at
`r + 1`. -/
def orientedRelOutBoundary {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] :
    (q : ℕ) → OrientedRelChain K M hMK G q →ₗ[ℤ] OrientedRelPrevChain K M hMK G q
  | 0 => 0
  | r + 1 => orientedRelBoundary hMK G r
@[simp, grind =] theorem orientedRelOutBoundary_zero {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] : orientedRelOutBoundary hMK G 0 = 0 := by rfl
@[simp, grind =] theorem orientedRelOutBoundary_succ {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (r : ℕ) :
    orientedRelOutBoundary hMK G (r + 1) = orientedRelBoundary hMK G r := by rfl
@[simp, grind =] theorem orientedRelOutBoundary_comp_orientedRelBoundary
    {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K) (G : Type w) [AddCommGroup G] :
    (q : ℕ) → (orientedRelOutBoundary hMK G q).comp (orientedRelBoundary hMK G q) = 0
  | 0 => by apply LinearMap.ext; intro; rfl
  | r + 1 => orientedRelBoundary_comp_orientedRelBoundary hMK G r
theorem orientedRelBoundary_le_ker_orientedRelOutBoundary {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    LinearMap.range (orientedRelBoundary hMK G q) ≤
      LinearMap.ker (orientedRelOutBoundary hMK G q) :=
  LinearMap.range_le_ker_iff.mpr (orientedRelOutBoundary_comp_orientedRelBoundary hMK G q)
/-- The `q`-th relative oriented simplicial homology group `H_q(K, M; G)` of `M ≤ K`. -/
abbrev OrientedRelHomology (K M : PreAbstractSimplicialComplex α) (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] (q : ℕ) : Type (max u w) :=
  LinearMap.ker (orientedRelOutBoundary hMK G q) ⧸
    (LinearMap.range (orientedRelBoundary hMK G q)).comap
      (LinearMap.ker (orientedRelOutBoundary hMK G q)).subtype
theorem map_mem_ker_orientedRelOutBoundary {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] :
    ∀ {q : ℕ} {x : K.OrientedChain G q}, x ∈ LinearMap.ker (K.orientedOutBoundary G q) →
      orientedRelQuotientChainMap hMK G q x ∈ LinearMap.ker (orientedRelOutBoundary hMK G q)
  | 0, _, _ => LinearMap.mem_ker.mpr rfl
  | r + 1, x, hx => by
    rw [LinearMap.mem_ker, K.orientedOutBoundary_succ] at hx
    rw [LinearMap.mem_ker, orientedRelOutBoundary_succ, orientedRelBoundary_mk, hx, map_zero]

/-- Quotient homomorphism `ϖ_q : H_q(K; G) → H_q(K, M; G)` in the homology sequence of `(K, M)`.
-/
def orientedRelQuotientHomologyMap {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    K.OrientedHomology G q →ₗ[ℤ] OrientedRelHomology K M hMK G q :=
  Submodule.mapQ _ _
    ((orientedRelQuotientChainMap hMK G q).restrict
      (p := LinearMap.ker (K.orientedOutBoundary G q))
      (q := LinearMap.ker (orientedRelOutBoundary hMK G q)) fun _ hx ↦
        map_mem_ker_orientedRelOutBoundary hMK G hx)
    (fun ⟨_, _⟩ hxb ↦ by
      rcases LinearMap.mem_range.mp hxb with ⟨y, rfl⟩
      simp only [Submodule.mem_comap, LinearMap.mem_range, LinearMap.restrict_apply,
        Submodule.coe_subtype]
      exact ⟨orientedRelQuotientChainMap hMK G (q + 1) y, orientedRelBoundary_mk hMK G q y⟩)

@[simp] theorem orientedRelQuotientHomologyMap_mk {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ)
    (z : LinearMap.ker (K.orientedOutBoundary G q)) :
    orientedRelQuotientHomologyMap hMK G q (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨orientedRelQuotientChainMap hMK G q z.val,
        map_mem_ker_orientedRelOutBoundary hMK G z.property⟩ := by rfl

private lemma relCycle_lift_exists {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] {q : ℕ}
    (z : LinearMap.ker (orientedRelOutBoundary hMK G (q + 1))) :
    ∃ (c : K.OrientedChain G (q + 1)) (m : M.OrientedChain G q),
      orientedRelQuotientChainMap hMK G (q + 1) c = z.val ∧
        K.orientedBoundary G q c = orientedInclusionChainMap hMK G q m ∧
        m ∈ LinearMap.ker (M.orientedOutBoundary G q) := by
  obtain ⟨c, hc⟩ := orientedRelQuotientChainMap_surjective hMK G (q + 1) z.val
  have hz_ker : orientedRelBoundary hMK G q z.val = 0 := LinearMap.mem_ker.mp z.property
  rw [← hc, orientedRelBoundary_mk] at hz_ker
  have hmem : K.orientedBoundary G q c ∈ LinearMap.range (orientedInclusionChainMap hMK G q) := by
    rw [← ker_orientedRelQuotientChainMap]; exact LinearMap.mem_ker.mpr hz_ker
  obtain ⟨m, hm⟩ := hmem
  refine ⟨c, m, hc, hm.symm, ?_⟩
  cases q with
  | zero => exact LinearMap.mem_ker.mpr rfl
  | succ r =>
    rw [LinearMap.mem_ker, M.orientedOutBoundary_succ]
    apply orientedInclusionChainMap_injective hMK G r
    have hcomm := LinearMap.congr_fun (orientedBoundary_comp_orientedInclusionChainMap hMK G r) m
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm, hm, K.orientedBoundary_apply_orientedBoundary, map_zero]

private lemma relCycle_lift_indep {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] {q : ℕ}
    {c₁ c₂ : K.OrientedChain G (q + 1)} {m₁ m₂ : M.OrientedChain G q}
    (hm₁ : m₁ ∈ LinearMap.ker (M.orientedOutBoundary G q))
    (hm₂ : m₂ ∈ LinearMap.ker (M.orientedOutBoundary G q))
    (hc : orientedRelQuotientChainMap hMK G (q + 1) c₁ =
      orientedRelQuotientChainMap hMK G (q + 1) c₂)
    (hb₁ : K.orientedBoundary G q c₁ = orientedInclusionChainMap hMK G q m₁)
    (hb₂ : K.orientedBoundary G q c₂ = orientedInclusionChainMap hMK G q m₂) :
    (Submodule.Quotient.mk ⟨m₁, hm₁⟩ : M.OrientedHomology G q) =
      Submodule.Quotient.mk ⟨m₂, hm₂⟩ := by
  have hdiff : c₁ - c₂ ∈ LinearMap.ker (orientedRelQuotientChainMap hMK G (q + 1)) := by
    rw [LinearMap.mem_ker, map_sub, hc, sub_self]
  rw [ker_orientedRelQuotientChainMap] at hdiff
  obtain ⟨u, hu⟩ := hdiff
  have hbu : orientedInclusionChainMap hMK G q (M.orientedBoundary G q u) =
      orientedInclusionChainMap hMK G q (m₁ - m₂) := by
    have hcomm := LinearMap.congr_fun (orientedBoundary_comp_orientedInclusionChainMap hMK G q) u
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm, hu, map_sub, hb₁, hb₂, ← map_sub]
  have hmu := orientedInclusionChainMap_injective hMK G q hbu
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap]
  exact ⟨u, hmu⟩

private def relCycleLiftHomology {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] {q : ℕ}
    (z : LinearMap.ker (orientedRelOutBoundary hMK G (q + 1))) : M.OrientedHomology G q :=
  let h := relCycle_lift_exists hMK G z
  let m := Classical.choose (Classical.choose_spec h)
  let hm := (Classical.choose_spec (Classical.choose_spec h)).2.2
  Submodule.Quotient.mk ⟨m, hm⟩

private lemma relCycleLiftHomology_eq {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] {q : ℕ}
    (z : LinearMap.ker (orientedRelOutBoundary hMK G (q + 1)))
    {c : K.OrientedChain G (q + 1)} {m : M.OrientedChain G q}
    (hc : orientedRelQuotientChainMap hMK G (q + 1) c = z.val)
    (hb : K.orientedBoundary G q c = orientedInclusionChainMap hMK G q m)
    (hm : m ∈ LinearMap.ker (M.orientedOutBoundary G q)) :
    relCycleLiftHomology hMK G z = Submodule.Quotient.mk ⟨m, hm⟩ := by
  have hs := Classical.choose_spec (Classical.choose_spec (relCycle_lift_exists hMK G z))
  exact relCycle_lift_indep hMK G hs.2.2 hm (hs.1.trans hc.symm) hs.2.1 hb

/-- Connecting homomorphism `∂_q : H_{q+1}(K, M; G) → H_q(M; G)` of the pair `(K, M)`. -/
def orientedConnectingHomologyMap {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    OrientedRelHomology K M hMK G (q + 1) →ₗ[ℤ] M.OrientedHomology G q :=
  let onCycles : LinearMap.ker (orientedRelOutBoundary hMK G (q + 1)) →ₗ[ℤ]
      M.OrientedHomology G q :=
    { toFun := relCycleLiftHomology hMK G
      map_add' := fun z₁ z₂ ↦ by
        obtain ⟨c₁, m₁, hc₁, hb₁, hm₁⟩ := relCycle_lift_exists hMK G z₁
        obtain ⟨c₂, m₂, hc₂, hb₂, hm₂⟩ := relCycle_lift_exists hMK G z₂
        rw [relCycleLiftHomology_eq hMK G z₁ hc₁ hb₁ hm₁,
          relCycleLiftHomology_eq hMK G z₂ hc₂ hb₂ hm₂, ← Submodule.Quotient.mk_add]
        exact relCycleLiftHomology_eq hMK G (z₁ + z₂) (c := c₁ + c₂) (m := m₁ + m₂)
          (by change _ = z₁.val + z₂.val; rw [map_add, hc₁, hc₂])
          (by rw [map_add, hb₁, hb₂, ← map_add])
          (Submodule.add_mem _ hm₁ hm₂)
      map_smul' := fun n z ↦ by
        obtain ⟨c, m, hc, hb, hm⟩ := relCycle_lift_exists hMK G z
        rw [RingHom.id_apply, relCycleLiftHomology_eq hMK G z hc hb hm,
          ← Submodule.Quotient.mk_smul]
        exact relCycleLiftHomology_eq hMK G (n • z) (c := n • c) (m := n • m)
          (by change _ = n • z.val; rw [map_smul, hc])
          (by rw [map_smul, hb, ← map_smul])
          (Submodule.smul_mem _ n hm) }
  Submodule.liftQ _ onCycles (fun ⟨z, hz⟩ hzb ↦ by
    rcases LinearMap.mem_range.mp (Submodule.mem_comap.mp hzb) with ⟨y, hy⟩
    simp only [Submodule.coe_subtype] at hy; subst hy
    obtain ⟨w, rfl⟩ := orientedRelQuotientChainMap_surjective hMK G (q + 2) y
    rw [LinearMap.mem_ker]
    exact relCycleLiftHomology_eq hMK G _
      (c := K.orientedBoundary G (q + 1) w) (m := 0)
      (orientedRelBoundary_mk hMK G (q + 1) w).symm
      (by rw [K.orientedBoundary_apply_orientedBoundary, map_zero])
      (zero_mem _))

theorem orientedConnectingHomologyMap_mk_of_lift {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] {q : ℕ}
    (z : LinearMap.ker (orientedRelOutBoundary hMK G (q + 1)))
    {c : K.OrientedChain G (q + 1)} {m : M.OrientedChain G q}
    (hc : orientedRelQuotientChainMap hMK G (q + 1) c = z.val)
    (hb : K.orientedBoundary G q c = orientedInclusionChainMap hMK G q m)
    (hm : m ∈ LinearMap.ker (M.orientedOutBoundary G q)) :
    orientedConnectingHomologyMap hMK G q (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨m, hm⟩ :=
  relCycleLiftHomology_eq hMK G z hc hb hm

/-- Exactness at `H_q(K; G)` in the homology sequence of `(K, M)`:
`Function.Exact (orientedInclusionHomologyMap hMK G q) (orientedRelQuotientHomologyMap hMK G q)`. -/
theorem orientedPair_exact_inclusion_quotient {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    Function.Exact (orientedInclusionHomologyMap hMK G q)
      (orientedRelQuotientHomologyMap hMK G q) := by
  intro x; rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨z, hz⟩, rfl⟩
  refine ⟨fun h0 ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · rw [orientedRelQuotientHomologyMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
    rcases h0 with ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := orientedRelQuotientChainMap_surjective hMK G (q + 1) y
    rw [orientedRelBoundary_mk] at hy
    have hdiff : z - K.orientedBoundary G q w ∈
        LinearMap.ker (orientedRelQuotientChainMap hMK G q) := by
      rw [LinearMap.mem_ker, map_sub]; simp only [Submodule.coe_subtype] at hy; rw [hy, sub_self]
    obtain ⟨m, hm⟩ := (ker_orientedRelQuotientChainMap hMK G q) ▸ hdiff
    have hm_ker : m ∈ LinearMap.ker (M.orientedOutBoundary G q) := by
      cases q with
      | zero => exact LinearMap.mem_ker.mpr rfl
      | succ r =>
        rw [LinearMap.mem_ker, M.orientedOutBoundary_succ]
        apply orientedInclusionChainMap_injective hMK G r
        have hcomm := LinearMap.congr_fun
          (orientedBoundary_comp_orientedInclusionChainMap hMK G r) m
        simp only [LinearMap.comp_apply] at hcomm
        have hz' : K.orientedBoundary G r z = 0 := by
          rwa [LinearMap.mem_ker, K.orientedOutBoundary_succ] at hz
        rw [← hcomm, hm, map_sub, hz', K.orientedBoundary_apply_orientedBoundary, sub_zero,
          map_zero]
    refine ⟨Submodule.Quotient.mk ⟨m, hm_ker⟩, ?_⟩
    rw [orientedInclusionHomologyMap_mk, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact ⟨w, by
      change K.orientedBoundary G q w = z - orientedInclusionChainMap hMK G q m
      rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]; exact hm⟩
  · rw [← hu]; rcases Submodule.Quotient.mk_surjective _ u with ⟨⟨m, hm⟩, rfl⟩
    rw [orientedInclusionHomologyMap_mk, orientedRelQuotientHomologyMap_mk,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact ⟨0, by
      rw [map_zero]
      exact (LinearMap.congr_fun (orientedRelQuotientChainMap_comp_inclusion hMK G q) m).symm⟩
/-- Exactness at `H_{q+1}(K, M; G)` in the homology sequence of `(K, M)`. -/
theorem orientedPair_exact_quotient_connecting {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    Function.Exact (orientedRelQuotientHomologyMap hMK G (q + 1))
      (orientedConnectingHomologyMap hMK G q) := by
  intro x; rcases Submodule.Quotient.mk_surjective _ x with ⟨z, rfl⟩
  refine ⟨fun h0 ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨c, m, hc, hb, hm⟩ := relCycle_lift_exists hMK G z
    rw [orientedConnectingHomologyMap_mk_of_lift hMK G z hc hb hm,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
    rcases h0 with ⟨u, hu⟩
    let c' := c - orientedInclusionChainMap hMK G (q + 1) u
    have hc'_ker : c' ∈ LinearMap.ker (K.orientedOutBoundary G (q + 1)) := by
      rw [LinearMap.mem_ker, K.orientedOutBoundary_succ, map_sub, hb]
      have hcomm := LinearMap.congr_fun (orientedBoundary_comp_orientedInclusionChainMap hMK G q) u
      simp only [LinearMap.comp_apply] at hcomm
      simp only [Submodule.coe_subtype] at hu; rw [hcomm, hu, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨c', hc'_ker⟩, ?_⟩
    rw [orientedRelQuotientHomologyMap_mk]; congr 1; apply Subtype.ext; dsimp only [c']
    have hzero := LinearMap.congr_fun (orientedRelQuotientChainMap_comp_inclusion hMK G (q + 1)) u
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hzero
    rw [map_sub, hzero, sub_zero, hc]
  · rw [← hw]; rcases Submodule.Quotient.mk_surjective _ w with ⟨⟨c, hc⟩, rfl⟩
    rw [orientedRelQuotientHomologyMap_mk]
    have hc' : K.orientedBoundary G q c = 0 := by
      rwa [LinearMap.mem_ker, K.orientedOutBoundary_succ] at hc
    rw [orientedConnectingHomologyMap_mk_of_lift hMK G _ rfl
      (m := 0) (by rw [hc', map_zero]) (zero_mem _)]; rfl
/-- Exactness at `H_q(M; G)` in the homology sequence of `(K, M)`. -/
theorem orientedPair_exact_connecting_inclusion {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] (q : ℕ) :
    Function.Exact (orientedConnectingHomologyMap hMK G q)
      (orientedInclusionHomologyMap hMK G q) := by
  intro x; rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨m, hm⟩, rfl⟩
  refine ⟨fun h0 ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · rw [orientedInclusionHomologyMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
    rcases h0 with ⟨c, hc⟩; simp only [Submodule.coe_subtype] at hc
    have hrel_ker : orientedRelQuotientChainMap hMK G (q + 1) c ∈
        LinearMap.ker (orientedRelOutBoundary hMK G (q + 1)) := by
      rw [LinearMap.mem_ker, orientedRelOutBoundary_succ, orientedRelBoundary_mk, hc]
      exact LinearMap.congr_fun (orientedRelQuotientChainMap_comp_inclusion hMK G q) m
    exact ⟨Submodule.Quotient.mk ⟨orientedRelQuotientChainMap hMK G (q + 1) c, hrel_ker⟩,
      orientedConnectingHomologyMap_mk_of_lift hMK G _ rfl hc hm⟩
  · rw [← hz]; rcases Submodule.Quotient.mk_surjective _ z with ⟨z₀, rfl⟩
    obtain ⟨c, m₀, hc, hb, hm₀⟩ := relCycle_lift_exists hMK G z₀
    rw [orientedConnectingHomologyMap_mk_of_lift hMK G z₀ hc hb hm₀,
      orientedInclusionHomologyMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact ⟨c, hb⟩

/-- Surjectivity of `ϖ_0 : H_0(K; G) → H_0(K, M; G)` in degree `0`. -/
theorem orientedRelQuotientHomologyMap_zero_surjective {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] :
    Function.Surjective (orientedRelQuotientHomologyMap hMK G 0) := by
  intro x; rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨c, hc⟩ := orientedRelQuotientChainMap_surjective hMK G 0 z
  refine ⟨Submodule.Quotient.mk ⟨c, LinearMap.mem_ker.mpr rfl⟩, ?_⟩
  rw [orientedRelQuotientHomologyMap_mk]; congr 1; exact Subtype.ext hc
end RelativeHomology

/-! ### 4. One-dimensional relative edge basis and Euler-rank additivity -/
section OneDimAndEuler
variable {α : Type u}
/-- When `M` and `K` share the same active vertex set, `H_0(K, M; G) = 0`. -/
theorem subsingleton_orientedRelHomology_zero_of_vertices_eq
    {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K) (hV : M.vertices = K.vertices)
    (G : Type w) [AddCommGroup G] : Subsingleton (OrientedRelHomology K M hMK G 0) := by
  have _ : Subsingleton (OrientedRelChain K M hMK G 0) :=
    subsingleton_orientedRelChain_zero_of_vertices_eq hMK hV G
  exact (Submodule.mkQ_surjective _).subsingleton
/-- If every face of `K` has cardinality at most `q`, then `H_q(K, M; G) = 0`. -/
theorem subsingleton_orientedRelHomology_of_card_le {K M : PreAbstractSimplicialComplex α}
    (hMK : M ≤ K) (G : Type w) [AddCommGroup G] {q : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ q) :
    Subsingleton (OrientedRelHomology K M hMK G q) := by
  have _ : Subsingleton (OrientedRelChain K M hMK G q) :=
    subsingleton_orientedRelChain_of_card_le hMK G hdim
  exact (Submodule.mkQ_surjective _).subsingleton
/-- When `M.vertices = K.vertices` and `K` has face size `≤ 2`, `H_1(K, M; G) ≃ₗ[ℤ] C_1(K, M; G)`
because both `C_0(K, M; G)` and `C_2(K, M; G)` vanish. -/
def orientedRelHomologyOneEquivRelChainOfVerticesEqOfCardLeTwo
    {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K) (hV : M.vertices = K.vertices)
    (hdim : ∀ σ ∈ K, σ.card ≤ 2) (G : Type w) [AddCommGroup G] :
    OrientedRelHomology K M hMK G 1 ≃ₗ[ℤ] OrientedRelChain K M hMK G 1 := by
  have _ : Subsingleton (OrientedRelChain K M hMK G 0) :=
    subsingleton_orientedRelChain_zero_of_vertices_eq hMK hV G
  have _ : Subsingleton (OrientedRelChain K M hMK G 2) :=
    subsingleton_orientedRelChain_of_card_le hMK G hdim
  have hker : LinearMap.ker (orientedRelOutBoundary hMK G 1) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ LinearMap.mem_ker.mpr (Subsingleton.elim _ 0)
  have hbot : (LinearMap.range (orientedRelBoundary hMK G 1)).comap
      (LinearMap.ker (orientedRelOutBoundary hMK G 1)).subtype = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨z, hz⟩ hmem
    rcases LinearMap.mem_range.mp (Submodule.mem_comap.mp hmem) with ⟨y, hy⟩
    have hy0 : y = 0 := Subsingleton.elim y 0; subst hy0
    apply Subtype.ext; simpa using hy.symm
  exact (Submodule.quotEquivOfEqBot _ hbot).trans
    ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv)
/-- Under `M.vertices = K.vertices`, `∀ σ ∈ K, σ.card ≤ 2`, and a linear order on `α`,
`H_1(K, M; G)` is canonically isomorphic to finitely supported functions on relative `1`-simplices
`{e : Finset α // (e ∈ K ∧ e ∉ M) ∧ e.card = 2}`. -/
def orientedRelHomologyOneEquivEdgesOfVerticesEqOfCardLeTwo [LinearOrder α]
    {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K) (hV : M.vertices = K.vertices)
    (hdim : ∀ σ ∈ K, σ.card ≤ 2) (G : Type w) [AddCommGroup G] :
    OrientedRelHomology K M hMK G 1 ≃ₗ[ℤ]
      ({e : Finset α // (e ∈ K ∧ e ∉ M) ∧ e.card = 2} →₀ G) :=
  let idxEquiv : {c : K.FaceCell 1 // c.val.val ∉ M} ≃
      {e : Finset α // (e ∈ K ∧ e ∉ M) ∧ e.card = 2} :=
    { toFun := fun c ↦ ⟨c.val.val.val, ⟨c.val.val.property, c.property⟩, c.val.property⟩
      invFun := fun e ↦ ⟨⟨⟨e.val, e.property.1.1⟩, e.property.2⟩, e.property.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (orientedRelHomologyOneEquivRelChainOfVerticesEqOfCardLeTwo hMK hV hdim G).trans
    ((orientedRelChainEquivRelFaceCell hMK G 1).trans (Finsupp.domLCongr idxEquiv))
/-- Freeness of `H_1(K, M; ℤ)` when `M.vertices = K.vertices` and `∀ σ ∈ K, σ.card ≤ 2`. -/
theorem moduleFree_orientedRelHomology_one_of_vertices_eq_of_card_le_two
    {K M : PreAbstractSimplicialComplex α} (hMK : M ≤ K) (hV : M.vertices = K.vertices)
    (hdim : ∀ σ ∈ K, σ.card ≤ 2) :
    Module.Free ℤ (OrientedRelHomology K M hMK ℤ 1) := by
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  exact Module.Free.of_equiv' inferInstance
    (orientedRelHomologyOneEquivEdgesOfVerticesEqOfCardLeTwo hMK hV hdim ℤ).symm

/-- Rank of `H_1(K, M; ℤ)` equals the number of `1`-simplices in `K \ M` when `K` is finite,
`M.vertices = K.vertices`, and `∀ σ ∈ K, σ.card ≤ 2`. -/
theorem finrank_orientedRelHomology_one_of_vertices_eq_of_card_le_two
    {K M : PreAbstractSimplicialComplex α} [Finite K.vertices] (hMK : M ≤ K)
    (hV : M.vertices = K.vertices) (hdim : ∀ σ ∈ K, σ.card ≤ 2) :
    Module.finrank ℤ (OrientedRelHomology K M hMK ℤ 1) =
      Nat.card {e : Finset α // (e ∈ K ∧ e ∉ M) ∧ e.card = 2} := by
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have hKfin : K.faces.Finite := (isFinite_iff_faces_finite (K := K)).mp (Set.toFinite K.vertices)
  have hSfin : ({e : Finset α | (e ∈ K ∧ e ∉ M) ∧ e.card = 2}).Finite :=
    hKfin.subset fun _ he ↦ he.1.1
  let _ : Finite {e : Finset α // (e ∈ K ∧ e ∉ M) ∧ e.card = 2} := hSfin.to_subtype
  let _ := Fintype.ofFinite {e : Finset α // (e ∈ K ∧ e ∉ M) ∧ e.card = 2}
  rw [(orientedRelHomologyOneEquivEdgesOfVerticesEqOfCardLeTwo hMK hV hdim ℤ).finrank_eq,
    Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

private theorem finrank_eq_ker_add_of_surjective_free {E Q : Type*} [AddCommGroup E]
    [AddCommGroup Q] [Module.Free ℤ E] [Module.Finite ℤ E] [Module.Free ℤ Q]
    (f : E →ₗ[ℤ] Q) (hf : Function.Surjective f) :
    Module.finrank ℤ E = Module.finrank ℤ (LinearMap.ker f) + Module.finrank ℤ Q := by
  have _ : Module.Finite ℤ Q := Module.Finite.of_surjective f hf
  have _ : IsNoetherian ℤ E := isNoetherian_of_isNoetherianRing_of_finite ℤ E
  have _ : Module.Finite ℤ (LinearMap.ker f) := inferInstance
  have _ : Module.Free ℤ (LinearMap.ker f) := Submodule.free_of_isPrincipalIdealRing _
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr hf)
  have hs_apply : ∀ q : Q, f (s q) = q := LinearMap.congr_fun hs
  let e : (LinearMap.ker f × Q) ≃ₗ[ℤ] E :=
    { toFun := fun p ↦ p.1.val + s p.2
      invFun := fun x ↦ (⟨x - s (f x), by rw [LinearMap.mem_ker, map_sub, hs_apply, sub_self]⟩,
        f x)
      left_inv := fun ⟨k, q⟩ ↦ by
        have hk : f k.val = 0 := LinearMap.mem_ker.mp k.property
        ext <;> simp [hk, hs_apply]
      right_inv := fun x ↦ sub_add_cancel x (s (f x))
      map_add' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
      map_smul' := fun n p ↦ by
        simp [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add] }
  rw [← e.finrank_eq, Module.finrank_prod]

/-- Five-term Euler-rank identity
`rk H_1(M) - rk H_1(K) + rk H_1(K, M) - rk H_0(M) + rk H_0(K) = 0`
for any finite pair `M ≤ K` with `M.vertices = K.vertices` and `∀ σ ∈ K, σ.card ≤ 2`. -/
theorem euler_finrank_orientedPair_of_vertices_eq_of_card_le_two
    {K M : PreAbstractSimplicialComplex α} [Finite K.vertices] (hMK : M ≤ K)
    (hV : M.vertices = K.vertices) (hdim : ∀ σ ∈ K, σ.card ≤ 2) :
    (Module.finrank ℤ (M.OrientedHomology ℤ 1) : ℤ) -
      (Module.finrank ℤ (K.OrientedHomology ℤ 1) : ℤ) +
      (Module.finrank ℤ (OrientedRelHomology K M hMK ℤ 1) : ℤ) -
      (Module.finrank ℤ (M.OrientedHomology ℤ 0) : ℤ) +
      (Module.finrank ℤ (K.OrientedHomology ℤ 0) : ℤ) = 0 := by
  have _ : Finite M.vertices := by rwa [hV]
  have hdimM : ∀ σ ∈ M, σ.card ≤ 2 := fun σ hσ ↦ hdim σ (hMK hσ)
  have _ : Module.Free ℤ (M.OrientedHomology ℤ 1) :=
    moduleFree_orientedHomology_of_card_le_two hdimM 1
  have _ : Module.Free ℤ (K.OrientedHomology ℤ 1) :=
    moduleFree_orientedHomology_of_card_le_two hdim 1
  have _ : Module.Free ℤ (OrientedRelHomology K M hMK ℤ 1) :=
    moduleFree_orientedRelHomology_one_of_vertices_eq_of_card_le_two hMK hV hdim
  have _ : Module.Free ℤ (M.OrientedHomology ℤ 0) := moduleFree_orientedHomology_zero M
  have _ : Module.Free ℤ (K.OrientedHomology ℤ 0) := moduleFree_orientedHomology_zero K
  have _ : Module.Finite ℤ (OrientedRelHomology K M hMK ℤ 1) := by
    have _ : IsNoetherian ℤ (K.OrientedChain ℤ 1) :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ _
    have _ : Module.Finite ℤ (OrientedRelChain K M hMK ℤ 1) :=
      Module.Finite.of_surjective (orientedRelQuotientChainMap hMK ℤ 1)
        (orientedRelQuotientChainMap_surjective hMK ℤ 1)
    have _ : IsNoetherian ℤ (OrientedRelChain K M hMK ℤ 1) :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ _
    exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  let ι₁ := orientedInclusionHomologyMap hMK ℤ (0 + 1)
  let ϖ₁ := orientedRelQuotientHomologyMap hMK ℤ (0 + 1)
  let d₀ := orientedConnectingHomologyMap hMK ℤ 0
  let ι₀ := orientedInclusionHomologyMap hMK ℤ 0
  have _ : Subsingleton (OrientedRelHomology K M hMK ℤ 2) :=
    subsingleton_orientedRelHomology_of_card_le hMK ℤ fun σ hσ ↦ (hdim σ hσ).trans (by omega)
  have _ : Subsingleton (OrientedRelHomology K M hMK ℤ 0) :=
    subsingleton_orientedRelHomology_zero_of_vertices_eq hMK hV ℤ
  have hinj_ι₁ : Function.Injective ι₁ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨z, rfl⟩ := (orientedPair_exact_connecting_inclusion hMK ℤ (0 + 1) x).mp hx
    rw [Subsingleton.elim z 0, map_zero]
  have hsurj_ι₀ : Function.Surjective ι₀ := fun y ↦
    (orientedPair_exact_inclusion_quotient hMK ℤ 0 y).mp
      (Subsingleton.elim (orientedRelQuotientHomologyMap hMK ℤ 0 y) 0)
  have hker_ι₀ : LinearMap.ker ι₀ = LinearMap.range d₀ :=
    (orientedPair_exact_connecting_inclusion hMK ℤ 0).linearMap_ker_eq
  have hker_d₀ : LinearMap.ker d₀ = LinearMap.range ϖ₁ :=
    (orientedPair_exact_quotient_connecting hMK ℤ 0).linearMap_ker_eq
  have hker_ϖ₁ : LinearMap.ker ϖ₁ = LinearMap.range ι₁ :=
    (orientedPair_exact_inclusion_quotient hMK ℤ (0 + 1)).linearMap_ker_eq
  have _ : Module.Free ℤ (LinearMap.range d₀) := Submodule.free_of_isPrincipalIdealRing _
  have _ : Module.Free ℤ (LinearMap.range ϖ₁) := Submodule.free_of_isPrincipalIdealRing _
  have e1 := finrank_eq_ker_add_of_surjective_free ι₀ hsurj_ι₀
  have e2 := finrank_eq_ker_add_of_surjective_free d₀.rangeRestrict fun ⟨_, x, hx⟩ ↦
    ⟨x, Subtype.ext hx⟩
  have e3 := finrank_eq_ker_add_of_surjective_free ϖ₁.rangeRestrict fun ⟨_, x, hx⟩ ↦
    ⟨x, Subtype.ext hx⟩
  rw [LinearMap.ker_rangeRestrict, hker_d₀] at e2
  rw [LinearMap.ker_rangeRestrict, hker_ϖ₁,
    (LinearEquiv.ofInjective ι₁ hinj_ι₁).symm.finrank_eq] at e3
  rw [hker_ι₀] at e1
  change (Module.finrank ℤ (M.OrientedHomology ℤ (0 + 1)) : ℤ) -
      (Module.finrank ℤ (K.OrientedHomology ℤ (0 + 1)) : ℤ) +
      (Module.finrank ℤ (OrientedRelHomology K M hMK ℤ (0 + 1)) : ℤ) -
      (Module.finrank ℤ (M.OrientedHomology ℤ 0) : ℤ) +
      (Module.finrank ℤ (K.OrientedHomology ℤ 0) : ℤ) = 0; omega
end OneDimAndEuler
/-! ### 5. Three-vertex relative homology benchmarks -/
section FinThreeWitnesses
/-- Deleting one edge from the hollow triangle `∂Δ²` on `Fin 3` yields `rk H_1(∂Δ², Λ; ℤ) = 1`. -/
theorem finrank_orientedRelHomology_one_top_hollowTriangle_fin_three :
    let K :=
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex
    let M : PreAbstractSimplicialComplex (Fin 3) :=
      { faces := {σ ∈ K | σ ≠ ({0, 2} : Finset (Fin 3))}
        isRelLowerSet_faces := fun {_} ⟨hσK, hne02⟩ ↦
          ⟨(K.isRelLowerSet_faces hσK).1, fun τ hτσ hτne ↦
            ⟨(K.isRelLowerSet_faces hσK).2 hτσ hτne, fun hτ02 ↦ by
              subst hτ02; have hc2 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
              have hcard := Finset.card_le_card hτσ
              have hlt := Finset.card_lt_card
                (AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff.mp hσK).2
              rw [hc2] at hcard; rw [Finset.card_fin] at hlt
              exact hne02 (Finset.eq_of_subset_of_card_le hτσ (by rw [hc2]; omega)).symm⟩⟩ }
    have hMK : M ≤ K := fun _ h ↦ h.1
    Module.finrank ℤ (OrientedRelHomology K M hMK ℤ 1) = 1 := by
  intro K M hMK
  have hc02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hV : M.vertices = K.vertices := Set.Subset.antisymm (vertices_mono hMK) fun v hv ↦
    ⟨hv, fun h02 ↦ by
      have hc := congrArg Finset.card h02; rw [Finset.card_singleton, hc02] at hc; omega⟩
  have hdim : ∀ σ ∈ K, σ.card ≤ 2 := fun σ hσ ↦ by
    have hlt := Finset.card_lt_card
      (AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff.mp hσ).2
    rw [Finset.card_fin] at hlt; omega
  rw [finrank_orientedRelHomology_one_of_vertices_eq_of_card_le_two hMK hV hdim]
  have h02K : ({0, 2} : Finset (Fin 3)) ∈ K := by
    change ({0, 2} : Finset (Fin 3)) ∈ AbstractSimplicialComplex.standardSuccSimplexBoundary 1
    rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
    refine ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩⟩
    have hc := congrArg Finset.card h; rw [hc02, Finset.card_fin] at hc; omega
  let e₀ : {e : Finset (Fin 3) // (e ∈ K ∧ e ∉ M) ∧ e.card = 2} :=
    ⟨{0, 2}, ⟨h02K, fun h ↦ h.2 rfl⟩, hc02⟩
  have _ : Unique {e : Finset (Fin 3) // (e ∈ K ∧ e ∉ M) ∧ e.card = 2} :=
    { default := e₀
      uniq := fun ⟨_, ⟨heK, heM⟩, _⟩ ↦ Subtype.ext (by by_contra h; exact heM ⟨heK, h⟩) }
  exact Nat.card_unique

/-- For `(Δ², ∂Δ²)` on `Fin 3`, the connecting map makes `H_2(Δ², ∂Δ²; ℤ)` nontrivial. -/
theorem nontrivial_orientedRelHomology_two_top_hollowTriangle_fin_three :
    let K := (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
    let M :=
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex
    have hMK : M ≤ K := fun _ hσ ↦
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (M.isRelLowerSet_faces hσ).1
    Nontrivial (OrientedRelHomology K M hMK ℤ 2) := by
  intro K M hMK
  have _ : Subsingleton (K.OrientedHomology ℤ 1) :=
    subsingleton_orientedHomology_top_fin_three_succ ℤ 0
  have _ : Nontrivial (M.OrientedHomology ℤ 1) :=
    nontrivial_orientedHomology_hollowTriangle_fin_three_one
  obtain ⟨x, y, hxy⟩ := ‹Nontrivial (M.OrientedHomology ℤ 1)›
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have h0 : orientedInclusionHomologyMap hMK ℤ 1 (x - y) = 0 := Subsingleton.elim _ 0
  obtain ⟨z, hz⟩ := (orientedPair_exact_connecting_inclusion hMK ℤ 1 (x - y)).mp h0
  exact ⟨z, 0, fun hz0 ↦ hne (by rw [← hz, hz0, map_zero])⟩

end FinThreeWitnesses

end PreAbstractSimplicialComplex
