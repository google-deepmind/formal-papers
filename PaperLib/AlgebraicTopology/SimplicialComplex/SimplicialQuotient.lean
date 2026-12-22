module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

/-!
# Simplicial Volume, Free Simplicial Actions, and Simplicial Quotients

This module develops simplicial volume and skeleton volume of abstract simplicial complexes,
simplicial group actions (`IsSimplicialAction`), free simplicial actions whose quotients remain
simplicial complexes (`IsFreeSimplicialAction`), canonical simplicial quotients `K.quotient G`,
finite-index subgroup volume scaling, and the double barycentric subdivision regularity theorem
for actions with trivial simplex stabilizers.

## Main declarations

- `AbstractSimplicialComplex.simplicialVolume`, `AbstractSimplicialComplex.skeletonVolume`:
  face count in `ℕ∞` of a complex and its `i`-skeleton, with monotonicity, dimension truncation,
  `0/1/2`-simplex decomposition, and barycentric subdivision face-blowup bounds.
- `AbstractSimplicialComplex.IsSimplicialAction`,
  `AbstractSimplicialComplex.IsFreeSimplicialAction`:
  simplicial group actions and free simplicial actions with simplicial quotients, inducing
  continuous actions on `K.Realization`.
- `AbstractSimplicialComplex.quotient`, `AbstractSimplicialComplex.dimension_quotient`,
  `AbstractSimplicialComplex.skeleton_quotient`, `AbstractSimplicialComplex.quotientFacesEquiv`,
  `AbstractSimplicialComplex.simplicialVolume_quotient_subgroup`,
  `AbstractSimplicialComplex.natCard_quotient_subgroup`: simplicial quotient complex, dimension and
  skeleton commutation, cardinality-preserving orbit bijection, and finite-index subgroup scaling.
- `AbstractSimplicialComplex.IsSimplicialAction.isFreeSimplicialAction_sd2`:
  double barycentric subdivision theorem turning trivial simplex stabilizers into a free
  simplicial action on `K.barycentricSubdivision.barycentricSubdivision`.
- `[Nontrivial]` positive and negative witnesses for `IsSimplicialAction` and
  `IsFreeSimplicialAction`.
-/

@[expose] public section

open Finset Set TauCeti TauCeti.SetLike

namespace AbstractSimplicialComplex

/-! ### 1. Simplicial Volume, Skeleton Volume, and Subdivision Bounds -/

section SimplicialVolume

variable {V : Type*}

/-- Total number of simplices (faces) of an abstract simplicial complex `K`, valued in `ℕ∞`. -/
noncomputable def simplicialVolume (K : AbstractSimplicialComplex V) : ℕ∞ := ENat.card K.faces

/-- Definitional unfolding of `AbstractSimplicialComplex.simplicialVolume`. -/
lemma simplicialVolume_def (K : AbstractSimplicialComplex V) :
    K.simplicialVolume = ENat.card K.faces := rfl

/-- Simplicial volume is monotone under subcomplex inclusion. -/
theorem simplicialVolume_mono {K L : AbstractSimplicialComplex V} (hKL : K ≤ L) :
    K.simplicialVolume ≤ L.simplicialVolume :=
  ENat.card_le_card_of_injective (Set.inclusion_injective hKL)

/-- Simplicial volume is positive whenever the vertex type is nonempty. -/
theorem simplicialVolume_pos_of_nonempty (K : AbstractSimplicialComplex V) [Nonempty V] :
    0 < K.simplicialVolume :=
  have : Nonempty K.faces := ⟨⟨{Classical.arbitrary V}, K.singleton_mem _⟩⟩; ENat.card_pos

/-- Simplicial volume vanishes if and only if the vertex type is empty. -/
@[simp]
theorem simplicialVolume_eq_zero_iff (K : AbstractSimplicialComplex V) :
    K.simplicialVolume = 0 ↔ IsEmpty V := by
  rw [simplicialVolume_def, ENat.card_eq_zero_iff_empty]
  refine ⟨fun h ↦ ⟨fun v ↦ (h.false ⟨{v}, K.singleton_mem v⟩).elim⟩, fun h ↦ ⟨fun σ ↦ ?_⟩⟩
  obtain ⟨v, _⟩ := (K.isRelLowerSet_faces σ.property).1; exact h.false v

/-- Number of simplices in the `i`-skeleton of `K`, valued in `ℕ∞`. -/
noncomputable def skeletonVolume (K : AbstractSimplicialComplex V) (i : ℕ) : ℕ∞ :=
  (K.skeleton i).simplicialVolume

/-- Definitional unfolding of `AbstractSimplicialComplex.skeletonVolume`. -/
lemma skeletonVolume_def (K : AbstractSimplicialComplex V) (i : ℕ) :
    K.skeletonVolume i = (K.skeleton i).simplicialVolume := rfl

/-- Skeleton volume is monotone in the complex. -/
theorem skeletonVolume_mono_complex {K L : AbstractSimplicialComplex V} (hKL : K ≤ L) (i : ℕ) :
    K.skeletonVolume i ≤ L.skeletonVolume i := simplicialVolume_mono (skeleton_mono hKL le_rfl)

/-- Skeleton volume is monotone in the skeleton dimension `i`. -/
theorem skeletonVolume_mono (K : AbstractSimplicialComplex V) {i j : ℕ} (hij : i ≤ j) :
    K.skeletonVolume i ≤ K.skeletonVolume j := simplicialVolume_mono (skeleton_mono le_rfl hij)

/-- Skeleton volume never exceeds the total simplicial volume. -/
theorem skeletonVolume_le_simplicialVolume (K : AbstractSimplicialComplex V) (i : ℕ) :
    K.skeletonVolume i ≤ K.simplicialVolume := simplicialVolume_mono (K.skeleton_le i)

/-- Every `i`-skeleton volume is positive whenever `V` is nonempty. -/
theorem skeletonVolume_pos_of_nonempty (K : AbstractSimplicialComplex V) [Nonempty V] (i : ℕ) :
    0 < K.skeletonVolume i := (K.skeleton i).simplicialVolume_pos_of_nonempty

/-- When `K.dimension ≤ i`, the `i`-skeleton volume equals the total simplicial volume. -/
theorem skeletonVolume_eq_simplicialVolume_of_dimension_le {K : AbstractSimplicialComplex V}
    {i : ℕ} (hdim : K.dimension ≤ (i : WithBot ℕ∞)) :
    K.skeletonVolume i = K.simplicialVolume := by
  rw [skeletonVolume_def, skeleton_eq_self_iff.mpr fun σ hσ ↦ by
    have hc : σ.card - 1 ≤ i := by exact_mod_cast (dimension_le_iff.mp hdim) σ hσ
    omega]

private theorem card_faces_eq_sum_faceCount {K : AbstractSimplicialComplex V}
    (hfin : K.faces.Finite) {m : ℕ} (hdim : K.dimension ≤ (m : WithBot ℕ∞)) :
    hfin.toFinset.card = ∑ k ∈ Finset.range (m + 1), K.faceCount k := by
  classical
  have hmaps : ∀ σ ∈ hfin.toFinset, σ.card - 1 ∈ Finset.range (m + 1) := fun σ hσ ↦ by
    have hc : σ.card - 1 ≤ m := by
      exact_mod_cast (dimension_le_iff.mp hdim) σ (hfin.mem_toFinset.mp hσ)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hc)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AbstractSimplicialComplex.faceCount_eq_card_filter hfin k]
  congr 1; ext σ; simp only [Finset.mem_filter, hfin.mem_toFinset]
  exact and_congr_right fun hσ ↦ by
    have hpos : 0 < σ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1; omega

/-- For a finite complex of dimension at most `m`, `K.simplicialVolume` decomposes as the sum of
its face counts `f_k(K)` for `0 ≤ k ≤ m`. -/
theorem simplicialVolume_eq_sum_faceCount {K : AbstractSimplicialComplex V}
    (hfin : K.faces.Finite) {m : ℕ} (hdim : K.dimension ≤ (m : WithBot ℕ∞)) :
    K.simplicialVolume = ((∑ k ∈ Finset.range (m + 1), K.faceCount k : ℕ) : ℕ∞) := by
  have hf : Fintype K.faces := hfin.fintype
  rw [simplicialVolume_def, @ENat.card_eq_coe_fintype_card _ hf, ← hfin.card_toFinset]
  exact_mod_cast card_faces_eq_sum_faceCount hfin hdim

/-- Exact `0/1/2`-simplex decomposition `l + m + n` of `simplicialVolume` for a finite
two-dimensional complex. -/
theorem simplicialVolume_eq_faceCount_two {K : AbstractSimplicialComplex V}
    (hfin : K.faces.Finite) (hdim : K.dimension ≤ (2 : WithBot ℕ∞)) :
    K.simplicialVolume = ((K.faceCount 0 + K.faceCount 1 + K.faceCount 2 : ℕ) : ℕ∞) := by
  rw [simplicialVolume_eq_sum_faceCount hfin hdim, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]

/-- First barycentric subdivision of an abstract simplicial complex `K`, defined via TauCeti's
order complex of the face poset of `K`. -/
noncomputable abbrev barycentricSubdivision (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex (Face K) :=
  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex

/-- Barycentric subdivision preserves the dimension bound `K.dimension ≤ m`. -/
theorem dimension_barycentricSubdivision_le {K : AbstractSimplicialComplex V} {m : ℕ}
    (hdim : K.dimension ≤ (m : WithBot ℕ∞)) :
    K.barycentricSubdivision.dimension ≤ (m : WithBot ℕ∞) := by
  rw [dimension_le_iff]; intro ρ hρ
  have hle : ρ.card ≤ m + 1 :=
    TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision (fun σ hσ ↦ by
      have hc : σ.card - 1 ≤ m := by exact_mod_cast (dimension_le_iff.mp hdim) σ hσ
      omega) hρ
  exact_mod_cast (show ρ.card - 1 ≤ m by omega)

/-- Barycentric subdivision preserves finiteness of the face set. -/
theorem finite_faces_barycentricSubdivision {K : AbstractSimplicialComplex V}
    (hfin : K.faces.Finite) : K.barycentricSubdivision.faces.Finite :=
  have : Finite (Face K) := hfin; Set.toFinite _

/-- Every nonempty finite chain of faces of `K` has a unique maximum face under inclusion. -/
private lemma exists_max_of_mem_barycentricSubdivision {K : AbstractSimplicialComplex V}
    {ρ : Finset (Face K)} (hρ : ρ ∈ K.barycentricSubdivision) :
    ∃ σ ∈ ρ, ∀ τ ∈ ρ, τ.val ⊆ σ.val := by
  classical
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image ρ (fun τ ↦ τ.val.card)
    (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρ).1
  refine ⟨σ, hσ, fun τ hτ ↦ ?_⟩
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hρ hτ hσ with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmax τ hτ)).symm.subset

private lemma card_powerset_powerset_le {σ : Finset V} {m : ℕ} (h : σ.card - 1 ≤ m) :
    (σ.powerset.powerset : Finset (Finset (Finset V))).card ≤ 2 ^ 2 ^ (m + 1) := by
  simp only [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by positivity) (by omega))

/-- Bounded face blowup under barycentric subdivision: if `K.dimension ≤ m`, then
`(K.barycentricSubdivision).simplicialVolume ≤ 2 ^ 2 ^ (m + 1) * K.simplicialVolume`. -/
theorem simplicialVolume_barycentricSubdivision_le {K : AbstractSimplicialComplex V} {m : ℕ}
    (hdim : K.dimension ≤ (m : WithBot ℕ∞)) :
    K.barycentricSubdivision.simplicialVolume ≤
      ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) * K.simplicialVolume := by
  classical
  let inj : K.barycentricSubdivision.faces → Σ _ : K.faces, Finset (Finset V) := fun ρ ↦
    ⟨(exists_max_of_mem_barycentricSubdivision ρ.property).choose, ρ.val.image Subtype.val⟩
  have hinj : Function.Injective inj := fun _ _ h ↦ Subtype.ext <|
    Finset.image_injective Subtype.val_injective (congrArg Sigma.snd h)
  let bound (σ : K.faces) := (σ.val.powerset.powerset : Finset (Finset (Finset V)))
  have hmem : ∀ ρ : K.barycentricSubdivision.faces, (inj ρ).2 ∈ bound (inj ρ).1 := fun ρ ↦ by
    simp only [bound, inj, Finset.mem_powerset, Finset.subset_iff, Finset.mem_image]
    rintro τ ⟨τ', hτ', rfl⟩
    exact (exists_max_of_mem_barycentricSubdivision ρ.property).choose_spec.2 τ' hτ'
  let inj' : K.barycentricSubdivision.faces → Σ σ : K.faces, bound σ :=
    fun ρ ↦ ⟨(inj ρ).1, ⟨(inj ρ).2, hmem ρ⟩⟩
  have hinj' : Function.Injective inj' := fun _ _ h ↦ hinj <| Sigma.ext
    (congrArg (fun p : Σ σ : K.faces, bound σ ↦ p.1) h) (heq_of_eq <|
      congrArg (fun p : Σ σ : K.faces, bound σ ↦ (p.2 : Finset (Finset V))) h)
  have hcard : ∀ σ : K.faces, (bound σ).card ≤ 2 ^ 2 ^ (m + 1) := fun σ ↦
    card_powerset_powerset_le (by exact_mod_cast (dimension_le_iff.mp hdim) σ.val σ.property)
  let f : (Σ σ : K.faces, bound σ) → K.faces × Fin (2 ^ 2 ^ (m + 1)) := fun p ↦
    ⟨p.1, Fin.castLE ((Fintype.card_coe _).trans_le (hcard p.1))
      (Fintype.equivFin (bound p.1) p.2)⟩
  have hle2 : ENat.card (Σ σ : K.faces, bound σ) ≤
      ENat.card (K.faces × Fin (2 ^ 2 ^ (m + 1))) := by
    refine ENat.card_le_card_of_injective (f := f) fun p₁ p₂ hp ↦ ?_
    have h1 : p₁.1 = p₂.1 := congrArg Prod.fst hp
    rcases p₁ with ⟨σ₁, a₁⟩; rcases p₂ with ⟨σ₂, a₂⟩; dsimp only at h1; subst h1; congr 1
    exact (Fintype.equivFin (bound σ₁)).injective
      (Fin.castLE_injective ((Fintype.card_coe _).trans_le (hcard σ₁)) (congrArg Prod.snd hp))
  refine (ENat.card_le_card_of_injective hinj').trans (hle2.trans ?_)
  rw [ENat.card_prod, show ENat.card (Fin (2 ^ 2 ^ (m + 1))) = ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) from
    by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin], mul_comm, simplicialVolume_def]

/-- Bounded face blowup for the `i`-skeleton under barycentric subdivision. -/
theorem skeletonVolume_barycentricSubdivision_le {K : AbstractSimplicialComplex V} {m : ℕ}
    (hdim : K.dimension ≤ (m : WithBot ℕ∞)) (i : ℕ) :
    K.barycentricSubdivision.skeletonVolume i ≤
      ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) * K.simplicialVolume :=
  (K.barycentricSubdivision.skeletonVolume_le_simplicialVolume i).trans
    (simplicialVolume_barycentricSubdivision_le hdim)

end SimplicialVolume

/-! ### 2. Simplicial Actions, Free Simplicial Actions, and Simplicial Quotients -/

section SimplicialActionDef

variable {V : Type*} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]

/-- A group `G` acts simplicially on an abstract simplicial complex `K` if left multiplication by
every `g : G` sends faces of `K` to faces of `K`. -/
class IsSimplicialAction : Prop where
  /-- Image of any face under `g • ·` is again a face. -/
  smul_mem : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K → σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ K

/-- Logical characterization of `AbstractSimplicialComplex.IsSimplicialAction`. -/
@[simp, grind =]
theorem isSimplicialAction_iff :
    K.IsSimplicialAction G ↔
      ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K → σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ K :=
  ⟨fun h ↦ h.smul_mem, fun h ↦ ⟨h⟩⟩

end SimplicialActionDef

section WithSimplicialAction

variable {V : Type*} {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
  [K.IsSimplicialAction G]

/-- Under `[DecidableEq V]`, `IsSimplicialAction` preserves `σ.image (g • ·)`. -/
theorem IsSimplicialAction.image_smul_mem [DecidableEq V] (g : G) {σ : Finset V} (hσ : σ ∈ K) :
    σ.image (g • ·) ∈ K := by
  simpa only [Finset.map_eq_image, Function.Embedding.coeFn_mk] using
    IsSimplicialAction.smul_mem (K := K) g hσ

/-- Under `[DecidableEq V]`, `σ.image (g • ·) ∈ K ↔ σ ∈ K`. -/
@[simp, grind =]
theorem IsSimplicialAction.image_smul_mem_iff [DecidableEq V] (g : G) (σ : Finset V) :
    σ.image (g • ·) ∈ K ↔ σ ∈ K := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsSimplicialAction.image_smul_mem g h⟩
  simpa only [Finset.image_image, Function.comp_def, inv_smul_smul, Finset.image_id'] using
    IsSimplicialAction.image_smul_mem g⁻¹ h

/-- Simplicial action restricts to every `i`-skeleton `K.skeleton i`. -/
instance IsSimplicialAction.skeleton (i : ℕ) : (K.skeleton i).IsSimplicialAction G where
  smul_mem g _ hσ := by
    obtain ⟨hσK, hcard⟩ := mem_skeleton.mp hσ
    exact mem_skeleton.mpr ⟨IsSimplicialAction.smul_mem g hσK, by simpa using hcard⟩

/-- Simplicial action restricts to every subgroup `H : Subgroup G`. -/
instance IsSimplicialAction.subgroup (H : Subgroup G) : K.IsSimplicialAction H where
  smul_mem h _ hσ := IsSimplicialAction.smul_mem (K := K) (h : G) hσ

end WithSimplicialAction

section SimplicialActionMaps

variable {V : Type*}

/-- Simplicial automorphism of `K` induced by left multiplication by `g : G`. -/
def smulSimplicialMap [DecidableEq V] (K : AbstractSimplicialComplex V) {G : Type*}
    [Group G] [MulAction G V] (g : G) [K.IsSimplicialAction G] :
    PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex where
  toFun := (g • ·)
  map_face' _ hσ := IsSimplicialAction.image_smul_mem g hσ

@[simp]
theorem smulSimplicialMap_apply [DecidableEq V] (K : AbstractSimplicialComplex V) {G : Type*}
    [Group G] [MulAction G V] (g : G) [K.IsSimplicialAction G] (v : V) :
    K.smulSimplicialMap g v = g • v := rfl

/-- Left `G`-action on bundled faces `Face K` induced by a simplicial action. -/
@[instance_reducible]
noncomputable def faceMulAction (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsSimplicialAction G] : MulAction G (Face K) where
  smul g σ := ⟨σ.val.map ⟨(g • ·), MulAction.injective g⟩, IsSimplicialAction.smul_mem g σ.property⟩
  one_smul σ := Subtype.ext <| by
    change σ.val.map ⟨((1 : G) • ·), MulAction.injective 1⟩ = σ.val; ext v; simp
  mul_smul g h σ := Subtype.ext <| by
    change σ.val.map ⟨((g * h) • ·), MulAction.injective _⟩ =
      (σ.val.map ⟨(h • ·), MulAction.injective h⟩).map ⟨(g • ·), MulAction.injective g⟩
    ext v; simp [Finset.mem_map, mul_smul]

/-- Left `G`-action on `K.Realization` extending `g • (K.vertex v) = K.vertex (g • v)`. -/
@[instance_reducible]
noncomputable def realizationMulAction (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsSimplicialAction G] : MulAction G K.Realization :=
  let _ := Classical.decEq V
  { smul := fun g x ↦ (K.smulSimplicialMap g).realizationMap x
    one_smul := fun x ↦ by
      have h1 : K.smulSimplicialMap (1 : G) =
          PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex :=
        DFunLike.ext _ _ fun v ↦ by simp
      change (K.smulSimplicialMap (1 : G)).realizationMap x = x
      rw [h1, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id, ContinuousMap.id_apply]
    mul_smul := fun g h x ↦ by
      have hgh : K.smulSimplicialMap (g * h) =
          (K.smulSimplicialMap g).comp (K.smulSimplicialMap h) :=
        DFunLike.ext _ _ fun v ↦ by simp [mul_smul]
      change (K.smulSimplicialMap (g * h)).realizationMap x =
        (K.smulSimplicialMap g).realizationMap ((K.smulSimplicialMap h).realizationMap x)
      rw [hgh, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
        ContinuousMap.comp_apply] }

/-- Continuous scalar multiplication for `realizationMulAction`. -/
theorem continuousConstSMul_realization (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsSimplicialAction G] :
    @ContinuousConstSMul G K.Realization _ (realizationMulAction K G).toSMul :=
  let _ : MulAction G K.Realization := realizationMulAction K G
  let _ := Classical.decEq V
  ⟨fun g ↦ (K.smulSimplicialMap g).realizationMap.continuous⟩

/-- A simplicial action on `K` induces a simplicial action on `K.barycentricSubdivision`
via `AbstractSimplicialComplex.faceMulAction`. -/
theorem IsSimplicialAction.barycentricSubdivision {K : AbstractSimplicialComplex V} {G : Type*}
    [Group G] [MulAction G V] [K.IsSimplicialAction G] :
    @IsSimplicialAction (Face K) K.barycentricSubdivision G _ (faceMulAction K G) := by
  let _ : MulAction G (Face K) := faceMulAction K G
  rw [isSimplicialAction_iff]; intro g ρ hρ
  rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hρ ⊢
  refine ⟨Finset.Nonempty.map hρ.1, fun σ₁ hσ₁ σ₂ hσ₂ ↦ ?_⟩
  obtain ⟨τ₁, hτ₁, rfl⟩ := Finset.mem_map.mp hσ₁
  obtain ⟨τ₂, hτ₂, rfl⟩ := Finset.mem_map.mp hσ₂
  have lift : ∀ {a b : Face K}, a.val ⊆ b.val →
      (⟨a.val.map ⟨(g • ·), MulAction.injective g⟩, IsSimplicialAction.smul_mem g a.property⟩ :
        Face K).val ⊆ (g • b).val := fun h x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; exact Finset.mem_map.mpr ⟨y, h hy, rfl⟩
  exact (hρ.2 τ₁ hτ₁ τ₂ hτ₂).imp lift lift

end SimplicialActionMaps

section FreeSimplicialActionDef

variable {V : Type*} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]

/-- A **free simplicial action** of `G` on `K`: a simplicial action such that no non-identity
element moves any vertex of a simplex into the same simplex, and two simplices with the same
image in the vertex quotient `V / G` lie in the same `G`-orbit (so `K / G` is simplicial). -/
class IsFreeSimplicialAction : Prop extends K.IsSimplicialAction G where
  /-- No non-identity element sends a vertex of a simplex `σ ∈ K` back into `σ`. -/
  eq_one_of_smul_mem : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K → ∀ u ∈ σ, g • u ∈ σ → g = 1
  /-- Any two simplices of `K` with the same image in `V / G` are `G`-translates. -/
  exists_smul_eq_of_image_mk_eq : ∀ ⦃σ τ : Finset V⦄, σ ∈ K → τ ∈ K →
    (Quotient.mk (MulAction.orbitRel G V) '' (σ : Set V)) =
      (Quotient.mk (MulAction.orbitRel G V) '' (τ : Set V)) →
    ∃ g : G, τ = σ.map ⟨(g • ·), MulAction.injective g⟩

/-- Logical characterization of `AbstractSimplicialComplex.IsFreeSimplicialAction`. -/
@[simp, grind =]
theorem isFreeSimplicialAction_iff :
    K.IsFreeSimplicialAction G ↔
      K.IsSimplicialAction G ∧
      (∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K → ∀ u ∈ σ, g • u ∈ σ → g = 1) ∧
      (∀ ⦃σ τ : Finset V⦄, σ ∈ K → τ ∈ K →
        (Quotient.mk (MulAction.orbitRel G V) '' (σ : Set V)) =
          (Quotient.mk (MulAction.orbitRel G V) '' (τ : Set V)) →
        ∃ g : G, τ = σ.map ⟨(g • ·), MulAction.injective g⟩) :=
  ⟨fun h ↦ ⟨h.toIsSimplicialAction, h.eq_one_of_smul_mem, h.exists_smul_eq_of_image_mk_eq⟩,
    fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩⟩

end FreeSimplicialActionDef

/-- Under a free simplicial action, every vertex stabilizer is trivial. -/
theorem IsFreeSimplicialAction.eq_one_of_smul_vertex_eq {V : Type*}
    (K : AbstractSimplicialComplex V) {G : Type*} [Group G] [MulAction G V]
    [K.IsFreeSimplicialAction G] {g : G} {v : V} (h : g • v = v) : g = 1 :=
  IsFreeSimplicialAction.eq_one_of_smul_mem g (K.singleton_mem v) v (Finset.mem_singleton_self v)
    (by simp [h])

section WithFreeSimplicialAction

variable {V : Type*} {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
  [K.IsFreeSimplicialAction G]

/-- Under a free simplicial action, the orbit quotient map `V → V / G` is injective on every
simplex `σ ∈ K`. -/
theorem IsFreeSimplicialAction.injOn_quotient_mk {σ : Finset V} (hσ : σ ∈ K) :
    Set.InjOn (Quotient.mk (MulAction.orbitRel G V)) (σ : Set V) := by
  intro u hu v hv huv
  obtain ⟨g, hg⟩ := Quotient.exact huv; change g • v = u at hg
  have heq : g = 1 := IsFreeSimplicialAction.eq_one_of_smul_mem g hσ v hv (hg ▸ hu)
  rw [heq, one_smul] at hg; exact hg.symm

/-- Under a free simplicial action, every simplex stabilizer is trivial. -/
theorem IsFreeSimplicialAction.eq_one_of_smul_face_eq {g : G} {σ : Finset V} (hσ : σ ∈ K)
    (h : σ.map ⟨(g • ·), MulAction.injective g⟩ = σ) : g = 1 := by
  obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces hσ).1
  exact IsFreeSimplicialAction.eq_one_of_smul_mem g hσ u hu (h ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩)

/-- A free simplicial action restricts to a free simplicial action on every `i`-skeleton. -/
instance IsFreeSimplicialAction.skeleton (i : ℕ) :
    (K.skeleton i).IsFreeSimplicialAction G where
  eq_one_of_smul_mem g _ hσ u hu hgu :=
    IsFreeSimplicialAction.eq_one_of_smul_mem g (K.skeleton_le i hσ) u hu hgu
  exists_smul_eq_of_image_mk_eq _ _ hσ hτ himg :=
    IsFreeSimplicialAction.exists_smul_eq_of_image_mk_eq (K.skeleton_le i hσ) (K.skeleton_le i hτ)
      himg

/-- A free simplicial action restricts to a free simplicial action of every subgroup `H ≤ G`. -/
instance IsFreeSimplicialAction.subgroup (H : Subgroup G) : K.IsFreeSimplicialAction H where
  eq_one_of_smul_mem h _ hσ u hu hhu :=
    Subtype.ext (IsFreeSimplicialAction.eq_one_of_smul_mem (h : G) hσ u hu hhu)
  exists_smul_eq_of_image_mk_eq σ τ hσ hτ himgH := by
    have step : ∀ ⦃A B : Finset V⦄,
        (Quotient.mk (MulAction.orbitRel H V) '' (A : Set V)) ⊆
        (Quotient.mk (MulAction.orbitRel H V) '' (B : Set V)) →
        ∀ v, (∃ u ∈ A, Quotient.mk (MulAction.orbitRel G V) u =
          Quotient.mk (MulAction.orbitRel G V) v) →
        ∃ w ∈ B, Quotient.mk (MulAction.orbitRel G V) w =
          Quotient.mk (MulAction.orbitRel G V) v := fun _ _ hAB v ⟨u, hu, huv⟩ ↦ by
      obtain ⟨w, hw, hwu⟩ := hAB ⟨u, hu, rfl⟩
      obtain ⟨h', hh'⟩ := Quotient.exact hwu; change h' • u = w at hh'
      obtain ⟨g, hg⟩ := Quotient.exact huv; change g • v = u at hg
      exact ⟨w, hw, Quotient.sound ⟨(h' : G) * g, by
        change ((h' : G) * g) • v = w; rw [mul_smul, hg, ← hh']; rfl⟩⟩
    have himgG : (Quotient.mk (MulAction.orbitRel G V) '' (σ : Set V)) =
        (Quotient.mk (MulAction.orbitRel G V) '' (τ : Set V)) := by
      ext q; induction q using Quotient.inductionOn with | h v =>
      exact ⟨fun h ↦ step (by rw [himgH]) v h, fun h ↦ step (by rw [himgH]) v h⟩
    obtain ⟨g, hg⟩ := IsFreeSimplicialAction.exists_smul_eq_of_image_mk_eq hσ hτ himgG
    obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces hσ).1
    have hgu : g • u ∈ τ := hg ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hvu⟩ := (himgH ▸ ⟨g • u, hgu, rfl⟩ :
      Quotient.mk (MulAction.orbitRel H V) (g • u) ∈
        Quotient.mk (MulAction.orbitRel H V) '' (σ : Set V))
    obtain ⟨h', hh'⟩ := Quotient.exact hvu; change h' • (g • u) = v at hh'
    have heq : (h' : G) * g = 1 :=
      IsFreeSimplicialAction.eq_one_of_smul_mem ((h' : G) * g) hσ u hu (by
        rw [mul_smul]; exact hh' ▸ hv)
    exact ⟨⟨g, (eq_inv_of_mul_eq_one_right heq) ▸ H.inv_mem h'.property⟩, hg⟩

end WithFreeSimplicialAction

/-! #### Simplicial Quotient Complex and Subgroup Index Scaling -/

/-- Orbit projection `V → MulAction.orbitRel.Quotient G V`. -/
abbrev orbitQuotMk (G : Type*) {V : Type*} [Group G] [MulAction G V] (v : V) :
    MulAction.orbitRel.Quotient G V :=
  Quotient.mk (MulAction.orbitRel G V) v

section SimplicialQuotientAPI

variable {V : Type*}

/-- The quotient simplicial complex `K / G` on `MulAction.orbitRel.Quotient G V`, whose faces are
the images of faces of `K` under the orbit projection `V → V / G`. -/
def quotient (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V] :
    AbstractSimplicialComplex (MulAction.orbitRel.Quotient G V) where
  faces := {s : Finset (MulAction.orbitRel.Quotient G V) |
    ∃ σ ∈ K, Quotient.mk (MulAction.orbitRel G V) '' (σ : Set V) = (s : Set _)}
  isRelLowerSet_faces := by
    classical
    rintro s ⟨σ, hσ, hs⟩
    refine ⟨Finset.coe_nonempty.mp (hs ▸ Set.Nonempty.image _ (K.isRelLowerSet_faces hσ).1),
      fun {t} hts ht ↦ ?_⟩
    let τ := σ.filter (fun v ↦ orbitQuotMk G v ∈ t)
    have hτ_ne : τ.Nonempty := by
      obtain ⟨q, hqt⟩ := ht; obtain ⟨v, hv, hqv⟩ := hs ▸ Finset.mem_coe.mpr (hts hqt)
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, by change Quotient.mk _ v ∈ t; rw [hqv]; exact hqt⟩⟩
    refine ⟨τ, K.isRelLowerSet_faces.mem_of_le hσ (Finset.filter_subset _ _) hτ_ne, ?_⟩
    ext q; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, τ, orbitQuotMk]
    refine ⟨fun ⟨v, ⟨_, hvt⟩, hqv⟩ ↦ hqv ▸ hvt, fun hqt ↦ ?_⟩
    obtain ⟨v, hv, hqv⟩ := hs ▸ Finset.mem_coe.mpr (hts hqt); exact ⟨v, ⟨hv, hqv ▸ hqt⟩, hqv⟩
  singleton_mem q := by
    induction q using Quotient.inductionOn with | h v =>
    exact ⟨{v}, K.singleton_mem v, by simp⟩

/-- Definitional unfolding of `AbstractSimplicialComplex.quotient`. -/
lemma quotient_def (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V] :
    (K.quotient G).faces = {s : Finset (MulAction.orbitRel.Quotient G V) |
      ∃ σ ∈ K, Quotient.mk (MulAction.orbitRel G V) '' (σ : Set V) = (s : Set _)} := rfl

/-- Membership characterization for `K.quotient G`. -/
@[simp, grind =]
theorem mem_quotient_iff {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
    {s : Finset (MulAction.orbitRel.Quotient G V)} :
    s ∈ K.quotient G ↔
      ∃ σ ∈ K, Quotient.mk (MulAction.orbitRel G V) '' (σ : Set V) = (s : Set _) := Iff.rfl

/-- Finset-image membership characterization for `K.quotient G` under `[DecidableEq]`. -/
theorem mem_quotient_iff_image {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
    [MulAction G V] [DecidableEq (MulAction.orbitRel.Quotient G V)]
    {s : Finset (MulAction.orbitRel.Quotient G V)} :
    s ∈ K.quotient G ↔ ∃ σ ∈ K, σ.image (orbitQuotMk G) = s := by
  rw [mem_quotient_iff]
  exact exists_congr fun σ ↦ and_congr_right fun _ ↦ by rw [← Finset.coe_inj, Finset.coe_image]

/-- Canonical simplicial quotient projection `K → K.quotient G`. -/
def quotientProjSimplicialMap (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [DecidableEq (MulAction.orbitRel.Quotient G V)] :
    PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex (K.quotient G).toPreAbstractSimplicialComplex where
  toFun := orbitQuotMk G
  map_face' _ hσ := mem_quotient_iff_image.mpr ⟨_, hσ, rfl⟩

@[simp]
theorem quotientProjSimplicialMap_apply (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [DecidableEq (MulAction.orbitRel.Quotient G V)] (v : V) :
    K.quotientProjSimplicialMap G v = orbitQuotMk G v := rfl

section QuotientFreeProps

/-- Under a free simplicial action, `K.quotient G` has the same dimension as `K`. -/
theorem dimension_quotient (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsFreeSimplicialAction G] :
    (K.quotient G).dimension = K.dimension := by
  classical
  apply le_antisymm
  · rw [dimension_le_iff]; intro s hs
    obtain ⟨σ, hσ, rfl⟩ := mem_quotient_iff_image.mp hs
    rw [Finset.card_image_of_injOn (IsFreeSimplicialAction.injOn_quotient_mk (G := G) hσ)]
    exact le_dimension hσ
  · rw [dimension_le_iff]; intro σ hσ
    have hs : σ.image (orbitQuotMk G) ∈ K.quotient G := mem_quotient_iff_image.mpr ⟨σ, hσ, rfl⟩
    rw [← Finset.card_image_of_injOn (IsFreeSimplicialAction.injOn_quotient_mk (G := G) hσ)]
    exact le_dimension hs

/-- Under a free simplicial action, taking the quotient commutes with taking the `i`-skeleton. -/
theorem skeleton_quotient (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsFreeSimplicialAction G] (i : ℕ) :
    (K.skeleton i).quotient G = (K.quotient G).skeleton i := by
  classical
  apply SetLike.ext; intro s; simp only [mem_quotient_iff_image, mem_skeleton]
  constructor
  · rintro ⟨σ, ⟨hσ, hcard⟩, rfl⟩; exact ⟨⟨σ, hσ, rfl⟩, Finset.card_image_le.trans hcard⟩
  · rintro ⟨⟨σ, hσ, rfl⟩, hcard⟩
    exact ⟨σ, ⟨hσ, (Finset.card_image_of_injOn
      (IsFreeSimplicialAction.injOn_quotient_mk (G := G) hσ)) ▸ hcard⟩, rfl⟩

/-- Exact cardinality-preserving bijection `(K.quotient G).faces ≃ (K.faces / G)` under a free
simplicial action. -/
noncomputable def quotientFacesEquiv (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsFreeSimplicialAction G] :
    let _ : MulAction G K.faces := faceMulAction K G
    (K.quotient G).faces ≃ MulAction.orbitRel.Quotient G K.faces :=
  let _ : MulAction G K.faces := faceMulAction K G
  let _ := Classical.decEq (MulAction.orbitRel.Quotient G V)
  let f : K.faces → (K.quotient G).faces := fun σ ↦
    ⟨σ.val.image (orbitQuotMk G), mem_quotient_iff_image.mpr ⟨σ.val, σ.property, rfl⟩⟩
  have hf_inv : ∀ (g : G) (σ : K.faces), f (g • σ) = f σ := fun g σ ↦ Subtype.ext <| by
    ext q; simp only [f, Finset.mem_image, orbitQuotMk]
    refine ⟨?_, fun ⟨u, hu, h⟩ ↦ ⟨g • u, Finset.mem_map.mpr ⟨u, hu, rfl⟩,
      h ▸ Quotient.sound (s := MulAction.orbitRel G V) ⟨g, rfl⟩⟩⟩
    rintro ⟨v, hv, rfl⟩; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨u, hu, Quotient.sound (s := MulAction.orbitRel G V) ⟨g⁻¹, by simp⟩⟩
  let qf : MulAction.orbitRel.Quotient G K.faces → (K.quotient G).faces :=
    Quotient.lift f fun _ τ h ↦ by obtain ⟨g, rfl⟩ := h; exact hf_inv g τ
  have hbij : Function.Bijective qf := by
    refine ⟨fun x y hxy ↦ ?_, fun s ↦ ?_⟩
    · induction x using Quotient.inductionOn with | h σ =>
      induction y using Quotient.inductionOn with | h τ =>
      have himg : (Quotient.mk (MulAction.orbitRel G V) '' (σ.val : Set V)) =
          (Quotient.mk (MulAction.orbitRel G V) '' (τ.val : Set V)) := by
        simpa only [qf, Quotient.lift_mk, f, ← Finset.coe_inj, Finset.coe_image] using
          congrArg Subtype.val hxy
      obtain ⟨g, hg⟩ :=
          IsFreeSimplicialAction.exists_smul_eq_of_image_mk_eq σ.property τ.property himg
      exact Quotient.sound ⟨g⁻¹, Subtype.ext <| by
        change τ.val.map ⟨(g⁻¹ • ·), MulAction.injective g⁻¹⟩ = σ.val
        rw [hg, Finset.map_map]; ext v; simp⟩
    · obtain ⟨σ, hσ, hs⟩ := mem_quotient_iff_image.mp s.property
      exact ⟨Quotient.mk (MulAction.orbitRel G K.faces) ⟨σ, hσ⟩, Subtype.ext hs⟩
  (Equiv.ofBijective qf hbij).symm

/-- The bijection `AbstractSimplicialComplex.quotientFacesEquiv` preserves simplex cardinality. -/
theorem card_quotientFacesEquiv_eq {K : AbstractSimplicialComplex V} {G : Type*}
    [Group G] [MulAction G V] [K.IsFreeSimplicialAction G] (s : (K.quotient G).faces) :
    let _ : MulAction G K.faces := faceMulAction K G
    s.val.card = Quotient.liftOn (K.quotientFacesEquiv G s) (fun σ ↦ σ.val.card)
      (fun _ τ h ↦ by
        obtain ⟨g, rfl⟩ := h
        change (τ.val.map ⟨(g • ·), MulAction.injective g⟩).card = τ.val.card
        exact Finset.card_map _) := by
  let _ : MulAction G K.faces := faceMulAction K G; classical
  rcases Quotient.exists_rep (K.quotientFacesEquiv G s) with ⟨σ, hσ⟩
  have hsymm := (K.quotientFacesEquiv G).symm_apply_apply s
  rw [← hσ] at hsymm
  have hcoe : (s.val : Set (MulAction.orbitRel.Quotient G V)) =
      Quotient.mk (MulAction.orbitRel G V) '' (σ.val : Set V) := by
    rw [← congrArg Subtype.val hsymm]
    simp only [quotientFacesEquiv, Equiv.symm_symm, Equiv.ofBijective_apply, Quotient.lift_mk]
    convert Finset.coe_image
  have hs : s.val = σ.val.image (orbitQuotMk G) :=
      Finset.coe_inj.mp (hcoe.trans Finset.coe_image.symm)
  rw [hs, ← hσ, Finset.card_image_of_injOn (IsFreeSimplicialAction.injOn_quotient_mk (G :=
      G) σ.property),
    Quotient.liftOn_mk]

private noncomputable def subgroup_quotient_equiv {K : AbstractSimplicialComplex V}
    {G : Type*} [Group G] [MulAction G V] [K.IsFreeSimplicialAction G] (H : Subgroup G) :
    let _ : MulAction G K.faces := faceMulAction K G
    let _ : MulAction H K.faces := faceMulAction K H
    MulAction.orbitRel.Quotient H K.faces ≃ (G ⧸ H) × MulAction.orbitRel.Quotient G K.faces := by
  let _ : MulAction G K.faces := faceMulAction K G
  let _ : MulAction H K.faces := faceMulAction K H
  let proj : MulAction.orbitRel.Quotient H K.faces → MulAction.orbitRel.Quotient G K.faces :=
    Quotient.lift (Quotient.mk (MulAction.orbitRel G K.faces)) fun _ _ h ↦ by
      obtain ⟨h', hh'⟩ := h; exact Quotient.sound ⟨(h' : G), Subtype.ext (congrArg Subtype.val hh')⟩
  let toFun : MulAction.orbitRel.Quotient H K.faces →
      (G ⧸ H) × MulAction.orbitRel.Quotient G K.faces := fun qH ↦
    let qG := proj qH
    have hsame : Quotient.mk (MulAction.orbitRel G K.faces) qH.out =
        Quotient.mk (MulAction.orbitRel G K.faces) qG.out :=
      (congrArg proj (Quotient.out_eq qH)).trans (Quotient.out_eq qG).symm
    ⟨QuotientGroup.mk (Quotient.exact hsame).choose⁻¹, qG⟩
  let invFun : (G ⧸ H) × MulAction.orbitRel.Quotient G K.faces →
      MulAction.orbitRel.Quotient H K.faces := fun p ↦
    Quotient.mk (MulAction.orbitRel H K.faces) (p.1.out⁻¹ • p.2.out)
  refine ⟨toFun, invFun, fun qH ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [toFun, invFun]; set qG := proj qH; set σ₀ := qG.out; set σ := qH.out
    have hsame : Quotient.mk (MulAction.orbitRel G K.faces) σ =
        Quotient.mk (MulAction.orbitRel G K.faces) σ₀ :=
      (congrArg proj (Quotient.out_eq qH)).trans (Quotient.out_eq qG).symm
    set g := (Quotient.exact hsame).choose
    have hg : g • σ₀ = σ := (Quotient.exact hsame).choose_spec
    let h : H := ⟨(QuotientGroup.mk g⁻¹ : G ⧸ H).out⁻¹ * g⁻¹,
      QuotientGroup.eq.mp (Quotient.out_eq _)⟩
    have hact : (QuotientGroup.mk g⁻¹ : G ⧸ H).out⁻¹ • σ₀ = h • σ := by
      rw [show (QuotientGroup.mk g⁻¹ : G ⧸ H).out⁻¹ = (h : G) * g by simp [h], mul_smul, hg]
      exact Subtype.ext rfl
    rw [hact]
    exact (Quotient.sound (s := MulAction.orbitRel H K.faces) ⟨h, rfl⟩).trans (Quotient.out_eq qH)
  · rcases p with ⟨qC, qG⟩; dsimp only [toFun, invFun]
    set x : G := qC.out; set σ₀ : K.faces := qG.out
    have hproj : proj (Quotient.mk (MulAction.orbitRel H K.faces) (x⁻¹ • σ₀)) = qG :=
      (Quotient.sound (s := MulAction.orbitRel G K.faces) ⟨x⁻¹, rfl⟩).trans (Quotient.out_eq qG)
    have hsame : Quotient.mk (MulAction.orbitRel G K.faces)
        (Quotient.mk (MulAction.orbitRel H K.faces) (x⁻¹ • σ₀)).out =
        Quotient.mk (MulAction.orbitRel G K.faces) (proj (Quotient.mk
          (MulAction.orbitRel H K.faces) (x⁻¹ • σ₀))).out :=
      (congrArg proj (Quotient.out_eq _)).trans (Quotient.out_eq _).symm
    set g := (Quotient.exact hsame).choose
    have hg : g • σ₀ = (Quotient.mk (MulAction.orbitRel H K.faces) (x⁻¹ • σ₀)).out :=
      (congrArg (fun q : MulAction.orbitRel.Quotient G K.faces ↦ g • q.out) hproj).symm.trans
        (Quotient.exact hsame).choose_spec
    obtain ⟨h₁, hh₁⟩ := Quotient.exact (Quotient.out_eq
      (Quotient.mk (MulAction.orbitRel H K.faces) (x⁻¹ • σ₀)))
    have hfree : (g⁻¹ * (h₁ : G) * x⁻¹) • σ₀ = σ₀ := by
      rw [mul_smul, mul_smul, (Subtype.ext (congrArg Subtype.val hh₁) : (h₁ : G) • _ = _),
        ← hg, inv_smul_smul]
    have heq1 := IsFreeSimplicialAction.eq_one_of_smul_face_eq σ₀.property
        (congrArg Subtype.val hfree)
    have hginv : g⁻¹ = x * (h₁ : G)⁻¹ := by
      calc g⁻¹ = (g⁻¹ * (h₁ : G) * x⁻¹) * x * (h₁ : G)⁻¹ := by group
        _ = x * (h₁ : G)⁻¹ := by rw [heq1, one_mul]
    refine Prod.ext ?_ hproj; rw [hginv]
    have hmk : QuotientGroup.mk (s := H) (x * (h₁ : G)⁻¹) = QuotientGroup.mk (s := H) x := by
      rw [QuotientGroup.eq]; simp
    exact hmk.trans (Quotient.out_eq qC)

/-- Simplicial volume of a subgroup quotient scales by the subgroup index in `ℕ∞`. -/
theorem simplicialVolume_quotient_subgroup (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsFreeSimplicialAction G] (H : Subgroup G) :
    (K.quotient H).simplicialVolume = ENat.card (G ⧸ H) * (K.quotient G).simplicialVolume := by
  let _ : MulAction G K.faces := faceMulAction K G
  let _ : MulAction H K.faces := faceMulAction K H
  rw [simplicialVolume_def, simplicialVolume_def, ENat.card_congr (K.quotientFacesEquiv H),
    ENat.card_congr (K.quotientFacesEquiv G), ENat.card_congr (subgroup_quotient_equiv H),
    ENat.card_prod]

/-- Subgroup index scaling of quotient face count (`Nat.card`) for any subgroup `H : Subgroup G`. -/
theorem natCard_quotient_subgroup (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [K.IsFreeSimplicialAction G] (H : Subgroup G) :
    Nat.card (K.quotient H).faces = H.index * Nat.card (K.quotient G).faces := by
  have h := congrArg ENat.toNat (simplicialVolume_quotient_subgroup K G H)
  simpa only [simplicialVolume_def, ENat.toNat_card, ENat.toNat_mul, Subgroup.index] using h

/-- For a finite-index subgroup `H ≤ G`, `(K.quotient H).simplicialVolume` equals
`H.index * (K.quotient G).simplicialVolume`. -/
theorem simplicialVolume_quotient_subgroup_of_finiteIndex (K : AbstractSimplicialComplex V)
    (G : Type*) [Group G] [MulAction G V] [K.IsFreeSimplicialAction G]
    (H : Subgroup G) [H.FiniteIndex] :
    (K.quotient H).simplicialVolume = (H.index : ℕ∞) * (K.quotient G).simplicialVolume := by
  rw [simplicialVolume_quotient_subgroup K G H]
  congr 1; let _ : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  rw [ENat.card_eq_coe_fintype_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end QuotientFreeProps

/-- Quotient face-blowup bound under a single barycentric subdivision: for any simplicial action
(not necessarily free on `K`), the number of `G`-orbits of faces of `K.barycentricSubdivision`
is at most `2 ^ 2 ^ (m + 1)` times the number of `G`-orbits of faces of `K`. -/
theorem enatCard_orbitRel_barycentricSubdivision_le {K : AbstractSimplicialComplex V}
    {G : Type*} [Group G] [MulAction G V] [K.IsSimplicialAction G] {m : ℕ}
    (hdim : K.dimension ≤ (m : WithBot ℕ∞)) :
    let _ : MulAction G (Face K) := faceMulAction K G
    have _ : K.barycentricSubdivision.IsSimplicialAction G :=
      IsSimplicialAction.barycentricSubdivision
    let _ : MulAction G K.barycentricSubdivision.faces :=
      faceMulAction K.barycentricSubdivision G
    ENat.card (MulAction.orbitRel.Quotient G K.barycentricSubdivision.faces) ≤
      ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) * ENat.card (MulAction.orbitRel.Quotient G K.faces) := by
  let _ : MulAction G (Face K) := faceMulAction K G
  have _ : K.barycentricSubdivision.IsSimplicialAction G :=
    IsSimplicialAction.barycentricSubdivision
  let _ : MulAction G K.barycentricSubdivision.faces :=
    faceMulAction K.barycentricSubdivision G
  classical
  have hcard : ∀ σ : K.faces, (σ.val.powerset.powerset : Finset (Finset (Finset V))).card ≤
      2 ^ 2 ^ (m + 1) := fun σ ↦
    card_powerset_powerset_le (by exact_mod_cast (dimension_le_iff.mp hdim) σ.val σ.property)
  let qσOf (q : MulAction.orbitRel.Quotient G K.barycentricSubdivision.faces) :
      MulAction.orbitRel.Quotient G K.faces :=
    Quotient.mk _ (exists_max_of_mem_barycentricSubdivision q.out.property).choose
  let gOf (q : MulAction.orbitRel.Quotient G K.barycentricSubdivision.faces) : G :=
    (Quotient.exact (Quotient.out_eq (qσOf q))).choose
  let sOf (q : MulAction.orbitRel.Quotient G K.barycentricSubdivision.faces) : Finset (Finset V) :=
    (q.out.val.map ⟨(gOf q • ·), MulAction.injective _⟩).image Subtype.val
  have hsOf : ∀ q,
      sOf q ∈ ((qσOf q).out.val.powerset.powerset : Finset (Finset (Finset V))) := by
    intro q
    simp only [sOf, Finset.mem_powerset, Finset.subset_iff, Finset.mem_image, Finset.mem_map]
    rintro _ ⟨τ, ⟨τ₀, hτ₀, rfl⟩, rfl⟩
    have hsub := (exists_max_of_mem_barycentricSubdivision q.out.property).choose_spec.2 τ₀ hτ₀
    have hg : gOf q • (exists_max_of_mem_barycentricSubdivision q.out.property).choose =
        (qσOf q).out :=
      (Quotient.exact (Quotient.out_eq (qσOf q))).choose_spec
    intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    rw [← hg]; exact Finset.mem_map.mpr ⟨u, hsub hu, rfl⟩
  let idx (σ : K.faces) (s : Finset (Finset V)) : Fin (2 ^ 2 ^ (m + 1)) :=
    if hs : s ∈ (σ.val.powerset.powerset : Finset (Finset (Finset V))) then
      Fin.castLE ((Fintype.card_coe _).trans_le (hcard σ)) (Fintype.equivFin _ ⟨s, hs⟩)
    else ⟨0, by positivity⟩
  let inj : MulAction.orbitRel.Quotient G K.barycentricSubdivision.faces →
      MulAction.orbitRel.Quotient G K.faces × Fin (2 ^ 2 ^ (m + 1)) :=
    fun q ↦ ⟨qσOf q, idx (qσOf q).out (sOf q)⟩
  have hinj : Function.Injective inj := fun q₁ q₂ h ↦ by
    have hqσ : qσOf q₁ = qσOf q₂ := congrArg Prod.fst h
    have hidx : idx (qσOf q₁).out (sOf q₁) = idx (qσOf q₁).out (sOf q₂) :=
      (congrArg Prod.snd h).trans (hqσ ▸ rfl)
    simp only [idx] at hidx
    split_ifs at hidx with h1 h2
    · have heq_set : sOf q₁ = sOf q₂ := congrArg Subtype.val ((Fintype.equivFin _).injective
        (Fin.castLE_injective ((Fintype.card_coe _).trans_le (hcard (qσOf q₁).out)) hidx))
      have heq_map := Finset.image_injective Subtype.val_injective heq_set
      have hmem : ∀ τ₀ : Face K, (∃ x ∈ q₂.out.val, gOf q₂ • x = τ₀) ↔
          (∃ y ∈ q₁.out.val, gOf q₁ • y = τ₀) := fun τ₀ ↦ by
        simpa only [Finset.mem_map, Function.Embedding.coeFn_mk] using
          Finset.ext_iff.mp heq_map.symm τ₀
      have hrel : Quotient.mk (MulAction.orbitRel G K.barycentricSubdivision.faces) q₁.out =
          Quotient.mk (MulAction.orbitRel G K.barycentricSubdivision.faces) q₂.out := by
        refine Quotient.sound ⟨(gOf q₁)⁻¹ * gOf q₂, Subtype.ext ?_⟩
        change q₂.out.val.map ⟨(((gOf q₁)⁻¹ * gOf q₂) • ·), MulAction.injective _⟩ = q₁.out.val
        ext τ; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mul_smul]
        refine ⟨fun ⟨x, hx, hxq⟩ ↦ ?_, fun hτ ↦ ?_⟩
        · obtain ⟨y, hy, hyx⟩ := (hmem (gOf q₂ • x)).mp ⟨x, hx, rfl⟩
          rwa [← hxq, ← hyx, inv_smul_smul]
        · obtain ⟨x, hx, hxq⟩ := (hmem (gOf q₁ • τ)).mpr ⟨τ, hτ, rfl⟩
          exact ⟨x, hx, by rw [hxq, inv_smul_smul]⟩
      simpa only [Quotient.out_eq] using hrel
    · exact absurd (hqσ ▸ hsOf q₂) h2
    · exact absurd (hsOf q₁) h1
    · exact absurd (hsOf q₁) h1
  refine (ENat.card_le_card_of_injective hinj).trans ?_
  rw [ENat.card_prod, show ENat.card (Fin (2 ^ 2 ^ (m + 1))) = ((2 ^ 2 ^ (m + 1) : ℕ) : ℕ∞) from
    by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin], mul_comm]

/-! #### Double Barycentric Subdivision Theorem -/

/-- Under a simplicial action with trivial simplex stabilizers, no non-identity group element
can map a vertex of a simplex in `K.barycentricSubdivision` into the same simplex. -/
theorem IsSimplicialAction.eq_one_of_smul_mem_barycentricSubdivision
    {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
    [K.IsSimplicialAction G]
    (htriv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K →
      σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1) :
    let _ : MulAction G (Face K) := faceMulAction K G
    ∀ (g : G) ⦃ρ : Finset (Face K)⦄, ρ ∈ K.barycentricSubdivision →
      ∀ σ ∈ ρ, g • σ ∈ ρ → g = 1 := by
  let _ : MulAction G (Face K) := faceMulAction K G
  intro _ g ρ hρ σ hσ hgσ
  have hcard : (g • σ).val.card = σ.val.card := Finset.card_map _
  have heq : g • σ = σ := Subtype.ext <| by
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hρ hgσ hσ with h | h
    · exact Finset.eq_of_subset_of_card_le h hcard.ge
    · exact (Finset.eq_of_subset_of_card_le h hcard.le).symm
  exact htriv g σ.property (congrArg Subtype.val heq)

/-- **Double Barycentric Subdivision Theorem**: any simplicial action with trivial simplex
stabilizers induces a free simplicial action (with simplicial quotient) on the second
barycentric subdivision `K.barycentricSubdivision.barycentricSubdivision`. -/
theorem IsSimplicialAction.isFreeSimplicialAction_sd2
    {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
    [K.IsSimplicialAction G]
    (htriv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K →
      σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1) :
    let _ : MulAction G (Face K) := faceMulAction K G
    have _ : K.barycentricSubdivision.IsSimplicialAction G :=
      IsSimplicialAction.barycentricSubdivision
    let _ : MulAction G (Face K.barycentricSubdivision) :=
      faceMulAction K.barycentricSubdivision G
    K.barycentricSubdivision.barycentricSubdivision.IsFreeSimplicialAction G := by
  let _ : MulAction G (Face K) := faceMulAction K G
  have _ : K.barycentricSubdivision.IsSimplicialAction G :=
    IsSimplicialAction.barycentricSubdivision
  let _ : MulAction G (Face K.barycentricSubdivision) :=
    faceMulAction K.barycentricSubdivision G
  have _ : K.barycentricSubdivision.barycentricSubdivision.IsSimplicialAction G :=
    IsSimplicialAction.barycentricSubdivision
  have hsd1_mem := IsSimplicialAction.eq_one_of_smul_mem_barycentricSubdivision htriv
  have hsd1_triv : ∀ (g : G) ⦃ρ : Finset (Face K)⦄, ρ ∈ K.barycentricSubdivision →
      ρ.map ⟨(g • ·), MulAction.injective g⟩ = ρ → g = 1 := fun g ρ hρ h ↦ by
    obtain ⟨σ, hσ⟩ := (K.barycentricSubdivision.isRelLowerSet_faces hρ).1
    exact hsd1_mem g hρ σ hσ (h ▸ Finset.mem_map.mpr ⟨σ, hσ, rfl⟩)
  refine ⟨IsSimplicialAction.eq_one_of_smul_mem_barycentricSubdivision hsd1_triv, ?_⟩
  intro Φ Ψ hΦ hΨ himg; classical
  have himg' : Φ.image (orbitQuotMk G) = Ψ.image (orbitQuotMk G) := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image]; exact himg
  obtain ⟨ρmax, hρmax_mem, hρmax_top⟩ := exists_max_of_mem_barycentricSubdivision hΦ
  obtain ⟨τmax, hτmax_mem, hτmax_eq⟩ :=
    Finset.mem_image.mp (himg' ▸ Finset.mem_image_of_mem _ hρmax_mem)
  obtain ⟨g, hg⟩ := Quotient.exact hτmax_eq; change g • ρmax = τmax at hg
  have hτ_le : ∀ τ ∈ Ψ, τ.val.card ≤ τmax.val.card := fun τ hτ ↦ by
    obtain ⟨ρ, hρ_mem, hρ_eq⟩ := Finset.mem_image.mp (himg'.symm ▸ Finset.mem_image_of_mem _ hτ)
    obtain ⟨h, hh⟩ := Quotient.exact hρ_eq; change h • τ = ρ at hh
    have hle := Finset.card_le_card (hρmax_top ρ hρ_mem)
    have hc1 : (h • τ).val.card = τ.val.card := Finset.card_map _
    have hc2 : (g • ρmax).val.card = ρmax.val.card := Finset.card_map _
    rw [hh] at hc1; rw [hg] at hc2; omega
  have hτmax_top : ∀ τ ∈ Ψ, τ.val ⊆ τmax.val := fun τ hτ ↦ by
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hΨ hτ hτmax_mem with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hτ_le τ hτ)).symm.subset
  have step : ∀ {A B : Finset (Face K.barycentricSubdivision)}
      (topA : Face K.barycentricSubdivision) (topB : Face K.barycentricSubdivision),
      topA ∈ A → (∀ x ∈ A, x.val ⊆ topA.val) → topB ∈ B → (∀ y ∈ B, y.val ⊆ topB.val) →
      A.image (orbitQuotMk G) = B.image (orbitQuotMk G) →
      ∀ (m : G), m • topA = topB → ∀ x ∈ A, m • x ∈ B := by
    intro A B topA topB _ htopA _ htopB hAB m hm x hx
    obtain ⟨y, hyB, hyx⟩ := Finset.mem_image.mp (hAB ▸ Finset.mem_image_of_mem _ hx)
    obtain ⟨k, hk⟩ := Quotient.exact hyx; change k • x = y at hk
    have hsub2 : ((m⁻¹ * k) • x).val ⊆ topA.val := by
      rw [mul_smul, hk]; intro σ hσ; obtain ⟨σ', hσ', rfl⟩ := Finset.mem_map.mp hσ
      rw [← show m⁻¹ • topB = topA by rw [← hm, inv_smul_smul]]
      exact Finset.mem_map.mpr ⟨σ', htopB y hyB hσ', rfl⟩
    obtain ⟨u, hu⟩ := (K.barycentricSubdivision.isRelLowerSet_faces x.property).1
    have hmk := hsd1_mem (m⁻¹ * k) topA.property u (htopA x hx hu)
      (hsub2 (Finset.mem_map.mpr ⟨u, hu, rfl⟩))
    have hkeq : k = m := by calc k = m * (m⁻¹ * k) := by simp
      _ = m := by rw [hmk, mul_one]
    rwa [← hkeq, hk]
  have hfwd := step ρmax τmax hρmax_mem hρmax_top hτmax_mem hτmax_top himg' g hg
  have hbwd := step τmax ρmax hτmax_mem hτmax_top hρmax_mem hρmax_top himg'.symm g⁻¹
    (by rw [← hg, inv_smul_smul])
  refine ⟨g, ?_⟩; ext τ; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun hτ ↦ ⟨g⁻¹ • τ, hbwd τ hτ, smul_inv_smul g τ⟩, fun ⟨ρ, hρ, h⟩ ↦ h ▸ hfwd ρ hρ⟩

end SimplicialQuotientAPI

/-! ### 3. `[Nontrivial]` Action Witnesses -/

section ActionWitnesses

/-- Left translation action of `Multiplicative ℤ` on `ℤ`. -/
@[instance_reducible]
def shiftMulActionInt : MulAction (Multiplicative ℤ) ℤ where
  smul g v := Multiplicative.toAdd g + v
  one_smul v := by simp
  mul_smul g h v := by
    change Multiplicative.toAdd (g * h) + v = Multiplicative.toAdd g + (Multiplicative.toAdd h + v)
    simp [add_assoc]

/-- Positive `[Nontrivial]` witness: `ℤ` acts freely and simplicially (with simplicial quotient)
on the discrete abstract simplicial complex `⊥ : AbstractSimplicialComplex ℤ`. -/
theorem isFreeSimplicialAction_bot_int :
    let _ : MulAction (Multiplicative ℤ) ℤ := shiftMulActionInt
    (⊥ : AbstractSimplicialComplex ℤ).IsFreeSimplicialAction (Multiplicative ℤ) := by
  let _ : MulAction (Multiplicative ℤ) ℤ := shiftMulActionInt
  rw [isFreeSimplicialAction_iff]
  refine ⟨⟨fun g σ hσ ↦ ?_⟩, fun g σ hσ u hu hgu ↦ ?_, fun σ τ hσ hτ _ ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    exact TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨g • v, by simp⟩
  · obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    rw [Finset.mem_singleton.mp hu] at hgu
    have heq : Multiplicative.toAdd g + v = v := Finset.mem_singleton.mp hgu
    exact Multiplicative.toAdd.injective (by simp only [toAdd_one]; omega)
  · obtain ⟨u, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hτ
    refine ⟨Multiplicative.ofAdd (v - u), ?_⟩
    have hact : ∀ z : ℤ, Multiplicative.ofAdd (v - u) • z = (v - u) + z := fun z ↦ by
      change Multiplicative.toAdd (Multiplicative.ofAdd (v - u)) + z = (v - u) + z; rw [toAdd_ofAdd]
    ext w; simp only [Finset.mem_map, Finset.mem_singleton, Function.Embedding.coeFn_mk, hact]
    exact ⟨fun h ↦ ⟨u, rfl, by omega⟩, fun ⟨x, hx, h⟩ ↦ by subst hx; omega⟩

/-- Positive `[Nontrivial]` witness: `Equiv.Perm (Fin 2)` acts simplicially on
`⊤ : AbstractSimplicialComplex (Fin 2)`. -/
theorem isSimplicialAction_top_perm_fin2 :
    (⊤ : AbstractSimplicialComplex (Fin 2)).IsSimplicialAction (Equiv.Perm (Fin 2)) where
  smul_mem _ _ hσ := Finset.Nonempty.map hσ

/-- Negative `[Nontrivial]` witness: `Equiv.Perm (Fin 2)` does not act as a free simplicial
action on `⊤ : AbstractSimplicialComplex (Fin 2)`. -/
theorem not_isFreeSimplicialAction_top_perm_fin2 :
    ¬ (⊤ : AbstractSimplicialComplex (Fin 2)).IsFreeSimplicialAction (Equiv.Perm (Fin 2)) := by
  intro hfree
  exact absurd (congrArg (· (0 : Fin 2)) (hfree.eq_one_of_smul_mem (Equiv.swap 0 1)
    (Finset.insert_nonempty (0 : Fin 2) {1}) 0 (by simp) (by simp))) (by decide)

/-- Negative `[Nontrivial]` witness: `Equiv.Perm (Fin 3)` does not act simplicially on the
single-edge complex `{ {0}, {1}, {2}, {0, 1} }` on `Fin 3`. -/
theorem not_isSimplicialAction_singleEdge_fin3 :
    let K : AbstractSimplicialComplex (Fin 3) :=
      { faces := {σ | σ.Nonempty ∧ (σ = {0, 1} ∨ σ.card = 1)}
        isRelLowerSet_faces := fun {σ} ⟨hne, hσ⟩ ↦ ⟨hne, fun {τ} hτσ hτ ↦ ⟨hτ, by
          have hpos : 0 < τ.card := Finset.card_pos.mpr hτ
          rcases hσ with rfl | hc
          · have hle : τ.card ≤ 2 := (Finset.card_le_card hτσ).trans (by decide)
            by_cases hc2 : τ.card = 2
            · have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
              exact Or.inl (Finset.eq_of_subset_of_card_le hτσ (by omega))
            · exact Or.inr (by omega)
          · have hle : τ.card ≤ 1 := hc ▸ Finset.card_le_card hτσ; exact Or.inr (by omega)⟩⟩
        singleton_mem v := ⟨Finset.singleton_nonempty v, Or.inr (Finset.card_singleton v)⟩ }
    ¬ K.IsSimplicialAction (Equiv.Perm (Fin 3)) := by
  intro K hact
  have himg := hact.smul_mem (Equiv.swap (1 : Fin 3) 2) ⟨⟨0, by simp⟩, Or.inl rfl⟩
  have himg_eq : ({0, 1} : Finset (Fin 3)).map
      ⟨(Equiv.swap (1 : Fin 3) 2 • ·), MulAction.injective _⟩ = {0, 2} := by
    ext x; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
      Function.Embedding.coeFn_mk]; fin_cases x <;> decide
  rw [himg_eq] at himg; rcases himg.2 with h | h <;> exact absurd h (by decide)

end ActionWitnesses

end AbstractSimplicialComplex
