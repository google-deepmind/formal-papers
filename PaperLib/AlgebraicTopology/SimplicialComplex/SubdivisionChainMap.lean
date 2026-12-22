module

public import Mathlib.GroupTheory.Perm.Sign
public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplicialQuotient
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

import Mathlib.Data.List.Lex
import Mathlib.GroupTheory.Perm.Fin

/-!
# Natural Barycentric Subdivision Chain Map

This module constructs the canonical natural barycentric subdivision chain map
$\mathrm{Sd}_{\#} : C_{\#}(K; R) \longrightarrow C_{\#}(\mathrm{Bd}\, K; R)$ on ordered
simplicial chain complexes over an arbitrary (not necessarily commutative) ring $R$ (following
Munkres, *Elements of Algebraic Topology*, §17, and Bredon, *Topology and Geometry*, Ch. IV,
§17), proves that it commutes with the simplicial boundary operator, establishes full naturality
for arbitrary simplicial maps (including non-injective and non-monotone maps) and equivariance
under simplicial group actions, and develops the iterated $k$-th barycentric subdivision complex
and iterated subdivision chain map $\mathrm{Sd}^k_{\#}$.

For a $q$-tuple $v : \mathrm{Fin}\,(q + 1) \to \iota$ spanning a face of $K$, the flag
`AbstractSimplicialComplex.sdFlag` associated with a permutation
$\pi \in \mathfrak{S}_{q+1}$ is the increasing chain of faces
$\{v(\pi(0)), \dots, v(\pi(j))\}$ ($0 \le j \le q$), and `AbstractSimplicialComplex.sdTuple`
averages the resulting ordered simplex chains weighted by $\mathrm{sgn}(\pi)$. Extending
linearly from increasingly ordered cells gives `AbstractSimplicialComplex.sdMap` and the chain
complex morphism `AbstractSimplicialComplex.sdChainComplexMap`. Pairing interior face
deletions via adjacent transpositions $\pi \cdot (k\;\; k{+}1)$ (and repeated-vertex tuples via
$(a\;\; b) \cdot \pi$) cancels without dividing by $2$, so all results hold in arbitrary
characteristic, including characteristic $2$.

## Main declarations

- **Subdivision flags, tuple chains, and chain map**:
  - `AbstractSimplicialComplex.sdFlag`, `AbstractSimplicialComplex.sdFlag_val`,
    `AbstractSimplicialComplex.sdFlag_subset_of_le`, `AbstractSimplicialComplex.image_sdFlag_mem`,
    `AbstractSimplicialComplex.sdFlag_congr_proof`:
    barycentric flag simplex associated with a vertex tuple and permutation.
  - `AbstractSimplicialComplex.sdTuple`, `AbstractSimplicialComplex.sdTuple_def`,
    `AbstractSimplicialComplex.sdTuple_comp_perm`,
    `AbstractSimplicialComplex.sdTuple_eq_zero_of_not_injective`: alternating sum of flag
    chains over permutations, equivariance under tuple permutation, and vanishing on degenerate
    tuples in arbitrary characteristic.
  - `AbstractSimplicialComplex.sdMap`, `AbstractSimplicialComplex.sdMap_def`,
    `AbstractSimplicialComplex.sdMap_single`, `AbstractSimplicialComplex.sdMap_tupleChain`,
    `AbstractSimplicialComplex.boundary_comp_sdMap`,
    `AbstractSimplicialComplex.sdChainComplexMap`,
    `AbstractSimplicialComplex.sdChainComplexMap_f`: natural barycentric subdivision linear
    map and chain complex morphism.
- **Naturality and equivariance**:
  - `AbstractSimplicialComplex.simplicialMapCast`,
    `AbstractSimplicialComplex.coe_simplicialMapCast`,
    `AbstractSimplicialComplex.sdMap_comp_map`,
    `AbstractSimplicialComplex.sdChainComplexMap_naturality`: full naturality of `sdMap` and
    `sdChainComplexMap` under arbitrary simplicial maps.
  - `AbstractSimplicialComplex.barycentricSubdivisionMap_smulSimplicialMap`,
    `AbstractSimplicialComplex.sdMap_smul`, `AbstractSimplicialComplex.sdChainComplexMap_smul`:
    equivariance under simplicial group actions.
- **Iterated barycentric subdivision**:
  - `AbstractSimplicialComplex.faceLinearOrder`: canonical lexicographic linear order on the
    face poset of a complex with linearly ordered vertices.
  - `AbstractSimplicialComplex.iterBdVertex`, `AbstractSimplicialComplex.iterBdVertex_zero`,
    `AbstractSimplicialComplex.iterBdVertex_succ`, `AbstractSimplicialComplex.iterBd`,
    `AbstractSimplicialComplex.iterBd_zero`, `AbstractSimplicialComplex.iterBd_succ`,
    `AbstractSimplicialComplex.iterBdLinearOrder`,
    `AbstractSimplicialComplex.iterBdLinearOrder_zero`,
    `AbstractSimplicialComplex.iterBdLinearOrder_succ`: $k$-th iterated barycentric subdivision
    complex and its induced vertex linear order.
  - `AbstractSimplicialComplex.iterSdMap`, `AbstractSimplicialComplex.iterSdMap_zero`,
    `AbstractSimplicialComplex.iterSdMap_succ`,
    `AbstractSimplicialComplex.boundary_comp_iterSdMap`,
    `AbstractSimplicialComplex.iterSdChainComplexMap`,
    `AbstractSimplicialComplex.iterSdChainComplexMap_zero`,
    `AbstractSimplicialComplex.iterSdChainComplexMap_succ`,
    `AbstractSimplicialComplex.iterSdChainComplexMap_f`: iterated subdivision chain map.
  - `AbstractSimplicialComplex.iterBdMap`, `AbstractSimplicialComplex.iterBdMap_zero`,
    `AbstractSimplicialComplex.iterBdMap_succ`, `AbstractSimplicialComplex.coe_iterBdMap_succ`,
    `AbstractSimplicialComplex.iterBdMap_id`, `AbstractSimplicialComplex.iterBdMap_comp`,
    `AbstractSimplicialComplex.iterSdMap_comp_map`,
    `AbstractSimplicialComplex.iterSdChainComplexMap_naturality`: functoriality and naturality
    of iterated subdivision.
  - `AbstractSimplicialComplex.iterBdMulAction`,
    `AbstractSimplicialComplex.isSimplicialAction_iterBd`,
    `AbstractSimplicialComplex.iterBdMap_smulSimplicialMap`,
    `AbstractSimplicialComplex.iterSdMap_smul`,
    `AbstractSimplicialComplex.iterSdChainComplexMap_smul`,
    `AbstractSimplicialComplex.IsSimplicialAction.eq_one_of_smul_face_eq_iterBd`,
    `AbstractSimplicialComplex.IsSimplicialAction.smul_face_ne_of_ne_one_iterBd`,
    `AbstractSimplicialComplex.IsSimplicialAction.smul_ne_of_ne_one_iterBd`,
    `AbstractSimplicialComplex.IsSimplicialAction.isFreeSimplicialAction_iterBd`: iterated
    group actions, equivariance, preservation of trivial simplex stabilizers, and freeness from
    the second subdivision onward.
- **Concrete witnesses**:
  - `AbstractSimplicialComplex.sdMap_vertex`, `AbstractSimplicialComplex.sdMap_finTwo_one`,
    `AbstractSimplicialComplex.isFreeSimplicialAction_iterBd_bot_int`,
    `AbstractSimplicialComplex.sdTuple_finTwo_repeat`:
    explicit evaluation of `sdMap` on $0$-simplices and the standard $1$-simplex on `Fin 2`,
    iterated free action witness, and degenerate-tuple vanishing witness.

## References

* Sajal Mukherjee, Pritam Chandra Pramanik, *Combinatorial degree version of a generalized
  $\mathbb{Z}_p$-Tucker's lemma with a combinatorial proof*, arXiv:2511.10319 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Finsupp TauCeti TauCeti.SetLike

universe u v w

namespace AbstractSimplicialComplex

/-! ### 1. Barycentric Flags and `sdTuple` -/

section SdTuple

variable {ι : Type u} [LinearOrder ι]

/-- Barycentric flag simplex associated with a vertex tuple `v : Fin (q + 1) → ι` spanning a
face of `K` and a permutation `π : Equiv.Perm (Fin (q + 1))`. Its `j`-th vertex in `Bd K` is
the face `{v (π 0), ..., v (π j)}`. -/
@[expose] def sdFlag (K : AbstractSimplicialComplex ι) {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Finset.univ.image v ∈ K) (π : Equiv.Perm (Fin (q + 1))) (j : Fin (q + 1)) :
    Face K :=
  ⟨(Finset.Iic j).image (v ∘ π),
    K.isRelLowerSet_faces.mem_of_le hv
      (Finset.image_subset_iff.mpr fun i _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ (π i)))
      ⟨v (π j), Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr le_rfl)⟩⟩

/-- The underlying vertex set of `sdFlag K v hv π j` is `(Finset.Iic j).image (v ∘ π)`. -/
@[simp]
theorem sdFlag_val (K : AbstractSimplicialComplex ι) {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Finset.univ.image v ∈ K) (π : Equiv.Perm (Fin (q + 1))) (j : Fin (q + 1)) :
    (sdFlag K v hv π j).val = (Finset.Iic j).image (v ∘ π) := rfl

/-- The flag `sdFlag K v hv π` is monotone under face inclusion (`⊆`). -/
theorem sdFlag_subset_of_le (K : AbstractSimplicialComplex ι) {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Finset.univ.image v ∈ K) (π : Equiv.Perm (Fin (q + 1))) {i j : Fin (q + 1)}
    (hij : i ≤ j) :
    (sdFlag K v hv π i).val ⊆ (sdFlag K v hv π j).val :=
  Finset.image_subset_image (Finset.Iic_subset_Iic.mpr hij)

/-- The vertices of `sdFlag K v hv π` form a face of `K.barycentricSubdivision`. -/
theorem image_sdFlag_mem (K : AbstractSimplicialComplex ι) {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Finset.univ.image v ∈ K) (π : Equiv.Perm (Fin (q + 1))) :
    Finset.univ.image (sdFlag K v hv π) ∈ K.barycentricSubdivision := by
  rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
  refine ⟨⟨sdFlag K v hv π 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩, ?_⟩
  rintro σ hσ τ hτ
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hσ
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hτ
  rcases le_total i j with hij | hji
  · exact Or.inl (sdFlag_subset_of_le K v hv π hij)
  · exact Or.inr (sdFlag_subset_of_le K v hv π hji)

/-- Proof-irrelevance congruence for `sdFlag` with respect to the face-membership proof. -/
theorem sdFlag_congr_proof (K : AbstractSimplicialComplex ι) {q : ℕ} (v : Fin (q + 1) → ι)
    (hv₁ hv₂ : Finset.univ.image v ∈ K) (π : Equiv.Perm (Fin (q + 1))) :
    sdFlag K v hv₁ π = sdFlag K v hv₂ π := rfl

private theorem sdFlag_comp_perm (K : AbstractSimplicialComplex ι) {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Finset.univ.image v ∈ K) (τ π : Equiv.Perm (Fin (q + 1)))
    (hv' : Finset.univ.image (v ∘ τ) ∈ K) :
    sdFlag K (v ∘ τ) hv' π = sdFlag K v hv (τ * π) := by
  funext j
  apply Subtype.ext
  rfl

/-- Barycentric subdivision chain of a vertex tuple `v : Fin (q + 1) → ι` spanning a face of `K`,
defined as the sign-weighted sum over `π : Equiv.Perm (Fin (q + 1))` of the ordered chain of the
flag `sdFlag K v hv π`. -/
@[expose] def sdTuple (K : AbstractSimplicialComplex ι) [LinearOrder (Face K)]
    (R : Type v) [Ring R] {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Finset.univ.image v ∈ K) :
    TauCeti.OrderedSimplicialChain K.barycentricSubdivision R q :=
  ∑ π : Equiv.Perm (Fin (q + 1)),
    Equiv.Perm.sign π • TauCeti.OrderedSimplicialChain.tupleChain R (sdFlag K v hv π)

/-- Definitional expansion of `AbstractSimplicialComplex.sdTuple`. -/
theorem sdTuple_def (K : AbstractSimplicialComplex ι) [LinearOrder (Face K)]
    (R : Type v) [Ring R] {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Finset.univ.image v ∈ K) :
    sdTuple K R v hv =
      ∑ π : Equiv.Perm (Fin (q + 1)),
        Equiv.Perm.sign π • TauCeti.OrderedSimplicialChain.tupleChain R (sdFlag K v hv π) := rfl

/-- Permuting the input vertex tuple multiplies `sdTuple` by the sign of the permutation. -/
theorem sdTuple_comp_perm (K : AbstractSimplicialComplex ι) [LinearOrder (Face K)]
    (R : Type v) [Ring R] {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Finset.univ.image v ∈ K) (τ : Equiv.Perm (Fin (q + 1)))
    (hv' : Finset.univ.image (v ∘ τ) ∈ K := by
      simpa only [← Finset.image_image, Equiv.Perm.image_univ] using hv) :
    sdTuple K R (v ∘ τ) hv' = Equiv.Perm.sign τ • sdTuple K R v hv := by
  rw [sdTuple_def, sdTuple_def, Finset.smul_sum]
  have hreindex :
      (∑ π : Equiv.Perm (Fin (q + 1)),
        Equiv.Perm.sign π •
          TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R
            (sdFlag K (v ∘ τ) hv' π)) =
      ∑ π : Equiv.Perm (Fin (q + 1)),
        Equiv.Perm.sign (τ⁻¹ * π) •
          TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R
            (sdFlag K v hv π) := by
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun π ↦ ?_
    change Equiv.Perm.sign π •
        TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R
          (sdFlag K (v ∘ τ) hv' π) =
      Equiv.Perm.sign (τ⁻¹ * (τ * π)) •
        TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R
          (sdFlag K v hv (τ * π))
    rw [inv_mul_cancel_left, sdFlag_comp_perm K v hv τ π hv']
  rw [hreindex]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, mul_smul]

/-- A tuple with a repeated vertex has zero `sdTuple` over any ring `R` (including
characteristic `2`), proved by pairing permutations across an involution reversing a repeated
pair. -/
theorem sdTuple_eq_zero_of_not_injective (K : AbstractSimplicialComplex ι) [LinearOrder (Face K)]
    (R : Type v) [Ring R] {q : ℕ} {v : Fin (q + 1) → ι} (hv : Finset.univ.image v ∈ K)
    (hinj : ¬ Function.Injective v) :
    sdTuple K R v hv = 0 := by
  classical
  obtain ⟨a, b, hab_eq, hab_ne⟩ : ∃ a b : Fin (q + 1), v a = v b ∧ a ≠ b := by
    simpa [Function.Injective] using hinj
  let s : Equiv.Perm (Fin (q + 1)) := Equiv.swap a b
  have hvs : v ∘ s = v := by
    funext i
    by_cases hia : i = a
    · subst hia; simp [s, hab_eq]
    · by_cases hib : i = b
      · subst hib; simp [s, hab_eq]
      · simp [s, Equiv.swap_apply_of_ne_of_ne hia hib]
  have hflag : ∀ π : Equiv.Perm (Fin (q + 1)),
      sdFlag K v hv (s * π) = sdFlag K v hv π := fun π ↦ by
    funext j; apply Subtype.ext; change (Finset.Iic j).image ((v ∘ s) ∘ π) = _
    rw [hvs]; rfl
  let p : Equiv.Perm (Fin (q + 1)) → Prop := fun π ↦ π⁻¹ a < π⁻¹ b
  rw [sdTuple_def, ← Finset.sum_filter_add_sum_filter_not (Finset.univ :
    Finset (Equiv.Perm (Fin (q + 1)))) p, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun π _ ↦ s * π) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p] at hπ ⊢
    rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change ¬ π⁻¹ (s⁻¹ a) < π⁻¹ (s⁻¹ b)
    have hs_inv : s⁻¹ = s := Equiv.swap_inv a b
    rw [hs_inv]
    simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact not_lt_of_gt hπ
  · intro π₁ _ π₂ _ h
    exact (Equiv.mulLeft s).injective h
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, not_lt] at hπ
    refine ⟨s * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [p, mul_inv_rev, Equiv.Perm.mul_apply]
      have hs_inv : s⁻¹ = s := Equiv.swap_inv a b
      rw [hs_inv]
      simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact lt_of_le_of_ne hπ ((Equiv.injective π⁻¹).ne hab_ne.symm)
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · intro π _
    rw [hflag π, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab_ne, neg_one_mul]
    rw [Units.smul_def, Units.smul_def, Units.val_neg, neg_smul, neg_neg]

end SdTuple

/-! ### 2. The Subdivision Chain Map `sdMap` and Boundary Commutation -/

section SdMap

variable {ι : Type u} [LinearOrder ι]

/-- The natural barycentric subdivision linear map
`Sd_q : C_q(K; R) →ₗ[R] C_q(Bd K; R)`, sending each ordered cell to `sdTuple` on its
increasing vertex enumeration. -/
@[expose] def sdMap (K : AbstractSimplicialComplex ι) [LinearOrder (Face K)]
    (R : Type v) [Ring R] (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R q →ₗ[R]
      TauCeti.OrderedSimplicialChain K.barycentricSubdivision R q :=
  Finsupp.linearCombination R fun c ↦
    sdTuple K R c.vertexEmbedding (c.image_vertexEmbedding ▸ c.val.property)

/-- Definitional expansion of `AbstractSimplicialComplex.sdMap`. -/
theorem sdMap_def (K : AbstractSimplicialComplex ι) [LinearOrder (Face K)]
    (R : Type v) [Ring R] (q : ℕ) :
    sdMap K R q = Finsupp.linearCombination R fun c : RealizationCell K q ↦
      sdTuple K R c.vertexEmbedding (c.image_vertexEmbedding ▸ c.val.property) := rfl

/-- Evaluating `sdMap` on a scalar multiple of a single cell. -/
@[simp]
theorem sdMap_single (K : AbstractSimplicialComplex ι) [LinearOrder (Face K)]
    (R : Type v) [Ring R] {q : ℕ} (c : RealizationCell K q) (r : R) :
    sdMap K R q (Finsupp.single c r) =
      r • sdTuple K R c.vertexEmbedding (c.image_vertexEmbedding ▸ c.val.property) :=
  Finsupp.linearCombination_single R r c

/-- `sdMap` evaluates on the chain `tupleChain R v` of any vertex tuple spanning a face of `K`
as `sdTuple K R v hv`. -/
theorem sdMap_tupleChain (K : AbstractSimplicialComplex ι) [LinearOrder (Face K)]
    (R : Type v) [Ring R] {q : ℕ} (v : Fin (q + 1) → ι) (hv : Finset.univ.image v ∈ K) :
    sdMap K R q (TauCeti.OrderedSimplicialChain.tupleChain R v) = sdTuple K R v hv := by
  by_cases hinj : Function.Injective v
  · obtain ⟨c, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hv
    rw [TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      map_zsmul, sdMap_single, one_smul, ← Units.smul_def,
      ← sdTuple_comp_perm K R c.vertexEmbedding (c.image_vertexEmbedding ▸ c.val.property) σ hv]
  · rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero,
      sdTuple_eq_zero_of_not_injective K R hv hinj]

section BoundaryHelpers

private theorem Iic_castSucc_eq_image {q : ℕ} (i : Fin (q + 1)) :
    Finset.Iic i.castSucc = (Finset.Iic i).image Fin.castSucc := by
  ext t
  simp only [Finset.mem_Iic, Finset.mem_image]
  constructor
  · intro ht
    have hlt : (t : ℕ) < q + 1 := lt_of_le_of_lt ht i.isLt
    exact ⟨⟨t, hlt⟩, Fin.le_def.mpr ht, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha

private theorem sdFlag_comp_last_succAbove (K : AbstractSimplicialComplex ι) {q : ℕ}
    (v : Fin (q + 2) → ι) (hv : Finset.univ.image v ∈ K) (j : Fin (q + 2))
    (σ : Equiv.Perm (Fin (q + 1)))
    (hvj : Finset.univ.image (v ∘ j.succAbove) ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hv
        (Finset.image_subset_iff.mpr fun a _ ↦
          Finset.mem_image_of_mem v (Finset.mem_univ (j.succAbove a)))
        ⟨v (j.succAbove 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩) :
    sdFlag K v hv (Equiv.Perm.decomposeFin'Symm j σ * finRotate (q + 2)) ∘
        (Fin.last (q + 1)).succAbove =
      sdFlag K (v ∘ j.succAbove) hvj σ := by
  funext i
  apply Subtype.ext
  rw [Function.comp_apply, sdFlag_val, sdFlag_val, Fin.succAbove_last, Iic_castSucc_eq_image,
    Finset.image_image]
  refine Finset.image_congr fun a _ ↦ ?_
  change v ((Equiv.Perm.decomposeFin'Symm j σ * finRotate (q + 2)) a.castSucc) =
    v (j.succAbove (σ a))
  have hrot : finRotate (q + 2) a.castSucc = a.succ := Fin.ext <| by
    rw [coe_finRotate_of_ne_last a.castSucc_ne_last]; rfl
  rw [Equiv.Perm.mul_apply, hrot, Equiv.Perm.decomposeFin'Symm_succ]

private theorem sdFlag_comp_castSucc_succAbove_swap (K : AbstractSimplicialComplex ι) {q : ℕ}
    (v : Fin (q + 2) → ι) (hv : Finset.univ.image v ∈ K) (π : Equiv.Perm (Fin (q + 2)))
    (i : Fin (q + 1)) :
    sdFlag K v hv (π * Equiv.swap i.castSucc i.succ) ∘ i.castSucc.succAbove =
      sdFlag K v hv π ∘ i.castSucc.succAbove := by
  let s : Equiv.Perm (Fin (q + 2)) := Equiv.swap i.castSucc i.succ
  funext m
  apply Subtype.ext
  change (Finset.Iic (i.castSucc.succAbove m)).image ((v ∘ π) ∘ s) =
    (Finset.Iic (i.castSucc.succAbove m)).image (v ∘ π)
  rw [← Finset.image_image]
  congr 1
  ext t
  simp only [Finset.mem_image, Finset.mem_Iic]
  by_cases hm : m.castSucc < i.castSucc
  · rw [Fin.succAbove_of_castSucc_lt _ _ hm]
    have hs_fix : ∀ x ≤ m.castSucc, s x = x := fun x hx ↦
      Equiv.swap_apply_of_ne_of_ne (lt_of_le_of_lt hx hm).ne
        (lt_of_le_of_lt hx (hm.trans Fin.castSucc_lt_succ)).ne
    refine ⟨?_, fun ht ↦ ⟨t, ht, hs_fix t ht⟩⟩
    rintro ⟨x, hx, rfl⟩
    rwa [hs_fix x hx]
  · have hle : i.castSucc ≤ m.castSucc := not_lt.mp hm
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have him : i.succ ≤ m.succ := Fin.succ_le_succ_iff.mpr hle
    have hicm : i.castSucc ≤ m.succ := Fin.castSucc_lt_succ.le.trans him
    have hs_le : ∀ x ≤ m.succ, s x ≤ m.succ := fun x hx ↦ by
      by_cases h1 : x = i.castSucc
      · subst h1; simpa [s] using him
      · by_cases h2 : x = i.succ
        · subst h2; simpa [s] using hicm
        · simpa [s, Equiv.swap_apply_of_ne_of_ne h1 h2] using hx
    refine ⟨?_, fun ht ↦ ⟨s t, hs_le t ht, by simp [s]⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact hs_le x hx

private theorem sum_sdFlag_castSucc_eq_zero (K : AbstractSimplicialComplex ι)
    [LinearOrder (Face K)] (R : Type v) [Ring R] {q : ℕ}
    (v : Fin (q + 2) → ι) (hv : Finset.univ.image v ∈ K) (i : Fin (q + 1)) :
    ∑ π : Equiv.Perm (Fin (q + 2)),
      Equiv.Perm.sign π •
        TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R
          (sdFlag K v hv π ∘ i.castSucc.succAbove) = 0 := by
  classical
  let s : Equiv.Perm (Fin (q + 2)) := Equiv.swap i.castSucc i.succ
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  let p : Equiv.Perm (Fin (q + 2)) → Prop := fun π ↦ π i.castSucc < π i.succ
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ :
    Finset (Equiv.Perm (Fin (q + 2)))) p, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun π _ ↦ π * s) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p] at hπ ⊢
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact not_lt_of_gt hπ
  · intro π₁ _ π₂ _ h
    exact (Equiv.mulRight s).injective h
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, not_lt] at hπ
    refine ⟨π * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [p, Equiv.Perm.mul_apply, s, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact lt_of_le_of_ne hπ (π.injective.ne hne.symm)
    · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  · intro π _
    rw [sdFlag_comp_castSucc_succAbove_swap K v hv π i, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hne, mul_neg_one]
    rw [Units.smul_def, Units.smul_def, Units.val_neg, neg_smul, neg_neg]

end BoundaryHelpers

/-- **Boundary commutation for `sdMap`**: the alternating simplicial boundary commutes with the
barycentric subdivision chain map in every degree over any ring `R`. -/
theorem boundary_comp_sdMap (K : AbstractSimplicialComplex ι) [LinearOrder (Face K)]
    (R : Type v) [Ring R] (q : ℕ) :
    TauCeti.OrderedSimplicialChain.boundary R q ∘ₗ sdMap K R (q + 1) =
      sdMap K R q ∘ₗ TauCeti.OrderedSimplicialChain.boundary R q := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdMap_single, one_smul,
    TauCeti.OrderedSimplicialChain.boundary_single, map_sum, map_smul,
    RealizationCell.vertexEmbedding_face]
  let v : Fin (q + 2) → ι := c.vertexEmbedding
  have hv : Finset.univ.image v ∈ K := c.image_vertexEmbedding ▸ c.val.property
  change TauCeti.OrderedSimplicialChain.boundary R q (sdTuple K R v hv) = _
  rw [sdTuple_def, map_sum]
  simp_rw [Units.smul_def, map_zsmul, ← Units.smul_def]
  have hterm : ∀ π : Equiv.Perm (Fin (q + 2)),
      Equiv.Perm.sign π •
        TauCeti.OrderedSimplicialChain.boundary R q
          (TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R
            (sdFlag K v hv π)) =
      (∑ i : Fin (q + 1), ((-1 : R) ^ (i : ℕ)) •
        (Equiv.Perm.sign π •
          TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R
            (sdFlag K v hv π ∘ i.castSucc.succAbove))) +
      ((-1 : R) ^ (q + 1)) •
        (Equiv.Perm.sign π •
          TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R
            (sdFlag K v hv π ∘ (Fin.last (q + 1)).succAbove)) := fun π ↦ by
    rw [TauCeti.OrderedSimplicialChain.boundary_tupleChain (by convert image_sdFlag_mem K v hv π),
      Fin.sum_univ_castSucc, smul_add, Finset.smul_sum, Fin.val_last]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_castSucc, Units.smul_def, Units.smul_def, smul_comm]
    · rw [Units.smul_def, Units.smul_def, smul_comm]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hcancel : (∑ i : Fin (q + 1), ∑ π : Equiv.Perm (Fin (q + 2)),
      ((-1 : R) ^ (i : ℕ)) • (Equiv.Perm.sign π •
        TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R
          (sdFlag K v hv π ∘ i.castSucc.succAbove))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.smul_sum, sum_sdFlag_castSucc_eq_zero K R v hv i, smul_zero]
  rw [hcancel, zero_add]
  let e : Equiv.Perm (Fin (q + 2)) ≃ Fin (q + 2) × Equiv.Perm (Fin (q + 1)) :=
    (Equiv.mulRight (finRotate (q + 2))).symm.trans Equiv.Perm.decomposeFin'
  rw [← Fintype.sum_equiv e.symm (fun p : Fin (q + 2) × Equiv.Perm (Fin (q + 1)) ↦
    ((-1 : R) ^ (q + 1)) • (Equiv.Perm.sign (e.symm p) •
      TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R
        (sdFlag K v hv (e.symm p) ∘ (Fin.last (q + 1)).succAbove))) _ (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvj : Finset.univ.image (v ∘ j.succAbove) ∈ K := by
    rw [← RealizationCell.vertexEmbedding_face c j]
    exact (c.face j).image_vertexEmbedding ▸ (c.face j).val.property
  rw [sdTuple_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have he_symm : e.symm (j, σ) = Equiv.Perm.decomposeFin'Symm j σ * finRotate (q + 2) := rfl
  rw [he_symm, sdFlag_comp_last_succAbove K v hv j σ hvj,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_decomposeFin'Symm, sign_finRotate]
  have hunit : ∀ (k : ℕ) (x : TauCeti.OrderedSimplicialChain K.barycentricSubdivision R q),
      ((-1 : R) ^ k) • x = ((-1 : ℤˣ) ^ k) • x := fun k x ↦ by
    rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      ← Int.cast_smul_eq_zsmul R]
    simp
  rw [hunit (q + 1), hunit (j : ℕ), ← mul_smul, ← mul_smul]
  congr 1
  rw [show q + 2 - 1 = q + 1 from rfl]
  calc (-1 : ℤˣ) ^ (q + 1) * ((-1 : ℤˣ) ^ (j : ℕ) * Equiv.Perm.sign σ * (-1 : ℤˣ) ^ (q + 1))
      = ((-1 : ℤˣ) ^ (q + 1) * (-1 : ℤˣ) ^ (q + 1)) *
          ((-1 : ℤˣ) ^ (j : ℕ) * Equiv.Perm.sign σ) := by ac_rfl
    _ = (-1 : ℤˣ) ^ (j : ℕ) * Equiv.Perm.sign σ := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The natural barycentric subdivision morphism of ordered simplicial chain complexes
`Sd_# : C_#(K; R) ⟶ C_#(Bd K; R)`. -/
@[expose] def sdChainComplexMap (K : AbstractSimplicialComplex ι) [LinearOrder (Face K)]
    (R : Type v) [Ring R] :
    TauCeti.orderedSimplicialChainComplex K R ⟶
      TauCeti.orderedSimplicialChainComplex K.barycentricSubdivision R where
  f q :=
    eqToHom (TauCeti.orderedSimplicialChainComplex_X R q) ≫
      ModuleCat.ofHom (sdMap K R q) ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm
  comm' i j h := by
    subst i
    simp only [TauCeti.orderedSimplicialChainComplex_d, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    congr 1
    simp only [← Category.assoc]
    congr 1
    exact ModuleCat.hom_ext (boundary_comp_sdMap K R j)

/-- The degree-`q` component of `sdChainComplexMap` identifies with `sdMap K R q`. -/
@[simp]
theorem sdChainComplexMap_f (K : AbstractSimplicialComplex ι) [LinearOrder (Face K)]
    (R : Type v) [Ring R] (q : ℕ) :
    (sdChainComplexMap K R).f q =
      eqToHom (TauCeti.orderedSimplicialChainComplex_X R q) ≫
        ModuleCat.ofHom (sdMap K R q) ≫
          eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm := rfl

end SdMap

/-! ### 3. Naturality and Equivariance -/

section Naturality

/-- Transport a `SimplicialMap` across two `DecidableEq` instances on the codomain vertex type. -/
@[expose] def simplicialMapCast {α β : Type*} {d₁ d₂ : DecidableEq β}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : @PreAbstractSimplicialComplex.SimplicialMap α β d₁ K L) :
    @PreAbstractSimplicialComplex.SimplicialMap α β d₂ K L where
  toFun := f
  map_face' σ hσ := by
    have himg : @Finset.image α β d₂ f σ = @Finset.image α β d₁ f σ := by
      ext x; simp
    rw [himg]
    exact @PreAbstractSimplicialComplex.SimplicialMap.map_face' α β d₁ K L f σ hσ

/-- `simplicialMapCast` preserves the underlying vertex map. -/
@[simp]
theorem coe_simplicialMapCast {α β : Type*} {d₁ d₂ : DecidableEq β}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : @PreAbstractSimplicialComplex.SimplicialMap α β d₁ K L) :
    ⇑(simplicialMapCast (d₂ := d₂) f) = ⇑f := rfl

/-- **Full naturality of `sdMap`**: for any simplicial map `f : K → L` (not necessarily injective
or order-preserving), `sdMap L R q ∘ₗ map R f q` equals
`map R (simplicialMapCast (barycentricSubdivisionMap f)) q ∘ₗ sdMap K R q`. -/
theorem sdMap_comp_map {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (q : ℕ) [LinearOrder (Face K)] [LinearOrder (Face L)] :
    sdMap L R q ∘ₗ TauCeti.OrderedSimplicialChain.map R f q =
      TauCeti.OrderedSimplicialChain.map R
          (simplicialMapCast
            (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap f)) q ∘ₗ
        sdMap K R q := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
    TauCeti.OrderedSimplicialChain.map_single, one_smul]
  rw [sdMap_single, one_smul]
  set v : Fin (q + 1) → ι := ⇑c.vertexEmbedding
  have hv : Finset.univ.image v ∈ K := c.image_vertexEmbedding ▸ c.val.property
  have hfv : Finset.univ.image (f ∘ v) ∈ L := f.image_comp_mem hv
  rw [sdMap_tupleChain L R (f ∘ v) hfv, sdTuple_def, sdTuple_def, map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp_rw [Units.smul_def]
  rw [map_zsmul, ← Units.smul_def,
    TauCeti.OrderedSimplicialChain.map_tupleChain _ (by convert image_sdFlag_mem K v hv π)]
  congr 2
  funext j
  apply Subtype.ext
  rw [Function.comp_apply, coe_simplicialMapCast,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap_apply,
    sdFlag_val, sdFlag_val, Finset.image_image]
  rfl

/-- **Naturality of `sdChainComplexMap`** as a commuting square in `ChainComplex (ModuleCat R) ℕ`
for any simplicial map `f : K → L`. -/
theorem sdChainComplexMap_naturality {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    [LinearOrder (Face K)] [LinearOrder (Face L)] :
    sdChainComplexMap K R ≫
        TauCeti.orderedSimplicialChainComplexMap R
          (simplicialMapCast
            (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap f)) =
      TauCeti.orderedSimplicialChainComplexMap R f ≫ sdChainComplexMap L R := by
  ext q : 1
  simp only [HomologicalComplex.comp_f, sdChainComplexMap_f,
    TauCeti.orderedSimplicialChainComplexMap_f, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  congr 1
  simp only [← Category.assoc]
  congr 1
  rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
  exact ModuleCat.hom_ext (sdMap_comp_map R f q).symm

/-- `barycentricSubdivisionMap` applied to `K.smulSimplicialMap g` coincides with
`K.barycentricSubdivision.smulSimplicialMap g` under `faceMulAction K G`. -/
theorem barycentricSubdivisionMap_smulSimplicialMap {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {G : Type*} [Group G] [MulAction G ι]
    [K.IsSimplicialAction G] (g : G) :
    let _ : MulAction G (Face K) := faceMulAction K G
    have _ : K.barycentricSubdivision.IsSimplicialAction G :=
      IsSimplicialAction.barycentricSubdivision
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
        (K.smulSimplicialMap g) =
      K.barycentricSubdivision.smulSimplicialMap g := by
  let _ : MulAction G (Face K) := faceMulAction K G
  have _ : K.barycentricSubdivision.IsSimplicialAction G :=
    IsSimplicialAction.barycentricSubdivision
  apply DFunLike.ext
  intro σ
  apply Subtype.ext
  rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap_apply,
    smulSimplicialMap_apply]
  change σ.val.image (K.smulSimplicialMap g) = σ.val.map ⟨(g • ·), MulAction.injective g⟩
  rw [Finset.map_eq_image]
  rfl

/-- **Equivariance of `sdMap`** under any simplicial group action `G` on `K`. -/
theorem sdMap_smul {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [LinearOrder (Face K)] (R : Type v) [Ring R] {G : Type*} [Group G] [MulAction G ι]
    [K.IsSimplicialAction G] (g : G) (q : ℕ) :
    let _ : MulAction G (Face K) := faceMulAction K G
    have _ : K.barycentricSubdivision.IsSimplicialAction G :=
      IsSimplicialAction.barycentricSubdivision
    sdMap K R q ∘ₗ TauCeti.OrderedSimplicialChain.map R (K.smulSimplicialMap g) q =
      TauCeti.OrderedSimplicialChain.map R
          (simplicialMapCast (K.barycentricSubdivision.smulSimplicialMap g)) q ∘ₗ
        sdMap K R q := by
  intro _ _
  have hcast :
      simplicialMapCast
          (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
            (K.smulSimplicialMap g)) =
        simplicialMapCast (d₂ := LinearOrder.toDecidableEq)
          (K.barycentricSubdivision.smulSimplicialMap g) := by
    apply DFunLike.ext; intro σ
    rw [coe_simplicialMapCast, coe_simplicialMapCast,
      barycentricSubdivisionMap_smulSimplicialMap K g]
  rw [← hcast]
  exact sdMap_comp_map R (K.smulSimplicialMap g) q

/-- **Equivariance of `sdChainComplexMap`** under any simplicial group action `G` on `K`. -/
theorem sdChainComplexMap_smul {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [LinearOrder (Face K)] (R : Type v) [Ring R] {G : Type*} [Group G] [MulAction G ι]
    [K.IsSimplicialAction G] (g : G) :
    let _ : MulAction G (Face K) := faceMulAction K G
    have _ : K.barycentricSubdivision.IsSimplicialAction G :=
      IsSimplicialAction.barycentricSubdivision
    sdChainComplexMap K R ≫
        TauCeti.orderedSimplicialChainComplexMap R
          (simplicialMapCast (K.barycentricSubdivision.smulSimplicialMap g)) =
      TauCeti.orderedSimplicialChainComplexMap R (K.smulSimplicialMap g) ≫
        sdChainComplexMap K R := by
  intro _ _
  have hcast :
      simplicialMapCast
          (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
            (K.smulSimplicialMap g)) =
        simplicialMapCast (d₂ := LinearOrder.toDecidableEq)
          (K.barycentricSubdivision.smulSimplicialMap g) := by
    apply DFunLike.ext; intro σ
    rw [coe_simplicialMapCast, coe_simplicialMapCast,
      barycentricSubdivisionMap_smulSimplicialMap K g]
  rw [← hcast]
  exact sdChainComplexMap_naturality R (K.smulSimplicialMap g)

end Naturality

/-! ### 4. Iterated Barycentric Subdivision `iterBd` and `iterSdMap` -/

section IteratedSubdivision

/-- Canonical lexicographic linear order on the face set `Face K` induced by sorting each
face's vertices in increasing order. Defined as a `def` (not a global `instance`) to avoid
conflicting with the inclusion partial order on `Face K`. -/
@[instance_reducible] noncomputable def faceLinearOrder {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) : LinearOrder (Face K) :=
  LinearOrder.lift' (fun σ : Face K ↦ σ.val.sort (· ≤ ·)) fun σ τ h ↦ by
    classical
    apply Subtype.ext
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset h

/-- Dependent pair packaging the vertex type and complex of the `k`-th iterated barycentric
subdivision of `K`. -/
@[reducible, expose] noncomputable def iterBdPair {ι : Type u} (K : AbstractSimplicialComplex ι) :
    ℕ → Σ V : Type u, AbstractSimplicialComplex V
  | 0 => ⟨ι, K⟩
  | k + 1 =>
    let prev := iterBdPair K k
    ⟨Face prev.2, prev.2.barycentricSubdivision⟩

/-- The vertex type of the `k`-th iterated barycentric subdivision of `K`. -/
@[reducible, expose] noncomputable def iterBdVertex (ι : Type u) (K : AbstractSimplicialComplex ι)
    (k : ℕ) : Type u :=
  (iterBdPair K k).1

/-- The `k`-th iterated barycentric subdivision complex `Bd^k K`, with `iterBd K 0 = K` and
`iterBd K (k + 1) = (iterBd K k).barycentricSubdivision`. -/
@[reducible, expose] noncomputable def iterBd {ι : Type u} (K : AbstractSimplicialComplex ι)
    (k : ℕ) : AbstractSimplicialComplex (iterBdVertex ι K k) :=
  (iterBdPair K k).2

/-- Definitional base equation `iterBdVertex ι K 0 = ι`. -/
theorem iterBdVertex_zero (ι : Type u) (K : AbstractSimplicialComplex ι) :
    iterBdVertex ι K 0 = ι := rfl

/-- Definitional step equation `iterBdVertex ι K (k + 1) = Face (iterBd K k)`. -/
theorem iterBdVertex_succ (ι : Type u) (K : AbstractSimplicialComplex ι) (k : ℕ) :
    iterBdVertex ι K (k + 1) = Face (iterBd K k) := rfl

/-- Base equation `iterBd K 0 = K`. -/
theorem iterBd_zero {ι : Type u} (K : AbstractSimplicialComplex ι) :
    iterBd K 0 = K := rfl

/-- Step equation `iterBd K (k + 1) = (iterBd K k).barycentricSubdivision`. -/
theorem iterBd_succ {ι : Type u} (K : AbstractSimplicialComplex ι) (k : ℕ) :
    iterBd K (k + 1) = (iterBd K k).barycentricSubdivision := rfl

/-- Canonical linear order on the vertices of `iterBd K k`, iterated via `faceLinearOrder`. -/
@[expose, instance_reducible] noncomputable def iterBdLinearOrder {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) : (k : ℕ) → LinearOrder (iterBdVertex ι K k)
  | 0 => ‹LinearOrder ι›
  | k + 1 =>
    let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
    faceLinearOrder (iterBd K k)

/-- Base equation `iterBdLinearOrder K 0 = ‹LinearOrder ι›`. -/
@[simp]
theorem iterBdLinearOrder_zero {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) :
    iterBdLinearOrder K 0 = ‹LinearOrder ι› := rfl

/-- Step equation `iterBdLinearOrder K (k + 1) = faceLinearOrder (iterBd K k)`. -/
@[simp]
theorem iterBdLinearOrder_succ {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ) :
    iterBdLinearOrder K (k + 1) =
      @faceLinearOrder (iterBdVertex ι K k) (iterBdLinearOrder K k) (iterBd K k) := rfl

/-- Canonical `DecidableEq` on `iterBdVertex κ L k`, induced by `[DecidableEq κ]`. -/
@[expose, instance_reducible] def iterBdDecidableEq {κ : Type w} [DecidableEq κ]
    (L : AbstractSimplicialComplex κ) : (k : ℕ) → DecidableEq (iterBdVertex κ L k)
  | 0 => ‹DecidableEq κ›
  | k + 1 =>
    let _ := iterBdDecidableEq L k
    inferInstance

/-- The `k`-th iterated barycentric subdivision chain map
`Sd^k_q : C_q(K; R) →ₗ[R] C_q(Bd^k K; R)`. -/
@[expose] noncomputable def iterSdMap {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (k q : ℕ) →
      TauCeti.OrderedSimplicialChain K R q →ₗ[R]
        let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
        TauCeti.OrderedSimplicialChain (iterBd K k) R q
  | 0, _ => LinearMap.id
  | k + 1, q =>
    let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
    let _ : LinearOrder (iterBdVertex ι K (k + 1)) := iterBdLinearOrder K (k + 1)
    sdMap (iterBd K k) R q ∘ₗ iterSdMap K R k q

/-- Base equation `iterSdMap K R 0 q = LinearMap.id`. -/
@[simp]
theorem iterSdMap_zero {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (q : ℕ) :
    iterSdMap K R 0 q = LinearMap.id := rfl

/-- Step equation `iterSdMap K R (k + 1) q = sdMap (iterBd K k) R q ∘ₗ iterSdMap K R k q`. -/
theorem iterSdMap_succ {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (k q : ℕ) :
    let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
    let _ : LinearOrder (iterBdVertex ι K (k + 1)) := iterBdLinearOrder K (k + 1)
    iterSdMap K R (k + 1) q = sdMap (iterBd K k) R q ∘ₗ iterSdMap K R k q := rfl

/-- Boundary commutation for the `k`-th iterated barycentric subdivision chain map `iterSdMap`. -/
theorem boundary_comp_iterSdMap {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] :
    (k q : ℕ) →
      let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
      TauCeti.OrderedSimplicialChain.boundary R q ∘ₗ iterSdMap K R k (q + 1) =
        iterSdMap K R k q ∘ₗ TauCeti.OrderedSimplicialChain.boundary R q
  | 0, q => by intro _; simp
  | k + 1, q => by
    intro _
    let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
    rw [iterSdMap_succ, iterSdMap_succ, ← LinearMap.comp_assoc,
      boundary_comp_sdMap (iterBd K k) R q, LinearMap.comp_assoc,
      boundary_comp_iterSdMap K R k q, LinearMap.comp_assoc]

/-- The `k`-th iterated barycentric subdivision morphism of ordered chain complexes
`Sd^k_# : C_#(K; R) ⟶ C_#(Bd^k K; R)`. -/
@[expose] noncomputable def iterSdChainComplexMap {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (k : ℕ) →
      TauCeti.orderedSimplicialChainComplex K R ⟶
        let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
        TauCeti.orderedSimplicialChainComplex (iterBd K k) R
  | 0 => 𝟙 _
  | k + 1 =>
    let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
    let _ : LinearOrder (iterBdVertex ι K (k + 1)) := iterBdLinearOrder K (k + 1)
    iterSdChainComplexMap K R k ≫ sdChainComplexMap (iterBd K k) R

/-- Base equation `iterSdChainComplexMap K R 0 = 𝟙 _`. -/
@[simp]
theorem iterSdChainComplexMap_zero {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    iterSdChainComplexMap K R 0 = 𝟙 _ := rfl

/-- Step equation `iterSdChainComplexMap K R (k + 1)`. -/
theorem iterSdChainComplexMap_succ {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (k : ℕ) :
    let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
    let _ : LinearOrder (iterBdVertex ι K (k + 1)) := iterBdLinearOrder K (k + 1)
    iterSdChainComplexMap K R (k + 1) =
      iterSdChainComplexMap K R k ≫ sdChainComplexMap (iterBd K k) R := rfl

/-- The degree-`q` component of `iterSdChainComplexMap K R k` identifies with
`iterSdMap K R k q`. -/
@[simp]
theorem iterSdChainComplexMap_f {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (k q : ℕ) →
      let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
      (iterSdChainComplexMap K R k).f q =
        eqToHom (TauCeti.orderedSimplicialChainComplex_X R q) ≫
          ModuleCat.ofHom (iterSdMap K R k q) ≫
            eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm
  | 0, q => by
    intro _
    simp [iterSdChainComplexMap_zero]
  | k + 1, q => by
    intro _
    let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
    rw [iterSdChainComplexMap_succ, HomologicalComplex.comp_f, iterSdChainComplexMap_f K R k q,
      sdChainComplexMap_f, iterSdMap_succ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1

/-- The `k`-th iterated barycentric subdivision of a simplicial map `f : K → L`. -/
@[expose] noncomputable def iterBdMap {ι : Type u} {κ : Type w} [DecidableEq κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (k : ℕ) →
      let _ := iterBdDecidableEq L k
      PreAbstractSimplicialComplex.SimplicialMap
        (iterBd K k).toPreAbstractSimplicialComplex
        (iterBd L k).toPreAbstractSimplicialComplex
  | 0 => f
  | k + 1 =>
    let _ := iterBdDecidableEq L k
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap (iterBdMap f k)

/-- Base equation `iterBdMap f 0 = f`. -/
@[simp]
theorem iterBdMap_zero {ι : Type u} {κ : Type w} [DecidableEq κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    iterBdMap f 0 = f := rfl

/-- Step equation `iterBdMap f (k + 1) = barycentricSubdivisionMap (iterBdMap f k)`. -/
theorem iterBdMap_succ {ι : Type u} {κ : Type w} [DecidableEq κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (k : ℕ) :
    let _ := iterBdDecidableEq L k
    iterBdMap f (k + 1) =
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
        (iterBdMap f k) := rfl

/-- Pointwise face action of `iterBdMap f (k + 1)` for any `[DecidableEq (iterBdVertex κ L k)]`. -/
theorem coe_iterBdMap_succ {ι : Type u} {κ : Type w} [DecidableEq κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (k : ℕ) [DecidableEq (iterBdVertex κ L k)] (σ : Face (iterBd K k)) :
    (iterBdMap f (k + 1) σ).val = σ.val.image (iterBdMap f k) := by
  let _ := iterBdDecidableEq L k
  rw [iterBdMap_succ,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap_apply]
  ext x; simp

/-- Functoriality of `iterBdMap` on the identity simplicial map. -/
@[simp]
theorem iterBdMap_id {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    (k : ℕ) →
      let _ := iterBdDecidableEq K k
      iterBdMap (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) k =
        PreAbstractSimplicialComplex.SimplicialMap.id (iterBd K k).toPreAbstractSimplicialComplex
  | 0 => rfl
  | k + 1 => by
    let _ := iterBdDecidableEq K k
    rw [iterBdMap_succ, iterBdMap_id K k,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap_id]

/-- Functoriality of `iterBdMap` on composition of simplicial maps. -/
theorem iterBdMap_comp {ι κ τ : Type*} [DecidableEq κ] [DecidableEq τ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {P : AbstractSimplicialComplex τ}
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (k : ℕ) →
      let _ := iterBdDecidableEq L k
      let _ := iterBdDecidableEq P k
      iterBdMap (g.comp f) k = (iterBdMap g k).comp (iterBdMap f k)
  | 0 => rfl
  | k + 1 => by
    intro _ _
    let _ := iterBdDecidableEq L k
    let _ := iterBdDecidableEq P k
    rw [iterBdMap_succ, iterBdMap_succ, iterBdMap_succ, iterBdMap_comp g f k,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap_comp]

/-- **Naturality of `iterSdMap`**: for any simplicial map `f : K → L`, `iterSdMap` commutes with
the chain maps induced by `f` and `simplicialMapCast (iterBdMap f k)`. -/
theorem iterSdMap_comp_map {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (k q : ℕ) →
      let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
      let _ : LinearOrder (iterBdVertex κ L k) := iterBdLinearOrder L k
      iterSdMap L R k q ∘ₗ TauCeti.OrderedSimplicialChain.map R f q =
        TauCeti.OrderedSimplicialChain.map R
            (simplicialMapCast (d₁ := iterBdDecidableEq L k) (iterBdMap f k)) q ∘ₗ
          iterSdMap K R k q
  | 0, q => by
    intro _ _
    simp only [iterSdMap_zero, LinearMap.id_comp, LinearMap.comp_id]
    rfl
  | k + 1, q => by
    intro _ _
    let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
    let _ : LinearOrder (iterBdVertex κ L k) := iterBdLinearOrder L k
    have hstep := sdMap_comp_map R
      (simplicialMapCast (d₁ := iterBdDecidableEq L k) (iterBdMap f k)) q
    have hcongr :
        TauCeti.OrderedSimplicialChain.map R
            (simplicialMapCast
              (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
                (simplicialMapCast (d₁ := iterBdDecidableEq L k) (iterBdMap f k)))) q =
          TauCeti.OrderedSimplicialChain.map R
            (simplicialMapCast (d₁ := iterBdDecidableEq L (k + 1)) (iterBdMap f (k + 1))) q := by
      congr 1
      apply DFunLike.ext; intro σ; apply Subtype.ext
      rw [coe_simplicialMapCast, coe_simplicialMapCast,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap_apply,
        coe_iterBdMap_succ]
      ext x; simp
    rw [iterSdMap_succ, iterSdMap_succ, LinearMap.comp_assoc, iterSdMap_comp_map R f k q,
      ← LinearMap.comp_assoc, hstep, hcongr, LinearMap.comp_assoc]

/-- **Naturality of `iterSdChainComplexMap`** as a commuting square in
`ChainComplex (ModuleCat R) ℕ`. -/
theorem iterSdChainComplexMap_naturality {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (k : ℕ) →
      let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
      let _ : LinearOrder (iterBdVertex κ L k) := iterBdLinearOrder L k
      iterSdChainComplexMap K R k ≫
          TauCeti.orderedSimplicialChainComplexMap R
            (simplicialMapCast (d₁ := iterBdDecidableEq L k) (iterBdMap f k)) =
        TauCeti.orderedSimplicialChainComplexMap R f ≫ iterSdChainComplexMap L R k
  | 0 => by
    intro _ _
    simp only [iterSdChainComplexMap_zero, Category.id_comp, Category.comp_id]
    rfl
  | k + 1 => by
    intro _ _
    let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
    let _ : LinearOrder (iterBdVertex κ L k) := iterBdLinearOrder L k
    have hstep := sdChainComplexMap_naturality R
      (simplicialMapCast (d₁ := iterBdDecidableEq L k) (iterBdMap f k))
    have hcongr :
        TauCeti.orderedSimplicialChainComplexMap R
            (simplicialMapCast
              (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
                (simplicialMapCast (d₁ := iterBdDecidableEq L k) (iterBdMap f k)))) =
          TauCeti.orderedSimplicialChainComplexMap R
            (simplicialMapCast (d₁ := iterBdDecidableEq L (k + 1)) (iterBdMap f (k + 1))) := by
      congr 1
      apply DFunLike.ext; intro σ; apply Subtype.ext
      rw [coe_simplicialMapCast, coe_simplicialMapCast,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap_apply,
        coe_iterBdMap_succ]
      ext x; simp
    rw [iterSdChainComplexMap_succ, iterSdChainComplexMap_succ, Category.assoc, ← hcongr, hstep,
      ← Category.assoc, iterSdChainComplexMap_naturality R f k, Category.assoc]

/-! ### 5. Iterated Group Actions, Equivariance, and Freeness -/

/-- Dependent subtype bundling the `G`-action on `iterBdVertex ι K k` together with its
`IsSimplicialAction` proof on `iterBd K k`. -/
@[expose] noncomputable def iterBdActionPair {ι : Type u} (K : AbstractSimplicialComplex ι)
    (G : Type*) [Group G] [MulAction G ι] [K.IsSimplicialAction G] :
    (k : ℕ) → { inst : MulAction G (iterBdVertex ι K k) //
      @IsSimplicialAction (iterBdVertex ι K k) (iterBd K k) G _ inst }
  | 0 => ⟨‹MulAction G ι›, ‹K.IsSimplicialAction G›⟩
  | k + 1 =>
    let prev := iterBdActionPair K G k
    let _ : MulAction G (iterBdVertex ι K k) := prev.val
    have _ : (iterBd K k).IsSimplicialAction G := prev.property
    ⟨faceMulAction (iterBd K k) G, IsSimplicialAction.barycentricSubdivision⟩

/-- Left `G`-action on the vertices of the `k`-th iterated barycentric subdivision `iterBd K k`. -/
@[expose, instance_reducible] noncomputable def iterBdMulAction {ι : Type u}
    (K : AbstractSimplicialComplex ι) (G : Type*) [Group G] [MulAction G ι]
    [K.IsSimplicialAction G] (k : ℕ) :
    MulAction G (iterBdVertex ι K k) :=
  (iterBdActionPair K G k).val

/-- The induced `G`-action on `iterBd K k` is a simplicial action for every `k : ℕ`. -/
theorem isSimplicialAction_iterBd {ι : Type u} (K : AbstractSimplicialComplex ι)
    (G : Type*) [Group G] [MulAction G ι] [K.IsSimplicialAction G] (k : ℕ) :
    let _ : MulAction G (iterBdVertex ι K k) := iterBdMulAction K G k
    (iterBd K k).IsSimplicialAction G :=
  (iterBdActionPair K G k).property

/-- Base equation `iterBdMulAction K G 0 = ‹MulAction G ι›`. -/
@[simp]
theorem iterBdMulAction_zero {ι : Type u} (K : AbstractSimplicialComplex ι)
    (G : Type*) [Group G] [MulAction G ι] [K.IsSimplicialAction G] :
    iterBdMulAction K G 0 = ‹MulAction G ι› := rfl

/-- Step equation for `iterBdMulAction`: at step `k + 1` it is `faceMulAction (iterBd K k) G`. -/
theorem iterBdMulAction_succ {ι : Type u} (K : AbstractSimplicialComplex ι)
    (G : Type*) [Group G] [MulAction G ι] [K.IsSimplicialAction G] (k : ℕ) :
    let _ : MulAction G (iterBdVertex ι K k) := iterBdMulAction K G k
    have _ : (iterBd K k).IsSimplicialAction G := isSimplicialAction_iterBd K G k
    iterBdMulAction K G (k + 1) = faceMulAction (iterBd K k) G := rfl

/-- `iterBdMap (K.smulSimplicialMap g) k` coincides with
`simplicialMapCast ((iterBd K k).smulSimplicialMap g)`. -/
theorem iterBdMap_smulSimplicialMap {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {G : Type*} [Group G] [MulAction G ι]
    [K.IsSimplicialAction G] (g : G) :
    (k : ℕ) →
      let _ : MulAction G (iterBdVertex ι K k) := iterBdMulAction K G k
      have _ : (iterBd K k).IsSimplicialAction G := isSimplicialAction_iterBd K G k
      let _ := iterBdDecidableEq K k
      iterBdMap (K.smulSimplicialMap g) k = (iterBd K k).smulSimplicialMap g
  | 0 => by
    apply DFunLike.ext; intro v; rfl
  | k + 1 => by
    let _ : MulAction G (iterBdVertex ι K k) := iterBdMulAction K G k
    have _ : (iterBd K k).IsSimplicialAction G := isSimplicialAction_iterBd K G k
    let _ : MulAction G (iterBdVertex ι K (k + 1)) := iterBdMulAction K G (k + 1)
    have _ : (iterBd K (k + 1)).IsSimplicialAction G := isSimplicialAction_iterBd K G (k + 1)
    let _ := iterBdDecidableEq K k
    let _ := iterBdDecidableEq K (k + 1)
    rw [iterBdMap_succ, iterBdMap_smulSimplicialMap K g k]
    exact barycentricSubdivisionMap_smulSimplicialMap (iterBd K k) g

/-- **Equivariance of `iterSdMap`** under any simplicial group action `G` on `K`. -/
theorem iterSdMap_smul {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] {G : Type*} [Group G] [MulAction G ι] [K.IsSimplicialAction G]
    (g : G) (k q : ℕ) :
    let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
    let _ : MulAction G (iterBdVertex ι K k) := iterBdMulAction K G k
    have _ : (iterBd K k).IsSimplicialAction G := isSimplicialAction_iterBd K G k
    let _ := iterBdDecidableEq K k
    iterSdMap K R k q ∘ₗ TauCeti.OrderedSimplicialChain.map R (K.smulSimplicialMap g) q =
      TauCeti.OrderedSimplicialChain.map R
          (simplicialMapCast ((iterBd K k).smulSimplicialMap g)) q ∘ₗ
        iterSdMap K R k q := by
  intro _ _ _ _
  have hcast :
      simplicialMapCast (d₂ := LinearOrder.toDecidableEq)
          (iterBdMap (K.smulSimplicialMap g) k) =
        simplicialMapCast (d₂ := LinearOrder.toDecidableEq)
          ((iterBd K k).smulSimplicialMap g) := by
    apply DFunLike.ext; intro σ
    rw [coe_simplicialMapCast, coe_simplicialMapCast, iterBdMap_smulSimplicialMap K g k]
  rw [← hcast]
  exact iterSdMap_comp_map R (K.smulSimplicialMap g) k q

/-- **Equivariance of `iterSdChainComplexMap`** under any simplicial group action `G` on `K`. -/
theorem iterSdChainComplexMap_smul {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {G : Type*} [Group G] [MulAction G ι]
    [K.IsSimplicialAction G] (g : G) (k : ℕ) :
    let _ : LinearOrder (iterBdVertex ι K k) := iterBdLinearOrder K k
    let _ : MulAction G (iterBdVertex ι K k) := iterBdMulAction K G k
    have _ : (iterBd K k).IsSimplicialAction G := isSimplicialAction_iterBd K G k
    let _ := iterBdDecidableEq K k
    iterSdChainComplexMap K R k ≫
        TauCeti.orderedSimplicialChainComplexMap R
          (simplicialMapCast ((iterBd K k).smulSimplicialMap g)) =
      TauCeti.orderedSimplicialChainComplexMap R (K.smulSimplicialMap g) ≫
        iterSdChainComplexMap K R k := by
  intro _ _ _ _
  have hcast :
      simplicialMapCast (d₂ := LinearOrder.toDecidableEq)
          (iterBdMap (K.smulSimplicialMap g) k) =
        simplicialMapCast (d₂ := LinearOrder.toDecidableEq)
          ((iterBd K k).smulSimplicialMap g) := by
    apply DFunLike.ext; intro σ
    rw [coe_simplicialMapCast, coe_simplicialMapCast, iterBdMap_smulSimplicialMap K g k]
  rw [← hcast]
  exact iterSdChainComplexMap_naturality R (K.smulSimplicialMap g) k

/-- Triviality of simplex stabilizers is preserved across all iterated barycentric
subdivisions `iterBd K k`. -/
theorem IsSimplicialAction.eq_one_of_smul_face_eq_iterBd {ι : Type u}
    {K : AbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
    [K.IsSimplicialAction G]
    (htriv : ∀ (g : G) ⦃σ : Finset ι⦄, σ ∈ K →
      σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1) :
    (k : ℕ) →
      let _ : MulAction G (iterBdVertex ι K k) := iterBdMulAction K G k
      ∀ (g : G) ⦃σ : Finset (iterBdVertex ι K k)⦄, σ ∈ iterBd K k →
        σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1
  | 0 => htriv
  | k + 1 => fun g ρ hρ h ↦ by
    let _ : MulAction G (iterBdVertex ι K k) := iterBdMulAction K G k
    have _ : (iterBd K k).IsSimplicialAction G := isSimplicialAction_iterBd K G k
    obtain ⟨σ, hσ⟩ := ((iterBd K k).barycentricSubdivision.isRelLowerSet_faces hρ).1
    exact IsSimplicialAction.eq_one_of_smul_mem_barycentricSubdivision
      (IsSimplicialAction.eq_one_of_smul_face_eq_iterBd htriv k)
      g hρ σ hσ (h ▸ Finset.mem_map.mpr ⟨σ, hσ, rfl⟩)

/-- Contrapositive form: if every `g ≠ 1` moves every simplex of `K`, then every `g ≠ 1` moves
every simplex of `iterBd K k` for all `k : ℕ`. -/
theorem IsSimplicialAction.smul_face_ne_of_ne_one_iterBd {ι : Type u}
    {K : AbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
    [K.IsSimplicialAction G]
    (htriv : ∀ g ≠ (1 : G), ∀ ⦃σ : Finset ι⦄, σ ∈ K →
      σ.map ⟨(g • ·), MulAction.injective g⟩ ≠ σ)
    (k : ℕ) :
    let _ : MulAction G (iterBdVertex ι K k) := iterBdMulAction K G k
    ∀ g ≠ (1 : G), ∀ ⦃σ : Finset (iterBdVertex ι K k)⦄, σ ∈ iterBd K k →
      σ.map ⟨(g • ·), MulAction.injective g⟩ ≠ σ := by
  intro _ g hg σ hσ heq
  exact hg (IsSimplicialAction.eq_one_of_smul_face_eq_iterBd
    (fun g' σ' hσ' heq' ↦ by_contra fun hg' ↦ htriv g' hg' hσ' heq') k g hσ heq)

/-- Every non-identity group element moves every bundled face `σ : Face (iterBd K k)` under
`faceMulAction (iterBd K k) G` whenever `K` has trivial simplex stabilizers. -/
theorem IsSimplicialAction.smul_ne_of_ne_one_iterBd {ι : Type u}
    {K : AbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
    [K.IsSimplicialAction G]
    (htriv : ∀ g ≠ (1 : G), ∀ ⦃σ : Finset ι⦄, σ ∈ K →
      σ.map ⟨(g • ·), MulAction.injective g⟩ ≠ σ)
    (k : ℕ) :
    let _ : MulAction G (iterBdVertex ι K k) := iterBdMulAction K G k
    have _ : (iterBd K k).IsSimplicialAction G := isSimplicialAction_iterBd K G k
    let _ : MulAction G (Face (iterBd K k)) := faceMulAction (iterBd K k) G
    ∀ g ≠ (1 : G), ∀ σ : Face (iterBd K k), g • σ ≠ σ := by
  intro _ _ _ g hg σ heq
  exact IsSimplicialAction.smul_face_ne_of_ne_one_iterBd htriv k g hg σ.property
    (congrArg Subtype.val heq)

/-- From the second barycentric subdivision onward (`2 ≤ k`), any simplicial action with trivial
simplex stabilizers induces a free simplicial action on `iterBd K k`. -/
theorem IsSimplicialAction.isFreeSimplicialAction_iterBd {ι : Type u}
    {K : AbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
    [K.IsSimplicialAction G]
    (htriv : ∀ (g : G) ⦃σ : Finset ι⦄, σ ∈ K →
      σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1)
    {k : ℕ} (hk : 2 ≤ k) :
    let _ : MulAction G (iterBdVertex ι K k) := iterBdMulAction K G k
    (iterBd K k).IsFreeSimplicialAction G := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let _ : MulAction G (iterBdVertex ι K m) := iterBdMulAction K G m
  have _ : (iterBd K m).IsSimplicialAction G := isSimplicialAction_iterBd K G m
  exact IsSimplicialAction.isFreeSimplicialAction_sd2
    (IsSimplicialAction.eq_one_of_smul_face_eq_iterBd htriv m)

end IteratedSubdivision

/-! ### 6. Concrete Witnesses -/

section Witnesses

/-- In degree `0`, `sdMap` sends every `0`-cell `vertex K a` to the `0`-cell of the singleton
barycenter `{a}`. -/
theorem sdMap_vertex {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [LinearOrder (Face K)] (R : Type v) [Ring R] (a : ι) :
    sdMap K R 0 (Finsupp.single (RealizationCell.vertex K a) (1 : R)) =
      Finsupp.single
        (RealizationCell.vertex K.barycentricSubdivision ⟨{a}, K.singleton_mem a⟩) (1 : R) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
  rw [sdMap_single, one_smul, sdTuple_def, huniv, Finset.sum_singleton,
    Equiv.Perm.sign_one, one_smul]
  have hflag : sdFlag K (RealizationCell.vertex K a).vertexEmbedding
      ((RealizationCell.vertex K a).image_vertexEmbedding ▸
        (RealizationCell.vertex K a).val.property) 1 =
      (RealizationCell.vertex K.barycentricSubdivision
        ⟨{a}, K.singleton_mem a⟩).vertexEmbedding := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    apply Subtype.ext
    ext x
    simp [sdFlag_val, eq_comm]
  rw [hflag, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding]

/-- On the standard `1`-simplex `⊤ : AbstractSimplicialComplex (Fin 2)` over any ring `R`,
`sdMap` splits the edge `[0, 1]` into the oriented chain `[{0}, {0, 1}] - [{1}, {0, 1}]`. -/
theorem sdMap_finTwo_one (R : Type v) [Ring R] :
    let K : AbstractSimplicialComplex (Fin 2) := ⊤
    let _ : LinearOrder (Face K) := faceLinearOrder K
    let c : RealizationCell K 1 := ⟨⟨{0, 1}, Finset.insert_nonempty _ _⟩, by decide⟩
    let v0 : Face K := ⟨{0}, K.singleton_mem 0⟩
    let v1 : Face K := ⟨{1}, K.singleton_mem 1⟩
    let b01 : Face K := ⟨{0, 1}, Finset.insert_nonempty _ _⟩
    sdMap K R 1 (Finsupp.single c (1 : R)) =
      TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R ![v0, b01] -
        TauCeti.OrderedSimplicialChain.tupleChain (K := K.barycentricSubdivision) R
          ![v1, b01] := by
  intro K _ c v0 v1 b01
  rw [sdMap_single, one_smul, sdTuple_def]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [huniv, Finset.sum_pair hne, Equiv.Perm.sign_one, one_smul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  have hlt : (c.vertexEmbedding 0 : ℕ) < (c.vertexEmbedding 1 : ℕ) :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  have hc0 : c.vertexEmbedding 0 = 0 := Fin.ext (by omega)
  have hc1 : c.vertexEmbedding 1 = 1 := Fin.ext (by omega)
  have hIic0 : (Finset.Iic (0 : Fin 2)) = {0} := by decide
  have hIic1 : (Finset.Iic (1 : Fin 2)) = {0, 1} := by decide
  have hflag1 : sdFlag K c.vertexEmbedding (c.image_vertexEmbedding ▸ c.val.property) 1 =
      ![v0, b01] := by
    funext i; fin_cases i
    · apply Subtype.ext; dsimp only
      rw [sdFlag_val, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hIic0, Finset.image_singleton]
      simp [hc0, v0]
    · apply Subtype.ext; dsimp only
      rw [sdFlag_val, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hIic1, Finset.image_insert,
        Finset.image_singleton]
      simp [hc0, hc1, b01]
  have hflag2 : sdFlag K c.vertexEmbedding (c.image_vertexEmbedding ▸ c.val.property)
      (Equiv.swap 0 1) =
      ![v1, b01] := by
    funext i; fin_cases i
    · apply Subtype.ext; dsimp only
      rw [sdFlag_val, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hIic0, Finset.image_singleton]
      simp [hc1, v1]
    · apply Subtype.ext; dsimp only
      rw [sdFlag_val, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hIic1, Finset.image_insert,
        Finset.image_singleton]
      simp [hc0, hc1, b01, Finset.pair_comm]
  rw [hflag1, hflag2, sub_eq_add_neg]
  congr 1
  rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]

/-- `[Nontrivial]` equivariant witness: the `ℤ`-translation action on the discrete complex
`⊥ : AbstractSimplicialComplex ℤ` has trivial simplex stabilizers and therefore induces a free
simplicial action on `iterBd (⊥ : AbstractSimplicialComplex ℤ) k` for every `k ≥ 2`, while the
iterated subdivision chain map `iterSdChainComplexMap` is `ℤ`-equivariant for all `k`. -/
theorem isFreeSimplicialAction_iterBd_bot_int (k : ℕ) (hk : 2 ≤ k) :
    let _ : MulAction (Multiplicative ℤ) ℤ := shiftMulActionInt
    have _ : (⊥ : AbstractSimplicialComplex ℤ).IsSimplicialAction (Multiplicative ℤ) :=
      isFreeSimplicialAction_bot_int.toIsSimplicialAction
    let _ : MulAction (Multiplicative ℤ) (iterBdVertex ℤ (⊥ : AbstractSimplicialComplex ℤ) k) :=
      iterBdMulAction (⊥ : AbstractSimplicialComplex ℤ) (Multiplicative ℤ) k
    (iterBd (⊥ : AbstractSimplicialComplex ℤ) k).IsFreeSimplicialAction (Multiplicative ℤ) := by
  let _ : MulAction (Multiplicative ℤ) ℤ := shiftMulActionInt
  have _ : (⊥ : AbstractSimplicialComplex ℤ).IsFreeSimplicialAction (Multiplicative ℤ) :=
    isFreeSimplicialAction_bot_int
  exact IsSimplicialAction.isFreeSimplicialAction_iterBd
    (fun g σ hσ heq ↦ IsFreeSimplicialAction.eq_one_of_smul_face_eq hσ heq) hk

/-- Degenerate `sdTuple` witness over any ring `R` (including characteristic `2`): the
repeated-vertex `1`-tuple `![0, 0]` on `⊤ : AbstractSimplicialComplex (Fin 2)` has `sdTuple = 0`.
-/
theorem sdTuple_finTwo_repeat (R : Type v) [Ring R] :
    let K : AbstractSimplicialComplex (Fin 2) := ⊤
    let _ : LinearOrder (Face K) := faceLinearOrder K
    sdTuple K R ![0, 0] (Finset.image_nonempty.mpr Finset.univ_nonempty) = 0 := by
  intro K _
  refine sdTuple_eq_zero_of_not_injective K R
    (Finset.image_nonempty.mpr Finset.univ_nonempty) fun hinj ↦ ?_
  have h01 : (0 : Fin 2) = 1 := hinj (by simp)
  exact absurd h01 (by decide)

end Witnesses

end AbstractSimplicialComplex
