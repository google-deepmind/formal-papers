module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link

/-!
# Combinatorial Simple Polytopes, Eulerian Sphere Closure, Faces, Products, and Standard Models

Closure properties of `PreAbstractSimplicialComplex.IsEulerianSphere` under links, injective
relabelings, and simplicial joins; core theory of combinatorial simple polytopes (`CombPolytope`,
`IsSimpleCombPolytope`, `IsFlagPolytope`), combinatorial equivalences (`CombEquiv`, `IsCombEquiv`),
face links (`face`), Cartesian products via joins (`prod`), standard models (`intervalCombPolytope`,
`cubeCombPolytope`, `simplexCombPolytope`), and `[Nontrivial]` separation witnesses.

## Main declarations

- `PreAbstractSimplicialComplex.IsEulerianSphere.link`,
  `PreAbstractSimplicialComplex.isEulerianSphere_map_iff_of_injective`,
  `PreAbstractSimplicialComplex.IsEulerianSphere.join`: Eulerian sphere closure.
- `CombPolytope`, `CombPolytope.IsDownwardClosed`, `CombPolytope.toPreAbstractSimplicialComplex`,
  `CombPolytope.IsSimpleCombPolytope`, `CombPolytope.IsFlagPolytope`,
  `CombPolytope.isFlagPolytope_iff_isFlag`: polytope nerves, simplicity, and flagness.
- `CombPolytope.mapEquiv`, `CombPolytope.CombEquiv`, `CombPolytope.IsCombEquiv`: facet relabeling
  and combinatorial equivalence.
- `CombPolytope.FaceFacet`, `CombPolytope.face`, `CombPolytope.prod`,
  `CombPolytope.IsSimpleCombPolytope.face`, `CombPolytope.IsFlagPolytope.face`,
  `CombPolytope.IsSimpleCombPolytope.prod`, `CombPolytope.IsFlagPolytope.prod`,
  `CombPolytope.isCombEquiv_face_prod`: face links and join products.
- `CombPolytope.intervalCombPolytope`, `CombPolytope.cubeCombPolytope`,
  `CombPolytope.simplexCombPolytope`, `CombPolytope.isSimpleCombPolytope_cubeCombPolytope`,
  `CombPolytope.isFlagPolytope_cubeCombPolytope`,
  `CombPolytope.isSimpleCombPolytope_simplexCombPolytope`,
  `CombPolytope.isFlagPolytope_simplexCombPolytope_iff`, and `[Nontrivial]` witnesses.
-/

public section

/-! ### 1. Eulerian sphere closure under links, injective relabelings, and joins -/

namespace PreAbstractSimplicialComplex

section EulerianSphereClosure

private theorem link_map_of_injective {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ} (hf : Function.Injective f) (σ : Finset ι) :
    link (K.map f) (σ.image f) = (link K σ).map f := by
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_link_nonempty, mem_map_iff]
  constructor
  · rintro ⟨hτne, hdis, hmem⟩
    obtain ⟨ω, hωK, hωeq⟩ := mem_map_iff.mp hmem
    have hσω : σ ⊆ ω := (Finset.image_subset_image_iff hf).mp (hωeq ▸ Finset.subset_union_right)
    refine ⟨ω \ σ, mem_link_nonempty.mpr ⟨?_, Finset.sdiff_disjoint, ?_⟩, ?_⟩
    · refine Finset.sdiff_nonempty.mpr fun hωσ ↦ ?_
      obtain ⟨x, hx⟩ := hτne
      have hx' : x ∈ σ.image f := Finset.image_subset_image hωσ (hωeq ▸ Finset.mem_union_left _ hx)
      exact Finset.disjoint_left.mp hdis hx hx'
    · rwa [Finset.sdiff_union_of_subset hσω]
    · dsimp only
      rw [Finset.image_sdiff_of_injOn (s := ω) (t := σ) hf.injOn hσω, hωeq,
        Finset.union_sdiff_cancel_right hdis]
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρne, hdis, hρσ⟩ := mem_link_nonempty.mp hρ
    refine ⟨hρne.image f, Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h₂
      exact Finset.disjoint_left.mp hdis ha (hf hab ▸ hb)
    · rw [← Finset.image_union]; exact mem_map_iff.mpr ⟨ρ ∪ σ, hρσ, rfl⟩

private theorem eulerChar_map_of_injective {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ} (hf : Function.Injective f)
    (hK : K.faces.Finite) : (K.map f).eulerChar = K.eulerChar := by
  have hKm : (K.map f).faces.Finite := (finite_faces_map_iff_of_injOn f hf.injOn).mpr hK
  rw [eulerChar_eq_sum_toFinset hKm, eulerChar_eq_sum_toFinset hK]
  exact (Finset.sum_bij (fun σ _ ↦ σ.image f)
    (fun σ hσ ↦ hKm.mem_toFinset.mpr (mem_map_iff.mpr ⟨σ, hK.mem_toFinset.mp hσ, rfl⟩))
    (fun _ _ _ _ h ↦ Finset.image_injective hf h)
    (fun τ hτ ↦ let ⟨σ, hσ, h⟩ := mem_map_iff.mp (hKm.mem_toFinset.mp hτ);
      ⟨σ, hK.mem_toFinset.mpr hσ, h⟩)
    (fun σ _ ↦ by rw [Finset.card_image_of_injective _ hf])).symm

private theorem finite_faces_join {α β : Type*} {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (K.join L).faces.Finite := by
  classical
  refine (((hK.insert ∅).prod (hL.insert ∅)).image
    (fun p : Finset α × Finset β ↦ p.1.disjSum p.2)).subset fun ω hω ↦ ?_
  obtain ⟨_, hl, hr⟩ := mem_join_iff.mp hω
  exact ⟨(ω.toLeft, ω.toRight), ⟨hl, hr⟩, Finset.toLeft_disjSum_toRight⟩

private theorem one_sub_eulerChar_eq_sum_insert {γ : Type*} [DecidableEq γ]
    {M : PreAbstractSimplicialComplex γ} (hM : M.faces.Finite) :
    1 - M.eulerChar = ∑ σ ∈ insert ∅ hM.toFinset, (-1 : ℤ) ^ σ.card := by
  have hne : (∅ : Finset γ) ∉ hM.toFinset := fun h ↦
    (M.isRelLowerSet_faces (hM.mem_toFinset.mp h)).1.ne_empty rfl
  rw [eulerChar_eq_sum_toFinset hM, Finset.sum_insert hne, Finset.card_empty, pow_zero]
  have hneg : ∑ σ ∈ hM.toFinset, (-1 : ℤ) ^ (σ.card + 1) =
      - ∑ σ ∈ hM.toFinset, (-1 : ℤ) ^ σ.card := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [pow_succ]; ring
  rw [hneg]; ring

private theorem one_sub_eulerChar_join {α β : Type*} {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (hK : K.faces.Finite) (hL : L.faces.Finite) :
    1 - (K.join L).eulerChar = (1 - K.eulerChar) * (1 - L.eulerChar) := by
  classical
  have hKL : (K.join L).faces.Finite := finite_faces_join hK hL
  rw [one_sub_eulerChar_eq_sum_insert (M := K.join L) hKL,
    one_sub_eulerChar_eq_sum_insert (M := K) hK,
    one_sub_eulerChar_eq_sum_insert (M := L) hL, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun ω _ ↦ (ω.toLeft, ω.toRight)) ?_ ?_ ?_ ?_
  · intro ω hω
    rcases Finset.mem_insert.mp hω with rfl | hωKL
    · exact Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    · obtain ⟨_, hl, hr⟩ := mem_join_iff.mp (hKL.mem_toFinset.mp hωKL)
      exact Finset.mem_product.mpr
        ⟨hl.elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
            (fun h ↦ Finset.mem_insert_of_mem (hK.mem_toFinset.mpr h)),
         hr.elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
            (fun h ↦ Finset.mem_insert_of_mem (hL.mem_toFinset.mpr h))⟩
  · intro ω₁ _ ω₂ _ heq
    obtain ⟨hl, hr⟩ := Prod.mk.inj heq
    rw [← Finset.toLeft_disjSum_toRight (u := ω₁), hl, hr, Finset.toLeft_disjSum_toRight]
  · rintro ⟨s, t⟩ hst
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    refine ⟨s.disjSum t, ?_, by simp⟩
    by_cases hst0 : s.disjSum t = ∅
    · exact hst0 ▸ Finset.mem_insert_self _ _
    · have hne : s.Nonempty ∨ t.Nonempty := by
        by_contra h; push Not at h; exact hst0 (Finset.disjSum_eq_empty.mpr h)
      exact Finset.mem_insert_of_mem (hKL.mem_toFinset.mpr (disjSum_mem_join_iff.mpr
        ⟨hne, (Finset.mem_insert.mp hs).imp id hK.mem_toFinset.mp,
          (Finset.mem_insert.mp ht).imp id hL.mem_toFinset.mp⟩))
  · intro ω _
    conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ω), Finset.card_disjSum, pow_add]

/-- The link of any face `σ ∈ K` (or `σ = ∅`) in an Eulerian sphere complex of rank `d` is an
Eulerian sphere complex of rank `d - σ.card`. -/
theorem IsEulerianSphere.link {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {σ : Finset ι}
    (hK : K.IsEulerianSphere d) (hσ : σ = ∅ ∨ σ ∈ K) :
    (PreAbstractSimplicialComplex.link K σ).IsEulerianSphere (d - σ.card) := by
  obtain ⟨hfin, hd, hchi, hlk⟩ := isEulerianSphere_iff.mp hK
  refine isEulerianSphere_iff.mpr ⟨hfin.subset link_le, fun τ hτ ↦ ?_,
    hσ.elim (fun h ↦ by simpa [h] using hchi) (hlk σ), fun τ hτ ↦ ?_⟩
  · obtain ⟨_, hdis, hτσ⟩ := mem_link_nonempty.mp hτ
    have hle := hd (τ ∪ σ) hτσ; rw [Finset.card_union_of_disjoint hdis] at hle; omega
  · obtain ⟨_, hdis, hτσ⟩ := mem_link_nonempty.mp hτ
    rw [link_link hdis.symm, Finset.union_comm σ τ, hlk (τ ∪ σ) hτσ,
      Finset.card_union_of_disjoint hdis, Nat.sub_sub, add_comm]

/-- An injective vertex relabeling preserves and reflects `IsEulerianSphere d`. -/
theorem isEulerianSphere_map_iff_of_injective {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {f : ι → κ} (hf : Function.Injective f) :
    (K.map f).IsEulerianSphere d ↔ K.IsEulerianSphere d := by
  rw [isEulerianSphere_iff, isEulerianSphere_iff]
  constructor
  · rintro ⟨hfinm, hdm, hchim, hlkm⟩
    have hfin : K.faces.Finite := (finite_faces_map_iff_of_injOn f hf.injOn).mp hfinm
    refine ⟨hfin, fun σ hσ ↦ ?_, by rwa [eulerChar_map_of_injective hf hfin] at hchim,
      fun σ hσ ↦ ?_⟩
    · have h := hdm (σ.image f) (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
      rwa [Finset.card_image_of_injective _ hf] at h
    · have h := hlkm (σ.image f) (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
      rwa [link_map_of_injective hf σ, eulerChar_map_of_injective hf (hfin.subset link_le),
        Finset.card_image_of_injective _ hf] at h
  · rintro ⟨hfin, hd, hchi, hlk⟩
    refine ⟨(finite_faces_map_iff_of_injOn f hf.injOn).mpr hfin, fun τ hτ ↦ ?_,
      by rwa [eulerChar_map_of_injective hf hfin], fun τ hτ ↦ ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
      rw [Finset.card_image_of_injective _ hf]; exact hd σ hσ
    · obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
      rw [link_map_of_injective hf σ, eulerChar_map_of_injective hf (hfin.subset link_le),
        Finset.card_image_of_injective _ hf]; exact hlk σ hσ

/-- The simplicial join of Eulerian sphere complexes of ranks `d₁` and `d₂` is an Eulerian sphere
complex of rank `d₁ + d₂`. -/
theorem IsEulerianSphere.join {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.IsEulerianSphere d₁) (hL : L.IsEulerianSphere d₂) :
    (K.join L).IsEulerianSphere (d₁ + d₂) := by
  obtain ⟨hKfin, hKd, hKchi, hKlk⟩ := isEulerianSphere_iff.mp hK
  obtain ⟨hLfin, hLd, hLchi, hLlk⟩ := isEulerianSphere_iff.mp hL
  refine isEulerianSphere_iff.mpr ⟨finite_faces_join hKfin hLfin, fun ω hω ↦ ?_,
    by rw [one_sub_eulerChar_join hKfin hLfin, hKchi, hLchi, pow_add], fun ω hω ↦ ?_⟩
  · obtain ⟨_, hl, hr⟩ := mem_join_iff.mp hω
    have hcl : ω.toLeft.card ≤ d₁ := hl.elim (fun h ↦ by simp [h]) (hKd _)
    have hcr : ω.toRight.card ≤ d₂ := hr.elim (fun h ↦ by simp [h]) (hLd _)
    have hc : ω.card = ω.toLeft.card + ω.toRight.card := by
      conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ω), Finset.card_disjSum]
    omega
  · obtain ⟨_, hl, hr⟩ := mem_join_iff.mp hω
    have hcl : ω.toLeft.card ≤ d₁ := hl.elim (fun h ↦ by simp [h]) (hKd _)
    have hcr : ω.toRight.card ≤ d₂ := hr.elim (fun h ↦ by simp [h]) (hLd _)
    have hlk_eq : PreAbstractSimplicialComplex.link (K.join L) ω =
        (PreAbstractSimplicialComplex.link K ω.toLeft).join
          (PreAbstractSimplicialComplex.link L ω.toRight) := by
      conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ω)]
      exact link_join hl hr
    have h1 : 1 - (PreAbstractSimplicialComplex.link K ω.toLeft).eulerChar =
        (-1 : ℤ) ^ (d₁ - ω.toLeft.card) := hl.elim (fun h ↦ by simp [h, hKchi]) (hKlk _)
    have h2 : 1 - (PreAbstractSimplicialComplex.link L ω.toRight).eulerChar =
        (-1 : ℤ) ^ (d₂ - ω.toRight.card) := hr.elim (fun h ↦ by simp [h, hLchi]) (hLlk _)
    have hc : ω.card = ω.toLeft.card + ω.toRight.card := by
      conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ω), Finset.card_disjSum]
    rw [hlk_eq, one_sub_eulerChar_join (hKfin.subset link_le) (hLfin.subset link_le), h1, h2,
      ← pow_add, show (d₁ - ω.toLeft.card) + (d₂ - ω.toRight.card) = d₁ + d₂ - ω.card by omega]

end EulerianSphereClosure

end PreAbstractSimplicialComplex

/-! ### 2. Combinatorial polytopes, simplicity, and flagness -/

/-- A combinatorial polytope nerve on facet index type `F`, carrying its combinatorial dimension
`dim : ℕ` and finite facet-intersection nerve `nerve : Finset (Finset F)`. -/
@[ext]
structure CombPolytope (F : Type*) where
  /-- Combinatorial dimension of the polytope. -/
  dim : ℕ
  /-- Finite collection of intersecting facet subsets (including `∅` for simple polytopes). -/
  nerve : Finset (Finset F)

namespace CombPolytope

section Core

variable {F : Type*}

/-- `CombPolytope F` is nontrivial on every facet type `F` (`dim = 0` vs `dim = 1`). -/
instance instNontrivial : Nontrivial (CombPolytope F) :=
  ⟨⟨0, ∅⟩, ⟨1, ∅⟩, fun h ↦ Nat.zero_ne_one (congrArg CombPolytope.dim h)⟩

/-- `P.nerve` is downward closed under inclusion of finite facet subsets. -/
def IsDownwardClosed (P : CombPolytope F) : Prop :=
  ∀ ⦃σ τ : Finset F⦄, σ ∈ P.nerve → τ ⊆ σ → τ ∈ P.nerve

/-- Definitional unfolding of `CombPolytope.IsDownwardClosed`. -/
theorem isDownwardClosed_def (P : CombPolytope F) :
    P.IsDownwardClosed = ∀ ⦃σ τ : Finset F⦄, σ ∈ P.nerve → τ ⊆ σ → τ ∈ P.nerve := by rfl

/-- Equivalence unfolding `CombPolytope.IsDownwardClosed`. -/
@[grind =]
theorem isDownwardClosed_iff {P : CombPolytope F} :
    P.IsDownwardClosed ↔ ∀ ⦃σ τ : Finset F⦄, σ ∈ P.nerve → τ ⊆ σ → τ ∈ P.nerve := Iff.rfl

/-- Underlying simplicial precomplex of nonempty faces of a downward-closed `CombPolytope`. -/
def toPreAbstractSimplicialComplex (P : CombPolytope F) (hP : P.IsDownwardClosed) :
    PreAbstractSimplicialComplex F where
  faces := {σ : Finset F | σ.Nonempty ∧ σ ∈ P.nerve}
  isRelLowerSet_faces := by
    rintro σ ⟨hσne, hσP⟩
    exact ⟨hσne, fun {τ} hτσ hτne ↦ ⟨hτne, hP hσP hτσ⟩⟩

/-- Membership in `P.toPreAbstractSimplicialComplex hP`. -/
@[simp, grind =]
theorem mem_toPreAbstractSimplicialComplex_iff {P : CombPolytope F} (hP : P.IsDownwardClosed)
    {σ : Finset F} :
    σ ∈ P.toPreAbstractSimplicialComplex hP ↔ σ.Nonempty ∧ σ ∈ P.nerve := Iff.rfl

/-- `P.toPreAbstractSimplicialComplex hP` always has finitely many faces. -/
theorem finite_faces_toPreAbstractSimplicialComplex {P : CombPolytope F}
    (hP : P.IsDownwardClosed) : (P.toPreAbstractSimplicialComplex hP).faces.Finite :=
  P.nerve.finite_toSet.subset fun _ h ↦ h.2

/-- `P : CombPolytope F` is a combinatorial simple `P.dim`-polytope if `∅ ∈ P.nerve`, `P.nerve` is
downward closed, every singleton facet lies in `P.nerve`, every face extends to a face of size
`P.dim`, and the underlying simplicial complex is an Eulerian sphere complex of rank `P.dim`. -/
structure IsSimpleCombPolytope [DecidableEq F] (P : CombPolytope F) : Prop where
  /-- The empty facet set belongs to `P.nerve`. -/
  empty_mem : ∅ ∈ P.nerve
  /-- `P.nerve` is downward closed. -/
  downwardClosed : P.IsDownwardClosed
  /-- Every facet singleton belongs to `P.nerve`. -/
  singleton_mem : ∀ f : F, ({f} : Finset F) ∈ P.nerve
  /-- Every face extends to a vertex face of cardinality `P.dim`. -/
  pure : ∀ ⦃σ : Finset F⦄, σ ∈ P.nerve → ∃ τ ∈ P.nerve, σ ⊆ τ ∧ τ.card = P.dim
  /-- The underlying simplicial precomplex is an Eulerian sphere complex of rank `P.dim`. -/
  eulerianSphere : (P.toPreAbstractSimplicialComplex downwardClosed).IsEulerianSphere P.dim

/-- Definitional characterization of `CombPolytope.IsSimpleCombPolytope`. -/
theorem isSimpleCombPolytope_def [DecidableEq F] (P : CombPolytope F) :
    P.IsSimpleCombPolytope ↔
      ∅ ∈ P.nerve ∧
      ∃ hP : P.IsDownwardClosed,
        (∀ f : F, ({f} : Finset F) ∈ P.nerve) ∧
        (∀ ⦃σ : Finset F⦄, σ ∈ P.nerve → ∃ τ ∈ P.nerve, σ ⊆ τ ∧ τ.card = P.dim) ∧
        (P.toPreAbstractSimplicialComplex hP).IsEulerianSphere P.dim :=
  ⟨fun h ↦ ⟨h.empty_mem, h.downwardClosed, h.singleton_mem, h.pure, h.eulerianSphere⟩,
   fun ⟨h0, hP, h1, hp, he⟩ ↦ ⟨h0, hP, h1, hp, he⟩⟩

/-- Equivalence unfolding `CombPolytope.IsSimpleCombPolytope`. -/
@[simp, grind =]
theorem isSimpleCombPolytope_iff [DecidableEq F] {P : CombPolytope F} :
    P.IsSimpleCombPolytope ↔
      ∅ ∈ P.nerve ∧
      ∃ hP : P.IsDownwardClosed,
        (∀ f : F, ({f} : Finset F) ∈ P.nerve) ∧
        (∀ ⦃σ : Finset F⦄, σ ∈ P.nerve → ∃ τ ∈ P.nerve, σ ⊆ τ ∧ τ.card = P.dim) ∧
        (P.toPreAbstractSimplicialComplex hP).IsEulerianSphere P.dim :=
  isSimpleCombPolytope_def P

namespace IsSimpleCombPolytope

variable [DecidableEq F] {P : CombPolytope F}

/-- The nerve of a simple combinatorial polytope is downward closed. -/
theorem isDownwardClosed (h : P.IsSimpleCombPolytope) : P.IsDownwardClosed := h.downwardClosed

/-- Every face in the nerve of a simple combinatorial polytope has cardinality at most `P.dim`. -/
theorem card_le_dim (h : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) :
    σ.card ≤ P.dim := by
  obtain ⟨τ, -, hστ, hτ⟩ := h.pure hσ
  exact hτ ▸ Finset.card_le_card hστ

/-- The facet type of a simple combinatorial polytope is finite. -/
theorem finite (h : P.IsSimpleCombPolytope) : Finite F :=
  Finite.of_injective
    (fun f : F ↦ (⟨{f}, Finset.mem_coe.mpr (h.singleton_mem f)⟩ : (P.nerve : Set (Finset F))))
    fun _ _ heq ↦ Finset.singleton_injective (congrArg Subtype.val heq)

/-- For `1 ≤ P.dim`, the simplicial precomplex of `P` is pure of dimension `P.dim - 1`. -/
theorem isPure (h : P.IsSimpleCombPolytope) (hd : 1 ≤ P.dim) :
    (P.toPreAbstractSimplicialComplex h.isDownwardClosed).IsPure (P.dim - 1) := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨hσne, hσP⟩ := (mem_toPreAbstractSimplicialComplex_iff h.isDownwardClosed).mp hσ
  obtain ⟨τ, hτP, hστ, hτcard⟩ := h.pure hσP
  exact ⟨τ, (mem_toPreAbstractSimplicialComplex_iff h.isDownwardClosed).mpr
    ⟨hσne.mono hστ, hτP⟩, hστ, by omega⟩

end IsSimpleCombPolytope

/-- `P : CombPolytope F` is a flag polytope if every nonempty finite facet subset whose pairs all
belong to `P.nerve` belongs to `P.nerve`. -/
def IsFlagPolytope [DecidableEq F] (P : CombPolytope F) : Prop :=
  ∀ ⦃σ : Finset F⦄, σ.Nonempty → (∀ ⦃f g : F⦄, f ∈ σ → g ∈ σ → ({f, g} : Finset F) ∈ P.nerve) →
    σ ∈ P.nerve

/-- Definitional unfolding of `CombPolytope.IsFlagPolytope`. -/
theorem isFlagPolytope_def [DecidableEq F] (P : CombPolytope F) :
    P.IsFlagPolytope =
      ∀ ⦃σ : Finset F⦄, σ.Nonempty →
        (∀ ⦃f g : F⦄, f ∈ σ → g ∈ σ → ({f, g} : Finset F) ∈ P.nerve) → σ ∈ P.nerve := by rfl

/-- Equivalence unfolding `CombPolytope.IsFlagPolytope`. -/
@[simp, grind =]
theorem isFlagPolytope_iff [DecidableEq F] {P : CombPolytope F} :
    P.IsFlagPolytope ↔
      ∀ ⦃σ : Finset F⦄, σ.Nonempty →
        (∀ ⦃f g : F⦄, f ∈ σ → g ∈ σ → ({f, g} : Finset F) ∈ P.nerve) → σ ∈ P.nerve := Iff.rfl

/-- Applying flagness to a nonempty pairwise-intersecting facet subset. -/
theorem IsFlagPolytope.mem_of_pairwise [DecidableEq F] {P : CombPolytope F} (h : P.IsFlagPolytope)
    {σ : Finset F} (hσ : σ.Nonempty)
    (hpairs : ∀ ⦃f g : F⦄, f ∈ σ → g ∈ σ → ({f, g} : Finset F) ∈ P.nerve) : σ ∈ P.nerve :=
  h hσ hpairs

/-- For any downward-closed `CombPolytope`, `IsFlagPolytope` coincides with
`PreAbstractSimplicialComplex.IsFlag` on its underlying simplicial precomplex. -/
theorem isFlagPolytope_iff_isFlag [DecidableEq F] {P : CombPolytope F} (hP : P.IsDownwardClosed) :
    P.IsFlagPolytope ↔ (P.toPreAbstractSimplicialComplex hP).IsFlag := by
  rw [isFlagPolytope_iff, PreAbstractSimplicialComplex.isFlag_iff]
  constructor
  · intro hflag σ hσne hsub
    refine (mem_toPreAbstractSimplicialComplex_iff hP).mpr ⟨hσne, hflag hσne fun f g hf hg ↦ ?_⟩
    exact ((mem_toPreAbstractSimplicialComplex_iff hP).mp
      (hsub (Finset.insert_nonempty f {g})
        (Finset.insert_subset_iff.mpr ⟨hf, Finset.singleton_subset_iff.mpr hg⟩)
        Finset.card_le_two)).2
  · intro hflag σ hσne hpairs
    refine ((mem_toPreAbstractSimplicialComplex_iff hP).mp (hflag hσne fun τ hτne hτσ hτle ↦ ?_)).2
    refine (mem_toPreAbstractSimplicialComplex_iff hP).mpr ⟨hτne, ?_⟩
    have hpos : 0 < τ.card := Finset.card_pos.mpr hτne
    rcases (by omega : τ.card = 1 ∨ τ.card = 2) with h1 | h2
    · obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp h1
      simpa using hpairs (hτσ (Finset.mem_singleton_self f)) (hτσ (Finset.mem_singleton_self f))
    · obtain ⟨f, g, _, rfl⟩ := Finset.card_eq_two.mp h2
      exact hpairs (hτσ (Finset.mem_insert_self f {g}))
        (hτσ (Finset.mem_insert_of_mem (Finset.mem_singleton_self g)))

end Core

/-! ### 3. Combinatorial equivalence -/

section Equivalence

variable {F G H : Type*}

/-- Relabel the facets of `P : CombPolytope F` along a bijection `e : F ≃ G`. -/
def mapEquiv (P : CombPolytope F) (e : F ≃ G) : CombPolytope G where
  dim := P.dim
  nerve := P.nerve.map (Finset.mapEmbedding e.toEmbedding).toEmbedding

/-- Relabeling preserves dimension. -/
@[simp, grind =]
theorem dim_mapEquiv (P : CombPolytope F) (e : F ≃ G) : (P.mapEquiv e).dim = P.dim := by rfl

/-- Membership in `(P.mapEquiv e).nerve` via preimage under `e.symm`. -/
@[simp, grind =]
theorem mem_nerve_mapEquiv_iff {P : CombPolytope F} {e : F ≃ G} {τ : Finset G} :
    τ ∈ (P.mapEquiv e).nerve ↔ τ.map e.symm.toEmbedding ∈ P.nerve := by
  simp only [mapEquiv, Finset.mem_map]
  exact ⟨by rintro ⟨σ, hσ, rfl⟩; simpa [Finset.map_map] using hσ,
    fun h ↦ ⟨τ.map e.symm.toEmbedding, h, by simp [Finset.map_map]⟩⟩

/-- Membership of an `e`-mapped face in `(P.mapEquiv e).nerve`. -/
@[grind =]
theorem map_mem_nerve_mapEquiv_iff {P : CombPolytope F} {e : F ≃ G} {σ : Finset F} :
    σ.map e.toEmbedding ∈ (P.mapEquiv e).nerve ↔ σ ∈ P.nerve := by
  simp [Finset.map_map]

/-- Relabeling by `Equiv.refl` is the identity. -/
@[simp, grind =]
theorem mapEquiv_refl (P : CombPolytope F) : P.mapEquiv (Equiv.refl F) = P := by
  ext σ <;> simp

/-- Relabeling is functorial under equivalence composition. -/
@[simp, grind =]
theorem mapEquiv_trans (P : CombPolytope F) (e₁ : F ≃ G) (e₂ : G ≃ H) :
    (P.mapEquiv e₁).mapEquiv e₂ = P.mapEquiv (e₁.trans e₂) := by
  ext σ; · rfl
  · simp [Finset.map_map]

/-- Relabeling by `e` and then `e.symm` recovers `P`. -/
@[grind =]
theorem mapEquiv_symm_mapEquiv (P : CombPolytope F) (e : F ≃ G) :
    (P.mapEquiv e).mapEquiv e.symm = P := by
  rw [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_refl]

/-- Relabeling by `e.symm` and then `e` recovers `Q`. -/
@[grind =]
theorem mapEquiv_mapEquiv_symm (Q : CombPolytope G) (e : F ≃ G) :
    (Q.mapEquiv e.symm).mapEquiv e = Q := by
  rw [mapEquiv_trans, Equiv.symm_trans_self, mapEquiv_refl]

/-- Relabeling preserves downward closure. -/
theorem IsDownwardClosed.mapEquiv {P : CombPolytope F} (hP : P.IsDownwardClosed) (e : F ≃ G) :
    (P.mapEquiv e).IsDownwardClosed := fun _ _ hσ hτσ ↦
  mem_nerve_mapEquiv_iff.mpr
    (hP (mem_nerve_mapEquiv_iff.mp hσ) (Finset.map_subset_map.mpr hτσ))

/-- Underlying simplicial precomplex of `P.mapEquiv e` equals mapping along `e`. -/
theorem toPreAbstractSimplicialComplex_mapEquiv [DecidableEq G] {P : CombPolytope F}
    (hP : P.IsDownwardClosed) (e : F ≃ G) :
    (P.mapEquiv e).toPreAbstractSimplicialComplex (hP.mapEquiv e) =
      (P.toPreAbstractSimplicialComplex hP).map e := by
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_toPreAbstractSimplicialComplex_iff, mem_nerve_mapEquiv_iff,
    PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨hτne, hτP⟩
    refine ⟨τ.map e.symm.toEmbedding,
      (mem_toPreAbstractSimplicialComplex_iff hP).mpr ⟨hτne.map, hτP⟩, ?_⟩
    ext x; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb,
      fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hσne, hσP⟩ := (mem_toPreAbstractSimplicialComplex_iff hP).mp hσ
    exact ⟨hσne.image e, by convert hσP using 1; ext x; simp⟩

/-- A combinatorial equivalence between combinatorial polytopes `P` and `Q`: a bijection between
facet types preserving dimension and facet nerves. -/
@[ext]
structure CombEquiv (P : CombPolytope F) (Q : CombPolytope G) where
  /-- Bijection between facet index types. -/
  facetEquiv : F ≃ G
  /-- Equality of combinatorial dimensions. -/
  dim_eq : P.dim = Q.dim
  /-- Transport of the facet nerve along `facetEquiv`. -/
  map_nerve : P.mapEquiv facetEquiv = Q

namespace CombEquiv

instance {P : CombPolytope F} {Q : CombPolytope G} : EquivLike (CombEquiv P Q) F G where
  coe e := e.facetEquiv
  inv e := e.facetEquiv.symm
  left_inv e := e.facetEquiv.left_inv
  right_inv e := e.facetEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂
    have he : _ = _ := Equiv.coe_fn_injective h
    subst he; rfl

/-- Reflexive combinatorial equivalence. -/
def refl (P : CombPolytope F) : CombEquiv P P where
  facetEquiv := Equiv.refl F
  dim_eq := rfl
  map_nerve := mapEquiv_refl P

/-- Inverse combinatorial equivalence. -/
def symm {P : CombPolytope F} {Q : CombPolytope G} (e : CombEquiv P Q) : CombEquiv Q P where
  facetEquiv := e.facetEquiv.symm
  dim_eq := e.dim_eq.symm
  map_nerve := by
    calc Q.mapEquiv e.facetEquiv.symm
        = (P.mapEquiv e.facetEquiv).mapEquiv e.facetEquiv.symm := by rw [e.map_nerve]
      _ = P := mapEquiv_symm_mapEquiv P e.facetEquiv

/-- Composition of combinatorial equivalences. -/
def trans {P : CombPolytope F} {Q : CombPolytope G} {R : CombPolytope H}
    (e₁ : CombEquiv P Q) (e₂ : CombEquiv Q R) : CombEquiv P R where
  facetEquiv := e₁.facetEquiv.trans e₂.facetEquiv
  dim_eq := e₁.dim_eq.trans e₂.dim_eq
  map_nerve := by rw [← mapEquiv_trans, e₁.map_nerve, e₂.map_nerve]

@[simp, grind =]
theorem coe_facetEquiv {P : CombPolytope F} {Q : CombPolytope G} (e : CombEquiv P Q) :
    ⇑e.facetEquiv = ⇑e := rfl

@[simp, grind =]
theorem refl_apply (P : CombPolytope F) (f : F) : refl P f = f := by rfl

@[grind =]
theorem symm_apply {P : CombPolytope F} {Q : CombPolytope G} (e : CombEquiv P Q) (g : G) :
    e.symm g = e.facetEquiv.symm g := by rfl

@[simp, grind =]
theorem trans_apply {P : CombPolytope F} {Q : CombPolytope G} {R : CombPolytope H}
    (e₁ : CombEquiv P Q) (e₂ : CombEquiv Q R) (f : F) :
    e₁.trans e₂ f = e₂ (e₁ f) := by rfl

@[simp, grind =]
theorem symm_apply_apply {P : CombPolytope F} {Q : CombPolytope G} (e : CombEquiv P Q) (f : F) :
    e.symm (e f) = f := e.facetEquiv.symm_apply_apply f

@[simp, grind =]
theorem apply_symm_apply {P : CombPolytope F} {Q : CombPolytope G} (e : CombEquiv P Q) (g : G) :
    e (e.symm g) = g := e.facetEquiv.apply_symm_apply g

/-- Mapping a face along a combinatorial equivalence preserves and reflects nerve membership. -/
@[simp, grind =]
theorem map_mem_nerve_iff {P : CombPolytope F} {Q : CombPolytope G} (e : CombEquiv P Q)
    {σ : Finset F} :
    σ.map e.facetEquiv.toEmbedding ∈ Q.nerve ↔ σ ∈ P.nerve := by
  have hnerve : Q.nerve = (P.mapEquiv e.facetEquiv).nerve :=
    congrArg CombPolytope.nerve e.map_nerve.symm
  rw [hnerve, map_mem_nerve_mapEquiv_iff]

/-- Combinatorial equivalence preserves and reflects downward closure. -/
theorem isDownwardClosed_iff {P : CombPolytope F} {Q : CombPolytope G} (e : CombEquiv P Q) :
    P.IsDownwardClosed ↔ Q.IsDownwardClosed :=
  ⟨fun hP ↦ e.map_nerve ▸ hP.mapEquiv e.facetEquiv,
    fun hQ ↦ e.symm.map_nerve ▸ hQ.mapEquiv e.symm.facetEquiv⟩

private theorem isSimpleCombPolytope_of_equiv [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G} (e : CombEquiv P Q)
    (hP : P.IsSimpleCombPolytope) : Q.IsSimpleCombPolytope := by
  have hQdown : Q.IsDownwardClosed := e.isDownwardClosed_iff.mp hP.isDownwardClosed
  have hnerve : Q.nerve = (P.mapEquiv e.facetEquiv).nerve :=
    congrArg CombPolytope.nerve e.map_nerve.symm
  refine ⟨by simpa using e.map_mem_nerve_iff.mpr hP.empty_mem, hQdown,
    fun g ↦ by simpa using e.map_mem_nerve_iff.mpr (hP.singleton_mem (e.facetEquiv.symm g)),
    fun τ hτ ↦ ?_, ?_⟩
  · have hpre : τ.map e.facetEquiv.symm.toEmbedding ∈ P.nerve := by
      rwa [hnerve, mem_nerve_mapEquiv_iff] at hτ
    obtain ⟨σ, hσP, hsub, hcard⟩ := hP.pure hpre
    refine ⟨σ.map e.facetEquiv.toEmbedding, e.map_mem_nerve_iff.mpr hσP, fun g hg ↦
      Finset.mem_map.mpr ⟨e.facetEquiv.symm g, hsub (Finset.mem_map.mpr ⟨g, hg, rfl⟩),
        e.facetEquiv.apply_symm_apply g⟩, by rw [Finset.card_map, hcard, e.dim_eq]⟩
  · have hKeq : Q.toPreAbstractSimplicialComplex hQdown =
        (P.toPreAbstractSimplicialComplex hP.isDownwardClosed).map e.facetEquiv := by
      have h1 : Q.toPreAbstractSimplicialComplex hQdown =
          (P.mapEquiv e.facetEquiv).toPreAbstractSimplicialComplex
            (hP.isDownwardClosed.mapEquiv e.facetEquiv) :=
        SetLike.ext fun _ ↦ by simp only [mem_toPreAbstractSimplicialComplex_iff, hnerve]
      exact h1.trans (toPreAbstractSimplicialComplex_mapEquiv hP.isDownwardClosed e.facetEquiv)
    rw [hKeq, ← e.dim_eq]
    exact (PreAbstractSimplicialComplex.isEulerianSphere_map_iff_of_injective
      e.facetEquiv.injective).mpr hP.eulerianSphere

/-- Combinatorial equivalence preserves and reflects simplicity. -/
theorem isSimpleCombPolytope_iff [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G} (e : CombEquiv P Q) :
    P.IsSimpleCombPolytope ↔ Q.IsSimpleCombPolytope :=
  ⟨e.isSimpleCombPolytope_of_equiv, e.symm.isSimpleCombPolytope_of_equiv⟩

private theorem isFlagPolytope_of_equiv [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G} (e : CombEquiv P Q)
    (hP : P.IsFlagPolytope) : Q.IsFlagPolytope := by
  intro τ hτne hpairs
  have hpre : τ.map e.facetEquiv.symm.toEmbedding ∈ P.nerve := by
    refine hP hτne.map fun f₁ f₂ hf₁ hf₂ ↦ ?_
    have hpair : ({f₁, f₂} : Finset F).map e.facetEquiv.toEmbedding =
        ({e.facetEquiv f₁, e.facetEquiv f₂} : Finset G) := by ext x; simp
    exact e.map_mem_nerve_iff.mp (hpair ▸ hpairs (by simpa using hf₁) (by simpa using hf₂))
  have h := e.map_mem_nerve_iff.mpr hpre
  rwa [show (τ.map e.facetEquiv.symm.toEmbedding).map e.facetEquiv.toEmbedding = τ by ext x; simp]
    at h

/-- Combinatorial equivalence preserves and reflects flagness. -/
theorem isFlagPolytope_iff [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G} (e : CombEquiv P Q) :
    P.IsFlagPolytope ↔ Q.IsFlagPolytope :=
  ⟨e.isFlagPolytope_of_equiv, e.symm.isFlagPolytope_of_equiv⟩

end CombEquiv

/-- Propositional combinatorial equivalence between `P` and `Q`. -/
def IsCombEquiv (P : CombPolytope F) (Q : CombPolytope G) : Prop :=
  Nonempty (CombEquiv P Q)

/-- Definitional unfolding of `CombPolytope.IsCombEquiv`. -/
theorem isCombEquiv_def (P : CombPolytope F) (Q : CombPolytope G) :
    IsCombEquiv P Q = Nonempty (CombEquiv P Q) := by rfl

/-- Equivalence unfolding `CombPolytope.IsCombEquiv`. -/
@[simp, grind =]
theorem isCombEquiv_iff {P : CombPolytope F} {Q : CombPolytope G} :
    IsCombEquiv P Q ↔ Nonempty (CombEquiv P Q) := Iff.rfl

namespace IsCombEquiv

/-- Reflexivity of `IsCombEquiv`. -/
theorem refl (P : CombPolytope F) : IsCombEquiv P P := ⟨CombEquiv.refl P⟩

/-- Symmetry of `IsCombEquiv`. -/
theorem symm {P : CombPolytope F} {Q : CombPolytope G} (h : IsCombEquiv P Q) :
    IsCombEquiv Q P := h.map CombEquiv.symm

/-- Transitivity of `IsCombEquiv`. -/
theorem trans {P : CombPolytope F} {Q : CombPolytope G} {R : CombPolytope H}
    (h₁ : IsCombEquiv P Q) (h₂ : IsCombEquiv Q R) : IsCombEquiv P R :=
  ⟨h₁.some.trans h₂.some⟩

/-- Relabeling along a facet bijection yields a combinatorially equivalent polytope. -/
theorem of_mapEquiv (P : CombPolytope F) (e : F ≃ G) : IsCombEquiv P (P.mapEquiv e) :=
  ⟨⟨e, rfl, rfl⟩⟩

/-- Combinatorially equivalent polytopes have equal dimensions. -/
theorem dim_eq {P : CombPolytope F} {Q : CombPolytope G} (h : IsCombEquiv P Q) :
    P.dim = Q.dim := h.some.dim_eq

/-- `IsCombEquiv` transfers downward closure. -/
theorem isDownwardClosed {P : CombPolytope F} {Q : CombPolytope G} (h : IsCombEquiv P Q)
    (hP : P.IsDownwardClosed) : Q.IsDownwardClosed :=
  h.some.isDownwardClosed_iff.mp hP

/-- `IsCombEquiv` transfers simplicity. -/
theorem isSimpleCombPolytope [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G} (h : IsCombEquiv P Q)
    (hP : P.IsSimpleCombPolytope) : Q.IsSimpleCombPolytope :=
  h.some.isSimpleCombPolytope_iff.mp hP

/-- `IsCombEquiv` transfers flagness. -/
theorem isFlagPolytope [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G} (h : IsCombEquiv P Q)
    (hP : P.IsFlagPolytope) : Q.IsFlagPolytope :=
  h.some.isFlagPolytope_iff.mp hP

end IsCombEquiv

end Equivalence

/-! ### 4. Face links and Cartesian products via simplicial joins -/

section FacesAndProducts

variable {F G : Type*}

/-- Facets of the face `G_σ` of `P`: facets `f ∉ σ` with `insert f σ ∈ P.nerve`. -/
abbrev FaceFacet [DecidableEq F] (P : CombPolytope F) (σ : Finset F) : Type _ :=
  {f : F // f ∉ σ ∧ insert f σ ∈ P.nerve}

private def liftFaceFacetFinset [DecidableEq F] (P : CombPolytope F) (σ τ : Finset F)
    (hτ : ∀ x ∈ τ, x ∉ σ ∧ insert x σ ∈ P.nerve) : Finset (FaceFacet P σ) :=
  τ.attach.map
    ({ toFun := fun x : {x // x ∈ τ} ↦ (⟨x.val, hτ x.val x.property⟩ : FaceFacet P σ),
       inj' := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : FaceFacet P σ → F) h) } :
      {x // x ∈ τ} ↪ FaceFacet P σ)

private theorem liftFaceFacetFinset_map_subtype [DecidableEq F] (P : CombPolytope F)
    (σ τ : Finset F) (hτ : ∀ x ∈ τ, x ∉ σ ∧ insert x σ ∈ P.nerve) :
    (liftFaceFacetFinset P σ τ hτ).map (Function.Embedding.subtype _) = τ := by
  ext x
  simp only [liftFaceFacetFinset, Finset.mem_map, Finset.mem_attach, true_and,
    Function.Embedding.coe_subtype]
  exact ⟨by rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩; exact ha,
    fun hx ↦ ⟨⟨x, hτ x hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩

private theorem liftFaceFacetFinset_image_val [DecidableEq F] (P : CombPolytope F)
    (σ τ : Finset F) (hτ : ∀ x ∈ τ, x ∉ σ ∧ insert x σ ∈ P.nerve) :
    (liftFaceFacetFinset P σ τ hτ).image Subtype.val = τ := by
  have h : (liftFaceFacetFinset P σ τ hτ).image Subtype.val =
      (liftFaceFacetFinset P σ τ hτ).map (Function.Embedding.subtype _) := by ext x; simp
  rw [h, liftFaceFacetFinset_map_subtype]

/-- The combinatorial face (link) `G_σ` of `P` at `σ : Finset F`, with dimension `P.dim - σ.card`
and nerve consisting of subsets `α` of `FaceFacet P σ` whose union with `σ` lies in `P.nerve`. -/
def face [DecidableEq F] (P : CombPolytope F) (σ : Finset F) : CombPolytope (FaceFacet P σ) where
  dim := P.dim - σ.card
  nerve :=
    (P.nerve.filter fun ρ ↦ σ ⊆ ρ).image fun ρ ↦
      (ρ \ σ).filterMap
        (fun x ↦ if hx : x ∉ σ ∧ insert x σ ∈ P.nerve then some ⟨x, hx⟩ else none)
        (fun a b c ha hb ↦ by
          split_ifs at ha hb with h₁ h₂
          · exact congrArg Subtype.val
              ((Option.some.inj (Option.mem_def.mp ha)).trans
                (Option.some.inj (Option.mem_def.mp hb)).symm)
          · simp at hb
          · simp at ha
          · simp at ha)

/-- Dimension of a combinatorial face `P.face σ`. -/
@[simp, grind =]
theorem dim_face [DecidableEq F] (P : CombPolytope F) (σ : Finset F) :
    (P.face σ).dim = P.dim - σ.card := by rfl

/-- Membership in `(P.face σ).nerve` for a downward-closed polytope `P`. -/
@[simp, grind =]
theorem mem_nerve_face_iff [DecidableEq F] {P : CombPolytope F} (hP : P.IsDownwardClosed)
    {σ : Finset F} {α : Finset (FaceFacet P σ)} :
    α ∈ (P.face σ).nerve ↔ α.map (Function.Embedding.subtype _) ∪ σ ∈ P.nerve := by
  simp only [face, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨ρ, ⟨hρP, hσρ⟩, rfl⟩
    refine hP hρP (Finset.union_subset (fun x hx ↦ ?_) hσρ)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [Finset.mem_filterMap] at hy
    obtain ⟨z, hz, hopt⟩ := hy
    split_ifs at hopt with h
    · exact (Option.some.inj hopt).symm ▸ (Finset.mem_sdiff.mp hz).1
  · intro hmem
    refine ⟨α.map (Function.Embedding.subtype _) ∪ σ, ⟨hmem, Finset.subset_union_right⟩, ?_⟩
    have hdis : Disjoint (α.map (Function.Embedding.subtype _)) σ := by
      refine Finset.disjoint_left.mpr fun x hx hxσ ↦ ?_
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.property.1 hxσ
    ext y
    simp only [Finset.mem_filterMap, Finset.union_sdiff_cancel_right hdis, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩, hopt⟩
      split_ifs at hopt with h
      · exact (Subtype.ext (congrArg Subtype.val (Option.some.inj hopt)).symm) ▸ hw
    · intro hy; exact ⟨y.val, ⟨y, hy, rfl⟩, by rw [dite_eq_left y.property]⟩

/-- Taking a face preserves downward closure. -/
theorem IsDownwardClosed.face [DecidableEq F] {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (σ : Finset F) : (P.face σ).IsDownwardClosed := fun _ _ hα hβα ↦ by
  rw [mem_nerve_face_iff hP] at hα ⊢
  exact hP hα (Finset.union_subset_union_left (Finset.map_subset_map.mpr hβα))

/-- Mapping the simplicial precomplex of `P.face σ` along `Subtype.val : FaceFacet P σ → F`
recovers the simplicial link of `σ` in `P.toPreAbstractSimplicialComplex hP`. -/
theorem toPreAbstractSimplicialComplex_face_map [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsDownwardClosed) (σ : Finset F) :
    ((P.face σ).toPreAbstractSimplicialComplex (hP.face σ)).map
        (Subtype.val : FaceFacet P σ → F) =
      PreAbstractSimplicialComplex.link (P.toPreAbstractSimplicialComplex hP) σ := by
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff, PreAbstractSimplicialComplex.mem_link_nonempty]
  constructor
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨hαne, hαmem⟩ := (mem_toPreAbstractSimplicialComplex_iff (hP.face σ)).mp hα
    rw [mem_nerve_face_iff hP] at hαmem
    have himg : α.image Subtype.val = α.map (Function.Embedding.subtype _) := by ext x; simp
    refine ⟨hαne.image _, Finset.disjoint_left.mpr fun _ hx hxσ ↦
      let ⟨y, _, hy⟩ := Finset.mem_image.mp hx; y.property.1 (hy ▸ hxσ),
      (mem_toPreAbstractSimplicialComplex_iff hP).mpr
        ⟨(hαne.image _).mono Finset.subset_union_left, by rwa [himg]⟩⟩
  · rintro ⟨hτne, hdis, hτσ⟩
    obtain ⟨_, hτσP⟩ := (mem_toPreAbstractSimplicialComplex_iff hP).mp hτσ
    have hmem_ff : ∀ x ∈ τ, x ∉ σ ∧ insert x σ ∈ P.nerve := fun x hx ↦
      ⟨Finset.disjoint_left.mp hdis hx,
        hP hτσP (Finset.insert_subset (Finset.mem_union_left σ hx) Finset.subset_union_right)⟩
    exact ⟨liftFaceFacetFinset P σ τ hmem_ff,
      (mem_toPreAbstractSimplicialComplex_iff (hP.face σ)).mpr ⟨by
          dsimp only [liftFaceFacetFinset]; exact hτne.attach.map,
        by rwa [mem_nerve_face_iff hP, liftFaceFacetFinset_map_subtype]⟩,
      liftFaceFacetFinset_image_val P σ τ hmem_ff⟩

/-- Every face `G_σ` (`σ ∈ P.nerve`) of a simple combinatorial polytope `P` is a simple
combinatorial polytope of dimension `P.dim - σ.card`. -/
theorem IsSimpleCombPolytope.face [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) :
    (P.face σ).IsSimpleCombPolytope := by
  have hdown := hP.isDownwardClosed
  refine ⟨by simpa [mem_nerve_face_iff hdown] using hσ, hdown.face σ,
    fun f ↦ by rw [mem_nerve_face_iff hdown]; simpa [Finset.singleton_union] using f.property.2,
    fun α hα ↦ ?_, ?_⟩
  · rw [mem_nerve_face_iff hdown] at hα
    obtain ⟨ρ, hρP, hsub, hρcard⟩ := hP.pure hα
    have hσρ : σ ⊆ ρ := Finset.subset_union_right.trans hsub
    have hmem_ff : ∀ x ∈ ρ \ σ, x ∉ σ ∧ insert x σ ∈ P.nerve := fun x hx ↦
      ⟨(Finset.mem_sdiff.mp hx).2,
        hdown hρP (Finset.insert_subset (Finset.mem_sdiff.mp hx).1 hσρ)⟩
    refine ⟨liftFaceFacetFinset P σ (ρ \ σ) hmem_ff, by
      rw [mem_nerve_face_iff hdown, liftFaceFacetFinset_map_subtype,
        Finset.sdiff_union_of_subset hσρ]; exact hρP, fun y hy ↦ ?_, by
      rw [dim_face, liftFaceFacetFinset, Finset.card_map, Finset.card_attach,
        Finset.card_sdiff_of_subset hσρ, hρcard]⟩
    have hyρ : y.val ∈ ρ := hsub (Finset.mem_union_left σ (Finset.mem_map.mpr ⟨y, hy, rfl⟩))
    simp only [liftFaceFacetFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨y.val, Finset.mem_sdiff.mpr ⟨hyρ, y.property.1⟩, rfl⟩
  · rw [dim_face, ← PreAbstractSimplicialComplex.isEulerianSphere_map_iff_of_injective
      (f := (Subtype.val : FaceFacet P σ → F)) Subtype.val_injective,
      toPreAbstractSimplicialComplex_face_map hdown σ]
    exact hP.eulerianSphere.link (σ.eq_empty_or_nonempty.imp id fun hne ↦
      (mem_toPreAbstractSimplicialComplex_iff hdown).mpr ⟨hne, hσ⟩)

/-- Every face `G_σ` (`σ ∈ P.nerve`) of a downward-closed flag polytope `P` is flag. -/
theorem IsFlagPolytope.face [DecidableEq F] {P : CombPolytope F} (hdown : P.IsDownwardClosed)
    (hflag : P.IsFlagPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) :
    (P.face σ).IsFlagPolytope := by
  intro α hαne hpairs
  rw [mem_nerve_face_iff hdown]
  refine hflag (hαne.map.mono Finset.subset_union_left) fun f g hf hg ↦ ?_
  rcases Finset.mem_union.mp hf with hfα | hfσ <;> rcases Finset.mem_union.mp hg with hgα | hgσ
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hfα
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hgα
    refine hdown ((mem_nerve_face_iff hdown).mp (hpairs hx hy)) fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_union_left σ (Finset.mem_map.mpr ⟨x, Finset.mem_insert_self _ _, rfl⟩)
    · rw [Finset.mem_singleton.mp hz']
      exact Finset.mem_union_left σ
        (Finset.mem_map.mpr ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩)
  · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hfα
    exact hdown x.property.2 (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_insert_self _ _, Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hgσ)⟩)
  · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hgα
    exact hdown y.property.2 (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_insert_of_mem hfσ, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩)
  · exact hdown hσ (Finset.insert_subset_iff.mpr ⟨hfσ, Finset.singleton_subset_iff.mpr hgσ⟩)

/-- For a simple combinatorial polytope `P`, the empty-set face `P.face ∅` is combinatorially
equivalent to `P`. -/
theorem isCombEquiv_face_empty [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) : IsCombEquiv (P.face ∅) P := by
  let e : FaceFacet P ∅ ≃ F :=
    { toFun := Subtype.val
      invFun := fun f ↦ ⟨f, Finset.notMem_empty f, by simpa using hP.singleton_mem f⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨⟨e, by simp, ?_⟩⟩
  ext σ; · simp
  · rw [mem_nerve_mapEquiv_iff, mem_nerve_face_iff hP.isDownwardClosed, Finset.union_empty]
    have hmap : (σ.map e.symm.toEmbedding).map (Function.Embedding.subtype _) = σ := by
      ext x; simp only [Finset.mem_map, Function.Embedding.coe_subtype, Equiv.coe_toEmbedding]
      exact ⟨by rintro ⟨_, ⟨_, hz, rfl⟩, rfl⟩; exact hz, fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, rfl⟩⟩
    rw [hmap]

/-- Relabeling along a facet bijection commutes with taking faces up to combinatorial equivalence.
-/
theorem isCombEquiv_face_mapEquiv [DecidableEq F] [DecidableEq G] {P : CombPolytope F}
    (hP : P.IsDownwardClosed) (e : F ≃ G) (σ : Finset F) :
    IsCombEquiv (P.face σ) ((P.mapEquiv e).face (σ.map e.toEmbedding)) := by
  have hmem_iff : ∀ f : F, (f ∉ σ ∧ insert f σ ∈ P.nerve) ↔
      (e f ∉ σ.map e.toEmbedding ∧
        insert (e f) (σ.map e.toEmbedding) ∈ (P.mapEquiv e).nerve) := fun f ↦ by
    have hins : insert (e f) (σ.map e.toEmbedding) = (insert f σ).map e.toEmbedding := by
      ext x; simp
    rw [hins, map_mem_nerve_mapEquiv_iff]; simp
  let φ : FaceFacet P σ ≃ FaceFacet (P.mapEquiv e) (σ.map e.toEmbedding) :=
    { toFun := fun x ↦ ⟨e x.val, (hmem_iff x.val).mp x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, (hmem_iff (e.symm y.val)).mpr (by simpa using y.property)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  refine ⟨⟨φ, by simp, ?_⟩⟩
  ext β; · simp
  · rw [mem_nerve_mapEquiv_iff, mem_nerve_face_iff hP, mem_nerve_face_iff (hP.mapEquiv e)]
    have heq : (β.map φ.symm.toEmbedding).map (Function.Embedding.subtype _) ∪ σ =
        (β.map (Function.Embedding.subtype _) ∪ σ.map e.toEmbedding).map e.symm.toEmbedding := by
      ext x; simp only [Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨by rintro (⟨y, ⟨z, hz, rfl⟩, hy⟩ | hx)
                · exact ⟨z.val, Or.inl ⟨z, hz, rfl⟩, hy⟩
                · exact ⟨e x, Or.inr ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩,
             by rintro ⟨y, (⟨z, hz, rfl⟩ | ⟨a, ha, rfl⟩), hy⟩
                · exact Or.inl ⟨φ.symm z, ⟨z, hz, rfl⟩, hy⟩
                · exact Or.inr (by simpa [← hy] using ha)⟩
    rw [heq, ← mem_nerve_mapEquiv_iff]

/-- The combinatorial Cartesian product `P × Q`, modeled as the simplicial join on `F ⊕ G`. -/
def prod (P : CombPolytope F) (Q : CombPolytope G) : CombPolytope (F ⊕ G) where
  dim := P.dim + Q.dim
  nerve := (P.nerve ×ˢ Q.nerve).map ⟨fun p ↦ p.1.disjSum p.2, Finset.sumEquiv.symm.injective⟩

/-- Dimension of a combinatorial product `P.prod Q`. -/
@[simp, grind =]
theorem dim_prod (P : CombPolytope F) (Q : CombPolytope G) :
    (P.prod Q).dim = P.dim + Q.dim := by rfl

/-- Membership in `(P.prod Q).nerve` decomposes into left and right projections. -/
@[simp, grind =]
theorem mem_nerve_prod_iff {P : CombPolytope F} {Q : CombPolytope G} {ω : Finset (F ⊕ G)} :
    ω ∈ (P.prod Q).nerve ↔ ω.toLeft ∈ P.nerve ∧ ω.toRight ∈ Q.nerve := by
  simp only [prod, Finset.mem_map, Finset.mem_product]
  exact ⟨by rintro ⟨⟨σ, τ⟩, ⟨hσ, hτ⟩, rfl⟩
            change (σ.disjSum τ).toLeft ∈ P.nerve ∧ (σ.disjSum τ).toRight ∈ Q.nerve
            simpa using ⟨hσ, hτ⟩,
    fun ⟨hl, hr⟩ ↦ ⟨(ω.toLeft, ω.toRight), ⟨hl, hr⟩, Finset.toLeft_disjSum_toRight⟩⟩

/-- Product preserves downward closure. -/
theorem IsDownwardClosed.prod {P : CombPolytope F} {Q : CombPolytope G}
    (hP : P.IsDownwardClosed) (hQ : Q.IsDownwardClosed) : (P.prod Q).IsDownwardClosed := by
  intro _ _ hω₁ hsub
  obtain ⟨hl, hr⟩ := mem_nerve_prod_iff.mp hω₁
  exact mem_nerve_prod_iff.mpr
    ⟨hP hl (Finset.toLeft_subset_toLeft hsub), hQ hr (Finset.toRight_subset_toRight hsub)⟩

/-- When `∅ ∈ P.nerve` and `∅ ∈ Q.nerve`, the simplicial precomplex of `P.prod Q` is the simplicial
join of the precomplexes of `P` and `Q`. -/
theorem toPreAbstractSimplicialComplex_prod {P : CombPolytope F} {Q : CombPolytope G}
    (hP : P.IsDownwardClosed) (hQ : Q.IsDownwardClosed)
    (hP0 : ∅ ∈ P.nerve) (hQ0 : ∅ ∈ Q.nerve) :
    (P.prod Q).toPreAbstractSimplicialComplex (hP.prod hQ) =
      (P.toPreAbstractSimplicialComplex hP).join (Q.toPreAbstractSimplicialComplex hQ) := by
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_toPreAbstractSimplicialComplex_iff, mem_nerve_prod_iff,
    PreAbstractSimplicialComplex.mem_join_iff, mem_toPreAbstractSimplicialComplex_iff,
    mem_toPreAbstractSimplicialComplex_iff]
  exact and_congr_right fun _ ↦ and_congr
    ⟨fun h ↦ ω.toLeft.eq_empty_or_nonempty.imp id fun hne ↦ ⟨hne, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ hP0) And.right⟩
    ⟨fun h ↦ ω.toRight.eq_empty_or_nonempty.imp id fun hne ↦ ⟨hne, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ hQ0) And.right⟩

/-- The Cartesian product of simple combinatorial polytopes is simple. -/
theorem IsSimpleCombPolytope.prod [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G}
    (hP : P.IsSimpleCombPolytope) (hQ : Q.IsSimpleCombPolytope) :
    (P.prod Q).IsSimpleCombPolytope := by
  have hPdown := hP.isDownwardClosed
  have hQdown := hQ.isDownwardClosed
  refine ⟨by rw [mem_nerve_prod_iff]; simpa using ⟨hP.empty_mem, hQ.empty_mem⟩,
    hPdown.prod hQdown, ?_, ?_, ?_⟩
  · rintro (f | g) <;> rw [mem_nerve_prod_iff]
    · simpa using ⟨hP.singleton_mem f, hQ.empty_mem⟩
    · simpa using ⟨hP.empty_mem, hQ.singleton_mem g⟩
  · intro ω hω
    obtain ⟨hl, hr⟩ := mem_nerve_prod_iff.mp hω
    obtain ⟨σ, hσP, hσsub, hσcard⟩ := hP.pure hl
    obtain ⟨τ, hτQ, hτsub, hτcard⟩ := hQ.pure hr
    refine ⟨σ.disjSum τ, mem_nerve_prod_iff.mpr (by simpa using ⟨hσP, hτQ⟩), ?_,
      by rw [dim_prod, Finset.card_disjSum, hσcard, hτcard]⟩
    rw [← Finset.toLeft_disjSum_toRight (u := ω)]
    exact Finset.disjSum_mono hσsub hτsub
  · rw [dim_prod, toPreAbstractSimplicialComplex_prod hPdown hQdown hP.empty_mem hQ.empty_mem]
    exact hP.eulerianSphere.join hQ.eulerianSphere

/-- Combinatorial equivalence is congruent under Cartesian products. -/
theorem IsCombEquiv.prod {F₁ F₂ G₁ G₂ : Type*}
    {P₁ : CombPolytope F₁} {P₂ : CombPolytope F₂}
    {Q₁ : CombPolytope G₁} {Q₂ : CombPolytope G₂}
    (hP : IsCombEquiv P₁ P₂) (hQ : IsCombEquiv Q₁ Q₂) :
    IsCombEquiv (P₁.prod Q₁) (P₂.prod Q₂) := by
  obtain ⟨eP⟩ := hP; obtain ⟨eQ⟩ := hQ
  refine ⟨⟨Equiv.sumCongr eP.facetEquiv eQ.facetEquiv, by simp [eP.dim_eq, eQ.dim_eq], ?_⟩⟩
  ext ω; · simp [eP.dim_eq, eQ.dim_eq]
  · rw [mem_nerve_mapEquiv_iff, mem_nerve_prod_iff, mem_nerve_prod_iff]
    have hl : (ω.map (Equiv.sumCongr eP.facetEquiv eQ.facetEquiv).symm.toEmbedding).toLeft =
        ω.toLeft.map eP.facetEquiv.symm.toEmbedding := by ext a; simp
    have hr : (ω.map (Equiv.sumCongr eP.facetEquiv eQ.facetEquiv).symm.toEmbedding).toRight =
        ω.toRight.map eQ.facetEquiv.symm.toEmbedding := by ext b; simp
    rw [hl, hr, ← mem_nerve_mapEquiv_iff, ← mem_nerve_mapEquiv_iff, eP.map_nerve, eQ.map_nerve]

/-- Commutativity of combinatorial products up to combinatorial equivalence. -/
theorem isCombEquiv_prod_comm (P : CombPolytope F) (Q : CombPolytope G) :
    IsCombEquiv (P.prod Q) (Q.prod P) := by
  refine ⟨⟨Equiv.sumComm F G, Nat.add_comm P.dim Q.dim, ?_⟩⟩
  ext ω; · exact Nat.add_comm P.dim Q.dim
  · rw [mem_nerve_mapEquiv_iff, mem_nerve_prod_iff, mem_nerve_prod_iff, and_comm]
    have hl : (ω.map (Equiv.sumComm F G).symm.toEmbedding).toLeft = ω.toRight := by ext a; simp
    have hr : (ω.map (Equiv.sumComm F G).symm.toEmbedding).toRight = ω.toLeft := by ext b; simp
    rw [hl, hr]

private theorem isFlagPolytope_left_of_prod [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G}
    (hQ0 : ∅ ∈ Q.nerve) (hPQ : (P.prod Q).IsFlagPolytope) : P.IsFlagPolytope := by
  intro σ hσne hpairs
  have hmem : σ.disjSum (∅ : Finset G) ∈ (P.prod Q).nerve := by
    refine hPQ (by simpa using hσne) fun x y hx hy ↦ ?_
    obtain ⟨f₁, hf₁, rfl⟩ : ∃ f₁ ∈ σ, x = Sum.inl f₁ :=
      match x with | Sum.inl a => ⟨a, by simpa using hx, rfl⟩ | Sum.inr _ => by simp at hx
    obtain ⟨f₂, hf₂, rfl⟩ : ∃ f₂ ∈ σ, y = Sum.inl f₂ :=
      match y with | Sum.inl a => ⟨a, by simpa using hy, rfl⟩ | Sum.inr _ => by simp at hy
    rw [mem_nerve_prod_iff]
    exact ⟨(show ({Sum.inl f₁, Sum.inl f₂} : Finset (F ⊕ G)).toLeft = {f₁, f₂} by ext a; simp) ▸
      hpairs hf₁ hf₂,
      (show ({Sum.inl f₁, Sum.inl f₂} : Finset (F ⊕ G)).toRight = ∅ by ext b; simp) ▸ hQ0⟩
  have hl := (mem_nerve_prod_iff.mp hmem).1
  rwa [Finset.toLeft_disjSum] at hl

/-- The product of two polytopes containing `∅` in their nerves is flag if and only if both factors
are flag. -/
theorem isFlagPolytope_prod_iff [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G}
    (hP0 : ∅ ∈ P.nerve) (hQ0 : ∅ ∈ Q.nerve) :
    (P.prod Q).IsFlagPolytope ↔ P.IsFlagPolytope ∧ Q.IsFlagPolytope := by
  constructor
  · intro hPQ
    exact ⟨isFlagPolytope_left_of_prod hQ0 hPQ,
      isFlagPolytope_left_of_prod hP0 ((isCombEquiv_prod_comm P Q).isFlagPolytope hPQ)⟩
  · rintro ⟨hP, hQ⟩ ω _ hpairs
    rw [mem_nerve_prod_iff]
    refine ⟨ω.toLeft.eq_empty_or_nonempty.elim (fun h0 ↦ h0 ▸ hP0) fun hne ↦
        hP hne fun f₁ f₂ hf₁ hf₂ ↦ ?_,
      ω.toRight.eq_empty_or_nonempty.elim (fun h0 ↦ h0 ▸ hQ0) fun hne ↦
        hQ hne fun g₁ g₂ hg₁ hg₂ ↦ ?_⟩
    · have h := (mem_nerve_prod_iff.mp (hpairs (Finset.mem_toLeft.mp hf₁)
        (Finset.mem_toLeft.mp hf₂))).1
      rwa [show ({Sum.inl f₁, Sum.inl f₂} : Finset (F ⊕ G)).toLeft = {f₁, f₂} by ext a; simp] at h
    · have h := (mem_nerve_prod_iff.mp (hpairs (Finset.mem_toRight.mp hg₁)
        (Finset.mem_toRight.mp hg₂))).2
      rwa [show ({Sum.inr g₁, Sum.inr g₂} : Finset (F ⊕ G)).toRight = {g₁, g₂} by ext b; simp] at h

/-- The product of two flag polytopes containing `∅` in their nerves is flag. -/
theorem IsFlagPolytope.prod [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G}
    (hP0 : ∅ ∈ P.nerve) (hQ0 : ∅ ∈ Q.nerve)
    (hP : P.IsFlagPolytope) (hQ : Q.IsFlagPolytope) : (P.prod Q).IsFlagPolytope :=
  (isFlagPolytope_prod_iff hP0 hQ0).mpr ⟨hP, hQ⟩

/-- The face of a product `P.prod Q` at `ω` is combinatorially equivalent to the product of the
faces `(P.face ω.toLeft).prod (Q.face ω.toRight)`. -/
theorem isCombEquiv_face_prod [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G}
    (hP : P.IsDownwardClosed) (hQ : Q.IsDownwardClosed)
    {ω : Finset (F ⊕ G)} (hω : ω ∈ (P.prod Q).nerve)
    (hlle : ω.toLeft.card ≤ P.dim) (hrle : ω.toRight.card ≤ Q.dim) :
    IsCombEquiv ((P.prod Q).face ω) ((P.face ω.toLeft).prod (Q.face ω.toRight)) := by
  obtain ⟨hωl, hωr⟩ := mem_nerve_prod_iff.mp hω
  have hdim : P.dim + Q.dim - ω.card = (P.dim - ω.toLeft.card) + (Q.dim - ω.toRight.card) := by
    have hc : ω.card = ω.toLeft.card + ω.toRight.card := by
      conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ω), Finset.card_disjSum]
    omega
  have hinl : ∀ f : F, (Sum.inl f ∉ ω ∧ insert (Sum.inl f) ω ∈ (P.prod Q).nerve) ↔
      (f ∉ ω.toLeft ∧ insert f ω.toLeft ∈ P.nerve) := fun f ↦ by
    rw [mem_nerve_prod_iff, Finset.toLeft_insert_inl, Finset.toRight_insert_inl]; simp [hωr]
  have hinr : ∀ g : G, (Sum.inr g ∉ ω ∧ insert (Sum.inr g) ω ∈ (P.prod Q).nerve) ↔
      (g ∉ ω.toRight ∧ insert g ω.toRight ∈ Q.nerve) := fun g ↦ by
    rw [mem_nerve_prod_iff, Finset.toLeft_insert_inr, Finset.toRight_insert_inr]; simp [hωl]
  let φ : FaceFacet (P.prod Q) ω ≃ FaceFacet P ω.toLeft ⊕ FaceFacet Q ω.toRight :=
    { toFun := fun
        | ⟨Sum.inl f, hf⟩ => Sum.inl ⟨f, (hinl f).mp hf⟩
        | ⟨Sum.inr g, hg⟩ => Sum.inr ⟨g, (hinr g).mp hg⟩
      invFun := fun
        | Sum.inl x => ⟨Sum.inl x.val, (hinl x.val).mpr x.property⟩
        | Sum.inr y => ⟨Sum.inr y.val, (hinr y.val).mpr y.property⟩
      left_inv := by rintro ⟨f | g, h⟩ <;> rfl
      right_inv := by rintro (⟨f, h⟩ | ⟨g, h⟩) <;> rfl }
  refine ⟨⟨φ, by simpa [dim_face, dim_prod] using hdim, ?_⟩⟩
  ext β; · simpa [dim_face, dim_prod] using hdim
  · rw [mem_nerve_mapEquiv_iff, mem_nerve_face_iff (hP.prod hQ), mem_nerve_prod_iff,
      mem_nerve_prod_iff, mem_nerve_face_iff hP, mem_nerve_face_iff hQ]
    have hL : ((β.map φ.symm.toEmbedding).map (Function.Embedding.subtype _) ∪ ω).toLeft =
        β.toLeft.map (Function.Embedding.subtype _) ∪ ω.toLeft := by
      ext f
      rw [Finset.toLeft_union, Finset.mem_union, Finset.mem_union, Finset.mem_toLeft]
      refine or_congr_left ?_
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨z, hz, hφ⟩, h⟩ ↦ match z, hφ, h with
          | Sum.inl z, rfl, h => ⟨z, Finset.mem_toLeft.mpr hz, Sum.inl.inj h⟩
          | Sum.inr _, rfl, h => absurd h Sum.inr_ne_inl,
        fun ⟨z, hz, h⟩ ↦ ⟨⟨Sum.inl z.val, (hinl z.val).mpr z.property⟩,
          ⟨Sum.inl z, Finset.mem_toLeft.mp hz, rfl⟩, h ▸ rfl⟩⟩
    have hR : ((β.map φ.symm.toEmbedding).map (Function.Embedding.subtype _) ∪ ω).toRight =
        β.toRight.map (Function.Embedding.subtype _) ∪ ω.toRight := by
      ext g
      rw [Finset.toRight_union, Finset.mem_union, Finset.mem_union, Finset.mem_toRight]
      refine or_congr_left ?_
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨z, hz, hφ⟩, h⟩ ↦ match z, hφ, h with
          | Sum.inl _, rfl, h => absurd h Sum.inl_ne_inr
          | Sum.inr z, rfl, h => ⟨z, Finset.mem_toRight.mpr hz, Sum.inr.inj h⟩,
        fun ⟨z, hz, h⟩ ↦ ⟨⟨Sum.inr z.val, (hinr z.val).mpr z.property⟩,
          ⟨Sum.inr z, Finset.mem_toRight.mp hz, rfl⟩, h ▸ rfl⟩⟩
    rw [hL, hR]

end FacesAndProducts

/-! ### 5. Standard models and `[Nontrivial]` separation witnesses -/

section StandardModels

/-- The standard combinatorial `1`-interval `I¹` on `Fin 2`, with nerve `{∅, {0}, {1}}`. -/
def intervalCombPolytope : CombPolytope (Fin 2) where
  dim := 1
  nerve := Finset.univ.filter fun σ : Finset (Fin 2) ↦ σ.card ≤ 1

/-- Dimension of `intervalCombPolytope`. -/
@[simp, grind =]
theorem dim_intervalCombPolytope : intervalCombPolytope.dim = 1 := by rfl

/-- Membership in `intervalCombPolytope.nerve`: subsets of cardinality at most `1`. -/
@[simp, grind =]
theorem mem_nerve_intervalCombPolytope_iff {σ : Finset (Fin 2)} :
    σ ∈ intervalCombPolytope.nerve ↔ σ.card ≤ 1 := by simp [intervalCombPolytope]

/-- The standard combinatorial `n`-cube `Iⁿ` on `Fin n × Fin 2`, whose nerve consists of subsets
containing no pair of opposite facets `{(i, 0), (i, 1)}`. -/
def cubeCombPolytope (n : ℕ) : CombPolytope (Fin n × Fin 2) where
  dim := n
  nerve := Finset.univ.filter fun σ : Finset (Fin n × Fin 2) ↦
    ∀ i : Fin n, ¬ ((i, 0) ∈ σ ∧ (i, 1) ∈ σ)

/-- Dimension of `cubeCombPolytope n`. -/
@[simp, grind =]
theorem dim_cubeCombPolytope (n : ℕ) : (cubeCombPolytope n).dim = n := by rfl

/-- Membership in `(cubeCombPolytope n).nerve`: no coordinate appears with both signs `0` and `1`.
-/
@[simp, grind =]
theorem mem_nerve_cubeCombPolytope_iff {n : ℕ} {σ : Finset (Fin n × Fin 2)} :
    σ ∈ (cubeCombPolytope n).nerve ↔ ∀ i : Fin n, ¬ ((i, 0) ∈ σ ∧ (i, 1) ∈ σ) := by
  simp [cubeCombPolytope]

/-- The standard combinatorial `n`-simplex `Δⁿ` on `Fin (if n = 0 then 0 else n + 1)`, with nerve
consisting of all subsets of cardinality at most `n` (uniformly covering `n = 0`). -/
def simplexCombPolytope (n : ℕ) : CombPolytope (Fin (if n = 0 then 0 else n + 1)) where
  dim := n
  nerve := Finset.univ.filter fun σ ↦ σ.card ≤ n

/-- Dimension of `simplexCombPolytope n`. -/
@[simp, grind =]
theorem dim_simplexCombPolytope (n : ℕ) : (simplexCombPolytope n).dim = n := by rfl

/-- Membership in `(simplexCombPolytope n).nerve`: subsets of cardinality at most `n`. -/
@[simp, grind =]
theorem mem_nerve_simplexCombPolytope_iff {n : ℕ}
    {σ : Finset (Fin (if n = 0 then 0 else n + 1))} :
    σ ∈ (simplexCombPolytope n).nerve ↔ σ.card ≤ n := by simp [simplexCombPolytope]

/-- For every `n : ℕ`, `simplexCombPolytope n` is a combinatorial simple `n`-polytope. -/
theorem isSimpleCombPolytope_simplexCombPolytope (n : ℕ) :
    (simplexCombPolytope n).IsSimpleCombPolytope := by
  have hdown : (simplexCombPolytope n).IsDownwardClosed := fun _ _ hσ hτσ ↦
    mem_nerve_simplexCombPolytope_iff.mpr
      ((Finset.card_le_card hτσ).trans (mem_nerve_simplexCombPolytope_iff.mp hσ))
  refine ⟨by simp, hdown, ?_, ?_, ?_⟩
  · intro f; cases n with
    | zero => exact Fin.elim0 f
    | succ m => rw [mem_nerve_simplexCombPolytope_iff, Finset.card_singleton]; exact Nat.succ_pos m
  · intro σ hσ; cases n with
    | zero =>
      have hσ0 : σ = ∅ := Finset.card_eq_zero.mp
        (Nat.eq_zero_of_le_zero (mem_nerve_simplexCombPolytope_iff.mp hσ))
      exact ⟨∅, mem_nerve_simplexCombPolytope_iff.mpr le_rfl, hσ0 ▸ Finset.Subset.rfl, rfl⟩
    | succ m =>
      have hle : σ.card ≤ m + 1 := mem_nerve_simplexCombPolytope_iff.mp hσ
      have hu : (Finset.univ : Finset (Fin (if m + 1 = 0 then 0 else m + 1 + 1))).card = m + 2 := by
        rw [Finset.card_univ, Fintype.card_fin]; rfl
      obtain ⟨τ, hστ, _, hτcard⟩ :=
        Finset.exists_subsuperset_card_eq (Finset.subset_univ σ) hle (by omega)
      exact ⟨τ, mem_nerve_simplexCombPolytope_iff.mpr hτcard.le, hστ, hτcard⟩
  · cases n with
    | zero =>
      have hbot : (simplexCombPolytope 0).toPreAbstractSimplicialComplex hdown = ⊥ :=
        SetLike.ext fun σ ↦ by
          rw [mem_toPreAbstractSimplicialComplex_iff, mem_nerve_simplexCombPolytope_iff]
          exact ⟨fun ⟨hne, hle⟩ ↦ absurd (Finset.card_pos.mpr hne) (by omega), fun h ↦ h.elim⟩
      rw [hbot, dim_simplexCombPolytope, PreAbstractSimplicialComplex.isEulerianSphere_iff]
      exact ⟨Set.finite_empty, fun _ h ↦ h.elim, by simp, fun _ h ↦ h.elim⟩
    | succ m =>
      have hu : (Finset.univ : Finset (Fin (if m + 1 = 0 then 0 else m + 1 + 1))).card = m + 2 := by
        rw [Finset.card_univ, Fintype.card_fin]; rfl
      have hbdry : (simplexCombPolytope (m + 1)).toPreAbstractSimplicialComplex hdown =
          PreAbstractSimplicialComplex.simplexBoundary Finset.univ := SetLike.ext fun σ ↦ by
        rw [mem_toPreAbstractSimplicialComplex_iff, mem_nerve_simplexCombPolytope_iff,
          PreAbstractSimplicialComplex.mem_simplexBoundary, Finset.ssubset_univ_iff]
        refine and_congr_right fun _ ↦ ⟨fun hle heq ↦ by rw [heq, hu] at hle; omega, fun hne ↦ ?_⟩
        have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne); omega
      rw [hbdry, dim_simplexCombPolytope]
      exact PreAbstractSimplicialComplex.isEulerianSphere_simplexBoundary hu

/-- `intervalCombPolytope` is combinatorially equivalent to `simplexCombPolytope 1`. -/
theorem isCombEquiv_intervalCombPolytope_simplexCombPolytope_one :
    IsCombEquiv intervalCombPolytope (simplexCombPolytope 1) := by
  refine ⟨⟨Equiv.refl (Fin 2), rfl, ?_⟩⟩
  ext σ
  · rfl
  · rw [mem_nerve_mapEquiv_iff, mem_nerve_intervalCombPolytope_iff,
      mem_nerve_simplexCombPolytope_iff]
    simp

/-- `intervalCombPolytope` is a combinatorial simple `1`-polytope. -/
theorem isSimpleCombPolytope_intervalCombPolytope :
    intervalCombPolytope.IsSimpleCombPolytope :=
  isCombEquiv_intervalCombPolytope_simplexCombPolytope_one.symm.isSimpleCombPolytope
    (isSimpleCombPolytope_simplexCombPolytope 1)

/-- `simplexCombPolytope n` is flag if and only if `n ≤ 1`. -/
theorem isFlagPolytope_simplexCombPolytope_iff {n : ℕ} :
    (simplexCombPolytope n).IsFlagPolytope ↔ n ≤ 1 := by
  constructor
  · intro hflag; by_contra hgt
    have hn : 2 ≤ n := by omega
    have hne : n ≠ 0 := by omega
    have huniv : (Finset.univ : Finset (Fin (if n = 0 then 0 else n + 1))) ∈
        (simplexCombPolytope n).nerve :=
      hflag (Finset.card_pos.mp (by simp [hne])) fun _ _ _ _ ↦
        mem_nerve_simplexCombPolytope_iff.mpr (Finset.card_le_two.trans hn)
    rw [mem_nerve_simplexCombPolytope_iff] at huniv; simp [hne] at huniv
  · intro hle σ hσne hpairs
    rw [mem_nerve_simplexCombPolytope_iff]
    cases n with
    | zero => exact Fin.elim0 hσne.choose
    | succ m =>
      obtain rfl : m = 0 := by omega
      by_contra hgt
      obtain ⟨f, hf, g, hg, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < σ.card)
      have hpair := mem_nerve_simplexCombPolytope_iff.mp (hpairs hf hg)
      rw [Finset.card_pair hne] at hpair; omega

/-- `intervalCombPolytope` is a flag polytope. -/
theorem isFlagPolytope_intervalCombPolytope : intervalCombPolytope.IsFlagPolytope :=
  isCombEquiv_intervalCombPolytope_simplexCombPolytope_one.symm.isFlagPolytope
    (isFlagPolytope_simplexCombPolytope_iff.mpr le_rfl)

/-- Every `0`-dimensional simple polytope on an empty facet type is combinatorially equivalent to
`cubeCombPolytope 0`. -/
theorem isCombEquiv_cubeCombPolytope_zero_of_isEmpty {F : Type*} [IsEmpty F]
    {P : CombPolytope F} (hdim : P.dim = 0) (h0 : ∅ ∈ P.nerve) :
    IsCombEquiv P (cubeCombPolytope 0) := by
  refine ⟨⟨Equiv.equivOfIsEmpty F (Fin 0 × Fin 2), hdim, ?_⟩⟩
  ext σ; · exact hdim
  · obtain rfl : σ = ∅ := Finset.eq_empty_of_isEmpty σ
    simp [h0]

/-- `cubeCombPolytope 1` is combinatorially equivalent to `intervalCombPolytope`. -/
theorem isCombEquiv_cubeCombPolytope_one_intervalCombPolytope :
    IsCombEquiv (cubeCombPolytope 1) intervalCombPolytope := by
  let e : Fin 1 × Fin 2 ≃ Fin 2 :=
    { toFun := Prod.snd, invFun := fun b ↦ (0, b),
      left_inv := fun ⟨i, _⟩ ↦ Prod.ext (Fin.eq_zero i).symm rfl, right_inv := fun _ ↦ rfl }
  refine ⟨⟨e, rfl, ?_⟩⟩
  ext σ; · rfl
  · rw [mem_nerve_mapEquiv_iff, mem_nerve_cubeCombPolytope_iff, mem_nerve_intervalCombPolytope_iff]
    refine ⟨fun h ↦ ?_, fun hle i ↦ ?_⟩
    · have h0 : ¬ ((0 : Fin 2) ∈ σ ∧ (1 : Fin 2) ∈ σ) := by simpa [e] using h 0
      by_contra hgt
      have hcard2 : σ.card = Fintype.card (Fin 2) := by
        have hle := Finset.card_le_univ σ; rw [Fintype.card_fin] at hle ⊢; omega
      have hsub := Finset.eq_univ_of_card σ hcard2
      exact h0 ⟨hsub ▸ Finset.mem_univ 0, hsub ▸ Finset.mem_univ 1⟩
    · obtain rfl : i = 0 := Fin.eq_zero i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, e]
      rintro ⟨⟨a, ha, ha0⟩, ⟨b, hb, hb1⟩⟩
      obtain rfl : a = 0 := congrArg Prod.snd ha0
      obtain rfl : b = 1 := congrArg Prod.snd hb1
      have hc := Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
      rw [Finset.card_pair (by decide)] at hc; omega

/-- Additive product splitting of hypercubes: `Iᵐ × Iⁿ ≃ Iᵐ⁺ⁿ`. -/
theorem isCombEquiv_cubeCombPolytope_add (m n : ℕ) :
    IsCombEquiv ((cubeCombPolytope m).prod (cubeCombPolytope n)) (cubeCombPolytope (m + n)) := by
  let e : (Fin m × Fin 2) ⊕ (Fin n × Fin 2) ≃ Fin (m + n) × Fin 2 :=
    (Equiv.sumProdDistrib (Fin m) (Fin n) (Fin 2)).symm.trans
      (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin 2)))
  refine ⟨⟨e, rfl, ?_⟩⟩
  ext σ; · rfl
  · rw [mem_nerve_mapEquiv_iff, mem_nerve_prod_iff, mem_nerve_cubeCombPolytope_iff,
      mem_nerve_cubeCombPolytope_iff, mem_nerve_cubeCombPolytope_iff]
    have hl : ∀ (i : Fin m) (b : Fin 2),
        (i, b) ∈ (σ.map e.symm.toEmbedding).toLeft ↔ (Fin.castAdd n i, b) ∈ σ := fun i b ↦ by
      simp only [Finset.mem_toLeft, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, hx, hxe⟩ ↦ by simpa [(Equiv.symm_apply_eq e).mp hxe, e] using hx,
        fun h ↦ ⟨e (Sum.inl (i, b)), by simpa [e] using h, e.symm_apply_apply _⟩⟩
    have hr : ∀ (j : Fin n) (b : Fin 2),
        (j, b) ∈ (σ.map e.symm.toEmbedding).toRight ↔ (Fin.natAdd m j, b) ∈ σ := fun j b ↦ by
      simp only [Finset.mem_toRight, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, hx, hxe⟩ ↦ by simpa [(Equiv.symm_apply_eq e).mp hxe, e] using hx,
        fun h ↦ ⟨e (Sum.inr (j, b)), by simpa [e] using h, e.symm_apply_apply _⟩⟩
    simp_rw [hl, hr]
    exact ⟨fun ⟨h₁, h₂⟩ k ↦ Fin.addCases h₁ h₂ k,
      fun h ↦ ⟨fun i ↦ h (Fin.castAdd n i), fun j ↦ h (Fin.natAdd m j)⟩⟩

/-- Inductive product splitting of hypercubes: `Iⁿ⁺¹ ≃ Iⁿ × I¹`. -/
theorem isCombEquiv_cubeCombPolytope_succ (n : ℕ) :
    IsCombEquiv (cubeCombPolytope (n + 1)) ((cubeCombPolytope n).prod intervalCombPolytope) :=
  (isCombEquiv_cubeCombPolytope_add n 1).symm.trans
    ((IsCombEquiv.refl (cubeCombPolytope n)).prod
      isCombEquiv_cubeCombPolytope_one_intervalCombPolytope)

/-- Every hypercube `cubeCombPolytope n` is a combinatorial simple `n`-polytope. -/
theorem isSimpleCombPolytope_cubeCombPolytope (n : ℕ) :
    (cubeCombPolytope n).IsSimpleCombPolytope := by
  induction n with
  | zero =>
    have : IsEmpty (Fin (if 0 = 0 then 0 else 0 + 1)) := ⟨fun f ↦ Fin.elim0 f⟩
    exact (isCombEquiv_cubeCombPolytope_zero_of_isEmpty (P := simplexCombPolytope 0) rfl
      (mem_nerve_simplexCombPolytope_iff.mpr le_rfl)).isSimpleCombPolytope
        (isSimpleCombPolytope_simplexCombPolytope 0)
  | succ n ih =>
    exact (isCombEquiv_cubeCombPolytope_succ n).symm.isSimpleCombPolytope
      (ih.prod isSimpleCombPolytope_intervalCombPolytope)

/-- Every hypercube `cubeCombPolytope n` is a flag polytope. -/
theorem isFlagPolytope_cubeCombPolytope (n : ℕ) :
    (cubeCombPolytope n).IsFlagPolytope := by
  intro σ _ hpairs
  rw [mem_nerve_cubeCombPolytope_iff]
  rintro i ⟨h0, h1⟩
  exact (mem_nerve_cubeCombPolytope_iff.mp (hpairs h0 h1) i)
    ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- Positive non-vacuity witness: there exists a simple combinatorial polytope on `Fin 2`. -/
theorem exists_isSimpleCombPolytope_fin_two :
    ∃ P : CombPolytope (Fin 2), P.IsSimpleCombPolytope :=
  ⟨intervalCombPolytope, isSimpleCombPolytope_intervalCombPolytope⟩

/-- Negative non-tautology witness: there exists a non-simple `CombPolytope` on `Fin 2`. -/
theorem exists_not_isSimpleCombPolytope_fin_two :
    ∃ P : CombPolytope (Fin 2), ¬ P.IsSimpleCombPolytope :=
  ⟨⟨1, ∅⟩, fun h ↦ Finset.notMem_empty ∅ h.empty_mem⟩

/-- Positive non-vacuity witness: there exists a flag combinatorial polytope on `Fin 3`. -/
theorem exists_isFlagPolytope_fin_three :
    ∃ P : CombPolytope (Fin 3), P.IsFlagPolytope :=
  ⟨⟨0, Finset.univ⟩, fun _ _ _ ↦ Finset.mem_univ _⟩

/-- Negative non-tautology witness: there exists a non-flag simple `CombPolytope` on `Fin 3`
(the combinatorial `2`-simplex `Δ²`). -/
theorem exists_not_isFlagPolytope_fin_three :
    ∃ P : CombPolytope (Fin 3), P.IsSimpleCombPolytope ∧ ¬ P.IsFlagPolytope :=
  ⟨simplexCombPolytope 2, isSimpleCombPolytope_simplexCombPolytope 2,
    fun h ↦ by have := isFlagPolytope_simplexCombPolytope_iff.mp h; omega⟩

end StandardModels

end CombPolytope
