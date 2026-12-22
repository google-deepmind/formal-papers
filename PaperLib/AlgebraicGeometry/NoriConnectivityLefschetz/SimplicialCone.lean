/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

/-!
# Simplicial Cone Attachment and Neighbourhood Lattice Identities

This module provides the combinatorial and topological cone-attachment machinery used for compact
semialgebraic triangulation and simplicial Mayer–Vietoris arguments: open simplicial neighbourhood
lattice identities, standard-simplex barycentric coordinate and barycenter utilities, closed
dichotomy subcomplex extraction, and single-cone attachment of a finite simplicial complex over a
subcomplex along a continuous cone map.

## Main declarations

* `AlgebraicGeometry.openSimplicialNeighborhood_inf`,
  `AlgebraicGeometry.openSimplicialNeighborhood_sup`: the open simplicial neighbourhood functor
  `AbstractSimplicialComplex.openSimplicialNeighborhood` commutes with finite intersections and
  unions of precomplexes.
* `AlgebraicGeometry.mkStandardSimplex`, `AlgebraicGeometry.mkStandardSimplex_val`,
  `AlgebraicGeometry.mem_realization_of_coords`,
  `AlgebraicGeometry.continuous_standardSimplex_coord`,
  `AlgebraicGeometry.continuous_to_standardSimplex`, `AlgebraicGeometry.simplexBarycenter`,
  `AlgebraicGeometry.simplexBarycenter_apply`, `AlgebraicGeometry.support_simplexBarycenter`,
  `AlgebraicGeometry.sum_standardSimplex_eq_one'`, `AlgebraicGeometry.standardSimplex_le_one`:
  barycentric coordinate, continuity, and barycenter utilities on standard closed simplices.
* `AlgebraicGeometry.exists_subcomplex_of_closed_dichotomy`: if a simplicial triangulation
  satisfies the open-simplex dichotomy for a closed subset `T`, then `T` is realized by a
  subcomplex `P ≤ K`.
* `AlgebraicGeometry.attachCone`, `AlgebraicGeometry.mem_attachCone_iff`,
  `AlgebraicGeometry.exists_homeomorph_attachCone`: attaching a single cone over a subcomplex
  `Q ≤ K` along a continuous cone map extends a homeomorphism `Realization K ≃ₜ A` to
  `Realization (attachCone K Q hQ) ≃ₜ ↥(A ∪ B)`, preserving old open simplices and placing all
  new open simplices inside `B \ A`.
* `AlgebraicGeometry.attachCone_nontrivial_witness`,
  `AlgebraicGeometry.simplexBarycenter_finTwo_witness`: non-vacuity witnesses on `Fin 2`.
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike AbstractSimplicialComplex

namespace AlgebraicGeometry

/-! ### Lattice identities for open simplicial neighbourhoods -/

/-- The open simplicial neighbourhood of an intersection of two precomplexes is the intersection
of their open simplicial neighbourhoods. -/
theorem openSimplicialNeighborhood_inf {ι : Type*} (K : AbstractSimplicialComplex ι)
    (P₁ P₂ : PreAbstractSimplicialComplex ι) :
    K.openSimplicialNeighborhood (P₁ ⊓ P₂) =
      K.openSimplicialNeighborhood P₁ ∩ K.openSimplicialNeighborhood P₂ := by
  ext y
  simp only [mem_openSimplicialNeighborhood_iff, mem_inter_iff,
    PreAbstractSimplicialComplex.mem_inf]
  constructor
  · rintro ⟨σ, ⟨h₁, h₂⟩, hchar⟩
    exact ⟨⟨σ, h₁, hchar⟩, ⟨σ, h₂, hchar⟩⟩
  · rintro ⟨⟨σ₁, h₁, hchar₁⟩, ⟨σ₂, h₂, hchar₂⟩⟩
    have hσ : σ₁ = σ₂ := Finset.ext fun v ↦ (hchar₁ v).trans (hchar₂ v).symm
    exact ⟨σ₁, ⟨h₁, hσ ▸ h₂⟩, hchar₁⟩

/-- The open simplicial neighbourhood of a union of two precomplexes is the union of their open
simplicial neighbourhoods. -/
theorem openSimplicialNeighborhood_sup {ι : Type*} (K : AbstractSimplicialComplex ι)
    (P₁ P₂ : PreAbstractSimplicialComplex ι) :
    K.openSimplicialNeighborhood (P₁ ⊔ P₂) =
      K.openSimplicialNeighborhood P₁ ∪ K.openSimplicialNeighborhood P₂ := by
  ext y
  simp only [mem_openSimplicialNeighborhood_iff, mem_union]
  constructor
  · rintro ⟨σ, h₁ | h₂, hchar⟩
    · exact Or.inl ⟨σ, h₁, hchar⟩
    · exact Or.inr ⟨σ, h₂, hchar⟩
  · rintro (⟨σ, h₁, hchar⟩ | ⟨σ, h₂, hchar⟩)
    · exact ⟨σ, Or.inl h₁, hchar⟩
    · exact ⟨σ, Or.inr h₂, hchar⟩

/-! ### Standard simplex utilities and closed-dichotomy subcomplexes -/

/-- Construct a point of `StandardSimplex σ` from barycentric coordinates. -/
@[expose]
def mkStandardSimplex {ι : Type*} {σ : Finset ι} (x : ι →₀ ℝ)
    (hnonneg : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ r ↦ r) = 1) (hsupp : x.support ⊆ σ) :
    StandardSimplex σ := by
  classical
  exact ⟨x, by rw [Finset.coe_image, mem_standardSimplex_iff]; exact ⟨hnonneg, hsum, hsupp⟩⟩

/-- The underlying finitely supported function of `mkStandardSimplex x hnonneg hsum hsupp` is
`x`. -/
@[simp]
theorem mkStandardSimplex_val {ι : Type*} {σ : Finset ι} (x : ι →₀ ℝ)
    (hnonneg : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ r ↦ r) = 1) (hsupp : x.support ⊆ σ) :
    (mkStandardSimplex x hnonneg hsum hsupp).val = x :=
  rfl

/-- Membership in `(standardGeometricComplex K).space` from nonnegative barycentric coordinates
summing to `1` and supported in a face `σ ∈ K`. -/
theorem mem_realization_of_coords {ι : Type*} {K : AbstractSimplicialComplex ι} {x : ι →₀ ℝ}
    (σ : Finset ι) (hσ : σ ∈ K)
    (hnonneg : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ r ↦ r) = 1) (hsupp : x.support ⊆ σ) :
    x ∈ (standardGeometricComplex K).space := by
  classical
  rw [mem_realization_iff]
  exact ⟨σ, hσ, by rw [Finset.coe_image, mem_standardSimplex_iff]; exact ⟨hnonneg, hsum, hsupp⟩⟩

/-- Each barycentric coordinate on a standard simplex is continuous. -/
theorem continuous_standardSimplex_coord {ι : Type*} (σ : Finset ι) (v : ι) :
    Continuous (fun x : StandardSimplex σ ↦ x.val v) :=
  (continuous_apply v).comp
    (continuous_induced_dom (f := fun x : StandardSimplex σ ↦ (x.val : ι → ℝ)))

/-- A map into a standard simplex is continuous if every barycentric coordinate is continuous. -/
theorem continuous_to_standardSimplex {ι α : Type*} [TopologicalSpace α] {σ : Finset ι}
    {f : α → StandardSimplex σ} (h : ∀ v, Continuous fun a ↦ (f a).val v) : Continuous f :=
  continuous_induced_rng.mpr (continuous_pi h)

/-- The barycenter of a nonempty finite set `σ` as a point of `StandardSimplex σ`. -/
def simplexBarycenter {ι : Type*} {σ : Finset ι} (hσ : σ.Nonempty) : StandardSimplex σ := by
  classical
  have hcard : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr hσ.card_pos
  let x : ι →₀ ℝ := ∑ v ∈ σ, ((σ.card : ℝ)⁻¹) • Finsupp.single v (1 : ℝ)
  have hval (w : ι) : x w = if w ∈ σ then (σ.card : ℝ)⁻¹ else 0 := by
    change (FunLike.evalAddMonoidHom (ι →₀ ℝ) w) x = _
    rw [map_sum]
    simp [FunLike.evalAddMonoidHom_apply, Finsupp.single_apply]
  have hsupp : x.support ⊆ σ := by
    intro w hw
    rw [Finsupp.mem_support_iff, hval w] at hw
    by_contra hnot
    exact hw (by simp [hnot])
  refine mkStandardSimplex x (fun w ↦ ?_) ?_ hsupp
  · rw [hval]; split_ifs <;> positivity
  · rw [Finsupp.sum, Finset.sum_subset hsupp fun w _ hw ↦ Finsupp.notMem_support_iff.mp hw]
    calc ∑ w ∈ σ, x w
        = ∑ _w ∈ σ, (σ.card : ℝ)⁻¹ := Finset.sum_congr rfl fun w hw ↦ by rw [hval w]; simp [hw]
      _ = (σ.card : ℝ) * (σ.card : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ hcard.ne'

/-- Each coordinate of the barycenter of a nonempty finite set `σ` equals `(σ.card : ℝ)⁻¹` on `σ`
and `0` outside `σ`. -/
@[simp]
theorem simplexBarycenter_apply {ι : Type*} [DecidableEq ι] {σ : Finset ι} (hσ : σ.Nonempty)
    (v : ι) :
    (simplexBarycenter hσ).val v = if v ∈ σ then (σ.card : ℝ)⁻¹ else 0 := by
  classical
  change (FunLike.evalAddMonoidHom (ι →₀ ℝ) v)
    (∑ w ∈ σ, ((σ.card : ℝ)⁻¹) • Finsupp.single w (1 : ℝ)) = _
  rw [map_sum]
  simp [FunLike.evalAddMonoidHom_apply, Finsupp.single_apply]

/-- The support of the barycenter of a nonempty finite set `σ` is `σ`. -/
@[simp]
theorem support_simplexBarycenter {ι : Type*} {σ : Finset ι} (hσ : σ.Nonempty) :
    (simplexBarycenter hσ).val.support = σ := by
  classical
  have hcard : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr hσ.card_pos
  ext v
  rw [Finsupp.mem_support_iff, simplexBarycenter_apply]
  split_ifs with hv
  · exact iff_of_true (inv_ne_zero hcard.ne') hv
  · exact iff_of_false (not_not.mpr rfl) hv

/-- Every point of a standard simplex has coordinates summing to `1` over `σ`. -/
theorem sum_standardSimplex_eq_one' {ι : Type*} {σ : Finset ι} (x : StandardSimplex σ) :
    ∑ v ∈ σ, x.val v = 1 := by
  rw [← Finset.sum_subset (StandardSimplex.support_subset x)
    fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv]
  exact StandardSimplex.sum_eq_one x

/-- Every coordinate of a point of a standard simplex is at most `1`. -/
theorem standardSimplex_le_one {ι : Type*} {σ : Finset ι} (x : StandardSimplex σ) (v : ι) :
    x.val v ≤ 1 := by
  by_cases hv : v ∈ σ
  · calc x.val v ≤ ∑ w ∈ σ, x.val w :=
    Finset.single_le_sum (fun w _ ↦ StandardSimplex.nonneg x w) hv
      _ = 1 := sum_standardSimplex_eq_one' x
  · have h0 : x.val v = 0 := Finsupp.notMem_support_iff.mp
      fun h ↦ hv (StandardSimplex.support_subset x h)
    linarith

/-- If a closed subset `T` of a space `S` triangulated by `Φ : Realization K ≃ₜ S` either contains
or is disjoint from every open simplex of `K`, then `Φ ⁻¹' T` is the polyhedron of a subcomplex
`P ≤ K`. -/
theorem exists_subcomplex_of_closed_dichotomy {ι : Type*} {S : Type*} [TopologicalSpace S]
    (K : AbstractSimplicialComplex ι) (Φ : Realization K ≃ₜ S)
    {T : Set S} (hT : IsClosed T)
    (hdich : ∀ σ ∈ K,
      (∀ x : Realization K, x.val.support = σ → Φ x ∈ T) ∨
      (∀ x : Realization K, x.val.support = σ → Φ x ∉ T)) :
    ∃ P : PreAbstractSimplicialComplex ι, P ≤ K.toPreAbstractSimplicialComplex ∧
      ∀ x : Realization K, Φ x ∈ T ↔ x.val.support ∈ P := by
  classical
  let P : PreAbstractSimplicialComplex ι :=
    { faces := {σ | σ ∈ K ∧ ∀ x : Realization K, x.val.support = σ → Φ x ∈ T}
      isRelLowerSet_faces := by
        intro σ ⟨hσK, hσT⟩
        refine ⟨(K.isRelLowerSet_faces hσK).1, fun τ hτσ hτne ↦ ?_⟩
        have hτK : τ ∈ K := (K.isRelLowerSet_faces hσK).2 hτσ hτne
        refine ⟨hτK, ?_⟩
        rcases hdich τ hτK with hτin | hτout
        · exact hτin
        · exfalso
          let xσ : StandardSimplex σ := simplexBarycenter (K.isRelLowerSet_faces hσK).1
          let xτ : StandardSimplex σ :=
            mkStandardSimplex (simplexBarycenter hτne).val
              (StandardSimplex.nonneg _) (StandardSimplex.sum_eq_one _)
              ((StandardSimplex.support_subset _).trans hτσ)
          let γ : unitInterval → Realization K :=
            fun t ↦ faceInclusion K ⟨σ, hσK⟩ (StandardSimplex.lineMap xτ xσ t)
          have hγ_coord (t : unitInterval) (v : ι) :
              (γ t).val v = (1 - (t : ℝ)) * xτ.val v + (t : ℝ) * xσ.val v := by
            simp only [γ, faceInclusion_val, StandardSimplex.coe_lineMap,
              AffineMap.lineMap_apply_module, add_apply, smul_apply, smul_eq_mul]
          have hγ_cont : Continuous γ := by
            refine (continuous_faceInclusion K ⟨σ, hσK⟩).comp
              (continuous_to_standardSimplex fun v ↦ ?_)
            have heq : (fun t : unitInterval ↦ (StandardSimplex.lineMap xτ xσ t).val v) =
                fun t : unitInterval ↦ (1 - (t : ℝ)) * xτ.val v + (t : ℝ) * xσ.val v := by
              ext t
              simpa [γ, faceInclusion_val] using hγ_coord t v
            rw [heq]
            fun_prop
          have hγ_mem : ∀ t : unitInterval, (t : ℝ) ≠ 0 → Φ (γ t) ∈ T := by
            intro t ht
            apply hσT
            have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
            have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
            ext v
            rw [Finsupp.mem_support_iff, hγ_coord t v]
            have hτv : 0 ≤ xτ.val v := StandardSimplex.nonneg xτ v
            have hσv : 0 ≤ xσ.val v := StandardSimplex.nonneg xσ v
            constructor
            · intro hne
              by_contra hv
              have h1 : xτ.val v = 0 := by
                have : v ∉ xτ.val.support := fun h ↦ hv (hτσ (by simpa [xτ] using h))
                exact Finsupp.notMem_support_iff.mp this
              have h2 : xσ.val v = 0 := by
                have : v ∉ xσ.val.support := by simpa [xσ] using hv
                exact Finsupp.notMem_support_iff.mp this
              exact hne (by simp [h1, h2])
            · intro hv
              have hσpos : 0 < xσ.val v := by
                have : v ∈ xσ.val.support := by simpa [xσ] using hv
                exact (StandardSimplex.nonneg xσ v).lt_of_ne' (Finsupp.mem_support_iff.mp this)
              exact (add_pos_of_nonneg_of_pos (mul_nonneg h1t hτv) (mul_pos htpos hσpos)).ne'
          have h0in : Φ (γ 0) ∈ T := by
            have hcl : (0 : unitInterval) ∈ closure {t : unitInterval | (t : ℝ) ≠ 0} := by
              rw [Metric.mem_closure_iff]
              intro ε hε
              let r : ℝ := min (ε / 2) 1
              have hr0 : 0 < r := lt_min (half_pos hε) zero_lt_one
              have hr1 : r ≤ 1 := min_le_right _ _
              refine ⟨⟨r, hr0.le, hr1⟩, hr0.ne', ?_⟩
              rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, zero_sub, abs_neg,
                abs_of_pos hr0]
              exact (min_le_left _ _).trans_lt (half_lt_self hε)
            have hpre : IsClosed ((Φ ∘ γ) ⁻¹' T) := hT.preimage (Φ.continuous.comp hγ_cont)
            exact (closure_minimal (fun t ht ↦ hγ_mem t ht) hpre) hcl
          have hsupp0 : (γ 0).val.support = τ := by
            simp only [γ, faceInclusion_val, StandardSimplex.lineMap_zero, xτ,
              mkStandardSimplex_val, support_simplexBarycenter]
          exact hτout (γ 0) hsupp0 h0in }
  refine ⟨P, fun σ hσ ↦ hσ.1, fun x ↦ ?_⟩
  constructor
  · intro hx
    refine ⟨support_mem K x, ?_⟩
    rcases hdich x.val.support (support_mem K x) with hin | hout
    · exact hin
    · exact absurd hx (hout x rfl)
  · intro hx
    exact hx.2 x rfl

/-! ### Attaching a single cone over a subcomplex -/

/-- Pull a finite subset of `τ.map Fin.castSuccEmb` back to `Fin m`. -/
private def preimageCastSuccFinset {m : ℕ} (τ : Finset (Fin m)) (ρ : Finset (Fin (m + 1))) :
    Finset (Fin m) :=
  τ.filter fun v ↦ Fin.castSucc v ∈ ρ

private theorem map_preimageCastSuccFinset {m : ℕ} {τ : Finset (Fin m)}
    {ρ : Finset (Fin (m + 1))} (hρ : ρ ⊆ τ.map Fin.castSuccEmb) :
    (preimageCastSuccFinset τ ρ).map Fin.castSuccEmb = ρ := by
  ext w
  simp only [preimageCastSuccFinset, Finset.mem_map, Finset.mem_filter, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨v, ⟨_, hvρ⟩, rfl⟩; exact hvρ
  · intro hw
    obtain ⟨v, hvτ, rfl⟩ := Finset.mem_map.mp (hρ hw)
    exact ⟨v, ⟨hvτ, hw⟩, rfl⟩

private theorem preimageCastSuccFinset_nonempty {m : ℕ} {τ : Finset (Fin m)}
    {ρ : Finset (Fin (m + 1))} (hρ : ρ ⊆ τ.map Fin.castSuccEmb) (hρne : ρ.Nonempty) :
    (preimageCastSuccFinset τ ρ).Nonempty := by
  obtain ⟨w, hw⟩ := hρne
  obtain ⟨v, hvτ, rfl⟩ := Finset.mem_map.mp (hρ hw)
  exact ⟨v, Finset.mem_filter.mpr ⟨hvτ, hw⟩⟩

/-- Attach a cone with apex `Fin.last m` over a precomplex `Q ≤ K` to `K`. -/
def attachCone {m : ℕ} (K : AbstractSimplicialComplex (Fin m))
    (Q : PreAbstractSimplicialComplex (Fin m))
    (hQ : Q ≤ K.toPreAbstractSimplicialComplex) :
    AbstractSimplicialComplex (Fin (m + 1)) where
  faces :=
    {σ | (∃ τ ∈ K, σ = τ.map Fin.castSuccEmb) ∨
      σ = {Fin.last m} ∨
      (∃ τ ∈ Q, σ = insert (Fin.last m) (τ.map Fin.castSuccEmb))}
  isRelLowerSet_faces := by
    intro σ hσ
    rcases hσ with ⟨τ, hτ, rfl⟩ | rfl | ⟨τ, hτ, rfl⟩
    · refine ⟨(K.isRelLowerSet_faces hτ).1.map, fun ρ hρ hρne ↦ Or.inl ?_⟩
      exact ⟨preimageCastSuccFinset τ ρ,
        (K.isRelLowerSet_faces hτ).2 (Finset.filter_subset _ _)
          (preimageCastSuccFinset_nonempty hρ hρne),
        (map_preimageCastSuccFinset hρ).symm⟩
    · refine ⟨Finset.singleton_nonempty _, fun ρ hρ hρne ↦ ?_⟩
      exact Or.inr (Or.inl (Finset.subset_singleton_iff.mp hρ |>.resolve_left hρne.ne_empty))
    · refine ⟨Finset.insert_nonempty _ _, fun ρ hρ hρne ↦ ?_⟩
      by_cases hlast : Fin.last m ∈ ρ
      · by_cases hsing : ρ = {Fin.last m}
        · exact Or.inr (Or.inl hsing)
        · right; right
          let ρ' := ρ.erase (Fin.last m)
          have hρ'ne : ρ'.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hsing
            ext u
            simp only [Finset.mem_singleton]
            refine ⟨fun hu ↦ by_contra fun hul ↦ ?_, fun hu ↦ hu ▸ hlast⟩
            have hmem : u ∈ ρ' := Finset.mem_erase.mpr ⟨hul, hu⟩
            rw [hempty] at hmem
            exact Finset.notMem_empty _ hmem
          have hρ'sub : ρ' ⊆ τ.map Fin.castSuccEmb := fun w hw ↦
            (Finset.mem_insert.mp (hρ (Finset.mem_erase.mp hw).2)).resolve_left
              (Finset.mem_erase.mp hw).1
          refine ⟨preimageCastSuccFinset τ ρ',
            (Q.isRelLowerSet_faces hτ).2 (Finset.filter_subset _ _)
              (preimageCastSuccFinset_nonempty hρ'sub hρ'ne), ?_⟩
          rw [map_preimageCastSuccFinset hρ'sub, Finset.insert_erase hlast]
      · left
        have hρsub : ρ ⊆ τ.map Fin.castSuccEmb := fun w hw ↦
          (Finset.mem_insert.mp (hρ hw)).resolve_left fun hwl ↦ hlast (hwl ▸ hw)
        exact ⟨preimageCastSuccFinset τ ρ,
          hQ ((Q.isRelLowerSet_faces hτ).2 (Finset.filter_subset _ _)
            (preimageCastSuccFinset_nonempty hρsub hρne)),
          (map_preimageCastSuccFinset hρsub).symm⟩
  singleton_mem := fun w ↦ by
    refine Fin.lastCases (Or.inr (Or.inl rfl)) (fun v ↦ Or.inl ⟨{v}, K.singleton_mem v, by simp⟩) w

/-- Characterization of faces of `attachCone K Q hQ`: old faces of `K` mapped along
`Fin.castSuccEmb`, the apex singleton `{Fin.last m}`, or joins of faces of `Q` with `Fin.last m`. -/
@[grind =]
theorem mem_attachCone_iff {m : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Q : PreAbstractSimplicialComplex (Fin m)} {hQ : Q ≤ K.toPreAbstractSimplicialComplex}
    {σ : Finset (Fin (m + 1))} :
    σ ∈ attachCone K Q hQ ↔
      (∃ τ ∈ K, σ = τ.map Fin.castSuccEmb) ∨
      σ = {Fin.last m} ∨
      (∃ τ ∈ Q, σ = insert (Fin.last m) (τ.map Fin.castSuccEmb)) :=
  Iff.rfl

/-- Pull back a barycentric coordinate vector on `Fin (m + 1)` with coordinate `t < 1` at
`Fin.last m` to a barycentric coordinate vector on `Fin m` by normalizing by `(1 - t)⁻¹`. -/
private def coneBaseFinsupp {m : ℕ} (x : Fin (m + 1) →₀ ℝ) (t : ℝ) : Fin m →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun v ↦ (1 - t)⁻¹ * x (Fin.castSucc v)

private theorem coneBaseFinsupp_apply {m : ℕ} (x : Fin (m + 1) →₀ ℝ) (t : ℝ) (v : Fin m) :
    coneBaseFinsupp x t v = (1 - t)⁻¹ * x (Fin.castSucc v) :=
  rfl

private theorem coneBaseFinsupp_coords {m : ℕ} {τ : Finset (Fin m)}
    {x : Fin (m + 1) →₀ ℝ}
    (hnonneg : ∀ w, 0 ≤ x w) (hsum : x.sum (fun _ r ↦ r) = 1)
    (hsupp : x.support ⊆ insert (Fin.last m) (τ.map Fin.castSuccEmb))
    (ht : x (Fin.last m) < 1) :
    (∀ v, 0 ≤ coneBaseFinsupp x (x (Fin.last m)) v) ∧
    (coneBaseFinsupp x (x (Fin.last m))).sum (fun _ r ↦ r) = 1 ∧
    (coneBaseFinsupp x (x (Fin.last m))).support ⊆ τ := by
  have h1t : 0 < 1 - x (Fin.last m) := sub_pos.mpr ht
  refine ⟨fun v ↦ mul_nonneg (inv_nonneg.mpr h1t.le) (hnonneg _), ?_, ?_⟩
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    simp_rw [coneBaseFinsupp_apply, ← Finset.mul_sum]
    have hsum' : (∑ w : Fin (m + 1), x w) = 1 :=
      (Finsupp.sum_fintype x (fun _ r ↦ r) (by simp)).symm.trans hsum
    rw [Fin.sum_univ_castSucc] at hsum'
    have hcast : ∑ v : Fin m, x (Fin.castSucc v) = 1 - x (Fin.last m) := by linarith
    rw [hcast, inv_mul_cancel₀ h1t.ne']
  · intro v hv
    rw [Finsupp.mem_support_iff, coneBaseFinsupp_apply] at hv
    have hxne : x (Fin.castSucc v) ≠ 0 := right_ne_zero_of_mul hv
    have hmem : Fin.castSucc v ∈ insert (Fin.last m) (τ.map Fin.castSuccEmb) :=
      hsupp (Finsupp.mem_support_iff.mpr hxne)
    rcases Finset.mem_insert.mp hmem with hlast | hmap
    · exact absurd hlast (Fin.castSucc_ne_last v)
    · simpa using hmap

private theorem support_coneBaseFinsupp {m : ℕ} {x : Fin (m + 1) →₀ ℝ}
    (ht : x (Fin.last m) < 1) :
    (coneBaseFinsupp x (x (Fin.last m))).support.map Fin.castSuccEmb =
      x.support.erase (Fin.last m) := by
  have h1t : (1 - x (Fin.last m))⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr ht).ne'
  ext w
  refine Fin.lastCases ?_ (fun v ↦ ?_) w
  · simp [Fin.castSucc_ne_last]
  · simp [Finsupp.mem_support_iff, coneBaseFinsupp_apply, h1t, Fin.castSucc_ne_last]

/-- Embed a point of `Realization K` into `Realization (attachCone K Q hQ)` with zero weight on
the new apex `Fin.last m`. -/
private def attachConeOldPoint {m : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Q : PreAbstractSimplicialComplex (Fin m)} (hQ : Q ≤ K.toPreAbstractSimplicialComplex)
    (y : Realization K) : Realization (attachCone K Q hQ) := by
  have hnotin : Fin.last m ∉ Set.range (Fin.castSucc : Fin m → Fin (m + 1)) := by
    rintro ⟨v, hv⟩; exact Fin.castSucc_ne_last v hv
  refine ⟨Finsupp.mapDomain Fin.castSucc y.val,
    mem_realization_of_coords (y.val.support.map Fin.castSuccEmb)
      (Or.inl ⟨y.val.support, support_mem K y, rfl⟩) ?_ ?_ ?_⟩
  · intro w
    refine Fin.lastCases ?_ (fun v ↦ ?_) w
    · rw [Finsupp.mapDomain_of_notMem_range y.val (Fin.last m) hnotin]
    · rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m)]
      exact Realization.nonneg K y v
  · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact Realization.sum_eq_one K y
  · intro w
    refine Fin.lastCases (fun hw ↦ ?_) (fun v hw ↦ ?_) w
    · exfalso
      exact Finsupp.mem_support_iff.mp hw
        (Finsupp.mapDomain_of_notMem_range y.val (Fin.last m) hnotin)
    · rw [Finsupp.mem_support_iff,
        Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m)] at hw
      exact Finset.mem_map.mpr ⟨v, Finsupp.mem_support_iff.mpr hw, rfl⟩

/-- Form a cone point `(1 - t) • old(y) + t • apex` in `Realization (attachCone K Q hQ)`. -/
private def attachConeJoinPoint {m : ℕ} {K : AbstractSimplicialComplex (Fin m)}
    {Q : PreAbstractSimplicialComplex (Fin m)} (hQ : Q ≤ K.toPreAbstractSimplicialComplex)
    (t : unitInterval) (y : {y : Realization K // y.val.support ∈ Q}) :
    Realization (attachCone K Q hQ) := by
  let x : Fin (m + 1) →₀ ℝ :=
    (1 - (t : ℝ)) • Finsupp.mapDomain Fin.castSucc y.val.val +
      (t : ℝ) • Finsupp.single (Fin.last m) 1
  have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hnotin : Fin.last m ∉ Set.range (Fin.castSucc : Fin m → Fin (m + 1)) := by
    rintro ⟨v, hv⟩; exact Fin.castSucc_ne_last v hv
  have hlast : x (Fin.last m) = (t : ℝ) := by
    simp [x, Finsupp.mapDomain_of_notMem_range y.val.val (Fin.last m) hnotin]
  have hcast (v : Fin m) : x (Fin.castSucc v) = (1 - (t : ℝ)) * y.val.val v := by
    simp [x, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m),
      Finsupp.single_eq_of_ne (Fin.castSucc_ne_last v)]
  refine ⟨x, mem_realization_of_coords (insert (Fin.last m) (y.val.val.support.map Fin.castSuccEmb))
    (Or.inr (Or.inr ⟨y.val.val.support, y.property, rfl⟩)) ?_ ?_ ?_⟩
  · intro w
    refine Fin.lastCases ?_ (fun v ↦ ?_) w
    · rw [hlast]; exact t.property.1
    · rw [hcast v]; exact mul_nonneg h1t (Realization.nonneg K y.val v)
  · rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_castSucc]
    simp_rw [hcast, hlast, ← Finset.mul_sum]
    have hysum : ∑ v : Fin m, y.val.val v = 1 :=
      (Finsupp.sum_fintype y.val.val (fun _ r ↦ r)
        (by simp)).symm.trans (Realization.sum_eq_one K y.val)
    rw [hysum]; ring
  · intro w
    refine Fin.lastCases (fun _ ↦ Finset.mem_insert_self _ _) (fun v hw ↦ ?_) w
    rw [Finsupp.mem_support_iff, hcast v] at hw
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
      ⟨v, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hw), rfl⟩)

/-- **Single-cone attachment theorem.** Given a triangulation `Φ : Realization K ≃ₜ A` of a subset
`A` of a Hausdorff space `Y`, a subcomplex `Q ≤ K`, an apex `p₀ ∈ B \ A`, and a continuous cone
map `c : unitInterval × {y : Realization K // y.1.support ∈ Q} → Y` agreeing with `Φ` at `0`,
constant at `p₀` at `1`, and bijecting `(0, 1) × {y // y.1.support ∈ Q}` onto `B \ (A ∪ {p₀})`,
the cone complex `attachCone K Q hQ` triangulates `A ∪ B`, preserving every old open simplex and
mapping every new open simplex into `B \ A`. -/
theorem exists_homeomorph_attachCone {m : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {K : AbstractSimplicialComplex (Fin m)}
    {Q : PreAbstractSimplicialComplex (Fin m)} (hQ : Q ≤ K.toPreAbstractSimplicialComplex)
    {A B : Set Y} (Φ : Realization K ≃ₜ A)
    {p₀ : Y} (hp₀B : p₀ ∈ B) (hp₀A : p₀ ∉ A)
    (c : unitInterval × {y : Realization K // y.val.support ∈ Q} → Y)
    (hc_cont : Continuous c)
    (hc_zero : ∀ y, c (0, y) = (Φ y.val : Y))
    (hc_one : ∀ y, c (1, y) = p₀)
    (hc_mem : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
      ∀ y, c (t, y) ∈ B ∧ c (t, y) ∉ A ∧ c (t, y) ≠ p₀)
    (hc_inj : ∀ t₁ t₂ : unitInterval, 0 < (t₁ : ℝ) → (t₁ : ℝ) < 1 →
      0 < (t₂ : ℝ) → (t₂ : ℝ) < 1 → ∀ y₁ y₂, c (t₁, y₁) = c (t₂, y₂) → t₁ = t₂ ∧ y₁ = y₂)
    (hc_surj : ∀ z ∈ B, z ∉ A → z ≠ p₀ →
      ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ ∃ y, c (t, y) = z) :
    ∃ Φ' : Realization (attachCone K Q hQ) ≃ₜ ↥(A ∪ B),
      (∀ τ ∈ K, ∀ x : Realization (attachCone K Q hQ),
        x.val.support = τ.map Fin.castSuccEmb →
        ∃ y : Realization K, y.val.support = τ ∧ (Φ' x : Y) = (Φ y : Y)) ∧
      (∀ σ ∈ attachCone K Q hQ, Fin.last m ∈ σ →
        ∀ x : Realization (attachCone K Q hQ), x.val.support = σ →
          (Φ' x : Y) ∈ B ∧ (Φ' x : Y) ∉ A) := by
  let K' := attachCone K Q hQ
  have hbase_mem (x : Realization K') (ht : x.val (Fin.last m) < 1) :
      coneBaseFinsupp x.val (x.val (Fin.last m)) ∈ (standardGeometricComplex K).space ∧
      (0 < x.val (Fin.last m) → (coneBaseFinsupp x.val (x.val (Fin.last m))).support ∈ Q) := by
    have hsupp := support_mem K' x
    have hsupp' := support_coneBaseFinsupp (x := x.val) ht
    have h1 : ∀ τ ∈ K, x.val.support ⊆ insert (Fin.last m) (τ.map Fin.castSuccEmb) →
        coneBaseFinsupp x.val (x.val (Fin.last m)) ∈ (standardGeometricComplex K).space := by
      intro τ hτ hsub
      obtain ⟨hnn, hsm, hsp⟩ := coneBaseFinsupp_coords (Realization.nonneg K' x)
        (Realization.sum_eq_one K' x) hsub ht
      exact mem_realization_of_coords τ hτ hnn hsm hsp
    rcases (mem_attachCone_iff).mp hsupp with ⟨τ, hτ, hxeq⟩ | hxeq | ⟨τ, hτ, hxeq⟩
    · refine ⟨h1 τ hτ (hxeq ▸ Finset.subset_insert _ _), fun hpos ↦ ?_⟩
      exfalso
      have hlast : Fin.last m ∈ x.val.support := Finsupp.mem_support_iff.mpr hpos.ne'
      rw [hxeq] at hlast
      simp [Fin.castSucc_ne_last] at hlast
    · exfalso
      have hx1 : x = vertex K' (Fin.last m) := Realization.eq_vertex_of_support_eq K' x hxeq
      have hval : x.val (Fin.last m) = 1 := (Realization.eq_vertex_iff K' x (Fin.last m)).mp hx1
      exact ht.ne hval
    · refine ⟨h1 τ (hQ hτ) (hxeq ▸ Subset.rfl), fun _ ↦ ?_⟩
      have hmap : (coneBaseFinsupp x.val (x.val (Fin.last m))).support.map Fin.castSuccEmb =
          τ.map Fin.castSuccEmb := by
        rw [hsupp', hxeq, Finset.erase_insert]
        simp [Fin.castSucc_ne_last]
      rw [Finset.map_injective Fin.castSuccEmb hmap]
      exact hτ
  -- Underlying map `f : Realization K' → Y`.
  let f : Realization K' → Y := fun x ↦
    if h1 : x.val (Fin.last m) = 1 then p₀
    else if h0 : x.val (Fin.last m) = 0 then
      (Φ ⟨coneBaseFinsupp x.val (x.val (Fin.last m)),
        (hbase_mem x (lt_of_le_of_ne (Realization.le_one K' x _) h1)).1⟩ : Y)
    else
      have hlt : x.val (Fin.last m) < 1 := lt_of_le_of_ne (Realization.le_one K' x _) h1
      have hpos : 0 < x.val (Fin.last m) :=
        lt_of_le_of_ne (Realization.nonneg K' x _) (Ne.symm h0)
      c (⟨x.val (Fin.last m), Realization.nonneg K' x _, Realization.le_one K' x _⟩,
        ⟨⟨coneBaseFinsupp x.val (x.val (Fin.last m)), (hbase_mem x hlt).1⟩,
          (hbase_mem x hlt).2 hpos⟩)
  -- Continuity of `f` tested on each closed simplex of `K'`.
  have hf_cont : Continuous f := by
    refine continuous_iff_faceInclusion.mpr fun ⟨σ, hσ⟩ ↦ ?_
    rcases (mem_attachCone_iff).mp hσ with ⟨τ, hτ, rfl⟩ | rfl | ⟨τ, hτ, rfl⟩
    · -- Old face: `x (Fin.last m) = 0` everywhere.
      let g : StandardSimplex (τ.map Fin.castSuccEmb) → StandardSimplex τ := fun x ↦ by
        have hlast0 : x.val (Fin.last m) = 0 := by
          refine Finsupp.notMem_support_iff.mp fun h ↦ ?_
          have := StandardSimplex.support_subset x h
          simp [Fin.castSucc_ne_last] at this
        have hcoords := coneBaseFinsupp_coords (StandardSimplex.nonneg x)
          (StandardSimplex.sum_eq_one x)
          ((StandardSimplex.support_subset x).trans (Finset.subset_insert _ _))
          (by rw [hlast0]; exact zero_lt_one)
        rw [hlast0] at hcoords
        exact mkStandardSimplex (coneBaseFinsupp x.val 0) hcoords.1 hcoords.2.1 hcoords.2.2
      have hg_cont : Continuous g := by
        refine continuous_to_standardSimplex fun v ↦ ?_
        have h : (fun x : StandardSimplex (τ.map Fin.castSuccEmb) ↦ (g x).val v) =
            fun x ↦ x.val (Fin.castSucc v) := by
          ext x; simp [g, coneBaseFinsupp_apply]
        rw [h]
        exact continuous_standardSimplex_coord _ (Fin.castSucc v)
      have hcomp : f ∘ faceInclusion K' ⟨τ.map Fin.castSuccEmb, hσ⟩ =
          Subtype.val ∘ Φ ∘ faceInclusion K ⟨τ, hτ⟩ ∘ g := by
        ext x
        have hlast0 : (faceInclusion K' ⟨τ.map Fin.castSuccEmb, hσ⟩ x).val (Fin.last m) = 0 := by
          rw [faceInclusion_val]
          refine Finsupp.notMem_support_iff.mp fun h ↦ ?_
          have := StandardSimplex.support_subset x h
          simp [Fin.castSucc_ne_last] at this
        simp only [Function.comp_apply, f, hlast0, zero_ne_one, ↓reduceDIte]
        congr 2; apply Subtype.ext; ext v
        simp [g, faceInclusion_val, coneBaseFinsupp_apply]
      rw [hcomp]
      exact continuous_subtypeVal.comp (Φ.continuous.comp
        ((continuous_faceInclusion K ⟨τ, hτ⟩).comp hg_cont))
    · -- Apex singleton `{Fin.last m}`: `f` is constant `p₀`.
      have hconst : f ∘ faceInclusion K' ⟨{Fin.last m}, hσ⟩ = fun _ ↦ p₀ := by
        ext x
        have h1 : (faceInclusion K' ⟨{Fin.last m}, hσ⟩ x).val (Fin.last m) = 1 := by
          have hx := StandardSimplex.support_subset x
          have hne : x.val.support.Nonempty := by
            rw [Finsupp.support_nonempty_iff]
            intro h0
            have hsum := StandardSimplex.sum_eq_one x
            rw [h0] at hsum; simp at hsum
          have heq : x.val.support = {Fin.last m} :=
            (Finset.subset_singleton_iff.mp hx).resolve_left hne.ne_empty
          have hv : faceInclusion K' ⟨{Fin.last m}, hσ⟩ x = vertex K' (Fin.last m) :=
            Realization.eq_vertex_of_support_eq K' _ (by simpa [faceInclusion_val] using heq)
          exact (Realization.eq_vertex_iff K' _ (Fin.last m)).mp hv
        simp only [Function.comp_apply, f, h1, ↓reduceDIte]
      rw [hconst]
      exact continuous_const
    · -- Cone face `insert (Fin.last m) (τ.map Fin.castSuccEmb)` (`τ ∈ Q`).
      let face := insert (Fin.last m) (τ.map Fin.castSuccEmb)
      let tMap : StandardSimplex face → unitInterval := fun x ↦
        ⟨x.val (Fin.last m), StandardSimplex.nonneg x _, standardSimplex_le_one x _⟩
      have htMap_cont : Continuous tMap :=
        (continuous_standardSimplex_coord face (Fin.last m)).subtype_mk _
      -- On the open set `{x | x (Fin.last m) < 1}`, `f ∘ faceInclusion` factors through `c`.
      let qPoint (x : StandardSimplex face) (hlt : x.val (Fin.last m) < 1) :
          {y : Realization K // y.val.support ∈ Q} := by
        have hcoords := coneBaseFinsupp_coords (StandardSimplex.nonneg x)
          (StandardSimplex.sum_eq_one x) (StandardSimplex.support_subset x) hlt
        exact ⟨faceInclusion K ⟨τ, hQ hτ⟩
          (mkStandardSimplex (coneBaseFinsupp x.val (x.val (Fin.last m)))
            hcoords.1 hcoords.2.1 hcoords.2.2),
          support_faceInclusion_mem hQ hτ _⟩
      have hf_eq_c (x : StandardSimplex face) (hlt : x.val (Fin.last m) < 1) :
          f (faceInclusion K' ⟨face, hσ⟩ x) = c (tMap x, qPoint x hlt) := by
        have hne1 : (faceInclusion K' ⟨face, hσ⟩ x).val (Fin.last m) ≠ 1 := by
          rw [faceInclusion_val]; exact hlt.ne
        by_cases h0 : (faceInclusion K' ⟨face, hσ⟩ x).val (Fin.last m) = 0
        · simp only [f, h0, zero_ne_one, ↓reduceDIte]
          have ht0 : tMap x = 0 := Subtype.ext (by simpa [tMap, faceInclusion_val] using h0)
          rw [ht0, hc_zero]
          congr 2; apply Subtype.ext; ext v
          have hx0 : x.val (Fin.last m) = 0 := by simpa [faceInclusion_val] using h0
          simp [qPoint, faceInclusion_val, hx0]
        · simp only [f, hne1, h0, ↓reduceDIte]
          congr 1
          refine Prod.ext (Subtype.ext (by simp [tMap, faceInclusion_val])) ?_
          apply Subtype.ext; apply Subtype.ext; ext v
          simp [qPoint, faceInclusion_val]
      refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
      by_cases hx₀ : x₀.val (Fin.last m) = 1
      · -- At the apex `x₀`, use compactness of `|Q|` and the generalized tube lemma.
        have hfx₀ : f (faceInclusion K' ⟨face, hσ⟩ x₀) = p₀ := by
          simp [f, faceInclusion_val, hx₀]
        rw [ContinuousAt, Function.comp_apply, hfx₀, tendsto_nhds]
        intro U hU hp₀U
        have hQcomp : IsCompact (univ : Set {y : Realization K // y.val.support ∈ Q}) := by
          have : CompactSpace {y : Realization K // y.val.support ∈ Q} :=
            isCompact_iff_compactSpace.mp (isClosed_setOf_support_mem hQ).isCompact
          exact isCompact_univ
        obtain ⟨V₁, V₂, hV₁open, _, h1V₁, hunivV₂, hprod⟩ :=
          generalized_tube_lemma (isCompact_singleton (x := (1 : unitInterval))) hQcomp
            (hU.preimage hc_cont)
            (by rintro ⟨t, y⟩ ⟨ht, _⟩
                have ht1 : t = 1 := mem_singleton_iff.mp ht
                rw [ht1, mem_preimage, hc_one y]
                exact hp₀U)
        have ht₀V₁ : tMap x₀ ∈ V₁ := by
          have : tMap x₀ = 1 := Subtype.ext hx₀
          rw [this]; exact h1V₁ rfl
        refine Filter.mem_of_superset ((hV₁open.preimage htMap_cont).mem_nhds ht₀V₁) fun x hx ↦ ?_
        by_cases hx1 : x.val (Fin.last m) = 1
        · change f (faceInclusion K' ⟨face, hσ⟩ x) ∈ U
          simp [f, faceInclusion_val, hx1, hp₀U]
        · have hlt : x.val (Fin.last m) < 1 := lt_of_le_of_ne (standardSimplex_le_one x _) hx1
          change f (faceInclusion K' ⟨face, hσ⟩ x) ∈ U
          rw [hf_eq_c x hlt]
          exact hprod ⟨hx, hunivV₂ (mem_univ _)⟩
      · -- Away from the apex, `x (Fin.last m) < 1` on an open neighbourhood.
        have hlt₀ : x₀.val (Fin.last m) < 1 := lt_of_le_of_ne (standardSimplex_le_one x₀ _) hx₀
        let O : Set (StandardSimplex face) := {x | x.val (Fin.last m) < 1}
        have hOopen : IsOpen O := isOpen_lt
          (continuous_standardSimplex_coord face (Fin.last m)) continuous_const
        let baseMap : O → StandardSimplex τ := fun x ↦ by
          have hcoords := coneBaseFinsupp_coords (StandardSimplex.nonneg x.val)
            (StandardSimplex.sum_eq_one x.val) (StandardSimplex.support_subset x.val) x.property
          exact mkStandardSimplex (coneBaseFinsupp x.val.val (x.val.val (Fin.last m)))
            hcoords.1 hcoords.2.1 hcoords.2.2
        have hbaseMap_cont : Continuous baseMap := by
          refine continuous_to_standardSimplex fun v ↦ ?_
          have hval : (fun x : O ↦ (baseMap x).val v) =
              fun x ↦ (1 - x.val.val (Fin.last m))⁻¹ * x.val.val (Fin.castSucc v) := rfl
          rw [hval]
          have hlast : Continuous fun x : O ↦ x.val.val (Fin.last m) :=
            (continuous_standardSimplex_coord face (Fin.last m)).comp continuous_subtypeVal
          have hcast : Continuous fun x : O ↦ x.val.val (Fin.castSucc v) :=
            (continuous_standardSimplex_coord face (Fin.castSucc v)).comp continuous_subtypeVal
          exact ((continuous_const.sub hlast).inv₀ fun x ↦ (sub_pos.mpr x.property).ne').mul hcast
        let hO : O → Y := fun x ↦
          c (tMap x.val, ⟨faceInclusion K ⟨τ, hQ hτ⟩ (baseMap x),
            support_faceInclusion_mem hQ hτ (baseMap x)⟩)
        have hhO_cont : Continuous hO :=
          hc_cont.comp ((htMap_cont.comp continuous_subtypeVal).prodMk
            (((continuous_faceInclusion K ⟨τ, hQ hτ⟩).comp hbaseMap_cont).subtype_mk _))
        have heqOn : ContinuousOn (f ∘ faceInclusion K' ⟨face, hσ⟩) O := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact hhO_cont.congr fun x ↦ (hf_eq_c x.val x.property).symm
        exact heqOn.continuousAt (hOopen.mem_nhds hlt₀)
  -- `f` maps into `A ∪ B`.
  have hf_mem (x : Realization K') : f x ∈ A ∪ B := by
    by_cases h1 : x.val (Fin.last m) = 1
    · simp only [f, h1, ↓reduceDIte]; exact Or.inr hp₀B
    · by_cases h0 : x.val (Fin.last m) = 0
      · simp only [f, h0, zero_ne_one, ↓reduceDIte]; exact Or.inl (Φ _).property
      · have hlt : x.val (Fin.last m) < 1 := lt_of_le_of_ne (Realization.le_one K' x _) h1
        have hpos : 0 < x.val (Fin.last m) :=
          lt_of_le_of_ne (Realization.nonneg K' x _) (Ne.symm h0)
        simp only [f, h1, h0, ↓reduceDIte]
        exact Or.inr (hc_mem _ hpos hlt _).1
  -- Injectivity of `f`.
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ hEq
    by_cases h11 : x₁.val (Fin.last m) = 1 <;> by_cases h12 : x₂.val (Fin.last m) = 1
    · exact ((Realization.eq_vertex_iff K' x₁ (Fin.last m)).mpr h11).trans
        ((Realization.eq_vertex_iff K' x₂ (Fin.last m)).mpr h12).symm
    · exfalso
      simp only [f, h11, h12, ↓reduceDIte] at hEq
      by_cases h02 : x₂.val (Fin.last m) = 0
      · simp only [h02, ↓reduceDIte] at hEq
        exact hp₀A (hEq ▸ (Φ _).property)
      · simp only [h02, ↓reduceDIte] at hEq
        have hlt2 : x₂.val (Fin.last m) < 1 := lt_of_le_of_ne (Realization.le_one K' x₂ _) h12
        have hpos2 : 0 < x₂.val (Fin.last m) :=
          lt_of_le_of_ne (Realization.nonneg K' x₂ _) (Ne.symm h02)
        exact (hc_mem _ hpos2 hlt2 _).2.2 hEq.symm
    · exfalso
      simp only [f, h11, h12, ↓reduceDIte] at hEq
      by_cases h01 : x₁.val (Fin.last m) = 0
      · simp only [h01, ↓reduceDIte] at hEq
        exact hp₀A (hEq.symm ▸ (Φ _).property)
      · simp only [h01, ↓reduceDIte] at hEq
        have hlt1 : x₁.val (Fin.last m) < 1 := lt_of_le_of_ne (Realization.le_one K' x₁ _) h11
        have hpos1 : 0 < x₁.val (Fin.last m) :=
          lt_of_le_of_ne (Realization.nonneg K' x₁ _) (Ne.symm h01)
        exact (hc_mem _ hpos1 hlt1 _).2.2 hEq
    · have hlt1 : x₁.val (Fin.last m) < 1 := lt_of_le_of_ne (Realization.le_one K' x₁ _) h11
      have hlt2 : x₂.val (Fin.last m) < 1 := lt_of_le_of_ne (Realization.le_one K' x₂ _) h12
      by_cases h01 : x₁.val (Fin.last m) = 0 <;> by_cases h02 : x₂.val (Fin.last m) = 0
      · simp only [f, h01, h02, zero_ne_one, ↓reduceDIte] at hEq
        have hy := Φ.injective (Subtype.ext hEq)
        apply Subtype.ext; ext w
        refine Fin.lastCases (h01.trans h02.symm) (fun v ↦ ?_) w
        have hv := congrArg (fun y : Realization K ↦ y.val v) hy
        simpa [coneBaseFinsupp_apply] using hv
      · exfalso
        simp only [f, h12, h01, h02, zero_ne_one, ↓reduceDIte] at hEq
        have hpos2 : 0 < x₂.val (Fin.last m) :=
          lt_of_le_of_ne (Realization.nonneg K' x₂ _) (Ne.symm h02)
        exact (hc_mem _ hpos2 hlt2 _).2.1 (hEq ▸ (Φ _).property)
      · exfalso
        simp only [f, h11, h01, h02, zero_ne_one, ↓reduceDIte] at hEq
        have hpos1 : 0 < x₁.val (Fin.last m) :=
          lt_of_le_of_ne (Realization.nonneg K' x₁ _) (Ne.symm h01)
        exact (hc_mem _ hpos1 hlt1 _).2.1 (hEq.symm ▸ (Φ _).property)
      · simp only [f, h11, h12, h01, h02, ↓reduceDIte] at hEq
        have hpos1 : 0 < x₁.val (Fin.last m) :=
          lt_of_le_of_ne (Realization.nonneg K' x₁ _) (Ne.symm h01)
        have hpos2 : 0 < x₂.val (Fin.last m) :=
          lt_of_le_of_ne (Realization.nonneg K' x₂ _) (Ne.symm h02)
        obtain ⟨hteq, hyeq⟩ := hc_inj _ _ hpos1 hlt1 hpos2 hlt2 _ _ hEq
        have ht : x₁.val (Fin.last m) = x₂.val (Fin.last m) := congrArg Subtype.val hteq
        apply Subtype.ext; ext w
        refine Fin.lastCases ht (fun v ↦ ?_) w
        have hv := congrArg (fun y : {y : Realization K // y.val.support ∈ Q} ↦ y.val.val v) hyeq
        simp only [coneBaseFinsupp_apply, ht] at hv
        exact mul_left_cancel₀ (inv_ne_zero (sub_pos.mpr hlt2).ne') hv
  -- Surjectivity of `f` onto `A ∪ B`.
  have hf_surj : ∀ z ∈ A ∪ B, ∃ x : Realization K', f x = z := by
    intro z hz
    by_cases hzA : z ∈ A
    · let y := Φ.symm ⟨z, hzA⟩
      refine ⟨attachConeOldPoint hQ y, ?_⟩
      have hnotin : Fin.last m ∉ Set.range (Fin.castSucc : Fin m → Fin (m + 1)) := by
        rintro ⟨v, hv⟩; exact Fin.castSucc_ne_last v hv
      have hlast0 : (attachConeOldPoint hQ y).val (Fin.last m) = 0 :=
        Finsupp.mapDomain_of_notMem_range y.val (Fin.last m) hnotin
      simp only [f, hlast0, zero_ne_one, ↓reduceDIte]
      have hy' : (⟨coneBaseFinsupp (attachConeOldPoint hQ y).val 0,
          by rw [← hlast0]; exact (hbase_mem _ (by rw [hlast0]; exact zero_lt_one)).1⟩ :
          Realization K) = y := by
        apply Subtype.ext; ext v
        rw [coneBaseFinsupp_apply, sub_zero, inv_one, one_mul]
        exact Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m) y.val v
      calc (Φ ⟨coneBaseFinsupp (attachConeOldPoint hQ y).val 0, _⟩ : Y)
          = (Φ y : Y) := congrArg (fun u : Realization K ↦ (Φ u : Y)) hy'
        _ = z := congrArg Subtype.val (Φ.apply_symm_apply ⟨z, hzA⟩)
    · have hzB : z ∈ B := hz.resolve_left hzA
      by_cases hzp : z = p₀
      · refine ⟨vertex K' (Fin.last m), ?_⟩
        have h1 : (vertex K' (Fin.last m)).val (Fin.last m) = 1 := by simp
        simp only [f, h1, ↓reduceDIte, hzp]
      · obtain ⟨t, ht0, ht1, y, hy⟩ := hc_surj z hzB hzA hzp
        refine ⟨attachConeJoinPoint hQ t y, ?_⟩
        have hnotin : Fin.last m ∉ Set.range (Fin.castSucc : Fin m → Fin (m + 1)) := by
          rintro ⟨v, hv⟩; exact Fin.castSucc_ne_last v hv
        have hlast : (attachConeJoinPoint hQ t y).val (Fin.last m) = (t : ℝ) := by
          simp [attachConeJoinPoint,
            Finsupp.mapDomain_of_notMem_range y.val.val (Fin.last m) hnotin]
        have hne1 : (attachConeJoinPoint hQ t y).val (Fin.last m) ≠ 1 := by rw [hlast]; exact ht1.ne
        have hne0 : (attachConeJoinPoint hQ t y).val (Fin.last m) ≠ 0 := by
          rw [hlast]; exact ht0.ne'
        simp only [f, hne1, hne0, ↓reduceDIte]
        convert hy using 1
        refine congrArg c (Prod.ext (Subtype.ext hlast) ?_)
        apply Subtype.ext; apply Subtype.ext; ext v
        rw [coneBaseFinsupp_apply, hlast]
        simp only [attachConeJoinPoint, add_apply, smul_apply, smul_eq_mul,
          Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m),
          Finsupp.single_eq_of_ne (Fin.castSucc_ne_last v), mul_zero, add_zero]
        rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr ht1).ne', one_mul]
  let fSub : Realization K' → ↥(A ∪ B) := fun x ↦ ⟨f x, hf_mem x⟩
  have hfSub_bij : Function.Bijective fSub :=
    ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨z, hz⟩ ↦ by
      obtain ⟨x, hx⟩ := hf_surj z hz
      exact ⟨x, Subtype.ext hx⟩⟩
  let Φ' : Realization K' ≃ₜ ↥(A ∪ B) :=
    (hf_cont.subtype_mk hf_mem).homeoOfEquivCompactToT2 (f := Equiv.ofBijective fSub hfSub_bij)
  refine ⟨Φ', ?_, ?_⟩
  · -- Old open simplices.
    intro τ hτ x hx
    have hlast0 : x.val (Fin.last m) = 0 := by
      refine Finsupp.notMem_support_iff.mp fun h ↦ ?_
      rw [hx] at h
      simp [Fin.castSucc_ne_last] at h
    have hlt : x.val (Fin.last m) < 1 := by rw [hlast0]; exact zero_lt_one
    let y : Realization K := ⟨coneBaseFinsupp x.val (x.val (Fin.last m)), (hbase_mem x hlt).1⟩
    refine ⟨y, ?_, ?_⟩
    · have hmap := support_coneBaseFinsupp (x := x.val) hlt
      rw [hx, Finset.erase_eq_of_notMem (by simp [Fin.castSucc_ne_last])] at hmap
      exact Finset.map_injective Fin.castSuccEmb hmap
    · change f x = (Φ y : Y)
      simp only [f, hlast0, zero_ne_one, ↓reduceDIte, y]
  · -- New open simplices containing `Fin.last m`.
    intro σ hσ hlast x hx
    have hne0 : x.val (Fin.last m) ≠ 0 := Finsupp.mem_support_iff.mp (hx ▸ hlast)
    by_cases h1 : x.val (Fin.last m) = 1
    · change f x ∈ B ∧ f x ∉ A
      simp only [f, h1, ↓reduceDIte]
      exact ⟨hp₀B, hp₀A⟩
    · have hlt : x.val (Fin.last m) < 1 := lt_of_le_of_ne (Realization.le_one K' x _) h1
      have hpos : 0 < x.val (Fin.last m) :=
        lt_of_le_of_ne (Realization.nonneg K' x _) (Ne.symm hne0)
      change f x ∈ B ∧ f x ∉ A
      simp only [f, h1, hne0, ↓reduceDIte]
      exact ⟨(hc_mem _ hpos hlt _).1, (hc_mem _ hpos hlt _).2.1⟩

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness for `attachCone` on the two-vertex complex `⊥` over `Fin 2`: the apex
singleton `{Fin.last 2}` belongs to `attachCone ⊥ ⊥ bot_le`, whereas the cone edge
`{Fin.last 2, Fin.castSucc 0}` over the excluded vertex `{0}` does not. -/
theorem attachCone_nontrivial_witness :
    let K : AbstractSimplicialComplex (Fin 2) := ⊥
    let Q : PreAbstractSimplicialComplex (Fin 2) := ⊥
    ({Fin.last 2} : Finset (Fin 3)) ∈ attachCone K Q bot_le ∧
    ({Fin.last 2, Fin.castSucc 0} : Finset (Fin 3)) ∉ attachCone K Q bot_le := by
  intro K Q
  refine ⟨(mem_attachCone_iff).mpr (Or.inr (Or.inl rfl)), fun hmem ↦ ?_⟩
  rcases (mem_attachCone_iff).mp hmem with ⟨τ, _, hEq⟩ | hEq | ⟨τ, hτ, _⟩
  · have hlast : Fin.last 2 ∈ τ.map Fin.castSuccEmb := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    simp at hlast
  · have h0 : Fin.castSucc (0 : Fin 2) ∈ ({Fin.last 2} : Finset (Fin 3)) := by
      rw [← hEq]; simp
    exact Fin.castSucc_ne_last (0 : Fin 2) (Finset.mem_singleton.mp h0)
  · exact hτ

/-- Non-vacuity witness for `simplexBarycenter` on `Fin 2`: the barycenter of
`Finset.univ : Finset (Fin 2)` has both coordinates equal to `2⁻¹` and is distinct from both
standard vertices. -/
theorem simplexBarycenter_finTwo_witness :
    let σ : Finset (Fin 2) := Finset.univ
    let b := simplexBarycenter (σ := σ) Finset.univ_nonempty
    b.val 0 = 2⁻¹ ∧ b.val 1 = 2⁻¹ ∧
      b.val ≠ Finsupp.single (0 : Fin 2) 1 ∧ b.val ≠ Finsupp.single (1 : Fin 2) 1 := by
  intro σ b
  have h0 : b.val 0 = (2 : ℝ)⁻¹ := by simp [b, σ]
  have h1 : b.val 1 = (2 : ℝ)⁻¹ := by simp [b, σ]
  refine ⟨h0, h1, fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · have h := congrArg (fun f : Fin 2 →₀ ℝ ↦ f 0) hEq
    rw [h0, Finsupp.single_eq_same] at h
    norm_num at h
  · have h := congrArg (fun f : Fin 2 →₀ ℝ ↦ f 1) hEq
    rw [h1, Finsupp.single_eq_same] at h
    norm_num at h

end AlgebraicGeometry
