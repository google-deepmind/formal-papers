module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonSymmetricCoding

import PaperLib.Combinatorics.Hypergraph.HypergraphonBitNoise
import PaperLib.Combinatorics.HypergraphRegularity.ProductRemoval
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Permutation Transport and Symmetric Bit Families on Loeb Spaces

This module develops coordinate-permutation transport on Loeb ultraproduct spaces
`LoebSpace n s` (`1 ≤ s`, `n m → ∞`) and constructs permutation-symmetric dyadic bit families
`SymmBitFamily n s`:

1. **Coordinate-permutation transport (`permLoeb`, `permLoeb_refl`, `permLoeb_mul`,
   `measurable_permLoeb`, `measurePreserving_permLoeb`, `loebLower_comap_permLoeb`,
   `symmCodeRV_permLoeb`, `symmCodeRV_sub_permLoeb`)**:
   lifts permutations `σ : Equiv.Perm (Fin s)` to measure-preserving automorphisms of
   `LoebSpace n s` that preserve the lower sub-coordinate `σ`-algebra `loebLower n s (FullIdx s)`
   and act equivariantly on `symmCodeRV`.
2. **Symmetric bit-family approximation (`exists_symmBitFamily_of_perm_inv`)**:
   packages any `loebSub n s (FullIdx s)`-measurable, `Equiv.Perm (Fin s)`-invariant `[0, 1)`-valued
   random variable into a `SymmBitFamily n s` via internal symmetric-difference approximation on
   the strictly monotone chamber `monoFin (n m) s` and Borel–Cantelli summability.
3. **Symmetric independent uniform noise (`exists_perm_inv_indep_uniform`)**:
   constructs a `loebSub n s (FullIdx s)`-measurable, `Equiv.Perm (Fin s)`-invariant uniform
   random variable `W : LoebSpace n s → ℝ` independent of `loebLower n s (FullIdx s)` joined
   with a countable permutation-invariant internal family by stitching chamber-shifted noise
   variables across the `s!` simplicial chambers.

## Main declarations

* `UniformHypergraphon.permLoeb`
* `UniformHypergraphon.permLoeb_refl`
* `UniformHypergraphon.permLoeb_mul`
* `UniformHypergraphon.measurable_permLoeb`
* `UniformHypergraphon.measurePreserving_permLoeb`
* `UniformHypergraphon.loebLower_comap_permLoeb`
* `UniformHypergraphon.symmCodeRV_permLoeb`
* `UniformHypergraphon.symmCodeRV_sub_permLoeb`
* `UniformHypergraphon.exists_symmBitFamily_of_perm_inv`
* `UniformHypergraphon.exists_perm_inv_indep_uniform`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped Topology ENNReal NNReal

namespace UniformHypergraphon

open PaperLib.UniformHypergraphon

/-! ### Permutation transport on Loeb spaces and symmetric bit approximation -/

section PermTransport

/-- Coordinate-permutation action of `σ : Equiv.Perm (Fin s)` on the Loeb ultraproduct space
`LoebSpace n s`. -/
def permLoeb {n : ℕ → ℕ} {s : ℕ} (σ : Equiv.Perm (Fin s))
    (x : LoebSpace n s) : LoebSpace n s :=
  reindexLoeb σ.toEmbedding x

@[simp]
lemma permLoeb_refl {n : ℕ → ℕ} {s : ℕ} (x : LoebSpace n s) :
    permLoeb (Equiv.refl (Fin s)) x = x :=
  reindexLoeb_refl x

lemma permLoeb_mul {n : ℕ → ℕ} {s : ℕ} (σ τ : Equiv.Perm (Fin s))
    (x : LoebSpace n s) :
    permLoeb (σ * τ) x = permLoeb τ (permLoeb σ x) :=
  reindexLoeb_comp σ.toEmbedding τ.toEmbedding x

private lemma internalSet_congr_set {n : ℕ → ℕ} {k : ℕ} {S₁ S₂ : Finset (Fin k)} (h : S₁ = S₂)
    (C₁ : ∀ m, Finset (S₁ → Fin (n m))) (C₂ : ∀ m, Finset (S₂ → Fin (n m)))
    (hC : ∀ m (u : S₁ → Fin (n m)), u ∈ C₁ m ↔ (fun v : S₂ ↦ u ⟨v.val, h ▸ v.property⟩) ∈ C₂ m) :
    internalSet (n := n) S₁ C₁ = internalSet (n := n) S₂ C₂ := by
  subst h; congr 1; funext m; ext u; exact hC m u

private lemma permLoeb_preimage_internalSet {n : ℕ → ℕ} {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (T : Finset (Fin s)) (C : ∀ m, Finset (T → Fin (n m))) :
    permLoeb σ ⁻¹' internalSet T C =
      internalSet (mapEmb σ.toEmbedding T) (mapCEmb σ.toEmbedding T C) := by
  change reindexLoeb σ.toEmbedding ⁻¹' internalSet T C = _
  rw [reindexLoeb_preimage_internalSet σ.toEmbedding T C]
  refine internalSet_congr_set rfl _ _ fun m u ↦ ?_
  rw [mapCEmb_def]
  constructor
  · intro hu
    rcases Finset.mem_map.mp hu with ⟨v, hv, hEq⟩
    refine Finset.mem_map.mpr ⟨v, hv, funext fun w ↦ ?_⟩
    have h1 : v ⟨(Finset.mem_map.mp w.property).choose,
        (Finset.mem_map.mp w.property).choose_spec.1⟩ = u w :=
      congrFun hEq w
    change v ((equivMapEmb σ.toEmbedding T).symm w) = u w
    have hidx : (⟨(Finset.mem_map.mp w.property).choose,
        (Finset.mem_map.mp w.property).choose_spec.1⟩ : T) =
        (equivMapEmb σ.toEmbedding T).symm w := by
      apply Subtype.ext; apply σ.injective
      exact (Finset.mem_map.mp w.property).choose_spec.2.trans
        (congrArg Subtype.val ((equivMapEmb σ.toEmbedding T).apply_symm_apply w)).symm
    rw [← hidx]; exact h1
  · intro hu
    rcases Finset.mem_map.mp hu with ⟨v, hv, hEq⟩
    refine Finset.mem_map.mpr ⟨v, hv, funext fun w ↦ ?_⟩
    have h1 : v ((equivMapEmb σ.toEmbedding T).symm w) = u w := congrFun hEq w
    change v ⟨(Finset.mem_map.mp w.property).choose,
      (Finset.mem_map.mp w.property).choose_spec.1⟩ = u w
    have hidx : (⟨(Finset.mem_map.mp w.property).choose,
        (Finset.mem_map.mp w.property).choose_spec.1⟩ : T) =
        (equivMapEmb σ.toEmbedding T).symm w := by
      apply Subtype.ext; apply σ.injective
      exact (Finset.mem_map.mp w.property).choose_spec.2.trans
        (congrArg Subtype.val ((equivMapEmb σ.toEmbedding T).apply_symm_apply w)).symm
    rw [hidx]; exact h1

private lemma measurable_permLoeb_sub {n : ℕ → ℕ} {s : ℕ} (σ : Equiv.Perm (Fin s))
    (T : Finset (Fin s)) :
    Measurable[loebSub n s (mapEmb σ.toEmbedding T), loebSub n s T] (permLoeb σ) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map, loebSub_eq]
  refine MeasurableSpace.generateFrom_le fun E hE ↦ ?_
  rcases mem_internalAlgebra_iff.mp hE with ⟨C, rfl⟩
  change MeasurableSet[loebSub n s (mapEmb σ.toEmbedding T)] (permLoeb σ ⁻¹' internalSet T C)
  rw [permLoeb_preimage_internalSet]
  exact measurableSet_loebSub_internalSet _ _

/-- Coordinate permutation `permLoeb σ` is measurable on `LoebSpace n s`. -/
lemma measurable_permLoeb {n : ℕ → ℕ} {s : ℕ} (σ : Equiv.Perm (Fin s)) :
    Measurable (permLoeb (n := n) σ) :=
  (measurable_permLoeb_sub σ (FullIdx s)).mono
    (loebSub_le n s _)
    (by rw [FullIdx_def, loebSub_univ])

/-- Coordinate permutation `permLoeb σ` preserves the Loeb probability measure
`loebMeasure n hn s`. -/
lemma measurePreserving_permLoeb {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) :
    MeasurePreserving (permLoeb (n := n) σ) (loebMeasure n hn s) (loebMeasure n hn s) := by
  refine ⟨measurable_permLoeb σ, ?_⟩
  let μs := loebMeasure n hn s
  have hpi_sys : IsPiSystem
      {E : Set (LoebSpace n s) |
        ∃ (T : Finset (Fin s)) (C : ∀ m, Finset (T → Fin (n m))), E = internalSet T C} := by
    rintro _ ⟨T₁, C₁, rfl⟩ _ ⟨T₂, C₂, rfl⟩ _
    refine ⟨T₁ ∪ T₂, fun m ↦ liftFinset Finset.subset_union_left (C₁ m) ∩
      liftFinset Finset.subset_union_right (C₂ m), ?_⟩
    rw [← internalSet_lift (n := n) (S := T₁) (T := T₁ ∪ T₂) Finset.subset_union_left,
      ← internalSet_lift (n := n) (S := T₂) (T := T₁ ∪ T₂) Finset.subset_union_right,
      ← internalSet_inter]
  refine ext_of_generate_finite _ (instMeasurableSpaceLoebSpace_eq_generateFrom n s) hpi_sys
    (fun E hE ↦ ?_) (by simp)
  rcases hE with ⟨T, C, rfl⟩
  rw [Measure.map_apply (measurable_permLoeb σ)
      (loebSub_le n s T _ (measurableSet_loebSub_internalSet _ _)),
    permLoeb_preimage_internalSet]
  have hreal : μs.real (internalSet (mapEmb σ.toEmbedding T) (mapCEmb σ.toEmbedding T C)) =
      μs.real (internalSet T C) := by
    rw [loebMeasure_real_internalSet, loebMeasure_real_internalSet]
    congr 1; funext m
    rw [card_mapEmb, mapCEmb_def, Finset.card_map]
  have htop1 := measure_ne_top μs (internalSet (mapEmb σ.toEmbedding T) (mapCEmb σ.toEmbedding T C))
  have htop2 := measure_ne_top μs (internalSet T C)
  exact (ENNReal.toReal_eq_toReal_iff' htop1 htop2).mp hreal

private lemma fullIdx_orderIso_val {s : ℕ} (a : Fin s) :
    ((FullIdx s).orderIsoOfFin (card_fullIdx s) a).val = a := by
  let e : Fin s ≃o Fin s :=
    ((FullIdx s).orderIsoOfFin (card_fullIdx s)).trans
      ⟨Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _, Iff.rfl⟩
  exact congrArg (fun f : Fin s ≃o Fin s ↦ f a) (Subsingleton.elim e (OrderIso.refl (Fin s)))

private lemma fullIdx_orderIso_symm_val {s : ℕ} (w : FullIdx s) :
    ((FullIdx s).orderIsoOfFin (card_fullIdx s)).symm w = w.val := by
  apply ((FullIdx s).orderIsoOfFin (card_fullIdx s)).injective
  apply Subtype.ext
  rw [((FullIdx s).orderIsoOfFin (card_fullIdx s)).apply_symm_apply]
  exact (fullIdx_orderIso_val w.val).symm

/-- Permutation invariance of top-level `symmCodeRV` under `permLoeb`. -/
lemma symmCodeRV_permLoeb {n : ℕ → ℕ} {s : ℕ}
    (𝒞 : ℕ → ∀ m, Finset (FullTuple (n m) s)) (h𝒞 : ∀ j, IsSymmTupleSet (𝒞 j))
    (σ : Equiv.Perm (Fin s)) (x : LoebSpace n s) :
    symmCodeRV 𝒞 (FullIdx s) (card_fullIdx s) (permLoeb σ x) =
      symmCodeRV 𝒞 (FullIdx s) (card_fullIdx s) x := by
  let φ : Fin s ≃ (Finset.univ : Finset (Fin s)) :=
    σ.trans (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _).symm
  have hι : equivEmb φ = σ.toEmbedding := by ext i; simp [equivEmb_def, φ]
  have h1 := symmCodeRV_emb_eq φ (FullIdx s) (card_fullIdx s) 𝒞 h𝒞 x
  rw [symmCodeRV_apply]
  have hpre : (fun j ↦ permLoeb σ x ∈ internalSet (FullIdx s)
      (fun m ↦ pullFinset (card_fullIdx s) (𝒞 j m))) =
      (fun j ↦ x ∈ internalSet (mapEmb (equivEmb φ) (FullIdx s))
        (mapCEmb (equivEmb φ) (FullIdx s)
          (fun m ↦ pullFinset (card_fullIdx s) (𝒞 j m)))) := by
    funext j; apply propext
    rw [← Set.mem_preimage, permLoeb_preimage_internalSet, hι]
  rw [hpre, h1]
  have hfull : mapEmb (equivEmb φ) (FullIdx s) = FullIdx s := by
    ext i; simp [FullIdx_def]
  have hfn : ∀ (S : Finset (Fin s)) (hS : #S = s),
      S = FullIdx s → symmCodeRV 𝒞 S hS x = symmCodeRV 𝒞 (FullIdx s) (card_fullIdx s) x := by
    intro S _ hEq; subst hEq; rfl
  exact hfn _ _ hfull

/-- Permutation equivariance of lower-level `symmCodeRV` under `permLoeb`. -/
lemma symmCodeRV_sub_permLoeb {n : ℕ → ℕ} {s : ℕ}
    {𝒞 : ∀ r : ℕ, 1 ≤ r → r ≤ s - 1 → ℕ → ∀ m, Finset (FullTuple (n m) r)}
    (h𝒞 : ∀ r hr1 hr2 j, IsSymmTupleSet (𝒞 r hr1 hr2 j))
    (σ : Equiv.Perm (Fin s)) (c : subIdx (r := s) (FullIdx s)) (x : LoebSpace n s) :
    symmCodeRV (𝒞 #c.val.val (Finset.card_pos.mpr c.val.property.1)
        (by have := c.val.property.2; omega))
      c.val.val rfl (permLoeb σ x) =
    symmCodeRV (𝒞 #(mapEmb σ.toEmbedding c.val.val)
      (by rw [card_mapEmb]; exact Finset.card_pos.mpr c.val.property.1)
      (by rw [card_mapEmb]; have := c.val.property.2; omega))
      (mapEmb σ.toEmbedding c.val.val) rfl x := by
  let φ : Fin s ≃ (Finset.univ : Finset (Fin s)) :=
    σ.trans (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _).symm
  have hι : equivEmb φ = σ.toEmbedding := by ext i; simp [equivEmb_def, φ]
  have h1 := symmCodeRV_emb_eq φ c.val.val rfl
    (𝒞 #c.val.val (Finset.card_pos.mpr c.val.property.1)
      (by have := c.val.property.2; omega))
    (h𝒞 _ _ _) x
  rw [symmCodeRV_apply]
  have hpre : (fun j ↦ permLoeb σ x ∈ internalSet c.val.val
      (fun m ↦ pullFinset rfl
        (𝒞 #c.val.val (Finset.card_pos.mpr c.val.property.1)
          (by have := c.val.property.2; omega) j m))) =
      (fun j ↦ x ∈ internalSet (mapEmb (equivEmb φ) c.val.val)
        (mapCEmb (equivEmb φ) c.val.val (fun m ↦ pullFinset rfl
          (𝒞 #c.val.val (Finset.card_pos.mpr c.val.property.1)
            (by have := c.val.property.2; omega) j m)))) := by
    funext j; apply propext
    rw [← Set.mem_preimage, permLoeb_preimage_internalSet, hι]
  rw [hpre, h1]
  have hfn : ∀ (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₁' : k₁ ≤ s - 1)
      (hk₂ : 1 ≤ k₂) (hk₂' : k₂ ≤ s - 1)
      (S₁ S₂ : Finset (Fin s)) (hS₁ : #S₁ = k₁) (hS₂ : #S₂ = k₂),
      k₁ = k₂ → S₁ = S₂ →
      symmCodeRV (𝒞 k₁ hk₁ hk₁') S₁ hS₁ x =
      symmCodeRV (𝒞 k₂ hk₂ hk₂') S₂ hS₂ x := by
    intro k₁ k₂ _ _ _ _ S₁ S₂ _ _ hkEq hSEq
    subst hkEq; subst hSEq; rfl
  exact hfn #c.val.val #(mapEmb σ.toEmbedding c.val.val)
    (Finset.card_pos.mpr c.val.property.1) (by have := c.val.property.2; omega)
    (by rw [card_mapEmb]; exact Finset.card_pos.mpr c.val.property.1)
    (by rw [card_mapEmb]; have := c.val.property.2; omega)
    (mapEmb (equivEmb φ) c.val.val) (mapEmb σ.toEmbedding c.val.val)
    (card_mapEmb _ _) rfl (card_mapEmb _ _).symm (by rw [hι])

/-- Coordinate permutation `permLoeb σ` preserves `loebLower n s (FullIdx s)`. -/
lemma loebLower_comap_permLoeb {n : ℕ → ℕ} {s : ℕ} (σ : Equiv.Perm (Fin s)) :
    MeasurableSpace.comap (permLoeb (n := n) σ) (loebLower n s (FullIdx s)) =
      loebLower n s (FullIdx s) := by
  refine le_antisymm ?_ ?_
  · rw [MeasurableSpace.comap_le_iff_le_map, loebLower_eq n s (FullIdx s)]
    refine iSup₂_le fun T hT ↦ ?_
    rw [← MeasurableSpace.comap_le_iff_le_map, ← loebLower_eq n s (FullIdx s)]
    have hT_ssub : T ⊂ FullIdx s := Finset.mem_ssubsets.mp hT
    have hsub : mapEmb σ.toEmbedding T ⊂ FullIdx s := by
      rw [Finset.ssubset_iff_subset_ne] at hT_ssub ⊢
      refine ⟨fun x _ ↦ Finset.mem_univ x, fun hEq ↦ hT_ssub.2 ?_⟩
      ext i; simp only [FullIdx_def, Finset.mem_univ, iff_true]
      have hmem : σ i ∈ mapEmb σ.toEmbedding T := hEq ▸ Finset.mem_univ (σ i)
      rcases Finset.mem_map.mp hmem with ⟨j, hj, hji⟩
      exact σ.injective hji ▸ hj
    exact (measurable_permLoeb_sub σ T).comap_le.trans (loebSub_le_loebLower hsub)
  · rw [loebLower_eq n s (FullIdx s)]
    refine iSup₂_le fun T hT ↦ ?_
    have hT_ssub : T ⊂ FullIdx s := Finset.mem_ssubsets.mp hT
    have hpre : mapEmb σ⁻¹.toEmbedding T ⊂ FullIdx s := by
      rw [Finset.ssubset_iff_subset_ne] at hT_ssub ⊢
      refine ⟨fun x _ ↦ Finset.mem_univ x, fun hEq ↦ hT_ssub.2 ?_⟩
      ext i; simp only [FullIdx_def, Finset.mem_univ, iff_true]
      have hmem : σ⁻¹ i ∈ mapEmb σ⁻¹.toEmbedding T := hEq ▸ Finset.mem_univ (σ⁻¹ i)
      rcases Finset.mem_map.mp hmem with ⟨j, hj, hji⟩
      exact σ⁻¹.injective hji ▸ hj
    have hle : loebSub n s T ≤
        MeasurableSpace.comap (permLoeb σ) (loebSub n s (mapEmb σ⁻¹.toEmbedding T)) := by
      rw [loebSub_eq]; refine MeasurableSpace.generateFrom_le fun E hE ↦ ?_
      rcases mem_internalAlgebra_iff.mp hE with ⟨C, rfl⟩
      have hfn_eq : permLoeb (n := n) σ⁻¹ ∘ permLoeb σ = id := funext fun x ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [← permLoeb_mul, mul_inv_cancel]
        exact permLoeb_refl x
      have hC_eq : internalSet T C = permLoeb σ ⁻¹' internalSet (mapEmb σ⁻¹.toEmbedding T)
          (mapCEmb σ⁻¹.toEmbedding T C) := by
        rw [← permLoeb_preimage_internalSet σ⁻¹ T C, ← Set.preimage_comp, hfn_eq, Set.preimage_id]
      rw [hC_eq]
      exact ⟨_, measurableSet_loebSub_internalSet _ _, rfl⟩
    rw [← loebLower_eq n s (FullIdx s)]
    exact hle.trans (MeasurableSpace.comap_mono (loebSub_le_loebLower hpre))

end PermTransport

/-! ### Permutation action on chambers and invariant independent uniform noise -/

section ChamberAction

private lemma mem_chamberC_full_iff {n : ℕ → ℕ} {s : ℕ} (σ : Equiv.Perm (Fin s))
    (m : ℕ) (u : FullTuple (n m) s) :
    u ∈ chamberC (n := n) (FullIdx s) (card_fullIdx s) σ m ↔
      permFullTuple σ u ∈ monoFin (n m) s := by
  simp only [chamberC_def, pullOrd_def, Finset.mem_map, Finset.mem_image]
  refine ⟨?_, fun hu ↦ ⟨permFullTuple σ⁻¹ (permFullTuple σ u),
    ⟨permFullTuple σ u, hu, rfl⟩, funext fun w ↦ ?_⟩⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hEq⟩
    have ha_eq : permFullTuple σ u = a := funext fun w ↦ by
      have h1 := congrFun hEq ⟨σ w.val, Finset.mem_univ _⟩
      change permFullTuple σ⁻¹ a
        ⟨((FullIdx s).orderIsoOfFin (card_fullIdx s)).symm ⟨σ w.val, Finset.mem_univ _⟩, _⟩ =
        u ⟨σ w.val, Finset.mem_univ _⟩ at h1
      rw [fullIdx_orderIso_symm_val, permFullTuple_apply, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply] at h1
      exact h1.symm
    rwa [ha_eq]
  · change permFullTuple σ⁻¹ (permFullTuple σ u)
      ⟨((FullIdx s).orderIsoOfFin (card_fullIdx s)).symm w, _⟩ = u w
    rw [fullIdx_orderIso_symm_val, permFullTuple_apply, permFullTuple_apply,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply]

private lemma chamberSet_full_one {n : ℕ → ℕ} {s : ℕ} :
    chamberSet (n := n) (FullIdx s) (card_fullIdx s) 1 =
      internalSet (FullIdx s) (fun m ↦ monoFin (n m) s) := by
  rw [chamberSet_def]
  refine internalSet_congr_set rfl _ _ fun m u ↦ ?_
  rw [mem_chamberC_full_iff]
  have h1 : permFullTuple (1 : Equiv.Perm (Fin s)) u = u := funext fun i ↦ rfl
  rw [h1]

private lemma permLoeb_preimage_chamberSet {n : ℕ → ℕ} {s : ℕ}
    (τ σ : Equiv.Perm (Fin s)) :
    permLoeb (n := n) τ ⁻¹' chamberSet (FullIdx s) (card_fullIdx s) σ =
      chamberSet (FullIdx s) (card_fullIdx s) (τ * σ) := by
  rw [chamberSet_def, chamberSet_def, permLoeb_preimage_internalSet]
  have hfull : mapEmb τ.toEmbedding (FullIdx s) = FullIdx s := by
    ext i; simp [FullIdx_def]
  refine internalSet_congr_set hfull _ _ fun m u ↦ ?_
  simp only [mapCEmb_def, Finset.mem_map, Equiv.coe_toEmbedding]
  have hperm_eq : ∀ v : FullTuple (n m) s,
      (v ∈ chamberC (FullIdx s) (card_fullIdx s) σ m ∧
        (Equiv.arrowCongr (equivMapEmb τ.toEmbedding (FullIdx s)) (Equiv.refl (Fin (n m)))) v = u) ↔
      (v = (fun t : FullIdx s ↦ u ⟨τ t.val, hfull.symm ▸ Finset.mem_univ (τ t.val)⟩) ∧
        permFullTuple σ v ∈ monoFin (n m) s) := fun v ↦ by
    rw [mem_chamberC_full_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨funext fun t ↦ ?_, h1⟩, fun ⟨hv, h1⟩ ↦ ⟨h1, funext fun w ↦ ?_⟩⟩
    · have h3 := congrFun h2 ((equivMapEmb τ.toEmbedding (FullIdx s)) t)
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq,
        Equiv.symm_apply_apply] at h3
      exact h3
    · rw [hv]
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
      congr 1; apply Subtype.ext
      exact congrArg Subtype.val ((equivMapEmb τ.toEmbedding (FullIdx s)).apply_symm_apply w)
  simp_rw [hperm_eq]
  rw [exists_eq_left, mem_chamberC_full_iff]
  have hcomp : permFullTuple σ
      (fun t : FullIdx s ↦ u ⟨τ t.val, hfull.symm ▸ Finset.mem_univ (τ t.val)⟩) =
      permFullTuple (τ * σ) (fun w : FullIdx s ↦ u ⟨w.val, hfull.symm ▸ w.property⟩) :=
    funext fun i ↦ rfl
  rw [hcomp]

private lemma disjoint_chamberSet_full {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {s : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin s)} (hne : σ₁ ≠ σ₂) :
    Disjoint (chamberSet (n := n) (FullIdx s) (card_fullIdx s) σ₁)
      (chamberSet (n := n) (FullIdx s) (card_fullIdx s) σ₂) := by
  rw [Set.disjoint_iff_inter_eq_empty, chamberSet_def, chamberSet_def, internalSet_inter]
  refine (internalSet_eq_empty_iff hn (FullIdx s) _).mpr (Eventually.of_forall fun m ↦ ?_)
  ext u
  simp only [Finset.mem_inter, mem_chamberC_full_iff, Finset.notMem_empty, iff_false, not_and]
  intro hu1 hu2
  rw [mem_monoFin_iff] at hu1 hu2
  have h1 : StrictMono (fun i : Fin s ↦ u ⟨σ₁ i, Finset.mem_univ _⟩) := hu1
  have h2 : StrictMono (fun i : Fin s ↦ u ⟨σ₂ i, Finset.mem_univ _⟩) := hu2
  have h12 : StrictMono (fun a : Fin s ↦ σ₂⁻¹ (σ₁ a)) := fun a b hab ↦ by
    have hlt : u ⟨σ₁ a, Finset.mem_univ _⟩ < u ⟨σ₁ b, Finset.mem_univ _⟩ := h1 hab
    have ha : σ₂ (σ₂⁻¹ (σ₁ a)) = σ₁ a := Equiv.apply_symm_apply σ₂ (σ₁ a)
    have hb : σ₂ (σ₂⁻¹ (σ₁ b)) = σ₁ b := Equiv.apply_symm_apply σ₂ (σ₁ b)
    have hlt' : u ⟨σ₂ (σ₂⁻¹ (σ₁ a)), Finset.mem_univ _⟩ <
        u ⟨σ₂ (σ₂⁻¹ (σ₁ b)), Finset.mem_univ _⟩ := by
      rw [ha, hb]; exact hlt
    exact h2.lt_iff_lt.mp hlt'
  let eIso : Fin s ≃o Fin s :=
    { toEquiv := σ₂⁻¹ * σ₁
      map_rel_iff' := h12.le_iff_le }
  have h1_eq : σ₂⁻¹ * σ₁ = 1 :=
    Equiv.ext fun a ↦
      congrArg (fun f : Fin s ≃o Fin s ↦ f a) (Subsingleton.elim eIso (OrderIso.refl (Fin s)))
  exact hne (inv_mul_eq_one.mp h1_eq).symm

/-- Any `loebSub n s (FullIdx s)`-measurable, `Equiv.Perm (Fin s)`-invariant `[0, 1)`-valued
random variable `U` on `LoebSpace n s` is represented almost surely by a `SymmBitFamily n s`. -/
lemma exists_symmBitFamily_of_perm_inv {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {s : ℕ} (U : LoebSpace n s → ℝ)
    (hU_meas : Measurable[loebSub n s (FullIdx s)] U)
    (hU_ico : ∀ᵐ x ∂(loebMeasure n hn s), U x ∈ Set.Ico (0 : ℝ) 1)
    (hU_perm : ∀ (σ : Equiv.Perm (Fin s)) (x : LoebSpace n s), U (permLoeb σ x) = U x) :
    ∃ β : SymmBitFamily n s,
      β.toRV (card_fullIdx s) =ᵐ[loebMeasure n hn s] U := by
  classical
  let μs := loebMeasure n hn s
  let P := Equiv.Perm (Fin s)
  let D : ℕ → Set (LoebSpace n s) := fun j ↦
    {x : LoebSpace n s | (1 / 2 : ℝ) ≤ Int.fract ((2 : ℝ) ^ j * U x)}
  have hD_meas : ∀ j : ℕ, MeasurableSet[loebSub n s (FullIdx s)] (D j) := fun j ↦ by
    have hmul : Measurable[loebSub n s (FullIdx s)] (fun x ↦ (2 : ℝ) ^ j * U x) :=
      measurable_const.mul hU_meas
    have heq : D j = ⋃ k : ℤ,
        ({x | (k : ℝ) + 1 / 2 ≤ (2 : ℝ) ^ j * U x} ∩
          {x | (2 : ℝ) ^ j * U x < (k : ℝ) + 1}) := by
      ext x
      simp only [D, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hx
        refine ⟨⌊(2 : ℝ) ^ j * U x⌋, ?_, ?_⟩
        · have h1 := Int.floor_add_fract ((2 : ℝ) ^ j * U x)
          linarith
        · have h1 := Int.floor_add_fract ((2 : ℝ) ^ j * U x)
          have h2 := Int.fract_lt_one ((2 : ℝ) ^ j * U x)
          linarith
      · rintro ⟨k, hk1, hk2⟩
        have hfl : ⌊(2 : ℝ) ^ j * U x⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        rw [Int.fract, hfl]
        linarith
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (hmul measurableSet_Ici).inter (hmul measurableSet_Iio)
  have hD_perm : ∀ (j : ℕ) (σ : P), permLoeb σ ⁻¹' D j = D j := fun j σ ↦ by
    ext x; simp [D, hU_perm σ x]
  have hC_ex : ∀ (j l : ℕ), ∃ C : ∀ m, Finset (FullIdx s → Fin (n m)),
      μs.real (D j \ internalSet (FullIdx s) C) +
        μs.real (internalSet (FullIdx s) C \ D j) < (2⁻¹ : ℝ) ^ (l + 1) := fun j l ↦
    exists_internal_symmDiff_lt hn (FullIdx s) (hD_meas j) (by positivity)
  choose C hC using hC_ex
  let β : SymmBitFamily n s :=
    { approx := fun j l ↦ symmFin (C j l)
      symm := fun j l ↦ isSymmTupleSet_symmFin (C j l) }
  let Sjl : ℕ → ℕ → Set (LoebSpace n s) := fun j l ↦
    internalSet (FullIdx s) (fun m ↦ pullFinset (card_fullIdx s) (β.approx j l m))
  let Ms : Set (LoebSpace n s) := internalSet (FullIdx s) (fun m ↦ monoFin (n m) s)
  let Ch : P → Set (LoebSpace n s) := fun σ ↦ chamberSet (FullIdx s) (card_fullIdx s) σ
  have hSjl_symmFin : ∀ (j l : ℕ), Sjl j l = internalSet (FullIdx s) (symmFin (C j l)) :=
    fun j l ↦ by
      refine internalSet_congr_set rfl _ _ fun m u ↦ ?_
      let e₀ : FullIdx s ≃ Fin s :=
        { toFun := fun i ↦ i.val, invFun := fun a ↦ ⟨a, Finset.mem_univ a⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      let φ : FullIdx s ≃ Fin s :=
        Fintype.equivFinOfCardEq ((Fintype.card_coe (FullIdx s)).trans (card_fullIdx s))
      let π₀ : P := e₀.symm.trans φ
      simp only [mem_pullFinset_iff]
      have htuple : (fun i : FullIdx s ↦ u (φ.symm i.val)) = permFullTuple π₀⁻¹ u :=
        funext fun i ↦ by
        simp only [permFullTuple_apply, Equiv.Perm.inv_def, π₀, e₀, φ]
        rfl
      rw [htuple]
      exact isSymmTupleSet_symmFin (C j l) m π₀⁻¹ u
  have hSjl_perm : ∀ (j l : ℕ) (σ : P), permLoeb σ ⁻¹' Sjl j l = Sjl j l := fun j l σ ↦ by
    rw [hSjl_symmFin j l, permLoeb_preimage_internalSet]
    have hfull : mapEmb σ.toEmbedding (FullIdx s) = FullIdx s := by
      ext i; simp [FullIdx_def]
    refine internalSet_congr_set hfull _ _ fun m u ↦ ?_
    simp only [mapCEmb_def, Finset.mem_map, Equiv.coe_toEmbedding]
    have hperm_eq : ∀ v : FullTuple (n m) s,
        (v ∈ symmFin (C j l) m ∧
          (Equiv.arrowCongr (equivMapEmb σ.toEmbedding (FullIdx s))
            (Equiv.refl (Fin (n m)))) v = u) ↔
        (v = (fun t : FullIdx s ↦ u ⟨σ t.val, hfull.symm ▸ Finset.mem_univ (σ t.val)⟩) ∧
          v ∈ symmFin (C j l) m) := fun v ↦ by
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨funext fun t ↦ ?_, h1⟩, fun ⟨hv, h1⟩ ↦ ⟨h1, funext fun w ↦ ?_⟩⟩
      · have h3 := congrFun h2 ((equivMapEmb σ.toEmbedding (FullIdx s)) t)
        simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq,
          Equiv.symm_apply_apply] at h3
        exact h3
      · rw [hv]
        simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
        congr 1; apply Subtype.ext
        exact congrArg Subtype.val ((equivMapEmb σ.toEmbedding (FullIdx s)).apply_symm_apply w)
    simp_rw [hperm_eq]
    rw [exists_eq_left]
    have hcomp : (fun t : FullIdx s ↦ u ⟨σ t.val, hfull.symm ▸ Finset.mem_univ (σ t.val)⟩) =
        permFullTuple σ (fun w : FullIdx s ↦ u ⟨w.val, hfull.symm ▸ w.property⟩) :=
      funext fun i ↦ rfl
    rw [hcomp]
    exact isSymmTupleSet_symmFin (C j l) m σ _
  have hSjl_inter_Ms : ∀ (j l : ℕ),
      Sjl j l ∩ Ms = internalSet (FullIdx s) (C j l) ∩ Ms := fun j l ↦ by
    rw [hSjl_symmFin j l, internalSet_inter, internalSet_inter]
    refine internalSet_congr_set rfl _ _ fun m u ↦ ?_
    have h := Finset.ext_iff.mp (symmFin_inter_monoFin (C j l) m) u
    exact h
  have hunion1 : μs (⋃ σ : P, Ch σ) = 1 :=
    loebMeasure_iUnion_chamberSet hn hgrow (FullIdx s) (card_fullIdx s)
  have hCh_meas : ∀ σ : P, MeasurableSet (chamberSet (n := n) (FullIdx s) (card_fullIdx s) σ) :=
    fun σ ↦ loebSub_le n s (FullIdx s) _ (measurableSet_loebSub_internalSet _ _)
  have hcompl0 : μs (⋃ σ : P, Ch σ)ᶜ = 0 := by
    dsimp only [Ch] at hunion1 ⊢
    rw [measure_compl (MeasurableSet.iUnion hCh_meas) (measure_ne_top μs _), hunion1]
    dsimp only [μs]; rw [measure_univ, tsub_self]
  have hdiff_bound : ∀ (j l : ℕ),
      μs (symmDiff (D j) (Sjl j l)) ≤
        ENNReal.ofReal ((Fintype.card P : ℝ) * (2⁻¹ : ℝ) ^ (l + 1)) := by
    intro j l
    have hsub1 : D j \ Sjl j l ⊆
        (⋃ σ : P, Ch σ)ᶜ ∪
          (⋃ σ : P, permLoeb σ ⁻¹' (D j \ internalSet (FullIdx s) (C j l))) := by
      intro x ⟨hxD, hxnot⟩
      by_cases hxU : x ∈ ⋃ σ : P, Ch σ
      · right
        rcases Set.mem_iUnion.mp hxU with ⟨σ, hxσ⟩
        refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
        have hx1 : permLoeb σ x ∈ Ch 1 := by
          rw [← Set.mem_preimage, permLoeb_preimage_chamberSet, mul_one]; exact hxσ
        have hxMs : permLoeb σ x ∈ Ms := by
          change permLoeb σ x ∈ chamberSet (FullIdx s) (card_fullIdx s) 1 at hx1
          rwa [chamberSet_full_one] at hx1
        have hxD' : permLoeb σ x ∈ D j := by
          rw [← Set.mem_preimage, hD_perm j σ]; exact hxD
        have hxnotS : permLoeb σ x ∉ Sjl j l := fun hmem ↦ hxnot (by
          rw [← Set.mem_preimage, hSjl_perm j l σ] at hmem; exact hmem)
        have hxnotC : permLoeb σ x ∉ internalSet (FullIdx s) (C j l) := fun hmem ↦ by
          have hmem' : permLoeb σ x ∈ internalSet (FullIdx s) (C j l) ∩ Ms := ⟨hmem, hxMs⟩
          rw [← hSjl_inter_Ms j l] at hmem'
          exact hxnotS hmem'.1
        exact ⟨hxD', hxnotC⟩
      · exact Or.inl hxU
    have hsub2 : Sjl j l \ D j ⊆
        (⋃ σ : P, Ch σ)ᶜ ∪
          (⋃ σ : P, permLoeb σ ⁻¹' (internalSet (FullIdx s) (C j l) \ D j)) := by
      intro x ⟨hxS, hxnotD⟩
      by_cases hxU : x ∈ ⋃ σ : P, Ch σ
      · right
        rcases Set.mem_iUnion.mp hxU with ⟨σ, hxσ⟩
        refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
        have hx1 : permLoeb σ x ∈ Ch 1 := by
          rw [← Set.mem_preimage, permLoeb_preimage_chamberSet, mul_one]; exact hxσ
        have hxMs : permLoeb σ x ∈ Ms := by
          change permLoeb σ x ∈ chamberSet (FullIdx s) (card_fullIdx s) 1 at hx1
          rwa [chamberSet_full_one] at hx1
        have hxS' : permLoeb σ x ∈ Sjl j l := by
          rw [← Set.mem_preimage, hSjl_perm j l σ]; exact hxS
        have hxC' : permLoeb σ x ∈ internalSet (FullIdx s) (C j l) := by
          have hmem : permLoeb σ x ∈ Sjl j l ∩ Ms := ⟨hxS', hxMs⟩
          rw [hSjl_inter_Ms j l] at hmem
          exact hmem.1
        have hxnotD' : permLoeb σ x ∉ D j := fun hmem ↦ hxnotD (by
          rw [← Set.mem_preimage, hD_perm j σ] at hmem; exact hmem)
        exact ⟨hxC', hxnotD'⟩
      · exact Or.inl hxU
    have hmeas_pre : ∀ (σ : P) (E : Set (LoebSpace n s)),
        MeasurableSet E → μs (permLoeb σ ⁻¹' E) = μs E := fun σ E hE ↦ by
      have hmp := measurePreserving_permLoeb hn σ
      rw [← Measure.map_apply hmp.measurable hE, hmp.map_eq]
    have hE1_meas : MeasurableSet (D j \ internalSet (FullIdx s) (C j l)) :=
      (loebSub_le n s (FullIdx s) _ (hD_meas j)).diff
        (loebSub_le n s (FullIdx s) _ (measurableSet_loebSub_internalSet _ _))
    have hE2_meas : MeasurableSet (internalSet (FullIdx s) (C j l) \ D j) :=
      (loebSub_le n s (FullIdx s) _ (measurableSet_loebSub_internalSet _ _)).diff
        (loebSub_le n s (FullIdx s) _ (hD_meas j))
    have hm1 : μs (D j \ Sjl j l) ≤
        (Fintype.card P : ℝ≥0∞) * μs (D j \ internalSet (FullIdx s) (C j l)) := by
      calc μs (D j \ Sjl j l)
          ≤ μs ((⋃ σ : P, Ch σ)ᶜ ∪
              (⋃ σ : P, permLoeb σ ⁻¹' (D j \ internalSet (FullIdx s) (C j l)))) :=
            measure_mono hsub1
        _ ≤ μs (⋃ σ : P, Ch σ)ᶜ +
              μs (⋃ σ : P, permLoeb σ ⁻¹' (D j \ internalSet (FullIdx s) (C j l))) :=
            measure_union_le _ _
        _ ≤ 0 + ∑ σ : P, μs (permLoeb σ ⁻¹' (D j \ internalSet (FullIdx s) (C j l))) :=
            add_le_add hcompl0.le (measure_iUnion_fintype_le μs _)
        _ = (Fintype.card P : ℝ≥0∞) * μs (D j \ internalSet (FullIdx s) (C j l)) := by
            rw [zero_add]
            simp_rw [hmeas_pre _ _ hE1_meas, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hm2 : μs (Sjl j l \ D j) ≤
        (Fintype.card P : ℝ≥0∞) * μs (internalSet (FullIdx s) (C j l) \ D j) := by
      calc μs (Sjl j l \ D j)
          ≤ μs ((⋃ σ : P, Ch σ)ᶜ ∪
              (⋃ σ : P, permLoeb σ ⁻¹' (internalSet (FullIdx s) (C j l) \ D j))) :=
            measure_mono hsub2
        _ ≤ μs (⋃ σ : P, Ch σ)ᶜ +
              μs (⋃ σ : P, permLoeb σ ⁻¹' (internalSet (FullIdx s) (C j l) \ D j)) :=
            measure_union_le _ _
        _ ≤ 0 + ∑ σ : P, μs (permLoeb σ ⁻¹' (internalSet (FullIdx s) (C j l) \ D j)) :=
            add_le_add hcompl0.le (measure_iUnion_fintype_le μs _)
        _ = (Fintype.card P : ℝ≥0∞) * μs (internalSet (FullIdx s) (C j l) \ D j) := by
            rw [zero_add]
            simp_rw [hmeas_pre _ _ hE2_meas, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [symmDiff_def]
    calc μs ((D j \ Sjl j l) ∪ (Sjl j l \ D j))
        ≤ μs (D j \ Sjl j l) + μs (Sjl j l \ D j) := measure_union_le _ _
      _ ≤ (Fintype.card P : ℝ≥0∞) *
            (μs (D j \ internalSet (FullIdx s) (C j l)) +
             μs (internalSet (FullIdx s) (C j l) \ D j)) := by
          rw [mul_add]; exact add_le_add hm1 hm2
      _ ≤ ENNReal.ofReal ((Fintype.card P : ℝ) * (2⁻¹ : ℝ) ^ (l + 1)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          gcongr
          conv_lhs =>
            rw [← ENNReal.ofReal_toReal (measure_ne_top μs (D j \ internalSet (FullIdx s) (C j l))),
              ← ENNReal.ofReal_toReal (measure_ne_top μs (internalSet (FullIdx s) (C j l) \ D j))]
          rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
          simp only [← Measure.real_def]
          exact ENNReal.ofReal_le_ofReal (hC j l).le
  have hbit_ae : ∀ j : ℕ, β.bitEvent (card_fullIdx s) j =ᵐ[μs] D j := by
    intro j
    change ∀ᵐ x ∂μs, x ∈ β.bitEvent (card_fullIdx s) j ↔ x ∈ D j
    rw [ae_iff]
    let M : ℝ := (Fintype.card P : ℝ)
    have hsub_tail : ∀ L : ℕ, {x | ¬ (x ∈ β.bitEvent (card_fullIdx s) j ↔ x ∈ D j)} ⊆
        ⋃ r : ℕ, symmDiff (D j) (Sjl j (r + L)) := by
      intro L x hx
      simp only [Set.mem_ofPred_eq, SymmBitFamily.bitEvent_def, Set.mem_iInter,
        Set.mem_iUnion] at hx
      by_cases hxD : x ∈ D j
      · have hnot : ¬ ∀ L', ∃ l, ∃ (_ : L' ≤ l), x ∈ Sjl j l := by
          intro h; apply hx; exact ⟨fun _ ↦ hxD, fun _ ↦ h⟩
        push Not at hnot
        rcases hnot with ⟨L', hL'⟩
        let L₀ := max L L'
        refine Set.mem_iUnion.mpr ⟨L₀ - L, Or.inl ⟨hxD, ?_⟩⟩
        rw [Nat.sub_add_cancel (le_max_left L L')]
        exact hL' L₀ (le_max_right L L')
      · have hex : ∀ L', ∃ l, ∃ (_ : L' ≤ l), x ∈ Sjl j l := by
          by_contra hnot
          apply hx; exact ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h hxD⟩
        rcases hex L with ⟨l, hlL, hxl⟩
        refine Set.mem_iUnion.mpr ⟨l - L, Or.inr ⟨?_, hxD⟩⟩
        rwa [Nat.sub_add_cancel hlL]
    have hmeas_le : ∀ L : ℕ,
        μs {x | ¬ (x ∈ β.bitEvent (card_fullIdx s) j ↔ x ∈ D j)} ≤
          ENNReal.ofReal (2 * M * (2⁻¹ : ℝ) ^ L) := by
      intro L
      calc μs _ ≤ μs (⋃ r : ℕ, symmDiff (D j) (Sjl j (r + L))) :=
            measure_mono (hsub_tail L)
        _ ≤ ∑' r : ℕ, μs (symmDiff (D j) (Sjl j (r + L))) :=
            measure_iUnion_le _
        _ ≤ ∑' r : ℕ, ENNReal.ofReal (M * (2⁻¹ : ℝ) ^ (r + L + 1)) :=
            tsum_le_tsum fun r ↦ hdiff_bound j (r + L)
        _ = ENNReal.ofReal (∑' r : ℕ, M * (2⁻¹ : ℝ) ^ (r + L + 1)) := by
            symm; refine ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by positivity) ?_
            exact (summable_geometric_of_lt_one (r := (2⁻¹ : ℝ))
              (by positivity) (by norm_num)).mul_left (M * (2⁻¹ : ℝ) ^ (L + 1)) |>.congr
              fun r ↦ by rw [show r + L + 1 = (L + 1) + r by omega, pow_add]; ring
        _ = ENNReal.ofReal (M * (2⁻¹ : ℝ) ^ L) := by
            congr 1
            have hsum : (∑' r : ℕ, M * (2⁻¹ : ℝ) ^ (r + L + 1)) =
                (M * (2⁻¹ : ℝ) ^ L) * ((2⁻¹ : ℝ) * ∑' r : ℕ, (2⁻¹ : ℝ) ^ r) := by
              have h1 : ∀ r : ℕ, M * (2⁻¹ : ℝ) ^ (r + L + 1) =
                  (M * (2⁻¹ : ℝ) ^ L * (2⁻¹ : ℝ)) * (2⁻¹ : ℝ) ^ r := fun r ↦ by
                rw [show r + L + 1 = L + 1 + r by omega, pow_add, pow_succ']; ring
              simp_rw [h1, tsum_mul_left]
              ring
            rw [hsum, tsum_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by positivity) (by norm_num)]
            norm_num
        _ ≤ ENNReal.ofReal (2 * M * (2⁻¹ : ℝ) ^ L) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hnn : 0 ≤ M * (2⁻¹ : ℝ) ^ L := by positivity
            linarith
    have hzero : Tendsto (fun L : ℕ ↦ 2 * M * (2⁻¹ : ℝ) ^ L) atTop (𝓝 (2 * M * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul (2 * M)
    rw [mul_zero] at hzero
    have hzero_enn :
        Tendsto (fun L : ℕ ↦ ENNReal.ofReal (2 * M * (2⁻¹ : ℝ) ^ L)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hzero
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hzero_enn hmeas_le) bot_le
  refine ⟨β, ?_⟩
  filter_upwards [ae_all_iff.mpr hbit_ae, hU_ico] with x hall hx01
  rw [SymmBitFamily.toRV_apply]
  have htsum_eq : (∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * (β.bitEvent (card_fullIdx s) j).indicator
      (1 : LoebSpace n s → ℝ) x) =
      ∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * (D j).indicator (1 : LoebSpace n s → ℝ) x := by
    refine tsum_congr fun j ↦ ?_
    by_cases hx : x ∈ D j
    · have hx' : x ∈ β.bitEvent (card_fullIdx s) j := (hall j).mpr hx
      simp [hx, hx']
    · have hx' : x ∉ β.bitEvent (card_fullIdx s) j := fun h ↦ hx ((hall j).mp h)
      simp [hx, hx']
  rw [htsum_eq]
  have hpart : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, (2⁻¹ : ℝ) ^ (j + 1) * (D j).indicator (1 : LoebSpace n s → ℝ) x) =
      (⌊(2 : ℝ) ^ N * U x⌋ : ℝ) / (2 : ℝ) ^ N := by
    intro N; induction N with
    | zero => simp [Int.floor_eq_zero_iff.mpr ⟨hx01.1, hx01.2⟩]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hfloor_split : ⌊(2 : ℝ) ^ (N + 1) * U x⌋ =
          2 * ⌊(2 : ℝ) ^ N * U x⌋ + if x ∈ D N then 1 else 0 := by
        rw [show (2 : ℝ) ^ (N + 1) * U x = 2 * ((2 : ℝ) ^ N * U x) by ring]
        set z := (2 : ℝ) ^ N * U x
        have hz_eq : z = (⌊z⌋ : ℝ) + Int.fract z := (Int.floor_add_fract z).symm
        rw [show 2 * z = ((2 * ⌊z⌋ : ℤ) : ℝ) + 2 * Int.fract z by push_cast; linarith,
          Int.floor_intCast_add]
        have hf0 := Int.fract_nonneg z; have hf1 := Int.fract_lt_one z
        have hf_fl : ⌊2 * Int.fract z⌋ = if x ∈ D N then 1 else 0 := by
          have hxmem : x ∈ D N ↔ (1 / 2 : ℝ) ≤ Int.fract z := Iff.rfl
          by_cases hhalf : (1 / 2 : ℝ) ≤ Int.fract z
          · simp only [hxmem, hhalf, ↓reduceIte]
            exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          · simp only [hxmem, hhalf, ↓reduceIte]
            push Not at hhalf
            exact Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
        rw [hf_fl]
      rw [hfloor_split]; by_cases hx : x ∈ D N
      · simp only [hx, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply, mul_one, Int.cast_add,
          Int.cast_mul, Int.cast_ofNat, Int.cast_one, inv_pow, pow_succ]
        field_simp [h2N.ne']
      · simp only [hx, ↓reduceIte, Set.indicator_of_notMem, not_false_eq_true, mul_zero,
          add_zero, Int.cast_mul, Int.cast_ofNat, inv_pow, pow_succ]
        field_simp [h2N.ne']
  have hsumm : Summable (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (j + 1) *
      (D j).indicator (1 : LoebSpace n s → ℝ) x) := by
    convert summable_bit_series (fun j ↦ x ∈ D j) using 1
    ext j; by_cases h : x ∈ D j <;> simp [h]
  have htend1 := hsumm.hasSum.tendsto_sum_nat; simp_rw [hpart] at htend1
  have htend2 : Tendsto (fun N : ℕ ↦ (⌊(2 : ℝ) ^ N * U x⌋ : ℝ) / (2 : ℝ) ^ N) atTop (𝓝 (U x)) := by
    have hdiff : ∀ N : ℕ,
        |((⌊(2 : ℝ) ^ N * U x⌋ : ℝ) / (2 : ℝ) ^ N) - U x| ≤ (2⁻¹ : ℝ) ^ N := fun N ↦ by
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hfl1 := Int.floor_le ((2 : ℝ) ^ N * U x)
      have hfl2 : (2 : ℝ) ^ N * U x - 1 < (⌊(2 : ℝ) ^ N * U x⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one ((2 : ℝ) ^ N * U x)]
      rw [abs_le, inv_pow, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ h2N, div_le_iff₀ h2N]
      exact ⟨by nlinarith [mul_inv_cancel₀ h2N.ne'], by nlinarith [mul_inv_cancel₀ h2N.ne']⟩
    have hsq := squeeze_zero_norm' (Eventually.of_forall fun N ↦ by
      rw [Real.norm_eq_abs]; exact hdiff N)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    simpa [sub_eq_add_neg] using hsq.add_const (U x)
  exact tendsto_nhds_unique htend1 htend2

@[instance_reducible] private noncomputable def loebLowerGenSpace {n : ℕ → ℕ} {s : ℕ}
    (𝒞 : ℕ → Set (LoebSpace n s)) : MeasurableSpace (LoebSpace n s) :=
  loebLower n s (FullIdx s) ⊔ MeasurableSpace.generateFrom (Set.range 𝒞)

/-- Existence of an `Equiv.Perm (Fin s)`-invariant `loebSub n s (FullIdx s)`-measurable uniform
random variable `W` on `LoebSpace n s` independent of `loebLower n s (FullIdx s)` joined with any
countable `Equiv.Perm (Fin s)`-invariant family `𝒞` of internal sets. -/
lemma exists_perm_inv_indep_uniform {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {s : ℕ} (hs : 1 ≤ s)
    (𝒞 : ℕ → Set (LoebSpace n s))
    (h𝒞 : ∀ j, 𝒞 j ∈ internalAlgebra n s (FullIdx s))
    (h𝒞_perm : ∀ j (σ : Equiv.Perm (Fin s)), permLoeb σ ⁻¹' 𝒞 j = 𝒞 j) :
    ∃ W : LoebSpace n s → ℝ,
      Measurable[loebSub n s (FullIdx s)] W ∧
      (∀ (σ : Equiv.Perm (Fin s)) (x : LoebSpace n s), W (permLoeb σ x) = W x) ∧
      (loebMeasure n hn s).map W = unitIntervalMeasure ∧
      Indep (MeasurableSpace.comap W inferInstance)
        (loebLower n s (FullIdx s) ⊔ MeasurableSpace.generateFrom (Set.range 𝒞))
        (loebMeasure n hn s) := by
  classical
  let μs := loebMeasure n hn s
  let P := Equiv.Perm (Fin s)
  let eP : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let Ch : P → Set (LoebSpace n s) := fun σ ↦ chamberSet (FullIdx s) (card_fullIdx s) σ
  let 𝒞_ext : ℕ → Set (LoebSpace n s) := fun j ↦
    if h : j < Fintype.card P then Ch (eP ⟨j, h⟩) else 𝒞 (j - Fintype.card P)
  have h𝒞_ext : ∀ j, 𝒞_ext j ∈ internalAlgebra n s (FullIdx s) := fun j ↦ by
    dsimp only [𝒞_ext]; split_ifs with h
    · exact mem_internalAlgebra_iff.mpr ⟨_, rfl⟩
    · exact h𝒞 _
  have hFull_ne : (FullIdx s).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨W₀, hW0_meas, hW0_dist, hW0_indep⟩ :=
    exists_indep_uniform_loeb hn hgrow hFull_ne 𝒞_ext h𝒞_ext
  let W : LoebSpace n s → ℝ := fun x ↦
    ∑ σ : P, (Ch σ).indicator (fun z ↦ W₀ (permLoeb σ z)) x
  have hCh_sub_meas : ∀ σ : P, MeasurableSet[loebSub n s (FullIdx s)] (Ch σ) := fun σ ↦
    measurableSet_loebSub_internalSet _ _
  have hW_meas : Measurable[loebSub n s (FullIdx s)] W := by
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
    exact (hW0_meas.comp (measurable_permLoeb_sub σ (FullIdx s) |>.mono (by simp) le_rfl)).indicator
      (hCh_sub_meas σ)
  have hW_perm : ∀ (τ : P) (x : LoebSpace n s), W (permLoeb τ x) = W x := by
    intro τ x
    dsimp only [W]
    have hterm : ∀ σ : P,
        (Ch σ).indicator (fun z ↦ W₀ (permLoeb σ z)) (permLoeb τ x) =
          (Ch (τ * σ)).indicator (fun z ↦ W₀ (permLoeb (τ * σ) z)) x := fun σ ↦ by
      have harg : W₀ (permLoeb σ (permLoeb τ x)) = W₀ (permLoeb (τ * σ) x) :=
        congrArg W₀ (permLoeb_mul τ σ x).symm
      by_cases hx : x ∈ Ch (τ * σ)
      · have hx' : permLoeb τ x ∈ Ch σ := by
          rw [← Set.mem_preimage, permLoeb_preimage_chamberSet τ σ]; exact hx
        simp [hx, hx', harg]
      · have hx' : permLoeb τ x ∉ Ch σ := fun h ↦ hx (by
          dsimp only [Ch]
          rw [← permLoeb_preimage_chamberSet τ σ]; exact h)
        simp [hx, hx']
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.mulLeft τ)
      (fun ρ : P ↦ (Ch ρ).indicator (fun z ↦ W₀ (permLoeb ρ z)) x)
  have hℬ_le_ext : loebLowerGenSpace 𝒞 ≤ loebLowerGenSpace 𝒞_ext := by
    unfold loebLowerGenSpace
    refine sup_le le_sup_left (le_sup_of_le_right (MeasurableSpace.generateFrom_mono ?_))
    rintro _ ⟨j, rfl⟩
    refine ⟨Fintype.card P + j, ?_⟩
    have hnot : ¬ (Fintype.card P + j < Fintype.card P) := by omega
    simp [𝒞_ext, hnot]
  have hℬ_le_amb : loebLowerGenSpace 𝒞 ≤ (inferInstance : MeasurableSpace (LoebSpace n s)) := by
    unfold loebLowerGenSpace
    refine sup_le (loebLower_le n s _) (MeasurableSpace.generateFrom_le fun E ⟨j, hj⟩ ↦ ?_)
    rw [← hj]
    refine loebSub_le n s (FullIdx s) _ ?_
    rw [loebSub_eq]
    exact MeasurableSpace.measurableSet_generateFrom (h𝒞 j)
  have hℬ_perm : ∀ (σ : P) {A : Set (LoebSpace n s)},
      MeasurableSet[loebLowerGenSpace 𝒞] A →
        MeasurableSet[loebLowerGenSpace 𝒞] (permLoeb σ ⁻¹' A) := by
    intro σ A hA
    have hm_perm : Measurable[loebLowerGenSpace 𝒞, loebLowerGenSpace 𝒞] (permLoeb (n := n) σ) := by
      rw [measurable_iff_comap_le]
      unfold loebLowerGenSpace
      rw [MeasurableSpace.comap_sup]
      refine sup_le ?_ ?_
      · exact (loebLower_comap_permLoeb σ).le.trans le_sup_left
      · rw [MeasurableSpace.comap_generateFrom]
        refine (MeasurableSpace.generateFrom_mono ?_).trans le_sup_right
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, (h𝒞_perm j σ).symm⟩
    exact hm_perm hA
  have hCh_in_ext : ∀ σ : P, MeasurableSet[loebLowerGenSpace 𝒞_ext] (Ch σ) := fun σ ↦ by
    unfold loebLowerGenSpace
    have hgen : MeasurableSet[MeasurableSpace.generateFrom (Set.range 𝒞_ext)] (Ch σ) :=
      MeasurableSpace.measurableSet_generateFrom ⟨(eP.symm σ).val, by
        simp [𝒞_ext, (eP.symm σ).isLt]⟩
    exact MeasurableSpace.le_def.mp le_sup_right _ hgen
  have hunion1 : μs (⋃ σ : P, Ch σ) = 1 :=
    loebMeasure_iUnion_chamberSet hn hgrow (FullIdx s) (card_fullIdx s)
  have hcompl0 : μs (⋃ σ : P, Ch σ)ᶜ = 0 := by
    dsimp only [Ch] at hunion1 ⊢
    rw [measure_compl (MeasurableSet.iUnion fun σ ↦ loebSub_le n s _ _ (hCh_sub_meas σ))
      (measure_ne_top μs _), hunion1]
    dsimp only [μs]; rw [measure_univ, tsub_self]
  have hae_of_symmDiff : ∀ (S T : Set (LoebSpace n s)),
      μs (symmDiff S T) = 0 → S =ᵐ[μs] T := fun S T h0 ↦ by
    change ∀ᵐ x ∂μs, x ∈ S ↔ x ∈ T
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) h0
    by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp_all [Set.mem_symmDiff]
  have hW_amb : Measurable W := hW_meas.mono (loebSub_le n s _) le_rfl
  have hW0_amb : Measurable W₀ := hW0_meas.mono (loebSub_le n s _) le_rfl
  have hfactor : ∀ {A : Set (LoebSpace n s)} (hA : MeasurableSet[loebLowerGenSpace 𝒞] A)
      {B : Set ℝ} (hB : MeasurableSet B),
      μs (A ∩ W ⁻¹' B) = μs A * unitIntervalMeasure B := by
    intro A hA B hB
    let piece : P → Set (LoebSpace n s) := fun σ ↦ (A ∩ Ch σ) ∩ (W₀ ∘ permLoeb σ) ⁻¹' B
    have hpiece_meas : ∀ σ : P, MeasurableSet (piece σ) := fun σ ↦
      ((hℬ_le_amb A hA).inter (loebSub_le n s _ _ (hCh_sub_meas σ))).inter
        ((hW0_amb.comp (measurable_permLoeb σ)) hB)
    have hpiece_disj : Pairwise (Function.onFun Disjoint piece) := fun σ₁ σ₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp (disjoint_chamberSet_full hn hne) hx1.1.2 hx2.1.2
    have hsymm_null : μs (symmDiff (A ∩ W ⁻¹' B) (⋃ σ : P, piece σ)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hcompl0
      intro hu
      rcases Set.mem_iUnion.mp hu with ⟨σ, hxσ⟩
      have hW_eq : W x = W₀ (permLoeb σ x) := by
        dsimp only [W]
        rw [Finset.sum_eq_single σ
          (fun ρ _ hne ↦ Set.indicator_of_notMem
            (fun hρ ↦ Set.disjoint_left.mp (disjoint_chamberSet_full hn hne) hρ hxσ) _)
          (fun hnot ↦ absurd (Finset.mem_univ σ) hnot), Set.indicator_of_mem hxσ]
      rcases hx with ⟨⟨hxA, hxW⟩, hnot⟩ | ⟨hu', hnot⟩
      · exact hnot (Set.mem_iUnion.mpr ⟨σ, ⟨hxA, hxσ⟩, by simpa [hW_eq] using hxW⟩)
      · rcases Set.mem_iUnion.mp hu' with ⟨ρ, ⟨hxA, hxρ⟩, hxW0⟩
        have hρσ : ρ = σ := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_chamberSet_full hn hne) hxρ hxσ
        subst hρσ
        exact hnot ⟨hxA, by simpa [hW_eq] using hxW0⟩
    have hmeas_eq1 : μs (A ∩ W ⁻¹' B) = ∑ σ : P, μs (piece σ) := by
      rw [measure_congr (hae_of_symmDiff _ _ hsymm_null), measure_iUnion hpiece_disj hpiece_meas,
        tsum_fintype]
    have hterm_eq : ∀ σ : P, μs (piece σ) = μs (A ∩ Ch σ) * unitIntervalMeasure B := fun σ ↦ by
      have hmp := measurePreserving_permLoeb hn σ⁻¹
      have hpre_piece : permLoeb σ⁻¹ ⁻¹' piece σ =
          ((permLoeb σ⁻¹ ⁻¹' A) ∩ Ch 1) ∩ W₀ ⁻¹' B := by
        ext x
        simp only [piece, Set.mem_preimage, Set.mem_inter_iff, Function.comp_apply]
        have hch1 : permLoeb σ⁻¹ x ∈ Ch σ ↔ x ∈ Ch 1 := by
          rw [← Set.mem_preimage, permLoeb_preimage_chamberSet σ⁻¹ σ, inv_mul_cancel]
        have hw0 : permLoeb σ (permLoeb σ⁻¹ x) = x := by
          rw [← permLoeb_mul, inv_mul_cancel]; exact permLoeb_refl x
        rw [hch1, hw0]
      have hpre_ach : permLoeb σ⁻¹ ⁻¹' (A ∩ Ch σ) = (permLoeb σ⁻¹ ⁻¹' A) ∩ Ch 1 := by
        change permLoeb σ⁻¹ ⁻¹' (A ∩ chamberSet (FullIdx s) (card_fullIdx s) σ) =
          (permLoeb σ⁻¹ ⁻¹' A) ∩ chamberSet (FullIdx s) (card_fullIdx s) 1
        rw [Set.preimage_inter, permLoeb_preimage_chamberSet σ⁻¹ σ, inv_mul_cancel]
      dsimp only [μs]
      conv_lhs => rw [← hmp.map_eq]
      rw [Measure.map_apply hmp.measurable (hpiece_meas σ), hpre_piece]
      have hA_ext : MeasurableSet[loebLowerGenSpace 𝒞_ext] ((permLoeb σ⁻¹ ⁻¹' A) ∩ Ch 1) :=
        (hℬ_le_ext _ (hℬ_perm σ⁻¹ hA)).inter (hCh_in_ext 1)
      have hind := (Indep_iff _ _ (loebMeasure n hn s)).mp hW0_indep (W₀ ⁻¹' B)
        ((permLoeb σ⁻¹ ⁻¹' A) ∩ Ch 1) ⟨B, hB, rfl⟩ hA_ext
      rw [Set.inter_comm] at hind
      rw [hind, mul_comm, ← Measure.map_apply hW0_amb hB, hW0_dist, ← hpre_ach]
      congr 1
      conv_rhs => rw [← hmp.map_eq]
      rw [Measure.map_apply hmp.measurable
        ((hℬ_le_amb A hA).inter (loebSub_le n s _ _ (hCh_sub_meas σ)))]
    have hsum_ach : (∑ σ : P, μs (A ∩ Ch σ)) = μs A := by
      have hsymm_a : μs (symmDiff A (⋃ σ : P, A ∩ Ch σ)) = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) hcompl0
        intro hu; rcases Set.mem_iUnion.mp hu with ⟨σ, hxσ⟩
        rcases hx with ⟨hxA, hnot⟩ | ⟨hu', hnot⟩
        · exact hnot (Set.mem_iUnion.mpr ⟨σ, hxA, hxσ⟩)
        · rcases Set.mem_iUnion.mp hu' with ⟨ρ, hxA, _⟩
          exact hnot hxA
      rw [measure_congr (hae_of_symmDiff _ _ hsymm_a),
        measure_iUnion (fun σ₁ σ₂ hne ↦ by
          rw [Function.onFun, Set.disjoint_left]
          intro x hx1 hx2
          exact Set.disjoint_left.mp (disjoint_chamberSet_full hn hne) hx1.2 hx2.2)
          (fun σ ↦ (hℬ_le_amb A hA).inter (loebSub_le n s _ _ (hCh_sub_meas σ))),
        tsum_fintype]
    rw [hmeas_eq1]
    simp_rw [hterm_eq]
    rw [← Finset.sum_mul, hsum_ach]
  have hW_dist : μs.map W = unitIntervalMeasure := by
    ext B hB
    rw [Measure.map_apply hW_amb hB, ← Set.univ_inter (W ⁻¹' B), hfactor MeasurableSet.univ hB,
      measure_univ, one_mul]
  have hW_indep : Indep (MeasurableSpace.comap W inferInstance) (loebLowerGenSpace 𝒞) μs := by
    refine IndepSets.indep
      (m1 := MeasurableSpace.comap W inferInstance) (m2 := loebLowerGenSpace 𝒞)
      hW_amb.comap_le hℬ_le_amb
      (@MeasurableSpace.isPiSystem_measurableSet (LoebSpace n s)
        (MeasurableSpace.comap W inferInstance))
      (@MeasurableSpace.isPiSystem_measurableSet (LoebSpace n s) (loebLowerGenSpace 𝒞))
      (@MeasurableSpace.generateFrom_measurableSet (LoebSpace n s)
        (MeasurableSpace.comap W inferInstance)).symm
      (@MeasurableSpace.generateFrom_measurableSet (LoebSpace n s) (loebLowerGenSpace 𝒞)).symm ?_
    rw [IndepSets_iff]
    rintro _ A ⟨B, hB, rfl⟩ hA
    rw [Set.inter_comm, hfactor hA hB, ← Measure.map_apply hW_amb hB, hW_dist, mul_comm]
  exact ⟨W, hW_meas, hW_perm, hW_dist, hW_indep⟩

end ChamberAction

end UniformHypergraphon
