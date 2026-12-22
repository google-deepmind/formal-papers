module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonLoebCoding

import PaperLib.Combinatorics.HypergraphRegularity.ProductRemoval
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Symmetric Cantor Coding and Permutation Chamber Decomposition

This module constructs permutation-symmetric dyadic codings of lower conditional expectations
and permutation chamber decompositions on Loeb ultraproduct spaces `LoebSpace n N` (`n m → ∞`):

1. **Symmetric Cantor-coded random variables (`symmCodeRV`, `symmCodeRV_emb_eq`)**:
   packages sequences of permutation-invariant finite-level `s`-tuple sets (`IsSymmTupleSet`)
   into `[0, 1]`-valued `loebSub n N S`-measurable random variables invariant under injective
   coordinate transport (`mapCEmb_pullFinset_symm`).
2. **Coordinate chamber decomposition (`permSubset`, `chamberSet`,
   `loebMeasure_iUnion_chamberSet`)**: decomposes `LoebSpace n r` into `r!` permutation chambers
   whose union has Loeb measure `1`.
3. **Symmetric lower conditional expectation representation (`exists_symm_lower_comp`)**:
   expresses `𝔼[1_{E(S)} | loebLower n k S]` for any permutation-symmetric event `E(S)` almost
   surely as a Borel-measurable function of symmetric coded variables on strict subsets `d ⊂ S`.

## Main declarations

* `UniformHypergraphon.symmCodeRV`, `UniformHypergraphon.measurable_symmCodeRV`,
  `UniformHypergraphon.comap_symmCodeRV_eq_generateFrom`,
  `UniformHypergraphon.mapCEmb_pullFinset_symm`, `UniformHypergraphon.symmCodeRV_emb_eq`
* `UniformHypergraphon.permSubset`, `UniformHypergraphon.mapEmb_permSubset_self`,
  `UniformHypergraphon.mapEmb_permSubset_ssubset`, `UniformHypergraphon.chamberSet`,
  `UniformHypergraphon.loebMeasure_iUnion_chamberSet`
* `UniformHypergraphon.exists_symm_lower_comp`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped Topology ENNReal NNReal

namespace UniformHypergraphon

open PaperLib.UniformHypergraphon

/-! ### Permutation-symmetric dyadic coding of lower representations -/

section SymmetricCoding

/-- Dyadic-ternary series encoding a countable symmetric sequence `𝒞` of internal sets on `S`. -/
noncomputable def symmCodeRV {n : ℕ → ℕ} {N s : ℕ}
    (𝒞 : ℕ → ∀ m, Finset (FullTuple (n m) s))
    (S : Finset (Fin N)) (hS : #S = s) (x : LoebSpace n N) : ℝ :=
  bitSeries fun j ↦ x ∈ internalSet S (fun m ↦ pullFinset hS (𝒞 j m))

@[simp]
lemma symmCodeRV_apply {n : ℕ → ℕ} {N s : ℕ}
    (𝒞 : ℕ → ∀ m, Finset (FullTuple (n m) s))
    (S : Finset (Fin N)) (hS : #S = s) (x : LoebSpace n N) :
    symmCodeRV 𝒞 S hS x =
      bitSeries fun j ↦ x ∈ internalSet S (fun m ↦ pullFinset hS (𝒞 j m)) := rfl

lemma measurable_symmCodeRV {n : ℕ → ℕ} {N s : ℕ}
    (𝒞 : ℕ → ∀ m, Finset (FullTuple (n m) s)) (S : Finset (Fin N)) (hS : #S = s) :
    Measurable[loebSub n N S] (symmCodeRV 𝒞 S hS) := by
  refine (measurable_bitSeries _).mono ?_ le_rfl
  rw [loebSub_eq]; refine MeasurableSpace.generateFrom_mono ?_
  rintro _ ⟨j, rfl⟩; exact mem_internalAlgebra_iff.mpr ⟨_, rfl⟩

lemma comap_symmCodeRV_eq_generateFrom {n : ℕ → ℕ} {N s : ℕ}
    (𝒞 : ℕ → ∀ m, Finset (FullTuple (n m) s)) (S : Finset (Fin N)) (hS : #S = s) :
    MeasurableSpace.comap (symmCodeRV 𝒞 S hS) inferInstance =
      MeasurableSpace.generateFrom
        (Set.range fun j ↦ internalSet S (fun m ↦ pullFinset hS (𝒞 j m))) :=
  le_antisymm (measurable_bitSeries _).comap_le (generateFrom_le_comap_bitSeries _)

private lemma internalSet_congr_set {n : ℕ → ℕ} {k : ℕ} {S₁ S₂ : Finset (Fin k)} (h : S₁ = S₂)
    (C₁ : ∀ m, Finset (S₁ → Fin (n m))) (C₂ : ∀ m, Finset (S₂ → Fin (n m)))
    (hC : ∀ m (u : S₁ → Fin (n m)), u ∈ C₁ m ↔ (fun v : S₂ ↦ u ⟨v.val, h ▸ v.property⟩) ∈ C₂ m) :
    internalSet (n := n) S₁ C₁ = internalSet (n := n) S₂ C₂ := by
  subst h; congr 1; funext m; ext u; exact hC m u

private def castSub {k : ℕ} {A B : Finset (Fin k)} (h : A = B) : A ≃ B :=
  Equiv.subtypeEquivRight fun x ↦ by rw [h]

lemma mapCEmb_pullFinset_symm {n : ℕ → ℕ} {r k s : ℕ}
    {e : Finset (Fin r)} (φ : Fin k ≃ e)
    (T : Finset (Fin k)) (hT : #T = s)
    (A : ∀ m, Finset (FullTuple (n m) s)) (hA : IsSymmTupleSet A) :
    mapCEmb (equivEmb φ) T (fun m ↦ pullFinset hT (A m)) =
      fun m ↦ pullFinset ((card_mapEmb (equivEmb φ) T).trans hT) (A m) := by
  let ι := equivEmb φ
  let S := mapEmb ι T
  let ψ : T ≃ S := equivMapEmb ι T
  let φT : Fin s ≃ T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hT)).symm
  funext m; ext u
  simp only [mapCEmb_def, Finset.mem_map, Equiv.coe_toEmbedding]
  rw [pullFinset_symm_eq_of_equiv ((card_mapEmb ι T).trans hT) hA (φT.trans ψ) m]
  simp only [mem_pullFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨v, hv, hEq⟩ ↦ ?_, fun hu ↦ ⟨fun t : T ↦ u (ψ t), hu, ?_⟩⟩
  · have hvu : v = fun t : T ↦ u (ψ t) := funext fun t ↦ by
      have h1 := congrFun hEq (ψ t)
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq] at h1
      have h2 : ψ.symm (ψ t) = t := ψ.symm_apply_apply t
      change v (ψ.symm (ψ t)) = u (ψ t) at h1
      rwa [h2] at h1
    rw [hvu] at hv; exact hv
  · funext w
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
    exact congrArg u (ψ.apply_symm_apply w)

private lemma mapCEmb_perm_pullFinset_symm {n : ℕ → ℕ} {k s : ℕ}
    (τ : Equiv.Perm (Fin k))
    (T : Finset (Fin k)) (hT : #T = s)
    (A : ∀ m, Finset (FullTuple (n m) s)) (hA : IsSymmTupleSet A) :
    mapCEmb τ.toEmbedding T (fun m ↦ pullFinset hT (A m)) =
      fun m ↦ pullFinset ((card_mapEmb τ.toEmbedding T).trans hT) (A m) := by
  let φ : Fin k ≃ (Finset.univ : Finset (Fin k)) :=
    τ.trans (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _).symm
  have hι : equivEmb φ = τ.toEmbedding := by
    ext x; simp [equivEmb_def, φ]
  have h := mapCEmb_pullFinset_symm φ T hT A hA
  rw [← hι]; exact h

lemma symmCodeRV_emb_eq {n : ℕ → ℕ} {r k s : ℕ}
    {e : Finset (Fin r)} (φ : Fin k ≃ e)
    (T : Finset (Fin k)) (hT : #T = s)
    (𝒞 : ℕ → ∀ m, Finset (FullTuple (n m) s)) (h𝒞 : ∀ j, IsSymmTupleSet (𝒞 j))
    (x : LoebSpace n r) :
    bitSeries (fun j ↦
      x ∈ internalSet (mapEmb (equivEmb φ) T)
        (mapCEmb (equivEmb φ) T (fun m ↦ pullFinset hT (𝒞 j m)))) =
      symmCodeRV 𝒞 (mapEmb (equivEmb φ) T) ((card_mapEmb (equivEmb φ) T).trans hT) x := by
  dsimp only [symmCodeRV]
  congr 1; funext j; congr 2
  exact mapCEmb_pullFinset_symm φ T hT (𝒞 j) (h𝒞 j)

/-- Ambient permutation on `Fin k` induced by `σ : Equiv.Perm (Fin r)` acting on `S` (`#S = r`). -/
def permSubset {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin k) where
  toFun i := if hi : i ∈ S then ((S.orderIsoOfFin hS) (σ ((S.orderIsoOfFin hS).symm ⟨i, hi⟩))).val
    else i
  invFun i := if hi : i ∈ S then
    ((S.orderIsoOfFin hS) (σ.symm ((S.orderIsoOfFin hS).symm ⟨i, hi⟩))).val
    else i
  left_inv i := by
    by_cases hi : i ∈ S
    · have hmem : ((S.orderIsoOfFin hS) (σ ((S.orderIsoOfFin hS).symm ⟨i, hi⟩))).val ∈ S :=
        ((S.orderIsoOfFin hS) _).property
      simp only [hi, hmem, ↓reduceDIte, Subtype.eta, OrderIso.symm_apply_apply,
        Equiv.symm_apply_apply, OrderIso.apply_symm_apply]
    · simp [hi]
  right_inv i := by
    by_cases hi : i ∈ S
    · have hmem : ((S.orderIsoOfFin hS) (σ.symm ((S.orderIsoOfFin hS).symm ⟨i, hi⟩))).val ∈ S :=
        ((S.orderIsoOfFin hS) _).property
      simp only [hi, hmem, ↓reduceDIte, Subtype.eta, OrderIso.symm_apply_apply,
        Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
    · simp [hi]

@[simp]
lemma permSubset_apply {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (σ : Equiv.Perm (Fin r)) (i : Fin k) :
    permSubset S hS σ i =
      if hi : i ∈ S then ((S.orderIsoOfFin hS) (σ ((S.orderIsoOfFin hS).symm ⟨i, hi⟩))).val
      else i := rfl

lemma mapEmb_permSubset_self {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (σ : Equiv.Perm (Fin r)) :
    mapEmb (permSubset S hS σ).toEmbedding S = S := by
  ext v; simp only [mapEmb_def, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hv ↦ ⟨(permSubset S hS σ).symm v, ?_, (permSubset S hS σ).apply_symm_apply v⟩⟩
  · rintro ⟨i, hi, rfl⟩
    simp only [permSubset, Equiv.coe_fn_mk, hi, ↓reduceDIte]
    exact ((S.orderIsoOfFin hS) _).property
  · simp only [permSubset, Equiv.coe_fn_symm_mk, hv, ↓reduceDIte]
    exact ((S.orderIsoOfFin hS) _).property

lemma mapEmb_permSubset_ssubset {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (σ : Equiv.Perm (Fin r)) {T : Finset (Fin k)} (hTS : T ⊂ S) :
    mapEmb (permSubset S hS σ).toEmbedding T ⊂ S := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, fun hEq ↦ ?_⟩
  · intro v hv; rcases Finset.mem_map.mp hv with ⟨i, hi, rfl⟩
    have hiS : i ∈ S := hTS.1 hi
    simp only [permSubset, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, hiS, ↓reduceDIte]
    exact ((S.orderIsoOfFin hS) _).property
  · have h1 := Finset.card_lt_card hTS
    have h2 : #(mapEmb (permSubset S hS σ).toEmbedding T) = #T := card_mapEmb _ T
    rw [hEq] at h2; omega

private lemma mapCEmb_permSubset_pullFinset_self {n : ℕ → ℕ} {k r : ℕ}
    (S : Finset (Fin k)) (hS : #S = r) (σ : Equiv.Perm (Fin r))
    (E₀ : ∀ m, Finset (FullTuple (n m) r)) (hE₀ : IsSymmTupleSet E₀) :
    internalSet (n := n) (mapEmb (permSubset S hS σ).toEmbedding S)
        (mapCEmb (permSubset S hS σ).toEmbedding S (fun m ↦ pullFinset hS (E₀ m))) =
      internalSet (n := n) S (fun m ↦ pullFinset hS (E₀ m)) := by
  have hS_eq := mapEmb_permSubset_self S hS σ
  refine internalSet_congr_set hS_eq _ _ fun m u ↦ ?_
  let ι := (permSubset S hS σ).toEmbedding
  let ψ : S ≃ mapEmb ι S := equivMapEmb ι S
  let φS : Fin r ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)).symm
  let eS : S ≃ S := (castSub hS_eq.symm).trans ψ.symm
  simp only [mapCEmb_def, Finset.mem_map, Equiv.coe_toEmbedding]
  let u₀ : S → Fin (n m) := fun t ↦ u ⟨t.val, hS_eq.symm ▸ t.property⟩
  have hu₀ : (fun t : S ↦ u (ψ t)) = fun t : S ↦ u₀ (eS.symm t) := funext fun t ↦ by
    have hm : (ψ t).val ∈ S := by
      set x₀ := (ψ t).val
      have h2 : x₀ ∈ mapEmb (permSubset S hS σ).toEmbedding S := (ψ t).property
      rwa [hS_eq] at h2
    have heS : eS.symm t = ⟨(ψ t).val, hm⟩ := Subtype.ext rfl
    rw [heS]
  have hEq_tuple : (fun i : Fin r ↦ u₀ (φS i)) =
      (fun i : Fin r ↦ u₀ (eS.symm ((φS.trans eS) i))) :=
    funext fun i ↦ by rw [Equiv.trans_apply, eS.symm_apply_apply]
  have hEq_full : (fun i : FullIdx r ↦ u₀ (φS i.val)) =
      (fun i : FullIdx r ↦ u₀ (eS.symm ((φS.trans eS) i.val))) :=
    funext fun i ↦ congrFun hEq_tuple i.val
  refine ⟨fun ⟨v, hv, hEqv⟩ ↦ ?_, fun hu ↦ ⟨fun t : S ↦ u (ψ t), ?_, ?_⟩⟩
  · have hvu : v = fun t : S ↦ u (ψ t) := funext fun t ↦ by
      have h1 := congrFun hEqv (ψ t)
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq] at h1
      have h2 : ψ.symm (ψ t) = t := ψ.symm_apply_apply t
      change v (ψ.symm (ψ t)) = u (ψ t) at h1
      rwa [h2] at h1
    rw [hvu, hu₀] at hv
    rw [pullFinset_symm_eq_of_equiv hS hE₀ (φS.trans eS) m] at hv
    rw [pullFinset_symm_eq_of_equiv hS hE₀ φS m]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hEq_full ▸ hv
  · rw [pullFinset_symm_eq_of_equiv hS hE₀ φS m] at hu
    rw [pullFinset_symm_eq_of_equiv hS hE₀ (φS.trans eS) m]
    rw [hu₀]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hEq_full.symm ▸ hu
  · funext w
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
    exact congrArg u (ψ.apply_symm_apply w)

/-- Finite-level ordering-chamber tuple family on `S` associated with permutation `σ`. -/
def chamberC {n : ℕ → ℕ} {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (σ : Equiv.Perm (Fin r)) : ∀ m, Finset (S → Fin (n m)) :=
  pullOrd S hS (fun m ↦ (monoFin (n m) r).image (permFullTuple σ⁻¹))

@[simp]
lemma chamberC_def {n : ℕ → ℕ} {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (σ : Equiv.Perm (Fin r)) :
    chamberC (n := n) S hS σ =
      pullOrd S hS (fun m ↦ (monoFin (n m) r).image (permFullTuple σ⁻¹)) := rfl

/-- Internal ordering chamber on `LoebSpace n k` on subset `S` for permutation `σ`. -/
noncomputable def chamberSet {n : ℕ → ℕ} {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (σ : Equiv.Perm (Fin r)) : Set (LoebSpace n k) :=
  internalSet (n := n) S (chamberC S hS σ)

@[simp]
lemma chamberSet_def {n : ℕ → ℕ} {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (σ : Equiv.Perm (Fin r)) :
    chamberSet (n := n) S hS σ = internalSet (n := n) S (chamberC S hS σ) := rfl

private lemma mapCEmb_permSubset_chamber {n : ℕ → ℕ} {k r : ℕ}
    (S : Finset (Fin k)) (hS : #S = r) (σ : Equiv.Perm (Fin r)) :
    internalSet (n := n) (mapEmb (permSubset S hS σ).toEmbedding S)
        (mapCEmb (permSubset S hS σ).toEmbedding S
          (chamberC S hS (Equiv.refl (Fin r)))) =
      chamberSet (n := n) S hS σ := by
  have hS_eq := mapEmb_permSubset_self S hS σ
  dsimp only [chamberSet]
  refine internalSet_congr_set hS_eq _ _ fun m u ↦ ?_
  let ι := (permSubset S hS σ).toEmbedding
  let ψ : S ≃ mapEmb ι S := equivMapEmb ι S
  simp only [mapCEmb_def, chamberC, pullOrd_def, Finset.mem_map, Finset.mem_image,
    Equiv.coe_toEmbedding]
  have hψ_val : ∀ i : Fin r, (ψ ((S.orderIsoOfFin hS) i)).val = ((S.orderIsoOfFin hS) (σ i)).val :=
    fun i ↦ by
      have hiS : ((S.orderIsoOfFin hS) i).val ∈ S := ((S.orderIsoOfFin hS) i).property
      change (permSubset S hS σ) ((S.orderIsoOfFin hS) i).val = ((S.orderIsoOfFin hS) (σ i)).val
      simp only [permSubset, Equiv.coe_fn_mk, hiS, ↓reduceDIte, Subtype.eta,
        OrderIso.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hEq⟩
    refine ⟨permFullTuple σ⁻¹ v, ⟨v, hv, rfl⟩, ?_⟩
    funext s
    let i : Fin r := σ⁻¹ ((S.orderIsoOfFin hS).symm s)
    have h1 := congrFun hEq (ψ ((S.orderIsoOfFin hS) i))
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq] at h1
    have h2 : ψ.symm (ψ ((S.orderIsoOfFin hS) i)) = (S.orderIsoOfFin hS) i :=
      ψ.symm_apply_apply _
    change (permFullTuple (Equiv.refl (Fin r))⁻¹ v)
      ⟨(S.orderIsoOfFin hS).symm (ψ.symm (ψ ((S.orderIsoOfFin hS) i))), Finset.mem_univ _⟩ =
      u (ψ ((S.orderIsoOfFin hS) i)) at h1
    rw [h2, OrderIso.symm_apply_apply] at h1
    have hψ_eq : ψ ((S.orderIsoOfFin hS) i) = ⟨s.val, hS_eq.symm ▸ s.property⟩ := by
      apply Subtype.ext
      rw [hψ_val i]
      have hσs : σ i = (S.orderIsoOfFin hS).symm s := by simp [i]
      rw [hσs]
      exact congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply s)
    rw [hψ_eq] at h1
    exact h1
  · rintro ⟨_, ⟨v, hv, rfl⟩, hEq_u⟩
    refine ⟨fun t : S ↦ u (ψ t), ⟨v, ⟨v, hv, ?_⟩, ?_⟩, ?_⟩
    · funext j; simp [permFullTuple_apply]
    · funext t
      let i : Fin r := (S.orderIsoOfFin hS).symm t
      have ht : t = (S.orderIsoOfFin hS) i := ((S.orderIsoOfFin hS).apply_symm_apply t).symm
      rw [ht]
      have hψ_eq : ψ ((S.orderIsoOfFin hS) i) =
          ⟨((S.orderIsoOfFin hS) (σ i)).val, hS_eq.symm ▸ ((S.orderIsoOfFin hS) (σ i)).property⟩ :=
        Subtype.ext (hψ_val i)
      rw [hψ_eq]
      have h1 := congrFun hEq_u ((S.orderIsoOfFin hS) (σ i))
      change permFullTuple σ⁻¹ v ⟨(S.orderIsoOfFin hS).symm ((S.orderIsoOfFin hS) (σ i)), _⟩ = _
        at h1
      change v ⟨(S.orderIsoOfFin hS).symm ((S.orderIsoOfFin hS) i), _⟩ = _
      rw [permFullTuple_apply, Equiv.Perm.inv_def] at h1
      refine Eq.trans ?_ h1
      congr 1; apply Subtype.ext
      simp only [OrderIso.symm_apply_apply, Equiv.symm_apply_apply]
    · funext w
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
      exact congrArg u (ψ.apply_symm_apply w)

lemma loebMeasure_iUnion_chamberSet {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r) :
    (loebMeasure n hn k) (⋃ σ : Equiv.Perm (Fin r), chamberSet S hS σ) = 1 := by
  have hbase : Tendsto (fun N : ℕ ↦ (N.descFactorial r : ℝ) / (N : ℝ) ^ r) atTop (𝓝 1) := by
    clear S hS
    induction r with
    | zero => simp
    | succ r ih =>
      have hmul : Tendsto (fun N : ℕ ↦ ((N.descFactorial r : ℝ) / (N : ℝ) ^ r) *
          ((1 : ℝ) - (r : ℝ) / (N : ℝ))) atTop (𝓝 ((1 : ℝ) * ((1 : ℝ) - 0))) :=
        ih.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (r : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
      simp only [mul_one, sub_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (r + 1)] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : r ≤ N), pow_succ]
      field_simp [hN_pos.ne']
  let injS : ∀ m, Finset (S → Fin (n m)) := fun m ↦
    Finset.univ.filter fun u : S → Fin (n m) ↦ Function.Injective u
  have hunion : (⋃ σ : Equiv.Perm (Fin r), chamberSet S hS σ) = internalSet S injS := by
    have hset : (⋃ σ : Equiv.Perm (Fin r), chamberSet (n := n) S hS σ) =
        ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))),
          chamberSet (n := n) S hS σ := by ext x; simp
    rw [hset]
    dsimp only [chamberSet]
    rw [internalSet_biUnion]
    congr 1; funext m; ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, chamberC, pullOrd_def,
      Finset.mem_map, Finset.mem_image, injS, Finset.mem_filter, mem_monoFin_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨σ, _, ⟨v, hv, rfl⟩, rfl⟩ a b hab
      have h1 : v ⟨σ⁻¹ ((S.orderIsoOfFin hS).symm a), Finset.mem_univ _⟩ =
          v ⟨σ⁻¹ ((S.orderIsoOfFin hS).symm b), Finset.mem_univ _⟩ := hab
      have h2 := Fin.mk.inj (hv.injective h1)
      exact (S.orderIsoOfFin hS).symm.injective (σ⁻¹.injective (Fin.ext h2))
    · intro hu
      let f : Fin r → Fin (n m) := fun i ↦ u ((S.orderIsoOfFin hS) i)
      have hf_inj : Function.Injective f := hu.comp (S.orderIsoOfFin hS).injective
      let img : Finset (Fin (n m)) := Finset.univ.image f
      have himg : #img = r := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      let eOrd : Fin r ≃o img := img.orderIsoOfFin himg
      let eRng : Fin r ≃ img :=
        Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
          ⟨fun a b hab ↦ hf_inj (Subtype.ext_iff.mp hab),
           fun y ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp y.property; ⟨i, Subtype.ext hi⟩⟩
      let τ : Equiv.Perm (Fin r) := eOrd.toEquiv.trans eRng.symm
      let v : FullTuple (n m) r := fun i ↦ u ((S.orderIsoOfFin hS) (τ i.val))
      have hv_mono : StrictMono (fun i : Fin r ↦ v ⟨i, Finset.mem_univ i⟩) := fun a b hab ↦ by
        have hval : ∀ i : Fin r, v ⟨i, Finset.mem_univ i⟩ = (eOrd i).val := fun i ↦
          congrArg Subtype.val (eRng.apply_symm_apply (eOrd i))
        dsimp only; rw [hval a, hval b]; exact eOrd.strictMono hab
      refine ⟨τ, permFullTuple τ⁻¹ v, ⟨v, hv_mono, ?_⟩, ?_⟩
      · funext j; simp [permFullTuple_apply]
      · funext x
        change permFullTuple τ⁻¹ v ⟨(S.orderIsoOfFin hS).symm x, _⟩ = u x
        rw [permFullTuple_apply, Equiv.Perm.inv_def]
        dsimp only [v]
        rw [Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
  rw [hunion]
  have hreal : (loebMeasure n hn k).real (internalSet S injS) = 1 := by
    rw [loebMeasure_real_internalSet]
    have hcard : ∀ m, (#(injS m) : ℝ) / (n m : ℝ) ^ #S =
        ((n m).descFactorial r : ℝ) / (n m : ℝ) ^ r := fun m ↦ by
      rw [hS]; congr 2
      have h1 : Fintype.card (S ↪ Fin (n m)) = (n m).descFactorial r := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hS]
      rw [← h1, ← Finset.card_univ]
      refine Finset.card_bij (fun u hu ↦ (⟨u, (Finset.mem_filter.mp hu).2⟩ : S ↪ Fin (n m)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
        (fun φ _ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.injective⟩, rfl⟩)
    simp_rw [hcard]
    have ht : Tendsto (fun m ↦ ((n m).descFactorial r : ℝ) / (n m : ℝ) ^ r)
        (freeUltrafilter : Filter ℕ) (𝓝 1) :=
      (hbase.comp hgrow).mono_left freeUltrafilter_le_atTop
    have hbdd' : Tendsto (fun m ↦ ((n m).descFactorial r : ℝ) / (n m : ℝ) ^ r)
        (freeUltrafilter : Filter ℕ)
        (𝓝 (ultraLim fun m ↦ ((n m).descFactorial r : ℝ) / (n m : ℝ) ^ r)) := by
      simpa [hcard, loebMeasure_real_internalSet] using
        (tendsto_ultraLim_of_bdd (Eventually.of_forall fun m ↦
          by simpa [hcard m] using density_mem_Icc (hn m) S (injS m))).1
    exact tendsto_nhds_unique hbdd' ht
  have hne_top : (loebMeasure n hn k) (internalSet S injS) ≠ ∞ := measure_ne_top _ _
  have h1 : ((loebMeasure n hn k) (internalSet S injS)).toReal = (1 : ℝ≥0∞).toReal := by
    simpa [Measure.real_def] using hreal
  exact (ENNReal.toReal_eq_toReal_iff' hne_top ENNReal.one_ne_top).mp h1

lemma symmCodeRV_eq_ordCodeRV_on_chamber_id {n : ℕ → ℕ} {k r : ℕ}
    (S : Finset (Fin k)) (hS : #S = r)
    (𝒞 : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s))
    {x : LoebSpace n k} (hx : x ∈ chamberSet S hS (Equiv.refl (Fin r)))
    (d : subIdx (r := k) S) :
    symmCodeRV (fun j ↦ symmFin (𝒞 #d.val.val (Finset.card_pos.mpr d.val.property.1)
      (by have := d.val.property.2; omega) j)) d.val.val rfl x =
      ordCodeRV (𝒞 #d.val.val (Finset.card_pos.mpr d.val.property.1)
        (by have := d.val.property.2; omega)) d.val.val rfl x := by
  rw [symmCodeRV_apply, ordCodeRV_apply]
  congr 1; funext j
  let Cj := 𝒞 #d.val.val (Finset.card_pos.mpr d.val.property.1)
    (by have := d.val.property.2; omega) j
  have hpull_eq : (fun m ↦ pullFinset (rfl : #d.val.val = #d.val.val) (symmFin Cj m)) =
      pullOrd d.val.val rfl (symmFin Cj) := by
    funext m
    rw [pullFinset_symm_eq_of_equiv rfl (isSymmTupleSet_symmFin Cj)
      (d.val.val.orderIsoOfFin rfl).toEquiv m]
    ext v; simp only [pullOrd_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hv ↦ ⟨fun i ↦ v ((d.val.val.orderIsoOfFin rfl) i.val), hv, ?_⟩,
      fun ⟨w, hw, hEq⟩ ↦ ?_⟩
    · funext u; exact congrArg v ((d.val.val.orderIsoOfFin rfl).apply_symm_apply u)
    · let eOrd := d.val.val.orderIsoOfFin rfl
      have hw_eq : (fun i : FullIdx #d.val.val ↦ v (eOrd.toEquiv i.val)) = w := funext fun i ↦ by
        have h1 := congrFun hEq (eOrd i.val)
        have hidx : (⟨eOrd.toEquiv.symm (eOrd i.val), Finset.mem_univ _⟩ : FullIdx #d.val.val) =
            i := Subtype.ext (eOrd.symm_apply_apply i.val)
        change w ⟨eOrd.toEquiv.symm (eOrd i.val), Finset.mem_univ _⟩ = v (eOrd.toEquiv i.val) at h1
        rw [hidx] at h1; exact h1.symm
      rw [hw_eq]; exact hw
  rw [hpull_eq]
  have hdS : d.val.val ⊆ S := (Finset.mem_filter.mp d.property).2.subset
  have hinter_eq :
      chamberSet (n := n) S hS (Equiv.refl (Fin r)) ∩
        internalSet d.val.val (pullOrd d.val.val rfl (symmFin Cj)) =
      chamberSet (n := n) S hS (Equiv.refl (Fin r)) ∩
        internalSet d.val.val (pullOrd d.val.val rfl Cj) := by
    rw [← internalSet_lift hdS (pullOrd d.val.val rfl (symmFin Cj)),
      ← internalSet_lift hdS (pullOrd d.val.val rfl Cj)]
    dsimp only [chamberSet]
    rw [internalSet_inter, internalSet_inter]
    congr 1; funext m; ext u
    simp only [Finset.mem_inter, mem_liftFinset, chamberC, pullOrd_def, Finset.mem_map,
      Finset.mem_image]
    have hmono_imp :
        (∃ a, (∃ v ∈ monoFin (n m) r, permFullTuple (Equiv.refl (Fin r))⁻¹ v = a) ∧
          (fun s : S ↦ a ⟨(S.orderIsoOfFin hS).symm s, Finset.mem_univ _⟩) = u) →
        (fun i : FullIdx #d.val.val ↦ u ⟨(d.val.val.orderIsoOfFin rfl i.val).val,
          hdS (d.val.val.orderIsoOfFin rfl i.val).property⟩) ∈ monoFin (n m) #d.val.val := by
      rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [mem_monoFin_iff] at hv ⊢
      intro a b hab
      have hord_lt : ((S.orderIsoOfFin hS).symm ⟨(d.val.val.orderIsoOfFin rfl a).val,
            hdS (d.val.val.orderIsoOfFin rfl a).property⟩) <
          ((S.orderIsoOfFin hS).symm ⟨(d.val.val.orderIsoOfFin rfl b).val,
            hdS (d.val.val.orderIsoOfFin rfl b).property⟩) := by
        rw [OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
        exact (d.val.val.orderIsoOfFin rfl).strictMono hab
      simpa [permFullTuple_apply] using hv hord_lt
    have hw_of_mono : ∀ (w : FullTuple (n m) #d.val.val),
        (fun x : d.val.val ↦ w ⟨(d.val.val.orderIsoOfFin rfl).symm x, Finset.mem_univ _⟩) =
          (fun x : d.val.val ↦ u ⟨x.val, hdS x.property⟩) →
        (fun i : FullIdx #d.val.val ↦ u ⟨(d.val.val.orderIsoOfFin rfl i.val).val,
          hdS (d.val.val.orderIsoOfFin rfl i.val).property⟩) ∈ monoFin (n m) #d.val.val →
        w ∈ monoFin (n m) #d.val.val := by
      intro w hEq hmon
      rw [mem_monoFin_iff] at hmon ⊢
      intro a b hab
      have ha := congrFun hEq (d.val.val.orderIsoOfFin rfl a)
      have hb := congrFun hEq (d.val.val.orderIsoOfFin rfl b)
      have hidxa : (⟨(d.val.val.orderIsoOfFin rfl).toEquiv.symm (d.val.val.orderIsoOfFin rfl a),
          Finset.mem_univ _⟩ : FullIdx #d.val.val) = ⟨a, Finset.mem_univ a⟩ :=
        Subtype.ext ((d.val.val.orderIsoOfFin rfl).symm_apply_apply a)
      have hidxb : (⟨(d.val.val.orderIsoOfFin rfl).toEquiv.symm (d.val.val.orderIsoOfFin rfl b),
          Finset.mem_univ _⟩ : FullIdx #d.val.val) = ⟨b, Finset.mem_univ b⟩ :=
        Subtype.ext ((d.val.val.orderIsoOfFin rfl).symm_apply_apply b)
      change w ⟨(d.val.val.orderIsoOfFin rfl).toEquiv.symm (d.val.val.orderIsoOfFin rfl a),
        Finset.mem_univ _⟩ = _ at ha
      change w ⟨(d.val.val.orderIsoOfFin rfl).toEquiv.symm (d.val.val.orderIsoOfFin rfl b),
        Finset.mem_univ _⟩ = _ at hb
      rw [hidxa] at ha; rw [hidxb] at hb
      dsimp only; rw [ha, hb]; exact hmon hab
    refine ⟨fun ⟨hc, w, hw, hEq⟩ ↦ ⟨hc, w, ?_, hEq⟩, fun ⟨hc, w, hw, hEq⟩ ↦ ⟨hc, w, ?_, hEq⟩⟩
    · have hmem : w ∈ symmFin Cj m ∩ monoFin (n m) #d.val.val :=
        Finset.mem_inter.mpr ⟨hw, hw_of_mono w hEq (hmono_imp hc)⟩
      rw [symmFin_inter_monoFin Cj m] at hmem; exact (Finset.mem_inter.mp hmem).1
    · have hmem : w ∈ Cj m ∩ monoFin (n m) #d.val.val :=
        Finset.mem_inter.mpr ⟨hw, hw_of_mono w hEq (hmono_imp hc)⟩
      rw [← symmFin_inter_monoFin Cj m] at hmem; exact (Finset.mem_inter.mp hmem).1
  refine propext ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · exact (hinter_eq ▸ ⟨hx, h1⟩ : x ∈ chamberSet (n := n) S hS (Equiv.refl (Fin r)) ∩
      internalSet d.val.val (pullOrd d.val.val rfl Cj)).2
  · exact (hinter_eq.symm ▸ ⟨hx, h2⟩ : x ∈ chamberSet (n := n) S hS (Equiv.refl (Fin r)) ∩
      internalSet d.val.val (pullOrd d.val.val rfl (symmFin Cj))).2

private noncomputable def ordCutSet {n : ℕ → ℕ} (q : ℚ) (m : ℕ) : Finset (FullTuple (n m) 1) :=
  Finset.univ.filter fun u : FullTuple (n m) 1 ↦
    ((u ⟨0, Finset.mem_univ _⟩ : ℕ) : ℝ) ≤ (q : ℝ) * (n m : ℝ)

private lemma symmCodeRV_congr_set {n : ℕ → ℕ} {k : ℕ}
    (𝒞 : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s))
    {S₁ S₂ : Finset (Fin k)} (h1a : 1 ≤ #S₁) (h1b : #S₁ ≤ k - 1)
    (h2a : 1 ≤ #S₂) (h2b : #S₂ ≤ k - 1) (hS : S₁ = S₂) :
    symmCodeRV (𝒞 #S₁ h1a h1b) S₁ rfl = symmCodeRV (𝒞 #S₂ h2a h2b) S₂ rfl := by
  subst hS; rfl

private lemma cutRank_symmCodeRV_singleton {n : ℕ → ℕ} {k : ℕ}
    (encQ : Unit ⊕ ℚ → ℕ) (qNat : ℕ → ℚ) (hk1 : 1 ≤ k - 1)
    (𝒞_ord : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s))
    (h𝒞1 : ∀ (q : ℚ),
      𝒞_ord 1 (le_refl 1) hk1 (Nat.pair (encQ (Sum.inr q)) 0) = ordCutSet q)
    {s : ℕ} (hs_eq : s = 1) (hs1 : 1 ≤ s) (hs2 : s ≤ k - 1)
    (S₀ : Finset (Fin k)) (hS₀ : #S₀ = s) (hS₀_one : #S₀ = 1) (x : LoebSpace n k) :
    bitSeries (fun m : ℕ ↦
      (1 / 4 : ℝ) < Int.fract ((3 : ℝ) ^ (Nat.pair (encQ (Sum.inr (qNat m))) 0) *
        symmCodeRV (fun j ↦ symmFin (𝒞_ord s hs1 hs2 j)) S₀ hS₀ x)) =
      bitSeries (fun m : ℕ ↦
        x ∈ internalSet S₀ (fun l ↦ pullFinset hS₀_one (ordCutSet (n := n) (qNat m) l))) := by
  subst hs_eq
  congr 1; funext m
  dsimp only [symmCodeRV]
  rw [← mem_iff_fract_bitSeries]
  have h1_perm : ∀ {l : ℕ} (v : FullTuple (n l) 1),
      permFullTuple (1 : Equiv.Perm (Fin 1)) v = v :=
    fun v ↦ funext fun j ↦ by rw [permFullTuple_apply]; congr 1
  have hmem_iff : ∀ l (u : S₀ → Fin (n l)),
      u ∈ pullFinset hS₀ (symmFin (𝒞_ord 1 hs1 hs2 (Nat.pair (encQ (Sum.inr (qNat m))) 0)) l) ↔
        u ∈ pullFinset hS₀_one (ordCutSet (n := n) (qNat m) l) := by
    intro l u
    have h𝒞_eq : 𝒞_ord 1 hs1 hs2 (Nat.pair (encQ (Sum.inr (qNat m))) 0) = ordCutSet (qNat m) := by
      convert h𝒞1 (qNat m)
    rw [h𝒞_eq]
    simp only [mem_symmFin_iff, mem_pullFinset_iff, Finset.mem_inter]
    refine ⟨?_, ?_⟩
    · rintro ⟨σ, hσ_mem⟩
      have hσ : σ = 1 := Subsingleton.elim σ 1
      rw [hσ, h1_perm] at hσ_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ_mem.2).2⟩
    · intro hcut
      refine ⟨1, ?_⟩
      rw [h1_perm]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ absurd hab (by omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcut).2⟩⟩
  refine propext ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · convert hm using 2; ext l u; exact (hmem_iff l u).symm
  · convert hm using 2; ext l u; exact hmem_iff l u

lemma exists_symm_lower_comp {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {k r : ℕ} (hr : 1 ≤ r)
    (S : Finset (Fin k)) (hS : #S = r)
    (E₀ : ∀ m, Finset (FullTuple (n m) r)) (hE₀ : IsSymmTupleSet E₀) :
    ∃ (𝒞_symm : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s))
      (h : (subIdx (r := k) S → ℝ) → ℝ),
      (∀ s hs1 hs2 j, IsSymmTupleSet (𝒞_symm s hs1 hs2 j)) ∧
      Measurable h ∧
      (loebMeasure n hn k)[(internalSet S (fun m ↦ pullFinset hS (E₀ m))).indicator
        (1 : LoebSpace n k → ℝ) | loebLower n k S] =ᵐ[loebMeasure n hn k]
        fun x ↦ h (fun d : subIdx (r := k) S ↦
          symmCodeRV (𝒞_symm #d.val.val (Finset.card_pos.mpr d.val.property.1)
            (by have := d.val.property.2; omega)) d.val.val rfl x) := by
  classical
  let μk := loebMeasure n hn k
  let ES : Set (LoebSpace n k) := internalSet S (fun m ↦ pullFinset hS (E₀ m))
  let f : LoebSpace n k → ℝ := μk[ES.indicator (1 : LoebSpace n k → ℝ) | loebLower n k S]
  obtain ⟨G₀, hG₀_sub, hG₀_cnt, _, hG₀_meas⟩ :=
    extract_lower_generators hn (by simpa using S.card_le_univ)
      (stronglyMeasurable_condExp (μ := μk) (f := ES.indicator (1 : LoebSpace n k → ℝ))).measurable
  choose 𝒞_ord0 h𝒞_ord0 using fun (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ k - 1) ↦
    exists_ord_seq_of_countable (k := k) (s := s)
      (fun d _ ↦ G₀ d) (fun d _ ↦ hG₀_sub d) (fun d _ ↦ hG₀_cnt d)
  obtain ⟨encQ, hencQ⟩ := Countable.exists_injective_nat (Unit ⊕ ℚ)
  let decQ : ℕ → Unit ⊕ ℚ := Function.invFun encQ
  let cutSet : ℚ → ∀ m, Finset (FullTuple (n m) 1) := ordCutSet (n := n)
  let 𝒞_ord : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s) :=
    fun s hs1 hs2 j ↦
      if h1 : s = 1 then
        match decQ (Nat.unpair j).1 with
        | Sum.inl () => 𝒞_ord0 s hs1 hs2 (Nat.unpair j).2
        | Sum.inr q => h1 ▸ cutSet q
      else 𝒞_ord0 s hs1 hs2 j
  have h𝒞_ord : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ k - 1) (d : LowerIdx k k) (hd : #d.val = s),
      MeasurableSpace.generateFrom (G₀ d) ≤
        MeasurableSpace.comap (ordCodeRV (𝒞_ord s hs1 hs2) d.val hd) inferInstance := by
    intro s hs1 hs2 d hd
    refine (h𝒞_ord0 s hs1 hs2 d hd).trans ?_
    rw [comap_ordCodeRV_eq_generateFrom, comap_ordCodeRV_eq_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨j, rfl⟩
    by_cases h1 : s = 1
    · have hdec_inl : decQ (encQ (Sum.inl ())) = Sum.inl () :=
        Function.leftInverse_invFun hencQ (Sum.inl ())
      refine ⟨Nat.pair (encQ (Sum.inl ())) j, ?_⟩
      simp [𝒞_ord, h1, Nat.unpair_pair, hdec_inl]
    · exact ⟨j, by simp [𝒞_ord, h1]⟩
  let Y_ord : LowerIdx k k → LoebSpace n k → ℝ := fun d ↦ ordCodeRV
    (𝒞_ord #d.val (Finset.card_pos.mpr d.property.1) (by have := d.property.2; omega)) d.val rfl
  have hf_ord_meas : Measurable[⨆ (d : LowerIdx k k) (_ : d.val ⊂ S),
      MeasurableSpace.comap (Y_ord d) inferInstance] f :=
    hG₀_meas.mono (iSup₂_mono fun d _ ↦ h𝒞_ord #d.val (Finset.card_pos.mpr d.property.1)
      (by have := d.property.2; omega) d rfl) le_rfl
  let g_ord : LoebSpace n k → (subIdx (r := k) S → ℝ) := fun x d ↦ Y_ord d.val x
  have hf_comap : Measurable[MeasurableSpace.comap g_ord inferInstance] f := by
    have hm := hf_ord_meas
    have hsup : (⨆ (d : LowerIdx k k) (_ : d.val ⊂ S),
        MeasurableSpace.comap (Y_ord d) inferInstance) =
        MeasurableSpace.comap g_ord MeasurableSpace.pi := by
      change (⨆ (d : LowerIdx k k) (_ : d.val ⊂ S), MeasurableSpace.comap (Y_ord d) inferInstance) =
        MeasurableSpace.comap g_ord
          (⨆ d : subIdx (r := k) S, MeasurableSpace.comap (fun v : subIdx (r := k) S → ℝ ↦ v d)
            inferInstance)
      rw [MeasurableSpace.comap_iSup]
      refine le_antisymm (iSup₂_le fun d hdS ↦ ?_) (iSup_le fun d ↦ ?_)
      · let dSub : subIdx (r := k) S := ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdS⟩⟩
        have hcomp : MeasurableSpace.comap g_ord
            (MeasurableSpace.comap (fun v : subIdx (r := k) S → ℝ ↦ v dSub) inferInstance) =
            MeasurableSpace.comap (Y_ord d) inferInstance := by
          rw [MeasurableSpace.comap_comp]; rfl
        rw [← hcomp]
        exact le_iSup (fun c : subIdx (r := k) S ↦
          MeasurableSpace.comap g_ord (MeasurableSpace.comap (fun v ↦ v c) inferInstance)) dSub
      · exact le_iSup₂_of_le (f := fun c _ ↦ MeasurableSpace.comap (Y_ord c) inferInstance)
          d.val (Finset.mem_filter.mp d.property).2
            (by simp [g_ord, MeasurableSpace.comap_comp]; rfl)
    rwa [hsup] at hm
  obtain ⟨h_raw, hh_raw_meas, hh_raw_eq⟩ := exists_measurable_comp_of_comap g_ord hf_comap
  let h : (subIdx (r := k) S → ℝ) → ℝ := fun v ↦ max 0 (min 1 (h_raw v))
  have hh_meas : Measurable h := measurable_const.max (measurable_const.min hh_raw_meas)
  have hh_Icc : ∀ v, h v ∈ Set.Icc (0 : ℝ) 1 := fun v ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hf0 : (0 : LoebSpace n k → ℝ) ≤ᵐ[μk] f :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hf1 : f ≤ᵐ[μk] fun _ ↦ (1 : ℝ) := by
    have hle : ES.indicator (1 : LoebSpace n k → ℝ) ≤ fun _ ↦ (1 : ℝ) := fun x ↦ by
      by_cases hx : x ∈ ES <;> simp [hx]
    have hm := condExp_mono (μ := μk) (m := loebLower n k S)
      ((integrable_const (1 : ℝ)).indicator
        (loebSub_le n k S _ (measurableSet_loebSub_internalSet _ _)))
      (integrable_const (1 : ℝ)) (Eventually.of_forall hle)
    rwa [condExp_const (loebLower_le n k S)] at hm
  have hf_ae_clamp : f =ᵐ[μk] fun x ↦ h (g_ord x) := by
    filter_upwards [hf0, hf1] with x hx0 hx1
    rw [Pi.zero_apply] at hx0
    have hfx : f x = h_raw (g_ord x) := congrFun hh_raw_eq x
    dsimp only [h]; rw [← hfx, min_eq_right hx1, max_eq_right hx0]
  let 𝒞_symm : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s) :=
    fun s hs1 hs2 j ↦ symmFin (𝒞_ord s hs1 hs2 j)
  let Y_symm : LowerIdx k k → LoebSpace n k → ℝ := fun d ↦ symmCodeRV
    (𝒞_symm #d.val (Finset.card_pos.mpr d.property.1) (by have := d.property.2; omega)) d.val rfl
  let actSub : Equiv.Perm (Fin r) → subIdx (r := k) S → subIdx (r := k) S := fun σ d ↦
    ⟨⟨mapEmb (permSubset S hS σ).toEmbedding d.val.val,
      Finset.card_pos.mp (by rw [card_mapEmb]; exact Finset.card_pos.mpr d.val.property.1),
      by rw [card_mapEmb]; have := d.val.property.2; omega⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _,
       mapEmb_permSubset_ssubset S hS σ (Finset.mem_filter.mp d.property).2⟩⟩
  have hact_id : ∀ d : subIdx (r := k) S, actSub (Equiv.refl (Fin r)) d = d := fun d ↦ by
    apply Subtype.ext; apply Subtype.ext
    ext v; simp only [actSub, mapEmb_def, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨?_, fun hv ↦ ⟨v, hv, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      by_cases hwS : w ∈ S <;> simp [permSubset, hw]
    · have hvS : v ∈ S := (Finset.mem_filter.mp d.property).2.1 hv
      simp [permSubset]
  let g_symm_σ : Equiv.Perm (Fin r) → LoebSpace n k → ℝ := fun σ x ↦
    h (fun d : subIdx (r := k) S ↦ Y_symm (actSub σ d).val x)
  have hagree_id : ∀ x ∈ chamberSet S hS (Equiv.refl (Fin r)),
      h (g_ord x) = g_symm_σ (Equiv.refl (Fin r)) x := fun x hx ↦
    congrArg h (funext fun d ↦ by
      rw [hact_id d]; exact (symmCodeRV_eq_ordCodeRV_on_chamber_id S hS 𝒞_ord hx d).symm)
  have hchamber_agree : ∀ σ : Equiv.Perm (Fin r),
      μk ({x | x ∈ chamberSet S hS σ ∧ h (g_ord x) ≠ g_symm_σ σ x}) = 0 := by
    intro σ
    let τ := permSubset S hS σ
    let ι := τ.toEmbedding
    let fσ : LoebSpace n k → ℝ := fun x ↦
      h (fun d : subIdx (r := k) S ↦
        bitSeries (fun j ↦
          x ∈ internalSet (mapEmb ι d.val.val)
            (mapCEmb ι d.val.val (pullOrd d.val.val rfl
              (𝒞_ord #d.val.val (Finset.card_pos.mpr d.val.property.1)
                (by have := d.val.property.2; omega) j)))))
    have hfσ_lower : Measurable[loebLower n k S] fσ := by
      refine hh_meas.comp (@Measurable.of_eval _ _ _ (loebLower n k S) _ _ fun d ↦ ?_)
      have hsub : mapEmb ι d.val.val ⊂ S :=
        mapEmb_permSubset_ssubset S hS σ (Finset.mem_filter.mp d.property).2
      refine (measurable_bitSeries _).mono (le_trans ?_ (loebSub_le_loebLower hsub)) le_rfl
      rw [loebSub_eq]; refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨j, rfl⟩; exact mem_internalAlgebra_iff.mpr ⟨_, rfl⟩
    let ℐ := (subIdx (r := k) S × ℕ) ⊕ (subIdx (r := k) S × ℕ) ⊕ Unit
    let T_idx : ℐ → Finset (Fin k) :=
      Sum.elim (fun p ↦ p.1.val.val) (Sum.elim (fun p ↦ p.1.val.val) (fun _ ↦ S))
    let C_idx : ∀ i : ℐ, ∀ m, Finset (T_idx i → Fin (n m)) :=
      Sum.rec
        (fun p ↦ pullOrd p.1.val.val rfl
          (𝒞_ord #p.1.val.val (Finset.card_pos.mpr p.1.val.property.1)
            (by have := p.1.val.property.2; omega) p.2))
        (Sum.rec
          (fun p m ↦ pullFinset (rfl : #p.1.val.val = #p.1.val.val)
            (𝒞_symm #p.1.val.val (Finset.card_pos.mpr p.1.val.property.1)
              (by have := p.1.val.property.2; omega) p.2 m))
          (fun _ ↦ chamberC S hS (Equiv.refl (Fin r))))
    let decode : (ℐ → Bool) → ℝ × ℝ × Bool := fun b ↦
      (h (fun d : subIdx (r := k) S ↦ bitSeries (fun j ↦ b (Sum.inl (d, j)) = true)),
       h (fun d : subIdx (r := k) S ↦ bitSeries (fun j ↦ b (Sum.inr (Sum.inl (d, j))) = true)),
       b (Sum.inr (Sum.inr ())))
    have hdecode_meas : Measurable decode := by
      refine Measurable.prodMk
        (hh_meas.comp (Measurable.of_eval fun d ↦
          (measurable_bitSeries (fun j : ℕ ↦ {b : ℐ → Bool | b (Sum.inl (d, j)) = true})).mono
            (MeasurableSpace.generateFrom_le fun A hA ↦ by
              rcases hA with ⟨j, rfl⟩
              exact @measurable_pi_apply ℐ (fun _ ↦ Bool) _ (Sum.inl (d, j)) {true}
                (measurableSet_singleton true)) le_rfl))
        (Measurable.prodMk
          (hh_meas.comp (Measurable.of_eval fun d ↦
            (measurable_bitSeries
              (fun j : ℕ ↦ {b : ℐ → Bool | b (Sum.inr (Sum.inl (d, j))) = true})).mono
              (MeasurableSpace.generateFrom_le fun A hA ↦ by
                rcases hA with ⟨j, rfl⟩
                exact @measurable_pi_apply ℐ (fun _ ↦ Bool) _ (Sum.inr (Sum.inl (d, j))) {true}
                  (measurableSet_singleton true)) le_rfl))
          (@measurable_pi_apply ℐ (fun _ ↦ Bool) _ (Sum.inr (Sum.inr ()))))
    let Φ₀ : LoebSpace n k → (ℐ → Bool) := fun x i ↦ indBool (internalSet (T_idx i) (C_idx i)) x
    let Φσ : LoebSpace n k → (ℐ → Bool) := fun x i ↦
      indBool (internalSet (mapEmb ι (T_idx i)) (mapCEmb ι (T_idx i) (C_idx i))) x
    have hΦ₀_meas : Measurable Φ₀ := Measurable.of_eval fun i ↦
      measurable_indBool (loebSub_le n k _ _ (measurableSet_loebSub_internalSet _ _))
    have hΦσ_meas : Measurable Φσ := Measurable.of_eval fun i ↦
      measurable_indBool (loebSub_le n k _ _ (measurableSet_loebSub_internalSet _ _))
    have hdec₀ : (fun x : LoebSpace n k ↦
        (h (g_ord x), g_symm_σ (Equiv.refl (Fin r)) x,
          indBool (chamberSet S hS (Equiv.refl (Fin r))) x)) = decode ∘ Φ₀ := by
      funext x; refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · dsimp only [Function.comp_apply, decode, Φ₀, T_idx, C_idx, g_ord, Y_ord]
        congr 1; funext d; rw [ordCodeRV_apply]; congr 1; funext j
        exact propext (indBool_eq_true _ _).symm
      · dsimp only [Function.comp_apply, decode, Φ₀, T_idx, C_idx, g_symm_σ, Y_symm, symmCodeRV]
        congr 1; funext d; rw [hact_id d]; congr 1; funext j
        exact propext (indBool_eq_true _ _).symm
    have hdecσ : (fun x : LoebSpace n k ↦
        (fσ x, g_symm_σ σ x, indBool (chamberSet S hS σ) x)) = decode ∘ Φσ := by
      funext x; refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only [Function.comp_apply, decode, Φσ, T_idx, C_idx, fσ]
        exact congrArg h (funext fun d ↦ congrArg bitSeries (funext fun j ↦
          propext (indBool_eq_true _ _).symm))
      · dsimp only [Function.comp_apply, decode, Φσ, T_idx, C_idx, g_symm_σ]
        let φ : Fin k ≃ (Finset.univ : Finset (Fin k)) :=
          τ.trans (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _).symm
        have hι_eq : equivEmb φ = τ.toEmbedding := by ext v; simp [equivEmb_def, φ]
        refine congrArg h (funext fun d ↦ ?_)
        have hsym := symmCodeRV_emb_eq φ d.val.val (rfl : #d.val.val = #d.val.val)
          (𝒞_symm #d.val.val (Finset.card_pos.mpr d.val.property.1)
            (by have := d.val.property.2; omega)) (fun j ↦ isSymmTupleSet_symmFin _) x
        have hcard_eq : symmCodeRV (𝒞_symm #(mapEmb ι d.val.val)
              (by rw [card_mapEmb]; exact Finset.card_pos.mpr d.val.property.1)
              (by rw [card_mapEmb]; have := d.val.property.2; omega))
            (mapEmb ι d.val.val) rfl x = symmCodeRV (𝒞_symm #d.val.val
              (Finset.card_pos.mpr d.val.property.1) (by have := d.val.property.2; omega))
            (mapEmb (equivEmb φ) d.val.val)
            ((card_mapEmb (equivEmb φ) d.val.val).trans rfl) x := by
          have hgen : ∀ (s₁ : ℕ) (hs₁ : 1 ≤ s₁) (hs₂ : s₁ ≤ k - 1)
              (hB₁ : #(mapEmb (equivEmb φ) d.val.val) = s₁),
              symmCodeRV (𝒞_symm s₁ hs₁ hs₂) (mapEmb (equivEmb φ) d.val.val) hB₁ x =
                symmCodeRV (𝒞_symm #d.val.val (Finset.card_pos.mpr d.val.property.1)
                  (by have := d.val.property.2; omega)) (mapEmb (equivEmb φ) d.val.val)
                  ((card_mapEmb (equivEmb φ) d.val.val).trans rfl) x := by
            intro s₁ hs₁ hs₂ hB₁
            have hs_eq : s₁ = #d.val.val := hB₁.symm.trans (card_mapEmb (equivEmb φ) d.val.val)
            subst hs_eq; rfl
          simp only [ι, ← hι_eq]; exact hgen _ _ _ _
        dsimp only [Y_symm, actSub]; rw [hcard_eq, ← hsym]
        dsimp only [T_idx, C_idx, Sum.elim_inr, Sum.elim_inl]
        exact congrArg bitSeries (funext fun j ↦ propext (indBool_eq_true _ _).symm)
      · dsimp only [Function.comp_apply, decode, Φσ]
        exact (congrArg (fun E ↦ indBool E x) (mapCEmb_permSubset_chamber S hS σ)).symm
    have hjoint_eq :
        μk.map (fun x ↦ (fσ x, g_symm_σ σ x, indBool (chamberSet S hS σ) x)) =
          μk.map (fun x ↦ (h (g_ord x), g_symm_σ (Equiv.refl (Fin r)) x,
            indBool (chamberSet S hS (Equiv.refl (Fin r))) x)) := by
      rw [hdecσ, hdec₀, ← Measure.map_map hdecode_meas hΦσ_meas,
        ← Measure.map_map hdecode_meas hΦ₀_meas, map_bit_cylinder_emb_eq hn ι T_idx C_idx]
    let BadTriple : Set (ℝ × ℝ × Bool) := {p | p.2.2 = true ∧ p.1 ≠ p.2.1}
    have hBad_meas : MeasurableSet BadTriple :=
      (measurable_snd.comp measurable_snd (measurableSet_singleton true)).inter
        (measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)).compl
    have hfσ_eq_gsymm : μk ({x | x ∈ chamberSet S hS σ ∧ fσ x ≠ g_symm_σ σ x}) = 0 := by
      have hpre₀ : (fun x ↦ (h (g_ord x), g_symm_σ (Equiv.refl (Fin r)) x,
          indBool (chamberSet S hS (Equiv.refl (Fin r))) x)) ⁻¹' BadTriple = ∅ := by
        ext x; simp only [BadTriple, Set.mem_preimage, Set.mem_ofPred_eq, indBool_eq_true,
          Set.mem_empty_iff_false, iff_false, not_and, not_ne_iff]
        exact hagree_id x
      have hpreσ : (fun x ↦ (fσ x, g_symm_σ σ x, indBool (chamberSet S hS σ) x)) ⁻¹' BadTriple =
          {x | x ∈ chamberSet S hS σ ∧ fσ x ≠ g_symm_σ σ x} := by ext x; simp [BadTriple]
      have hm_r : Measurable (fun x : LoebSpace n k ↦
          (fσ x, g_symm_σ σ x, indBool (chamberSet S hS σ) x)) := by
        rw [hdecσ]; exact hdecode_meas.comp hΦσ_meas
      have hm_0 : Measurable (fun x : LoebSpace n k ↦
          (h (g_ord x), g_symm_σ (Equiv.refl (Fin r)) x,
            indBool (chamberSet S hS (Equiv.refl (Fin r))) x)) := by
        rw [hdec₀]; exact hdecode_meas.comp hΦ₀_meas
      rw [← hpreσ, ← Measure.map_apply hm_r hBad_meas, hjoint_eq,
        Measure.map_apply hm_0 hBad_meas, hpre₀, measure_empty]
    have hfσ_eq_f : fσ =ᵐ[μk] h ∘ g_ord := by
      have hES_meas : MeasurableSet ES := loebSub_le n k S _ (measurableSet_loebSub_internalSet _ _)
      have hES_int : Integrable (ES.indicator (1 : LoebSpace n k → ℝ)) μk :=
        (integrable_const (1 : ℝ)).indicator hES_meas
      have h_ce_eq : fσ =ᵐ[μk] f := by
        refine ae_eq_condExp_of_forall_setIntegral_eq (loebLower_le n k S) hES_int
          (fun A _ _ ↦ (Integrable.of_bound
            ((hfσ_lower.mono (loebLower_le n k S) le_rfl).aestronglyMeasurable) 1
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hh_Icc _).1]; exact (hh_Icc _).2)).integrableOn)
          ?_ (hfσ_lower.aestronglyMeasurable)
        let GenItem := Σ T : {T : Finset (Fin k) // T ⊂ S}, ∀ m, Finset (T.val → Fin (n m))
        let PiGen : Set (Set (LoebSpace n k)) :=
          {A | ∃ s : Finset GenItem, A = ⋂ p ∈ s, internalSet p.1.val p.2}
        have hgen_lower : loebLower n k S = MeasurableSpace.generateFrom PiGen := by
          refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
          · rw [loebLower_eq]; refine iSup₂_le fun T hT ↦ ?_
            have hTS : T ⊂ S := Finset.mem_ssubsets.mp hT
            rw [loebSub_eq]; refine MeasurableSpace.generateFrom_mono fun A hA ↦ ?_
            rcases mem_internalAlgebra_iff.mp hA with ⟨C, rfl⟩
            exact ⟨{⟨⟨T, hTS⟩, C⟩}, by simp⟩
          · rintro _ ⟨s, rfl⟩
            exact MeasurableSet.biInter s.countable_toSet fun p _ ↦
              loebSub_le_loebLower p.1.property _ (measurableSet_loebSub_internalSet _ _)
        have hpi_lower : IsPiSystem PiGen := by
          rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ _
          exact ⟨s₁ ∪ s₂, by ext x; simp [or_imp, forall_and]⟩
        let ν₁ : Measure (LoebSpace n k) := μk.withDensity fun x ↦ ENNReal.ofReal (fσ x)
        let ν₂ : Measure (LoebSpace n k) := μk.restrict ES
        have : IsFiniteMeasure ν₁ := by
          refine ⟨?_⟩
          calc ν₁ Set.univ = ∫⁻ x, ENNReal.ofReal (fσ x) ∂μk := by
                rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
            _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μk :=
                lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (hh_Icc _).2
            _ < ∞ := by simp [ENNReal.one_lt_top]
        have : IsFiniteMeasure ν₂ :=
          ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
              exact measure_lt_top _ _⟩
        have hagree_PiGen : ∀ A ∈ PiGen, ν₁ A = ν₂ A := by
          rintro _ ⟨s, rfl⟩
          let Ar : Set (LoebSpace n k) := ⋂ p ∈ s, internalSet p.1.val p.2
          have hAr_meas : MeasurableSet Ar := MeasurableSet.biInter s.countable_toSet fun p _ ↦
            loebSub_le n k _ _ (measurableSet_loebSub_internalSet _ _)
          let unmapT : ∀ {T : Finset (Fin k)}, T ⊆ S → Finset (Fin k) := fun {T} hTS ↦
            T.attach.map ⟨fun v ↦ τ.symm v.val, fun v₁ v₂ h ↦ Subtype.ext (τ.symm.injective h)⟩
          have hmap_unmap : ∀ {T : Finset (Fin k)} (hTS : T ⊆ S),
              mapEmb ι (unmapT hTS) = T := by
            intro T hTS; ext v
            simp only [mapEmb_def, unmapT, ι, Equiv.coe_toEmbedding, Finset.mem_map]
            refine ⟨?_, fun hv ↦ ⟨τ.symm v, ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩,
              τ.apply_symm_apply v⟩⟩
            rintro ⟨w, hw, rfl⟩; rcases hw with ⟨u, _, rfl⟩
            change τ (τ.symm u.val) ∈ T; rw [τ.apply_symm_apply]; exact u.property
          have hunmap_ssub : ∀ {T : Finset (Fin k)} (hTS : T ⊂ S),
              unmapT hTS.1 ⊂ S := by
            intro T hTS
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, fun hEq ↦ ?_⟩
            · intro w hw
              rcases Finset.mem_map.mp hw with ⟨u, _, rfl⟩
              have huS : u.val ∈ S := hTS.1 u.property
              simp only [Function.Embedding.coeFn_mk, τ, permSubset, Equiv.coe_fn_symm_mk,
                huS, ↓reduceDIte]
              exact ((S.orderIsoOfFin hS) _).property
            · have h1 := Finset.card_lt_card hTS
              have h2 : #(unmapT hTS.1) = #T := by
                dsimp only [unmapT]; rw [Finset.card_map, Finset.card_attach]
              rw [hEq] at h2; omega
          let T_p : GenItem → Finset (Fin k) := fun p ↦ unmapT p.1.property.1
          let hmap_p_sub : ∀ p : GenItem, mapEmb ι (T_p p) = p.1.val := fun p ↦
            hmap_unmap p.1.property.1
          let transportC : ∀ {S₁ S₂ : Finset (Fin k)}, S₁ = S₂ →
              (∀ m, Finset (S₂ → Fin (n m))) → (∀ m, Finset (S₁ → Fin (n m))) := by
            intro S₁ S₂ hEq; subst hEq; exact id
          let C_p : ∀ p : GenItem, ∀ m, Finset (T_p p → Fin (n m)) := fun p m ↦
            (transportC (hmap_p_sub p) p.2 m).map
              (Equiv.arrowCongr (equivMapEmb ι (T_p p)).symm (Equiv.refl (Fin (n m)))).toEmbedding
          have hmap_p : ∀ p : GenItem,
              internalSet p.1.val p.2 =
                internalSet (mapEmb ι (T_p p)) (mapCEmb ι (T_p p) (C_p p)) := by
            intro p
            have haux : ∀ (S₁ : Finset (Fin k)) (hS₁ : mapEmb ι (T_p p) = S₁)
                (Q : ∀ m, Finset (S₁ → Fin (n m))),
                internalSet S₁ Q =
                  internalSet (mapEmb ι (T_p p))
                    (mapCEmb ι (T_p p) (fun m ↦ (transportC hS₁ Q m).map
                      (Equiv.arrowCongr
                        (equivMapEmb ι (T_p p)).symm (Equiv.refl (Fin (n m)))).toEmbedding)) := by
              intro S₁ hS₁; subst hS₁; intro Q; congr 1; funext m; ext u
              simp only [transportC, id_eq, mapCEmb_def, Finset.mem_map, Equiv.coe_toEmbedding]
              refine ⟨fun hu ↦ ⟨_, ⟨u, hu, rfl⟩, ?_⟩, fun ⟨_, ⟨v, hv, rfl⟩, hEq⟩ ↦ ?_⟩
              · funext w; exact congrArg u ((equivMapEmb ι (T_p p)).apply_symm_apply w)
              · have hvu : v = u := funext fun w ↦
                  (congrArg v ((equivMapEmb ι (T_p p)).apply_symm_apply w)).symm.trans
                    (congrFun hEq w)
                rwa [← hvu]
            exact haux p.1.val (hmap_p_sub p) p.2
          let A₀ : Set (LoebSpace n k) := ⋂ p ∈ s, internalSet (T_p p) (C_p p)
          have hA₀_lower : MeasurableSet[loebLower n k S] A₀ :=
            MeasurableSet.biInter s.countable_toSet fun p _ ↦
              loebSub_le_loebLower (hunmap_ssub p.1.property) _
                (measurableSet_loebSub_internalSet _ _)
          have hA₀_meas : MeasurableSet A₀ := loebLower_le n k S A₀ hA₀_lower
          let ℐ' := (subIdx (r := k) S × ℕ) ⊕ s ⊕ Unit
          let T' : ℐ' → Finset (Fin k) :=
            Sum.elim (fun p ↦ p.1.val.val) (Sum.elim (fun p : s ↦ T_p p.val) (fun _ ↦ S))
          let C' : ∀ i : ℐ', ∀ m, Finset (T' i → Fin (n m)) :=
            Sum.rec
              (fun p ↦ pullOrd p.1.val.val rfl
                (𝒞_ord #p.1.val.val (Finset.card_pos.mpr p.1.val.property.1)
                  (by have := p.1.val.property.2; omega) p.2))
              (Sum.rec (fun p : s ↦ C_p p.val) (fun _ m ↦ pullFinset hS (E₀ m)))
          let decode' : (ℐ' → Bool) → ℝ × Bool × Bool := fun b ↦
            (h (fun d : subIdx (r := k) S ↦ bitSeries (fun j ↦ b (Sum.inl (d, j)) = true)),
             indBool {b' : ℐ' → Bool | ∀ p : s, b' (Sum.inr (Sum.inl p)) = true} b,
             b (Sum.inr (Sum.inr ())))
          have hset_eq : {b' : ℐ' → Bool | ∀ p : s, b' (Sum.inr (Sum.inl p)) = true} =
              ⋂ p : s, (fun f : ℐ' → Bool ↦ f (Sum.inr (Sum.inl p))) ⁻¹' {true} := by ext b'; simp
          have hdecode'_meas : Measurable decode' := by
            dsimp only [decode']
            refine Measurable.prodMk
              (hh_meas.comp (Measurable.of_eval fun d ↦
                (measurable_bitSeries
                  (fun j : ℕ ↦ {b : ℐ' → Bool | b (Sum.inl (d, j)) = true})).mono
                  (MeasurableSpace.generateFrom_le fun A hA ↦ by
                    rcases hA with ⟨j, rfl⟩
                    exact @measurable_pi_apply ℐ' (fun _ ↦ Bool) _ (Sum.inl (d, j)) {true}
                      (measurableSet_singleton true)) le_rfl))
              (Measurable.prodMk
                (measurable_indBool (by
                  rw [hset_eq]
                  exact MeasurableSet.iInter fun p ↦
                    @measurable_pi_apply ℐ' (fun _ ↦ Bool) _ (Sum.inr (Sum.inl p)) {true}
                      (measurableSet_singleton true)))
                (@measurable_pi_apply ℐ' (fun _ ↦ Bool) _ (Sum.inr (Sum.inr ()))))
          let Ψ₀ : LoebSpace n k → (ℐ' → Bool) := fun x i ↦
            indBool (internalSet (T' i) (C' i)) x
          let Ψr : LoebSpace n k → (ℐ' → Bool) := fun x i ↦
            indBool (internalSet (mapEmb ι (T' i)) (mapCEmb ι (T' i) (C' i))) x
          have hΨ₀_meas : Measurable Ψ₀ := Measurable.of_eval fun i ↦
            measurable_indBool (loebSub_le n k _ _ (measurableSet_loebSub_internalSet _ _))
          have hΨr_meas : Measurable Ψr := Measurable.of_eval fun i ↦
            measurable_indBool (loebSub_le n k _ _ (measurableSet_loebSub_internalSet _ _))
          have hdec₀' : (fun x ↦ (h (g_ord x), indBool A₀ x, indBool ES x)) = decode' ∘ Ψ₀ := by
            funext x; refine Prod.ext ?_ (Prod.ext ?_ rfl)
            · dsimp only [Function.comp_apply, decode', Ψ₀, T', C', g_ord, Y_ord]
              congr 1; funext d; rw [ordCodeRV_apply]; congr 1; funext j
              exact propext (indBool_eq_true _ _).symm
            · dsimp only [Function.comp_apply, decode', Ψ₀, T', C', A₀]
              by_cases hx : x ∈ ⋂ p ∈ s, internalSet (T_p p) (C_p p)
              · rw [(indBool_eq_true _ x).mpr hx]
                exact ((indBool_eq_true _ _).mpr fun (p : s) ↦
                  (indBool_eq_true _ x).mpr (Set.mem_iInter₂.mp hx p.val p.property)).symm
              · rw [(indBool_eq_false _ x).mpr hx]
                refine ((indBool_eq_false _ _).mpr fun hall ↦ hx ?_).symm
                change ∀ p : s, indBool (internalSet (T_p p.val) (C_p p.val)) x = true at hall
                exact Set.mem_iInter₂.mpr fun p hp ↦ (indBool_eq_true _ x).mp (hall ⟨p, hp⟩)
          have hdecr' : (fun x ↦ (fσ x, indBool Ar x, indBool ES x)) = decode' ∘ Ψr := by
            funext x; refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · dsimp only [Function.comp_apply, decode', Ψr, T', C', fσ]
              congr 1; funext d; congr 1; funext j; exact propext (indBool_eq_true _ _).symm
            · dsimp only [Function.comp_apply, decode', Ψr, Ar]
              by_cases hx : x ∈ ⋂ p ∈ s, internalSet p.1.val p.2
              · rw [(indBool_eq_true _ x).mpr hx]
                refine ((indBool_eq_true _ _).mpr fun (p : s) ↦ (indBool_eq_true _ x).mpr ?_).symm
                change x ∈ internalSet (mapEmb ι (T_p p.val)) (mapCEmb ι (T_p p.val) (C_p p.val))
                rw [← hmap_p p.val]; exact Set.mem_iInter₂.mp hx p.val p.property
              · rw [(indBool_eq_false _ x).mpr hx]
                refine ((indBool_eq_false _ _).mpr fun hall ↦ hx ?_).symm
                refine Set.mem_iInter₂.mpr fun p hp ↦ ?_
                rw [hmap_p p]; exact (indBool_eq_true _ x).mp (hall ⟨p, hp⟩)
            · dsimp only [Function.comp_apply, decode', Ψr, T', C', ES]
              exact congrArg (fun E ↦ indBool E x)
                (mapCEmb_permSubset_pullFinset_self S hS σ E₀ hE₀).symm
          have hmap_eq' : μk.map (fun x ↦ (fσ x, indBool Ar x, indBool ES x)) =
              μk.map (fun x ↦ (h (g_ord x), indBool A₀ x, indBool ES x)) := by
            rw [hdecr', hdec₀', ← Measure.map_map hdecode'_meas hΨr_meas,
              ← Measure.map_map hdecode'_meas hΨ₀_meas, map_bit_cylinder_emb_eq hn ι T' C']
          let F_ind : (ℝ × Bool × Bool) → ℝ := fun q ↦ if q.2.1 then q.1 else 0
          have hF_meas : Measurable F_ind :=
            Measurable.ite (measurable_fst.comp measurable_snd (measurableSet_singleton true))
              measurable_fst measurable_const
          have hm_r : Measurable (fun x : LoebSpace n k ↦ (fσ x, indBool Ar x, indBool ES x)) := by
            rw [hdecr']; exact hdecode'_meas.comp hΨr_meas
          have hm_0 : Measurable (fun x : LoebSpace n k ↦
              (h (g_ord x), indBool A₀ x, indBool ES x)) := by
            rw [hdec₀']; exact hdecode'_meas.comp hΨ₀_meas
          have hint_eq1 : (∫ x in Ar, fσ x ∂μk) = ∫ x in A₀, h (g_ord x) ∂μk := by
            have h1 := integral_map (μ := μk) hm_r.aemeasurable hF_meas.aestronglyMeasurable
            have h2 := integral_map (μ := μk) hm_0.aemeasurable hF_meas.aestronglyMeasurable
            rw [hmap_eq', h2] at h1
            have hc_r : (fun x ↦ F_ind (fσ x, indBool Ar x, indBool ES x)) =
                Ar.indicator fσ := by
              ext x; dsimp only [F_ind]; by_cases hx : x ∈ Ar <;> simp [hx]
            have hc_0 : (fun x ↦ F_ind (h (g_ord x), indBool A₀ x, indBool ES x)) =
                A₀.indicator (fun y ↦ h (g_ord y)) := by
              ext x; dsimp only [F_ind]; by_cases hx : x ∈ A₀ <;> simp [hx]
            rw [hc_r, integral_indicator hAr_meas, hc_0, integral_indicator hA₀_meas] at h1
            exact h1.symm
          let G_ind : (ℝ × Bool × Bool) → ℝ := fun q ↦ if q.2.1 ∧ q.2.2 then 1 else 0
          have hG_meas : Measurable G_ind :=
            Measurable.ite
              (((measurable_fst.comp measurable_snd) (measurableSet_singleton true)).inter
                ((measurable_snd.comp measurable_snd) (measurableSet_singleton true)))
              measurable_const measurable_const
          have hint_eq2 : μk.real (Ar ∩ ES) = μk.real (A₀ ∩ ES) := by
            have h1 := integral_map (μ := μk) hm_r.aemeasurable hG_meas.aestronglyMeasurable
            have h2 := integral_map (μ := μk) hm_0.aemeasurable hG_meas.aestronglyMeasurable
            rw [hmap_eq', h2] at h1
            have hc_r : (fun x ↦ G_ind (fσ x, indBool Ar x, indBool ES x)) =
                (Ar ∩ ES).indicator (1 : LoebSpace n k → ℝ) := by
              ext x; dsimp only [G_ind]
              by_cases h1x : x ∈ Ar <;> by_cases h2x : x ∈ ES <;> simp [h1x, h2x]
            have hc_0 : (fun x ↦ G_ind (h (g_ord x), indBool A₀ x, indBool ES x)) =
                (A₀ ∩ ES).indicator (1 : LoebSpace n k → ℝ) := by
              ext x; dsimp only [G_ind]
              by_cases h1x : x ∈ A₀ <;> by_cases h2x : x ∈ ES <;> simp [h1x, h2x]
            rw [hc_r, integral_indicator (hAr_meas.inter hES_meas),
              hc_0, integral_indicator (hA₀_meas.inter hES_meas)] at h1
            simpa using h1.symm
          have hreal_eq : ∫ x in Ar, fσ x ∂μk = μk.real (Ar ∩ ES) := by
            calc ∫ x in Ar, fσ x ∂μk = ∫ x in A₀, h (g_ord x) ∂μk := hint_eq1
              _ = ∫ x in A₀, f x ∂μk :=
                  setIntegral_congr_ae hA₀_meas (hf_ae_clamp.symm.mono fun _ hx _ ↦ hx)
              _ = ∫ x in A₀, ES.indicator (1 : LoebSpace n k → ℝ) x ∂μk :=
                  setIntegral_condExp (loebLower_le n k S) hES_int hA₀_lower
              _ = μk.real (A₀ ∩ ES) := by
                  rw [setIntegral_indicator hES_meas]; simp [Set.inter_comm]
              _ = μk.real (Ar ∩ ES) := hint_eq2.symm
          have hv1 : ν₁ Ar = ENNReal.ofReal (∫ x in Ar, fσ x ∂μk) := by
            rw [withDensity_apply _ hAr_meas,
              ofReal_integral_eq_lintegral_ofReal
                ((Integrable.of_bound
                  ((hfσ_lower.mono (loebLower_le n k S) le_rfl).aestronglyMeasurable) 1
                  (Eventually.of_forall fun x ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hh_Icc _).1]
                    exact (hh_Icc _).2)).integrableOn)
                (Eventually.of_forall fun _ ↦ (hh_Icc _).1)]
          have hv2 : ν₂ Ar = ENNReal.ofReal (μk.real (Ar ∩ ES)) := by
            rw [Measure.restrict_apply hAr_meas, Set.inter_comm, Measure.real_def,
              ENNReal.ofReal_toReal (measure_ne_top μk _)]
          rw [hv1, hv2, hreal_eq]
        have htrim : ν₁.trim (loebLower_le n k S) = ν₂.trim (loebLower_le n k S) := by
          refine @ext_of_generate_finite (LoebSpace n k) (loebLower n k S) _ _ PiGen
            hgen_lower hpi_lower inferInstance (fun A hA ↦ ?_) ?_
          · have hA_low : MeasurableSet[loebLower n k S] A := by
              rw [hgen_lower]; exact MeasurableSpace.measurableSet_generateFrom hA
            rw [trim_measurableSet_eq (loebLower_le n k S) hA_low,
              trim_measurableSet_eq (loebLower_le n k S) hA_low]
            exact hagree_PiGen A hA
          · rw [trim_measurableSet_eq (loebLower_le n k S) MeasurableSet.univ,
              trim_measurableSet_eq (loebLower_le n k S) MeasurableSet.univ]
            have huniv_pi : (Set.univ : Set (LoebSpace n k)) ∈ PiGen := ⟨∅, by simp⟩
            exact hagree_PiGen Set.univ huniv_pi
        intro A hA_low
        have hev := congrArg (fun m : @Measure (LoebSpace n k) (loebLower n k S) ↦ m A) htrim
        rw [trim_measurableSet_eq (loebLower_le n k S) hA_low,
          trim_measurableSet_eq (loebLower_le n k S) hA_low,
          withDensity_apply _ (loebLower_le n k S A hA_low),
          Measure.restrict_apply (loebLower_le n k S A hA_low)] at hev
        have h_ofReal :
            ENNReal.ofReal (∫ x in A, fσ x ∂μk) = ENNReal.ofReal (μk.real (A ∩ ES)) := by
          calc ENNReal.ofReal (∫ x in A, fσ x ∂μk)
              = ∫⁻ x in A, ENNReal.ofReal (fσ x) ∂μk :=
                ofReal_integral_eq_lintegral_ofReal
                  ((Integrable.of_bound
                    ((hfσ_lower.mono (loebLower_le n k S) le_rfl).aestronglyMeasurable) 1
                    (Eventually.of_forall fun x ↦ by
                      rw [Real.norm_eq_abs, abs_of_nonneg (hh_Icc _).1]
                      exact (hh_Icc _).2)).integrableOn)
                  (Eventually.of_forall fun _ ↦ (hh_Icc _).1)
            _ = μk (A ∩ ES) := hev.trans (by rw [Set.inter_comm])
            _ = ENNReal.ofReal (μk.real (A ∩ ES)) := by
                rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μk _)]
        have h_real_int : ∫ x in A, fσ x ∂μk = μk.real (A ∩ ES) :=
          (ENNReal.ofReal_eq_ofReal_iff
            (setIntegral_nonneg (loebLower_le n k S A hA_low) fun _ _ ↦ (hh_Icc _).1)
            measureReal_nonneg).mp h_ofReal
        rw [h_real_int, setIntegral_indicator hES_meas]
        simp
      exact h_ce_eq.trans hf_ae_clamp
    have hsub : {x | x ∈ chamberSet S hS σ ∧ h (g_ord x) ≠ g_symm_σ σ x} ⊆
        {x | x ∈ chamberSet S hS σ ∧ fσ x ≠ g_symm_σ σ x} ∪ {x | fσ x ≠ h (g_ord x)} := by
      rintro x ⟨hxC, hne⟩
      by_cases h1 : fσ x = g_symm_σ σ x
      · exact Or.inr (fun h2 ↦ hne (h2.symm.trans h1))
      · exact Or.inl ⟨hxC, h1⟩
    exact measure_mono_null hsub (measure_union_null hfσ_eq_gsymm (ae_iff.mp hfσ_eq_f))
  have hunion1 : μk (⋃ σ : Equiv.Perm (Fin r), chamberSet S hS σ) = 1 :=
    loebMeasure_iUnion_chamberSet hn hgrow S hS
  have hcompl0 : μk ((⋃ σ : Equiv.Perm (Fin r), chamberSet S hS σ)ᶜ) = 0 := by
    have hmeas_u : MeasurableSet (⋃ σ : Equiv.Perm (Fin r), chamberSet S hS σ) :=
      MeasurableSet.iUnion fun σ ↦ loebSub_le n k S _ (measurableSet_loebSub_internalSet _ _)
    rw [measure_compl hmeas_u (measure_ne_top μk _), hunion1, measure_univ, tsub_self]
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine ⟨𝒞_symm, h, fun s hs1 hs2 j ↦ isSymmTupleSet_symmFin _, hh_meas, ?_⟩
    refine hf_ae_clamp.trans (ae_iff.mpr ?_)
    have hsub_all : {x | ¬ (h (g_ord x) = h (fun d : subIdx (r := k) S ↦ Y_symm d.val x))} ⊆
        (⋃ σ : Equiv.Perm (Fin 1), chamberSet S hS σ)ᶜ ∪
          ⋃ σ : Equiv.Perm (Fin 1), {x | x ∈ chamberSet S hS σ ∧ h (g_ord x) ≠ g_symm_σ σ x} := by
      intro x hx
      by_cases hu : x ∈ ⋃ σ : Equiv.Perm (Fin 1), chamberSet S hS σ
      · rcases Set.mem_iUnion.mp hu with ⟨σ, hxσ⟩
        have hσ1 : σ = Equiv.refl (Fin 1) := Subsingleton.elim _ _
        refine Or.inr (Set.mem_iUnion.mpr ⟨σ, hxσ, fun heq ↦ hx ?_⟩)
        rw [hσ1] at heq; dsimp only [g_symm_σ] at heq
        simpa [hact_id] using heq
      · exact Or.inl hu
    exact measure_mono_null hsub_all
      (measure_union_null hcompl0 (measure_iUnion_null hchamber_agree))
  · have hk1 : 1 ≤ k - 1 := by
      have hle := S.card_le_univ; simp only [Fintype.card_fin] at hle; omega
    let qNat : ℕ → ℚ := fun m ↦ (Encodable.decode (α := ℚ) m).getD 0
    have hqNat_surj : Function.Surjective qNat := fun q ↦
      ⟨Encodable.encode q, by simp [qNat, Encodable.encodek]⟩
    let cutRank : ℝ → ℝ := fun t ↦
      bitSeries (fun m : ℕ ↦
        (1 / 4 : ℝ) < Int.fract ((3 : ℝ) ^ (Nat.pair (encQ (Sum.inr (qNat m))) 0) * t))
    have hcutRank_meas : Measurable cutRank :=
      (measurable_bitSeries (fun m : ℕ ↦
        {t : ℝ | (1 / 4 : ℝ) < Int.fract ((3 : ℝ) ^ (Nat.pair (encQ (Sum.inr (qNat m))) 0) * t)}))
      |>.mono
        (MeasurableSpace.generateFrom_le fun A hA ↦ by
          rcases hA with ⟨m, rfl⟩
          exact (measurable_fract.comp (measurable_const.mul measurable_id)) measurableSet_Ioi)
        le_rfl
    let di : Fin r → subIdx (r := k) S := fun i ↦
      ⟨⟨{((S.orderIsoOfFin hS) i).val}, Finset.singleton_nonempty _,
        by rw [Finset.card_singleton]; omega⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         ⟨Finset.singleton_subset_iff.mpr ((S.orderIsoOfFin hS) i).property, fun hsub ↦ by
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_singleton, hS] at hcard; omega⟩⟩⟩
    have h𝒞1_cut : ∀ q : ℚ,
        𝒞_ord 1 (le_refl 1) hk1 (Nat.pair (encQ (Sum.inr q)) 0) = ordCutSet q := by
      intro q
      have hdec_inr : decQ (encQ (Sum.inr q)) = Sum.inr q :=
        Function.leftInverse_invFun hencQ (Sum.inr q)
      simp [𝒞_ord, Nat.unpair_pair, hdec_inr, cutSet]
    have hcutRank_eq : ∀ (i : Fin r) (x : LoebSpace n k),
        cutRank (Y_symm (di i).val x) =
          bitSeries (fun m : ℕ ↦
            x ∈ internalSet ({((S.orderIsoOfFin hS) i).val} : Finset (Fin k))
              (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet (qNat m) l))) :=
      fun i x ↦ cutRank_symmCodeRV_singleton encQ qNat hk1 𝒞_ord h𝒞1_cut
        (Finset.card_singleton _) _ _
        ({((S.orderIsoOfFin hS) i).val} : Finset (Fin k))
        (Finset.card_singleton _) (Finset.card_singleton _) x
    let isChamberVec : Equiv.Perm (Fin r) → (subIdx (r := k) S → ℝ) → Prop := fun σ v ↦
      ∀ (a b : Fin r), a < b → cutRank (v (di (σ b))) < cutRank (v (di (σ a)))
    have hisChamber_meas : ∀ σ : Equiv.Perm (Fin r), MeasurableSet {v | isChamberVec σ v} := by
      intro σ
      rw [show {v | isChamberVec σ v} =
          ⋂ (a : Fin r) (b : Fin r) (_ : a < b),
            {v : subIdx (r := k) S → ℝ | cutRank (v (di (σ b))) < cutRank (v (di (σ a)))} from by
        ext v; simp [isChamberVec]]
      exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hcutRank_meas.comp (measurable_pi_apply _))
          (hcutRank_meas.comp (measurable_pi_apply _))
    have hisChamber_uniq : ∀ {σ₁ σ₂ : Equiv.Perm (Fin r)} (v : subIdx (r := k) S → ℝ),
        isChamberVec σ₁ v → isChamberVec σ₂ v → σ₁ = σ₂ := by
      intro σ₁ σ₂ v h1 h2
      ext a
      induction ha : a.val using Nat.strong_induction_on generalizing a with
      | _ m ih =>
        let b : Fin r := σ₁⁻¹ (σ₂ a)
        have hb_eq : σ₁ b = σ₂ a := σ₁.apply_symm_apply _
        by_cases hlt : b < a
        · have hprev : σ₁ b = σ₂ b := Fin.ext (ih b.val (ha ▸ hlt) b rfl)
          exact absurd (σ₂.injective (hprev.symm.trans hb_eq)) hlt.ne
        · by_cases hgt : a < b
          · let c : Fin r := σ₂⁻¹ (σ₁ a)
            have hc_eq : σ₂ c = σ₁ a := σ₂.apply_symm_apply _
            have hca : a < c := by
              by_contra hle
              rcases lt_or_eq_of_le (not_lt.mp hle) with hltc | hca_eq
              · have hprevc : σ₁ c = σ₂ c := Fin.ext (ih c.val (ha ▸ hltc) c rfl)
                exact absurd (σ₁.injective (hprevc.trans hc_eq)) hltc.ne
              · rw [hca_eq] at hc_eq
                exact absurd (σ₁.injective (hc_eq.symm.trans hb_eq.symm)) hgt.ne
            have hc1 := h1 a b hgt
            have hc2 := h2 a c hca
            rw [hb_eq] at hc1
            rw [hc_eq] at hc2
            linarith
          · have hba : b = a := Fin.ext (by omega)
            have heq_σ : σ₂ a = σ₁ a := by rw [← hb_eq, hba]
            exact congrArg Fin.val heq_σ.symm
    let h_final : (subIdx (r := k) S → ℝ) → ℝ := fun v ↦
      ∑ σ : Equiv.Perm (Fin r),
        {w | isChamberVec σ w}.indicator (fun w ↦ h (fun d ↦ w (actSub σ d))) v
    have hh_final_meas : Measurable h_final :=
      Finset.measurable_sum Finset.univ fun σ _ ↦
        (hh_meas.comp (Measurable.of_eval fun d ↦ measurable_pi_apply _)).indicator
          (hisChamber_meas σ)
    have hchamber_vec_null : ∀ σ : Equiv.Perm (Fin r),
        μk ({x | x ∈ chamberSet S hS σ ∧
          ¬ isChamberVec σ (fun d : subIdx (r := k) S ↦ Y_symm d.val x)}) = 0 := by
      intro σ
      have hsub_tie : {x | x ∈ chamberSet S hS σ ∧
          ¬ isChamberVec σ (fun d : subIdx (r := k) S ↦ Y_symm d.val x)} ⊆
          ⋃ (a : Fin r) (b : Fin r) (_ : a < b),
            {x : LoebSpace n k | ∀ q : ℚ,
              x ∈ internalSet ({((S.orderIsoOfFin hS) (σ a)).val} : Finset (Fin k))
                (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet q l)) ↔
              x ∈ internalSet ({((S.orderIsoOfFin hS) (σ b)).val} : Finset (Fin k))
                (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet q l))} := by
        rintro x ⟨hxc, hnot⟩
        simp only [isChamberVec, not_forall, not_lt] at hnot
        rcases hnot with ⟨a, b, hab, hle⟩
        refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hab, fun q ↦ ?_⟩⟩⟩
        have himp : ∀ m : ℕ,
            x ∈ internalSet ({((S.orderIsoOfFin hS) (σ b)).val} : Finset (Fin k))
              (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet (qNat m) l)) →
            x ∈ internalSet ({((S.orderIsoOfFin hS) (σ a)).val} : Finset (Fin k))
              (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet (qNat m) l)) := by
          intro m hmb
          let sa := ((S.orderIsoOfFin hS) (σ a)).val
          let sb := ((S.orderIsoOfFin hS) (σ b)).val
          have hsubb : ({sb} : Finset (Fin k)) ⊆ S :=
            Finset.singleton_subset_iff.mpr ((S.orderIsoOfFin hS) (σ b)).property
          have hsuba : ({sa} : Finset (Fin k)) ⊆ S :=
            Finset.singleton_subset_iff.mpr ((S.orderIsoOfFin hS) (σ a)).property
          rw [← internalSet_lift hsubb] at hmb
          have hinter : x ∈ internalSet S (fun l ↦
              chamberC S hS σ l ∩
              liftFinset hsubb (pullFinset (Finset.card_singleton sb) (cutSet (qNat m) l))) := by
            rw [← internalSet_inter]; exact ⟨hxc, hmb⟩
          rw [← internalSet_lift hsuba]
          refine Set.mem_of_mem_of_subset hinter
            ((internalSet_subset_iff hn S _ _).mpr (Eventually.of_forall fun l u hu ↦ ?_))
          simp only [Finset.mem_inter, chamberC, pullOrd_def, Finset.mem_map, Finset.mem_image,
            mem_monoFin_iff, mem_liftFinset, mem_pullFinset_iff, cutSet] at hu ⊢
          rcases hu with ⟨⟨_, ⟨v, hv, rfl⟩, hEq⟩, hle_b⟩
          have ha_eq := congrFun hEq ((S.orderIsoOfFin hS) (σ a))
          have hb_eq := congrFun hEq ((S.orderIsoOfFin hS) (σ b))
          change (permFullTuple σ⁻¹ v)
            ⟨(S.orderIsoOfFin hS).symm ((S.orderIsoOfFin hS) (σ a)), Finset.mem_univ _⟩ =
            u ((S.orderIsoOfFin hS) (σ a)) at ha_eq
          change (permFullTuple σ⁻¹ v)
            ⟨(S.orderIsoOfFin hS).symm ((S.orderIsoOfFin hS) (σ b)), Finset.mem_univ _⟩ =
            u ((S.orderIsoOfFin hS) (σ b)) at hb_eq
          simp only [OrderIso.symm_apply_apply, permFullTuple_apply, Equiv.Perm.inv_def,
            Equiv.symm_apply_apply] at ha_eq hb_eq
          have hlt_v : v ⟨a, Finset.mem_univ a⟩ < v ⟨b, Finset.mem_univ b⟩ := hv hab
          rw [ha_eq, hb_eq] at hlt_v
          have hlt_r : ((u ((S.orderIsoOfFin hS) (σ a)) : ℕ) : ℝ) <
              ((u ((S.orderIsoOfFin hS) (σ b)) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_v
          let e_sa : ({sa} : Finset (Fin k)) ≃ Fin 1 :=
            Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (Finset.card_singleton sa))
          let e_sb : ({sb} : Finset (Fin k)) ≃ Fin 1 :=
            Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (Finset.card_singleton sb))
          have h_sa : (⟨(e_sa.symm 0).val, hsuba (e_sa.symm 0).property⟩ : S) =
              (S.orderIsoOfFin hS) (σ a) :=
            Subtype.ext (Finset.mem_singleton.mp (e_sa.symm 0).property)
          have h_sb : (⟨(e_sb.symm 0).val, hsubb (e_sb.symm 0).property⟩ : S) =
              (S.orderIsoOfFin hS) (σ b) :=
            Subtype.ext (Finset.mem_singleton.mp (e_sb.symm 0).property)
          simp only [ordCutSet, Finset.mem_filter, Finset.mem_univ, true_and] at hle_b ⊢
          change ((u ⟨(e_sb.symm 0).val, hsubb (e_sb.symm 0).property⟩ : ℕ) : ℝ) ≤
            (qNat m : ℝ) * (n l : ℝ) at hle_b
          change ((u ⟨(e_sa.symm 0).val, hsuba (e_sa.symm 0).property⟩ : ℕ) : ℝ) ≤
            (qNat m : ℝ) * (n l : ℝ)
          rw [h_sb] at hle_b; rw [h_sa]
          exact le_trans hlt_r.le hle_b
        have heq_bit : ∀ m : ℕ,
            (x ∈ internalSet ({((S.orderIsoOfFin hS) (σ a)).val} : Finset (Fin k))
              (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet (qNat m) l))) ↔
            (x ∈ internalSet ({((S.orderIsoOfFin hS) (σ b)).val} : Finset (Fin k))
              (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet (qNat m) l))) := by
          intro m
          by_contra hdiff
          have hstrict : ∃ m₀ : ℕ,
              (x ∈ internalSet ({((S.orderIsoOfFin hS) (σ a)).val} : Finset (Fin k))
                (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet (qNat m₀) l))) ∧
              ¬ (x ∈ internalSet ({((S.orderIsoOfFin hS) (σ b)).val} : Finset (Fin k))
                (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet (qNat m₀) l))) := by
            refine ⟨m, ?_⟩
            by_cases ha_m : x ∈ internalSet ({((S.orderIsoOfFin hS) (σ a)).val} : Finset (Fin k))
              (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet (qNat m) l))
            · exact ⟨ha_m, fun hb_m ↦ hdiff ⟨fun _ ↦ hb_m, fun _ ↦ ha_m⟩⟩
            · exact absurd ⟨fun h ↦ absurd h ha_m, fun h ↦ absurd (himp m h) ha_m⟩ hdiff
          have hlt_series :
              cutRank (Y_symm (di (σ b)).val x) < cutRank (Y_symm (di (σ a)).val x) := by
            rw [hcutRank_eq (σ b) x, hcutRank_eq (σ a) x]
            rcases hstrict with ⟨m₀, ha₀, hb₀⟩
            refine (summable_bitSeries _).tsum_lt_tsum (i := m₀) (fun l ↦ ?_) ?_
              (summable_bitSeries _)
            · dsimp only; split_ifs with hb_l ha_l
              · exact le_rfl
              · exact absurd (himp l hb_l) ha_l
              · positivity
              · exact le_rfl
            · dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb₀,
                ite_eq_left_iff.mpr fun h ↦ absurd ha₀ h]
              positivity
          linarith
        rcases hqNat_surj q with ⟨m, hm_eq⟩
        rw [← hm_eq]; exact heq_bit m
      refine measure_mono_null hsub_tie (measure_iUnion_null fun a ↦ measure_iUnion_null fun b ↦
        measure_iUnion_null fun hab ↦ ?_)
      let sa := ((S.orderIsoOfFin hS) (σ a)).val
      let sb := ((S.orderIsoOfFin hS) (σ b)).val
      have hne_ab : sa ≠ sb := fun hEq ↦ hab.ne
        (σ.injective ((S.orderIsoOfFin hS).injective (Subtype.ext hEq)))
      let E_cut : Fin k → ℚ → Set (LoebSpace n k) := fun v q ↦
        internalSet ({v} : Finset (Fin k))
          (fun l ↦ pullFinset (Finset.card_singleton v) (cutSet q l))
      suffices hreal0 :
          μk.real {x : LoebSpace n k | ∀ q : ℚ, x ∈ E_cut sa q ↔ x ∈ E_cut sb q} = 0 from
        (measureReal_eq_zero_iff (measure_ne_top μk _)).mp hreal0
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg; rw [zero_add]
      obtain ⟨K : ℕ, hK⟩ := exists_nat_gt (18 / ε)
      have hK_pos : 0 < K := by
        by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0
        have : (0 : ℝ) < 18 / ε := by positivity
        linarith
      have hsubK : {x : LoebSpace n k | ∀ q : ℚ, x ∈ E_cut sa q ↔ x ∈ E_cut sb q} ⊆
          ⋃ c ∈ Finset.range (K + 1),
            (E_cut sa ((c : ℚ) / (K : ℚ)) \ E_cut sa (((c : ℚ) - 1) / (K : ℚ))) ∩
            (E_cut sb ((c : ℚ) / (K : ℚ)) \ E_cut sb (((c : ℚ) - 1) / (K : ℚ))) := by
        intro x hx
        let P : ℕ → Prop := fun c ↦ x ∈ E_cut sa ((c : ℚ) / (K : ℚ))
        have hPK : P K := by
          have huniv : E_cut sa ((K : ℚ) / (K : ℚ)) = Set.univ := by
            have hfn : (fun l ↦ pullFinset (Finset.card_singleton sa)
                (cutSet ((K : ℚ) / (K : ℚ)) l)) = fun _ ↦ Finset.univ := by
              funext l; ext u; simp only [mem_pullFinset_iff, cutSet, ordCutSet, Finset.mem_filter,
                Finset.mem_univ, true_and, iff_true]
              rw [div_self (Nat.cast_ne_zero.mpr hK_pos.ne'), Rat.cast_one, one_mul]
              exact Nat.cast_le.mpr (u ((Fintype.equivFinOfCardEq _).symm 0)).isLt.le
            dsimp only [E_cut]; rw [hfn, internalSet_univ]
          dsimp only [P]; rw [huniv]; trivial
        let c₀ := Nat.find (⟨K, hPK⟩ : ∃ c, P c)
        have hc₀_le : c₀ ≤ K := Nat.find_le hPK
        have hc₀_mem : P c₀ := Nat.find_spec (⟨K, hPK⟩ : ∃ c, P c)
        have hc₀_not_prev : x ∉ E_cut sa (((c₀ : ℚ) - 1) / (K : ℚ)) := by
          rcases hc₀_eq : c₀ with _ | c'
          · have hemp : E_cut sa ((((0 : ℕ) : ℚ) - 1) / (K : ℚ)) = ∅ := by
              have hfn : (fun l ↦ pullFinset (Finset.card_singleton sa)
                  (cutSet ((((0 : ℕ) : ℚ) - 1) / (K : ℚ)) l)) = fun _ ↦ ∅ := by
                funext l; ext u
                simp only [mem_pullFinset_iff, cutSet, ordCutSet, Finset.mem_filter,
                  Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                have hpos : (0 : ℝ) < (n l : ℝ) := Nat.cast_pos.mpr (hn l)
                have hneg : (((((0 : ℕ) : ℚ) - 1) / (K : ℚ) : ℚ) : ℝ) < 0 := by
                  push_cast; exact div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr hK_pos)
                have hneg_r : (((((0 : ℕ) : ℚ) - 1) / (K : ℚ) : ℚ) : ℝ) * (n l : ℝ) < 0 :=
                  mul_neg_of_neg_of_pos hneg hpos
                intro hle; exact absurd (Nat.cast_nonneg _) (not_le.mpr (hle.trans_lt hneg_r))
              dsimp only [E_cut]; rw [hfn, internalSet_empty]
            rw [hemp]; exact Set.notMem_empty x
          · have hmin := Nat.find_min (⟨K, hPK⟩ : ∃ c, P c) (by omega : c' < c₀)
            have heq : (((c' + 1 : ℕ) : ℚ) - 1) / (K : ℚ) = (c' : ℚ) / (K : ℚ) := by push_cast; ring
            rwa [heq]
        refine Set.mem_iUnion.mpr ⟨c₀, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        exact ⟨⟨hc₀_mem, hc₀_not_prev⟩, ⟨(hx _).mp hc₀_mem, fun h ↦ hc₀_not_prev ((hx _).mpr h)⟩⟩
      have hband_real : ∀ c ∈ Finset.range (K + 1),
          μk.real ((E_cut sa ((c : ℚ) / (K : ℚ)) \ E_cut sa (((c : ℚ) - 1) / (K : ℚ))) ∩
            (E_cut sb ((c : ℚ) / (K : ℚ)) \ E_cut sb (((c : ℚ) - 1) / (K : ℚ)))) ≤
            (3 / (K : ℝ)) ^ 2 := by
        intro c _
        let Band (v : Fin k) (l : ℕ) : Finset (({v} : Finset (Fin k)) → Fin (n l)) :=
          pullFinset (Finset.card_singleton v) (cutSet ((c : ℚ) / (K : ℚ)) l) \
            pullFinset (Finset.card_singleton v) (cutSet (((c : ℚ) - 1) / (K : ℚ)) l)
        have hdiff_eq : ∀ v : Fin k,
            E_cut v ((c : ℚ) / (K : ℚ)) \ E_cut v (((c : ℚ) - 1) / (K : ℚ)) =
              internalSet ({v} : Finset (Fin k)) (Band v) := fun v ↦ internalSet_sdiff _ _ _
        rw [hdiff_eq sa, hdiff_eq sb,
          loebReal_inter_singleton hn sa sb hne_ab (Band sa) (Band sb), sq]
        have hband_one : ∀ v : Fin k,
            μk.real (internalSet ({v} : Finset (Fin k)) (Band v)) ≤ 3 / (K : ℝ) := fun v ↦ by
          rw [loebMeasure_real_internalSet]
          have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
          have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK_pos
          have h3K_bdd : (3 / (K : ℝ)) ∈ Set.Icc (0 : ℝ) 3 :=
            ⟨by positivity, by rw [div_le_iff₀ hK_pos_r]; linarith⟩
          refine (ultraLim_le_of_eventually_le (c := 0) (d := 3)
            (Eventually.of_forall fun l ↦
              ⟨(density_mem_Icc (hn l) {v} (Band v l)).1,
               (density_mem_Icc (hn l) {v} (Band v l)).2.trans (by norm_num)⟩)
            (Eventually.of_forall fun _ ↦ h3K_bdd)
            (Filter.mem_of_superset (freeUltrafilter_le_atTop (hgrow.eventually_ge_atTop K))
              fun l hmK ↦ ?_)).trans_eq (ultraLim_const (3 / (K : ℝ)))
          dsimp only [Set.mem_ofPred_eq] at hmK ⊢
          have hpos : (0 : ℝ) < (n l : ℝ) ^ #({v} : Finset (Fin k)) := by have := hn l; positivity
          rw [div_le_iff₀ hpos, Finset.card_singleton, pow_one]
          let lo : ℤ := ⌊(((c : ℝ) - 1) / (K : ℝ)) * (n l : ℝ)⌋
          let hi : ℤ := ⌊((c : ℝ) / (K : ℝ)) * (n l : ℝ)⌋
          have hsub_fin : (Band v l).image (fun w ↦ (w ⟨v, Finset.mem_singleton_self v⟩).val) ⊆
              (Finset.Icc lo hi).image Int.toNat := by
            intro y hy; rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
            simp only [Band, Finset.mem_sdiff, mem_pullFinset_iff, cutSet, ordCutSet,
              Finset.mem_filter, Finset.mem_univ, true_and] at hw
            have hw_eq : (Fintype.equivFinOfCardEq ((Fintype.card_coe ({v} : Finset (Fin k))).trans
                (Finset.card_singleton v))).symm 0 = ⟨v, Finset.mem_singleton_self v⟩ :=
              Subtype.ext (Finset.mem_singleton.mp ((Fintype.equivFinOfCardEq
                ((Fintype.card_coe ({v} : Finset (Fin k))).trans
                  (Finset.card_singleton v))).symm 0).property)
            rw [hw_eq] at hw; push_cast at hw
            refine Finset.mem_image.mpr ⟨((w ⟨v, Finset.mem_singleton_self v⟩ : ℕ) : ℤ),
              Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
            · rw [Int.floor_le_iff]; push_cast; linarith [hw.2]
            · exact Int.le_floor.mpr hw.1
          have hinj : Set.InjOn (fun w : ({v} : Finset (Fin k)) → Fin (n l) ↦
              (w ⟨v, Finset.mem_singleton_self v⟩).val) (Band v l) := by
            intro w₁ _ w₂ _ hEq; funext ⟨y, hy⟩
            have hy' : y = v := Finset.mem_singleton.mp hy; subst hy'; exact Fin.ext hEq
          have h1 : #(Band v l) ≤ #(Finset.Icc lo hi) := by
            rw [← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card hsub_fin).trans Finset.card_image_le
          have h2 : (hi - lo : ℝ) ≤ (n l : ℝ) / (K : ℝ) + 1 := by
            have hhi : (hi : ℝ) ≤ ((c : ℝ) / (K : ℝ)) * (n l : ℝ) := Int.floor_le _
            have hlo : (((c : ℝ) - 1) / (K : ℝ)) * (n l : ℝ) - 1 < (lo : ℝ) :=
              Int.sub_one_lt_floor _
            have hdiff : ((c : ℝ) / (K : ℝ)) * (n l : ℝ) -
                (((c : ℝ) - 1) / (K : ℝ)) * (n l : ℝ) = (n l : ℝ) / (K : ℝ) := by ring
            linarith
          have h1_le_div : (1 : ℝ) ≤ (n l : ℝ) / (K : ℝ) := by
            rw [one_le_div (Nat.cast_pos.mpr hK_pos)]; exact Nat.cast_le.mpr hmK
          have hlohi : lo ≤ hi := by
            have hlo_le : (lo : ℝ) ≤ (((c : ℝ) - 1) / (K : ℝ)) * (n l : ℝ) := Int.floor_le _
            have hhi_gt : ((c : ℝ) / (K : ℝ)) * (n l : ℝ) - 1 < (hi : ℝ) := Int.sub_one_lt_floor _
            have hdiff : ((c : ℝ) / (K : ℝ)) * (n l : ℝ) -
                (((c : ℝ) - 1) / (K : ℝ)) * (n l : ℝ) = (n l : ℝ) / (K : ℝ) := by ring
            have hlohi_r : (lo : ℝ) < (hi : ℝ) + 1 := by linarith
            exact Int.lt_add_one_iff.mp (Int.cast_lt (R := ℝ).mp (by push_cast; exact hlohi_r))
          have h3 : (#(Finset.Icc lo hi) : ℝ) ≤ (n l : ℝ) / (K : ℝ) + 2 := by
            rw [Int.card_Icc, show (((hi + 1 - lo).toNat : ℕ) : ℝ) =
              ((max (hi + 1 - lo) 0 : ℤ) : ℝ) by exact_mod_cast Int.ofNat_toNat (hi + 1 - lo)]
            have hmax_le : ((max (hi + 1 - lo) 0 : ℤ) : ℝ) ≤ (hi : ℝ) - (lo : ℝ) + 1 := by
              exact_mod_cast (max_le (by omega : hi + 1 - lo ≤ hi - lo + 1)
                (by omega : (0 : ℤ) ≤ hi - lo + 1))
            linarith
          have hcast1 : (#(Band v l) : ℝ) ≤ (#(Finset.Icc lo hi) : ℝ) := Nat.cast_le.mpr h1
          have hrhs : (n l : ℝ) / (K : ℝ) + 2 ≤ (3 / (K : ℝ)) * (n l : ℝ) := by
            have : (3 / (K : ℝ)) * (n l : ℝ) = 3 * ((n l : ℝ) / (K : ℝ)) := by ring
            linarith
          linarith
        exact mul_le_mul (hband_one sa) (hband_one sb) measureReal_nonneg (by positivity)
      have hsum_le : μk.real {x : LoebSpace n k | ∀ q : ℚ,
          x ∈ internalSet ({sa} : Finset (Fin k))
            (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet q l)) ↔
          x ∈ internalSet ({sb} : Finset (Fin k))
            (fun l ↦ pullFinset (Finset.card_singleton _) (cutSet q l))} ≤
          ((K + 1 : ℕ) : ℝ) * (3 / (K : ℝ)) ^ 2 :=
        (measureReal_mono hsubK (measure_ne_top μk _)).trans
          ((measureReal_biUnion_finset_le _ _).trans
            ((Finset.sum_le_sum hband_real).trans (by simp [nsmul_eq_mul])))
      have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (show K + 1 ≤ 2 * K by omega)
      have hbound_eps : ((K + 1 : ℕ) : ℝ) * (3 / (K : ℝ)) ^ 2 ≤ ε := by
        calc ((K + 1 : ℕ) : ℝ) * (3 / (K : ℝ)) ^ 2 ≤ (2 * (K : ℝ)) * (3 / (K : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right hK1 (sq_nonneg _)
          _ = 18 / (K : ℝ) := by field_simp [hK_pos_r.ne']; ring
          _ ≤ ε := by rw [div_le_iff₀ hK_pos_r]; have := (div_lt_iff₀ hε).mp hK; linarith
      exact hsum_le.trans hbound_eps
    refine ⟨𝒞_symm, h_final, fun s hs1 hs2 j ↦ isSymmTupleSet_symmFin _, hh_final_meas,
      hf_ae_clamp.trans (ae_iff.mpr ?_)⟩
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null hcompl0 (measure_iUnion_null fun σ ↦
        measure_union_null (hchamber_agree σ) (hchamber_vec_null σ)))
    by_cases hu : x ∈ ⋃ σ : Equiv.Perm (Fin r), chamberSet S hS σ
    · rcases Set.mem_iUnion.mp hu with ⟨σ, hxσ⟩
      refine Or.inr (Set.mem_iUnion.mpr ⟨σ, ?_⟩)
      by_cases hvec : isChamberVec σ (fun d : subIdx (r := k) S ↦ Y_symm d.val x)
      · left; refine ⟨hxσ, fun heq ↦ hx ?_⟩
        dsimp only; rw [heq]; dsimp only [h_final, g_symm_σ]
        rw [Finset.sum_eq_single σ (fun ρ _ hne ↦ Set.indicator_of_notMem
            (fun hρ ↦ hne (hisChamber_uniq (fun d : subIdx (r := k) S ↦ Y_symm d.val x) hρ hvec)) _)
          (fun hnot ↦ absurd (Finset.mem_univ σ) hnot), Set.indicator_of_mem hvec]
      · right; exact ⟨hxσ, hvec⟩
    · exact Or.inl hu
end SymmetricCoding
end UniformHypergraphon
