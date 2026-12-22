/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.FlatTransversal

import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Keller–Perles Compactness for $k$-Transversals

Compactness principle of Keller and Perles for $k$-transversals of families of compact sets in
finite-dimensional real inner product spaces, together with a counterexample showing sharpness of
the compactness hypothesis.

## Main declarations

- `EuclideanGeometry.hasFiniteKTransversal_card_le_of_finite_subsets`: if every finite subfamily
  of a family `ℱ` of compact subsets of `E` (`0 ≤ k < finrank ℝ E`) admits a $k$-transversal of
  cardinality at most `m`, then `ℱ` admits a $k$-transversal of cardinality at most `m`.
- `EuclideanGeometry.hasFiniteKTransversal_card_eq_of_finite_subsets`: exact-cardinality version
  producing a $k$-transversal of `ℱ` of cardinality equal to `m`.
- `EuclideanGeometry.hasFiniteHyperplaneTransversal_card_le_of_finite_subsets`,
  `EuclideanGeometry.hasFiniteHyperplaneTransversal_card_eq_of_finite_subsets`: hyperplane
  specializations (`k = finrank ℝ E - 1`).
- `EuclideanGeometry.halfLineFromNat`, `EuclideanGeometry.halfLineFromNat_def`,
  `EuclideanGeometry.mem_halfLineFromNat_iff`,
  `EuclideanGeometry.halfLineFromNat_isClosed_convex_connected`,
  `EuclideanGeometry.halfLineFromNat_finite_hasTransversal`,
  `EuclideanGeometry.not_hasFiniteKTransversal_halfLineFromNat`: sharpness counterexample in `ℝ`
  showing that closed convex connected sets need not satisfy Keller–Perles compactness.

## References

* Sutanoya Chakraborty, Arijit Ghosh, Soumi Nandi, *A geometric proof of the infinite $(p,
  q)$-theorem for hyperplane piercing*, arXiv:2402.10012 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped InnerProductSpace

namespace EuclideanGeometry

section KellerPerlesCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isCompact_stiefel (r : ℕ) :
    IsCompact {U : Fin r → E | Orthonormal ℝ U} := by
  have hclosed : IsClosed {U : Fin r → E | Orthonormal ℝ U} := by
    have hnorm : ∀ i : Fin r, IsClosed {U : Fin r → E | ‖U i‖ = 1} := fun i ↦
      isClosed_eq ((continuous_apply i).norm) continuous_const
    have horth : ∀ i j : Fin r,
        IsClosed {U : Fin r → E | i ≠ j → ⟪U i, U j⟫_ℝ = 0} := fun i j ↦ by
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ne_eq, not_false_eq_true, forall_const]
        exact isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
    have heq : {U : Fin r → E | Orthonormal ℝ U} =
        (⋂ i : Fin r, {U : Fin r → E | ‖U i‖ = 1}) ∩
          (⋂ (i : Fin r) (j : Fin r), {U : Fin r → E | i ≠ j → ⟪U i, U j⟫_ℝ = 0}) := by
      ext U
      simp [Orthonormal, Pairwise]
    rw [heq]
    exact (isClosed_iInter hnorm).inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ horth i j)
  have hsub : {U : Fin r → E | Orthonormal ℝ U} ⊆
      Set.pi Set.univ (fun _ : Fin r ↦ Metric.closedBall (0 : E) 1) := fun U hU i _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hU.1 i]
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin r ↦ Metric.closedBall (0 : E) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : E) 1
  exact hbox.of_isClosed_subset hclosed hsub

private lemma isClosed_and_isCompact_incidence {r : ℕ} (K : Set E) (hK : IsCompact K) :
    let P := {U : Fin r → E | Orthonormal ℝ U} × (Fin r → ℝ)
    let I : Set P :=
      {p : P | ((AffineSubspace.kFlatOfOrthonormal p.1.val p.2 : Set E) ∩ K).Nonempty}
    IsClosed I ∧ IsCompact I := by
  intro P I
  let Stiefel := {U : Fin r → E | Orthonormal ℝ U}
  have hS : CompactSpace Stiefel := isCompact_iff_compactSpace.mp (isCompact_stiefel r)
  have hK_space : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Φ : Stiefel × K → P := fun ⟨U, x⟩ ↦ ⟨U, fun i ↦ ⟪U.val i, x.val⟫_ℝ⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.prodMk continuous_fst (continuous_pi fun i ↦ ?_)
    have h1 : Continuous (fun p : Stiefel × K ↦ p.1.val i) :=
      (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)
    have h2 : Continuous (fun p : Stiefel × K ↦ (p.2 : E)) :=
      continuous_subtypeVal.comp continuous_snd
    exact h1.inner h2
  have hrange : Set.range Φ = I := by
    ext ⟨⟨U, hU⟩, c⟩
    simp only [Set.mem_range, Prod.exists, Subtype.exists, Set.mem_ofPred_eq, Φ, I]
    constructor
    · rintro ⟨U', hU', x, hxK, hpair⟩
      have hUeq : (⟨U', hU'⟩ : Stiefel) = ⟨U, hU⟩ := (Prod.ext_iff.mp hpair).1
      have hceq : (fun i ↦ ⟪U' i, x⟫_ℝ) = c := (Prod.ext_iff.mp hpair).2
      refine ⟨x, ?_, hxK⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_kFlatOfOrthonormal hU]
      intro i
      have h1 : U' i = U i := congrFun (congrArg Subtype.val hUeq) i
      have h2 := congrFun hceq i
      rwa [← h1]
    · rintro ⟨x, hxH, hxK⟩
      refine ⟨U, hU, x, hxK, Prod.ext rfl ?_⟩
      change (fun i ↦ ⟪U i, x⟫_ℝ) = c
      ext i
      rw [SetLike.mem_coe, AffineSubspace.mem_kFlatOfOrthonormal hU] at hxH
      exact hxH i
  have hcomp : IsCompact I := by
    rw [← hrange]
    exact isCompact_range hΦ_cont
  exact ⟨hcomp.isClosed, hcomp⟩

/-- **Keller–Perles Compactness Lemma** (cardinality `≤ m` version): in a positive-dimensional
finite-dimensional real inner product space `E`, if every finite subfamily of a family `ℱ` of
compact subsets admits a $k$-transversal (`0 ≤ k < finrank ℝ E`) of cardinality at most `m`, then
`ℱ` itself admits a $k$-transversal of cardinality at most `m`. -/
theorem hasFiniteKTransversal_card_le_of_finite_subsets {k m : ℕ}
    (hk : k < Module.finrank ℝ E) {ℱ : Set (Set E)}
    (hcomp : ∀ K ∈ ℱ, IsCompact K)
    (hfin : ∀ ℱ₀ : Finset (Set E), (ℱ₀ : Set (Set E)) ⊆ ℱ →
      ∃ 𝒮 : Set (Set E), 𝒮.Finite ∧ 𝒮.ncard ≤ m ∧ IsKTransversal k (ℱ₀ : Set (Set E)) 𝒮) :
    ∃ 𝒮 : Set (Set E), 𝒮.Finite ∧ 𝒮.ncard ≤ m ∧ IsKTransversal k ℱ 𝒮 := by
  classical
  let r : ℕ := Module.finrank ℝ E - k
  have hk_le : k ≤ Module.finrank ℝ E := hk.le
  have hr_le : r ≤ Module.finrank ℝ E := Nat.sub_le _ _
  have hrk : Module.finrank ℝ E - r = k := by omega
  let Stiefel := {U : Fin r → E | Orthonormal ℝ U}
  let P := Stiefel × (Fin r → ℝ)
  let X := Fin m → OnePoint P
  have hI_closed : ∀ K : ℱ,
      IsClosed (((↑) : P → OnePoint P) ''
        {p : P | ((AffineSubspace.kFlatOfOrthonormal p.1.val p.2 : Set E) ∩ K.val).Nonempty}) := by
    intro K
    rw [OnePoint.isClosed_image_coe]
    exact isClosed_and_isCompact_incidence K.val (hcomp K.val K.property)
  let C : ℱ → Set X := fun K ↦
    ⋃ j : Fin m, (fun z : X ↦ z j) ⁻¹'
      (((↑) : P → OnePoint P) ''
        {p : P | ((AffineSubspace.kFlatOfOrthonormal p.1.val p.2 : Set E) ∩ K.val).Nonempty})
  have hC_closed : ∀ K : ℱ, IsClosed (C K) := fun K ↦
    isClosed_iUnion_of_finite fun j ↦ (hI_closed K).preimage (continuous_apply j)
  have hfip : ∀ u : Finset ℱ, (Set.univ ∩ ⋂ K ∈ u, C K).Nonempty := by
    intro u
    let ℱ₀ : Finset (Set E) := u.image Subtype.val
    have hℱ₀_sub : (ℱ₀ : Set (Set E)) ⊆ ℱ := by
      rintro K hK
      obtain ⟨⟨K', hK'⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
      exact hK'
    obtain ⟨𝒮, h𝒮_fin, h𝒮_card, h𝒮_tr⟩ := hfin ℱ₀ hℱ₀_sub
    rw [isKTransversal_iff, Set.isTransversal_iff] at h𝒮_tr
    obtain ⟨h𝒮_sub, h𝒮_pierce⟩ := h𝒮_tr
    let 𝒮_fin : Finset (Set E) := h𝒮_fin.toFinset
    have hcard_le : 𝒮_fin.card ≤ m := by
      simpa [𝒮_fin, Set.ncard_eq_toFinset_card 𝒮 h𝒮_fin] using h𝒮_card
    let e : 𝒮_fin ≃ Fin 𝒮_fin.card :=
      (Fintype.equivFin 𝒮_fin).trans (finCongr (Fintype.card_coe 𝒮_fin))
    have hparam : ∀ S ∈ 𝒮_fin,
        ∃ p : P, (AffineSubspace.kFlatOfOrthonormal p.1.val p.2 : Set E) = S := fun S hS ↦ by
      have hS_kflat : S ∈ kFlats E k := h𝒮_sub (h𝒮_fin.mem_toFinset.mp hS)
      obtain ⟨H, hH_flat, rfl⟩ := mem_kFlats_iff.mp hS_kflat
      obtain ⟨U, c, hU, hHeq⟩ := (AffineSubspace.isKFlat_iff_exists_orthonormal_eq hk_le).mp hH_flat
      exact ⟨⟨⟨U, hU⟩, c⟩, by rw [AffineSubspace.coe_kFlatOfOrthonormal hU, hHeq]⟩
    let p_of : 𝒮_fin → P := fun S ↦ (hparam S.val S.property).choose
    have hp_of_eq : ∀ S : 𝒮_fin,
        (AffineSubspace.kFlatOfOrthonormal (p_of S).1.val (p_of S).2 : Set E) = S.val :=
      fun S ↦ (hparam S.val S.property).choose_spec
    let z : X := fun j ↦
      if hj : j.val < 𝒮_fin.card then
        ((p_of (e.symm ⟨j.val, hj⟩) : P) : OnePoint P)
      else
        OnePoint.infty
    refine ⟨z, Set.mem_univ _, Set.mem_iInter₂.mpr fun K hK ↦ ?_⟩
    have hK_mem : K.val ∈ ℱ₀ := Finset.mem_image_of_mem Subtype.val hK
    obtain ⟨S, hS_mem, hKS⟩ := h𝒮_pierce K.val hK_mem
    have hS_fin : S ∈ 𝒮_fin := h𝒮_fin.mem_toFinset.mpr hS_mem
    let idx := e ⟨S, hS_fin⟩
    let j : Fin m := ⟨idx.val, lt_of_lt_of_le idx.isLt hcard_le⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    have hj_lt : j.val < 𝒮_fin.card := idx.isLt
    have hzj : z j = ((p_of (e.symm ⟨j.val, hj_lt⟩) : P) : OnePoint P) :=
      dite_eq_left_of_eq_true (eq_true hj_lt)
    have he_eq : e.symm ⟨j.val, hj_lt⟩ = ⟨S, hS_fin⟩ := by
      have hidx : (⟨j.val, hj_lt⟩ : Fin 𝒮_fin.card) = idx := Fin.ext rfl
      rw [hidx, Equiv.symm_apply_apply]
    rw [Set.mem_preimage, hzj, he_eq]
    refine ⟨p_of ⟨S, hS_fin⟩, ?_, rfl⟩
    simpa only [Set.mem_ofPred_eq, hp_of_eq ⟨S, hS_fin⟩, Set.inter_comm] using hKS
  obtain ⟨z, -, hz_inter⟩ := isCompact_univ.inter_iInter_nonempty C hC_closed hfip
  let J : Finset (Fin m) := Finset.univ.filter fun j ↦ z j ≠ OnePoint.infty
  have hz_some : ∀ j ∈ J, ∃ p : P, (p : OnePoint P) = z j := fun j hj ↦ by
    have hne : z j ≠ OnePoint.infty := (Finset.mem_filter.mp hj).2
    exact not_not.mp (OnePoint.notMem_range_coe_iff.not.mpr hne)
  let flatAt : J → Set E := fun j ↦
    let p := (hz_some j.val j.property).choose
    (AffineSubspace.kFlatOfOrthonormal p.1.val p.2 : Set E)
  let 𝒮 : Set (Set E) := Set.range flatAt
  have h𝒮_fin : 𝒮.Finite := Set.finite_range flatAt
  have h𝒮_card : 𝒮.ncard ≤ m := by
    have hEq : 𝒮 = ((Finset.univ.image flatAt : Finset (Set E)) : Set (Set E)) := by
      ext S; simp [𝒮]
    rw [hEq, Set.ncard_coe_finset]
    have h1 : (Finset.univ.image flatAt).card ≤ (Finset.univ : Finset J).card :=
      Finset.card_image_le
    have h2 : (Finset.univ : Finset J).card = J.card := Fintype.card_coe J
    have h3 : J.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    have h4 : (Finset.univ : Finset (Fin m)).card = m := Finset.card_fin m
    omega
  refine ⟨𝒮, h𝒮_fin, h𝒮_card, ?_⟩
  rw [isKTransversal_iff, Set.isTransversal_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    let p := (hz_some j.val j.property).choose
    exact mem_kFlats_iff.mpr ⟨AffineSubspace.kFlatOfOrthonormal p.1.val p.2,
      hrk ▸ AffineSubspace.isKFlat_kFlatOfOrthonormal p.1.property p.2 hr_le, rfl⟩
  · intro K hK
    have hzK : z ∈ C ⟨K, hK⟩ := Set.mem_iInter.mp hz_inter ⟨K, hK⟩
    obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp hzK
    rw [Set.mem_preimage] at hzj
    obtain ⟨p, hp_mem, hp_eq⟩ := hzj
    have hjJ : j ∈ J := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      rw [← hp_eq]
      exact OnePoint.coe_ne_infty p
    have hp_chosen : (hz_some j hjJ).choose = p :=
      OnePoint.coe_injective ((hz_some j hjJ).choose_spec.trans hp_eq.symm)
    refine ⟨flatAt ⟨j, hjJ⟩, ⟨⟨j, hjJ⟩, rfl⟩, ?_⟩
    simpa only [flatAt, hp_chosen, Set.mem_ofPred_eq, Set.inter_comm] using hp_mem

/-- **Keller–Perles Compactness Lemma** (exact-cardinality version): in a positive-dimensional
finite-dimensional real inner product space `E`, if every finite subfamily of a family `ℱ` of
compact subsets admits a $k$-transversal (`0 ≤ k < finrank ℝ E`) of cardinality equal to `m`, then
`ℱ` itself admits a $k$-transversal of cardinality equal to `m`. -/
theorem hasFiniteKTransversal_card_eq_of_finite_subsets {k m : ℕ}
    (hk : k < Module.finrank ℝ E) {ℱ : Set (Set E)}
    (hcomp : ∀ K ∈ ℱ, IsCompact K)
    (hfin : ∀ ℱ₀ : Finset (Set E), (ℱ₀ : Set (Set E)) ⊆ ℱ →
      ∃ 𝒮 : Set (Set E), 𝒮.Finite ∧ 𝒮.ncard = m ∧ IsKTransversal k (ℱ₀ : Set (Set E)) 𝒮) :
    ∃ 𝒮 : Set (Set E), 𝒮.Finite ∧ 𝒮.ncard = m ∧ IsKTransversal k ℱ 𝒮 := by
  classical
  obtain ⟨𝒮₀, h𝒮₀_fin, h𝒮₀_card, h𝒮₀_tr⟩ :=
    hasFiniteKTransversal_card_le_of_finite_subsets hk hcomp fun ℱ₀ hℱ₀ ↦
      let ⟨𝒮, hfin', hcard', htr'⟩ := hfin ℱ₀ hℱ₀
      ⟨𝒮, hfin', hcard'.le, htr'⟩
  rw [isKTransversal_iff, Set.isTransversal_iff] at h𝒮₀_tr
  obtain ⟨h𝒮₀_sub, h𝒮₀_pierce⟩ := h𝒮₀_tr
  have hdiff_inf : (kFlats E k \ 𝒮₀).Infinite := (infinite_kFlats hk).sdiff h𝒮₀_fin
  obtain ⟨𝒯, h𝒯_sub, h𝒯_card⟩ := hdiff_inf.exists_subset_card_eq (m - 𝒮₀.ncard)
  have hdisj : Disjoint 𝒮₀ (𝒯 : Set (Set E)) := Set.disjoint_left.mpr fun S hS hST ↦
    (h𝒯_sub hST).2 hS
  refine ⟨𝒮₀ ∪ (𝒯 : Set (Set E)), h𝒮₀_fin.union 𝒯.finite_toSet, ?_, ?_⟩
  · rw [Set.ncard_union_eq hdisj h𝒮₀_fin 𝒯.finite_toSet, Set.ncard_coe_finset, h𝒯_card]
    omega
  · rw [isKTransversal_iff, Set.isTransversal_iff]
    refine ⟨Set.union_subset h𝒮₀_sub fun S hS ↦ (h𝒯_sub hS).1, fun K hK ↦ ?_⟩
    obtain ⟨S, hS, hKS⟩ := h𝒮₀_pierce K hK
    exact ⟨S, Or.inl hS, hKS⟩

/-- **Keller–Perles Compactness Lemma** for hyperplane transversals (cardinality `≤ m`): in a
positive-dimensional finite-dimensional real inner product space `E`, if every finite subfamily of
a family `ℱ` of compact subsets admits a hyperplane transversal of cardinality at most `m`, then `ℱ`
admits a hyperplane transversal of cardinality at most `m`. -/
theorem hasFiniteHyperplaneTransversal_card_le_of_finite_subsets {m : ℕ}
    (hd : 0 < Module.finrank ℝ E) {ℱ : Set (Set E)}
    (hcomp : ∀ K ∈ ℱ, IsCompact K)
    (hfin : ∀ ℱ₀ : Finset (Set E), (ℱ₀ : Set (Set E)) ⊆ ℱ →
      ∃ 𝒮 : Set (Set E), 𝒮.Finite ∧ 𝒮.ncard ≤ m ∧
        IsHyperplaneTransversal (ℱ₀ : Set (Set E)) 𝒮) :
    ∃ 𝒮 : Set (Set E), 𝒮.Finite ∧ 𝒮.ncard ≤ m ∧ IsHyperplaneTransversal ℱ 𝒮 := by
  have hk : Module.finrank ℝ E - 1 < Module.finrank ℝ E := Nat.sub_lt hd Nat.one_pos
  simpa only [isHyperplaneTransversal_iff, isKTransversal_iff,
    hyperplanes_eq_kFlats_pred hd] using
    hasFiniteKTransversal_card_le_of_finite_subsets hk hcomp (fun ℱ₀ hℱ₀ ↦ by
      simpa only [isHyperplaneTransversal_iff, isKTransversal_iff,
        hyperplanes_eq_kFlats_pred hd] using hfin ℱ₀ hℱ₀)

/-- **Keller–Perles Compactness Lemma** for hyperplane transversals (exact cardinality `m`). -/
theorem hasFiniteHyperplaneTransversal_card_eq_of_finite_subsets {m : ℕ}
    (hd : 0 < Module.finrank ℝ E) {ℱ : Set (Set E)}
    (hcomp : ∀ K ∈ ℱ, IsCompact K)
    (hfin : ∀ ℱ₀ : Finset (Set E), (ℱ₀ : Set (Set E)) ⊆ ℱ →
      ∃ 𝒮 : Set (Set E), 𝒮.Finite ∧ 𝒮.ncard = m ∧
        IsHyperplaneTransversal (ℱ₀ : Set (Set E)) 𝒮) :
    ∃ 𝒮 : Set (Set E), 𝒮.Finite ∧ 𝒮.ncard = m ∧ IsHyperplaneTransversal ℱ 𝒮 := by
  have hk : Module.finrank ℝ E - 1 < Module.finrank ℝ E := Nat.sub_lt hd Nat.one_pos
  simpa only [isHyperplaneTransversal_iff, isKTransversal_iff,
    hyperplanes_eq_kFlats_pred hd] using
    hasFiniteKTransversal_card_eq_of_finite_subsets hk hcomp (fun ℱ₀ hℱ₀ ↦ by
      simpa only [isHyperplaneTransversal_iff, isKTransversal_iff,
        hyperplanes_eq_kFlats_pred hd] using hfin ℱ₀ hℱ₀)

end KellerPerlesCompactness

section CompactnessSharpness

/-- The closed half-line `[n, ∞)` in `ℝ` for `n : ℕ`. -/
def halfLineFromNat (n : ℕ) : Set ℝ := Set.Ici (n : ℝ)

lemma halfLineFromNat_def (n : ℕ) : halfLineFromNat n = Set.Ici (n : ℝ) := by rfl

@[simp]
lemma mem_halfLineFromNat_iff {n : ℕ} {x : ℝ} : x ∈ halfLineFromNat n ↔ (n : ℝ) ≤ x := Iff.rfl

/-- Each half-line `[n, ∞)` in `ℝ` is closed, convex, and connected. -/
theorem halfLineFromNat_isClosed_convex_connected (n : ℕ) :
    IsClosed (halfLineFromNat n) ∧ Convex ℝ (halfLineFromNat n) ∧ IsConnected (halfLineFromNat n) :=
  ⟨isClosed_Ici, convex_Ici (n : ℝ), isConnected_Ici⟩

/-- Every finite subfamily of `{[n, ∞) | n : ℕ}` in `ℝ` admits a $0$-transversal of cardinality
`1`. -/
theorem halfLineFromNat_finite_hasTransversal (ℱ₀ : Finset (Set ℝ))
    (hsub : (ℱ₀ : Set (Set ℝ)) ⊆ Set.range halfLineFromNat) :
    ∃ 𝒮 : Set (Set ℝ), 𝒮.Finite ∧ 𝒮.ncard = 1 ∧
      IsKTransversal 0 (ℱ₀ : Set (Set ℝ)) 𝒮 := by
  classical
  have hex : ∀ S ∈ ℱ₀, ∃ n : ℕ, halfLineFromNat n = S := fun S hS ↦ hsub hS
  let I : Finset ℕ := ℱ₀.attach.image fun S ↦ (hex S.val S.property).choose
  let N : ℕ := I.sup id
  let H : AffineSubspace ℝ ℝ := AffineSubspace.mk' (N : ℝ) ⊥
  have hH_flat : H.IsKFlat 0 := AffineSubspace.isKFlat_zero_iff.mpr ⟨(N : ℝ), by
    ext x; simp [H, vsub_eq_sub, sub_eq_zero]⟩
  have hH_mem : (H : Set ℝ) ∈ kFlats ℝ 0 := mem_kFlats_iff.mpr ⟨H, hH_flat, rfl⟩
  refine ⟨{(H : Set ℝ)}, Set.finite_singleton _, Set.ncard_singleton _, ?_⟩
  rw [isKTransversal_iff, Set.isTransversal_iff]
  refine ⟨Set.singleton_subset_iff.mpr hH_mem, fun S hS ↦ ?_⟩
  let n := (hex S hS).choose
  have hn_eq : halfLineFromNat n = S := (hex S hS).choose_spec
  have hn_mem : n ∈ I := Finset.mem_image.mpr ⟨⟨S, hS⟩, Finset.mem_attach _ _, rfl⟩
  have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.le_sup (f := id) hn_mem)
  refine ⟨(H : Set ℝ), Set.mem_singleton _, (N : ℝ), ?_, ?_⟩
  · rw [← hn_eq, mem_halfLineFromNat_iff]; exact hn_le
  · exact AffineSubspace.self_mem_mk' (N : ℝ) ⊥

/-- The full family `{[n, ∞) | n : ℕ}` in `ℝ` admits no finite $0$-transversal, showing that
compactness in Keller–Perles compactness cannot be weakened to closedness. -/
theorem not_hasFiniteKTransversal_halfLineFromNat :
    ¬ HasFiniteKTransversal 0 (Set.range halfLineFromNat) := by
  classical
  rw [hasFiniteKTransversal_iff, Set.hasFiniteTransversal_iff]
  rintro ⟨𝒮, h𝒮_fin, h𝒮_tr⟩
  rw [Set.isTransversal_iff] at h𝒮_tr
  obtain ⟨h𝒮_sub, h𝒮_pierce⟩ := h𝒮_tr
  let pts : 𝒮 → ℝ := fun S ↦
    (AffineSubspace.isKFlat_zero_iff.mp
      (mem_kFlats_iff.mp (h𝒮_sub S.property)).choose_spec.1).choose
  have hpts_eq : ∀ S : 𝒮, S.val = {pts S} := fun S ↦ by
    have hchoose := (AffineSubspace.isKFlat_zero_iff.mp
      (mem_kFlats_iff.mp (h𝒮_sub S.property)).choose_spec.1).choose_spec
    have hEq := (mem_kFlats_iff.mp (h𝒮_sub S.property)).choose_spec.2
    exact hEq.symm.trans hchoose
  have hfin_pts : (Set.range pts).Finite := by
    have : Finite 𝒮 := h𝒮_fin.to_subtype
    exact Set.finite_range pts
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ Set.range pts, x < (N : ℝ) := by
    rcases (Set.range pts).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, fun x hx ↦ by rw [hemp] at hx; exact False.elim hx⟩
    · let Sfin : Finset ℝ := hfin_pts.toFinset
      have hSfin_ne : Sfin.Nonempty := by
        obtain ⟨x, hx⟩ := hne; exact ⟨x, hfin_pts.mem_toFinset.mpr hx⟩
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (Sfin.max' hSfin_ne)
      refine ⟨N, fun x hx ↦ ?_⟩
      exact lt_of_le_of_lt (Finset.le_max' Sfin x (hfin_pts.mem_toFinset.mpr hx)) hN_gt
  obtain ⟨S, hS, x, hx_mem, hxS⟩ := h𝒮_pierce (halfLineFromNat N) ⟨N, rfl⟩
  have hS_eq : S = {pts ⟨S, hS⟩} := hpts_eq ⟨S, hS⟩
  rw [hS_eq, Set.mem_singleton_iff] at hxS
  rw [mem_halfLineFromNat_iff] at hx_mem
  have hx_lt : x < (N : ℝ) := hxS ▸ hN (pts ⟨S, hS⟩) ⟨⟨S, hS⟩, rfl⟩
  linarith

end CompactnessSharpness

end EuclideanGeometry
