module

public import PaperLib.Dynamics.Amenable.MeanDimension
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import PaperLib.Topology.Dimension.EuclideanDimension

import Mathlib.Topology.PartitionOfUnity
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Set-Valued Cover Order, Cover Join Subadditivity, and Opposite-Face Cube Covers

This module develops set-valued cover ply, cover order, and cover dimension (`Dynamics.setCoverPly`,
`Dynamics.setCoverOrder`, `Dynamics.setCoverDim`), exact bridges to finite-cover order/dimension
(`Dynamics.coverOrder`, `Dynamics.coverDim`) and Lebesgue covering dimension
(`HasCoverOrderLE`, `HasCoveringDimLE`), Lindenstrauss–Weiss cover-join and product-cover
subadditivity on compact Hausdorff spaces (`[LiW00, Cor. 2.5]`), Lindenstrauss–Weiss's exact
cover-dimension calculation for opposite-face-disjoint covers of the $N$-cube `[0, 1]^N` via
Brouwer's fixed-point theorem (`[LiW00, Lemma 3.2]`), and a compact non-$T_1$ counterexample on
`FinThreeWedge × FinThreeWedge` showing necessity of separation hypotheses for subadditivity.

## Main declarations

- `Dynamics.setCoverPly`, `Dynamics.setCoverOrder`, `Dynamics.setCoverDim`: set-valued cover ply
  $\mathrm{ply}(\mathcal{C})$, order $\mathrm{ord}(\mathcal{C}) = \mathrm{ply}(\mathcal{C}) - 1$,
  and cover dimension $\mathcal{D}(\mathcal{C})$ in $\mathbb{N}_\infty$.
- `Dynamics.setCoverPly_coe_finset`, `Dynamics.setCoverOrder_coe_finset`,
  `Dynamics.setCoverDim_coe_finset`, `Dynamics.hasCoverOrderLE_iff_setCoverOrder_le`,
  `Dynamics.setCoverDim_le_of_hasCoveringDimLE`: exact bridges to `Dynamics.coverOrder`,
  `Dynamics.coverDim`, `HasCoverOrderLE`, and `HasCoveringDimLE`.
- `Dynamics.setCoverDim_coverJoin_le`, `Dynamics.coverDim_coverJoin_le`,
  `Dynamics.coverDim_finset_coverJoin_le`, `Dynamics.coverProd`,
  `Dynamics.setCoverDim_coverProd_le`: Lindenstrauss–Weiss subadditivity of cover dimension under
  binary joins, group-action joins, and products on compact Hausdorff spaces.
- `Dynamics.oppositeFaceDisjoint`, `Dynamics.unitCubeBoxCover`,
  `Dynamics.setCoverDim_eq_of_oppositeFaceDisjoint`, `Dynamics.setCoverDim_unitCubeBoxCover`:
  exact cover dimension $N$ for any open cover of $[0, 1]^N$ whose members avoid opposite faces.
- `Dynamics.finThreeWedge_prod_coverJoin_sharpness`, `Dynamics.not_t1Space_finThreeWedge_prod`:
  compact non-$T_1$ sharpness witness where $\mathcal{D}(\alpha) \le 1$, $\mathcal{D}(\beta) \le 1$,
  and $\mathcal{D}(\alpha \vee \beta) = 3 > 1 + 1$.

## References

* Mauricio Achigar, *Abstract entropy and expansiveness*, arXiv:2203.10394 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Pointwise

namespace Dynamics

section SetCoverOrderAndDim

variable {X Y : Type*}

/-- The ply (intersection multiplicity) of a family of subsets `C : Set (Set X)` at points of
`X`: $\mathrm{ply}(\mathcal{C}) = \sup_{x \in X} |\{A \in \mathcal{C} \mid x \in A\}|$. -/
noncomputable def setCoverPly (C : Set (Set X)) : ℕ∞ :=
  ⨆ x : X, ({A ∈ C | x ∈ A}).encard

/-- Definitional formula for `Dynamics.setCoverPly`. -/
theorem setCoverPly_def (C : Set (Set X)) :
    setCoverPly C = ⨆ x : X, ({A ∈ C | x ∈ A}).encard := rfl

/-- On an empty space, `Dynamics.setCoverPly C = 0`. -/
@[simp, grind =]
theorem setCoverPly_empty_space [IsEmpty X] (C : Set (Set X)) : setCoverPly C = 0 := by
  rw [setCoverPly_def, iSup_of_empty]; rfl

/-- The ply of the empty family is `0`. -/
@[simp, grind =]
theorem setCoverPly_empty (X : Type*) : setCoverPly (∅ : Set (Set X)) = 0 := by
  rw [setCoverPly_def]; simp

/-- On a nonempty space, the ply of `{Set.univ}` is `1`. -/
@[simp, grind =]
theorem setCoverPly_singleton_univ [Nonempty X] :
    setCoverPly ({Set.univ} : Set (Set X)) = 1 := by
  rw [setCoverPly_def]
  have hpt : ∀ x : X, ({A ∈ ({Set.univ} : Set (Set X)) | x ∈ A}).encard = 1 := fun x ↦ by
    have heq : ({A ∈ ({Set.univ} : Set (Set X)) | x ∈ A} : Set (Set X)) = {Set.univ} := by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl; exact Set.mem_univ x
    rw [heq, Set.encard_singleton]
  simp_rw [hpt, iSup_const]

/-- `setCoverPly C ≤ k` iff every point `x : X` belongs to at most `k` members of `C`. -/
@[grind =]
theorem setCoverPly_le_iff {C : Set (Set X)} {k : ℕ∞} :
    setCoverPly C ≤ k ↔ ∀ x : X, ({A ∈ C | x ∈ A}).encard ≤ k := by
  rw [setCoverPly_def, iSup_le_iff]

/-- Subset monotonicity of `Dynamics.setCoverPly`. -/
theorem setCoverPly_mono_subset {C D : Set (Set X)} (h : C ⊆ D) :
    setCoverPly C ≤ setCoverPly D :=
  setCoverPly_le_iff.mpr fun x ↦
    (Set.encard_le_encard (s := {A ∈ C | x ∈ A}) (t := {A ∈ D | x ∈ A})
      fun _ hA ↦ ⟨h hA.1, hA.2⟩).trans (setCoverPly_le_iff.mp le_rfl x)

/-- On a nonempty space, every cover of `Set.univ` has ply at least `1`. -/
theorem one_le_setCoverPly [Nonempty X] {C : Set (Set X)} (hC : IsSetCover Set.univ C) :
    1 ≤ setCoverPly C := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨A, hAC, hxA⟩ := Set.mem_sUnion.mp ((isSetCover_iff.mp hC) (Set.mem_univ x))
  have h1 : 1 ≤ ({B ∈ C | x ∈ B}).encard := Set.one_le_encard_iff_nonempty.mpr ⟨A, hAC, hxA⟩
  exact h1.trans (setCoverPly_le_iff.mp le_rfl x)

/-- Equivalence between `setCoverPly C` and the supremum of cardinalities of nonempty-intersection
subfamilies `B ⊆ C`. -/
theorem setCoverPly_eq_iSup_sInter_nonempty (C : Set (Set X)) :
    setCoverPly C = ⨆ (B : Set (Set X)) (_ : B ⊆ C) (_ : (⋂₀ B).Nonempty), B.encard := by
  refine le_antisymm ?_ ?_
  · refine setCoverPly_le_iff.mpr fun x ↦ le_iSup_of_le {A ∈ C | x ∈ A}
      (le_iSup₂_of_le (fun _ h ↦ h.1) ⟨x, Set.mem_sInter.mpr fun _ hA ↦ hA.2⟩ le_rfl)
  · refine iSup₂_le fun B hBC ↦ iSup_le fun ⟨x, hx⟩ ↦ ?_
    have hsub : B ⊆ {A ∈ C | x ∈ A} := fun A hAB ↦ ⟨hBC hAB, Set.mem_sInter.mp hx A hAB⟩
    exact (Set.encard_le_encard hsub).trans (setCoverPly_le_iff.mp le_rfl x)

/-- Pulling back a family along `f : Y → X` does not increase `setCoverPly`. -/
theorem setCoverPly_coverPreimage_le (f : Y → X) (C : Set (Set X)) :
    setCoverPly (coverPreimage f C) ≤ setCoverPly C := by
  refine setCoverPly_le_iff.mpr fun y ↦ ?_
  have heq : {B ∈ coverPreimage f C | y ∈ B} = (fun A ↦ f ⁻¹' A) '' {A ∈ C | f y ∈ A} := by
    ext B; simp only [Set.mem_ofPred_eq, mem_coverPreimage_iff, Set.mem_image]
    exact ⟨fun ⟨⟨A, hAC, hAB⟩, hy⟩ ↦ ⟨A, ⟨hAC, by subst hAB; exact hy⟩, hAB⟩,
      fun ⟨A, ⟨hAC, hy⟩, hAB⟩ ↦ ⟨⟨A, hAC, hAB⟩, by subst hAB; exact hy⟩⟩
  rw [heq]
  exact (Set.encard_image_le (fun A ↦ f ⁻¹' A) _).trans (setCoverPly_le_iff.mp le_rfl (f y))

/-- The order of a family of subsets `C : Set (Set X)`: $\mathrm{ord}(\mathcal{C}) =
\mathrm{ply}(\mathcal{C}) - 1$ in $\mathbb{N}_\infty$. -/
noncomputable def setCoverOrder (C : Set (Set X)) : ℕ∞ :=
  setCoverPly C - 1

/-- Definitional formula for `Dynamics.setCoverOrder`. -/
theorem setCoverOrder_def (C : Set (Set X)) :
    setCoverOrder C = setCoverPly C - 1 := rfl

/-- On an empty space, `Dynamics.setCoverOrder C = 0`. -/
@[simp, grind =]
theorem setCoverOrder_empty_space [IsEmpty X] (C : Set (Set X)) : setCoverOrder C = 0 := by
  rw [setCoverOrder_def, setCoverPly_empty_space]; rfl

/-- The order of the empty family is `0`. -/
@[simp, grind =]
theorem setCoverOrder_empty (X : Type*) : setCoverOrder (∅ : Set (Set X)) = 0 := by
  rw [setCoverOrder_def, setCoverPly_empty]; rfl

/-- The order of `{Set.univ}` is `0`. -/
@[simp, grind =]
theorem setCoverOrder_singleton_univ (X : Type*) :
    setCoverOrder ({Set.univ} : Set (Set X)) = 0 := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · rw [setCoverOrder_def, setCoverPly_singleton_univ]; rfl

/-- `setCoverOrder C ≤ k` iff `setCoverPly C ≤ k + 1`. -/
@[grind =]
theorem setCoverOrder_le_iff {C : Set (Set X)} {k : ℕ∞} :
    setCoverOrder C ≤ k ↔ setCoverPly C ≤ k + 1 :=
  tsub_le_iff_right

/-- For a set cover `C` of a nonempty space, `setCoverOrder C + 1 = setCoverPly C`. -/
theorem setCoverOrder_add_one [Nonempty X] {C : Set (Set X)} (hC : IsSetCover Set.univ C) :
    setCoverOrder C + 1 = setCoverPly C :=
  tsub_add_cancel_of_le (one_le_setCoverPly hC)

/-- Subset monotonicity of `Dynamics.setCoverOrder`. -/
theorem setCoverOrder_mono_subset {C D : Set (Set X)} (h : C ⊆ D) :
    setCoverOrder C ≤ setCoverOrder D :=
  tsub_le_tsub_right (setCoverPly_mono_subset h) 1

/-- Pulling back a family along `f : Y → X` does not increase `setCoverOrder`. -/
theorem setCoverOrder_coverPreimage_le (f : Y → X) (C : Set (Set X)) :
    setCoverOrder (coverPreimage f C) ≤ setCoverOrder C :=
  tsub_le_tsub_right (setCoverPly_coverPreimage_le f C) 1

section SetCoverDim

variable [TopologicalSpace X]

/-- The set-valued cover dimension of `C : Set (Set X)`:
$\mathcal{D}(\mathcal{C}) = \inf\{\mathrm{ord}(\mathcal{D}) \mid \mathcal{D} \text{ open cover
of } X,\; \mathcal{D} \preceq \mathcal{C}\} \in \mathbb{N}_\infty$. -/
noncomputable def setCoverDim (C : Set (Set X)) : ℕ∞ :=
  ⨅ (D : Set (Set X)) (_ : IsOpenCover Set.univ D) (_ : IsCoverRefinement D C), setCoverOrder D

/-- Definitional formula for `Dynamics.setCoverDim`. -/
theorem setCoverDim_def (C : Set (Set X)) :
    setCoverDim C =
      ⨅ (D : Set (Set X)) (_ : IsOpenCover Set.univ D) (_ : IsCoverRefinement D C),
        setCoverOrder D := rfl

/-- On an empty space, `Dynamics.setCoverDim C = 0`. -/
@[simp, grind =]
theorem setCoverDim_empty_space [IsEmpty X] (C : Set (Set X)) : setCoverDim C = 0 := by
  refine le_antisymm ?_ bot_le
  exact (iInf_le_of_le ∅ (iInf₂_le ⟨fun _ h ↦ h.elim, fun x ↦ (IsEmpty.false x).elim⟩
    (fun _ h ↦ h.elim))).trans_eq (setCoverOrder_empty X)

variable (X) in
/-- The cover dimension of `{Set.univ}` is `0`. -/
@[simp, grind =]
theorem setCoverDim_singleton_univ : setCoverDim ({Set.univ} : Set (Set X)) = 0 :=
  le_antisymm ((iInf_le_of_le {Set.univ} (iInf₂_le (isOpenCover_singleton_univ _)
    (IsCoverRefinement.refl _))).trans_eq (setCoverOrder_singleton_univ X)) bot_le

/-- Every open cover of `Set.univ` has cover dimension at most its cover order. -/
theorem setCoverDim_le_setCoverOrder {C : Set (Set X)} (hC : IsOpenCover Set.univ C) :
    setCoverDim C ≤ setCoverOrder C :=
  iInf_le_of_le C (iInf₂_le hC (IsCoverRefinement.refl C))

/-- Any open cover `D` of `Set.univ` refining `C` bounds `setCoverDim C ≤ setCoverOrder D`. -/
theorem setCoverDim_le_of_refinement {C D : Set (Set X)} (hD_cov : IsOpenCover Set.univ D)
    (hDC : IsCoverRefinement D C) : setCoverDim C ≤ setCoverOrder D :=
  iInf_le_of_le D (iInf₂_le hD_cov hDC)

/-- For `n : ℕ`, `setCoverDim C ≤ n` iff there exists an open cover `D` of `Set.univ` refining
`C` with `setCoverOrder D ≤ n`. -/
theorem setCoverDim_le_natCast_iff {C : Set (Set X)} {n : ℕ} :
    setCoverDim C ≤ n ↔
      ∃ D : Set (Set X), IsOpenCover Set.univ D ∧ IsCoverRefinement D C ∧ setCoverOrder D ≤ n := by
  refine ⟨fun h ↦ ?_, fun ⟨D, hDc, hDr, hDo⟩ ↦ (setCoverDim_le_of_refinement hDc hDr).trans hDo⟩
  have hlt : setCoverDim C < ((n + 1 : ℕ) : ℕ∞) :=
    h.trans_lt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))
  rw [setCoverDim_def, iInf_lt_iff] at hlt; obtain ⟨D, hD⟩ := hlt
  rw [iInf_lt_iff] at hD; obtain ⟨hDc, hD⟩ := hD
  rw [iInf_lt_iff] at hD; obtain ⟨hDr, hDo⟩ := hD
  exact ⟨D, hDc, hDr, Order.le_of_lt_add_one (by simpa using hDo)⟩

/-- If `C` refines `D`, then `setCoverDim D ≤ setCoverDim C`. -/
theorem setCoverDim_mono_refinement {C D : Set (Set X)} (hCD : IsCoverRefinement C D) :
    setCoverDim D ≤ setCoverDim C :=
  le_iInf fun _ ↦ le_iInf fun hEc ↦ le_iInf fun hEC ↦
    setCoverDim_le_of_refinement hEc (hEC.trans hCD)

/-- If `C ⊆ D`, then `setCoverDim D ≤ setCoverDim C`. -/
theorem setCoverDim_mono_subset {C D : Set (Set X)} (hCD : C ⊆ D) :
    setCoverDim D ≤ setCoverDim C :=
  setCoverDim_mono_refinement (IsCoverRefinement.of_subset hCD)

private lemma isOpenCover_coverPreimage_univ [TopologicalSpace Y] {f : Y → X} (hf : Continuous f)
    {D : Set (Set X)} (hD : IsOpenCover Set.univ D) : IsOpenCover Set.univ (coverPreimage f D) :=
  (hD.mono_left (Set.subset_univ _)).coverPreimage hf

/-- Pulling back a cover along a continuous map `f : Y → X` does not increase `setCoverDim`. -/
theorem setCoverDim_coverPreimage_le [TopologicalSpace Y] {f : Y → X} (hf : Continuous f)
    (C : Set (Set X)) : setCoverDim (coverPreimage f C) ≤ setCoverDim C := by
  refine le_iInf fun D ↦ le_iInf fun hDc ↦ le_iInf fun hDC ↦ ?_
  have hpre_ref : IsCoverRefinement (coverPreimage f D) (coverPreimage f C) := by
    rintro _ ⟨A, hAD, rfl⟩
    obtain ⟨B, hBC, hAB⟩ := hDC A hAD
    exact ⟨f ⁻¹' B, ⟨B, hBC, rfl⟩, Set.preimage_mono hAB⟩
  exact (setCoverDim_le_of_refinement (isOpenCover_coverPreimage_univ hf hDc) hpre_ref).trans
    (setCoverOrder_coverPreimage_le f D)

end SetCoverDim

end SetCoverOrderAndDim

section CoverBridges

variable {X : Type*}

private lemma isOpenCover_coe_finset [TopologicalSpace X] {𝒰 : Finset (Set X)}
    (h1 : ∀ U ∈ 𝒰, IsOpen U) (h2 : (⋃ U ∈ 𝒰, U) = Set.univ) :
    IsOpenCover Set.univ (𝒰 : Set (Set X)) :=
  isOpenCover_iff.mpr ⟨h1, isSetCover_iff.mpr (Set.sUnion_eq_biUnion.symm ▸ h2.symm.subset)⟩

private lemma coverDim_eq_zero_of_isEmpty [TopologicalSpace X] [IsEmpty X] {𝒰 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) : coverDim 𝒰 = 0 := by
  rw [← Nat.le_zero, coverDim_le_iff h𝒰_open (Set.eq_univ_of_forall fun x ↦ (IsEmpty.false x).elim)]
  exact ⟨𝒰, h𝒰_open, Set.eq_univ_of_forall fun x ↦ (IsEmpty.false x).elim,
    fun U hU ↦ ⟨U, hU, Subset.rfl⟩, by simp⟩

/-- Exact bridge between `Dynamics.setCoverPly` on a `Finset (Set X)` and `Dynamics.coverOrder`.
-/
theorem setCoverPly_coe_finset (𝒰 : Finset (Set X)) :
    setCoverPly (𝒰 : Set (Set X)) = (coverOrder 𝒰 : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine setCoverPly_le_iff.mpr fun x ↦ ?_
    have hfin : {A : Set X | A ∈ (𝒰 : Set (Set X)) ∧ x ∈ A}.Finite :=
      𝒰.finite_toSet.subset fun _ h ↦ h.1
    rw [← hfin.cast_ncard_eq, ENat.natCast_le_natCast]
    exact coverOrder_le_iff.mp le_rfl x
  · rcases eq_top_or_lt_top (setCoverPly (𝒰 : Set (Set X))) with htop | hlt
    · have hle : setCoverPly (𝒰 : Set (Set X)) ≤ 𝒰.card :=
        setCoverPly_le_iff.mpr fun x ↦
          (Set.encard_le_encard (s := {A ∈ (𝒰 : Set (Set X)) | x ∈ A}) fun _ h ↦ h.1).trans_eq
            (by simp)
      exact absurd (htop ▸ hle) (not_le_of_gt (ENat.natCast_lt_top 𝒰.card))
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      rw [← hk, ENat.natCast_le_natCast, coverOrder_le_iff]
      intro x
      have hfin : {A : Set X | A ∈ (𝒰 : Set (Set X)) ∧ x ∈ A}.Finite :=
        𝒰.finite_toSet.subset fun _ h ↦ h.1
      have hx_le : ({A ∈ (𝒰 : Set (Set X)) | x ∈ A}).encard ≤ k :=
        (setCoverPly_le_iff.mp le_rfl x).trans_eq hk.symm
      rwa [← hfin.cast_ncard_eq, ENat.natCast_le_natCast] at hx_le

/-- Exact bridge between `Dynamics.setCoverOrder` on a `Finset (Set X)` and
`Dynamics.coverOrder`. -/
theorem setCoverOrder_coe_finset (𝒰 : Finset (Set X)) :
    setCoverOrder (𝒰 : Set (Set X)) = ((coverOrder 𝒰 - 1 : ℕ) : ℕ∞) := by
  rw [setCoverOrder_def, setCoverPly_coe_finset, ENat.natCast_sub]; rfl

private lemma one_le_coverOrder_of_cov [Nonempty X] {𝒰 : Finset (Set X)}
    (h𝒰 : (⋃ U ∈ 𝒰, U) = Set.univ) : 1 ≤ coverOrder 𝒰 := by
  have h1 : 1 ≤ setCoverPly (𝒰 : Set (Set X)) :=
    one_le_setCoverPly (isSetCover_iff.mpr (Set.sUnion_eq_biUnion.symm ▸ h𝒰.symm.subset))
  rw [setCoverPly_coe_finset] at h1
  exact_mod_cast h1

/-- Exact bridge between `Dynamics.setCoverDim` on a finite open cover `𝒰` and `Dynamics.coverDim`
on a nonempty compact space. -/
theorem setCoverDim_coe_finset [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {𝒰 : Finset (Set X)} (h𝒰 : IsOpenCover Set.univ (𝒰 : Set (Set X))) :
    setCoverDim (𝒰 : Set (Set X)) + 1 = (coverDim 𝒰 : ℕ∞) := by
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := fun U hU ↦ h𝒰.isOpen hU
  have h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒰.isSetCover (Set.mem_univ x))
    exact Set.mem_iUnion₂.mpr ⟨U, hU, hxU⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒱, hVo, hVc, hVr, hVord⟩ := exists_refinement_coverOrder_eq_coverDim h𝒰_open h𝒰_cov
    have hle : setCoverDim (𝒰 : Set (Set X)) ≤ setCoverOrder (𝒱 : Set (Set X)) :=
      setCoverDim_le_of_refinement (isOpenCover_coe_finset hVo hVc) hVr
    rw [setCoverOrder_coe_finset, hVord] at hle
    have hpos : 1 ≤ coverDim 𝒰 := hVord ▸ one_le_coverOrder_of_cov hVc
    calc setCoverDim (𝒰 : Set (Set X)) + 1 ≤ ((coverDim 𝒰 - 1 : ℕ) : ℕ∞) + 1 :=
          add_le_add hle le_rfl
      _ = ((coverDim 𝒰 - 1 + 1 : ℕ) : ℕ∞) := by norm_cast
      _ = (coverDim 𝒰 : ℕ∞) := by rw [Nat.sub_add_cancel hpos]
  · have hsub : (coverDim 𝒰 : ℕ∞) - 1 ≤ setCoverDim (𝒰 : Set (Set X)) := by
      refine le_iInf fun D ↦ le_iInf fun hDo ↦ le_iInf fun hDr ↦ ?_
      rcases eq_top_or_lt_top (setCoverOrder D) with htop | _
      · exact htop ▸ le_top
      · obtain ⟨b, hbD, hb_fin, hcov⟩ := isCompact_univ.elim_finite_subcover_image
          (fun A hA ↦ hDo.isOpen hA) (Set.sUnion_eq_biUnion.symm ▸ hDo.isSetCover)
        let 𝒱 : Finset (Set X) := hb_fin.toFinset
        have h𝒱_sub : (𝒱 : Set (Set X)) ⊆ D := by simpa [𝒱] using hbD
        have h𝒱_cov : (⋃ V ∈ 𝒱, V) = Set.univ :=
          Set.univ_subset_iff.mp (by simpa [𝒱] using hcov)
        have hcd_le : coverDim 𝒰 ≤ coverOrder 𝒱 :=
          (coverDim_le_iff h𝒰_open h𝒰_cov).mpr ⟨𝒱, fun V hV ↦ hDo.isOpen (h𝒱_sub hV),
            h𝒱_cov, fun V hV ↦ hDr V (h𝒱_sub hV), le_rfl⟩
        have hord_le : setCoverOrder (𝒱 : Set (Set X)) ≤ setCoverOrder D :=
          setCoverOrder_mono_subset h𝒱_sub
        rw [setCoverOrder_coe_finset] at hord_le
        exact (ENat.natCast_le_natCast.mpr (Nat.sub_le_sub_right hcd_le 1)).trans hord_le
    obtain ⟨𝒱, -, hVc, -, hVord⟩ := exists_refinement_coverOrder_eq_coverDim h𝒰_open h𝒰_cov
    have hpos : (1 : ℕ∞) ≤ (coverDim 𝒰 : ℕ∞) :=
      ENat.natCast_le_natCast.mpr (hVord ▸ one_le_coverOrder_of_cov hVc)
    calc (coverDim 𝒰 : ℕ∞) = (coverDim 𝒰 : ℕ∞) - 1 + 1 := (tsub_add_cancel_of_le hpos).symm
      _ ≤ setCoverDim (𝒰 : Set (Set X)) + 1 := add_le_add hsub le_rfl

/-- Unconditional form of `setCoverDim_coe_finset` on compact spaces (valid also when `X` is
empty). -/
theorem setCoverDim_coe_finset_eq_sub_one [TopologicalSpace X] [CompactSpace X]
    {𝒰 : Finset (Set X)} (h𝒰 : IsOpenCover Set.univ (𝒰 : Set (Set X))) :
    setCoverDim (𝒰 : Set (Set X)) = ((coverDim 𝒰 - 1 : ℕ) : ℕ∞) := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [coverDim_eq_zero_of_isEmpty fun U hU ↦ h𝒰.isOpen hU]; simp
  · have h := setCoverDim_coe_finset h𝒰
    have hlt : setCoverDim (𝒰 : Set (Set X)) < ⊤ :=
      (le_self_add.trans h.le).trans_lt (ENat.natCast_lt_top _)
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hd] at h ⊢; norm_cast at h ⊢; omega

/-- Any indexed family with `HasCoverOrderLE V n` satisfies `setCoverOrder (Set.range V) ≤ n`. -/
theorem setCoverOrder_le_of_hasCoverOrderLE {ι : Type*} {V : ι → Set X} {n : ℕ}
    (hV : HasCoverOrderLE V n) : setCoverOrder (Set.range V) ≤ n := by
  classical
  rw [setCoverOrder_le_iff, setCoverPly_le_iff]
  intro x
  change ({A ∈ Set.range V | x ∈ A}).encard ≤ ((n + 1 : ℕ) : ℕ∞)
  by_contra! hlt
  obtain ⟨t, ht_sub, ht_card⟩ :=
    Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt :
      ((n + 2 : ℕ) : ℕ∞) ≤ ({A ∈ Set.range V | x ∈ A}).encard)
  have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
  have ht_img : ∀ A ∈ t, ∃ j : ι, V j = A ∧ x ∈ V j := fun A hA ↦ by
    obtain ⟨⟨j, rfl⟩, hx⟩ := ht_sub hA; exact ⟨j, rfl, hx⟩
  choose g hg_eq hxg using ht_img
  let S : Finset ι :=
      ht_fin.toFinset.attach.image fun A ↦ g A.val (ht_fin.mem_toFinset.mp A.property)
  have hS_card : n + 1 < S.card := by
    have hinj : Function.Injective fun A : ht_fin.toFinset ↦
        g A.val (ht_fin.mem_toFinset.mp A.property) := fun A₁ A₂ h ↦ Subtype.ext <| by
      dsimp only at h
      rw [← hg_eq A₁.val (ht_fin.mem_toFinset.mp A₁.property),
        ← hg_eq A₂.val (ht_fin.mem_toFinset.mp A₂.property), h]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hnc : t.ncard = n + 2 := by
      rw [← ENat.natCast_inj, ht_fin.cast_ncard_eq, ht_card]; norm_cast
    rw [← Set.ncard_eq_toFinset_card t ht_fin, hnc]; omega
  have hxS : x ∈ ⋂ j ∈ S, V j := by
    simp only [Set.mem_iInter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, S]
    rintro j ⟨A, hA, rfl⟩; exact hxg A (ht_fin.mem_toFinset.mp hA)
  rw [(hasCoverOrderLE_iff.mp hV) S hS_card] at hxS
  exact hxS

/-- For an injective family `V : ι → Set X`, `HasCoverOrderLE V n` holds iff
`setCoverOrder (Set.range V) ≤ n`. -/
theorem hasCoverOrderLE_iff_setCoverOrder_le {ι : Type*} {V : ι → Set X}
    (hV_inj : Function.Injective V) {n : ℕ} :
    HasCoverOrderLE V n ↔ setCoverOrder (Set.range V) ≤ n := by
  refine ⟨setCoverOrder_le_of_hasCoverOrderLE, fun h S hS ↦ ?_⟩
  rw [setCoverOrder_le_iff, setCoverPly_le_iff] at h
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  let T : Finset (Set X) := S.image V
  have hT_sub : (T : Set (Set X)) ⊆ {A ∈ Set.range V | x ∈ A} := fun A hA ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨j, hjS, rfl⟩
    exact ⟨⟨j, rfl⟩, Set.mem_iInter₂.mp hx j hjS⟩
  have hT_le : (T.card : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
    calc (T.card : ℕ∞) = (T : Set (Set X)).encard := by simp
      _ ≤ ({A ∈ Set.range V | x ∈ A}).encard := Set.encard_le_encard hT_sub
      _ ≤ ((n + 1 : ℕ) : ℕ∞) := by simpa [ENat.natCast_add] using h x
  rw [Finset.card_image_of_injective S hV_inj, ENat.natCast_le_natCast] at hT_le
  omega

/-- Subtype-indexing form of `hasCoverOrderLE_iff_setCoverOrder_le` for any collection
`C : Set (Set X)`. -/
theorem hasCoverOrderLE_subtypeVal_iff_setCoverOrder_le {C : Set (Set X)} {n : ℕ} :
    HasCoverOrderLE (Subtype.val : C → Set X) n ↔ setCoverOrder C ≤ n := by
  have h := hasCoverOrderLE_iff_setCoverOrder_le (V := (Subtype.val : C → Set X))
    Subtype.val_injective (n := n)
  simpa [Subtype.range_coe_subtype] using h

/-- If `HasCoveringDimLE X d`, then every finite open cover `C` of `Set.univ` satisfies
`setCoverDim C ≤ d`. -/
theorem setCoverDim_le_of_hasCoveringDimLE_of_finite [TopologicalSpace X] {d : ℕ}
    (hdim : HasCoveringDimLE X d) {C : Set (Set X)} (hC_fin : C.Finite)
    (hC_cov : IsOpenCover Set.univ C) : setCoverDim C ≤ d := by
  let 𝒰 : Finset (Set X) := hC_fin.toFinset
  let e := 𝒰.equivFin
  let U : Fin 𝒰.card → Set X := fun i ↦ (e.symm i).val
  have hU_open : ∀ i, IsOpen (U i) :=
      fun i ↦ hC_cov.isOpen (hC_fin.mem_toFinset.mp (e.symm i).property)
  have hU_cov : (⋃ i, U i) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨A, hAC, hxA⟩ := Set.mem_sUnion.mp (hC_cov.isSetCover (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨e ⟨A, hC_fin.mem_toFinset.mpr hAC⟩, by simpa [U] using hxA⟩
  obtain ⟨V, hV_open, hV_sub, hV_cov, hV_card⟩ :=
    (hasCoveringDimLT_iff.mp hdim) 𝒰.card U hU_open hU_cov
  have hD_cov : IsOpenCover Set.univ (Set.range V) := isOpenCover_iff.mpr ⟨by
    rintro _ ⟨i, rfl⟩; exact hV_open i,
    isSetCover_iff.mpr fun x _ ↦ by
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hV_cov ▸ Set.mem_univ x)
      exact Set.mem_sUnion.mpr ⟨V i, ⟨i, rfl⟩, hxi⟩⟩
  have hD_ref : IsCoverRefinement (Set.range V) C := by
    rintro _ ⟨i, rfl⟩; exact ⟨U i, hC_fin.mem_toFinset.mp (e.symm i).property, hV_sub i⟩
  have hV_ord : HasCoverOrderLE V d := hasCoverOrderLE_iff_forall_ncard_le.mpr hV_card
  exact (setCoverDim_le_of_refinement hD_cov hD_ref).trans
    (setCoverOrder_le_of_hasCoverOrderLE hV_ord)

/-- Finset specialization of `setCoverDim_le_of_hasCoveringDimLE_of_finite`. -/
theorem setCoverDim_coe_finset_le_of_hasCoveringDimLE [TopologicalSpace X] {d : ℕ}
    (hdim : HasCoveringDimLE X d) {𝒰 : Finset (Set X)}
    (h𝒰 : IsOpenCover Set.univ (𝒰 : Set (Set X))) :
    setCoverDim (𝒰 : Set (Set X)) ≤ d :=
  setCoverDim_le_of_hasCoveringDimLE_of_finite hdim 𝒰.finite_toSet h𝒰

/-- On a compact space with `HasCoveringDimLE X d`, every open cover `α` of `Set.univ` satisfies
`setCoverDim α ≤ d`. -/
theorem setCoverDim_le_of_hasCoveringDimLE [TopologicalSpace X] [CompactSpace X] {d : ℕ}
    (hdim : HasCoveringDimLE X d) {α : Set (Set X)} (hα : IsOpenCover Set.univ α) :
    setCoverDim α ≤ d := by
  obtain ⟨b, hbα, hb_fin, hbcov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun A hA ↦ hα.isOpen hA) (Set.sUnion_eq_biUnion.symm ▸ hα.isSetCover)
  have hb_cov : IsOpenCover Set.univ b := isOpenCover_iff.mpr
    ⟨fun A hA ↦ hα.isOpen (hbα hA), isSetCover_iff.mpr (Set.sUnion_eq_biUnion.symm ▸ hbcov)⟩
  exact (setCoverDim_mono_subset hbα).trans
    (setCoverDim_le_of_hasCoveringDimLE_of_finite hdim hb_fin hb_cov)

end CoverBridges

section LindenstraussWeissSubadditivity

private lemma exists_finset_refinement_of_setCoverDim_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {α : Set (Set X)} {m : ℕ} (hα : setCoverDim α ≤ m) :
    ∃ 𝒰 : Finset (Set X), IsOpenCover Set.univ (𝒰 : Set (Set X)) ∧
      IsCoverRefinement (𝒰 : Set (Set X)) α ∧ setCoverOrder (𝒰 : Set (Set X)) ≤ m := by
  obtain ⟨D, hDc, hDr, hDo⟩ := setCoverDim_le_natCast_iff.mp hα
  obtain ⟨b, hbD, hb_fin, hbcov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun A hA ↦ hDc.isOpen hA) (Set.sUnion_eq_biUnion.symm ▸ hDc.isSetCover)
  let 𝒰 : Finset (Set X) := hb_fin.toFinset
  have h𝒰_sub : (𝒰 : Set (Set X)) ⊆ D := by simpa [𝒰] using hbD
  have h𝒰_cov : IsOpenCover Set.univ (𝒰 : Set (Set X)) :=
    isOpenCover_coe_finset (fun A hA ↦ hDc.isOpen (h𝒰_sub hA))
      (Set.univ_subset_iff.mp (by simpa [𝒰] using hbcov))
  exact ⟨𝒰, h𝒰_cov, (IsCoverRefinement.of_subset h𝒰_sub).trans hDr,
    (setCoverOrder_mono_subset h𝒰_sub).trans hDo⟩

private def simplexFace {k₁ k₂ : ℕ} (S₁ : Finset (Fin k₁)) (S₂ : Finset (Fin k₂)) :
    Set ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ i ∉ S₁, p.1 i = 0) ∧ (∑ i ∈ S₁, p.1 i = 1) ∧
    (∀ j, 0 ≤ p.2 j) ∧ (∀ j ∉ S₂, p.2 j = 0) ∧ (∑ j ∈ S₂, p.2 j = 1)}

private lemma isClosed_simplexFace {k₁ k₂ : ℕ} (S₁ : Finset (Fin k₁)) (S₂ : Finset (Fin k₂)) :
    IsClosed (simplexFace S₁ S₂) := by
  let P := (Fin k₁ → ℝ) × (Fin k₂ → ℝ)
  have h1 : IsClosed {p : P | ∀ i, 0 ≤ p.1 i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_const : Continuous fun _ : P ↦ (0 : ℝ))
      ((continuous_apply i).comp continuous_fst)
  have h2 : IsClosed {p : P | ∀ i ∉ S₁, p.1 i = 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ ↦ isClosed_eq ((continuous_apply i).comp continuous_fst)
        (continuous_const : Continuous fun _ : P ↦ (0 : ℝ))
  have h3 : IsClosed {p : P | ∑ i ∈ S₁, p.1 i = 1} :=
    isClosed_eq (continuous_finsetSum S₁ fun i _ ↦ (continuous_apply i).comp continuous_fst)
      (continuous_const : Continuous fun _ : P ↦ (1 : ℝ))
  have h4 : IsClosed {p : P | ∀ j, 0 ≤ p.2 j} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le (continuous_const : Continuous fun _ : P ↦ (0 : ℝ))
      ((continuous_apply j).comp continuous_snd)
  have h5 : IsClosed {p : P | ∀ j ∉ S₂, p.2 j = 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ ↦ isClosed_eq ((continuous_apply j).comp continuous_snd)
        (continuous_const : Continuous fun _ : P ↦ (0 : ℝ))
  have h6 : IsClosed {p : P | ∑ j ∈ S₂, p.2 j = 1} :=
    isClosed_eq (continuous_finsetSum S₂ fun j _ ↦ (continuous_apply j).comp continuous_snd)
      (continuous_const : Continuous fun _ : P ↦ (1 : ℝ))
  simpa only [simplexFace, Set.ofPred_and] using
    h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

private lemma hasCoveringDimLE_simplexFace {k₁ k₂ m n : ℕ} {S₁ : Finset (Fin k₁)}
    {S₂ : Finset (Fin k₂)} (hS₁_ne : S₁.Nonempty) (hS₁_card : S₁.card ≤ m + 1)
    (hS₂_ne : S₂.Nonempty) (hS₂_card : S₂.card ≤ n + 1) :
    HasCoveringDimLE (simplexFace S₁ S₂) (m + n) := by
  classical
  let i₀ := hS₁_ne.choose; let j₀ := hS₂_ne.choose
  have hi₀ : i₀ ∈ S₁ := hS₁_ne.choose_spec; have hj₀ : j₀ ∈ S₂ := hS₂_ne.choose_spec
  let S₁' := S₁.erase i₀; let S₂' := S₂.erase j₀
  have ha_eq : S₁'.card + 1 = S₁.card := Finset.card_erase_add_one hi₀
  have hb_eq : S₂'.card + 1 = S₂.card := Finset.card_erase_add_one hj₀
  let eS₁ := S₁'.equivFin; let eS₂ := S₂'.equivFin
  let g (p : simplexFace S₁ S₂) (t : Fin (S₁'.card + S₂'.card)) : ℝ :=
    Fin.addCases (motive := fun _ ↦ ℝ)
      (fun r ↦ p.val.1 (eS₁.symm r).val) (fun s ↦ p.val.2 (eS₂.symm s).val) t
  have hg_mem : ∀ p, g p ∈ Set.Icc (0 : Fin (S₁'.card + S₂'.card) → ℝ) 1 := fun p ↦
    ⟨Fin.addCases (motive := fun t ↦ 0 ≤ g p t)
      (fun r ↦ by simp only [g, Fin.addCases_left]; exact p.property.1 _)
      (fun s ↦ by simp only [g, Fin.addCases_right]; exact p.property.2.2.2.1 _),
     Fin.addCases (motive := fun t ↦ g p t ≤ 1)
      (fun r ↦ by
        simp only [g, Fin.addCases_left]
        exact (Finset.single_le_sum (fun i _ ↦ p.property.1 i)
          (Finset.mem_of_mem_erase (eS₁.symm r).property)).trans_eq p.property.2.2.1)
      (fun s ↦ by
        simp only [g, Fin.addCases_right]
        exact (Finset.single_le_sum (fun j _ ↦ p.property.2.2.2.1 j)
          (Finset.mem_of_mem_erase (eS₂.symm s).property)).trans_eq p.property.2.2.2.2.2)⟩
  let ψ : simplexFace S₁ S₂ → Set.Icc (0 : Fin (S₁'.card + S₂'.card) → ℝ) 1 :=
    fun p ↦ ⟨g p, hg_mem p⟩
  have hψ_cont : Continuous ψ := by
    refine Continuous.subtype_mk (continuous_pi fun t ↦ ?_) _
    refine Fin.addCases (motive := fun t ↦ Continuous fun p : simplexFace S₁ S₂ ↦ g p t)
      (fun r ↦ ?_) (fun s ↦ ?_) t
    · have h : Continuous fun p : simplexFace S₁ S₂ ↦ p.val.1 (eS₁.symm r).val :=
        (continuous_apply _).comp (continuous_fst.comp continuous_subtypeVal)
      simpa only [g, Fin.addCases_left] using h
    · have h : Continuous fun p : simplexFace S₁ S₂ ↦ p.val.2 (eS₂.symm s).val :=
        (continuous_apply _).comp (continuous_snd.comp continuous_subtypeVal)
      simpa only [g, Fin.addCases_right] using h
  have hψ_inj : Function.Injective ψ := fun p₁ p₂ hp ↦ by
    have hcoord := congrFun (congrArg Subtype.val hp)
    have hfst' : ∀ i ∈ S₁', p₁.val.1 i = p₂.val.1 i := fun i hi ↦ by
      simpa [ψ, g] using hcoord (Fin.castAdd S₂'.card (eS₁ ⟨i, hi⟩))
    have hsnd' : ∀ j ∈ S₂', p₁.val.2 j = p₂.val.2 j := fun j hj ↦ by
      simpa [ψ, g] using hcoord (Fin.natAdd S₁'.card (eS₂ ⟨j, hj⟩))
    refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_))
    · by_cases hiS : i ∈ S₁
      · by_cases hi0 : i = i₀
        · subst hi0
          have h1 := Finset.add_sum_erase S₁ p₁.val.1 hi₀
          have h2 := Finset.add_sum_erase S₁ p₂.val.1 hi₀
          rw [p₁.property.2.2.1] at h1; rw [p₂.property.2.2.1] at h2
          have hsum : ∑ x ∈ S₁', p₁.val.1 x = ∑ x ∈ S₁', p₂.val.1 x := Finset.sum_congr rfl hfst'
          linarith
        · exact hfst' i (Finset.mem_erase.mpr ⟨hi0, hiS⟩)
      · rw [p₁.property.2.1 i hiS, p₂.property.2.1 i hiS]
    · by_cases hjS : j ∈ S₂
      · by_cases hj0 : j = j₀
        · subst hj0
          have h1 := Finset.add_sum_erase S₂ p₁.val.2 hj₀
          have h2 := Finset.add_sum_erase S₂ p₂.val.2 hj₀
          rw [p₁.property.2.2.2.2.2] at h1; rw [p₂.property.2.2.2.2.2] at h2
          have hsum : ∑ y ∈ S₂', p₁.val.2 y = ∑ y ∈ S₂', p₂.val.2 y := Finset.sum_congr rfl hsnd'
          linarith
        · exact hsnd' j (Finset.mem_erase.mpr ⟨hj0, hjS⟩)
      · rw [p₁.property.2.2.2.2.1 j hjS, p₂.property.2.2.2.2.1 j hjS]
  have hface_sub : simplexFace S₁ S₂ ⊆
      (Set.Icc (0 : Fin k₁ → ℝ) 1) ×ˢ (Set.Icc (0 : Fin k₂ → ℝ) 1) := fun p hp ↦
    ⟨⟨hp.1, fun i ↦ if hi : i ∈ S₁ then
      (Finset.single_le_sum (fun i' _ ↦ hp.1 i') hi).trans_eq hp.2.2.1
      else by rw [hp.2.1 i hi]; exact zero_le_one⟩,
    ⟨hp.2.2.2.1, fun j ↦ if hj : j ∈ S₂ then
      (Finset.single_le_sum (fun j' _ ↦ hp.2.2.2.1 j') hj).trans_eq hp.2.2.2.2.2
      else by rw [hp.2.2.2.2.1 j hj]; exact zero_le_one⟩⟩
  have : CompactSpace (simplexFace S₁ S₂) := isCompact_iff_compactSpace.mp
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_simplexFace S₁ S₂) hface_sub)
  exact ((hψ_cont.isClosedEmbedding hψ_inj).hasCoveringDimLE
    (hasCoveringDimLE_unitCube_pi (S₁'.card + S₂'.card))).mono (by omega)

private lemma ply_coe_finset_le {X : Type*} {𝒰 : Finset (Set X)} {m : ℕ}
    (h𝒰 : setCoverOrder (𝒰 : Set (Set X)) ≤ m) (x : X) :
    {i : Fin 𝒰.card | x ∈ (𝒰.equivFin.symm i).val}.encard ≤ ((m + 1 : ℕ) : ℕ∞) := by
  let e := 𝒰.equivFin
  let U : Fin 𝒰.card → Set X := fun i ↦ (e.symm i).val
  have himg : U '' {i : Fin 𝒰.card | x ∈ U i} ⊆ {A ∈ (𝒰 : Set (Set X)) | x ∈ A} := by
    rintro _ ⟨i, hi, rfl⟩; exact ⟨(e.symm i).property, hi⟩
  have hinj : Function.Injective U := fun i₁ i₂ h ↦ e.symm.injective (Subtype.ext h)
  rw [← hinj.encard_image]
  have hle := (Set.encard_le_encard himg).trans
    (setCoverPly_le_iff.mp (setCoverOrder_le_iff.mp h𝒰) x)
  simpa [ENat.natCast_add] using hle

private lemma setCoverDim_coverJoin_finset_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {m n : ℕ} {𝒰 𝒱 : Finset (Set X)}
    (h𝒰_cov : IsOpenCover Set.univ (𝒰 : Set (Set X)))
    (h𝒱_cov : IsOpenCover Set.univ (𝒱 : Set (Set X)))
    (h𝒰_ord : setCoverOrder (𝒰 : Set (Set X)) ≤ m)
    (h𝒱_ord : setCoverOrder (𝒱 : Set (Set X)) ≤ n) :
    setCoverDim (coverJoin (𝒰 : Set (Set X)) (𝒱 : Set (Set X))) ≤ ((m + n : ℕ) : ℕ∞) := by
  classical
  let k₁ := 𝒰.card; let k₂ := 𝒱.card
  let e₁ := 𝒰.equivFin; let e₂ := 𝒱.equivFin
  let U : Fin k₁ → Set X := fun i ↦ (e₁.symm i).val
  let V : Fin k₂ → Set X := fun j ↦ (e₂.symm j).val
  have hU_cov : Set.univ ⊆ ⋃ i, U i := fun x _ ↦ by
    obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp (h𝒰_cov.isSetCover (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨e₁ ⟨A, hA⟩, by simpa [U] using hxA⟩
  have hV_cov : Set.univ ⊆ ⋃ j, V j := fun x _ ↦ by
    obtain ⟨B, hB, hxB⟩ := Set.mem_sUnion.mp (h𝒱_cov.isSetCover (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨e₂ ⟨B, hB⟩, by simpa [V] using hxB⟩
  obtain ⟨f, hf_supp, hf_sum, hf_mem, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun i ↦ h𝒰_cov.isOpen (e₁.symm i).property) isCompact_univ hU_cov
  obtain ⟨g, hg_supp, hg_sum, hg_mem, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun j ↦ h𝒱_cov.isOpen (e₂.symm j).property) isCompact_univ hV_cov
  let P := (Fin k₁ → ℝ) × (Fin k₂ → ℝ)
  let Idx := {q : Finset (Fin k₁) × Finset (Fin k₂) //
    q.1.Nonempty ∧ q.1.card ≤ m + 1 ∧ q.2.Nonempty ∧ q.2.card ≤ n + 1}
  let K : Set P := ⋃ q : Idx, simplexFace q.val.1 q.val.2
  have hK_dim : HasCoveringDimLE K (m + n) := by
    let F : Idx → Set K := fun q ↦ (Subtype.val : K → P) ⁻¹' simplexFace q.val.1 q.val.2
    have hF_cov : (⋃ q, F q) = Set.univ := Set.eq_univ_of_forall fun p ↦ by
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp p.property
      exact Set.mem_iUnion.mpr ⟨q, hq⟩
    have hF_dim : ∀ q, HasCoveringDimLE (F q) (m + n) := fun q ↦
      ((Set.subtypePreimageHomeomorph (Set.subset_iUnion (fun q : Idx ↦
        simplexFace q.val.1 q.val.2) q)).hasCoveringDimLE (m + n)).mpr
        (hasCoveringDimLE_simplexFace q.property.1 q.property.2.1 q.property.2.2.1 q.property.2.2.2)
    exact hasCoveringDimLE_of_finite_closed_cover
      (fun q : Idx ↦ (isClosed_simplexFace q.val.1 q.val.2).preimage continuous_subtypeVal)
      hF_cov hF_dim
  let Φ : X → P := fun x ↦ (fun i ↦ f i x, fun j ↦ g j x)
  have hΦ_mem : ∀ x : X, Φ x ∈ K := fun x ↦ by
    let S₁ : Finset (Fin k₁) := Finset.univ.filter fun i ↦ 0 < f i x
    let S₂ : Finset (Fin k₂) := Finset.univ.filter fun j ↦ 0 < g j x
    have hS₁_card : S₁.card ≤ m + 1 := by
      have hsub : (S₁ : Set (Fin k₁)) ⊆ {i | x ∈ U i} := fun i hi ↦
        hf_supp i (subset_tsupport _ (ne_of_gt (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2))
      exact_mod_cast ((Set.encard_coe_eq_coe_finsetCard S₁).symm ▸
        (Set.encard_le_encard hsub)).trans (ply_coe_finset_le h𝒰_ord x)
    have hS₂_card : S₂.card ≤ n + 1 := by
      have hsub : (S₂ : Set (Fin k₂)) ⊆ {j | x ∈ V j} := fun j hj ↦
        hg_supp j (subset_tsupport _ (ne_of_gt (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2))
      exact_mod_cast ((Set.encard_coe_eq_coe_finsetCard S₂).symm ▸
        (Set.encard_le_encard hsub)).trans (ply_coe_finset_le h𝒱_ord x)
    have hf_sum_S₁ : ∑ i ∈ S₁, f i x = 1 := by
      have h1 := hf_sum (Set.mem_univ x)
      simp only [Finset.sum_apply, Pi.one_apply] at h1
      rw [Finset.sum_subset (Finset.subset_univ S₁), h1]
      intro i _ hi
      exact le_antisymm (not_lt.mp fun hlt ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)) (hf_mem i x).1
    have hg_sum_S₂ : ∑ j ∈ S₂, g j x = 1 := by
      have h1 := hg_sum (Set.mem_univ x)
      simp only [Finset.sum_apply, Pi.one_apply] at h1
      rw [Finset.sum_subset (Finset.subset_univ S₂), h1]
      intro j _ hj
      exact le_antisymm (not_lt.mp fun hlt ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)) (hg_mem j x).1
    have hS₁_ne : S₁.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hf_sum_S₁
      exact zero_ne_one hf_sum_S₁
    have hS₂_ne : S₂.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hg_sum_S₂
      exact zero_ne_one hg_sum_S₂
    exact Set.mem_iUnion.mpr ⟨⟨(S₁, S₂), hS₁_ne, hS₁_card, hS₂_ne, hS₂_card⟩,
      fun i ↦ (hf_mem i x).1, fun i hi ↦ le_antisymm (not_lt.mp fun hlt ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)) (hf_mem i x).1, hf_sum_S₁,
      fun j ↦ (hg_mem j x).1, fun j hj ↦ le_antisymm (not_lt.mp fun hlt ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)) (hg_mem j x).1, hg_sum_S₂⟩
  let eK := (Fintype.equivFin (Fin k₁ × Fin k₂)).symm
  let W : Fin (Fintype.card (Fin k₁ × Fin k₂)) → Set K := fun r ↦
    {p : K | 0 < p.val.1 (eK r).1 ∧ 0 < p.val.2 (eK r).2}
  have hW_cov : (⋃ r, W r) = Set.univ := Set.eq_univ_of_forall fun p ↦ by
    obtain ⟨⟨⟨S₁, S₂⟩, _, _, _, _⟩, hp⟩ := Set.mem_iUnion.mp p.property
    have hex1 : ∃ i ∈ S₁, 0 < p.val.1 i := by
      by_contra hnot; push Not at hnot
      have h0 : ∑ i ∈ S₁, p.val.1 i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnot i hi) (hp.1 i)
      linarith [hp.2.2.1]
    have hex2 : ∃ j ∈ S₂, 0 < p.val.2 j := by
      by_contra hnot; push Not at hnot
      have h0 : ∑ j ∈ S₂, p.val.2 j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ le_antisymm (hnot j hj) (hp.2.2.2.1 j)
      linarith [hp.2.2.2.2.2]
    obtain ⟨i, _, hi⟩ := hex1; obtain ⟨j, _, hj⟩ := hex2
    exact Set.mem_iUnion.mpr ⟨eK.symm (i, j), by simpa [W] using ⟨hi, hj⟩⟩
  obtain ⟨W', hW'_open, hW'_sub, hW'_cov, hW'_card⟩ := (hasCoveringDimLT_iff.mp hK_dim) _ W
    (fun r ↦ (isOpen_lt continuous_const ((continuous_apply (eK r).1).comp
      (continuous_fst.comp continuous_subtypeVal))).inter
      (isOpen_lt continuous_const ((continuous_apply (eK r).2).comp
        (continuous_snd.comp continuous_subtypeVal)))) hW_cov
  let Φ' : X → K := fun x ↦ ⟨Φ x, hΦ_mem x⟩
  have hΦ'_cont : Continuous Φ' := ((continuous_pi fun i ↦ (f i).continuous).prodMk
    (continuous_pi fun j ↦ (g j).continuous)).subtype_mk hΦ_mem
  let D : Set (Set X) := Set.range fun r ↦ Φ' ⁻¹' W' r
  have hD_cov : IsOpenCover Set.univ D := isOpenCover_iff.mpr
    ⟨by rintro _ ⟨r, rfl⟩; exact (hW'_open r).preimage hΦ'_cont,
     isSetCover_iff.mpr fun x _ ↦ by
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hW'_cov ▸ Set.mem_univ (Φ' x))
      exact Set.mem_sUnion.mpr ⟨Φ' ⁻¹' W' r, ⟨r, rfl⟩, hr⟩⟩
  have hD_ref : IsCoverRefinement D (coverJoin (𝒰 : Set (Set X)) (𝒱 : Set (Set X))) := by
    rintro _ ⟨r, rfl⟩
    refine ⟨U (eK r).1 ∩ V (eK r).2, mem_coverJoin_iff.mpr ⟨U (eK r).1, (e₁.symm (eK r).1).property,
      V (eK r).2, (e₂.symm (eK r).2).property, rfl⟩, fun x hx ↦ ?_⟩
    exact ⟨hf_supp _ (subset_tsupport _ (ne_of_gt (hW'_sub r hx).1)),
      hg_supp _ (subset_tsupport _ (ne_of_gt (hW'_sub r hx).2))⟩
  have hD_eq : D = coverPreimage Φ' (Set.range W') := by ext A; simp [D, coverPreimage]
  have hD_ord : setCoverOrder D ≤ ((m + n : ℕ) : ℕ∞) := by
    rw [hD_eq]
    exact (setCoverOrder_coverPreimage_le Φ' (Set.range W')).trans
      (setCoverOrder_le_of_hasCoverOrderLE
        (hasCoverOrderLE_iff_forall_ncard_le.mpr fun p ↦ hW'_card p))
  exact (setCoverDim_le_of_refinement hD_cov hD_ref).trans hD_ord

/-- **Lindenstrauss–Weiss subadditivity (`[LiW00, Cor. 2.5]`)**: on a compact Hausdorff space,
`setCoverDim (coverJoin α β) ≤ setCoverDim α + setCoverDim β` for arbitrary families `α, β` (and in
particular open covers). -/
theorem setCoverDim_coverJoin_le {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (α β : Set (Set X)) :
    setCoverDim (coverJoin α β) ≤ setCoverDim α + setCoverDim β := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  rcases eq_top_or_lt_top (setCoverDim α) with hα_top | hα_lt
  · rw [hα_top, top_add]; exact le_top
  rcases eq_top_or_lt_top (setCoverDim β) with hβ_top | hβ_lt
  · rw [hβ_top, add_top]; exact le_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hα_lt.ne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hβ_lt.ne
  obtain ⟨𝒰, h𝒰_cov, h𝒰_ref, h𝒰_ord⟩ := exists_finset_refinement_of_setCoverDim_le hm.symm.le
  obtain ⟨𝒱, h𝒱_cov, h𝒱_ref, h𝒱_ord⟩ := exists_finset_refinement_of_setCoverDim_le hn.symm.le
  have hjoin_ref : IsCoverRefinement (coverJoin (𝒰 : Set (Set X)) (𝒱 : Set (Set X)))
      (coverJoin α β) := by
    rintro _ ⟨U, hU, V, hV, rfl⟩
    obtain ⟨A, hA, hUA⟩ := h𝒰_ref U hU; obtain ⟨B, hB, hVB⟩ := h𝒱_ref V hV
    exact ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, Set.inter_subset_inter hUA hVB⟩
  calc setCoverDim (coverJoin α β)
      ≤ setCoverDim (coverJoin (𝒰 : Set (Set X)) (𝒱 : Set (Set X))) :=
        setCoverDim_mono_refinement hjoin_ref
    _ ≤ ((m + n : ℕ) : ℕ∞) :=
        setCoverDim_coverJoin_finset_le h𝒰_cov h𝒱_cov h𝒰_ord h𝒱_ord
    _ = setCoverDim α + setCoverDim β := by rw [← hm, ← hn, ENat.natCast_add]

/-- Finset binary-join analog of `Dynamics.setCoverDim_coverJoin_le` for `Dynamics.coverDim`. -/
theorem coverDim_coverJoin_le {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq (Set X)] {𝒰 𝒱 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ)
    (h𝒱_open : ∀ V ∈ 𝒱, IsOpen V) (h𝒱_cov : (⋃ V ∈ 𝒱, V) = Set.univ) :
    coverDim ((𝒰 ×ˢ 𝒱).image fun p ↦ p.1 ∩ p.2) ≤ coverDim 𝒰 + coverDim 𝒱 - 1 := by
  let 𝒲 := (𝒰 ×ˢ 𝒱).image fun p ↦ p.1 ∩ p.2
  have h𝒲_coe : (𝒲 : Set (Set X)) = coverJoin (𝒰 : Set (Set X)) (𝒱 : Set (Set X)) := by
    ext E; simp only [𝒲, Finset.mem_coe, Finset.mem_image, Finset.mem_product, mem_coverJoin_iff]
    exact ⟨fun ⟨⟨A, B⟩, ⟨hA, hB⟩, hE⟩ ↦ ⟨A, hA, B, hB, hE.symm⟩,
      fun ⟨A, hA, B, hB, hE⟩ ↦ ⟨(A, B), ⟨hA, hB⟩, hE.symm⟩⟩
  have h𝒰c := isOpenCover_coe_finset h𝒰_open h𝒰_cov
  have h𝒱c := isOpenCover_coe_finset h𝒱_open h𝒱_cov
  have h𝒲c : IsOpenCover Set.univ (𝒲 : Set (Set X)) := by
    rw [h𝒲_coe]
    exact isOpenCover_iff.mpr
      ⟨(by rintro _ ⟨A, hA, B, hB, rfl⟩; exact (h𝒰_open A hA).inter (h𝒱_open B hB)),
       h𝒰c.isSetCover.coverJoin h𝒱c.isSetCover⟩
  rcases isEmpty_or_nonempty X with _ | _
  · rw [coverDim_eq_zero_of_isEmpty fun W hW ↦ h𝒲c.isOpen hW]; simp
  · have hsub := setCoverDim_coverJoin_le (𝒰 : Set (Set X)) (𝒱 : Set (Set X))
    rw [← h𝒲_coe] at hsub
    have h1 := setCoverDim_coe_finset h𝒰c
    have h2 := setCoverDim_coe_finset h𝒱c
    have h3 := setCoverDim_coe_finset h𝒲c
    obtain ⟨d𝒰, hd𝒰⟩ := ENat.ne_top_iff_exists.mp
      ((le_self_add.trans h1.le).trans_lt (ENat.natCast_lt_top _)).ne
    obtain ⟨d𝒱, hd𝒱⟩ := ENat.ne_top_iff_exists.mp
      ((le_self_add.trans h2.le).trans_lt (ENat.natCast_lt_top _)).ne
    obtain ⟨d𝒲, hd𝒲⟩ := ENat.ne_top_iff_exists.mp
      ((le_self_add.trans h3.le).trans_lt (ENat.natCast_lt_top _)).ne
    rw [← hd𝒰] at h1 hsub; rw [← hd𝒱] at h2 hsub; rw [← hd𝒲] at h3 hsub
    norm_cast at h1 h2 h3 hsub
    change coverDim 𝒲 ≤ coverDim 𝒰 + coverDim 𝒱 - 1
    omega

/-- Subadditivity of `Dynamics.setCoverDim` for group-action joins `Dynamics.finsetCoverJoin` on
compact Hausdorff spaces (valid for any finite collection `𝒰`). -/
theorem setCoverDim_finsetCoverJoin_le {G X : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] (S : Finset G)
    (𝒰 : Finset (Set X)) :
    setCoverDim (finsetCoverJoin G S 𝒰 : Set (Set X)) ≤
      (S.card : ℕ∞) * setCoverDim (𝒰 : Set (Set X)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have hem : (finsetCoverJoin G (∅ : Finset G) 𝒰 : Set (Set X)) = {Set.univ} := by
      ext V; simp only [Finset.mem_coe, mem_finsetCoverJoin_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨f, _, hV⟩ ↦ by subst hV; ext x; simp,
        fun hV ↦ ⟨fun g ↦ (Finset.notMem_empty g.val g.property).elim,
          fun g ↦ (Finset.notMem_empty g.val g.property).elim, by subst hV; ext x; simp⟩⟩
    rw [hem, setCoverDim_singleton_univ]; simp
  | @insert g S hg ih =>
    let α := coverPreimage (fun x : X ↦ g • x) (𝒰 : Set (Set X))
    let β := (finsetCoverJoin G S 𝒰 : Set (Set X))
    have href : IsCoverRefinement (coverJoin α β)
        (finsetCoverJoin G (insert g S) 𝒰 : Set (Set X)) := by
      rintro _ ⟨A, ⟨U, hU, rfl⟩, B, hB, rfl⟩
      obtain ⟨f, hfU, rfl⟩ := mem_finsetCoverJoin_iff.mp (Finset.mem_coe.mp hB)
      let f' : ↥(insert g S) → Set X := fun h ↦
        if hh : h.val = g then U else f ⟨h.val, (Finset.mem_insert.mp h.property).resolve_left hh⟩
      refine ⟨⋂ h : ↥(insert g S), h.val⁻¹ • f' h,
        Finset.mem_coe.mpr (mem_finsetCoverJoin_iff.mpr
          ⟨f', fun h ↦ by dsimp [f']; split_ifs <;> [exact hU; exact hfU _], rfl⟩),
        fun x hx ↦ ?_⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter] at hx ⊢
      intro h; dsimp [f']; split_ifs with hh
      · rw [hh]; exact Set.mem_smul_set_iff_inv_smul_mem.mpr (by simpa using hx.1)
      · exact hx.2 ⟨h.val, (Finset.mem_insert.mp h.property).resolve_left hh⟩
    calc setCoverDim (finsetCoverJoin G (insert g S) 𝒰 : Set (Set X))
        ≤ setCoverDim (coverJoin α β) := setCoverDim_mono_refinement href
      _ ≤ setCoverDim α + setCoverDim β := setCoverDim_coverJoin_le α β
      _ ≤ setCoverDim (𝒰 : Set (Set X)) + (S.card : ℕ∞) * setCoverDim (𝒰 : Set (Set X)) :=
          add_le_add (setCoverDim_coverPreimage_le (continuous_const_smul g) _) ih
      _ = ((insert g S).card : ℕ∞) * setCoverDim (𝒰 : Set (Set X)) := by
          rw [Finset.card_insert_of_notMem hg, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
            add_comm]

/-- Subadditivity of `Dynamics.coverDim` under `Dynamics.finsetCoverJoin` on compact Hausdorff
spaces. -/
theorem coverDim_finset_coverJoin_le {G X : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] (S : Finset G)
    {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) :
    coverDim (finsetCoverJoin G S 𝒰) ≤ S.card * (coverDim 𝒰 - 1) + 1 := by
  have hJ_open : ∀ V ∈ finsetCoverJoin G S 𝒰, IsOpen V := fun _ hV ↦
    isOpen_mem_finsetCoverJoin h𝒰_open hV
  rcases isEmpty_or_nonempty X with _ | _
  · rw [coverDim_eq_zero_of_isEmpty hJ_open]; simp
  · have h𝒰c := isOpenCover_coe_finset h𝒰_open h𝒰_cov
    have hJc := isOpenCover_coe_finset hJ_open (iUnion_finsetCoverJoin_eq_univ h𝒰_cov)
    have hsub := setCoverDim_finsetCoverJoin_le S 𝒰
    have h1 := setCoverDim_coe_finset h𝒰c
    have h2 := setCoverDim_coe_finset hJc
    obtain ⟨d𝒰, hd𝒰⟩ := ENat.ne_top_iff_exists.mp
      ((le_self_add.trans h1.le).trans_lt (ENat.natCast_lt_top _)).ne
    obtain ⟨dJ, hdJ⟩ := ENat.ne_top_iff_exists.mp
      ((le_self_add.trans h2.le).trans_lt (ENat.natCast_lt_top _)).ne
    rw [← hd𝒰] at h1 hsub; rw [← hdJ] at h2 hsub
    norm_cast at h1 h2 hsub
    have hd𝒰_eq : d𝒰 = coverDim 𝒰 - 1 := by omega
    rw [hd𝒰_eq] at hsub
    omega

/-- Cartesian product cover $\alpha \times \beta = \{A \times B \mid A \in \alpha,\; B \in \beta\}$
on `X × Y`. -/
def coverProd {X Y : Type*} (α : Set (Set X)) (β : Set (Set Y)) : Set (Set (X × Y)) :=
  {W | ∃ A ∈ α, ∃ B ∈ β, W = A ×ˢ B}

/-- Definitional formula for `Dynamics.coverProd`. -/
theorem coverProd_def {X Y : Type*} (α : Set (Set X)) (β : Set (Set Y)) :
    coverProd α β = {W | ∃ A ∈ α, ∃ B ∈ β, W = A ×ˢ B} := rfl

/-- Membership characterization for `Dynamics.coverProd`. -/
@[simp, grind =]
theorem mem_coverProd_iff {X Y : Type*} {α : Set (Set X)} {β : Set (Set Y)} {W : Set (X × Y)} :
    W ∈ coverProd α β ↔ ∃ A ∈ α, ∃ B ∈ β, W = A ×ˢ B := Iff.rfl

/-- Realization of `Dynamics.coverProd` as the binary join of coordinate-projection pullbacks. -/
theorem coverProd_eq_coverJoin_coverPreimage {X Y : Type*} (α : Set (Set X)) (β : Set (Set Y)) :
    coverProd α β = coverJoin (coverPreimage Prod.fst α) (coverPreimage Prod.snd β) := by
  ext W; simp only [mem_coverProd_iff, mem_coverJoin_iff, mem_coverPreimage_iff]
  refine ⟨fun ⟨A, hA, B, hB, hW⟩ ↦ ⟨Prod.fst ⁻¹' A, ⟨A, hA, rfl⟩,
      Prod.snd ⁻¹' B, ⟨B, hB, rfl⟩, hW ▸ rfl⟩,
    fun ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, hW⟩ ↦ ⟨A, hA, B, hB, hW ▸ rfl⟩⟩

/-- The product cover of two open covers of `Set.univ` is an open cover of `Set.univ` on `X × Y`.
-/
theorem IsOpenCover.coverProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {α : Set (Set X)} {β : Set (Set Y)}
    (hα : IsOpenCover Set.univ α) (hβ : IsOpenCover Set.univ β) :
    IsOpenCover Set.univ (coverProd α β) := by
  refine isOpenCover_iff.mpr ⟨?_, isSetCover_iff.mpr fun ⟨x, y⟩ _ ↦ ?_⟩
  · rintro _ ⟨A, hA, B, hB, rfl⟩; exact (hα.isOpen hA).prod (hβ.isOpen hB)
  · obtain ⟨A, hA, hx⟩ := Set.mem_sUnion.mp (hα.isSetCover (Set.mem_univ x))
    obtain ⟨B, hB, hy⟩ := Set.mem_sUnion.mp (hβ.isSetCover (Set.mem_univ y))
    exact Set.mem_sUnion.mpr ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, hx, hy⟩

/-- Product-cover subadditivity on compact Hausdorff spaces:
`setCoverDim (coverProd α β) ≤ setCoverDim α + setCoverDim β` for arbitrary families `α, β` (and in
particular open covers). -/
theorem setCoverDim_coverProd_le {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (α : Set (Set X)) (β : Set (Set Y)) :
    setCoverDim (coverProd α β) ≤ setCoverDim α + setCoverDim β := by
  rw [coverProd_eq_coverJoin_coverPreimage]
  exact (setCoverDim_coverJoin_le _ _).trans
    (add_le_add (setCoverDim_coverPreimage_le continuous_fst α)
      (setCoverDim_coverPreimage_le continuous_snd β))

end LindenstraussWeissSubadditivity

section OppositeFaceCubeCover

/-- A subset `U ⊆ [0, 1]^N` is opposite-face-disjoint if for every coordinate `c : Fin N`, `U`
does not intersect both `{x | x c = 0}` and `{x | x c = 1}`. -/
def oppositeFaceDisjoint {N : ℕ} (U : Set (Set.Icc (0 : Fin N → ℝ) 1)) : Prop :=
  ∀ c : Fin N, ¬ ((∃ x ∈ U, x.val c = 0) ∧ (∃ y ∈ U, y.val c = 1))

/-- Definitional formula for `Dynamics.oppositeFaceDisjoint`. -/
theorem oppositeFaceDisjoint_def {N : ℕ} (U : Set (Set.Icc (0 : Fin N → ℝ) 1)) :
    oppositeFaceDisjoint U =
      (∀ c : Fin N, ¬ ((∃ x ∈ U, x.val c = 0) ∧ (∃ y ∈ U, y.val c = 1))) := rfl

/-- Equivalence characterization for `Dynamics.oppositeFaceDisjoint`. -/
@[grind =]
theorem oppositeFaceDisjoint_iff {N : ℕ} {U : Set (Set.Icc (0 : Fin N → ℝ) 1)} :
    oppositeFaceDisjoint U ↔
      ∀ c : Fin N, ¬ ((∃ x ∈ U, x.val c = 0) ∧ (∃ y ∈ U, y.val c = 1)) := Iff.rfl

/-- Subsets of opposite-face-disjoint sets are opposite-face-disjoint. -/
theorem oppositeFaceDisjoint_of_subset {N : ℕ} {U V : Set (Set.Icc (0 : Fin N → ℝ) 1)}
    (hUV : U ⊆ V) (hV : oppositeFaceDisjoint V) : oppositeFaceDisjoint U := fun c ⟨hx, hy⟩ ↦
  hV c ⟨let ⟨x, hxU, hxc⟩ := hx; ⟨x, hUV hxU, hxc⟩,
    let ⟨y, hyU, hyc⟩ := hy; ⟨y, hUV hyU, hyc⟩⟩

/-- Canonical open box cover of `[0, 1]^N` indexed by `s : Fin N → Bool`, with coordinate intervals
`[0, 2/3)` when `s c = false` and `(1/3, 1]` when `s c = true`. -/
def unitCubeBoxCover (N : ℕ) : Set (Set (Set.Icc (0 : Fin N → ℝ) 1)) :=
  Set.range fun s : Fin N → Bool ↦
    {x : Set.Icc (0 : Fin N → ℝ) 1 |
      ∀ c : Fin N, (s c = false → x.val c < 2 / 3) ∧ (s c = true → 1 / 3 < x.val c)}

/-- Definitional formula for `Dynamics.unitCubeBoxCover`. -/
theorem unitCubeBoxCover_def (N : ℕ) :
    unitCubeBoxCover N = Set.range fun s : Fin N → Bool ↦
      {x : Set.Icc (0 : Fin N → ℝ) 1 |
        ∀ c : Fin N, (s c = false → x.val c < 2 / 3) ∧ (s c = true → 1 / 3 < x.val c)} := rfl

/-- Membership characterization for `Dynamics.unitCubeBoxCover`. -/
@[simp, grind =]
theorem mem_unitCubeBoxCover_iff {N : ℕ} {U : Set (Set.Icc (0 : Fin N → ℝ) 1)} :
    U ∈ unitCubeBoxCover N ↔
      ∃ s : Fin N → Bool,
        {x : Set.Icc (0 : Fin N → ℝ) 1 |
          ∀ c : Fin N, (s c = false → x.val c < 2 / 3) ∧ (s c = true → 1 / 3 < x.val c)} = U :=
  Iff.rfl

/-- `Dynamics.unitCubeBoxCover N` is an open cover of `Set.univ` on `[0, 1]^N`. -/
theorem isOpenCover_unitCubeBoxCover (N : ℕ) : IsOpenCover Set.univ (unitCubeBoxCover N) := by
  refine isOpenCover_iff.mpr ⟨?_, isSetCover_iff.mpr fun x _ ↦ ?_⟩
  · rintro _ ⟨s, rfl⟩
    have heq : {x : Set.Icc (0 : Fin N → ℝ) 1 |
        ∀ c : Fin N, (s c = false → x.val c < 2 / 3) ∧ (s c = true → 1 / 3 < x.val c)} =
        ⋂ c : Fin N, if s c = false then {x | x.val c < 2 / 3} else {x | 1 / 3 < x.val c} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
      · split_ifs with hsc
        · exact (h c).1 hsc
        · exact (h c).2 (Bool.eq_true_of_not_eq_false hsc)
      · have hc := h c
        split_ifs at hc with hsc
        · exact ⟨fun _ ↦ hc, fun h' ↦ absurd (hsc.symm.trans h') (by decide)⟩
        · exact ⟨fun h' ↦ absurd hsc (by simp [h']), fun _ ↦ hc⟩
    dsimp only; rw [heq]
    refine isOpen_iInter_of_finite fun c ↦ ?_
    split_ifs
    · exact isOpen_lt ((continuous_apply c).comp continuous_subtypeVal) continuous_const
    · exact isOpen_lt continuous_const ((continuous_apply c).comp continuous_subtypeVal)
  · let s : Fin N → Bool := fun c ↦ if x.val c < 2 / 3 then false else true
    refine Set.mem_sUnion.mpr ⟨_, ⟨s, rfl⟩, fun c ↦ ?_⟩
    dsimp [s]; split_ifs with hc
    · exact ⟨fun _ ↦ hc, fun h ↦ by simp at h⟩
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ by linarith⟩

/-- Every member of `Dynamics.unitCubeBoxCover N` is opposite-face-disjoint. -/
theorem oppositeFaceDisjoint_mem_unitCubeBoxCover (N : ℕ)
    {U : Set (Set.Icc (0 : Fin N → ℝ) 1)} (hU : U ∈ unitCubeBoxCover N) :
    oppositeFaceDisjoint U := by
  obtain ⟨s, rfl⟩ := mem_unitCubeBoxCover_iff.mp hU
  rintro c ⟨⟨x, hx, hx0⟩, ⟨y, hy, hy1⟩⟩
  cases hsc : s c
  · have := (hy c).1 hsc; linarith
  · have := (hx c).2 hsc; linarith

private lemma exists_cube_avoiding_point {N k : ℕ} (z : Fin k → (Fin N → ℝ)) :
    ∃ p : Fin N → ℝ, (∀ c, 0 < p c ∧ p c < 1) ∧
      ∀ S : Finset (Fin k), S.card ≤ N →
        Fin.snoc (α := fun _ ↦ ℝ) p 1 ∉
          Submodule.span ℝ (Set.range fun i : S ↦ Fin.snoc (α := fun _ ↦ ℝ) (z i.val) 1) := by
  classical
  let lift : (Fin N → ℝ) → (Fin (N + 1) → ℝ) := fun v ↦ Fin.snoc v 1
  let sS : Finset (Finset (Fin k)) := Finset.univ.filter fun S ↦ S.card ≤ N
  let W : Finset (Fin k) → Submodule ℝ (Fin (N + 1) → ℝ) := fun S ↦
    Submodule.span ℝ (Set.range fun i : S ↦ lift (z i.val))
  have hW_proper : ∀ S ∈ sS, W S ≠ ⊤ := fun S hS ↦ by
    have hScard : S.card ≤ N := (Finset.mem_filter.mp hS).2
    have hfin : Module.finrank ℝ (W S) < Module.finrank ℝ (Fin (N + 1) → ℝ) := by
      have hle := finrank_range_le_card (R := ℝ) fun i : S ↦ lift (z i.val)
      simp only [Fintype.card_coe] at hle
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact hle.trans_lt (Nat.lt_succ_of_le hScard)
    intro htop
    exact lt_irrefl _ (htop ▸ finrank_top ℝ (Fin (N + 1) → ℝ) ▸ hfin)
  let aBox : Fin (N + 1) → ℝ := Fin.snoc (fun _ ↦ 1 / 2) 1
  let bBox : Fin (N + 1) → ℝ := Fin.snoc (fun _ ↦ 1) 2
  have hab : ∀ c, aBox c < bBox c := Fin.lastCases (by norm_num [aBox, bBox])
    (fun c ↦ by simp [aBox, bBox]; norm_num)
  obtain ⟨w, hw_box, hw_out⟩ := not_pi_Ioo_subset_biUnion_submodule aBox bBox hab sS W hW_proper
  let t₀ : ℝ := w (Fin.last N)
  have ht₀_bounds : 1 < t₀ ∧ t₀ < 2 := by simpa [aBox, bBox, t₀] using hw_box (Fin.last N) trivial
  have ht₀_pos : 0 < t₀ := by linarith
  let p : Fin N → ℝ := fun c ↦ w c.castSucc / t₀
  refine ⟨p, fun c ↦ ?_, fun S hS hmem ↦ ?_⟩
  · have hc : 1 / 2 < w c.castSucc ∧ w c.castSucc < 1 := by
      simpa [aBox, bBox] using hw_box c.castSucc trivial
    exact ⟨div_pos (by linarith) ht₀_pos, (div_lt_one ht₀_pos).mpr (by linarith)⟩
  · have hlift : lift p = t₀⁻¹ • w := by
      ext j; refine Fin.lastCases ?_ (fun c ↦ ?_) j
      · simp [lift, t₀, inv_mul_cancel₀ ht₀_pos.ne']
      · simp [lift, p, div_eq_inv_mul]
    have hmem' : lift p ∈ W S := hmem
    rw [hlift] at hmem'
    exact hw_out S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
      (by simpa [ht₀_pos.ne'] using (W S).smul_mem t₀ hmem')

private lemma not_oppositeFace_partition_fixedPt_contradiction {N : ℕ} (hN : 0 < N)
    {p : Fin N → ℝ} (hp_bounds : ∀ c, 0 < p c ∧ p c < 1)
    {f : Set.Icc (0 : Fin N → ℝ) 1 → (Fin N → ℝ)} (hf_cont : Continuous f)
    (hf_zero : ∀ x c, x.val c = 0 → f x c = 0)
    (hf_one : ∀ x c, x.val c = 1 → f x c = 1)
    (hf_ne_p : ∀ x, f x ≠ p) : False := by
  let X := Set.Icc (0 : Fin N → ℝ) 1
  have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let lam : (Fin N → ℝ) → ℝ := fun u ↦
    Finset.univ.sup' hN_ne fun c ↦ max ((u c - p c) / (1 - p c)) ((p c - u c) / p c)
  have hlam_cont : Continuous lam := Continuous.finset_sup'_apply hN_ne fun c _ ↦
    (((continuous_apply c).sub continuous_const).div_const _).max
      ((continuous_const.sub (continuous_apply c)).div_const _)
  have hlam_pos : ∀ u : Fin N → ℝ, u ≠ p → 0 < lam u := fun u hu ↦ by
    obtain ⟨c, hc⟩ : ∃ c : Fin N, u c ≠ p c := by
      by_contra hnot; push Not at hnot; exact hu (funext hnot)
    have hpos : 0 < max ((u c - p c) / (1 - p c)) ((p c - u c) / p c) := by
      rcases lt_or_gt_of_ne hc with hlt | hgt
      · exact lt_max_of_lt_right (div_pos (sub_pos.mpr hlt) (hp_bounds c).1)
      · exact lt_max_of_lt_left (div_pos (sub_pos.mpr hgt) (sub_pos.mpr (hp_bounds c).2))
    exact hpos.trans_le (Finset.le_sup' (f := fun c ↦
      max ((u c - p c) / (1 - p c)) ((p c - u c) / p c)) (Finset.mem_univ c))
  let G : X → (Fin N → ℝ) := fun x c ↦ 1 - (p c + (lam (f x))⁻¹ * (f x c - p c))
  have hG_cont : Continuous G := continuous_pi fun c ↦ continuous_const.sub
    (continuous_const.add (((hlam_cont.comp hf_cont).inv₀
      (fun x ↦ (hlam_pos (f x) (hf_ne_p x)).ne')).mul
      (((continuous_apply c).comp hf_cont).sub continuous_const)))
  have hG_mem : ∀ x : X, G x ∈ X := fun x ↦ by
    have hlpos := hlam_pos (f x) (hf_ne_p x)
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · have hle : (f x c - p c) / (1 - p c) ≤ lam (f x) := (le_max_left _ _).trans
        (Finset.le_sup' (f := fun c ↦
          max ((f x c - p c) / (1 - p c)) ((p c - f x c) / p c)) (Finset.mem_univ c))
      have h1 : f x c - p c ≤ lam (f x) * (1 - p c) :=
        (div_le_iff₀ (sub_pos.mpr (hp_bounds c).2)).mp hle
      have h2 : (lam (f x))⁻¹ * (f x c - p c) ≤ 1 - p c := by rw [inv_mul_le_iff₀ hlpos]; exact h1
      dsimp [G]; linarith
    · have hle : (p c - f x c) / p c ≤ lam (f x) := (le_max_right _ _).trans
        (Finset.le_sup' (f := fun c ↦
          max ((f x c - p c) / (1 - p c)) ((p c - f x c) / p c)) (Finset.mem_univ c))
      have h1 : p c - f x c ≤ lam (f x) * p c := (div_le_iff₀ (hp_bounds c).1).mp hle
      have h2 : (lam (f x))⁻¹ * (p c - f x c) ≤ p c := by rw [inv_mul_le_iff₀ hlpos]; exact h1
      dsimp [G]; linarith
  obtain ⟨x, hx⟩ := TauCeti.brouwerFixedPoint_compactConvex isCompact_Icc (convex_Icc _ _)
    ⟨0, le_rfl, zero_le_one⟩ ⟨fun x ↦ ⟨G x, hG_mem x⟩, hG_cont.subtype_mk hG_mem⟩
  have hx_eq : ∀ c : Fin N, G x c = x.val c := fun c ↦ congrFun (congrArg Subtype.val hx) c
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup' hN_ne fun c ↦
    max ((f x c - p c) / (1 - p c)) ((p c - f x c) / p c)
  have hpc₀ := hp_bounds c₀
  have hlpos := hlam_pos (f x) (hf_ne_p x)
  have hx_flip := hx_eq c₀
  dsimp [G] at hx_flip
  change lam (f x) = max ((f x c₀ - p c₀) / (1 - p c₀)) ((p c₀ - f x c₀) / p c₀) at hc₀
  rcases le_total ((f x c₀ - p c₀) / (1 - p c₀)) ((p c₀ - f x c₀) / p c₀) with hmax | hmax
  · rw [max_eq_right hmax] at hc₀
    have hne : p c₀ - f x c₀ ≠ 0 := fun h0 ↦ hlpos.ne' (by rw [hc₀, h0, zero_div])
    have hprod : (lam (f x))⁻¹ * (f x c₀ - p c₀) = - p c₀ := by
      calc (lam (f x))⁻¹ * (f x c₀ - p c₀)
          = (p c₀ / (p c₀ - f x c₀)) * (f x c₀ - p c₀) := by rw [hc₀, inv_div]
        _ = - p c₀ := by field_simp; ring
    have hfx1 : f x c₀ = 1 := hf_one x c₀ (by linarith)
    have hpos : 0 < (lam (f x))⁻¹ * (f x c₀ - p c₀) := mul_pos (inv_pos.mpr hlpos) (by linarith)
    linarith
  · rw [max_eq_left hmax] at hc₀
    have hne : f x c₀ - p c₀ ≠ 0 := fun h0 ↦ hlpos.ne' (by rw [hc₀, h0, zero_div])
    have hprod : (lam (f x))⁻¹ * (f x c₀ - p c₀) = 1 - p c₀ := by
      calc (lam (f x))⁻¹ * (f x c₀ - p c₀)
          = ((1 - p c₀) / (f x c₀ - p c₀)) * (f x c₀ - p c₀) := by rw [hc₀, inv_div]
        _ = 1 - p c₀ := by field_simp
    have hfx0 : f x c₀ = 0 := hf_zero x c₀ (by linarith)
    have hneg : (lam (f x))⁻¹ * (f x c₀ - p c₀) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr hlpos) (by linarith)
    linarith

private lemma setCoverDim_ge_of_oppositeFaceDisjoint_pos {N : ℕ} (hN : 0 < N)
    {α : Set (Set (Set.Icc (0 : Fin N → ℝ) 1))}
    (hα_opp : ∀ U ∈ α, oppositeFaceDisjoint U) :
    (N : ℕ∞) ≤ setCoverDim α := by
  classical
  let X := Set.Icc (0 : Fin N → ℝ) 1
  have : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  refine le_iInf fun D ↦ le_iInf fun hDo ↦ le_iInf fun hDr ↦ ?_
  by_contra! hlt
  have hD_ply : setCoverPly D ≤ N := by
    have hle : setCoverOrder D ≤ ((N - 1 : ℕ) : ℕ∞) := by
      rcases eq_top_or_lt_top (setCoverOrder D) with htop | hfin
      · rw [htop] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin.ne
        rw [← hd] at hlt ⊢; norm_cast at hlt ⊢; omega
    rw [setCoverOrder_le_iff] at hle
    have hN1 : ((N - 1 : ℕ) : ℕ∞) + 1 = (N : ℕ∞) := by norm_cast; omega
    rwa [hN1] at hle
  obtain ⟨b, hbD, hb_fin, hbcov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun A hA ↦ hDo.isOpen hA) (Set.sUnion_eq_biUnion.symm ▸ hDo.isSetCover)
  let 𝒱 : Finset (Set X) := hb_fin.toFinset
  let k := 𝒱.card; let e := 𝒱.equivFin
  let V : Fin k → Set X := fun i ↦ (e.symm i).val
  have hV_open : ∀ i, IsOpen (V i) :=
      fun i ↦ hDo.isOpen (hbD (hb_fin.mem_toFinset.mp (e.symm i).property))
  have hV_cov : (⋃ i, V i) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨A, hAb, hxA⟩ := Set.mem_iUnion₂.mp (hbcov (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨e ⟨A, hb_fin.mem_toFinset.mpr hAb⟩, by simpa [V] using hxA⟩
  have hV_opp : ∀ i, oppositeFaceDisjoint (V i) := fun i ↦ by
    obtain ⟨U, hU, hVU⟩ := hDr (V i) (hbD (hb_fin.mem_toFinset.mp (e.symm i).property))
    exact oppositeFaceDisjoint_of_subset hVU (hα_opp U hU)
  have hV_card : ∀ x : X, {i : Fin k | x ∈ V i}.ncard ≤ N := fun x ↦ by
    have himg : V '' {i : Fin k | x ∈ V i} ⊆ {A ∈ D | x ∈ A} := by
      rintro _ ⟨i, hi, rfl⟩; exact ⟨hbD (hb_fin.mem_toFinset.mp (e.symm i).property), hi⟩
    have hinj : Function.Injective V := fun i₁ i₂ h ↦ e.symm.injective (Subtype.ext h)
    have hle : (({i : Fin k | x ∈ V i}).ncard : ℕ∞) ≤ N := by
      rw [(Set.toFinite _).cast_ncard_eq, ← hinj.encard_image]
      exact (Set.encard_le_encard himg).trans (setCoverPly_le_iff.mp hD_ply x)
    exact_mod_cast hle
  let z : Fin k → (Fin N → ℝ) := fun i c ↦
    if ∃ x ∈ V i, x.val c = 0 then 0 else if ∃ y ∈ V i, y.val c = 1 then 1 else 1 / 2
  have hz_zero : ∀ i c, (∃ x ∈ V i, x.val c = 0) → z i c = 0 := fun i c hx ↦ by
    dsimp only [z]; split_ifs; rfl
  have hz_one : ∀ i c, (∃ y ∈ V i, y.val c = 1) → z i c = 1 := fun i c hy ↦ by
    have h0 : ¬ (∃ x ∈ V i, x.val c = 0) := fun hx ↦ hV_opp i c ⟨hx, hy⟩
    dsimp only [z]; split_ifs; rfl
  let φ : Fin k → X → ℝ := Metric.openCoverPartition V
  have hφ_sum := Metric.sum_openCoverPartition hV_open hV_cov
  have hφ_zero : ∀ i x, x ∉ V i → φ i x = 0 := fun i x ↦
    (Metric.openCoverPartition_eq_zero_iff hV_open hV_cov).mpr
  let f : X → (Fin N → ℝ) := fun x c ↦ ∑ i : Fin k, φ i x * z i c
  have hf_cont : Continuous f := continuous_pi fun c ↦ continuous_finsetSum _ fun i _ ↦
    (Metric.continuous_openCoverPartition hV_open hV_cov i).mul continuous_const
  have hf_zero : ∀ (x : X) (c : Fin N), x.val c = 0 → f x c = 0 := fun x c hxc ↦
    Finset.sum_eq_zero fun i _ ↦ if hxi : x ∈ V i then by rw [hz_zero i c ⟨x, hxi, hxc⟩, mul_zero]
      else by rw [hφ_zero i x hxi, zero_mul]
  have hf_one : ∀ (x : X) (c : Fin N), x.val c = 1 → f x c = 1 := fun x c hxc ↦ by
    calc ∑ i : Fin k, φ i x * z i c = ∑ i : Fin k, φ i x := Finset.sum_congr rfl fun i _ ↦
          if hxi : x ∈ V i then by rw [hz_one i c ⟨x, hxi, hxc⟩, mul_one]
          else by rw [hφ_zero i x hxi, zero_mul]
      _ = 1 := hφ_sum x
  obtain ⟨p, hp_bounds, hp_out⟩ := exists_cube_avoiding_point z
  have hf_ne_p : ∀ x : X, f x ≠ p := fun x heq ↦ by
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ x ∈ V i
    have hS_card : S.card ≤ N := by
      have h1 : S.card = {i : Fin k | x ∈ V i}.ncard := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext i; simp [S]
      exact h1 ▸ hV_card x
    have hlift_f : Fin.snoc (α := fun _ ↦ ℝ) (f x) 1 ∈
        Submodule.span ℝ (Set.range fun i : S ↦ Fin.snoc (α := fun _ ↦ ℝ) (z i.val) 1) := by
      have heq_sum : Fin.snoc (α := fun _ ↦ ℝ) (f x) 1 =
          ∑ i : S, φ i.val x • Fin.snoc (α := fun _ ↦ ℝ) (z i.val) 1 := by
        ext j; refine Fin.lastCases ?_ (fun c ↦ ?_) j
        · simp only [Fin.snoc_last, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one]
          rw [Finset.sum_coe_sort S (fun i ↦ φ i x),
            Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦
              hφ_zero i x fun hxi ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)),
            hφ_sum x]
        · simp only [Fin.snoc_castSucc, f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_coe_sort S (fun i ↦ φ i x * z i c),
            Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by
              rw [hφ_zero i x fun hxi ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩),
                zero_mul])]
      rw [heq_sum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact hp_out S hS_card (heq ▸ hlift_f)
  exact not_oppositeFace_partition_fixedPt_contradiction hN hp_bounds hf_cont hf_zero hf_one hf_ne_p

/-- **Lindenstrauss–Weiss opposite-face cover theorem (`[LiW00, Lemma 3.2]`)**: every open cover
`α` of the $N$-cube `[0, 1]^N` whose members are all opposite-face-disjoint has
`setCoverDim α = N`. -/
theorem setCoverDim_eq_of_oppositeFaceDisjoint {N : ℕ}
    {α : Set (Set (Set.Icc (0 : Fin N → ℝ) 1))}
    (hα_cov : IsOpenCover Set.univ α)
    (hα_opp : ∀ U ∈ α, oppositeFaceDisjoint U) :
    setCoverDim α = N := by
  have : CompactSpace (Set.Icc (0 : Fin N → ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine le_antisymm
    (setCoverDim_le_of_hasCoveringDimLE (hasCoveringDimLE_unitCube_pi N) hα_cov) ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact setCoverDim_ge_of_oppositeFaceDisjoint_pos hN hα_opp

/-- Exact cover dimension of the canonical mesh-$2/3$ open box cover of `[0, 1]^N`:
`setCoverDim (unitCubeBoxCover N) = N`. -/
theorem setCoverDim_unitCubeBoxCover (N : ℕ) :
    setCoverDim (unitCubeBoxCover N) = N :=
  setCoverDim_eq_of_oppositeFaceDisjoint (isOpenCover_unitCubeBoxCover N)
    (fun _ hU ↦ oppositeFaceDisjoint_mem_unitCubeBoxCover N hU)

end OppositeFaceCubeCover

section FinThreeWedgeSharpness

private lemma isOpen_finThreeWedge_twoCover_mem {A : Set FinThreeWedge}
    (hA : A ∈ ({{(0 : FinThreeWedge), 2}, {1, 2}} : Set (Set FinThreeWedge))) : IsOpen A := by
  rw [FinThreeWedge.isOpen_iff]
  rcases hA with rfl | rfl <;> decide

/-- The two-set cover `{{0, 2}, {1, 2}}` is an open cover of `FinThreeWedge`. -/
theorem isOpenCover_finThreeWedge_twoCover :
    IsOpenCover Set.univ ({{(0 : FinThreeWedge), 2}, {1, 2}} : Set (Set FinThreeWedge)) := by
  refine isOpenCover_iff.mpr ⟨fun _ hA ↦ isOpen_finThreeWedge_twoCover_mem hA,
    isSetCover_iff.mpr fun x _ ↦ ?_⟩
  fin_cases x
  · exact Set.mem_sUnion.mpr ⟨{0, 2}, Or.inl rfl, Or.inl rfl⟩
  · exact Set.mem_sUnion.mpr ⟨{1, 2}, Or.inr rfl, Or.inl rfl⟩
  · exact Set.mem_sUnion.mpr ⟨{0, 2}, Or.inl rfl, Or.inr rfl⟩

/-- The two-set cover `{{0, 2}, {1, 2}}` on `FinThreeWedge` has `setCoverDim` at most `1`. -/
theorem setCoverDim_finThreeWedge_twoCover_le :
    setCoverDim ({{(0 : FinThreeWedge), 2}, {1, 2}} : Set (Set FinThreeWedge)) ≤ 1 := by
  refine (setCoverDim_le_setCoverOrder isOpenCover_finThreeWedge_twoCover).trans ?_
  rw [setCoverOrder_le_iff, setCoverPly_le_iff]
  intro x
  have hsub : ({A ∈ ({{(0 : FinThreeWedge), 2}, {1, 2}} : Set (Set FinThreeWedge)) | x ∈ A} :
      Set (Set FinThreeWedge)) ⊆ {{0, 2}, {1, 2}} := fun _ h ↦ h.1
  exact (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans
    (by rw [Set.encard_singleton]))

/-- Sharpness witness on the compact non-$T_1$ space `FinThreeWedge × FinThreeWedge`: the pullback
open covers `α` and `β` both have `setCoverDim ≤ 1`, yet `setCoverDim (coverJoin α β) = 3 > 1 + 1`.
-/
theorem finThreeWedge_prod_coverJoin_sharpness :
    let α := coverPreimage Prod.fst
      ({{(0 : FinThreeWedge), 2}, {1, 2}} : Set (Set FinThreeWedge))
    let β := coverPreimage Prod.snd
      ({{(0 : FinThreeWedge), 2}, {1, 2}} : Set (Set FinThreeWedge))
    IsOpenCover Set.univ α ∧ IsOpenCover Set.univ β ∧
      setCoverDim α ≤ 1 ∧ setCoverDim β ≤ 1 ∧
      setCoverDim (coverJoin α β) = 3 ∧
      setCoverDim α + setCoverDim β < setCoverDim (coverJoin α β) := by
  intro α β
  have hα_cov : IsOpenCover Set.univ α :=
    isOpenCover_coverPreimage_univ continuous_fst isOpenCover_finThreeWedge_twoCover
  have hβ_cov : IsOpenCover Set.univ β :=
    isOpenCover_coverPreimage_univ continuous_snd isOpenCover_finThreeWedge_twoCover
  have hα_le : setCoverDim α ≤ 1 :=
    (setCoverDim_coverPreimage_le continuous_fst _).trans setCoverDim_finThreeWedge_twoCover_le
  have hβ_le : setCoverDim β ≤ 1 :=
    (setCoverDim_coverPreimage_le continuous_snd _).trans setCoverDim_finThreeWedge_twoCover_le
  let Q₀₀ : Set (FinThreeWedge × FinThreeWedge) := {0, 2} ×ˢ {0, 2}
  let Q₀₁ : Set (FinThreeWedge × FinThreeWedge) := {0, 2} ×ˢ {1, 2}
  let Q₁₀ : Set (FinThreeWedge × FinThreeWedge) := {1, 2} ×ˢ {0, 2}
  let Q₁₁ : Set (FinThreeWedge × FinThreeWedge) := {1, 2} ×ˢ {1, 2}
  have hjoin_eq : coverJoin α β = {Q₀₀, Q₀₁, Q₁₀, Q₁₁} := by
    ext W
    simp only [coverJoin, α, β, coverPreimage, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨A, rfl | rfl, rfl⟩, _, ⟨B, rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Prod.fst ⁻¹' {0, 2}, ⟨{0, 2}, Or.inl rfl, rfl⟩,
          Prod.snd ⁻¹' {0, 2}, ⟨{0, 2}, Or.inl rfl, rfl⟩, rfl⟩
      · exact ⟨Prod.fst ⁻¹' {0, 2}, ⟨{0, 2}, Or.inl rfl, rfl⟩,
          Prod.snd ⁻¹' {1, 2}, ⟨{1, 2}, Or.inr rfl, rfl⟩, rfl⟩
      · exact ⟨Prod.fst ⁻¹' {1, 2}, ⟨{1, 2}, Or.inr rfl, rfl⟩,
          Prod.snd ⁻¹' {0, 2}, ⟨{0, 2}, Or.inl rfl, rfl⟩, rfl⟩
      · exact ⟨Prod.fst ⁻¹' {1, 2}, ⟨{1, 2}, Or.inr rfl, rfl⟩,
          Prod.snd ⁻¹' {1, 2}, ⟨{1, 2}, Or.inr rfl, rfl⟩, rfl⟩
  have hjoin_le : setCoverDim (coverJoin α β) ≤ 3 := by
    have hjoin_cov : IsOpenCover Set.univ (coverJoin α β) := isOpenCover_iff.mpr
      ⟨(by rintro _ ⟨A, hA, B, hB, rfl⟩; exact (hα_cov.isOpen hA).inter (hβ_cov.isOpen hB)),
       hα_cov.isSetCover.coverJoin hβ_cov.isSetCover⟩
    refine (setCoverDim_le_setCoverOrder hjoin_cov).trans ?_
    rw [setCoverOrder_le_iff, setCoverPly_le_iff]
    intro x
    have hsub : {W ∈ coverJoin α β | x ∈ W} ⊆ ({Q₀₀, Q₀₁, Q₁₀, Q₁₁} :
        Set (Set (FinThreeWedge × FinThreeWedge))) := hjoin_eq ▸ fun _ h ↦ h.1
    refine (Set.encard_le_encard hsub).trans ?_
    have h1 : ({Q₁₁} : Set (Set (FinThreeWedge × FinThreeWedge))).encard ≤ 1 := by
      rw [Set.encard_singleton]
    have h2 : ({Q₁₀, Q₁₁} : Set (Set (FinThreeWedge × FinThreeWedge))).encard ≤ 2 :=
      (Set.encard_insert_le _ _).trans (add_le_add h1 le_rfl)
    have h3 : ({Q₀₁, Q₁₀, Q₁₁} : Set (Set (FinThreeWedge × FinThreeWedge))).encard ≤ 3 :=
      (Set.encard_insert_le _ _).trans (add_le_add h2 le_rfl)
    have h4 : ({Q₀₀, Q₀₁, Q₁₀, Q₁₁} : Set (Set (FinThreeWedge × FinThreeWedge))).encard ≤ 4 :=
      (Set.encard_insert_le _ _).trans (add_le_add h3 le_rfl)
    exact h4.trans (by norm_num)
  have hjoin_ge : 3 ≤ setCoverDim (coverJoin α β) := by
    refine le_iInf fun D ↦ le_iInf fun hDo ↦ le_iInf fun hDr ↦ ?_
    have hex_W : ∀ a b : Bool, ∃ W ∈ D,
        (cond a (1 : FinThreeWedge) 0, cond b (1 : FinThreeWedge) 0) ∈ W := fun a b ↦
      Set.mem_sUnion.mp (hDo.isSetCover (Set.mem_univ _))
    choose W hWD hWp using hex_W
    have hW_mem_two : ∀ a b : Bool, ((2 : FinThreeWedge), (2 : FinThreeWedge)) ∈ W a b :=
      fun a b ↦ by
        obtain ⟨U, V, hUo, hVo, hpa, hpb, hUV⟩ := isOpen_prod_iff.mp (hDo.isOpen (hWD a b))
          _ _ (hWp a b)
        have hU2 : (2 : FinThreeWedge) ∈ U := by
          cases a
          · exact (FinThreeWedge.isOpen_iff.mp hUo).1 hpa
          · exact (FinThreeWedge.isOpen_iff.mp hUo).2 hpa
        have hV2 : (2 : FinThreeWedge) ∈ V := by
          cases b
          · exact (FinThreeWedge.isOpen_iff.mp hVo).1 hpb
          · exact (FinThreeWedge.isOpen_iff.mp hVo).2 hpb
        exact hUV ⟨hU2, hV2⟩
    have hW_sub : ∀ a b : Bool, W a b ⊆
        (cond a ({1, 2} : Set FinThreeWedge) {0, 2}) ×ˢ
        (cond b ({1, 2} : Set FinThreeWedge) {0, 2}) := fun a b ↦ by
      obtain ⟨Q, hQ, hWQ⟩ := hDr (W a b) (hWD a b)
      rw [hjoin_eq] at hQ
      have hpQ := hWQ (hWp a b)
      simp only [Q₀₀, Q₀₁, Q₁₀, Q₁₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
      cases a <;> cases b <;> rcases hQ with rfl | rfl | rfl | rfl <;>
        first
        | exact hWQ
        | (exfalso; rcases hpQ with ⟨h1 | h1, h2 | h2⟩ <;>
            first | exact absurd h1 (by decide) | exact absurd h2 (by decide))
    have hW_inj : Function.Injective (fun p : Bool × Bool ↦ W p.1 p.2) :=
      fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦ by
        dsimp only at heq
        have hp := hW_sub a₁ b₁ (heq ▸ hWp a₂ b₂)
        cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
          first
          | rfl
          | (exfalso; rcases hp with ⟨h1 | h1, h2 | h2⟩ <;>
              first | exact absurd h1 (by decide) | exact absurd h2 (by decide))
    have himg_sub : Set.range (fun p : Bool × Bool ↦ W p.1 p.2) ⊆
        {E ∈ D | ((2 : FinThreeWedge), (2 : FinThreeWedge)) ∈ E} := by
      rintro _ ⟨⟨a, b⟩, rfl⟩; exact ⟨hWD a b, hW_mem_two a b⟩
    have h4_le : 4 ≤ ({E ∈ D | ((2 : FinThreeWedge), (2 : FinThreeWedge)) ∈ E}).encard := by
      calc (4 : ℕ∞) = (Set.univ : Set (Bool × Bool)).encard := by simp
        _ = (Set.range (fun p : Bool × Bool ↦ W p.1 p.2)).encard := by
          rw [← Set.image_univ, hW_inj.encard_image]
        _ ≤ ({E ∈ D | ((2 : FinThreeWedge), (2 : FinThreeWedge)) ∈ E}).encard :=
          Set.encard_le_encard himg_sub
    have hply : 4 ≤ setCoverPly D := h4_le.trans (setCoverPly_le_iff.mp le_rfl _)
    rw [show (3 : ℕ∞) = 4 - 1 by rfl, setCoverOrder_def]
    exact tsub_le_tsub_right hply 1
  have hjoin_eq3 : setCoverDim (coverJoin α β) = 3 := le_antisymm hjoin_le hjoin_ge
  refine ⟨hα_cov, hβ_cov, hα_le, hβ_le, hjoin_eq3, ?_⟩
  rw [hjoin_eq3]
  have hsum : setCoverDim α + setCoverDim β ≤ 2 :=
    (add_le_add hα_le hβ_le).trans (by norm_num)
  exact hsum.trans_lt (by norm_num)

/-- The compact product space `FinThreeWedge × FinThreeWedge` is not $T_1$. -/
theorem not_t1Space_finThreeWedge_prod : ¬ T1Space (FinThreeWedge × FinThreeWedge) := fun _ ↦ by
  have hopen : IsOpen ({((2 : FinThreeWedge), (2 : FinThreeWedge))}ᶜ :
      Set (FinThreeWedge × FinThreeWedge)) := isClosed_singleton.isOpen_compl
  obtain ⟨U, V, hUo, hVo, hU0, hV0, hUV⟩ := isOpen_prod_iff.mp hopen (0 : FinThreeWedge) 0
    (by decide)
  have hU2 : (2 : FinThreeWedge) ∈ U := (FinThreeWedge.isOpen_iff.mp hUo).1 hU0
  have hV2 : (2 : FinThreeWedge) ∈ V := (FinThreeWedge.isOpen_iff.mp hVo).1 hV0
  exact hUV ⟨hU2, hV2⟩ rfl

end FinThreeWedgeSharpness

end Dynamics

