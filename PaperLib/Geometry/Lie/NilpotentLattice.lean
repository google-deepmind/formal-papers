module

public import PaperLib.Geometry.Lie.NilpotentLatticeSpan
public import PaperLib.Geometry.Lie.Nilmanifold
public import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent

import Mathlib.Algebra.Lie.Quotient

/-!
# Uniform Lattices in Nilpotent Lie Groups, Lower Central Isolators, and Adapted Mal'cev Bases

This module proves the span criterion for cocompactness in connected, simply connected nilpotent
smooth real Lie groups modeled on `EuclideanSpace ℝ (Fin d)` (`d ≥ 0`), transfers cocompactness
to lower central subgroups `γ_i(H) ≤ γ_i(G)`, and deduces Dekimpe's lower central isolator
identity `√[N]{γ_i(N)} = N ∩ γ_i(G)` (1-to-1).

## Main results

- `PaperLib.LieGroup.span_log_eq_top_of_isCocompact`: cocompactness of `H ≤ G` implies
  `span ℝ (log '' H) = ⊤`.
- `PaperLib.LieGroup.isCocompact_of_span_log_eq_top`: `span ℝ (log '' H) = ⊤` implies
  cocompactness of `H ≤ G`.
- `PaperLib.LieGroup.isCocompact_lowerCentralFiltration_of_isCocompact`: whenever `H ≤ G` is
  cocompact, `γ_i(H)` is cocompact in `γ_i(G)` for every `i ≥ 0`.
- `PaperLib.LieGroup.isolator_lowerCentralFiltration_eq_inf_of_isUniformLattice`:
  `√[N]{γ_i(N)} = N ∩ γ_i(G)` for every uniform lattice `N ≤ G` and every `i ≥ 0`.

## References

- L. J. Corwin and F. P. Greenleaf, *Representations of Nilpotent Lie Groups and Their
  Applications*, Cambridge University Press, 1990, Theorem 5.1.8.
- K. Dekimpe, *Almost-Bieberbach Groups: Affine and Polynomial Structures*, Lecture Notes in
  Mathematics **1639**, Springer, 1996, Lemma 1.2.6.
* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise commutatorElement

namespace PaperLib

namespace LieGroup

section NilpotentLattice

private lemma log_one_eq_zero {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G))) :
    log 1 = 0 := by
  calc log 1 = log (lieExp (I := 𝓡 d) (0 : LeftInvariantDerivation (𝓡 d) G)) := by
        rw [lieExp_zero]
    _ = 0 := hleft 0

private lemma log_mul_eq_bch {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    (g₁ g₂ : G) :
    log (g₁ * g₂) = _root_.LieAlgebra.bch (log g₁) (log g₂) := by
  let _ : LieModule.IsNilpotent (LeftInvariantDerivation (𝓡 d) G)
      (LeftInvariantDerivation (𝓡 d) G) := isLieNilpotent_of_isNilpotent (𝓡 d)
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  apply hleft.injective
  rw [hright,
    ← (LieAlgebra.bchConverges_of_isNilpotent (log g₁) (log g₂)).lieExp_mul_lieExp_eq_bch,
    hright, hright]

private lemma isDiscrete_of_discreteTopology {X : Type*} [TopologicalSpace X] {s : Set X}
    [DiscreteTopology s] : IsDiscrete s :=
  isDiscrete_iff_discreteTopology.mpr inferInstance

private lemma bchBracketCoeff_mem_comm_lieIdeal {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (I : LieIdeal ℝ L) {H : ℕ → L} (k r : ℕ) (hk : 1 ≤ k)
    (hH : ∀ j, 1 ≤ j → j ≤ r → H j ∈ I) :
    _root_.LieAlgebra.bchBracketCoeff H k r ∈ ⁅(⊤ : LieIdeal ℝ L), I⁆ := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rw [_root_.LieAlgebra.bchBracketCoeff_succ]
    refine sum_mem fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [_root_.LieAlgebra.bchBracketCoeff_zero]
      exact LieSubmodule.lie_mem_lie trivial (I.smul_mem _ (hH (r - j + 1) (by omega) (by omega)))
    · exact (⁅(⊤ : LieIdeal ℝ L), I⁆).lie_mem
        (ih (r - j) hk_pos fun m hm1 hm2 ↦ hH m hm1 (by omega))

private lemma bchTerm_mem_comm_lieIdeal {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (I : LieIdeal ℝ L) {u v : L} (hu : u ∈ I) (hv : v ∈ I) :
    ∀ n : ℕ, 2 ≤ n → _root_.LieAlgebra.bchTerm n u v ∈ ⁅(⊤ : LieIdeal ℝ L), I⁆ := by
  have hle_I : ⁅(⊤ : LieIdeal ℝ L), I⁆ ≤ I := by
    rw [← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span']
    exact Submodule.span_le.mpr fun _ ⟨_, _, _, hy, heq⟩ ↦ heq ▸ I.lie_mem hy
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | m
    · omega
    · omega
    · rw [_root_.LieAlgebra.bchTerm_succ_succ]
      refine ⁅(⊤ : LieIdeal ℝ L), I⁆.smul_mem _ (sub_mem (⁅(⊤ : LieIdeal ℝ L), I⁆.smul_mem _ ?_)
        (sum_mem fun j hj ↦ ⁅(⊤ : LieIdeal ℝ L), I⁆.smul_mem _ ?_))
      · have had_mem : ∀ k : ℕ, 1 ≤ k →
            ((_root_.LieAlgebra.ad ℝ L v) ^ k) u ∈ ⁅(⊤ : LieIdeal ℝ L), I⁆ := fun k hk ↦ by
          induction k with
          | zero => omega
          | succ k ihk =>
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · simpa [_root_.LieAlgebra.ad_apply] using LieSubmodule.lie_mem_lie trivial hu
            · rw [pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
              exact ⁅(⊤ : LieIdeal ℝ L), I⁆.lie_mem (ihk hk_pos)
        exact had_mem (m + 1) (by omega)
      · exact bchBracketCoeff_mem_comm_lieIdeal I j (m + 1) (Finset.mem_Icc.mp hj).1
          fun k hk1 hk2 ↦ by
            rcases eq_or_lt_of_le hk1 with rfl | hk2'
            · simpa [_root_.LieAlgebra.bchTerm_one] using add_mem hu hv
            · exact hle_I (ih k (by omega) hk2')

/-- **Span Criterion for Cocompactness (Forward Direction)**: if `H ≤ G` is cocompact, then
`Submodule.span ℝ (log '' (H : Set G)) = ⊤`. -/
theorem span_log_eq_top_of_isCocompact {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hlog_sm : ContMDiff (𝓡 d) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) ∞ log)
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    (H : Subgroup G) [hH : H.IsCocompact] :
    Submodule.span ℝ (log '' (H : Set G)) = ⊤ := by
  let _ : CompactSpace (G ⧸ H) := hH.compactSpace_quotient
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : LieModule.IsNilpotent 𝔤 𝔤 := isLieNilpotent_of_isNilpotent (𝓡 d)
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ 𝔤 𝔤).mp inferInstance
  have hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1)).toSubmodule = ⊥ := by
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs]; rfl
  let 𝔥 : LieSubalgebra ℝ 𝔤 :=
    { toSubmodule := Submodule.span ℝ (log '' (H : Set G))
      lie_mem' := fun hu hv ↦ lieSubalgebra_span_log hleft hright H _ hu _ hv }
  by_contra hne
  let L₂ := (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 2).toSubmodule
  have hne2 : 𝔥.toSubmodule ⊔ L₂ ≠ ⊤ := by
    intro htop2
    have hind : ∀ k : ℕ, 1 ≤ k →
        𝔥.toSubmodule ⊔ (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 k).toSubmodule = ⊤ := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · exact eq_top_iff.mpr (le_sup_of_le_right
            (by rw [_root_.LieAlgebra.lowerCentralFiltration_one]; rfl))
        · have hk2 : 𝔥.toSubmodule ⊔
              (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 k).toSubmodule = ⊤ := ih hk_pos
          have hL2_le : L₂ ≤ 𝔥.toSubmodule ⊔
              (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (k + 1)).toSubmodule := by
            dsimp only [L₂]
            rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos le_rfl,
              LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
            rintro _ ⟨a, -, b, -, rfl⟩
            have ha : a ∈ 𝔥.toSubmodule ⊔
                (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 k).toSubmodule :=
              hk2 ▸ Submodule.mem_top
            have hb : b ∈ 𝔥.toSubmodule ⊔
                (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 k).toSubmodule :=
              hk2 ▸ Submodule.mem_top
            rcases Submodule.mem_sup.mp ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
            rcases Submodule.mem_sup.mp hb with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
            rw [add_lie, lie_add, lie_add]
            refine Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.mem_sup_left (𝔥.lie_mem ha₁ hb₁))
              (Submodule.mem_sup_right ?_))
              (Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_right ?_))
            · rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hk_pos]
              exact LieSubmodule.lie_mem_lie trivial hb₂
            · rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hk_pos, ← lie_skew]
              exact Submodule.neg_mem _ (LieSubmodule.lie_mem_lie trivial ha₂)
            · rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hk_pos]
              exact LieSubmodule.lie_mem_lie trivial hb₂
          exact eq_top_iff.mpr (htop2 ▸ sup_le le_sup_left hL2_le)
    have hbot' := hind (s + 1) (by omega)
    rw [hbot, sup_bot_eq] at hbot'
    exact hne hbot'
  let W := 𝔥.toSubmodule ⊔ L₂
  have hlt : W < ⊤ := lt_top_iff_ne_top.mpr hne2
  have _ : Nontrivial (𝔤 ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hlt.ne
  have hq_pos : 0 < Module.finrank ℝ (𝔤 ⧸ W) := Module.finrank_pos
  let bQ := Module.finBasis ℝ (𝔤 ⧸ W)
  let φ : 𝔤 →ₗ[ℝ] ℝ := (bQ.coord ⟨0, hq_pos⟩).comp W.mkQ
  have hφ_surj : Function.Surjective φ := fun c ↦ by
    obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective W (bQ ⟨0, hq_pos⟩)
    refine ⟨c • x₀, ?_⟩
    simp only [φ, LinearMap.comp_apply, map_smul, Module.Basis.coord_apply]
    change c * bQ.repr (Submodule.Quotient.mk x₀) ⟨0, hq_pos⟩ = c
    rw [hx₀, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  have hφ_L2 : ∀ x ∈ L₂, φ x = 0 := fun x hx ↦ by
    have hxW : x ∈ W := Submodule.mem_sup_right hx
    simp [φ, (Submodule.Quotient.mk_eq_zero W).mpr hxW]
  have hφ_bch : ∀ u v : 𝔤, φ (_root_.LieAlgebra.bch u v) = φ u + φ v := fun u v ↦ by
    rw [LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot hbot, map_sum]
    rcases le_or_gt (s + 1) 2 with hs2 | hs2
    · have h02 : ∑ n ∈ Finset.range (s + 1), φ (_root_.LieAlgebra.bchTerm n u v) =
          ∑ n ∈ Finset.range 2, φ (_root_.LieAlgebra.bchTerm n u v) := by
        refine Finset.sum_subset (Finset.range_mono hs2) fun n _ hns ↦ ?_
        rw [Finset.mem_range, not_lt] at hns
        rw [LieAlgebra.bchTerm_eq_zero_of_lowerCentral_eq_bot hbot u v hns, map_zero]
      rw [h02, Finset.sum_range_succ, Finset.sum_range_one, _root_.LieAlgebra.bchTerm_zero,
        _root_.LieAlgebra.bchTerm_one, map_zero, zero_add, map_add]
    · rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ s + 1)]
      have htail0 : ∑ n ∈ Finset.Ico 2 (s + 1), φ (_root_.LieAlgebra.bchTerm n u v) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ hφ_L2 _ ?_
        have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
        exact bchTerm_mem_comm_lieIdeal ⊤ trivial trivial n hn2
      rw [htail0, add_zero, Finset.sum_range_succ, Finset.sum_range_one,
        _root_.LieAlgebra.bchTerm_zero, _root_.LieAlgebra.bchTerm_one, map_zero, zero_add, map_add]
  let Λ : G →* Multiplicative ℝ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (φ (log g))
      map_one' := by simp [log_one_eq_zero hleft]
      map_mul' := fun g₁ g₂ ↦ by
        simp [log_mul_eq_bch hleft hright, hφ_bch, ofAdd_add] }
  have hΛ_cont : Continuous Λ :=
    continuous_ofAdd.comp ((φ.continuous_of_finiteDimensional).comp hlog_sm.continuous)
  have hΛ_ker : ∀ h ∈ H, Λ h = 1 := fun h hh ↦ by
    have hh_W : log h ∈ W := Submodule.mem_sup_left (Submodule.subset_span ⟨h, hh, rfl⟩)
    simp [Λ, (Submodule.Quotient.mk_eq_zero W).mpr hh_W, φ]
  have hΛ_surj : Function.Surjective Λ := fun r ↦ by
    obtain ⟨v, hv⟩ := hφ_surj (Multiplicative.toAdd r)
    exact ⟨lieExp (I := 𝓡 d) v, by simp [Λ, hleft v, hv]⟩
  let qΛ : G ⧸ H → Multiplicative ℝ := Quotient.lift Λ fun a b hab ↦ by
    change (QuotientGroup.leftRel H) a b at hab
    rw [QuotientGroup.leftRel_apply] at hab
    have hmul : b = a * (a⁻¹ * b) := by group
    rw [hmul, map_mul, hΛ_ker _ hab, mul_one]
  have hqΛ_cont : Continuous qΛ :=
    (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr hΛ_cont
  have hqΛ_surj : Function.Surjective qΛ := fun r ↦
    let ⟨g, hg⟩ := hΛ_surj r
    ⟨QuotientGroup.mk g, hg⟩
  have hc_univ : IsCompact (Set.univ : Set (Multiplicative ℝ)) := by
    rw [← Set.range_eq_univ.mpr hqΛ_surj, ← Set.image_univ]
    exact isCompact_univ.image hqΛ_cont
  have hc_R : CompactSpace ℝ := by
    let eR : Multiplicative ℝ ≃ₜ ℝ :=
      ⟨⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        continuous_id, continuous_id⟩
    have _ : CompactSpace (Multiplicative ℝ) := isCompact_univ_iff.mp hc_univ
    exact eR.surjective.compactSpace eR.continuous
  exact (not_compactSpace_iff.mpr inferInstance) hc_R

private lemma isCocompact_of_lowerCentral_two_eq_bot {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [Group.IsNilpotent G]
    (hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ
      (LeftInvariantDerivation (𝓡 d) G) 2).toSubmodule = ⊥)
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    (H : Subgroup G) (hspan : Submodule.span ℝ (log '' (H : Set G)) = ⊤) :
    H.IsCocompact := by
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : LieModule.IsNilpotent 𝔤 𝔤 := isLieNilpotent_of_isNilpotent (𝓡 d)
  have hcomm_lie : ∀ u v : 𝔤, ⁅u, v⁆ = 0 := fun u v ↦ by
    have hmem : ⁅u, v⁆ ∈ (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 2).toSubmodule := by
      rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos le_rfl]
      exact LieSubmodule.lie_mem_lie trivial trivial
    exact (Submodule.mem_bot ℝ).mp (hbot ▸ hmem)
  let Λ : _root_.AddSubgroup 𝔤 :=
    { carrier := log '' (H : Set G)
      zero_mem' := ⟨1, H.one_mem, log_one_eq_zero hleft⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        refine ⟨a * b, H.mul_mem ha hb, ?_⟩
        rw [log_mul_eq_bch hleft hright, _root_.LieAlgebra.bch_of_lie_eq_zero (hcomm_lie _ _)]
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨a⁻¹, H.inv_mem ha, ?_⟩
        apply hleft.injective
        rw [hright, lieExp_neg, hright] }
  have hΛ_coc : _root_.AddSubgroup.IsCocompact Λ := by
    refine AddSubgroup.isCocompact_of_span_eq_top ?_
    change Submodule.span ℝ (log '' (H : Set G)) = ⊤
    exact hspan
  let _ : CompactSpace (𝔤 ⧸ Λ) := hΛ_coc.compactSpace_quotient
  let qMap : 𝔤 ⧸ Λ → G ⧸ H := Quotient.lift (QuotientGroup.mk ∘ lieExp (I := 𝓡 d))
    fun u v huv ↦ by
      change (QuotientAddGroup.leftRel Λ) u v at huv
      rw [QuotientAddGroup.leftRel_apply] at huv
      obtain ⟨h, hh, hlog_h⟩ := huv
      have hv : v = u + log h :=
        eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using hlog_h.symm)
      have hexp : lieExp (I := 𝓡 d) v = lieExp (I := 𝓡 d) u * h := by
        rw [hv, ← _root_.LieAlgebra.bch_of_lie_eq_zero (hcomm_lie u (log h)),
          ← (LieAlgebra.bchConverges_of_isNilpotent u (log h)).lieExp_mul_lieExp_eq_bch, hright]
      change QuotientGroup.mk (lieExp (I := 𝓡 d) u) = QuotientGroup.mk (lieExp (I := 𝓡 d) v)
      rw [QuotientGroup.eq, hexp]
      simpa using hh
  have hq_cont : Continuous qMap :=
    (QuotientAddGroup.isQuotientMap_mk Λ).continuous_iff.mpr
      ((QuotientGroup.continuous_mk).comp (contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous)
  have hq_surj : Function.Surjective qMap := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨QuotientAddGroup.mk (log g), ?_⟩
    change QuotientGroup.mk (lieExp (I := 𝓡 d) (log g)) = QuotientGroup.mk g
    rw [hright]
  refine ⟨isCompact_univ_iff.mp ?_⟩
  rw [← Set.range_eq_univ.mpr hq_surj, ← Set.image_univ]
  exact isCompact_univ.image hq_cont

private lemma bch_lieHom {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [TopologicalSpace L₁] [LieModule.IsNilpotent L₁ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [TopologicalSpace L₂]
    [LieModule.IsNilpotent L₂ L₂] (f : L₁ →ₗ⁅ℝ⁆ L₂) (u v : L₁) :
    f (_root_.LieAlgebra.bch u v) = _root_.LieAlgebra.bch (f u) (f v) := by
  obtain ⟨s₁, hs₁⟩ := (LieModule.isNilpotent_iff ℝ L₁ L₁).mp inferInstance
  obtain ⟨s₂, hs₂⟩ := (LieModule.isNilpotent_iff ℝ L₂ L₂).mp inferInstance
  let s := max s₁ s₂
  have hbot₁ : (_root_.LieAlgebra.lowerCentralFiltration ℝ L₁ (s + 1)).toSubmodule = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hx' := LieAlgebra.antitone_lowerCentralFiltration ℝ L₁ (by omega : s₁ + 1 ≤ s + 1) hx
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs₁] at hx'
    exact (Submodule.mem_bot ℝ).mp hx'
  have hbot₂ : (_root_.LieAlgebra.lowerCentralFiltration ℝ L₂ (s + 1)).toSubmodule = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hx' := LieAlgebra.antitone_lowerCentralFiltration ℝ L₂ (by omega : s₂ + 1 ≤ s + 1) hx
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs₂] at hx'
    exact (Submodule.mem_bot ℝ).mp hx'
  rw [LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot hbot₁,
    LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot hbot₂, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ f.map_bchTerm n u v

private lemma lieSubalgebra_isNilpotent {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieModule.IsNilpotent L L] (S : LieSubalgebra ℝ L) : LieModule.IsNilpotent S S := by
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ L L).mp inferInstance
  refine (LieModule.isNilpotent_iff ℝ S S).mpr ⟨s, ?_⟩
  have hle : ∀ k : ℕ, Submodule.map S.subtype (LieModule.lowerCentralSeries ℝ S S k).toSubmodule ≤
      (LieModule.lowerCentralSeries ℝ L L k).toSubmodule := fun k ↦ by
    induction k with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero, LieModule.lowerCentralSeries_zero]
      exact Submodule.map_le_iff_le_comap.mpr le_top
    | succ k ih =>
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, -, b, hb, rfl⟩, rfl⟩
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
      exact Submodule.subset_span ⟨S.subtype a, trivial, S.subtype b, ih ⟨b, hb, rfl⟩, rfl⟩
  rw [eq_bot_iff]
  rintro ⟨x, hx⟩ hxmem
  have hxL : x ∈ (LieModule.lowerCentralSeries ℝ L L s).toSubmodule := hle s ⟨⟨x, hx⟩, hxmem, rfl⟩
  rw [hs] at hxL
  exact Subtype.ext ((Submodule.mem_bot ℝ).mp hxL)

private lemma group_isNilpotent_of_surjective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Group.IsNilpotent G₁] (f : G₁ →* G₂) (hf : Function.Surjective f) :
    Group.IsNilpotent G₂ := by
  obtain ⟨s, hs⟩ :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G₁)
  refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨s, ?_⟩
  rw [← MonoidHom.range_eq_top.mpr hf, MonoidHom.range_eq_map, ← Subgroup.map_lowerCentralSeries,
    hs, Subgroup.map_bot]

private lemma isCocompact_of_span_log_eq_top_type0 :
    ∀ (s d : ℕ) (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
      [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G],
      Group.lowerCentralFiltration G (s + 1) = ⊥ →
      ∀ (log : G → LeftInvariantDerivation (𝓡 d) G),
        ContMDiff (𝓡 d) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) ∞ log →
        Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)) →
        Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)) →
        ∀ (H : Subgroup G), Submodule.span ℝ (log '' (H : Set G)) = ⊤ → H.IsCocompact := by
  intro s
  induction s with
  | zero =>
    intro d G _ _ _ _ _ _ _ _ hs log _hlog_sm hleft hright H hspan
    have _ : Group.IsNilpotent G :=
      Subgroup.nilpotent_iff_lowerCentralSeries.mpr
        ⟨0, by rwa [← Group.lowerCentralFiltration_succ]⟩
    have hbot := lowerCentralFiltration_lieAlgebra_eq_bot_of_isNilpotent (𝓡 d) hs
    have h2bot : (_root_.LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) 2).toSubmodule = ⊥ :=
      eq_bot_iff.mpr (hbot ▸ LieAlgebra.antitone_lowerCentralFiltration ℝ _ (by omega))
    exact isCocompact_of_lowerCentral_two_eq_bot h2bot hleft hright H hspan
  | succ s ih =>
    intro d G _ _ _ _ _ _ _ _ hs log _hlog_sm hleft hright H hspan
    have _ : Group.IsNilpotent G :=
      Subgroup.nilpotent_iff_lowerCentralSeries.mpr
        ⟨s + 1, by rwa [← Group.lowerCentralFiltration_succ]⟩
    let 𝔤 := LeftInvariantDerivation (𝓡 d) G
    let _ : FiniteDimensional ℝ 𝔤 :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let _ : LieModule.IsNilpotent 𝔤 𝔤 := isLieNilpotent_of_isNilpotent (𝓡 d)
    have hbot := lowerCentralFiltration_lieAlgebra_eq_bot_of_isNilpotent (𝓡 d) hs
    rcases eq_or_ne s 0 with rfl | _hs_pos
    · exact isCocompact_of_lowerCentral_two_eq_bot hbot hleft hright H hspan
    · have hs1 : 1 ≤ s + 1 := by omega
      let Is := _root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1)
      let Zs := Group.lowerCentralFiltration G (s + 1)
      have hZs_central : ∀ z ∈ Zs, ∀ g : G, z * g = g * z := fun z hz g ↦ by
        rw [← SetLike.mem_coe, nilpotent_lowerCentralFiltration_eq_image_lieExp d G (s + 1)] at hz
        obtain ⟨x, hx, rfl⟩ := hz
        have hxu : ⁅x, log g⁆ = 0 := by
          have hm : ⁅x, log g⁆ ∈ _root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 2) := by
            rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hs1, ← lie_skew]
            exact Submodule.neg_mem _ (LieSubmodule.lie_mem_lie trivial hx)
          exact (Submodule.mem_bot ℝ).mp (hbot ▸ hm)
        have hux : ⁅log g, x⁆ = 0 := by rw [← lie_skew, hxu, neg_zero]
        rw [← hright g, (LieAlgebra.bchConverges_of_isNilpotent x (log g)).lieExp_mul_lieExp_eq_bch,
          (LieAlgebra.bchConverges_of_isNilpotent (log g) x).lieExp_mul_lieExp_eq_bch,
          _root_.LieAlgebra.bch_of_lie_eq_zero hxu, _root_.LieAlgebra.bch_of_lie_eq_zero hux,
          add_comm]
      have hspan_Zs : Submodule.span ℝ (log '' ((Group.lowerCentralFiltration H (s + 1)).map
          H.subtype : Set G)) = Is.toSubmodule :=
        span_log_lowerCentralFiltration_eq hleft hright hspan (s + 1)
      let Λ_Zs : _root_.AddSubgroup Is.toSubmodule :=
        { carrier :=
            {x | lieExp (I := 𝓡 d) x.val ∈ (Group.lowerCentralFiltration H (s + 1)).map H.subtype}
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb ↦ by
            have hab : ⁅a.val, b.val⁆ = 0 := by
              have hm : ⁅a.val, b.val⁆ ∈ _root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 2) := by
                rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hs1]
                exact LieSubmodule.lie_mem_lie trivial b.property
              exact (Submodule.mem_bot ℝ).mp (hbot ▸ hm)
            rw [Set.mem_ofPred_eq, Submodule.coe_add, ← _root_.LieAlgebra.bch_of_lie_eq_zero hab,
              ← (LieAlgebra.bchConverges_of_isNilpotent a.val b.val).lieExp_mul_lieExp_eq_bch]
            exact Subgroup.mul_mem _ ha hb
          neg_mem' := fun {a} ha ↦ by
            rw [Set.mem_ofPred_eq, Submodule.coe_neg, lieExp_neg]
            exact Subgroup.inv_mem _ ha }
      have hΛ_Zs_span : Submodule.span ℝ (Λ_Zs : Set Is.toSubmodule) = ⊤ := by
        refine eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_
        have hx' : x ∈ Submodule.span ℝ
            (log '' ((Group.lowerCentralFiltration H (s + 1)).map H.subtype : Set G)) := by
          rw [hspan_Zs]; exact hx
        have hsub : Submodule.span ℝ (Subtype.val '' (Λ_Zs : Set Is.toSubmodule)) ≤
            Submodule.map Is.toSubmodule.subtype
              (Submodule.span ℝ (Λ_Zs : Set Is.toSubmodule)) := by
          rw [Submodule.map_span]; exact le_rfl
        have heq_img :
            (log '' ((Group.lowerCentralFiltration H (s + 1)).map H.subtype : Set G)) =
            Subtype.val '' (Λ_Zs : Set Is.toSubmodule) := by
          ext y
          simp only [Set.mem_image, SetLike.mem_coe, Λ_Zs, AddSubgroup.mem_mk, Subtype.exists]
          constructor
          · rintro ⟨g, hg, rfl⟩
            have hmem_is : log g ∈ Is.toSubmodule := by
              have hgG : g ∈ Zs := by
                obtain ⟨x', hx', rfl⟩ := hg
                dsimp only [Zs]
                rw [Group.lowerCentralFiltration_succ] at hx' ⊢
                have hle : Subgroup.map H.subtype ((⊤ : Subgroup H).lowerCentralSeries s) ≤
                    (⊤ : Subgroup G).lowerCentralSeries s := by
                  rw [Subgroup.map_lowerCentralSeries]
                  exact Subgroup.lowerCentralSeries_mono s le_top
                exact hle ⟨x', hx', rfl⟩
              rw [← SetLike.mem_coe,
                nilpotent_lowerCentralFiltration_eq_image_lieExp d G (s + 1)] at hgG
              obtain ⟨v, hv, hvg⟩ := hgG
              rwa [← hvg, hleft v]
            exact ⟨log g, hmem_is, by simpa [hright g] using hg, rfl⟩
          · rintro ⟨y, hy, hyH, rfl⟩
            exact ⟨lieExp (I := 𝓡 d) y, hyH, hleft y⟩
        rw [heq_img] at hx'
        obtain ⟨z, hz, hzx⟩ := hsub hx'
        exact (Subtype.ext hzx : z = ⟨x, hx⟩) ▸ hz
      obtain ⟨b_set, hb_sub, hb_span, hb_ind⟩ :=
        exists_linearIndependent ℝ (Λ_Zs : Set Is.toSubmodule)
      have htop :
          Submodule.span ℝ (Set.range (Subtype.val : b_set → Is.toSubmodule)) = ⊤ := by
        simpa [Subtype.range_coe] using hb_span.trans hΛ_Zs_span
      have hfin : b_set.Finite := hb_ind.finite
      let _ : Fintype b_set := hfin.fintype
      let B₀ : Module.Basis b_set ℝ Is.toSubmodule :=
        Module.Basis.mk hb_ind (le_of_eq htop.symm)
      let C : Set (b_set → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
      have hC : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
      let f_exp : (b_set → ℝ) → G := fun t ↦ lieExp (I := 𝓡 d) (∑ r, t r • (B₀ r).val)
      have hf_cont : Continuous f_exp := by
        classical
        have hsum_cont : ∀ S : Finset b_set,
            Continuous (fun t : b_set → ℝ ↦ ∑ r ∈ S, t r • (B₀ r).val) := fun S ↦ by
          induction S using Finset.induction with
          | empty => simp [continuous_const]
          | insert a S ha ihS =>
            simp_rw [Finset.sum_insert ha]
            exact ((continuous_apply a).smul continuous_const).add ihS
        exact (contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp (hsum_cont Finset.univ)
      let K1 : Set G := f_exp '' C
      have hK1_comp : IsCompact K1 := hC.image hf_cont
      have hK1_cov : ∀ z ∈ Zs, ∃ k₁ ∈ K1, ∃ h₀ ∈ H, h₀ ∈ Zs ∧ z = k₁ * h₀ := fun z hz ↦ by
        have hz' : z ∈ lieExp (I := 𝓡 d) ''
            ((_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1) : LieIdeal ℝ 𝔤) : Set 𝔤) := by
          rw [← nilpotent_lowerCentralFiltration_eq_image_lieExp d G (s + 1)]
          exact hz
        obtain ⟨v, hv, rfl⟩ := hz'
        let k : b_set → ℤ := fun r ↦ Int.floor (B₀.repr ⟨v, hv⟩ r)
        let t : b_set → ℝ := fun r ↦ B₀.repr ⟨v, hv⟩ r - (k r : ℝ)
        have htC : t ∈ C := fun r _ ↦
          ⟨sub_nonneg.mpr (Int.floor_le _),
            sub_le_iff_le_add.mpr (by rw [add_comm]; exact (Int.lt_floor_add_one _).le)⟩
        let u_sub : Is.toSubmodule := ∑ r, t r • B₀ r
        let v_sub : Is.toSubmodule := ∑ r, k r • B₀ r
        have hv_sub_mem : v_sub ∈ Λ_Zs :=
          Λ_Zs.sum_mem fun r _ ↦ Λ_Zs.zsmul_mem (by simpa [B₀] using hb_sub r.property) (k r)
        have hv_sum : (⟨v, hv⟩ : Is.toSubmodule) = u_sub + v_sub := by
          have hrep : (⟨v, hv⟩ : Is.toSubmodule) = ∑ r, B₀.repr ⟨v, hv⟩ r • B₀ r :=
            (B₀.sum_repr ⟨v, hv⟩).symm
          dsimp only [u_sub, v_sub, t]
          simp_rw [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
          rw [sub_add_cancel]
          exact hrep
        have hv_eq : v = u_sub.val + v_sub.val := congrArg Subtype.val hv_sum
        have hcomm_kh : ⁅u_sub.val, v_sub.val⁆ = 0 := by
          have hm : ⁅u_sub.val, v_sub.val⁆ ∈ _root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s +
              2) := by
            rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hs1]
            exact LieSubmodule.lie_mem_lie trivial v_sub.property
          change ⁅u_sub.val, v_sub.val⁆ ∈
            (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1 + 1)).toSubmodule at hm
          rw [hbot] at hm
          exact (Submodule.mem_bot ℝ).mp hm
        have hh₁_sub : lieExp (I := 𝓡 d) v_sub.val ∈
            (Group.lowerCentralFiltration H (s + 1)).map H.subtype := hv_sub_mem
        have hh₁_H : lieExp (I := 𝓡 d) v_sub.val ∈ H := by
          obtain ⟨y, _, hy⟩ := hh₁_sub; exact hy ▸ y.property
        have hh₁_Zs : lieExp (I := 𝓡 d) v_sub.val ∈ Zs := by
          change lieExp (I := 𝓡 d) v_sub.val ∈ (Group.lowerCentralFiltration G (s + 1) : Set G)
          rw [nilpotent_lowerCentralFiltration_eq_image_lieExp d G (s + 1)]
          exact ⟨v_sub.val, v_sub.property, rfl⟩
        have hf_eq : f_exp t = lieExp (I := 𝓡 d) u_sub.val := by
          dsimp only [f_exp, u_sub]
          rw [Submodule.coe_sum]
          rfl
        refine ⟨f_exp t, ⟨t, htC, rfl⟩, lieExp (I := 𝓡 d) v_sub.val, hh₁_H, hh₁_Zs, ?_⟩
        rw [hf_eq, hv_eq, ← _root_.LieAlgebra.bch_of_lie_eq_zero hcomm_kh]
        exact
          ((LieAlgebra.bchConverges_of_isNilpotent u_sub.val
              v_sub.val).lieExp_mul_lieExp_eq_bch).symm
      -- Quotient by Is to get Q := BCHModel d_q e_q of step <= s
      let Lq := 𝔤 ⧸ Is
      let q : 𝔤 →ₗ⁅ℝ⁆ Lq :=
        { toFun := LieSubmodule.Quotient.mk
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          map_lie' := fun {_ _} ↦ rfl }
      have hq_surj : Function.Surjective q := LieSubmodule.Quotient.surjective_mk' Is
      have _ : FiniteDimensional ℝ Lq := Module.Finite.of_surjective q.toLinearMap hq_surj
      let d_q := Module.finrank ℝ Lq
      let e_q : Lq ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d_q) :=
        (Module.finBasis ℝ Lq).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin d_q → ℝ)).symm
      let _ : TopologicalSpace Lq := TopologicalSpace.induced e_q inferInstance
      let _ : IsTopologicalAddGroup Lq :=
        { continuous_add := continuous_induced_rng.mpr (by
            change Continuous (fun x : Lq × Lq ↦ e_q (x.1 + x.2))
            rw [show (fun x : Lq × Lq ↦ e_q (x.1 + x.2)) = fun x ↦ e_q x.1 + e_q x.2 from
              funext fun x ↦ map_add e_q x.1 x.2]
            exact (continuous_induced_dom.comp continuous_fst).add
              (continuous_induced_dom.comp continuous_snd))
          continuous_neg := continuous_induced_rng.mpr (by
            change Continuous (fun x : Lq ↦ e_q (-x))
            rw [show (fun x : Lq ↦ e_q (-x)) = fun x ↦ -e_q x from
              funext fun x ↦ map_neg e_q x]
            exact continuous_neg.comp continuous_induced_dom) }
      let _ : ContinuousSMul ℝ Lq :=
        ⟨continuous_induced_rng.mpr (by
          change Continuous (fun x : ℝ × Lq ↦ e_q (x.1 • x.2))
          rw [show (fun x : ℝ × Lq ↦ e_q (x.1 • x.2)) = fun x ↦ x.1 • e_q x.2 from
            funext fun x ↦ map_smul e_q x.1 x.2]
          exact continuous_fst.smul (continuous_induced_dom.comp continuous_snd))⟩
      let _ : T2Space Lq :=
        (Homeomorph.mk e_q.toEquiv continuous_induced_dom
          (continuous_induced_rng.mpr (by
            change Continuous (fun x : EuclideanSpace ℝ (Fin d_q) ↦ e_q (e_q.symm x))
            rw [show (fun x : EuclideanSpace ℝ (Fin d_q) ↦ e_q (e_q.symm x)) = id from
              funext fun x ↦ e_q.apply_symm_apply x]
            exact continuous_id))).symm.t2Space
      have hLq_bot : (_root_.LieAlgebra.lowerCentralFiltration ℝ Lq (s + 1)).toSubmodule = ⊥ := by
        rw [Submodule.eq_bot_iff]
        suffices hle : ∀ k : ℕ, (_root_.LieAlgebra.lowerCentralFiltration ℝ Lq k).toSubmodule ≤
            Submodule.map q.toLinearMap
              (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 k).toSubmodule by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := hle (s + 1) hy
          have hx_Is : x ∈ Is.toSubmodule := hx
          exact (LieSubmodule.Quotient.mk_eq_zero Is).mpr hx_Is
        intro k
        induction k with
        | zero =>
          rw [_root_.LieAlgebra.lowerCentralFiltration_zero,
            _root_.LieAlgebra.lowerCentralFiltration_zero]
          intro y _
          obtain ⟨x, rfl⟩ := hq_surj y
          exact ⟨x, trivial, rfl⟩
        | succ k ihk =>
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · rw [_root_.LieAlgebra.lowerCentralFiltration_one,
              _root_.LieAlgebra.lowerCentralFiltration_one]
            intro y _
            obtain ⟨x, rfl⟩ := hq_surj y
            exact ⟨x, trivial, rfl⟩
          · rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hk_pos,
              LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
            rintro _ ⟨a, -, b, hb, rfl⟩
            obtain ⟨a', rfl⟩ := hq_surj a
            obtain ⟨b', hb', rfl⟩ := ihk hb
            refine ⟨⁅a', b'⁆, ?_, q.map_lie a' b'⟩
            rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hk_pos]
            exact LieSubmodule.lie_mem_lie trivial hb'
      have _ : LieModule.IsNilpotent Lq Lq := (LieModule.isNilpotent_iff ℝ Lq Lq).mpr
        ⟨s, by
          rw [← _root_.LieAlgebra.lowerCentralFiltration_succ]
          exact LieSubmodule.toSubmodule_injective hLq_bot⟩
      obtain ⟨Q, _, _, _, _, _, _, _, _, toFun_Q, invFun_Q, hleft_Q, hright_Q, _hcont_to_Q,
          hcont_inv_Q, hzero_Q, hmul_Q, D_Q, hexp_Q, hlog_Q_sm⟩ :=
        exists_bchLieGroup d_q e_q
      let log_Q : Q → LeftInvariantDerivation (𝓡 d_q) Q := fun q ↦ D_Q (invFun_Q q)
      have hlog_Q_left : Function.LeftInverse log_Q (lieExp (I := 𝓡 d_q) (G := Q)) := by
        intro v
        obtain ⟨w, rfl⟩ := D_Q.surjective v
        change D_Q (invFun_Q (lieExp (I := 𝓡 d_q) (D_Q w))) = D_Q w
        rw [hexp_Q, hleft_Q w]
      have hlog_Q_right : Function.RightInverse log_Q (lieExp (I := 𝓡 d_q) (G := Q)) := by
        intro q
        dsimp only [log_Q]
        rw [hexp_Q, hright_Q q]
      let π : G →* Q :=
        { toFun := fun g ↦ toFun_Q (q (log g))
          map_one' := by rw [log_one_eq_zero hleft, map_zero, hzero_Q]
          map_mul' := fun g₁ g₂ ↦ by
            rw [log_mul_eq_bch hleft hright, bch_lieHom q, hmul_Q] }
      have hπ_surj : Function.Surjective π := fun y ↦ by
        obtain ⟨u, hu⟩ := hq_surj (invFun_Q y)
        refine ⟨lieExp (I := 𝓡 d) u, ?_⟩
        change toFun_Q (q (log (lieExp (I := 𝓡 d) u))) = y
        rw [hleft, hu, hright_Q]
      have _ : Group.IsNilpotent Q := group_isNilpotent_of_surjective π hπ_surj
      let _ : ContinuousMul Q :=
        ⟨(inferInstance : ContMDiffMul (𝓡 d_q) ∞ Q).contMDiff_mul.continuous⟩
      let _ : SeparatelyContinuousMul Q := inferInstance
      let _ : LocallyCompactSpace Q :=
        ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d_q)) Q
      have hQ_bot : Group.lowerCentralFiltration Q (s + 1) = ⊥ := by
        rw [eq_bot_iff]
        intro q hq
        rw [← SetLike.mem_coe, nilpotent_lowerCentralFiltration_eq_image_lieExp d_q Q (s + 1)] at hq
        obtain ⟨v, hv, rfl⟩ := hq
        obtain ⟨w, rfl⟩ := D_Q.surjective v
        have hw : w ∈ (_root_.LieAlgebra.lowerCentralFiltration ℝ Lq (s + 1)).toSubmodule := by
          let φ_inv := D_Q.symm
          have hmem := LieAlgebra.map_mem_lowerCentralFiltration φ_inv.toLieHom (s + 1) hv
          simpa [φ_inv] using hmem
        rw [hLq_bot, Submodule.mem_bot] at hw
        simp [hw]
      have hHbar_span : Submodule.span ℝ (log_Q '' ((H.map π : Subgroup Q) : Set Q)) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        obtain ⟨w, rfl⟩ := D_Q.surjective v
        obtain ⟨u, rfl⟩ := hq_surj w
        have hu_mem : u ∈ Submodule.span ℝ (log '' (H : Set G)) := by
          rw [hspan]; trivial
        refine Submodule.span_induction (p := fun u _ ↦
            D_Q (q u) ∈ Submodule.span ℝ (log_Q '' ((H.map π : Subgroup Q) : Set Q)))
          ?_ ?_ ?_ ?_ hu_mem
        · rintro _ ⟨h, hh, rfl⟩
          refine Submodule.subset_span ⟨π h, ⟨h, hh, rfl⟩, ?_⟩
          exact congrArg D_Q (hleft_Q _)
        · rw [map_zero, map_zero]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb
          simpa [map_add] using Submodule.add_mem _ ha hb
        · intro c a _ ha
          simpa [map_smul] using Submodule.smul_mem _ c ha
      have hHbar_coc : (H.map π).IsCocompact :=
        ih d_q Q hQ_bot log_Q hlog_Q_sm hlog_Q_left hlog_Q_right (H.map π) hHbar_span
      obtain ⟨K2bar, hK2bar_comp, hK2bar_cov⟩ := hHbar_coc.exists_isCompact_mul_eq_univ
      obtain ⟨σ, hσ⟩ := q.toLinearMap.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr hq_surj)
      let s_Q : Q → G := fun y ↦ lieExp (I := 𝓡 d) (σ (invFun_Q y))
      have hs_Q_cont : Continuous s_Q :=
        (contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp
          (σ.continuous_of_finiteDimensional.comp hcont_inv_Q)
      have hπ_sQ : ∀ y : Q, π (s_Q y) = y := fun y ↦ by
        change toFun_Q (q (log (lieExp (I := 𝓡 d) (σ (invFun_Q y))))) = y
        rw [hleft]
        have hmk : q (σ (invFun_Q y)) = invFun_Q y :=
          congrFun (congrArg DFunLike.coe hσ) (invFun_Q y)
        rw [hmk, hright_Q]
      let K2 : Set G := s_Q '' K2bar
      have hK2_comp : IsCompact K2 := hK2bar_comp.image hs_Q_cont
      let K : Set G := K2 * K1
      have _ : ContinuousMul G :=
        ⟨(inferInstance : ContMDiffMul (𝓡 d) ∞ G).contMDiff_mul.continuous⟩
      have hK_comp : IsCompact K := hK2_comp.mul hK1_comp
      have hK_cov : K * (H : Set G) = Set.univ := by
        refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
        have hπg : π g ∈ K2bar * ((H.map π : Subgroup Q) : Set Q) := by
          rw [hK2bar_cov]; trivial
        obtain ⟨y₂, hy₂, qh, hqh, hmul_q⟩ := Set.mem_mul.mp hπg
        obtain ⟨h, hh, rfl⟩ := hqh
        let k₂ : G := s_Q y₂
        have hk₂_K2 : k₂ ∈ K2 := ⟨y₂, hy₂, rfl⟩
        have hker : h⁻¹ * k₂⁻¹ * g ∈ Zs := by
          have hmem_Zs : log (h⁻¹ * k₂⁻¹ * g) ∈ Is.toSubmodule := by
            change log (h⁻¹ * k₂⁻¹ * g) ∈ Is
            rw [← LieSubmodule.Quotient.mk_eq_zero Is]
            apply hleft_Q.injective
            have hπ_eq : π (h⁻¹ * k₂⁻¹ * g) = 1 := by
              rw [map_mul, map_mul, map_inv, map_inv, hπ_sQ y₂, ← hmul_q]
              group
            change toFun_Q (q (log (h⁻¹ * k₂⁻¹ * g))) = toFun_Q 0
            exact hπ_eq.trans hzero_Q.symm
          exact (mem_lowerCentralFiltration_iff_log_mem hleft hright (s + 1) _).mpr hmem_Zs
        obtain ⟨k₁, hk₁_K1, h₀, hh₀_H, -, hz_eq⟩ := hK1_cov _ hker
        have hg_eq : g = (k₂ * k₁) * (h₀ * h) := by
          have h1 : k₂⁻¹ * g = h * (k₁ * h₀) := by
            calc k₂⁻¹ * g = h * (h⁻¹ * k₂⁻¹ * g) := by group
              _ = h * (k₁ * h₀) := by rw [hz_eq]
          calc g = k₂ * (k₂⁻¹ * g) := by group
            _ = k₂ * (h * (k₁ * h₀)) := by rw [h1]
            _ = k₂ * ((k₁ * h₀) * h) := by rw [hZs_central _ (by
                rw [← hz_eq]; exact hker) h]
            _ = (k₂ * k₁) * (h₀ * h) := by group
        rw [hg_eq]
        exact Set.mul_mem_mul (Set.mul_mem_mul hk₂_K2 hk₁_K1) (H.mul_mem hh₀_H hh)
      have hsurj_q : QuotientGroup.mk '' K = (Set.univ : Set (G ⧸ H)) := by
        refine Set.eq_univ_iff_forall.mpr fun q ↦ ?_
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hg_cov : g ∈ K * (H : Set G) := by rw [hK_cov]; trivial
        obtain ⟨k, hk, h, hh, rfl⟩ := Set.mem_mul.mp hg_cov
        exact ⟨k, hk, (QuotientGroup.eq.mpr (by simpa using H.inv_mem hh)).symm⟩
      refine ⟨isCompact_univ_iff.mp ?_⟩
      rw [← hsurj_q]
      exact hK_comp.image QuotientGroup.continuous_mk

/-- **Span Criterion for Cocompactness (Converse Direction)**: if
`Submodule.span ℝ (log '' (H : Set G)) = ⊤`, then `H` is cocompact in `G`. -/
theorem isCocompact_of_span_log_eq_top {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hlog_sm : ContMDiff (𝓡 d) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) ∞ log)
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    (H : Subgroup G) (hspan : Submodule.span ℝ (log '' (H : Set G)) = ⊤) :
    H.IsCocompact := by
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : LieModule.IsNilpotent 𝔤 𝔤 := isLieNilpotent_of_isNilpotent (𝓡 d)
  let d₀ := Module.finrank ℝ 𝔤
  let e : 𝔤 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d₀) :=
    (Module.finBasis ℝ 𝔤).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin d₀ → ℝ)).symm
  obtain ⟨M, _, _, _, _, _, _, _, _, toFun_M, invFun_M, hleft_M, hright_M, hcont_to_M,
      hcont_inv_M, _, hmul_M, D_M, hexp_M, hlog_M_sm⟩ :=
    exists_bchLieGroup d₀ e
  let Φ : G ≃ₜ* M :=
    { toFun := fun g ↦ toFun_M (log g)
      invFun := fun m ↦ lieExp (I := 𝓡 d) (invFun_M m)
      left_inv := fun g ↦ by dsimp; rw [hleft_M, hright]
      right_inv := fun m ↦ by dsimp; rw [hleft, hright_M]
      map_mul' := fun g₁ g₂ ↦ by
        rw [log_mul_eq_bch hleft hright, hmul_M]
      continuous_toFun := hcont_to_M.comp hlog_sm.continuous
      continuous_invFun := (contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp hcont_inv_M }
  let log_M : M → LeftInvariantDerivation (𝓡 d₀) M := fun m ↦ D_M (invFun_M m)
  have hlog_M_left : Function.LeftInverse log_M (lieExp (I := 𝓡 d₀) (G := M)) := fun v ↦ by
    obtain ⟨w, rfl⟩ := D_M.surjective v
    change D_M (invFun_M (lieExp (I := 𝓡 d₀) (D_M w))) = D_M w
    rw [hexp_M, hleft_M]
  have hlog_M_right : Function.RightInverse log_M (lieExp (I := 𝓡 d₀) (G := M)) := fun m ↦ by
    dsimp only [log_M]; rw [hexp_M, hright_M]
  have _ : Group.IsNilpotent M := group_isNilpotent_of_surjective Φ.toMonoidHom Φ.surjective
  obtain ⟨s, hs⟩ :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent M)
  have hM_bot : Group.lowerCentralFiltration M (s + 1) = ⊥ := by
    rwa [Group.lowerCentralFiltration_succ]
  have hM_span : Submodule.span ℝ (log_M '' ((H.map Φ.toMonoidHom : Subgroup M) : Set M)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨w, rfl⟩ := D_M.surjective v
    have hw_mem : w ∈ Submodule.span ℝ (log '' (H : Set G)) := by rw [hspan]; trivial
    refine Submodule.span_induction (p := fun w _ ↦
        D_M w ∈ Submodule.span ℝ (log_M '' ((H.map Φ.toMonoidHom : Subgroup M) : Set M)))
      ?_ ?_ ?_ ?_ hw_mem
    · rintro _ ⟨h, hh, rfl⟩
      refine Submodule.subset_span ⟨Φ h, ⟨h, hh, rfl⟩, ?_⟩
      exact congrArg D_M (hleft_M _)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; simpa [map_add] using Submodule.add_mem _ ha hb
    · intro c a _ ha; simpa [map_smul] using Submodule.smul_mem _ c ha
  have hM_coc : (H.map Φ.toMonoidHom).IsCocompact :=
    isCocompact_of_span_log_eq_top_type0 s d₀ M hM_bot log_M hlog_M_sm hlog_M_left hlog_M_right
      (H.map Φ.toMonoidHom) hM_span
  exact (Subgroup.isCocompact_map_continuousMulEquiv_iff Φ H).mp hM_coc

/-- **Cocompactness Transfer to Lower Central Subgroups**: if `H ≤ G` is cocompact, then `γ_i(H)`
is cocompact in `γ_i(G)` for every `i ≥ 0`. -/
theorem isCocompact_lowerCentralFiltration_of_isCocompact {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G] (H : Subgroup G) [H.IsCocompact] (i : ℕ) :
    (((Group.lowerCentralFiltration H i).map H.subtype).subgroupOf
      (Group.lowerCentralFiltration G i)).IsCocompact := by
  obtain ⟨log, hlog_sm, hleft, hright⟩ := nilpotent_exists_smooth_lieLog d G
  have hspan := span_log_eq_top_of_isCocompact hlog_sm hleft hright H
  have hspan_i := span_log_lowerCentralFiltration_eq hleft hright hspan i
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : LieModule.IsNilpotent 𝔤 𝔤 := isLieNilpotent_of_isNilpotent (𝓡 d)
  let I_i := LieAlgebra.lowerCentralFiltration ℝ 𝔤 i
  have _ : LieModule.IsNilpotent I_i I_i := lieSubalgebra_isNilpotent I_i.toLieSubalgebra
  let d_i := Module.finrank ℝ I_i
  let e_i : I_i ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d_i) :=
    (Module.finBasis ℝ I_i).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin d_i → ℝ)).symm
  obtain ⟨G_i, _, _, _, _, _, _, _, _, toFun_i, invFun_i, hleft_i, hright_i, hcont_to_i,
      hcont_inv_i, _, hmul_i, D_i, hexp_i, hlog_i_sm⟩ :=
    exists_bchLieGroup d_i e_i
  let Φ_i : Group.lowerCentralFiltration G i ≃ₜ* G_i :=
    { toFun := fun g ↦ toFun_i ⟨log g.val,
        (mem_lowerCentralFiltration_iff_log_mem hleft hright i g.val).mp g.property⟩
      invFun := fun m ↦ ⟨lieExp (I := 𝓡 d) (invFun_i m).val,
        (mem_lowerCentralFiltration_iff_log_mem hleft hright i _).mpr
          (by rw [hleft]; exact (invFun_i m).property)⟩
      left_inv := fun g ↦ Subtype.ext (by dsimp; rw [hleft_i, hright])
      right_inv := fun m ↦ by
        dsimp only
        rw [show (⟨log (lieExp (I := 𝓡 d) (invFun_i m).val),
            by rw [hleft]; exact (invFun_i m).property⟩ : I_i) = invFun_i m from
          Subtype.ext (hleft _), hright_i]
      map_mul' := fun g₁ g₂ ↦ by
        rw [← hmul_i]
        refine congrArg toFun_i (Subtype.ext ?_)
        let ι_I : I_i →ₗ⁅ℝ⁆ 𝔤 :=
          { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
            map_lie' := fun {_ _} ↦ rfl }
        let x₁ : I_i :=
          ⟨log g₁.val, (mem_lowerCentralFiltration_iff_log_mem hleft hright i g₁.val).mp
              g₁.property⟩
        let x₂ : I_i :=
          ⟨log g₂.val, (mem_lowerCentralFiltration_iff_log_mem hleft hright i g₂.val).mp
              g₂.property⟩
        change log (g₁.val * g₂.val) =
          ι_I (_root_.LieAlgebra.bch x₁ x₂)
        rw [log_mul_eq_bch hleft hright]
        exact (ι_I.map_bch_of_finiteDimensional
          (LieAlgebra.bchConverges_of_isNilpotent x₁ x₂)).symm
      continuous_toFun := hcont_to_i.comp
        (Continuous.subtype_mk (hlog_sm.continuous.comp continuous_subtypeVal) _)
      continuous_invFun := Continuous.subtype_mk
        ((contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp
          (continuous_subtypeVal.comp hcont_inv_i)) _ }
  let log_i : G_i → LeftInvariantDerivation (𝓡 d_i) G_i := fun m ↦ D_i (invFun_i m)
  have hlog_i_left : Function.LeftInverse log_i (lieExp (I := 𝓡 d_i) (G := G_i)) := fun v ↦ by
    obtain ⟨w, rfl⟩ := D_i.surjective v
    change D_i (invFun_i (lieExp (I := 𝓡 d_i) (D_i w))) = D_i w
    rw [hexp_i, hleft_i]
  have hlog_i_right : Function.RightInverse log_i (lieExp (I := 𝓡 d_i) (G := G_i)) := fun m ↦ by
    dsimp only [log_i]; rw [hexp_i, hright_i]
  have _ : Group.IsNilpotent (Group.lowerCentralFiltration G i) :=
    Subgroup.isNilpotent (Group.lowerCentralFiltration G i)
  have _ : Group.IsNilpotent G_i := group_isNilpotent_of_surjective Φ_i.toMonoidHom Φ_i.surjective
  let Hi_sub := ((Group.lowerCentralFiltration H i).map H.subtype).subgroupOf
    (Group.lowerCentralFiltration G i)
  have hHi_span : Submodule.span ℝ (log_i '' ((Hi_sub.map Φ_i.toMonoidHom : Subgroup G_i) :
      Set G_i)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨⟨w, hw⟩, rfl⟩ := D_i.surjective v
    have hw_span : w ∈ Submodule.span ℝ
        (log '' ((Group.lowerCentralFiltration H i).map H.subtype : Set G)) := by
      rw [hspan_i]; exact hw
    let Λ_i : Set I_i :=
      {u | u.val ∈ log '' ((Group.lowerCentralFiltration H i).map H.subtype : Set G)}
    have hw_I : (⟨w, hw⟩ : I_i) ∈ Submodule.span ℝ Λ_i := by
      have hsub : Submodule.span ℝ (Subtype.val '' Λ_i) ≤
          Submodule.map I_i.toSubmodule.subtype (Submodule.span ℝ Λ_i) := by
        rw [Submodule.map_span]; exact le_rfl
      have himg : Subtype.val '' Λ_i =
          log '' ((Group.lowerCentralFiltration H i).map H.subtype : Set G) := by
        ext u
        simp only [Set.mem_image, Subtype.exists, Λ_i]
        constructor
        · rintro ⟨u, _, hu, rfl⟩; exact hu
        · rintro ⟨g, hg, rfl⟩
          have hgG : g ∈ Group.lowerCentralFiltration G i := by
            rcases i with _ | k
            · rw [Group.lowerCentralFiltration_zero]; trivial
            · obtain ⟨x, hx, rfl⟩ := hg
              rw [Group.lowerCentralFiltration_succ] at hx ⊢
              have hle : Subgroup.map H.subtype ((⊤ : Subgroup H).lowerCentralSeries k) ≤
                  (⊤ : Subgroup G).lowerCentralSeries k := by
                rw [Subgroup.map_lowerCentralSeries]
                exact Subgroup.lowerCentralSeries_mono k le_top
              exact hle ⟨x, hx, rfl⟩
          exact ⟨log g, (mem_lowerCentralFiltration_iff_log_mem hleft hright i g).mp hgG,
            ⟨g, hg, rfl⟩, rfl⟩
      rw [← himg] at hw_span
      obtain ⟨z, hz, hzw⟩ := hsub hw_span
      exact (Subtype.ext hzw : z = ⟨w, hw⟩) ▸ hz
    refine Submodule.span_induction (p := fun u _ ↦
        D_i u ∈
          Submodule.span ℝ (log_i '' ((Hi_sub.map Φ_i.toMonoidHom : Subgroup G_i) : Set G_i)))
      ?_ ?_ ?_ ?_ hw_I
    · rintro u ⟨g, hg, hgu⟩
      have hgG : g ∈ Group.lowerCentralFiltration G i :=
        (mem_lowerCentralFiltration_iff_log_mem hleft hright i g).mpr (hgu.symm ▸ u.property)
      refine Submodule.subset_span ⟨Φ_i ⟨g, hgG⟩, ⟨⟨g, hgG⟩, hg, rfl⟩, ?_⟩
      have hlog_eq :
          u = ⟨log g, (mem_lowerCentralFiltration_iff_log_mem hleft hright i g).mp hgG⟩ :=
        Subtype.ext hgu.symm
      rw [hlog_eq]
      exact congrArg D_i (hleft_i _)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; simpa [map_add] using Submodule.add_mem _ ha hb
    · intro c a _ ha; simpa [map_smul] using Submodule.smul_mem _ c ha
  have hGi_coc : (Hi_sub.map Φ_i.toMonoidHom).IsCocompact :=
    isCocompact_of_span_log_eq_top hlog_i_sm hlog_i_left hlog_i_right _ hHi_span
  exact (Subgroup.isCocompact_map_continuousMulEquiv_iff Φ_i Hi_sub).mp hGi_coc

/-- **Lower Central Isolator Identity for Uniform Lattices** (Dekimpe 1996, Lemma 1.2.6): for
every uniform lattice `N` in a connected, simply connected, nilpotent, Hausdorff, second-countable
smooth real Lie group `G` and every `i ≥ 0`, `√[N]{γ_i(N)} = N ∩ γ_i(G)`. -/
theorem isolator_lowerCentralFiltration_eq_inf_of_isUniformLattice (d : ℕ) (G : Type*)
    [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (N : Subgroup G) [hN : (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N)] (i : ℕ) :
    ((Group.lowerCentralFiltration N i).isolator).map N.subtype =
      N ⊓ Group.lowerCentralFiltration G i := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  obtain ⟨log, -, hleft, hright⟩ := nilpotent_exists_smooth_lieLog d G
  have _ : Group.IsLocallyNilpotent N := Group.IsLocallyNilpotent.of_isNilpotent
  have _ : DiscreteTopology N := hN.discreteTopology
  have hN_closed : IsClosed (N : Set G) := N.isClosed_of_discreteTopology
  have hGi_closed : IsClosed (Group.lowerCentralFiltration G i : Set G) :=
    (lowerCentralFiltration_quotientMap d G i).1
  refine le_antisymm ?_ ?_
  · rintro g ⟨x, hx, rfl⟩
    obtain ⟨n, hn_pos, hxn⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hx
    refine ⟨x.property, ?_⟩
    have hxpow_G : (x.val ^ n) ∈ Group.lowerCentralFiltration G i := by
      rcases i with _ | k
      · rw [Group.lowerCentralFiltration_zero]; trivial
      · rw [Group.lowerCentralFiltration_succ] at hxn ⊢
        have hle : Subgroup.map N.subtype ((⊤ : Subgroup N).lowerCentralSeries k) ≤
            (⊤ : Subgroup G).lowerCentralSeries k := by
          rw [Subgroup.map_lowerCentralSeries]
          exact Subgroup.lowerCentralSeries_mono k le_top
        exact hle ⟨x ^ n, hxn, rfl⟩
    change x.val ∈ Group.lowerCentralFiltration G i
    rw [mem_lowerCentralFiltration_iff_log_mem hleft hright i] at hxpow_G ⊢
    have hlog_pow : log (x.val ^ n) = (n : ℝ) • log x.val := by
      apply hleft.injective
      rw [hright, Nat.cast_smul_eq_nsmul, lieExp_nsmul, hright]
    rw [hlog_pow] at hxpow_G
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hinv := (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G)
      i).smul_mem ((n : ℝ)⁻¹) hxpow_G
    rwa [smul_smul, inv_mul_cancel₀ hn_ne, one_smul] at hinv
  · intro g ⟨hgN, hgG⟩
    have _ := isCocompact_lowerCentralFiltration_of_isCocompact (d := d) N i
    have _ : LocallyCompactSpace G :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
    have _ : LocallyCompactSpace (Group.lowerCentralFiltration G i) :=
      hGi_closed.locallyCompactSpace
    let H_sub := ((Group.lowerCentralFiltration N i).map N.subtype).subgroupOf
      (Group.lowerCentralFiltration G i)
    obtain ⟨K, hK_comp, hK_cov⟩ :=
      (inferInstance : H_sub.IsCocompact).exists_isCompact_mul_eq_univ
    let I_sub : Subgroup (Group.lowerCentralFiltration G i) :=
      N.subgroupOf (Group.lowerCentralFiltration G i)
    have hH_le_I : H_sub ≤ I_sub := by
      rintro ⟨y, hyG⟩ ⟨z, _, hz_eq⟩
      change y ∈ N
      have hz_val : z.val = y := hz_eq
      exact hz_val ▸ z.property
    have hI_closed : IsClosed (I_sub : Set (Group.lowerCentralFiltration G i)) :=
      hN_closed.preimage continuous_subtypeVal
    have hI_disc : DiscreteTopology I_sub :=
      DiscreteTopology.of_continuous_injective
        (f := fun x : I_sub ↦ (⟨x.val.val, x.property⟩ : N))
        (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _)
        fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (fun x : N ↦ x.val) hab))
    have hKI_comp : IsCompact (K ∩ (I_sub : Set (Group.lowerCentralFiltration G i))) :=
      hK_comp.inter_right hI_closed
    have hKI_disc : DiscreteTopology ↥(K ∩ (I_sub : Set (Group.lowerCentralFiltration G i))) :=
      DiscreteTopology.of_continuous_injective
        (f := fun x : ↥(K ∩ (I_sub : Set (Group.lowerCentralFiltration G i))) ↦
          (⟨x.val, x.property.2⟩ : I_sub))
        (Continuous.subtype_mk continuous_subtypeVal _)
        fun a b hab ↦ Subtype.ext (congrArg (fun x : I_sub ↦ x.val) hab)
    have hKI_fin : (K ∩ (I_sub : Set (Group.lowerCentralFiltration G i))).Finite :=
      hKI_comp.finite isDiscrete_of_discreteTopology
    let H_in_I : Subgroup I_sub := H_sub.subgroupOf I_sub
    have hq_fin : Finite (I_sub ⧸ H_in_I) := by
      let φ : ↥(K ∩ (I_sub : Set (Group.lowerCentralFiltration G i))) → I_sub ⧸ H_in_I :=
        fun k ↦ QuotientGroup.mk ⟨k.val, k.property.2⟩
      have hφ_surj : Function.Surjective φ := fun q ↦ by
        obtain ⟨⟨x, hxI⟩, rfl⟩ := QuotientGroup.mk_surjective q
        have hx_cov : x ∈ K * (H_sub : Set (Group.lowerCentralFiltration G i)) := by
          rw [hK_cov]; trivial
        obtain ⟨k, hkK, y, hyH, hxy⟩ := Set.mem_mul.mp hx_cov
        have hkI : k ∈ I_sub := by
          have hk_eq : k = x * y⁻¹ := eq_mul_inv_of_mul_eq hxy
          rw [hk_eq]
          exact I_sub.mul_mem hxI (I_sub.inv_mem (hH_le_I hyH))
        refine ⟨⟨k, hkK, hkI⟩, ?_⟩
        dsimp only [φ]
        rw [QuotientGroup.eq]
        change k⁻¹ * x ∈ H_sub
        have hk_inv : k⁻¹ * x = y := by
          rw [← hxy]; group
        rwa [hk_inv]
      have _ : Finite ↥(K ∩ (I_sub : Set (Group.lowerCentralFiltration G i))) :=
        hKI_fin.to_subtype
      exact Finite.of_surjective φ hφ_surj
    let _ : Fintype (I_sub ⧸ H_in_I) := Fintype.ofFinite _
    let m : ℕ := Fintype.card (I_sub ⧸ H_in_I)
    have hm_pos : 0 < m := Fintype.card_pos
    have hm_norm : H_in_I.Normal := by
      have hN_norm : (Group.lowerCentralFiltration N i).Normal := by
        rcases i with _ | k
        · rw [Group.lowerCentralFiltration_zero]; infer_instance
        · rw [Group.lowerCentralFiltration_succ]; infer_instance
      constructor
      rintro ⟨⟨a, haG⟩, haN⟩ ⟨z, hz, hza⟩ ⟨⟨b, hbG⟩, hbN⟩
      refine ⟨⟨b, hbN⟩ * z * ⟨b, hbN⟩⁻¹, hN_norm.conj_mem z hz ⟨b, hbN⟩, ?_⟩
      change (⟨b, hbN⟩ * z * ⟨b, hbN⟩⁻¹).val = b * a * b⁻¹
      have hza_val : z.val = a := hza
      simp [hza_val]
    have hpow_mem : (⟨⟨g, hgG⟩, hgN⟩ : I_sub) ^ m ∈ H_in_I := by
      have hq1 : ((QuotientGroup.mk ⟨⟨g, hgG⟩, hgN⟩ : I_sub ⧸ H_in_I)) ^ m = 1 :=
        pow_card_eq_one
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq1
      exact hq1
    have hg_pow_mem : ⟨g, hgN⟩ ^ m ∈ Group.lowerCentralFiltration N i := by
      obtain ⟨z, hz, hz_eq⟩ := hpow_mem
      have hz_val : z.val = g ^ m := by simpa using hz_eq
      have heq : z = ⟨g, hgN⟩ ^ m := Subtype.ext hz_val
      rwa [← heq]
    refine ⟨⟨g, hgN⟩, Subgroup.mem_isolator_iff_exists_pow_mem.mpr ⟨m, hm_pos, hg_pow_mem⟩, rfl⟩

end NilpotentLattice

end LieGroup

end PaperLib
