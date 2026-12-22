/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieAlgebra
public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.YamabeEscape

import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Yamabe's Small-Subgroup Trapping and the Gleason–Yamabe Structure Theorem

Building on the escape-limit subgroup theorem in `YamabeEscape` and the NSS-implies-Lie theorem in
`LieAlgebra`, this module completes the pure-proof under standard Lean axioms of the
Gleason–Yamabe Structure Theorem:

1. **Yamabe small-subgroup trapping** (`exists_nhds_one_subgroup_closure_small_subset`): in any
   metrizable second-countable locally compact Hausdorff group `G`, every compact identity
   neighborhood `U₁` contains `Subgroup.closure (smallPowSet V)` for some identity neighborhood `V`.
2. **Local Yamabe theorem** (`exists_open_subgroup_local_nss_kernel`): in any metrizable
   second-countable locally compact Hausdorff group `G`, every identity neighborhood `U₀` contains
   a compact subgroup `N` normalized by an open subgroup `G'` together with an open neighborhood
   `W ⊇ N` such that every subgroup of `G` contained in `W` lies inside `N`.
3. **Global Yamabe approximation for metrizable almost-connected groups**
   (`exists_isLieQuotientKernel_subset_nhds_of_metrizable`): finite intersection of conjugates of
   `N` over a finite coset transversal of `G'` yields a compact normal subgroup `N_glob ◁ G` inside
   `U₀` such that `G / N_glob` has no small subgroups and is therefore a Lie group.
4. **Full Gleason–Yamabe Structure Theorem** (`gleason_yamabe_admitsLieApproximation_proof`):
   Kakutani–Kodaira reduction reduces any almost-connected locally compact Hausdorff group `G` to
   the metrizable second-countable case, establishing `AdmitsLieApproximation G`.

## Main Results

- `TopologicalGroup.exists_nhds_one_subgroup_closure_small_subset`: Yamabe's trapping theorem.
- `TopologicalGroup.exists_open_subgroup_local_nss_kernel`: local Yamabe normalization theorem.
- `TopologicalGroup.exists_isLieQuotientKernel_subset_nhds_of_metrizable`: Yamabe's approximation
  theorem for metrizable second-countable almost-connected locally compact Hausdorff groups.
- `TopologicalGroup.gleason_yamabe_admitsLieApproximation_proof`: complete proof of the
  Gleason–Yamabe structure theorem `AdmitsLieApproximation G`.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped Pointwise Topology

universe u

namespace TopologicalGroup

section YamabeTrapping

/-- **Yamabe's small-subgroup trapping theorem**: in any metrizable second-countable locally
compact Hausdorff group `G`, every compact identity neighborhood `U₁ ∈ 𝓝 1` contains
`Subgroup.closure (smallPowSet V)` for some identity neighborhood `V ∈ 𝓝 1`. -/
theorem exists_nhds_one_subgroup_closure_small_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MetrizableSpace G]
    [SecondCountableTopology G] {U₁ : Set G} (hU₁_comp : IsCompact U₁)
    (hU₁_nhds : U₁ ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), (Subgroup.closure (smallPowSet V) : Set G) ⊆ U₁ := by
  by_contra hnot
  push Not at hnot
  -- Build a compact neighborhood `U₂` of `U₁` with `U₁ ⊆ interior U₂`.
  obtain ⟨W₀, hW₀_comp, hW₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let U₂ : Set G := U₁ * W₀
  have hU₂_comp : IsCompact U₂ := hU₁_comp.mul hW₀_comp
  have hU₁_intU₂ : U₁ ⊆ interior U₂ := by
    have hopen : IsOpen (U₁ * interior W₀) := by
      have heq : U₁ * interior W₀ = ⋃ x ∈ U₁, (fun w ↦ x * w) '' interior W₀ := by
        ext z
        simp only [Set.mem_mul, Set.mem_iUnion, Set.mem_image]
        constructor
        · rintro ⟨x, hx, w, hw, rfl⟩; exact ⟨x, hx, w, hw, rfl⟩
        · rintro ⟨x, hx, w, hw, rfl⟩; exact ⟨x, hx, w, hw, rfl⟩
      rw [heq]
      exact isOpen_biUnion fun x _ ↦ (Homeomorph.mulLeft x).isOpenMap _ isOpen_interior
    have hsub : U₁ * interior W₀ ⊆ U₂ := Set.mul_subset_mul_left interior_subset
    have hU₁_sub : U₁ ⊆ U₁ * interior W₀ := fun x hx ↦ by
      simpa using Set.mul_mem_mul hx (mem_interior_iff_mem_nhds.mpr hW₀_nhds)
    exact hU₁_sub.trans (interior_maximal hsub hopen)
  have hU₂_nhds : U₂ ∈ 𝓝 (1 : G) :=
    Filter.mem_of_superset hU₁_nhds (hU₁_intU₂.trans interior_subset)
  -- Build a decreasing compact neighborhood basis `V : ℕ → Set G` of `𝓝 1`.
  obtain ⟨B, hB_basis, _⟩ := Filter.exists_antitone_basis (𝓝 (1 : G))
  have hC_ex : ∀ n : ℕ, ∃ C : Set G, IsCompact C ∧ C ∈ 𝓝 (1 : G) ∧ C ⊆ B n := fun n ↦ by
    obtain ⟨C, hC_comp, hC_nhds, _, hC_sub⟩ :=
      exists_compact_symm_nhds_one_pow_subset (hB_basis.mem_of_mem trivial) 1
    exact ⟨C, hC_comp, hC_nhds, by simpa [setPow_one] using hC_sub⟩
  choose C hC_comp hC_nhds hC_sub using hC_ex
  let V : ℕ → Set G := fun n ↦ ⋂ k ∈ Finset.range (n + 1), C k
  have hV_anti : Antitone V := fun m n hmn x hx ↦ by
    simp only [V, Set.mem_iInter] at hx ⊢
    intro k hk
    exact hx k (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk)
      (Nat.add_le_add_right hmn 1)))
  have hV_nhds : ∀ n, V n ∈ 𝓝 (1 : G) := fun n ↦
    (Filter.biInter_finset_mem (Finset.range (n + 1))).mpr fun k _ ↦ hC_nhds k
  have hV_comp : ∀ n, IsCompact (V n) := fun n ↦ by
    have hcl : IsClosed (V n) :=
      isClosed_biInter fun k _ ↦ (hC_comp k).isClosed
    have hsub : V n ⊆ C 0 := fun x hx ↦
      (Set.mem_iInter₂.mp hx) 0 (Finset.mem_range.mpr (Nat.succ_pos n))
    exact (hC_comp 0).of_isClosed_subset hcl hsub
  have hV_basis : (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True) V := by
    refine ⟨fun S ↦ ⟨fun hS ↦ ?_, fun ⟨n, _, hnS⟩ ↦ Filter.mem_of_superset (hV_nhds n) hnS⟩⟩
    obtain ⟨n, -, hnS⟩ := hB_basis.mem_iff.mp hS
    refine ⟨n, trivial, fun x hx ↦ hnS (hC_sub n ?_)⟩
    exact (Set.mem_iInter₂.mp hx) n (Finset.mem_range.mpr (Nat.lt_succ_self n))
  -- Step 1: Apply Sub-Theorem A to `U₁` along `idx = id` to obtain compact subgroup `K₁ ⊆ U₁`.
  obtain ⟨a₁, ha₁_spec, φ₁, K₁, hφ₁_mono, hK₁_comp, hK₁_sub, ⟨y₁, hy₁_mem, hy₁_notint⟩,
      hK₁_approx, hK₁_open⟩ :=
    exists_subseq_compact_subgroup_escape_limit hV_anti hV_basis hV_comp hU₁_comp hU₁_nhds
      strictMono_id (fun j ↦ hnot (V j) (hV_nhds j))
  have _ : CompactSpace K₁ := hK₁_comp
  have hy₁_ne : (⟨y₁, hy₁_mem⟩ : K₁) ≠ 1 := fun h1 ↦ by
    have hy1 : y₁ = 1 := congr_arg Subtype.val h1
    exact hy₁_notint (hy1 ▸ mem_interior_iff_mem_nhds.mpr hU₁_nhds)
  -- Step 2: By Peter–Weyl on `K₁`, pick a finite-dimensional real representation `π`
  -- with `π y₁ ≠ 1`.
  obtain ⟨d, π, hπ_cont, hπ_ne⟩ :=
    TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℝ) (⟨y₁, hy₁_mem⟩ : K₁) 1 hy₁_ne
  rw [map_one] at hπ_ne
  -- Step 3: By operator-norm NSS, some power `x₀ = y₁ ^ k ∈ K₁` has `‖π x₀ - 1‖ > 1 / 4`.
  have hex_k : ∃ k : ℕ, (1 : ℝ) / 4 < ‖(π ⟨y₁, hy₁_mem⟩) ^ k - 1‖ := by
    by_contra hall
    push Not at hall
    exact hπ_ne (eq_one_of_norm_pow_sub_one_le hall)
  obtain ⟨k₀, hk₀⟩ := hex_k
  let x₀ : K₁ := ⟨y₁, hy₁_mem⟩ ^ k₀
  have hx₀_norm : (1 : ℝ) / 4 < ‖π x₀ - 1‖ := by
    rw [show π x₀ = (π ⟨y₁, hy₁_mem⟩) ^ k₀ from map_pow π ⟨y₁, hy₁_mem⟩ k₀]
    exact hk₀
  -- Step 4: Extend `π` continuously from closed `K₁` to `G` via Tietze extension.
  have _ : NormalSpace G := by
    let _ : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
    infer_instance
  have hK₁_comp_set : IsCompact (K₁ : Set G) := isCompact_iff_compactSpace.mpr hK₁_comp
  obtain ⟨πext, hπext_cont, hπext_eq⟩ :=
    exists_continuous_extension_clm hK₁_comp_set.isClosed hπ_cont
  -- Step 5: Define the compact neighborhood `U_* := {g ∈ U₂ | ‖πext g - 1‖ ≤ 1 / 4}`.
  let Ustar : Set G := {g ∈ U₂ | ‖πext g - 1‖ ≤ (1 : ℝ) / 4}
  have hUstar_closed : IsClosed Ustar :=
    hU₂_comp.isClosed.inter (isClosed_le (hπext_cont.sub continuous_const).norm continuous_const)
  have hUstar_comp : IsCompact Ustar :=
    hU₂_comp.of_isClosed_subset hUstar_closed (fun _ hg ↦ hg.1)
  have hUstar_open_sub : interior U₂ ∩ {g : G | ‖πext g - 1‖ < (1 : ℝ) / 4} ⊆ Ustar :=
    fun _ hg ↦ ⟨interior_subset hg.1, hg.2.le⟩
  have hUstar_open : IsOpen (interior U₂ ∩ {g : G | ‖πext g - 1‖ < (1 : ℝ) / 4}) :=
    isOpen_interior.inter (isOpen_lt (hπext_cont.sub continuous_const).norm continuous_const)
  have hUstar_nhds : Ustar ∈ 𝓝 (1 : G) := by
    refine Filter.mem_of_superset (hUstar_open.mem_nhds ⟨?_, ?_⟩) hUstar_open_sub
    · exact mem_interior_iff_mem_nhds.mpr hU₂_nhds
    · have h1 : πext 1 = 1 := (hπext_eq 1 K₁.one_mem).trans (map_one π)
      simp [h1]
  -- Step 6: Eventually `E₁ l` escapes `Ustar` (approximating `x₀` where `‖πext x₀ - 1‖ > 1/4`).
  obtain ⟨xseq, hxseq_mem, hxseq_tend⟩ := hK₁_approx x₀.val x₀.property
  have hx₀_ext : (1 : ℝ) / 4 < ‖πext x₀.val - 1‖ := by
    rwa [hπext_eq x₀.val x₀.property]
  have hnorm_ev : ∀ᶠ l in atTop, (1 : ℝ) / 4 < ‖πext (xseq l) - 1‖ :=
    ((hπext_cont.sub continuous_const).norm.tendsto x₀.val |>.comp hxseq_tend).eventually
      (Ioi_mem_nhds hx₀_ext)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hnorm_ev
  have hE₁_not_Ustar : ∀ j : ℕ,
      ¬ setPow (smallPowSet (V (φ₁ (j + L₀)))) (a₁ (φ₁ (j + L₀))) ⊆ Ustar := fun j hsub ↦ by
    have hmem : xseq (j + L₀) ∈ Ustar := hsub (hxseq_mem (j + L₀))
    linarith [hmem.2, hL₀ (j + L₀) (Nat.le_add_left L₀ j)]
  have hclos_not_Ustar : ∀ j : ℕ,
      ¬ (Subgroup.closure (smallPowSet (V (φ₁ (j + L₀)))) : Set G) ⊆ Ustar := fun j hsub ↦ by
    apply hE₁_not_Ustar j
    have hpow_sub : ∀ n : ℕ, setPow (smallPowSet (V (φ₁ (j + L₀)))) n ⊆
        (Subgroup.closure (smallPowSet (V (φ₁ (j + L₀)))) : Set G) := fun n ↦ by
      induction n with
      | zero =>
          intro x hx
          simp only [setPow_zero, mem_singleton_iff] at hx
          subst hx
          exact Subgroup.one_mem _
      | succ n ih =>
          intro x hx
          rcases Set.mem_mul.mp hx with ⟨a, ha, b, hb, rfl⟩
          exact Subgroup.mul_mem _ (ih ha) (Subgroup.subset_closure hb)
    exact (hpow_sub _).trans hsub
  -- Step 7: Apply Sub-Theorem A to `Ustar` along `idx₂ j = φ₁ (j + L₀)`.
  let idx₂ : ℕ → ℕ := fun j ↦ φ₁ (j + L₀)
  have hidx₂_mono : StrictMono idx₂ := fun _ _ h ↦ hφ₁_mono (Nat.add_lt_add_right h L₀)
  obtain ⟨a₂, ha₂_spec, φ₂, K₂, hφ₂_mono, hK₂_comp, hK₂_sub, ⟨y₂, hy₂_mem, hy₂_notint⟩,
      hK₂_approx, _⟩ :=
    exists_subseq_compact_subgroup_escape_limit hV_anti hV_basis hV_comp hUstar_comp hUstar_nhds
      hidx₂_mono hclos_not_Ustar
  -- Step 8: Monotonicity `K₂ ≤ K₁`, because `a₂ j ≤ a₁ (idx₂ j)` so `E₂ j ⊆ E₁ (j + L₀)`.
  have ha₂_le : ∀ j : ℕ, a₂ j ≤ a₁ (idx₂ j) := fun j ↦ by
    by_contra hlt
    push Not at hlt
    exact hE₁_not_Ustar j ((ha₂_spec j).2.2 (a₁ (idx₂ j)) hlt)
  have hK₂_le_K₁ : K₂ ≤ K₁ := by
    intro x hx
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := hK₂_approx x hx
    have hseq_E₁ : ∀ l, seq l ∈ setPow (smallPowSet (V (φ₁ (φ₂ l + L₀))))
        (a₁ (φ₁ (φ₂ l + L₀))) := fun l ↦
      setPow_mono_le (one_mem_smallPowSet (mem_of_mem_nhds (hV_nhds _))) (ha₂_le (φ₂ l))
        (hseq_mem l)
    by_contra hxK₁
    have hdisj : Disjoint (𝓝ˢ (K₁ : Set G)) (𝓝 x) := hK₁_comp_set.disjoint_nhdsSet_nhds hxK₁
    rw [Filter.disjoint_iff] at hdisj
    obtain ⟨S₁, hS₁_nhds, S₂, hS₂_nhds, hS_disj⟩ := hdisj
    obtain ⟨O₁, hO₁_open, hK₁_O₁, hO₁_sub⟩ := mem_nhdsSet_iff_exists.mp hS₁_nhds
    have h1_ev : ∀ᶠ l in atTop, setPow (smallPowSet (V (φ₁ (φ₂ l + L₀))))
        (a₁ (φ₁ (φ₂ l + L₀))) ⊆ O₁ :=
      ((tendsto_add_atTop_nat L₀).comp hφ₂_mono.tendsto_atTop).eventually
        (hK₁_open O₁ hO₁_open hK₁_O₁)
    have h2_ev : ∀ᶠ l in atTop, seq l ∈ S₂ := hseq_tend.eventually hS₂_nhds
    obtain ⟨l, hl1, hl2⟩ := (h1_ev.and h2_ev).exists
    exact Set.disjoint_left.mp hS_disj (hO₁_sub (hl1 (hseq_E₁ l))) hl2
  -- Step 9: For every `k ∈ K₂`, `π ⟨k, _⟩ = 1` by operator-norm NSS,
  -- contradicting `y₂ ∉ interior Ustar`.
  have hπ_triv : ∀ k (hk : k ∈ K₂), π ⟨k, hK₂_le_K₁ hk⟩ = 1 := fun k hk ↦ by
    refine eq_one_of_norm_pow_sub_one_le fun m ↦ ?_
    have hpow_mem : k ^ m ∈ K₂ := K₂.pow_mem hk m
    have hUstar_mem : k ^ m ∈ Ustar := hK₂_sub hpow_mem
    have heq : (π ⟨k, hK₂_le_K₁ hk⟩) ^ m = πext (k ^ m) := by
      rw [← map_pow]
      exact (hπext_eq (k ^ m) (hK₂_le_K₁ hpow_mem)).symm
    rw [heq]
    exact hUstar_mem.2
  have hy₂_pi : πext y₂ = 1 := by
    rw [hπext_eq y₂ (hK₂_le_K₁ hy₂_mem), hπ_triv y₂ hy₂_mem]
  have hy₂_intU₂ : y₂ ∈ interior U₂ := hU₁_intU₂ (hK₁_sub (hK₂_le_K₁ hy₂_mem))
  have hy₂_in : y₂ ∈ interior U₂ ∩ {g : G | ‖πext g - 1‖ < (1 : ℝ) / 4} :=
    ⟨hy₂_intU₂, by simp [hy₂_pi]⟩
  exact hy₂_notint (interior_maximal hUstar_open_sub hUstar_open hy₂_in)

end YamabeTrapping

section LocalAndGlobalYamabe

/-- **Local Yamabe theorem**: in any metrizable second-countable locally compact Hausdorff group
`G`, every identity neighborhood `U₀ ∈ 𝓝 1` contains a compact subgroup `N` normalized by an open
subgroup `G'` together with an open neighborhood `W ⊇ N` such that every subgroup of `G` contained
in `W` lies inside `N`. -/
theorem exists_open_subgroup_local_nss_kernel {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MetrizableSpace G]
    [SecondCountableTopology G] {U₀ : Set G} (hU₀ : U₀ ∈ 𝓝 (1 : G)) :
    ∃ (G' : OpenSubgroup G) (N : Subgroup G) (W : Set G),
      CompactSpace N ∧ (N : Set G) ⊆ U₀ ∧ N ≤ G'.toSubgroup ∧
      (∀ g ∈ G', ∀ n ∈ N, g * n * g⁻¹ ∈ N) ∧
      IsOpen W ∧ (N : Set G) ⊆ W ∧ ∀ H : Subgroup G, (H : Set G) ⊆ W → H ≤ N := by
  obtain ⟨U₁, hU₁_comp, hU₁_nhds, _, hU₁_sub⟩ :=
    exists_compact_symm_nhds_one_pow_subset hU₀ 1
  rw [setPow_one] at hU₁_sub
  obtain ⟨V, hV_nhds, hV_trap⟩ := exists_nhds_one_subgroup_closure_small_subset hU₁_comp hU₁_nhds
  obtain ⟨V₀, hV₀_sub, hV₀_open, h1V₀⟩ := mem_nhds_iff.mp hV_nhds
  -- Compact subgroup `C := closure (Subgroup.closure (smallPowSet V₀)) ⊆ U₁`.
  let C : Subgroup G := (Subgroup.closure (smallPowSet V₀)).topologicalClosure
  have hC_sub_U₁ : (C : Set G) ⊆ U₁ := by
    have h1 : (Subgroup.closure (smallPowSet V₀) : Set G) ⊆ U₁ := fun x hx ↦
      hV_trap (Subgroup.closure_mono (smallPowSet_mono hV₀_sub) hx)
    exact closure_minimal h1 hU₁_comp.isClosed
  have hC_comp_set : IsCompact (C : Set G) :=
    hU₁_comp.of_isClosed_subset isClosed_closure hC_sub_U₁
  have _ : CompactSpace C := isCompact_iff_compactSpace.mp hC_comp_set
  -- Apply compact Peter–Weyl to `C` with the identity neighborhood `V₀ ∩ C`.
  have hV₀C_nhds : (Subtype.val ⁻¹' V₀ : Set C) ∈ 𝓝 (1 : C) :=
    (hV₀_open.preimage continuous_subtypeVal).mem_nhds h1V₀
  obtain ⟨NC, hNC_ker, hNC_sub⟩ :=
    peterWeyl_exists_isLieQuotientKernel_subset_nhds hV₀C_nhds
  have _ : NC.Normal := hNC_ker.normal
  have hCN_nss : HasNoSmallSubgroups (C ⧸ NC) :=
    hNC_ker.isFiniteDimRealLieGroup.hasNoSmallSubgroups
  obtain ⟨Wbar, hWbar_nhds, hWbar_nss⟩ := (hasNoSmallSubgroups_iff (C ⧸ NC)).mp hCN_nss
  obtain ⟨Obar, hObar_sub, hObar_open, h1Obar⟩ := mem_nhds_iff.mp hWbar_nhds
  let WC : Set C := QuotientGroup.mk ⁻¹' Obar
  have hWC_open : IsOpen WC := hObar_open.preimage QuotientGroup.continuous_mk
  obtain ⟨W₁, hW₁_open, hW₁_eq⟩ := isOpen_induced_iff.mp hWC_open
  let W : Set G := W₁ ∩ V₀
  have hW_open : IsOpen W := hW₁_open.inter hV₀_open
  let N : Subgroup G := NC.map C.subtype
  have hN_comp_set : IsCompact (N : Set G) := by
    have heq : (N : Set G) = Subtype.val '' (NC : Set C) := rfl
    rw [heq]
    exact (isCompact_iff_compactSpace.mpr hNC_ker.compactSpace).image continuous_subtypeVal
  have hN_comp : CompactSpace N := isCompact_iff_compactSpace.mp hN_comp_set
  have hN_sub_C : N ≤ C := fun x hx ↦ by
    rcases hx with ⟨c, _, rfl⟩
    exact c.property
  have hN_sub_U₀ : (N : Set G) ⊆ U₀ := fun x hx ↦ hU₁_sub (hC_sub_U₁ (hN_sub_C hx))
  have hN_sub_W : (N : Set G) ⊆ W := by
    rintro _ ⟨c, hcNC, rfl⟩
    refine ⟨?_, hNC_sub hcNC⟩
    have hcWC : c ∈ WC := by
      change QuotientGroup.mk c ∈ Obar
      rw [(QuotientGroup.eq_one_iff c).mpr hcNC]
      exact h1Obar
    rw [← hW₁_eq] at hcWC
    exact hcWC
  -- Every subgroup `H ≤ G` contained in `W` lies inside `N`.
  have hW_traps : ∀ H : Subgroup G, (H : Set G) ⊆ W → H ≤ N := by
    intro H hHW
    have hH_sub_C : H ≤ C := fun h hh ↦ by
      have hsmall : h ∈ smallPowSet V₀ := fun z ↦ (hHW (H.zpow_mem hh z)).2
      exact subset_closure (Subgroup.subset_closure hsmall)
    let HC : Subgroup C := H.comap C.subtype
    have hHC_sub_WC : (HC : Set C) ⊆ WC := fun c hc ↦ by
      rw [← hW₁_eq]
      exact (hHW hc).1
    let Q : Subgroup (C ⧸ NC) := HC.map (QuotientGroup.mk' NC)
    have hQ_sub : (Q : Set (C ⧸ NC)) ⊆ Wbar := by
      rintro _ ⟨c, hc, rfl⟩
      exact hObar_sub (hHC_sub_WC hc)
    have hQ_bot : Q = ⊥ := hWbar_nss Q hQ_sub
    intro h hh
    have hc_mem : (⟨h, hH_sub_C hh⟩ : C) ∈ HC := hh
    have hmk1 : (QuotientGroup.mk ⟨h, hH_sub_C hh⟩ : C ⧸ NC) = 1 := by
      have hq : QuotientGroup.mk ⟨h, hH_sub_C hh⟩ ∈ Q := ⟨⟨h, hH_sub_C hh⟩, hc_mem, rfl⟩
      rwa [hQ_bot, Subgroup.mem_bot] at hq
    exact ⟨⟨h, hH_sub_C hh⟩, (QuotientGroup.eq_one_iff _).mp hmk1, rfl⟩
  -- Normalize `N`: by generalized tube lemma, an open symmetric neighborhood `M`
  -- conjugates `N` into `W`.
  have hcont_conj : Continuous (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) :=
    (continuous_fst.mul continuous_snd).mul (continuous_inv.comp continuous_fst)
  have htube_sub : {(1 : G)} ×ˢ (N : Set G) ⊆
      (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) ⁻¹' W := by
    rintro ⟨a, n⟩ ⟨ha, hn⟩
    simp only [mem_singleton_iff] at ha
    subst ha
    simpa [mem_preimage] using hN_sub_W hn
  obtain ⟨M₀, _, hM₀_open, _, h1M₀, hN_sub, hM₀_conj⟩ :=
    generalized_tube_lemma isCompact_singleton hN_comp_set (hW_open.preimage hcont_conj) htube_sub
  let M : Set G := M₀ ∩ M₀⁻¹
  have hM_open : IsOpen M := hM₀_open.inter hM₀_open.inv
  have h1M : (1 : G) ∈ M := ⟨h1M₀ rfl, by simpa using h1M₀ rfl⟩
  have hM_norm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N := fun m hm ↦ by
    let Hconj : Subgroup G :=
      { carrier := {x : G | m⁻¹ * x * m ∈ N}
        mul_mem' := fun {a b} ha hb ↦ by
          have hrew : m⁻¹ * (a * b) * m = (m⁻¹ * a * m) * (m⁻¹ * b * m) := by group
          simpa [hrew] using N.mul_mem ha hb
        one_mem' := by simp
        inv_mem' := fun {a} ha ↦ by
          have hrew : m⁻¹ * a⁻¹ * m = (m⁻¹ * a * m)⁻¹ := by group
          simpa [hrew] using N.inv_mem ha }
    have hHconj_W : (Hconj : Set G) ⊆ W := fun x hx ↦ by
      have h := hM₀_conj (Set.mk_mem_prod hm.1 (hN_sub hx))
      have hrew : m * (m⁻¹ * x * m) * m⁻¹ = x := by group
      simpa [hrew] using h
    have hle : Hconj ≤ N := hW_traps Hconj hHconj_W
    intro n hn
    apply hle
    change m⁻¹ * (m * n * m⁻¹) * m ∈ N
    simpa [mul_assoc] using hn
  -- Open normalizer subgroup `G'` of `N`.
  let G'_sub : Subgroup G :=
    { carrier := {g : G | ∀ n ∈ N, g * n * g⁻¹ ∈ N ∧ g⁻¹ * n * g ∈ N}
      mul_mem' := fun {a b} ha hb n hn ↦ by
        refine ⟨?_, ?_⟩
        · have hrew : a * b * n * (a * b)⁻¹ = a * (b * n * b⁻¹) * a⁻¹ := by group
          rw [hrew]
          exact (ha _ (hb n hn).1).1
        · have hrew : (a * b)⁻¹ * n * (a * b) = b⁻¹ * (a⁻¹ * n * a) * b := by group
          rw [hrew]
          exact (hb _ (ha n hn).2).2
      one_mem' := fun n hn ↦ by simpa using hn
      inv_mem' := fun {a} ha n hn ↦ by
        simpa [inv_inv] using And.symm (ha n hn) }
  have hM_sub_G' : M ⊆ (G'_sub : Set G) := fun m hm n hn ↦
    ⟨hM_norm m hm n hn, by
      have hminv : m⁻¹ ∈ M := ⟨hm.2, by simpa using hm.1⟩
      simpa [inv_inv] using hM_norm m⁻¹ hminv n hn⟩
  have hG'_open : IsOpen (G'_sub : Set G) := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hmem : (fun x ↦ g * x) '' M ∈ 𝓝 g := by
      have hmap := (Homeomorph.mulLeft g).map_nhds_eq (1 : G)
      simp only [Homeomorph.coe_mulLeft, mul_one] at hmap
      rw [← hmap]
      exact Filter.image_mem_map (hM_open.mem_nhds h1M)
    refine Filter.mem_of_superset hmem ?_
    rintro _ ⟨m, hm, rfl⟩
    exact G'_sub.mul_mem hg (hM_sub_G' hm)
  let G' : OpenSubgroup G := ⟨G'_sub, hG'_open⟩
  have hN_le_G' : N ≤ G'.toSubgroup := fun x hx n hn ↦
    ⟨N.mul_mem (N.mul_mem hx hn) (N.inv_mem hx),
      N.mul_mem (N.mul_mem (N.inv_mem hx) hn) hx⟩
  exact ⟨G', N, W, hN_comp, hN_sub_U₀, hN_le_G', fun g hg n hn ↦ (hg n hn).1,
    hW_open, hN_sub_W, hW_traps⟩

/-- **Global Yamabe approximation for metrizable second-countable almost-connected groups**:
every identity neighborhood contains a compact normal Lie-quotient kernel. -/
theorem exists_isLieQuotientKernel_subset_nhds_of_metrizable {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MetrizableSpace G] [SecondCountableTopology G] (hAC : IsAlmostConnected G)
    {U₀ : Set G} (hU₀ : U₀ ∈ 𝓝 (1 : G)) :
    ∃ N : Subgroup G, N.IsLieQuotientKernel ∧ (N : Set G) ⊆ U₀ := by
  obtain ⟨G', N', W, hN'_comp, hN'_sub_U₀, hN'_le_G', hG'_norm, hW_open, hN'_sub_W, hW_traps⟩ :=
    exists_open_subgroup_local_nss_kernel hU₀
  -- Finite coset transversal `S : Finset G` with `1 ∈ S` and `∀ g, ∃ s ∈ S, s⁻¹ * g ∈ G'`.
  have hG0_le : Subgroup.connectedComponentOfOne G ≤ G'.toSubgroup := by
    have hclopen : IsClopen (G' : Set G) := ⟨G'.isClosed, G'.isOpen⟩
    intro g hg
    exact isPreconnected_connectedComponent.subset_isClopen hclopen ⟨1, mem_connectedComponent,
      G'.one_mem⟩ hg
  have _ : CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G) :=
    (isAlmostConnected_iff G).mp hAC
  let π₀ : G → G ⧸ Subgroup.connectedComponentOfOne G := QuotientGroup.mk
  have hcov : (Set.univ : Set (G ⧸ Subgroup.connectedComponentOfOne G)) ⊆
      ⋃ g : G, π₀ '' ((fun x ↦ g * x) '' (G' : Set G)) := by
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Set.mem_iUnion.mpr ⟨g, g, ⟨1, G'.one_mem, mul_one g⟩, rfl⟩
  obtain ⟨S₀, hS₀⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G ↦ π₀ '' ((fun x ↦ g * x) '' (G' : Set G)))
    (fun g ↦ QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulLeft g).isOpenMap _ G'.isOpen)) hcov
  classical
  let S : Finset G := insert (1 : G) S₀
  have h1S : (1 : G) ∈ S := Finset.mem_insert_self 1 S₀
  have hS_cover : ∀ g : G, ∃ s ∈ S, s⁻¹ * g ∈ G' := fun g ↦ by
    obtain ⟨s, hs₀, y, ⟨h, hhG', rfl⟩, hyq⟩ := Set.mem_iUnion₂.mp (hS₀ (Set.mem_univ (π₀ g)))
    have hcomp : (s * h)⁻¹ * g ∈ Subgroup.connectedComponentOfOne G := QuotientGroup.eq.mp hyq
    have hmem : s⁻¹ * g ∈ G' := by
      have hrew : s⁻¹ * g = h * ((s * h)⁻¹ * g) := by group
      rw [hrew]
      exact G'.mul_mem hhG' (hG0_le hcomp)
    exact ⟨s, Finset.mem_insert_of_mem hs₀, hmem⟩
  -- Open normal subgroup `G'' = ⋂_{s ∈ S} s G' s⁻¹`.
  let G'' : Subgroup G :=
    { carrier := {x : G | ∀ s ∈ S, s⁻¹ * x * s ∈ G'}
      mul_mem' := fun {a b} ha hb s hs ↦ by
        have hrew : s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) := by group
        rw [hrew]
        exact G'.mul_mem (ha s hs) (hb s hs)
      one_mem' := fun s _ ↦ by simp
      inv_mem' := fun {a} ha s hs ↦ by
        have hrew : s⁻¹ * a⁻¹ * s = (s⁻¹ * a * s)⁻¹ := by group
        rw [hrew]
        exact G'.inv_mem (ha s hs) }
  have hG''_open : IsOpen (G'' : Set G) := by
    have heq : (G'' : Set G) = ⋂ s ∈ S, (fun x : G ↦ s⁻¹ * x * s) ⁻¹' (G' : Set G) := by
      ext x; simp [G'']
    rw [heq]
    exact isOpen_biInter_finset fun s _ ↦
      G'.isOpen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hG''_norm : G''.Normal := ⟨fun x hx g s hs ↦ by
    obtain ⟨t, htS, hth⟩ := hS_cover (g⁻¹ * s)
    let h := t⁻¹ * (g⁻¹ * s)
    have hh : h ∈ G' := hth
    have hrew : s⁻¹ * (g * x * g⁻¹) * s = h⁻¹ * (t⁻¹ * x * t) * h := by
      simp only [h]; group
    rw [hrew]
    exact G'.mul_mem (G'.mul_mem (G'.inv_mem hh) (hx t htS)) hh⟩
  -- Compact normal subgroup `N = ⋂_{s ∈ S} s (N' ∩ G'') s⁻¹`.
  let N : Subgroup G :=
    { carrier := {x : G | ∀ s ∈ S, s⁻¹ * x * s ∈ N' ∧ s⁻¹ * x * s ∈ G''}
      mul_mem' := fun {a b} ha hb s hs ↦ by
        have hrew : s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) := by group
        rw [hrew]
        exact ⟨N'.mul_mem (ha s hs).1 (hb s hs).1, G''.mul_mem (ha s hs).2 (hb s hs).2⟩
      one_mem' := fun s _ ↦ by simp
      inv_mem' := fun {a} ha s hs ↦ by
        have hrew : s⁻¹ * a⁻¹ * s = (s⁻¹ * a * s)⁻¹ := by group
        rw [hrew]
        exact ⟨N'.inv_mem (ha s hs).1, G''.inv_mem (ha s hs).2⟩ }
  have hN_norm : N.Normal := ⟨fun x hx g s hs ↦ by
    obtain ⟨t, htS, hth⟩ := hS_cover (g⁻¹ * s)
    let h := t⁻¹ * (g⁻¹ * s)
    have hh : h ∈ G' := hth
    have hrew : s⁻¹ * (g * x * g⁻¹) * s = h⁻¹ * (t⁻¹ * x * t) * h := by
      simp only [h]; group
    rw [hrew]
    refine ⟨?_, ?_⟩
    · have h1 := hG'_norm h⁻¹ (G'.inv_mem hh) (t⁻¹ * x * t) (hx t htS).1
      simpa [inv_inv] using h1
    · have h1 := hG''_norm.conj_mem (t⁻¹ * x * t) (hx t htS).2 h⁻¹
      simpa [inv_inv] using h1⟩
  have hN_le_N' : N ≤ N' := fun x hx ↦ by simpa using (hx 1 h1S).1
  have hN_le_G'' : N ≤ G'' := fun x hx ↦ by simpa using (hx 1 h1S).2
  have hN'_comp_set : IsCompact (N' : Set G) := isCompact_iff_compactSpace.mpr hN'_comp
  have hG''_closed : IsClosed (G'' : Set G) := G''.isClosed_of_isOpen hG''_open
  have hN_closed : IsClosed (N : Set G) := by
    have heq : (N : Set G) =
        ⋂ s ∈ S, (fun x : G ↦ s⁻¹ * x * s) ⁻¹' ((N' : Set G) ∩ (G'' : Set G)) := by
      ext x; simp [N]
    rw [heq]
    exact isClosed_biInter fun s _ ↦
      (hN'_comp_set.isClosed.inter hG''_closed).preimage
        ((continuous_const.mul continuous_id).mul continuous_const)
  have hN_comp_set : IsCompact (N : Set G) :=
    hN'_comp_set.of_isClosed_subset hN_closed hN_le_N'
  have hN_comp : CompactSpace N := isCompact_iff_compactSpace.mp hN_comp_set
  have hN_sub_U₀ : (N : Set G) ⊆ U₀ := fun x hx ↦ hN'_sub_U₀ (hN_le_N' hx)
  -- Open neighborhood `Wfin` of `N` trapping every subgroup of `G` inside `N`.
  let Wfin : Set G := (G'' : Set G) ∩ ⋂ s ∈ S, (fun x : G ↦ s⁻¹ * x * s) ⁻¹' W
  have hWfin_open : IsOpen Wfin :=
    hG''_open.inter (isOpen_biInter_finset fun s _ ↦
      hW_open.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  have hN_sub_Wfin : (N : Set G) ⊆ Wfin := fun x hx ↦
    ⟨hN_le_G'' hx, Set.mem_iInter₂.mpr fun s hs ↦ hN'_sub_W (hx s hs).1⟩
  have hWfin_traps : ∀ H : Subgroup G, (H : Set G) ⊆ Wfin → H ≤ N := by
    intro H hHW x hx s hs
    have hH_G'' : H ≤ G'' := fun y hy ↦ (hHW hy).1
    let Hs : Subgroup G :=
      { carrier := {y : G | s * y * s⁻¹ ∈ H}
        mul_mem' := fun {a b} ha hb ↦ by
          change s * (a * b) * s⁻¹ ∈ H
          have hrew : s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group
          rw [hrew]
          exact H.mul_mem ha hb
        one_mem' := by simp
        inv_mem' := fun {a} ha ↦ by
          change s * a⁻¹ * s⁻¹ ∈ H
          have hrew : s * a⁻¹ * s⁻¹ = (s * a * s⁻¹)⁻¹ := by group
          rw [hrew]
          exact H.inv_mem ha }
    have hHs_W : (Hs : Set G) ⊆ W := fun y hy ↦ by
      have h := Set.mem_iInter₂.mp (hHW hy).2 s hs
      have hrew : s⁻¹ * (s * y * s⁻¹) * s = y := by group
      simpa [hrew] using h
    have hHs_le : Hs ≤ N' := hW_traps Hs hHs_W
    refine ⟨hHs_le (by change s * (s⁻¹ * x * s) * s⁻¹ ∈ H; simpa [mul_assoc] using hx), ?_⟩
    have h1 := hG''_norm.conj_mem x (hH_G'' hx) s⁻¹
    simpa [inv_inv] using h1
  -- Deduce `HasNoSmallSubgroups (G ⧸ N)` via tube lemma on `{1} × N ⊆ mul⁻¹(Wfin)`.
  have _ : N.Normal := hN_norm
  have _ : IsClosed (N : Set G) := hN_closed
  have htube : {(1 : G)} ×ˢ (N : Set G) ⊆ (fun p : G × G ↦ p.1 * p.2) ⁻¹' Wfin := by
    rintro ⟨a, n⟩ ⟨ha, hn⟩
    simp only [mem_singleton_iff] at ha
    subst ha
    simpa [mem_preimage] using hN_sub_Wfin hn
  obtain ⟨O, _, hO_open, _, h1O, hN_sub_O, hO_mul⟩ :=
    generalized_tube_lemma isCompact_singleton hN_comp_set
      (hWfin_open.preimage continuous_mul) htube
  have hQN_nss : HasNoSmallSubgroups (G ⧸ N) := by
    rw [hasNoSmallSubgroups_iff]
    refine ⟨QuotientGroup.mk '' O, ?_, fun Q hQ ↦ ?_⟩
    · have h1 : (QuotientGroup.mk (1 : G) : G ⧸ N) = 1 := rfl
      rw [← h1]
      exact QuotientGroup.isOpenMap_coe.image_mem_nhds (hO_open.mem_nhds (h1O rfl))
    · let H : Subgroup G := Q.comap (QuotientGroup.mk' N)
      have hH_Wfin : (H : Set G) ⊆ Wfin := fun g hg ↦ by
        obtain ⟨a, haO, hag⟩ := hQ hg
        have han : a⁻¹ * g ∈ N := QuotientGroup.eq.mp hag
        have h := hO_mul (Set.mk_mem_prod haO (hN_sub_O han))
        have hrew : a * (a⁻¹ * g) = g := by group
        simpa [hrew] using h
      have hH_le : H ≤ N := hWfin_traps H hH_Wfin
      rw [eq_bot_iff]
      intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      exact hH_le hq
  have _ : LocallyCompactSpace (G ⧸ N) :=
    (IsOpenQuotientMap.mk QuotientGroup.mk_surjective QuotientGroup.continuous_mk
      QuotientGroup.isOpenMap_coe).locallyCompactSpace
  have hLie : IsFiniteDimRealLieGroup (G ⧸ N) :=
    isFiniteDimRealLieGroup_of_hasNoSmallSubgroups hQN_nss
  exact ⟨N, ⟨hN_comp, hN_norm, hLie⟩, hN_sub_U₀⟩

/-- **Gleason–Yamabe Structure Theorem**: every almost-connected locally compact Hausdorff
topological group `G` admits a projective Lie approximation tower (`AdmitsLieApproximation G`). -/
theorem gleason_yamabe_admitsLieApproximation_proof {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (hAC : IsAlmostConnected G) :
    AdmitsLieApproximation G := by
  refine admitsLieApproximation_of_forall_exists_isLieQuotientKernel fun U hU ↦ ?_
  have _ : SigmaCompactSpace G := sigmaCompactSpace_of_isAlmostConnected hAC
  obtain ⟨U₀, _, hU₀_nhds, _, hU₀_sq⟩ := exists_compact_symm_nhds_one_pow_subset hU 2
  rw [setPow_succ, setPow_one] at hU₀_sq
  obtain ⟨K, hK_comp, hK_norm, hK_sub, hMet, hSC, hLC, hT2⟩ :=
    exists_compact_normal_metrizable_quotient hU₀_nhds
  have _ : K.Normal := hK_norm
  have _ : MetrizableSpace (G ⧸ K) := hMet
  have _ : SecondCountableTopology (G ⧸ K) := hSC
  have _ : LocallyCompactSpace (G ⧸ K) := hLC
  have _ : T2Space (G ⧸ K) := hT2
  have hQ_ac : IsAlmostConnected (G ⧸ K) := isAlmostConnected_quotient K hAC
  have hUbar_nhds : (QuotientGroup.mk '' U₀ : Set (G ⧸ K)) ∈ 𝓝 (1 : G ⧸ K) := by
    have h1 : (QuotientGroup.mk (1 : G) : G ⧸ K) = 1 := rfl
    rw [← h1]
    exact QuotientGroup.isOpenMap_coe.image_mem_nhds hU₀_nhds
  obtain ⟨M, hM_ker, hM_sub⟩ :=
    exists_isLieQuotientKernel_subset_nhds_of_metrizable hQ_ac hUbar_nhds
  refine ⟨M.comap (QuotientGroup.mk' K),
    exists_isLieQuotientKernel_of_quotient hK_comp hM_ker, fun g hg ↦ ?_⟩
  obtain ⟨u, huU₀, hug⟩ := hM_sub hg
  have huk : u⁻¹ * g ∈ K := QuotientGroup.eq.mp hug
  have hrew : g = u * (u⁻¹ * g) := by group
  rw [hrew]
  exact hU₀_sq (Set.mul_mem_mul huU₀ (hK_sub huk))

end LocalAndGlobalYamabe

end TopologicalGroup
