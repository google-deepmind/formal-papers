module

public import PaperLib.Topology.Dimension.InductiveDimension
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.ZeroDimBaire.EllisPartition
import Mathlib.Logic.Equiv.Nat
import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Nowhere Locally Compact Polish Spaces, Alexandrov--Urysohn, and Pollard's Theorem

This module develops the topological theory of nowhere locally compact spaces, proves the
Alexandrov--Urysohn characterization of Baire space `ℕ → ℕ`, and establishes Pollard's homeomorphism
extension theorem (1970) under standard Lean axioms:

1. **Nowhere locally compact spaces**: `TopologicalSpace.NowhereLocallyCompactSpace X` asserts that
   no point of `X` admits a compact neighborhood (`∀ x {K}, IsCompact K → K ∉ 𝓝 x`), equivalently
   that every compact subset of `X` has empty interior. Permanence under homeomorphisms, open and
   clopen subspaces, and finite products, together with positive instances on `I → ℕ` for infinite
   `I` (in particular `ℕ → ℕ`) and negative witnesses on `ℕ → Bool` and `Unit → ℕ`, are established.
2. **Alexandrov--Urysohn characterization of Baire space**: a topological space `X` is homeomorphic
   to `ℕ → ℕ` if and only if `X` is nonempty, Polish, zero-dimensional, and nowhere locally compact,
   proved by iterating countable infinite clopen mesh splittings into a Lusin scheme.
3. **Pollard's homeomorphism extension theorem (1970)**: for nonempty, Polish, zero-dimensional,
   nowhere locally compact spaces `X` and `Y` and closed nowhere dense subsets `P ⊆ X` and `K ⊆ Y`,
   every homeomorphism `P ≃ₜ K` extends to a homeomorphism `X ≃ₜ Y`. Compact-subset corollaries on
   clopen subspaces of `ℕ → ℕ` and sharpness witnesses for `Nonempty` and `IsNowhereDense` complete
   the module.

## Main declarations

- `TopologicalSpace.NowhereLocallyCompactSpace`, `TopologicalSpace.nowhereLocallyCompactSpace_iff`,
  `TopologicalSpace.NowhereLocallyCompactSpace.interior_eq_empty_of_isCompact`,
  `TopologicalSpace.nowhereLocallyCompactSpace_iff_forall_isCompact_interior_eq_empty`,
  `IsCompact.isClosed_and_isNowhereDense`, `IsCompact.isNowhereDense`,
  `Homeomorph.nowhereLocallyCompactSpace`, `Homeomorph.nowhereLocallyCompactSpace_iff`,
  `IsOpen.nowhereLocallyCompactSpace`, `IsClopen.nowhereLocallyCompactSpace`,
  `TopologicalSpace.NowhereLocallyCompactSpace.prod_left`,
  `TopologicalSpace.NowhereLocallyCompactSpace.prod_right`,
  `TopologicalSpace.instNowhereLocallyCompactSpacePiNat`,
  `TopologicalSpace.not_nowhereLocallyCompactSpace_cantor`,
  `TopologicalSpace.not_nowhereLocallyCompactSpace_pi_unit_nat`.
- `TopologicalSpace.exists_nat_isClopen_partition_dist_lt`,
  `TopologicalSpace.nonempty_homeomorph_baire_of_nowhereLocallyCompactSpace`,
  `TopologicalSpace.nonempty_homeomorph_baire_iff`.
- `TopologicalSpace.pollard_homeomorph_extension`,
  `TopologicalSpace.pollard_homeomorph_extension_isCompact`,
  `PiNat.exists_homeomorph_clopen_extending_isCompact`,
  `PiNat.exists_homeomorph_extending_isCompact`,
  `TopologicalSpace.not_exists_homeomorph_extension_empty_baire`,
  `TopologicalSpace.not_exists_homeomorph_extension_univ_baire`.

## References

* A. Karassev, E. Shchepin, V. Valov, *On homogeneity of $\mathbb N^\tau$*, arXiv:2205.07105
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace Topology

universe u v

/-! ### 1. Nowhere locally compact spaces and permanence properties -/

namespace TopologicalSpace

/-- A topological space `X` is *nowhere locally compact* if no point `x : X` admits a compact
neighborhood in `X`. -/
class NowhereLocallyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every compact subset of `X` fails to be a neighborhood of any point. -/
  not_isCompact_mem_nhds : ∀ (x : X) {K : Set X}, IsCompact K → K ∉ 𝓝 x

/-- Unfolding characterization of `TopologicalSpace.NowhereLocallyCompactSpace`. -/
theorem nowhereLocallyCompactSpace_iff {X : Type*} [TopologicalSpace X] :
    NowhereLocallyCompactSpace X ↔ ∀ (x : X) {K : Set X}, IsCompact K → K ∉ 𝓝 x :=
  ⟨fun h ↦ h.not_isCompact_mem_nhds, fun h ↦ ⟨h⟩⟩

/-- In a nowhere locally compact space, every compact subset has empty interior. -/
theorem NowhereLocallyCompactSpace.interior_eq_empty_of_isCompact {X : Type*} [TopologicalSpace X]
    [NowhereLocallyCompactSpace X] {K : Set X} (hK : IsCompact K) :
    interior K = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx ↦
    NowhereLocallyCompactSpace.not_isCompact_mem_nhds x hK (mem_interior_iff_mem_nhds.mp hx)

/-- Unconditional interior characterization: `X` is nowhere locally compact if and only if every
compact subset of `X` has empty interior. -/
theorem nowhereLocallyCompactSpace_iff_forall_isCompact_interior_eq_empty {X : Type*}
    [TopologicalSpace X] :
    NowhereLocallyCompactSpace X ↔ ∀ {K : Set X}, IsCompact K → interior K = ∅ := by
  rw [nowhereLocallyCompactSpace_iff]
  refine ⟨fun h K hK ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦
    h x hK (mem_interior_iff_mem_nhds.mp hx), fun h x K hK hxK ↦ ?_⟩
  have hx : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hxK
  rw [h hK] at hx
  exact hx

end TopologicalSpace

/-- Every compact subset of a Hausdorff nowhere locally compact space is nowhere dense. -/
theorem IsCompact.isNowhereDense {X : Type*} [TopologicalSpace X] [T2Space X]
    [NowhereLocallyCompactSpace X] {K : Set X} (hK : IsCompact K) :
    IsNowhereDense K := by
  rw [IsNowhereDense, hK.isClosed.closure_eq]
  exact NowhereLocallyCompactSpace.interior_eq_empty_of_isCompact hK

/-- Every compact subset of a Hausdorff nowhere locally compact space is both closed and nowhere
dense. -/
theorem IsCompact.isClosed_and_isNowhereDense {X : Type*} [TopologicalSpace X] [T2Space X]
    [NowhereLocallyCompactSpace X] {K : Set X} (hK : IsCompact K) :
    IsClosed K ∧ IsNowhereDense K :=
  ⟨hK.isClosed, hK.isNowhereDense⟩

/-- Homeomorphisms transfer `NowhereLocallyCompactSpace` forward. -/
protected theorem Homeomorph.nowhereLocallyCompactSpace {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NowhereLocallyCompactSpace X] (e : X ≃ₜ Y) :
    NowhereLocallyCompactSpace Y where
  not_isCompact_mem_nhds y {K} hK hyK := by
    have hK' : IsCompact (e.symm '' K) := hK.image e.symm.continuous
    have hnhds : e.symm '' K ∈ 𝓝 (e.symm y) := by
      rw [e.symm.image_eq_preimage_symm, Homeomorph.symm_symm]
      have hyK' : K ∈ 𝓝 (e (e.symm y)) := by rwa [e.apply_symm_apply]
      exact e.continuous.continuousAt.preimage_mem_nhds hyK'
    exact NowhereLocallyCompactSpace.not_isCompact_mem_nhds (e.symm y) hK' hnhds

/-- `NowhereLocallyCompactSpace` is invariant under homeomorphisms. -/
protected theorem Homeomorph.nowhereLocallyCompactSpace_iff {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    NowhereLocallyCompactSpace X ↔ NowhereLocallyCompactSpace Y :=
  ⟨fun _ ↦ e.nowhereLocallyCompactSpace, fun _ ↦ e.symm.nowhereLocallyCompactSpace⟩

/-- Every open subspace of a nowhere locally compact space is nowhere locally compact. -/
theorem IsOpen.nowhereLocallyCompactSpace {X : Type*} [TopologicalSpace X]
    [NowhereLocallyCompactSpace X] {U : Set X} (hU : IsOpen U) :
    NowhereLocallyCompactSpace U where
  not_isCompact_mem_nhds x {K} hK hxK := by
    have hK' : IsCompact ((Subtype.val : U → X) '' K) := hK.image continuous_subtypeVal
    obtain ⟨W, hWK, hWo, hxW⟩ := mem_nhds_iff.mp hxK
    have hWo' : IsOpen ((Subtype.val : U → X) '' W) := hU.isOpenMap_subtypeVal W hWo
    have hnhds : (Subtype.val : U → X) '' K ∈ 𝓝 (x : X) :=
      Filter.mem_of_superset (hWo'.mem_nhds ⟨x, hxW, rfl⟩) (image_mono hWK)
    exact NowhereLocallyCompactSpace.not_isCompact_mem_nhds (x : X) hK' hnhds

/-- Every clopen subspace of a nowhere locally compact space is nowhere locally compact. -/
theorem IsClopen.nowhereLocallyCompactSpace {X : Type*} [TopologicalSpace X]
    [NowhereLocallyCompactSpace X] {U : Set X} (hU : IsClopen U) :
    NowhereLocallyCompactSpace U :=
  hU.isOpen.nowhereLocallyCompactSpace

namespace TopologicalSpace

/-- If `X` is nowhere locally compact, then `X × Y` is nowhere locally compact. -/
theorem NowhereLocallyCompactSpace.prod_left (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [NowhereLocallyCompactSpace X] :
    NowhereLocallyCompactSpace (X × Y) where
  not_isCompact_mem_nhds p {K} hK hpK := by
    obtain ⟨W, hWK, hWo, hpW⟩ := mem_nhds_iff.mp hpK
    have hK₁ : IsCompact (Prod.fst '' K) := hK.image continuous_fst
    have hW₁ : IsOpen (Prod.fst '' W) := isOpenMap_fst W hWo
    have hnhds : Prod.fst '' K ∈ 𝓝 p.1 :=
      Filter.mem_of_superset (hW₁.mem_nhds ⟨p, hpW, rfl⟩) (image_mono hWK)
    exact NowhereLocallyCompactSpace.not_isCompact_mem_nhds p.1 hK₁ hnhds

/-- If `Y` is nowhere locally compact, then `X × Y` is nowhere locally compact. -/
theorem NowhereLocallyCompactSpace.prod_right (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [NowhereLocallyCompactSpace Y] :
    NowhereLocallyCompactSpace (X × Y) :=
  let _ : NowhereLocallyCompactSpace (Y × X) := NowhereLocallyCompactSpace.prod_left Y X
  (Homeomorph.prodComm Y X).nowhereLocallyCompactSpace

/-- For any infinite index type `I`, the product `I → ℕ` of discrete copies of `ℕ` is nowhere
locally compact; in particular, Baire space `ℕ → ℕ` is nowhere locally compact. -/
instance instNowhereLocallyCompactSpacePiNat {I : Type*} [Infinite I] :
    NowhereLocallyCompactSpace (I → ℕ) where
  not_isCompact_mem_nhds x {K} hK hxK := by
    classical
    obtain ⟨V, hVK, hVo, hxV⟩ := mem_nhds_iff.mp hxK
    obtain ⟨F, u, huo, huV⟩ := isOpen_pi_iff.mp hVo x hxV
    obtain ⟨j, hjF⟩ := Infinite.exists_notMem_finset F
    have hproj_compact : IsCompact ((fun f : I → ℕ ↦ f j) '' K) :=
      hK.image (continuous_apply j)
    have hproj_univ : (fun f : I → ℕ ↦ f j) '' K = Set.univ := by
      refine eq_univ_of_forall fun n ↦ ?_
      refine ⟨Function.update x j n, hVK (huV fun i hiF ↦ ?_), Function.update_self j n x⟩
      have hij : i ≠ j := fun h ↦ hjF (h ▸ hiF)
      rw [Function.update_of_ne hij]
      exact (huo i hiF).2
    rw [hproj_univ] at hproj_compact
    exact Set.infinite_univ hproj_compact.finite_of_discrete

/-- Negative witness: Cantor space `ℕ → Bool` is compact and nonempty, hence not nowhere locally
compact. -/
theorem not_nowhereLocallyCompactSpace_cantor :
    ¬ NowhereLocallyCompactSpace (ℕ → Bool) := fun h ↦
  h.not_isCompact_mem_nhds (fun _ ↦ false) isCompact_univ Filter.univ_mem

/-- Negative witness: the finite power `Unit → ℕ` is discrete, hence locally compact and not
nowhere locally compact. -/
theorem not_nowhereLocallyCompactSpace_pi_unit_nat :
    ¬ NowhereLocallyCompactSpace (Unit → ℕ) := by
  intro h
  let x₀ : Unit → ℕ := fun _ ↦ 0
  have hopen : IsOpen ({x₀} : Set (Unit → ℕ)) := isOpen_discrete {x₀}
  exact h.not_isCompact_mem_nhds x₀ isCompact_singleton (hopen.mem_nhds rfl)

end TopologicalSpace

/-! ### 2. Clopen mesh splitting and the Alexandrov--Urysohn theorem -/

namespace TopologicalSpace

section LusinSchemeAndAlexandrovUrysohn

/-- Clopen mesh-splitting lemma: in a complete, separable, zero-dimensional, nowhere locally compact
metric space `X`, every nonempty clopen subset `U ⊆ X` splits, for every `ε > 0`, into a
`ℕ`-indexed pairwise-disjoint family of nonempty clopen subsets covering `U` with pairwise distance
strictly less than `ε`. -/
theorem exists_nat_isClopen_partition_dist_lt {X : Type u} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [ZeroDimensionalSpace X] [NowhereLocallyCompactSpace X]
    {U : Set X} (hU : IsClopen U) (hUne : U.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℕ → Set X,
      (∀ n, IsClopen (V n)) ∧
      (∀ n, (V n).Nonempty) ∧
      Pairwise (Disjoint on V) ∧
      (⋃ n, V n) = U ∧
      (∀ n, ∀ x ∈ V n, ∀ y ∈ V n, dist x y < ε) := by
  classical
  have hnot_comp : ¬ IsCompact U := fun hK ↦
    let ⟨x, hxU⟩ := hUne
    NowhereLocallyCompactSpace.not_isCompact_mem_nhds x hK (hU.isOpen.mem_nhds hxU)
  have hnot_tb : ¬ TotallyBounded U := fun htb ↦
    hnot_comp (isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, hU.isClosed.isComplete⟩)
  rw [Metric.totallyBounded_iff] at hnot_tb
  push Not at hnot_tb
  obtain ⟨ε₀, hε₀, hno_fin⟩ := hnot_tb
  let δ : ℝ := min (ε / 2) (ε₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hε₀)
  let _ : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  let _ : UltranormalSpace U := ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
  obtain ⟨J, O, _, hOc, hOne, hOdisj, hOcov, hObdd⟩ :=
    UltranormalSpace.exists_pairwiseDisjoint_isClopen_cover_of_metricSpace (X := U) hδ
  have hJ_cnt : Countable J :=
    hOdisj.countable_of_isOpen_disjoint (fun j ↦ (hOc j).isOpen) hOne
  have hJ_inf : Infinite J := by
    refine Infinite.mk fun hfin ↦ ?_
    choose p hp using fun j : J ↦ hOne j
    let t : Set X := Set.range fun j : J ↦ (p j : X)
    refine hno_fin t (@Set.finite_range _ _ _ hfin) fun x hxU ↦ ?_
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hOcov ▸ mem_univ (⟨x, hxU⟩ : U))
    refine mem_iUnion₂.mpr ⟨(p j : X), ⟨j, rfl⟩, ?_⟩
    have hd : dist (⟨x, hxU⟩ : U) (p j) ≤ δ :=
      (Metric.dist_le_diam_of_mem (hObdd j).1 hxj (hp j)).trans (hObdd j).2
    exact hd.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε₀))
  obtain ⟨e⟩ : Nonempty (ℕ ≃ J) := @nonempty_equiv_of_countable ℕ J _ _ hJ_cnt hJ_inf
  let V : ℕ → Set X := fun n ↦ (Subtype.val : U → X) '' O (e n)
  have hVc : ∀ n, IsClopen (V n) := fun n ↦
    ⟨hU.isClosed.isClosedMap_subtypeVal _ (hOc (e n)).isClosed,
      hU.isOpen.isOpenMap_subtypeVal _ (hOc (e n)).isOpen⟩
  refine ⟨V, hVc, fun n ↦ (hOne (e n)).image _, ?_, ?_, ?_⟩
  · intro m n hmn
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain rfl : a = b := Subtype.ext hab.symm
    exact Set.disjoint_left.mp (hOdisj (e.injective.ne hmn)) ha hb
  · refine Subset.antisymm (iUnion_subset fun n ↦ ?_) fun x hxU ↦ ?_
    · rintro _ ⟨a, _, rfl⟩
      exact a.property
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp (hOcov ▸ mem_univ (⟨x, hxU⟩ : U))
      refine mem_iUnion.mpr ⟨e.symm j, ⟨x, hxU⟩, ?_, rfl⟩
      simpa using hxj
  · rintro n _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hd : dist a b ≤ δ :=
      (Metric.dist_le_diam_of_mem (hObdd (e n)).1 ha hb).trans (hObdd (e n)).2
    exact hd.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

private lemma tendsto_one_div_succ_atTop_zero :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hN

/-- A partitioning clopen Lusin scheme `A : List ℕ → Set X` of vanishing diameter `≤ 1 / k` at depth
`k ≥ 1` on a complete metric space `X` induces a homeomorphism `(ℕ → ℕ) ≃ₜ X` mapping each branch
`α : ℕ → ℕ` into `⋂ k, A (PiNat.res α k)`. -/
private noncomputable def homeomorphOfClopenLusinScheme {X : Type u} [MetricSpace X]
    [CompleteSpace X] (A : List ℕ → Set X)
    (hroot : A [] = Set.univ)
    (hclopen : ∀ l, IsClopen (A l))
    (hne : ∀ l, (A l).Nonempty)
    (hpart : ∀ l, (⋃ n : ℕ, A (n :: l)) = A l)
    (hdisj : CantorScheme.Disjoint A)
    (hdiam : ∀ (l : List ℕ) (n : ℕ), ∀ x ∈ A (n :: l), ∀ y ∈ A (n :: l),
      dist x y < 1 / (l.length + 1 : ℝ)) :
    { e : (ℕ → ℕ) ≃ₜ X // ∀ (α : ℕ → ℕ) (k : ℕ), e α ∈ A (PiNat.res α k) } := by
  classical
  have hanti : CantorScheme.ClosureAntitone A := by
    refine CantorScheme.Antitone.closureAntitone (fun l n x hx ↦ ?_)
      fun l ↦ (hclopen l).isClosed
    rw [← hpart l]
    exact mem_iUnion.mpr ⟨n, hx⟩
  have hvandiam : CantorScheme.VanishingDiam A := fun α ↦ by
    have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_succ_atTop_zero
      rwa [ENNReal.ofReal_zero] at h
    have hshift :
        Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / (((k - 1 : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      refine ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp h0 ε hε
      exact ⟨N + 1, fun m hm ↦ hN (m - 1) (by omega)⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hshift (by simp) ?_
    rw [eventually_atTop]
    refine ⟨1, fun m (hm : 1 ≤ m) ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm 1 k, Nat.add_sub_cancel, PiNat.res_succ]
    refine Metric.ediam_le fun x hx y hy ↦ ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd := hdiam (PiNat.res α k) (α k) x hx y hy
    rw [PiNat.res_length] at hd
    exact hd.le
  have hdom_univ : (CantorScheme.inducedMap A).1 = Set.univ :=
    hanti.map_of_vanishingDiam hvandiam hne
  have hdom (α : ℕ → ℕ) : α ∈ (CantorScheme.inducedMap A).1 := hdom_univ ▸ mem_univ α
  let φ : (ℕ → ℕ) → X := fun α ↦ (CantorScheme.inducedMap A).2 ⟨α, hdom α⟩
  have hφ_mem (α : ℕ → ℕ) (k : ℕ) : φ α ∈ A (PiNat.res α k) :=
    CantorScheme.map_mem ⟨α, hdom α⟩ k
  have hφ_cont : Continuous φ :=
    hvandiam.map_continuous.comp (continuous_id.subtype_mk hdom)
  have hφ_inj : Injective φ := fun α β hαβ ↦
    congrArg Subtype.val (hdisj.map_injective hαβ)
  have hstep_ex : ∀ (l : List ℕ) (x : X), x ∈ A l → ∃ n : ℕ, x ∈ A (n :: l) := by
    intro l x hx
    rw [← hpart l] at hx
    exact mem_iUnion.mp hx
  let nextIdx (l : List ℕ) (x : A l) : ℕ := (hstep_ex l x.val x.property).choose
  have hnextIdx_mem (l : List ℕ) (x : A l) : x.val ∈ A (nextIdx l x :: l) :=
    (hstep_ex l x.val x.property).choose_spec
  let stepWord (x : X) : ∀ k : ℕ, { l : List ℕ // l.length = k ∧ x ∈ A l } := fun k ↦
    Nat.rec ⟨[], rfl, hroot ▸ mem_univ x⟩
      (fun _ prev ↦
        ⟨nextIdx prev.val ⟨x, prev.property.2⟩ :: prev.val,
          by simp [prev.property.1], hnextIdx_mem prev.val ⟨x, prev.property.2⟩⟩) k
  let ψ : X → (ℕ → ℕ) :=
    fun x k ↦ nextIdx (stepWord x k).val ⟨x, (stepWord x k).property.2⟩
  have hres_ψ (x : X) (k : ℕ) : PiNat.res (ψ x) k = (stepWord x k).val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [PiNat.res_succ, ih]
  have hx_mem_ψ (x : X) (k : ℕ) : x ∈ A (PiNat.res (ψ x) k) := by
    rw [hres_ψ]
    exact (stepWord x k).property.2
  have hφψ (x : X) : φ (ψ x) = x := by
    refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
    by_contra hpos
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_not_ge hpos)
    have h₁ : φ (ψ x) ∈ A (ψ x k :: PiNat.res (ψ x) k) := by
      simpa only [PiNat.res_succ] using hφ_mem (ψ x) (k + 1)
    have h₂ : x ∈ A (ψ x k :: PiNat.res (ψ x) k) := by
      simpa only [PiNat.res_succ] using hx_mem_ψ x (k + 1)
    have hd := hdiam (PiNat.res (ψ x) k) (ψ x k) (φ (ψ x)) h₁ x h₂
    rw [PiNat.res_length] at hd
    exact not_lt_of_ge hk.le hd
  have hψφ (α : ℕ → ℕ) : ψ (φ α) = α := hφ_inj (hφψ (φ α))
  have hφ_image_cyl (α : ℕ → ℕ) (k : ℕ) : φ '' PiNat.cylinder α k = A (PiNat.res α k) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨β, hβ, rfl⟩
      have hres_eq : PiNat.res β k = PiNat.res α k :=
        PiNat.res_eq_res.mpr fun i hi ↦ PiNat.mem_cylinder_iff.mp hβ i hi
      rw [← hres_eq]
      exact hφ_mem β k
    · intro x hx
      refine ⟨ψ x, ?_, hφψ x⟩
      have hres_eq : PiNat.res (ψ x) k = PiNat.res α k := by
        clear hφψ hψφ
        induction k with
        | zero => simp
        | succ k ih =>
          have hx_prev : x ∈ A (PiNat.res α k) := by
            rw [PiNat.res_succ] at hx
            exact hanti.antitone (PiNat.res α k) (α k) hx
          have ih' := ih hx_prev
          rw [PiNat.res_succ, PiNat.res_succ, ih']
          congr 1
          have hx₁ : x ∈ A (ψ x k :: PiNat.res α k) := by
            rw [← ih', ← PiNat.res_succ]
            exact hx_mem_ψ x (k + 1)
          have hx₂ : x ∈ A (α k :: PiNat.res α k) := by
            rwa [← PiNat.res_succ]
          by_contra hne_k
          exact Set.disjoint_left.mp (hdisj (PiNat.res α k) hne_k) hx₁ hx₂
      exact PiNat.mem_cylinder_iff.mpr fun i hi ↦ by
        have := congrArg (fun l : List ℕ ↦ l.reverse[i]?) hres_eq
        simpa [PiNat.reverse_res, hi] using this
  have hψ_cont : Continuous ψ := by
    refine continuous_def.mpr fun W hWo ↦ ?_
    rw [isOpen_iff_forall_mem_open]
    intro x hxW
    obtain ⟨V, ⟨α, k, rfl⟩, hψx_cyl, hVW⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ ℕ)).exists_subset_of_mem_open hxW hWo
    have hcyl_eq : PiNat.cylinder (ψ x) k = PiNat.cylinder α k :=
      PiNat.mem_cylinder_iff_eq.mp hψx_cyl
    refine ⟨A (PiNat.res (ψ x) k), ?_, (hclopen _).isOpen, hx_mem_ψ x k⟩
    intro y hy
    rw [← hφ_image_cyl (ψ x) k] at hy
    obtain ⟨β, hβ, rfl⟩ := hy
    rw [mem_preimage, hψφ β]
    exact hVW (hcyl_eq ▸ hβ)
  exact ⟨{
    toFun := φ
    invFun := ψ
    left_inv := hψφ
    right_inv := hφψ
    continuous_toFun := hφ_cont
    continuous_invFun := hψ_cont
  }, hφ_mem⟩

/-- **Alexandrov--Urysohn theorem** (reverse direction): every nonempty, Polish, zero-dimensional,
nowhere locally compact topological space `X` is homeomorphic to Baire space `ℕ → ℕ`. -/
theorem nonempty_homeomorph_baire_of_nowhereLocallyCompactSpace
    (X : Type u) [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X]
    [NowhereLocallyCompactSpace X] [Nonempty X] :
    Nonempty (X ≃ₜ (ℕ → ℕ)) := by
  classical
  let := upgradeIsCompletelyMetrizable X
  choose split hsplit_clopen hsplit_ne hsplit_disj hsplit_cov hsplit_diam using
    fun (U : Set X) (hU : IsClopen U) (hUne : U.Nonempty) (k : ℕ) ↦
      exists_nat_isClopen_partition_dist_lt hU hUne (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))
  let schemeAux : List ℕ → { U : Set X // IsClopen U ∧ U.Nonempty } := fun l ↦
    List.rec ⟨Set.univ, isClopen_univ, Set.univ_nonempty⟩
      (fun n tail prev ↦
        ⟨split prev.val prev.property.1 prev.property.2 tail.length n,
          hsplit_clopen prev.val prev.property.1 prev.property.2 tail.length n,
          hsplit_ne prev.val prev.property.1 prev.property.2 tail.length n⟩) l
  let A : List ℕ → Set X := fun l ↦ (schemeAux l).val
  obtain ⟨e, _⟩ := homeomorphOfClopenLusinScheme A
    rfl
    (fun l ↦ (schemeAux l).property.1)
    (fun l ↦ (schemeAux l).property.2)
    (fun l ↦
      hsplit_cov (schemeAux l).val (schemeAux l).property.1 (schemeAux l).property.2 l.length)
    (fun l m n hmn ↦
      hsplit_disj (schemeAux l).val (schemeAux l).property.1 (schemeAux l).property.2
        l.length hmn)
    (fun l n ↦
      hsplit_diam (schemeAux l).val (schemeAux l).property.1 (schemeAux l).property.2 l.length n)
  exact ⟨e.symm⟩

/-- **Alexandrov--Urysohn characterization of Baire space**: a topological space `X` is
homeomorphic to `ℕ → ℕ` if and only if `X` is nonempty, Polish, zero-dimensional, and nowhere
locally compact. -/
theorem nonempty_homeomorph_baire_iff (X : Type u) [TopologicalSpace X] :
    Nonempty (X ≃ₜ (ℕ → ℕ)) ↔
      Nonempty X ∧ PolishSpace X ∧ ZeroDimensionalSpace X ∧ NowhereLocallyCompactSpace X := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨_, _, _, _⟩ ↦
    nonempty_homeomorph_baire_of_nowhereLocallyCompactSpace X⟩
  exact ⟨⟨e.symm (fun _ ↦ 0)⟩,
    e.isClosedEmbedding.polishSpace,
    e.isInducing.hasSmallInductiveDimensionLT (inferInstance : ZeroDimensionalSpace (ℕ → ℕ)),
    e.symm.nowhereLocallyCompactSpace⟩

end LusinSchemeAndAlexandrovUrysohn

end TopologicalSpace

/-! ### 3. Pollard's homeomorphism extension theorem -/

namespace TopologicalSpace

section PollardExtension

/-- One-sided clopen swelling lemma for Pollard's theorem: given a separable, zero-dimensional
metric space `X`, a closed nowhere dense subset `P ⊆ X`, a nonempty clopen subset `U ⊆ X`, and a
countable family `(P_i)_{i ∈ I}` (injected into `ℕ` via `ν`) of nonempty pairwise-disjoint clopen
subsets of `U ∩ P` covering `U ∩ P` with pairwise distance at most `ε / 4`, there exist
pairwise-disjoint clopen subsets `(U_hat i)_{i ∈ I}` of `U` and a nonempty clopen remainder
`R_U ⊆ U \ P` such that `U_hat i ∩ P = P_i`, `U_hat i` has pairwise distance `< ε`, and
`(⋃ i, U_hat i) ∪ R_U = U` disjointly. -/
private theorem exists_clopen_swelling_with_remainder {X : Type u} [MetricSpace X]
    [SeparableSpace X] [ZeroDimensionalSpace X]
    {P U : Set X} (hPc : IsClosed P) (hPn : IsNowhereDense P) (hU : IsClopen U)
    (hUne : U.Nonempty) {I : Type*} {ν : I → ℕ} (hν : Injective ν) {ε : ℝ} (hε : 0 < ε)
    (P_part : I → Set X)
    (hP_sub : ∀ i, P_part i ⊆ U ∩ P)
    (hP_ne : ∀ i, (P_part i).Nonempty)
    (hP_closed : ∀ i, IsClosed (P_part i))
    (hP_compl_closed : ∀ i, IsClosed ((U ∩ P) \ P_part i))
    (hP_disj : Pairwise (Disjoint on P_part))
    (hP_cov : (⋃ i, P_part i) = U ∩ P)
    (hP_diam : ∀ i, ∀ x ∈ P_part i, ∀ y ∈ P_part i, dist x y ≤ ε / 4) :
    ∃ (U_hat : I → Set X) (R_U : Set X),
      (∀ i, IsClopen (U_hat i)) ∧
      (∀ i, (U_hat i).Nonempty) ∧
      (∀ i, U_hat i ⊆ U) ∧
      (∀ i, U_hat i ∩ P = P_part i) ∧
      Pairwise (Disjoint on U_hat) ∧
      (∀ i, ∀ x ∈ U_hat i, ∀ y ∈ U_hat i, dist x y < ε) ∧
      IsClopen R_U ∧
      R_U.Nonempty ∧
      R_U ⊆ U \ P ∧
      Disjoint (⋃ i, U_hat i) R_U ∧
      (⋃ i, U_hat i) ∪ R_U = U := by
  classical
  let _ : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  let _ : UltranormalSpace X := ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
  have hUP_closed : IsClosed (U ∩ P) := hU.isClosed.inter hPc
  have hU_diff_open : IsOpen (U \ P) := hU.isOpen.sdiff hPc
  have hU_diff_ne : (U \ P).Nonempty := by
    by_contra hem
    have hsub : U ⊆ P := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hem)
    obtain ⟨x, hxU⟩ := hUne
    have hx_int : x ∈ interior (closure P) :=
      mem_interior.mpr ⟨U, hsub.trans subset_closure, hU.isOpen, hxU⟩
    rw [hPn] at hx_int
    exact hx_int
  obtain ⟨x_free, hx_free⟩ := hU_diff_ne
  obtain ⟨U_free, hU_free_c, hx_Ufree, hU_free_sub⟩ :=
    exists_isClopen_mem_of_isOpen hU_diff_open hx_free
  have hU_free_ne : U_free.Nonempty := ⟨x_free, hx_Ufree⟩
  let η : I → ℝ := fun i ↦ min (ε / 4) (1 / ((ν i : ℝ) + 1))
  have hη_pos (i : I) : 0 < η i := lt_min (by positivity) (by positivity)
  let G : I → Set X := fun i ↦
    ((⋃ p ∈ P_part i, Metric.ball p (η i)) ∩ (U \ U_free)) \ ((U ∩ P) \ P_part i)
  have hG_open (i : I) : IsOpen (G i) := by
    refine ((isOpen_biUnion fun p _ ↦ Metric.isOpen_ball).inter
      (hU.isOpen.sdiff hU_free_c.isClosed)).sdiff (hP_compl_closed i)
  have hP_sub_G (i : I) : P_part i ⊆ G i := fun x hx ↦ by
    have hxUP : x ∈ U ∩ P := hP_sub i hx
    refine ⟨⟨mem_biUnion hx (Metric.mem_ball_self (hη_pos i)),
      hxUP.1, fun hxF ↦ (hU_free_sub hxF).2 hxUP.2⟩, fun hnot ↦ hnot.2 hx⟩
  have hC_ex (i : I) : ∃ C : Set X, IsClopen C ∧ P_part i ⊆ C ∧ C ⊆ G i := by
    obtain ⟨C, hCc, hPC, hCG⟩ := UltranormalSpace.exists_isClopen_of_disjoint
      (hP_closed i) (hG_open i).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (hP_sub_G i))
    exact ⟨C, hCc, hPC, disjoint_compl_right_iff_subset.mp hCG⟩
  choose C hCc hPC hCG using hC_ex
  have hC_inter_P (i : I) : C i ∩ P = P_part i := by
    refine Subset.antisymm (fun x ⟨hxC, hxP⟩ ↦ ?_)
      (fun x hx ↦ ⟨hPC i hx, (hP_sub i hx).2⟩)
    have hxG := hCG i hxC
    have hxU : x ∈ U := hxG.1.2.1
    by_contra hnot
    exact hxG.2 ⟨⟨hxU, hxP⟩, hnot⟩
  let U_hat : I → Set X := fun i ↦ C i \ ⋃ (j : I) (_ : ν j < ν i), C j
  have hlt_finite (i : I) : { j : I | ν j < ν i }.Finite :=
    (Set.finite_lt_nat (ν i)).preimage hν.injOn
  have hU_hat_c (i : I) : IsClopen (U_hat i) :=
    (hCc i).diff ((hlt_finite i).isClopen_biUnion fun j _ ↦ hCc j)
  have hU_hat_sub_C (i : I) : U_hat i ⊆ C i := sdiff_subset
  have hU_hat_inter_P (i : I) : U_hat i ∩ P = P_part i := by
    refine Subset.antisymm (fun x ⟨hxU, hxP⟩ ↦ hC_inter_P i ▸ ⟨hxU.1, hxP⟩) fun x hx ↦ ?_
    refine ⟨⟨hPC i hx, fun hlt ↦ ?_⟩, (hP_sub i hx).2⟩
    obtain ⟨j, hjlt, hxj⟩ := mem_iUnion₂.mp hlt
    have hxjP : x ∈ P_part j := by
      rw [← hC_inter_P j]
      exact ⟨hxj, (hP_sub i hx).2⟩
    have hij : j ≠ i := fun h ↦ (lt_irrefl (ν i)) (h ▸ hjlt)
    exact Set.disjoint_left.mp (hP_disj hij) hxjP hx
  have hU_hat_ne (i : I) : (U_hat i).Nonempty := by
    obtain ⟨x, hx⟩ := hP_ne i
    exact ⟨x, (hU_hat_inter_P i ▸ hx).1⟩
  have hU_hat_sub_U (i : I) : U_hat i ⊆ U := fun x hx ↦ (hCG i hx.1).1.2.1
  have hU_hat_disj_free (i : I) : Disjoint (U_hat i) U_free :=
    Set.disjoint_left.mpr fun x hx hxF ↦ (hCG i hx.1).1.2.2 hxF
  have hU_hat_disj : Pairwise (Disjoint on U_hat) := fun i j hij ↦ by
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rcases lt_or_gt_of_ne (hν.ne hij) with hlt | hgt
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hU_hat_diam (i : I) : ∀ x ∈ U_hat i, ∀ y ∈ U_hat i, dist x y < ε := by
    intro x hx y hy
    obtain ⟨px, hpx, dx⟩ := mem_iUnion₂.mp (hCG i hx.1).1.1
    obtain ⟨py, hpy, dy⟩ := mem_iUnion₂.mp (hCG i hy.1).1.1
    have hdx : dist x px < ε / 4 := (Metric.mem_ball.mp dx).trans_le (min_le_left _ _)
    have hdy : dist y py < ε / 4 := (Metric.mem_ball.mp dy).trans_le (min_le_left _ _)
    have hdxy : dist px py ≤ ε / 4 := hP_diam i px hpx py hpy
    calc dist x y
        ≤ dist x px + dist px py + dist py y := dist_triangle4 x px py y
      _ = dist x px + dist px py + dist y py := by rw [dist_comm py y]
      _ < ε / 4 + ε / 4 + ε / 4 := by linarith
      _ < ε := by linarith
  let S_U : Set X := ⋃ i, U_hat i
  have hSU_open : IsOpen S_U := isOpen_iUnion fun i ↦ (hU_hat_c i).isOpen
  have hSU_closed : IsClosed S_U := by
    refine closure_subset_iff_isClosed.mp fun x hxcl ↦ ?_
    have hxU : x ∈ U := hU.isClosed.closure_subset_iff.mpr (iUnion_subset hU_hat_sub_U) hxcl
    by_cases hxP : x ∈ P
    · have hxUP : x ∈ U ∩ P := ⟨hxU, hxP⟩
      rw [← hP_cov] at hxUP
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxUP
      exact mem_iUnion.mpr ⟨i, (hU_hat_inter_P i ▸ hxi).1⟩
    · obtain ⟨r, hr_pos, hball_disj⟩ := Metric.isOpen_iff.mp hUP_closed.isOpen_compl x
        (fun h ↦ hxP h.2)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hr_pos)
      let F : Set I := { i : I | ν i ≤ N }
      have hF_fin : F.Finite := (Set.finite_le_nat N).preimage hν.injOn
      have hball_miss : ∀ i : I, i ∉ F → Disjoint (Metric.ball x (r / 2)) (U_hat i) := by
        intro i hiF
        have hNi : N < ν i := not_le.mp hiF
        refine Set.disjoint_left.mpr fun z hzx hzi ↦ ?_
        obtain ⟨pz, hpz, dz⟩ := mem_iUnion₂.mp (hCG i hzi.1).1.1
        have hη_lt : η i < r / 2 := by
          refine (min_le_right _ _).trans_lt ?_
          have hle : (N : ℝ) + 1 ≤ (ν i : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt (by omega)
          exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hN
        have hdz : dist z pz < r / 2 := (Metric.mem_ball.mp dz).trans hη_lt
        have hpz_ball : pz ∈ Metric.ball x r := by
          rw [Metric.mem_ball]
          calc dist pz x ≤ dist pz z + dist z x := dist_triangle pz z x
            _ = dist z pz + dist z x := by rw [dist_comm pz z]
            _ < r / 2 + r / 2 := add_lt_add hdz (Metric.mem_ball.mp hzx)
            _ = r := add_halves r
        exact hball_disj hpz_ball (hP_sub i hpz)
      have hx_cl_fin : x ∈ closure (⋃ i ∈ F, U_hat i) := by
        rw [Metric.mem_closure_iff] at hxcl ⊢
        intro δ hδ
        obtain ⟨z, hzS, hxz⟩ := hxcl (min δ (r / 2)) (lt_min hδ (half_pos hr_pos))
        obtain ⟨i, hzi⟩ := mem_iUnion.mp hzS
        have hiF : i ∈ F := by
          by_contra hniF
          have hzr : z ∈ Metric.ball x (r / 2) := by
            rw [Metric.mem_ball, dist_comm]
            exact hxz.trans_le (min_le_right _ _)
          exact Set.disjoint_left.mp (hball_miss i hniF) hzr hzi
        exact ⟨z, mem_iUnion₂.mpr ⟨i, hiF, hzi⟩, hxz.trans_le (min_le_left _ _)⟩
      have hfin_closed : IsClosed (⋃ i ∈ F, U_hat i) :=
        hF_fin.isClosed_biUnion fun i _ ↦ (hU_hat_c i).isClosed
      rw [hfin_closed.closure_eq] at hx_cl_fin
      obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hx_cl_fin
      exact mem_iUnion.mpr ⟨i, hxi⟩
  have hSU_c : IsClopen S_U := ⟨hSU_closed, hSU_open⟩
  let R_U : Set X := U \ S_U
  have hRU_c : IsClopen R_U := hU.diff hSU_c
  have hU_free_sub_RU : U_free ⊆ R_U := fun x hxF ↦
    ⟨(hU_free_sub hxF).1, fun hxS ↦
      let ⟨i, hxi⟩ := mem_iUnion.mp hxS
      Set.disjoint_left.mp (hU_hat_disj_free i) hxi hxF⟩
  have hRU_ne : R_U.Nonempty := hU_free_ne.mono hU_free_sub_RU
  have hRU_sub : R_U ⊆ U \ P := fun x ⟨hxU, hxS⟩ ↦ ⟨hxU, fun hxP ↦ by
    have hxUP : x ∈ U ∩ P := ⟨hxU, hxP⟩
    rw [← hP_cov] at hxUP
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxUP
    exact hxS (mem_iUnion.mpr ⟨i, (hU_hat_inter_P i ▸ hxi).1⟩)⟩
  refine ⟨U_hat, R_U, hU_hat_c, hU_hat_ne, hU_hat_sub_U, hU_hat_inter_P, hU_hat_disj,
    hU_hat_diam, hRU_c, hRU_ne, hRU_sub, disjoint_sdiff_self_right, ?_⟩
  exact union_sdiff_cancel (iUnion_subset hU_hat_sub_U)

/-- Synchronous one-step clopen splitting for Pollard's theorem: given `ε > 0` and nonempty clopen
subsets `U ⊆ X`, `V ⊆ Y` synchronized with respect to `f : P ≃ₜ K` (`∀ p : P, p ∈ U ↔ f p ∈ V`),
there exist `ℕ`-indexed pairwise-disjoint nonempty clopen partitions `U_seq` of `U` and `V_seq` of
`V` of pairwise distance `< ε` preserving synchronization on every piece. -/
private theorem exists_synchronous_nat_isClopen_partition_dist_lt
    {X : Type u} {Y : Type v} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [ZeroDimensionalSpace X] [NowhereLocallyCompactSpace X] [MetricSpace Y] [CompleteSpace Y]
    [SeparableSpace Y] [ZeroDimensionalSpace Y] [NowhereLocallyCompactSpace Y]
    {P : Set X} {K : Set Y} (hPc : IsClosed P) (hPn : IsNowhereDense P) (hKc : IsClosed K)
    (hKn : IsNowhereDense K) (f : P ≃ₜ K) {U : Set X} {V : Set Y} (hU : IsClopen U)
    (hUne : U.Nonempty) (hV : IsClopen V) (hVne : V.Nonempty)
    (hsync : ∀ p : P, (p : X) ∈ U ↔ (f p : Y) ∈ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U_seq : ℕ → Set X) (V_seq : ℕ → Set Y),
      (∀ n, IsClopen (U_seq n)) ∧
      (∀ n, (U_seq n).Nonempty) ∧
      Pairwise (Disjoint on U_seq) ∧
      (⋃ n, U_seq n) = U ∧
      (∀ n, ∀ x ∈ U_seq n, ∀ x' ∈ U_seq n, dist x x' < ε) ∧
      (∀ n, IsClopen (V_seq n)) ∧
      (∀ n, (V_seq n).Nonempty) ∧
      Pairwise (Disjoint on V_seq) ∧
      (⋃ n, V_seq n) = V ∧
      (∀ n, ∀ y ∈ V_seq n, ∀ y' ∈ V_seq n, dist y y' < ε) ∧
      (∀ n (p : P), (p : X) ∈ U_seq n ↔ (f p : Y) ∈ V_seq n) := by
  classical
  rcases (U ∩ P).eq_empty_or_nonempty with hUP_em | hUP_ne
  · obtain ⟨U_seq, hUc, hUne', hUdisj, hUcov, hUdiam⟩ :=
      exists_nat_isClopen_partition_dist_lt hU hUne hε
    obtain ⟨V_seq, hVc, hVne', hVdisj, hVcov, hVdiam⟩ :=
      exists_nat_isClopen_partition_dist_lt hV hVne hε
    refine ⟨U_seq, V_seq, hUc, hUne', hUdisj, hUcov, hUdiam, hVc, hVne', hVdisj, hVcov, hVdiam,
      fun n p ↦ ?_⟩
    have hpU : (p : X) ∉ U := fun hpU ↦ by
      have : (p : X) ∈ U ∩ P := ⟨hpU, p.property⟩
      rw [hUP_em] at this
      exact this
    have hfpV : (f p : Y) ∉ V := fun hfpV ↦ hpU ((hsync p).mpr hfpV)
    have hpUn : (p : X) ∉ U_seq n := fun h ↦ hpU (hUcov ▸ mem_iUnion.mpr ⟨n, h⟩)
    have hfpVn : (f p : Y) ∉ V_seq n := fun h ↦ hfpV (hVcov ▸ mem_iUnion.mpr ⟨n, h⟩)
    exact iff_of_false hpUn hfpVn
  · let _ : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
    let _ : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
    let UP_sub : Set P := (Subtype.val : P → X) ⁻¹' U
    let VK_sub : Set K := (Subtype.val : K → Y) ⁻¹' V
    have hUP_sub_c : IsClopen UP_sub := hU.preimage continuous_subtypeVal
    let _ : UltranormalSpace UP_sub := ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
    let _ : UltranormalSpace VK_sub := ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
    obtain ⟨J₁, O₁, _, hO₁c, _, hO₁disj, hO₁cov, hO₁bdd⟩ :=
      UltranormalSpace.exists_pairwiseDisjoint_isClopen_cover_of_metricSpace (X := UP_sub)
        (by positivity : (0 : ℝ) < ε / 4)
    obtain ⟨J₂, O₂, _, hO₂c, _, hO₂disj, hO₂cov, hO₂bdd⟩ :=
      UltranormalSpace.exists_pairwiseDisjoint_isClopen_cover_of_metricSpace (X := VK_sub)
        (by positivity : (0 : ℝ) < ε / 4)
    let f_UP_VK : UP_sub → VK_sub := fun q ↦ ⟨f q.val, (hsync q.val).mp q.property⟩
    have hf_UP_VK_cont : Continuous f_UP_VK :=
      (f.continuous.comp continuous_subtypeVal).subtype_mk _
    let B : J₁ × J₂ → Set UP_sub := fun p ↦ O₁ p.1 ∩ f_UP_VK ⁻¹' O₂ p.2
    have hB_c (p : J₁ × J₂) : IsClopen (B p) :=
      (hO₁c p.1).inter ((hO₂c p.2).preimage hf_UP_VK_cont)
    have hB_disj : Pairwise (Disjoint on B) := fun p q hpq ↦ by
      rcases not_and_or.mp (Prod.ext_iff.not.mp hpq) with h₁ | h₂
      · exact (hO₁disj h₁).mono inter_subset_left inter_subset_left
      · exact ((hO₂disj h₂).preimage f_UP_VK).mono inter_subset_right inter_subset_right
    have hB_cov : (⋃ p : J₁ × J₂, B p) = Set.univ := by
      refine eq_univ_of_forall fun q ↦ ?_
      obtain ⟨j₁, hj₁⟩ := mem_iUnion.mp (hO₁cov ▸ mem_univ q)
      obtain ⟨j₂, hj₂⟩ := mem_iUnion.mp (hO₂cov ▸ mem_univ (f_UP_VK q))
      exact mem_iUnion.mpr ⟨(j₁, j₂), hj₁, hj₂⟩
    let I := { p : J₁ × J₂ // (B p).Nonempty }
    let B' : I → Set UP_sub := fun i ↦ B i.val
    have hB'_disj : Pairwise (Disjoint on B') := fun i j hij ↦
      hB_disj (Subtype.coe_ne_coe.mpr hij)
    have hI_cnt : Countable I :=
      hB'_disj.countable_of_isOpen_disjoint (fun i ↦ (hB_c i.val).isOpen) (fun i ↦ i.property)
    obtain ⟨ν, hν⟩ := exists_injective_nat I
    let P_part : I → Set X := fun i ↦ (Subtype.val : P → X) '' ((Subtype.val : UP_sub → P) '' B' i)
    let K_part : I → Set Y :=
      fun i ↦ (Subtype.val : K → Y) '' (f '' ((Subtype.val : UP_sub → P) '' B' i))
    have hUP_closed_in_P : IsClosed UP_sub := hUP_sub_c.isClosed
    have hP_sub (i : I) : P_part i ⊆ U ∩ P := by
      rintro _ ⟨_, ⟨q, _, rfl⟩, rfl⟩
      exact ⟨q.property, q.val.property⟩
    have hP_ne (i : I) : (P_part i).Nonempty := (i.property.image _).image _
    have hP_closed (i : I) : IsClosed (P_part i) :=
      hPc.isClosedMap_subtypeVal _
        (hUP_closed_in_P.isClosedMap_subtypeVal _ (hB_c i.val).isClosed)
    have hP_compl_eq (i : I) : (U ∩ P) \ P_part i =
        (Subtype.val : P → X) '' ((Subtype.val : UP_sub → P) '' (B' i)ᶜ) := by
      ext x
      constructor
      · rintro ⟨⟨hxU, hxP⟩, hnot⟩
        let p : P := ⟨x, hxP⟩
        let q : UP_sub := ⟨p, hxU⟩
        refine ⟨p, ⟨q, fun hqB ↦ hnot ⟨p, ⟨q, hqB, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, hnotB, rfl⟩, rfl⟩
        refine ⟨⟨q.property, q.val.property⟩, ?_⟩
        rintro ⟨p', ⟨q', hq'B, hq'p'⟩, hp'x⟩
        have hpeq : q'.val = q.val := by
          rw [hq'p']
          exact Subtype.ext hp'x
        have hqeq : q' = q := Subtype.ext hpeq
        exact hnotB (hqeq ▸ hq'B)
    have hP_compl_closed (i : I) : IsClosed ((U ∩ P) \ P_part i) := by
      rw [hP_compl_eq i]
      exact hPc.isClosedMap_subtypeVal _
        (hUP_closed_in_P.isClosedMap_subtypeVal _ (hB_c i.val).compl.isClosed)
    have hP_disj : Pairwise (Disjoint on P_part) := fun i j hij ↦ by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨_, ⟨q₁, hq₁, rfl⟩, rfl⟩ ⟨p₂, ⟨q₂, hq₂, hq₂p₂⟩, hp₂x⟩
      have hpeq : q₁.val = q₂.val := by
        rw [hq₂p₂]
        exact Subtype.ext hp₂x.symm
      have hq : q₁ = q₂ := Subtype.ext hpeq
      subst hq
      exact Set.disjoint_left.mp (hB'_disj hij) hq₁ hq₂
    have hP_cov : (⋃ i : I, P_part i) = U ∩ P := by
      refine Subset.antisymm (iUnion_subset hP_sub) fun x ⟨hxU, hxP⟩ ↦ ?_
      let q : UP_sub := ⟨⟨x, hxP⟩, hxU⟩
      obtain ⟨p, hqp⟩ := mem_iUnion.mp (hB_cov ▸ mem_univ q)
      exact mem_iUnion.mpr ⟨⟨p, ⟨q, hqp⟩⟩, ⟨x, hxP⟩, ⟨q, hqp, rfl⟩, rfl⟩
    have hP_diam (i : I) : ∀ x ∈ P_part i, ∀ x' ∈ P_part i, dist x x' ≤ ε / 4 := by
      rintro _ ⟨_, ⟨q₁, hq₁, rfl⟩, rfl⟩ _ ⟨_, ⟨q₂, hq₂, rfl⟩, rfl⟩
      exact (Metric.dist_le_diam_of_mem (hO₁bdd i.val.1).1 hq₁.1 hq₂.1).trans (hO₁bdd i.val.1).2
    have hK_sub (i : I) : K_part i ⊆ V ∩ K := by
      rintro _ ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(hsync q.val).mp q.property, (f q.val).property⟩
    have hK_ne (i : I) : (K_part i).Nonempty := ((i.property.image _).image _).image _
    have hK_closed (i : I) : IsClosed (K_part i) :=
      hKc.isClosedMap_subtypeVal _ (f.isClosedMap _
        (hUP_closed_in_P.isClosedMap_subtypeVal _ (hB_c i.val).isClosed))
    have hK_compl_eq (i : I) : (V ∩ K) \ K_part i =
        (Subtype.val : K → Y) '' (f '' ((Subtype.val : UP_sub → P) '' (B' i)ᶜ)) := by
      ext y
      constructor
      · rintro ⟨⟨hyV, hyK⟩, hnot⟩
        let k : K := ⟨y, hyK⟩
        let p : P := f.symm k
        have hpU : (p : X) ∈ U := (hsync p).mpr (by simpa [p, k] using hyV)
        let q : UP_sub := ⟨p, hpU⟩
        refine ⟨k, ⟨p, ⟨q, fun hqB ↦ hnot ?_, rfl⟩, f.apply_symm_apply k⟩, rfl⟩
        exact ⟨k, ⟨p, ⟨q, hqB, rfl⟩, f.apply_symm_apply k⟩, rfl⟩
      · rintro ⟨_, ⟨p, ⟨q, hnotB, rfl⟩, rfl⟩, rfl⟩
        refine ⟨⟨(hsync q.val).mp q.property, (f q.val).property⟩, ?_⟩
        rintro ⟨k', ⟨p', ⟨q', hq'B, hq'p'⟩, hp'k'⟩, hk'y⟩
        have hfk : f q'.val = f q.val := by
          rw [hq'p', hp'k']
          exact Subtype.ext hk'y
        have hqeq : q' = q := Subtype.ext (f.injective hfk)
        exact hnotB (hqeq ▸ hq'B)
    have hK_compl_closed (i : I) : IsClosed ((V ∩ K) \ K_part i) := by
      rw [hK_compl_eq i]
      exact hKc.isClosedMap_subtypeVal _ (f.isClosedMap _
        (hUP_closed_in_P.isClosedMap_subtypeVal _ (hB_c i.val).compl.isClosed))
    have hK_disj : Pairwise (Disjoint on K_part) := fun i j hij ↦ by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨_, ⟨_, ⟨q₁, hq₁, rfl⟩, rfl⟩, rfl⟩ ⟨k₂, ⟨p₂, ⟨q₂, hq₂, hq₂p₂⟩, hp₂k₂⟩, hk₂y⟩
      have hfk : f q₁.val = f q₂.val := by
        rw [hq₂p₂, hp₂k₂]
        exact Subtype.ext hk₂y.symm
      have hq : q₁ = q₂ := Subtype.ext (f.injective hfk)
      subst hq
      exact Set.disjoint_left.mp (hB'_disj hij) hq₁ hq₂
    have hK_cov : (⋃ i : I, K_part i) = V ∩ K := by
      refine Subset.antisymm (iUnion_subset hK_sub) fun y ⟨hyV, hyK⟩ ↦ ?_
      let k : K := ⟨y, hyK⟩
      let p : P := f.symm k
      have hpU : (p : X) ∈ U := (hsync p).mpr (by simpa [p, k] using hyV)
      let q : UP_sub := ⟨p, hpU⟩
      obtain ⟨idx, hqidx⟩ := mem_iUnion.mp (hB_cov ▸ mem_univ q)
      exact mem_iUnion.mpr ⟨⟨idx, ⟨q, hqidx⟩⟩, k, ⟨p, ⟨q, hqidx, rfl⟩, f.apply_symm_apply k⟩, rfl⟩
    have hK_diam (i : I) : ∀ y ∈ K_part i, ∀ y' ∈ K_part i, dist y y' ≤ ε / 4 := by
      rintro _ ⟨_, ⟨_, ⟨q₁, hq₁, rfl⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨q₂, hq₂, rfl⟩, rfl⟩, rfl⟩
      have h₁ : f_UP_VK q₁ ∈ O₂ i.val.2 := hq₁.2
      have h₂ : f_UP_VK q₂ ∈ O₂ i.val.2 := hq₂.2
      exact (Metric.dist_le_diam_of_mem (hO₂bdd i.val.2).1 h₁ h₂).trans (hO₂bdd i.val.2).2
    have hPK_sync (i : I) (p : P) : (p : X) ∈ P_part i ↔ (f p : Y) ∈ K_part i := by
      constructor
      · rintro ⟨p', ⟨q, hq, hqp'⟩, hp'p⟩
        have hpq : q.val = p := by rw [hqp']; exact Subtype.ext hp'p
        subst hpq
        exact ⟨f q.val, ⟨q.val, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨k', ⟨p', ⟨q, hq, hqp'⟩, hp'k'⟩, hk'fp⟩
        have hfk : f q.val = f p := by rw [hqp', hp'k']; exact Subtype.ext hk'fp
        have hpq : q.val = p := f.injective hfk
        subst hpq
        exact ⟨q.val, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨U_hat, R_U, hUh_c, hUh_ne, _, hUh_inter, hUh_disj, hUh_diam,
      hRU_c, hRU_ne, hRU_sub, hU_sum_disj, hU_sum_cov⟩ :=
      exists_clopen_swelling_with_remainder hPc hPn hU hUne hν hε P_part hP_sub hP_ne hP_closed
        hP_compl_closed hP_disj hP_cov hP_diam
    obtain ⟨V_hat, R_V, hVh_c, hVh_ne, _, hVh_inter, hVh_disj, hVh_diam,
      hRV_c, hRV_ne, hRV_sub, hV_sum_disj, hV_sum_cov⟩ :=
      exists_clopen_swelling_with_remainder hKc hKn hV hVne hν hε K_part hK_sub hK_ne hK_closed
        hK_compl_closed hK_disj hK_cov hK_diam
    obtain ⟨RU_seq, hRU_sc, hRU_sne, hRU_sdisj, hRU_scov, hRU_sdiam⟩ :=
      exists_nat_isClopen_partition_dist_lt hRU_c hRU_ne hε
    obtain ⟨RV_seq, hRV_sc, hRV_sne, hRV_sdisj, hRV_scov, hRV_sdiam⟩ :=
      exists_nat_isClopen_partition_dist_lt hRV_c hRV_ne hε
    have hSum_cnt : Countable (I ⊕ ℕ) := inferInstance
    have hSum_inf : Infinite (I ⊕ ℕ) := Infinite.of_injective Sum.inr Sum.inr_injective
    obtain ⟨eSum⟩ : Nonempty (ℕ ≃ I ⊕ ℕ) := @nonempty_equiv_of_countable ℕ (I ⊕ ℕ) _ _
      hSum_cnt hSum_inf
    let U_comb : I ⊕ ℕ → Set X := Sum.elim U_hat RU_seq
    let V_comb : I ⊕ ℕ → Set Y := Sum.elim V_hat RV_seq
    have hUc_comb (s : I ⊕ ℕ) : IsClopen (U_comb s) := by
      cases s with | inl i => exact hUh_c i | inr m => exact hRU_sc m
    have hUne_comb (s : I ⊕ ℕ) : (U_comb s).Nonempty := by
      cases s with | inl i => exact hUh_ne i | inr m => exact hRU_sne m
    have hUdisj_comb : Pairwise (Disjoint on U_comb) := by
      rintro (i | k) (j | l) hne_sum
      · exact hUh_disj fun hij ↦ hne_sum (congrArg Sum.inl hij)
      · refine hU_sum_disj.mono (subset_iUnion U_hat i) ?_
        rw [← hRU_scov]; exact subset_iUnion RU_seq l
      · refine hU_sum_disj.symm.mono ?_ (subset_iUnion U_hat j)
        rw [← hRU_scov]; exact subset_iUnion RU_seq k
      · exact hRU_sdisj fun hkl ↦ hne_sum (congrArg Sum.inr hkl)
    have hUdiam_comb (s : I ⊕ ℕ) : ∀ x ∈ U_comb s, ∀ x' ∈ U_comb s, dist x x' < ε := by
      cases s with | inl i => exact hUh_diam i | inr m => exact hRU_sdiam m
    have hVc_comb (s : I ⊕ ℕ) : IsClopen (V_comb s) := by
      cases s with | inl i => exact hVh_c i | inr m => exact hRV_sc m
    have hVne_comb (s : I ⊕ ℕ) : (V_comb s).Nonempty := by
      cases s with | inl i => exact hVh_ne i | inr m => exact hRV_sne m
    have hVdisj_comb : Pairwise (Disjoint on V_comb) := by
      rintro (i | k) (j | l) hne_sum
      · exact hVh_disj fun hij ↦ hne_sum (congrArg Sum.inl hij)
      · refine hV_sum_disj.mono (subset_iUnion V_hat i) ?_
        rw [← hRV_scov]; exact subset_iUnion RV_seq l
      · refine hV_sum_disj.symm.mono ?_ (subset_iUnion V_hat j)
        rw [← hRV_scov]; exact subset_iUnion RV_seq k
      · exact hRV_sdisj fun hkl ↦ hne_sum (congrArg Sum.inr hkl)
    have hVdiam_comb (s : I ⊕ ℕ) : ∀ y ∈ V_comb s, ∀ y' ∈ V_comb s, dist y y' < ε := by
      cases s with | inl i => exact hVh_diam i | inr m => exact hRV_sdiam m
    let U_seq : ℕ → Set X := fun n ↦ U_comb (eSum n)
    let V_seq : ℕ → Set Y := fun n ↦ V_comb (eSum n)
    refine ⟨U_seq, V_seq,
      fun n ↦ hUc_comb (eSum n),
      fun n ↦ hUne_comb (eSum n),
      fun m n hmn ↦ hUdisj_comb (eSum.injective.ne hmn),
      ?_,
      fun n ↦ hUdiam_comb (eSum n),
      fun n ↦ hVc_comb (eSum n),
      fun n ↦ hVne_comb (eSum n),
      fun m n hmn ↦ hVdisj_comb (eSum.injective.ne hmn),
      ?_,
      fun n ↦ hVdiam_comb (eSum n),
      ?_⟩
    · calc (⋃ n, U_seq n) = ⋃ s : I ⊕ ℕ, U_comb s := eSum.surjective.iUnion_comp U_comb
        _ = (⋃ i, U_hat i) ∪ (⋃ m, RU_seq m) := iUnion_sum
        _ = (⋃ i, U_hat i) ∪ R_U := by rw [hRU_scov]
        _ = U := hU_sum_cov
    · calc (⋃ n, V_seq n) = ⋃ s : I ⊕ ℕ, V_comb s := eSum.surjective.iUnion_comp V_comb
        _ = (⋃ i, V_hat i) ∪ (⋃ m, RV_seq m) := iUnion_sum
        _ = (⋃ i, V_hat i) ∪ R_V := by rw [hRV_scov]
        _ = V := hV_sum_cov
    · intro n p
      change (p : X) ∈ U_comb (eSum n) ↔ (f p : Y) ∈ V_comb (eSum n)
      cases eSum n with
      | inl i =>
        dsimp [U_comb, V_comb]
        have hp₁ : (p : X) ∈ U_hat i ↔ (p : X) ∈ P_part i := by
          rw [← hUh_inter i]
          exact ⟨fun h ↦ ⟨h, p.property⟩, fun h ↦ h.1⟩
        have hp₂ : (f p : Y) ∈ V_hat i ↔ (f p : Y) ∈ K_part i := by
          rw [← hVh_inter i]
          exact ⟨fun h ↦ ⟨h, (f p).property⟩, fun h ↦ h.1⟩
        exact hp₁.trans ((hPK_sync i p).trans hp₂.symm)
      | inr m =>
        dsimp [U_comb, V_comb]
        have hpnot : (p : X) ∉ RU_seq m := fun h ↦ by
          have hR : (p : X) ∈ R_U := hRU_scov ▸ mem_iUnion.mpr ⟨m, h⟩
          exact (hRU_sub hR).2 p.property
        have hfpnot : (f p : Y) ∉ RV_seq m := fun h ↦ by
          have hR : (f p : Y) ∈ R_V := hRV_scov ▸ mem_iUnion.mpr ⟨m, h⟩
          exact (hRV_sub hR).2 (f p).property
        exact iff_of_false hpnot hfpnot

/-- **Pollard's homeomorphism extension theorem** (1970): let `X` and `Y` be nonempty, Polish,
zero-dimensional, nowhere locally compact topological spaces, let `P ⊆ X` and `K ⊆ Y` be closed
nowhere dense subsets, and let `f : P ≃ₜ K` be a homeomorphism. Then there exists a homeomorphism
`F : X ≃ₜ Y` extending `f` (`∀ p : P, (F p : Y) = f p`). -/
theorem pollard_homeomorph_extension
    {X : Type u} {Y : Type v} [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X]
    [NowhereLocallyCompactSpace X] [Nonempty X] [TopologicalSpace Y] [PolishSpace Y]
    [ZeroDimensionalSpace Y] [NowhereLocallyCompactSpace Y] [Nonempty Y]
    {P : Set X} {K : Set Y} (hPc : IsClosed P) (hPn : IsNowhereDense P) (hKc : IsClosed K)
    (hKn : IsNowhereDense K) (f : P ≃ₜ K) :
    ∃ F : X ≃ₜ Y, ∀ p : P, F p = (f p : Y) := by
  classical
  let := upgradeIsCompletelyMetrizable X
  let := upgradeIsCompletelyMetrizable Y
  let PairState :=
    { q : Set X × Set Y //
      IsClopen q.1 ∧ q.1.Nonempty ∧ IsClopen q.2 ∧ q.2.Nonempty ∧
      ∀ p : P, (p : X) ∈ q.1 ↔ (f p : Y) ∈ q.2 }
  choose U_sp V_sp hUc_sp hUne_sp hUdisj_sp hUcov_sp hUdiam_sp
      hVc_sp hVne_sp hVdisj_sp hVcov_sp hVdiam_sp hsync_sp using
    fun (q : PairState) (k : ℕ) ↦
      exists_synchronous_nat_isClopen_partition_dist_lt hPc hPn hKc hKn f
        q.property.1 q.property.2.1 q.property.2.2.1 q.property.2.2.2.1
        q.property.2.2.2.2 (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))
  let rootState : PairState :=
    ⟨(Set.univ, Set.univ), isClopen_univ, Set.univ_nonempty, isClopen_univ, Set.univ_nonempty,
      fun _ ↦ by simp⟩
  let schemePair : List ℕ → PairState := fun l ↦
    List.rec rootState
      (fun n tail prev ↦
        ⟨(U_sp prev tail.length n, V_sp prev tail.length n),
          hUc_sp prev tail.length n,
          hUne_sp prev tail.length n,
          hVc_sp prev tail.length n,
          hVne_sp prev tail.length n,
          hsync_sp prev tail.length n⟩) l
  let A_X : List ℕ → Set X := fun l ↦ (schemePair l).val.1
  let A_Y : List ℕ → Set Y := fun l ↦ (schemePair l).val.2
  obtain ⟨φ_X, hφX_mem⟩ := homeomorphOfClopenLusinScheme A_X
    rfl
    (fun l ↦ (schemePair l).property.1)
    (fun l ↦ (schemePair l).property.2.1)
    (fun l ↦ hUcov_sp (schemePair l) l.length)
    (fun l m n hmn ↦ hUdisj_sp (schemePair l) l.length hmn)
    (fun l n ↦ hUdiam_sp (schemePair l) l.length n)
  obtain ⟨φ_Y, hφY_mem⟩ := homeomorphOfClopenLusinScheme A_Y
    rfl
    (fun l ↦ (schemePair l).property.2.2.1)
    (fun l ↦ (schemePair l).property.2.2.2.1)
    (fun l ↦ hVcov_sp (schemePair l) l.length)
    (fun l m n hmn ↦ hVdisj_sp (schemePair l) l.length hmn)
    (fun l n ↦ hVdiam_sp (schemePair l) l.length n)
  let F : X ≃ₜ Y := φ_X.symm.trans φ_Y
  refine ⟨F, fun p ↦ ?_⟩
  let α : ℕ → ℕ := φ_X.symm p
  have hp_eq : φ_X α = (p : X) := φ_X.apply_symm_apply p
  change φ_Y α = (f p : Y)
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  by_contra hpos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_not_ge hpos)
  have hp_mem : (p : X) ∈ A_X (PiNat.res α (k + 1)) := by
    rw [← hp_eq]
    exact hφX_mem α (k + 1)
  have hfp_mem : (f p : Y) ∈ A_Y (PiNat.res α (k + 1)) :=
    ((schemePair (PiNat.res α (k + 1))).property.2.2.2.2 p).mp hp_mem
  have hφY_mem' : φ_Y α ∈ A_Y (PiNat.res α (k + 1)) := hφY_mem α (k + 1)
  rw [PiNat.res_succ] at hfp_mem hφY_mem'
  have hd := hVdiam_sp (schemePair (PiNat.res α k)) (PiNat.res α k).length (α k)
    (φ_Y α) hφY_mem' (f p : Y) hfp_mem
  rw [PiNat.res_length] at hd
  exact not_lt_of_ge hk.le hd

/-- Compact-subset specialization of Pollard's theorem: in nonempty, Polish, zero-dimensional,
nowhere locally compact spaces `X` and `Y`, every homeomorphism `f : P ≃ₜ K` between compact subsets
`P ⊆ X` and `K ⊆ Y` extends to a global homeomorphism `F : X ≃ₜ Y`. -/
theorem pollard_homeomorph_extension_isCompact
    {X : Type u} {Y : Type v} [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X]
    [NowhereLocallyCompactSpace X] [Nonempty X] [TopologicalSpace Y] [PolishSpace Y]
    [ZeroDimensionalSpace Y] [NowhereLocallyCompactSpace Y] [Nonempty Y]
    {P : Set X} {K : Set Y} (hP : IsCompact P) (hK : IsCompact K) (f : P ≃ₜ K) :
    ∃ F : X ≃ₜ Y, ∀ p : P, F p = (f p : Y) := by
  let := upgradeIsCompletelyMetrizable X
  let := upgradeIsCompletelyMetrizable Y
  exact pollard_homeomorph_extension hP.isClosed hP.isNowhereDense hK.isClosed hK.isNowhereDense f

end PollardExtension

end TopologicalSpace

/-! ### 4. Clopen-subspace extensions on Baire space and sharpness witnesses -/

namespace PiNat

/-- For any nonempty clopen subsets `U, V ⊆ (ℕ → ℕ)` and compact subsets `P ⊆ U`, `K ⊆ V`, every
homeomorphism `f : P ≃ₜ K` extends to a homeomorphism `F : U ≃ₜ V`. -/
theorem exists_homeomorph_clopen_extending_isCompact
    {U V : Set (ℕ → ℕ)} (hU : IsClopen U) (hUne : U.Nonempty) (hV : IsClopen V)
    (hVne : V.Nonempty) {P K : Set (ℕ → ℕ)} (hPU : P ⊆ U) (hKV : K ⊆ V)
    (hP : IsCompact P) (hK : IsCompact K) (f : P ≃ₜ K) :
    ∃ F : U ≃ₜ V, ∀ p : P, (F ⟨p.val, hPU p.property⟩ : ℕ → ℕ) = f p := by
  let _ : PolishSpace U := hU.isClosed.polishSpace
  let _ : PolishSpace V := hV.isClosed.polishSpace
  let _ : NowhereLocallyCompactSpace U := hU.nowhereLocallyCompactSpace
  let _ : NowhereLocallyCompactSpace V := hV.nowhereLocallyCompactSpace
  let _ : Nonempty U := hUne.to_subtype
  let _ : Nonempty V := hVne.to_subtype
  let P_U : Set U := (Subtype.val : U → (ℕ → ℕ)) ⁻¹' P
  let K_V : Set V := (Subtype.val : V → (ℕ → ℕ)) ⁻¹' K
  let eP : P_U ≃ₜ P := Set.subtypePreimageHomeomorph hPU
  let eK : K_V ≃ₜ K := Set.subtypePreimageHomeomorph hKV
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : CompactSpace P_U := eP.symm.compactSpace
  let _ : CompactSpace K_V := eK.symm.compactSpace
  have hPU_comp : IsCompact P_U := isCompact_iff_compactSpace.mpr inferInstance
  have hKV_comp : IsCompact K_V := isCompact_iff_compactSpace.mpr inferInstance
  let f' : P_U ≃ₜ K_V := (eP.trans f).trans eK.symm
  obtain ⟨F, hF⟩ := TopologicalSpace.pollard_homeomorph_extension_isCompact hPU_comp hKV_comp f'
  refine ⟨F, fun p ↦ ?_⟩
  let p_U : P_U := ⟨⟨p.val, hPU p.property⟩, p.property⟩
  exact congrArg (Subtype.val : V → (ℕ → ℕ)) (hF p_U)

/-- Global compact-subset homeomorphism extension on Baire space `ℕ → ℕ`: for any compact subsets
`P, K ⊆ (ℕ → ℕ)`, every homeomorphism `f : P ≃ₜ K` extends to an autohomeomorphism of `ℕ → ℕ`. -/
theorem exists_homeomorph_extending_isCompact
    {P K : Set (ℕ → ℕ)} (hP : IsCompact P) (hK : IsCompact K) (f : P ≃ₜ K) :
    ∃ F : (ℕ → ℕ) ≃ₜ (ℕ → ℕ), ∀ p : P, F p = (f p : ℕ → ℕ) :=
  TopologicalSpace.pollard_homeomorph_extension_isCompact hP hK f

end PiNat

namespace TopologicalSpace

section SharpnessWitnesses

/-- Sharpness witness for `Nonempty` in Pollard's theorem: `Empty` and `ℕ → ℕ` are Polish,
zero-dimensional, and nowhere locally compact, and `∅ ⊆ Empty` and `∅ ⊆ (ℕ → ℕ)` are closed,
nowhere dense, and homeomorphic, yet no homeomorphism `Empty ≃ₜ (ℕ → ℕ)` exists. -/
theorem not_exists_homeomorph_extension_empty_baire :
    IsClosed (∅ : Set Empty) ∧ IsNowhereDense (∅ : Set Empty) ∧
    IsClosed (∅ : Set (ℕ → ℕ)) ∧ IsNowhereDense (∅ : Set (ℕ → ℕ)) ∧
    Nonempty ((∅ : Set Empty) ≃ₜ (∅ : Set (ℕ → ℕ))) ∧
    ¬ Nonempty (Empty ≃ₜ (ℕ → ℕ)) := by
  refine ⟨isClosed_empty, isNowhereDense_empty, isClosed_empty, isNowhereDense_empty, ?_, ?_⟩
  · exact ⟨{
      toFun := fun x ↦ x.property.elim
      invFun := fun y ↦ y.property.elim
      left_inv := fun x ↦ x.property.elim
      right_inv := fun y ↦ y.property.elim
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }⟩
  · rintro ⟨e⟩
    exact Empty.elim (e.symm (fun _ ↦ 0))

/-- Sharpness witness for `IsNowhereDense P` in Pollard's theorem: on `X = Y = (ℕ → ℕ)`, the closed
subset `P = Set.univ` (which is not nowhere dense) is homeomorphic to the closed nowhere dense
subset `K = {x : ℕ → ℕ | ∀ n, x (2 * n) = 0}`, yet no homeomorphism `(ℕ → ℕ) ≃ₜ (ℕ → ℕ)` can map
`P` onto `K`. -/
theorem not_exists_homeomorph_extension_univ_baire :
    let P : Set (ℕ → ℕ) := Set.univ
    let K : Set (ℕ → ℕ) := { x : ℕ → ℕ | ∀ n, x (2 * n) = 0 }
    IsClosed P ∧ ¬ IsNowhereDense P ∧ IsClosed K ∧ IsNowhereDense K ∧
    ∃ f : P ≃ₜ K, ¬ ∃ F : (ℕ → ℕ) ≃ₜ (ℕ → ℕ), ∀ p : P, F p = (f p : ℕ → ℕ) := by
  intro P K
  have hKc : IsClosed K := by
    have heq : K = ⋂ n : ℕ, (fun x : ℕ → ℕ ↦ x (2 * n)) ⁻¹' {0} := by
      ext x
      simp [K]
    rw [heq]
    exact isClosed_iInter fun n ↦ isClosed_singleton.preimage (continuous_apply (2 * n))
  have hKn : IsNowhereDense K := by
    rw [IsNowhereDense, hKc.closure_eq]
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨W, ⟨z, m, rfl⟩, hxz, hWK⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ ℕ)).exists_subset_of_mem_open
        hx isOpen_interior
    have hcyl_eq : PiNat.cylinder x m = PiNat.cylinder z m := PiNat.mem_cylinder_iff_eq.mp hxz
    let y : ℕ → ℕ := Function.update x (2 * m) 1
    have hy_cyl : y ∈ PiNat.cylinder z m := by
      rw [← hcyl_eq]
      refine PiNat.mem_cylinder_iff.mpr fun i _ ↦ ?_
      have hne : i ≠ 2 * m := by omega
      exact Function.update_of_ne hne 1 x
    have hyK : y ∈ K := interior_subset (hWK hy_cyl)
    have hy0 : y (2 * m) = 0 := hyK m
    simp [y] at hy0
  let emb : (ℕ → ℕ) → (ℕ → ℕ) := fun α k ↦ if k % 2 = 0 then 0 else α (k / 2)
  have hemb_cont : Continuous emb := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k % 2 = 0
    · simp only [emb, hk, ↓reduceIte]
      exact continuous_const
    · simp only [emb, hk, ↓reduceIte]
      exact continuous_apply (k / 2)
  let proj : (ℕ → ℕ) → (ℕ → ℕ) := fun x n ↦ x (2 * n + 1)
  have hproj_cont : Continuous proj := continuous_pi fun n ↦ continuous_apply (2 * n + 1)
  have hproj_emb : LeftInverse proj emb := fun α ↦ by
    ext n
    change (if (2 * n + 1) % 2 = 0 then 0 else α ((2 * n + 1) / 2)) = α n
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [hdiv]
  have hemb_range : Set.range emb = K := by
    ext x
    constructor
    · rintro ⟨α, rfl⟩ n
      dsimp [emb]
      have hmod : (2 * n) % 2 = 0 := by omega
      simp [hmod]
    · intro hxK
      refine ⟨proj x, ?_⟩
      ext k
      dsimp [emb, proj]
      by_cases hk : k % 2 = 0
      · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
        simp [hk, hxK n]
      · have hk_eq : 2 * (k / 2) + 1 = k := by omega
        simp [hk, hk_eq]
  have hemb_e : IsEmbedding emb := IsEmbedding.of_leftInverse hproj_emb hproj_cont hemb_cont
  let e_K : (ℕ → ℕ) ≃ₜ K :=
    hemb_e.toHomeomorph.trans (Homeomorph.setCongr hemb_range)
  let f : P ≃ₜ K := (Homeomorph.Set.univ (ℕ → ℕ)).trans e_K
  have hnot_nd_P : ¬ IsNowhereDense P := by
    dsimp [P]
    rw [IsNowhereDense, closure_univ, interior_univ]
    exact Set.univ_nonempty.ne_empty
  refine ⟨isClosed_univ, hnot_nd_P, hKc, hKn, f, ?_⟩
  rintro ⟨F, hF⟩
  let y₀ : ℕ → ℕ := fun _ ↦ 1
  have hy₀_notK : y₀ ∉ K := fun h ↦ by
    have := h 0
    simp [y₀] at this
  have hmem : y₀ ∈ K := by
    have heq := hF ⟨F.symm y₀, mem_univ _⟩
    rw [F.apply_symm_apply] at heq
    rw [heq]
    exact (f ⟨F.symm y₀, mem_univ _⟩).property
  exact hy₀_notK hmem

end SharpnessWitnesses

end TopologicalSpace
