module

public import PaperLib.MeasureTheory.Constructions.BaireRegularity
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Compactness.Metacompact
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.Algebra.Indicator

/-!
# Stone--Čech Open Extensions, Skljarenko's Boundary Formula, and Hewitt Realcompactification

This module develops the zero-set and cozero-set $\sigma$-lattice algebra and closure identities
in `StoneCech X`, the Stone--Čech open extension `TopologicalSpace.stoneCechOpenExt`
($\mathrm{Ex}_X U$) with Skljarenko--van Douwen's boundary formula and the compact-frontier lemma,
and the Hewitt realcompactification `TopologicalSpace.hewittRealcompactification` ($\upsilon X$)
with the Hewitt--Nachbin characterization of `TopologicalSpace.IsRealcompactSpace`.

## Main declarations

- `TopologicalSpace.mem_zeroSets_iff_exists_unitInterval`, `TopologicalSpace.iInter_mem_zeroSets`,
  `TopologicalSpace.iUnion_mem_cozeroSets`, `TopologicalSpace.mem_zeroSets_of_isClopen`:
  zero-set and cozero-set $\sigma$-lattice algebra.
- `TopologicalSpace.disjoint_closure_stoneCechUnit_of_mem_zeroSets`,
  `TopologicalSpace.closure_stoneCechUnit_inter_of_mem_zeroSets`,
  `TopologicalSpace.compl_closure_stoneCechUnit_of_isClopen`: Stone--Čech zero-set/clopen algebra.
- `TopologicalSpace.stoneCechOpenExt`, `TopologicalSpace.preimage_stoneCechUnit_stoneCechOpenExt`,
  `TopologicalSpace.closure_stoneCechOpenExt`, `TopologicalSpace.stoneCechOpenExt_inter`,
  `TopologicalSpace.frontier_stoneCechOpenExt`,
  `TopologicalSpace.closure_stoneCechUnit_diff_range_of_isCompact_frontier`: $\mathrm{Ex}_X U$,
  Skljarenko's boundary formula, and compact-frontier theorem.
- `TopologicalSpace.hewittRealcompactification`, `TopologicalSpace.IsRealcompactSpace`,
  `TopologicalSpace.isRealcompactSpace_tfae`, `TopologicalSpace.IsRealcompactSpace.of_compactSpace`,
  `TopologicalSpace.IsRealcompactSpace.of_isClosedEmbedding`,
  `TopologicalSpace.IsRealcompactSpace.of_regularSpace_lindelofSpace`,
  `TopologicalSpace.IsRealcompactSpace.compactSpace_of_isPseudocompact`,
  `TopologicalSpace.isRealcompactSpace_real`, `TopologicalSpace.isRealcompactSpace_euclideanSpace`,
  `TopologicalSpace.not_isRealcompactSpace_indiscrete_fin_two`,
  `TopologicalSpace.not_isRealcompactSpace_firstUncountableOrdinal`: Hewitt--Nachbin theory and
  nontrivial witnesses.
-/

@[expose] public section

open Filter Set Topology unitInterval
open scoped OnePoint

universe u v

namespace TopologicalSpace

/-! ### 1. Zero-set and cozero-set algebra and Stone--Čech closures -/

section ZeroCozeroAlgebra

variable {X : Type*} [TopologicalSpace X]

private lemma min_one_abs_eq_zero_iff (r : ℝ) : min 1 |r| = 0 ↔ r = 0 := by
  constructor
  · intro h; rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨hr, _⟩
    · exact False.elim (one_ne_zero h1)
    · exact abs_eq_zero.mp hr
  · rintro rfl; simp

/-- A subset $Z \subseteq X$ is a zero set iff $Z = f^{-1}(\{0\})$ for some continuous map
$f : C(X, [0, 1])$. -/
theorem mem_zeroSets_iff_exists_unitInterval {Z : Set X} :
    Z ∈ zeroSets X ↔ ∃ f : C(X, unitInterval), Z = f ⁻¹' {0} := by
  rw [mem_zeroSets_iff_exists_preimage_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨fun x ↦ ⟨min 1 |g x|, le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩,
      Continuous.subtype_mk (continuous_const.min g.continuous.abs) _⟩, ?_⟩
    ext x; simp [Subtype.ext_iff, min_one_abs_eq_zero_iff]
  · rintro ⟨f, rfl⟩
    refine ⟨⟨fun x ↦ (f x : ℝ), continuous_subtypeVal.comp f.continuous⟩, ?_⟩
    ext x; exact ⟨fun hx ↦ congrArg Subtype.val hx, fun hx ↦ Subtype.ext hx⟩

/-- A subset $U \subseteq X$ is a cozero set iff $U = \{x \in X \mid f(x) \ne 0\}$ for some
continuous map $f : C(X, [0, 1])$. -/
theorem mem_cozeroSets_iff_exists_unitInterval {U : Set X} :
    U ∈ cozeroSets X ↔ ∃ f : C(X, unitInterval), U = {x | f x ≠ 0} := by
  rw [← compl_mem_zeroSets_iff, mem_zeroSets_iff_exists_unitInterval]
  refine exists_congr fun f ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← compl_compl U, h]; ext x; simp
  · rw [h]; ext x; simp

/-- Finite unions of zero sets are zero sets. -/
theorem union_mem_zeroSets {Z S : Set X} (hZ : Z ∈ zeroSets X) (hS : S ∈ zeroSets X) :
    Z ∪ S ∈ zeroSets X := by
  obtain ⟨f, hf⟩ := mem_zeroSets_iff.mp hZ
  obtain ⟨g, hg⟩ := mem_zeroSets_iff.mp hS
  rw [← hf, ← hg]; exact mem_zeroSets_iff.mpr ⟨f * g, ContinuousMap.zeroSet_mul f g⟩

/-- Finite intersections of zero sets are zero sets. -/
theorem inter_mem_zeroSets {Z S : Set X} (hZ : Z ∈ zeroSets X) (hS : S ∈ zeroSets X) :
    Z ∩ S ∈ zeroSets X := by
  obtain ⟨f, rfl⟩ := mem_zeroSets_iff_exists_preimage_singleton.mp hZ
  obtain ⟨g, rfl⟩ := mem_zeroSets_iff_exists_preimage_singleton.mp hS
  refine mem_zeroSets_iff_exists_preimage_singleton.mpr ⟨f * f + g * g, ?_⟩
  ext x; simp [add_eq_zero_iff_of_nonneg (mul_self_nonneg (f x)) (mul_self_nonneg (g x))]

/-- Countable intersections of zero sets are zero sets. -/
theorem iInter_mem_zeroSets {Z : ℕ → Set X} (hZ : ∀ n, Z n ∈ zeroSets X) :
    (⋂ n, Z n) ∈ zeroSets X := by
  choose f hf using fun n ↦ mem_zeroSets_iff_exists_unitInterval.mp (hZ n)
  have hbound : ∀ (n : ℕ) (x : X), ‖(f n x : ℝ) * (1 / 2 / 2 ^ n : ℝ)‖ ≤ 1 / 2 / 2 ^ n :=
    fun n x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f n x).property.1 (by positivity))]
      exact mul_le_of_le_one_left (by positivity) (f n x).property.2
  let F : C(X, ℝ) :=
    ⟨fun x ↦ ∑' n, (f n x : ℝ) * (1 / 2 / 2 ^ n : ℝ),
      continuous_tsum (fun n ↦ (continuous_subtypeVal.comp (f n).continuous).mul continuous_const)
        (summable_geometric_two' 1) hbound⟩
  refine mem_zeroSets_iff_exists_preimage_singleton.mpr ⟨F, ?_⟩
  ext x
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, F, ContinuousMap.coe_mk]
  constructor
  · intro hx
    have hzero : ∀ n, (f n x : ℝ) * (1 / 2 / 2 ^ n : ℝ) = 0 := fun n ↦ by
      have hmx := hx n; rw [hf n] at hmx
      have hfx : f n x = 0 := hmx; simp [hfx]
    simp only [hzero, tsum_zero]
  · intro hsum n
    rw [hf n, Set.mem_preimage, Set.mem_singleton_iff]; by_contra hne
    have hpos_val : 0 < (f n x : ℝ) :=
      lt_of_le_of_ne (f n x).property.1 (Subtype.coe_ne_coe.mpr hne).symm
    have hsummable : Summable (fun k ↦ (f k x : ℝ) * (1 / 2 / 2 ^ k : ℝ)) :=
      (summable_geometric_two' 1).of_norm_bounded fun k ↦ hbound k x
    have hpos : 0 < ∑' k, (f k x : ℝ) * (1 / 2 / 2 ^ k : ℝ) := calc
      (0 : ℝ) < (f n x : ℝ) * (1 / 2 / 2 ^ n : ℝ) := mul_pos hpos_val (by positivity)
      _ ≤ ∑' k, (f k x : ℝ) * (1 / 2 / 2 ^ k : ℝ) :=
        hsummable.le_tsum n fun k _ ↦ mul_nonneg (f k x).property.1 (by positivity)
    exact hpos.ne' hsum

/-- Finite unions of cozero sets are cozero sets. -/
theorem union_mem_cozeroSets {U V : Set X} (hU : U ∈ cozeroSets X) (hV : V ∈ cozeroSets X) :
    U ∪ V ∈ cozeroSets X := by
  rw [← compl_mem_zeroSets_iff, Set.compl_union]
  exact inter_mem_zeroSets (compl_mem_zeroSets_iff.mpr hU) (compl_mem_zeroSets_iff.mpr hV)

/-- Finite intersections of cozero sets are cozero sets. -/
theorem inter_mem_cozeroSets {U V : Set X} (hU : U ∈ cozeroSets X) (hV : V ∈ cozeroSets X) :
    U ∩ V ∈ cozeroSets X := by
  rw [← compl_mem_zeroSets_iff, Set.compl_inter]
  exact union_mem_zeroSets (compl_mem_zeroSets_iff.mpr hU) (compl_mem_zeroSets_iff.mpr hV)

/-- Countable unions of cozero sets are cozero sets. -/
theorem iUnion_mem_cozeroSets {U : ℕ → Set X} (hU : ∀ n, U n ∈ cozeroSets X) :
    (⋃ n, U n) ∈ cozeroSets X := by
  rw [← compl_mem_zeroSets_iff, Set.compl_iUnion]
  exact iInter_mem_zeroSets fun n ↦ compl_mem_zeroSets_iff.mpr (hU n)

/-- Every clopen subset of a topological space is a zero set. -/
theorem mem_zeroSets_of_isClopen {K : Set X} (hK : IsClopen K) : K ∈ zeroSets X := by
  rw [mem_zeroSets_iff_exists_preimage_singleton]
  refine ⟨⟨Kᶜ.indicator (1 : X → ℝ), hK.compl.continuous_indicator continuous_one⟩, ?_⟩
  ext x; by_cases hx : x ∈ K <;> simp [hx]

/-- Every clopen subset of a topological space is a cozero set. -/
theorem mem_cozeroSets_of_isClopen {K : Set X} (hK : IsClopen K) : K ∈ cozeroSets X :=
  compl_mem_zeroSets_iff.mp (mem_zeroSets_of_isClopen hK.compl)

/-- Sublevel sets $\{x \mid f(x) \le c\}$ of continuous real functions are zero sets. -/
theorem preimage_Iic_mem_zeroSets (f : C(X, ℝ)) (c : ℝ) : f ⁻¹' Set.Iic c ∈ zeroSets X := by
  rw [mem_zeroSets_iff_exists_preimage_singleton]
  refine ⟨⟨fun x ↦ max (f x - c) 0, (f.continuous.sub continuous_const).max continuous_const⟩, ?_⟩
  ext x; simp

/-- Superlevel sets $\{x \mid c \le f(x)\}$ of continuous real functions are zero sets. -/
theorem preimage_Ici_mem_zeroSets (f : C(X, ℝ)) (c : ℝ) : f ⁻¹' Set.Ici c ∈ zeroSets X := by
  rw [mem_zeroSets_iff_exists_preimage_singleton]
  refine ⟨⟨fun x ↦ max (c - f x) 0, (continuous_const.sub f.continuous).max continuous_const⟩, ?_⟩
  ext x; simp

section CompletelyRegularSeparation

variable [CompletelyRegularSpace X]

/-- In a completely regular space, every open neighborhood of a point contains a cozero
neighborhood of that point. -/
theorem exists_cozeroSet_mem_subset_of_isOpen {x : X} {U : Set X} (hUo : IsOpen U) (hxU : x ∈ U) :
    ∃ C ∈ cozeroSets X, x ∈ C ∧ C ⊆ U := by
  obtain ⟨f, hfc, hfx, hfU⟩ := CompletelyRegularSpace.completely_regular_isOpen x U hUo hxU
  let g : C(X, ℝ) := ⟨fun y ↦ 1 - (f y : ℝ), continuous_const.sub (continuous_subtypeVal.comp hfc)⟩
  refine ⟨{y | g y ≠ 0}, mem_cozeroSets_iff.mpr ⟨g, rfl⟩, by simp [g, hfx], fun y hy ↦ ?_⟩
  by_contra hyU
  have hf1 : (f y : ℝ) = 1 := congrArg Subtype.val (hfU hyU)
  exact hy (by simp [g, hf1])

/-- In a completely regular space, every open neighborhood of a point contains a zero-set
neighborhood of that point. -/
theorem exists_zeroSet_mem_nhds_subset_of_isOpen {x : X} {U : Set X} (hUo : IsOpen U)
    (hxU : x ∈ U) : ∃ Z ∈ zeroSets X, Z ∈ 𝓝 x ∧ Z ⊆ U := by
  obtain ⟨f, hfc, hfx, hfU⟩ := CompletelyRegularSpace.completely_regular_isOpen x U hUo hxU
  let φ : C(X, ℝ) := ⟨fun y ↦ (f y : ℝ), continuous_subtypeVal.comp hfc⟩
  refine ⟨φ ⁻¹' Set.Iic (1 / 2), preimage_Iic_mem_zeroSets φ (1 / 2), ?_, fun y hy ↦ ?_⟩
  · refine mem_of_superset ((isOpen_Iio.preimage φ.continuous).mem_nhds ?_)
      (preimage_mono Iio_subset_Iic_self)
    change (f x : ℝ) < 1 / 2; rw [hfx]; norm_num
  · by_contra hyU
    have hf1 : (f y : ℝ) = 1 := congrArg Subtype.val (hfU hyU)
    have hle : (1 : ℝ) ≤ 1 / 2 := hf1 ▸ hy; norm_num at hle

/-- In a completely regular space, a point outside a closed set is contained in a zero set
disjoint from that closed set. -/
theorem exists_zeroSet_mem_disjoint_of_isClosed {x : X} {K : Set X} (hKc : IsClosed K)
    (hxK : x ∉ K) : ∃ Z ∈ zeroSets X, x ∈ Z ∧ Disjoint Z K := by
  obtain ⟨Z, hZ, hxZ, hZU⟩ := exists_zeroSet_mem_nhds_subset_of_isOpen hKc.isOpen_compl hxK
  exact ⟨Z, hZ, mem_of_mem_nhds hxZ, subset_compl_iff_disjoint_right.mp hZU⟩

end CompletelyRegularSeparation

end ZeroCozeroAlgebra

section StoneCechZeroSets

variable {X : Type u} [TopologicalSpace X]

/-- Disjoint zero sets in any topological space have disjoint closures in `StoneCech X`. -/
theorem disjoint_closure_stoneCechUnit_of_mem_zeroSets {Z S : Set X}
    (hZ : Z ∈ zeroSets X) (hS : S ∈ zeroSets X) (hZS : Disjoint Z S) :
    Disjoint (closure (stoneCechUnit '' Z)) (closure (stoneCechUnit '' S)) := by
  obtain ⟨f, rfl⟩ := mem_zeroSets_iff_exists_unitInterval.mp hZ
  obtain ⟨g, rfl⟩ := mem_zeroSets_iff_exists_unitInterval.mp hS
  have hpos : ∀ x : X, 0 < (f x : ℝ) + (g x : ℝ) := fun x ↦ by
    refine lt_of_le_of_ne (add_nonneg (f x).property.1 (g x).property.1) fun hsum ↦ ?_
    obtain ⟨hfx, hgx⟩ := (add_eq_zero_iff_of_nonneg (f x).property.1 (g x).property.1).mp hsum.symm
    exact disjoint_left.mp hZS (Subtype.ext hfx : f x = 0) (Subtype.ext hgx : g x = 0)
  let h : X → unitInterval := fun x ↦
    ⟨(f x : ℝ) / ((f x : ℝ) + (g x : ℝ)),
      unitInterval.div_mem (f x).property.1 (hpos x).le (le_add_of_nonneg_right (g x).property.1)⟩
  have hc : Continuous h := Continuous.subtype_mk
    ((continuous_subtypeVal.comp f.continuous).div
      ((continuous_subtypeVal.comp f.continuous).add (continuous_subtypeVal.comp g.continuous))
      fun x ↦ (hpos x).ne') _
  let H : StoneCech X → unitInterval := stoneCechExtend hc
  have hHc : Continuous H := continuous_stoneCechExtend hc
  have hZ_sub : closure (stoneCechUnit '' (f ⁻¹' {0})) ⊆ H ⁻¹' {0} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage hHc)
    rintro _ ⟨x, hx, rfl⟩
    have hfx0 : (f x : ℝ) = 0 := congrArg Subtype.val hx
    simp [H, h, hfx0]
  have hS_sub : closure (stoneCechUnit '' (g ⁻¹' {0})) ⊆ H ⁻¹' {1} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage hHc)
    rintro _ ⟨x, hx, rfl⟩
    have hgx0 : (g x : ℝ) = 0 := congrArg Subtype.val hx
    have hfx_pos : (f x : ℝ) ≠ 0 := by have hp := hpos x; rw [hgx0, add_zero] at hp; exact hp.ne'
    simp [H, h, hgx0, hfx_pos]
  rw [Set.disjoint_iff]; intro p ⟨hpZ, hpS⟩
  exact zero_ne_one ((hZ_sub hpZ).symm.trans (hS_sub hpS))

/-- In `StoneCech X`, the closure of the image of the intersection of two zero sets equals the
intersection of their closures. -/
theorem closure_stoneCechUnit_inter_of_mem_zeroSets {Z S : Set X}
    (hZ : Z ∈ zeroSets X) (hS : S ∈ zeroSets X) :
    closure (stoneCechUnit '' (Z ∩ S)) =
      closure (stoneCechUnit '' Z) ∩ closure (stoneCechUnit '' S) := by
  refine Subset.antisymm (subset_inter (closure_mono (image_mono inter_subset_left))
    (closure_mono (image_mono inter_subset_right))) fun p ⟨hpZ, hpS⟩ ↦ ?_
  by_contra hp_not
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  obtain ⟨φ, hφc, hφp, hφ_cl⟩ :=
    CompletelyRegularSpace.completely_regular p (closure (stoneCechUnit '' (Z ∩ S)))
      isClosed_closure hp_not
  let Φ : C(StoneCech X, ℝ) := ⟨fun q ↦ (φ q : ℝ), continuous_subtypeVal.comp hφc⟩
  let TX : Set X := stoneCechUnit ⁻¹' (Φ ⁻¹' Set.Iic (1 / 2))
  have hTX : TX ∈ zeroSets X := preimage_mem_zeroSets_of_continuous continuous_stoneCechUnit
    (preimage_Iic_mem_zeroSets Φ (1 / 2))
  have hdisj : Disjoint (Z ∩ TX) (S ∩ TX) := by
    rw [Set.disjoint_iff]; intro x ⟨⟨hxZ, hxT⟩, ⟨hxS, _⟩⟩
    have hφ1 : Φ (stoneCechUnit x) = 1 :=
      congrArg Subtype.val (hφ_cl (subset_closure ⟨x, ⟨hxZ, hxS⟩, rfl⟩))
    have hx_le : Φ (stoneCechUnit x) ≤ 1 / 2 := hxT
    have hle : (1 : ℝ) ≤ 1 / 2 := hφ1 ▸ hx_le; norm_num at hle
  have hp_sub : ∀ {A : Set X}, p ∈ closure (stoneCechUnit '' A) →
      p ∈ closure (stoneCechUnit '' (A ∩ TX)) := fun {A} hpA ↦ by
    rw [mem_closure_iff]; intro O hOo hpO
    have hp_lt : p ∈ Φ ⁻¹' Set.Iio (1 / 2) := by change (φ p : ℝ) < 1 / 2; rw [hφp]; norm_num
    obtain ⟨_, ⟨⟨hqO, hq_lt⟩, ⟨a, haA, rfl⟩⟩⟩ := mem_closure_iff.mp hpA
      (O ∩ Φ ⁻¹' Set.Iio (1 / 2)) (hOo.inter (isOpen_Iio.preimage Φ.continuous)) ⟨hpO, hp_lt⟩
    exact ⟨stoneCechUnit a, hqO, ⟨a, ⟨haA, hq_lt.le⟩, rfl⟩⟩
  exact disjoint_left.mp (disjoint_closure_stoneCechUnit_of_mem_zeroSets
    (inter_mem_zeroSets hZ hTX) (inter_mem_zeroSets hS hTX) hdisj) (hp_sub hpZ) (hp_sub hpS)

/-- Disjoint clopen subsets of `X` have disjoint closures in `StoneCech X`. -/
theorem disjoint_closure_stoneCechUnit_of_isClopen {K L : Set X} (hK : IsClopen K) (hL : IsClopen L)
    (hKL : Disjoint K L) :
    Disjoint (closure (stoneCechUnit '' K)) (closure (stoneCechUnit '' L)) :=
  disjoint_closure_stoneCechUnit_of_mem_zeroSets
    (mem_zeroSets_of_isClopen hK) (mem_zeroSets_of_isClopen hL) hKL

/-- For clopen subsets $K, L \subseteq X$, closures in `StoneCech X` preserve intersection. -/
theorem closure_stoneCechUnit_inter_of_isClopen {K L : Set X} (hK : IsClopen K) (hL : IsClopen L) :
    closure (stoneCechUnit '' (K ∩ L)) =
      closure (stoneCechUnit '' K) ∩ closure (stoneCechUnit '' L) :=
  closure_stoneCechUnit_inter_of_mem_zeroSets
    (mem_zeroSets_of_isClopen hK) (mem_zeroSets_of_isClopen hL)

/-- For any clopen subset $K \subseteq X$, the complement of `closure (stoneCechUnit '' K)` in
`StoneCech X` equals `closure (stoneCechUnit '' Kᶜ)`. -/
theorem compl_closure_stoneCechUnit_of_isClopen {K : Set X} (hK : IsClopen K) :
    (closure (stoneCechUnit '' K))ᶜ = closure (stoneCechUnit '' Kᶜ) := by
  have hunion : closure (stoneCechUnit '' K) ∪ closure (stoneCechUnit '' Kᶜ) = univ := by
    rw [← closure_union, ← image_union, union_compl_self, image_univ]
    exact denseRange_stoneCechUnit.closure_range
  have hdisj : Disjoint (closure (stoneCechUnit '' K)) (closure (stoneCechUnit '' Kᶜ)) :=
    disjoint_closure_stoneCechUnit_of_isClopen hK hK.compl disjoint_compl_right
  exact (⟨hdisj, codisjoint_iff.mpr hunion⟩ :
    IsCompl (closure (stoneCechUnit '' K)) (closure (stoneCechUnit '' Kᶜ))).compl_eq

/-- For clopen $K \subseteq X$, `closure (stoneCechUnit '' K)` is clopen in `StoneCech X`. -/
theorem isClopen_closure_stoneCechUnit_of_isClopen {K : Set X} (hK : IsClopen K) :
    IsClopen (closure (stoneCechUnit '' K)) :=
  ⟨isClosed_closure, isClosed_compl_iff.mp
    ((compl_closure_stoneCechUnit_of_isClopen hK).symm ▸ isClosed_closure)⟩

end StoneCechZeroSets

/-! ### 2. Stone--Čech open extension `stoneCechOpenExt` and Skljarenko's boundary formula -/

section StoneCechOpenExt

variable {X : Type u} [TopologicalSpace X]

/-- The *Stone--Čech open extension* $\mathrm{Ex}_X(U) := \beta X \setminus
\overline{\eta_X(X \setminus U)}$ of a subset $U \subseteq X$ into `StoneCech X`. -/
def stoneCechOpenExt (U : Set X) : Set (StoneCech X) :=
  (closure (stoneCechUnit '' Uᶜ))ᶜ

/-- Definitional unfolding of `TopologicalSpace.stoneCechOpenExt`. -/
lemma stoneCechOpenExt_def (U : Set X) :
    stoneCechOpenExt U = (closure (stoneCechUnit '' Uᶜ))ᶜ := rfl

/-- Membership characterization for `TopologicalSpace.stoneCechOpenExt`. -/
@[simp, grind =]
theorem mem_stoneCechOpenExt_iff {U : Set X} {p : StoneCech X} :
    p ∈ stoneCechOpenExt U ↔ p ∉ closure (stoneCechUnit '' Uᶜ) := Iff.rfl

/-- Every `stoneCechOpenExt U` is open in `StoneCech X`. -/
theorem isOpen_stoneCechOpenExt (U : Set X) : IsOpen (stoneCechOpenExt U) :=
  isClosed_closure.isOpen_compl

/-- `stoneCechOpenExt` is monotone with respect to subset inclusion. -/
@[mono, gcongr]
theorem stoneCechOpenExt_mono {U V : Set X} (hUV : U ⊆ V) :
    stoneCechOpenExt U ⊆ stoneCechOpenExt V :=
  compl_subset_compl.mpr (closure_mono (image_mono (compl_subset_compl.mpr hUV)))

/-- The Stone--Čech open extension of `Set.univ` is `Set.univ`. -/
@[simp]
theorem stoneCechOpenExt_univ : stoneCechOpenExt (univ : Set X) = univ := by
  simp [stoneCechOpenExt_def]

/-- The Stone--Čech open extension of `∅` is `∅`. -/
@[simp]
theorem stoneCechOpenExt_empty : stoneCechOpenExt (∅ : Set X) = ∅ := by
  rw [stoneCechOpenExt_def, compl_empty, image_univ, denseRange_stoneCechUnit.closure_range,
    compl_univ]

/-- By density of `Set.range stoneCechUnit` in `StoneCech X`, the closure of any open subset
$W \subseteq \beta X$ equals $\overline{W \cap \eta_X(X)}$. -/
theorem closure_eq_closure_inter_range_stoneCechUnit {W : Set (StoneCech X)} (hW : IsOpen W) :
    closure W = closure (W ∩ Set.range stoneCechUnit) :=
  Subset.antisymm (closure_minimal (denseRange_stoneCechUnit.open_subset_closure_inter hW)
    isClosed_closure) (closure_mono inter_subset_left)

/-- `stoneCechOpenExt` distributes over arbitrary binary intersections. -/
theorem stoneCechOpenExt_inter (U V : Set X) :
    stoneCechOpenExt (U ∩ V) = stoneCechOpenExt U ∩ stoneCechOpenExt V := by
  simp only [stoneCechOpenExt_def, compl_inter, image_union, closure_union, compl_union]

section CompletelyRegular

variable [CompletelyRegularSpace X]

/-- In a completely regular space, pulling `stoneCechOpenExt U` back along `stoneCechUnit`
recovers every open set `U`. -/
theorem preimage_stoneCechUnit_stoneCechOpenExt {U : Set X} (hU : IsOpen U) :
    stoneCechUnit ⁻¹' stoneCechOpenExt U = U := by
  ext x; refine ⟨fun hx ↦ ?_, fun hxU ↦ ?_⟩
  · by_contra hx_not; exact hx (subset_closure ⟨x, hx_not, rfl⟩)
  · obtain ⟨W, hWo, hW⟩ := isInducing_stoneCechUnit.isOpen_iff.mp hU
    have hxW : stoneCechUnit x ∈ W := by rw [← hW] at hxU; exact hxU
    rw [Set.mem_preimage, mem_stoneCechOpenExt_iff, mem_closure_iff]
    push Not
    refine ⟨W, hWo, hxW, Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_iff.mpr ?_)⟩
    rintro _ ⟨hyW, ⟨y, hyU, rfl⟩⟩; exact hyU (hW ▸ hyW)

/-- For an open set `U` in a completely regular space, `Set.range stoneCechUnit ∩
stoneCechOpenExt U = stoneCechUnit '' U`. -/
theorem range_stoneCechUnit_inter_stoneCechOpenExt {U : Set X} (hU : IsOpen U) :
    Set.range stoneCechUnit ∩ stoneCechOpenExt U = stoneCechUnit '' U := by
  ext p; refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, (preimage_stoneCechUnit_stoneCechOpenExt hU).subset hx, rfl⟩
  · rintro ⟨x, hxU, rfl⟩
    exact ⟨⟨x, rfl⟩, (preimage_stoneCechUnit_stoneCechOpenExt hU).superset hxU⟩

/-- For an open set `U` in a completely regular space, `closure (stoneCechOpenExt U) =
closure (stoneCechUnit '' U)`. -/
theorem closure_stoneCechOpenExt {U : Set X} (hU : IsOpen U) :
    closure (stoneCechOpenExt U) = closure (stoneCechUnit '' U) := by
  rw [closure_eq_closure_inter_range_stoneCechUnit (isOpen_stoneCechOpenExt U),
    inter_comm, range_stoneCechUnit_inter_stoneCechOpenExt hU]

/-- **Skljarenko--van Douwen boundary formula**: for any open subset `U` of a completely regular
space `X`, $\mathrm{bd}_{\beta X}(\mathrm{Ex}_X U) = \overline{\eta_X(\mathrm{bd}_X U)}$. -/
theorem frontier_stoneCechOpenExt {U : Set X} (hU : IsOpen U) :
    frontier (stoneCechOpenExt U) = closure (stoneCechUnit '' frontier U) := by
  classical
  have h_front_eq : frontier (stoneCechOpenExt U) =
      closure (stoneCechUnit '' U) ∩ closure (stoneCechUnit '' Uᶜ) := by
    rw [frontier_eq_closure_inter_closure, closure_stoneCechOpenExt hU, stoneCechOpenExt_def,
      compl_compl, closure_closure]
  rw [h_front_eq]
  refine Subset.antisymm (fun p ⟨hpU, hpUc⟩ ↦ ?_) (subset_inter ?_ ?_)
  · by_contra hp_not
    have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
    obtain ⟨f, hfc, hfp, hf_bd⟩ :=
      CompletelyRegularSpace.completely_regular p (closure (stoneCechUnit '' frontier U))
        isClosed_closure hp_not
    let h : X → unitInterval := fun x ↦ if x ∈ U then f (stoneCechUnit x) else 1
    have hcont : Continuous h := Continuous.if (fun a ha ↦ hf_bd (subset_closure ⟨a, ha, rfl⟩))
      (hfc.comp continuous_stoneCechUnit) continuous_const
    let H : StoneCech X → unitInterval := stoneCechExtend hcont
    have hHc : Continuous H := continuous_stoneCechExtend hcont
    have h_eq_on_U : closure (stoneCechUnit '' U) ⊆ {q | H q = f q} := by
      refine closure_minimal ?_ (isClosed_eq hHc hfc)
      rintro _ ⟨x, hxU, rfl⟩; simp [H, h, hxU]
    have h_eq_on_Uc : closure (stoneCechUnit '' Uᶜ) ⊆ H ⁻¹' {1} := by
      refine closure_minimal ?_ (isClosed_singleton.preimage hHc)
      rintro _ ⟨x, hxU, rfl⟩; have hx_not : x ∉ U := hxU; simp [H, h, hx_not]
    exact zero_ne_one (((h_eq_on_U hpU).trans hfp).symm.trans (h_eq_on_Uc hpUc))
  · exact closure_minimal (Subset.trans (image_mono frontier_subset_closure)
      (image_closure_subset_closure_image continuous_stoneCechUnit)) isClosed_closure
  · exact closure_minimal (Subset.trans (image_mono (frontier_compl U ▸ frontier_subset_closure))
      (image_closure_subset_closure_image continuous_stoneCechUnit)) isClosed_closure

/-- **Compact-frontier lemma**: if `B` has compact frontier in a completely regular space `X`,
then $\overline{\eta_X(B)} \setminus \eta_X(X) = \mathrm{Ex}_X(\mathrm{int}_X B) \setminus
\eta_X(X)$. -/
theorem closure_stoneCechUnit_diff_range_of_isCompact_frontier {B : Set X}
    (hB : IsCompact (frontier B)) :
    closure (stoneCechUnit '' B) \ Set.range stoneCechUnit =
      stoneCechOpenExt (interior B) \ Set.range stoneCechUnit := by
  have hcl_bd : closure (stoneCechUnit '' frontier B) ⊆ Set.range stoneCechUnit := by
    rw [(hB.image continuous_stoneCechUnit).isClosed.closure_eq]; exact image_subset_range _ _
  have h1 : closure (stoneCechUnit '' B) \ Set.range stoneCechUnit =
      closure (stoneCechUnit '' interior B) \ Set.range stoneCechUnit := by
    refine Subset.antisymm ?_
      (sdiff_subset_sdiff_left (closure_mono (image_mono interior_subset)))
    have hsub : closure (stoneCechUnit '' B) ⊆
        closure (stoneCechUnit '' interior B) ∪ closure (stoneCechUnit '' frontier B) := by
      rw [← closure_union, ← image_union, ← closure_eq_interior_union_frontier]
      exact closure_mono (image_mono subset_closure)
    intro p ⟨hp, hp_not⟩
    rcases hsub hp with hp_int | hp_bd
    · exact ⟨hp_int, hp_not⟩
    · exact False.elim (hp_not (hcl_bd hp_bd))
  rw [h1, ← closure_stoneCechOpenExt isOpen_interior,
    closure_eq_self_union_frontier (stoneCechOpenExt (interior B)),
    frontier_stoneCechOpenExt isOpen_interior]
  refine Subset.antisymm ?_ (sdiff_subset_sdiff_left subset_union_left)
  intro p ⟨hp, hp_not⟩
  rcases hp with hp_ext | hp_bd
  · exact ⟨hp_ext, hp_not⟩
  · exact False.elim (hp_not
      (((closure_mono (image_mono frontier_interior_subset)).trans hcl_bd) hp_bd))

end CompletelyRegular

end StoneCechOpenExt

/-! ### 3. Hewitt realcompactification $\upsilon X$ and `IsRealcompactSpace` -/

section HewittRealcompactification

/-- The *Hewitt realcompactification* $\upsilon X \subseteq \beta X$ of a topological space $X$,
defined as the intersection of all cozero subsets of `StoneCech X` containing
`Set.range stoneCechUnit`. -/
def hewittRealcompactification (X : Type u) [TopologicalSpace X] : Set (StoneCech X) :=
  ⋂₀ {C : Set (StoneCech X) | C ∈ cozeroSets (StoneCech X) ∧ Set.range stoneCechUnit ⊆ C}

/-- Definitional unfolding of `TopologicalSpace.hewittRealcompactification`. -/
lemma hewittRealcompactification_def (X : Type u) [TopologicalSpace X] :
    hewittRealcompactification X =
      ⋂₀ {C : Set (StoneCech X) | C ∈ cozeroSets (StoneCech X) ∧ Set.range stoneCechUnit ⊆ C} :=
  rfl

/-- Membership characterization for `TopologicalSpace.hewittRealcompactification`. -/
@[simp, grind =]
theorem mem_hewittRealcompactification_iff {X : Type u} [TopologicalSpace X] {p : StoneCech X} :
    p ∈ hewittRealcompactification X ↔
      ∀ C ∈ cozeroSets (StoneCech X), Set.range stoneCechUnit ⊆ C → p ∈ C := by
  simp [hewittRealcompactification_def]

/-- The image of `stoneCechUnit` is contained in `hewittRealcompactification X`. -/
theorem range_stoneCechUnit_subset_hewittRealcompactification (X : Type u) [TopologicalSpace X] :
    Set.range (stoneCechUnit (α := X)) ⊆ hewittRealcompactification X := fun _ hx ↦
  mem_hewittRealcompactification_iff.mpr fun _ _ hsub ↦ hsub hx

/-- Every point `stoneCechUnit x` lies in `hewittRealcompactification X`. -/
theorem stoneCechUnit_mem_hewittRealcompactification {X : Type u} [TopologicalSpace X] (x : X) :
    stoneCechUnit x ∈ hewittRealcompactification X :=
  range_stoneCechUnit_subset_hewittRealcompactification X ⟨x, rfl⟩

/-- Zero-set duality characterization of membership in `hewittRealcompactification X`: $p \in
\upsilon X$ iff every zero set in `StoneCech X` containing $p$ meets `Set.range stoneCechUnit`. -/
theorem mem_hewittRealcompactification_iff_forall_zeroSet {X : Type u} [TopologicalSpace X]
    {p : StoneCech X} :
    p ∈ hewittRealcompactification X ↔
      ∀ Z ∈ zeroSets (StoneCech X), p ∈ Z → (Z ∩ Set.range stoneCechUnit).Nonempty := by
  rw [mem_hewittRealcompactification_iff]
  constructor
  · intro hp Z hZ hpZ; by_contra h_empty
    rw [not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty,
      ← subset_compl_iff_disjoint_left] at h_empty
    exact hp Zᶜ (compl_mem_cozeroSets_iff.mpr hZ) h_empty hpZ
  · intro hp C hC hsub; by_contra hpC
    obtain ⟨q, hqC, hqr⟩ := hp Cᶜ (compl_mem_zeroSets_iff.mpr hC) hpC
    exact hqC (hsub hqr)

private lemma hewittRealcompactification_eq_range_iff_forall_zeroSet (X : Type u)
    [TopologicalSpace X] :
    hewittRealcompactification X = Set.range (stoneCechUnit (α := X)) ↔
      ∀ p ∈ (Set.range (stoneCechUnit (α := X)))ᶜ,
        ∃ Z ∈ zeroSets (StoneCech X), p ∈ Z ∧ Disjoint Z (Set.range stoneCechUnit) := by
  constructor
  · intro heq p hp
    have hp_not : p ∉ hewittRealcompactification X := heq ▸ hp
    rw [mem_hewittRealcompactification_iff_forall_zeroSet] at hp_not; push Not at hp_not
    obtain ⟨Z, hZ, hpZ, h_empty⟩ := hp_not
    exact ⟨Z, hZ, hpZ, Set.disjoint_iff_inter_eq_empty.mpr h_empty⟩
  · intro h
    refine Subset.antisymm (fun p hp ↦ ?_) (range_stoneCechUnit_subset_hewittRealcompactification X)
    by_contra hp_not; obtain ⟨Z, hZ, hpZ, hdisj⟩ := h p hp_not
    exact (Set.not_disjoint_iff_nonempty_inter.mpr
      ((mem_hewittRealcompactification_iff_forall_zeroSet.mp hp) Z hZ hpZ)) hdisj

end HewittRealcompactification

section IsRealcompactSpace

/-- A topological space $X$ is *realcompact* (or *Hewitt--Nachbin realcompact*) if it admits a
closed topological embedding into some product $\mathbb{R}^\iota$ indexed by a type $\iota$ in
the same universe as $X$. -/
def IsRealcompactSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (ι : Type u) (f : X → (ι → ℝ)), IsClosedEmbedding f

/-- Definitional unfolding of `TopologicalSpace.IsRealcompactSpace`. -/
lemma isRealcompactSpace_def (X : Type u) [TopologicalSpace X] :
    IsRealcompactSpace X = ∃ (ι : Type u) (f : X → (ι → ℝ)), IsClosedEmbedding f := rfl

/-- Equivalence characterization of `TopologicalSpace.IsRealcompactSpace`. -/
@[simp, grind =]
theorem isRealcompactSpace_iff (X : Type u) [TopologicalSpace X] :
    IsRealcompactSpace X ↔ ∃ (ι : Type u) (f : X → (ι → ℝ)), IsClosedEmbedding f := Iff.rfl

/-- Every realcompact space is Tychonoff ($T_{3\frac{1}{2}}$). -/
theorem IsRealcompactSpace.t35Space {X : Type u} [TopologicalSpace X]
    (h : IsRealcompactSpace X) : T35Space X :=
  let ⟨_, _, hf⟩ := h; hf.isEmbedding.t35Space

/-- Every realcompact space is Hausdorff ($T_2$). -/
theorem IsRealcompactSpace.t2Space {X : Type u} [TopologicalSpace X]
    (h : IsRealcompactSpace X) : T2Space X :=
  let ⟨_, _, hf⟩ := h; hf.isEmbedding.t2Space

/-- Every realcompact space is completely regular. -/
theorem IsRealcompactSpace.completelyRegularSpace {X : Type u} [TopologicalSpace X]
    (h : IsRealcompactSpace X) : CompletelyRegularSpace X := have := h.t35Space; inferInstance

/-- Every empty topological space is realcompact. -/
theorem IsRealcompactSpace.of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    IsRealcompactSpace X :=
  ⟨PUnit, isEmptyElim, ⟨⟨isInducing_iff_nhds.mpr fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩,
    by rw [Set.range_eq_empty]; exact isClosed_empty⟩⟩

private lemma exists_zeroSet_mem_disjoint_of_isClosedEmbedding {X : Type u} [TopologicalSpace X]
    {ι : Type v} {f : X → (ι → ℝ)} (hf : IsClosedEmbedding f) {p : StoneCech X}
    (hp : p ∉ Set.range (stoneCechUnit (α := X))) :
    ∃ Z ∈ zeroSets (StoneCech X), p ∈ Z ∧ Disjoint Z (Set.range stoneCechUnit) := by
  let g : ι → StoneCech X → OnePoint ℝ := fun i ↦
    stoneCechExtend (OnePoint.continuous_coe.comp ((continuous_apply i).comp hf.continuous))
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦ continuous_stoneCechExtend _
  by_cases hinf : ∃ i : ι, g i p = ∞
  · obtain ⟨i, hi⟩ := hinf
    have h_sep : ∀ n : ℕ, ∃ φ : C(OnePoint ℝ, ℝ),
        φ ∞ = 0 ∧ EqOn φ 1 ((↑) '' Metric.closedBall (0 : ℝ) n) := fun n ↦ by
      have hdisj : Disjoint ({(∞ : OnePoint ℝ)}) ((↑) '' Metric.closedBall (0 : ℝ) n) := by
        rw [Set.disjoint_iff]; rintro _ ⟨rfl, ⟨r, _, hre⟩⟩; exact OnePoint.coe_ne_infty r hre
      obtain ⟨φ, hφ0, hφ1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
        ((isCompact_closedBall (0 : ℝ) n).image OnePoint.continuous_coe).isClosed hdisj
      exact ⟨φ, hφ0 (Set.mem_singleton ∞), hφ1⟩
    choose φ hφ0 hφ1 using h_sep
    refine ⟨⋂ n : ℕ, (g i) ⁻¹' ((φ n) ⁻¹' {0}),
      iInter_mem_zeroSets fun n ↦ preimage_mem_zeroSets_of_continuous (hg_cont i)
        (mem_zeroSets_iff_exists_preimage_singleton.mpr ⟨φ n, rfl⟩),
      by simp [hi, hφ0], ?_⟩
    rw [Set.disjoint_iff]; rintro _ ⟨hpZ, ⟨x, rfl⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |f x i|
    have hmem_ball : f x i ∈ Metric.closedBall (0 : ℝ) n := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hn
    have h1 : φ n (g i (stoneCechUnit x)) = 1 := by
      dsimp only [g]; rw [stoneCechExtend_stoneCechUnit]
      exact hφ1 n ⟨f x i, hmem_ball, rfl⟩
    exact one_ne_zero (h1.symm.trans (Set.mem_iInter.mp hpZ n))
  · push Not at hinf
    choose y hy using fun i ↦ OnePoint.ne_infty_iff_exists.mp (hinf i)
    have h_box : ∀ {U₀ : Set (StoneCech X)} {W₀ : Set (ι → ℝ)}, IsOpen U₀ → p ∈ U₀ →
        IsOpen W₀ → y ∈ W₀ → ∃ x : X, stoneCechUnit x ∈ U₀ ∧ f x ∈ W₀ := by
      intro U₀ W₀ hU₀o hpU₀ hW₀o hyW₀
      obtain ⟨F, V, hV_open, hFV_sub⟩ := isOpen_pi_iff.mp hW₀o y hyW₀
      let O : Set (StoneCech X) := U₀ ∩ ⋂ i ∈ F, (g i) ⁻¹' ((↑) '' V i)
      have hOo : IsOpen O := hU₀o.inter (isOpen_biInter_finset fun i hi ↦
        (OnePoint.isOpen_image_coe.mpr (hV_open i hi).1).preimage (hg_cont i))
      have hpO : p ∈ O := ⟨hpU₀, Set.mem_iInter₂.mpr fun i hi ↦ by
        rw [Set.mem_preimage, ← hy i]; exact ⟨y i, (hV_open i hi).2, rfl⟩⟩
      obtain ⟨_, ⟨⟨hxU₀, hxF⟩, ⟨x, rfl⟩⟩⟩ :=
        mem_closure_iff.mp (denseRange_stoneCechUnit p) O hOo hpO
      refine ⟨x, hxU₀, hFV_sub fun i hi ↦ ?_⟩
      have hmem := Set.mem_iInter₂.mp hxF i hi
      rw [Set.mem_preimage] at hmem; dsimp only [g] at hmem
      rw [stoneCechExtend_stoneCechUnit] at hmem
      obtain ⟨r, hrV, hr_eq⟩ := hmem
      exact (OnePoint.coe_injective hr_eq : r = f x i) ▸ hrV
    have hy_range : y ∈ Set.range f := by
      rw [← hf.isClosed_range.closure_eq, mem_closure_iff]; intro W hWo hyW
      obtain ⟨x, -, hxW⟩ := h_box isOpen_univ (Set.mem_univ p) hWo hyW
      exact ⟨f x, hxW, ⟨x, rfl⟩⟩
    obtain ⟨x₀, hx₀⟩ := hy_range
    obtain ⟨U, U₀, hUo, hU₀o, hpU, hx₀U₀, hUU₀⟩ :=
      t2_separation (fun h ↦ hp ⟨x₀, h.symm⟩ : p ≠ stoneCechUnit x₀)
    obtain ⟨W₀, hW₀o, hW₀⟩ := hf.isEmbedding.isInducing.isOpen_iff.mp
      ((hU₀o.preimage continuous_stoneCechUnit) : IsOpen (stoneCechUnit ⁻¹' U₀))
    have hyW₀ : y ∈ W₀ := by rw [← hx₀]; change x₀ ∈ f ⁻¹' W₀; rw [hW₀]; exact hx₀U₀
    obtain ⟨x, hxU, hxW₀⟩ := h_box hUo hpU hW₀o hyW₀
    have hx_in : x ∈ stoneCechUnit ⁻¹' U₀ := by rw [← hW₀]; exact hxW₀
    exact False.elim (disjoint_left.mp hUU₀ hxU hx_in)

private lemma isRealcompactSpace_of_forall_zeroSet_disjoint {X : Type u} [TopologicalSpace X]
    [T35Space X]
    (h : ∀ p ∈ (Set.range (stoneCechUnit (α := X)))ᶜ,
      ∃ Z ∈ zeroSets (StoneCech X), p ∈ Z ∧ Disjoint Z (Set.range stoneCechUnit)) :
    IsRealcompactSpace X := by
  let ι : Type u := C(X, ℝ)
  let f : X → (ι → ℝ) := fun x φ ↦ φ x
  have hf_cont : Continuous f := continuous_pi fun φ ↦ φ.continuous
  have hf_ind : IsInducing f := by
    rw [isInducing_iff_nhds]; intro x
    refine le_antisymm hf_cont.continuousAt.tendsto.le_comap (le_nhds_iff.mpr fun U hxU hUo ↦ ?_)
    obtain ⟨g, hgc, hgx, hgU⟩ := CompletelyRegularSpace.completely_regular_isOpen x U hUo hxU
    let φ : C(X, ℝ) := ⟨fun y ↦ (g y : ℝ), continuous_subtypeVal.comp hgc⟩
    let W : Set (ι → ℝ) := {z | z φ < 1}
    have hxW : f x ∈ W := by change (g x : ℝ) < 1; rw [hgx]; norm_num
    refine mem_comap.mpr ⟨W, (isOpen_lt (continuous_apply φ) continuous_const).mem_nhds hxW,
      fun y hyW ↦ ?_⟩
    by_contra hyU
    have hg1 : (g y : ℝ) = 1 := congrArg Subtype.val (hgU hyU)
    change (g y : ℝ) < 1 at hyW; rw [hg1] at hyW; exact lt_irrefl (1 : ℝ) hyW
  refine ⟨ι, f, ⟨hf_ind.isEmbedding, ?_⟩⟩
  rw [← closure_subset_iff_isClosed]; intro y hy; by_contra hy_not
  let K : C(X, ℝ) × ℕ → Set (StoneCech X) := fun q ↦
    closure (stoneCechUnit '' {x : X | |q.1 x - y q.1| ≤ (1 : ℝ) / ((q.2 : ℝ) + 1)})
  have h_inter : (⋂ q, K q).Nonempty := by
    by_contra h_ne
    have h_disj : Disjoint (Set.univ : Set (StoneCech X)) (⋂ q, K q) :=
      Set.disjoint_iff_inter_eq_empty.mpr
        (by rw [Set.univ_inter]; exact Set.not_nonempty_iff_eq_empty.mp h_ne)
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subfamily_closed K
      (fun _ ↦ isClosed_closure) h_disj
    let U : Set (ι → ℝ) := ⋂ q ∈ F, {z : ι → ℝ | |z q.1 - y q.1| < (1 : ℝ) / ((q.2 : ℝ) + 1)}
    have hUo : IsOpen U := isOpen_biInter_finset fun q _ ↦
      isOpen_lt ((continuous_apply q.1).sub continuous_const).abs continuous_const
    have hyU : y ∈ U := Set.mem_iInter₂.mpr fun q _ ↦ by
      simp only [Set.mem_ofPred_eq, sub_self, abs_zero]; positivity
    obtain ⟨_, ⟨hxU, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp hy U hUo hyU
    have hx_mem : stoneCechUnit x ∈ Set.univ ∩ ⋂ q ∈ F, K q :=
      ⟨trivial, Set.mem_iInter₂.mpr fun q hq ↦ by
        have hqx : |q.1 x - y q.1| < (1 : ℝ) / ((q.2 : ℝ) + 1) := Set.mem_iInter₂.mp hxU q hq
        exact subset_closure ⟨x, hqx.le, rfl⟩⟩
    exact Set.disjoint_left.mp hF hx_mem.1 hx_mem.2
  obtain ⟨p, hpK⟩ := h_inter
  by_cases hp_range : p ∈ Set.range (stoneCechUnit (α := X))
  · obtain ⟨x₀, rfl⟩ := hp_range
    refine hy_not ⟨x₀, funext fun φ ↦ ?_⟩
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let C : Set X := {x : X | |φ x - y φ| ≤ (1 : ℝ) / ((n : ℝ) + 1)}
    have hCc : IsClosed C := isClosed_le (φ.continuous.sub continuous_const).abs continuous_const
    have hx₀C : x₀ ∈ C := by
      by_contra hx₀_not
      obtain ⟨W, hWo, hW⟩ := isInducing_stoneCechUnit.isOpen_iff.mp hCc.isOpen_compl
      have hx₀W : stoneCechUnit x₀ ∈ W := by change x₀ ∈ stoneCechUnit ⁻¹' W; rw [hW]; exact hx₀_not
      obtain ⟨_, ⟨hqW, ⟨x, hxC, rfl⟩⟩⟩ :=
        mem_closure_iff.mp (Set.mem_iInter.mp hpK (φ, n)) W hWo hx₀W
      have h_not : x ∈ Cᶜ := hW ▸ (hqW : x ∈ stoneCechUnit ⁻¹' W); exact h_not hxC
    have hle : |φ x₀ - y φ| ≤ 1 / ((n : ℝ) + 1) := hx₀C
    exact le_trans hle (hn.le.trans (by simp))
  · obtain ⟨Z, hZ, hpZ, hdisj⟩ := h p hp_range
    obtain ⟨Φ, rfl⟩ := mem_zeroSets_iff_exists_preimage_singleton.mp hZ
    have hΦ_ne : ∀ x : X, Φ (stoneCechUnit x) ≠ 0 := fun x hx ↦
      disjoint_left.mp hdisj hx ⟨x, rfl⟩
    let ψ : C(X, ℝ) := ⟨fun x ↦ (Φ (stoneCechUnit x))⁻¹,
      (Φ.continuous.comp continuous_stoneCechUnit).inv₀ hΦ_ne⟩
    let M : ℝ := |y ψ| + 1
    have hM_pos : 0 < M := by positivity
    have h_bound : K (ψ, 0) ⊆ {q : StoneCech X | M⁻¹ ≤ |Φ q|} := by
      refine closure_minimal ?_ (isClosed_le continuous_const Φ.continuous.abs)
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_ofPred_eq, Nat.cast_zero, zero_add, div_one] at hx
      have hψ_le : |ψ x| ≤ M := calc
        |ψ x| = |(ψ x - y ψ) + y ψ| := by ring_nf
        _ ≤ |ψ x - y ψ| + |y ψ| := abs_add_le _ _
        _ ≤ 1 + |y ψ| := add_le_add_left hx _
        _ = M := by ring
      change M⁻¹ ≤ |Φ (stoneCechUnit x)|
      rw [← inv_inv |Φ (stoneCechUnit x)|,
        inv_le_inv₀ hM_pos (inv_pos.mpr (abs_pos.mpr (hΦ_ne x)))]
      simpa [ψ, abs_inv] using hψ_le
    have hΦp0 : Φ p = 0 := hpZ
    have hp_le : M⁻¹ ≤ |Φ p| := h_bound (Set.mem_iInter.mp hpK (ψ, 0))
    rw [hΦp0, abs_zero] at hp_le
    exact (inv_pos.mpr hM_pos).not_ge hp_le

/-- **Hewitt--Nachbin characterization of realcompactness**: for any Tychonoff ($T_{3\frac{1}{2}}$)
space $X$, the following are equivalent:
1. $X$ is realcompact;
2. the Hewitt realcompactification $\upsilon X$ coincides with $\eta_X(X)$ in $\beta X$;
3. every point of $\beta X \setminus \eta_X(X)$ belongs to a zero set in $\beta X$ disjoint from
   $\eta_X(X)$. -/
theorem isRealcompactSpace_tfae (X : Type u) [TopologicalSpace X] [T35Space X] :
    List.TFAE [
      IsRealcompactSpace X,
      hewittRealcompactification X = Set.range (stoneCechUnit (α := X)),
      ∀ p ∈ (Set.range (stoneCechUnit (α := X)))ᶜ,
        ∃ Z ∈ zeroSets (StoneCech X), p ∈ Z ∧ Disjoint Z (Set.range stoneCechUnit)
    ] := by
  tfae_have 1 → 3 := fun ⟨_, _, hf⟩ _ hp ↦ exists_zeroSet_mem_disjoint_of_isClosedEmbedding hf hp
  tfae_have 3 → 1 := isRealcompactSpace_of_forall_zeroSet_disjoint
  tfae_have 2 ↔ 3 := hewittRealcompactification_eq_range_iff_forall_zeroSet X
  tfae_finish

/-- A Tychonoff space $X$ is realcompact iff $\upsilon X = \eta_X(X)$ in $\beta X$. -/
theorem isRealcompactSpace_iff_hewittRealcompactification_eq_range (X : Type u)
    [TopologicalSpace X] [T35Space X] :
    IsRealcompactSpace X ↔ hewittRealcompactification X = Set.range (stoneCechUnit (α := X)) :=
  (isRealcompactSpace_tfae X).out 1 2

/-- A Tychonoff space $X$ is realcompact iff every point of $\beta X \setminus \eta_X(X)$ is
contained in a zero set of $\beta X$ disjoint from $\eta_X(X)$. -/
theorem isRealcompactSpace_iff_forall_zeroSet_disjoint_range (X : Type u)
    [TopologicalSpace X] [T35Space X] :
    IsRealcompactSpace X ↔
      ∀ p ∈ (Set.range (stoneCechUnit (α := X)))ᶜ,
        ∃ Z ∈ zeroSets (StoneCech X), p ∈ Z ∧ Disjoint Z (Set.range stoneCechUnit) :=
  (isRealcompactSpace_tfae X).out 1 3

/-- Every compact Hausdorff ($T_2$) space is realcompact. -/
theorem IsRealcompactSpace.of_compactSpace {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : IsRealcompactSpace X := by
  have : NormalSpace X := NormalSpace.of_compactSpace_r1Space
  refine (isRealcompactSpace_iff_forall_zeroSet_disjoint_range X).mpr fun p hp ↦ ?_
  have hrange : Set.range (stoneCechUnit (α := X)) = Set.univ := by
    rw [← Set.image_univ, ← (isCompact_univ.image continuous_stoneCechUnit).isClosed.closure_eq,
      Set.image_univ, denseRange_stoneCechUnit.closure_range]
  rw [hrange, Set.compl_univ] at hp; exact False.elim hp

/-- A closed subspace (or domain of a closed topological embedding) of a realcompact space is
realcompact, across arbitrary universes. -/
theorem IsRealcompactSpace.of_isClosedEmbedding {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsRealcompactSpace Y) {f : X → Y}
    (hf : IsClosedEmbedding f) : IsRealcompactSpace X := by
  have : T35Space Y := hY.t35Space; have : T35Space X := hf.isEmbedding.t35Space
  refine (isRealcompactSpace_iff_forall_zeroSet_disjoint_range X).mpr fun p hp ↦ ?_
  let ftilde : StoneCech X → StoneCech Y :=
    stoneCechExtend (continuous_stoneCechUnit.comp hf.continuous)
  have hftilde_cont : Continuous ftilde := continuous_stoneCechExtend _
  have hnot_range : ftilde p ∉ Set.range (stoneCechUnit (α := Y)) := by
    rintro ⟨y, hy⟩
    by_cases hy_range : y ∈ Set.range f
    · obtain ⟨x₀, rfl⟩ := hy_range
      obtain ⟨U, U₀, hUo, hU₀o, hpU, hx₀U₀, hUU₀⟩ :=
        t2_separation (fun h ↦ hp ⟨x₀, h.symm⟩ : p ≠ stoneCechUnit x₀)
      obtain ⟨W, hWo, hW⟩ := hf.isEmbedding.isInducing.isOpen_iff.mp
        ((hU₀o.preimage continuous_stoneCechUnit) : IsOpen (stoneCechUnit ⁻¹' U₀))
      obtain ⟨O, hOo, hO⟩ := isInducing_stoneCechUnit.isOpen_iff.mp hWo
      have hyO : ftilde p ∈ O := by
        rw [← hy]; change f x₀ ∈ stoneCechUnit ⁻¹' O; rw [hO]; change x₀ ∈ f ⁻¹' W; rw [hW]
        exact hx₀U₀
      obtain ⟨_, ⟨⟨hxU, hxO⟩, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp (denseRange_stoneCechUnit p)
        (U ∩ ftilde ⁻¹' O) (hUo.inter (hOo.preimage hftilde_cont)) ⟨hpU, hyO⟩
      have hx_in_O : f x ∈ stoneCechUnit ⁻¹' O := by
        change stoneCechUnit (f x) ∈ O
        rw [Set.mem_preimage] at hxO; dsimp only [ftilde] at hxO
        rwa [stoneCechExtend_stoneCechUnit] at hxO
      rw [hO] at hx_in_O; change x ∈ f ⁻¹' W at hx_in_O; rw [hW] at hx_in_O
      exact disjoint_left.mp hUU₀ hxU hx_in_O
    · obtain ⟨g, hgc, hgy, hg_range⟩ :=
        CompletelyRegularSpace.completely_regular y (Set.range f) hf.isClosed_range hy_range
      let gtilde : StoneCech Y → unitInterval := stoneCechExtend hgc
      have hcomp1 : gtilde ∘ ftilde = fun _ ↦ (1 : unitInterval) := by
        refine stoneCech_hom_ext ((continuous_stoneCechExtend hgc).comp hftilde_cont)
          continuous_const (funext fun x ↦ ?_)
        dsimp only [Function.comp_apply, ftilde]; rw [stoneCechExtend_stoneCechUnit]
        exact (stoneCechExtend_stoneCechUnit hgc (f x)).trans (hg_range ⟨x, rfl⟩)
      have h0 : gtilde (ftilde p) = 0 := by
        rw [← hy]; exact (stoneCechExtend_stoneCechUnit hgc y).trans hgy
      exact zero_ne_one (h0.symm.trans (congrFun hcomp1 p))
  obtain ⟨ZY, hZY, hpZY, hdisjY⟩ :=
    (isRealcompactSpace_iff_forall_zeroSet_disjoint_range Y).mp hY (ftilde p) hnot_range
  refine ⟨ftilde ⁻¹' ZY, preimage_mem_zeroSets_of_continuous hftilde_cont hZY, hpZY, ?_⟩
  rw [Set.disjoint_iff]; rintro _ ⟨hxZ, ⟨x, rfl⟩⟩
  have hxZY : stoneCechUnit (f x) ∈ ZY := by
    rw [Set.mem_preimage] at hxZ; dsimp only [ftilde] at hxZ
    rwa [stoneCechExtend_stoneCechUnit] at hxZ
  exact disjoint_left.mp hdisjY hxZY ⟨f x, rfl⟩

/-- Homeomorphic spaces preserve realcompactness across arbitrary universes. -/
theorem IsRealcompactSpace.of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsRealcompactSpace X) (e : X ≃ₜ Y) :
    IsRealcompactSpace Y := hX.of_isClosedEmbedding e.symm.isClosedEmbedding

/-- Homeomorphisms preserve realcompactness. -/
theorem Homeomorph.isRealcompactSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsRealcompactSpace X ↔ IsRealcompactSpace Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Every regular $T_0$ (hence $T_1$ / $T_3$) Lindelöf space is realcompact. -/
theorem IsRealcompactSpace.of_regularSpace_lindelofSpace {X : Type u} [TopologicalSpace X]
    [RegularSpace X] [T0Space X] [LindelofSpace X] : IsRealcompactSpace X := by
  by_cases hne : Nonempty X
  · have : NormalSpace X := NormalSpace.of_regularSpace_lindelofSpace; have : T35Space X := ⟨⟩
    refine (isRealcompactSpace_iff_forall_zeroSet_disjoint_range X).mpr fun p hp ↦ ?_
    have hp_sep : ∀ x : X, ∃ f : C(StoneCech X, ℝ),
        f p = 0 ∧ f (stoneCechUnit x) = 1 := fun x ↦ by
      have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
      obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed
        isClosed_singleton isClosed_singleton
        (disjoint_singleton.mpr (fun h ↦ hp ⟨x, h.symm⟩ : p ≠ stoneCechUnit x))
      exact ⟨f, hf0 (Set.mem_singleton p), hf1 (Set.mem_singleton _)⟩
    choose f hf0 hf1 using hp_sep
    let U : X → Set X := fun x ↦ {y : X | (1 / 2 : ℝ) < f x (stoneCechUnit y)}
    have hUo : ∀ x, IsOpen (U x) := fun x ↦
      isOpen_lt continuous_const ((f x).continuous.comp continuous_stoneCechUnit)
    have hcov : (Set.univ : Set X) ⊆ ⋃ x, U x := fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, by change (1 / 2 : ℝ) < f x (stoneCechUnit x); rw [hf1 x]; norm_num⟩
    obtain ⟨g, hsub⟩ :=
      (isLindelof_univ : IsLindelof (Set.univ : Set X)).indexed_countable_subcover U hUo hcov
    refine ⟨⋂ n : ℕ, (f (g n)) ⁻¹' Set.Iic (1 / 2),
      iInter_mem_zeroSets fun n ↦ preimage_Iic_mem_zeroSets (f (g n)) (1 / 2), ?_, ?_⟩
    · refine Set.mem_iInter.mpr fun n ↦ ?_; change f (g n) p ≤ 1 / 2; rw [hf0 (g n)]; norm_num
    · rw [Set.disjoint_iff]; rintro _ ⟨hxZ, ⟨x, rfl⟩⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hsub (Set.mem_univ x))
      exact not_lt_of_ge (Set.mem_iInter.mp hxZ n : f (g n) (stoneCechUnit x) ≤ 1 / 2) hn
  · rw [not_nonempty_iff] at hne; exact IsRealcompactSpace.of_isEmpty X

/-- Every pseudocompact realcompact space is compact. -/
theorem IsRealcompactSpace.compactSpace_of_isPseudocompact {X : Type u} [TopologicalSpace X]
    (h : IsRealcompactSpace X) [IsPseudocompact X] : CompactSpace X := by
  have : T35Space X := h.t35Space
  suffices hsurj : Function.Surjective (stoneCechUnit (α := X)) from
    (isEmbedding_stoneCechUnit.toHomeomorphOfSurjective hsurj).symm.compactSpace
  intro p; by_contra hp
  obtain ⟨Z, hZ, hpZ, hdisj⟩ :=
    (isRealcompactSpace_iff_forall_zeroSet_disjoint_range X).mp h p hp
  obtain ⟨Φ, rfl⟩ := mem_zeroSets_iff_exists_preimage_singleton.mp hZ
  have hΦ_ne : ∀ x : X, Φ (stoneCechUnit x) ≠ 0 := fun x hx ↦
    disjoint_left.mp hdisj hx ⟨x, rfl⟩
  let ψ : C(X, ℝ) := ⟨fun x ↦ (Φ (stoneCechUnit x))⁻¹,
    (Φ.continuous.comp continuous_stoneCechUnit).inv₀ hΦ_ne⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    (IsPseudocompact.isBounded_range ψ)
  let M : ℝ := max R 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : Set.range (stoneCechUnit (α := X)) ⊆ {q : StoneCech X | M⁻¹ ≤ |Φ q|} := by
    rintro _ ⟨x, rfl⟩
    have hx_ball : dist (ψ x) 0 ≤ R := Metric.mem_closedBall.mp (hR ⟨x, rfl⟩)
    rw [dist_zero_right, Real.norm_eq_abs] at hx_ball
    change M⁻¹ ≤ |Φ (stoneCechUnit x)|
    rw [← inv_inv |Φ (stoneCechUnit x)|,
      inv_le_inv₀ hM_pos (inv_pos.mpr (abs_pos.mpr (hΦ_ne x)))]
    have hle : |ψ x| ≤ M := hx_ball.trans (le_max_left R 1)
    simpa only [ψ, ContinuousMap.coe_mk, abs_inv] using hle
  have huniv : Set.univ ⊆ {q : StoneCech X | M⁻¹ ≤ |Φ q|} := by
    rw [← denseRange_stoneCechUnit.closure_range]
    exact closure_minimal hsub (isClosed_le continuous_const Φ.continuous.abs)
  have hΦp0 : Φ p = 0 := hpZ
  have hp_le : M⁻¹ ≤ |Φ p| := huniv (Set.mem_univ p)
  rw [hΦp0, abs_zero] at hp_le; exact (inv_pos.mpr hM_pos).not_ge hp_le

/-- Every countably compact topological space is pseudocompact. -/
theorem IsPseudocompact.of_countablyCompactSpace {X : Type*} [TopologicalSpace X]
    [CountablyCompactSpace X] : IsPseudocompact X := by
  rw [isPseudocompact_iff]; intro f
  let U : ℕ → Set X := fun n ↦ {x : X | |f x| < (n : ℝ) + 1}
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ isOpen_lt f.continuous.abs continuous_const
  have hcov : (Set.univ : Set X) ⊆ ⋃ n, U n := fun x _ ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt |f x|
    exact Set.mem_iUnion.mpr ⟨n, lt_trans hn (lt_add_one (n : ℝ))⟩
  obtain ⟨t, ht⟩ := CountablyCompactSpace.isCountablyCompact_univ.elim_finite_subcover hUo hcov
  rw [Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))]
  refine ⟨((t.sup id : ℕ) : ℝ) + 1, ?_⟩
  rintro _ ⟨x, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  obtain ⟨n, hnt, hxn⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  have hn_le : (n : ℝ) ≤ (t.sup id : ℕ) := Nat.cast_le.mpr (Finset.le_sup (f := id) hnt)
  exact le_of_lt (lt_of_lt_of_le hxn (by linarith))

/-- The real line $\mathbb{R}$ is realcompact. -/
theorem isRealcompactSpace_real : IsRealcompactSpace ℝ :=
  ⟨PUnit, fun x _ ↦ x, (Homeomorph.funUnique PUnit ℝ).symm.isClosedEmbedding⟩

/-- Every finite Cartesian power $\mathbb{R}^n$ is realcompact. -/
theorem isRealcompactSpace_pi_fin_real (n : ℕ) : IsRealcompactSpace (Fin n → ℝ) :=
  ⟨Fin n, id, IsClosedEmbedding.id⟩

/-- Every finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` is realcompact. -/
theorem isRealcompactSpace_euclideanSpace (n : ℕ) :
    IsRealcompactSpace (EuclideanSpace ℝ (Fin n)) :=
  (isRealcompactSpace_pi_fin_real n).of_homeomorph
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.symm

/-- **Negative witness for `IsRealcompactSpace` (non-Tychonoff)**: the indiscrete two-point
space `WithTopology (Fin 2) ⊤` is `[Nontrivial]` yet not realcompact. -/
theorem not_isRealcompactSpace_indiscrete_fin_two :
    ¬ IsRealcompactSpace (WithTopology (Fin 2) ⊤) := fun h ↦
  not_t35Space_indiscrete_fin_two h.t35Space

/-- **Negative witness for `IsRealcompactSpace` (Tychonoff)**: the space of countable ordinals
`FirstUncountableOrdinal` is `[Nontrivial]`, $T_5$ (hence $T_{3\frac{1}{2}}$), locally compact,
and countably compact, yet not realcompact. -/
theorem not_isRealcompactSpace_firstUncountableOrdinal :
    ¬ IsRealcompactSpace FirstUncountableOrdinal := fun h ↦ by
  have hcc : CountablyCompactSpace FirstUncountableOrdinal :=
    countablyCompactSpace_firstUncountableOrdinal
  have hps : IsPseudocompact FirstUncountableOrdinal :=
    IsPseudocompact.of_countablyCompactSpace
  exact not_compactSpace_firstUncountableOrdinal h.compactSpace_of_isPseudocompact

/-- Positive non-vacuity witness: there exists a nontrivial realcompact topological space. -/
theorem exists_isRealcompactSpace :
    ∃ (X : Type) (_ : Nontrivial X) (t : TopologicalSpace X), @IsRealcompactSpace X t :=
  ⟨ℝ, inferInstance, inferInstance, isRealcompactSpace_real⟩

/-- Negative non-tautology witness: there exists a nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space
that is not realcompact. -/
theorem exists_t35Space_not_isRealcompactSpace :
    ∃ (X : Type 1) (_ : Nontrivial X) (t : TopologicalSpace X),
      @T35Space X t ∧ ¬ @IsRealcompactSpace X t :=
  ⟨FirstUncountableOrdinal, inferInstance, inferInstance,
    have := t5Space_firstUncountableOrdinal; inferInstance,
    not_isRealcompactSpace_firstUncountableOrdinal⟩

end IsRealcompactSpace

end TopologicalSpace
