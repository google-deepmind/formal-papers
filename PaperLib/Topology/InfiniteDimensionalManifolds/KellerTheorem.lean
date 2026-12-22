module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.DisjointMaps
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import PaperLib.Topology.Manifold.TorunczykCharacterization

/-!
# Keller's Theorem, Countable Products of Absolute Retracts, and Convex General Position

This module develops (under standard Lean axioms) general-position theorems for Toruńczyk's
disjoint-maps property on
countable products and infinite-dimensional compact convex sets, sharpness in Lean with standard
axioms and base-case
witnesses, and the resulting `@[megatheorem_corollary]` consequences of
`PaperLib.TopologicalSpace.torunczyk_hilbertCube_characterization`:

1. **Under standard Lean axioms, general-position theorems and sharpness witnesses**:
   - `TopologicalSpace.hasTorunczykDisjointMapsProperty_pi_nat_of_frequently_nontrivial`: every
     countable product $\prod_{n \in \mathbb{N}} X_n$ of pseudo-metric spaces with infinitely many
     nontrivial factors satisfies Toruńczyk's disjoint-maps property.
   - `TopologicalSpace.hasTorunczykDisjointMapsProperty_of_compact_convex_metrizable` and
     `TopologicalSpace.hasTorunczykDisjointMapsProperty_of_compact_convex`: every
     infinite-dimensional compact metrizable convex subset $K$ of a locally convex real topological
     vector space satisfies Toruńczyk's disjoint-maps property.
   - `TopologicalSpace.unitIntervalTailPUnit`,
     `TopologicalSpace.not_nonempty_unitInterval_prod_punit_homeomorph_hilbertCube`,
     `TopologicalSpace.unitInterval_compact_convex_finiteDimensional_sharpness`, and
     `TopologicalSpace.unitCubeSeq_keller_base_case_witness`: sharpness under standard Lean axioms
     counterexamples
     and base-case witnesses for countable products and Keller's theorem.
2. **Factor stabilization, countable products, and the Keller–Klee–Toruńczyk theorem**
   (`@[megatheorem_corollary]`):
   - Metric-free compact-AR factor stabilization $Q \times Y \simeq_t Q$, $Y \times Q \simeq_t Q$,
     $Y \times X \simeq_t Q$, and $X \times Y \simeq_t Q$;
   - Countable products of compact absolute retracts with infinitely many nontrivial factors
     ($\prod_{n \in \mathbb{N}} X_n \simeq_t Q$, $X^{\mathbb{N}} \simeq_t Q$, and countable
     products of nontrivial compact metrizable convex sets);
   - The Keller–Klee–Toruńczyk theorem: every infinite-dimensional compact metrizable convex subset
     $K$ of a locally convex real topological vector space (and in particular every
     infinite-dimensional compact convex subset of a real normed space) is homeomorphic to
     `TopologicalSpace.HilbertCube`.

## Main declarations

- `TopologicalSpace.hasTorunczykDisjointMapsProperty_pi_nat_of_frequently_nontrivial`: proved in
  standard Lean axioms, disjoint-maps property for countable products with infinitely many
  nontrivial factors.
- `TopologicalSpace.hasTorunczykDisjointMapsProperty_of_compact_convex_metrizable`,
  `TopologicalSpace.hasTorunczykDisjointMapsProperty_of_compact_convex`: proved in Lean with
  standard axioms, disjoint-maps
  property for infinite-dimensional compact convex sets in locally convex real spaces.
- `TopologicalSpace.unitIntervalTailPUnit`,
  `TopologicalSpace.not_nonempty_unitInterval_prod_punit_homeomorph_hilbertCube`,
  `TopologicalSpace.unitInterval_compact_convex_finiteDimensional_sharpness`,
  `TopologicalSpace.unitCubeSeq_keller_base_case_witness`: sharpness under standard Lean axioms
  counterexamples and
  base-case witness.
- `TopologicalSpace.nonempty_hilbertCube_prod_homeomorph_of_compactSpace`,
  `TopologicalSpace.nonempty_prod_hilbertCube_homeomorph_of_compactSpace`,
  `TopologicalSpace.nonempty_prod_homeomorph_hilbertCube_left`,
  `TopologicalSpace.nonempty_prod_homeomorph_hilbertCube_right`: metric-free compact-AR factor
  stabilization for $Q$.
- `TopologicalSpace.nonempty_pi_nat_homeomorph_hilbertCube_of_frequently_nontrivial`,
  `TopologicalSpace.nonempty_pi_nat_homeomorph_hilbertCube`,
  `TopologicalSpace.nonempty_nat_pow_homeomorph_hilbertCube`,
  `TopologicalSpace.nonempty_pi_nat_convex_homeomorph_hilbertCube`: countable products of compact
  absolute retracts and compact convex sets are homeomorphic to $Q$.
- `TopologicalSpace.nonempty_homeomorph_hilbertCube_of_compact_convex`,
  `TopologicalSpace.nonempty_homeomorph_hilbertCube_of_compact_convex_normedSpace`: the
  Keller–Klee–Toruńczyk theorem for locally convex real topological vector spaces and normed
  spaces.

## References

* Nicolas Monod, Omer Tamuz, Lizzy Teryoshin, *Groups with the fixed-point property*,
  arXiv:2610.18070 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped PiCountable Pointwise

universe u v

namespace TopologicalSpace

/-! ### 1. standard Lean axioms General-Position Theorems -/

section GeneralPosition

/-- Every countable product $\prod_{n \in \mathbb{N}} X_n$ of pseudo-metric spaces (equipped with
the scoped `PiCountable.pseudoMetricSpace` metric) having infinitely many nontrivial factors
satisfies `TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
theorem hasTorunczykDisjointMapsProperty_pi_nat_of_frequently_nontrivial
    (X : ℕ → Type u) [∀ n, PseudoMetricSpace (X n)]
    (hfreq : ∃ᶠ n in Filter.atTop, Nontrivial (X n)) :
    HasTorunczykDisjointMapsProperty (∀ n : ℕ, X n) := by
  classical
  rw [hasTorunczykDisjointMapsProperty_iff_forall_dist_lt]
  intro ε hε f g hf hg
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  obtain ⟨N, hN_ge, hN_nt⟩ := Filter.frequently_atTop.mp hfreq N₀
  obtain ⟨a, b, hab⟩ := hN_nt
  have hN_lt : (2⁻¹ : ℝ) ^ N < ε :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hN_ge).trans_lt hN₀
  let f' : HilbertCube → ∀ n : ℕ, X n := fun z ↦ Function.update (f z) N a
  let g' : HilbertCube → ∀ n : ℕ, X n := fun z ↦ Function.update (g z) N b
  have hcont_upd : ∀ (h : HilbertCube → ∀ n : ℕ, X n), Continuous h →
      ∀ c : X N, Continuous (fun z ↦ Function.update (h z) N c) := by
    intro h hh c
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = N
    · subst hi
      rw [show (fun z ↦ Function.update (h z) i c i) = fun _ ↦ c from
        funext fun z ↦ Function.update_self i c (h z)]
      exact continuous_const
    · rw [show (fun z ↦ Function.update (h z) N c i) = (fun p : ∀ n, X n ↦ p i) ∘ h from
        funext fun z ↦ Function.update_of_ne hi c (h z)]
      exact (continuous_apply i).comp hh
  have hdist_upd : ∀ (x : ∀ n : ℕ, X n) (c : X N),
      dist x (Function.update x N c) ≤ (2⁻¹ : ℝ) ^ N := fun x c ↦ by
    rw [PiCountable.dist_eq_tsum, tsum_eq_single N]
    · simpa only [Encodable.encode_nat] using min_le_left ((2⁻¹ : ℝ) ^ N) _
    · intro i hi
      simp only [Function.update_of_ne hi, dist_self,
        min_eq_right (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ Encodable.encode i)]
  refine ⟨f', g', hcont_upd f hf a, hcont_upd g hg b,
    fun z ↦ (hdist_upd (f z) a).trans_lt hN_lt,
    fun z ↦ (hdist_upd (g z) b).trans_lt hN_lt, ?_⟩
  rw [Set.disjoint_iff]
  rintro x ⟨⟨z₁, rfl⟩, ⟨z₂, h₂⟩⟩
  have hcoord : g' z₂ N = f' z₁ N := congrFun h₂ N
  simp only [g', f', Function.update_self] at hcoord
  exact hab hcoord.symm

private lemma nonempty_of_not_module_finite_vectorSpan {E : Type u} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K)) : K.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  rw [vectorSpan_empty] at hK_inf
  exact hK_inf inferInstance

private lemma exists_notMem_affineSpan_of_not_module_finite {E : Type u} [AddCommGroup E]
    [Module ℝ E] {K s : Set E} (hs : s.Finite) (hK_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    ∃ q ∈ K, q ∉ affineSpan ℝ s := by
  by_contra! hsub
  have hle : vectorSpan ℝ K ≤ vectorSpan ℝ s :=
    (vectorSpan_mono ℝ hsub).trans_eq
      ((AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ s)).symm.trans
        (direction_affineSpan ℝ s))
  have : FiniteDimensional ℝ (vectorSpan ℝ s) := finite_vectorSpan_of_finite ℝ hs
  exact hK_inf
    (Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))

private lemma exists_symm_convex_open_nhds_zero_dist_lt
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} [MetrizableSpace ↥K] (hK_comp : IsCompact K) {r : ℝ} (hr : 0 < r) :
    let : MetricSpace ↥K := metrizableSpaceMetric ↥K
    ∃ V : Set E, (0 : E) ∈ V ∧ IsOpen V ∧ Convex ℝ V ∧ (∀ v ∈ V, -v ∈ V) ∧
      ∀ (y : ↥K) (v : E), v ∈ V → (hyv : y.val + v ∈ K) → dist y ⟨y.val + v, hyv⟩ < r := by
  intro
  have hlocal : ∀ x : ↥K, ∃ (O W : Set E), IsOpen O ∧ Subtype.val ⁻¹' O = Metric.ball x (r / 2) ∧
      IsOpen W ∧ (0 : E) ∈ W ∧ ∀ u ∈ W, ∀ v ∈ W, x.val + u + v ∈ O := by
    intro x
    obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp (isOpen_ball (x := x) (ε := r / 2))
    have hxO : x.val ∈ O := by
      have : x ∈ Metric.ball x (r / 2) := mem_ball_self (half_pos hr)
      rwa [← hO_eq] at this
    have hcont : Continuous (fun p : E × E ↦ x.val + p.1 + p.2) :=
      (continuous_const.add continuous_fst).add continuous_snd
    have hpre : (fun p : E × E ↦ x.val + p.1 + p.2) ⁻¹' O ∈ 𝓝 ((0 : E), (0 : E)) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hO_open.mem_nhds hxO)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨A, hA, B, hB, hAB⟩ := hpre
    refine ⟨O, interior (A ∩ B), hO_open, hO_eq, isOpen_interior,
      mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hA hB), fun u hu v hv ↦ ?_⟩
    exact hAB (show (u, v) ∈ A ×ˢ B from ⟨(interior_subset hu).1, (interior_subset hv).2⟩)
  choose O W hO_open hO_eq hW_open hW_zero hW_add using hlocal
  let U : ↥K → Set E := fun x ↦ (fun y ↦ y - x.val) ⁻¹' W x
  have hU_open : ∀ x : ↥K, IsOpen (U x) := fun x ↦
    (hW_open x).preimage (continuous_id.sub continuous_const)
  have hK_cov : K ⊆ ⋃ x : ↥K, U x := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, by simpa [U] using hW_zero ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover U hU_open hK_cov
  have hW₀_nhds : (⋂ x ∈ s, W x) ∈ 𝓝 (0 : E) :=
    (Filter.biInter_mem s.finite_toSet).mpr fun x _ ↦ (hW_open x).mem_nhds (hW_zero x)
  obtain ⟨V₀, ⟨hV₀_zero, hV₀_open, hV₀_conv⟩, hV₀_sub⟩ :=
    (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp hW₀_nhds
  refine ⟨V₀ ∩ (-V₀), ⟨hV₀_zero, by simpa using hV₀_zero⟩,
    hV₀_open.inter hV₀_open.neg, hV₀_conv.inter hV₀_conv.neg,
    fun v ⟨hv₁, hv₂⟩ ↦ ⟨hv₂, by simpa using hv₁⟩, ?_⟩
  intro y v hv hyv
  have hy_cov : y.val ∈ ⋃ x ∈ s, U x := hs y.property
  rw [mem_iUnion₂] at hy_cov
  obtain ⟨x, hxs, hyx⟩ := hy_cov
  have hvx : v ∈ W x := mem_iInter₂.mp (hV₀_sub hv.1) x hxs
  have hyO : y.val ∈ O x := by
    have h := hW_add x (y.val - x.val) hyx 0 (hW_zero x)
    simpa [add_sub_cancel] using h
  have hyvO : y.val + v ∈ O x := by
    have h := hW_add x (y.val - x.val) hyx v hvx
    simpa [add_sub_cancel] using h
  have hd₁ : dist y x < r / 2 := by
    have : y ∈ Subtype.val ⁻¹' O x := hyO
    rwa [hO_eq x, mem_ball] at this
  have hd₂ : dist ⟨y.val + v, hyv⟩ x < r / 2 := by
    have : (⟨y.val + v, hyv⟩ : ↥K) ∈ Subtype.val ⁻¹' O x := hyvO
    rwa [hO_eq x, mem_ball] at this
  calc dist y ⟨y.val + v, hyv⟩ ≤ dist y x + dist x ⟨y.val + v, hyv⟩ := dist_triangle _ _ _
    _ = dist y x + dist ⟨y.val + v, hyv⟩ x := by rw [dist_comm x]
    _ < r / 2 + r / 2 := add_lt_add hd₁ hd₂
    _ = r := add_halves r

private lemma exists_finite_affine_approx_of_compact_convex
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K : Set E} [MetrizableSpace ↥K] (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {V : Set E} (hV_zero : (0 : E) ∈ V) (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    (hV_symm : ∀ v ∈ V, -v ∈ V) :
    ∃ (t : Finset ↥K) (S : ↥K → ↥K), Continuous S ∧
      (∀ y : ↥K, (S y).val ∈ affineSpan ℝ (Subtype.val '' (t : Set ↥K))) ∧
      (∀ y : ↥K, (S y).val - y.val ∈ V) := by
  classical
  let : MetricSpace ↥K := metrizableSpaceMetric ↥K
  let T : ↥K → Set E := fun p ↦ (fun y ↦ y - p.val) ⁻¹' V
  have hT_open : ∀ p : ↥K, IsOpen (T p) := fun p ↦
    hV_open.preimage (continuous_id.sub continuous_const)
  have hK_cov : K ⊆ ⋃ p : ↥K, T p := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, by simpa [T] using hV_zero⟩
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover T hT_open hK_cov
  let U : ↥K → Set ↥K := fun p ↦ Subtype.val ⁻¹' T p
  have hU_open : ∀ p : ↥K, IsOpen (U p) := fun p ↦ (hT_open p).preimage continuous_subtypeVal
  let ψ : ↥K → ↥K → ℝ := fun p y ↦ if (U p)ᶜ = ∅ then 1 else Metric.infDist y (U p)ᶜ
  have hψ_cont : ∀ p : ↥K, Continuous (ψ p) := fun p ↦ by
    by_cases h : (U p)ᶜ = ∅
    · rw [show ψ p = fun _ ↦ 1 from funext fun _ ↦ ite_eq_left h]
      exact continuous_const
    · rw [show ψ p = fun y ↦ Metric.infDist y (U p)ᶜ from funext fun _ ↦ ite_eq_right h]
      exact Metric.continuous_infDist_pt (U p)ᶜ
  have hψ_nonneg : ∀ p y : ↥K, 0 ≤ ψ p y := fun p y ↦ by
    dsimp [ψ]
    split_ifs
    · exact zero_le_one
    · exact Metric.infDist_nonneg
  have hψ_pos_iff : ∀ p y : ↥K, 0 < ψ p y ↔ y ∈ U p := fun p y ↦ by
    dsimp [ψ]
    split_ifs with h
    · refine ⟨fun _ ↦ ?_, fun _ ↦ zero_lt_one⟩
      by_contra hy
      have : y ∈ (U p)ᶜ := hy
      rw [h] at this
      exact this
    · have hne : (U p)ᶜ.Nonempty := Set.ne_empty_iff_nonempty.mp h
      simpa using ((hU_open p).isClosed_compl.notMem_iff_infDist_pos hne).symm
  let D : ↥K → ℝ := fun y ↦ ∑ p ∈ t, ψ p y
  have hD_cont : Continuous D := continuous_finsetSum t fun p _ ↦ hψ_cont p
  have hD_pos : ∀ y : ↥K, 0 < D y := fun y ↦ by
    have hy_cov : y.val ∈ ⋃ p ∈ t, T p := ht y.property
    rw [mem_iUnion₂] at hy_cov
    obtain ⟨p₀, hp₀t, hp₀⟩ := hy_cov
    exact Finset.sum_pos' (fun p _ ↦ hψ_nonneg p y) ⟨p₀, hp₀t, (hψ_pos_iff p₀ y).mpr hp₀⟩
  let φ : ↥K → ↥K → ℝ := fun p y ↦ ψ p y / D y
  have hφ_cont : ∀ p : ↥K, Continuous (φ p) := fun p ↦
    (hψ_cont p).div hD_cont fun y ↦ (hD_pos y).ne'
  have hφ_nonneg : ∀ p y : ↥K, 0 ≤ φ p y := fun p y ↦ div_nonneg (hψ_nonneg p y) (hD_pos y).le
  have hφ_sum : ∀ y : ↥K, ∑ p ∈ t, φ p y = 1 := fun y ↦ by
    dsimp [φ]
    rw [← Finset.sum_div, div_self (hD_pos y).ne']
  have hφ_supp : ∀ p y : ↥K, φ p y ≠ 0 → p.val - y.val ∈ V := fun p y hne ↦ by
    have hψ_ne : ψ p y ≠ 0 := fun h0 ↦ hne (by simp [φ, h0])
    have hyU : y ∈ U p := (hψ_pos_iff p y).mp ((hψ_nonneg p y).lt_of_ne' hψ_ne)
    simpa [neg_sub] using hV_symm (y.val - p.val) hyU
  let S_val : ↥K → E := fun y ↦ ∑ p ∈ t, φ p y • p.val
  have hS_mem : ∀ y : ↥K, S_val y ∈ K := fun y ↦
    hK_conv.sum_mem (fun p _ ↦ hφ_nonneg p y) (hφ_sum y) (fun p _ ↦ p.property)
  let S : ↥K → ↥K := fun y ↦ ⟨S_val y, hS_mem y⟩
  have hS_cont : Continuous S :=
    (continuous_finsetSum t fun p _ ↦ (hφ_cont p).smul continuous_const).subtype_mk _
  have hS_aff : ∀ y : ↥K, (S y).val ∈ affineSpan ℝ (Subtype.val '' (t : Set ↥K)) := fun y ↦
    (AffineSubspace.convex (affineSpan ℝ (Subtype.val '' (t : Set ↥K)))).sum_mem
      (fun p _ ↦ hφ_nonneg p y) (hφ_sum y)
      fun p hp ↦ subset_affineSpan ℝ _ ⟨p, hp, rfl⟩
  have hS_diff : ∀ y : ↥K, (S y).val - y.val ∈ V := fun y ↦ by
    have heq : (S y).val - y.val =
        ∑ p ∈ t, φ p y • (if φ p y ≠ 0 then p.val - y.val else (0 : E)) := by
      calc (S y).val - y.val = (∑ p ∈ t, φ p y • p.val) - (∑ p ∈ t, φ p y) • y.val := by
            rw [hφ_sum y, one_smul]
        _ = ∑ p ∈ t, φ p y • (p.val - y.val) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun p _ ↦ (smul_sub _ _ _).symm
        _ = ∑ p ∈ t, φ p y • (if φ p y ≠ 0 then p.val - y.val else (0 : E)) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hp : φ p y ≠ 0
            · rw [ite_eq_left hp]
            · push Not at hp
              simp [hp]
    rw [heq]
    refine hV_conv.sum_mem (fun p _ ↦ hφ_nonneg p y) (hφ_sum y) fun p _ ↦ ?_
    by_cases hp : φ p y ≠ 0
    · rw [ite_eq_left hp]
      exact hφ_supp p y hp
    · rw [ite_eq_right hp]
      exact hV_zero
  exact ⟨t, S, hS_cont, hS_aff, hS_diff⟩

private lemma exists_mem_Ioo_dist_convex_combo_lt
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K : Set E} [MetrizableSpace ↥K] (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {q : E} (hq : q ∈ K) {r : ℝ} (hr : 0 < r) :
    let : MetricSpace ↥K := metrizableSpaceMetric ↥K
    ∃ τ : Set.Ioo (0 : ℝ) 1,
      ∀ y : ↥K,
        dist y ⟨(1 - (τ : ℝ)) • y.val + (τ : ℝ) • q,
          hK_conv y.property hq (sub_nonneg.mpr τ.property.2.le) τ.property.1.le
              (by ring)⟩ < r := by
  intro
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  let H : Set.Icc (0 : ℝ) 1 × ↥K → ↥K := fun p ↦
    ⟨(1 - (p.1 : ℝ)) • p.2.val + (p.1 : ℝ) • q,
      hK_conv p.2.property hq (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)⟩
  have hH_cont : Continuous H := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp continuous_snd)).add
      ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)
  let d : Set.Icc (0 : ℝ) 1 × ↥K → ℝ := fun p ↦ dist p.2 (H p)
  have hd_cont : Continuous d := continuous_snd.dist hH_cont
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hsub : ({z₀} : Set (Set.Icc (0 : ℝ) 1)) ×ˢ (Set.univ : Set ↥K) ⊆ d ⁻¹' Set.Iio r := by
    rintro ⟨t, y⟩ ⟨ht, -⟩
    rw [mem_singleton_iff] at ht
    subst ht
    have hHy : H (z₀, y) = y := by
      ext
      simp [H, z₀]
    simpa [d, hHy] using hr
  obtain ⟨U₁, U₂, hU₁_open, -, hz₀_U₁, hU₂_univ, hU_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (isOpen_Iio.preimage hd_cont) hsub
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hU₁_open z₀ (singleton_subset_iff.mp hz₀_U₁)
  let τ : ℝ := min (δ / 2) (1 / 2)
  have hτ_pos : 0 < τ := lt_min (half_pos hδ_pos) (by norm_num)
  have hτ_lt : τ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨τ, hτ_pos.le, hτ_lt.le⟩
  have ht₀_U₁ : t₀ ∈ U₁ := by
    apply hδ_ball
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hle : τ ≤ δ / 2 := min_le_left _ _
    have hz₀_val : (z₀ : ℝ) = 0 := rfl
    rw [hz₀_val, sub_zero, abs_of_pos hτ_pos]
    linarith
  refine ⟨⟨τ, hτ_pos, hτ_lt⟩, fun y ↦ ?_⟩
  exact hU_sub (show (t₀, y) ∈ U₁ ×ˢ U₂ from ⟨ht₀_U₁, hU₂_univ (mem_univ y)⟩)

/-- Every infinite-dimensional compact metrizable convex subset $K$ of a locally convex real
topological vector space $E$ (equipped with `TopologicalSpace.metrizableSpaceMetric ↥K`) satisfies
`TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
theorem hasTorunczykDisjointMapsProperty_of_compact_convex_metrizable
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} [MetrizableSpace ↥K]
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    let : MetricSpace ↥K := metrizableSpaceMetric ↥K
    HasTorunczykDisjointMapsProperty ↥K := by
  intro
  rw [hasTorunczykDisjointMapsProperty_iff_forall_dist_lt]
  intro ε hε f g hf hg
  obtain ⟨V, hV_zero, hV_open, hV_conv, hV_symm, hV_dist⟩ :=
    exists_symm_convex_open_nhds_zero_dist_lt hK_comp (half_pos hε)
  obtain ⟨t, S, hS_cont, hS_aff, hS_diff⟩ :=
    exists_finite_affine_approx_of_compact_convex hK_comp hK_conv hV_zero hV_open hV_conv hV_symm
  have hS_dist : ∀ y : ↥K, dist y (S y) < ε / 2 := fun y ↦ by
    have hadd : y.val + ((S y).val - y.val) = (S y).val := add_sub_cancel y.val (S y).val
    have hmem : y.val + ((S y).val - y.val) ∈ K := by rw [hadd]; exact (S y).property
    have hlt := hV_dist y ((S y).val - y.val) (hS_diff y) hmem
    have hsub_eq : (⟨y.val + ((S y).val - y.val), hmem⟩ : ↥K) = S y := Subtype.ext hadd
    rwa [hsub_eq] at hlt
  obtain ⟨q, hq_mem, hq_notMem⟩ :=
    exists_notMem_affineSpan_of_not_module_finite (t.finite_toSet.image Subtype.val) hK_inf
  obtain ⟨τ, hτ_dist⟩ :=
    exists_mem_Ioo_dist_convex_combo_lt hK_comp hK_conv hq_mem (half_pos hε)
  let shift : ↥K → ↥K := fun y ↦
    ⟨(1 - (τ : ℝ)) • y.val + (τ : ℝ) • q,
      hK_conv y.property hq_mem (sub_nonneg.mpr τ.property.2.le) τ.property.1.le (by ring)⟩
  have hshift_cont : Continuous shift :=
    ((continuous_const.smul continuous_subtypeVal).add continuous_const).subtype_mk _
  let f' : HilbertCube → ↥K := S ∘ f
  let g' : HilbertCube → ↥K := shift ∘ S ∘ g
  refine ⟨f', g', hS_cont.comp hf, hshift_cont.comp (hS_cont.comp hg),
    fun z ↦ (hS_dist (f z)).trans (half_lt_self hε),
    fun z ↦ (dist_triangle (g z) (S (g z)) (shift (S (g z)))).trans_lt
      ((add_lt_add (hS_dist (g z)) (hτ_dist (S (g z)))).trans_eq (add_halves ε)), ?_⟩
  rw [Set.disjoint_iff]
  rintro x ⟨⟨z₁, rfl⟩, ⟨z₂, h₂⟩⟩
  set A : AffineSubspace ℝ E := affineSpan ℝ (Subtype.val '' (t : Set ↥K))
  have ha₁ : (S (f z₁)).val ∈ A := hS_aff (f z₁)
  have ha₂ : (S (g z₂)).val ∈ A := hS_aff (g z₂)
  have hval : (1 - (τ : ℝ)) • (S (g z₂)).val + (τ : ℝ) • q = (S (f z₁)).val :=
      congrArg Subtype.val h₂
  have hq_eq : q = ((τ : ℝ)⁻¹ • ((S (f z₁)).val -ᵥ (S (g z₂)).val)) +ᵥ (S (g z₂)).val := by
    have hsub : (τ : ℝ) • (q - (S (g z₂)).val) = (S (f z₁)).val - (S (g z₂)).val := by
      rw [← hval, smul_sub, sub_smul, one_smul]
      abel
    have hinv := congrArg ((τ : ℝ)⁻¹ • ·) hsub
    rw [inv_smul_smul₀ τ.property.1.ne'] at hinv
    rw [vsub_eq_sub, vadd_eq_add, ← hinv, sub_add_cancel]
  have hq_in_A : q ∈ A := by
    rw [hq_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem A.direction (τ : ℝ)⁻¹ (AffineSubspace.vsub_mem_direction ha₁ ha₂)) ha₂
  exact hq_notMem hq_in_A

/-- Every infinite-dimensional compact convex subset $K$ of a metric locally convex real
topological vector space $E$ satisfies `TopologicalSpace.HasTorunczykDisjointMapsProperty` in its
induced subtype metric. -/
theorem hasTorunczykDisjointMapsProperty_of_compact_convex
    {E : Type u} [AddCommGroup E] [Module ℝ E] [MetricSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    HasTorunczykDisjointMapsProperty ↥K :=
  @HasTorunczykDisjointMapsProperty.of_homeomorph ↥K ↥K
    (metrizableSpaceMetric ↥K).toPseudoMetricSpace (isCompact_iff_compactSpace.mp hK_comp)
    inferInstance (Homeomorph.refl ↥K)
    (hasTorunczykDisjointMapsProperty_of_compact_convex_metrizable hK_comp hK_conv hK_inf)

end GeneralPosition

/-! ### 2. Sharpness Counterexamples (under standard Lean axioms) and Base-Case Witnesses -/

section SharpnessAndBaseCases

/-- Countable family of compact absolute retracts whose zeroth factor is the closed unit interval
$[0, 1]$ and whose tail factors are one-point spaces `PUnit`, witnessing sharpness of the
infinitely-many-nontrivial-factors hypothesis in countable products. -/
abbrev unitIntervalTailPUnit (n : ℕ) : Type :=
  Nat.casesOn n (Set.Icc (0 : ℝ) 1) (fun _ ↦ PUnit)

/-- Canonical `TopologicalSpace` instance on `TopologicalSpace.unitIntervalTailPUnit n`. -/
instance instTopologicalSpaceUnitIntervalTailPUnit :
    ∀ n : ℕ, TopologicalSpace (unitIntervalTailPUnit n)
  | 0 => (inferInstance : TopologicalSpace (Set.Icc (0 : ℝ) 1))
  | _ + 1 => (inferInstance : TopologicalSpace PUnit)

/-- Canonical `CompactSpace` instance on `TopologicalSpace.unitIntervalTailPUnit n`. -/
instance instCompactSpaceUnitIntervalTailPUnit :
    ∀ n : ℕ, CompactSpace (unitIntervalTailPUnit n)
  | 0 => (inferInstance : CompactSpace (Set.Icc (0 : ℝ) 1))
  | _ + 1 => (inferInstance : CompactSpace PUnit)

private lemma isAbsoluteRetractForMetrizable_punit :
    IsAbsoluteRetractForMetrizable PUnit := by
  refine isAbsoluteRetractForMetrizable_of_metrizableSpace_of_extensor fun Z _ _ s _ f ↦ ?_
  refine ⟨ContinuousMap.const Z PUnit.unit, ContinuousMap.ext fun z ↦ Subsingleton.elim _ _⟩

/-- Sharpness of the frequently-nontrivial hypothesis for countable products of compact absolute
retracts: every factor of `TopologicalSpace.unitIntervalTailPUnit` is compact and belongs to
`TopologicalSpace.IsAbsoluteRetractForMetrizable`, factor $0$ is nontrivial, only finitely many
factors are nontrivial, the product is homeomorphic to $[0, 1]$, and the product is not
homeomorphic to `TopologicalSpace.HilbertCube`. -/
theorem not_nonempty_unitInterval_prod_punit_homeomorph_hilbertCube :
    (∀ n : ℕ, CompactSpace (unitIntervalTailPUnit n)) ∧
      (∀ n : ℕ, IsAbsoluteRetractForMetrizable (unitIntervalTailPUnit n)) ∧
      Nontrivial (unitIntervalTailPUnit 0) ∧
      ¬ (∃ᶠ n in Filter.atTop, Nontrivial (unitIntervalTailPUnit n)) ∧
      Nonempty ((∀ n : ℕ, unitIntervalTailPUnit n) ≃ₜ Set.Icc (0 : ℝ) 1) ∧
      ¬ Nonempty ((∀ n : ℕ, unitIntervalTailPUnit n) ≃ₜ HilbertCube) := by
  have hAR : ∀ n : ℕ, IsAbsoluteRetractForMetrizable (unitIntervalTailPUnit n) := fun n ↦ by
    cases n with
    | zero => exact isAbsoluteRetractForMetrizable_unitInterval
    | succ _ => exact isAbsoluteRetractForMetrizable_punit
  have hnotFreq : ¬ (∃ᶠ n in Filter.atTop, Nontrivial (unitIntervalTailPUnit n)) := by
    rw [Filter.not_frequently]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ _ => exact not_nontrivial PUnit
  let e : (∀ n : ℕ, unitIntervalTailPUnit n) ≃ₜ Set.Icc (0 : ℝ) 1 :=
    { toFun := fun f ↦ f 0
      invFun := fun t n ↦ Nat.casesOn n t (fun _ ↦ PUnit.unit)
      left_inv := fun f ↦ funext fun n ↦ by
        cases n with
        | zero => rfl
        | succ _ => exact Subsingleton.elim _ _
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_apply 0
      continuous_invFun := continuous_pi fun n ↦ by
        cases n with
        | zero => exact continuous_id
        | succ _ => exact continuous_const }
  exact ⟨fun n ↦ inferInstance, hAR, (inferInstance : Nontrivial (Set.Icc (0 : ℝ) 1)), hnotFreq,
    ⟨e⟩, fun ⟨eQ⟩ ↦ not_nonempty_unitInterval_homeomorph_hilbertCube ⟨e.symm.trans eQ⟩⟩

/-- Sharpness of the infinite-dimensionality hypothesis in Keller's theorem: the closed unit
interval $[0, 1] \subseteq \mathbb{R}$ is compact, convex, nonempty, and finite-dimensional, yet
not homeomorphic to `TopologicalSpace.HilbertCube`. -/
theorem unitInterval_compact_convex_finiteDimensional_sharpness :
    IsCompact (Set.Icc (0 : ℝ) 1) ∧
      Convex ℝ (Set.Icc (0 : ℝ) 1) ∧
      (Set.Icc (0 : ℝ) 1).Nonempty ∧
      Module.Finite ℝ (vectorSpan ℝ (Set.Icc (0 : ℝ) 1)) ∧
      ¬ Nonempty (↥(Set.Icc (0 : ℝ) 1) ≃ₜ HilbertCube) :=
  ⟨isCompact_Icc, convex_Icc 0 1, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, inferInstance,
    not_nonempty_unitInterval_homeomorph_hilbertCube⟩

/-- Base-case (under standard Lean axioms) witness for Keller's theorem: inside the locally convex
real Fréchet space
$\mathbb{N} \to \mathbb{R}$, the unit cube $\prod_{n \in \mathbb{N}} [0, 1]$ is compact, convex,
metrizable, infinite-dimensional, and unconditionally homeomorphic to
`TopologicalSpace.HilbertCube`. -/
theorem unitCubeSeq_keller_base_case_witness :
    IsCompact (Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) ∧
      Convex ℝ (Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) ∧
      MetrizableSpace ↥(Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ (Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1)) ∧
      Nonempty (↥(Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) ≃ₜ HilbertCube) := by
  classical
  let K : Set (ℕ → ℝ) := Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_conv : Convex ℝ K := convex_pi fun _ _ ↦ convex_Icc 0 1
  have hK_met : MetrizableSpace ↥K := by
    let : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
    exact inferInstance
  have hK_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K) := by
    intro hfin
    have h0 : (0 : ℕ → ℝ) ∈ K := fun _ _ ↦ Set.left_mem_Icc.mpr zero_le_one
    have hsingle : ∀ n : ℕ, Pi.single n (1 : ℝ) ∈ K := fun n m _ ↦ by
      by_cases hm : m = n
      · subst hm
        simp [Set.right_mem_Icc.mpr zero_le_one]
      · simp [Pi.single_eq_of_ne hm, Set.left_mem_Icc.mpr zero_le_one]
    have hmem : ∀ n : ℕ, Pi.single n (1 : ℝ) ∈ vectorSpan ℝ K := fun n ↦ by
      simpa using vsub_mem_vectorSpan ℝ (hsingle n) h0
    let v : ℕ → vectorSpan ℝ K := fun n ↦ ⟨Pi.single n (1 : ℝ), hmem n⟩
    have hli : LinearIndependent ℝ v := by
      refine LinearIndependent.of_comp (vectorSpan ℝ K).subtype ?_
      rw [linearIndependent_iff']
      intro s c hc i his
      have heval : (∑ j ∈ s, c j • Pi.single j (1 : ℝ)) i = 0 := congrFun hc i
      rw [Finset.sum_apply, Finset.sum_eq_single i] at heval
      · simpa using heval
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji.symm]
      · intro hi
        exact absurd his hi
    exact Infinite.not_finite hli.finite
  let e : ↥K ≃ₜ HilbertCube :=
    { toFun := fun x n ↦ ⟨x.val n, x.property n (mem_univ n)⟩
      invFun := fun z ↦ ⟨fun n ↦ (z n).val, fun n _ ↦ (z n).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun n ↦
        ((continuous_apply n).comp continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        (continuous_pi fun n ↦ continuous_subtypeVal.comp (continuous_apply n)).subtype_mk _ }
  exact ⟨hK_comp, hK_conv, hK_met, hK_inf, ⟨e⟩⟩

end SharpnessAndBaseCases

/-! ### 3. Factor Stabilization, Countable Products, and the Keller–Klee–Toruńczyk Theorem -/

section KellerAndProducts

/-- Metric-free compact absolute-retract factor stabilization on the right: for every compact
topological space $Y$ belonging to `TopologicalSpace.IsAbsoluteRetractForMetrizable`,
`HilbertCube × Y` is homeomorphic to `TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_hilbertCube_prod_homeomorph_of_compactSpace
    {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    (hARY : IsAbsoluteRetractForMetrizable Y) :
    Nonempty ((HilbertCube × Y) ≃ₜ HilbertCube) := by
  have : MetrizableSpace Y := hARY.metrizableSpace
  let : MetricSpace Y := metrizableSpaceMetric Y
  exact PaperLib.TopologicalSpace.nonempty_hilbertCube_prod_homeomorph Y hARY

/-- Metric-free compact absolute-retract factor stabilization on the left: for every compact
topological space $Y$ belonging to `TopologicalSpace.IsAbsoluteRetractForMetrizable`,
`Y × HilbertCube` is homeomorphic to `TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_prod_hilbertCube_homeomorph_of_compactSpace
    {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    (hARY : IsAbsoluteRetractForMetrizable Y) :
    Nonempty ((Y × HilbertCube) ≃ₜ HilbertCube) := by
  obtain ⟨e⟩ := nonempty_hilbertCube_prod_homeomorph_of_compactSpace hARY
  exact ⟨(Homeomorph.prodComm Y HilbertCube).trans e⟩

/-- Metric-free left compact-AR factor stabilization: if $X$ is homeomorphic to
`TopologicalSpace.HilbertCube` and $Y$ is a compact absolute retract for metrizable spaces, then
`Y × X` is homeomorphic to `TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_prod_homeomorph_hilbertCube_left
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : Nonempty (X ≃ₜ HilbertCube)) [CompactSpace Y]
    (hARY : IsAbsoluteRetractForMetrizable Y) :
    Nonempty ((Y × X) ≃ₜ HilbertCube) := by
  obtain ⟨eX⟩ := hX
  obtain ⟨e⟩ := nonempty_prod_hilbertCube_homeomorph_of_compactSpace hARY
  exact ⟨((Homeomorph.refl Y).prodCongr eX).trans e⟩

/-- Metric-free right compact-AR factor stabilization: if $X$ is homeomorphic to
`TopologicalSpace.HilbertCube` and $Y$ is a compact absolute retract for metrizable spaces, then
`X × Y` is homeomorphic to `TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_prod_homeomorph_hilbertCube_right
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : Nonempty (X ≃ₜ HilbertCube)) [CompactSpace Y]
    (hARY : IsAbsoluteRetractForMetrizable Y) :
    Nonempty ((X × Y) ≃ₜ HilbertCube) := by
  obtain ⟨eX⟩ := hX
  obtain ⟨e⟩ := nonempty_hilbertCube_prod_homeomorph_of_compactSpace hARY
  exact ⟨(eX.prodCongr (Homeomorph.refl Y)).trans e⟩

/-- **Countable product theorem for compact absolute retracts**: every countable product
$\prod_{n \in \mathbb{N}} X_n$ of compact spaces belonging to
`TopologicalSpace.IsAbsoluteRetractForMetrizable` with infinitely many nontrivial factors is
homeomorphic to `TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_pi_nat_homeomorph_hilbertCube_of_frequently_nontrivial
    {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)]
    (hAR : ∀ n, IsAbsoluteRetractForMetrizable (X n))
    (hfreq : ∃ᶠ n in Filter.atTop, Nontrivial (X n)) :
    Nonempty ((∀ n : ℕ, X n) ≃ₜ HilbertCube) := by
  have : ∀ n, MetrizableSpace (X n) := fun n ↦ (hAR n).metrizableSpace
  let : ∀ n, MetricSpace (X n) := fun n ↦ metrizableSpaceMetric (X n)
  let : MetricSpace (∀ n : ℕ, X n) := PiCountable.metricSpace
  exact PaperLib.TopologicalSpace.nonempty_homeomorph_hilbertCube_of_disjointMaps
    (∀ n : ℕ, X n)
    (IsAbsoluteRetractForMetrizable.countable_pi hAR)
    (hasTorunczykDisjointMapsProperty_pi_nat_of_frequently_nontrivial X hfreq)

/-- Every countable product $\prod_{n \in \mathbb{N}} X_n$ of nontrivial compact absolute retracts
for metrizable spaces is homeomorphic to `TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_pi_nat_homeomorph_hilbertCube
    {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nontrivial (X n)] (hAR : ∀ n, IsAbsoluteRetractForMetrizable (X n)) :
    Nonempty ((∀ n : ℕ, X n) ≃ₜ HilbertCube) :=
  nonempty_pi_nat_homeomorph_hilbertCube_of_frequently_nontrivial hAR
    (Filter.Frequently.of_forall inferInstance)

/-- Every countable power $X^{\mathbb{N}}$ of a nontrivial compact absolute retract for metrizable
spaces is homeomorphic to `TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_nat_pow_homeomorph_hilbertCube
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [Nontrivial X]
    (hAR : IsAbsoluteRetractForMetrizable X) :
    Nonempty ((ℕ → X) ≃ₜ HilbertCube) :=
  nonempty_pi_nat_homeomorph_hilbertCube (X := fun _ : ℕ ↦ X) fun _ ↦ hAR

/-- Every countable product of nontrivial compact metrizable convex subsets of locally convex real
topological vector spaces is homeomorphic to `TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_pi_nat_convex_homeomorph_hilbertCube
    {E : ℕ → Type u} [∀ n, AddCommGroup (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, TopologicalSpace (E n)] [∀ n, IsTopologicalAddGroup (E n)]
    [∀ n, ContinuousSMul ℝ (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
    {K : ∀ n, Set (E n)} [∀ n, MetrizableSpace ↥(K n)] [∀ n, Nontrivial ↥(K n)]
    (hK_comp : ∀ n, IsCompact (K n)) (hK_conv : ∀ n, Convex ℝ (K n)) :
    Nonempty ((∀ n : ℕ, ↥(K n)) ≃ₜ HilbertCube) := by
  have : ∀ n, CompactSpace ↥(K n) := fun n ↦ isCompact_iff_compactSpace.mp (hK_comp n)
  refine nonempty_pi_nat_homeomorph_hilbertCube fun n ↦
    isAbsoluteRetractForMetrizable_of_convex ?_ (hK_conv n)
  exact Set.nonempty_coe_sort.mp inferInstance

/-- **The Keller–Klee–Toruńczyk theorem**: every infinite-dimensional compact metrizable convex
subset $K$ of a locally convex real topological vector space $E$ is homeomorphic to the Hilbert
cube `TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_hilbertCube_of_compact_convex
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} [MetrizableSpace ↥K]
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    Nonempty (↥K ≃ₜ HilbertCube) := by
  have hK_ne : K.Nonempty := nonempty_of_not_module_finite_vectorSpan hK_inf
  let : MetricSpace ↥K := metrizableSpaceMetric ↥K
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  exact PaperLib.TopologicalSpace.nonempty_homeomorph_hilbertCube_of_disjointMaps ↥K
    (isAbsoluteRetractForMetrizable_of_convex hK_ne hK_conv)
    (hasTorunczykDisjointMapsProperty_of_compact_convex_metrizable hK_comp hK_conv hK_inf)

/-- **Keller's theorem in normed spaces**: every infinite-dimensional compact convex subset $K$ of
a real normed vector space $E$ is homeomorphic to `TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_hilbertCube_of_compact_convex_normedSpace
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_inf : ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    Nonempty (↥K ≃ₜ HilbertCube) :=
  nonempty_homeomorph_hilbertCube_of_compact_convex hK_comp hK_conv hK_inf

end KellerAndProducts

end TopologicalSpace
