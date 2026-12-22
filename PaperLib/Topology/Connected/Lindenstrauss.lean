module

public import PaperLib.Topology.Cardinal.ProductWeightCellularity
public import PaperLib.Topology.Connected.Pelczynski
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ExtremallyDisconnected

import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.ContinuousMap.Ideals
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.NatEmbedding

/-!
# Lindenstrauss–Pełczyński $\ell_\infty$ Isomorphism and Separable Stonean Function Spaces

Stone–Čech bounded extension isometry, Stone–Weierstrass $d(C(X, \mathbb{K})) = w(X)$,
Gelfand–Kolmogorov maximal-ideal homeomorphisms, Gleason open-subspace extension and sections, and
the Lindenstrauss–Pełczyński isomorphism $C(X, E) \simeq_L[\mathbb{K}] \ell_\infty(\mathbb{N}, E)$
with $d(C(X, \mathbb{K})) = w(X) = 2^{\aleph_0}$ on infinite separable Stonean spaces.

## Main declarations

- `BoundedContinuousFunction.stoneCechLinearIsometryEquiv`: Stone–Čech bounded extension isometry.
- `ContinuousMap.topologicalDensity_eq_topologicalWeight`,
  `ContinuousMap.topologicalDensity_eq_lift_topologicalWeight`: $d(C(X, \mathbb{K})) = w(X)$.
- `ContinuousMap.homeomorphOfRingEquiv`, `ContinuousMap.homeomorphOfAlgEquiv`,
  `ContinuousMap.homeomorphOfContinuousAlgEquiv`: Gelfand–Kolmogorov homeomorphism $X \simeq_t Y$.
- `TopologicalSpace.stoneCechHomeomorphOfEquiv`,
  `TopologicalSpace.exists_continuous_section_stoneCech_nat`,
  `TopologicalSpace.exists_continuous_extend_of_isOpen`,
  `TopologicalSpace.isComplementedSubspaceIso_continuousMap_lpInfty`,
  `TopologicalSpace.isComplementedSubspaceIso_lpInfty_continuousMap`: Gleason retracts, open
  extensions, and mutual complemented embeddings between $C(X, E)$ and $\ell_\infty(\mathbb{N}, E)$.
- `TopologicalSpace.nonempty_continuousLinearEquiv_lpInfty`,
  `TopologicalSpace.topologicalDensity_lpInfty_eq_two_power_aleph0`,
  `TopologicalSpace.topologicalDensity_continuousMap_eq_two_power_aleph0`,
  `TopologicalSpace.topologicalWeight_eq_two_power_aleph0`: Lindenstrauss–Pełczyński theorem and
  $2^{\aleph_0}$ density/weight identities.

## References

* Igor Baskov, *Isomorphic Loday functors of non-homeomorphic spaces*, arXiv:2512.17618 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BoundedContinuousFunction

open Function Metric Set Topology

/-- Continuous Stone–Čech extension of a bounded continuous map $f : \alpha \to_b E$ into a proper
normed group $E$, obtained by extending into the compact closed ball $\overline{B}(0, \|f\|)$. -/
noncomputable def toStoneCech {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    [ProperSpace E] (f : α →ᵇ E) : C(StoneCech α, E) :=
  have : CompactSpace (closedBall (0 : E) ‖f‖) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) ‖f‖)
  let hg : Continuous (fun a : α ↦ (⟨f a, mem_closedBall_zero_iff.mpr (f.norm_coe_le_norm a)⟩ :
      closedBall (0 : E) ‖f‖)) := Continuous.subtype_mk f.continuous _
  ⟨Subtype.val ∘ stoneCechExtend hg, continuous_subtypeVal.comp (continuous_stoneCechExtend hg)⟩

@[simp, grind =] theorem toStoneCech_stoneCechUnit {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [ProperSpace E] (f : α →ᵇ E) (a : α) :
    toStoneCech f (stoneCechUnit a) = f a := by
  have : CompactSpace (closedBall (0 : E) ‖f‖) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) ‖f‖)
  let hg : Continuous (fun x : α ↦ (⟨f x, mem_closedBall_zero_iff.mpr (f.norm_coe_le_norm x)⟩ :
      closedBall (0 : E) ‖f‖)) := Continuous.subtype_mk f.continuous _
  exact congrArg Subtype.val (stoneCechExtend_stoneCechUnit hg a)

/-- The Stone–Čech extension `BoundedContinuousFunction.toStoneCech` preserves the supremum norm. -/
theorem norm_toStoneCech {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    [ProperSpace E] (f : α →ᵇ E) : ‖toStoneCech f‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun z ↦ ?_)
    ((BoundedContinuousFunction.norm_le (norm_nonneg (toStoneCech f))).mpr fun a ↦ ?_)
  · have : CompactSpace (closedBall (0 : E) ‖f‖) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) ‖f‖)
    let hg : Continuous (fun x : α ↦ (⟨f x, mem_closedBall_zero_iff.mpr (f.norm_coe_le_norm x)⟩ :
        closedBall (0 : E) ‖f‖)) := Continuous.subtype_mk f.continuous _
    exact mem_closedBall_zero_iff.mp (stoneCechExtend hg z).property
  · rw [← toStoneCech_stoneCechUnit f a]; exact (toStoneCech f).norm_coe_le_norm (stoneCechUnit a)

/-- Stone–Čech bounded extension as a surjective linear isometry
$(\alpha \to_b E) \simeq_{\ell i}[\mathbb{K}] C(\beta\alpha, E)$ for any topological space $\alpha$,
normed field $\mathbb{K}$, and proper normed space $E$ over $\mathbb{K}$. -/
noncomputable def stoneCechLinearIsometryEquiv (α 𝕜 E : Type*) [TopologicalSpace α] [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] :
    (α →ᵇ E) ≃ₗᵢ[𝕜] C(StoneCech α, E) where
  toFun := toStoneCech
  invFun F := ofNormedAddCommGroup (F ∘ stoneCechUnit)
    (F.continuous.comp continuous_stoneCechUnit) ‖F‖ fun a ↦ F.norm_coe_le_norm (stoneCechUnit a)
  left_inv f := by ext a; exact toStoneCech_stoneCechUnit f a
  right_inv F := by
    let f₀ : α →ᵇ E := ofNormedAddCommGroup (F ∘ stoneCechUnit)
      (F.continuous.comp continuous_stoneCechUnit) ‖F‖ fun a ↦ F.norm_coe_le_norm (stoneCechUnit a)
    exact ContinuousMap.ext fun z ↦ congrFun (denseRange_stoneCechUnit.equalizer
      (toStoneCech f₀).continuous F.continuous (funext fun a ↦ toStoneCech_stoneCechUnit f₀ a)) z
  map_add' f₁ f₂ := ContinuousMap.ext fun z ↦ congrFun (denseRange_stoneCechUnit.equalizer
    (toStoneCech (f₁ + f₂)).continuous (toStoneCech f₁ + toStoneCech f₂).continuous
    (funext fun a ↦ by simp)) z
  map_smul' c f := ContinuousMap.ext fun z ↦ congrFun (denseRange_stoneCechUnit.equalizer
    (toStoneCech (c • f)).continuous (c • toStoneCech f).continuous (funext fun a ↦ by simp)) z
  norm_map' := norm_toStoneCech

theorem stoneCechLinearIsometryEquiv_def (α 𝕜 E : Type*) [TopologicalSpace α] [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] (f : α →ᵇ E) :
    stoneCechLinearIsometryEquiv α 𝕜 E f = toStoneCech f := rfl

@[simp, grind =] theorem stoneCechLinearIsometryEquiv_apply_stoneCechUnit {α 𝕜 E : Type*}
    [TopologicalSpace α] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E]
    (f : α →ᵇ E) (a : α) : stoneCechLinearIsometryEquiv α 𝕜 E f (stoneCechUnit a) = f a :=
  toStoneCech_stoneCechUnit f a

@[simp, grind =] theorem stoneCechLinearIsometryEquiv_symm_apply {α 𝕜 E : Type*}
    [TopologicalSpace α] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E]
    (F : C(StoneCech α, E)) (a : α) :
    (stoneCechLinearIsometryEquiv α 𝕜 E).symm F a = F (stoneCechUnit a) := rfl

end BoundedContinuousFunction

namespace TopologicalSpace

open Cardinal Function Set Topology

universe u v

/-- Continuous surjections do not increase `TopologicalSpace.topologicalDensity` (up to `lift`). -/
theorem topologicalDensity_le_lift_of_continuous_surjective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf_cont : Continuous f) (hf_surj : Surjective f) :
    Cardinal.lift.{u} (topologicalDensity Y) ≤ Cardinal.lift.{v} (topologicalDensity X) := by
  obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity X
  have hfD_dense : Dense (f '' D) := hf_surj.denseRange.dense_image hf_cont hD_dense
  calc Cardinal.lift.{u} (topologicalDensity Y) ≤ Cardinal.lift.{u} #(f '' D) :=
        Cardinal.lift_le.mpr (topologicalDensity_le_card_of_dense hfD_dense)
    _ ≤ Cardinal.lift.{v} #D := Cardinal.mk_image_le_lift
    _ = Cardinal.lift.{v} (topologicalDensity X) := by rw [hD_card]

end TopologicalSpace

namespace ContinuousMap

open Cardinal Function Set TopologicalSpace Topology

universe u v

private lemma topologicalWeight_le_topologicalDensity_real (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Infinite X] :
    topologicalWeight X ≤ topologicalDensity C(X, ℝ) := by
  have : Infinite C(X, ℝ) := by
    obtain ⟨g, _⟩ := exists_topology_isEmbedding_nat X
    exact Infinite.of_injective (fun n : ℕ ↦ (const X (n : ℝ) : C(X, ℝ))) fun _ _ h ↦
      Nat.cast_injective (DFunLike.congr_fun h (g 0))
  obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity C(X, ℝ)
  let ev : X → (↥D → ℝ) := fun x f ↦ f.val x
  have hev_cont : Continuous ev := continuous_pi fun f ↦ f.val.continuous
  have hev_inj : Injective ev := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨g, hgx, hgy, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton : IsClosed ({x} : Set X)) (isClosed_singleton : IsClosed ({y} : Set X))
      (Set.disjoint_singleton.mpr hne)
    obtain ⟨d, hdD, hdg⟩ := Metric.mem_closure_iff.mp (hD_dense g) (1 / 2) (by norm_num)
    have hdx : |0 - d x| < 1 / 2 := by
      simpa [Real.dist_eq, hgx (mem_singleton x)] using (dist_apply_le_dist x).trans_lt hdg
    have hdy : |1 - d y| < 1 / 2 := by
      simpa [Real.dist_eq, hgy (mem_singleton y)] using (dist_apply_le_dist y).trans_lt hdg
    have hdxy : d x = d y := congrFun hxy ⟨d, hdD⟩
    linarith [abs_lt.mp hdx, abs_lt.mp hdy]
  calc topologicalWeight X ≤ topologicalWeight (↥D → ℝ) :=
        topologicalWeight_le_of_isEmbedding (hev_cont.isClosedEmbedding hev_inj).isEmbedding
    _ ≤ max ℵ₀ #↥D := topologicalWeight_pi_real_le_max_aleph0 ↥D
    _ = topologicalDensity C(X, ℝ) := by
        rw [hD_card, max_eq_right (aleph0_le_topologicalDensity (X := C(X, ℝ)))]

private lemma dense_adjoin_rat_in_adjoin_real {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (S : Set C(X, ℝ)) :
    closure (Algebra.adjoin ℚ S : Set C(X, ℝ)) = closure (Algebra.adjoin ℝ S : Set C(X, ℝ)) := by
  have hQ_sub : (Algebra.adjoin ℚ S : Set C(X, ℝ)) ⊆ (Algebra.adjoin ℝ S : Set C(X, ℝ)) := by
    intro f hf
    refine Algebra.adjoin_induction (fun g hg ↦ Algebra.subset_adjoin hg)
      (fun q ↦ ?_) (fun _ _ _ _ ih₁ ih₂ ↦ Subalgebra.add_mem _ ih₁ ih₂)
      (fun _ _ _ _ ih₁ ih₂ ↦ Subalgebra.mul_mem _ ih₁ ih₂) hf
    have hq : algebraMap ℚ C(X, ℝ) q = algebraMap ℝ C(X, ℝ) (q : ℝ) := by ext x; simp
    rw [hq]; exact Subalgebra.algebraMap_mem _ _
  refine Subset.antisymm (closure_mono hQ_sub) (isClosed_closure.closure_subset_iff.mpr ?_)
  intro f hf
  refine Algebra.adjoin_induction (fun g hg ↦ subset_closure (Algebra.subset_adjoin hg))
    (fun r ↦ ?_)
    (fun _ _ _ _ ih₁ ih₂ ↦ (Subalgebra.topologicalClosure (Algebra.adjoin ℚ S)).add_mem ih₁ ih₂)
    (fun _ _ _ _ ih₁ ih₂ ↦ (Subalgebra.topologicalClosure (Algebra.adjoin ℚ S)).mul_mem ih₁ ih₂) hf
  have hcont : Continuous (algebraMap ℝ C(X, ℝ)) :=
    Metric.continuous_iff.mpr fun r ε hε ↦ ⟨ε, hε, fun s hrs ↦ (dist_lt_iff hε).mpr fun _ ↦ hrs⟩
  refine isClosed_closure.closure_subset_iff.mpr ?_
    (image_closure_subset_closure_image hcont ⟨r, Rat.denseRange_cast r, rfl⟩)
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  have hq : algebraMap ℝ C(X, ℝ) (q : ℝ) = algebraMap ℚ C(X, ℝ) q := by ext x; simp
  rw [hq]; exact subset_closure (Subalgebra.algebraMap_mem _ q)

/-- **Stone–Weierstrass Density-Weight Equality**: $d(C(X, \mathbb{R})) = w(X)$ on infinite
compacta. -/
theorem topologicalDensity_eq_topologicalWeight (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Infinite X] :
    topologicalDensity C(X, ℝ) = topologicalWeight X := by
  refine le_antisymm ?_ (topologicalWeight_le_topologicalDensity_real X)
  have hinf_w : ℵ₀ ≤ topologicalWeight X :=
    (aleph0_le_piWeight (X := X)).trans (piWeight_le_topologicalWeight X)
  obtain ⟨B, hB_basis, hB_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  let P : Type u := {p : ↥B × ↥B // Disjoint (closure p.1.val) p.2.valᶜ}
  have hury : ∀ p : P, ∃ f : C(X, ℝ), EqOn f 0 (closure p.val.1.val) ∧ EqOn f 1 p.val.2.valᶜ :=
      fun p ↦ by
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
      (hB_basis.isOpen p.val.2.property).isClosed_compl p.property
    exact ⟨f, hf0, hf1⟩
  choose uFun huFun using hury
  let S : Set C(X, ℝ) := range uFun
  have hsep : (Algebra.adjoin ℝ S).SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨V, hVB, hxV, hynotV⟩ :=
      hB_basis.exists_subset_of_mem_open (mem_compl_singleton_iff.mpr hxy) isOpen_compl_singleton
    obtain ⟨W, hW_open, hxW, hclW⟩ :=
      normal_exists_closure_subset isClosed_singleton (hB_basis.isOpen hVB)
        (singleton_subset_iff.mpr hxV)
    obtain ⟨U, hUB, hxU, hUW⟩ :=
      hB_basis.exists_subset_of_mem_open (singleton_subset_iff.mp hxW) hW_open
    let p : P := ⟨(⟨U, hUB⟩, ⟨V, hVB⟩),
      disjoint_compl_right_iff_subset.mpr ((closure_mono hUW).trans hclW)⟩
    refine ⟨uFun p, ⟨uFun p, Algebra.subset_adjoin (mem_range_self p), rfl⟩, ?_⟩
    rw [(huFun p).1 (subset_closure hxU), (huFun p).2 fun hyV ↦ hynotV hyV (mem_singleton y)]
    exact zero_ne_one
  have hdenseQ : Dense (Algebra.adjoin ℚ S : Set C(X, ℝ)) := by
    rw [dense_iff_closure_eq, dense_adjoin_rat_in_adjoin_real]
    exact congrArg SetLike.coe (subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep)
  have hS_card : #S ≤ topologicalWeight X := by
    calc #S ≤ #P := Cardinal.mk_range_le
      _ ≤ #(↥B × ↥B) := Cardinal.mk_le_of_injective (Subtype.val_injective : Injective Subtype.val)
      _ = #↥B * #↥B := by rw [Cardinal.mk_prod, Cardinal.lift_id]
      _ = topologicalWeight X := by rw [hB_card, Cardinal.mul_eq_self hinf_w]
  have hQ_card : Cardinal.lift.{u} #ℚ ≤ ℵ₀ := Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0
  have hadj_card : #(Algebra.adjoin ℚ S) ≤ topologicalWeight X := by
    have hle := Algebra.lift_cardinalMk_adjoin_le ℚ S
    rw [Cardinal.lift_uzero, Cardinal.lift_uzero] at hle
    exact hle.trans (sup_le (sup_le (hQ_card.trans hinf_w) hS_card) hinf_w)
  exact (topologicalDensity_le_card_of_dense hdenseQ).trans hadj_card

/-- **Stone–Weierstrass Density-Weight Equality (`RCLike` Form)**: lifted $d(C(X, \mathbb{K})) =
w(X)$ for infinite compact Hausdorff $X$ and `RCLike` $\mathbb{K}$. -/
theorem topologicalDensity_eq_lift_topologicalWeight (X : Type u) (𝕜 : Type v) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Infinite X] [RCLike 𝕜] :
    Cardinal.lift.{u} (topologicalDensity C(X, 𝕜)) = Cardinal.lift.{v} (topologicalWeight X) := by
  rw [← topologicalDensity_eq_topologicalWeight X]
  let pairToK : C(X, ℝ) × C(X, ℝ) → C(X, 𝕜) := fun p ↦
    ⟨fun x ↦ (p.1 x : 𝕜) + (p.2 x : 𝕜) * RCLike.I,
      (RCLike.continuous_ofReal.comp p.1.continuous).add
        ((RCLike.continuous_ofReal.comp p.2.continuous).mul continuous_const)⟩
  have hpair_surj : Surjective pairToK := fun f ↦
    ⟨(⟨fun x ↦ RCLike.re (f x), RCLike.continuous_re.comp f.continuous⟩,
      ⟨fun x ↦ RCLike.im (f x), RCLike.continuous_im.comp f.continuous⟩),
      by ext x; exact RCLike.re_add_im (f x)⟩
  have hpair_cont : Continuous pairToK := by
    refine Metric.continuous_iff.mpr fun p ε hε ↦ ⟨ε / 2, half_pos hε, fun q hpq ↦ ?_⟩
    rw [dist_lt_iff hε]; intro x
    have h1 : dist (q.1 x) (p.1 x) < ε / 2 :=
      (dist_apply_le_dist x).trans_lt ((le_max_left _ _).trans_lt hpq)
    have h2 : dist (q.2 x) (p.2 x) < ε / 2 :=
      (dist_apply_le_dist x).trans_lt ((le_max_right _ _).trans_lt hpq)
    have hnormI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
      rcases RCLike.I_mul_I (K := 𝕜) with hI0 | hIsq
      · simp [hI0]
      · have hsq : ‖(RCLike.I : 𝕜)‖ * ‖(RCLike.I : 𝕜)‖ = 1 := by
          rw [← norm_mul, hIsq, norm_neg, norm_one]
        nlinarith [norm_nonneg (RCLike.I : 𝕜)]
    have heq : pairToK q x - pairToK p x =
        ((q.1 x - p.1 x : ℝ) : 𝕜) + ((q.2 x - p.2 x : ℝ) : 𝕜) * RCLike.I := by
      change (q.1 x : 𝕜) + (q.2 x : 𝕜) * RCLike.I - ((p.1 x : 𝕜) + (p.2 x : 𝕜) * RCLike.I) = _
      push_cast; ring
    rw [dist_eq_norm, heq]
    calc ‖((q.1 x - p.1 x : ℝ) : 𝕜) + ((q.2 x - p.2 x : ℝ) : 𝕜) * RCLike.I‖
        ≤ ‖((q.1 x - p.1 x : ℝ) : 𝕜)‖ + ‖((q.2 x - p.2 x : ℝ) : 𝕜) * RCLike.I‖ := norm_add_le _ _
      _ = |q.1 x - p.1 x| + |q.2 x - p.2 x| * ‖(RCLike.I : 𝕜)‖ := by
          rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
      _ ≤ |q.1 x - p.1 x| + |q.2 x - p.2 x| * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hnormI (abs_nonneg _))
      _ < ε / 2 + ε / 2 := by simpa [Real.dist_eq] using add_lt_add h1 h2
      _ = ε := add_halves ε
  have hprod_dens : topologicalDensity (C(X, ℝ) × C(X, ℝ)) ≤ topologicalDensity C(X, ℝ) := by
    obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity C(X, ℝ)
    have hinfD : ℵ₀ ≤ #D := hD_card ▸ (by
      rw [topologicalDensity_eq_topologicalWeight X]
      exact (aleph0_le_piWeight (X := X)).trans (piWeight_le_topologicalWeight X))
    have hcard_prod : #(D ×ˢ D : Set (C(X, ℝ) × C(X, ℝ))) = #D * #D := by
      have heq : #(D ×ˢ D : Set (C(X, ℝ) × C(X, ℝ))) = #(↥D × ↥D) := Cardinal.mk_congr
        { toFun := fun p ↦ (⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩)
          invFun := fun p ↦ ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [heq, Cardinal.mk_prod, Cardinal.lift_id]
    calc topologicalDensity (C(X, ℝ) × C(X, ℝ)) ≤ #(D ×ˢ D : Set (C(X, ℝ) × C(X, ℝ))) :=
          topologicalDensity_le_card_of_dense (hD_dense.prod hD_dense)
      _ = topologicalDensity C(X, ℝ) := by rw [hcard_prod, Cardinal.mul_eq_self hinfD, hD_card]
  have hle_fwd : Cardinal.lift.{u, max u v} (topologicalDensity C(X, 𝕜)) ≤
      Cardinal.lift.{max u v, u} (topologicalDensity C(X, ℝ)) :=
    (topologicalDensity_le_lift_of_continuous_surjective hpair_cont hpair_surj).trans
      (Cardinal.lift_le.mpr hprod_dens)
  have hre_surj : Surjective (fun f : C(X, 𝕜) ↦ (⟨fun x ↦ RCLike.re (f x),
      RCLike.continuous_re.comp f.continuous⟩ : C(X, ℝ))) := fun g ↦
    ⟨⟨fun x ↦ algebraMap ℝ 𝕜 (g x), RCLike.continuous_ofReal.comp g.continuous⟩, by ext x; simp⟩
  have hre_cont : Continuous (fun f : C(X, 𝕜) ↦ (⟨fun x ↦ RCLike.re (f x),
      RCLike.continuous_re.comp f.continuous⟩ : C(X, ℝ))) := by
    refine Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hfg ↦ ?_⟩
    rw [dist_lt_iff hε] at hfg ⊢; intro x
    have hx : ‖g x - f x‖ < ε := by simpa [dist_eq_norm] using hfg x
    simpa [Real.dist_eq, ← map_sub] using (RCLike.norm_re_le_norm (g x - f x)).trans_lt hx
  have hle_bwd : Cardinal.lift.{max u v, u} (topologicalDensity C(X, ℝ)) ≤
      Cardinal.lift.{u, max u v} (topologicalDensity C(X, 𝕜)) :=
    topologicalDensity_le_lift_of_continuous_surjective hre_cont hre_surj
  have hEq : Cardinal.lift.{u, max u v} (topologicalDensity C(X, 𝕜)) =
      Cardinal.lift.{max u v, u} (topologicalDensity C(X, ℝ)) := le_antisymm hle_fwd hle_bwd
  exact hEq.trans (congrFun Cardinal.lift_umax.{u, v} (topologicalDensity C(X, ℝ)))

section GelfandKolmogorov

/-- Unique point correspondence $f(x) = 0 \iff (e f)(y) = 0$ for $e : C(X, \mathbb{K}) \simeq_{+*}
C(Y, \mathbb{K})$ on compact Hausdorff spaces. -/
theorem existsUnique_zero_of_ringEquiv {X Y 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [RCLike 𝕜]
    (e : C(X, 𝕜) ≃+* C(Y, 𝕜)) (y : Y) :
    ∃! x : X, ∀ f : C(X, 𝕜), f x = 0 ↔ e f y = 0 := by
  have : (idealOfSet 𝕜 ({y}ᶜ : Set Y)).IsMaximal := idealOf_compl_singleton_isMaximal 𝕜 y
  let I : Ideal C(X, 𝕜) := (idealOfSet 𝕜 ({y}ᶜ : Set Y)).comap e.toRingHom
  have hI_max : I.IsMaximal := Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
  obtain ⟨x, hx⟩ := (ideal_isMaximal_iff I).mp hI_max
  have hiff : ∀ f : C(X, 𝕜), f x = 0 ↔ e f y = 0 := fun f ↦ by
    simpa only [I, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      mem_idealOfSet_compl_singleton] using SetLike.ext_iff.mp hx f
  refine ⟨x, hiff, fun x' hx' ↦ ?_⟩
  by_contra hne
  obtain ⟨g, hgx', hgx, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton : IsClosed ({x'} : Set X)) (isClosed_singleton : IsClosed ({x} : Set X))
    (Set.disjoint_singleton.mpr hne)
  let gK : C(X, 𝕜) := ⟨fun z ↦ (g z : 𝕜), RCLike.continuous_ofReal.comp g.continuous⟩
  have hgx'0 : gK x' = 0 := by simp [gK, hgx' (mem_singleton x')]
  have hgx1 : gK x = 1 := by simp [gK, hgx (mem_singleton x)]
  exact one_ne_zero (hgx1.symm.trans ((hiff gK).mpr ((hx' gK).mp hgx'0)))

/-- Continuity of $\varphi : Y \to X$ satisfying $f(\varphi(y)) = 0 \iff (e f)(y) = 0$ for
$e : C(X, \mathbb{K}) \simeq_{+*} C(Y, \mathbb{K})$. -/
theorem continuous_zeroMap_of_ringEquiv {X Y 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [RCLike 𝕜]
    (e : C(X, 𝕜) ≃+* C(Y, 𝕜)) (φ : Y → X)
    (hφ : ∀ (y : Y) (f : C(X, 𝕜)), f (φ y) = 0 ↔ e f y = 0) :
    Continuous φ := by
  rw [continuous_iff_isClosed]; intro F hF
  have hEq : φ ⁻¹' F = ⋂ f ∈ idealOfSet 𝕜 Fᶜ, {y : Y | e f y = 0} := by
    ext y
    simp only [mem_preimage, mem_iInter, Set.mem_ofPred]
    refine ⟨fun hyF f hf ↦ (hφ y f).mp (mem_idealOfSet.mp hf (by simpa using hyF)), fun hall ↦ ?_⟩
    by_contra hyF
    obtain ⟨g, hgF, hgy, -⟩ := exists_continuous_zero_one_of_isClosed hF isClosed_singleton
      (Set.disjoint_singleton_right.mpr hyF)
    let gK : C(X, 𝕜) := ⟨fun z ↦ (g z : 𝕜), RCLike.continuous_ofReal.comp g.continuous⟩
    have hgK_mem : gK ∈ idealOfSet 𝕜 Fᶜ := mem_idealOfSet.mpr fun z hz ↦ by
      simp [gK, hgF (compl_compl F ▸ hz)]
    have hgy1 : gK (φ y) = 1 := by simp [gK, hgy (mem_singleton (φ y))]
    exact one_ne_zero (hgy1.symm.trans ((hφ y gK).mpr (hall gK hgK_mem)))
  rw [hEq]; exact isClosed_biInter fun f _ ↦ isClosed_eq (e f).continuous continuous_const

/-- **Gelfand–Kolmogorov Theorem**: every ring isomorphism $C(X, \mathbb{K}) \simeq_{+*}
C(Y, \mathbb{K})$ between compact Hausdorff spaces over `RCLike` $\mathbb{K}$ induces
$X \simeq_t Y$. -/
noncomputable def homeomorphOfRingEquiv {X Y 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [RCLike 𝕜]
    (e : C(X, 𝕜) ≃+* C(Y, 𝕜)) : X ≃ₜ Y where
  toFun x := (existsUnique_zero_of_ringEquiv e.symm x).exists.choose
  invFun y := (existsUnique_zero_of_ringEquiv e y).exists.choose
  left_inv x := by
    have hψ : ∀ g : C(Y, 𝕜),
        g (existsUnique_zero_of_ringEquiv e.symm x).exists.choose = 0 ↔ e.symm g x = 0 :=
      (existsUnique_zero_of_ringEquiv e.symm x).exists.choose_spec
    exact (existsUnique_zero_of_ringEquiv e
      (existsUnique_zero_of_ringEquiv e.symm x).exists.choose).unique
      (existsUnique_zero_of_ringEquiv e _).exists.choose_spec
      fun f ↦ by simpa [e.symm_apply_apply] using (hψ (e f)).symm
  right_inv y := by
    have hφ : ∀ f : C(X, 𝕜),
        f (existsUnique_zero_of_ringEquiv e y).exists.choose = 0 ↔ e f y = 0 :=
      (existsUnique_zero_of_ringEquiv e y).exists.choose_spec
    exact (existsUnique_zero_of_ringEquiv e.symm
      (existsUnique_zero_of_ringEquiv e y).exists.choose).unique
      (existsUnique_zero_of_ringEquiv e.symm _).exists.choose_spec
      fun g ↦ by simpa [e.apply_symm_apply] using (hφ (e.symm g)).symm
  continuous_toFun := continuous_zeroMap_of_ringEquiv e.symm _
    fun x ↦ (existsUnique_zero_of_ringEquiv e.symm x).exists.choose_spec
  continuous_invFun := continuous_zeroMap_of_ringEquiv e _
    fun y ↦ (existsUnique_zero_of_ringEquiv e y).exists.choose_spec

theorem homeomorphOfRingEquiv_apply_spec {X Y 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [RCLike 𝕜]
    (e : C(X, 𝕜) ≃+* C(Y, 𝕜)) (x : X) (g : C(Y, 𝕜)) :
    g (homeomorphOfRingEquiv e x) = 0 ↔ e.symm g x = 0 :=
  (existsUnique_zero_of_ringEquiv e.symm x).exists.choose_spec g

theorem homeomorphOfRingEquiv_symm_apply_spec {X Y 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [RCLike 𝕜]
    (e : C(X, 𝕜) ≃+* C(Y, 𝕜)) (y : Y) (f : C(X, 𝕜)) :
    f ((homeomorphOfRingEquiv e).symm y) = 0 ↔ e f y = 0 :=
  (existsUnique_zero_of_ringEquiv e y).exists.choose_spec f

/-- **Gelfand–Kolmogorov Theorem ($\mathbb{K}$-Algebra Form)**: every algebra isomorphism
$C(X, \mathbb{K}) \simeq_a[\mathbb{K}] C(Y, \mathbb{K})$ induces $X \simeq_t Y$. -/
noncomputable def homeomorphOfAlgEquiv {X Y 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [RCLike 𝕜]
    (e : C(X, 𝕜) ≃ₐ[𝕜] C(Y, 𝕜)) : X ≃ₜ Y :=
  homeomorphOfRingEquiv e.toRingEquiv

theorem homeomorphOfAlgEquiv_def {X Y 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [RCLike 𝕜] (e : C(X, 𝕜) ≃ₐ[𝕜] C(Y, 𝕜)) :
    homeomorphOfAlgEquiv e = homeomorphOfRingEquiv e.toRingEquiv := rfl

/-- **Gelfand–Kolmogorov Theorem (Continuous $\mathbb{K}$-Algebra Form)**: every topological algebra
isomorphism $C(X, \mathbb{K}) \simeq_A[\mathbb{K}] C(Y, \mathbb{K})$ induces $X \simeq_t Y$. -/
noncomputable def homeomorphOfContinuousAlgEquiv {X Y 𝕜 : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [RCLike 𝕜]
    (e : C(X, 𝕜) ≃A[𝕜] C(Y, 𝕜)) : X ≃ₜ Y :=
  homeomorphOfAlgEquiv e.toAlgEquiv

theorem homeomorphOfContinuousAlgEquiv_def {X Y 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [RCLike 𝕜]
    (e : C(X, 𝕜) ≃A[𝕜] C(Y, 𝕜)) :
    homeomorphOfContinuousAlgEquiv e = homeomorphOfAlgEquiv e.toAlgEquiv := rfl

end GelfandKolmogorov

/-- Precomposition with a continuous surjection $p : Y \twoheadrightarrow X$ between compact spaces
defines a linear isometry $C(X, E) \hookrightarrow_{\ell i}[\mathbb{K}] C(Y, E)$. -/
noncomputable def compRightLinearIsometry {X Y 𝕜 E : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : C(Y, X)) (hp : Surjective p) :
    C(X, E) →ₗᵢ[𝕜] C(Y, E) where
  toFun f := f.comp p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun y ↦ f.norm_coe_le_norm (p y))
    ((ContinuousMap.norm_le _ (norm_nonneg (f.comp p))).mpr fun x ↦ by
      obtain ⟨y, rfl⟩ := hp x; exact (f.comp p).norm_coe_le_norm y)

theorem compRightLinearIsometry_def {X Y 𝕜 E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : C(Y, X)) (hp : Surjective p) (f : C(X, E)) :
    compRightLinearIsometry (𝕜 := 𝕜) (E := E) p hp f = f.comp p := rfl

@[simp, grind =] theorem compRightLinearIsometry_apply {X Y 𝕜 E : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : C(Y, X)) (hp : Surjective p) (f : C(X, E)) (y : Y) :
    compRightLinearIsometry (𝕜 := 𝕜) (E := E) p hp f y = f (p y) := rfl

/-- Precomposition with a continuous map $s : X \to Y$ between compact spaces defines a contractive
continuous linear map $C(Y, E) \to_L[\mathbb{K}] C(X, E)$. -/
noncomputable def compRightCLM {X Y 𝕜 E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (s : C(X, Y)) : C(Y, E) →L[𝕜] C(X, E) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ g.comp s, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun g ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦ g.norm_coe_le_norm (s x))

theorem compRightCLM_def {X Y 𝕜 E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (s : C(X, Y)) (g : C(Y, E)) :
    compRightCLM (𝕜 := 𝕜) (E := E) s g = g.comp s := rfl

@[simp, grind =] theorem compRightCLM_apply {X Y 𝕜 E : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : C(X, Y)) (g : C(Y, E)) (x : X) :
    compRightCLM (𝕜 := 𝕜) (E := E) s g x = g (s x) := rfl

open scoped ENNReal in
/-- Sequence evaluation $C(X, E) \to_L[\mathbb{K}] \ell_\infty(\mathbb{N}, E)$ along
$x : \mathbb{N} \to X$ on a compact space $X$. -/
noncomputable def seqEvalCLM {X 𝕜 E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : ℕ → X) :
    C(X, E) →L[𝕜] lp (fun _ : ℕ ↦ E) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun n ↦ g (x n), lp.memℓp_infty_of_forall_le ‖g‖ fun n ↦
        g.norm_coe_le_norm (x n)⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl } 1
    (fun g ↦ by
      rw [one_mul]; exact lp.norm_le_of_forall_le (norm_nonneg g) fun n ↦ g.norm_coe_le_norm (x n))

open scoped ENNReal in
theorem seqEvalCLM_def {X 𝕜 E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : ℕ → X) (g : C(X, E)) :
    (seqEvalCLM (𝕜 := 𝕜) (E := E) x g : ℕ → E) = fun n ↦ g (x n) := rfl

open scoped ENNReal in
@[simp, grind =] theorem seqEvalCLM_apply {X 𝕜 E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : ℕ → X)
    (g : C(X, E)) (n : ℕ) : seqEvalCLM (𝕜 := 𝕜) (E := E) x g n = g (x n) := rfl

end ContinuousMap

namespace lp

open scoped ENNReal

/-- Infinite $\ell_\infty$-stability isometry $\ell_\infty(\mathbb{N}, E)
\simeq_{\ell i}[\mathbb{K}] \ell_\infty(\mathbb{N}, \ell_\infty(\mathbb{N}, E))$. -/
noncomputable def inftyNatStabilityEquiv (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    lp (fun _ : ℕ ↦ E) ⊤ ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ E) ⊤) ⊤ :=
  (lp.inftyCongr (𝕜 := 𝕜) (E := E) Nat.pairEquiv.symm).trans
    (lp.inftyProdEquiv (𝕜 := 𝕜) (E := E) ℕ ℕ).symm

theorem inftyNatStabilityEquiv_def (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : lp (fun _ : ℕ ↦ E) ⊤) :
    inftyNatStabilityEquiv 𝕜 E f =
      (lp.inftyProdEquiv (𝕜 := 𝕜) (E := E) ℕ ℕ).symm
        (lp.inftyCongr (𝕜 := 𝕜) (E := E) Nat.pairEquiv.symm f) := rfl

@[simp, grind =] theorem inftyNatStabilityEquiv_apply (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : lp (fun _ : ℕ ↦ E) ⊤) (m n : ℕ) :
    inftyNatStabilityEquiv 𝕜 E f m n = f (Nat.pairEquiv (m, n)) := rfl

@[simp, grind =] theorem inftyNatStabilityEquiv_symm_apply (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (F : lp (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ E) ⊤) ⊤) (k : ℕ) :
    (inftyNatStabilityEquiv 𝕜 E).symm F k =
      F (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2 := rfl

/-- Characteristic sequence $\mathbf{1}_S \in \ell_\infty(\mathbb{N}, \mathbb{K})$ of a subset
$S \subseteq \mathbb{N}$. -/
noncomputable def setIndicatorInfty (𝕜 : Type*) [NormedRing 𝕜] (S : Set ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) ⊤ :=
  ⟨S.indicator 1, lp.memℓp_infty_of_forall_le (max ‖(1 : 𝕜)‖ 0) fun n ↦ by
    by_cases hn : n ∈ S <;> simp [hn]⟩

theorem setIndicatorInfty_def (𝕜 : Type*) [NormedRing 𝕜] (S : Set ℕ) :
    (setIndicatorInfty 𝕜 S : ℕ → 𝕜) = S.indicator 1 := rfl

@[simp, grind =] theorem setIndicatorInfty_apply_of_mem {𝕜 : Type*} [NormedRing 𝕜] {S : Set ℕ}
    {n : ℕ} (hn : n ∈ S) : setIndicatorInfty 𝕜 S n = 1 := Set.indicator_of_mem hn 1

@[simp, grind =] theorem setIndicatorInfty_apply_of_notMem {𝕜 : Type*} [NormedRing 𝕜] {S : Set ℕ}
    {n : ℕ} (hn : n ∉ S) : setIndicatorInfty 𝕜 S n = 0 := Set.indicator_of_notMem hn 1

private lemma one_le_dist_setIndicatorInfty_of_ne {𝕜 : Type*} [NormedDivisionRing 𝕜]
    {S₁ S₂ : Set ℕ} (hne : S₁ ≠ S₂) :
    1 ≤ dist (setIndicatorInfty 𝕜 S₁) (setIndicatorInfty 𝕜 S₂) := by
  have hex : ∃ n : ℕ, (n ∈ S₁ ∧ n ∉ S₂) ∨ (n ∉ S₁ ∧ n ∈ S₂) := by
    by_contra! hall
    exact hne (Set.ext fun n ↦
      ⟨fun h₁ ↦ (hall n).1 h₁, fun h₂ ↦ by_contra fun h₁ ↦ (hall n).2 h₁ h₂⟩)
  obtain ⟨n, hn | hn⟩ := hex <;> rw [dist_eq_norm]
  · calc (1 : ℝ) = ‖(1 : 𝕜) - 0‖ := by simp
      _ = ‖(setIndicatorInfty 𝕜 S₁ - setIndicatorInfty 𝕜 S₂) n‖ := by simp [hn.1, hn.2]
      _ ≤ ‖setIndicatorInfty 𝕜 S₁ - setIndicatorInfty 𝕜 S₂‖ :=
          lp.norm_apply_le_norm ENNReal.top_ne_zero _ n
  · calc (1 : ℝ) = ‖(0 : 𝕜) - 1‖ := by simp
      _ = ‖(setIndicatorInfty 𝕜 S₁ - setIndicatorInfty 𝕜 S₂) n‖ := by simp [hn.1, hn.2]
      _ ≤ ‖setIndicatorInfty 𝕜 S₁ - setIndicatorInfty 𝕜 S₂‖ :=
          lp.norm_apply_le_norm ENNReal.top_ne_zero _ n

end lp

namespace TopologicalSpace

open Cardinal Function Set Topology
open scoped ENNReal

universe u v

/-- Canonical homeomorphism $\beta\alpha \simeq_t \beta\beta$ on `StoneCech` induced by a
homeomorphism $e : \alpha \simeq_t \beta$. -/
noncomputable def stoneCechHomeomorphOfEquiv {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) : StoneCech α ≃ₜ StoneCech β where
  toFun := stoneCechExtend (continuous_stoneCechUnit.comp e.continuous)
  invFun := stoneCechExtend (continuous_stoneCechUnit.comp e.symm.continuous)
  left_inv := congrFun <| stoneCech_hom_ext
    ((continuous_stoneCechExtend (continuous_stoneCechUnit.comp e.symm.continuous)).comp
      (continuous_stoneCechExtend (continuous_stoneCechUnit.comp e.continuous)))
    continuous_id (funext fun a ↦ by simp [Function.comp_apply, stoneCechExtend_stoneCechUnit])
  right_inv := congrFun <| stoneCech_hom_ext
    ((continuous_stoneCechExtend (continuous_stoneCechUnit.comp e.continuous)).comp
      (continuous_stoneCechExtend (continuous_stoneCechUnit.comp e.symm.continuous)))
    continuous_id (funext fun b ↦ by simp [Function.comp_apply, stoneCechExtend_stoneCechUnit])
  continuous_toFun := continuous_stoneCechExtend _
  continuous_invFun := continuous_stoneCechExtend _

theorem stoneCechHomeomorphOfEquiv_def {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) :
    (stoneCechHomeomorphOfEquiv e : StoneCech α → StoneCech β) =
      stoneCechExtend (continuous_stoneCechUnit.comp e.continuous) := rfl

@[simp, grind =] theorem stoneCechHomeomorphOfEquiv_stoneCechUnit {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) (a : α) :
    stoneCechHomeomorphOfEquiv e (stoneCechUnit a) = stoneCechUnit (e a) :=
  stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp e.continuous) a

@[simp, grind =] theorem stoneCechHomeomorphOfEquiv_symm_stoneCechUnit {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] (e : α ≃ₜ β) (b : β) :
    (stoneCechHomeomorphOfEquiv e).symm (stoneCechUnit b) = stoneCechUnit (e.symm b) :=
  stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp e.symm.continuous) b

/-- Every nonempty separable compact Hausdorff space $X$ is the continuous surjective image of
$\beta\mathbb{N}$ (`StoneCech ℕ`). -/
theorem exists_continuous_surjective_stoneCech_nat (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SeparableSpace X] [Nonempty X] :
    ∃ p : StoneCech ℕ → X, Continuous p ∧ Surjective p := by
  have hd_cont : Continuous (denseSeq X) := continuous_of_discreteTopology
  let p : StoneCech ℕ → X := stoneCechExtend hd_cont
  have hp_cont : Continuous p := continuous_stoneCechExtend hd_cont
  refine ⟨p, hp_cont, fun x ↦ ?_⟩
  have hdense : Dense (range p) := (denseRange_denseSeq X).mono <| by
    rintro _ ⟨n, rfl⟩; exact ⟨stoneCechUnit n, stoneCechExtend_stoneCechUnit hd_cont n⟩
  have huniv : range p = Set.univ :=
    (isCompact_range hp_cont).isClosed.closure_eq ▸ hdense.closure_eq
  exact mem_range.mp (huniv ▸ mem_univ x)

/-- Gleason section for a nonempty separable extremally disconnected compact Hausdorff space $X$
across a continuous surjection $p : \beta\mathbb{N} \twoheadrightarrow X$. -/
theorem exists_continuous_section_stoneCech_nat (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SeparableSpace X] [ExtremallyDisconnected X] [Nonempty X] :
    ∃ (p : StoneCech ℕ → X) (s : X → StoneCech ℕ),
      Continuous p ∧ Surjective p ∧ Continuous s ∧ p ∘ s = id := by
  obtain ⟨p₀, hp₀_cont, hp₀_surj⟩ := exists_continuous_surjective_stoneCech_nat X
  let eβ : StoneCech (ULift ℕ) ≃ₜ StoneCech ℕ := stoneCechHomeomorphOfEquiv Homeomorph.ulift
  obtain ⟨s₁, hs₁_cont, hs₁_sec⟩ := CompactT2.ExtremallyDisconnected.projective (A := X)
    continuous_id (hp₀_cont.comp eβ.continuous) (hp₀_surj.comp eβ.surjective)
  exact ⟨p₀, eβ ∘ s₁, hp₀_cont, hp₀_surj, eβ.continuous.comp hs₁_cont, hs₁_sec⟩

/-- For nonempty separable Stonean $X$ and proper normed $E$, $C(X, E)$ embeds as a complemented
subspace of $\ell_\infty(\mathbb{N}, E)$. -/
theorem isComplementedSubspaceIso_continuousMap_lpInfty (X 𝕜 E : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SeparableSpace X] [ExtremallyDisconnected X] [Nonempty X]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] :
    ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 C(X, E) (lp (fun _ : ℕ ↦ E) ⊤) := by
  obtain ⟨p, s, hp_cont, hp_surj, hs_cont, hps⟩ := exists_continuous_section_stoneCech_nat X
  let eβ : C(StoneCech ℕ, E) ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ E) ⊤ :=
    (BoundedContinuousFunction.stoneCechLinearIsometryEquiv ℕ 𝕜 E).symm.trans (lpBCFₗᵢ E 𝕜).symm
  let J₀ : C(X, E) →L[𝕜] C(StoneCech ℕ, E) :=
    (ContinuousMap.compRightLinearIsometry (𝕜 := 𝕜) (E := E) ⟨p, hp_cont⟩
      hp_surj).toContinuousLinearMap
  let R₀ : C(StoneCech ℕ, E) →L[𝕜] C(X, E) :=
    ContinuousMap.compRightCLM (𝕜 := 𝕜) (E := E) ⟨s, hs_cont⟩
  refine ⟨eβ.toContinuousLinearEquiv.toContinuousLinearMap.comp J₀,
    R₀.comp eβ.symm.toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩
  ext f x; have hpsx : p (s x) = x := congrFun hps x; simp [J₀, R₀, hpsx]

/-- **Gleason Open-Subspace Extension**: every continuous map from an open subset $W$ of a Stonean
space $X$ into a nonempty compact Hausdorff space $K$ extends continuously to $X$. -/
theorem exists_continuous_extend_of_isOpen {X K : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ExtremallyDisconnected X] [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {W : Set X} (hW : IsOpen W) {f : ↥W → K} (hf : Continuous f) (k₀ : K) :
    ∃ g : X → K, Continuous g ∧ ∀ w : ↥W, g w.val = f w := by
  let S : Set (X × K) := closure (range fun w : ↥W ↦ (w.val, f w)) ∪ ((closure W)ᶜ ×ˢ {k₀})
  have hS_closed : IsClosed S :=
    isClosed_closure.union ((ExtremallyDisconnected.open_closure W hW).isClosed_compl.prod
      isClosed_singleton)
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS_closed.isCompact
  let π₁ : ↥S → X := Prod.fst ∘ Subtype.val
  have hπ₁_cont : Continuous π₁ := continuous_fst.comp continuous_subtypeVal
  have hπ₁_surj : Surjective π₁ := fun x ↦ by
    by_cases hx : x ∈ closure W
    · have hsub : closure W ⊆ Prod.fst '' closure (range fun w : ↥W ↦ (w.val, f w)) :=
        closure_minimal (fun y hy ↦ ⟨(y, f ⟨y, hy⟩), subset_closure ⟨⟨y, hy⟩, rfl⟩, rfl⟩)
          ((isClosed_closure.isCompact.image continuous_fst).isClosed)
      obtain ⟨⟨x', k⟩, hxk, rfl⟩ := hsub hx
      exact ⟨⟨(x', k), Or.inl hxk⟩, rfl⟩
    · exact ⟨⟨(x, k₀), Or.inr ⟨hx, rfl⟩⟩, rfl⟩
  obtain ⟨σ, hσ_cont, hσ_sec⟩ :=
    CompactT2.ExtremallyDisconnected.projective (A := X) continuous_id hπ₁_cont hπ₁_surj
  refine ⟨Prod.snd ∘ Subtype.val ∘ σ, continuous_snd.comp (continuous_subtypeVal.comp hσ_cont),
    fun w ↦ ?_⟩
  have h1 : (σ w.val).val.1 = w.val := congrFun hσ_sec w.val
  rcases (σ w.val).property with hcl | hcompl
  · by_contra hne
    obtain ⟨U₁, U₂, hU₁, hU₂, hk₁, hk₂, hdisj⟩ := t2_separation hne
    have hV_open : IsOpen ((Subtype.val '' (f ⁻¹' U₂)) ×ˢ U₁) :=
      (hW.isOpenMap_subtypeVal _ (hU₂.preimage hf)).prod hU₁
    have hmem : ((σ w.val).val.1, (σ w.val).val.2) ∈ (Subtype.val '' (f ⁻¹' U₂)) ×ˢ U₁ :=
      ⟨⟨w, hk₂, h1.symm⟩, hk₁⟩
    obtain ⟨_, ⟨hV_mem, ⟨w', hw'_eq⟩⟩⟩ := mem_closure_iff.mp hcl _ hV_open hmem
    rw [← hw'_eq] at hV_mem
    obtain ⟨⟨w'', hw''U₂, hw''_val⟩, hfw'U₁⟩ := hV_mem
    obtain rfl : w'' = w' := Subtype.ext hw''_val
    exact Set.disjoint_left.mp hdisj hfw'U₁ hw''U₂
  · exact absurd (subset_closure w.property) (h1 ▸ hcompl.1)

/-- In every infinite extremally disconnected Hausdorff space $X$, there exists a sequence of
pairwise disjoint nonempty clopen subsets. -/
theorem exists_seq_nonempty_isClopen_pairwise_disjoint (X : Type*) [TopologicalSpace X]
    [T2Space X] [ExtremallyDisconnected X] [Infinite X] :
    ∃ U : ℕ → Set X, (∀ n, (U n).Nonempty) ∧ (∀ n, IsClopen (U n)) ∧ Pairwise (Disjoint on U) := by
  obtain ⟨V, hV_inf, hV_open, hV_disj⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  exact ⟨fun n ↦ closure (V n), fun n ↦ (hV_inf n).nonempty.closure,
    fun n ↦ ⟨isClosed_closure, ExtremallyDisconnected.open_closure (V n) (hV_open n)⟩,
    fun m n hmn ↦ ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen
      (hV_disj hmn) (hV_open m) (hV_open n)⟩

private noncomputable def disjointOpenIndex {X : Type*} {U : ℕ → Set X}
    (x : ↥(⋃ n, U n)) : ℕ := (mem_iUnion.mp x.property).choose

private lemma disjointOpenIndex_eq_of_mem {X : Type*} {U : ℕ → Set X}
    (hd : Pairwise (Disjoint on U)) {x : X} {n : ℕ} (hx : x ∈ U n) :
    disjointOpenIndex (U := U) ⟨x, mem_iUnion.mpr ⟨n, hx⟩⟩ = n := by
  have hmem : x ∈ U (disjointOpenIndex (U := U) ⟨x, mem_iUnion.mpr ⟨n, hx⟩⟩) :=
    (mem_iUnion.mp (mem_iUnion.mpr ⟨n, hx⟩)).choose_spec
  by_contra hne; exact Set.disjoint_left.mp (hd hne) hmem hx

private lemma continuous_disjointOpenIndex {X : Type*} [TopologicalSpace X] {U : ℕ → Set X}
    (hU : ∀ n, IsOpen (U n)) (hd : Pairwise (Disjoint on U)) :
    Continuous (disjointOpenIndex (U := U)) := by
  rw [continuous_discrete_rng]; intro n
  refine isOpen_induced_iff.mpr ⟨U n, hU n, ?_⟩
  ext ⟨x, hx⟩; simp only [mem_preimage, mem_singleton_iff]
  exact ⟨fun hxn ↦ disjointOpenIndex_eq_of_mem hd hxn,
    fun h ↦ h ▸ (mem_iUnion.mp hx).choose_spec⟩

/-- For infinite Stonean $X$ and proper normed $E$, $\ell_\infty(\mathbb{N}, E)$ embeds as a
complemented subspace of $C(X, E)$. -/
theorem isComplementedSubspaceIso_lpInfty_continuousMap (X : Type u) (𝕜 E : Type*)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [ExtremallyDisconnected X] [Infinite X]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] :
    ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 (lp (fun _ : ℕ ↦ E) ⊤) C(X, E) := by
  obtain ⟨U, hU_ne, hU_clopen, hU_disj⟩ := exists_seq_nonempty_isClopen_pairwise_disjoint X
  choose x hx using hU_ne
  let W : Set X := ⋃ n, U n
  have hW_open : IsOpen W := isOpen_iUnion fun n ↦ (hU_clopen n).isOpen
  let f₀ : ↥W → StoneCech (ULift.{u} ℕ) := fun w ↦ stoneCechUnit (ULift.up (disjointOpenIndex w))
  have hf₀_cont : Continuous f₀ := continuous_stoneCechUnit.comp
    (continuous_uliftUp.comp (continuous_disjointOpenIndex (fun n ↦ (hU_clopen n).isOpen) hU_disj))
  obtain ⟨q₀, hq₀_cont, hq₀_ext⟩ := exists_continuous_extend_of_isOpen hW_open hf₀_cont
    (stoneCechUnit (ULift.up 0))
  let eβ_top : StoneCech (ULift.{u} ℕ) ≃ₜ StoneCech ℕ := stoneCechHomeomorphOfEquiv .ulift
  let q : C(X, StoneCech ℕ) := ⟨eβ_top ∘ q₀, eβ_top.continuous.comp hq₀_cont⟩
  let eLp : lp (fun _ : ℕ ↦ E) ⊤ ≃ₗᵢ[𝕜] C(StoneCech ℕ, E) :=
    (lpBCFₗᵢ E 𝕜).trans (BoundedContinuousFunction.stoneCechLinearIsometryEquiv ℕ 𝕜 E)
  let J : lp (fun _ : ℕ ↦ E) ⊤ →L[𝕜] C(X, E) :=
    (ContinuousMap.compRightCLM (𝕜 := 𝕜) (E := E) q).comp
      eLp.toContinuousLinearEquiv.toContinuousLinearMap
  let R : C(X, E) →L[𝕜] lp (fun _ : ℕ ↦ E) ⊤ := ContinuousMap.seqEvalCLM (𝕜 := 𝕜) (E := E) x
  refine ⟨J, R, ?_⟩
  ext a n
  have hxn_W : x n ∈ W := mem_iUnion.mpr ⟨n, hx n⟩
  have hq_xn : q (x n) = stoneCechUnit n := by
    simp only [q, ContinuousMap.coe_mk, Function.comp_apply]; rw [hq₀_ext ⟨x n, hxn_W⟩]
    simp only [f₀, disjointOpenIndex_eq_of_mem hU_disj (hx n), eβ_top,
      stoneCechHomeomorphOfEquiv_stoneCechUnit]; rfl
  simp only [ContinuousLinearMap.comp_apply, R, ContinuousMap.seqEvalCLM_apply, J,
    ContinuousMap.compRightCLM_apply, hq_xn, eLp, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.trans_apply,
    BoundedContinuousFunction.stoneCechLinearIsometryEquiv_apply_stoneCechUnit,
    ContinuousLinearMap.id_apply]
  exact congrFun (coe_lpBCFₗᵢ a) n

/-- **Lindenstrauss–Pełczyński Theorem (Proper-Space Form)**: for infinite separable Stonean $X$
and proper normed $E$, $C(X, E) \simeq_L[\mathbb{K}] \ell_\infty(\mathbb{N}, E)$. -/
theorem nonempty_continuousLinearEquiv_lpInfty_properSpace (X 𝕜 E : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SeparableSpace X] [ExtremallyDisconnected X] [Infinite X]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] :
    Nonempty (C(X, E) ≃L[𝕜] lp (fun _ : ℕ ↦ E) ⊤) :=
  lp.nonempty_continuousLinearEquiv_of_pelczynski
    (isComplementedSubspaceIso_continuousMap_lpInfty X 𝕜 E)
    (isComplementedSubspaceIso_lpInfty_continuousMap X 𝕜 E)
    ⟨(lp.inftyNatStabilityEquiv 𝕜 E).toContinuousLinearEquiv⟩

/-- **Lindenstrauss–Pełczyński Theorem**: for infinite separable Stonean $X$ and `RCLike`
$\mathbb{K}$, $C(X, \mathbb{K}) \simeq_L[\mathbb{K}] \ell_\infty(\mathbb{N}, \mathbb{K})$. -/
theorem nonempty_continuousLinearEquiv_lpInfty (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SeparableSpace X] [ExtremallyDisconnected X] [Infinite X]
    (𝕜 : Type*) [RCLike 𝕜] :
    Nonempty (C(X, 𝕜) ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ⊤) :=
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike ℝ 𝕜
  nonempty_continuousLinearEquiv_lpInfty_properSpace X 𝕜 𝕜

/-- Over any `RCLike` scalar field $\mathbb{K}$, the Banach space
$\ell_\infty(\mathbb{N}, \mathbb{K})$ has topological density $2^{\aleph_0}$. -/
theorem topologicalDensity_lpInfty_eq_two_power_aleph0 (𝕜 : Type v) [RCLike 𝕜] :
    topologicalDensity (lp (fun _ : ℕ ↦ 𝕜) ⊤) = 2 ^ ℵ₀ := by
  apply le_antisymm
  · have hcard_𝕜 : #𝕜 = 2 ^ ℵ₀ := by
      let toPair : 𝕜 → ℝ × ℝ := fun z ↦ (RCLike.re z, RCLike.im z)
      have htoPair_inj : Injective toPair := fun z₁ z₂ h ↦
        RCLike.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      have heℝ_inj : Injective (algebraMap ℝ 𝕜) := RingHom.injective (algebraMap ℝ 𝕜)
      apply le_antisymm
      · refine (Cardinal.mk_le_of_injective (f := ULift.up.{v} ∘ toPair)
          (ULift.up_injective.comp htoPair_inj)).trans_eq ?_
        rw [Cardinal.mk_uLift, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real,
          ← Cardinal.two_power_aleph0, ← Cardinal.power_add, Cardinal.add_eq_self le_rfl]; simp
      · refine le_trans ?_ (Cardinal.mk_le_of_injective (f := algebraMap ℝ 𝕜 ∘ ULift.down.{v})
          (heℝ_inj.comp ULift.down_injective))
        rw [Cardinal.mk_uLift, Cardinal.mk_real, ← Cardinal.two_power_aleph0]; simp
    have hcard_lp : #(lp (fun _ : ℕ ↦ 𝕜) ⊤) ≤ 2 ^ ℵ₀ := by
      let toSeq : lp (fun _ : ℕ ↦ 𝕜) ⊤ → (ULift.{v} ℕ → 𝕜) := fun f n ↦ f n.down
      have htoSeq_inj : Injective toSeq := fun f₁ f₂ h ↦ by ext n; exact congrFun h (ULift.up n)
      refine (Cardinal.mk_le_of_injective htoSeq_inj).trans_eq ?_
      rw [Cardinal.mk_pi]
      simp only [Cardinal.prod_const, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0,
        Cardinal.lift_id, hcard_𝕜, ← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl]
    exact (topologicalDensity_le_card_of_dense dense_univ).trans
      ((Cardinal.mk_set_le Set.univ).trans hcard_lp)
  · obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity (lp (fun _ : ℕ ↦ 𝕜) ⊤)
    have hnear : ∀ S : ULift.{v} (Set ℕ),
        ∃ d : ↥D, dist (lp.setIndicatorInfty 𝕜 S.down) d.val < 1 / 2 := fun S ↦ by
      obtain ⟨d, hdD, hd_dist⟩ :=
        Metric.mem_closure_iff.mp (hD_dense (lp.setIndicatorInfty 𝕜 S.down)) (1 / 2) (by norm_num)
      exact ⟨⟨d, hdD⟩, hd_dist⟩
    choose near hnear_spec using hnear
    have hnear_inj : Injective near := by
      intro S₁ S₂ h_eq; by_contra hne
      have hne' : S₁.down ≠ S₂.down := fun h ↦ hne (ULift.down_injective h)
      have h1 := lp.one_le_dist_setIndicatorInfty_of_ne (𝕜 := 𝕜) hne'
      have htri := dist_triangle_right (lp.setIndicatorInfty 𝕜 S₁.down)
        (lp.setIndicatorInfty 𝕜 S₂.down) (near S₁).val
      have hd₁ := hnear_spec S₁
      have hd₂ : dist (lp.setIndicatorInfty 𝕜 S₂.down) (near S₁).val < 1 / 2 := by
        rw [h_eq]; exact hnear_spec S₂
      linarith
    calc (2 : Cardinal.{v}) ^ ℵ₀ = #(ULift.{v} (Set ℕ)) := by
          rw [Cardinal.mk_uLift, Cardinal.mk_set, Cardinal.mk_nat]; simp
      _ ≤ #D := Cardinal.mk_le_of_injective hnear_inj
      _ = topologicalDensity (lp (fun _ : ℕ ↦ 𝕜) ⊤) := hD_card

/-- Over any `RCLike` scalar field $\mathbb{K}$, for every infinite, separable, extremally
disconnected compact Hausdorff space $X$, the Banach space $C(X, \mathbb{K})$ has topological
density $2^{\aleph_0}$. -/
theorem topologicalDensity_continuousMap_eq_two_power_aleph0 (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SeparableSpace X] [ExtremallyDisconnected X] [Infinite X]
    (𝕜 : Type v) [RCLike 𝕜] :
    topologicalDensity C(X, 𝕜) = 2 ^ ℵ₀ := by
  obtain ⟨e⟩ := nonempty_continuousLinearEquiv_lpInfty X 𝕜
  apply le_antisymm
  · have hle :=
      topologicalDensity_le_lift_of_continuous_surjective e.symm.continuous e.symm.surjective
    rw [topologicalDensity_lpInfty_eq_two_power_aleph0 𝕜] at hle
    exact Cardinal.lift_le.{v}.mp (by simpa using hle)
  · have hle := topologicalDensity_le_lift_of_continuous_surjective e.continuous e.surjective
    rw [topologicalDensity_lpInfty_eq_two_power_aleph0 𝕜] at hle
    exact Cardinal.lift_le.{v}.mp (by simpa using hle)

/-- Every infinite, separable, extremally disconnected compact Hausdorff space $X$ has topological
weight $w(X) = 2^{\aleph_0}$. -/
theorem topologicalWeight_eq_two_power_aleph0 (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SeparableSpace X] [ExtremallyDisconnected X] [Infinite X] :
    topologicalWeight X = 2 ^ ℵ₀ := by
  rw [← ContinuousMap.topologicalDensity_eq_topologicalWeight X,
    topologicalDensity_continuousMap_eq_two_power_aleph0 X ℝ]

/-- Positive witness on nontrivial carriers: $C(\beta\mathbb{N}, \mathbb{R}) \simeq_L[\mathbb{R}]
\ell_\infty(\mathbb{N}, \mathbb{R})$. -/
theorem nonempty_continuousLinearEquiv_stoneCech_nat_lpInfty_real :
    Nonempty (C(StoneCech ℕ, ℝ) ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤) := by
  have : ExtremallyDisconnected (StoneCech ℕ) :=
    CompactT2.Projective.extremallyDisconnected StoneCech.projective
  have : SeparableSpace (StoneCech ℕ) :=
    ⟨⟨range (stoneCechUnit : ℕ → StoneCech ℕ), countable_range _, denseRange_stoneCechUnit⟩⟩
  have : Infinite (StoneCech ℕ) := Infinite.of_injective (stoneCechUnit : ℕ → StoneCech ℕ)
    fun m n h ↦ by
      have h1 := stoneCechExtend_stoneCechUnit (g := (OnePoint.some : ℕ → OnePoint ℕ))
        OnePoint.continuous_coe m
      have h2 := stoneCechExtend_stoneCechUnit (g := (OnePoint.some : ℕ → OnePoint ℕ))
        OnePoint.continuous_coe n
      exact OnePoint.coe_injective (h1.symm.trans ((congrArg _ h).trans h2))
  exact nonempty_continuousLinearEquiv_lpInfty (StoneCech ℕ) ℝ

/-- Negative witness on nontrivial finite Stonean `Bool`: $C(\mathrm{Bool}, \mathbb{R})$ is not
linearly homeomorphic to $\ell_\infty(\mathbb{N}, \mathbb{R})$. -/
theorem not_nonempty_continuousLinearEquiv_bool_lpInfty_real :
    ¬ Nonempty (C(Bool, ℝ) ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤) := by
  rintro ⟨e⟩
  have hhomeo : (Bool → ℝ) ≃ₜ C(Bool, ℝ) :=
    { toFun := fun f ↦ ⟨f, continuous_of_discreteTopology⟩
      invFun := fun f ↦ f, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hfg ↦
        (ContinuousMap.dist_lt_iff hε).mpr fun b ↦ (dist_le_pi_dist g f b).trans_lt hfg⟩
      continuous_invFun := continuous_pi fun b ↦ continuous_eval_const b }
  have : SeparableSpace C(Bool, ℝ) := hhomeo.symm.isEmbedding.separableSpace
  obtain ⟨D, hD_cnt, hD_dense⟩ := SeparableSpace.exists_countable_dense (α := C(Bool, ℝ))
  have : Countable ↥D := hD_cnt.to_subtype
  have hle_lp : (2 : Cardinal.{0}) ^ ℵ₀ ≤ topologicalDensity C(Bool, ℝ) := by
    rw [← topologicalDensity_lpInfty_eq_two_power_aleph0 ℝ]
    simpa using topologicalDensity_le_lift_of_continuous_surjective e.continuous e.surjective
  exact not_lt_of_ge (hle_lp.trans ((topologicalDensity_le_card_of_dense hD_dense).trans
    Cardinal.mk_le_aleph0)) (Cardinal.cantor ℵ₀)

end TopologicalSpace
