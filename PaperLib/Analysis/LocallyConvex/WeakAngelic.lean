module

public import PaperLib.Topology.Compactness.Angelic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Norming

/-!
# Weak Angelicity of Normed Spaces and Weak-$*$ Angelicity of Duals

This module establishes the angelicity of weak topologies on normed spaces and weak-$*$ topologies
on separable and reflexive duals (Eberlein, Šmulian, Grothendieck, Kaplansky, Whitley, Pryce, and
Fremlin), without completeness or separability assumptions on the ambient normed space in the weak
case:

1. **Regularity of weak topologies**: scoped instances `WeakBilin.instRegularSpace`,
   `WeakDual.instRegularSpace`, and `WeakSpace.instRegularSpace` over any regular topological scalar
   semiring.
2. **Separable predual-norming cluster-point reduction and weak angelicity of normed spaces**:
   `WeakSpace.exists_seq_inclusionInDoubleDualWeak_eq_of_mem_closure_mapClusterPt`,
   `WeakSpace.isBounded_preimage_of_isRelCountablyCompact`,
   `WeakSpace.isRelCompact_of_isRelCountablyCompact`, `WeakSpace.frechetUrysohnSpace_of_isCompact`
   (Kaplansky's theorem for weak compacta), `WeakSpace.instAngelicSpace`,
   `WeakSpace.isCompact_tfae`, `WeakSpace.isRelCompact_tfae`, and
   `WeakSpace.exists_seq_tendsto_of_isRelCountablyCompact`.
3. **Weak-$*$ angelicity over separable topological modules**:
   `WeakDual.instAngelicSpace_of_separableSpace` via Pryce's Angelic Theorem applied to evaluation
   along a countable dense sequence into `ℕ → 𝕜`, together with
   `WeakDual.isCompact_tfae_of_separableSpace` and `WeakDual.isRelCompact_tfae_of_separableSpace`.
4. **Weak-$*$-to-weak isomorphism and angelicity of reflexive duals**:
   `WeakDual.continuousLinearEquivWeakSpaceOfSurjective`,
   `WeakDual.homeomorphWeakSpaceOfSurjective`, and
   `WeakDual.angelicSpace_of_surjective_inclusionInDoubleDual` when
   `Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)`.
5. **Weak-$*$ sequentially compact dual unit balls (`WeakDual.IsWeakStarSeqCompactBall`)**:
   equivalence with sequential compactness of all dual closed balls, invariance under continuous
   linear equivalences, and sufficient criteria from
   `TopologicalSpace.AngelicSpace (WeakDual 𝕜 E)`, `TopologicalSpace.SeparableSpace E`, and
   `Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)`.
6. **Infinite-dimensional `[Nontrivial]` witnesses and hypothesis-sharpness counterexamples**:
   `lp (fun _ : ℕ ↦ ℝ) 2` (separable reflexive), `lp (fun _ : ℕ ↦ ℝ) 1` (separable non-reflexive),
   `lp (fun _ : ℝ ↦ ℝ) 2` (non-separable reflexive), and `lp (fun _ : ℕ ↦ ℝ) ∞` (whose weak space is
   angelic while its dual unit ball fails weak-$*$ sequential compactness and its weak-$*$ dual
   fails `TopologicalSpace.AngelicSpace`, alongside `Set ℕ → Bool`).

## Main declarations

- `WeakBilin.instRegularSpace`, `WeakDual.instRegularSpace`, `WeakSpace.instRegularSpace`
- `WeakSpace.exists_seq_inclusionInDoubleDualWeak_eq_of_mem_closure_mapClusterPt`,
  `WeakSpace.isBounded_preimage_of_isRelCountablyCompact`,
  `WeakSpace.isRelCompact_of_isRelCountablyCompact`,
  `WeakSpace.frechetUrysohnSpace_of_isCompact`, `WeakSpace.instAngelicSpace`,
  `WeakSpace.isCompact_tfae`, `WeakSpace.isRelCompact_tfae`,
  `WeakSpace.exists_seq_tendsto_of_isRelCountablyCompact`
- `WeakDual.instAngelicSpace_of_separableSpace`, `WeakDual.isCompact_tfae_of_separableSpace`,
  `WeakDual.isRelCompact_tfae_of_separableSpace`
- `WeakDual.continuousLinearEquivWeakSpaceOfSurjective`,
  `WeakDual.homeomorphWeakSpaceOfSurjective`,
  `WeakDual.angelicSpace_of_surjective_inclusionInDoubleDual`,
  `WeakDual.isCompact_tfae_of_surjective_inclusionInDoubleDual`,
  `WeakDual.isRelCompact_tfae_of_surjective_inclusionInDoubleDual`
- `WeakDual.IsWeakStarSeqCompactBall`, `WeakDual.IsWeakStarSeqCompactBall.isSeqCompact_closedBall`,
  `WeakDual.isWeakStarSeqCompactBall_iff_forall_closedBall`,
  `ContinuousLinearEquiv.isWeakStarSeqCompactBall_iff`,
  `WeakDual.isWeakStarSeqCompactBall_of_angelicSpace`,
  `WeakDual.isWeakStarSeqCompactBall_of_separableSpace`,
  `WeakDual.isWeakStarSeqCompactBall_of_surjective_inclusionInDoubleDual`
- `lp.weakAngelic_witness_lp_two_real`, `lp.weakAngelic_witness_lp_one_real`,
  `lp.not_separableSpace_real_two`, `lp.weakAngelic_witness_lp_real_two`,
  `lp.not_isWeakStarSeqCompactBall_infty_real`, `lp.not_angelicSpace_weakDual_infty_real`,
  `lp.weakAngelic_counterexample_lp_infty_real`

## References

* Saak Gabriyelyan, *Limited type subsets of locally convex spaces*, arXiv:2403.02016 (2024)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Bornology Filter Function Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### 1. Regularity of Weak Topologies -/

namespace WeakBilin

/-- Every weak bilinear topology over a regular topological semiring is a regular space, since it
is induced from a product of copies of the scalar semiring. -/
scoped instance instRegularSpace {𝕜 E F : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [RegularSpace 𝕜] [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : RegularSpace (WeakBilin B) :=
  (IsInducing.induced _).regularSpace

end WeakBilin

namespace WeakDual

/-- The weak-$*$ dual `WeakDual 𝕜 E` over a regular topological semiring `𝕜` is a regular
topological space without any separation or group-topology assumptions on `E`. -/
scoped instance instRegularSpace {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [RegularSpace 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] : RegularSpace (WeakDual 𝕜 E) :=
  (IsInducing.induced _).regularSpace

end WeakDual

namespace WeakSpace

/-- The weak space `WeakSpace 𝕜 E` over a regular topological semiring `𝕜` is a regular
topological space. -/
scoped instance instRegularSpace {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [RegularSpace 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] : RegularSpace (WeakSpace 𝕜 E) :=
  (IsInducing.induced _).regularSpace

end WeakSpace

open scoped WeakBilin WeakDual WeakSpace

/-! ### 2. Predual-Norming Cluster-Point Reduction and Weak Angelicity of Normed Spaces -/

namespace WeakSpace

section NormedWeakAngelic

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Separable predual-norming cluster-point reduction**: for any subset `s` of `WeakSpace 𝕜 E`
and any weak-$*$ bidual point `φ` in the closure of `inclusionInDoubleDualWeak 𝕜 E '' s`, there
exists a sequence `u : ℕ → WeakSpace 𝕜 E` in `s` whose every weak cluster point `w : WeakSpace 𝕜 E`
maps to `φ` under `inclusionInDoubleDualWeak 𝕜 E`. -/
theorem exists_seq_inclusionInDoubleDualWeak_eq_of_mem_closure_mapClusterPt
    {s : Set (WeakSpace 𝕜 E)} {φ : WeakDual 𝕜 (StrongDual 𝕜 E)}
    (hφ : φ ∈ closure (NormedSpace.inclusionInDoubleDualWeak 𝕜 E '' s)) :
    ∃ u : ℕ → WeakSpace 𝕜 E, (∀ n, u n ∈ s) ∧
      ∀ w : WeakSpace 𝕜 E, MapClusterPt w atTop u →
        NormedSpace.inclusionInDoubleDualWeak 𝕜 E w = φ := by
  classical
  let K : Set E := toWeakSpace 𝕜 E ⁻¹' s
  have hsK : toWeakSpace 𝕜 E '' K = s := (toWeakSpace 𝕜 E).surjective.image_preimage s
  let J := NormedSpace.inclusionInDoubleDual 𝕜 E
  let Φ : StrongDual 𝕜 (StrongDual 𝕜 E) := WeakDual.toStrongDual φ
  let M (F : Finset E) : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    Submodule.span 𝕜 (insert Φ (J '' (F : Set E)))
  have hfinite (F : Finset E) : FiniteDimensional 𝕜 (M F) :=
    FiniteDimensional.span_of_finite 𝕜 ((F.finite_toSet.image J).insert Φ)
  have hnorming (F : Finset E) : ∃ t : Finset (StrongDual 𝕜 E),
      (∀ f ∈ t, ‖f‖ ≤ 1) ∧ ∀ ψ ∈ M F, ∃ f ∈ t, ‖ψ‖ ≤ 2 * ‖ψ f‖ := by
    let := hfinite F
    exact (M F).exists_finset_norming (by norm_num)
  choose t ht hnorm using hnorming
  have happ (n : ℕ) (p : Finset E × Finset (StrongDual 𝕜 E)) :
      ∃ x ∈ K, ∀ f ∈ p.2 ∪ t p.1, ‖f x - Φ f‖ < 1 / ((n : ℝ) + 1) := by
    let U : Set (WeakDual 𝕜 (StrongDual 𝕜 E)) :=
      ⋂ f ∈ p.2 ∪ t p.1, {ψ | ‖ψ f - φ f‖ < 1 / ((n : ℝ) + 1)}
    have hU : IsOpen U := isOpen_biInter_finset fun f _ ↦
      isOpen_lt ((WeakDual.continuous_eval continuous_id f).sub continuous_const).norm
        continuous_const
    have hφU : φ ∈ U := by
      simp only [U, mem_iInter, mem_ofPred_eq, sub_self, norm_zero]
      intro _ _
      positivity
    obtain ⟨_, hxU, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩ := mem_closure_iff.mp (hsK ▸ hφ) U hU hφU
    exact ⟨x, hx, by simpa [U, Φ, NormedSpace.inclusionInDoubleDualWeak_apply] using hxU⟩
  choose a ha happly using happ
  let p : ℕ → Finset E × Finset (StrongDual 𝕜 E) :=
    Nat.rec (∅, ∅) (fun n q ↦ (insert (a n q) q.1, q.2 ∪ t q.1))
  let v (n : ℕ) : E := a n (p n)
  have hp (n : ℕ) : p (n + 1) = (insert (v n) (p n).1, (p n).2 ∪ t (p n).1) := rfl
  have hmono₁ : Monotone (fun n ↦ (p n).1) := monotone_nat_of_le_succ fun n ↦ by
    rw [hp]; exact Finset.subset_insert _ _
  have hmono₂ : Monotone (fun n ↦ (p n).2) := monotone_nat_of_le_succ fun n ↦ by
    rw [hp]; exact Finset.subset_union_left
  refine ⟨fun n ↦ toWeakSpace 𝕜 E (v n), fun n ↦ ha n (p n), fun w hw ↦ ?_⟩
  let x : E := (toWeakSpace 𝕜 E).symm w
  have hwx : toWeakSpace 𝕜 E x = w := (toWeakSpace 𝕜 E).apply_symm_apply w
  have heval (n : ℕ) (f : StrongDual 𝕜 E) (hf : f ∈ t (p n).1) : Φ f = f x := by
    have happrox : Tendsto (fun m ↦ f (v m) - Φ f) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      have hf' : f ∈ (p m).2 := hmono₂ hm
        (by simpa only [hp] using Finset.mem_union_right (p n).2 hf)
      exact (happly m (p m) f (Finset.mem_union_left _ hf')).le
    have hflim : Tendsto (fun m ↦ f (v m)) atTop (𝓝 (Φ f)) := by
      simpa using happrox.add_const (Φ f)
    let g : WeakSpace 𝕜 E → 𝕜 := fun z ↦ f ((toWeakSpace 𝕜 E).symm z)
    have hg : Tendsto g (𝓝 w) (𝓝 (f x)) :=
      (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) f).tendsto w
    have : NeBot (𝓝 w ⊓ Filter.map (fun n ↦ toWeakSpace 𝕜 E (v n)) atTop) := hw.neBot
    have hnb : NeBot (𝓝 (f x) ⊓ 𝓝 (Φ f)) :=
      (inferInstance :
          NeBot (Filter.map g (𝓝 w ⊓ Filter.map (fun n ↦ toWeakSpace 𝕜 E (v n)) atTop))).mono <|
        Filter.map_inf_le.trans (inf_le_inf hg (by rw [Filter.map_map]; exact hflim))
    exact (eq_of_nhds_neBot hnb).symm
  let ψ : StrongDual 𝕜 (StrongDual 𝕜 E) := Φ - J x
  have hzero (n : ℕ) (f : StrongDual 𝕜 E) (hf : f ∈ t (p n).1) : ψ f = 0 := by
    simp [ψ, J, heval n f hf]
  have hMmono : Monotone (fun n ↦ M (p n).1) := fun _ _ hij ↦
    Submodule.span_mono (insert_subset_insert (image_mono (hmono₁ hij)))
  let L : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) := (⨆ n, M (p n).1).topologicalClosure
  have hL : ψ ∈ L := by
    have hΦ : Φ ∈ L := Submodule.le_topologicalClosure _
      ((le_iSup (fun n ↦ M (p n).1) 0) (Submodule.subset_span (mem_insert _ _)))
    have hJv (n : ℕ) : J (v n) ∈ L := Submodule.le_topologicalClosure _
      ((le_iSup (fun m ↦ M (p m).1) (n + 1))
        (Submodule.subset_span (mem_insert_of_mem _ ⟨v n, by simp [hp], rfl⟩)))
    let N : Submodule 𝕜 E := L.comap J.toLinearMap
    have hNclosed : IsClosed (N : Set E) :=
      (⨆ n, M (p n).1).isClosed_topologicalClosure.preimage J.continuous
    have hxN : x ∈ N := by
      let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
      let : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
      have hw_cl : w ∈ closure (toWeakSpace 𝕜 E '' (N : Set E)) :=
        mem_closure_iff_clusterPt.mpr (hw.clusterPt.mono
          (tendsto_principal.mpr (Eventually.of_forall fun m ↦
            mem_image_of_mem (toWeakSpace 𝕜 E) (hJv m))))
      have hconv : Convex ℝ (N : Set E) := (N.restrictScalars ℝ).convex
      rw [← hconv.toWeakSpace_closure 𝕜, hNclosed.closure_eq, ← hwx] at hw_cl
      exact (toWeakSpace 𝕜 E).injective.mem_set_image.mp hw_cl
    exact L.sub_mem hΦ hxN
  have hψ : ψ = 0 := ψ.eq_zero_of_mem_topologicalClosure_iSup_of_norming hMmono
    (by norm_num) (fun n ↦ ht (p n).1) (fun n ↦ hnorm (p n).1) hL hzero
  have hJ : NormedSpace.inclusionInDoubleDual 𝕜 E x = WeakDual.toStrongDual φ :=
    (sub_eq_zero.mp hψ).symm
  rw [← hwx]
  simpa only [NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
    WeakDual.toWeakDual_toStrongDual] using congrArg StrongDual.toWeakDual hJ

/-- Every relatively countably compact subset of `WeakSpace 𝕜 E` has norm-bounded preimage in `E`,
without completeness or separability assumptions on `E`. -/
theorem isBounded_preimage_of_isRelCountablyCompact {s : Set (WeakSpace 𝕜 E)}
    (hs : IsRelCountablyCompact s) : IsBounded (toWeakSpace 𝕜 E ⁻¹' s) := by
  have : AngelicSpace 𝕜 := TopologicalSpace.MetrizableSpace.to_angelicSpace 𝕜
  refine (TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded 𝕜).mpr fun f ↦ ?_
  have himg_eq :
      (fun w : WeakSpace 𝕜 E ↦ (topDualPairing 𝕜 E).flip w f) '' s =
        f '' (toWeakSpace 𝕜 E ⁻¹' s) := by
    ext c
    exact ⟨fun ⟨w, hws, hwc⟩ ↦ ⟨(toWeakSpace 𝕜 E).symm w, by simpa using hws, hwc⟩,
      fun ⟨x, hxs, hxc⟩ ↦ ⟨toWeakSpace 𝕜 E x, hxs, hxc⟩⟩
  have hrel : IsRelCountablyCompact (f '' (toWeakSpace 𝕜 E ⁻¹' s)) :=
    himg_eq ▸ hs.image_of_continuous (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) f)
  exact (isRelCompact_iff.mp
    (AngelicSpace.isRelCompact_of_isRelCountablyCompact _ hrel)).isBounded.subset subset_closure

/-- **Eberlein--Grothendieck theorem**: in any real or complex normed space (without completeness or
separability assumptions), every relatively countably compact subset of `WeakSpace 𝕜 E` is
relatively compact. -/
theorem isRelCompact_of_isRelCountablyCompact {s : Set (WeakSpace 𝕜 E)}
    (hs : IsRelCountablyCompact s) : IsRelCompact s := by
  rw [isRelCompact_iff]
  refine NormedSpace.isCompact_closure_weakSpace_of_isBounded 𝕜 E s
    (isBounded_preimage_of_isRelCountablyCompact hs) fun φ hφ ↦ ?_
  obtain ⟨u, hus, huniq⟩ := exists_seq_inclusionInDoubleDualWeak_eq_of_mem_closure_mapClusterPt hφ
  obtain ⟨w, hw⟩ := isRelCountablyCompact_iff_forall_seq_mapClusterPt.mp hs u hus
  exact ⟨w, huniq w hw⟩

/-- **Kaplansky's theorem for weak compacta**: in any real or complex normed space (without
completeness or separability assumptions), every compact subset `K` of `WeakSpace 𝕜 E` is a
Fréchet--Urysohn space in the subspace topology. -/
theorem frechetUrysohnSpace_of_isCompact {K : Set (WeakSpace 𝕜 E)} (hK : IsCompact K) :
    FrechetUrysohnSpace K where
  closure_subset_seqClosure A z hz := by
    let s : Set (WeakSpace 𝕜 E) := Subtype.val '' A
    have hzs : z.val ∈ closure s :=
      image_closure_subset_closure_image continuous_subtypeVal (mem_image_of_mem Subtype.val hz)
    have hφ : NormedSpace.inclusionInDoubleDualWeak 𝕜 E z.val ∈
        closure (NormedSpace.inclusionInDoubleDualWeak 𝕜 E '' s) :=
      mem_closure_image (NormedSpace.inclusionInDoubleDualWeak 𝕜 E).continuous.continuousAt hzs
    obtain ⟨u, hus, huniq⟩ := exists_seq_inclusionInDoubleDualWeak_eq_of_mem_closure_mapClusterPt hφ
    choose v hvA hvu using hus
    have huK : ∀ n, u n ∈ K := fun n ↦ hvu n ▸ (v n).property
    have hulim : Tendsto u atTop (𝓝 z.val) :=
      hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall huK) fun w _ hw ↦
        (NormedSpace.isEmbedding_inclusionInDoubleDualWeak 𝕜 E).injective (huniq w hw)
    exact ⟨v, hvA, IsInducing.subtypeVal.tendsto_nhds_iff.mpr (hulim.congr fun n ↦ (hvu n).symm)⟩

/-- **Whitley--Pryce--Eberlein--Šmulian theorem**: for every real or complex normed space `E`
(without completeness or separability assumptions), `WeakSpace 𝕜 E` is angelic. -/
instance instAngelicSpace : AngelicSpace (WeakSpace 𝕜 E) where
  isRelCompact_of_isRelCountablyCompact _ := isRelCompact_of_isRelCountablyCompact
  frechetUrysohnSpace_of_isCompact _ := frechetUrysohnSpace_of_isCompact

/-- **Full Eberlein--Šmulian equivalence**: for every subset `K` of `WeakSpace 𝕜 E` (not
necessarily closed, and without completeness or separability of `E`), compactness, countable
compactness, and sequential compactness coincide. -/
theorem isCompact_tfae (K : Set (WeakSpace 𝕜 E)) :
    [IsCompact K, IsCountablyCompact K, IsSeqCompact K].TFAE :=
  AngelicSpace.isCompact_tfae K

/-- **Full relative Eberlein--Šmulian equivalence**: for every subset `s` of `WeakSpace 𝕜 E`
(without completeness or separability of `E`), relative compactness, relative countable compactness,
and relative sequential compactness coincide. -/
theorem isRelCompact_tfae (s : Set (WeakSpace 𝕜 E)) :
    [IsRelCompact s, IsRelCountablyCompact s, IsRelSeqCompact s].TFAE :=
  AngelicSpace.isRelCompact_tfae s

/-- Every point in the weak closure of a relatively countably compact subset of `WeakSpace 𝕜 E` is
the weak limit of a sequence in that subset. -/
theorem exists_seq_tendsto_of_isRelCountablyCompact {s : Set (WeakSpace 𝕜 E)}
    (hs : IsRelCountablyCompact s) {x : WeakSpace 𝕜 E} (hx : x ∈ closure s) :
    ∃ u : ℕ → WeakSpace 𝕜 E, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 x) :=
  AngelicSpace.exists_seq_tendsto_of_isRelCountablyCompact hs hx

end NormedWeakAngelic

end WeakSpace

/-! ### 3. Weak-$*$ Angelicity over Separable Topological Modules -/

namespace WeakDual

section SeparablePredual

variable {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [TopologicalSpace.MetrizableSpace 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [TopologicalSpace E] [TopologicalSpace.SeparableSpace E]

/-- When `𝕜` is metrizable and `E` is a separable topological `𝕜`-module (in particular, for any
separable topological vector space or separable normed space over `ℝ` or `ℂ`), `WeakDual 𝕜 E` is
angelic via Pryce's Angelic Theorem applied to evaluation on a countable dense sequence in `E`. -/
instance instAngelicSpace_of_separableSpace : AngelicSpace (WeakDual 𝕜 E) := by
  have : Nonempty E := ⟨0⟩
  have : TopologicalSpace.PseudoMetrizableSpace (ℕ → 𝕜) :=
    let := TopologicalSpace.pseudoMetrizableSpaceUniformity 𝕜
    have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated 𝕜
    inferInstance
  let D : ℕ → E := TopologicalSpace.denseSeq E
  refine AngelicSpace.of_continuous_injective (M := ℕ → 𝕜) (f := fun φ n ↦ φ (D n))
    (continuous_pi fun n ↦ WeakDual.continuous_eval continuous_id (D n)) fun φ ψ hφψ ↦ ?_
  exact DFunLike.ext'_iff.mpr <| (map_continuous φ).ext_on
    (TopologicalSpace.denseRange_denseSeq E) (map_continuous ψ)
    (Set.eqOn_range.mpr (funext fun n ↦ congrFun hφψ n))

/-- Over a metrizable scalar semiring and a separable topological module `E`, compactness,
countable compactness, and sequential compactness coincide for every subset of `WeakDual 𝕜 E`. -/
theorem isCompact_tfae_of_separableSpace (K : Set (WeakDual 𝕜 E)) :
    [IsCompact K, IsCountablyCompact K, IsSeqCompact K].TFAE :=
  AngelicSpace.isCompact_tfae K

/-- Over a metrizable scalar semiring and a separable topological module `E`, relative compactness,
relative countable compactness, and relative sequential compactness coincide for every subset of
`WeakDual 𝕜 E`. -/
theorem isRelCompact_tfae_of_separableSpace (s : Set (WeakDual 𝕜 E)) :
    [IsRelCompact s, IsRelCountablyCompact s, IsRelSeqCompact s].TFAE :=
  AngelicSpace.isRelCompact_tfae s

end SeparablePredual

/-! ### 4. Weak-$*$-to-Weak Isomorphism and Angelicity of Reflexive Duals -/

section ReflexiveDual

section NontriviallyNormedField

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- When the canonical evaluation `NormedSpace.inclusionInDoubleDual 𝕜 E` is surjective, the
algebraic identity on `StrongDual 𝕜 E` upgrades to a topological `𝕜`-linear isomorphism
`WeakDual 𝕜 E ≃L[𝕜] WeakSpace 𝕜 (StrongDual 𝕜 E)` between the weak-$*$ topology and the weak
topology of the strong dual. -/
noncomputable def continuousLinearEquivWeakSpaceOfSurjective
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    WeakDual 𝕜 E ≃L[𝕜] WeakSpace 𝕜 (StrongDual 𝕜 E) where
  toLinearEquiv := WeakDual.toStrongDual.trans (toWeakSpace 𝕜 (StrongDual 𝕜 E))
  continuous_toFun := by
    refine WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 (StrongDual 𝕜 E)).flip
      fun Φ ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj Φ
    exact WeakDual.continuous_eval continuous_id x
  continuous_invFun :=
    WeakDual.continuous_of_continuous_eval fun x ↦
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 (StrongDual 𝕜 E))
        (NormedSpace.inclusionInDoubleDual 𝕜 E x)

/-- Explicit characterization of `WeakDual.continuousLinearEquivWeakSpaceOfSurjective`. -/
lemma continuousLinearEquivWeakSpaceOfSurjective_def
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    (continuousLinearEquivWeakSpaceOfSurjective hsurj).toLinearEquiv =
      WeakDual.toStrongDual.trans (toWeakSpace 𝕜 (StrongDual 𝕜 E)) :=
  rfl

@[simp, grind =]
theorem continuousLinearEquivWeakSpaceOfSurjective_apply
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) (φ : WeakDual 𝕜 E) :
    continuousLinearEquivWeakSpaceOfSurjective hsurj φ =
      toWeakSpace 𝕜 (StrongDual 𝕜 E) φ.toStrongDual :=
  rfl

@[simp, grind =]
theorem continuousLinearEquivWeakSpaceOfSurjective_symm_apply
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (ψ : WeakSpace 𝕜 (StrongDual 𝕜 E)) :
    (continuousLinearEquivWeakSpaceOfSurjective hsurj).symm ψ =
      StrongDual.toWeakDual ((toWeakSpace 𝕜 (StrongDual 𝕜 E)).symm ψ) :=
  rfl

/-- When `NormedSpace.inclusionInDoubleDual 𝕜 E` is surjective, `WeakDual 𝕜 E` is homeomorphic to
`WeakSpace 𝕜 (StrongDual 𝕜 E)`. -/
noncomputable def homeomorphWeakSpaceOfSurjective
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    WeakDual 𝕜 E ≃ₜ WeakSpace 𝕜 (StrongDual 𝕜 E) :=
  (continuousLinearEquivWeakSpaceOfSurjective hsurj).toHomeomorph

/-- Explicit characterization of `WeakDual.homeomorphWeakSpaceOfSurjective`. -/
lemma homeomorphWeakSpaceOfSurjective_def
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    homeomorphWeakSpaceOfSurjective hsurj =
      (continuousLinearEquivWeakSpaceOfSurjective hsurj).toHomeomorph :=
  rfl

@[simp, grind =]
theorem homeomorphWeakSpaceOfSurjective_apply
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) (φ : WeakDual 𝕜 E) :
    homeomorphWeakSpaceOfSurjective hsurj φ =
      toWeakSpace 𝕜 (StrongDual 𝕜 E) φ.toStrongDual :=
  rfl

@[simp, grind =]
theorem homeomorphWeakSpaceOfSurjective_symm_apply
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (ψ : WeakSpace 𝕜 (StrongDual 𝕜 E)) :
    (homeomorphWeakSpaceOfSurjective hsurj).symm ψ =
      StrongDual.toWeakDual ((toWeakSpace 𝕜 (StrongDual 𝕜 E)).symm ψ) :=
  rfl

end NontriviallyNormedField

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- When `NormedSpace.inclusionInDoubleDual 𝕜 E` is surjective (in particular, for every reflexive
Banach space `E`, without any separability assumption), `WeakDual 𝕜 E` is angelic. -/
theorem angelicSpace_of_surjective_inclusionInDoubleDual
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    AngelicSpace (WeakDual 𝕜 E) :=
  (homeomorphWeakSpaceOfSurjective hsurj).angelicSpace_iff.mpr inferInstance

/-- When `NormedSpace.inclusionInDoubleDual 𝕜 E` is surjective, compactness, countable compactness,
and sequential compactness coincide for every subset of `WeakDual 𝕜 E`. -/
theorem isCompact_tfae_of_surjective_inclusionInDoubleDual
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) (K : Set (WeakDual 𝕜 E)) :
    [IsCompact K, IsCountablyCompact K, IsSeqCompact K].TFAE := by
  have := angelicSpace_of_surjective_inclusionInDoubleDual hsurj
  exact AngelicSpace.isCompact_tfae K

/-- When `NormedSpace.inclusionInDoubleDual 𝕜 E` is surjective, relative compactness, relative
countable compactness, and relative sequential compactness coincide for every subset of
`WeakDual 𝕜 E`. -/
theorem isRelCompact_tfae_of_surjective_inclusionInDoubleDual
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) (s : Set (WeakDual 𝕜 E)) :
    [IsRelCompact s, IsRelCountablyCompact s, IsRelSeqCompact s].TFAE := by
  have := angelicSpace_of_surjective_inclusionInDoubleDual hsurj
  exact AngelicSpace.isRelCompact_tfae s

end RCLike

end ReflexiveDual

/-! ### 5. Weak-$*$ Sequentially Compact Dual Unit Balls -/

section WeakStarSeqCompactBall

/-- A normed space `E` over `𝕜 ∈ {ℝ, ℂ}` has a *weak-$*$ sequentially compact dual unit ball* if
the closed unit ball of `StrongDual 𝕜 E` is sequentially compact in `WeakDual 𝕜 E`. -/
def IsWeakStarSeqCompactBall (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Prop :=
  IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1)

/-- Explicit equational unfolding of `WeakDual.IsWeakStarSeqCompactBall`. -/
lemma isWeakStarSeqCompactBall_def (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    IsWeakStarSeqCompactBall 𝕜 E =
      IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1) :=
  rfl

/-- Logical characterization of `WeakDual.IsWeakStarSeqCompactBall`. -/
@[simp, grind =]
theorem isWeakStarSeqCompactBall_iff (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    IsWeakStarSeqCompactBall 𝕜 E ↔
      IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1) :=
  Iff.rfl

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `E` has a weak-$*$ sequentially compact dual unit ball, then every operator-norm closed ball
in `StrongDual 𝕜 E` is sequentially compact in `WeakDual 𝕜 E`. -/
theorem IsWeakStarSeqCompactBall.isSeqCompact_closedBall (h : IsWeakStarSeqCompactBall 𝕜 E)
    (x' : StrongDual 𝕜 E) (r : ℝ) :
    IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall x' r) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Metric.closedBall_eq_empty.mpr hr, preimage_empty]
    exact fun _ hx ↦ False.elim (hx 0)
  · have hsing : WeakDual.toStrongDual ⁻¹' Metric.closedBall x' 0 = {StrongDual.toWeakDual x'} := by
      ext φ
      simp [← WeakDual.toStrongDual_inj]
    rw [hsing]
    exact fun _ hx ↦ ⟨StrongDual.toWeakDual x', mem_singleton _, id, strictMono_id,
      tendsto_const_nhds.congr fun n ↦ (mem_singleton_iff.mp (hx n)).symm⟩
  · let T : WeakDual 𝕜 E → WeakDual 𝕜 E :=
      fun φ ↦ (r : 𝕜) • φ + StrongDual.toWeakDual x'
    have hT_cont : Continuous T :=
      (continuous_const_smul (r : 𝕜)).add continuous_const
    have hT_img : T '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1) =
        WeakDual.toStrongDual ⁻¹' Metric.closedBall x' r := by
      ext ψ
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        have hφ_norm : ‖φ.toStrongDual‖ ≤ 1 := by simpa using hφ
        simp only [T, mem_preimage, map_add, map_smul, StrongDual.toStrongDual_toWeakDual,
          mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul, RCLike.norm_ofReal,
          abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le hφ_norm
      · intro hψ
        have hψ_norm : ‖ψ.toStrongDual - x'‖ ≤ r := by simpa [dist_eq_norm] using hψ
        let φ : WeakDual 𝕜 E := ((r⁻¹ : ℝ) : 𝕜) • (ψ - StrongDual.toWeakDual x')
        refine ⟨φ, ?_, ?_⟩
        · simp only [φ, mem_preimage, map_smul, map_sub, StrongDual.toStrongDual_toWeakDual,
            mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hr)]
          exact (inv_mul_le_one₀ hr).mpr hψ_norm
        · have hmul : (r : 𝕜) * ((r⁻¹ : ℝ) : 𝕜) = 1 := by
            norm_cast
            exact mul_inv_cancel₀ hr.ne'
          change (r : 𝕜) • (((r⁻¹ : ℝ) : 𝕜) • (ψ - StrongDual.toWeakDual x')) +
              StrongDual.toWeakDual x' = ψ
          rw [smul_smul, hmul, one_smul, sub_add_cancel]
    rw [← hT_img]
    exact h.image hT_cont.seqContinuous

/-- A normed space `E` has a weak-$*$ sequentially compact dual unit ball if and only if every
closed ball in `StrongDual 𝕜 E` is sequentially compact in `WeakDual 𝕜 E`. -/
theorem isWeakStarSeqCompactBall_iff_forall_closedBall :
    IsWeakStarSeqCompactBall 𝕜 E ↔
      ∀ (x' : StrongDual 𝕜 E) (r : ℝ),
        IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall x' r) :=
  ⟨fun h x' r ↦ h.isSeqCompact_closedBall x' r, fun h ↦ h 0 1⟩

/-- Having a weak-$*$ sequentially compact dual unit ball transfers along topological `𝕜`-linear
isomorphisms. -/
theorem IsWeakStarSeqCompactBall.of_continuousLinearEquiv (e : E ≃L[𝕜] F)
    (hE : IsWeakStarSeqCompactBall 𝕜 E) : IsWeakStarSeqCompactBall 𝕜 F := by
  let g : WeakDual 𝕜 E → WeakDual 𝕜 F := fun φ ↦
    StrongDual.toWeakDual (φ.toStrongDual.comp e.symm.toContinuousLinearMap)
  have hg_cont : Continuous g :=
    WeakDual.continuous_of_continuous_eval fun y ↦
      WeakDual.continuous_eval continuous_id (e.symm y)
  let R : ℝ := ‖(e : E →L[𝕜] F)‖
  have hsub : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 F) 1 ⊆
      g '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) R) := by
    intro ψ hψ
    have hψ_norm : ‖ψ.toStrongDual‖ ≤ 1 := by simpa using hψ
    let φ : WeakDual 𝕜 E := StrongDual.toWeakDual (ψ.toStrongDual.comp (e : E →L[𝕜] F))
    refine ⟨φ, ?_, ?_⟩
    · simp only [φ, R, mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
      exact (ψ.toStrongDual.opNorm_comp_le (e : E →L[𝕜] F)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hψ_norm)
    · exact DFunLike.ext _ _ fun y ↦ by simp [g, φ]
  have hseq_img : IsSeqCompact
      (g '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) R)) :=
    (hE.isSeqCompact_closedBall 0 R).image hg_cont.seqContinuous
  exact (hseq_img.isRelSeqCompact.mono hsub).isSeqCompact_of_isClosed
    (WeakDual.isClosed_closedBall 0 1)

/-- If `WeakDual 𝕜 E` is angelic, then `E` has a weak-$*$ sequentially compact dual unit ball by the
Banach--Alaoglu theorem and Pryce's Lemma 0.3. -/
theorem isWeakStarSeqCompactBall_of_angelicSpace [AngelicSpace (WeakDual 𝕜 E)] :
    IsWeakStarSeqCompactBall 𝕜 E :=
  AngelicSpace.isSeqCompact_of_isCompact (WeakDual.isCompact_closedBall 0 1)

/-- Every separable normed space over `ℝ` or `ℂ` has a weak-$*$ sequentially compact dual unit ball
(sequential Banach--Alaoglu theorem). -/
theorem isWeakStarSeqCompactBall_of_separableSpace [SeparableSpace E] :
    IsWeakStarSeqCompactBall 𝕜 E :=
  WeakDual.isSeqCompact_closedBall 𝕜 E 0 1

/-- Every normed space `E` over `ℝ` or `ℂ` whose canonical map `NormedSpace.inclusionInDoubleDual`
is surjective has a weak-$*$ sequentially compact dual unit ball (without any separability
assumption on `E`). -/
theorem isWeakStarSeqCompactBall_of_surjective_inclusionInDoubleDual
    (hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    IsWeakStarSeqCompactBall 𝕜 E := by
  have := angelicSpace_of_surjective_inclusionInDoubleDual hsurj
  exact isWeakStarSeqCompactBall_of_angelicSpace

end WeakStarSeqCompactBall

end WeakDual

namespace ContinuousLinearEquiv

/-- Two continuously linearly equivalent normed spaces simultaneously satisfy or fail
`WeakDual.IsWeakStarSeqCompactBall`. -/
theorem isWeakStarSeqCompactBall_iff {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) :
    WeakDual.IsWeakStarSeqCompactBall 𝕜 E ↔ WeakDual.IsWeakStarSeqCompactBall 𝕜 F :=
  ⟨WeakDual.IsWeakStarSeqCompactBall.of_continuousLinearEquiv e,
    WeakDual.IsWeakStarSeqCompactBall.of_continuousLinearEquiv e.symm⟩

end ContinuousLinearEquiv

/-! ### 6. Infinite-Dimensional `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

namespace lp

private lemma nontrivial_lp_real {ι : Type*} [Nonempty ι] (p : ℝ≥0∞) :
    Nontrivial (lp (fun _ : ι ↦ ℝ) p) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨lp.single p i₀ (1 : ℝ), 0, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) ?_⟩
  simpa using congrArg (fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i₀) h

/-- The weak space `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` of the real Hilbert space `ℓ²(ℕ, ℝ)` is
angelic. -/
theorem angelicSpace_weakSpace_two_real : AngelicSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  inferInstance

/-- The weak-$*$ dual `WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` of the real Hilbert space `ℓ²(ℕ, ℝ)` is
angelic. -/
theorem angelicSpace_weakDual_two_real : AngelicSpace (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  exact inferInstance

/-- The real Hilbert space `ℓ²(ℕ, ℝ)` has a weak-$*$ sequentially compact dual unit ball. -/
theorem isWeakStarSeqCompactBall_two_real :
    WeakDual.IsWeakStarSeqCompactBall ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  exact WeakDual.isWeakStarSeqCompactBall_of_separableSpace

/-- Separable reflexive witness: `ℓ²(ℕ, ℝ)` is nontrivial, separable, and reflexive, both its weak
space and its weak-$*$ dual are angelic, and its dual unit ball is weak-$*$ sequentially
compact. -/
theorem weakAngelic_witness_lp_two_real :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      AngelicSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      AngelicSpace (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      WeakDual.IsWeakStarSeqCompactBall ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨nontrivial_lp_real 2, lp.separableSpace (by norm_num),
    lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num),
    angelicSpace_weakSpace_two_real, angelicSpace_weakDual_two_real,
    isWeakStarSeqCompactBall_two_real⟩

/-- Separable non-reflexive witness: `ℓ¹(ℕ, ℝ)` is nontrivial, separable, and non-reflexive, yet its
weak-$*$ dual is angelic and its dual unit ball is weak-$*$ sequentially compact. -/
theorem weakAngelic_witness_lp_one_real :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      ¬ Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      AngelicSpace (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      WeakDual.IsWeakStarSeqCompactBall ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
  have hsep : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.separableSpace ENNReal.one_ne_top
  exact ⟨nontrivial_lp_real 1, hsep, lp.not_surjective_inclusionInDoubleDual_one,
    inferInstance, WeakDual.isWeakStarSeqCompactBall_of_separableSpace⟩

/-- The uncountable Hilbert space `ℓ²(ℝ, ℝ)` is not separable. -/
theorem not_separableSpace_real_two :
    ¬ SeparableSpace (lp (fun _ : ℝ ↦ ℝ) 2) := by
  classical
  intro hsep
  let e : ℝ → lp (fun _ : ℝ ↦ ℝ) 2 := fun r ↦ lp.single 2 r (1 : ℝ)
  let B : ℝ → Set (lp (fun _ : ℝ ↦ ℝ) 2) := fun r ↦ Metric.ball (e r) (1 / 2)
  have hdisj : Pairwise (Disjoint on B) := fun r s hrs ↦
    Set.disjoint_left.mpr fun x hxr hxs ↦ by
      have h1 : (1 : ℝ) ≤ ‖e r - e s‖ := by
        have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (e r - e s) r
        simpa [e, lp.single_apply, hrs] using hle
      have hlt : dist (e r) (e s) < 1 := by
        calc dist (e r) (e s) ≤ dist (e r) x + dist x (e s) := dist_triangle _ x _
          _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball'.mp hxr) (Metric.mem_ball.mp hxs)
          _ = 1 := by norm_num
      rw [dist_eq_norm] at hlt
      linarith
  have hcnt : Countable ℝ := hdisj.countable_of_isOpen_disjoint
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  exact not_countable hcnt

/-- Non-separable reflexive witness: `ℓ²(ℝ, ℝ)` is nontrivial, non-separable, and reflexive, yet its
weak-$*$ dual is angelic and its dual unit ball is weak-$*$ sequentially compact. -/
theorem weakAngelic_witness_lp_real_two :
    Nontrivial (lp (fun _ : ℝ ↦ ℝ) 2) ∧
      ¬ SeparableSpace (lp (fun _ : ℝ ↦ ℝ) 2) ∧
      Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℝ ↦ ℝ) 2)) ∧
      AngelicSpace (WeakDual ℝ (lp (fun _ : ℝ ↦ ℝ) 2)) ∧
      WeakDual.IsWeakStarSeqCompactBall ℝ (lp (fun _ : ℝ ↦ ℝ) 2) := by
  have hsurj : Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℝ ↦ ℝ) 2)) :=
    lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num)
  exact ⟨nontrivial_lp_real 2, not_separableSpace_real_two, hsurj,
    WeakDual.angelicSpace_of_surjective_inclusionInDoubleDual hsurj,
    WeakDual.isWeakStarSeqCompactBall_of_surjective_inclusionInDoubleDual hsurj⟩

/-- The Banach space `ℓ∞(ℕ, ℝ)` does not have a weak-$*$ sequentially compact dual unit ball:
the sequence of coordinate evaluation functionals has no weak-$*$ convergent subsequence. -/
theorem not_isWeakStarSeqCompactBall_infty_real :
    ¬ WeakDual.IsWeakStarSeqCompactBall ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := by
  classical
  intro hball
  let δ : ℕ → WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
    fun n ↦ StrongDual.toWeakDual (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ n)
  have hδ_mem : ∀ n, δ n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) 1 := fun n ↦ by
    simp only [δ, mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa [one_mul] using lp.norm_apply_le_norm ENNReal.top_ne_zero x n
  obtain ⟨ψ, -, φ, hφ, hlim⟩ := hball hδ_mem
  let E_even : Set ℕ := range fun k ↦ φ (2 * k)
  have hx_mem : Memℓp (fun m : ℕ ↦ if m ∈ E_even then (1 : ℝ) else 0) ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    split_ifs <;> norm_num
  let x : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨fun m ↦ if m ∈ E_even then 1 else 0, hx_mem⟩
  have h_eval : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 (ψ x)) :=
    ((WeakDual.continuous_eval continuous_id x).tendsto ψ).comp hlim
  have heven : ∀ k, x (φ (2 * k)) = 1 := fun k ↦ by
    have hm : φ (2 * k) ∈ E_even := ⟨k, rfl⟩
    change (if φ (2 * k) ∈ E_even then (1 : ℝ) else 0) = 1
    simp [hm]
  have hodd : ∀ k, x (φ (2 * k + 1)) = 0 := fun k ↦ by
    have hm : φ (2 * k + 1) ∉ E_even := by
      rintro ⟨j, hj⟩
      have := hφ.injective hj
      omega
    change (if φ (2 * k + 1) ∈ E_even then (1 : ℝ) else 0) = 0
    simp [hm]
  have hlim1 : Tendsto (fun k : ℕ ↦ x (φ (2 * k))) atTop (𝓝 (ψ x)) :=
    h_eval.comp (strictMono_mul_left_of_pos (by omega : 0 < 2)).tendsto_atTop
  have hlim0 : Tendsto (fun k : ℕ ↦ x (φ (2 * k + 1))) atTop (𝓝 (ψ x)) :=
    h_eval.comp ((strictMono_mul_left_of_pos (by omega : 0 < 2)).add_const 1).tendsto_atTop
  have hψ1 : ψ x = 1 := tendsto_nhds_unique hlim1 (by simp [heven])
  have hψ0 : ψ x = 0 := tendsto_nhds_unique hlim0 (by simp [hodd])
  linarith

/-- The weak-$*$ dual `WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)` is not angelic, demonstrating that
`TopologicalSpace.SeparableSpace E` and `Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)` cannot
be dropped in `WeakDual.instAngelicSpace_of_separableSpace` and
`WeakDual.angelicSpace_of_surjective_inclusionInDoubleDual`. -/
theorem not_angelicSpace_weakDual_infty_real :
    ¬ AngelicSpace (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) := fun h ↦ by
  have := h
  exact not_isWeakStarSeqCompactBall_infty_real WeakDual.isWeakStarSeqCompactBall_of_angelicSpace

/-- Combined sharpness witness on `ℓ∞(ℕ, ℝ)` and `Set ℕ → Bool`: `ℓ∞(ℕ, ℝ)` is nontrivial and its
weak space `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)` is angelic, whereas its dual unit ball fails
weak-$*$ sequential compactness and its weak-$*$ dual `WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)` (like the
compact Hausdorff product `Set ℕ → Bool`) fails `TopologicalSpace.AngelicSpace`. -/
theorem weakAngelic_counterexample_lp_infty_real :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) ∞) ∧
      AngelicSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) ∧
      ¬ WeakDual.IsWeakStarSeqCompactBall ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) ∧
      ¬ AngelicSpace (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) ∧
      ¬ AngelicSpace (Set ℕ → Bool) :=
  ⟨nontrivial_lp_real ∞, inferInstance, not_isWeakStarSeqCompactBall_infty_real,
    not_angelicSpace_weakDual_infty_real, not_angelicSpace_set_nat_bool⟩

end lp
