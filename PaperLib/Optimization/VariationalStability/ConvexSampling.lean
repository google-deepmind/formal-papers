module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Convex Sampling, Helly Reduction, Slater Continuity, and Tikhonov Regularization

This module develops finite-sample reduction and variational stability results for convex
semi-infinite programs (CSIPs) of the form
$$\min_{w \in P} J(w) \quad \text{subject to} \quad g(t, w) \in X \quad (t \in S),$$
together with their finite-sample relaxations over sample tuples `T : ι → I` taking values in `S`.

## Main declarations

- Core definitions and attainment API: `VariationalAnalysis.sampledFeasSet`,
  `VariationalAnalysis.fullFeasSet`, `VariationalAnalysis.sampledValue`,
  `VariationalAnalysis.fullValue`, `VariationalAnalysis.sampledFeasSet_isCompact`,
  `VariationalAnalysis.sampledFeasSet_convex`, `VariationalAnalysis.fullFeasSet_isCompact`,
  `VariationalAnalysis.fullFeasSet_convex`,
  `VariationalAnalysis.exists_isMinOn_sampledFeasSet`,
  `VariationalAnalysis.exists_isMinOn_fullFeasSet`,
  `VariationalAnalysis.sampledValue_eq_of_isMinOn`,
  `VariationalAnalysis.fullValue_eq_of_isMinOn`,
  `VariationalAnalysis.sampledValue_le_fullValue`.
- Unconditional lower semicontinuity: `VariationalAnalysis.lowerSemicontinuousOn_sampledValue`.
- Continuity under an interior Slater point:
  `VariationalAnalysis.continuousOn_sampledValue_of_slater`.
- Helly finite-sample reduction:
  `VariationalAnalysis.exists_empty_sampledFeasSet_of_empty_fullFeasSet`,
  `VariationalAnalysis.exists_lt_sampledValue_of_lt_fullValue`,
  `VariationalAnalysis.exists_isMaxOn_sampledValue_eq_fullValue`.
- Linear-subspace kernel stabilization:
  `VariationalAnalysis.exists_sampledFeasSet_eq_fullFeasSet_of_submodule`,
  `VariationalAnalysis.exists_isMaxOn_sampledValue_eq_fullValue_of_submodule`.
- Tikhonov strict-convexity regularization:
  `VariationalAnalysis.existsUnique_isMinOn_strictConvexOn`,
  `VariationalAnalysis.tikhonov_tendsto_of_strictConvexOn`,
  `VariationalAnalysis.tikhonov_tendsto_of_relaxed_superset`.
- Concrete positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Vaibhav Upadhyay, Siddhartha Ganguly, Debasish Chatterjee, *Exact Solutions to a Class of
  Constrained Optimal Control Problems via Lossless Convexification for Digital Control*,
  arXiv:2607.12109 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace VariationalAnalysis

/-! ### 1. Core Definitions and Attainment API -/

section Core

/-- The sampled feasible set for constraint map `g`, ambient set `P`, target `X`, and `T`. -/
def sampledFeasSet {I W E ι : Type*} (P : Set W) (X : Set E) (g : I → W → E)
    (T : ι → I) : Set W :=
  { w ∈ P | ∀ i, g (T i) w ∈ X }

/-- The full semi-infinite feasible set associated with an index set `S : Set I`. -/
def fullFeasSet {I W E : Type*} (P : Set W) (X : Set E) (g : I → W → E) (S : Set I) : Set W :=
  { w ∈ P | ∀ t ∈ S, g t w ∈ X }

/-- The sampled optimal value over `sampledFeasSet P X g T`. -/
noncomputable def sampledValue {I W E ι : Type*} (P : Set W) (X : Set E) (J : W → ℝ)
    (g : I → W → E) (T : ι → I) : ℝ :=
  sInf (J '' sampledFeasSet P X g T)

/-- The full semi-infinite optimal value over `fullFeasSet P X g S`. -/
noncomputable def fullValue {I W E : Type*} (P : Set W) (X : Set E) (J : W → ℝ)
    (g : I → W → E) (S : Set I) : ℝ :=
  sInf (J '' fullFeasSet P X g S)

theorem sampledFeasSet_def {I W E ι : Type*} (P : Set W) (X : Set E) (g : I → W → E)
    (T : ι → I) : sampledFeasSet P X g T = { w ∈ P | ∀ i, g (T i) w ∈ X } := rfl

@[simp, grind =]
theorem mem_sampledFeasSet_iff {I W E ι : Type*} {P : Set W} {X : Set E} {g : I → W → E}
    {T : ι → I} {w : W} : w ∈ sampledFeasSet P X g T ↔ w ∈ P ∧ ∀ i, g (T i) w ∈ X := Iff.rfl

theorem fullFeasSet_def {I W E : Type*} (P : Set W) (X : Set E) (g : I → W → E) (S : Set I) :
    fullFeasSet P X g S = { w ∈ P | ∀ t ∈ S, g t w ∈ X } := rfl

@[simp, grind =]
theorem mem_fullFeasSet_iff {I W E : Type*} {P : Set W} {X : Set E} {g : I → W → E}
    {S : Set I} {w : W} : w ∈ fullFeasSet P X g S ↔ w ∈ P ∧ ∀ t ∈ S, g t w ∈ X := Iff.rfl

theorem sampledValue_def {I W E ι : Type*} (P : Set W) (X : Set E) (J : W → ℝ)
    (g : I → W → E) (T : ι → I) :
    sampledValue P X J g T = sInf (J '' sampledFeasSet P X g T) := rfl

theorem fullValue_def {I W E : Type*} (P : Set W) (X : Set E) (J : W → ℝ)
    (g : I → W → E) (S : Set I) :
    fullValue P X J g S = sInf (J '' fullFeasSet P X g S) := rfl

/-- Inclusion of the sampled feasible set into the ambient set `P`. -/
theorem sampledFeasSet_subset {I W E ι : Type*} {P : Set W} {X : Set E} {g : I → W → E}
    {T : ι → I} : sampledFeasSet P X g T ⊆ P := fun _ hw ↦ hw.1

/-- Inclusion of the full feasible set into the ambient set `P`. -/
theorem fullFeasSet_subset {I W E : Type*} {P : Set W} {X : Set E} {g : I → W → E}
    {S : Set I} : fullFeasSet P X g S ⊆ P := fun _ hw ↦ hw.1

/-- Inclusion of the full feasible set in every sampled feasible set with sample points in `S`. -/
theorem fullFeasSet_subset_sampledFeasSet {I W E ι : Type*} {P : Set W} {X : Set E}
    {g : I → W → E} {S : Set I} {T : ι → I} (hT : T ∈ Set.pi univ (fun _ : ι ↦ S)) :
    fullFeasSet P X g S ⊆ sampledFeasSet P X g T :=
  fun _ hw ↦ ⟨hw.1, fun i ↦ hw.2 (T i) (hT i (mem_univ i))⟩

private lemma isCompact_iInter_preimage {W E κ : Type*} [TopologicalSpace W] [TopologicalSpace E]
    {P : Set W} {X : Set E} (f : κ → W → E)
    (hP : IsCompact P) (hX : IsClosed X) (hf : ∀ k, ContinuousOn (f k) P) :
    IsCompact { w ∈ P | ∀ k, f k w ∈ X } := by
  have hcompP : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let K : Set P := ⋂ k, (fun w : P ↦ f k w) ⁻¹' X
  have hK_closed : IsClosed K :=
    isClosed_iInter fun k ↦ hX.preimage (continuousOn_iff_continuous_domRestrict.mp (hf k))
  have h_eq : Subtype.val '' K = { w ∈ P | ∀ k, f k w ∈ X } := by
    ext w
    simp only [mem_image, mem_iInter, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right, exists_prop, K, mem_ofPred_eq]
  rw [← h_eq]
  exact hK_closed.isCompact.image continuous_subtypeVal

/-- Compactness of `sampledFeasSet` when `P` is compact, `X` is closed, and `g (T i)` is continuous
on `P`. -/
theorem sampledFeasSet_isCompact {I W E ι : Type*} [TopologicalSpace W] [TopologicalSpace E]
    {P : Set W} {X : Set E} {g : I → W → E} {T : ι → I}
    (hP : IsCompact P) (hX : IsClosed X) (hg : ∀ i, ContinuousOn (g (T i)) P) :
    IsCompact (sampledFeasSet P X g T) :=
  isCompact_iInter_preimage (fun i ↦ g (T i)) hP hX hg

/-- Compactness of `fullFeasSet` when `P` is compact, `X` is closed, and `g t` is continuous on `P`
for each `t ∈ S`. -/
theorem fullFeasSet_isCompact {I W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    {P : Set W} {X : Set E} {g : I → W → E} {S : Set I}
    (hP : IsCompact P) (hX : IsClosed X) (hg : ∀ t ∈ S, ContinuousOn (g t) P) :
    IsCompact (fullFeasSet P X g S) := by
  have h_eq : { w ∈ P | ∀ t : S, g t.val w ∈ X } = fullFeasSet P X g S := by
    ext w; simp [Subtype.forall]
  rw [← h_eq]
  exact isCompact_iInter_preimage (fun t : S ↦ g t.val) hP hX fun t ↦ hg t.val t.property

/-- Convexity of `sampledFeasSet` from convexity of `P` and of each sampled fiber. -/
theorem sampledFeasSet_convex_of_convex {I W E ι : Type*} [AddCommMonoid W] [Module ℝ W]
    {P : Set W} {X : Set E} {g : I → W → E} {T : ι → I}
    (hP : Convex ℝ P) (hg : ∀ i, Convex ℝ { w ∈ P | g (T i) w ∈ X }) :
    Convex ℝ (sampledFeasSet P X g T) := by
  have h_eq : sampledFeasSet P X g T = P ∩ ⋂ i, { w ∈ P | g (T i) w ∈ X } := by
    ext w; simp only [mem_sampledFeasSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ ⟨h1, h2 i⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ (h2 i).2⟩⟩
  rw [h_eq]; exact hP.inter (convex_iInter hg)

/-- Convexity of `sampledFeasSet` when `P` and `X` are convex and `g (T i)` is affine on `P`. -/
theorem sampledFeasSet_convex {I W E ι : Type*} [AddCommMonoid W] [Module ℝ W]
    [AddCommMonoid E] [Module ℝ E] {P : Set W} {X : Set E} {g : I → W → E} {T : ι → I}
    (hP : Convex ℝ P) (hX : Convex ℝ X)
    (hg : ∀ i, ∀ u ∈ P, ∀ v ∈ P, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      g (T i) (a • u + b • v) = a • g (T i) u + b • g (T i) v) :
    Convex ℝ (sampledFeasSet P X g T) :=
  sampledFeasSet_convex_of_convex hP fun i u hu v hv a b ha hb hab ↦
    ⟨hP hu.1 hv.1 ha hb hab,
      by rw [hg i u hu.1 v hv.1 a b ha hb hab]; exact hX hu.2 hv.2 ha hb hab⟩

/-- Convexity of `fullFeasSet` from convexity of `P` and of each indexed fiber over `S`. -/
theorem fullFeasSet_convex_of_convex {I W E : Type*} [AddCommMonoid W] [Module ℝ W]
    {P : Set W} {X : Set E} {g : I → W → E} {S : Set I}
    (hP : Convex ℝ P) (hg : ∀ t ∈ S, Convex ℝ { w ∈ P | g t w ∈ X }) :
    Convex ℝ (fullFeasSet P X g S) := by
  have h_eq : fullFeasSet P X g S = P ∩ ⋂ t : S, { w ∈ P | g t.val w ∈ X } := by
    ext w; simp only [mem_fullFeasSet_iff, mem_inter_iff, mem_iInter, Subtype.forall, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun t ht ↦ ⟨h1, h2 t ht⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun t ht ↦ (h2 t ht).2⟩⟩
  rw [h_eq]; exact hP.inter (convex_iInter fun t ↦ hg t.val t.property)

/-- Convexity of `fullFeasSet` when `P` and `X` are convex and `g t` is affine on `P` for `t ∈ S`.
-/
theorem fullFeasSet_convex {I W E : Type*} [AddCommMonoid W] [Module ℝ W]
    [AddCommMonoid E] [Module ℝ E] {P : Set W} {X : Set E} {g : I → W → E} {S : Set I}
    (hP : Convex ℝ P) (hX : Convex ℝ X)
    (hg : ∀ t ∈ S, ∀ u ∈ P, ∀ v ∈ P, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      g t (a • u + b • v) = a • g t u + b • g t v) :
    Convex ℝ (fullFeasSet P X g S) :=
  fullFeasSet_convex_of_convex hP fun t ht u hu v hv a b ha hb hab ↦
    ⟨hP hu.1 hv.1 ha hb hab,
      by rw [hg t ht u hu.1 v hv.1 a b ha hb hab]; exact hX hu.2 hv.2 ha hb hab⟩

/-- Attainment of the minimum of `J` over a nonempty compact `sampledFeasSet`. -/
theorem exists_isMinOn_sampledFeasSet {I W E ι : Type*} [TopologicalSpace W]
    {P : Set W} {X : Set E} {J : W → ℝ} {g : I → W → E} {T : ι → I}
    (hcomp : IsCompact (sampledFeasSet P X g T)) (hne : (sampledFeasSet P X g T).Nonempty)
    (hJ : ContinuousOn J (sampledFeasSet P X g T)) :
    ∃ w ∈ sampledFeasSet P X g T, IsMinOn J (sampledFeasSet P X g T) w :=
  hcomp.exists_isMinOn hne hJ

/-- Attainment of the minimum of `J` over a nonempty compact `fullFeasSet`. -/
theorem exists_isMinOn_fullFeasSet {I W E : Type*} [TopologicalSpace W]
    {P : Set W} {X : Set E} {J : W → ℝ} {g : I → W → E} {S : Set I}
    (hcomp : IsCompact (fullFeasSet P X g S)) (hne : (fullFeasSet P X g S).Nonempty)
    (hJ : ContinuousOn J (fullFeasSet P X g S)) :
    ∃ w ∈ fullFeasSet P X g S, IsMinOn J (fullFeasSet P X g S) w :=
  hcomp.exists_isMinOn hne hJ

/-- Identification of `sampledValue` with `J w` at any minimizer `w ∈ sampledFeasSet`. -/
theorem sampledValue_eq_of_isMinOn {I W E ι : Type*} {P : Set W} {X : Set E} {J : W → ℝ}
    {g : I → W → E} {T : ι → I} {w : W}
    (hw : w ∈ sampledFeasSet P X g T) (hmin : IsMinOn J (sampledFeasSet P X g T) w) :
    sampledValue P X J g T = J w :=
  IsLeast.csInf_eq ⟨mem_image_of_mem J hw, fun _ ⟨_, hu, hju⟩ ↦ hju ▸ hmin hu⟩

/-- Identification of `fullValue` with `J w` at any minimizer `w ∈ fullFeasSet`. -/
theorem fullValue_eq_of_isMinOn {I W E : Type*} {P : Set W} {X : Set E} {J : W → ℝ}
    {g : I → W → E} {S : Set I} {w : W}
    (hw : w ∈ fullFeasSet P X g S) (hmin : IsMinOn J (fullFeasSet P X g S) w) :
    fullValue P X J g S = J w :=
  IsLeast.csInf_eq ⟨mem_image_of_mem J hw, fun _ ⟨_, hu, hju⟩ ↦ hju ▸ hmin hu⟩

/-- Relaxation inequality `sampledValue ≤ fullValue` when `T` samples from `S`, `fullFeasSet` is
nonempty, and `J '' sampledFeasSet` is bounded below. -/
theorem sampledValue_le_fullValue {I W E ι : Type*} {P : Set W} {X : Set E} {J : W → ℝ}
    {g : I → W → E} {S : Set I} {T : ι → I}
    (hT : T ∈ Set.pi univ (fun _ : ι ↦ S)) (hne : (fullFeasSet P X g S).Nonempty)
    (hbdd : BddBelow (J '' sampledFeasSet P X g T)) :
    sampledValue P X J g T ≤ fullValue P X J g S :=
  csInf_le_csInf hbdd (hne.image J) (image_mono (fullFeasSet_subset_sampledFeasSet hT))

/-- Relaxation inequality `sampledValue ≤ fullValue` when `sampledFeasSet` is compact and `J` is
continuous thereon. -/
theorem sampledValue_le_fullValue_of_isCompact {I W E ι : Type*} [TopologicalSpace W]
    {P : Set W} {X : Set E} {J : W → ℝ} {g : I → W → E} {S : Set I} {T : ι → I}
    (hT : T ∈ Set.pi univ (fun _ : ι ↦ S)) (hne : (fullFeasSet P X g S).Nonempty)
    (hcomp : IsCompact (sampledFeasSet P X g T)) (hJ : ContinuousOn J (sampledFeasSet P X g T)) :
    sampledValue P X J g T ≤ fullValue P X J g S :=
  sampledValue_le_fullValue hT hne (hcomp.bddBelow_image hJ)

end Core

/-! ### 2. Unconditional Lower Semicontinuity -/

section LowerSemicontinuous

/-- Unconditional lower semicontinuity of `sampledValue` over sample tuples in `S` when `P` is
compact, `X` is closed, `J` and `g` are continuous, and every sampled feasible set is nonempty. -/
theorem lowerSemicontinuousOn_sampledValue {I W E ι : Type*}
    [TopologicalSpace I] [TopologicalSpace W] [TopologicalSpace E]
    {P : Set W} {X : Set E} {J : W → ℝ} {g : I → W → E} {S : Set I}
    (hP : IsCompact P) (hX : IsClosed X) (hJ : ContinuousOn J P)
    (hg : ContinuousOn (Function.uncurry g) (S ×ˢ P))
    (hne : ∀ T ∈ Set.pi univ (fun _ : ι ↦ S), (sampledFeasSet P X g T).Nonempty) :
    LowerSemicontinuousOn (sampledValue P X J g) (Set.pi univ (fun _ : ι ↦ S)) := by
  classical
  let PiSet : Set (ι → I) := Set.pi univ (fun _ : ι ↦ S)
  intro T₀ hT₀ y hy
  by_contra h_not
  let B : Set (ι → I) := { T ∈ PiSet | sampledValue P X J g T ≤ y }
  let ℱ : Filter (ι → I) := 𝓝[PiSet] T₀ ⊓ 𝓟 B
  have hℱ_ne : ℱ.NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
    by_contra h_emp; apply h_not
    filter_upwards [hs, self_mem_nhdsWithin] with T hTs hTPi
    by_contra h_le; exact h_emp ⟨T, hTs, hTPi, not_lt.mp h_le⟩
  have h_ex : ∀ T ∈ B, ∃ w ∈ sampledFeasSet P X g T, IsMinOn J (sampledFeasSet P X g T) w := by
    intro T hT
    have hgT : ∀ i, ContinuousOn (g (T i)) P := fun i ↦
      hg.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun w hw ↦ ⟨hT.1 i (mem_univ i), hw⟩)
    exact exists_isMinOn_sampledFeasSet (sampledFeasSet_isCompact hP hX hgT) (hne T hT.1)
      (hJ.mono sampledFeasSet_subset)
  choose w hw_feas hw_min using h_ex
  obtain ⟨w_base, _⟩ := hne T₀ hT₀
  let w' : (ι → I) → W := fun T ↦ if hT : T ∈ B then w T hT else w_base
  have hw'_mem : ∀ᶠ T in ℱ, T ∈ B ∧ w' T ∈ sampledFeasSet P X g T ∧ J (w' T) ≤ y := by
    filter_upwards [Filter.mem_inf_of_right (mem_principal_self B)] with T hT
    have hw'_eq : w' T = w T hT := by simp [w', hT]
    refine ⟨hT, hw'_eq ▸ hw_feas T hT, ?_⟩
    rw [hw'_eq, ← sampledValue_eq_of_isMinOn (hw_feas T hT) (hw_min T hT)]
    exact hT.2
  obtain ⟨w₀, hw₀P, hw₀_clust⟩ := hP.exists_clusterPt
    (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (hw'_mem.mono fun _ h ↦ h.2.1.1)))
  let 𝒦 : Filter (ι → I) := ℱ ⊓ Filter.comap w' (𝓝 w₀)
  have h𝒦_ne : 𝒦.NeBot := by
    rw [← Filter.map_neBot_iff w']; dsimp only [𝒦]; rw [inf_comm, Filter.push_pull']
    exact hw₀_clust
  have h𝒦_T : Tendsto id 𝒦 (𝓝 T₀) :=
    tendsto_id.mono_left (inf_le_left.trans (inf_le_left.trans nhdsWithin_le_nhds))
  have h𝒦_w : Tendsto w' 𝒦 (𝓝 w₀) := tendsto_comap.mono_left inf_le_right
  have h𝒦_mem : ∀ᶠ T in 𝒦, T ∈ B ∧ w' T ∈ sampledFeasSet P X g T ∧ J (w' T) ≤ y :=
    hw'_mem.filter_mono inf_le_left
  have hw₀_feas : w₀ ∈ sampledFeasSet P X g T₀ := by
    refine ⟨hw₀P, fun i ↦ ?_⟩
    have h_pair : Tendsto (fun T ↦ (T i, w' T)) 𝒦 (𝓝[S ×ˢ P] (T₀ i, w₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuous_apply i).tendsto T₀ |>.comp h𝒦_T).prodMk_nhds h𝒦_w,
        h𝒦_mem.mono fun T hT ↦ ⟨hT.1.1 i (mem_univ i), hT.2.1.1⟩⟩
    exact hX.mem_of_tendsto ((hg (T₀ i, w₀) ⟨hT₀ i (mem_univ i), hw₀P⟩).tendsto.comp h_pair)
      (h𝒦_mem.mono fun T hT ↦ hT.2.1.2 i)
  have hJ_tend : Tendsto (fun T ↦ J (w' T)) 𝒦 (𝓝 (J w₀)) :=
    (hJ w₀ hw₀P).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h𝒦_w, h𝒦_mem.mono fun _ h ↦ h.2.1.1⟩)
  have hJ_le : J w₀ ≤ y := le_of_tendsto hJ_tend (h𝒦_mem.mono fun _ h ↦ h.2.2)
  have hgT₀ : ∀ i, ContinuousOn (g (T₀ i)) P := fun i ↦
    hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw ↦ ⟨hT₀ i (mem_univ i), hw⟩)
  have h_bdd := (sampledFeasSet_isCompact hP hX hgT₀).bddBelow_image (hJ.mono sampledFeasSet_subset)
  have h_val_le : sampledValue P X J g T₀ ≤ J w₀ := csInf_le h_bdd (mem_image_of_mem J hw₀_feas)
  linarith

end LowerSemicontinuous

/-! ### 3. Continuity Under an Interior Slater Point -/

section SlaterContinuity

/-- Continuity of `sampledValue` over sample tuples in `S` when `P` is compact convex, `X` is
closed convex, `g(t, ⋅)` is affine on `P`, and an interior Slater point exists. -/
theorem continuousOn_sampledValue_of_slater {I W E ι : Type*}
    [TopologicalSpace I] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {P : Set W} {X : Set E} {J : W → ℝ} {g : I → W → E} {S : Set I}
    (hP : IsCompact P) (hPconv : Convex ℝ P) (hX : IsClosed X) (hXconv : Convex ℝ X)
    (hJ : ContinuousOn J P) (hg : ContinuousOn (Function.uncurry g) (S ×ˢ P))
    (hg_aff : ∀ t ∈ S, ∀ u ∈ P, ∀ v ∈ P, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      g t (a • u + b • v) = a • g t u + b • g t v)
    (hslater : ∃ w₀ ∈ P, ∀ t ∈ S, g t w₀ ∈ interior X) :
    ContinuousOn (sampledValue P X J g) (Set.pi univ (fun _ : ι ↦ S)) := by
  let PiSet : Set (ι → I) := Set.pi univ (fun _ : ι ↦ S)
  rcases hslater with ⟨w₀, hw₀P, hw₀_int⟩
  have hne : ∀ T ∈ PiSet, (sampledFeasSet P X g T).Nonempty := fun T hT ↦
    ⟨w₀, hw₀P, fun i ↦ interior_subset (hw₀_int (T i) (hT i (mem_univ i)))⟩
  have h_lsc := lowerSemicontinuousOn_sampledValue hP hX hJ hg hne
  have h_usc : UpperSemicontinuousOn (sampledValue P X J g) PiSet := by
    intro T₀ hT₀ b hb
    have hgT₀ : ∀ i, ContinuousOn (g (T₀ i)) P := fun i ↦
      hg.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun w hw ↦ ⟨hT₀ i (mem_univ i), hw⟩)
    obtain ⟨w_star, hw_star_feas, hw_star_min⟩ :=
      exists_isMinOn_sampledFeasSet (sampledFeasSet_isCompact hP hX hgT₀) (hne T₀ hT₀)
        (hJ.mono sampledFeasSet_subset)
    have hJw_lt : J w_star < b := (sampledValue_eq_of_isMinOn hw_star_feas hw_star_min) ▸ hb
    have h_line_cont : ContinuousOn (fun θ : ℝ ↦ J ((1 - θ) • w_star + θ • w₀)) (Icc 0 1) :=
      hJ.comp ((continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const)).continuousOn
        fun θ hθ ↦ hPconv hw_star_feas.1 hw₀P (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
    have h_tend0 : Tendsto (fun θ : ℝ ↦ J ((1 - θ) • w_star + θ • w₀)) (𝓝[Icc 0 1] 0)
        (𝓝 (J w_star)) := by
      simpa using (h_line_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto
    have h_ev_lt : ∀ᶠ θ in 𝓝[Icc (0 : ℝ) 1] 0, J ((1 - θ) • w_star + θ • w₀) < b :=
      h_tend0.eventually (eventually_lt_nhds hJw_lt)
    have h_nhds : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]; exact nhdsGT_neBot 0
    have h_ev_Ioo : ∀ᶠ θ in 𝓝[Ioo (0 : ℝ) 1] 0,
        θ ∈ Ioo (0 : ℝ) 1 ∧ J ((1 - θ) • w_star + θ • w₀) < b :=
      Filter.Eventually.and (self_mem_nhdsWithin (s := Ioo (0 : ℝ) 1) (a := 0))
        (h_ev_lt.filter_mono (nhdsWithin_mono 0 Ioo_subset_Icc_self))
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hJθ⟩ := h_ev_Ioo.exists
    let w_bar : W := (1 - θ) • w_star + θ • w₀
    have hw_bar_P : w_bar ∈ P :=
      hPconv hw_star_feas.1 hw₀P (sub_nonneg.mpr hθ1.le) hθ0.le (sub_add_cancel 1 θ)
    have h_ev_feas : ∀ᶠ T in 𝓝[PiSet] T₀, ∀ i : ι, g (T i) w_bar ∈ X := by
      rw [eventually_all]; intro i
      have hTi_tend : Tendsto (fun T : ι → I ↦ T i) (𝓝[PiSet] T₀) (𝓝[S] (T₀ i)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(continuous_apply i).continuousWithinAt,
          eventually_nhdsWithin_of_forall fun T hT ↦ hT i (mem_univ i)⟩
      have h_g0_tend : Tendsto (fun T : ι → I ↦ g (T i) w₀) (𝓝[PiSet] T₀)
          (𝓝 (g (T₀ i) w₀)) :=
        (hg (T₀ i, w₀) ⟨hT₀ i (mem_univ i), hw₀P⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hTi_tend.mono_right nhdsWithin_le_nhds |>.prodMk_nhds tendsto_const_nhds,
            eventually_nhdsWithin_of_forall fun T hT ↦ ⟨hT i (mem_univ i), hw₀P⟩⟩)
      have h_gs_tend : Tendsto (fun T : ι → I ↦ g (T i) w_star) (𝓝[PiSet] T₀)
          (𝓝 (g (T₀ i) w_star)) :=
        (hg (T₀ i, w_star) ⟨hT₀ i (mem_univ i), hw_star_feas.1⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hTi_tend.mono_right nhdsWithin_le_nhds |>.prodMk_nhds
            tendsto_const_nhds, eventually_nhdsWithin_of_forall fun T hT ↦
              ⟨hT i (mem_univ i), hw_star_feas.1⟩⟩)
      let y_fn : (ι → I) → E := fun T ↦
        g (T i) w₀ + ((1 - θ) / θ) • (g (T i) w_star - g (T₀ i) w_star)
      have hy_tend : Tendsto y_fn (𝓝[PiSet] T₀) (𝓝 (g (T₀ i) w₀)) := by
        have h_diff : Tendsto (fun T ↦ g (T i) w_star - g (T₀ i) w_star) (𝓝[PiSet] T₀) (𝓝 0) := by
          simpa using h_gs_tend.sub (tendsto_const_nhds (x := g (T₀ i) w_star))
        simpa [y_fn] using h_g0_tend.add ((tendsto_const_nhds (x := (1 - θ) / θ)).smul h_diff)
      filter_upwards [hy_tend (isOpen_interior.mem_nhds (hw₀_int (T₀ i) (hT₀ i (mem_univ i)))),
        self_mem_nhdsWithin] with T hyT hTPi
      have h_aff := hg_aff (T i) (hTPi i (mem_univ i)) w_star hw_star_feas.1 w₀ hw₀P
        (1 - θ) θ (sub_nonneg.mpr hθ1.le) hθ0.le (sub_add_cancel 1 θ)
      have h_id : g (T i) w_bar = (1 - θ) • g (T₀ i) w_star + θ • y_fn T := by
        rw [h_aff]; simp only [y_fn, smul_add, smul_sub, smul_smul, mul_div_cancel₀ _ hθ0.ne']; abel
      rw [h_id]
      exact hXconv (hw_star_feas.2 i) (interior_subset hyT)
        (sub_nonneg.mpr hθ1.le) hθ0.le (sub_add_cancel 1 θ)
    filter_upwards [h_ev_feas, self_mem_nhdsWithin] with T hT_feas hTPi
    have hgT : ∀ i, ContinuousOn (g (T i)) P := fun i ↦
      hg.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun w hw ↦ ⟨hTPi i (mem_univ i), hw⟩)
    have h_bdd :=
      (sampledFeasSet_isCompact hP hX hgT).bddBelow_image (hJ.mono sampledFeasSet_subset)
    exact lt_of_le_of_lt (csInf_le h_bdd (mem_image_of_mem J ⟨hw_bar_P, hT_feas⟩)) hJθ
  exact fun T hT ↦ tendsto_order.mpr ⟨h_lsc T hT, h_usc T hT⟩

end SlaterContinuity

/-! ### 4. Helly Finite-Sample CSIP Reduction -/

section HellyReduction

private lemma exists_surjective_finset_of_card_le {I ι : Type*} [Fintype ι]
    {I₁ : Finset I} (hI₁ : I₁.Nonempty) (hcard : I₁.card ≤ Fintype.card ι) :
    ∃ T : ι → I, (∀ i, T i ∈ I₁) ∧ (∀ t ∈ I₁, ∃ i, T i = t) := by
  classical
  let e₁ := Fintype.equivFin I₁
  let e₂ := Fintype.equivFin ι
  let t₀ : I₁ := ⟨hI₁.choose, hI₁.choose_spec⟩
  let T : ι → I := fun i ↦
    if h : (e₂ i).val < Fintype.card I₁ then (e₁.symm ⟨(e₂ i).val, h⟩).val else t₀.val
  refine ⟨T, fun i ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [T]; split_ifs with h
    · exact (e₁.symm ⟨(e₂ i).val, h⟩).property
    · exact t₀.property
  · have hlt : (e₁ ⟨t, ht⟩).val < Fintype.card I₁ := (e₁ ⟨t, ht⟩).isLt
    have hlt_ι : (e₁ ⟨t, ht⟩).val < Fintype.card ι := lt_of_lt_of_le hlt (by simpa using hcard)
    let i := e₂.symm ⟨(e₁ ⟨t, ht⟩).val, hlt_ι⟩
    refine ⟨i, ?_⟩
    dsimp only [T, i]
    split_ifs with h
    · simp [e₁, e₂]
    · exfalso; apply h; simpa [e₂] using hlt

private lemma helly_finite_sample_of_iInter_empty {I W₁ E ι : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁] [Fintype ι]
    {X : Set E} {g₁ : I → W₁ → E} {S : Set I} {Q : Set W₁}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hdim : Module.finrank ℝ W₁ + 1 ≤ Fintype.card ι)
    (hg₁ : ∀ t ∈ S, IsClosed { w₁ : W₁ | g₁ t w₁ ∈ X } ∧ Convex ℝ { w₁ : W₁ | g₁ t w₁ ∈ X })
    (hempty : (⋂ t : S, Q ∩ { w₁ : W₁ | g₁ t.val w₁ ∈ X }) = ∅) :
    ∃ T ∈ Set.pi univ (fun _ : ι ↦ S), ∀ w₁ ∈ Q, ∃ i, g₁ (T i) w₁ ∉ X := by
  classical
  let F : S → Set W₁ := fun t ↦ Q ∩ { w₁ : W₁ | g₁ t.val w₁ ∈ X }
  have h_not_all : ¬ (∀ J₀ : Finset S, J₀.card ≤ Module.finrank ℝ W₁ + 1 →
      (⋂ t ∈ J₀, F t).Nonempty) := by
    intro h_all
    have h_ne := Convex.helly_theorem_compact' (fun t : S ↦ hQ_conv.inter (hg₁ t.val t.property).2)
      (fun t : S ↦ hQ_comp.inter_right (hg₁ t.val t.property).1) h_all
    rw [hempty] at h_ne; exact h_ne.ne_empty rfl
  push Not at h_not_all
  rcases h_not_all with ⟨J₀, hJ₀_card, hJ₀_empty⟩
  have hJ₀_ne : J₀.Nonempty := by
    by_contra h_emp; rw [Finset.not_nonempty_iff_eq_empty] at h_emp; subst h_emp; simp at hJ₀_empty
  obtain ⟨T, hT_mem, hT_surj⟩ := exists_surjective_finset_of_card_le (hJ₀_ne.image Subtype.val)
    (Finset.card_image_le.trans (hJ₀_card.trans hdim))
  refine ⟨T, fun i _ ↦ ?_, fun w₁ hw₁Q ↦ ?_⟩
  · obtain ⟨(t : S), _, hti⟩ := Finset.mem_image.mp (hT_mem i)
    exact hti ▸ t.property
  · by_contra h_all_in; push Not at h_all_in
    have hw₁_inter : w₁ ∈ ⋂ t ∈ J₀, F t := by
      rw [mem_iInter₂]; intro t htJ₀
      obtain ⟨i, hi⟩ := hT_surj t.val (Finset.mem_image_of_mem Subtype.val htJ₀)
      exact ⟨hw₁Q, hi ▸ h_all_in i⟩
    rw [hJ₀_empty] at hw₁_inter; exact hw₁_inter

/-- Helly infeasibility detection: when the full semi-infinite feasible set is empty for a
constraint factoring through a finite-dimensional linear map `L : W →L[ℝ] W₁`, some sample
tuple of size `finrank ℝ W₁ + 1 ≤ card ι` already yields an empty sampled feasible set. -/
theorem exists_empty_sampledFeasSet_of_empty_fullFeasSet {I W W₁ E ι : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁] [Fintype ι]
    {P : Set W} {X : Set E} {g₁ : I → W₁ → E} {S : Set I} (L : W →L[ℝ] W₁)
    (hP : IsCompact P) (hPconv : Convex ℝ P) (hS : S.Nonempty)
    (hdim : Module.finrank ℝ W₁ + 1 ≤ Fintype.card ι)
    (hg₁ : ∀ t ∈ S, IsClosed { w₁ : W₁ | g₁ t w₁ ∈ X } ∧ Convex ℝ { w₁ : W₁ | g₁ t w₁ ∈ X })
    (hempty : fullFeasSet P X (fun t w ↦ g₁ t (L w)) S = ∅) :
    ∃ T ∈ Set.pi univ (fun _ : ι ↦ S), sampledFeasSet P X (fun t w ↦ g₁ t (L w)) T = ∅ := by
  have h_inter : (⋂ t : S, (L '' P) ∩ { w₁ : W₁ | g₁ t.val w₁ ∈ X }) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro w₁ hw₁; rw [mem_iInter] at hw₁
    obtain ⟨t₀, ht₀⟩ := hS
    rcases (hw₁ ⟨t₀, ht₀⟩).1 with ⟨w, hwP, rfl⟩
    have hw_feas : w ∈ fullFeasSet P X (fun t w ↦ g₁ t (L w)) S :=
      ⟨hwP, fun t ht ↦ (hw₁ ⟨t, ht⟩).2⟩
    rw [hempty] at hw_feas; exact hw_feas
  obtain ⟨T, hT_Pi, h_miss⟩ := helly_finite_sample_of_iInter_empty (hP.image L.continuous)
    (hPconv.linear_image L.toLinearMap) hdim hg₁ h_inter
  refine ⟨T, hT_Pi, eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
  obtain ⟨i, hi⟩ := h_miss (L w) (mem_image_of_mem L hw.1)
  exact hi (hw.2 i)

/-- Helly strict-lower-bound witnessing: every real value `γ < fullValue` is already strictly
exceeded by `sampledValue` at some sample tuple of size `finrank ℝ W₁ + 1 ≤ card ι`. -/
theorem exists_lt_sampledValue_of_lt_fullValue {I W W₁ E ι : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁] [Fintype ι]
    {P : Set W} {X : Set E} {J : W → ℝ} {g₁ : I → W₁ → E} {S : Set I} (L : W →L[ℝ] W₁)
    (hP : IsCompact P)
    (hJcont : ContinuousOn J P) (hJconv : ConvexOn ℝ P J) (hS : S.Nonempty)
    (hdim : Module.finrank ℝ W₁ + 1 ≤ Fintype.card ι)
    (hg₁ : ∀ t ∈ S, IsClosed { w₁ : W₁ | g₁ t w₁ ∈ X } ∧ Convex ℝ { w₁ : W₁ | g₁ t w₁ ∈ X })
    (hne : (fullFeasSet P X (fun t w ↦ g₁ t (L w)) S).Nonempty)
    {γ : ℝ} (hγ : γ < fullValue P X J (fun t w ↦ g₁ t (L w)) S) :
    ∃ T ∈ Set.pi univ (fun _ : ι ↦ S), γ < sampledValue P X J (fun t w ↦ g₁ t (L w)) T := by
  let Kγ : Set W := { w ∈ P | J w ≤ γ }
  have hKγ_comp : IsCompact Kγ := by
    have hcompP : CompactSpace P := isCompact_iff_compactSpace.mp hP
    have hKsub_closed : IsClosed { w : P | J w ≤ γ } :=
      isClosed_le (continuousOn_iff_continuous_domRestrict.mp hJcont) continuous_const
    have h_eq : Subtype.val '' { w : P | J w ≤ γ } = Kγ := by
      ext w; simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, exists_prop,
        Kγ, mem_ofPred_eq]
    rw [← h_eq]; exact hKsub_closed.isCompact.image continuous_subtypeVal
  have h_bdd_full : BddBelow (J '' fullFeasSet P X (fun t w ↦ g₁ t (L w)) S) :=
    (hP.bddBelow_image hJcont).mono (image_mono fullFeasSet_subset)
  have h_inter : (⋂ t : S, (L '' Kγ) ∩ { w₁ : W₁ | g₁ t.val w₁ ∈ X }) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro w₁ hw₁; rw [mem_iInter] at hw₁
    obtain ⟨t₀, ht₀⟩ := hS
    rcases (hw₁ ⟨t₀, ht₀⟩).1 with ⟨w, hwKγ, rfl⟩
    have hw_feas : w ∈ fullFeasSet P X (fun t w ↦ g₁ t (L w)) S :=
      ⟨hwKγ.1, fun t ht ↦ (hw₁ ⟨t, ht⟩).2⟩
    have h_le : fullValue P X J (fun t w ↦ g₁ t (L w)) S ≤ J w :=
      csInf_le h_bdd_full (mem_image_of_mem J hw_feas)
    linarith [hwKγ.2]
  obtain ⟨T, hT_Pi, h_miss⟩ := helly_finite_sample_of_iInter_empty (hKγ_comp.image L.continuous)
    ((hJconv.convex_le γ).linear_image L.toLinearMap) hdim hg₁ h_inter
  refine ⟨T, hT_Pi, ?_⟩
  let Fs := sampledFeasSet P X (fun t w ↦ g₁ t (L w)) T
  have hFs_comp : IsCompact Fs := by
    have h_eq : Fs = P ∩ ⋂ i : ι, L ⁻¹' { w₁ : W₁ | g₁ (T i) w₁ ∈ X } := by ext w; simp [Fs]
    rw [h_eq]
    exact hP.inter_right (isClosed_iInter fun i ↦
      (hg₁ (T i) (hT_Pi i (mem_univ i))).1.preimage L.continuous)
  obtain ⟨w_star, hw_star_feas, hw_star_min⟩ := exists_isMinOn_sampledFeasSet hFs_comp
    (hne.mono (fullFeasSet_subset_sampledFeasSet hT_Pi)) (hJcont.mono sampledFeasSet_subset)
  rw [sampledValue_eq_of_isMinOn hw_star_feas hw_star_min]
  by_contra h_le; rw [not_lt] at h_le
  obtain ⟨i, hi⟩ := h_miss (L w_star) (mem_image_of_mem L ⟨hw_star_feas.1, h_le⟩)
  exact hi (hw_star_feas.2 i)

/-- Helly exact finite-sample reduction: when `sampledValue` is continuous on the compact sample
cube `S^ι`, it attains a maximizer whose value equals `fullValue`. -/
theorem exists_isMaxOn_sampledValue_eq_fullValue {I W W₁ E ι : Type*}
    [TopologicalSpace I] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁] [Fintype ι]
    {P : Set W} {X : Set E} {J : W → ℝ} {g₁ : I → W₁ → E} {S : Set I} (L : W →L[ℝ] W₁)
    (hP : IsCompact P)
    (hJcont : ContinuousOn J P) (hJconv : ConvexOn ℝ P J)
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty)
    (hdim : Module.finrank ℝ W₁ + 1 ≤ Fintype.card ι)
    (hg₁ : ∀ t ∈ S, IsClosed { w₁ : W₁ | g₁ t w₁ ∈ X } ∧ Convex ℝ { w₁ : W₁ | g₁ t w₁ ∈ X })
    (hne : (fullFeasSet P X (fun t w ↦ g₁ t (L w)) S).Nonempty)
    (hcont : ContinuousOn (sampledValue P X J (fun t w ↦ g₁ t (L w)))
      (Set.pi univ (fun _ : ι ↦ S))) :
    ∃ T_star ∈ Set.pi univ (fun _ : ι ↦ S),
      IsMaxOn (sampledValue P X J (fun t w ↦ g₁ t (L w))) (Set.pi univ (fun _ : ι ↦ S)) T_star ∧
      sampledValue P X J (fun t w ↦ g₁ t (L w)) T_star =
        fullValue P X J (fun t w ↦ g₁ t (L w)) S := by
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨T_star, hT_star_mem, hT_star_max⟩ :=
    (isCompact_univ_pi fun _ ↦ hS_comp).exists_isMaxOn ⟨fun _ ↦ s₀, fun _ _ ↦ hs₀⟩ hcont
  refine ⟨T_star, hT_star_mem, hT_star_max, le_antisymm ?_ ?_⟩
  · exact sampledValue_le_fullValue hT_star_mem hne
      ((hP.bddBelow_image hJcont).mono (image_mono sampledFeasSet_subset))
  · by_contra h_lt; rw [not_le] at h_lt
    obtain ⟨T, hT_mem, hT_gt⟩ := exists_lt_sampledValue_of_lt_fullValue L hP hJcont hJconv
      ⟨s₀, hs₀⟩ hdim hg₁ hne h_lt
    exact (hT_gt.trans_le (hT_star_max hT_mem)).false

end HellyReduction

/-! ### 5. Linear-Subspace Kernel Stabilization -/

section SubmoduleStabilization

private lemma exists_finset_iInf_submodule_le_aux {W₁ S : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [FiniteDimensional ℝ W₁] (K : S → Submodule ℝ W₁) :
    ∀ k : ℕ, ∀ I₀ : Finset S,
      Module.finrank ℝ ↥(⨅ t ∈ I₀, K t) = k → I₀.card + k ≤ Module.finrank ℝ W₁ →
      ∃ I_fin : Finset S, I_fin.card ≤ Module.finrank ℝ W₁ ∧
        ∀ t : S, (⨅ s ∈ I_fin, K s) ≤ K t := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro I₀ hrk hcard
    let M : Submodule ℝ W₁ := ⨅ t ∈ I₀, K t
    by_cases h_all : ∀ t : S, M ≤ K t
    · exact ⟨I₀, Nat.le_of_add_right_le hcard, h_all⟩
    · push Not at h_all; obtain ⟨t, ht⟩ := h_all
      have h_rk_lt : Module.finrank ℝ ↥(M ⊓ K t) < k := by
        rw [← hrk]
        exact Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge inf_le_left fun h ↦ ht (h.trans inf_le_right))
      let I₀' : Finset S := insert t I₀
      have hI₀'_eq : (⨅ s ∈ I₀', K s) = M ⊓ K t := by
        ext x
        simp only [Submodule.mem_iInf, Submodule.mem_inf, I₀', Finset.mem_insert, M]
        exact ⟨fun h ↦ ⟨fun s hs ↦ h s (.inr hs), h t (.inl rfl)⟩,
          fun ⟨hM, ht⟩ s hs ↦ hs.elim (fun heq ↦ heq ▸ ht) (hM s)⟩
      let k' := Module.finrank ℝ ↥(⨅ s ∈ I₀', K s)
      have hk'_lt : k' < k := by dsimp [k']; rwa [hI₀'_eq]
      have hcard' : I₀'.card + k' ≤ Module.finrank ℝ W₁ := by
        have h1 : I₀'.card ≤ I₀.card + 1 := Finset.card_insert_le t I₀; omega
      exact ih k' hk'_lt I₀' rfl hcard'

/-- Unconditional kernel stabilization for affine submodule constraints `g₁ t (L w) ∈ X`
factoring through a finite-dimensional space `W₁`: some sample tuple of cardinality
`finrank ℝ W₁ ≤ card ι` reproduces `fullFeasSet` without interior Slater hypotheses. -/
theorem exists_sampledFeasSet_eq_fullFeasSet_of_submodule {I W W₁ E ι : Type*}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W₁] [Module ℝ W₁] [FiniteDimensional ℝ W₁]
    [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {P : Set W} (X : Submodule ℝ E) (L : W →ₗ[ℝ] W₁) (g₁ : I → W₁ →ᵃ[ℝ] E) {S : Set I}
    (hne : (fullFeasSet P (X : Set E) (fun t w ↦ g₁ t (L w)) S).Nonempty)
    (hS : S.Nonempty) (hdim : Module.finrank ℝ W₁ ≤ Fintype.card ι) :
    ∃ T_star ∈ Set.pi univ (fun _ : ι ↦ S),
      sampledFeasSet P (X : Set E) (fun t w ↦ g₁ t (L w)) T_star =
        fullFeasSet P (X : Set E) (fun t w ↦ g₁ t (L w)) S := by
  classical
  obtain ⟨w₀, hw₀_feas⟩ := hne
  let K : S → Submodule ℝ W₁ := fun t ↦ X.comap (g₁ t.val).linear
  have h_empty_top : (⨅ t ∈ (∅ : Finset S), K t) = ⊤ := eq_top_iff.mpr fun _ _ ↦ by simp
  have h_top_rank : Module.finrank ℝ ↥(⨅ t ∈ (∅ : Finset S), K t) = Module.finrank ℝ W₁ := by
    rw [h_empty_top]; exact (Submodule.topEquiv : (⊤ : Submodule ℝ W₁) ≃ₗ[ℝ] W₁).finrank_eq
  obtain ⟨I₀, hI₀_card, hM_le⟩ :=
    exists_finset_iInf_submodule_le_aux K (Module.finrank ℝ W₁) ∅ h_top_rank (by simp)
  have h_mem_iff : ∀ w : W, ∀ t : S, g₁ t.val (L w) ∈ (X : Set E) ↔ L w - L w₀ ∈ K t := by
    intro w t
    have hg_eq : g₁ t.val (L w) = (g₁ t.val).linear (L w - L w₀) + g₁ t.val (L w₀) := by
      rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub, sub_add_cancel]
    rw [hg_eq]; simp only [K, SetLike.mem_coe, Submodule.mem_comap]
    exact X.add_mem_iff_left (hw₀_feas.2 t.val t.property)
  by_cases hI₀_emp : I₀ = ∅
  · obtain ⟨s₀, hs₀⟩ := hS
    refine ⟨fun _ ↦ s₀, fun _ _ ↦ hs₀, Subset.antisymm ?_
      (fullFeasSet_subset_sampledFeasSet (fun _ _ ↦ hs₀))⟩
    intro w hw
    have hM_top : (⨅ s ∈ I₀, K s) = ⊤ := eq_top_iff.mpr fun _ _ ↦ by simp [hI₀_emp]
    exact ⟨hw.1, fun t ht ↦ (h_mem_iff w ⟨t, ht⟩).mpr (hM_le ⟨t, ht⟩ (hM_top ▸ trivial))⟩
  · obtain ⟨T_star, hT_mem, hT_surj⟩ := exists_surjective_finset_of_card_le
      ((Finset.ne_empty_iff_nonempty.mp hI₀_emp).image Subtype.val)
      (Finset.card_image_le.trans (hI₀_card.trans hdim))
    have hT_Pi : T_star ∈ Set.pi univ (fun _ : ι ↦ S) := fun i _ ↦ by
      obtain ⟨(t : S), _, hti⟩ := Finset.mem_image.mp (hT_mem i)
      exact hti ▸ t.property
    refine ⟨T_star, hT_Pi, Subset.antisymm ?_ (fullFeasSet_subset_sampledFeasSet hT_Pi)⟩
    intro w hw; refine ⟨hw.1, fun t ht ↦ ?_⟩
    have hw_M : L w - L w₀ ∈ ⨅ s ∈ I₀, K s := by
      simp only [Submodule.mem_iInf]; intro s hsI₀
      obtain ⟨i, hi⟩ := hT_surj s.val (Finset.mem_image_of_mem Subtype.val hsI₀)
      exact (h_mem_iff w s).mp (hi ▸ hw.2 i)
    exact (h_mem_iff w ⟨t, ht⟩).mpr (hM_le ⟨t, ht⟩ hw_M)

/-- Exact finite-sample recovery for linear-subspace constraints: some sample tuple of cardinality
`finrank ℝ W₁ ≤ card ι` maximizes `sampledValue` and achieves equality with `fullValue`. -/
theorem exists_isMaxOn_sampledValue_eq_fullValue_of_submodule {I W W₁ E ι : Type*}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W₁] [Module ℝ W₁] [FiniteDimensional ℝ W₁]
    [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {P : Set W} (X : Submodule ℝ E) {J : W → ℝ} (L : W →ₗ[ℝ] W₁) (g₁ : I → W₁ →ᵃ[ℝ] E)
    {S : Set I} (hbdd : BddBelow (J '' P))
    (hne : (fullFeasSet P (X : Set E) (fun t w ↦ g₁ t (L w)) S).Nonempty)
    (hS : S.Nonempty) (hdim : Module.finrank ℝ W₁ ≤ Fintype.card ι) :
    ∃ T_star ∈ Set.pi univ (fun _ : ι ↦ S),
      IsMaxOn (sampledValue P (X : Set E) J (fun t w ↦ g₁ t (L w)))
        (Set.pi univ (fun _ : ι ↦ S)) T_star ∧
      sampledValue P (X : Set E) J (fun t w ↦ g₁ t (L w)) T_star =
        fullValue P (X : Set E) J (fun t w ↦ g₁ t (L w)) S := by
  obtain ⟨T_star, hT_mem, h_eq⟩ :=
    exists_sampledFeasSet_eq_fullFeasSet_of_submodule X L g₁ hne hS hdim
  have h_val_eq : sampledValue P (X : Set E) J (fun t w ↦ g₁ t (L w)) T_star =
      fullValue P (X : Set E) J (fun t w ↦ g₁ t (L w)) S := by
    simp only [sampledValue_def, fullValue_def, h_eq]
  refine ⟨T_star, hT_mem, fun T hT ↦ ?_, h_val_eq⟩
  rw [h_val_eq]
  exact sampledValue_le_fullValue hT hne (hbdd.mono (image_mono sampledFeasSet_subset))

end SubmoduleStabilization

/-! ### 6. Tikhonov Strict-Convexity Regularization -/

section Tikhonov

/-- Unique attainment of a continuous strictly convex function on a nonempty compact convex set. -/
theorem existsUnique_isMinOn_strictConvexOn {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set W} {η : W → ℝ}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (hη_cont : ContinuousOn η K) (hη_strict : StrictConvexOn ℝ K η) :
    ∃! w_star, w_star ∈ K ∧ IsMinOn η K w_star := by
  obtain ⟨w_star, hw_star_mem, hw_star_min⟩ := hK_comp.exists_isMinOn hK_ne hη_cont
  refine ⟨w_star, ⟨hw_star_mem, hw_star_min⟩, fun w ⟨hw_mem, hw_min⟩ ↦ ?_⟩
  by_contra h_ne
  have h_mid := hK_conv hw_mem hw_star_mem (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h_strict := hη_strict.2 hw_mem hw_star_mem h_ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h_eq : η w = η w_star := le_antisymm (hw_min hw_star_mem) (hw_star_min hw_mem)
  have h_le : η w_star ≤ η ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w_star) := hw_star_min h_mid
  simp only [smul_eq_mul] at h_strict; linarith

/-- Convergence of Tikhonov-regularized minimizers `w ε` of `J + ε • η` on `F` as `ε → 0⁺` to
the unique `η`-minimal optimal solution `w_star` of `J` on `F`. -/
theorem tikhonov_tendsto_of_strictConvexOn {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Set W} {J η : W → ℝ} {w_star : W} {w : ℝ → W}
    (hF_comp : IsCompact F) (hF_conv : Convex ℝ F)
    (hJ_cont : ContinuousOn J F) (hJ_conv : ConvexOn ℝ F J)
    (hη_cont : ContinuousOn η F) (hη_strict : StrictConvexOn ℝ F η)
    (hw_star_mem : w_star ∈ { u ∈ F | IsMinOn J F u })
    (hw_star_min : IsMinOn η { u ∈ F | IsMinOn J F u } w_star)
    (hw : ∀ ε > 0, w ε ∈ F ∧ IsMinOn (fun x ↦ J x + ε * η x) F (w ε)) :
    Tendsto w (𝓝[>] 0) (𝓝 w_star) := by
  let F_opt : Set W := { u ∈ F | IsMinOn J F u }
  have hF_opt_conv : Convex ℝ F_opt := by
    intro u hu v hv a b ha hb hab
    refine ⟨hF_conv hu.1 hv.1 ha hb hab, fun z hz ↦ ?_⟩
    have h_conv := hJ_conv.2 hu.1 hv.1 ha hb hab
    have hJu : J u ≤ J z := hu.2 hz
    have hJv : J v ≤ J z := hv.2 hz
    simp only [smul_eq_mul] at h_conv
    calc J (a • u + b • v) ≤ a * J u + b * J v := h_conv
      _ ≤ a * J z + b * J z :=
        add_le_add (mul_le_mul_of_nonneg_left hJu ha) (mul_le_mul_of_nonneg_left hJv hb)
      _ = J z := by rw [← add_mul, hab, one_mul]
  have hF_opt_comp : IsCompact F_opt := by
    have hcompF : CompactSpace F := isCompact_iff_compactSpace.mp hF_comp
    have hFsub_closed : IsClosed { u : F | J u ≤ J w_star } :=
      isClosed_le (continuousOn_iff_continuous_domRestrict.mp hJ_cont) continuous_const
    have h_eq : Subtype.val '' { u : F | J u ≤ J w_star } = F_opt := by
      ext u; simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
        exists_prop, F_opt]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun z hz ↦ h2.trans (hw_star_mem.2 hz)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hw_star_mem.1⟩⟩
    rw [← h_eq]; exact hFsub_closed.isCompact.image continuous_subtypeVal
  have h_uniq : ∀ u ∈ F_opt, IsMinOn η F_opt u → u = w_star := fun u hu hu_min ↦ by
    obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_strictConvexOn hF_opt_comp hF_opt_conv
      ⟨w_star, hw_star_mem⟩ (hη_cont.mono fun _ h ↦ h.1)
      (hη_strict.subset (fun _ h ↦ h.1) hF_opt_conv)
    exact (huniq u ⟨hu, hu_min⟩).trans (huniq w_star ⟨hw_star_mem, hw_star_min⟩).symm
  rw [tendsto_nhds]; intro U hU_open hw_star_U; by_contra h_not
  let ℱ : Filter ℝ := 𝓝[>] (0 : ℝ) ⊓ 𝓟 { ε : ℝ | 0 < ε ∧ w ε ∉ U }
  have hℱ_ne : ℱ.NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
    by_contra h_emp; apply h_not
    filter_upwards [hs, self_mem_nhdsWithin] with ε hεs hεpos
    by_contra hεU; exact h_emp ⟨ε, hεs, hεpos, hεU⟩
  have h_FU : ∀ᶠ ε in ℱ, w ε ∈ F \ U := by
    filter_upwards [Filter.mem_inf_of_right (mem_principal_self _)] with ε hε
    exact ⟨(hw ε hε.1).1, hε.2⟩
  obtain ⟨w_lim, hw_lim_FU, hw_lim_clust⟩ := (hF_comp.diff hU_open).exists_clusterPt
    (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr h_FU))
  let 𝒦 : Filter ℝ := ℱ ⊓ Filter.comap w (𝓝 w_lim)
  have h𝒦_ne : 𝒦.NeBot := by
    rw [← Filter.map_neBot_iff w]; dsimp only [𝒦]; rw [inf_comm, Filter.push_pull']
    exact hw_lim_clust
  have h𝒦_eps : Tendsto id 𝒦 (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left (inf_le_left.trans (inf_le_left.trans nhdsWithin_le_nhds))
  have h𝒦_w : Tendsto w 𝒦 (𝓝 w_lim) := tendsto_comap.mono_left inf_le_right
  have hℱ_mem : { ε : ℝ | 0 < ε ∧ w ε ∉ U } ∈ ℱ := Filter.mem_inf_of_right (mem_principal_self _)
  have h𝒦_pos : ∀ᶠ ε in 𝒦, 0 < ε :=
    Filter.Eventually.mono (Filter.mem_inf_of_left hℱ_mem) fun _ h ↦ h.1
  have h𝒦_wF : ∀ᶠ ε in 𝒦, w ε ∈ F := h𝒦_pos.mono fun ε hε ↦ (hw ε hε).1
  have hJ_tend : Tendsto (fun ε ↦ J (w ε)) 𝒦 (𝓝 (J w_lim)) :=
    (hJ_cont w_lim hw_lim_FU.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h𝒦_w, h𝒦_wF⟩)
  have hη_tend : Tendsto (fun ε ↦ η (w ε)) 𝒦 (𝓝 (η w_lim)) :=
    (hη_cont w_lim hw_lim_FU.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h𝒦_w, h𝒦_wF⟩)
  have h_le_star : ∀ᶠ ε in 𝒦, J (w ε) + ε * η (w ε) ≤ J w_star + ε * η w_star :=
    h𝒦_pos.mono fun ε hε ↦ (hw ε hε).2 hw_star_mem.1
  have hJ_lim_le : J w_lim ≤ J w_star := by
    have h_lhs := hJ_tend.add (h𝒦_eps.mul hη_tend)
    have h_rhs := (tendsto_const_nhds (x := J w_star)).add
      (h𝒦_eps.mul (tendsto_const_nhds (x := η w_star)))
    simpa using le_of_tendsto_of_tendsto h_lhs h_rhs h_le_star
  have hη_ev_le : ∀ᶠ ε in 𝒦, η (w ε) ≤ η w_star := by
    filter_upwards [h𝒦_pos, h_le_star] with ε hε hle
    have hJw : J w_star ≤ J (w ε) := hw_star_mem.2 (hw ε hε).1
    have hmul : ε * η (w ε) ≤ ε * η w_star := by linarith
    exact le_of_mul_le_mul_left hmul hε
  exact hw_lim_FU.2 ((h_uniq w_lim ⟨hw_lim_FU.1, fun z hz ↦ hJ_lim_le.trans (hw_star_mem.2 hz)⟩
    (fun z hz ↦ (le_of_tendsto hη_tend hη_ev_le).trans (hw_star_min hz))) ▸ hw_star_U)

/-- Tikhonov convergence for exact-value relaxed supersets `F ⊆ F_eps ε`: when strict convexity
holds on `P`, minimizers `w ε` over `F_eps ε` automatically lie in `F` and converge to `w_star`. -/
theorem tikhonov_tendsto_of_relaxed_superset {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F P : Set W} {J η : W → ℝ} {w_star : W} {F_eps : ℝ → Set W} {w : ℝ → W}
    (hF_comp : IsCompact F) (hF_conv : Convex ℝ F) (hF_ne : F.Nonempty)
    (hFP : F ⊆ P)
    (hJ_cont : ContinuousOn J F) (hJ_conv : ConvexOn ℝ P J)
    (hη_cont : ContinuousOn η P) (hη_strict : StrictConvexOn ℝ P η)
    (hw_star_mem : w_star ∈ { u ∈ F | IsMinOn J F u })
    (hw_star_min : IsMinOn η { u ∈ F | IsMinOn J F u } w_star)
    (h_relax : ∀ ε > 0, F ⊆ F_eps ε ∧ F_eps ε ⊆ P ∧ IsCompact (F_eps ε) ∧ Convex ℝ (F_eps ε) ∧
      sInf ((fun x ↦ J x + ε * η x) '' F_eps ε) = sInf ((fun x ↦ J x + ε * η x) '' F) ∧
      w ε ∈ F_eps ε ∧ IsMinOn (fun x ↦ J x + ε * η x) (F_eps ε) (w ε)) :
    (∀ ε > 0, w ε ∈ F) ∧ Tendsto w (𝓝[>] 0) (𝓝 w_star) := by
  have hw_in_F : ∀ ε > 0, w ε ∈ F := fun ε hε ↦ by
    rcases h_relax ε hε with ⟨hF_sub, hFeps_sub, _, hFeps_conv, hsInf_eq, hw_mem, hw_min⟩
    obtain ⟨u, huF, hu_min⟩ := hF_comp.exists_isMinOn hF_ne
      (hJ_cont.add (continuousOn_const.mul (hη_cont.mono hFP)))
    have hsInf_F : sInf ((fun x ↦ J x + ε * η x) '' F) = J u + ε * η u :=
      IsLeast.csInf_eq ⟨mem_image_of_mem _ huF, fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hu_min hz⟩
    have hsInf_Feps : sInf ((fun x ↦ J x + ε * η x) '' F_eps ε) = J (w ε) + ε * η (w ε) :=
      IsLeast.csInf_eq ⟨mem_image_of_mem _ hw_mem, fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hw_min hz⟩
    have h_val_eq : J (w ε) + ε * η (w ε) = J u + ε * η u := by rw [← hsInf_Feps, hsInf_eq, hsInf_F]
    have h_strict_eps : StrictConvexOn ℝ (F_eps ε) (fun x ↦ J x + ε * η x) := by
      refine ⟨hFeps_conv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
      have hJxy := (hJ_conv.subset hFeps_sub hFeps_conv).2 hx hy ha.le hb.le hab
      have hηxy := (hη_strict.subset hFeps_sub hFeps_conv).2 hx hy hxy ha hb hab
      simp only [smul_eq_mul] at hJxy hηxy ⊢; nlinarith
    by_cases h_wu : w ε = u
    · exact h_wu ▸ huF
    · exfalso
      have h_mid := hFeps_conv hw_mem (hF_sub huF) (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
      have h_strict := h_strict_eps.2 hw_mem (hF_sub huF) h_wu (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have h_le : J (w ε) + ε * η (w ε) ≤
          J ((1 / 2 : ℝ) • w ε + (1 / 2 : ℝ) • u) + ε * η ((1 / 2 : ℝ) • w ε + (1 / 2 : ℝ) • u) :=
        hw_min h_mid
      simp only [smul_eq_mul] at h_strict; linarith
  refine ⟨hw_in_F, tikhonov_tendsto_of_strictConvexOn hF_comp hF_conv hJ_cont
    (hJ_conv.subset hFP hF_conv) (hη_cont.mono hFP) (hη_strict.subset hFP hF_conv)
    hw_star_mem hw_star_min fun ε hε ↦ ?_⟩
  rcases h_relax ε hε with ⟨hF_sub, _, _, _, _, _, hw_min⟩
  exact ⟨hw_in_F ε hε, fun z hz ↦ hw_min (hF_sub hz)⟩

end Tikhonov

/-! ### 7. Concrete Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def e2Vec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

@[simp] private lemma e2Vec_ofLp_zero (x y : ℝ) : (e2Vec x y).ofLp 0 = x := rfl

@[simp] private lemma e2Vec_ofLp_one (x y : ℝ) : (e2Vec x y).ofLp 1 = y := rfl

@[simp] private lemma e2Vec_apply_zero (x y : ℝ) : e2Vec x y 0 = x := rfl

@[simp] private lemma e2Vec_apply_one (x y : ℝ) : e2Vec x y 1 = y := rfl

private lemma isCompact_e2Box {b : ℝ} (hb : 0 ≤ b) :
    IsCompact { w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc 0 b ∧ w 1 ∈ Icc 0 b } := by
  have h_closed : IsClosed { w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc 0 b ∧ w 1 ∈ Icc 0 b } :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * b + 1)).of_isClosed_subset
    h_closed fun w hw ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg w) (by linarith),
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]

private lemma convex_e2Box (b : ℝ) :
    Convex ℝ { w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc 0 b ∧ w 1 ∈ Icc 0 b } := by
  intro u hu v hv a b' ha hb' hab'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2, hv.1.1, hv.1.2, hv.2.1, hv.2.2]

/-- Positive witness ambient compact convex box `[0, 2] × [0, 2]` in `EuclideanSpace ℝ (Fin 2)`. -/
def cvxSampPosP : Set (EuclideanSpace ℝ (Fin 2)) := { w | w 0 ∈ Icc 0 2 ∧ w 1 ∈ Icc 0 2 }

/-- Positive witness closed convex target cone `Iic 0` in `ℝ`. -/
def cvxSampPosX : Set ℝ := Iic 0

/-- Positive witness compact constraint parameter interval `[0, 1]`. -/
def cvxSampPosS : Set ℝ := Icc 0 1

/-- Positive witness constraint map `1 - (t * w 0 + (1 - t) * w 1)`. -/
def cvxSampPosG (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 - (t * w 0 + (1 - t) * w 1)

/-- Positive witness linear objective `w 0`. -/
def cvxSampPosJ (w : EuclideanSpace ℝ (Fin 2)) : ℝ := w 0

/-- Positive witness strictly convex Tikhonov regularizer `(w 0)^2 + (w 1)^2`. -/
def cvxSampPosEta (w : EuclideanSpace ℝ (Fin 2)) : ℝ := (w 0) ^ 2 + (w 1) ^ 2

private lemma cvxSampPosG_aff (t : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (hab : a + b = 1) :
    cvxSampPosG t (a • u + b • v) = a * cvxSampPosG t u + b * cvxSampPosG t v := by
  simp only [cvxSampPosG, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← sub_eq_zero]; ring_nf; linear_combination -hab

private lemma cvxSampPosG_continuousOn :
    ContinuousOn (Function.uncurry cvxSampPosG) (cvxSampPosS ×ˢ cvxSampPosP) := by
  have hc0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
  have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
  exact (continuous_const.sub ((continuous_fst.mul hc0).add
    ((continuous_const.sub continuous_fst).mul hc1))).continuousOn

/-- Positive witness: Slater continuity of `sampledValue` on `[0, 1]^3`. -/
theorem cvxSamp_pos_continuousOn_sampledValue :
    ContinuousOn (sampledValue cvxSampPosP cvxSampPosX cvxSampPosJ cvxSampPosG)
      (Set.pi univ (fun _ : Fin 3 ↦ cvxSampPosS)) := by
  refine continuousOn_sampledValue_of_slater (isCompact_e2Box (by norm_num)) (convex_e2Box 2)
    isClosed_Iic (convex_Iic 0) (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn
    cvxSampPosG_continuousOn ?_ ?_
  · intro t _ u _ v _ a b _ _ hab; simpa [smul_eq_mul] using cvxSampPosG_aff t u v a b hab
  · refine ⟨e2Vec 2 2, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, fun t _ ↦ ?_⟩
    rw [cvxSampPosX, interior_Iic, mem_Iio]
    change 1 - (t * (e2Vec 2 2).ofLp 0 + (1 - t) * (e2Vec 2 2).ofLp 1) < 0
    simp only [e2Vec_ofLp_zero, e2Vec_ofLp_one]; linarith

/-- Positive witness: Helly finite-sample value recovery on `[0, 1]^3`. -/
theorem cvxSamp_pos_helly_recovery :
    ∃ T_star ∈ Set.pi univ (fun _ : Fin 3 ↦ cvxSampPosS),
      IsMaxOn (sampledValue cvxSampPosP cvxSampPosX cvxSampPosJ cvxSampPosG)
        (Set.pi univ (fun _ : Fin 3 ↦ cvxSampPosS)) T_star ∧
      sampledValue cvxSampPosP cvxSampPosX cvxSampPosJ cvxSampPosG T_star =
        fullValue cvxSampPosP cvxSampPosX cvxSampPosJ cvxSampPosG cvxSampPosS := by
  refine exists_isMaxOn_sampledValue_eq_fullValue (ContinuousLinearMap.id ℝ _)
    (isCompact_e2Box (by norm_num))
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn
    ⟨convex_e2Box 2, fun u _ v _ a b _ _ _ ↦ by dsimp only [cvxSampPosJ]; simp⟩
    isCompact_Icc ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (by norm_num) ?_ ?_
    cvxSamp_pos_continuousOn_sampledValue
  · intro t _
    refine ⟨isClosed_Iic.preimage ?_, fun u hu v hv a b ha hb hab ↦ ?_⟩
    · have hc0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
      have hc1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
      exact continuous_const.sub ((continuous_const.mul hc0).add (continuous_const.mul hc1))
    · simp only [mem_ofPred_eq, cvxSampPosX, mem_Iic] at hu hv ⊢
      rw [cvxSampPosG_aff t u v a b hab]; nlinarith
  · refine ⟨e2Vec 2 2, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, fun t _ ↦ ?_⟩
    rw [cvxSampPosX, mem_Iic]
    change 1 - (t * (e2Vec 2 2).ofLp 0 + (1 - t) * (e2Vec 2 2).ofLp 1) ≤ 0
    simp only [e2Vec_ofLp_zero, e2Vec_ofLp_one]; linarith

/-- Positive witness: Tikhonov convergence to `(1, 1)` as `ε → 0⁺`. -/
theorem cvxSamp_pos_tikhonov_tendsto :
    ∃ w_star ∈ { u ∈ fullFeasSet cvxSampPosP cvxSampPosX cvxSampPosG cvxSampPosS |
        IsMinOn cvxSampPosJ (fullFeasSet cvxSampPosP cvxSampPosX cvxSampPosG cvxSampPosS) u },
      ∀ w : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ ε > 0, w ε ∈ fullFeasSet cvxSampPosP cvxSampPosX cvxSampPosG cvxSampPosS ∧
          IsMinOn (fun x ↦ cvxSampPosJ x + ε * cvxSampPosEta x)
            (fullFeasSet cvxSampPosP cvxSampPosX cvxSampPosG cvxSampPosS) (w ε)) →
        Tendsto w (𝓝[>] 0) (𝓝 w_star) := by
  let F := fullFeasSet cvxSampPosP cvxSampPosX cvxSampPosG cvxSampPosS
  have hF_comp : IsCompact F := fullFeasSet_isCompact (isCompact_e2Box (by norm_num)) isClosed_Iic
    fun t ht ↦ cvxSampPosG_continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw ↦ ⟨ht, hw⟩)
  have hF_conv : Convex ℝ F := fullFeasSet_convex (convex_e2Box 2) (convex_Iic 0)
    fun t _ u _ v _ a b _ _ hab ↦ by simpa [smul_eq_mul] using cvxSampPosG_aff t u v a b hab
  have hη_strict : StrictConvexOn ℝ F cvxSampPosEta := by
    refine ⟨hF_conv, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
    have h_diff_ne : u 0 - v 0 ≠ 0 ∨ u 1 - v 1 ≠ 0 := by
      by_contra h_all; push Not at h_all; apply huv; ext i; fin_cases i
      · exact sub_eq_zero.mp h_all.1
      · exact sub_eq_zero.mp h_all.2
    have h_sq_pos : 0 < a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
      rcases h_diff_ne with h0 | h1
      · have := sq_pos_of_ne_zero h0; have := sq_nonneg (u 1 - v 1); positivity
      · have := sq_pos_of_ne_zero h1; have := sq_nonneg (u 0 - v 0); positivity
    simp only [cvxSampPosEta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; nlinarith
  let w_star : EuclideanSpace ℝ (Fin 2) := e2Vec 1 1
  have hw_star_P : w_star ∈ cvxSampPosP := by
    simp only [w_star, cvxSampPosP, mem_ofPred_eq, mem_Icc, e2Vec_apply_zero, e2Vec_apply_one]
    norm_num
  have hw_star_mem : w_star ∈ { u ∈ F | IsMinOn cvxSampPosJ F u } := by
    refine ⟨⟨hw_star_P, fun t _ ↦ ?_⟩, fun u hu ↦ ?_⟩
    · rw [cvxSampPosX, mem_Iic]; change 1 - (t * 1 + (1 - t) * 1) ≤ 0; linarith
    · have h1 : cvxSampPosG 1 u ≤ 0 := hu.2 1 ⟨zero_le_one, le_rfl⟩
      simp only [cvxSampPosG, one_mul, sub_self, zero_mul, add_zero, sub_nonpos] at h1
      change (1 : ℝ) ≤ u 0; exact h1
  have hw_star_min : IsMinOn cvxSampPosEta { u ∈ F | IsMinOn cvxSampPosJ F u } w_star := by
    intro u hu
    have h1 : cvxSampPosG 1 u ≤ 0 := hu.1.2 1 ⟨zero_le_one, le_rfl⟩
    have h0 : cvxSampPosG 0 u ≤ 0 := hu.1.2 0 ⟨le_rfl, zero_le_one⟩
    simp only [cvxSampPosG, one_mul, zero_mul, sub_zero, zero_add, sub_nonpos] at h0 h1
    change (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2; nlinarith
  refine ⟨w_star, hw_star_mem, fun w hw ↦ ?_⟩
  exact tikhonov_tendsto_of_strictConvexOn hF_comp hF_conv
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn
    ⟨hF_conv, fun u _ v _ a b _ _ _ ↦ by dsimp only [cvxSampPosJ]; simp⟩
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2)).continuousOn
    hη_strict hw_star_mem hw_star_min hw

/-- Negative witness ambient set `[0, 1] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def cvxSampNegP : Set (EuclideanSpace ℝ (Fin 2)) := { w | w 0 ∈ Icc 0 1 ∧ w 1 ∈ Icc 0 1 }

/-- Negative witness proper linear subspace `span {e₀}` with empty topological interior. -/
noncomputable def cvxSampNegX : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}

/-- Negative witness compact parameter interval `[0, 1]`. -/
def cvxSampNegS : Set ℝ := Icc 0 1

/-- Negative witness bilinear constraint `(w 0) e₀ + (t * w 1) e₁`. -/
noncomputable def cvxSampNegG (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (w 0) • EuclideanSpace.single 0 (1 : ℝ) + (t * w 1) • EuclideanSpace.single 1 (1 : ℝ)

/-- Negative witness objective `-w 1`. -/
def cvxSampNegJ (w : EuclideanSpace ℝ (Fin 2)) : ℝ := - w 1

private lemma cvxSampNeg_mem_X_iff (v : EuclideanSpace ℝ (Fin 2)) : v ∈ cvxSampNegX ↔ v 1 = 0 := by
  rw [cvxSampNegX, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp [EuclideanSpace.single]
  · intro hv1; refine ⟨v 0, ?_⟩; ext i; fin_cases i
    · simp [EuclideanSpace.single]
    · simpa [EuclideanSpace.single] using hv1.symm

/-- Negative witness: `cvxSampNegX` has empty interior in `EuclideanSpace ℝ (Fin 2)`. -/
theorem cvxSamp_neg_interior_empty :
    interior (cvxSampNegX : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  by_contra h_ne
  obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp h_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hv
  let u : EuclideanSpace ℝ (Fin 2) := v + (r / 2) • EuclideanSpace.single 1 (1 : ℝ)
  have hu_ball : u ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le]
    have hnorm : ‖u - v‖ ^ 2 = (r / 2) ^ 2 := by
      rw [show u - v = (r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by simp [u],
        EuclideanSpace.norm_sq_eq]
      simp [EuclideanSpace.single]
    rw [hnorm]; nlinarith
  have hu_X := (cvxSampNeg_mem_X_iff u).mp (interior_subset (hball hu_ball))
  have hv_X := (cvxSampNeg_mem_X_iff v).mp (interior_subset hv)
  have hu1 : u 1 = v 1 + r / 2 := by simp [u, EuclideanSpace.single]
  linarith

/-- Negative witness: relative feasibility holds at `(1/2, 0)` across `[0, 1]`. -/
theorem cvxSamp_neg_relative_slater :
    ∃ w₀ ∈ cvxSampNegP, ∀ t ∈ cvxSampNegS, cvxSampNegG t w₀ ∈ (cvxSampNegX : Set _) := by
  refine ⟨e2Vec (1 / 2) 0, ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩, fun t _ ↦ ?_⟩
  rw [SetLike.mem_coe, cvxSampNeg_mem_X_iff]
  simp only [cvxSampNegG, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
  change (e2Vec (1 / 2) 0).ofLp 0 * _ + t * (e2Vec (1 / 2) 0).ofLp 1 * _ = 0; simp

/-- Negative witness: `sampledValue` remains lower semicontinuous on `[0, 1]^2`. -/
theorem cvxSamp_neg_lowerSemicontinuousOn_sampledValue :
    LowerSemicontinuousOn
      (sampledValue cvxSampNegP (cvxSampNegX : Set _) cvxSampNegJ cvxSampNegG)
      (Set.pi univ (fun _ : Fin 2 ↦ cvxSampNegS)) := by
  have hc0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
  have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
  have hg_cont : ContinuousOn (Function.uncurry cvxSampNegG) (cvxSampNegS ×ˢ cvxSampNegP) :=
    ((hc0.smul continuous_const).add ((continuous_fst.mul hc1).smul continuous_const)).continuousOn
  obtain ⟨w₀, hw₀P, hw₀_feas⟩ := cvxSamp_neg_relative_slater
  exact lowerSemicontinuousOn_sampledValue (isCompact_e2Box zero_le_one)
    (Submodule.isClosed_of_finiteDimensional cvxSampNegX)
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).neg.continuousOn hg_cont
    fun T hT ↦ ⟨w₀, hw₀P, fun i ↦ hw₀_feas (T i) (hT i (mem_univ i))⟩

/-- Negative witness: without nonempty interior of `X`, `sampledValue` fails to be continuous on
`[0, 1]^2`, jumping from `-1` at `T₀ = (0, 0)` to `0` at `(ε, ε)` (`ε > 0`). -/
theorem cvxSamp_neg_not_continuousOn_sampledValue :
    ¬ ContinuousOn (sampledValue cvxSampNegP (cvxSampNegX : Set _) cvxSampNegJ cvxSampNegG)
      (Set.pi univ (fun _ : Fin 2 ↦ cvxSampNegS)) := by
  let T₀ : Fin 2 → ℝ := fun _ ↦ 0
  have hT₀_mem : T₀ ∈ Set.pi univ (fun _ : Fin 2 ↦ cvxSampNegS) := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have h_val_T₀ :
      sampledValue cvxSampNegP (cvxSampNegX : Set _) cvxSampNegJ cvxSampNegG T₀ = -1 := by
    have hw_feas : e2Vec 0 1 ∈ sampledFeasSet cvxSampNegP (cvxSampNegX : Set _) cvxSampNegG T₀ := by
      refine ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩, fun i ↦ ?_⟩
      rw [SetLike.mem_coe, cvxSampNeg_mem_X_iff]; simp [cvxSampNegG, T₀, EuclideanSpace.single]
    have hw_min : IsMinOn cvxSampNegJ
        (sampledFeasSet cvxSampNegP (cvxSampNegX : Set _) cvxSampNegG T₀) (e2Vec 0 1) := by
      intro w hw; change -(1 : ℝ) ≤ -w 1; linarith [hw.1.2.2]
    simpa [cvxSampNegJ] using sampledValue_eq_of_isMinOn hw_feas hw_min
  intro h_cont
  have h_tend : Tendsto (fun ε : ℝ ↦ sampledValue cvxSampNegP (cvxSampNegX : Set _)
      cvxSampNegJ cvxSampNegG (fun _ : Fin 2 ↦ ε)) (𝓝[Ioc 0 1] 0) (𝓝 (-1)) := by
    rw [← h_val_T₀]
    refine (h_cont T₀ hT₀_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · rw [tendsto_pi_nhds]; exact fun _ ↦ tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    · exact eventually_nhdsWithin_of_forall fun ε hε _ _ ↦ ⟨hε.1.le, hε.2⟩
  have h_const : ∀ ε ∈ Ioc (0 : ℝ) 1,
      sampledValue cvxSampNegP (cvxSampNegX : Set _) cvxSampNegJ cvxSampNegG (fun _ : Fin 2 ↦ ε) =
        0 := by
    intro ε hε
    have hw_feas : e2Vec 0 0 ∈ sampledFeasSet cvxSampNegP (cvxSampNegX : Set _) cvxSampNegG
        (fun _ : Fin 2 ↦ ε) := by
      refine ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, fun _ ↦ ?_⟩
      rw [SetLike.mem_coe, cvxSampNeg_mem_X_iff]
      simp only [cvxSampNegG, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
      change (e2Vec 0 0).ofLp 0 * _ + ε * (e2Vec 0 0).ofLp 1 * _ = 0; simp
    have hw_min : IsMinOn cvxSampNegJ
        (sampledFeasSet cvxSampNegP (cvxSampNegX : Set _) cvxSampNegG (fun _ : Fin 2 ↦ ε))
        (e2Vec 0 0) := by
      intro w hw
      have h_mem := (cvxSampNeg_mem_X_iff _).mp (hw.2 0)
      have hεw1 : ε * w 1 = 0 := by simpa [cvxSampNegG, EuclideanSpace.single] using h_mem
      have hw1 : w 1 = 0 := (mul_eq_zero.mp hεw1).resolve_left hε.1.ne'
      change -(0 : ℝ) ≤ -w 1; simp [hw1]
    simpa [cvxSampNegJ] using sampledValue_eq_of_isMinOn hw_feas hw_min
  have h_tend0 : Tendsto (fun ε : ℝ ↦ sampledValue cvxSampNegP (cvxSampNegX : Set _)
      cvxSampNegJ cvxSampNegG (fun _ : Fin 2 ↦ ε)) (𝓝[Ioc 0 1] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (h_const ε hε).symm)
  have h_nhds_ne : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]; exact nhdsGT_neBot 0
  have h_eq := tendsto_nhds_unique h_tend h_tend0
  norm_num at h_eq

end Witnesses

end VariationalAnalysis
