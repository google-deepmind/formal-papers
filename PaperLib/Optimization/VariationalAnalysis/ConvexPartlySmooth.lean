module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Convex Partial Smoothness and Linear-Embedding Transport

This module formalizes convex partial smoothness in the sense of A. S. Lewis (2002),
"Active sets, nonsmoothness, and sensitivity", *SIAM J. Optim.* 13(3), 702–725, Definition 2.7,
together with Painlevé–Kuratowski set-valued continuity relative to a subset and the invariance
of indicator partial smoothness under injective linear embeddings between finite-dimensional
real Hilbert spaces.

## Main declarations

- **Set-valued continuity relative to a subset**:
  `Optimization.IsInnerSemicontinuousWithinAt`, `Optimization.isInnerSemicontinuousWithinAt_def`,
  `Optimization.isInnerSemicontinuousWithinAt_iff`,
  `Optimization.isInnerSemicontinuousWithinAt_iff_metric`,
  `Optimization.isInnerSemicontinuousWithinAt_iff_seq`,
  `Optimization.IsOuterSemicontinuousWithinAt`, `Optimization.isOuterSemicontinuousWithinAt_def`,
  `Optimization.isOuterSemicontinuousWithinAt_iff`,
  `Optimization.isOuterSemicontinuousWithinAt_iff_nhds`,
  `Optimization.isOuterSemicontinuousWithinAt_iff_seq`,
  `Optimization.IsSetContinuousWithinAt`, `Optimization.isSetContinuousWithinAt_def`,
  `Optimization.isSetContinuousWithinAt_iff`,
  `Optimization.isOuterSemicontinuousWithinAt_normalCone`.
- **Convex partial smoothness and indicator specialization**:
  `Optimization.IsPartlySmoothAt`, `Optimization.isPartlySmoothAt_def`,
  `Optimization.isPartlySmoothAt_iff`, `Optimization.IsPartlySmoothAt.mem`,
  `Optimization.IsPartlySmoothAt.convex_epigraph`,
  `Optimization.IsPartlySmoothAt.subdiff_nonempty`,
  `Optimization.IsPartlySmoothAt.exists_local_manifold_smooth`,
  `Optimization.IsPartlySmoothAt.vectorSpan_eq_normal`,
  `Optimization.IsPartlySmoothAt.setContinuous`,
  `Optimization.direction_affineSpan_eq_vectorSpan`,
  `Optimization.vectorSpan_eq_span_of_zero_mem`,
  `Optimization.convex_epigraph_erealIndicator`,
  `Optimization.isPartlySmoothAt_erealIndicator_iff`.
- **Linear-embedding transport**:
  `Optimization.normalCone_image_linearMap`,
  `Optimization.isEmbeddedSubmanifold_image_linearMap`,
  `Optimization.submanifoldTangentSubspace_image_linearMap`,
  `Optimization.IsPartlySmoothAt.erealIndicator_image_linearMap`.
- **Concrete sharpness and non-vacuity witnesses**:
  `Optimization.isPartlySmoothAt_nonnegOrthant_edge_witness`,
  `Optimization.not_isPartlySmoothAt_nonnegOrthant_singleton_witness`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Optimization

/-! ### Set-valued inner and outer semicontinuity relative to a subset -/

section SetValuedContinuity

variable {X Y : Type*}

/-- Inner semicontinuity of a set-valued map `S : X → Set Y` relative to `M : Set X` at `xStar`:
every `yStar ∈ S xStar` is approached by points of `S x` along `x → xStar` within `M`. -/
def IsInnerSemicontinuousWithinAt [TopologicalSpace X] [TopologicalSpace Y]
    (S : X → Set Y) (M : Set X) (xStar : X) : Prop :=
  ∀ yStar ∈ S xStar, ∀ V ∈ 𝓝 yStar, ∀ᶠ x in 𝓝[M] xStar, (S x ∩ V).Nonempty

/-- Definitional unfolding of `Optimization.IsInnerSemicontinuousWithinAt`. -/
theorem isInnerSemicontinuousWithinAt_def [TopologicalSpace X] [TopologicalSpace Y]
    (S : X → Set Y) (M : Set X) (xStar : X) :
    IsInnerSemicontinuousWithinAt S M xStar ↔
      ∀ yStar ∈ S xStar, ∀ V ∈ 𝓝 yStar, ∀ᶠ x in 𝓝[M] xStar, (S x ∩ V).Nonempty :=
  Iff.rfl

/-- Simp characterization of `Optimization.IsInnerSemicontinuousWithinAt`. -/
@[simp] theorem isInnerSemicontinuousWithinAt_iff [TopologicalSpace X] [TopologicalSpace Y]
    (S : X → Set Y) (M : Set X) (xStar : X) :
    IsInnerSemicontinuousWithinAt S M xStar ↔
      ∀ yStar ∈ S xStar, ∀ V ∈ 𝓝 yStar, ∀ᶠ x in 𝓝[M] xStar, (S x ∩ V).Nonempty :=
  Iff.rfl

/-- Metric `ε`-`δ` characterization of `Optimization.IsInnerSemicontinuousWithinAt`. -/
theorem isInnerSemicontinuousWithinAt_iff_metric [MetricSpace X] [MetricSpace Y]
    (S : X → Set Y) (M : Set X) (xStar : X) :
    IsInnerSemicontinuousWithinAt S M xStar ↔
      ∀ yStar ∈ S xStar, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ M, dist x xStar < δ →
        ∃ y ∈ S x, dist y yStar < ε := by
  refine forall₂_congr fun yStar _ ↦ ⟨fun h ε hε ↦ ?_, fun h V hV ↦ ?_⟩
  · have hnhds := h (Metric.ball yStar ε) (Metric.ball_mem_nhds yStar hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hsub⟩ := hnhds
    refine ⟨δ, hδ, fun x hxM hdist ↦ ?_⟩
    obtain ⟨y, hyS, hyB⟩ := hsub hdist hxM
    exact ⟨y, hyS, Metric.mem_ball.mp hyB⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨δ, hδ, hmet⟩ := h ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun x hdist hxM ↦ ?_⟩
    obtain ⟨y, hyS, hyB⟩ := hmet x hxM hdist
    exact ⟨y, hyS, hball (Metric.mem_ball.mpr hyB)⟩

/-- Sequential Painlevé–Kuratowski characterization of `Optimization.IsInnerSemicontinuousWithinAt`
on first-countable spaces: every `yStar ∈ S xStar` is the limit of selections `v n ∈ S (u n)`
along any sequence `u n ∈ M` converging to `xStar`. -/
theorem isInnerSemicontinuousWithinAt_iff_seq
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    (S : X → Set Y) (M : Set X) (xStar : X) :
    IsInnerSemicontinuousWithinAt S M xStar ↔
      ∀ yStar ∈ S xStar, ∀ (u : ℕ → X), (∀ n, u n ∈ M) →
        Tendsto u atTop (𝓝 xStar) →
        ∃ v : ℕ → Y, (∀ᶠ n in atTop, v n ∈ S (u n)) ∧ Tendsto v atTop (𝓝 yStar) := by
  refine forall₂_congr fun yStar _ ↦ ⟨fun h u huM hu ↦ ?_, fun h V hV ↦ ?_⟩
  · obtain ⟨B, hB_basis, hB_anti⟩ := exists_antitone_basis (𝓝 yStar)
    have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, (S (u n) ∩ B k).Nonempty := fun k ↦
      eventually_atTop.mp ((h (B k) (hB_basis.mem_iff.mpr ⟨k, trivial, Subset.rfl⟩)).filter_mono
        (tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall huM⟩))
    choose N hN using hex
    let Mseq : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
    have hM_mono : StrictMono Mseq := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hM_ge : ∀ k, N k ≤ Mseq k := fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    let idx : ℕ → ℕ := Nat.rec 0 fun n k ↦ if Mseq (k + 1) ≤ n + 1 then k + 1 else k
    have hidx_eq_zero : ∀ m, m < Mseq 0 → idx m = 0 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        dsimp only [idx]
        split_ifs with hle
        · change Mseq (idx m + 1) ≤ m + 1 at hle
          have hlt : Mseq 0 < Mseq (idx m + 1) := hM_mono (Nat.succ_pos _)
          omega
        · exact ih (Nat.lt_of_succ_lt hm)
    have hidx_le : ∀ n, Mseq 0 ≤ n → Mseq (idx n) ≤ n := by
      intro n hn0
      induction n with
      | zero =>
        have hM0 : Mseq 0 = 0 := Nat.eq_zero_of_le_zero hn0
        simp [idx, hM0]
      | succ n ih =>
        dsimp only [idx]
        split_ifs with hle
        · exact hle
        · obtain hle0 | hgt0 := le_or_gt (Mseq 0) n
          · exact Nat.le_succ_of_le (ih hle0)
          · change Mseq (idx n) ≤ n + 1
            rw [hidx_eq_zero n hgt0]
            exact hn0
    have hidx_lt : ∀ n : ℕ, n < Mseq (idx n + 1) := by
      intro n
      induction n with
      | zero => exact lt_of_le_of_lt (Nat.zero_le _) (hM_mono Nat.zero_lt_one)
      | succ n ih =>
        dsimp only [idx]
        split_ifs with hle
        · have hle' : Mseq (idx n + 1) ≤ n + 1 := hle
          have hstep : Mseq (idx n + 1) < Mseq (idx n + 1 + 1) :=
            hM_mono (Nat.lt_succ_self (idx n + 1))
          change n + 1 < Mseq (idx n + 1 + 1)
          omega
        · exact Nat.lt_of_not_le hle
    have hidx_ge : ∀ k n : ℕ, Mseq k ≤ n → k ≤ idx n := fun k n hkn ↦
      Nat.lt_succ_iff.mp (hM_mono.lt_iff_lt.mp (lt_of_le_of_lt hkn (hidx_lt n)))
    have hmem_ex : ∀ n, Mseq 0 ≤ n → (S (u n) ∩ B (idx n)).Nonempty := fun n hn0 ↦
      hN (idx n) n (le_trans (hM_ge (idx n)) (hidx_le n hn0))
    let v : ℕ → Y := fun n ↦
      @dite Y (Mseq 0 ≤ n) (Nat.decLe (Mseq 0) n) (fun hn0 ↦ (hmem_ex n hn0).choose)
        (fun _ ↦ yStar)
    refine ⟨v, eventually_atTop.mpr ⟨Mseq 0, fun n hn0 ↦ ?_⟩, ?_⟩
    · dsimp only [v]; rw [dite_eq_left hn0]; exact (hmem_ex n hn0).choose_spec.1
    · rw [hB_basis.tendsto_right_iff]
      intro k _
      refine eventually_atTop.mpr ⟨max (Mseq 0) (Mseq k), fun n hn ↦ ?_⟩
      have hn0 : Mseq 0 ≤ n := le_of_max_le_left hn
      have hnk : k ≤ idx n := hidx_ge k n (le_of_max_le_right hn)
      have hv_mem : v n ∈ B (idx n) := by
        dsimp only [v]; rw [dite_eq_left hn0]; exact (hmem_ex n hn0).choose_spec.2
      exact hB_anti hnk hv_mem
  · by_contra hnot
    obtain ⟨U, hU_basis, hU_anti⟩ := exists_antitone_basis (𝓝 xStar)
    have hex : ∀ n : ℕ, ∃ x ∈ U n ∩ M, ¬ (S x ∩ V).Nonempty := fun n ↦ by
      by_contra hall; push Not at hall
      exact hnot (Filter.mem_of_superset (inter_mem_nhdsWithin M
        (hU_basis.mem_iff.mpr ⟨n, trivial, Subset.rfl⟩)) fun x hx ↦ hall x ⟨hx.2, hx.1⟩)
    choose u huU hu_disj using hex
    have hu_lim : Tendsto u atTop (𝓝 xStar) := by
      rw [hU_basis.tendsto_right_iff]
      intro k _
      exact eventually_atTop.mpr ⟨k, fun n hn ↦ hU_anti hn (huU n).1⟩
    obtain ⟨v, hv_mem, hv_lim⟩ := h u (fun n ↦ (huU n).2) hu_lim
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hv_mem
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hv_lim.eventually hV)
    exact hu_disj (max N₁ N₂) ⟨v (max N₁ N₂), hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩

/-- Outer semicontinuity (graphical closedness at `xStar`) of `S : X → Set Y` relative to
`M : Set X` at `xStar`: every cluster point `(xStar, yStar)` of the restricted graph
`{(x, y) | x ∈ M ∧ y ∈ S x}` satisfies `yStar ∈ S xStar`. -/
def IsOuterSemicontinuousWithinAt [TopologicalSpace X] [TopologicalSpace Y]
    (S : X → Set Y) (M : Set X) (xStar : X) : Prop :=
  ∀ yStar : Y, (xStar, yStar) ∈ closure {p : X × Y | p.1 ∈ M ∧ p.2 ∈ S p.1} → yStar ∈ S xStar

/-- Definitional unfolding of `Optimization.IsOuterSemicontinuousWithinAt`. -/
theorem isOuterSemicontinuousWithinAt_def [TopologicalSpace X] [TopologicalSpace Y]
    (S : X → Set Y) (M : Set X) (xStar : X) :
    IsOuterSemicontinuousWithinAt S M xStar ↔
      ∀ yStar : Y, (xStar, yStar) ∈ closure {p : X × Y | p.1 ∈ M ∧ p.2 ∈ S p.1} →
        yStar ∈ S xStar :=
  Iff.rfl

/-- Simp characterization of `Optimization.IsOuterSemicontinuousWithinAt`. -/
@[simp] theorem isOuterSemicontinuousWithinAt_iff [TopologicalSpace X] [TopologicalSpace Y]
    (S : X → Set Y) (M : Set X) (xStar : X) :
    IsOuterSemicontinuousWithinAt S M xStar ↔
      ∀ yStar : Y, (xStar, yStar) ∈ closure {p : X × Y | p.1 ∈ M ∧ p.2 ∈ S p.1} →
        yStar ∈ S xStar :=
  Iff.rfl

/-- Neighborhood separation characterization of `Optimization.IsOuterSemicontinuousWithinAt`. -/
theorem isOuterSemicontinuousWithinAt_iff_nhds [TopologicalSpace X] [TopologicalSpace Y]
    (S : X → Set Y) (M : Set X) (xStar : X) :
    IsOuterSemicontinuousWithinAt S M xStar ↔
      ∀ yStar : Y, yStar ∉ S xStar → ∃ U ∈ 𝓝[M] xStar, ∃ V ∈ 𝓝 yStar,
        ∀ x ∈ U, Disjoint (S x) V := by
  refine forall_congr' fun yStar ↦ ?_
  rw [← not_imp_not]
  refine imp_congr_right fun _ ↦ ?_
  rw [mem_closure_iff_nhds, not_forall]
  constructor
  · intro hcl
    push Not at hcl
    obtain ⟨W, hW, hdisjW⟩ := hcl
    obtain ⟨U₀, hU₀, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    refine ⟨M ∩ U₀, inter_mem_nhdsWithin M hU₀, V, hV, fun x hx ↦ ?_⟩
    rw [Set.disjoint_left]
    intro y hyS hyV
    exact Set.eq_empty_iff_forall_notMem.mp hdisjW (x, y) ⟨hUV ⟨hx.2, hyV⟩, hx.1, hyS⟩
  · rintro ⟨U, hU, V, hV, hdisj⟩
    obtain ⟨U₀, hU₀, hU₀M⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
    refine ⟨U₀ ×ˢ V, fun hall ↦ ?_⟩
    obtain ⟨p, hpUV, hpG⟩ := hall (prod_mem_nhds hU₀ hV)
    exact Set.disjoint_left.mp (hdisj p.1 (hU₀M ⟨hpUV.1, hpG.1⟩)) hpG.2 hpUV.2

/-- Sequential Painlevé–Kuratowski characterization of `Optimization.IsOuterSemicontinuousWithinAt`
on first-countable spaces. -/
theorem isOuterSemicontinuousWithinAt_iff_seq
    [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y]
    (S : X → Set Y) (M : Set X) (xStar : X) :
    IsOuterSemicontinuousWithinAt S M xStar ↔
      ∀ (u : ℕ → X) (v : ℕ → Y), (∀ n, u n ∈ M) → (∀ n, v n ∈ S (u n)) →
        Tendsto u atTop (𝓝 xStar) → ∀ yStar : Y, Tendsto v atTop (𝓝 yStar) → yStar ∈ S xStar := by
  refine ⟨fun h u v huM hvS hu yStar hv ↦ h yStar ?_, fun h yStar hcl ↦ ?_⟩
  · exact mem_closure_of_tendsto (hu.prodMk_nhds hv)
      (Eventually.of_forall fun n ↦ ⟨huM n, hvS n⟩)
  · obtain ⟨p, hpG, hp_lim⟩ := mem_closure_iff_seq_limit.mp hcl
    exact h (fun n ↦ (p n).1) (fun n ↦ (p n).2) (fun n ↦ (hpG n).1) (fun n ↦ (hpG n).2)
      (continuous_fst.continuousAt.tendsto.comp hp_lim) yStar
      (continuous_snd.continuousAt.tendsto.comp hp_lim)

/-- Painlevé–Kuratowski set-valued continuity of `S : X → Set Y` relative to `M : Set X` at
`xStar`: simultaneous inner and outer semicontinuity within `M` at `xStar`. -/
def IsSetContinuousWithinAt [TopologicalSpace X] [TopologicalSpace Y]
    (S : X → Set Y) (M : Set X) (xStar : X) : Prop :=
  IsInnerSemicontinuousWithinAt S M xStar ∧ IsOuterSemicontinuousWithinAt S M xStar

/-- Definitional unfolding of `Optimization.IsSetContinuousWithinAt`. -/
theorem isSetContinuousWithinAt_def [TopologicalSpace X] [TopologicalSpace Y]
    (S : X → Set Y) (M : Set X) (xStar : X) :
    IsSetContinuousWithinAt S M xStar ↔
      IsInnerSemicontinuousWithinAt S M xStar ∧ IsOuterSemicontinuousWithinAt S M xStar :=
  Iff.rfl

/-- Simp characterization of `Optimization.IsSetContinuousWithinAt`. -/
@[simp] theorem isSetContinuousWithinAt_iff [TopologicalSpace X] [TopologicalSpace Y]
    (S : X → Set Y) (M : Set X) (xStar : X) :
    IsSetContinuousWithinAt S M xStar ↔
      IsInnerSemicontinuousWithinAt S M xStar ∧ IsOuterSemicontinuousWithinAt S M xStar :=
  Iff.rfl

/-- The convex normal cone mapping `x ↦ normalCone Ω x` is automatically outer semicontinuous
within any subset `M` at every `xStar ∈ Ω`. -/
theorem isOuterSemicontinuousWithinAt_normalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Ω M : Set H) {xStar : H} (hxStar : xStar ∈ Ω) :
    IsOuterSemicontinuousWithinAt (normalCone Ω) M xStar := by
  rw [isOuterSemicontinuousWithinAt_iff_seq]
  intro u v _ hv hu yStar hv_lim
  refine ⟨hxStar, fun z hz ↦ ?_⟩
  exact le_of_tendsto' (hv_lim.inner (tendsto_const_nhds.sub hu)) fun n ↦ (hv n).2 z hz

end SetValuedContinuity

/-! ### Convex partial smoothness and indicator specialization -/

section PartlySmooth

variable {H : Type*}

/-- **Convex partial smoothness** (Lewis 2002, Definition 2.7): a function `Ψ : H → EReal` on a
real Hilbert space is *partly smooth* at `xStar` relative to `M : Set H` if:
1. `xStar ∈ M`, `Ψ` has a convex epigraph, and `erealSubdifferential Ψ xStar` is nonempty;
2. around `xStar`, `M` is a `C^2` embedded submanifold of `H` and `Ψ` agrees on `M` with a `C^2`
   ambient function;
3. **sharpness**: the affine span of `erealSubdifferential Ψ xStar` has direction equal to the
   normal space
   `Submodule.orthogonal (E := H) (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xStar)`;
4. **subdifferential continuity**: `erealSubdifferential Ψ` is set-continuous within `M` at
   `xStar`. -/
def IsPartlySmoothAt [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : H → EReal) (M : Set H) (xStar : H) : Prop :=
  xStar ∈ M ∧
    Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)} ∧
    (erealSubdifferential Ψ xStar).Nonempty ∧
    (∃ (O : Set H) (d : ℕ) (g : H → ℝ),
      IsOpen O ∧ xStar ∈ O ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) (2 : ℕ∞ω) d (M ∩ O) ∧
      ContDiffOn ℝ 2 g O ∧
      ∀ x ∈ M ∩ O, Ψ x = (g x : EReal)) ∧
    vectorSpan ℝ (erealSubdifferential Ψ xStar) =
      Submodule.orthogonal (E := H) (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xStar) ∧
    IsSetContinuousWithinAt (erealSubdifferential Ψ) M xStar

/-- Definitional unfolding of `Optimization.IsPartlySmoothAt`. -/
theorem isPartlySmoothAt_def [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : H → EReal) (M : Set H) (xStar : H) :
    IsPartlySmoothAt Ψ M xStar ↔
      xStar ∈ M ∧
        Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)} ∧
        (erealSubdifferential Ψ xStar).Nonempty ∧
        (∃ (O : Set H) (d : ℕ) (g : H → ℝ),
          IsOpen O ∧ xStar ∈ O ∧
          Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) (2 : ℕ∞ω) d (M ∩ O) ∧
          ContDiffOn ℝ 2 g O ∧
          ∀ x ∈ M ∩ O, Ψ x = (g x : EReal)) ∧
        vectorSpan ℝ (erealSubdifferential Ψ xStar) =
          Submodule.orthogonal (E := H) (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xStar) ∧
        IsSetContinuousWithinAt (erealSubdifferential Ψ) M xStar :=
  Iff.rfl

/-- Logical equivalence unfolding `Optimization.IsPartlySmoothAt`. -/
theorem isPartlySmoothAt_iff [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : H → EReal) (M : Set H) (xStar : H) :
    IsPartlySmoothAt Ψ M xStar ↔
      xStar ∈ M ∧
        Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)} ∧
        (erealSubdifferential Ψ xStar).Nonempty ∧
        (∃ (O : Set H) (d : ℕ) (g : H → ℝ),
          IsOpen O ∧ xStar ∈ O ∧
          Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) (2 : ℕ∞ω) d (M ∩ O) ∧
          ContDiffOn ℝ 2 g O ∧
          ∀ x ∈ M ∩ O, Ψ x = (g x : EReal)) ∧
        vectorSpan ℝ (erealSubdifferential Ψ xStar) =
          Submodule.orthogonal (E := H) (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xStar) ∧
        IsSetContinuousWithinAt (erealSubdifferential Ψ) M xStar :=
  Iff.rfl

section Projections

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Ψ : H → EReal} {M : Set H} {xStar : H}

/-- If `Ψ` is partly smooth at `xStar` relative to `M`, then `xStar ∈ M`. -/
theorem IsPartlySmoothAt.mem (h : IsPartlySmoothAt Ψ M xStar) : xStar ∈ M := h.1

/-- If `Ψ` is partly smooth at `xStar` relative to `M`, then the epigraph of `Ψ` is convex. -/
theorem IsPartlySmoothAt.convex_epigraph (h : IsPartlySmoothAt Ψ M xStar) :
    Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)} := h.2.1

/-- If `Ψ` is partly smooth at `xStar` relative to `M`, then `erealSubdifferential Ψ xStar` is
nonempty. -/
theorem IsPartlySmoothAt.subdiff_nonempty (h : IsPartlySmoothAt Ψ M xStar) :
    (erealSubdifferential Ψ xStar).Nonempty := h.2.2.1

/-- If `Ψ` is partly smooth at `xStar` relative to `M`, then `M` is locally a `C^2` embedded
submanifold and `Ψ` agrees locally on `M` with a `C^2` ambient function. -/
theorem IsPartlySmoothAt.exists_local_manifold_smooth (h : IsPartlySmoothAt Ψ M xStar) :
    ∃ (O : Set H) (d : ℕ) (g : H → ℝ),
      IsOpen O ∧ xStar ∈ O ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) (2 : ℕ∞ω) d (M ∩ O) ∧
      ContDiffOn ℝ 2 g O ∧
      ∀ x ∈ M ∩ O, Ψ x = (g x : EReal) :=
  h.2.2.2.1

/-- Sharpness projection: `vectorSpan ℝ (erealSubdifferential Ψ xStar)` equals the orthogonal
complement of `Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xStar`. -/
theorem IsPartlySmoothAt.vectorSpan_eq_normal (h : IsPartlySmoothAt Ψ M xStar) :
    vectorSpan ℝ (erealSubdifferential Ψ xStar) =
      Submodule.orthogonal (E := H) (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xStar) :=
  h.2.2.2.2.1

/-- Subdifferential continuity projection: `erealSubdifferential Ψ` is set-continuous within `M`
at `xStar`. -/
theorem IsPartlySmoothAt.setContinuous (h : IsPartlySmoothAt Ψ M xStar) :
    IsSetContinuousWithinAt (erealSubdifferential Ψ) M xStar :=
  h.2.2.2.2.2

end Projections

/-- The direction of the affine span of a set `S` equals `vectorSpan k S`. -/
theorem direction_affineSpan_eq_vectorSpan {k V P : Type*} [Ring k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] (S : Set P) :
    (affineSpan k S).direction = vectorSpan k S :=
  direction_affineSpan (k := k) S

/-- When `0 ∈ S`, the direction `vectorSpan k S` of the affine span coincides with the linear
span `Submodule.span k S`. -/
theorem vectorSpan_eq_span_of_zero_mem {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    {S : Set V} (h0 : (0 : V) ∈ S) :
    vectorSpan k S = Submodule.span k S := by
  rw [vectorSpan_eq_span_vsub_set_right (k := k) h0]
  congr 1
  ext v
  simp

/-- The extended-real indicator `erealIndicator Ω` of a convex set `Ω` has a convex epigraph. -/
theorem convex_epigraph_erealIndicator [AddCommMonoid H] [Module ℝ H] {Ω : Set H}
    (hconv : Convex ℝ Ω) :
    Convex ℝ {p : H × ℝ | erealIndicator Ω p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  dsimp only [mem_ofPred_eq] at hp hq ⊢
  have hpΩ : p.1 ∈ Ω := by
    by_contra hnot
    rw [erealIndicator_of_notMem hnot] at hp
    exact not_le_of_gt (EReal.coe_lt_top p.2) hp
  have hqΩ : q.1 ∈ Ω := by
    by_contra hnot
    rw [erealIndicator_of_notMem hnot] at hq
    exact not_le_of_gt (EReal.coe_lt_top q.2) hq
  have hp0 : (0 : ℝ) ≤ p.2 := by
    rw [erealIndicator_of_mem hpΩ] at hp
    exact EReal.coe_nonneg.mp hp
  have hq0 : (0 : ℝ) ≤ q.2 := by
    rw [erealIndicator_of_mem hqΩ] at hq
    exact EReal.coe_nonneg.mp hq
  change erealIndicator Ω (a • p.1 + b • q.1) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
  rw [erealIndicator_of_mem (hconv hpΩ hqΩ ha hb hab)]
  exact EReal.coe_nonneg.mpr (by positivity)

/-- **Indicator specialization of partial smoothness**: for a convex set `Ω`, a subset `M ⊆ Ω`,
and `xStar ∈ M`, `erealIndicator Ω` is partly smooth at `xStar` relative to `M` if and only if
`M` is locally a `C^2` embedded submanifold near `xStar`, `span ℝ (normalCone Ω xStar)` equals the
normal space to `M` at `xStar`, and `normalCone Ω` is inner semicontinuous within `M` at `xStar`. -/
theorem isPartlySmoothAt_erealIndicator_iff [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω M : Set H} (hconv : Convex ℝ Ω) (hM : M ⊆ Ω)
    {xStar : H} (hxStar : xStar ∈ M) :
    IsPartlySmoothAt (erealIndicator Ω) M xStar ↔
      (∃ (O : Set H) (d : ℕ), IsOpen O ∧ xStar ∈ O ∧
        Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) (2 : ℕ∞ω) d (M ∩ O)) ∧
      Submodule.span ℝ (normalCone Ω xStar) =
        Submodule.orthogonal (E := H) (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xStar) ∧
      IsInnerSemicontinuousWithinAt (normalCone Ω) M xStar := by
  have hxΩ : xStar ∈ Ω := hM hxStar
  have hsub_eq : erealSubdifferential (erealIndicator Ω) = normalCone Ω :=
    funext (erealSubdifferential_erealIndicator_eq_normalCone Ω)
  rw [isPartlySmoothAt_iff, hsub_eq]
  refine ⟨fun h ↦ ⟨?_, ?_, h.2.2.2.2.2.1⟩, fun h ↦ ?_⟩
  · obtain ⟨O, d, _, hO, hxO, hman, _, _⟩ := h.2.2.2.1
    exact ⟨O, d, hO, hxO, hman⟩
  · rw [← vectorSpan_eq_span_of_zero_mem (zero_mem_normalCone hxΩ)]
    exact h.2.2.2.2.1
  · obtain ⟨⟨O, d, hO, hxO, hman⟩, hspan, hinner⟩ := h
    refine ⟨hxStar, convex_epigraph_erealIndicator hconv,
      ⟨0, zero_mem_normalCone hxΩ⟩,
      ⟨O, d, fun _ ↦ 0, hO, hxO, hman, contDiffOn_const, fun x hx ↦ ?_⟩,
      ?_, hinner, isOuterSemicontinuousWithinAt_normalCone Ω M hxΩ⟩
    · rw [erealIndicator_of_mem (hM hx.1), EReal.coe_zero]
    · rw [vectorSpan_eq_span_of_zero_mem (zero_mem_normalCone hxΩ)]
      exact hspan

end PartlySmooth

/-! ### Linear-embedding transport of indicator partial smoothness -/

section LinearEmbeddingTransport

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Normal cone pushforward/pullback under a linear map `Φ : E →ₗ[ℝ] H`: for `θ ∈ Ω`, a vector
`s : H` lies in `normalCone (Φ '' Ω) (Φ θ)` if and only if
`LinearMap.adjoint Φ s ∈ normalCone Ω θ`. -/
theorem normalCone_image_linearMap (Φ : E →ₗ[ℝ] H) {Ω : Set E} {θ : E} (hθ : θ ∈ Ω) :
    normalCone (Φ '' Ω) (Φ θ) = {s : H | LinearMap.adjoint Φ s ∈ normalCone Ω θ} := by
  ext s
  simp only [mem_normalCone_iff, mem_ofPred_eq, mem_image_of_mem Φ hθ, true_and, hθ]
  refine ⟨fun h u hu ↦ ?_, fun h y hy ↦ ?_⟩
  · have hle := h (Φ u) (mem_image_of_mem Φ hu)
    rw [← map_sub] at hle
    rw [LinearMap.adjoint_inner_left]
    exact hle
  · rcases hy with ⟨u, hu, rfl⟩
    rw [← map_sub, ← LinearMap.adjoint_inner_left]
    exact h u hu

private noncomputable def rangeOrthEquiv (Φ : E →ₗ[ℝ] H) (hΦ : Function.Injective Φ) :
    H ≃L[ℝ] (E × (LinearMap.range Φ)ᗮ) := by
  let R : Submodule ℝ H := LinearMap.range Φ
  let eΦ : E ≃ₗ[ℝ] R := LinearEquiv.ofInjective Φ hΦ
  let P : H →L[ℝ] R := R.orthogonalProjectionOnto
  let Q : H →L[ℝ] Rᗮ := Rᗮ.orthogonalProjectionOnto
  let Llin : H ≃ₗ[ℝ] (E × Rᗮ) :=
    { toFun := fun h ↦ (eΦ.symm (P h), Q h)
      invFun := fun p ↦ Φ p.1 + (p.2 : H)
      left_inv := fun h ↦ by
        dsimp only
        have hPe : Φ (eΦ.symm (P h)) = (P h : H) :=
          congrArg Subtype.val (eΦ.apply_symm_apply (P h))
        rw [hPe, Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.starProjection_orthogonal_val, add_sub_cancel]
      right_inv := fun ⟨u, w⟩ ↦ by
        dsimp only
        have hstar : R.starProjection (Φ u + (w : H)) = Φ u :=
          Submodule.eq_starProjection_of_mem_orthogonal'
              (LinearMap.mem_range_self Φ u) w.property rfl
        have hP : P (Φ u + (w : H)) = eΦ u :=
          Subtype.ext ((Submodule.coe_orthogonalProjectionOnto_apply R _).trans hstar)
        have hQ : Q (Φ u + (w : H)) = w := by
          apply Subtype.ext
          rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
            hstar, add_sub_cancel_left]
        exact Prod.ext (by rw [hP, eΦ.symm_apply_apply]) hQ
      map_add' := fun h₁ h₂ ↦ Prod.ext (by simp [map_add]) (map_add Q h₁ h₂)
      map_smul' := fun c h ↦ Prod.ext (by simp [map_smul]) (map_smul Q c h) }
  exact Llin.toContinuousLinearEquiv

private theorem rangeOrthEquiv_apply_linearMap (Φ : E →ₗ[ℝ] H) (hΦ : Function.Injective Φ) (u : E) :
    rangeOrthEquiv Φ hΦ (Φ u) = (u, 0) := by
  have hsymm : (rangeOrthEquiv Φ hΦ).symm (u, 0) = Φ u := by
    change Φ u + ((0 : (LinearMap.range Φ)ᗮ) : H) = Φ u
    simp
  rw [← hsymm, (rangeOrthEquiv Φ hΦ).apply_symm_apply]

private theorem rangeOrthEquiv_image_image (Φ : E →ₗ[ℝ] H) (hΦ : Function.Injective Φ)
    (Z : Set E) :
    rangeOrthEquiv Φ hΦ '' (Φ '' Z) = Z ×ˢ ({0} : Set (LinearMap.range Φ)ᗮ) := by
  ext ⟨u, w⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, hEq⟩
    rw [rangeOrthEquiv_apply_linearMap] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨hz, mem_singleton 0⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨Φ u, mem_image_of_mem Φ hu, rangeOrthEquiv_apply_linearMap Φ hΦ u⟩

private def pullbackSliceChart {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace C]
    (L : A ≃L[ℝ] B) (e : OpenPartialHomeomorph B C) : OpenPartialHomeomorph A C where
  toFun z := e (L z)
  invFun w := L.symm (e.symm w)
  source := L ⁻¹' e.source
  target := e.target
  map_source' _ hz := e.map_source hz
  map_target' _ hw := by rw [mem_preimage, L.apply_symm_apply]; exact e.map_target hw
  left_inv' z hz := by simp only [e.left_inv hz, L.symm_apply_apply]
  right_inv' w hw := by simp only [L.apply_symm_apply, e.right_inv hw]
  open_source := e.open_source.preimage L.continuous
  open_target := e.open_target
  continuousOn_toFun := e.continuousOn.comp L.continuous.continuousOn (fun _ hz ↦ hz)
  continuousOn_invFun := L.symm.continuous.continuousOn.comp e.continuousOn_symm
    (fun _ hw ↦ e.map_target hw)

private theorem pullbackSliceChart_contMDiffOn {A B₁ B₂ C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {r : ℕ∞ω} (L : A ≃L[ℝ] (B₁ × B₂)) {e : OpenPartialHomeomorph (B₁ × B₂) C}
    (he : ContMDiffOn (𝓘(ℝ, B₁).prod 𝓘(ℝ, B₂)) 𝓘(ℝ, C) r e e.source) :
    ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, C) r (pullbackSliceChart L e) (pullbackSliceChart L e).source := by
  have h1 : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B₁) r (fun z ↦ (L z).1) :=
    ((ContinuousLinearMap.fst ℝ B₁ B₂).comp L.toContinuousLinearMap).contDiff.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B₂) r (fun z ↦ (L z).2) :=
    ((ContinuousLinearMap.snd ℝ B₁ B₂).comp L.toContinuousLinearMap).contDiff.contMDiff
  exact he.comp (h1.prodMk h2).contMDiffOn (fun _ hz ↦ hz)

private theorem pullbackSliceChart_symm_contMDiffOn {A B₁ B₂ C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {r : ℕ∞ω} (L : A ≃L[ℝ] (B₁ × B₂)) {e : OpenPartialHomeomorph (B₁ × B₂) C}
    (hesymm : ContMDiffOn 𝓘(ℝ, C) (𝓘(ℝ, B₁).prod 𝓘(ℝ, B₂)) r e.symm e.target) :
    ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, A) r (pullbackSliceChart L e).symm
      (pullbackSliceChart L e).target := by
  let L1 : B₁ →L[ℝ] A := L.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ B₁ B₂)
  let L2 : B₂ →L[ℝ] A := L.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ B₁ B₂)
  have hL : ContMDiff (𝓘(ℝ, B₁).prod 𝓘(ℝ, B₂)) 𝓘(ℝ, A) r L.symm := by
    have heq : (⇑L.symm : B₁ × B₂ → A) = fun p ↦ L1 p.1 + L2 p.2 := funext fun p ↦ by
      simp only [L1, L2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, ← map_add,
        Prod.mk_add_mk, add_zero, zero_add]
    rw [heq]
    exact (L1.contDiff.contMDiff.comp contMDiff_fst).add
      (L2.contDiff.contMDiff.comp contMDiff_snd)
  exact hL.contMDiffOn.comp hesymm (fun _ hw ↦ e.map_target hw)

/-- The image of a `d`-dimensional `C^r` embedded submanifold `Z ⊆ E` under an injective linear
map `Φ : E →ₗ[ℝ] H` between finite-dimensional real Hilbert spaces is a `d`-dimensional `C^r`
embedded submanifold of `H`. -/
theorem isEmbeddedSubmanifold_image_linearMap (Φ : E →ₗ[ℝ] H) (hΦ : Function.Injective Φ)
    {r : ℕ∞ω} {d : ℕ} {Z : Set E} (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d Z) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) r d (Φ '' Z) := by
  let L := rangeOrthEquiv Φ hΦ
  let R := LinearMap.range Φ
  have hZprod : Manifold.IsEmbeddedSubmanifold (𝓘(ℝ, E).prod 𝓘(ℝ, Rᗮ)) r d
      (Z ×ˢ ({0} : Set Rᗮ)) := by
    simpa only [Nat.add_zero] using Manifold.isEmbeddedSubmanifold_prod hZ
      (Manifold.isEmbeddedSubmanifold_singleton (I := 𝓘(ℝ, Rᗮ)) (r := r) (0 : Rᗮ))
  obtain ⟨hZdim, hZcharts⟩ :=
    (Manifold.isEmbeddedSubmanifold_def (𝓘(ℝ, E).prod 𝓘(ℝ, Rᗮ)) r d (Z ×ˢ ({0} : Set Rᗮ))).mp
      hZprod
  have hfin : Module.finrank ℝ H = Module.finrank ℝ (E × Rᗮ) := L.toLinearEquiv.finrank_eq
  let F := Fin d → ℝ
  let G := Fin (Module.finrank ℝ (E × Rᗮ) - d) → ℝ
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := F) (G := G)
    (Module.finrank_fin_fun ℝ)
    (by simp only [F, G, Module.finrank_fin_fun]; omega)
    fun y hy ↦ ?_
  have hyL : L y ∈ Z ×ˢ ({0} : Set Rᗮ) := by
    rw [← rangeOrthEquiv_image_image Φ hΦ Z]
    exact mem_image_of_mem L hy
  obtain ⟨e, hyLs, hslice, he, hesymm⟩ := hZcharts (L y) hyL
  refine ⟨pullbackSliceChart L e, hyLs, TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_,
    pullbackSliceChart_contMDiffOn L he, pullbackSliceChart_symm_contMDiffOn L hesymm⟩
  have hz_iff : z ∈ Φ '' Z ↔ L z ∈ Z ×ˢ ({0} : Set Rᗮ) := by
    rw [← rangeOrthEquiv_image_image Φ hΦ Z]
    exact ⟨fun h ↦ mem_image_of_mem L h, fun ⟨z', hz', hEq⟩ ↦ L.injective hEq ▸ hz'⟩
  rw [hz_iff, hslice.mem_iff hz]
  rfl

/-- Intrinsic tangent subspace transport under an injective linear map `Φ : E →ₗ[ℝ] H` for a
locally `C^2` embedded submanifold `M ⊆ E`. -/
theorem submanifoldTangentSubspace_image_linearMap (Φ : E →ₗ[ℝ] H) (hΦ : Function.Injective Φ)
    {M : Set E} {O : Set E} {d : ℕ} (hO : IsOpen O)
    (hMO : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) (2 : ℕ∞ω) d (M ∩ O))
    {θStar : E} (hθ : θStar ∈ M ∩ O) :
    Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) (Φ '' M) (Φ θStar) =
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) M θStar).map Φ := by
  let L := rangeOrthEquiv Φ hΦ
  let R := LinearMap.range Φ
  let O' : Set H := L ⁻¹' (O ×ˢ Set.univ)
  have hO'_open : IsOpen O' := (hO.prod isOpen_univ).preimage L.continuous
  have hθ'_mem : Φ θStar ∈ O' := by
    change rangeOrthEquiv Φ hΦ (Φ θStar) ∈ O ×ˢ Set.univ
    rw [rangeOrthEquiv_apply_linearMap]
    exact ⟨hθ.2, mem_univ 0⟩
  have hinter_eq : (Φ '' M) ∩ O' = Φ '' (M ∩ O) := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨m, hm, rfl⟩, hyO⟩
      change rangeOrthEquiv Φ hΦ (Φ m) ∈ O ×ˢ Set.univ at hyO
      rw [rangeOrthEquiv_apply_linearMap] at hyO
      exact ⟨m, ⟨hm, hyO.1⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hmO⟩, rfl⟩
      refine ⟨mem_image_of_mem Φ hm, ?_⟩
      change rangeOrthEquiv Φ hΦ (Φ m) ∈ O ×ˢ Set.univ
      rw [rangeOrthEquiv_apply_linearMap]
      exact ⟨hmO, mem_univ 0⟩
  rw [← Manifold.submanifoldTangentSubspace_inter_isOpen hO'_open hθ'_mem, hinter_eq,
    ← Manifold.submanifoldTangentSubspace_inter_isOpen hO hθ.2]
  let Z : Set E := M ∩ O
  have hZprod : Manifold.IsEmbeddedSubmanifold (𝓘(ℝ, E).prod 𝓘(ℝ, Rᗮ)) (2 : ℕ∞ω) d
      (Z ×ˢ ({0} : Set Rᗮ)) := by
    simpa only [Nat.add_zero] using Manifold.isEmbeddedSubmanifold_prod hMO
      (Manifold.isEmbeddedSubmanifold_singleton (I := 𝓘(ℝ, Rᗮ)) (r := 2) (0 : Rᗮ))
  obtain ⟨_, hZcharts⟩ :=
    (Manifold.isEmbeddedSubmanifold_def (𝓘(ℝ, E).prod 𝓘(ℝ, Rᗮ)) (2 : ℕ∞ω) d
      (Z ×ˢ ({0} : Set Rᗮ))).mp hZprod
  have hyL : L (Φ θStar) ∈ Z ×ˢ ({0} : Set Rᗮ) := by
    change rangeOrthEquiv Φ hΦ (Φ θStar) ∈ Z ×ˢ ({0} : Set Rᗮ)
    rw [rangeOrthEquiv_apply_linearMap]
    exact ⟨hθ, mem_singleton 0⟩
  obtain ⟨e, hyLs, hslice, he, hesymm⟩ := hZcharts (L (Φ θStar)) hyL
  let F := Fin d → ℝ
  let G := Fin (Module.finrank ℝ (E × Rᗮ) - d) → ℝ
  have hsliceH : TauCeti.IsSliceChart (pullbackSliceChart L e) (Set.univ ×ˢ ({0} : Set G))
      (Φ '' Z) := by
    refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    have hz_iff : z ∈ Φ '' Z ↔ L z ∈ Z ×ˢ ({0} : Set Rᗮ) := by
      rw [← rangeOrthEquiv_image_image Φ hΦ Z]
      exact ⟨fun h ↦ mem_image_of_mem L h, fun ⟨z', hz', hEq⟩ ↦ L.injective hEq ▸ hz'⟩
    rw [hz_iff, hslice.mem_iff hz]
    rfl
  have hr1 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hprod_eq : Manifold.submanifoldTangentSubspace (𝓘(ℝ, E).prod 𝓘(ℝ, Rᗮ))
      (Z ×ˢ ({0} : Set Rᗮ)) (L (Φ θStar)) =
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z θStar).prod ⊥ := by
    have hL_pt : L (Φ θStar) = (θStar, (0 : Rᗮ)) := rangeOrthEquiv_apply_linearMap Φ hΦ θStar
    rw [hL_pt, Manifold.submanifoldTangentSubspace_prod hr1 hMO
      (Manifold.isEmbeddedSubmanifold_singleton (I := 𝓘(ℝ, Rᗮ)) (r := 2) (0 : Rᗮ)) hθ
      (mem_singleton 0), Manifold.submanifoldTangentSubspace_singleton (r := 2) hr1 (0 : Rᗮ)]
    rfl
  have hprod_ker :
      LinearMap.ker ((ContinuousLinearMap.snd ℝ F G).comp
        (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, Rᗮ)) 𝓘(ℝ, F × G) e (L (Φ θStar)))).toLinearMap =
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z θStar).prod ⊥ := by
    rw [← hprod_eq]
    exact (Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv (F := F) (G := G) hr1 hyLs
      hyL hslice he hesymm).symm
  have hΦθ_mem : Φ θStar ∈ Φ '' Z := mem_image_of_mem Φ hθ
  have hyLsH : Φ θStar ∈ (pullbackSliceChart L e).source := hyLs
  rw [Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv (F := F) (G := G) hr1 hyLsH
    hΦθ_mem hsliceH (pullbackSliceChart_contMDiffOn L he)
    (pullbackSliceChart_symm_contMDiffOn L hesymm)]
  have he_mdiff : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, Rᗮ)) 𝓘(ℝ, F × G) e (L (Φ θStar)) :=
    (he.contMDiffAt (e.open_source.mem_nhds hyLs)).mdifferentiableAt (by norm_num)
  have hmf : mfderiv 𝓘(ℝ, H) 𝓘(ℝ, F × G) (pullbackSliceChart L e) (Φ θStar) =
      (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, Rᗮ)) 𝓘(ℝ, F × G) e (L (Φ θStar))).comp
        L.toContinuousLinearMap := by
    have hcomp := he_mdiff.hasMFDerivAt.comp (Φ θStar) L.toContinuousLinearMap.hasMFDerivAt
    ext v
    exact DFunLike.congr_fun hcomp.mfderiv v
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hker_iff : ((mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, Rᗮ)) 𝓘(ℝ, F × G) e (L (Φ θStar))) (L v)).2 = 0 ↔
      L v ∈ ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z θStar : Submodule ℝ E).prod
        (⊥ : Submodule ℝ Rᗮ)) :=
    SetLike.ext_iff.mp hprod_ker (L v)
  have hmf_v : ((ContinuousLinearMap.snd ℝ F G).comp
      (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, F × G) (pullbackSliceChart L e) (Φ θStar))) v =
      ((mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, Rᗮ)) 𝓘(ℝ, F × G) e (L (Φ θStar))) (L v)).2 := by
    rw [hmf]
    rfl
  rw [hmf_v, hker_iff]
  let lv : TangentSpace 𝓘(ℝ, E) θStar × ↥Rᗮ := L v
  change lv ∈ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z θStar).prod ⊥ ↔
    v ∈ Submodule.map Φ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) (M ∩ O) θStar)
  rw [Submodule.mem_prod, Submodule.mem_bot]
  refine ⟨fun ⟨hu, hw⟩ ↦ ⟨lv.1, hu, ?_⟩, ?_⟩
  · have hEq : L (v : H) = ((L (v : H)).1, 0) := Prod.ext rfl hw
    have hv_symm := congrArg L.symm hEq
    rw [L.symm_apply_apply (v : H)] at hv_symm
    change (v : H) = Φ lv.1 + ((0 : Rᗮ) : H) at hv_symm
    rw [ZeroMemClass.coe_zero, add_zero] at hv_symm
    exact hv_symm.symm
  · rintro ⟨u, hu, rfl⟩
    have hLu : rangeOrthEquiv Φ hΦ (Φ u) = (u, 0) := rangeOrthEquiv_apply_linearMap Φ hΦ u
    refine ⟨?_, ?_⟩
    · change (rangeOrthEquiv Φ hΦ (Φ u)).1 ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z θStar
      rw [hLu]
      exact hu
    · change (rangeOrthEquiv Φ hΦ (Φ u)).2 = 0
      rw [hLu]

private noncomputable def adjointRightInverse (Φ : E →ₗ[ℝ] H) (hΦ : Function.Injective Φ) :
    E →L[ℝ] H :=
  let R : Submodule ℝ H := LinearMap.range Φ
  let eΦc : E ≃L[ℝ] R := (LinearEquiv.ofInjective Φ hΦ).toContinuousLinearEquiv
  R.subtypeL.comp eΦc.symm.toContinuousLinearMap.adjoint

private theorem adjoint_adjointRightInverse (Φ : E →ₗ[ℝ] H) (hΦ : Function.Injective Φ) (u : E) :
    LinearMap.adjoint Φ (adjointRightInverse Φ hΦ u) = u := by
  let R : Submodule ℝ H := LinearMap.range Φ
  let eΦc : E ≃L[ℝ] R := (LinearEquiv.ofInjective Φ hΦ).toContinuousLinearEquiv
  apply ext_inner_right ℝ
  intro v
  rw [LinearMap.adjoint_inner_left]
  change ⟪((eΦc.symm.toContinuousLinearMap.adjoint u : R) : H), (eΦc v : H)⟫_ℝ = ⟪u, v⟫_ℝ
  rw [← Submodule.coe_inner, ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (inner ℝ u) (eΦc.symm_apply_apply v)

/-- **Linear-embedding transport of indicator partial smoothness**: if `Ω : Set E` is convex,
`M ⊆ Ω`, `θStar ∈ M`, and `Φ : E →ₗ[ℝ] H` is an injective linear map between finite-dimensional
real Hilbert spaces, then partial smoothness of `erealIndicator Ω` at `θStar` relative to `M`
implies partial smoothness of `erealIndicator (Φ '' Ω)` at `Φ θStar` relative to `Φ '' M`. -/
theorem IsPartlySmoothAt.erealIndicator_image_linearMap (Φ : E →ₗ[ℝ] H)
    (hΦ : Function.Injective Φ) {Ω M : Set E} (hconv : Convex ℝ Ω) (hM : M ⊆ Ω)
    {θStar : E} (hθ : θStar ∈ M)
    (hps : IsPartlySmoothAt (erealIndicator Ω) M θStar) :
    IsPartlySmoothAt (erealIndicator (Φ '' Ω)) (Φ '' M) (Φ θStar) := by
  rw [isPartlySmoothAt_erealIndicator_iff hconv hM hθ] at hps
  rw [isPartlySmoothAt_erealIndicator_iff (hconv.linear_image Φ) (image_mono hM)
    (mem_image_of_mem Φ hθ)]
  obtain ⟨⟨O, d, hO, hθO, hMO⟩, hspan, hinner⟩ := hps
  let L := rangeOrthEquiv Φ hΦ
  let R := LinearMap.range Φ
  let R_adj := adjointRightInverse Φ hΦ
  refine ⟨?_, ?_, ?_⟩
  · let O' : Set H := L ⁻¹' (O ×ˢ Set.univ)
    have hO'_open : IsOpen O' := (hO.prod isOpen_univ).preimage L.continuous
    have hθ'_mem : Φ θStar ∈ O' := by
      change rangeOrthEquiv Φ hΦ (Φ θStar) ∈ O ×ˢ Set.univ
      rw [rangeOrthEquiv_apply_linearMap]
      exact ⟨hθO, mem_univ 0⟩
    have hinter_eq : (Φ '' M) ∩ O' = Φ '' (M ∩ O) := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨m, hm, rfl⟩, hyO⟩
        change rangeOrthEquiv Φ hΦ (Φ m) ∈ O ×ˢ Set.univ at hyO
        rw [rangeOrthEquiv_apply_linearMap] at hyO
        exact ⟨m, ⟨hm, hyO.1⟩, rfl⟩
      · rintro ⟨m, ⟨hm, hmO⟩, rfl⟩
        refine ⟨mem_image_of_mem Φ hm, ?_⟩
        change rangeOrthEquiv Φ hΦ (Φ m) ∈ O ×ˢ Set.univ
        rw [rangeOrthEquiv_apply_linearMap]
        exact ⟨hmO, mem_univ 0⟩
    refine ⟨O', d, hO'_open, hθ'_mem, ?_⟩
    rw [hinter_eq]
    exact isEmbeddedSubmanifold_image_linearMap Φ hΦ hMO
  · rw [submanifoldTangentSubspace_image_linearMap Φ hΦ hO hMO ⟨hθ, hθO⟩,
      normalCone_image_linearMap Φ (hM hθ)]
    let T : Submodule ℝ E := Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) M θStar
    have horth_eq : (T.map Φ)ᗮ = Tᗮ.comap (LinearMap.adjoint Φ) := by
      ext s
      simp only [Submodule.mem_orthogonal, Submodule.mem_map, Submodule.mem_comap]
      refine ⟨fun h y hy ↦ ?_, fun h u ⟨y, hy, hyu⟩ ↦ ?_⟩
      · rw [LinearMap.adjoint_inner_right]
        exact h (Φ y) ⟨y, hy, rfl⟩
      · subst hyu
        rw [← LinearMap.adjoint_inner_right]
        exact h y hy
    rw [horth_eq, ← hspan]
    apply le_antisymm
    · rw [Submodule.span_le]
      exact fun s hs ↦ Submodule.subset_span hs
    · intro s hs
      have hR_mem : R_adj (LinearMap.adjoint Φ s) ∈
          Submodule.span ℝ {v : H | LinearMap.adjoint Φ v ∈ normalCone Ω θStar} := by
        have hmap : ∀ u ∈ Submodule.span ℝ (normalCone Ω θStar),
            R_adj u ∈ Submodule.span ℝ {v : H | LinearMap.adjoint Φ v ∈ normalCone Ω θStar} := by
          intro u hu
          refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span ?_)
            (by simp) (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
            (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hu
          change LinearMap.adjoint Φ (R_adj x) ∈ normalCone Ω θStar
          rw [adjoint_adjointRightInverse]
          exact hx
        exact hmap (LinearMap.adjoint Φ s) hs
      have hker_mem : s - R_adj (LinearMap.adjoint Φ s) ∈
          Submodule.span ℝ {v : H | LinearMap.adjoint Φ v ∈ normalCone Ω θStar} := by
        refine Submodule.subset_span ?_
        change LinearMap.adjoint Φ (s - R_adj (LinearMap.adjoint Φ s)) ∈ normalCone Ω θStar
        rw [map_sub, adjoint_adjointRightInverse, sub_self]
        exact zero_mem_normalCone (hM hθ)
      have hsum : R_adj (LinearMap.adjoint Φ s) + (s - R_adj (LinearMap.adjoint Φ s)) = s := by
        abel
      rw [← hsum]
      exact Submodule.add_mem _ hR_mem hker_mem
  · rw [isInnerSemicontinuousWithinAt_iff_metric] at hinner ⊢
    intro sStar hsStar ε hε
    rw [normalCone_image_linearMap Φ (hM hθ)] at hsStar
    let uStar : E := LinearMap.adjoint Φ sStar
    let C : ℝ := ‖R_adj‖ + 1
    have hC : 0 < C := by positivity
    obtain ⟨δ₀, hδ₀, hmet₀⟩ := hinner uStar hsStar (ε / C) (div_pos hε hC)
    let eΦc : E ≃L[ℝ] R := (LinearEquiv.ofInjective Φ hΦ).toContinuousLinearEquiv
    let K : ℝ := ‖eΦc.symm.toContinuousLinearMap‖ + 1
    have hK : 0 < K := by positivity
    refine ⟨δ₀ / K, div_pos hδ₀ hK, fun x hxM hdist ↦ ?_⟩
    rcases hxM with ⟨θ, hθM, rfl⟩
    have hdist_θ : dist θ θStar < δ₀ := by
      let yDiff : R := ⟨Φ θ, LinearMap.mem_range_self Φ θ⟩ -
        ⟨Φ θStar, LinearMap.mem_range_self Φ θStar⟩
      have hdiff : θ - θStar = eΦc.symm.toContinuousLinearMap yDiff := by
        apply eΦc.injective
        change eΦc (θ - θStar) = eΦc (eΦc.symm yDiff)
        rw [eΦc.apply_symm_apply, map_sub]
        rfl
      calc dist θ θStar = ‖θ - θStar‖ := dist_eq_norm θ θStar
        _ = ‖eΦc.symm.toContinuousLinearMap yDiff‖ := by rw [hdiff]
        _ ≤ ‖eΦc.symm.toContinuousLinearMap‖ * ‖yDiff‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖eΦc.symm.toContinuousLinearMap‖ * dist (Φ θ) (Φ θStar) := by
          rw [← dist_eq_norm]; rfl
        _ ≤ K * dist (Φ θ) (Φ θStar) := by gcongr; linarith
        _ < K * (δ₀ / K) := mul_lt_mul_of_pos_left hdist hK
        _ = δ₀ := mul_div_cancel₀ _ hK.ne'
    obtain ⟨u, huN, hu_dist⟩ := hmet₀ θ hθM hdist_θ
    refine ⟨sStar + R_adj (u - uStar), ?_, ?_⟩
    · rw [normalCone_image_linearMap Φ (hM hθM)]
      change LinearMap.adjoint Φ (sStar + R_adj (u - uStar)) ∈ normalCone Ω θ
      rw [map_add, adjoint_adjointRightInverse]
      change uStar + (u - uStar) ∈ normalCone Ω θ
      rwa [add_sub_cancel]
    · calc dist (sStar + R_adj (u - uStar)) sStar
          = ‖R_adj (u - uStar)‖ := by rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ ‖R_adj‖ * ‖u - uStar‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖R_adj‖ * dist u uStar := by rw [dist_eq_norm]
        _ ≤ C * dist u uStar := by gcongr; linarith
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hu_dist hC
        _ = ε := mul_div_cancel₀ _ hC.ne'

end LinearEmbeddingTransport

/-! ### Concrete non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private def nonnegOrthant2 : Set Vec2 := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

private def openAxisRay2 : Set Vec2 := {x | 0 < x 0 ∧ x 1 = 0}

private noncomputable def unitEdgePt2 : Vec2 := WithLp.toLp 2 ![(1 : ℝ), 0]

private lemma inner_vec2 (u v : Vec2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

private lemma convex_nonnegOrthant2 : Convex ℝ nonnegOrthant2 := by
  intro x hx y hy a b ha hb _
  refine ⟨?_, ?_⟩
  · change 0 ≤ a * x 0 + b * y 0; have := hx.1; have := hy.1; positivity
  · change 0 ≤ a * x 1 + b * y 1; have := hx.2; have := hy.2; positivity

private lemma normalCone_nonnegOrthant2_of_mem_ray {x : Vec2} (hx : x ∈ openAxisRay2) :
    normalCone nonnegOrthant2 x = {v : Vec2 | v 0 = 0 ∧ v 1 ≤ 0} := by
  have hxΩ : x ∈ nonnegOrthant2 := ⟨hx.1.le, hx.2.ge⟩
  ext v
  simp only [mem_normalCone_iff, mem_ofPred_eq, hxΩ, true_and]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hv0, hv1⟩ y hy ↦ ?_⟩
  · have h1 := h (WithLp.toLp 2 ![x 0 + 1, 0]) ⟨by simp; linarith [hx.1], by simp⟩
    have h2 := h (WithLp.toLp 2 ![x 0 / 2, 0]) ⟨by simp; linarith [hx.1], by simp⟩
    rw [inner_vec2] at h1 h2
    have h1' : v 0 ≤ 0 := by
      have : v 0 * ((x 0 + 1) - x 0) + v 1 * ((0 : ℝ) - x 1) ≤ 0 := h1
      rw [hx.2] at this; linarith
    have h2' : 0 ≤ v 0 := by
      have : v 0 * ((x 0 / 2) - x 0) + v 1 * ((0 : ℝ) - x 1) ≤ 0 := h2
      rw [hx.2] at this; nlinarith [hx.1]
    linarith
  · have h3 := h (WithLp.toLp 2 ![x 0, 1]) ⟨by simp [hx.1.le], by simp⟩
    rw [inner_vec2] at h3
    have : v 0 * (x 0 - x 0) + v 1 * ((1 : ℝ) - x 1) ≤ 0 := h3
    rw [hx.2] at this; linarith
  · rw [inner_vec2]
    change v 0 * (y 0 - x 0) + v 1 * (y 1 - x 1) ≤ 0
    rw [hv0, hx.2]
    have hy1 : 0 ≤ y 1 := hy.2
    nlinarith

private lemma span_normalCone_nonnegOrthant2_eq {x : Vec2} (hx : x ∈ openAxisRay2) :
    Submodule.span ℝ (normalCone nonnegOrthant2 x) =
      (Submodule.span ℝ ({unitEdgePt2} : Set Vec2))ᗮ := by
  rw [normalCone_nonnegOrthant2_of_mem_ray hx]
  ext v
  simp only [Submodule.mem_orthogonal, Submodule.mem_span_singleton]
  refine ⟨fun hv u hu ↦ ?_, fun hv ↦ ?_⟩
  · rcases hu with ⟨c, rfl⟩
    have hv0 : v 0 = 0 := by
      refine Submodule.span_induction (fun w hw ↦ hw.1) rfl
        (fun w₁ w₂ _ _ hw₁ hw₂ ↦ by change w₁ 0 + w₂ 0 = 0; rw [hw₁, hw₂, add_zero])
        (fun a w _ hw ↦ by change a * w 0 = 0; rw [hw, mul_zero]) hv
    rw [inner_vec2, hv0]
    change (c * 1) * 0 + (c * 0) * v 1 = 0
    ring
  · have h0 := hv unitEdgePt2 ⟨1, one_smul ℝ unitEdgePt2⟩
    rw [inner_vec2] at h0
    have hv0 : v 0 = 0 := by
      have : (1 : ℝ) * v 0 + (0 : ℝ) * v 1 = 0 := h0
      linarith
    by_cases hv1 : v 1 ≤ 0
    · exact Submodule.subset_span ⟨hv0, hv1⟩
    · have hneg : -v ∈ {w : Vec2 | w 0 = 0 ∧ w 1 ≤ 0} :=
        ⟨by change -v 0 = 0; rw [hv0, neg_zero], by change -v 1 ≤ 0; linarith⟩
      simpa using Submodule.neg_mem _ (Submodule.subset_span hneg)

private noncomputable def coordSplitVec2 : Vec2 ≃L[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  { toFun := fun x ↦ (fun _ ↦ x 0, fun _ ↦ x 1)
    invFun := fun p ↦ WithLp.toLp 2 ![p.1 0, p.2 0]
    left_inv := fun x ↦ by ext i; fin_cases i <;> simp
    right_inv := fun p ↦ Prod.ext (funext fun i ↦ by fin_cases i; simp)
      (funext fun i ↦ by fin_cases i; simp)
    map_add' := fun x y ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
    map_smul' := fun c x ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- **Positive non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)`, the extended-real indicator
of the nonnegative orthant `{x | 0 ≤ x 0 ∧ 0 ≤ x 1}` is partly smooth at `(1, 0)` relative to
the open coordinate ray `{x | 0 < x 0 ∧ x 1 = 0}`. -/
theorem isPartlySmoothAt_nonnegOrthant_edge_witness :
    IsPartlySmoothAt
      (erealIndicator {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1})
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 1 = 0}
      (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
  change IsPartlySmoothAt (erealIndicator nonnegOrthant2) openAxisRay2 unitEdgePt2
  have hx_mem : unitEdgePt2 ∈ openAxisRay2 := ⟨by simp [unitEdgePt2], by simp [unitEdgePt2]⟩
  have hsub_ray : openAxisRay2 ⊆ nonnegOrthant2 := fun _ ⟨hx0, hx1⟩ ↦ ⟨hx0.le, hx1.ge⟩
  rw [isPartlySmoothAt_erealIndicator_iff convex_nonnegOrthant2 hsub_ray hx_mem]
  let O : Set Vec2 := {x | 0 < x 0}
  have hO_open : IsOpen O :=
    isOpen_lt continuous_const (by fun_prop : Continuous fun x : Vec2 ↦ x 0)
  have hxO : unitEdgePt2 ∈ O := by simp [O, unitEdgePt2]
  have hinter : openAxisRay2 ∩ O = openAxisRay2 :=
    inter_eq_left.mpr fun _ ⟨hx0, _⟩ ↦ hx0
  let e : OpenPartialHomeomorph Vec2 ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    (coordSplitVec2.toHomeomorph.toOpenPartialHomeomorph).restrOpen O hO_open
  have he_src : e.source = O := by simp [e]
  have hslice : TauCeti.IsSliceChart e
      (Set.univ ×ˢ ({0} : Set (Fin 1 → ℝ))) (openAxisRay2 ∩ O) := by
    refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    rw [he_src] at hz
    change (0 < z 0 ∧ z 1 = 0) ∧ 0 < z 0 ↔
      ((fun _ : Fin 1 ↦ z 0), (fun _ : Fin 1 ↦ z 1)) ∈
        Set.univ ×ˢ ({0} : Set (Fin 1 → ℝ))
    simp only [mem_prod, mem_univ, mem_singleton_iff, funext_iff, Pi.zero_apply, forall_const,
      true_and]
    exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hz, h⟩, hz⟩⟩
  have he_smooth : ContMDiffOn 𝓘(ℝ, Vec2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) 2 e e.source := by
    rw [he_src]
    exact coordSplitVec2.contDiff.contMDiff.contMDiffOn
  have he_symm : ContMDiffOn 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) 𝓘(ℝ, Vec2) 2 e.symm e.target :=
    coordSplitVec2.symm.contDiff.contMDiff.contMDiffOn
  have hman : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Vec2) (2 : ℕ∞ω) 1 (openAxisRay2 ∩ O) :=
    Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin 1 → ℝ) (G := Fin 1 → ℝ)
      (by simp) (by simp) fun y hy ↦ ⟨e, by rw [he_src]; exact hy.2, hslice, he_smooth, he_symm⟩
  have htan : (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Vec2) openAxisRay2 unitEdgePt2 :
      Submodule ℝ Vec2) = Submodule.span ℝ ({unitEdgePt2} : Set Vec2) := by
    have hx_inter : unitEdgePt2 ∈ openAxisRay2 ∩ O := ⟨hx_mem, hxO⟩
    rw [← hinter, Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv (F := Fin 1 → ℝ)
      (G := Fin 1 → ℝ) (by norm_num) (by rw [he_src]; exact hxO) hx_inter
      hslice he_smooth he_symm]
    have hmf : mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) e unitEdgePt2 =
        coordSplitVec2.toContinuousLinearMap := by
      have heq : ∀ᶠ z in 𝓝 unitEdgePt2, e z = coordSplitVec2 z :=
        Filter.eventuallyEq_of_mem (hO_open.mem_nhds hxO) fun _ _ ↦ rfl
      rw [Filter.EventuallyEq.mfderiv_eq heq]
      ext (v : Vec2)
      exact DFunLike.congr_fun coordSplitVec2.toContinuousLinearMap.hasMFDerivAt.mfderiv v
    rw [hmf]
    ext (v : Vec2)
    change (coordSplitVec2 v).2 = 0 ↔ v ∈ Submodule.span ℝ ({unitEdgePt2} : Set Vec2)
    rw [Submodule.mem_span_singleton]
    refine ⟨fun hv ↦ ⟨v 0, ?_⟩, ?_⟩
    · have hv1 : v 1 = 0 := congrFun hv 0
      ext i; fin_cases i <;> simp [unitEdgePt2, hv1]
    · rintro ⟨c, rfl⟩
      funext i; fin_cases i; simp [unitEdgePt2, coordSplitVec2]
  refine ⟨⟨O, 1, hO_open, hxO, hman⟩, ?_, ?_⟩
  · rw [htan]
    exact span_normalCone_nonnegOrthant2_eq hx_mem
  · rw [isInnerSemicontinuousWithinAt_iff_metric]
    intro yStar hyStar ε hε
    refine ⟨1, zero_lt_one, fun x hxM _ ↦ ⟨yStar, ?_, by simpa using hε⟩⟩
    rw [normalCone_nonnegOrthant2_of_mem_ray hxM]
    rwa [normalCone_nonnegOrthant2_of_mem_ray hx_mem] at hyStar

/-- **Negative sharpness witness**: on `EuclideanSpace ℝ (Fin 2)`, the extended-real indicator
of the nonnegative orthant is *not* partly smooth at `(1, 0)` relative to the singleton `{(1, 0)}`,
because the normal cone spans a `1`-dimensional line whereas the normal space to the `0`-dimensional
singleton manifold is all of `ℝ²`. -/
theorem not_isPartlySmoothAt_nonnegOrthant_singleton_witness :
    ¬ IsPartlySmoothAt
      (erealIndicator {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1})
      ({WithLp.toLp 2 ![(1 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
  change ¬ IsPartlySmoothAt (erealIndicator nonnegOrthant2) ({unitEdgePt2} : Set Vec2) unitEdgePt2
  intro hps
  have hx_mem : unitEdgePt2 ∈ openAxisRay2 := ⟨by simp [unitEdgePt2], by simp [unitEdgePt2]⟩
  have hxΩ : unitEdgePt2 ∈ nonnegOrthant2 := ⟨hx_mem.1.le, hx_mem.2.ge⟩
  have hsharp := hps.vectorSpan_eq_normal
  have hbot : (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Vec2) ({unitEdgePt2} : Set Vec2)
      unitEdgePt2 : Submodule ℝ Vec2) = ⊥ :=
    Manifold.submanifoldTangentSubspace_singleton (r := 2) (by norm_num) unitEdgePt2
  rw [erealSubdifferential_erealIndicator_eq_normalCone,
    vectorSpan_eq_span_of_zero_mem (zero_mem_normalCone hxΩ),
    span_normalCone_nonnegOrthant2_eq hx_mem, hbot] at hsharp
  change Submodule.orthogonal (E := Vec2) (Submodule.span ℝ {unitEdgePt2}) =
    Submodule.orthogonal (E := Vec2) (⊥ : Submodule ℝ Vec2) at hsharp
  have hmem_top : unitEdgePt2 ∈ Submodule.orthogonal (E := Vec2) (⊥ : Submodule ℝ Vec2) :=
    (Submodule.mem_orthogonal (⊥ : Submodule ℝ Vec2) unitEdgePt2).mpr fun u hu ↦ by
      simp [(Submodule.mem_bot ℝ).mp hu]
  rw [← hsharp] at hmem_top
  have h0 := (Submodule.mem_orthogonal _ unitEdgePt2).mp hmem_top unitEdgePt2
    (Submodule.subset_span (mem_singleton unitEdgePt2))
  rw [inner_vec2] at h0
  simp [unitEdgePt2] at h0

end Witnesses

end Optimization
