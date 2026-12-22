module

public import PaperLib.AlgebraicTopology.PoincareDuality.IntersectionForm
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Sphere.Circle

/-!
# Topological Classification of Closed Connected One-Manifolds

Under standard Lean axioms, topological classification of closed connected `1`-manifolds (with no
smoothness,
Riemannian metric, or second-countability assumptions), together with homological recognition of
`Circle` among compact Hausdorff `1`-manifolds and sharpness counterexamples:

1. **Open-arc cover and closed connected `1`-manifold classification**:
   Following Gale's finite open-arc gluing proof, any two overlapping open embeddings
   `e₁, e₂ : ℝ → M` into a Hausdorff space `M` have union either equal to the range of a single
   open embedding `ℝ → M` or homeomorphic to `Circle`. By induction on the size of a finite open
   cover of a compact connected Hausdorff space `M` by open arcs, every compact connected Hausdorff
   space covered by open embeddings `ℝ → M`—and in particular every compact connected Hausdorff
   `[ChartedSpace ℝ M]`, every `[ChartedSpace E M]` with `Module.finrank ℝ E = 1`, and every
   `[ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]`—is homeomorphic to `Circle` (and to
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`).
2. **Integral homology `1`-sphere recognition**:
   For `1 ≤ d`, any topological space `X : Type` satisfying `IsHomologySphere ℤ d X` has trivial
   zeroth homotopy `Unique (ZerothHomotopy X)` and is therefore path-connected and connected.
   Consequently, every compact Hausdorff `1`-manifold `M : Type` with `IsHomologySphere ℤ 1 M`
   (without assuming connectedness in advance) is homeomorphic to `Circle`, yielding the equivalence
   `Nonempty (M ≃ₜ Circle) ↔ IsHomologySphere ℤ 1 M`.
3. **Positive witness and sharpness counterexamples**:
   `Circle` satisfies `IsHomologySphere R 1 Circle` for every commutative ring `R : Type`, whereas
   `ℝ` (non-compact) and `Circle ⊕ Circle` (disconnected) are Hausdorff `1`-manifolds not
   homeomorphic to `Circle`.

## Main declarations

* `TopologicalSpace.homeomorph_circle_of_compact_connected_openArcCover`: classification of
  compact connected Hausdorff spaces covered by open embeddings `ℝ → M`.
* `TopologicalSpace.homeomorph_circle_of_compact_connected_chart_real`: classification for
  `[ChartedSpace ℝ M]`.
* `TopologicalSpace.homeomorph_circle_of_compact_connected_finrank_one`: classification for
  `[ChartedSpace E M]` with `Module.finrank ℝ E = 1`.
* `TopologicalSpace.homeomorph_circle_of_compact_connected_oneManifold`: classification for
  `[ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]`.
* `TopologicalSpace.homeomorph_sphereOne_of_compact_connected_oneManifold`: Euclidean unit circle
  form of the classification theorem.
* `TopologicalSpace.connectedSpace_of_isHomologySphere`: connectedness of positive-dimensional
  integral homology spheres.
* `TopologicalSpace.homeomorph_circle_of_isHomologySphere_one`: recognition of `Circle` among
  compact Hausdorff `1`-manifolds by integral homology.
* `TopologicalSpace.homeomorph_circle_iff_isHomologySphere_one`: biconditional characterization of
  `Circle` among compact Hausdorff `1`-manifolds.
* `TopologicalSpace.isHomologySphere_circle`: positive witness that `Circle` is an `R`-homology
  `1`-sphere.
* `TopologicalSpace.not_nonempty_homeomorph_real_circle`,
  `TopologicalSpace.not_nonempty_homeomorph_sum_circle_circle`,
  `TopologicalSpace.not_isHomologySphere_sum_circle_circle`: sharpness counterexamples.

## References

* Alexander Lytchak, Koichi Nagano, Stephan Stadler, *CAT(0) 4-manifolds are Euclidean*,
  arXiv:2109.09438 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Module Set Topology

universe u v

namespace TopologicalSpace

/-! ### 1. Real Interval, Continuity, and Transition-Map Helpers -/

section ArcGluing

private lemma continuous_piecewise_le {X : Type*} [TopologicalSpace X]
    (c : ℝ) {f₁ f₂ : ℝ → X} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (heq : f₁ c = f₂ c) :
    Continuous (fun t ↦ if t ≤ c then f₁ t else f₂ t) := by
  have hc₁ : ContinuousOn (fun t ↦ if t ≤ c then f₁ t else f₂ t) (Iic c) :=
    h₁.continuousOn.congr fun _ (ht : _ ≤ c) ↦ ite_eq_left ht
  have hc₂ : ContinuousOn (fun t ↦ if t ≤ c then f₁ t else f₂ t) (Ici c) := by
    refine h₂.continuousOn.congr fun _ ht ↦ ?_
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [heq]
    · exact ite_eq_right fun hp ↦ absurd hp (not_le_of_gt hlt)
  rw [← continuousOn_univ, ← Iic_union_Ici (a := c)]
  exact hc₁.union_of_isClosed hc₂ isClosed_Iic isClosed_Ici

private lemma continuousOn_piecewise_Ioi {X : Type*} [TopologicalSpace X]
    {a c : ℝ} {f₁ f₂ : ℝ → X}
    (h₁ : ContinuousOn f₁ (Ioc a c)) (h₂ : ContinuousOn f₂ (Ici c)) (heq : f₁ c = f₂ c) :
    ContinuousOn (fun t ↦ if t ≤ c then f₁ t else f₂ t) (Ioi a) := by
  rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ]
  let s₁ : Set (Ioi a) := {t | (t : ℝ) ≤ c}
  let s₂ : Set (Ioi a) := {t | c ≤ (t : ℝ)}
  have hs1 : IsClosed s₁ := isClosed_Iic.preimage continuous_subtypeVal
  have hs2 : IsClosed s₂ := isClosed_Ici.preimage continuous_subtypeVal
  have huniv : s₁ ∪ s₂ = Set.univ := by
    ext t
    simpa [s₁, s₂] using le_total (t : ℝ) c
  have hc1 : ContinuousOn ((Ioi a).domRestrict fun t ↦ if t ≤ c then f₁ t else f₂ t) s₁ :=
    (h₁.comp continuous_subtypeVal.continuousOn fun t ht ↦ ⟨t.property, ht⟩).congr
      fun _ (ht : (_ : ℝ) ≤ c) ↦ ite_eq_left ht
  have hc2 : ContinuousOn ((Ioi a).domRestrict fun t ↦ if t ≤ c then f₁ t else f₂ t) s₂ := by
    refine (h₂.comp continuous_subtypeVal.continuousOn fun _ ht ↦ ht).congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le (show c ≤ (t : ℝ) from ht) with hct | hct
    · simp [Set.domRestrict_apply, ← hct, heq]
    · exact ite_eq_right fun hp ↦ absurd hp (not_le_of_gt hct)
  rw [← huniv]
  exact hc1.union_of_isClosed hc2 hs1 hs2

private lemma ordConnected_image_of_continuousOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : s.OrdConnected) (hf : ContinuousOn f s) : (f '' s).OrdConnected := by
  rw [ordConnected_iff]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab y hy
  rcases le_total a b with hab' | hba
  · exact image_mono (hs.out ha hb) (intermediate_value_Icc hab' (hf.mono (hs.out ha hb)) hy)
  · exact image_mono (hs.out hb ha) (intermediate_value_Icc' hba (hf.mono (hs.out hb ha)) hy)

private lemma eq_univ_of_ordConnected_not_bdd {s : Set ℝ}
    (ho : s.OrdConnected) (hnb : ¬ BddBelow s) (hna : ¬ BddAbove s) : s = Set.univ := by
  refine eq_univ_iff_forall.mpr fun y ↦ ?_
  obtain ⟨a, ha, hay⟩ := not_bddBelow_iff.mp hnb y
  obtain ⟨b, hb, hyb⟩ := not_bddAbove_iff.mp hna y
  exact ho.out ha hb ⟨hay.le, hyb.le⟩

private lemma eq_Iio_of_ordConnected_not_bddBelow_bddAbove {s : Set ℝ}
    (hne : s.Nonempty) (ho : s.OrdConnected) (hnb : ¬ BddBelow s) (hba : BddAbove s)
    (hnomax : ∀ y ∈ s, ∃ z ∈ s, y < z) : s = Set.Iio (sSup s) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, hyz⟩ := hnomax y hy
    exact lt_of_lt_of_le hyz (le_csSup hba hz)
  · intro hy
    obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup hne hy
    obtain ⟨x, hx, hxy⟩ := not_bddBelow_iff.mp hnb y
    exact ho.out hx hz ⟨hxy.le, hyz.le⟩

private def transMap {M : Type u} (e₁ e₂ : ℝ → M) : ℝ → ℝ :=
  fun t ↦ Function.invFun e₂ (e₁ t)

private lemma transMap_spec {M : Type u} {e₁ e₂ : ℝ → M} {t : ℝ}
    (ht : e₁ t ∈ Set.range e₂) : e₂ (transMap e₁ e₂ t) = e₁ t :=
  Function.invFun_eq ht

private lemma continuousAt_transMap {M : Type u} [TopologicalSpace M] {e₁ e₂ : ℝ → M}
    (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂) {t : ℝ}
    (ht : e₁ t ∈ Set.range e₂) : ContinuousAt (transMap e₁ e₂) t := by
  have hmem : e₁ ⁻¹' Set.range e₂ ∈ 𝓝 t :=
    (he₂.isOpen_range.preimage he₁.continuous).mem_nhds ht
  have hev : (e₂ ∘ transMap e₁ e₂) =ᶠ[𝓝 t] e₁ :=
    Filter.eventually_of_mem hmem fun _ hu ↦ transMap_spec hu
  exact he₂.toIsInducing.tendsto_nhds_iff.mpr (he₁.continuous.continuousAt.congr hev.symm)

private lemma continuousOn_transMap {M : Type u} [TopologicalSpace M] {e₁ e₂ : ℝ → M}
    (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂) :
    ContinuousOn (transMap e₁ e₂) (e₁ ⁻¹' Set.range e₂) :=
  fun _ ht ↦ (continuousAt_transMap he₁ he₂ ht).continuousWithinAt

private lemma injOn_transMap {M : Type u} [TopologicalSpace M] {e₁ e₂ : ℝ → M}
    (he₁ : IsOpenEmbedding e₁) : Set.InjOn (transMap e₁ e₂) (e₁ ⁻¹' Set.range e₂) := by
  intro t₁ ht₁ t₂ ht₂ h
  exact he₁.injective ((transMap_spec ht₁).symm.trans ((congrArg e₂ h).trans (transMap_spec ht₂)))

private lemma not_tendsto_transMap_of_notMem {M : Type u} [TopologicalSpace M] [T2Space M]
    {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    {a : ℝ} (ha : e₁ a ∉ Set.range e₂) {t : ℕ → ℝ}
    (ht_lim : Filter.Tendsto t Filter.atTop (𝓝 a))
    (htA : ∀ n, e₁ (t n) ∈ Set.range e₂) (s : ℝ) :
    ¬ Filter.Tendsto (fun n ↦ transMap e₁ e₂ (t n)) Filter.atTop (𝓝 s) := by
  intro hs_lim
  have h1 : Filter.Tendsto (fun n ↦ e₁ (t n)) Filter.atTop (𝓝 (e₁ a)) :=
    he₁.continuous.continuousAt.tendsto.comp ht_lim
  have h2 : Filter.Tendsto (fun n ↦ e₂ (transMap e₁ e₂ (t n))) Filter.atTop (𝓝 (e₂ s)) :=
    he₂.continuous.continuousAt.tendsto.comp hs_lim
  have h1' : Filter.Tendsto (fun n ↦ e₂ (transMap e₁ e₂ (t n))) Filter.atTop (𝓝 (e₁ a)) :=
    h1.congr' (Filter.Eventually.of_forall fun n ↦ (transMap_spec (htA n)).symm)
  exact ha ⟨s, tendsto_nhds_unique h2 h1'⟩

private lemma tendsto_add_div_nat {a b : ℝ} :
    Filter.Tendsto (fun n : ℕ ↦ a + (b - a) / ((n : ℝ) + 2)) Filter.atTop (𝓝 a) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.add h0

private lemma tendsto_sub_div_nat {a b : ℝ} :
    Filter.Tendsto (fun n : ℕ ↦ b - (b - a) / ((n : ℝ) + 2)) Filter.atTop (𝓝 b) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.sub h0

private lemma add_div_nat_mem_Ioo {a b : ℝ} (hab : a < b) (n : ℕ) :
    a + (b - a) / ((n : ℝ) + 2) ∈ Ioo a b := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
  refine ⟨lt_add_of_pos_right a (div_pos (sub_pos.mpr hab) hn), ?_⟩
  have hdiv : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) hn1
  linarith

private lemma sub_div_nat_mem_Ioo {a b : ℝ} (hab : a < b) (n : ℕ) :
    b - (b - a) / ((n : ℝ) + 2) ∈ Ioo a b := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
  have hdiv : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) hn1
  exact ⟨by linarith, sub_lt_self b (div_pos (sub_pos.mpr hab) hn)⟩

private lemma not_bddBelow_of_strictMonoOn_left_notMem {M : Type u} [TopologicalSpace M]
    [T2Space M] {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    {a b : ℝ} (hab : a < b) (hI : Ioo a b ⊆ e₁ ⁻¹' Set.range e₂)
    (ha : e₁ a ∉ Set.range e₂) (hm : StrictMonoOn (transMap e₁ e₂) (Ioo a b)) :
    ¬ BddBelow (transMap e₁ e₂ '' Ioo a b) := by
  intro hbdd
  let t : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 2)
  have ht_mem : ∀ n, t n ∈ Ioo a b := add_div_nat_mem_Ioo hab
  have ht_anti : Antitone t := fun m n hmn ↦ by dsimp [t]; gcongr
  have hft_anti : Antitone (fun n ↦ transMap e₁ e₂ (t n)) :=
    fun m n hmn ↦ hm.monotoneOn (ht_mem n) (ht_mem m) (ht_anti hmn)
  have hft_bdd : BddBelow (Set.range fun n ↦ transMap e₁ e₂ (t n)) :=
    hbdd.mono (Set.range_subset_iff.mpr fun n ↦ mem_image_of_mem _ (ht_mem n))
  exact not_tendsto_transMap_of_notMem he₁ he₂ ha tendsto_add_div_nat
    (fun n ↦ hI (ht_mem n)) (⨅ n, transMap e₁ e₂ (t n))
    (tendsto_atTop_ciInf hft_anti hft_bdd)

private lemma not_bddAbove_of_strictAntiOn_left_notMem {M : Type u} [TopologicalSpace M]
    [T2Space M] {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    {a b : ℝ} (hab : a < b) (hI : Ioo a b ⊆ e₁ ⁻¹' Set.range e₂)
    (ha : e₁ a ∉ Set.range e₂) (hm : StrictAntiOn (transMap e₁ e₂) (Ioo a b)) :
    ¬ BddAbove (transMap e₁ e₂ '' Ioo a b) := by
  intro hbdd
  let t : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 2)
  have ht_mem : ∀ n, t n ∈ Ioo a b := add_div_nat_mem_Ioo hab
  have ht_anti : Antitone t := fun m n hmn ↦ by dsimp [t]; gcongr
  have hft_mono : Monotone (fun n ↦ transMap e₁ e₂ (t n)) :=
    fun m n hmn ↦ hm.antitoneOn (ht_mem n) (ht_mem m) (ht_anti hmn)
  have hft_bdd : BddAbove (Set.range fun n ↦ transMap e₁ e₂ (t n)) :=
    hbdd.mono (Set.range_subset_iff.mpr fun n ↦ mem_image_of_mem _ (ht_mem n))
  exact not_tendsto_transMap_of_notMem he₁ he₂ ha tendsto_add_div_nat
    (fun n ↦ hI (ht_mem n)) (⨆ n, transMap e₁ e₂ (t n))
    (tendsto_atTop_ciSup hft_mono hft_bdd)

private lemma not_bddAbove_of_strictMonoOn_right_notMem {M : Type u} [TopologicalSpace M]
    [T2Space M] {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    {a b : ℝ} (hab : a < b) (hI : Ioo a b ⊆ e₁ ⁻¹' Set.range e₂)
    (hb : e₁ b ∉ Set.range e₂) (hm : StrictMonoOn (transMap e₁ e₂) (Ioo a b)) :
    ¬ BddAbove (transMap e₁ e₂ '' Ioo a b) := by
  intro hbdd
  let t : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 2)
  have ht_mem : ∀ n, t n ∈ Ioo a b := sub_div_nat_mem_Ioo hab
  have ht_mono : Monotone t := fun m n hmn ↦ by dsimp [t]; gcongr
  have hft_mono : Monotone (fun n ↦ transMap e₁ e₂ (t n)) :=
    fun m n hmn ↦ hm.monotoneOn (ht_mem m) (ht_mem n) (ht_mono hmn)
  have hft_bdd : BddAbove (Set.range fun n ↦ transMap e₁ e₂ (t n)) :=
    hbdd.mono (Set.range_subset_iff.mpr fun n ↦ mem_image_of_mem _ (ht_mem n))
  exact not_tendsto_transMap_of_notMem he₁ he₂ hb tendsto_sub_div_nat
    (fun n ↦ hI (ht_mem n)) (⨆ n, transMap e₁ e₂ (t n))
    (tendsto_atTop_ciSup hft_mono hft_bdd)

private lemma not_bddBelow_of_strictAntiOn_right_notMem {M : Type u} [TopologicalSpace M]
    [T2Space M] {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    {a b : ℝ} (hab : a < b) (hI : Ioo a b ⊆ e₁ ⁻¹' Set.range e₂)
    (hb : e₁ b ∉ Set.range e₂) (hm : StrictAntiOn (transMap e₁ e₂) (Ioo a b)) :
    ¬ BddBelow (transMap e₁ e₂ '' Ioo a b) := by
  intro hbdd
  let t : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 2)
  have ht_mem : ∀ n, t n ∈ Ioo a b := sub_div_nat_mem_Ioo hab
  have ht_mono : Monotone t := fun m n hmn ↦ by dsimp [t]; gcongr
  have hft_anti : Antitone (fun n ↦ transMap e₁ e₂ (t n)) :=
    fun m n hmn ↦ hm.antitoneOn (ht_mem m) (ht_mem n) (ht_mono hmn)
  have hft_bdd : BddBelow (Set.range fun n ↦ transMap e₁ e₂ (t n)) :=
    hbdd.mono (Set.range_subset_iff.mpr fun n ↦ mem_image_of_mem _ (ht_mem n))
  exact not_tendsto_transMap_of_notMem he₁ he₂ hb tendsto_sub_div_nat
    (fun n ↦ hI (ht_mem n)) (⨅ n, transMap e₁ e₂ (t n))
    (tendsto_atTop_ciInf hft_anti hft_bdd)

private lemma range_subset_of_Ioo_subset_endpoints_notMem {M : Type u} [TopologicalSpace M]
    [T2Space M] {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    {a b : ℝ} (hab : a < b) (hI : Ioo a b ⊆ e₁ ⁻¹' Set.range e₂)
    (ha : e₁ a ∉ Set.range e₂) (hb : e₁ b ∉ Set.range e₂) :
    Set.range e₂ ⊆ Set.range e₁ := by
  have hc : ContinuousOn (transMap e₁ e₂) (Ioo a b) :=
    (continuousOn_transMap he₁ he₂).mono hI
  have hi : Set.InjOn (transMap e₁ e₂) (Ioo a b) := (injOn_transMap he₁).mono hI
  have huniv : transMap e₁ e₂ '' Ioo a b = Set.univ := by
    refine eq_univ_of_ordConnected_not_bdd (ordConnected_image_of_continuousOn ordConnected_Ioo hc)
      ?_ ?_
    · rcases hc.strictMonoOn_of_injOn_Ioo hab hi with hm | hm
      · exact not_bddBelow_of_strictMonoOn_left_notMem he₁ he₂ hab hI ha hm
      · exact not_bddBelow_of_strictAntiOn_right_notMem he₁ he₂ hab hI hb hm
    · rcases hc.strictMonoOn_of_injOn_Ioo hab hi with hm | hm
      · exact not_bddAbove_of_strictMonoOn_right_notMem he₁ he₂ hab hI hb hm
      · exact not_bddAbove_of_strictAntiOn_left_notMem he₁ he₂ hab hI ha hm
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, ht, rfl⟩ := huniv ▸ Set.mem_univ s
  exact ⟨t, (transMap_spec (hI ht)).symm⟩

private lemma exists_mem_notMem_Ioi_of_lt_notMem_mem {M : Type u} [TopologicalSpace M]
    [T2Space M] {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    (hsub : ¬ Set.range e₂ ⊆ Set.range e₁) {c t₀ : ℝ} (hct : c < t₀)
    (hc : e₁ c ∉ Set.range e₂) (ht₀ : e₁ t₀ ∈ Set.range e₂) :
    ∃ a : ℝ, c ≤ a ∧ a < t₀ ∧ e₁ a ∉ Set.range e₂ ∧ Ioi a ⊆ e₁ ⁻¹' Set.range e₂ := by
  let S : Set ℝ := {x : ℝ | x ≤ t₀ ∧ e₁ x ∉ Set.range e₂}
  have hSne : S.Nonempty := ⟨c, hct.le, hc⟩
  have hSbdd : BddAbove S := ⟨t₀, fun _ hx ↦ hx.1⟩
  let a : ℝ := sSup S
  have hca : c ≤ a := le_csSup hSbdd ⟨hct.le, hc⟩
  have hat : a ≤ t₀ := csSup_le hSne fun _ hx ↦ hx.1
  have haA : e₁ a ∉ Set.range e₂ := by
    intro ha_mem
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp (he₂.isOpen_range.preimage he₁.continuous) a ha_mem
    have hle : ∀ x ∈ S, x ≤ a - δ := fun x hx ↦ by
      have hxa : x ≤ a := le_csSup hSbdd hx
      have hx2 : e₁ x ∉ Set.range e₂ := hx.2
      by_contra! hlt
      have hx_ball : x ∈ Metric.ball a δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      exact hx2 (hball hx_ball)
    linarith [csSup_le hSne hle]
  have hat_lt : a < t₀ := lt_of_le_of_ne hat fun h ↦ haA (h ▸ ht₀)
  have hIoc : Ioc a t₀ ⊆ e₁ ⁻¹' Set.range e₂ := fun t ⟨hat', htt'⟩ ↦ by
    by_contra ht_not
    exact absurd (le_csSup hSbdd ⟨htt', ht_not⟩) (not_le_of_gt hat')
  have hIoi : Ioi a ⊆ e₁ ⁻¹' Set.range e₂ := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨t_hi, hat_hi, ht_hi_not⟩ := hnot
    have htt_hi : t₀ < t_hi := by
      by_contra! hle
      exact ht_hi_not (hIoc ⟨hat_hi, hle⟩)
    let T : Set ℝ := {x : ℝ | t₀ ≤ x ∧ e₁ x ∉ Set.range e₂}
    have hTne : T.Nonempty := ⟨t_hi, htt_hi.le, ht_hi_not⟩
    have hTbdd : BddBelow T := ⟨t₀, fun _ hx ↦ hx.1⟩
    let b : ℝ := sInf T
    have htb : t₀ ≤ b := le_csInf hTne fun _ hx ↦ hx.1
    have hbA : e₁ b ∉ Set.range e₂ := by
      intro hb_mem
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.isOpen_iff.mp (he₂.isOpen_range.preimage he₁.continuous) b hb_mem
      have hle : ∀ x ∈ T, b + δ ≤ x := fun x hx ↦ by
        have hbx : b ≤ x := csInf_le hTbdd hx
        have hx2 : e₁ x ∉ Set.range e₂ := hx.2
        by_contra! hlt
        have hx_ball : x ∈ Metric.ball b δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        exact hx2 (hball hx_ball)
      linarith [le_csInf hTne hle]
    have htb_lt : t₀ < b := lt_of_le_of_ne htb fun h ↦ hbA (h ▸ ht₀)
    have hIoo : Ioo a b ⊆ e₁ ⁻¹' Set.range e₂ := fun t ⟨hat', htb'⟩ ↦ by
      rcases le_or_gt t t₀ with htt₀ | ht₀t
      · exact hIoc ⟨hat', htt₀⟩
      · by_contra ht_not
        exact absurd (csInf_le hTbdd ⟨ht₀t.le, ht_not⟩) (not_le_of_gt htb')
    exact hsub (range_subset_of_Ioo_subset_endpoints_notMem he₁ he₂
      (hat_lt.trans htb_lt) hIoo haA hbA)
  exact ⟨a, hca, hat_lt, haA, hIoi⟩

private lemma not_strictMonoOn_and_strictAntiOn_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hm : StrictMonoOn f (Ioo a b)) (ha : StrictAntiOn f (Ioo a b)) : False := by
  have hx : a + (b - a) / 3 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hy : a + 2 * (b - a) / 3 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hxy : a + (b - a) / 3 < a + 2 * (b - a) / 3 := by linarith
  exact absurd (hm hx hy hxy) (not_lt_of_gt (ha hx hy hxy))

private lemma strictMonoOn_or_strictAntiOn_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn f (Ioi a)) (hi : Set.InjOn f (Ioi a)) :
    StrictMonoOn f (Ioi a) ∨ StrictAntiOn f (Ioi a) := by
  have h12 : StrictMonoOn f (Ioo a (a + 2)) ∨ StrictAntiOn f (Ioo a (a + 2)) :=
    (hc.mono Ioo_subset_Ioi_self).strictMonoOn_of_injOn_Ioo (by linarith)
      (hi.mono Ioo_subset_Ioi_self)
  rcases h12 with hm | ha_m
  · left
    intro x hx y hy hxy
    let b := max (a + 2) (y + 1)
    have hab : a < b := lt_of_lt_of_le (by linarith : a < a + 2) (le_max_left _ _)
    have hx_b : x ∈ Ioo a b := ⟨hx, lt_of_lt_of_le hxy (by simp [b])⟩
    have hy_b : y ∈ Ioo a b := ⟨hy, by simp [b]⟩
    rcases (hc.mono Ioo_subset_Ioi_self).strictMonoOn_of_injOn_Ioo hab
        (hi.mono Ioo_subset_Ioi_self) with hm' | ha_m'
    · exact hm' hx_b hy_b hxy
    · exact (not_strictMonoOn_and_strictAntiOn_Ioo (by linarith : a < a + 2) hm
        (ha_m'.mono (Ioo_subset_Ioo_right (le_max_left _ _)))).elim
  · right
    intro x hx y hy hxy
    let b := max (a + 2) (y + 1)
    have hab : a < b := lt_of_lt_of_le (by linarith : a < a + 2) (le_max_left _ _)
    have hx_b : x ∈ Ioo a b := ⟨hx, lt_of_lt_of_le hxy (by simp [b])⟩
    have hy_b : y ∈ Ioo a b := ⟨hy, by simp [b]⟩
    rcases (hc.mono Ioo_subset_Ioi_self).strictMonoOn_of_injOn_Ioo hab
        (hi.mono Ioo_subset_Ioi_self) with hm' | ha_m'
    · exact (not_strictMonoOn_and_strictAntiOn_Ioo (by linarith : a < a + 2)
        (hm'.mono (Ioo_subset_Ioo_right (le_max_left _ _))) ha_m).elim
    · exact ha_m' hx_b hy_b hxy

private lemma image_Ioi_of_strictMonoOn {M : Type u} [TopologicalSpace M] [T2Space M]
    {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    {a : ℝ} (hI : Ioi a ⊆ e₁ ⁻¹' Set.range e₂) (ha : e₁ a ∉ Set.range e₂)
    (hsub : ¬ Set.range e₂ ⊆ Set.range e₁)
    (hm : StrictMonoOn (transMap e₁ e₂) (Ioi a)) :
    let d := sSup (transMap e₁ e₂ '' Ioi a)
    transMap e₁ e₂ '' Ioi a = Iio d ∧ e₂ d ∉ Set.range e₁ := by
  intro d
  have hne : (transMap e₁ e₂ '' Ioi a).Nonempty := ⟨transMap e₁ e₂ (a + 1), a + 1, by simp, rfl⟩
  have hord : (transMap e₁ e₂ '' Ioi a).OrdConnected :=
    ordConnected_image_of_continuousOn ordConnected_Ioi ((continuousOn_transMap he₁ he₂).mono hI)
  have hnb : ¬ BddBelow (transMap e₁ e₂ '' Ioi a) := fun hbdd ↦
    not_bddBelow_of_strictMonoOn_left_notMem he₁ he₂ (by linarith : a < a + 1)
      (Ioo_subset_Ioi_self.trans hI) ha (hm.mono Ioo_subset_Ioi_self)
      (hbdd.mono (image_mono Ioo_subset_Ioi_self))
  have hba : BddAbove (transMap e₁ e₂ '' Ioi a) := by
    by_contra hna
    have huniv : transMap e₁ e₂ '' Ioi a = Set.univ := eq_univ_of_ordConnected_not_bdd hord hnb hna
    apply hsub
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, ht, rfl⟩ := huniv ▸ Set.mem_univ s
    exact ⟨t, (transMap_spec (hI ht)).symm⟩
  have himg : transMap e₁ e₂ '' Ioi a = Iio d := by
    refine eq_Iio_of_ordConnected_not_bddBelow_bddAbove hne hord hnb hba ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨transMap e₁ e₂ (t + 1), ⟨t + 1, by simp at ht ⊢; linarith, rfl⟩,
      hm ht (by simp at ht ⊢; linarith) (by linarith)⟩
  refine ⟨himg, ?_⟩
  rintro ⟨t, ht_eq⟩
  have htA : t ∈ e₁ ⁻¹' Set.range e₂ := ⟨d, ht_eq.symm⟩
  have hdt : transMap e₁ e₂ t = d := he₂.injective ((transMap_spec htA).trans ht_eq)
  rcases lt_trichotomy t a with hta | rfl | hat
  · obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp (he₂.isOpen_range.preimage he₁.continuous) t htA
    let δ' := min δ (a - t)
    have hδ' : 0 < δ' := lt_min hδ (sub_pos.mpr hta)
    have hIoo_sub : Ioo (t - δ') (t + δ') ⊆ e₁ ⁻¹' Set.range e₂ := fun u hu ↦
      hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu.1, min_le_left δ (a - t)],
          by linarith [hu.2, min_le_left δ (a - t)]⟩)
    have hhc : ContinuousOn (transMap e₁ e₂) (Ioo (t - δ') (t + δ')) :=
      (continuousOn_transMap he₁ he₂).mono hIoo_sub
    have hhi : Set.InjOn (transMap e₁ e₂) (Ioo (t - δ') (t + δ')) :=
      (injOn_transMap he₁).mono hIoo_sub
    obtain ⟨t', ht'Ioo, ht'lt⟩ :
        ∃ t' ∈ Ioo (t - δ') (t + δ'), transMap e₁ e₂ t' < d := by
      rcases hhc.strictMonoOn_of_injOn_Ioo (by linarith) hhi with hm' | ha'
      · exact ⟨t - δ' / 2, ⟨by linarith, by linarith⟩,
          hdt ▸ hm' ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)⟩
      · exact ⟨t + δ' / 2, ⟨by linarith, by linarith⟩,
          hdt ▸ ha' ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)⟩
    have ht'a : t' < a := by linarith [ht'Ioo.2, min_le_right δ (a - t)]
    have ht'img : transMap e₁ e₂ t' ∈ transMap e₁ e₂ '' Ioi a := himg ▸ ht'lt
    obtain ⟨t'', ht'', ht''eq⟩ := ht'img
    have heq := injOn_transMap he₁ (hIoo_sub ht'Ioo) (hI ht'') ht''eq.symm
    have ht''a : a < t'' := ht''
    linarith
  · exact ha ⟨d, ht_eq.symm⟩
  · have hd_mem : d ∈ transMap e₁ e₂ '' Ioi a := ⟨t, hat, hdt⟩
    rw [himg] at hd_mem
    exact lt_irrefl d hd_mem

private lemma exists_isOpenEmbedding_union_of_ray {M : Type u} [TopologicalSpace M]
    {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    {a d : ℝ} (hI : Ioi a ⊆ e₁ ⁻¹' Set.range e₂) (hsub : e₁ ⁻¹' Set.range e₂ ⊆ Ioi a)
    (hm : StrictMonoOn (transMap e₁ e₂) (Ioi a))
    (himg : transMap e₁ e₂ '' Ioi a = Iio d) :
    ∃ e : ℝ → M, IsOpenEmbedding e ∧ Set.range e = Set.range e₁ ∪ Set.range e₂ := by
  let t₀ : ℝ := a + 1
  have ht₀ : t₀ ∈ Ioi a := by simp [t₀]
  let s₀ : ℝ := transMap e₁ e₂ t₀
  have hs₀d : s₀ < d := by
    have : s₀ ∈ transMap e₁ e₂ '' Ioi a := ⟨t₀, ht₀, rfl⟩
    rwa [himg] at this
  have he_eq : e₁ t₀ = e₂ s₀ := (transMap_spec (hI ht₀)).symm
  let e : ℝ → M := fun t ↦ if t ≤ t₀ then e₁ t else e₂ (s₀ + (t - t₀))
  have he_cont : Continuous e :=
    continuous_piecewise_le t₀ he₁.continuous
      (he₂.continuous.comp (continuous_const.add (continuous_id.sub continuous_const)))
      (by simpa using he_eq)
  have he_inj : Function.Injective e := by
    intro u₁ u₂ hu
    wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
    · exact (this hu.symm (le_of_not_ge hle)).symm
    by_cases h1 : u₁ ≤ t₀ <;> by_cases h2 : u₂ ≤ t₀
    · simp only [e, h1, ↓reduceIte, h2] at hu
      exact he₁.injective hu
    · simp only [e, h1, ↓reduceIte, h2] at hu
      have hu₁A : u₁ ∈ e₁ ⁻¹' Set.range e₂ := ⟨s₀ + (u₂ - t₀), hu.symm⟩
      have hu₁a : u₁ ∈ Ioi a := hsub hu₁A
      have hsu : transMap e₁ e₂ u₁ = s₀ + (u₂ - t₀) :=
        he₂.injective ((transMap_spec hu₁A).trans hu)
      have hslt : transMap e₁ e₂ t₀ < transMap e₁ e₂ u₁ := by
        change s₀ < transMap e₁ e₂ u₁
        linarith [not_le.mp h2]
      have htu : t₀ < u₁ := by
        by_contra! hle'
        rcases eq_or_lt_of_le hle' with rfl | hlt
        · exact lt_irrefl _ hslt
        · exact absurd (hm hu₁a ht₀ hlt) (not_lt_of_gt hslt)
      linarith
    · exfalso
      linarith
    · simp only [e, h1, ↓reduceIte, h2] at hu
      have := he₂.injective hu
      linarith
  have he_open : IsOpenMap e := by
    intro V hV
    let φ : ℝ → ℝ := fun t ↦ if t ≤ t₀ then transMap e₁ e₂ t else s₀ + (t - t₀)
    have hφ_cont : ContinuousOn φ (Ioi a) :=
      continuousOn_piecewise_Ioi
        ((continuousOn_transMap he₁ he₂).mono (Ioc_subset_Ioi_self.trans hI))
        (continuous_const.add (continuous_id.sub continuous_const)).continuousOn (by simp [s₀])
    have hφ_mono : StrictMonoOn φ (Ioi a) := by
      intro u₁ hu₁ u₂ hu₂ hu₁₂
      by_cases h1 : u₁ ≤ t₀ <;> by_cases h2 : u₂ ≤ t₀
      · simp only [φ, h1, ↓reduceIte, h2]
        exact hm hu₁ hu₂ hu₁₂
      · simp only [φ, h1, ↓reduceIte, h2]
        have hle : transMap e₁ e₂ u₁ ≤ s₀ := by
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact le_rfl
          · exact (hm hu₁ ht₀ hlt).le
        linarith [not_le.mp h2]
      · exfalso; linarith
      · simp only [φ, h1, ↓reduceIte, h2]
        linarith
    have he_eq_φ : ∀ t ∈ Ioi a, e t = e₂ (φ t) := fun t ht ↦ by
      by_cases hle : t ≤ t₀
      · simp only [e, φ, hle, ↓reduceIte]
        exact (transMap_spec (hI ht)).symm
      · simp only [e, φ, hle, ↓reduceIte]
    have hV1 : IsOpen (e '' (V ∩ Iio t₀)) := by
      have heq : e '' (V ∩ Iio t₀) = e₁ '' (V ∩ Iio t₀) := by
        ext x
        simp only [mem_image, mem_inter_iff, mem_Iio]
        constructor <;> rintro ⟨t, ⟨htV, htt₀⟩, rfl⟩
        · exact ⟨t, ⟨htV, htt₀⟩, by simp [e, htt₀.le]⟩
        · exact ⟨t, ⟨htV, htt₀⟩, by simp [e, htt₀.le]⟩
      rw [heq]
      exact he₁.isOpenMap _ (hV.inter isOpen_Iio)
    have hV2 : IsOpen (e '' (V ∩ Ioi t₀)) := by
      let ψ : ℝ ≃ₜ ℝ := (Homeomorph.subRight t₀).trans (Homeomorph.addLeft s₀)
      have hψ_emb : IsOpenEmbedding (e₂ ∘ ψ) := he₂.comp ψ.isOpenEmbedding
      have heq : e '' (V ∩ Ioi t₀) = (e₂ ∘ ψ) '' (V ∩ Ioi t₀) := by
        ext x
        simp only [mem_image, mem_inter_iff, mem_Ioi, Function.comp_apply, ψ,
          Homeomorph.trans_apply, Homeomorph.subRight_apply, Homeomorph.coe_addLeft]
        constructor <;> rintro ⟨t, ⟨htV, htt₀⟩, rfl⟩
        · exact ⟨t, ⟨htV, htt₀⟩, by simp [e, not_le_of_gt htt₀]⟩
        · exact ⟨t, ⟨htV, htt₀⟩, by simp [e, not_le_of_gt htt₀]⟩
      rw [heq]
      exact hψ_emb.isOpenMap _ (hV.inter isOpen_Ioi)
    by_cases ht₀V : t₀ ∈ V
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV t₀ ht₀V
      let δ' := min δ (1 / 2)
      have hδ' : 0 < δ' := lt_min hδ (by norm_num)
      have hsub_V : Ioo (t₀ - δ') (t₀ + δ') ⊆ V := fun t ht ↦
        hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [ht.1, min_le_left δ (1 / 2)],
            by linarith [ht.2, min_le_left δ (1 / 2)]⟩)
      have hsub_Ioi : Ioo (t₀ - δ') (t₀ + δ') ⊆ Ioi a := fun t ht ↦ by
        simp only [mem_Ioi, t₀] at ht ⊢
        linarith [ht.1, min_le_right δ (1 / 2)]
      have hV_union : V = (V ∩ Iio t₀) ∪ (V ∩ Ioi t₀) ∪ Ioo (t₀ - δ') (t₀ + δ') := by
        ext t
        simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
        constructor
        · intro htV
          rcases lt_trichotomy t t₀ with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨htV, hlt⟩)
          · exact Or.inr ⟨by linarith, by linarith⟩
          · exact Or.inl (Or.inr ⟨htV, hgt⟩)
        · rintro ((⟨htV, _⟩ | ⟨htV, _⟩) | htIoo)
          · exact htV
          · exact htV
          · exact hsub_V htIoo
      have hIoo_open : IsOpen (e '' Ioo (t₀ - δ') (t₀ + δ')) := by
        have heq_img : e '' Ioo (t₀ - δ') (t₀ + δ') =
            e₂ '' (φ '' Ioo (t₀ - δ') (t₀ + δ')) := by
          ext x
          simp only [mem_image]
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨φ t, ⟨t, ht, rfl⟩, (he_eq_φ t (hsub_Ioi ht)).symm⟩
          · rintro ⟨s, ⟨t, ht, rfl⟩, rfl⟩
            exact ⟨t, ht, he_eq_φ t (hsub_Ioi ht)⟩
        have hIcc_sub : Icc (t₀ - δ') (t₀ + δ') ⊆ Ioi a := fun t ht ↦ by
          simp only [mem_Icc, mem_Ioi, t₀] at ht ⊢
          linarith [ht.1, min_le_right δ (1 / 2)]
        have hφ_Ioo : φ '' Ioo (t₀ - δ') (t₀ + δ') = Ioo (φ (t₀ - δ')) (φ (t₀ + δ')) :=
          (hφ_cont.mono hIcc_sub).image_Ioo_of_strictMonoOn (by linarith) (hφ_mono.mono hIcc_sub)
        rw [heq_img, hφ_Ioo]
        exact he₂.isOpenMap _ isOpen_Ioo
      rw [hV_union, image_union, image_union]
      exact (hV1.union hV2).union hIoo_open
    · have hV_union : V = (V ∩ Iio t₀) ∪ (V ∩ Ioi t₀) := by
        ext t
        simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ioi]
        constructor
        · intro htV
          rcases lt_trichotomy t t₀ with hlt | rfl | hgt
          · exact Or.inl ⟨htV, hlt⟩
          · exact absurd htV ht₀V
          · exact Or.inr ⟨htV, hgt⟩
        · rintro (⟨htV, _⟩ | ⟨htV, _⟩) <;> exact htV
      rw [hV_union, image_union]
      exact hV1.union hV2
  have he_range : Set.range e = Set.range e₁ ∪ Set.range e₂ := by
    ext x
    simp only [mem_range, mem_union]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases hle : t ≤ t₀
      · exact Or.inl ⟨t, by simp [e, hle]⟩
      · exact Or.inr ⟨s₀ + (t - t₀), by simp [e, hle]⟩
    · rintro (⟨t, rfl⟩ | ⟨s, rfl⟩)
      · by_cases hle : t ≤ t₀
        · exact ⟨t, by simp [e, hle]⟩
        · have hta : t ∈ Ioi a := lt_of_lt_of_le (by simp [t₀] : a < t₀) (not_le.mp hle).le
          have hs_gt : s₀ < transMap e₁ e₂ t := hm ht₀ hta (not_le.mp hle)
          let u := t₀ + (transMap e₁ e₂ t - s₀)
          have hu_gt : ¬ u ≤ t₀ := by linarith
          refine ⟨u, ?_⟩
          simp only [e, hu_gt, ↓reduceIte]
          have : s₀ + (u - t₀) = transMap e₁ e₂ t := by ring
          rw [this, transMap_spec (hI hta)]
      · by_cases hs : s₀ ≤ s
        · let u := t₀ + (s - s₀)
          by_cases hu : u ≤ t₀
          · have hsu : s = s₀ := by linarith
            exact ⟨t₀, by simp [e, hsu, he_eq]⟩
          · refine ⟨u, ?_⟩
            simp only [e, hu, ↓reduceIte]
            have : s₀ + (u - t₀) = s := by ring
            rw [this]
        · have hsd : s ∈ Iio d := lt_trans (not_le.mp hs) hs₀d
          rw [← himg] at hsd
          obtain ⟨t, hta, rfl⟩ := hsd
          have ht_le : t ≤ t₀ := by
            by_contra! hgt
            exact absurd (hm ht₀ hta hgt) (not_lt.mpr (not_le.mp hs).le)
          refine ⟨t, ?_⟩
          simp only [e, ht_le, ↓reduceIte]
          exact (transMap_spec (hI hta)).symm
  exact ⟨e, IsOpenEmbedding.of_continuous_injective_isOpenMap he_cont he_inj he_open, he_range⟩

private lemma nonempty_circle_homeomorph_union_of_two_arcs {M : Type u} [TopologicalSpace M]
    [T2Space M] {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    {t₁ t₂ u₁ u₂ : ℝ} (ht₁₂ : t₁ < t₂) (hu₁₂ : u₁ < u₂)
    (heq₁ : e₁ t₁ = e₂ u₂) (heq₂ : e₁ t₂ = e₂ u₁)
    (hdisj : Disjoint (e₁ '' Ioo t₁ t₂) (e₂ '' Icc u₁ u₂))
    (hunion : Set.range e₁ ∪ Set.range e₂ = e₁ '' Icc t₁ t₂ ∪ e₂ '' Icc u₁ u₂) :
    Nonempty (Circle ≃ₜ ↥(Set.range e₁ ∪ Set.range e₂)) := by
  let f : ℝ → M := fun x ↦
    if x ≤ 1 / 2 then e₁ (t₁ + 2 * x * (t₂ - t₁)) else e₂ (u₁ + (2 * x - 1) * (u₂ - u₁))
  have hf_mid : e₁ (t₁ + 2 * (1 / 2 : ℝ) * (t₂ - t₁)) =
      e₂ (u₁ + (2 * (1 / 2 : ℝ) - 1) * (u₂ - u₁)) := by
    have h1 : t₁ + 2 * (1 / 2 : ℝ) * (t₂ - t₁) = t₂ := by ring
    have h2 : u₁ + (2 * (1 / 2 : ℝ) - 1) * (u₂ - u₁) = u₁ := by ring
    rw [h1, h2, heq₂]
  have hf_cont : Continuous f :=
    continuous_piecewise_le (1 / 2)
      (he₁.continuous.comp (continuous_const.add
        ((continuous_const.mul continuous_id).mul continuous_const)))
      (he₂.continuous.comp (continuous_const.add
        (((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const)))
      hf_mid
  have hf01 : f 0 = f 1 := by
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [f, h0, ↓reduceIte, h1]
    have hL : t₁ + 2 * (0 : ℝ) * (t₂ - t₁) = t₁ := by ring
    have hR : u₁ + (2 * (1 : ℝ) - 1) * (u₂ - u₁) = u₂ := by ring
    rw [hL, hR, heq₁]
  let g : AddCircle (1 : ℝ) → M := AddCircle.liftIco (1 : ℝ) 0 f
  have hg_cont : Continuous g :=
    AddCircle.liftIco_zero_continuous hf01 hf_cont.continuousOn
  have hg_inj : Function.Injective g := by
    intro z₁ z₂ hz
    obtain ⟨x₁, hx₁, rfl⟩ : ∃ x₁ ∈ Ico (0 : ℝ) 1, (x₁ : AddCircle (1 : ℝ)) = z₁ :=
      ⟨AddCircle.equivIco 1 0 z₁,
        ⟨(AddCircle.equivIco 1 0 z₁).property.1, by simpa using
            (AddCircle.equivIco 1 0 z₁).property.2⟩,
        (AddCircle.equivIco 1 0).symm_apply_apply z₁⟩
    obtain ⟨x₂, hx₂, rfl⟩ : ∃ x₂ ∈ Ico (0 : ℝ) 1, (x₂ : AddCircle (1 : ℝ)) = z₂ :=
      ⟨AddCircle.equivIco 1 0 z₂,
        ⟨(AddCircle.equivIco 1 0 z₂).property.1, by simpa using
            (AddCircle.equivIco 1 0 z₂).property.2⟩,
        (AddCircle.equivIco 1 0).symm_apply_apply z₂⟩
    dsimp [g] at hz
    rw [AddCircle.liftIco_zero_coe_apply hx₁, AddCircle.liftIco_zero_coe_apply hx₂] at hz
    suffices hx : x₁ = x₂ by rw [hx]
    have hmono : ∀ a b : ℝ, a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 → a ≤ b → f a = f b → a = b := by
      intro a b ha hb hab hfab
      by_cases h1 : a ≤ 1 / 2 <;> by_cases h2 : b ≤ 1 / 2
      · simp only [f, h1, ↓reduceIte, h2] at hfab
        have := he₁.injective hfab
        nlinarith
      · simp only [f, h1, ↓reduceIte, h2] at hfab
        exfalso
        let t := t₁ + 2 * a * (t₂ - t₁)
        let u := u₁ + (2 * b - 1) * (u₂ - u₁)
        have hu_Ioo : u ∈ Ioo u₁ u₂ := ⟨by nlinarith [not_le.mp h2], by nlinarith [hb.2]⟩
        have hu_Icc : u ∈ Icc u₁ u₂ := Ioo_subset_Icc_self hu_Ioo
        have ht_Icc : t ∈ Icc t₁ t₂ := ⟨by nlinarith [ha.1], by nlinarith⟩
        have ht_not_Ioo : t ∉ Ioo t₁ t₂ := fun ht_Ioo ↦
          Set.disjoint_left.mp hdisj ⟨t, ht_Ioo, rfl⟩ ⟨u, hu_Icc, hfab.symm⟩
        rcases eq_or_lt_of_le ht_Icc.1 with ht_eq | ht_gt
        · have he₂_eq : e₂ u₂ = e₂ u := by rw [← heq₁, ht_eq]; exact hfab
          have := he₂.injective he₂_eq
          linarith [hu_Ioo.2]
        · have ht_eq : t = t₂ := by
            by_contra hne
            exact ht_not_Ioo ⟨ht_gt, lt_of_le_of_ne ht_Icc.2 hne⟩
          have he₂_eq : e₂ u₁ = e₂ u := by rw [← heq₂, ← ht_eq, hfab]
          have := he₂.injective he₂_eq
          linarith [hu_Ioo.1]
      · exfalso
        linarith
      · simp only [f, h1, ↓reduceIte, h2] at hfab
        have := he₂.injective hfab
        nlinarith
    rcases le_total x₁ x₂ with h12 | h21
    · exact hmono x₁ x₂ hx₁ hx₂ h12 hz
    · exact (hmono x₂ x₁ hx₂ hx₁ h21 hz.symm).symm
  have hg_range : Set.range g = Set.range e₁ ∪ Set.range e₂ := by
    rw [hunion]
    ext y
    simp only [mem_range, mem_union, mem_image, mem_Icc]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0 : ℝ) 1, (x : AddCircle (1 : ℝ)) = z :=
        ⟨AddCircle.equivIco 1 0 z,
          ⟨(AddCircle.equivIco 1 0 z).property.1, by simpa using
              (AddCircle.equivIco 1 0 z).property.2⟩,
          (AddCircle.equivIco 1 0).symm_apply_apply z⟩
      dsimp [g]
      rw [AddCircle.liftIco_zero_coe_apply hx]
      by_cases hle : x ≤ 1 / 2
      · simp only [f, hle, ↓reduceIte]
        exact Or.inl ⟨t₁ + 2 * x * (t₂ - t₁), ⟨by nlinarith [hx.1], by nlinarith⟩, rfl⟩
      · simp only [f, hle, ↓reduceIte]
        exact Or.inr ⟨u₁ + (2 * x - 1) * (u₂ - u₁),
          ⟨by nlinarith [not_le.mp hle], by nlinarith [hx.2]⟩, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩)
      · let x := (t - t₁) / (2 * (t₂ - t₁))
        have hx_le : x ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith [ht.2]
        have hx_nonneg : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht.1) (by linarith)
        have hx_Ico : x ∈ Ico (0 : ℝ) 1 := ⟨hx_nonneg, by linarith⟩
        refine ⟨(x : AddCircle (1 : ℝ)), ?_⟩
        dsimp [g]
        rw [AddCircle.liftIco_zero_coe_apply hx_Ico]
        simp only [f, hx_le, ↓reduceIte]
        have harg : t₁ + 2 * x * (t₂ - t₁) = t := by
          dsimp [x]
          field_simp [sub_ne_zero.mpr ht₁₂.ne']
          ring
        rw [harg]
      · rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
        · refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
          change AddCircle.liftIco (1 : ℝ) 0 f ((0 : ℝ) : AddCircle (1 : ℝ)) = e₂ u
          rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, zero_lt_one⟩]
          have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
          simp only [f, h0, ↓reduceIte]
          have harg : t₁ + 2 * (0 : ℝ) * (t₂ - t₁) = t₁ := by ring
          rw [harg, heq₁]
        · let x := 1 / 2 + (u - u₁) / (2 * (u₂ - u₁))
          have hx_ge : 1 / 2 ≤ x := le_add_of_nonneg_right
            (div_nonneg (sub_nonneg.mpr hu.1) (by linarith))
          have hx_lt : x < 1 := by
            have hdiv : (u - u₁) / (2 * (u₂ - u₁)) < 1 / 2 :=
              (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
            dsimp [x]
            linarith
          have hx_Ico : x ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hx_lt⟩
          refine ⟨(x : AddCircle (1 : ℝ)), ?_⟩
          dsimp [g]
          rw [AddCircle.liftIco_zero_coe_apply hx_Ico]
          rcases eq_or_lt_of_le hx_ge with hx_eq | hx_gt
          · have hu_eq : u = u₁ := by
              have hdiv : (u - u₁) / (2 * (u₂ - u₁)) = 0 := by dsimp [x] at hx_eq; linarith
              rcases div_eq_zero_iff.mp hdiv with hnum | hden
              · linarith
              · exfalso; linarith
            subst hu_eq
            have hle : x ≤ 1 / 2 := hx_eq.symm.le
            simp only [f, hle, ↓reduceIte]
            have harg : t₁ + 2 * x * (t₂ - t₁) = t₂ := by rw [← hx_eq]; ring
            rw [harg, heq₂]
          · have hnot : ¬ (x ≤ 1 / 2) := not_le_of_gt hx_gt
            simp only [f, hnot, ↓reduceIte]
            have harg : u₁ + (2 * x - 1) * (u₂ - u₁) = u := by
              dsimp [x]
              field_simp [sub_ne_zero.mpr hu₁₂.ne']
              ring
            rw [harg]
  have hg_closed : IsClosedEmbedding g := hg_cont.isClosedEmbedding hg_inj
  exact ⟨(AddCircle.homeomorphCircle one_ne_zero).symm.trans
    (hg_closed.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hg_range))⟩

private lemma two_openArc_union_dichotomy_aux2 {M : Type u} [TopologicalSpace M] [T2Space M]
    {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    (hsub12 : ¬ Set.range e₁ ⊆ Set.range e₂) (hsub21 : ¬ Set.range e₂ ⊆ Set.range e₁)
    {a : ℝ} (hI : Ioi a ⊆ e₁ ⁻¹' Set.range e₂) (ha : e₁ a ∉ Set.range e₂)
    (hm : StrictMonoOn (transMap e₁ e₂) (Ioi a)) :
    (∃ e : ℝ → M, IsOpenEmbedding e ∧ Set.range e = Set.range e₁ ∪ Set.range e₂) ∨
      Nonempty (Circle ≃ₜ ↥(Set.range e₁ ∪ Set.range e₂)) := by
  let d := sSup (transMap e₁ e₂ '' Ioi a)
  obtain ⟨himg, hdB⟩ := image_Ioi_of_strictMonoOn he₁ he₂ hI ha hsub21 hm
  change transMap e₁ e₂ '' Ioi a = Iio d at himg
  by_cases hleft : ((e₁ ⁻¹' Set.range e₂) ∩ Iio a).Nonempty
  · right
    obtain ⟨t₁', ht₁'A, ht₁'a⟩ := hleft
    let s₁' := transMap e₁ e₂ t₁'
    have hs₁'B : e₂ s₁' ∈ Set.range e₁ := ⟨t₁', (transMap_spec ht₁'A).symm⟩
    have hds₁' : d < s₁' := by
      rcases lt_trichotomy s₁' d with hlt | heq_d | hgt
      · have hs₁'img : s₁' ∈ transMap e₁ e₂ '' Ioi a := himg ▸ hlt
        obtain ⟨t₃, ht₃, ht₃eq⟩ := hs₁'img
        have heq := injOn_transMap he₁ ht₁'A (hI ht₃) ht₃eq.symm
        have ht₁'a' : t₁' < a := ht₁'a
        have ht₃a' : a < t₃ := ht₃
        linarith
      · change e₂ d ∉ Set.range e₁ at hdB
        exact absurd (by rw [← heq_d]; exact hs₁'B) hdB
      · exact hgt
    obtain ⟨d', hdd', hd's₁', hd'B, hIoi_d'⟩ :=
      exists_mem_notMem_Ioi_of_lt_notMem_mem he₂ he₁ hsub12 hds₁' hdB hs₁'B
    have hlt_a : ∀ s ∈ Ioi d', transMap e₂ e₁ s < a := by
      intro s hs
      have hsB : s ∈ e₂ ⁻¹' Set.range e₁ := hIoi_d' hs
      have hds : d < s := lt_of_le_of_lt hdd' hs
      by_contra! has
      rcases eq_or_lt_of_le has with ha_eq | hat
      · exact ha ⟨s, (transMap_spec hsB).symm.trans (congrArg e₁ ha_eq.symm)⟩
      · have hs_img : s ∈ transMap e₁ e₂ '' Ioi a :=
          ⟨transMap e₂ e₁ s, hat,
            he₂.injective ((transMap_spec (hI hat)).trans (transMap_spec hsB))⟩
        rw [himg] at hs_img
        exact absurd hs_img (not_lt_of_gt hds)
    have hc_k : ContinuousOn (transMap e₂ e₁) (Ioi d') :=
      (continuousOn_transMap he₂ he₁).mono hIoi_d'
    have hi_k : Set.InjOn (transMap e₂ e₁) (Ioi d') := (injOn_transMap he₂).mono hIoi_d'
    have hm_k : StrictMonoOn (transMap e₂ e₁) (Ioi d') := by
      rcases strictMonoOn_or_strictAntiOn_Ioi hc_k hi_k with hmk | hak
      · exact hmk
      · exfalso
        have hnb := not_bddAbove_of_strictAntiOn_left_notMem he₂ he₁ (by linarith : d' < d' + 1)
          (Ioo_subset_Ioi_self.trans hIoi_d') hd'B (hak.mono Ioo_subset_Ioi_self)
        apply hnb
        refine ⟨a, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        exact (hlt_a s (Ioo_subset_Ioi_self hs)).le
    let a₀ := sSup (transMap e₂ e₁ '' Ioi d')
    obtain ⟨himg_k, ha₀A⟩ := image_Ioi_of_strictMonoOn he₂ he₁ hIoi_d' hd'B hsub12 hm_k
    change transMap e₂ e₁ '' Ioi d' = Iio a₀ at himg_k
    have ha₀a : a₀ ≤ a := by
      refine csSup_le ⟨transMap e₂ e₁ (d' + 1), d' + 1, by simp, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact (hlt_a s hs).le
    have hB_eq : e₂ ⁻¹' Set.range e₁ = Iio d ∪ Ioi d' := by
      ext s
      simp only [mem_preimage, mem_union, mem_Iio, mem_Ioi]
      constructor
      · intro hs
        rcases lt_trichotomy s d with hsd | rfl | hds
        · exact Or.inl hsd
        · exact absurd hs hdB
        · obtain ⟨d₁', hdd₁', hd₁'s, hd₁'B, hIoi_d₁'⟩ :=
            exists_mem_notMem_Ioi_of_lt_notMem_mem he₂ he₁ hsub12 hds hdB hs
          have hd'd₁' : d' = d₁' := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hd₁'B (hIoi_d' hlt)
            · exact hd'B (hIoi_d₁' hgt)
          exact Or.inr (hd'd₁' ▸ hd₁'s)
      · rintro (hsd | hd's)
        · have hsd' : s ∈ Iio d := hsd
          rw [← himg] at hsd'
          obtain ⟨t, ht, rfl⟩ := hsd'
          exact ⟨t, (transMap_spec (hI ht)).symm⟩
        · exact hIoi_d' hd's
    have hA_eq : e₁ ⁻¹' Set.range e₂ = Iio a₀ ∪ Ioi a := by
      ext t
      simp only [mem_preimage, mem_union, mem_Iio, mem_Ioi]
      constructor
      · intro ht
        have hsB : transMap e₁ e₂ t ∈ e₂ ⁻¹' Set.range e₁ := ⟨t, (transMap_spec ht).symm⟩
        rw [hB_eq] at hsB
        rcases hsB with hsd | hd's
        · rw [← himg] at hsd
          obtain ⟨t', ht', ht'eq⟩ := hsd
          exact Or.inr ((injOn_transMap he₁ ht (hI ht') ht'eq.symm) ▸ ht')
        · have ht_img : t ∈ transMap e₂ e₁ '' Ioi d' :=
            ⟨transMap e₁ e₂ t, hd's,
              he₁.injective ((transMap_spec (hIoi_d' hd's)).trans (transMap_spec ht))⟩
          rw [himg_k] at ht_img
          exact Or.inl ht_img
      · rintro (hta₀ | hat)
        · have hta₀' : t ∈ Iio a₀ := hta₀
          rw [← himg_k] at hta₀'
          obtain ⟨s, hs, rfl⟩ := hta₀'
          exact ⟨s, (transMap_spec (hIoi_d' hs)).symm⟩
        · exact hI hat
    have hm_left : StrictMonoOn (transMap e₁ e₂) (Iio a₀) := by
      intro x hx y hy hxy
      rw [← himg_k] at hx hy
      obtain ⟨sx, hsx, rfl⟩ := hx
      obtain ⟨sy, hsy, rfl⟩ := hy
      have hsxA : transMap e₂ e₁ sx ∈ e₁ ⁻¹' Set.range e₂ :=
        ⟨sx, (transMap_spec (hIoi_d' hsx)).symm⟩
      have hsyA : transMap e₂ e₁ sy ∈ e₁ ⁻¹' Set.range e₂ :=
        ⟨sy, (transMap_spec (hIoi_d' hsy)).symm⟩
      have hkx : transMap e₁ e₂ (transMap e₂ e₁ sx) = sx :=
        he₂.injective ((transMap_spec hsxA).trans (transMap_spec (hIoi_d' hsx)))
      have hky : transMap e₁ e₂ (transMap e₂ e₁ sy) = sy :=
        he₂.injective ((transMap_spec hsyA).trans (transMap_spec (hIoi_d' hsy)))
      rw [hkx, hky]
      by_contra! hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact lt_irrefl _ hxy
      · exact absurd (hm_k hsy hsx hlt) (not_lt_of_gt hxy)
    let t₁ := a₀ - 1
    let t₂ := a + 1
    let u₂ := transMap e₁ e₂ t₁
    let u₁ := transMap e₁ e₂ t₂
    have ht₁a₀ : t₁ < a₀ := by simp [t₁]
    have hat₂ : a < t₂ := by simp [t₂]
    have ht₁₂ : t₁ < t₂ := by linarith
    have ht₁A : t₁ ∈ e₁ ⁻¹' Set.range e₂ := by rw [hA_eq]; exact Or.inl ht₁a₀
    have ht₂A : t₂ ∈ e₁ ⁻¹' Set.range e₂ := by rw [hA_eq]; exact Or.inr hat₂
    have hu₁d : u₁ < d := by
      have : u₁ ∈ transMap e₁ e₂ '' Ioi a := ⟨t₂, hat₂, rfl⟩
      rwa [himg] at this
    have hd'u₂ : d' < u₂ := by
      have ht₁img : t₁ ∈ transMap e₂ e₁ '' Ioi d' := himg_k ▸ ht₁a₀
      obtain ⟨s, hs, hst₁⟩ := ht₁img
      have heq : u₂ = s :=
        he₂.injective ((transMap_spec ht₁A).trans
          ((congrArg e₁ hst₁.symm).trans (transMap_spec (hIoi_d' hs))))
      rwa [heq]
    have hu₁₂ : u₁ < u₂ := lt_of_lt_of_le hu₁d (le_trans hdd' hd'u₂.le)
    have heq₁ : e₁ t₁ = e₂ u₂ := (transMap_spec ht₁A).symm
    have heq₂ : e₁ t₂ = e₂ u₁ := (transMap_spec ht₂A).symm
    have hdisj : Disjoint (e₁ '' Ioo t₁ t₂) (e₂ '' Icc u₁ u₂) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, heq⟩
      have htA : t ∈ e₁ ⁻¹' Set.range e₂ := ⟨u, heq⟩
      have hut : transMap e₁ e₂ t = u := he₂.injective ((transMap_spec htA).trans heq.symm)
      rw [hA_eq] at htA
      rcases htA with hta₀ | hat
      · have hlt := hm_left ht₁a₀ hta₀ ht.1
        linarith [hu.2]
      · have hlt := hm hat hat₂ ht.2
        linarith [hu.1]
    have hunion : Set.range e₁ ∪ Set.range e₂ = e₁ '' Icc t₁ t₂ ∪ e₂ '' Icc u₁ u₂ := by
      ext x
      simp only [mem_union, mem_range, mem_image, mem_Icc]
      constructor
      · rintro (⟨t, rfl⟩ | ⟨u, rfl⟩)
        · rcases le_or_gt t₁ t with ht₁t | htt₁
          · rcases le_or_gt t t₂ with htt₂ | ht₂t
            · exact Or.inl ⟨t, ⟨ht₁t, htt₂⟩, rfl⟩
            · have hta : a < t := lt_trans hat₂ ht₂t
              have hu_gt : u₁ < transMap e₁ e₂ t := hm hat₂ hta ht₂t
              have hu_lt : transMap e₁ e₂ t < d := by
                have : transMap e₁ e₂ t ∈ transMap e₁ e₂ '' Ioi a := ⟨t, hta, rfl⟩
                rwa [himg] at this
              exact Or.inr ⟨transMap e₁ e₂ t,
                ⟨hu_gt.le, le_trans hu_lt.le (le_trans hdd' hd'u₂.le)⟩,
                transMap_spec (hI hta)⟩
          · have hta₀ : t < a₀ := lt_trans htt₁ ht₁a₀
            have htA : t ∈ e₁ ⁻¹' Set.range e₂ := by rw [hA_eq]; exact Or.inl hta₀
            have hu_lt : transMap e₁ e₂ t < u₂ := hm_left hta₀ ht₁a₀ htt₁
            have ht_img : t ∈ transMap e₂ e₁ '' Ioi d' := himg_k ▸ hta₀
            obtain ⟨s, hs, hst⟩ := ht_img
            have heq : transMap e₁ e₂ t = s :=
              he₂.injective ((transMap_spec htA).trans
                ((congrArg e₁ hst.symm).trans (transMap_spec (hIoi_d' hs))))
            have hu_gt : d' < transMap e₁ e₂ t := heq ▸ hs
            exact Or.inr ⟨transMap e₁ e₂ t,
              ⟨le_trans hu₁d.le (le_trans hdd' hu_gt.le), hu_lt.le⟩,
              transMap_spec htA⟩
        · rcases le_or_gt u₁ u with hu₁u | huu₁
          · rcases le_or_gt u u₂ with huu₂ | hu₂u
            · exact Or.inr ⟨u, ⟨hu₁u, huu₂⟩, rfl⟩
            · have hd'u : d' < u := lt_trans hd'u₂ hu₂u
              have ht₁_img : t₁ ∈ transMap e₂ e₁ '' Ioi d' := himg_k ▸ ht₁a₀
              obtain ⟨s₁, hs₁, hs₁t₁⟩ := ht₁_img
              have heq_s₁ : s₁ = u₂ :=
                he₂.injective ((transMap_spec (hIoi_d' hs₁)).symm.trans
                  ((congrArg e₁ hs₁t₁).trans heq₁))
              have hs₁u : s₁ < u := heq_s₁ ▸ hu₂u
              have ht_gt : t₁ < transMap e₂ e₁ u := hs₁t₁ ▸ hm_k hs₁ hd'u hs₁u
              have ht_lt : transMap e₂ e₁ u < a₀ := by
                have : transMap e₂ e₁ u ∈ transMap e₂ e₁ '' Ioi d' := ⟨u, hd'u, rfl⟩
                rwa [himg_k] at this
              exact Or.inl ⟨transMap e₂ e₁ u, ⟨ht_gt.le, le_trans ht_lt.le (le_trans ha₀a hat₂.le)⟩,
                transMap_spec (hIoi_d' hd'u)⟩
          · have hud : u < d := lt_trans huu₁ hu₁d
            have hu_img : u ∈ transMap e₁ e₂ '' Ioi a := himg ▸ hud
            obtain ⟨t, hta, rfl⟩ := hu_img
            have ht_lt : t < t₂ := by
              by_contra! hle
              rcases eq_or_lt_of_le hle with rfl | hgt
              · exact lt_irrefl _ huu₁
              · exact absurd (hm hat₂ hta hgt) (not_lt_of_gt huu₁)
            exact Or.inl ⟨t, ⟨le_trans ht₁a₀.le (le_trans ha₀a hta.le), ht_lt.le⟩,
              (transMap_spec (hI hta)).symm⟩
      · rintro (⟨t, _, rfl⟩ | ⟨u, _, rfl⟩)
        · exact Or.inl ⟨t, rfl⟩
        · exact Or.inr ⟨u, rfl⟩
    exact nonempty_circle_homeomorph_union_of_two_arcs he₁ he₂ ht₁₂ hu₁₂ heq₁ heq₂ hdisj hunion
  · left
    have hsub : e₁ ⁻¹' Set.range e₂ ⊆ Ioi a := by
      intro t ht
      rcases lt_trichotomy t a with hta | rfl | hat
      · exact absurd ⟨t, ht, hta⟩ hleft
      · exact absurd ht ha
      · exact hat
    exact exists_isOpenEmbedding_union_of_ray he₁ he₂ hI hsub hm himg

private lemma two_openArc_union_dichotomy_aux1 {M : Type u} [TopologicalSpace M] [T2Space M]
    {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    (hsub12 : ¬ Set.range e₁ ⊆ Set.range e₂) (hsub21 : ¬ Set.range e₂ ⊆ Set.range e₁)
    {c t₀ : ℝ} (hct : c < t₀) (hc : e₁ c ∉ Set.range e₂) (ht₀ : e₁ t₀ ∈ Set.range e₂) :
    (∃ e : ℝ → M, IsOpenEmbedding e ∧ Set.range e = Set.range e₁ ∪ Set.range e₂) ∨
      Nonempty (Circle ≃ₜ ↥(Set.range e₁ ∪ Set.range e₂)) := by
  obtain ⟨a, _, _, ha, hI⟩ :=
    exists_mem_notMem_Ioi_of_lt_notMem_mem he₁ he₂ hsub21 hct hc ht₀
  have hcont : ContinuousOn (transMap e₁ e₂) (Ioi a) :=
    (continuousOn_transMap he₁ he₂).mono hI
  have hinj : Set.InjOn (transMap e₁ e₂) (Ioi a) := (injOn_transMap he₁).mono hI
  rcases strictMonoOn_or_strictAntiOn_Ioi hcont hinj with hm | ha_m
  · exact two_openArc_union_dichotomy_aux2 he₁ he₂ hsub12 hsub21 hI ha hm
  · let e₂' : ℝ → M := e₂ ∘ Neg.neg
    have he₂' : IsOpenEmbedding e₂' := he₂.comp (Homeomorph.neg ℝ).isOpenEmbedding
    have hrange2' : Set.range e₂' = Set.range e₂ := by
      ext x
      simp only [e₂', mem_range, Function.comp_apply]
      exact ⟨fun ⟨s, hs⟩ ↦ ⟨-s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨-s, by simpa using hs⟩⟩
    have hI' : Ioi a ⊆ e₁ ⁻¹' Set.range e₂' := hrange2'.symm ▸ hI
    have ha' : e₁ a ∉ Set.range e₂' := hrange2'.symm ▸ ha
    have hsub12' : ¬ Set.range e₁ ⊆ Set.range e₂' := hrange2'.symm ▸ hsub12
    have hsub21' : ¬ Set.range e₂' ⊆ Set.range e₁ := hrange2'.symm ▸ hsub21
    have htrans' : ∀ t ∈ Ioi a, transMap e₁ e₂' t = - transMap e₁ e₂ t := fun t ht ↦ by
      apply he₂'.injective
      rw [transMap_spec (hI' ht)]
      simp [e₂', transMap_spec (hI ht)]
    have hm' : StrictMonoOn (transMap e₁ e₂') (Ioi a) := fun x hx y hy hxy ↦ by
      rw [htrans' x hx, htrans' y hy]
      exact neg_lt_neg (ha_m hx hy hxy)
    have hres := two_openArc_union_dichotomy_aux2 he₁ he₂' hsub12' hsub21' hI' ha' hm'
    rwa [hrange2'] at hres

private lemma two_openArc_union_dichotomy {M : Type u} [TopologicalSpace M] [T2Space M]
    {e₁ e₂ : ℝ → M} (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂)
    (hne : (Set.range e₁ ∩ Set.range e₂).Nonempty) :
    (∃ e : ℝ → M, IsOpenEmbedding e ∧ Set.range e = Set.range e₁ ∪ Set.range e₂) ∨
      Nonempty (Circle ≃ₜ ↥(Set.range e₁ ∪ Set.range e₂)) := by
  by_cases h12 : Set.range e₁ ⊆ Set.range e₂
  · exact Or.inl ⟨e₂, he₂, (union_eq_right.mpr h12).symm⟩
  · by_cases h21 : Set.range e₂ ⊆ Set.range e₁
    · exact Or.inl ⟨e₁, he₁, (union_eq_left.mpr h21).symm⟩
    · obtain ⟨x, ⟨t₀, rfl⟩, hx2⟩ := hne
      obtain ⟨c, hc⟩ : ∃ c, e₁ c ∉ Set.range e₂ := by
        by_contra! hall
        exact h12 (Set.range_subset_iff.mpr hall)
      have hne_ct : c ≠ t₀ := fun h ↦ hc (h ▸ hx2)
      rcases lt_or_gt_of_ne hne_ct with hct | htc
      · exact two_openArc_union_dichotomy_aux1 he₁ he₂ h12 h21 hct hc hx2
      · let e₁' : ℝ → M := e₁ ∘ Neg.neg
        have he₁' : IsOpenEmbedding e₁' := he₁.comp (Homeomorph.neg ℝ).isOpenEmbedding
        have hrange1' : Set.range e₁' = Set.range e₁ := by
          ext y
          simp only [e₁', mem_range, Function.comp_apply]
          exact ⟨fun ⟨s, hs⟩ ↦ ⟨-s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨-s, by simpa using hs⟩⟩
        have h12' : ¬ Set.range e₁' ⊆ Set.range e₂ := hrange1'.symm ▸ h12
        have h21' : ¬ Set.range e₂ ⊆ Set.range e₁' := hrange1'.symm ▸ h21
        have hct' : -c < -t₀ := neg_lt_neg htc
        have hc' : e₁' (-c) ∉ Set.range e₂ := by simpa [e₁'] using hc
        have ht₀' : e₁' (-t₀) ∈ Set.range e₂ := by simpa [e₁'] using hx2
        have hres := two_openArc_union_dichotomy_aux1 he₁' he₂ h12' h21' hct' hc' ht₀'
        rwa [hrange1'] at hres

end ArcGluing

/-! ### 2. Finite Open-Arc Cover Induction and Manifold Classification -/

section Classification

private lemma real_not_compactSpace : ¬ CompactSpace ℝ := by
  intro hc
  obtain ⟨M, hM⟩ := isCompact_univ (X := ℝ).bddAbove
  linarith [hM (Set.mem_univ (M + 1))]

private lemma homeomorph_circle_of_clopen_circle {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] {S : Set M} (hS_open : IsOpen S) (hS_ne : S.Nonempty)
    (eS : Circle ≃ₜ S) : Nonempty (M ≃ₜ Circle) := by
  have : CompactSpace S := eS.compactSpace
  have hS_closed : IsClosed S := isCompact_iff_compactSpace.mpr inferInstance |>.isClosed
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  exact ⟨((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr hS_univ).symm).trans eS.symm⟩

private lemma homeomorph_circle_of_fin_openArcCover {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] :
    ∀ (n : ℕ) (e : Fin n → (ℝ → M)),
      (∀ i, IsOpenEmbedding (e i)) → (⋃ i, Set.range (e i)) = Set.univ →
      Nonempty (M ≃ₜ Circle)
  | 0, _, _, hcov => by
    exfalso
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have hx : x ∈ Set.univ := Set.mem_univ x
    rw [← hcov] at hx
    simp at hx
  | 1, e, he, hcov => by
    exfalso
    have hsurj : Function.Surjective (e 0) := by
      rw [← Set.range_eq_univ, ← hcov]
      ext x
      simp
    have hhomeo : ℝ ≃ₜ M := (he 0).toHomeomorphOfSurjective hsurj
    have : CompactSpace ℝ := hhomeo.symm.compactSpace
    exact real_not_compactSpace inferInstance
  | m + 2, e, he, hcov => by
    let U₀ := Set.range (e 0)
    let W := ⋃ j : Fin (m + 1), Set.range (e j.succ)
    have hU₀_open : IsOpen U₀ := (he 0).isOpen_range
    have hW_open : IsOpen W := isOpen_iUnion fun j ↦ (he j.succ).isOpen_range
    have hU₀_ne : U₀.Nonempty := ⟨e 0 0, 0, rfl⟩
    have hW_ne : W.Nonempty := ⟨e (Fin.succ 0) 0, mem_iUnion.mpr ⟨0, 0, rfl⟩⟩
    have hUW_univ : U₀ ∪ W = Set.univ := by
      rw [← hcov]
      ext x
      simp only [U₀, W, mem_union, mem_iUnion, mem_range]
      constructor
      · rintro (⟨t, rfl⟩ | ⟨j, t, rfl⟩)
        · exact ⟨0, t, rfl⟩
        · exact ⟨j.succ, t, rfl⟩
      · rintro ⟨i, t, rfl⟩
        cases i using Fin.cases with
        | zero => exact Or.inl ⟨t, rfl⟩
        | succ j => exact Or.inr ⟨j, t, rfl⟩
    have hinter : (U₀ ∩ W).Nonempty := by
      by_contra hdisj_not
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hdisj_not
      have hU₀_closed : IsClosed U₀ := by
        have hcomp : U₀ᶜ = W := by
          ext x
          have hx : x ∈ U₀ ∪ W := hUW_univ ▸ Set.mem_univ x
          constructor
          · intro hxU
            rcases hx with hxU' | hxW
            · exact absurd hxU' hxU
            · exact hxW
          · intro hxW hxU
            exact Set.disjoint_left.mp hdisj_not hxU hxW
        rw [← isOpen_compl_iff, hcomp]
        exact hW_open
      have hU₀_univ : U₀ = Set.univ := IsClopen.eq_univ ⟨hU₀_closed, hU₀_open⟩ hU₀_ne
      obtain ⟨w, hwW⟩ := hW_ne
      exact Set.disjoint_left.mp hdisj_not (hU₀_univ ▸ Set.mem_univ w) hwW
    obtain ⟨x, hxU₀, hxW⟩ := hinter
    obtain ⟨j₀, hxj₀⟩ := mem_iUnion.mp hxW
    rcases two_openArc_union_dichotomy (he 0) (he j₀.succ) ⟨x, hxU₀, hxj₀⟩ with
      ⟨e', he', hrange'⟩ | hCircle
    · refine homeomorph_circle_of_fin_openArcCover (m + 1)
        (fun j ↦ if j = j₀ then e' else e j.succ) (fun j ↦ ?_) ?_
      · by_cases hj : j = j₀
        · simpa [hj] using he'
        · simpa [hj] using he j.succ
      · rw [← hcov]
        ext y
        simp only [mem_iUnion, mem_range]
        constructor
        · rintro ⟨j, t, rfl⟩
          by_cases hj : j = j₀
          · have hy : e' t ∈ Set.range e' := ⟨t, rfl⟩
            rw [hrange'] at hy
            rcases hy with ⟨s, hs⟩ | ⟨s, hs⟩
            · exact ⟨0, s, by simp [hj, hs]⟩
            · exact ⟨j₀.succ, s, by simp [hj, hs]⟩
          · exact ⟨j.succ, t, by simp [hj]⟩
        · rintro ⟨i, t, rfl⟩
          cases i using Fin.cases with
          | zero =>
            have hy : e 0 t ∈ Set.range e' := by rw [hrange']; exact Or.inl ⟨t, rfl⟩
            obtain ⟨s, hs⟩ := hy
            exact ⟨j₀, s, by simp [hs]⟩
          | succ j =>
            by_cases hj : j = j₀
            · subst hj
              have hy : e j.succ t ∈ Set.range e' := by rw [hrange']; exact Or.inr ⟨t, rfl⟩
              obtain ⟨s, hs⟩ := hy
              exact ⟨j, s, by simp [hs]⟩
            · exact ⟨j, t, by simp [hj]⟩
    · obtain ⟨eCircle⟩ := hCircle
      exact homeomorph_circle_of_clopen_circle ((he 0).isOpen_range.union (he j₀.succ).isOpen_range)
        ⟨e 0 0, Or.inl ⟨0, rfl⟩⟩ eCircle

/-- **Topological classification of compact connected Hausdorff spaces covered by open arcs**:
every compact connected Hausdorff space covered by images of open embeddings `ℝ → M` is
homeomorphic to `Circle`. -/
theorem homeomorph_circle_of_compact_connected_openArcCover
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hcov : ∀ x : M, ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e) :
    Nonempty (M ≃ₜ Circle) := by
  choose e he hx using hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (e x))
    (fun x ↦ (he x).isOpen_range) (fun x _ ↦ mem_iUnion.mpr ⟨x, hx x⟩)
  let eqv := s.equivFin
  refine homeomorph_circle_of_fin_openArcCover s.card (fun i ↦ e (eqv.symm i).val)
    (fun i ↦ he (eqv.symm i).val) ?_
  ext x
  simp only [mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨y, hy_mem, hy_range⟩ := mem_iUnion₂.mp (hs (Set.mem_univ x))
  refine ⟨eqv ⟨y, hy_mem⟩, ?_⟩
  simpa using hy_range

/-- **Topological classification of closed connected `1`-manifolds over any `1`-dimensional
normed space**: every compact connected Hausdorff topological manifold modelled on a real
normed space `E` with `Module.finrank ℝ E = 1` is homeomorphic to `Circle`. -/
theorem homeomorph_circle_of_compact_connected_finrank_one
    {E : Type v} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (hE : finrank ℝ E = 1) : Nonempty (M ≃ₜ Circle) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let eE : E ≃L[ℝ] ℝ :=
    (LinearEquiv.ofFinrankEq E ℝ (by rw [hE, finrank_self])).toContinuousLinearEquiv
  have he1_pos : 0 < ‖eE.symm 1‖ := norm_pos_iff.mpr (by simp)
  refine homeomorph_circle_of_compact_connected_openArcCover fun x ↦ ?_
  let φ := chartAt E x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x)
    (φ.map_source (mem_chart_source E x))
  let c := r / ‖eE.symm 1‖
  have hc : 0 < c := div_pos hr he1_pos
  let g : ℝ → E := fun t ↦ φ x + eE.symm (c * (orderIsoIooNegOneOne ℝ t : ℝ))
  have hg_emb : IsOpenEmbedding g :=
    (Homeomorph.addLeft (φ x)).isOpenEmbedding.comp
      (eE.symm.toHomeomorph.isOpenEmbedding.comp
        ((Homeomorph.mulLeft₀ c hc.ne').isOpenEmbedding.comp
          (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
            (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)))
  have hg_sub : Set.range g ⊆ φ.symm.source := by
    rintro _ ⟨t, rfl⟩
    rw [φ.symm_source]
    apply hball
    rw [Metric.mem_ball, dist_self_add_left]
    have ht_mem : (orderIsoIooNegOneOne ℝ t : ℝ) ∈ Ioo (-1 : ℝ) 1 :=
      (orderIsoIooNegOneOne ℝ t).property
    have habs : |(orderIsoIooNegOneOne ℝ t : ℝ)| < 1 := abs_lt.mpr ht_mem
    have hsmul : eE.symm (c * (orderIsoIooNegOneOne ℝ t : ℝ)) =
        (c * (orderIsoIooNegOneOne ℝ t : ℝ)) • eE.symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    calc
      c * |(orderIsoIooNegOneOne ℝ t : ℝ)| * ‖eE.symm 1‖
          < c * 1 * ‖eE.symm 1‖ := by gcongr
      _ = r := by dsimp [c]; field_simp [he1_pos.ne']
  let g_res : ℝ → φ.symm.source := Set.codRestrict g φ.symm.source fun t ↦ hg_sub ⟨t, rfl⟩
  have hg_res_emb : IsOpenEmbedding g_res :=
    (φ.symm.open_source.isOpenEmbedding_subtypeVal.of_comp_iff g_res).mp hg_emb
  refine ⟨(φ.symm.source.domRestrict φ.symm) ∘ g_res,
    φ.symm.isOpenEmbedding_restrict.comp hg_res_emb, ?_⟩
  refine ⟨(orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num⟩, ?_⟩
  simp only [Function.comp_apply, Set.domRestrict_apply, g_res, Set.val_codRestrict_apply, g]
  rw [OrderIso.apply_symm_apply]
  simp [φ.left_inv (mem_chart_source E x)]

/-- **Topological classification of closed connected `1`-manifolds modelled on `ℝ`**:
every compact connected Hausdorff topological space `M` with `[ChartedSpace ℝ M]` is
homeomorphic to `Circle`. -/
theorem homeomorph_circle_of_compact_connected_chart_real
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℝ M] : Nonempty (M ≃ₜ Circle) :=
  homeomorph_circle_of_compact_connected_finrank_one (E := ℝ) (Module.finrank_self ℝ)

/-- **Topological classification of closed connected `1`-manifolds**:
every compact connected Hausdorff topological `1`-manifold modelled on
`EuclideanSpace ℝ (Fin 1)` is homeomorphic to `Circle`. -/
theorem homeomorph_circle_of_compact_connected_oneManifold
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] : Nonempty (M ≃ₜ Circle) :=
  homeomorph_circle_of_compact_connected_finrank_one (E := EuclideanSpace ℝ (Fin 1))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))

/-- **Euclidean unit circle classification of closed connected `1`-manifolds**:
every compact connected Hausdorff topological `1`-manifold modelled on
`EuclideanSpace ℝ (Fin 1)` is homeomorphic to the Euclidean unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem homeomorph_sphereOne_of_compact_connected_oneManifold
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨e⟩ := homeomorph_circle_of_compact_connected_oneManifold (M := M)
  exact ⟨e.trans TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm⟩

end Classification

/-! ### 3. Homological Recognition and Sharpness Counterexamples -/

section HomologyRecognition

private lemma pathConnectedSpace_topCat_sphere_succ (m : ℕ) :
    PathConnectedSpace (TopCat.sphere.{0} (m + 1)) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 2))) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_cast
    omega
  have hpc : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    isPathConnected_sphere hrank 0 zero_le_one
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp hpc
  let e : TopCat.sphere.{0} (m + 1) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
    Homeomorph.ulift
  exact e.symm.pathConnectedSpace

/-- **Connectedness of positive-dimensional integral homology spheres**:
for `1 ≤ d`, every topological space `X : Type` satisfying `[IsHomologySphere ℤ d X]` is
connected (indeed path-connected). -/
theorem connectedSpace_of_isHomologySphere
    {X : Type} [TopologicalSpace X] {d : ℕ} (hd : 1 ≤ d) [hH : IsHomologySphere ℤ d X] :
    ConnectedSpace X := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have : PathConnectedSpace (TopCat.sphere.{0} (m + 1)) :=
    pathConnectedSpace_topCat_sphere_succ m
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (TopCat.sphere.{0} (m + 1)))
  have : Unique (ZerothHomotopy (TopCat.sphere.{0} (m + 1))) :=
    ⟨⟨ZerothHomotopy.mk p₀⟩, fun c ↦ by
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
      exact Quotient.sound ⟨PathConnectedSpace.somePath x p₀⟩⟩
  obtain ⟨e₀⟩ := hH.nonempty_linearEquiv 0
  let isoX : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) ≅
      ∐ (fun (_ : ZerothHomotopy (TopCat.of X)) ↦ ModuleCat.of ℤ ℤ) :=
    TopCat.singularHomology₀Iso (TopCat.of X) (ModuleCat.of ℤ ℤ)
  let isoS : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere.{0} (m + 1))) ≅ ModuleCat.of ℤ ℤ :=
    TopCat.singularHomology₀Iso (TopCat.sphere.{0} (m + 1)) (ModuleCat.of ℤ ℤ) ≪≫
      Limits.coproductUniqueIso _
  let e : ↥(∐ (fun (_ : ZerothHomotopy X) ↦ ModuleCat.of ℤ ℤ)) ≃ₗ[ℤ] ℤ :=
    (isoX.symm.toLinearEquiv.trans e₀).trans isoS.toLinearEquiv
  let C : ModuleCat.{0} ℤ := ∐ (fun (_ : ZerothHomotopy X) ↦ ModuleCat.of ℤ ℤ)
  have hne : Nonempty (ZerothHomotopy X) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hid : (𝟙 C : C ⟶ C) = 0 := Sigma.hom_ext _ _ fun c ↦ (hemp.false c).elim
    have hsub : Subsingleton C := ⟨fun a b ↦ by
      have ha : a = (𝟙 C : C ⟶ C) a := rfl
      have hb : b = (𝟙 C : C ⟶ C) b := rfl
      rw [ha, hb, hid]
      rfl⟩
    have hsubZ : Subsingleton ℤ := e.symm.toEquiv.subsingleton
    exact not_subsingleton ℤ hsubZ
  have hsub : Subsingleton (ZerothHomotopy X) := ⟨fun c₁ c₂ ↦ by
    by_contra hne_c
    let g : C := e.symm (1 : ℤ)
    let x : C := (Sigma.ι (fun _ : ZerothHomotopy X ↦ ModuleCat.of ℤ ℤ) c₁) (1 : ℤ)
    let y : C := (Sigma.ι (fun _ : ZerothHomotopy X ↦ ModuleCat.of ℤ ℤ) c₂) (1 : ℤ)
    let m₁ : ℤ := e x
    let m₂ : ℤ := e y
    have hx : x = m₁ • g := e.injective (by simp [m₁, g])
    have hy : y = m₂ • g := e.injective (by simp [m₂, g])
    let π₁ : C ⟶ ModuleCat.of ℤ ℤ :=
      Sigma.desc fun c ↦ if c = c₁ then 𝟙 (ModuleCat.of ℤ ℤ) else 0
    let π₂ : C ⟶ ModuleCat.of ℤ ℤ :=
      Sigma.desc fun c ↦ if c = c₂ then 𝟙 (ModuleCat.of ℤ ℤ) else 0
    have hπ₁x : π₁ x = (1 : ℤ) := by
      change (Sigma.ι (fun _ : ZerothHomotopy X ↦ ModuleCat.of ℤ ℤ) c₁ ≫ π₁) (1 : ℤ) = 1
      simp [π₁]
    have hπ₂x : π₂ x = (0 : ℤ) := by
      change (Sigma.ι (fun _ : ZerothHomotopy X ↦ ModuleCat.of ℤ ℤ) c₁ ≫ π₂) (1 : ℤ) = 0
      simp [π₂, hne_c]
    have hπ₂y : π₂ y = (1 : ℤ) := by
      change (Sigma.ι (fun _ : ZerothHomotopy X ↦ ModuleCat.of ℤ ℤ) c₂ ≫ π₂) (1 : ℤ) = 1
      simp [π₂]
    have hm₁_ne : m₁ ≠ 0 := by
      intro hm₁0
      rw [hx, hm₁0, zero_zsmul, map_zero] at hπ₁x
      exact zero_ne_one hπ₁x
    have hπ₂g : π₂ g = (0 : ℤ) := by
      rw [hx, map_zsmul, zsmul_eq_mul] at hπ₂x
      exact (mul_eq_zero.mp hπ₂x).resolve_left hm₁_ne
    rw [hy, map_zsmul, hπ₂g, smul_zero] at hπ₂y
    exact zero_ne_one hπ₂y⟩
  have : PathConnectedSpace X :=
    pathConnectedSpace_iff_zerothHomotopy.mpr ⟨hne, ⟨Subsingleton.elim⟩⟩
  exact PathConnectedSpace.connectedSpace

/-- Positive witness: `Circle` is an $R$-homology $1$-sphere over every commutative ring
`R : Type`. -/
instance isHomologySphere_circle (R : Type) [CommRing R] :
    IsHomologySphere R 1 Circle :=
  let e : Circle ≃ₜ TopCat.sphere.{0} 1 :=
    Homeomorph.ulift.symm.trans TauCeti.sphereOneHomeomorphCircle.symm
  (Homeomorph.isHomologySphere_iff R 1 e).mpr inferInstance

/-- **Integral homology `1`-sphere recognition**:
every compact Hausdorff topological `1`-manifold `M : Type` satisfying
`IsHomologySphere ℤ 1 M` (with no prior connectedness hypothesis) is homeomorphic to `Circle`. -/
theorem homeomorph_circle_of_isHomologySphere_one
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    (hH : IsHomologySphere ℤ 1 M) : Nonempty (M ≃ₜ Circle) :=
  have : ConnectedSpace M := connectedSpace_of_isHomologySphere le_rfl
  homeomorph_circle_of_compact_connected_oneManifold

/-- **Characterization of `Circle` as an integral homology `1`-sphere**:
for any compact Hausdorff topological `1`-manifold `M : Type`, `M` is homeomorphic to `Circle`
if and only if `M` is an integral homology `1`-sphere. -/
theorem homeomorph_circle_iff_isHomologySphere_one
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] :
    Nonempty (M ≃ₜ Circle) ↔ IsHomologySphere ℤ 1 M :=
  ⟨fun ⟨e⟩ ↦ (Homeomorph.isHomologySphere_iff ℤ 1 e).mpr inferInstance,
    homeomorph_circle_of_isHomologySphere_one⟩

/-- Sharpness counterexample (dropping compactness): `ℝ` is a connected Hausdorff
`1`-manifold (`ChartedSpace ℝ ℝ`) not homeomorphic to `Circle`. -/
theorem not_nonempty_homeomorph_real_circle : IsEmpty (ℝ ≃ₜ Circle) :=
  ⟨fun e ↦ real_not_compactSpace e.symm.compactSpace⟩

/-- Sharpness counterexample (dropping connectedness): `Circle ⊕ Circle` is a compact Hausdorff
`1`-manifold (`ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Circle ⊕ Circle)`) not homeomorphic to
`Circle`. -/
theorem not_nonempty_homeomorph_sum_circle_circle :
    IsEmpty ((Circle ⊕ Circle) ≃ₜ Circle) :=
  ⟨fun e ↦ by
    have : ConnectedSpace (Circle ⊕ Circle) :=
      e.symm.surjective.connectedSpace e.symm.continuous
    have hclopen : IsClopen (Set.range (Sum.inl : Circle → Circle ⊕ Circle)) :=
      ⟨isClosed_range_inl, isOpen_range_inl⟩
    have huniv : Set.range (Sum.inl : Circle → Circle ⊕ Circle) = Set.univ :=
      hclopen.eq_univ ⟨Sum.inl 1, 1, rfl⟩
    obtain ⟨z, hz⟩ : Sum.inr (1 : Circle) ∈ Set.range (Sum.inl : Circle → Circle ⊕ Circle) :=
      huniv ▸ Set.mem_univ _
    exact Sum.inl_ne_inr hz⟩

/-- Sharpness counterexample for homological recognition: `Circle ⊕ Circle` is a compact
Hausdorff `1`-manifold that is not an integral homology `1`-sphere. -/
theorem not_isHomologySphere_sum_circle_circle :
    ¬ IsHomologySphere ℤ 1 (Circle ⊕ Circle) := fun h ↦
  not_nonempty_homeomorph_sum_circle_circle.false
    (homeomorph_circle_of_isHomologySphere_one h).some

end HomologyRecognition

end TopologicalSpace
