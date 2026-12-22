module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import PaperLib.Topology.MetricSpace.Doubling

/-!
# Metric Bi-Lipschitz Distortion, Exhaustion Limits, Doubling Packing, and Infinite Graph Coloring

This module develops scale-invariant bi-Lipschitz distortion (`Metric.IsBiLipschitzDistortion`)
on pseudometric spaces, Tychonoff compactness limits for ball-exhaustion embeddings into proper
normed spaces, quantitative separated-set packing and permanence theorems for metric doubling
spaces (`Metric.IsDoublingWith`), and Tychonoff compactness colorings for arbitrary (possibly
uncountable) bounded-degree and degenerate graphs (`SimpleGraph`).

## Main declarations

- `Metric.IsBiLipschitzDistortion`, `Metric.isBiLipschitzDistortion_def`,
  `Metric.isBiLipschitzDistortion_iff`: scale-invariant bi-Lipschitz distortion predicate
  `∃ c > 0, ∀ x y, c * dist x y ≤ dist (f x) (f y) ≤ D * c * dist x y`.
- `Metric.IsBiLipschitzDistortion.mono`, `Metric.IsBiLipschitzDistortion.of_subsingleton`,
  `Metric.IsBiLipschitzDistortion.one_le`, `Metric.IsBiLipschitzDistortion.of_dist_bounds`,
  `Metric.isBiLipschitzDistortion_id`, `Isometry.isBiLipschitzDistortion`,
  `Metric.IsBiLipschitzDistortion.comp`, `Metric.IsBiLipschitzDistortion.restrict`,
  `Metric.IsBiLipschitzDistortion.restrict_congr`, `Equiv.isBiLipschitzDistortion_symm`,
  `Equiv.isBiLipschitzDistortion_symm_iff`: calculus of metric distortion.
- `BiLipschitzWith.isBiLipschitzDistortion`,
  `Metric.isBiLipschitzDistortion_iff_exists_biLipschitzWith`,
  `Metric.IsBiLipschitzDistortion.exists_biLipschitzWith`,
  `Metric.IsBiLipschitzDistortion.exists_antilipschitzWith`,
  `Metric.IsBiLipschitzDistortion.exists_lipschitzWith`,
  `Metric.IsBiLipschitzDistortion.uniformContinuous`,
  `Metric.IsBiLipschitzDistortion.continuous`,
  `Metric.IsBiLipschitzDistortion.injective`,
  `Metric.IsBiLipschitzDistortion.isEmbedding`: bridges to `BiLipschitzWith` and topology.
- `Metric.isBiLipschitzDistortion_smul_iff`, `Metric.isBiLipschitzDistortion_add_const_iff`,
  `Metric.IsBiLipschitzDistortion.exists_normalized`,
  `Metric.IsBiLipschitzDistortion.exists_one_lipschitz`: scaling, translation, and normed-space
  normalizations.
- `Metric.exists_biLipschitz_of_ball_exhaustion`,
  `Metric.exists_isBiLipschitzDistortion_of_closedBall_exhaustion`,
  `Metric.exists_isBiLipschitzDistortion_of_ball_exhaustion`: Tychonoff exhaustion limits into
  proper normed spaces.
- `Metric.IsDoublingWith.one_le`,
  `Metric.IsDoublingWith.finite_and_ncard_le_pow_of_lt_dist`,
  `Metric.IsDoublingWith.finite_and_ncard_le_pow_of_le_dist`,
  `Metric.IsDoublingWith.card_le_pow_of_lt_dist`,
  `Metric.IsDoublingWith.card_le_pow_of_le_dist`,
  `Metric.IsDoublingWith.subtype`,
  `Metric.IsDoublingWith.exists_finset_ball_cover`,
  `Metric.IsDoublingWith.of_forall_ball_cover`,
  `Metric.IsBiLipschitzDistortion.isDoublingWith`,
  `Metric.IsBiLipschitzDistortion.isDoubling`: quantitative packing bounds and doubling permanence.
- `SimpleGraph.colorable_iff_forall_induce_finset`,
  `SimpleGraph.IsSubgraphDegenerate.colorable`,
  `SimpleGraph.colorable_of_finite_degree_lt`,
  `SimpleGraph.colorable_of_neighborSet_finite_ncard_lt`: De Bruijn--Erdős compactness theorem
  and infinite bounded-degree / degenerate graph coloring.
- `Metric.isBiLipschitzDistortion_one_mul_two_real`,
  `Metric.isBiLipschitzDistortion_two_prod_stretch`,
  `Metric.not_isBiLipschitzDistortion_prod_stretch_of_lt_two`,
  `Metric.not_isBiLipschitzDistortion_sq_real`,
  `SimpleGraph.intUnitGraph_colorable_three`: nontrivial positive, sharp, and negative witnesses.

## References

* Konstantin Makarychev, Yury Makarychev, *A Union of Euclidean Metric Spaces is Euclidean*,
  arXiv:1602.08426 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped NNReal Topology

/-- Helper: if a net in a topological space is eventually in a closed set `S` and `g` is a cluster
point of the net, then `g ∈ S`. -/
private lemma mem_of_clusterPt_map_eventually {ι α : Type*} [TopologicalSpace α] {l : Filter ι}
    {φ : ι → α} {g : α} {S : Set α} (hS : IsClosed S) (hg : ClusterPt g (Filter.map φ l))
    (hevt : ∀ᶠ i in l, φ i ∈ S) : g ∈ S := by
  have hle : Filter.map φ l ≤ 𝓟 S := le_principal_iff.mpr hevt
  exact hS.closure_eq ▸ (hg.mono hle).mem_closure

/-! ### Metric Bi-Lipschitz Distortion -/

namespace Metric

section DistortionDefs

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map `f : X → Y` between pseudometric spaces has *bi-Lipschitz distortion at most `D`*
(`D : ℝ`) if there exists a positive scale factor `c > 0` such that
`c * dist x y ≤ dist (f x) (f y) ≤ D * c * dist x y` for all `x, y : X`. -/
def IsBiLipschitzDistortion (D : ℝ) (f : X → Y) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x y : X,
    c * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * c * dist x y

/-- Definitional unfolding of `Metric.IsBiLipschitzDistortion`. -/
theorem isBiLipschitzDistortion_def (D : ℝ) (f : X → Y) :
    IsBiLipschitzDistortion D f =
      (∃ c : ℝ, 0 < c ∧ ∀ x y : X,
        c * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * c * dist x y) :=
  rfl

/-- Scale-invariant distance characterization of `Metric.IsBiLipschitzDistortion`. -/
@[simp, grind =]
theorem isBiLipschitzDistortion_iff {D : ℝ} {f : X → Y} :
    IsBiLipschitzDistortion D f ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x y : X,
        c * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * c * dist x y :=
  Iff.rfl

/-- Monotonicity of `Metric.IsBiLipschitzDistortion` in the distortion bound `D`. -/
theorem IsBiLipschitzDistortion.mono {D₁ D₂ : ℝ} {f : X → Y}
    (hf : IsBiLipschitzDistortion D₁ f) (hD : D₁ ≤ D₂) : IsBiLipschitzDistortion D₂ f := by
  obtain ⟨c, hc, h⟩ := hf
  refine ⟨c, hc, fun x y ↦ ⟨(h x y).1, (h x y).2.trans ?_⟩⟩
  have hcx : 0 ≤ c * dist x y := mul_nonneg hc.le dist_nonneg
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hD hcx

/-- Every map out of a subsingleton pseudometric space has distortion at most `D` for any
`D : ℝ`. -/
theorem IsBiLipschitzDistortion.of_subsingleton [Subsingleton X] (D : ℝ) (f : X → Y) :
    IsBiLipschitzDistortion D f :=
  ⟨1, zero_lt_one, fun x y ↦ by simp [Subsingleton.elim x y]⟩

/-- Constructing `Metric.IsBiLipschitzDistortion D f` from explicit lower and upper distance
multipliers `a > 0` and `b` satisfying `b / a ≤ D`. -/
theorem IsBiLipschitzDistortion.of_dist_bounds {a b D : ℝ} {f : X → Y} (ha : 0 < a)
    (hba : b / a ≤ D)
    (h : ∀ x y : X, a * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ b * dist x y) :
    IsBiLipschitzDistortion D f := by
  have hb : b ≤ D * a := (div_le_iff₀ ha).mp hba
  refine ⟨a, ha, fun x y ↦ ⟨(h x y).1, (h x y).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right hb dist_nonneg

/-- The identity map on any pseudometric space has bi-Lipschitz distortion `1`. -/
theorem isBiLipschitzDistortion_id : IsBiLipschitzDistortion 1 (id : X → X) :=
  ⟨1, zero_lt_one, fun x y ↦ by simp⟩

/-- Every isometry between pseudometric spaces has bi-Lipschitz distortion `1`. -/
theorem _root_.Isometry.isBiLipschitzDistortion {f : X → Y} (hf : Isometry f) :
    IsBiLipschitzDistortion 1 f :=
  ⟨1, zero_lt_one, fun x y ↦ by simp [hf.dist_eq]⟩

/-- Restriction of a map with distortion at most `D` to any subset has distortion at most `D`. -/
theorem IsBiLipschitzDistortion.restrict {D : ℝ} {f : X → Y}
    (hf : IsBiLipschitzDistortion D f) (s : Set X) :
    IsBiLipschitzDistortion D (s.domRestrict f) := by
  obtain ⟨c, hc, h⟩ := hf
  exact ⟨c, hc, fun x y ↦ h x.val y.val⟩

/-- Subset congruence for `Metric.IsBiLipschitzDistortion`: if `f` and `g` agree on `s`, then
`s.domRestrict f` and `s.domRestrict g` have the same distortion bounds. -/
theorem IsBiLipschitzDistortion.restrict_congr {D : ℝ} {f g : X → Y} {s : Set X}
    (hf : IsBiLipschitzDistortion D (s.domRestrict f)) (heq : s.EqOn f g) :
    IsBiLipschitzDistortion D (s.domRestrict g) := by
  obtain ⟨c, hc, h⟩ := hf
  refine ⟨c, hc, fun x y ↦ ?_⟩
  simpa only [domRestrict_apply, heq x.property, heq y.property] using h x y

/-- Composition of maps with bi-Lipschitz distortions `D₁` and `D₂` has distortion at most
`D₁ * D₂`. -/
theorem IsBiLipschitzDistortion.comp {Z : Type*} [PseudoMetricSpace Z] {D₁ D₂ : ℝ}
    {f : X → Y} {g : Y → Z} (hg : IsBiLipschitzDistortion D₂ g)
    (hf : IsBiLipschitzDistortion D₁ f) : IsBiLipschitzDistortion (D₁ * D₂) (g ∘ f) := by
  obtain ⟨c₁, hc₁, h₁⟩ := hf
  obtain ⟨c₂, hc₂, h₂⟩ := hg
  refine ⟨c₂ * c₁, mul_pos hc₂ hc₁, fun x y ↦ ⟨?_, ?_⟩⟩
  · calc c₂ * c₁ * dist x y = c₂ * (c₁ * dist x y) := mul_assoc c₂ c₁ (dist x y)
      _ ≤ c₂ * dist (f x) (f y) := mul_le_mul_of_nonneg_left (h₁ x y).1 hc₂.le
      _ ≤ dist (g (f x)) (g (f y)) := (h₂ (f x) (f y)).1
  · rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
    · have hfy0 : dist (f x) (f y) = 0 :=
        le_antisymm (by simpa [← hd0] using (h₁ x y).2) dist_nonneg
      have hgfy0 : dist (g (f x)) (g (f y)) = 0 :=
        le_antisymm (by simpa [hfy0] using (h₂ (f x) (f y)).2) dist_nonneg
      simp [← hd0, hgfy0]
    · have hfpos : 0 < dist (f x) (f y) := lt_of_lt_of_le (mul_pos hc₁ hdpos) (h₁ x y).1
      have hD₂ : 0 ≤ D₂ := by
        have hle : c₂ * dist (f x) (f y) ≤ D₂ * c₂ * dist (f x) (f y) :=
          (h₂ (f x) (f y)).1.trans (h₂ (f x) (f y)).2
        nlinarith [mul_pos hc₂ hfpos]
      calc dist (g (f x)) (g (f y))
          ≤ D₂ * c₂ * dist (f x) (f y) := (h₂ (f x) (f y)).2
        _ ≤ D₂ * c₂ * (D₁ * c₁ * dist x y) :=
            mul_le_mul_of_nonneg_left (h₁ x y).2 (mul_nonneg hD₂ hc₂.le)
        _ = D₁ * D₂ * (c₂ * c₁) * dist x y := by ring

/-- Inverse symmetry of bi-Lipschitz distortion for bijections: if `e : X ≃ Y` has distortion at
most `D`, then `e.symm : Y ≃ X` has distortion at most `D`. -/
theorem _root_.Equiv.isBiLipschitzDistortion_symm {D : ℝ} {e : X ≃ Y}
    (he : IsBiLipschitzDistortion D e) : IsBiLipschitzDistortion D e.symm := by
  obtain ⟨c, hc, h⟩ := he
  by_cases hD : 0 < D
  · refine ⟨(D * c)⁻¹, inv_pos.mpr (mul_pos hD hc), fun y₁ y₂ ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := h (e.symm y₁) (e.symm y₂)
    simp only [Equiv.apply_symm_apply] at hlo hhi
    constructor
    · rw [inv_mul_le_iff₀ (mul_pos hD hc)]
      linarith
    · have hmul : D * (D * c)⁻¹ = c⁻¹ := by field_simp
      rw [hmul, le_inv_mul_iff₀ hc]
      linarith
  · push Not at hD
    refine ⟨1, zero_lt_one, fun y₁ y₂ ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := h (e.symm y₁) (e.symm y₂)
    simp only [Equiv.apply_symm_apply] at hlo hhi
    have hdX : dist (e.symm y₁) (e.symm y₂) = 0 := by
      have h1 : c * dist (e.symm y₁) (e.symm y₂) ≤ D * c * dist (e.symm y₁) (e.symm y₂) :=
        hlo.trans hhi
      have h2 : (1 - D) * (c * dist (e.symm y₁) (e.symm y₂)) ≤ 0 := by linarith
      have h3 : 0 < 1 - D := by linarith
      have h4 : c * dist (e.symm y₁) (e.symm y₂) ≤ 0 := nonpos_of_mul_nonpos_right h2 h3
      exact le_antisymm (nonpos_of_mul_nonpos_right h4 hc) dist_nonneg
    have hdY : dist y₁ y₂ = 0 := le_antisymm (by simpa [hdX] using hhi) dist_nonneg
    simp [hdX, hdY]

/-- A bijection `e : X ≃ Y` has inverse with bi-Lipschitz distortion at most `D` if and only if
`e` itself has bi-Lipschitz distortion at most `D`. -/
theorem _root_.Equiv.isBiLipschitzDistortion_symm_iff {D : ℝ} {e : X ≃ Y} :
    IsBiLipschitzDistortion D e.symm ↔ IsBiLipschitzDistortion D e :=
  ⟨fun h ↦ e.symm_symm ▸ e.symm.isBiLipschitzDistortion_symm h,
    e.isBiLipschitzDistortion_symm⟩

/-- On a nontrivial metric space, any map with bi-Lipschitz distortion at most `D` forces
`1 ≤ D`. -/
theorem IsBiLipschitzDistortion.one_le {M : Type*} [MetricSpace M] [Nontrivial M] {D : ℝ}
    {f : M → Y} (hf : IsBiLipschitzDistortion D f) : 1 ≤ D := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hle : c * dist x y ≤ D * c * dist x y := (h x y).1.trans (h x y).2
  have hcx : 0 < c * dist x y := mul_pos hc hd
  rw [mul_assoc] at hle
  exact le_of_mul_le_mul_right (by simpa using hle) hcx

end DistortionDefs

/-! ### Bridges to `BiLipschitzWith`, Lipschitz Continuity, and Topology -/

section BiLipschitzBridge

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Every `(K₁, K₂)`-bi-Lipschitz map between pseudometric spaces has bi-Lipschitz distortion at
most `K₁ * K₂`. -/
theorem _root_.BiLipschitzWith.isBiLipschitzDistortion {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hf : BiLipschitzWith K₁ K₂ f) :
    IsBiLipschitzDistortion ((K₁ * K₂ : ℝ≥0) : ℝ) f := by
  rw [biLipschitzWith_iff_dist] at hf
  by_cases hK₁ : K₁ = 0
  · refine ⟨1, zero_lt_one, fun x y ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hf x y
    have hdX : dist x y = 0 := le_antisymm (by simpa [hK₁] using h₁) dist_nonneg
    have hdY : dist (f x) (f y) = 0 := le_antisymm (by simpa [hdX] using h₂) dist_nonneg
    simp [hdX, hdY]
  · have hK₁pos : (0 : ℝ) < K₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK₁)
    refine ⟨(K₁ : ℝ)⁻¹, inv_pos.mpr hK₁pos, fun x y ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hf x y
    refine ⟨(inv_mul_le_iff₀ hK₁pos).mpr h₁, ?_⟩
    have hcoeff : ((K₁ * K₂ : ℝ≥0) : ℝ) * (K₁ : ℝ)⁻¹ = (K₂ : ℝ) := by
      push_cast
      field_simp
    rwa [hcoeff]

/-- Every map with bi-Lipschitz distortion at most `D` is `(K₁, K₂)`-bi-Lipschitz for explicit
`ℝ≥0` constants with `K₁ > 0` and `(K₁ * K₂ : ℝ) ≤ max D 0`. -/
theorem IsBiLipschitzDistortion.exists_biLipschitzWith {D : ℝ} {f : X → Y}
    (hf : IsBiLipschitzDistortion D f) :
    ∃ K₁ K₂ : ℝ≥0, 0 < K₁ ∧ ((K₁ * K₂ : ℝ≥0) : ℝ) ≤ max D 0 ∧ BiLipschitzWith K₁ K₂ f := by
  obtain ⟨c, hc, h⟩ := hf
  let K₁ : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  let K₂ : ℝ≥0 := ⟨max D 0 * c, mul_nonneg (le_max_right D 0) hc.le⟩
  refine ⟨K₁, K₂, NNReal.coe_pos.mp (inv_pos.mpr hc), ?_, biLipschitzWith_iff_dist.mpr fun x y ↦ ?_⟩
  · change c⁻¹ * (max D 0 * c) ≤ max D 0
    rw [show c⁻¹ * (max D 0 * c) = max D 0 by field_simp]
  · obtain ⟨hlo, hhi⟩ := h x y
    refine ⟨?_, ?_⟩
    · change dist x y ≤ c⁻¹ * dist (f x) (f y)
      exact (le_inv_mul_iff₀ hc).mpr hlo
    · change dist (f x) (f y) ≤ max D 0 * c * dist x y
      exact hhi.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left D 0) hc.le) dist_nonneg)

/-- For `0 ≤ D`, `Metric.IsBiLipschitzDistortion D f` holds if and only if `f` is
`(K₁, K₂)`-bi-Lipschitz for some `K₁, K₂ : ℝ≥0` with `K₁ * K₂ ≤ D`. -/
theorem isBiLipschitzDistortion_iff_exists_biLipschitzWith {D : ℝ} (hD : 0 ≤ D) {f : X → Y} :
    IsBiLipschitzDistortion D f ↔
      ∃ K₁ K₂ : ℝ≥0, ((K₁ * K₂ : ℝ≥0) : ℝ) ≤ D ∧ BiLipschitzWith K₁ K₂ f := by
  constructor
  · intro hf
    obtain ⟨K₁, K₂, -, hprod, hbl⟩ := hf.exists_biLipschitzWith
    rw [max_eq_left hD] at hprod
    exact ⟨K₁, K₂, hprod, hbl⟩
  · rintro ⟨K₁, K₂, hprod, hbl⟩
    exact hbl.isBiLipschitzDistortion.mono hprod

/-- Every map with finite bi-Lipschitz distortion is `K₁`-antilipschitz for some `K₁ : ℝ≥0`. -/
theorem IsBiLipschitzDistortion.exists_antilipschitzWith {D : ℝ} {f : X → Y}
    (hf : IsBiLipschitzDistortion D f) : ∃ K₁ : ℝ≥0, AntilipschitzWith K₁ f := by
  obtain ⟨K₁, _, -, -, hbl⟩ := hf.exists_biLipschitzWith
  exact ⟨K₁, hbl.antilipschitzWith⟩

/-- Every map with finite bi-Lipschitz distortion is `K₂`-Lipschitz for some `K₂ : ℝ≥0`. -/
theorem IsBiLipschitzDistortion.exists_lipschitzWith {D : ℝ} {f : X → Y}
    (hf : IsBiLipschitzDistortion D f) : ∃ K₂ : ℝ≥0, LipschitzWith K₂ f := by
  obtain ⟨_, K₂, -, -, hbl⟩ := hf.exists_biLipschitzWith
  exact ⟨K₂, hbl.lipschitzWith⟩

/-- Every map with finite bi-Lipschitz distortion is uniformly continuous. -/
theorem IsBiLipschitzDistortion.uniformContinuous {D : ℝ} {f : X → Y}
    (hf : IsBiLipschitzDistortion D f) : UniformContinuous f := by
  obtain ⟨_, hlip⟩ := hf.exists_lipschitzWith
  exact hlip.uniformContinuous

/-- Every map with finite bi-Lipschitz distortion is continuous. -/
theorem IsBiLipschitzDistortion.continuous {D : ℝ} {f : X → Y}
    (hf : IsBiLipschitzDistortion D f) : Continuous f :=
  hf.uniformContinuous.continuous

/-- Every map with finite bi-Lipschitz distortion out of a metric space is injective. -/
theorem IsBiLipschitzDistortion.injective {M : Type*} [MetricSpace M] {D : ℝ} {f : M → Y}
    (hf : IsBiLipschitzDistortion D f) : Injective f := by
  obtain ⟨_, hanti⟩ := hf.exists_antilipschitzWith
  exact hanti.injective

/-- Every map with finite bi-Lipschitz distortion out of a metric space is a topological
embedding. -/
theorem IsBiLipschitzDistortion.isEmbedding {M : Type*} [MetricSpace M] {D : ℝ} {f : M → Y}
    (hf : IsBiLipschitzDistortion D f) : Topology.IsEmbedding f := by
  obtain ⟨_, _, -, -, hbl⟩ := hf.exists_biLipschitzWith
  exact hbl.isEmbedding

end BiLipschitzBridge

/-! ### Scaling, Translation, and Normed-Space Normalization -/

section SeminormedTranslation

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Translating a map into a seminormed group preserves bi-Lipschitz distortion. -/
theorem isBiLipschitzDistortion_add_const_iff {D : ℝ} {f : X → E} (v : E) :
    IsBiLipschitzDistortion D (fun x ↦ f x + v) ↔ IsBiLipschitzDistortion D f := by
  simp only [isBiLipschitzDistortion_iff, dist_add_right]

end SeminormedTranslation

section NormedScaling

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonzero scalar multiplication preserves bi-Lipschitz distortion into a real normed space. -/
theorem isBiLipschitzDistortion_smul_iff {D a : ℝ} (ha : a ≠ 0) {f : X → E} :
    IsBiLipschitzDistortion D (fun x ↦ a • f x) ↔ IsBiLipschitzDistortion D f := by
  have hdist : ∀ x y : X, dist (a • f x) (a • f y) = |a| * dist (f x) (f y) := fun x y ↦ by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
  have habs : 0 < |a| := abs_pos.mpr ha
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c / |a|, div_pos hc habs, fun x y ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := h x y
    rw [hdist] at hlo hhi
    constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀ habs]
      linarith
    · rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ habs]
      linarith
  · rintro ⟨c, hc, h⟩
    refine ⟨|a| * c, mul_pos habs hc, fun x y ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := h x y
    rw [hdist]
    refine ⟨?_, ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlo habs.le
    · calc |a| * dist (f x) (f y)
          ≤ |a| * (D * c * dist x y) := mul_le_mul_of_nonneg_left hhi habs.le
        _ = D * (|a| * c) * dist x y := by ring

/-- Expanding normalization in a real normed space: any map `f : X → E` with distortion at most
`D` can be rescaled to a map `g : X → E` satisfying
`dist x y ≤ dist (g x) (g y) ≤ D * dist x y` for all `x, y : X`. -/
theorem IsBiLipschitzDistortion.exists_normalized {D : ℝ} {f : X → E}
    (hf : IsBiLipschitzDistortion D f) :
    ∃ g : X → E, ∀ x y : X, dist x y ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ D * dist x y := by
  obtain ⟨c, hc, h⟩ := hf
  refine ⟨fun x ↦ c⁻¹ • f x, fun x y ↦ ?_⟩
  have hdist : dist (c⁻¹ • f x) (c⁻¹ • f y) = c⁻¹ * dist (f x) (f y) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
      dist_eq_norm]
  obtain ⟨hlo, hhi⟩ := h x y
  rw [hdist]
  refine ⟨(le_inv_mul_iff₀ hc).mpr hlo, ?_⟩
  rw [inv_mul_le_iff₀ hc]
  linarith

/-- Contracting (`1`-Lipschitz) normalization in a real normed space: if `0 < D` and `f : X → E`
has distortion at most `D`, then `f` can be rescaled to a `1`-Lipschitz map `g : X → E`
satisfying `(1 / D) * dist x y ≤ dist (g x) (g y) ≤ dist x y` for all `x, y : X`. -/
theorem IsBiLipschitzDistortion.exists_one_lipschitz {D : ℝ} (hD : 0 < D) {f : X → E}
    (hf : IsBiLipschitzDistortion D f) :
    ∃ g : X → E, ∀ x y : X,
      (1 / D) * dist x y ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ dist x y := by
  obtain ⟨c, hc, h⟩ := hf
  have hDc : 0 < D * c := mul_pos hD hc
  refine ⟨fun x ↦ (D * c)⁻¹ • f x, fun x y ↦ ?_⟩
  have hdist : dist ((D * c)⁻¹ • f x) ((D * c)⁻¹ • f y) = (D * c)⁻¹ * dist (f x) (f y) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDc),
      dist_eq_norm]
  obtain ⟨hlo, hhi⟩ := h x y
  rw [hdist]
  refine ⟨?_, ?_⟩
  · rw [le_inv_mul_iff₀ hDc]
    have hlhs : D * c * (1 / D * dist x y) = c * dist x y := by field_simp
    linarith
  · rw [inv_mul_le_iff₀ hDc]
    linarith

end NormedScaling

/-! ### Tychonoff Compactness Exhaustion Limits -/

section Exhaustion

/-- Exhaustion limit for bi-Lipschitz maps into a proper normed group: if for every `n : ℕ` there
exists a map `f : X → E` satisfying `c * dist x y ≤ dist (f x) (f y) ≤ L * dist x y` on
`closedBall x₀ n` (with `0 ≤ L`), then there exists a global map `g : X → E` with `g x₀ = 0`
satisfying the same bounds everywhere on `X`. -/
theorem exists_biLipschitz_of_ball_exhaustion {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [ProperSpace E] (x₀ : X) {c L : ℝ} (hL : 0 ≤ L)
    (h : ∀ n : ℕ, ∃ f : X → E,
      ∀ x ∈ closedBall x₀ (n : ℝ), ∀ y ∈ closedBall x₀ (n : ℝ),
        c * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y) :
    ∃ g : X → E, g x₀ = 0 ∧
      ∀ x y : X, c * dist x y ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ L * dist x y := by
  classical
  choose f hf using h
  let φ : ℕ → X → E := fun n x ↦ if x ∈ closedBall x₀ (n : ℝ) then f n x - f n x₀ else 0
  let K : Set (X → E) := Set.univ.pi fun x ↦ closedBall (0 : E) (L * dist x x₀)
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun x ↦ isCompact_closedBall (0 : E) (L * dist x x₀)
  have hφ_mem : ∀ n : ℕ, φ n ∈ K := by
    intro n x _
    change dist (φ n x) 0 ≤ L * dist x x₀
    by_cases hx : x ∈ closedBall x₀ (n : ℝ)
    · have hx₀ : x₀ ∈ closedBall x₀ (n : ℝ) := by simp
      simp only [φ, hx, ↓reduceIte, dist_zero_right, ← dist_eq_norm]
      exact (hf n x hx x₀ hx₀).2
    · simp only [φ, hx, ↓reduceIte, dist_self]
      exact mul_nonneg hL dist_nonneg
  have hle : Filter.map φ atTop ≤ 𝓟 K :=
    le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hφ_mem))
  obtain ⟨g, -, hg⟩ := hK_compact.exists_clusterPt hle
  refine ⟨g, ?_, fun x y ↦ ?_⟩
  · have hS₀ : IsClosed {ψ : X → E | ψ x₀ = 0} :=
      isClosed_eq (continuous_apply x₀) continuous_const
    have hevt₀ : ∀ᶠ n in atTop, φ n ∈ {ψ : X → E | ψ x₀ = 0} :=
      Filter.Eventually.of_forall fun n ↦ by simp [φ]
    exact mem_of_clusterPt_map_eventually hS₀ hg hevt₀
  · let S : Set (X → E) :=
      {ψ : X → E | c * dist x y ≤ dist (ψ x) (ψ y) ∧ dist (ψ x) (ψ y) ≤ L * dist x y}
    have hcont : Continuous (fun ψ : X → E ↦ dist (ψ x) (ψ y)) :=
      (continuous_apply x).dist (continuous_apply y)
    have hS : IsClosed S :=
      (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    obtain ⟨N, hN⟩ := exists_nat_ge (max (dist x x₀) (dist y x₀))
    have hevt : ∀ᶠ n in atTop, φ n ∈ S := by
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hx : x ∈ closedBall x₀ (n : ℝ) :=
        (le_max_left _ _).trans (hN.trans (Nat.cast_le.mpr hn))
      have hy : y ∈ closedBall x₀ (n : ℝ) :=
        (le_max_right _ _).trans (hN.trans (Nat.cast_le.mpr hn))
      simp only [S, mem_ofPred_eq, φ, hx, hy, ↓reduceIte, dist_sub_right]
      exact hf n x hx y hy
    exact mem_of_clusterPt_map_eventually hS hg hevt

/-- Exhaustion limit for `Metric.IsBiLipschitzDistortion` over closed balls of natural-number
radii into a proper real normed space. -/
theorem exists_isBiLipschitzDistortion_of_closedBall_exhaustion {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (x₀ : X) {D : ℝ}
    (h : ∀ n : ℕ, ∃ f : closedBall x₀ (n : ℝ) → E, IsBiLipschitzDistortion D f) :
    ∃ g : X → E, g x₀ = 0 ∧ IsBiLipschitzDistortion D g := by
  classical
  by_cases hD : 0 ≤ D
  · have hexh : ∀ n : ℕ, ∃ f : X → E,
        ∀ x ∈ closedBall x₀ (n : ℝ), ∀ y ∈ closedBall x₀ (n : ℝ),
          1 * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * dist x y := by
      intro n
      obtain ⟨fn, hfn⟩ := h n
      obtain ⟨gn, hgn⟩ := hfn.exists_normalized
      refine ⟨fun x ↦ if hx : x ∈ closedBall x₀ (n : ℝ) then gn ⟨x, hx⟩ else 0,
        fun x hx y hy ↦ ?_⟩
      simpa [hx, hy, Subtype.dist_eq] using hgn ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨g, hg0, hg⟩ := exists_biLipschitz_of_ball_exhaustion x₀ hD hexh
    exact ⟨g, hg0, ⟨1, zero_lt_one, fun x y ↦ by simpa using hg x y⟩⟩
  · push Not at hD
    refine ⟨fun _ ↦ 0, rfl, ⟨1, zero_lt_one, fun x y ↦ ?_⟩⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (max (dist x x₀) (dist y x₀))
    have hx : x ∈ closedBall x₀ (N : ℝ) := (le_max_left _ _).trans hN
    have hy : y ∈ closedBall x₀ (N : ℝ) := (le_max_right _ _).trans hN
    obtain ⟨f, c, hc, hf⟩ := h N
    obtain ⟨hlo, hhi⟩ := hf ⟨x, hx⟩ ⟨y, hy⟩
    have hle : c * dist x y ≤ D * c * dist x y := hlo.trans hhi
    have hd : dist x y = 0 := by
      have h1 : (1 - D) * (c * dist x y) ≤ 0 := by linarith
      have h2 : c * dist x y ≤ 0 := nonpos_of_mul_nonpos_right h1 (by linarith)
      exact le_antisymm (nonpos_of_mul_nonpos_right h2 hc) dist_nonneg
    simp [hd]

/-- Exhaustion limit for `Metric.IsBiLipschitzDistortion` over open balls of arbitrary positive
radii into a proper real normed space. -/
theorem exists_isBiLipschitzDistortion_of_ball_exhaustion {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (x₀ : X) {D : ℝ}
    (h : ∀ R : ℝ, 0 < R → ∃ f : ball x₀ R → E, IsBiLipschitzDistortion D f) :
    ∃ g : X → E, g x₀ = 0 ∧ IsBiLipschitzDistortion D g := by
  refine exists_isBiLipschitzDistortion_of_closedBall_exhaustion x₀ fun n ↦ ?_
  obtain ⟨f, c, hc, hf⟩ := h ((n : ℝ) + 1) (by positivity)
  have hsub : closedBall x₀ (n : ℝ) ⊆ ball x₀ ((n : ℝ) + 1) :=
    closedBall_subset_ball (by linarith)
  exact ⟨fun x ↦ f ⟨x.val, hsub x.property⟩, ⟨c, hc, fun x y ↦ hf ⟨x.val, hsub x.property⟩ ⟨y.val,
      hsub y.property⟩⟩⟩

end Exhaustion

/-! ### Quantitative Doubling Packing and Permanence -/

section DoublingPacking

variable {X : Type*} [PseudoMetricSpace X]

/-- Any nonempty metric doubling space with constant `N` satisfies `1 ≤ N`. -/
theorem IsDoublingWith.one_le [Nonempty X] {N : ℕ} (hN : IsDoublingWith N X) : 1 ≤ N := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨s, hs_card, hs_cov⟩ := hN x zero_lt_one
  have hx : x ∈ ⋃ y ∈ s, closedBall y ((1 : ℝ) / 2) := hs_cov (mem_closedBall_self zero_le_one)
  rcases mem_iUnion₂.mp hx with ⟨y, hy, -⟩
  exact (Finset.card_pos.mpr ⟨y, hy⟩).trans_le hs_card

/-- Quantitative packing bound (strict separation): in a pseudometric space that is metric
doubling with constant `N`, any subset `A ⊆ closedBall x R` (`0 ≤ R`) with pairwise distances
strictly greater than `s > 0`, where `R ≤ 2 ^ k * s`, is finite and satisfies
`A.ncard ≤ N ^ (k + 1)`. -/
theorem IsDoublingWith.finite_and_ncard_le_pow_of_lt_dist {N k : ℕ} (hN : IsDoublingWith N X)
    {x : X} {R s : ℝ} (hR : 0 ≤ R) (hs : 0 < s) (hRs : R ≤ (2 : ℝ) ^ k * s) {A : Set X}
    (hA_sub : A ⊆ closedBall x R) (hA_sep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → s < dist a b) :
    A.Finite ∧ A.ncard ≤ N ^ (k + 1) := by
  rcases hR.eq_or_lt with rfl | hRpos
  · have hsub : A.Subsingleton := fun a ha b hb ↦ by
      by_contra hne
      have hlt : s < dist a b := hA_sep a ha b hb hne
      have hle : dist a b ≤ 0 := by
        have ha' : dist a x ≤ 0 := mem_closedBall.mp (hA_sub ha)
        have hb' : dist b x ≤ 0 := mem_closedBall.mp (hA_sub hb)
        linarith [dist_triangle_right a b x]
      linarith
    refine ⟨hsub.finite, ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have : Nonempty X := ⟨a⟩
      have hA_eq : A = {a} := hsub.eq_singleton_of_mem ha
      rw [hA_eq, Set.ncard_singleton]
      exact Nat.one_le_pow _ _ hN.one_le
  · classical
    obtain ⟨t, ht_card, ht_cov⟩ := hN.exists_finset_cover_pow (k + 1) x hRpos
    have hmem : ∀ a : A, ∃ y ∈ t, a.val ∈ closedBall y (R / (2 : ℝ) ^ (k + 1)) := fun a ↦ by
      rcases mem_iUnion₂.mp (ht_cov (hA_sub a.property)) with ⟨y, hy, hya⟩
      exact ⟨y, hy, hya⟩
    choose φ hφ_mem hφ_ball using hmem
    let ψ : A → t := fun a ↦ ⟨φ a, hφ_mem a⟩
    have hψ_inj : Injective ψ := by
      intro a b hab
      by_contra hne
      have hφeq : φ a = φ b := congrArg Subtype.val hab
      have hlt : s < dist a.val b.val :=
          hA_sep a.val a.property b.val b.property (fun h ↦ hne (Subtype.ext h))
      have ha_ball : dist a.val (φ a) ≤ R / (2 : ℝ) ^ (k + 1) := mem_closedBall.mp (hφ_ball a)
      have hb_ball : dist b.val (φ a) ≤ R / (2 : ℝ) ^ (k + 1) := by
        rw [hφeq]
        exact mem_closedBall.mp (hφ_ball b)
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdist_le : dist a.val b.val ≤ s := by
        calc dist a.val b.val
            ≤ dist a.val (φ a) + dist b.val (φ a) := dist_triangle_right a.val b.val (φ a)
          _ ≤ R / (2 : ℝ) ^ (k + 1) + R / (2 : ℝ) ^ (k + 1) := add_le_add ha_ball hb_ball
          _ = R / (2 : ℝ) ^ k := by rw [pow_succ]; ring
          _ ≤ s := (div_le_iff₀ h2k).mpr (by linarith)
      linarith
    have _ : Finite A := Finite.of_injective ψ hψ_inj
    refine ⟨Set.toFinite A, ?_⟩
    have hcard : Nat.card A ≤ Nat.card t := Nat.card_le_card_of_injective ψ hψ_inj
    rw [Nat.card_coe_set_eq] at hcard
    have ht_eq : Nat.card t = t.card := by simp
    omega

/-- Quantitative packing bound (weak separation): in a pseudometric space that is metric doubling
with constant `N`, any subset `A ⊆ closedBall x R` (`0 ≤ R`) with pairwise distances at least
`s > 0`, where `R ≤ 2 ^ k * s`, is finite and satisfies `A.ncard ≤ N ^ (k + 2)`. -/
theorem IsDoublingWith.finite_and_ncard_le_pow_of_le_dist {N k : ℕ} (hN : IsDoublingWith N X)
    {x : X} {R s : ℝ} (hR : 0 ≤ R) (hs : 0 < s) (hRs : R ≤ (2 : ℝ) ^ k * s) {A : Set X}
    (hA_sub : A ⊆ closedBall x R) (hA_sep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → s ≤ dist a b) :
    A.Finite ∧ A.ncard ≤ N ^ (k + 2) := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hRs2 : R ≤ (2 : ℝ) ^ (k + 1) * (s / 2) := by
    rw [pow_succ]
    linarith
  exact hN.finite_and_ncard_le_pow_of_lt_dist hR hs2 hRs2 hA_sub
    fun a ha b hb hne ↦ lt_of_lt_of_le (half_lt_self hs) (hA_sep a ha b hb hne)

/-- `Finset` form of the strict-separation packing bound in a metric doubling space. -/
theorem IsDoublingWith.card_le_pow_of_lt_dist {N k : ℕ} (hN : IsDoublingWith N X)
    {x : X} {R s : ℝ} (hR : 0 ≤ R) (hs : 0 < s) (hRs : R ≤ (2 : ℝ) ^ k * s) {S : Finset X}
    (hS_sub : (S : Set X) ⊆ closedBall x R) (hS_sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s < dist a b) :
    S.card ≤ N ^ (k + 1) := by
  have h := (hN.finite_and_ncard_le_pow_of_lt_dist hR hs hRs hS_sub hS_sep).2
  rwa [Set.ncard_coe_finset] at h

/-- `Finset` form of the weak-separation packing bound in a metric doubling space. -/
theorem IsDoublingWith.card_le_pow_of_le_dist {N k : ℕ} (hN : IsDoublingWith N X)
    {x : X} {R s : ℝ} (hR : 0 ≤ R) (hs : 0 < s) (hRs : R ≤ (2 : ℝ) ^ k * s) {S : Finset X}
    (hS_sub : (S : Set X) ⊆ closedBall x R) (hS_sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s ≤ dist a b) :
    S.card ≤ N ^ (k + 2) := by
  have h := (hN.finite_and_ncard_le_pow_of_le_dist hR hs hRs hS_sub hS_sep).2
  rwa [Set.ncard_coe_finset] at h

/-- Quantitative open-ball covering from closed-ball doubling: if `X` is metric doubling with
constant `N`, then every open ball `ball x r` (`0 < r`) can be covered by at most `N ^ 2` open
balls of radius `r / 2`. -/
theorem IsDoublingWith.exists_finset_ball_cover {N : ℕ} (hN : IsDoublingWith N X) (x : X) {r : ℝ}
    (hr : 0 < r) : ∃ s : Finset X, s.card ≤ N ^ 2 ∧ ball x r ⊆ ⋃ y ∈ s, ball y (r / 2) := by
  obtain ⟨s, hs_card, hs_cov⟩ := hN.exists_finset_cover_pow 2 x hr
  refine ⟨s, hs_card, fun z hz ↦ ?_⟩
  rcases mem_iUnion₂.mp (hs_cov (ball_subset_closedBall hz)) with ⟨y, hy, hzy⟩
  exact mem_iUnion₂.mpr ⟨y, hy, closedBall_subset_ball (by linarith) hzy⟩

/-- Quantitative closed-ball doubling from open-ball doubling: if every open ball `ball x r`
(`0 < r`) can be covered by at most `M` open balls of radius `r / 2`, then `X` is metric doubling
with constant `M ^ 2`. -/
theorem IsDoublingWith.of_forall_ball_cover {M : ℕ}
    (hM : ∀ (x : X) {r : ℝ}, 0 < r →
      ∃ s : Finset X, s.card ≤ M ∧ ball x r ⊆ ⋃ y ∈ s, ball y (r / 2)) :
    IsDoublingWith (M ^ 2) X := by
  classical
  intro x r hr
  have hR : 0 < (3 / 2 : ℝ) * r := by positivity
  have hR2 : 0 < ((3 / 2 : ℝ) * r) / 2 := by positivity
  obtain ⟨s₁, hs₁_card, hs₁_cov⟩ := hM x hR
  choose s₂ hs₂_card hs₂_cov using fun y : X ↦ hM y hR2
  refine ⟨s₁.biUnion s₂, ?_, ?_⟩
  · calc (s₁.biUnion s₂).card
        ≤ ∑ y ∈ s₁, (s₂ y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ s₁, M := Finset.sum_le_sum fun y _ ↦ hs₂_card y
      _ = s₁.card * M := by simp
      _ ≤ M * M := Nat.mul_le_mul_right M hs₁_card
      _ = M ^ 2 := (sq M).symm
  · intro z hz
    rcases mem_iUnion₂.mp (hs₁_cov (closedBall_subset_ball (by linarith) hz)) with ⟨y, hy, hzy⟩
    rcases mem_iUnion₂.mp (hs₂_cov y hzy) with ⟨w, hw, hzw⟩
    exact mem_iUnion₂.mpr ⟨w, Finset.mem_biUnion.mpr ⟨y, hy, hw⟩,
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hzw)⟩

/-- Quantitative bi-Lipschitz pullback of metric doubling: if `f : X → Y` has bi-Lipschitz
distortion at most `D` with `D ≤ 2 ^ k` and `Y` is metric doubling with constant `N`, then `X` is
metric doubling with constant `N ^ (k + 2)`. -/
theorem IsBiLipschitzDistortion.isDoublingWith {Y : Type*} [PseudoMetricSpace Y] {N k : ℕ}
    {D : ℝ} {f : X → Y} (hf : IsBiLipschitzDistortion D f) (hD : D ≤ (2 : ℝ) ^ k)
    (hY : IsDoublingWith N Y) : IsDoublingWith (N ^ (k + 2)) X := by
  classical
  obtain ⟨c, hc, h⟩ := hf
  intro x r hr
  have hR : 0 < (2 : ℝ) ^ k * c * r := by positivity
  obtain ⟨t, ht_card, ht_cov⟩ := hY.exists_finset_cover_pow (k + 2) (f x) hR
  have hrad : (2 : ℝ) ^ k * c * r / (2 : ℝ) ^ (k + 2) = c * r / 4 := by
    rw [pow_add]
    field_simp
    ring
  let t' : Finset Y := t.filter fun z ↦ ∃ w : X, f w ∈ closedBall z (c * r / 4)
  have hex : ∀ z : t', ∃ w : X, f w ∈ closedBall z.val (c * r / 4) := fun z ↦
    (Finset.mem_filter.mp z.property).2
  choose witness hwitness using hex
  let s : Finset X := t'.attach.image witness
  refine ⟨s, ?_, ?_⟩
  · calc s.card ≤ t'.attach.card := Finset.card_image_le
      _ = t'.card := Finset.card_attach
      _ ≤ t.card := Finset.card_filter_le t _
      _ ≤ N ^ (k + 2) := ht_card
  · intro u hu
    have hfu : f u ∈ closedBall (f x) ((2 : ℝ) ^ k * c * r) := by
      rw [mem_closedBall] at hu ⊢
      calc dist (f u) (f x) ≤ D * c * dist u x := (h u x).2
        _ ≤ (2 : ℝ) ^ k * c * r := by
            have h1 : D * c * dist u x ≤ (2 : ℝ) ^ k * c * dist u x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hc.le) dist_nonneg
            have h2 : (2 : ℝ) ^ k * c * dist u x ≤ (2 : ℝ) ^ k * c * r :=
              mul_le_mul_of_nonneg_left hu (by positivity)
            exact h1.trans h2
    rcases mem_iUnion₂.mp (ht_cov hfu) with ⟨z, hz_mem, hfuz⟩
    rw [hrad] at hfuz
    have hz' : z ∈ t' := Finset.mem_filter.mpr ⟨hz_mem, ⟨u, hfuz⟩⟩
    let w : X := witness ⟨z, hz'⟩
    have hw_mem : w ∈ s := Finset.mem_image.mpr ⟨⟨z, hz'⟩, Finset.mem_attach _ _, rfl⟩
    refine mem_iUnion₂.mpr ⟨w, hw_mem, ?_⟩
    rw [mem_closedBall]
    have hfu_z : dist (f u) z ≤ c * r / 4 := mem_closedBall.mp hfuz
    have hfw_z : dist (f w) z ≤ c * r / 4 := mem_closedBall.mp (hwitness ⟨z, hz'⟩)
    have hcuw : c * dist u w ≤ c * (r / 2) := by
      calc c * dist u w ≤ dist (f u) (f w) := (h u w).1
        _ ≤ dist (f u) z + dist (f w) z := dist_triangle_right (f u) (f w) z
        _ ≤ c * r / 4 + c * r / 4 := add_le_add hfu_z hfw_z
        _ = c * (r / 2) := by ring
    exact le_of_mul_le_mul_left hcuw hc

/-- Quantitative subspace heredity: if `X` is metric doubling with constant `N`, then every
subtype `Subtype p` is metric doubling with constant `N ^ 2`. -/
theorem IsDoublingWith.subtype {N : ℕ} (hN : IsDoublingWith N X) (p : X → Prop) :
    IsDoublingWith (N ^ 2) (Subtype p) :=
  (isometry_subtypeVal.isBiLipschitzDistortion).isDoublingWith (k := 0) (by norm_num) hN

/-- Qualitative bi-Lipschitz pullback of `Metric.IsDoubling`: if `f : X → Y` has finite
bi-Lipschitz distortion and `Y` is doubling, then `X` is doubling. -/
theorem IsBiLipschitzDistortion.isDoubling {Y : Type*} [PseudoMetricSpace Y] [IsDoubling Y]
    {D : ℝ} {f : X → Y} (hf : IsBiLipschitzDistortion D f) : IsDoubling X := by
  obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := Y)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt D (by norm_num : (1 : ℝ) < 2)
  exact (hf.isDoublingWith hk.le hN).isDoubling

end DoublingPacking

end Metric

/-! ### Infinite Bounded-Degree Graph Coloring via Tychonoff Compactness -/

namespace SimpleGraph

section InfiniteColoring

/-- **De Bruijn--Erdős compactness theorem** for graph colorings: a simple graph `G` on an
arbitrary (possibly uncountable) vertex type `V` is `k`-colorable if and only if every finite
induced subgraph `G.induce (F : Set V)` (`F : Finset V`) is `k`-colorable. -/
theorem colorable_iff_forall_induce_finset {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k ↔ ∀ F : Finset V, (G.induce (F : Set V)).Colorable k := by
  constructor
  · intro ⟨C⟩ F
    exact ⟨C.comp (Embedding.induce (F : Set V)).toHom⟩
  · intro hfin
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · by_cases hV : IsEmpty V
      · exact Colorable.of_isEmpty 0
      · rw [not_isEmpty_iff] at hV
        obtain ⟨v⟩ := hV
        obtain ⟨C⟩ := hfin {v}
        exact Fin.elim0 (C ⟨v, Finset.mem_singleton_self v⟩)
    · classical
      let _ : TopologicalSpace (Fin k) := ⊥
      have _ : DiscreteTopology (Fin k) := ⟨rfl⟩
      have _ : CompactSpace (Fin k) := Finite.compactSpace
      let c₀ : Fin k := ⟨0, hk⟩
      let C : ∀ F : Finset V, (G.induce (F : Set V)).Coloring (Fin k) :=
        fun F ↦ Classical.choice (hfin F)
      let φ : Finset V → V → Fin k := fun F v ↦ if hv : v ∈ F then C F ⟨v, hv⟩ else c₀
      obtain ⟨g, hg⟩ := exists_clusterPt_of_compactSpace (Filter.map φ (atTop : Filter (Finset V)))
      refine ⟨Coloring.mk g fun {u v} hadj ↦ ?_⟩
      let S : Set (V → Fin k) := {ψ : V → Fin k | ψ u ≠ ψ v}
      have hS : IsClosed S := by
        have hcont : Continuous fun ψ : V → Fin k ↦ (ψ u, ψ v) :=
          (continuous_apply u).prodMk (continuous_apply v)
        exact (isClosed_discrete {p : Fin k × Fin k | p.1 ≠ p.2}).preimage hcont
      have hevt : ∀ᶠ F : Finset V in atTop, φ F ∈ S := by
        refine Filter.eventually_atTop.mpr ⟨{u, v}, fun F hF ↦ ?_⟩
        have hu : u ∈ F := hF (by simp)
        have hv : v ∈ F := hF (by simp)
        simpa only [S, mem_ofPred_eq, φ, hu, hv, ↓reduceDIte] using
          (C F).valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) hadj
      exact mem_of_clusterPt_map_eventually hS hg hevt

/-- Every `d`-subgraph-degenerate simple graph on an arbitrary (possibly infinite) vertex type is
`(d + 1)`-colorable. -/
theorem IsSubgraphDegenerate.colorable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.Colorable (d + 1) :=
  (G.colorable_iff_forall_induce_finset (d + 1)).mpr fun F ↦
    (h.induce (F : Set V)).colorable_of_finite

/-- Infinite bounded-degree graph coloring: if every vertex `v` of a simple graph `G` on an
arbitrary vertex type `V` has its neighbors contained in a `Finset V` of cardinality strictly less
than `k`, then `G` is `k`-colorable. -/
theorem colorable_of_finite_degree_lt {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hdeg : ∀ v : V, ∃ s : Finset V, s.card < k ∧ ∀ w, G.Adj v w → w ∈ s) :
    G.Colorable k := by
  cases k with
  | zero =>
    have : IsEmpty V := ⟨fun v ↦ by
      obtain ⟨s, hs, -⟩ := hdeg v
      omega⟩
    exact Colorable.of_isEmpty 0
  | succ d =>
    refine IsSubgraphDegenerate.colorable (d := d) fun S _ ⟨v, hv⟩ ↦ ?_
    obtain ⟨s, hs_card, hs_sub⟩ := hdeg v
    refine ⟨v, hv, ?_⟩
    calc {w ∈ S | G.Adj v w}.ncard
        ≤ (s : Set V).ncard := Set.ncard_le_ncard (fun w hw ↦ hs_sub w hw.2) s.finite_toSet
      _ = s.card := Set.ncard_coe_finset s
      _ ≤ d := Nat.lt_succ_iff.mp hs_card

/-- Neighbor-set formulation of infinite bounded-degree graph coloring: if every vertex of `G` has
a finite neighbor set of cardinality strictly less than `k`, then `G` is `k`-colorable. -/
theorem colorable_of_neighborSet_finite_ncard_lt {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hdeg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard < k) :
    G.Colorable k := by
  refine G.colorable_of_finite_degree_lt fun v ↦ ?_
  obtain ⟨hfin, hcard⟩ := hdeg v
  refine ⟨hfin.toFinset, ?_, fun w hw ↦ hfin.mem_toFinset.mpr hw⟩
  rwa [← Set.ncard_eq_toFinset_card (G.neighborSet v) hfin]

end InfiniteColoring

end SimpleGraph

/-! ### Nontrivial Positive, Sharp, and Negative Witnesses -/

section Witnesses

namespace Metric

/-- Positive distortion-`1` witness on `ℝ`: scaling by `2` has bi-Lipschitz distortion `1`. -/
theorem isBiLipschitzDistortion_one_mul_two_real :
    IsBiLipschitzDistortion 1 (fun x : ℝ ↦ 2 * x) := by
  have hid : IsBiLipschitzDistortion 1 (fun x : ℝ ↦ (2 : ℝ) • id x) :=
    (isBiLipschitzDistortion_smul_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr isBiLipschitzDistortion_id
  simpa [smul_eq_mul] using hid

/-- Positive non-homothetic witness on `ℝ × ℝ`: `(x, y) ↦ (x, 2 * y)` has bi-Lipschitz
distortion `2`. -/
theorem isBiLipschitzDistortion_two_prod_stretch :
    IsBiLipschitzDistortion 2 (fun p : ℝ × ℝ ↦ (p.1, 2 * p.2)) := by
  refine ⟨1, zero_lt_one, fun p q ↦ ?_⟩
  simp only [one_mul, mul_one, Prod.dist_eq, Real.dist_eq]
  have h2 : |2 * p.2 - 2 * q.2| = 2 * |p.2 - q.2| := by
    rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]
  rw [h2]
  have ha : 0 ≤ |p.1 - q.1| := abs_nonneg _
  have hb : 0 ≤ |p.2 - q.2| := abs_nonneg _
  constructor
  · exact max_le_max le_rfl (by linarith)
  · rw [max_le_iff]
    exact ⟨by linarith [le_max_left |p.1 - q.1| |p.2 - q.2|],
      by linarith [le_max_right |p.1 - q.1| |p.2 - q.2|]⟩

/-- Sharpness witness on `ℝ × ℝ`: `(x, y) ↦ (x, 2 * y)` does not have bi-Lipschitz distortion
strictly less than `2`. -/
theorem not_isBiLipschitzDistortion_prod_stretch_of_lt_two {D : ℝ} (hD : D < 2) :
    ¬ IsBiLipschitzDistortion D (fun p : ℝ × ℝ ↦ (p.1, 2 * p.2)) := by
  rintro ⟨c, hc, h⟩
  have h1 := (h (0, 0) (1, 0)).1
  have h2 := (h (0, 0) (0, 1)).2
  simp only [Prod.dist_eq, Real.dist_eq] at h1 h2
  norm_num at h1 h2
  nlinarith

/-- Negative witness on `ℝ`: the squaring map `x ↦ x ^ 2` does not have finite bi-Lipschitz
distortion for any `D : ℝ`. -/
theorem not_isBiLipschitzDistortion_sq_real (D : ℝ) :
    ¬ IsBiLipschitzDistortion D (fun x : ℝ ↦ x ^ 2) := by
  intro hf
  have heq : (-1 : ℝ) = 1 := hf.injective (by norm_num)
  norm_num at heq

end Metric

namespace SimpleGraph

/-- The unit-distance path graph on `ℤ`, with `i` and `j` adjacent iff `|i - j| = 1`. -/
def intUnitGraph : SimpleGraph ℤ where
  Adj i j := |i - j| = 1
  symm := ⟨fun _ _ h ↦ by rw [abs_sub_comm]; exact h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Adjacency characterization of `SimpleGraph.intUnitGraph`. -/
@[simp, grind =]
theorem intUnitGraph_adj (i j : ℤ) : intUnitGraph.Adj i j ↔ |i - j| = 1 :=
  Iff.rfl

/-- Nontrivial infinite-graph witness for `SimpleGraph.colorable_of_finite_degree_lt`: the
unit-distance graph on `ℤ` is non-edgeless, not `1`-colorable, and `3`-colorable by the
bounded-degree compactness theorem. -/
theorem intUnitGraph_colorable_three :
    intUnitGraph ≠ ⊥ ∧ ¬ intUnitGraph.Colorable 1 ∧ intUnitGraph.Colorable 3 := by
  have hadj01 : intUnitGraph.Adj 0 1 := by simp
  refine ⟨fun hbot ↦ by rwa [hbot] at hadj01, ?_, ?_⟩
  · rintro ⟨C⟩
    exact C.valid hadj01 (Subsingleton.elim _ _)
  · refine intUnitGraph.colorable_of_finite_degree_lt fun i ↦ ?_
    refine ⟨{i - 1, i + 1}, ?_, fun j hj ↦ ?_⟩
    · exact (Finset.card_insert_le _ _).trans_lt (by norm_num)
    · rw [intUnitGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hj
      rcases hj with h1 | h2
      · have hj' : j = i - 1 := by omega
        subst hj'
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by omega))

end SimpleGraph

end Witnesses

end
