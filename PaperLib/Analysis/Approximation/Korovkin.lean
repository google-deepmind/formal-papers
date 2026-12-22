module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

/-!
# Moduli of Continuity, Positive Linear Operators, Korovkin's Theorem, and Voronovskaya Asymptotics

Uniform modulus-of-continuity calculus on metric and normed spaces, positive linear operators
`C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)` and central moments, Shisha–Mond quantitative bounds, metric and algebraic
Bohman–Korovkin theorems with the third-difference non-positivity counterexample on `C([0, 1], ℝ)`,
and abstract and Bernstein Voronovskaya second-order asymptotics via Lorentz's moment recurrence.

## Main declarations
- `Metric.modulusOfContinuityOn`, `Metric.modulusOfContinuity`,
  `Metric.modulusOfContinuityOn_scale_add_le`, `Metric.modulusOfContinuityOn_mul_le_one_add`,
  `Metric.norm_sub_le_one_add_div_mul_modulusOfContinuityOn`,
  `Metric.norm_sub_le_one_add_sq_div_sq_mul_modulusOfContinuityOn`,
  `Metric.uniformContinuousOn_iff_tendsto_modulusOfContinuityOn`.
- `PositiveLinearMap.centralMoment`, `PositiveLinearMap.abs_apply_sub_le_shishaMond_sq`,
  `PositiveLinearMap.abs_apply_sub_le_shishaMond_sqrt`,
  `PositiveLinearMap.norm_apply_sub_le_two_mul_modulusOfContinuity`,
  `PositiveLinearMap.tendsto_of_tendsto_one_and_dist_sq`,
  `PositiveLinearMap.forall_tendsto_iff_korovkin_Icc`, `ContinuousMap.korovkinCounterexampleCLM`,
  `ContinuousMap.exists_clm_seq_fixes_monomials_not_tendsto`.
- `PositiveLinearMap.tendsto_voronovskaya`, `bernsteinPosLinearMap`,
  `bernsteinPosLinearMap_centralMoment_four`, `tendsto_bernsteinPosLinearMap_voronovskaya`,
  `exists_nontrivial_bernstein_voronovskaya_witness`.
-/

@[expose] public section

open Filter Set
open scoped Topology unitInterval Polynomial

namespace Metric
section PseudoMetric
variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Uniform modulus of continuity of `f : X → E` on `S : Set X` at scale `δ : ℝ`. -/
noncomputable def modulusOfContinuityOn (f : X → E) (S : Set X) (δ : ℝ) : ℝ :=
  sSup ((fun p : X × X ↦ ‖f p.1 - f p.2‖) '' {p | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ max 0 δ})

/-- Definitional equation for `Metric.modulusOfContinuityOn`. -/
lemma modulusOfContinuityOn_def (f : X → E) (S : Set X) (δ : ℝ) :
    modulusOfContinuityOn f S δ = sSup ((fun p : X × X ↦ ‖f p.1 - f p.2‖) ''
      {p | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ max 0 δ}) := rfl

/-- Uniform modulus of continuity of `f : X → E` on the whole space `X` at scale `δ : ℝ`. -/
noncomputable def modulusOfContinuity (f : X → E) (δ : ℝ) : ℝ := modulusOfContinuityOn f Set.univ δ

/-- Definitional equation for `Metric.modulusOfContinuity`. -/
lemma modulusOfContinuity_def (f : X → E) :
    modulusOfContinuity f = modulusOfContinuityOn f Set.univ := rfl

/-- Pointwise evaluation of `Metric.modulusOfContinuity` via `Metric.modulusOfContinuityOn`. -/
lemma modulusOfContinuity_apply (f : X → E) (δ : ℝ) :
    modulusOfContinuity f δ = modulusOfContinuityOn f Set.univ δ := rfl

/-- The uniform modulus of continuity `modulusOfContinuityOn f S δ` is always nonnegative. -/
theorem modulusOfContinuityOn_nonneg (f : X → E) (S : Set X) (δ : ℝ) :
    0 ≤ modulusOfContinuityOn f S δ :=
  Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _

/-- The whole-space uniform modulus of continuity `modulusOfContinuity f δ` is nonnegative. -/
theorem modulusOfContinuity_nonneg (f : X → E) (δ : ℝ) : 0 ≤ modulusOfContinuity f δ :=
  modulusOfContinuityOn_nonneg f Set.univ δ

@[simp, grind =] theorem modulusOfContinuityOn_empty (f : X → E) (δ : ℝ) :
    modulusOfContinuityOn f ∅ δ = 0 := by simp [modulusOfContinuityOn_def]

@[simp] theorem modulusOfContinuityOn_const (c : E) (S : Set X) (δ : ℝ) :
    modulusOfContinuityOn (fun _ : X ↦ c) S δ = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨_, -, rfl⟩; simp) le_rfl)
    (modulusOfContinuityOn_nonneg _ S δ)

@[simp] theorem modulusOfContinuity_const (c : E) (δ : ℝ) :
    modulusOfContinuity (fun _ : X ↦ c) δ = 0 := modulusOfContinuityOn_const c Set.univ δ

@[simp, grind =] theorem modulusOfContinuityOn_zero_fun (S : Set X) (δ : ℝ) :
    modulusOfContinuityOn (0 : X → E) S δ = 0 := modulusOfContinuityOn_const (0 : E) S δ

@[simp, grind =] theorem modulusOfContinuity_zero_fun (δ : ℝ) :
    modulusOfContinuity (0 : X → E) δ = 0 := modulusOfContinuityOn_zero_fun Set.univ δ

@[simp, grind =] theorem modulusOfContinuity_of_isEmpty [IsEmpty X] (f : X → E) (δ : ℝ) :
    modulusOfContinuity f δ = 0 := by
  rw [modulusOfContinuity_apply, Set.univ_eq_empty_iff.mpr ‹IsEmpty X›, modulusOfContinuityOn_empty]

private lemma bddAbove_oscillation_set {f : X → E} {S : Set X} (hf : Bornology.IsBounded (f '' S))
    (δ : ℝ) : BddAbove ((fun p : X × X ↦ ‖f p.1 - f p.2‖) ''
      {p | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ max 0 δ}) := by
  obtain ⟨M, hM⟩ := hf.subset_closedBall 0
  refine ⟨2 * max 0 M, ?_⟩; rintro _ ⟨⟨x, y⟩, ⟨hx, hy, -⟩, rfl⟩
  have hxM := (mem_closedBall_zero_iff.mp (hM (mem_image_of_mem f hx))).trans (le_max_right 0 M)
  have hyM := (mem_closedBall_zero_iff.mp (hM (mem_image_of_mem f hy))).trans (le_max_right 0 M)
  linarith [norm_sub_le (f x) (f y)]

/-- Pointwise oscillation bound `‖f x - f y‖ ≤ modulusOfContinuityOn f S δ` on `S`. -/
theorem norm_sub_le_modulusOfContinuityOn {f : X → E} {S : Set X}
    (hf : Bornology.IsBounded (f '' S)) {x y : X} (hx : x ∈ S) (hy : y ∈ S) {δ : ℝ}
    (hxy : dist x y ≤ δ) : ‖f x - f y‖ ≤ modulusOfContinuityOn f S δ :=
  le_csSup (bddAbove_oscillation_set hf δ) ⟨(x, y), ⟨hx, hy, hxy.trans (le_max_right 0 δ)⟩, rfl⟩

/-- Upper-bound characterization of `modulusOfContinuityOn` for `0 ≤ C`. -/
theorem modulusOfContinuityOn_le_iff {f : X → E} {S : Set X} (hf : Bornology.IsBounded (f '' S))
    {δ C : ℝ} (hC : 0 ≤ C) : modulusOfContinuityOn f S δ ≤ C ↔
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ max 0 δ → ‖f x - f y‖ ≤ C :=
  ⟨fun h x hx y hy hxy ↦
      (le_csSup (bddAbove_oscillation_set hf δ) ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩; exact h x hx y hy hxy) hC⟩

/-- Scale monotonicity of `modulusOfContinuityOn f S` when `f '' S` is bounded. -/
theorem modulusOfContinuityOn_mono {f : X → E} {S : Set X} (hf : Bornology.IsBounded (f '' S)) :
    Monotone (modulusOfContinuityOn f S) := fun _ δ₂ hδ ↦
  (modulusOfContinuityOn_le_iff hf (modulusOfContinuityOn_nonneg f S δ₂)).mpr fun x hx y hy hxy ↦
    le_csSup (bddAbove_oscillation_set hf δ₂)
      ⟨(x, y), ⟨hx, hy, hxy.trans (max_le_max_left 0 hδ)⟩, rfl⟩

/-- Domain monotonicity of `modulusOfContinuityOn` with respect to subset inclusion `S₁ ⊆ S₂`. -/
theorem modulusOfContinuityOn_subset {f : X → E} {S₁ S₂ : Set X} (hS : S₁ ⊆ S₂)
    (hf : Bornology.IsBounded (f '' S₂)) (δ : ℝ) :
    modulusOfContinuityOn f S₁ δ ≤ modulusOfContinuityOn f S₂ δ :=
  (modulusOfContinuityOn_le_iff (hf.subset (image_mono hS))
    (modulusOfContinuityOn_nonneg f S₂ δ)).mpr fun x hx y hy hxy ↦
      le_csSup (bddAbove_oscillation_set hf δ) ⟨(x, y), ⟨hS hx, hS hy, hxy⟩, rfl⟩

/-- Subadditivity of `modulusOfContinuityOn` under pointwise addition of functions. -/
theorem modulusOfContinuityOn_add_le {f g : X → E} {S : Set X}
    (hf : Bornology.IsBounded (f '' S)) (hg : Bornology.IsBounded (g '' S)) (δ : ℝ) :
    modulusOfContinuityOn (f + g) S δ ≤
      modulusOfContinuityOn f S δ + modulusOfContinuityOn g S δ :=
  Real.sSup_le (by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩; dsimp only
    rw [show (f + g) x - (f + g) y = (f x - f y) + (g x - g y) by
      simp [Pi.add_apply, add_sub_add_comm]]
    exact (norm_add_le _ _).trans (add_le_add
      (le_csSup (bddAbove_oscillation_set hf δ) ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩)
      (le_csSup (bddAbove_oscillation_set hg δ) ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩)))
    (add_nonneg (modulusOfContinuityOn_nonneg f S δ) (modulusOfContinuityOn_nonneg g S δ))

/-- Absolute homogeneity of `modulusOfContinuityOn` under real scalar multiplication. -/
theorem modulusOfContinuityOn_smul [NormedSpace ℝ E] {f : X → E} {S : Set X} (c : ℝ) (δ : ℝ) :
    modulusOfContinuityOn (c • f) S δ = |c| * modulusOfContinuityOn f S δ := by
  rw [modulusOfContinuityOn_def, modulusOfContinuityOn_def, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1; ext r; simp only [mem_image, Set.mem_smul_set, smul_eq_mul, Prod.exists]
  exact ⟨fun ⟨a, b, hab, hr⟩ ↦ ⟨‖f a - f b‖, ⟨a, b, hab, rfl⟩,
      hr ▸ by simp [Pi.smul_apply, ← smul_sub, norm_smul]⟩,
    fun ⟨_, ⟨a, b, hab, rfl⟩, hr⟩ ↦ ⟨a, b, hab,
      hr ▸ by simp [Pi.smul_apply, ← smul_sub, norm_smul]⟩⟩

/-- Hölder–Lipschitz majorization for `modulusOfContinuityOn` (`0 ≤ K`, `0 < α`). -/
theorem modulusOfContinuityOn_le_of_holder {f : X → E} {S : Set X} {K α : ℝ} (hK : 0 ≤ K)
    (hα : 0 < α) (hf : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ K * dist x y ^ α) (δ : ℝ) :
    modulusOfContinuityOn f S δ ≤ K * max 0 δ ^ α := by
  refine Real.sSup_le ?_ (mul_nonneg hK (Real.rpow_nonneg (le_max_left 0 δ) α))
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
  exact (hf x hx y hy).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy hα.le) hK)

/-- Hölder–Lipschitz majorization for `0 ≤ α` and `0 ≤ δ`. -/
theorem modulusOfContinuityOn_le_of_holder_nonneg {f : X → E} {S : Set X} {K α : ℝ} (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hf : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ K * dist x y ^ α) {δ : ℝ} (hδ : 0 ≤ δ) :
    modulusOfContinuityOn f S δ ≤ K * δ ^ α := by
  refine Real.sSup_le ?_ (mul_nonneg hK (Real.rpow_nonneg hδ α))
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
  rw [max_eq_right hδ] at hxy
  exact (hf x hx y hy).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy hα) hK)

/-- Uniform continuity characterization via `modulusOfContinuityOn` when `f '' S` is bounded. -/
theorem uniformContinuousOn_iff_tendsto_modulusOfContinuityOn {f : X → E} {S : Set X}
    (hf : Bornology.IsBounded (f '' S)) :
    UniformContinuousOn f S ↔ Tendsto (modulusOfContinuityOn f S) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.uniformContinuousOn_iff, Metric.tendsto_nhdsWithin_nhds]
  refine ⟨fun huc ε hε ↦ ?_, fun hlim ε hε ↦ ?_⟩
  · obtain ⟨δ₀, hδ₀, hδ⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_lt ↦ ?_⟩
    have hδ0 : 0 < δ := hδ_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (modulusOfContinuityOn_nonneg f S δ)]
    have hle : modulusOfContinuityOn f S δ ≤ ε / 2 := by
      rw [modulusOfContinuityOn_le_iff hf (half_pos hε).le, max_eq_right hδ0.le]
      intro x hx y hy hxy; rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδ_lt
      simpa [dist_eq_norm] using (hδ x hx y hy (hxy.trans_lt hδ_lt)).le
    linarith
  · obtain ⟨δ, hδ_pos, hδ⟩ := hlim ε hε
    refine ⟨δ / 2, half_pos hδ_pos, fun x hx y hy hxy ↦ ?_⟩
    have hhalf_pos : (0 : ℝ) < δ / 2 := half_pos hδ_pos
    rw [dist_eq_norm]
    exact (norm_sub_le_modulusOfContinuityOn hf hx hy hxy.le).trans_lt
      (by simpa [Real.dist_eq, abs_of_nonneg (modulusOfContinuityOn_nonneg f S (δ / 2))] using
        hδ hhalf_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]; linarith))

/-- Whole-space uniform continuity characterization via `modulusOfContinuity`. -/
theorem uniformContinuous_iff_tendsto_modulusOfContinuity {f : X → E}
    (hf : Bornology.IsBounded (Set.range f)) :
    UniformContinuous f ↔ Tendsto (modulusOfContinuity f) (𝓝[>] 0) (𝓝 0) := by
  rw [← uniformContinuousOn_univ, modulusOfContinuity_def]
  exact uniformContinuousOn_iff_tendsto_modulusOfContinuityOn (by simpa using hf)

/-- Right-limit `modulusOfContinuityOn f S δ → 0` as `δ → 0⁺` for continuous `f` on compact `S`. -/
theorem tendsto_modulusOfContinuityOn_of_isCompact {f : X → E} {S : Set X} (hS : IsCompact S)
    (hf : ContinuousOn f S) : Tendsto (modulusOfContinuityOn f S) (𝓝[>] 0) (𝓝 0) :=
  (uniformContinuousOn_iff_tendsto_modulusOfContinuityOn (hS.image_of_continuousOn hf).isBounded).mp
    (hS.uniformContinuousOn_of_continuous hf)

/-- Right-limit `modulusOfContinuity f δ → 0` as `δ → 0⁺` for `f : C(X, E)` on compact `X`. -/
theorem tendsto_modulusOfContinuity_of_compactSpace [CompactSpace X] (f : C(X, E)) :
    Tendsto (modulusOfContinuity f) (𝓝[>] 0) (𝓝 0) :=
  modulusOfContinuity_def f ▸
    tendsto_modulusOfContinuityOn_of_isCompact isCompact_univ f.continuous.continuousOn

/-- Bridge between `modulusOfContinuity` on the subtype `S` and `modulusOfContinuityOn` on `X`. -/
theorem modulusOfContinuity_comp_subtype {g : X → E} (S : Set X) (δ : ℝ) :
    modulusOfContinuity (fun x : S ↦ g x) δ = modulusOfContinuityOn g S δ := by
  rw [modulusOfContinuity_apply, modulusOfContinuityOn_def, modulusOfContinuityOn_def]
  congr 1; ext r
  simp only [mem_image, mem_ofPred_eq, mem_univ, true_and, Prod.exists, Subtype.exists,
    Subtype.dist_eq]
  exact ⟨fun ⟨a, ha, b, hb, hab, hr⟩ ↦ ⟨a, b, ⟨ha, hb, hab⟩, hr⟩,
    fun ⟨a, b, ⟨ha, hb, hab⟩, hr⟩ ↦ ⟨a, ha, b, hb, hab, hr⟩⟩
end PseudoMetric

section Metric
variable {X E : Type*} [MetricSpace X] [SeminormedAddCommGroup E]

/-- On a metric space `X`, `modulusOfContinuityOn f S δ = 0` whenever `δ ≤ 0`. -/
@[simp, grind =] theorem modulusOfContinuityOn_of_nonpos (f : X → E) (S : Set X) {δ : ℝ}
    (hδ : δ ≤ 0) : modulusOfContinuityOn f S δ = 0 :=
  le_antisymm (Real.sSup_le (by
    rintro _ ⟨⟨x, y⟩, ⟨-, -, hxy⟩, rfl⟩; dsimp only at hxy ⊢
    rw [max_eq_left hδ, dist_le_zero] at hxy; rw [hxy, sub_self, norm_zero]) le_rfl)
    (modulusOfContinuityOn_nonneg f S δ)

/-- On a metric space `X`, `modulusOfContinuity f δ = 0` whenever `δ ≤ 0`. -/
@[simp, grind =] theorem modulusOfContinuity_of_nonpos (f : X → E) {δ : ℝ} (hδ : δ ≤ 0) :
    modulusOfContinuity f δ = 0 := modulusOfContinuityOn_of_nonpos f Set.univ hδ
end Metric

section ConvexNormed
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup E]

/-- Convex subadditivity of `modulusOfContinuityOn` for `0 ≤ δ₁` and `0 ≤ δ₂`. -/
theorem modulusOfContinuityOn_scale_add_le {f : X → E} {S : Set X} (hS : Convex ℝ S)
    (hf : Bornology.IsBounded (f '' S)) {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) :
    modulusOfContinuityOn f S (δ₁ + δ₂) ≤
      modulusOfContinuityOn f S δ₁ + modulusOfContinuityOn f S δ₂ := by
  rw [modulusOfContinuityOn_le_iff hf
      (add_nonneg (modulusOfContinuityOn_nonneg f S δ₁) (modulusOfContinuityOn_nonneg f S δ₂)),
    max_eq_right (add_nonneg h₁ h₂)]
  intro x hx y hy hxy
  by_cases hsum : δ₁ + δ₂ = 0
  · have hxy0 : dist x y ≤ 0 := hsum ▸ hxy
    rw [dist_le_zero.mp hxy0, sub_self, norm_zero]
    exact add_nonneg (modulusOfContinuityOn_nonneg f S δ₁) (modulusOfContinuityOn_nonneg f S δ₂)
  · have hpos : 0 < δ₁ + δ₂ := lt_of_le_of_ne (add_nonneg h₁ h₂) (Ne.symm hsum)
    let t : ℝ := δ₁ / (δ₁ + δ₂)
    have ht0 : 0 ≤ t := div_nonneg h₁ hpos.le
    have h1t : 1 - t = δ₂ / (δ₁ + δ₂) := by
      dsimp [t]; rw [one_sub_div hpos.ne', add_sub_cancel_left]
    have ht1 : 0 ≤ 1 - t := h1t ▸ div_nonneg h₂ hpos.le
    let z : X := (1 - t) • x + t • y
    have hz : z ∈ S := hS hx hy ht1 ht0 (by ring)
    have hxz : dist x z ≤ δ₁ := by
      have heq : x - z = t • (x - y) := by dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left hxy ht0).trans_eq (div_mul_cancel₀ δ₁ hpos.ne')
    have hzy : dist z y ≤ δ₂ := by
      have heq : z - y = (1 - t) • (x - y) := by
        dsimp [z]; rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
      rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg ht1, h1t, ← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left hxy (div_nonneg h₂ hpos.le)).trans_eq
        (div_mul_cancel₀ δ₂ hpos.ne')
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
      (norm_sub_le_modulusOfContinuityOn hf hx hz hxz)
      (norm_sub_le_modulusOfContinuityOn hf hz hy hzy))

/-- Natural-number scale dilation bound on convex sets (`m : ℕ`, `0 ≤ δ`). -/
theorem modulusOfContinuityOn_nat_mul_le {f : X → E} {S : Set X} (hS : Convex ℝ S)
    (hf : Bornology.IsBounded (f '' S)) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    modulusOfContinuityOn f S (m * δ) ≤ m * modulusOfContinuityOn f S δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast; rw [add_one_mul, add_one_mul]
    exact (modulusOfContinuityOn_scale_add_le hS hf (mul_nonneg (Nat.cast_nonneg m) hδ) hδ).trans
      (add_le_add ih le_rfl)

/-- Floor real-scale dilation bound on convex sets (`0 < δ`). -/
theorem modulusOfContinuityOn_mul_le_one_add_floor {f : X → E} {S : Set X} (hS : Convex ℝ S)
    (hf : Bornology.IsBounded (f '' S)) (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    modulusOfContinuityOn f S (lam * δ) ≤ (1 + (⌊lam⌋₊ : ℝ)) * modulusOfContinuityOn f S δ :=
  (modulusOfContinuityOn_mono hf (mul_le_mul_of_nonneg_right
    (by push_cast; linarith [Nat.lt_floor_add_one lam] : lam ≤ ((1 + ⌊lam⌋₊ : ℕ) : ℝ)) hδ.le)).trans
    ((modulusOfContinuityOn_nat_mul_le hS hf (1 + ⌊lam⌋₊) hδ.le).trans_eq (by push_cast; ring))

/-- Real-scale dilation bound on convex sets (`0 ≤ lam`, `0 < δ`). -/
theorem modulusOfContinuityOn_mul_le_one_add {f : X → E} {S : Set X} (hS : Convex ℝ S)
    (hf : Bornology.IsBounded (f '' S)) {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) :
    modulusOfContinuityOn f S (lam * δ) ≤ (1 + lam) * modulusOfContinuityOn f S δ :=
  (modulusOfContinuityOn_mul_le_one_add_floor hS hf lam hδ).trans <|
    mul_le_mul_of_nonneg_right (add_le_add le_rfl (Nat.floor_le hlam))
      (modulusOfContinuityOn_nonneg f S δ)

/-- Linear-distance pointwise modulus bound on convex sets (`x, y ∈ S`, `0 < δ`). -/
theorem norm_sub_le_one_add_div_mul_modulusOfContinuityOn {f : X → E} {S : Set X}
    (hS : Convex ℝ S) (hf : Bornology.IsBounded (f '' S)) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖f x - f y‖ ≤ (1 + ‖x - y‖ / δ) * modulusOfContinuityOn f S δ :=
  (norm_sub_le_modulusOfContinuityOn hf hx hy
    (by rw [dist_eq_norm, div_mul_cancel₀ _ hδ.ne'] : dist x y ≤ (‖x - y‖ / δ) * δ)).trans
    (modulusOfContinuityOn_mul_le_one_add hS hf (div_nonneg (norm_nonneg _) hδ.le) hδ)

/-- Quadratic-distance pointwise modulus bound on convex sets (`x, y ∈ S`, `0 < δ`). -/
theorem norm_sub_le_one_add_sq_div_sq_mul_modulusOfContinuityOn {f : X → E} {S : Set X}
    (hS : Convex ℝ S) (hf : Bornology.IsBounded (f '' S)) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖f x - f y‖ ≤ (1 + ‖x - y‖ ^ 2 / δ ^ 2) * modulusOfContinuityOn f S δ := by
  have hfloor := (norm_sub_le_modulusOfContinuityOn hf hx hy
    (by rw [dist_eq_norm, div_mul_cancel₀ _ hδ.ne'] : dist x y ≤ (‖x - y‖ / δ) * δ)).trans
    (modulusOfContinuityOn_mul_le_one_add_floor hS hf (‖x - y‖ / δ) hδ)
  refine hfloor.trans (mul_le_mul_of_nonneg_right ?_ (modulusOfContinuityOn_nonneg f S δ))
  let m : ℕ := ⌊‖x - y‖ / δ⌋₊
  have hm_sq : (m : ℝ) ≤ ‖x - y‖ ^ 2 / δ ^ 2 :=
    (by exact_mod_cast (sq m ▸ Nat.le_mul_self m) : (m : ℝ) ≤ (m : ℝ) ^ 2).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg m)
        (Nat.floor_le (div_nonneg (norm_nonneg _) hδ.le)) 2).trans (by rw [div_pow]))
  linarith
end ConvexNormed
end Metric

namespace PositiveLinearMap
section Basic
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pointwise absolute-value domination `|L g y| ≤ L |g| y` for positive linear operators. -/
theorem abs_apply_le_apply_abs (L : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)) (g : C(X, ℝ)) (y : Y) :
    |L g y| ≤ L |g| y := by
  have hle : L g ≤ L |g| := L.monotone (ContinuousMap.le_def.mpr fun t ↦ le_abs_self (g t))
  have hneg : L (-|g|) ≤ L g := L.monotone (ContinuousMap.le_def.mpr fun t ↦ neg_abs_le (g t))
  rw [map_neg] at hneg; exact abs_le.mpr ⟨hneg y, hle y⟩

/-- Pointwise Cauchy–Schwarz inequality `(L (u * v) y) ^ 2 ≤ L (u ^ 2) y * L (v ^ 2) y`. -/
theorem apply_mul_sq_le (L : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)) (u v : C(X, ℝ)) (y : Y) :
    (L (u * v) y) ^ 2 ≤ L (u ^ 2) y * L (v ^ 2) y := by
  have hquad : ∀ α : ℝ,
      0 ≤ L (v ^ 2) y * (α * α) + (2 * L (u * v) y) * α + L (u ^ 2) y := fun α ↦ by
    have hnn : (0 : C(X, ℝ)) ≤ (u + α • v) ^ 2 :=
      ContinuousMap.le_def.mpr fun t ↦ sq_nonneg (u t + α * v t)
    have hLy : 0 ≤ L ((u + α • v) ^ 2) y := L.map_nonneg hnn y
    rw [show (u + α • v) ^ 2 = α ^ 2 • v ^ 2 + (2 * α) • (u * v) + u ^ 2 by
      ext t; simp [smul_eq_mul]; ring, map_add, map_add, map_smul, map_smul] at hLy
    simp only [add_apply, smul_apply, smul_eq_mul] at hLy; linarith
  have hd := discrim_le_zero hquad; rw [discrim] at hd; nlinarith

private lemma abs_apply_sub_le_of_global_bound (L : C(X, ℝ) →ₚ[ℝ] C(X, ℝ)) (f w : C(X, ℝ)) (x : X)
    {a b : ℝ} (hw : ∀ t : X, |f t - f x| ≤ a + b * w t) :
    |L f x - f x| ≤ |f x| * |L 1 x - 1| + a * L 1 x + b * L w x := by
  have hpt : |f - f x • (1 : C(X, ℝ))| ≤ a • 1 + b • w := ContinuousMap.le_def.mpr fun t ↦ by
    change |f t - f x * 1| ≤ a * 1 + b * w t; simpa using hw t
  have hL : |L (f - f x • 1) x| ≤ a * L 1 x + b * L w x := by
    calc
      |L (f - f x • 1) x| ≤ L (a • 1 + b • w) x :=
        (L.abs_apply_le_apply_abs _ x).trans (L.monotone hpt x)
      _ = a * L 1 x + b * L w x := by rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]
  rw [show L f x - f x = f x * (L 1 x - 1) + L (f - f x • 1) x by
    rw [map_sub, map_smul]; simp [smul_eq_mul]; ring]
  exact ((abs_add_le _ _).trans (by rw [abs_mul]; exact add_le_add le_rfl hL)).trans_eq
    (add_assoc _ _ _).symm
end Basic

section CentralMoment
/-- The `k`-th central moment `μ_{k, L}(x) = L ((t ↦ t - x) ^ k) x` of `L` at `x : S`. -/
noncomputable def centralMoment {S : Set ℝ} (L : C(S, ℝ) →ₚ[ℝ] C(S, ℝ)) (k : ℕ) (x : S) : ℝ :=
  L ((ContinuousMap.restrict S (.id ℝ) - .const S (x : ℝ)) ^ k) x

/-- Definitional equation for `PositiveLinearMap.centralMoment`. -/
lemma centralMoment_def {S : Set ℝ} (L : C(S, ℝ) →ₚ[ℝ] C(S, ℝ)) (k : ℕ) (x : S) :
    L.centralMoment k x = L ((ContinuousMap.restrict S (.id ℝ) - .const S (x : ℝ)) ^ k) x := rfl

@[simp, grind =] theorem centralMoment_zero {S : Set ℝ} (L : C(S, ℝ) →ₚ[ℝ] C(S, ℝ)) (x : S) :
    L.centralMoment 0 x = L 1 x := by simp [centralMoment_def]

/-- Expansion of the first central moment `L.centralMoment 1 x` in terms of `L τ` and `L 1`. -/
theorem centralMoment_one {S : Set ℝ} (L : C(S, ℝ) →ₚ[ℝ] C(S, ℝ)) (x : S) :
    L.centralMoment 1 x = L (ContinuousMap.restrict S (.id ℝ)) x - (x : ℝ) * L 1 x := by
  rw [centralMoment_def, pow_one,
    show ContinuousMap.const S (x : ℝ) = (x : ℝ) • (1 : C(S, ℝ)) by ext t; simp,
    map_sub, map_smul]; simp

/-- Expansion of the second central moment `L.centralMoment 2 x` in terms of `1, τ, τ ^ 2`. -/
theorem centralMoment_two {S : Set ℝ} (L : C(S, ℝ) →ₚ[ℝ] C(S, ℝ)) (x : S) :
    L.centralMoment 2 x = L (ContinuousMap.restrict S (.id ℝ) ^ 2) x -
      2 * (x : ℝ) * L (ContinuousMap.restrict S (.id ℝ)) x + (x : ℝ) ^ 2 * L 1 x := by
  let τ : C(S, ℝ) := ContinuousMap.restrict S (.id ℝ)
  rw [centralMoment_def, show (τ - .const S (x : ℝ)) ^ 2 =
    τ ^ 2 - (2 * (x : ℝ)) • τ + ((x : ℝ) ^ 2) • (1 : C(S, ℝ)) by
      ext t; simp [τ, smul_eq_mul]; ring, map_add, map_sub, map_smul, map_smul]
  simp only [τ, add_apply, sub_apply, smul_apply,
    smul_eq_mul]

/-- Every even central moment of a positive linear operator is nonnegative. -/
theorem centralMoment_even_nonneg {S : Set ℝ} (L : C(S, ℝ) →ₚ[ℝ] C(S, ℝ)) {k : ℕ} (hk : Even k)
    (x : S) : 0 ≤ L.centralMoment k x :=
  L.map_nonneg (ContinuousMap.le_def.mpr fun _ ↦ hk.pow_nonneg _) x

/-- Nonnegativity of the second central moment `L.centralMoment 2 x`. -/
theorem centralMoment_two_nonneg {S : Set ℝ} (L : C(S, ℝ) →ₚ[ℝ] C(S, ℝ)) (x : S) :
    0 ≤ L.centralMoment 2 x := L.centralMoment_even_nonneg even_two x

/-- Nonnegativity of the fourth central moment `L.centralMoment 4 x`. -/
theorem centralMoment_four_nonneg {S : Set ℝ} (L : C(S, ℝ) →ₚ[ℝ] C(S, ℝ)) (x : S) :
    0 ≤ L.centralMoment 4 x := L.centralMoment_even_nonneg (by decide) x

/-- Continuity of the `k`-th central moment `x ↦ L.centralMoment k x` on `S`. -/
theorem continuous_centralMoment {S : Set ℝ} (L : C(S, ℝ) →ₚ[ℝ] C(S, ℝ)) (k : ℕ) :
    Continuous (L.centralMoment k) := by
  let τ : C(S, ℝ) := ContinuousMap.restrict S (.id ℝ)
  have hbin : L.centralMoment k = fun x : S ↦
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-(x : ℝ)) ^ (k - j) * L (τ ^ j) x := by
    ext x; rw [centralMoment_def, show (τ - .const S (x : ℝ)) ^ k =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * (-(x : ℝ)) ^ (k - j)) • (τ ^ j) by
        ext t; simp only [FunLike.coe_pow, FunLike.coe_sub, FunLike.coe_sum,
          FunLike.coe_smul, ContinuousMap.const_apply, Pi.pow_apply, Pi.sub_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, map_sum]
    simp only [sum_apply, map_smul, smul_apply, smul_eq_mul]
  rw [hbin]; fun_prop

/-- First absolute central moment bound `L |τ - x| x ≤ √(L 1 x * L.centralMoment 2 x)`. -/
theorem apply_abs_sub_le_sqrt_centralMoment_two {S : Set ℝ} (L : C(S, ℝ) →ₚ[ℝ] C(S, ℝ)) (x : S) :
    L |ContinuousMap.restrict S (.id ℝ) - .const S (x : ℝ)| x ≤
      Real.sqrt (L 1 x * L.centralMoment 2 x) := by
  let d : C(S, ℝ) := ContinuousMap.restrict S (.id ℝ) - .const S (x : ℝ)
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := L.apply_mul_sq_le |d| 1 x
  rw [mul_one, show |d| ^ 2 = d ^ 2 by ext t; simp [sq_abs], one_pow] at hcs
  simpa [d, centralMoment_def, mul_comm] using hcs

/-- Cauchy–Schwarz bound `|L.centralMoment 1 x| ≤ √(L 1 x * L.centralMoment 2 x)`. -/
theorem abs_centralMoment_one_le {S : Set ℝ} (L : C(S, ℝ) →ₚ[ℝ] C(S, ℝ)) (x : S) :
    |L.centralMoment 1 x| ≤ Real.sqrt (L 1 x * L.centralMoment 2 x) := by
  rw [centralMoment_def, pow_one]
  exact (L.abs_apply_le_apply_abs _ x).trans (L.apply_abs_sub_le_sqrt_centralMoment_two x)
end CentralMoment

section ShishaMondAndKorovkin
private lemma extend_Icc_modulus_eq {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (hab : a ≤ b) (δ : ℝ) :
    Metric.modulusOfContinuity f δ =
      Metric.modulusOfContinuityOn (fun u ↦ f (Set.projIcc a b hab u)) (Set.Icc a b) δ := by
  rw [← Metric.modulusOfContinuity_comp_subtype (Set.Icc a b) δ]
  congr 1; ext y; simp [Set.projIcc_of_mem hab y.property]

private lemma isBounded_extend_Icc {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (hab : a ≤ b) :
    Bornology.IsBounded ((fun u ↦ f (Set.projIcc a b hab u)) '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn
    (f.continuous.comp continuous_projIcc).continuousOn).isBounded

/-- Pointwise quadratic Shisha–Mond quantitative estimate on `C([a, b], ℝ)`. -/
theorem abs_apply_sub_le_shishaMond_sq {a b : ℝ} (L : C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ))
    (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) :
    |L f x - f x| ≤ |f x| * |L 1 x - 1| +
      (L 1 x + L.centralMoment 2 x / δ ^ 2) * Metric.modulusOfContinuity f δ := by
  have hab : a ≤ b := x.property.1.trans x.property.2
  let ω : ℝ := Metric.modulusOfContinuity f δ
  let d : C(Set.Icc a b, ℝ) := ContinuousMap.restrict (Set.Icc a b) (.id ℝ) - .const _ (x : ℝ)
  refine (L.abs_apply_sub_le_of_global_bound f (d ^ 2) x (a := ω) (b := ω / δ ^ 2)
    fun t ↦ ?_).trans_eq (by dsimp [d]; rw [← centralMoment_def]; ring)
  have hb := Metric.norm_sub_le_one_add_sq_div_sq_mul_modulusOfContinuityOn
    (convex_Icc a b) (isBounded_extend_Icc f hab) t.property x.property hδ
  have hb' : |f t - f x| ≤ (1 + ((t : ℝ) - x) ^ 2 / δ ^ 2) * ω := by
    simpa [ω, Real.norm_eq_abs, Set.projIcc_of_mem hab t.property,
      Set.projIcc_of_mem hab x.property,
      ← extend_Icc_modulus_eq f hab δ] using hb
  exact hb'.trans_eq (by simp [d]; ring)

/-- Pointwise square-root Shisha–Mond quantitative estimate on `C([a, b], ℝ)`. -/
theorem abs_apply_sub_le_shishaMond_sqrt {a b : ℝ} (L : C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ))
    (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) :
    |L f x - f x| ≤ |f x| * |L 1 x - 1| +
      (L 1 x + Real.sqrt (L 1 x * L.centralMoment 2 x) / δ) * Metric.modulusOfContinuity f δ := by
  have hab : a ≤ b := x.property.1.trans x.property.2
  let ω : ℝ := Metric.modulusOfContinuity f δ
  let d : C(Set.Icc a b, ℝ) := ContinuousMap.restrict (Set.Icc a b) (.id ℝ) - .const _ (x : ℝ)
  have h1 := L.abs_apply_sub_le_of_global_bound f |d| x (a := ω) (b := ω / δ) fun t ↦ by
    have hb := Metric.norm_sub_le_one_add_div_mul_modulusOfContinuityOn
      (convex_Icc a b) (isBounded_extend_Icc f hab) t.property x.property hδ
    have hb' : |f t - f x| ≤ (1 + |(t : ℝ) - x| / δ) * ω := by
      simpa [ω, Real.norm_eq_abs, Set.projIcc_of_mem hab t.property,
        Set.projIcc_of_mem hab x.property,
        ← extend_Icc_modulus_eq f hab δ] using hb
    exact hb'.trans_eq (by simp [d]; ring)
  exact (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (L.apply_abs_sub_le_sqrt_centralMoment_two x)
    (div_nonneg (Metric.modulusOfContinuity_nonneg f δ) hδ.le)))).trans_eq (by ring)

/-- Uniform `2 * ω` Shisha–Mond rate on `C([a, b], ℝ)` when `L 1 = 1` and `‖μ_{2, L}‖_∞ > 0`. -/
theorem norm_apply_sub_le_two_mul_modulusOfContinuity {a b : ℝ}
    (L : C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ)) (h1 : L 1 = 1)
    (hμ : 0 < sSup (Set.range (L.centralMoment 2))) (f : C(Set.Icc a b, ℝ)) :
    ‖L f - f‖ ≤
      2 * Metric.modulusOfContinuity f (Real.sqrt (sSup (Set.range (L.centralMoment 2)))) := by
  let M : ℝ := sSup (Set.range (L.centralMoment 2))
  rw [ContinuousMap.norm_le _ (mul_nonneg zero_le_two (Metric.modulusOfContinuity_nonneg f _))]
  intro x
  have hdiv : L.centralMoment 2 x / M ≤ 1 := (div_le_one hμ).mpr
    (le_csSup (isCompact_range (L.continuous_centralMoment 2)).bddAbove ⟨x, rfl⟩)
  have hpt := L.abs_apply_sub_le_shishaMond_sq f x (Real.sqrt_pos.mpr hμ)
  rw [h1, one_apply, sub_self, abs_zero, mul_zero, zero_add,
    Real.sq_sqrt hμ.le] at hpt
  rw [sub_apply, Real.norm_eq_abs]
  exact hpt.trans (mul_le_mul_of_nonneg_right (by linarith) (Metric.modulusOfContinuity_nonneg f _))

/-- Metric Bohman–Korovkin theorem on a compact metric space `X`. -/
theorem tendsto_of_tendsto_one_and_dist_sq {X : Type*} [MetricSpace X] [CompactSpace X]
    (L : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ))
    (h1 : Tendsto (fun n ↦ ‖L n 1 - 1‖) atTop (𝓝 0))
    (hdist : Tendsto (fun n ↦
      sSup (Set.range fun x : X ↦ L n ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ x)) atTop (𝓝 0))
    (f : C(X, ℝ)) : Tendsto (fun n ↦ L n f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  by_cases hX : IsEmpty X
  · have hzero : ∀ g : C(X, ℝ), ‖g‖ = 0 := fun g ↦
      le_antisymm ((ContinuousMap.norm_le g le_rfl).mpr fun x ↦ hX.elim x) (norm_nonneg g)
    simp [hzero]
  · rw [not_isEmpty_iff] at hX
    rw [Metric.tendsto_atTop]; intro ε hε
    let M : ℝ := ‖f‖
    have hM0 : 0 ≤ M := norm_nonneg f
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 3) (by positivity)
    have hglobal : ∀ x t : X, |f t - f x| ≤ ε / 3 + (2 * M / δ ^ 2) * dist t x ^ 2 := fun x t ↦ by
      by_cases htx : dist t x < δ
      · have hlt := hδ htx; rw [Real.dist_eq] at hlt
        linarith [show 0 ≤ (2 * M / δ ^ 2) * dist t x ^ 2 by positivity]
      · have hsq : 1 ≤ dist t x ^ 2 / δ ^ 2 :=
          (one_le_div (sq_pos_of_pos hδ_pos)).mpr (pow_le_pow_left₀ hδ_pos.le (not_lt.mp htx) 2)
        have hfx : |f t - f x| ≤ 2 * M :=
          (abs_sub _ _).trans ((add_le_add (f.norm_coe_le_norm t) (f.norm_coe_le_norm x)).trans_eq
            (by ring))
        have hscale : 2 * M ≤ (2 * M / δ ^ 2) * dist t x ^ 2 :=
          (mul_one (2 * M)).symm.trans_le
            ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))
        linarith
    have hbdd_sup : ∀ n : ℕ,
        BddAbove (Set.range fun x : X ↦ L n ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ x) := fun n ↦ by
      obtain ⟨D, hD⟩ := (isCompact_range (show Continuous fun p : X × X ↦ dist p.1 p.2 ^ 2 by
        fun_prop)).bddAbove
      refine ⟨max 0 D * ‖L n 1‖, ?_⟩; rintro _ ⟨x, rfl⟩
      have hdom : (⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ : C(X, ℝ)) ≤ (max 0 D) • 1 :=
        ContinuousMap.le_def.mpr fun t ↦ by
          change dist t x ^ 2 ≤ max 0 D * 1; simpa using (hD ⟨(t, x), rfl⟩).trans (le_max_right 0 D)
      exact ((L n).monotone hdom x).trans ((by rw [map_smul]; simp [smul_eq_mul] :
        L n ((max 0 D) • 1) x = max 0 D * L n 1 x).trans_le
          (mul_le_mul_of_nonneg_left ((L n 1).apply_le_norm x) (le_max_left 0 D)))
    have hlim_rhs : Tendsto (fun n ↦ (M + ε / 3) * ‖L n 1 - 1‖ + (2 * M / δ ^ 2) *
        sSup (Set.range fun x : X ↦ L n ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ x)) atTop (𝓝 0) := by
      simpa using ((h1.const_mul (M + ε / 3)).add (hdist.const_mul (2 * M / δ ^ 2)))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_rhs) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hN_lt : (M + ε / 3) * ‖L n 1 - 1‖ + (2 * M / δ ^ 2) *
        sSup (Set.range fun x : X ↦ L n ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ x) < ε / 3 := by
      have hdist_n := hN n hn; rw [Real.dist_eq, sub_zero] at hdist_n
      exact (le_abs_self _).trans_lt hdist_n
    have hn_le : ‖L n f - f‖ ≤ ε / 3 + ((M + ε / 3) * ‖L n 1 - 1‖ + (2 * M / δ ^ 2) *
        sSup (Set.range fun x : X ↦ L n ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ x)) := by
      refine (ContinuousMap.norm_le _ (by
        have hsup0 : 0 ≤ sSup (Set.range fun x : X ↦ L n ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ x) :=
          Real.sSup_nonneg (by
            rintro _ ⟨x, rfl⟩
            exact (L n).map_nonneg (ContinuousMap.le_def.mpr fun _ ↦ sq_nonneg _) x)
        positivity)).mpr fun x ↦ ?_
      have hLn1 : L n 1 x ≤ 1 + ‖L n 1 - 1‖ := by
        linarith [(L n 1 - 1).apply_le_norm x, show (L n 1 - 1) x = L n 1 x - 1 from rfl]
      rw [sub_apply, Real.norm_eq_abs]
      exact (((L n).abs_apply_sub_le_of_global_bound f ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ x
        (hglobal x)).trans (add_le_add (add_le_add
          (mul_le_mul (f.norm_coe_le_norm x) ((L n 1 - 1).norm_coe_le_norm x) (abs_nonneg _) hM0)
          (mul_le_mul_of_nonneg_left hLn1 (by positivity)))
          (mul_le_mul_of_nonneg_left (le_csSup (hbdd_sup n) ⟨x, rfl⟩) (by positivity)))).trans_eq
        (by ring)
    linarith

/-- Algebraic Bohman–Korovkin three-monomial equivalence on `C([a, b], ℝ)`. -/
theorem forall_tendsto_iff_korovkin_Icc {a b : ℝ}
    (L : ℕ → C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ)) :
    (∀ f : C(Set.Icc a b, ℝ), Tendsto (fun n ↦ L n f) atTop (𝓝 f)) ↔
      Tendsto (fun n ↦ L n 1) atTop (𝓝 1) ∧
        Tendsto (fun n ↦ L n (ContinuousMap.restrict (Set.Icc a b) (.id ℝ))) atTop
          (𝓝 (ContinuousMap.restrict (Set.Icc a b) (.id ℝ))) ∧
        Tendsto (fun n ↦ L n (ContinuousMap.restrict (Set.Icc a b) (.id ℝ) ^ 2)) atTop
          (𝓝 (ContinuousMap.restrict (Set.Icc a b) (.id ℝ) ^ 2)) := by
  let τ : C(Set.Icc a b, ℝ) := ContinuousMap.restrict (Set.Icc a b) (.id ℝ)
  refine ⟨fun h ↦ ⟨h 1, h τ, h (τ ^ 2)⟩, ?_⟩
  rintro ⟨h1, hτ, hτ2⟩ f
  rw [tendsto_iff_norm_sub_tendsto_zero] at h1 hτ hτ2
  refine tendsto_of_tendsto_one_and_dist_sq L h1 ?_ f
  by_cases hab : a ≤ b
  · let R : ℝ := max |a| |b|
    have hR0 : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
    have hxR : ∀ x : Set.Icc a b, |(x : ℝ)| ≤ R := fun x ↦
      abs_le.mpr ⟨(by linarith [le_max_left |a| |b|, neg_abs_le a] : -R ≤ a).trans x.property.1,
        x.property.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    have hsup_nonneg : ∀ n : ℕ,
        0 ≤ sSup (Set.range fun x : Set.Icc a b ↦ L n ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ x) :=
      fun n ↦ Real.sSup_nonneg (by
        rintro _ ⟨x, rfl⟩; exact (L n).map_nonneg (ContinuousMap.le_def.mpr fun _ ↦ sq_nonneg _) x)
    have hsup_le : ∀ n : ℕ,
        sSup (Set.range fun x : Set.Icc a b ↦ L n ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ x) ≤
          ‖L n (τ ^ 2) - τ ^ 2‖ + 2 * R * ‖L n τ - τ‖ + R ^ 2 * ‖L n 1 - 1‖ := fun n ↦ by
      refine Real.sSup_le ?_ (by positivity); rintro _ ⟨x, rfl⟩; dsimp only
      rw [show (⟨fun t : Set.Icc a b ↦ dist t x ^ 2, by fun_prop⟩ : C(Set.Icc a b, ℝ)) =
          (τ - .const _ (x : ℝ)) ^ 2 by ext t; simp [τ, Subtype.dist_eq, Real.dist_eq, sq_abs],
        ← centralMoment_def, centralMoment_two,
        show L n (τ ^ 2) x - 2 * (x : ℝ) * L n τ x + (x : ℝ) ^ 2 * L n 1 x =
          (L n (τ ^ 2) x - (τ ^ 2) x) - 2 * (x : ℝ) * (L n τ x - τ x) +
            (x : ℝ) ^ 2 * (L n 1 x - 1) by
          simp only [τ, pow_apply, ContinuousMap.restrict_apply,
            ContinuousMap.id_apply]; ring]
      have hterm2 : |2 * (x : ℝ) * (L n τ x - τ x)| ≤ 2 * R * ‖L n τ - τ‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hxR x) zero_le_two)
          ((L n τ - τ).norm_coe_le_norm x) (abs_nonneg _) (by positivity)
      have hterm3 : |(x : ℝ) ^ 2 * (L n 1 x - 1)| ≤ R ^ 2 * ‖L n 1 - 1‖ := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hxR x) 2)
          ((L n 1 - 1).norm_coe_le_norm x) (abs_nonneg _) (sq_nonneg R)
      exact (le_abs_self _).trans (((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
        (add_le_add (add_le_add ((L n (τ ^ 2) - τ ^ 2).norm_coe_le_norm x) hterm2) hterm3))
    exact squeeze_zero hsup_nonneg hsup_le
      (by simpa using (hτ2.add (hτ.const_mul (2 * R))).add (h1.const_mul (R ^ 2)))
  · have hemp : IsEmpty (Set.Icc a b) := ⟨fun x ↦ hab (x.property.1.trans x.property.2)⟩
    have hzero : ∀ n : ℕ,
        sSup (Set.range fun x : Set.Icc a b ↦ L n ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ x) = 0 :=
      fun _ ↦ by rw [Set.range_eq_empty_iff.mpr hemp, Real.sSup_empty]
    simp [hzero]
end ShishaMondAndKorovkin

section AbstractVoronovskaya
/-- Abstract Voronovskaya second-order asymptotic theorem on `C([a, b], ℝ)`. -/
theorem tendsto_voronovskaya {a b : ℝ}
    (L : ℕ → C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ)) {x : Set.Icc a b}
    {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) {c₀ c₁ c₂ d₁ d₂ : ℝ}
    (hc₀ : Tendsto (fun n ↦ α n * (L n 1 x - 1)) atTop (𝓝 c₀))
    (hc₁ : Tendsto (fun n ↦ α n * (L n).centralMoment 1 x) atTop (𝓝 c₁))
    (hc₂ : Tendsto (fun n ↦ α n * (L n).centralMoment 2 x) atTop (𝓝 c₂))
    (hc₄ : Tendsto (fun n ↦ α n * (L n).centralMoment 4 x) atTop (𝓝 0))
    (f : C(Set.Icc a b, ℝ))
    (hf : Tendsto (fun t : Set.Icc a b ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    Tendsto (fun n ↦ α n * (L n f x - f x)) atTop (𝓝 (c₀ * f x + c₁ * d₁ + c₂ / 2 * d₂)) := by
  let d : C(Set.Icc a b, ℝ) := ContinuousMap.restrict (Set.Icc a b) (.id ℝ) - .const _ (x : ℝ)
  let h : C(Set.Icc a b, ℝ) := f - f x • 1 - d₁ • d - (d₂ / 2) • (d ^ 2)
  let r : Set.Icc a b → ℝ := fun t ↦ if (t : ℝ) = x then 0
    else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2
  have hhr : ∀ t : Set.Icc a b, h t = r t * ((t : ℝ) - x) ^ 2 := fun t ↦ by
    by_cases htx : (t : ℝ) = x
    · simp [h, r, d, Subtype.ext htx]
    · simp only [h, r, d, htx, ↓reduceIte, sub_apply, smul_apply,
        one_apply, pow_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply, ContinuousMap.const_apply, smul_eq_mul, mul_one]
      exact (div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr htx))).symm
  obtain ⟨η, hη_pos, hη⟩ := (Metric.tendsto_nhds_nhds.mp hf) 1 one_pos
  let K : Set (Set.Icc a b) := {t | η ≤ dist t x}
  have hr_cont_K : ContinuousOn (fun t : Set.Icc a b ↦ |r t|) K := by
    have hne : ∀ t ∈ K, (t : ℝ) ≠ x := fun t ht heq ↦ by
      have hdist : η ≤ |(t : ℝ) - x| := by simpa [K, Subtype.dist_eq, Real.dist_eq] using ht
      rw [heq, sub_self, abs_zero] at hdist; linarith
    refine (continuous_abs.comp_continuousOn (h.continuous.continuousOn.div (by fun_prop)
      fun t ht ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hne t ht)))).congr fun t ht ↦ ?_
    simp [r, h, d, hne t ht]
  obtain ⟨M, hM⟩ := (((isClosed_le continuous_const
    (continuous_id.dist continuous_const)).isCompact).image_of_continuousOn hr_cont_K).bddAbove
  let R : ℝ := max 1 M
  have hR0 : 0 ≤ R := zero_le_one.trans (le_max_left 1 M)
  have hr_bdd : ∀ t : Set.Icc a b, |r t| ≤ R := fun t ↦ by
    by_cases ht : dist t x < η
    · exact (show |r t| < 1 by simpa [r, Real.dist_eq] using hη ht).le.trans (le_max_left 1 M)
    · exact (hM ⟨t, not_lt.mp ht, rfl⟩).trans (le_max_right 1 M)
  have hc₂_nonneg : 0 ≤ c₂ :=
    ge_of_tendsto' hc₂ fun n ↦ mul_nonneg (hα n).le ((L n).centralMoment_two_nonneg x)
  have hrem_zero : Tendsto (fun n ↦ α n * L n h x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let ε' : ℝ := ε / (2 * (c₂ + 1))
    have hε'_pos : 0 < ε' := div_pos hε (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhds_nhds.mp hf) ε' hε'_pos
    have hpt : |h| ≤ ε' • (d ^ 2) + (R / δ ^ 2) • (d ^ 4) :=
      ContinuousMap.le_def.mpr fun t ↦ by
        change |h t| ≤ ε' * ((t : ℝ) - x) ^ 2 + R / δ ^ 2 * ((t : ℝ) - x) ^ 4
        rw [hhr t, abs_mul, abs_of_nonneg (sq_nonneg ((t : ℝ) - x))]
        by_cases htx : dist t x < δ
        · have hlt : |r t| < ε' := by simpa [r, Real.dist_eq] using hδ htx
          have h4 : 0 ≤ R / δ ^ 2 * ((t : ℝ) - x) ^ 4 :=
            mul_nonneg (div_nonneg hR0 (sq_nonneg δ)) (by positivity)
          nlinarith [sq_nonneg ((t : ℝ) - x)]
        · have hge : δ ≤ |(t : ℝ) - x| := by
            simpa [Subtype.dist_eq, Real.dist_eq] using not_lt.mp htx
          have h1 : 1 ≤ ((t : ℝ) - x) ^ 2 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ_pos)).mpr
            (by simpa [sq_abs] using pow_le_pow_left₀ hδ_pos.le hge 2)
          have hle_R := mul_le_mul_of_nonneg_right (hr_bdd t) (sq_nonneg ((t : ℝ) - x))
          have hR4 : R * ((t : ℝ) - x) ^ 2 ≤ R / δ ^ 2 * ((t : ℝ) - x) ^ 4 :=
            (mul_one (R * ((t : ℝ) - x) ^ 2)).symm.trans_le
              ((mul_le_mul_of_nonneg_left h1 (mul_nonneg hR0 (sq_nonneg _))).trans_eq (by ring))
          linarith [mul_nonneg hε'_pos.le (sq_nonneg ((t : ℝ) - x))]
    have hlim_bound : Tendsto (fun n ↦ ε' * (α n * (L n).centralMoment 2 x) +
        (R / δ ^ 2) * (α n * (L n).centralMoment 4 x)) atTop (𝓝 (ε' * c₂)) := by
      simpa using (hc₂.const_mul ε').add (hc₄.const_mul (R / δ ^ 2))
    have hε'c₂_lt : ε' * c₂ < ε / 2 := by
      dsimp [ε']; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_bound) (ε / 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero]
    have hmon : |L n h x| ≤
        ε' * (L n).centralMoment 2 x + (R / δ ^ 2) * (L n).centralMoment 4 x := by
      calc
        |L n h x| ≤ L n (ε' • (d ^ 2) + (R / δ ^ 2) • (d ^ 4)) x :=
          ((L n).abs_apply_le_apply_abs h x).trans ((L n).monotone hpt x)
        _ = ε' * (L n).centralMoment 2 x + (R / δ ^ 2) * (L n).centralMoment 4 x := by
          rw [map_add, map_smul, map_smul]
          simp only [add_apply, smul_apply, smul_eq_mul]
          dsimp [d]; rw [← centralMoment_def, ← centralMoment_def]
    have hLh : |α n * L n h x| ≤
        ε' * (α n * (L n).centralMoment 2 x) + (R / δ ^ 2) * (α n * (L n).centralMoment 4 x) := by
      rw [abs_mul, abs_of_pos (hα n)]; linarith [mul_le_mul_of_nonneg_left hmon (hα n).le]
    have hN_n := hN n hn; rw [Real.dist_eq] at hN_n
    linarith [le_abs_self (ε' * (α n * (L n).centralMoment 2 x) +
      (R / δ ^ 2) * (α n * (L n).centralMoment 4 x) - ε' * c₂)]
  have hdecomp : (fun n ↦ α n * (L n f x - f x)) = fun n ↦
      (α n * (L n 1 x - 1)) * f x + (α n * (L n).centralMoment 1 x) * d₁ +
        (α n * (L n).centralMoment 2 x) / 2 * d₂ + α n * L n h x := by
    ext n
    have hLn : L n f x = f x * L n 1 x + d₁ * (L n).centralMoment 1 x +
        d₂ / 2 * (L n).centralMoment 2 x + L n h x := by
      conv_lhs => rw [show f = f x • 1 + d₁ • d + (d₂ / 2) • (d ^ 2) + h by ext t; simp [h]]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [show L n d x = (L n).centralMoment 1 x by rw [centralMoment_def, pow_one],
        show L n (d ^ 2) x = (L n).centralMoment 2 x from rfl]
    rw [hLn]; ring
  rw [hdecomp]
  simpa using (((hc₀.mul_const (f x)).add (hc₁.mul_const d₁)).add
    ((hc₂.div_const 2).mul_const d₂)).add hrem_zero
end AbstractVoronovskaya
end PositiveLinearMap

namespace ContinuousMap
section KorovkinCounterexample
/-- Bounded linear operator on `C([0, 1], ℝ)` fixing `1, t, t^2` but not `t^3`. -/
noncomputable def korovkinCounterexampleCLM :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  .id ℝ _ + (ContinuousLinearMap.const (Set.Icc (0 : ℝ) 1) (R := ℝ) (M := ℝ)).comp
    (evalCLM ℝ ⟨0, by norm_num⟩ - (3 : ℝ) • evalCLM ℝ ⟨1 / 3, by norm_num⟩ +
      (3 : ℝ) • evalCLM ℝ ⟨2 / 3, by norm_num⟩ - evalCLM ℝ ⟨1, by norm_num⟩)

/-- Definitional equation for `ContinuousMap.korovkinCounterexampleCLM`. -/
lemma korovkinCounterexampleCLM_def : korovkinCounterexampleCLM =
    .id ℝ _ + (ContinuousLinearMap.const (Set.Icc (0 : ℝ) 1) (R := ℝ) (M := ℝ)).comp
      (evalCLM ℝ ⟨0, by norm_num⟩ - (3 : ℝ) • evalCLM ℝ ⟨1 / 3, by norm_num⟩ +
        (3 : ℝ) • evalCLM ℝ ⟨2 / 3, by norm_num⟩ - evalCLM ℝ ⟨1, by norm_num⟩) := rfl

@[simp, grind =]
theorem korovkinCounterexampleCLM_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Set.Icc (0 : ℝ) 1) :
    korovkinCounterexampleCLM f x = f x + (f ⟨0, by norm_num⟩ - 3 * f ⟨1 / 3, by norm_num⟩ +
      3 * f ⟨2 / 3, by norm_num⟩ - f ⟨1, by norm_num⟩) := by
  simp [korovkinCounterexampleCLM_def]

@[simp, grind =] theorem korovkinCounterexampleCLM_one : korovkinCounterexampleCLM 1 = 1 := by
  ext x; simp

@[simp, grind =] theorem korovkinCounterexampleCLM_id :
    korovkinCounterexampleCLM (restrict (Set.Icc (0 : ℝ) 1) (.id ℝ)) =
      restrict (Set.Icc (0 : ℝ) 1) (.id ℝ) := by ext x; simp; norm_num

@[simp, grind =] theorem korovkinCounterexampleCLM_sq :
    korovkinCounterexampleCLM (restrict (Set.Icc (0 : ℝ) 1) (.id ℝ) ^ 2) =
      restrict (Set.Icc (0 : ℝ) 1) (.id ℝ) ^ 2 := by ext x; simp; norm_num

/-- `korovkinCounterexampleCLM` fails to fix the cubic monomial `t ↦ t ^ 3`. -/
theorem korovkinCounterexampleCLM_cube_ne :
    korovkinCounterexampleCLM (restrict (Set.Icc (0 : ℝ) 1) (.id ℝ) ^ 3) ≠
      restrict (Set.Icc (0 : ℝ) 1) (.id ℝ) ^ 3 := fun h ↦ by
  have h0 := DFunLike.congr_fun h ⟨0, by norm_num⟩
  simp only [korovkinCounterexampleCLM_apply, pow_apply, restrict_apply, id_apply] at h0
  norm_num at h0

/-- Non-positivity witness: `korovkinCounterexampleCLM` is not monotone on `C([0, 1], ℝ)`. -/
theorem not_monotone_korovkinCounterexampleCLM : ¬ Monotone korovkinCounterexampleCLM :=
  fun hmono ↦ by
    let g : C(Set.Icc (0 : ℝ) 1, ℝ) := restrict (Set.Icc (0 : ℝ) 1) (.id ℝ) ^ 3
    have hLg : (korovkinCounterexampleCLM 0) ⟨0, by norm_num⟩ ≤
        (korovkinCounterexampleCLM g) ⟨0, by norm_num⟩ :=
      hmono (le_def.mpr fun x ↦ pow_nonneg x.property.1 3) ⟨0, by norm_num⟩
    simp only [map_zero, zero_apply, korovkinCounterexampleCLM_apply, g, pow_apply, restrict_apply,
      id_apply] at hLg
    norm_num at hLg

/-- Sharpness of positivity in Korovkin's theorem on `C([0, 1], ℝ)`. -/
theorem exists_clm_seq_fixes_monomials_not_tendsto :
    ∃ T : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ n, T n 1 = 1) ∧
      (∀ n, T n (restrict (Set.Icc (0 : ℝ) 1) (.id ℝ)) = restrict (Set.Icc (0 : ℝ) 1) (.id ℝ)) ∧
      (∀ n, T n (restrict (Set.Icc (0 : ℝ) 1) (.id ℝ) ^ 2) =
        restrict (Set.Icc (0 : ℝ) 1) (.id ℝ) ^ 2) ∧
      ∃ f : C(Set.Icc (0 : ℝ) 1, ℝ), ¬ Tendsto (fun n ↦ T n f) atTop (𝓝 f) :=
  ⟨fun _ ↦ korovkinCounterexampleCLM, fun _ ↦ korovkinCounterexampleCLM_one,
    fun _ ↦ korovkinCounterexampleCLM_id, fun _ ↦ korovkinCounterexampleCLM_sq,
    restrict (Set.Icc (0 : ℝ) 1) (.id ℝ) ^ 3,
    fun hlim ↦ korovkinCounterexampleCLM_cube_ne (tendsto_nhds_unique tendsto_const_nhds hlim)⟩
end KorovkinCounterexample
end ContinuousMap

section BernsteinVoronovskaya
/-- The `n`-th Bernstein operator `B_n` bundled as a positive linear map on `C([0, 1], ℝ)`. -/
noncomputable def bernsteinPosLinearMap (n : ℕ) :
    C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := bernsteinApproximation n
      map_add' := fun f g ↦ by
        ext x; simp [bernsteinApproximation.apply, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f ↦ by
        ext x; simp [bernsteinApproximation.apply, Finset.mul_sum, mul_left_comm] }
    fun f hf ↦ ContinuousMap.le_def.mpr fun x ↦ by
      change 0 ≤ bernsteinApproximation n f x; rw [bernsteinApproximation.apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg bernstein_nonneg (hf (bernstein.z k))

/-- Definitional equation for `bernsteinPosLinearMap`. -/
lemma bernsteinPosLinearMap_def (n : ℕ) :
    ⇑(bernsteinPosLinearMap n) = bernsteinApproximation n := rfl

@[simp, grind =]
theorem bernsteinPosLinearMap_apply (n : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    bernsteinPosLinearMap n f x = ∑ k : Fin (n + 1), bernstein n k x * f (bernstein.z k) := by
  simp [bernsteinPosLinearMap_def, bernsteinApproximation.apply]

@[simp, grind =] theorem bernsteinPosLinearMap_one (n : ℕ) : bernsteinPosLinearMap n 1 = 1 := by
  ext x; simp [bernstein.probability]

/-- Uniform convergence of `bernsteinPosLinearMap n f` to `f` for every `f : C([0, 1], ℝ)`. -/
theorem tendsto_bernsteinPosLinearMap (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ bernsteinPosLinearMap n f) atTop (𝓝 f) := bernsteinApproximation_uniform f

private noncomputable def lorentzPoly (n r : ℕ) : ℝ[X] :=
  ∑ ν ∈ Finset.range (n + 1),
    ((ν : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ r * bernsteinPolynomial ℝ n ν

private lemma lorentzPoly_zero (n : ℕ) : lorentzPoly n 0 = 1 := by
  simp [lorentzPoly, bernsteinPolynomial.sum]

private lemma lorentzPoly_one (n : ℕ) : lorentzPoly n 1 = 0 := by
  simp only [lorentzPoly, pow_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    bernsteinPolynomial.sum, mul_one]
  have h1 := bernsteinPolynomial.sum_smul ℝ n
  simp only [nsmul_eq_mul] at h1; rw [h1, sub_self]

private lemma mul_one_sub_X_derivative_bernsteinPolynomial (n ν : ℕ) :
    Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (bernsteinPolynomial ℝ n ν) =
      ((ν : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) * bernsteinPolynomial ℝ n ν := by
  by_cases hνn : ν ≤ n
  · rw [bernsteinPolynomial]
    rcases ν with _ | ν
    · rcases n with _ | n
      · simp
      · simp [Polynomial.derivative_pow]; ring
    · rcases Nat.eq_or_lt_of_le hνn with rfl | hlt
      · simp [Polynomial.derivative_pow]; ring
      · obtain ⟨m, hm⟩ : ∃ m, n - (ν + 1) = m + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
        have hnm : (n : ℝ[X]) = (ν : ℝ[X]) + 1 + (m : ℝ[X]) + 1 := by
          rw [show n = ν + 1 + (m + 1) by omega]; push_cast; ring
        rw [hm, Polynomial.derivative_mul, Polynomial.derivative_mul,
          Polynomial.derivative_natCast, zero_mul, zero_add, Polynomial.derivative_X_pow,
          Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
          Polynomial.derivative_X, hnm]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Polynomial.C_add,
          Polynomial.C_1, Polynomial.C_eq_natCast]; ring
  · simp [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hνn)]

private lemma lorentzPoly_succ_succ (n r : ℕ) :
    lorentzPoly n (r + 2) = Polynomial.X * (1 - Polynomial.X) *
      (Polynomial.derivative (lorentzPoly n (r + 1)) +
        ((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X]) * lorentzPoly n r) := by
  have hderiv : Polynomial.derivative (lorentzPoly n (r + 1)) =
      ∑ ν ∈ Finset.range (n + 1),
        (-(((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X])) *
            ((ν : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ r * bernsteinPolynomial ℝ n ν +
          ((ν : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ (r + 1) *
            Polynomial.derivative (bernsteinPolynomial ℝ n ν)) := by
    rw [lorentzPoly, map_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_natCast, Polynomial.derivative_mul, Polynomial.derivative_natCast,
      Polynomial.derivative_X]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Polynomial.C_add,
      Polynomial.C_1, Polynomial.C_eq_natCast, zero_mul, zero_add, mul_one, zero_sub]; ring
  rw [hderiv, lorentzPoly, lorentzPoly, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [show (-(((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X])) *
        ((ν : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ r * bernsteinPolynomial ℝ n ν +
      ((ν : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ (r + 1) *
        Polynomial.derivative (bernsteinPolynomial ℝ n ν)) +
      ((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X]) *
        (((ν : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ r * bernsteinPolynomial ℝ n ν) =
      ((ν : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ (r + 1) *
        Polynomial.derivative (bernsteinPolynomial ℝ n ν) by ring,
    pow_succ, mul_assoc, ← mul_one_sub_X_derivative_bernsteinPolynomial]; ring

private lemma lorentzPoly_two (n : ℕ) :
    lorentzPoly n 2 = (n : ℝ[X]) * Polynomial.X * (1 - Polynomial.X) := by
  rw [lorentzPoly_succ_succ n 0, lorentzPoly_one, lorentzPoly_zero]; simp; ring

private lemma lorentzPoly_three (n : ℕ) :
    lorentzPoly n 3 =
      (n : ℝ[X]) * Polynomial.X * (1 - Polynomial.X) * (1 - 2 * Polynomial.X) := by
  rw [lorentzPoly_succ_succ n 1, lorentzPoly_two, lorentzPoly_one]
  simp only [mul_zero, add_zero, Polynomial.derivative_mul, Polynomial.derivative_natCast,
    zero_mul, zero_add, Polynomial.derivative_X, Polynomial.derivative_sub,
    Polynomial.derivative_one]; ring

private lemma lorentzPoly_four (n : ℕ) :
    lorentzPoly n 4 = 3 * (n : ℝ[X]) ^ 2 * Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 +
      (n : ℝ[X]) * Polynomial.X * (1 - Polynomial.X) *
        (1 - 6 * Polynomial.X * (1 - Polynomial.X)) := by
  rw [lorentzPoly_succ_succ n 2, lorentzPoly_three, lorentzPoly_two]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
    Polynomial.derivative_X, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_ofNat]; push_cast; ring

private lemma centralMoment_bernstein_eq_eval_lorentzPoly {n : ℕ} (hn : n ≠ 0) (r : ℕ)
    (x : unitInterval) :
    (bernsteinPosLinearMap n).centralMoment r x =
      (lorentzPoly n r).eval (x : ℝ) / (n : ℝ) ^ r := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [PositiveLinearMap.centralMoment_def, bernsteinPosLinearMap_apply, lorentzPoly,
    Polynomial.eval_finsetSum, div_eq_mul_inv, Finset.sum_mul]
  let g : ℕ → ℝ := fun ν ↦ bernstein n ν x * (((ν : ℝ) / n - x) ^ r)
  have hsum : (∑ k : Fin (n + 1), bernstein n k x *
      ((ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)) ^ r) (bernstein.z k)) =
      ∑ ν ∈ Finset.range (n + 1), g ν := by
    rw [← Fin.sum_univ_eq_sum_range g]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [g, bernstein.z]
  rw [hsum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  dsimp [g]; rw [show bernstein n ν x = (bernsteinPolynomial ℝ n ν).eval (x : ℝ) by
    simp [bernstein_apply, bernsteinPolynomial],
    show ((ν : ℝ) / n - x) ^ r = ((ν : ℝ) - n * (x : ℝ)) ^ r * ((n : ℝ) ^ r)⁻¹ by
      rw [← div_eq_mul_inv, ← div_pow]; congr 1; field_simp]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_natCast, Polynomial.eval_X]; ring

/-- First central moment of `bernsteinPosLinearMap n` vanishes for `n ≠ 0`. -/
@[simp, grind =]
theorem bernsteinPosLinearMap_centralMoment_one {n : ℕ} (hn : n ≠ 0) (x : unitInterval) :
    (bernsteinPosLinearMap n).centralMoment 1 x = 0 := by
  rw [centralMoment_bernstein_eq_eval_lorentzPoly hn 1 x, lorentzPoly_one]; simp

/-- Exact second central moment `μ_{2, B_n}(x) = x (1 - x) / n` for `n ≠ 0`. -/
@[simp, grind =]
theorem bernsteinPosLinearMap_centralMoment_two {n : ℕ} (hn : n ≠ 0) (x : unitInterval) :
    (bernsteinPosLinearMap n).centralMoment 2 x = (x : ℝ) * (1 - x) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [centralMoment_bernstein_eq_eval_lorentzPoly hn 2 x, lorentzPoly_two]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one]; field_simp

/-- Exact fourth central moment of `bernsteinPosLinearMap n` for `n ≠ 0`. -/
theorem bernsteinPosLinearMap_centralMoment_four {n : ℕ} (hn : n ≠ 0) (x : unitInterval) :
    (bernsteinPosLinearMap n).centralMoment 4 x =
      3 * (x : ℝ) ^ 2 * (1 - x) ^ 2 / (n : ℝ) ^ 2 +
        (x : ℝ) * (1 - x) * (1 - 6 * (x : ℝ) * (1 - x)) / (n : ℝ) ^ 3 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [centralMoment_bernstein_eq_eval_lorentzPoly hn 4 x, lorentzPoly_four]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one]; field_simp

/-- Fourth-moment localization for Bernstein operators: `n * μ_{4, B_n}(x) → 0` as `n → ∞`. -/
theorem tendsto_mul_bernsteinPosLinearMap_centralMoment_four (x : unitInterval) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (bernsteinPosLinearMap n).centralMoment 4 x) atTop (𝓝 0) := by
  let A : ℝ := 3 * (x : ℝ) ^ 2 * (1 - x) ^ 2
  let B : ℝ := (x : ℝ) * (1 - x) * (1 - 6 * (x : ℝ) * (1 - x))
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine (by simpa using (hinv.const_mul A).add ((hinv.pow 2).const_mul B) :
    Tendsto (fun n : ℕ ↦ A * (n : ℝ)⁻¹ + B * (n : ℝ)⁻¹ ^ 2) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [bernsteinPosLinearMap_centralMoment_four hn x]; dsimp [A, B]; field_simp

/-- Voronovskaya's asymptotic theorem for Bernstein operators on `[0, 1]`. -/
theorem tendsto_bernsteinPosLinearMap_voronovskaya {x : unitInterval} {d₁ d₂ : ℝ}
    (f : C(unitInterval, ℝ))
    (hf : Tendsto (fun t : unitInterval ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (bernsteinPosLinearMap n f x - f x)) atTop
      (𝓝 ((x : ℝ) * (1 - x) / 2 * d₂)) := by
  let α : ℕ → ℝ := fun n ↦ if n = 0 then 1 else n
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by
    by_cases hn : n = 0 <;> simp [α, hn, Nat.pos_of_ne_zero]
  have hc₁ : Tendsto (fun n ↦ α n * (bernsteinPosLinearMap n).centralMoment 1 x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [bernsteinPosLinearMap_centralMoment_one hn])
  have hc₂ : Tendsto (fun n ↦ α n * (bernsteinPosLinearMap n).centralMoment 2 x) atTop
      (𝓝 ((x : ℝ) * (1 - x))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp [α, hn, bernsteinPosLinearMap_centralMoment_two hn, mul_div_cancel₀ _ hn'])
  have hc₄ : Tendsto (fun n ↦ α n * (bernsteinPosLinearMap n).centralMoment 4 x) atTop (𝓝 0) :=
    (tendsto_mul_bernsteinPosLinearMap_centralMoment_four x).congr' (by
      filter_upwards [eventually_ne_atTop 0] with n hn; simp [α, hn])
  have hvor := PositiveLinearMap.tendsto_voronovskaya bernsteinPosLinearMap hα_pos
    (by simp : Tendsto (fun n ↦ α n * (bernsteinPosLinearMap n 1 x - 1)) atTop (𝓝 0))
    hc₁ hc₂ hc₄ f hf
  rw [show 0 * f x + 0 * d₁ + (x : ℝ) * (1 - x) / 2 * d₂ = (x : ℝ) * (1 - x) / 2 * d₂ by ring]
    at hvor
  exact hvor.congr' (by filter_upwards [eventually_ne_atTop 0] with n hn; simp [α, hn])

/-- Non-vacuity witness on `[Nontrivial]` `C([0, 1], ℝ)` for Voronovskaya's theorem. -/
theorem exists_nontrivial_bernstein_voronovskaya_witness :
    ∃ (f : C(unitInterval, ℝ)) (x : unitInterval) (L : ℝ),
      L ≠ 0 ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) * (bernsteinPosLinearMap n f x - f x)) atTop (𝓝 L) := by
  let f : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ) ^ 2
  let x : unitInterval := ⟨1 / 2, by norm_num⟩
  refine ⟨f, x, 1 / 4, by norm_num, ?_⟩
  have h := tendsto_bernsteinPosLinearMap_voronovskaya (x := x) (d₁ := 1) (d₂ := 2) f
    (tendsto_const_nhds.congr fun t ↦ by
      by_cases htx : (t : ℝ) = x
      · simp [htx]
      · simp only [htx, ↓reduceIte, f, x, pow_apply, ContinuousMap.restrict_apply,
          ContinuousMap.id_apply]
        rw [show (t : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 - 1 * ((t : ℝ) - 1 / 2) -
          2 / 2 * ((t : ℝ) - 1 / 2) ^ 2 = 0 by ring, zero_div])
  rwa [show (x : ℝ) * (1 - x) / 2 * 2 = (1 / 4 : ℝ) by dsimp [x]; norm_num] at h

/-- Positive non-identity witness on `[Nontrivial]` `C([0, 1], ℝ)` for Korovkin's theorem. -/
theorem exists_posLinearMap_seq_ne_id_forall_tendsto :
    ∃ L : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) →ₚ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ n ≠ 0, L n ≠ PositiveLinearMap.id ℝ _) ∧
      ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), Tendsto (fun n ↦ L n f) atTop (𝓝 f) := by
  refine ⟨bernsteinPosLinearMap, fun n hn hEq ↦ ?_, tendsto_bernsteinPosLinearMap⟩
  let g := (ContinuousMap.restrict (Set.Icc (0 : ℝ) 1) (.id ℝ) - .const _ (1 / 2 : ℝ)) ^ 2
  have hx : bernsteinPosLinearMap n g ⟨1 / 2, by norm_num⟩ = g ⟨1 / 2, by norm_num⟩ :=
    DFunLike.congr_fun (DFunLike.congr_fun hEq g) ⟨1 / 2, by norm_num⟩
  have hm := bernsteinPosLinearMap_centralMoment_two hn ⟨1 / 2, by norm_num⟩
  rw [PositiveLinearMap.centralMoment_def] at hm
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (1 - 1 / 2) / n :=
    div_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  linarith [hm, hx, show g ⟨1 / 2, by norm_num⟩ = 0 by simp [g]]
end BernsteinVoronovskaya
end
