module

public import PaperLib.Geometry.Complex.CaratheodoryMetric
public import PaperLib.Geometry.Complex.KobayashiHyperbolicity
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph

import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Manifold Kobayashi Distances, Lempert Function, and Functoriality

Invariant hyperbolic distances on complex manifolds modelled on a complex normed space `E`,
developed under standard Lean axioms on top of `TauCeti.caratheodoryDist` and
`Complex.kobayashiDist`.

## Main declarations

* `Complex.holomorphicDiscs`, `Complex.mem_holomorphicDiscs_iff`,
  `Complex.mem_holomorphicDiscs_iff_mdifferentiable_unitBallOpens`,
  `Complex.const_mem_holomorphicDiscs`, `Complex.continuousOn_of_mem_holomorphicDiscs`,
  `Complex.continuous_unitBallOpens_of_mem_holomorphicDiscs`,
  `Complex.precomp_mem_holomorphicDiscs`, `Complex.comp_mem_holomorphicDiscs`,
  `Complex.exists_holomorphicDisc_lift_opens`: admissible holomorphic discs `ball (0 : ℂ) 1 → M`,
  equivalence with `unitBallOpens ℂ → M`, and lifting into open subsets `U : Opens E`.
* `Complex.caratheodoryPoincareDist`, `Complex.lempertFun`, `Complex.kobayashiManifoldDist`:
  Poincaré-normalized Carathéodory pseudodistance `c_M`, Lempert function `l_M`, and Kobayashi
  pseudodistance `k_M`, with `c_M ≤ k_M ≤ l_M`, `IsGreatest` pseudodistance characterization,
  `artanh` bridge to `TauCeti.caratheodoryDist`, and finiteness on connected complex manifolds.
* `Complex.caratheodoryPoincareDist_map_le`, `Complex.caratheodoryPoincareDist_of_diffeomorph`,
  `Complex.lempertFun_map_le`, `Complex.lempertFun_of_diffeomorph`,
  `Complex.kobayashiManifoldDist_map_le`, `Complex.kobayashiManifoldDist_of_diffeomorph`:
  holomorphic distance contraction and biholomorphism invariance.

## References

* Anand Chavan, *Rigidity of Kobayashi isometries of a class of 2-dimensional Lempert
  manifolds*, arXiv:2509.05480 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TopologicalSpace Topology TauCeti
open scoped ComplexConjugate ContDiff ENNReal Manifold Pointwise

namespace Complex

/-! ### 1. Holomorphic discs into a complex manifold -/

section HolomorphicDiscs

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Family `𝒪(𝔻, M)` of holomorphic discs into a complex manifold `M`, represented as ambient maps
`f : ℂ → M` that are `MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E)` on `Metric.ball (0 : ℂ) 1`. -/
def holomorphicDiscs : Set (ℂ → M) :=
  {f | MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f (Metric.ball (0 : ℂ) 1)}

/-- Definitional unfolding of `Complex.holomorphicDiscs`. -/
theorem holomorphicDiscs_def :
    holomorphicDiscs E M = {f | MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f (Metric.ball (0 : ℂ) 1)} := by
  rfl

variable {E M}

@[simp, grind =]
theorem mem_holomorphicDiscs_iff {f : ℂ → M} :
    f ∈ holomorphicDiscs E M ↔ MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f (Metric.ball (0 : ℂ) 1) := by
  rfl

/-- An ambient map `f : ℂ → M` belongs to `holomorphicDiscs E M` if and only if its restriction to
`unitBallOpens ℂ` is globally `MDifferentiable`. -/
theorem mem_holomorphicDiscs_iff_mdifferentiable_unitBallOpens {f : ℂ → M} :
    f ∈ holomorphicDiscs E M ↔
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun z : unitBallOpens ℂ ↦ f z.val) := by
  rw [mem_holomorphicDiscs_iff]
  refine ⟨fun hf z ↦ ?_, fun hf w hw ↦ ?_⟩
  · have hz : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (mem_unitBallOpens.mp z.property)
    exact Manifold.mdifferentiableAt_comp_subtype_val_iff.mpr
      (hf.mdifferentiableAt (isOpen_ball.mem_nhds hz))
  · have hw' : w ∈ unitBallOpens ℂ := mem_unitBallOpens.mpr (mem_ball_zero_iff.mp hw)
    exact (Manifold.mdifferentiableAt_comp_subtype_val_iff.mp
      (hf ⟨w, hw'⟩)).mdifferentiableWithinAt

/-- Every constant map `ℂ → M` is a holomorphic disc. -/
theorem const_mem_holomorphicDiscs (p : M) : (fun _ : ℂ ↦ p) ∈ holomorphicDiscs E M :=
  mdifferentiableOn_const

/-- Holomorphic discs are continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn_of_mem_holomorphicDiscs {f : ℂ → M} (hf : f ∈ holomorphicDiscs E M) :
    ContinuousOn f (Metric.ball (0 : ℂ) 1) :=
  hf.continuousOn

/-- Restricting a holomorphic disc to `unitBallOpens ℂ` yields a continuous map. -/
theorem continuous_unitBallOpens_of_mem_holomorphicDiscs {f : ℂ → M}
    (hf : f ∈ holomorphicDiscs E M) : Continuous (fun z : unitBallOpens ℂ ↦ f z.val) :=
  (mem_holomorphicDiscs_iff_mdifferentiable_unitBallOpens.mp hf).continuous

/-- Precomposing a holomorphic disc with a holomorphic self-map of `Metric.ball (0 : ℂ) 1`
produces a holomorphic disc. -/
theorem precomp_mem_holomorphicDiscs {f : ℂ → M} (hf : f ∈ holomorphicDiscs E M) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hmaps : MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    (f ∘ g) ∈ holomorphicDiscs E M := fun z hz ↦
  ((hf.mdifferentiableAt (isOpen_ball.mem_nhds (hmaps hz))).comp z
    (hg.differentiableAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt).mdifferentiableWithinAt

/-- Postcomposing a holomorphic disc with a holomorphic map of complex manifolds yields a
holomorphic disc. -/
theorem comp_mem_holomorphicDiscs {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] {Φ : M → N}
    (hΦ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') Φ) {f : ℂ → M} (hf : f ∈ holomorphicDiscs E M) :
    (Φ ∘ f) ∈ holomorphicDiscs E' N := fun z hz ↦
  ((hΦ (f z)).comp z (hf.mdifferentiableAt (isOpen_ball.mem_nhds hz))).mdifferentiableWithinAt

/-- Lift of a holomorphic map `g : ℂ → E` mapping `Metric.ball (0 : ℂ) 1` into `U : Opens E` to an
admissible holomorphic disc `φ ∈ holomorphicDiscs E U`. -/
theorem exists_holomorphicDisc_lift_opens {U : Opens E} (hU : (U : Set E).Nonempty) {g : ℂ → E}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hg_maps : ∀ ζ : ℂ, ‖ζ‖ < 1 → g ζ ∈ U) :
    ∃ φ ∈ holomorphicDiscs E U, ∀ ζ : ℂ, ‖ζ‖ < 1 → (φ ζ : E) = g ζ := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU
  let φ : ℂ → U := fun ζ ↦ if hζ : ‖ζ‖ < 1 then ⟨g ζ, hg_maps ζ hζ⟩ else ⟨u₀, hu₀⟩
  have hval : ∀ ζ : ℂ, ‖ζ‖ < 1 → (φ ζ : E) = g ζ := fun ζ hζ ↦ by
    dsimp only [φ]; rw [dite_eq_left hζ]
  have hφ_disc : φ ∈ holomorphicDiscs E U := by
    rw [mem_holomorphicDiscs_iff_mdifferentiable_unitBallOpens]
    intro z
    rw [← Manifold.mdifferentiableAt_subtype_val_comp_iff]
    have heq : (Subtype.val : U → E) ∘ (fun w : unitBallOpens ℂ ↦ φ w.val) = g ∘ Subtype.val := by
      ext w; exact hval w.val (mem_unitBallOpens.mp w.property)
    rw [heq, Manifold.mdifferentiableAt_comp_subtype_val_iff]
    exact (hg_diff.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr (mem_unitBallOpens.mp z.property)))).mdifferentiableAt
  exact ⟨φ, hφ_disc, hval⟩

end HolomorphicDiscs

/-! ### 2. Poincaré-normalized Carathéodory distance, Lempert function, and Kobayashi distance -/

section ManifoldInvariantDistances

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Poincaré-normalized Carathéodory pseudodistance `c_M(z, w) ∈ [0, ∞]` on a complex manifold
`M`, defined as `sup {ρ(F z, F w) | F ∈ 𝒪(M, 𝔻)}` where `ρ = TauCeti.hyperbolicDist`. -/
noncomputable def caratheodoryPoincareDist (z w : M) : ℝ≥0∞ :=
  sSup {d : ℝ≥0∞ | ∃ F : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧
    (∀ p : M, F p ∈ Metric.ball (0 : ℂ) 1) ∧ d = ENNReal.ofReal (hyperbolicDist (F z) (F w))}

theorem caratheodoryPoincareDist_def (z w : M) :
    caratheodoryPoincareDist E M z w =
      sSup {d : ℝ≥0∞ | ∃ F : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧
        (∀ p : M, F p ∈ Metric.ball (0 : ℂ) 1) ∧
        d = ENNReal.ofReal (hyperbolicDist (F z) (F w))} := by
  rfl

/-- Lempert function `l_M(z, w) ∈ [0, ∞]` on a complex manifold `M`, defined as the infimum of
`ρ(σ, ζ)` over holomorphic discs `f : 𝔻 → M` with `f σ = z` and `f ζ = w`. -/
noncomputable def lempertFun (z w : M) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | ∃ (f : ℂ → M) (σ ζ : ℂ), f ∈ holomorphicDiscs E M ∧
    σ ∈ Metric.ball (0 : ℂ) 1 ∧ ζ ∈ Metric.ball (0 : ℂ) 1 ∧ f σ = z ∧ f ζ = w ∧
    d = ENNReal.ofReal (hyperbolicDist σ ζ)}

theorem lempertFun_def (z w : M) :
    lempertFun E M z w =
      sInf {d : ℝ≥0∞ | ∃ (f : ℂ → M) (σ ζ : ℂ), f ∈ holomorphicDiscs E M ∧
        σ ∈ Metric.ball (0 : ℂ) 1 ∧ ζ ∈ Metric.ball (0 : ℂ) 1 ∧ f σ = z ∧ f ζ = w ∧
        d = ENNReal.ofReal (hyperbolicDist σ ζ)} := by
  rfl

/-- Kobayashi pseudodistance `k_M(z, w) ∈ [0, ∞]` on a complex manifold `M`, defined via chains of
holomorphic discs `Complex.kobayashiDist (holomorphicDiscs E M)`. -/
noncomputable def kobayashiManifoldDist (z w : M) : ℝ≥0∞ :=
  Complex.kobayashiDist (holomorphicDiscs E M) z w

theorem kobayashiManifoldDist_def (z w : M) :
    kobayashiManifoldDist E M z w = Complex.kobayashiDist (holomorphicDiscs E M) z w := by
  rfl

variable {E M}

/-- Lower bound for `caratheodoryPoincareDist` from a global holomorphic map into the unit disc. -/
theorem le_caratheodoryPoincareDist (z w : M) {F : M → ℂ}
    (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F) (hmaps : ∀ p : M, F p ∈ Metric.ball (0 : ℂ) 1) :
    ENNReal.ofReal (hyperbolicDist (F z) (F w)) ≤ caratheodoryPoincareDist E M z w :=
  le_sSup ⟨F, hF, hmaps, rfl⟩

/-- Upper-bound characterization of `caratheodoryPoincareDist`. -/
theorem caratheodoryPoincareDist_le (z w : M) {B : ℝ≥0∞}
    (hB : ∀ F : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F →
      (∀ p : M, F p ∈ Metric.ball (0 : ℂ) 1) →
      ENNReal.ofReal (hyperbolicDist (F z) (F w)) ≤ B) :
    caratheodoryPoincareDist E M z w ≤ B := by
  refine sSup_le ?_
  rintro _ ⟨F, hF, hmaps, rfl⟩
  exact hB F hF hmaps

@[simp]
theorem caratheodoryPoincareDist_self (z : M) : caratheodoryPoincareDist E M z z = 0 :=
  nonpos_iff_eq_zero.mp (caratheodoryPoincareDist_le z z fun _ _ _ ↦ by simp)

/-- Symmetry of `caratheodoryPoincareDist`. -/
theorem caratheodoryPoincareDist_symm (z w : M) :
    caratheodoryPoincareDist E M z w = caratheodoryPoincareDist E M w z := by
  rw [caratheodoryPoincareDist_def, caratheodoryPoincareDist_def]
  congr 1; ext d; simp only [Set.mem_ofPred_eq, hyperbolicDist_comm]

/-- Triangle inequality for `caratheodoryPoincareDist`. -/
theorem caratheodoryPoincareDist_triangle (x y z : M) :
    caratheodoryPoincareDist E M x z ≤
      caratheodoryPoincareDist E M x y + caratheodoryPoincareDist E M y z := by
  refine caratheodoryPoincareDist_le x z fun F hF hmaps ↦ ?_
  have htri := hyperbolicDist_triangle (hmaps x) (hmaps z) (hmaps y)
  calc ENNReal.ofReal (hyperbolicDist (F x) (F z))
      ≤ ENNReal.ofReal (hyperbolicDist (F x) (F y) + hyperbolicDist (F y) (F z)) :=
        ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal (hyperbolicDist (F x) (F y)) +
          ENNReal.ofReal (hyperbolicDist (F y) (F z)) :=
        ENNReal.ofReal_add (hyperbolicDist_nonneg _ _) (hyperbolicDist_nonneg _ _)
    _ ≤ caratheodoryPoincareDist E M x y + caratheodoryPoincareDist E M y z :=
        add_le_add (le_caratheodoryPoincareDist x y hF hmaps)
          (le_caratheodoryPoincareDist y z hF hmaps)

/-- **Exact bridge between `caratheodoryPoincareDist` and `caratheodoryDist`**: whenever
`caratheodoryDist E M z w < 1`, `caratheodoryPoincareDist E M z w` equals
`ENNReal.ofReal (Real.artanh (caratheodoryDist E M z w))`. -/
theorem caratheodoryPoincareDist_eq_ofReal_artanh {z w : M}
    (hlt : caratheodoryDist E M z w < 1) :
    caratheodoryPoincareDist E M z w =
      ENNReal.ofReal (Real.artanh (caratheodoryDist E M z w)) := by
  set c := caratheodoryDist E M z w
  have hc_nn : 0 ≤ c := caratheodoryDist_nonneg z w
  have hupp : caratheodoryPoincareDist E M z w ≤ ENNReal.ofReal (Real.artanh c) := by
    refine caratheodoryPoincareDist_le z w fun F hF hmaps ↦ ?_
    rw [hyperbolicDist_def]
    exact ENNReal.ofReal_le_ofReal (Real.artanh_le_artanh
      (by linarith [pseudoHyperbolicExpr_nonneg (F z) (F w)]) hlt
      (le_caratheodoryDist z w hF hmaps))
  have htop : caratheodoryPoincareDist E M z w ≠ ⊤ :=
    ne_of_lt (hupp.trans_lt ENNReal.ofReal_lt_top)
  refine le_antisymm hupp ?_
  rcases hc_nn.eq_or_lt with h0 | hc_pos
  · simp [← h0]
  · refine (ENNReal.ofReal_le_iff_le_toReal htop).mpr ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hεa : Real.artanh c ≤ ε
    · linarith [ENNReal.toReal_nonneg (a := caratheodoryPoincareDist E M z w)]
    · push Not at hεa
      set r := Real.artanh c - ε
      have hc_Ioo : c ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hlt⟩
      have htanh_lt : Real.tanh r < c := by
        have h := Real.tanh_strictMono (sub_lt_self (Real.artanh c) hε)
        rwa [Real.tanh_artanh hc_Ioo] at h
      have hne : {s : ℝ | ∃ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ∧
          (∀ p : M, f p ∈ Metric.ball (0 : ℂ) 1) ∧
          s = pseudoHyperbolicExpr (f z) (f w)}.Nonempty :=
        ⟨0, fun _ ↦ 0, mdifferentiable_const, fun _ ↦ mem_ball_self zero_lt_one, by simp⟩
      obtain ⟨_, ⟨F, hF, hmaps, rfl⟩, hFp⟩ := exists_lt_of_lt_csSup hne
        (by rwa [← caratheodoryDist_def])
      have hFp_lt : pseudoHyperbolicExpr (F z) (F w) < 1 :=
        pseudoHyperbolicExpr_lt_one_of_mem_ball (hmaps z) (hmaps w)
      have hr_le : r ≤ hyperbolicDist (F z) (F w) := by
        rw [hyperbolicDist_def, ← Real.artanh_tanh r]
        exact Real.artanh_le_artanh (Real.neg_one_lt_tanh r) hFp_lt hFp.le
      have htoReal : r ≤ (caratheodoryPoincareDist E M z w).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal htop).mp
          ((ENNReal.ofReal_le_ofReal hr_le).trans (le_caratheodoryPoincareDist z w hF hmaps))
      linarith

/-- `caratheodoryPoincareDist E M z w < ⊤` holds if and only if `caratheodoryDist E M z w < 1`. -/
theorem caratheodoryPoincareDist_lt_top_iff {z w : M} :
    caratheodoryPoincareDist E M z w < ⊤ ↔ caratheodoryDist E M z w < 1 := by
  refine ⟨fun htop ↦ ?_, fun hlt ↦ ?_⟩
  · set R := (caratheodoryPoincareDist E M z w).toReal
    refine lt_of_le_of_lt (caratheodoryDist_le z w fun F hF hmaps ↦ ?_) (Real.tanh_lt_one R)
    have hle : ENNReal.ofReal (hyperbolicDist (F z) (F w)) ≤ ENNReal.ofReal R := by
      rw [ENNReal.ofReal_toReal htop.ne]
      exact le_caratheodoryPoincareDist z w hF hmaps
    have hR : hyperbolicDist (F z) (F w) ≤ R :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    have hp_Ioo : pseudoHyperbolicExpr (F z) (F w) ∈ Ioo (-1 : ℝ) 1 :=
      pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps z))
        (mem_ball_zero_iff.mp (hmaps w))
    rw [hyperbolicDist_def] at hR
    have ht := Real.tanh_strictMono.monotone hR
    rwa [Real.tanh_artanh hp_Ioo] at ht
  · rw [caratheodoryPoincareDist_eq_ofReal_artanh (E := E) (M := M) hlt]
    exact ENNReal.ofReal_lt_top

/-- When `caratheodoryPoincareDist E M z w < ⊤`, `caratheodoryDist E M z w` is recovered as
`Real.tanh (caratheodoryPoincareDist E M z w).toReal`. -/
theorem caratheodoryDist_eq_tanh_toReal {z w : M}
    (htop : caratheodoryPoincareDist E M z w < ⊤) :
    caratheodoryDist E M z w = Real.tanh (caratheodoryPoincareDist E M z w).toReal := by
  have hlt := caratheodoryPoincareDist_lt_top_iff.mp htop
  rw [caratheodoryPoincareDist_eq_ofReal_artanh (E := E) (M := M) hlt,
    ENNReal.toReal_ofReal (Real.artanh_nonneg (caratheodoryDist_nonneg (E := E) (M := M) z w)),
    Real.tanh_artanh ⟨by linarith [caratheodoryDist_nonneg (E := E) (M := M) z w], hlt⟩]

/-- Single-disc upper bound for `lempertFun`. -/
theorem lempertFun_le {f : ℂ → M} (hf : f ∈ holomorphicDiscs E M) {σ ζ : ℂ}
    (hσ : σ ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    lempertFun E M (f σ) (f ζ) ≤ ENNReal.ofReal (hyperbolicDist σ ζ) :=
  sInf_le ⟨f, σ, ζ, hf, hσ, hζ, rfl, rfl, rfl⟩

/-- Lower-bound characterization of `lempertFun`. -/
theorem le_lempertFun (z w : M) {B : ℝ≥0∞}
    (hB : ∀ (f : ℂ → M) (σ ζ : ℂ), f ∈ holomorphicDiscs E M →
      σ ∈ Metric.ball (0 : ℂ) 1 → ζ ∈ Metric.ball (0 : ℂ) 1 → f σ = z → f ζ = w →
      B ≤ ENNReal.ofReal (hyperbolicDist σ ζ)) :
    B ≤ lempertFun E M z w := by
  refine le_sInf ?_
  rintro _ ⟨f, σ, ζ, hf, hσ, hζ, hfz, hfw, rfl⟩
  exact hB f σ ζ hf hσ hζ hfz hfw

@[simp]
theorem lempertFun_self (z : M) : lempertFun E M z z = 0 :=
  nonpos_iff_eq_zero.mp (by
    simpa using lempertFun_le (const_mem_holomorphicDiscs (E := E) z)
      (mem_ball_self zero_lt_one) (mem_ball_self zero_lt_one))

/-- Symmetry of `lempertFun`. -/
theorem lempertFun_symm (z w : M) : lempertFun E M z w = lempertFun E M w z := by
  suffices h : ∀ u v : M, lempertFun E M u v ≤ lempertFun E M v u from
    le_antisymm (h z w) (h w z)
  intro u v; refine le_sInf ?_
  rintro _ ⟨f, σ, ζ, hf, hσ, hζ, rfl, rfl, rfl⟩
  rw [hyperbolicDist_comm]
  exact lempertFun_le hf hζ hσ

@[simp]
theorem kobayashiManifoldDist_self (z : M) : kobayashiManifoldDist E M z z = 0 :=
  Complex.kobayashiDist_self _ z

/-- Symmetry of `kobayashiManifoldDist`. -/
theorem kobayashiManifoldDist_symm (z w : M) :
    kobayashiManifoldDist E M z w = kobayashiManifoldDist E M w z :=
  Complex.kobayashiDist_symm _ z w

/-- Triangle inequality for `kobayashiManifoldDist`. -/
theorem kobayashiManifoldDist_triangle (x y z : M) :
    kobayashiManifoldDist E M x z ≤
      kobayashiManifoldDist E M x y + kobayashiManifoldDist E M y z :=
  Complex.kobayashiDist_triangle _ x y z

/-- **Upper comparison `k_M ≤ l_M`**: the Kobayashi pseudodistance is bounded above by the Lempert
function. -/
theorem kobayashiManifoldDist_le_lempertFun (z w : M) :
    kobayashiManifoldDist E M z w ≤ lempertFun E M z w := by
  refine le_sInf ?_
  rintro _ ⟨f, σ, ζ, hf, hσ, hζ, rfl, rfl, rfl⟩
  exact Complex.kobayashiDist_le_hyperbolicDist hf hσ hζ

/-- **Lower comparison `c_M ≤ k_M`**: the Poincaré-normalized Carathéodory pseudodistance is bounded
above by the Kobayashi pseudodistance. -/
theorem caratheodoryPoincareDist_le_kobayashiManifoldDist (z w : M) :
    caratheodoryPoincareDist E M z w ≤ kobayashiManifoldDist E M z w := by
  refine caratheodoryPoincareDist_le z w fun F hF hmaps ↦ ?_
  rw [kobayashiManifoldDist_def, Complex.kobayashiDist_def]
  refine le_sInf ?_
  rintro _ ⟨n, p, φ, a, b, hp0, hpn, hchain, rfl⟩
  have hstep : ∀ k : ℕ, (hk : k ≤ n) →
      hyperbolicDist (F (p 0)) (F (p ⟨k, Nat.lt_succ_of_le hk⟩)) ≤
        ∑ j : Fin n, if (j : ℕ) < k then hyperbolicDist (a j) (b j) else 0 := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; let j₀ : Fin n := ⟨k, hk⟩
      obtain ⟨hφ, ha, hb, hpa, hpb⟩ := hchain j₀
      have htri := hyperbolicDist_triangle (hmaps (p 0))
        (hmaps (p ⟨k + 1, Nat.lt_succ_of_le hk⟩))
        (hmaps (p ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩))
      have hFφ_diff : DifferentiableOn ℂ (F ∘ φ j₀) (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦
        (mdifferentiableAt_iff_differentiableAt.mp
          ((hF _).comp ζ (hφ.mdifferentiableAt (isOpen_ball.mem_nhds hζ)))).differentiableWithinAt
      have hsp := hyperbolicDist_map_le hFφ_diff (fun ζ _ ↦ hmaps _) ha hb
      change hyperbolicDist (F (φ j₀ (a j₀))) (F (φ j₀ (b j₀))) ≤ _ at hsp
      rw [hpa, hpb] at hsp
      have hsum_step :
          (∑ j : Fin n, if (j : ℕ) < k + 1 then hyperbolicDist (a j) (b j) else 0) =
            (∑ j : Fin n, if (j : ℕ) < k then hyperbolicDist (a j) (b j) else 0) +
              hyperbolicDist (a j₀) (b j₀) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        simp only [j₀, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false]
        have hrest : ∑ x ∈ Finset.univ.erase j₀,
            (if (x : ℕ) < k + 1 then hyperbolicDist (a x) (b x) else 0) =
            ∑ x ∈ Finset.univ.erase j₀,
            (if (x : ℕ) < k then hyperbolicDist (a x) (b x) else 0) :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hne : (x : ℕ) ≠ k := fun h ↦ Finset.ne_of_mem_erase hx (Fin.ext h)
            simp only [Nat.lt_succ_iff_lt_or_eq, hne, or_false]
        rw [hrest]; ring
      rw [hsum_step]; exact htri.trans (add_le_add (ih (Nat.le_of_lt hk)) hsp)
  have htot := hstep n le_rfl
  simp only [Fin.is_lt, ↓reduceIte] at htot
  rw [show (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n from rfl, hp0, hpn] at htot
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hyperbolicDist_nonneg _ _]
  exact ENNReal.ofReal_le_ofReal htot

/-- Any function `d : M → M → ℝ≥0∞` vanishing on the diagonal, satisfying the triangle inequality,
and bounded above by `lempertFun E M` is bounded above by `kobayashiManifoldDist E M`. -/
theorem le_kobayashiManifoldDist_of_le_lempertFun {d : M → M → ℝ≥0∞}
    (hself : ∀ x : M, d x x = 0) (htri : ∀ x y z : M, d x z ≤ d x y + d y z)
    (hle : ∀ x y : M, d x y ≤ lempertFun E M x y) (x y : M) :
    d x y ≤ kobayashiManifoldDist E M x y := by
  rw [kobayashiManifoldDist_def, Complex.kobayashiDist_def]
  refine le_sInf ?_
  rintro _ ⟨n, p, φ, a, b, hp0, hpn, hchain, rfl⟩
  have hstep : ∀ k : ℕ, (hk : k ≤ n) →
      d (p 0) (p ⟨k, Nat.lt_succ_of_le hk⟩) ≤
        ∑ j : Fin n,
          if (j : ℕ) < k then ENNReal.ofReal (hyperbolicDist (a j) (b j)) else 0 := by
    intro k; induction k with
    | zero => intro _; simp [hself]
    | succ k ih =>
      intro hk; let j₀ : Fin n := ⟨k, hk⟩
      obtain ⟨hφ, ha, hb, hpa, hpb⟩ := hchain j₀
      have hd_step : d (p ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩)
          (p ⟨k + 1, Nat.lt_succ_of_le hk⟩) ≤ ENNReal.ofReal (hyperbolicDist (a j₀) (b j₀)) := by
        calc d (p j₀.castSucc) (p j₀.succ)
            ≤ lempertFun E M (p j₀.castSucc) (p j₀.succ) := hle _ _
          _ = lempertFun E M (φ j₀ (a j₀)) (φ j₀ (b j₀)) := by rw [hpa, hpb]
          _ ≤ ENNReal.ofReal (hyperbolicDist (a j₀) (b j₀)) := lempertFun_le hφ ha hb
      have hsum_step : (∑ j : Fin n, if (j : ℕ) < k + 1 then
            ENNReal.ofReal (hyperbolicDist (a j) (b j)) else 0) =
          (∑ j : Fin n, if (j : ℕ) < k then
            ENNReal.ofReal (hyperbolicDist (a j) (b j)) else 0) +
            ENNReal.ofReal (hyperbolicDist (a j₀) (b j₀)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        simp only [j₀, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, zero_add]
        have hrest : ∑ x ∈ Finset.univ.erase j₀,
            (if (x : ℕ) < k + 1 then ENNReal.ofReal (hyperbolicDist (a x) (b x)) else 0) =
            ∑ x ∈ Finset.univ.erase j₀,
            (if (x : ℕ) < k then ENNReal.ofReal (hyperbolicDist (a x) (b x)) else 0) :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hne : (x : ℕ) ≠ k := fun h ↦ Finset.ne_of_mem_erase hx (Fin.ext h)
            simp only [Nat.lt_succ_iff_lt_or_eq, hne, or_false]
        rw [hrest, add_comm]
      rw [hsum_step]
      exact (htri _ _ _).trans (add_le_add (ih (Nat.le_of_lt hk)) hd_step)
  have htot := hstep n le_rfl
  simp only [Fin.is_lt, ↓reduceIte] at htot
  rwa [show (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n from rfl, hp0, hpn] at htot

/-- **Largest pseudodistance characterization of `kobayashiManifoldDist`**: `k_M` is the greatest
`ℝ≥0∞`-valued pseudodistance on `M` bounded above by `lempertFun E M`. -/
theorem isGreatest_kobayashiManifoldDist :
    IsGreatest {d : M → M → ℝ≥0∞ | (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧ d ≤ lempertFun E M}
      (kobayashiManifoldDist E M) :=
  ⟨⟨kobayashiManifoldDist_self, kobayashiManifoldDist_symm, kobayashiManifoldDist_triangle,
      kobayashiManifoldDist_le_lempertFun⟩,
    fun _ ⟨hself, _, htri, hle⟩ x y ↦ le_kobayashiManifoldDist_of_le_lempertFun hself htri hle x y⟩

/-- Local chart Lempert bound: inside a ball of radius `R` in `(chartAt E p).target`, `lempertFun`
is bounded by the radial hyperbolic distance `artanh (‖chartAt E p q - chartAt E p p‖ / R)`. -/
private lemma lempertFun_le_of_mem_chart_ball [IsManifold 𝓘(ℂ, E) 1 M] {p q : M} {R : ℝ}
    (hR : 0 < R) (hball : Metric.ball (chartAt E p p) R ⊆ (chartAt E p).target)
    (hq_src : q ∈ (chartAt E p).source) (hq_ball : chartAt E p q ∈ Metric.ball (chartAt E p p) R) :
    lempertFun E M p q ≤
      ENNReal.ofReal (Real.artanh (‖chartAt E p q - chartAt E p p‖ / R)) := by
  let e := chartAt E p
  set v := e q - e p
  have hv_lt : ‖v‖ < R := by simpa [v, dist_eq_norm] using mem_ball.mp hq_ball
  by_cases hv0 : v = 0
  · have hqp : q = p := by
      have heq : e q = e p := sub_eq_zero.mp hv0
      rw [← e.left_inv hq_src, heq, e.left_inv (mem_chart_source E p)]
    subst hqp; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u : E := ((R / ‖v‖ : ℝ) : ℂ) • v
    have hu_norm : ‖u‖ = R := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hv_pos.ne']
    let g : ℂ → E := fun ζ ↦ e p + ζ • u
    have hg_maps : MapsTo g (Metric.ball (0 : ℂ) 1) e.target := fun ζ hζ ↦ hball <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm]
      exact (mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hζ) hR).trans_eq (one_mul R)
    have hg_diff : Differentiable ℂ g :=
      (differentiable_const (e p)).add (differentiable_id.smul_const u)
    have hsymm_md : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm e.target :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := p)).mdifferentiableOn one_ne_zero
    have hf_disc : (e.symm ∘ g) ∈ holomorphicDiscs E M := fun ζ hζ ↦
      ((hsymm_md.mdifferentiableAt (e.open_target.mem_nhds (hg_maps hζ))).comp ζ
        (hg_diff.differentiableAt.mdifferentiableAt)).mdifferentiableWithinAt
    let ζ₀ : ℂ := ((‖v‖ / R : ℝ) : ℂ)
    have hζ₀_norm : ‖ζ₀‖ = ‖v‖ / R := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hζ₀_mem : ζ₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hζ₀_norm, div_lt_one hR]; exact hv_lt
    have hf0 : (e.symm ∘ g) 0 = p := by
      simp [g, e, (chartAt E p).left_inv (mem_chart_source E p)]
    have hfζ₀ : (e.symm ∘ g) ζ₀ = q := by
      have hsmul : ζ₀ • u = v := by
        dsimp only [ζ₀, u]
        rw [smul_smul, ← Complex.ofReal_mul,
          show ‖v‖ / R * (R / ‖v‖) = 1 by field_simp [hv_pos.ne', hR.ne'],
          Complex.ofReal_one, one_smul]
      change e.symm (e p + ζ₀ • u) = q
      rw [hsmul, add_sub_cancel, e.left_inv hq_src]
    have hlem := lempertFun_le hf_disc (mem_ball_self zero_lt_one) hζ₀_mem
    rwa [hf0, hfζ₀, hyperbolicDist_comm, hyperbolicDist_zero_right, hζ₀_norm] at hlem

/-- On a connected complex `C^1` manifold, `kobayashiManifoldDist E M z w < ⊤` for all `z, w`. -/
theorem kobayashiManifoldDist_lt_top [ConnectedSpace M] [IsManifold 𝓘(ℂ, E) 1 M] (z w : M) :
    kobayashiManifoldDist E M z w < ⊤ := by
  let S : Set M := {q : M | kobayashiManifoldDist E M z q < ⊤}
  have hnhds : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ q ∈ U, kobayashiManifoldDist E M p q < ⊤ := fun p ↦ by
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (chartAt E p).open_target (chartAt E p p)
      ((chartAt E p).map_source (mem_chart_source E p))
    refine ⟨(chartAt E p).source ∩ chartAt E p ⁻¹' Metric.ball (chartAt E p p) R,
      Filter.inter_mem ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
        (((chartAt E p).continuousAt (mem_chart_source E p)).preimage_mem_nhds
          (isOpen_ball.mem_nhds (mem_ball_self hR))), fun q ⟨hq_s, hq_b⟩ ↦ ?_⟩
    exact (kobayashiManifoldDist_le_lempertFun p q).trans_lt
      ((lempertFun_le_of_mem_chart_ball hR hball hq_s hq_b).trans_lt ENNReal.ofReal_lt_top)
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun p hp ↦ by
    obtain ⟨U, hU, hfin⟩ := hnhds p
    exact Filter.mem_of_superset hU fun q hq ↦
      (kobayashiManifoldDist_triangle z p q).trans_lt (ENNReal.add_lt_top.mpr ⟨hp, hfin q hq⟩)
  have hSc_open : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun p hp ↦ by
    obtain ⟨U, hU, hfin⟩ := hnhds p
    refine Filter.mem_of_superset hU fun q hq hqS ↦ hp ?_
    have hqp : kobayashiManifoldDist E M q p < ⊤ := by
      rw [kobayashiManifoldDist_symm (E := E) (M := M) q p]
      exact hfin q hq
    exact (kobayashiManifoldDist_triangle z q p).trans_lt (ENNReal.add_lt_top.mpr ⟨hqS, hqp⟩)
  have hS_univ : S = Set.univ :=
    (isClopen_iff.mp ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨z, by simp [S]⟩)
  exact show w ∈ S from hS_univ ▸ mem_univ w

/-- On a connected complex `C^1` manifold, `caratheodoryPoincareDist E M z w < ⊤`. -/
theorem caratheodoryPoincareDist_lt_top [ConnectedSpace M] [IsManifold 𝓘(ℂ, E) 1 M] (z w : M) :
    caratheodoryPoincareDist E M z w < ⊤ :=
  (caratheodoryPoincareDist_le_kobayashiManifoldDist z w).trans_lt
    (kobayashiManifoldDist_lt_top z w)

/-- On a connected complex `C^1` manifold, `caratheodoryDist E M z w < 1`. -/
theorem caratheodoryDist_lt_one [ConnectedSpace M] [IsManifold 𝓘(ℂ, E) 1 M] (z w : M) :
    caratheodoryDist E M z w < 1 :=
  caratheodoryPoincareDist_lt_top_iff.mp (caratheodoryPoincareDist_lt_top z w)

end ManifoldInvariantDistances

section ManifoldDistanceFunctoriality

variable {E E' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]

/-- **Holomorphic distance-decreasing property** of `caratheodoryPoincareDist`. -/
theorem caratheodoryPoincareDist_map_le {Φ : M → N} (hΦ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') Φ)
    (z w : M) : caratheodoryPoincareDist E' N (Φ z) (Φ w) ≤ caratheodoryPoincareDist E M z w :=
  caratheodoryPoincareDist_le (Φ z) (Φ w) fun _ hF hmaps ↦
    le_caratheodoryPoincareDist z w (hF.comp hΦ) fun p ↦ hmaps (Φ p)

/-- **Biholomorphism invariance** of `caratheodoryPoincareDist`. -/
theorem caratheodoryPoincareDist_of_diffeomorph (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) (z w : M) :
    caratheodoryPoincareDist E' N (Φ z) (Φ w) = caratheodoryPoincareDist E M z w := by
  refine le_antisymm (caratheodoryPoincareDist_map_le (Φ.mdifferentiable (by simp)) z w) ?_
  simpa using caratheodoryPoincareDist_map_le (Φ.symm.mdifferentiable (by simp)) (Φ z) (Φ w)

/-- **Holomorphic contraction** of `lempertFun`. -/
theorem lempertFun_map_le {Φ : M → N} (hΦ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') Φ) (z w : M) :
    lempertFun E' N (Φ z) (Φ w) ≤ lempertFun E M z w := by
  refine le_sInf ?_
  rintro _ ⟨f, σ, ζ, hf, hσ, hζ, rfl, rfl, rfl⟩
  exact lempertFun_le (comp_mem_holomorphicDiscs hΦ hf) hσ hζ

/-- **Biholomorphism invariance** of `lempertFun`. -/
theorem lempertFun_of_diffeomorph (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) (z w : M) :
    lempertFun E' N (Φ z) (Φ w) = lempertFun E M z w := by
  refine le_antisymm (lempertFun_map_le (Φ.mdifferentiable (by simp)) z w) ?_
  simpa using lempertFun_map_le (Φ.symm.mdifferentiable (by simp)) (Φ z) (Φ w)

/-- **Holomorphic distance-decreasing property** of `kobayashiManifoldDist`. -/
theorem kobayashiManifoldDist_map_le {Φ : M → N} (hΦ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') Φ)
    (z w : M) : kobayashiManifoldDist E' N (Φ z) (Φ w) ≤ kobayashiManifoldDist E M z w :=
  Complex.kobayashiDist_map_le (fun _ hf ↦ comp_mem_holomorphicDiscs hΦ hf) z w

/-- **Biholomorphism invariance** of `kobayashiManifoldDist`. -/
theorem kobayashiManifoldDist_of_diffeomorph (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) (z w : M) :
    kobayashiManifoldDist E' N (Φ z) (Φ w) = kobayashiManifoldDist E M z w := by
  refine le_antisymm (kobayashiManifoldDist_map_le (Φ.mdifferentiable (by simp)) z w) ?_
  simpa using kobayashiManifoldDist_map_le (Φ.symm.mdifferentiable (by simp)) (Φ z) (Φ w)

end ManifoldDistanceFunctoriality

end Complex
