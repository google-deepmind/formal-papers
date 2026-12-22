module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Difference-of-Convex Functions, Softmax-Affine Envelopes, and Universal Approximation

This module develops reusable optimization and approximation infrastructure for difference-of-convex
(DC) functions and finite max-affine / softmax-affine envelopes on real vector spaces and coordinate
spaces `ι → ℝ`:

1. **Difference-of-convex (DC) functions and vector-lattice closure**: `Optimization.IsDCOn` and
   `Optimization.IsDC` on real vector spaces, closure under convexity, concavity, domain
   restriction, congruence, addition, negation, subtraction, arbitrary real scalar multiplication,
   and pointwise `max` and `min`, together with a concrete witness on `ℝ` showing that a DC
   function need be neither convex nor concave.
2. **MA, DMA, SMA, and SDMA envelopes on `ι → ℝ`**:
   - Max-affine envelopes `Optimization.maEnvelope` with order, attainment, global convexity,
     continuity, and DC regularity.
   - Difference-of-max-affine envelopes `Optimization.dmaEnvelope` with DC regularity, continuity,
     and a concrete witness on `Fin 1 → ℝ` whose epigraph and hypograph both fail to be convex.
   - Softmax-affine envelopes `Optimization.smaEnvelope` built directly on `Finset.logSumExp` from
     `PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`, with exponential recovery, global convexity
     for `0 < α`, $C^\infty$ smoothness, uniform two-sided smoothing bounds against `maEnvelope`,
     and global uniform convergence `TendstoUniformly` as `α → +∞`.
   - Difference-of-softmax-affine envelopes `Optimization.sdmaEnvelope` with global DC regularity,
     $C^\infty$ smoothness, and two-sided uniform approximation bounds against `dmaEnvelope`.
3. **Sublattice closure and compact-domain universal approximation**: closure of `Fin`-indexed DMA
   envelopes under affine functions, negation, addition, `max`, and `min`, yielding uniform
   universal approximation of every continuous function on a compact set `C ⊆ (ι → ℝ)` by both
   `Fin`-indexed DMA envelopes and smooth `Fin`-indexed SDMA envelopes via
   `ContinuousMap.sublattice_closure_eq_top`.

## Main declarations

- `Optimization.IsDCOn`, `Optimization.isDCOn_def`, `Optimization.isDCOn_iff`,
  `Optimization.IsDC`, `Optimization.isDC_def`, `Optimization.isDC_iff`,
  `Optimization.ConvexOn.isDCOn`, `Optimization.ConcaveOn.isDCOn`,
  `Optimization.IsDCOn.mono`, `Optimization.IsDCOn.congr`, `Optimization.IsDCOn.add`,
  `Optimization.IsDCOn.neg`, `Optimization.IsDCOn.sub`, `Optimization.IsDCOn.smul`,
  `Optimization.IsDCOn.sup`, `Optimization.IsDCOn.inf`,
  `Optimization.ConvexOn.isDC`, `Optimization.ConcaveOn.isDC`,
  `Optimization.IsDC.add`, `Optimization.IsDC.neg`, `Optimization.IsDC.sub`,
  `Optimization.IsDC.smul`, `Optimization.IsDC.sup`, `Optimization.IsDC.inf`,
  `Optimization.exists_isDC_not_convexOn_not_concaveOn`.
- `Optimization.maEnvelope`, `Optimization.maEnvelope_def`, `Optimization.maEnvelope_singleton`,
  `Optimization.le_maEnvelope`, `Optimization.maEnvelope_le_iff`,
  `Optimization.exists_mem_maEnvelope_eq`, `Optimization.convexOn_univ_maEnvelope`,
  `Optimization.continuous_maEnvelope`, `Optimization.isDC_maEnvelope`.
- `Optimization.dmaEnvelope`, `Optimization.dmaEnvelope_def`, `Optimization.isDC_dmaEnvelope`,
  `Optimization.continuous_dmaEnvelope`, `Optimization.exists_dmaEnvelope_not_convex_not_concave`.
- `Optimization.smaEnvelope`, `Optimization.smaEnvelope_def`, `Optimization.smaEnvelope_singleton`,
  `Optimization.exp_mul_smaEnvelope`, `Optimization.convexOn_univ_smaEnvelope`,
  `Optimization.contDiff_smaEnvelope`, `Optimization.maEnvelope_le_smaEnvelope`,
  `Optimization.smaEnvelope_le_maEnvelope_add_log_card_div`,
  `Optimization.abs_smaEnvelope_sub_maEnvelope_le`,
  `Optimization.tendstoUniformly_smaEnvelope_atTop`.
- `Optimization.sdmaEnvelope`, `Optimization.sdmaEnvelope_def`,
  `Optimization.isDC_sdmaEnvelope`, `Optimization.contDiff_sdmaEnvelope`,
  `Optimization.sdmaEnvelope_sub_dmaEnvelope_bounds`,
  `Optimization.abs_sdmaEnvelope_sub_dmaEnvelope_le`.
- `Optimization.exists_dmaEnvelope_fin_affine`, `Optimization.exists_dmaEnvelope_fin_neg`,
  `Optimization.exists_dmaEnvelope_fin_add`, `Optimization.exists_dmaEnvelope_fin_sup`,
  `Optimization.exists_dmaEnvelope_fin_inf`,
  `Optimization.exists_dmaEnvelope_fin_approx_on_isCompact`,
  `Optimization.exists_sdmaEnvelope_fin_approx_on_isCompact`.

## References

* Cody Karcher, *Data Fitting with Signomial Programming Compatible Difference of Convex
  Functions*, arXiv:2110.12104 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Difference-of-convex (DC) functions and vector-lattice closure -/

section DifferenceOfConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A real-valued function `f : E → ℝ` is *difference-of-convex (DC) on `S`* if it agrees on `S`
with the difference `g - h` of two functions that are convex on `S`. -/
def IsDCOn (S : Set E) (f : E → ℝ) : Prop :=
  ∃ g h : E → ℝ, ConvexOn ℝ S g ∧ ConvexOn ℝ S h ∧ Set.EqOn f (g - h) S

/-- Definitional unfolding lemma for `IsDCOn`. -/
lemma isDCOn_def (S : Set E) (f : E → ℝ) :
    IsDCOn S f = (∃ g h : E → ℝ, ConvexOn ℝ S g ∧ ConvexOn ℝ S h ∧ Set.EqOn f (g - h) S) :=
  rfl

/-- Logical characterization of `IsDCOn`. -/
@[simp, grind =]
lemma isDCOn_iff {S : Set E} {f : E → ℝ} :
    IsDCOn S f ↔ ∃ g h : E → ℝ, ConvexOn ℝ S g ∧ ConvexOn ℝ S h ∧ Set.EqOn f (g - h) S :=
  Iff.rfl

/-- A real-valued function `f : E → ℝ` is globally *difference-of-convex (DC)* if it is DC on
`Set.univ`. -/
def IsDC (f : E → ℝ) : Prop :=
  IsDCOn Set.univ f

/-- Definitional unfolding lemma for `IsDC`. -/
lemma isDC_def (f : E → ℝ) : IsDC f = IsDCOn Set.univ f :=
  rfl

/-- Logical characterization of `IsDC`. -/
@[simp, grind =]
lemma isDC_iff {f : E → ℝ} :
    IsDC f ↔ ∃ g h : E → ℝ, ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧ f = g - h := by
  simp only [isDC_def, isDCOn_iff, Set.eqOn_univ, funext_iff]

/-- Every convex function on `S` is DC on `S`. -/
theorem ConvexOn.isDCOn {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) : IsDCOn S f :=
  ⟨f, 0, hf, convexOn_const 0 hf.1, fun x _ ↦ by simp⟩

/-- Every concave function on `S` is DC on `S`. -/
theorem ConcaveOn.isDCOn {S : Set E} {f : E → ℝ} (hf : ConcaveOn ℝ S f) : IsDCOn S f :=
  ⟨0, -f, convexOn_const 0 hf.1, hf.neg, fun x _ ↦ by simp⟩

/-- Restriction of a DC function to a convex subset `T ⊆ S`. -/
theorem IsDCOn.mono {S T : Set E} {f : E → ℝ} (hf : IsDCOn S f) (hTS : T ⊆ S)
    (hT : Convex ℝ T) : IsDCOn T f := by
  obtain ⟨g, h, hg, hh, hEq⟩ := hf
  exact ⟨g, h, hg.subset hTS hT, hh.subset hTS hT, hEq.mono hTS⟩

/-- Congruence of `IsDCOn` for functions agreeing on `S`. -/
theorem IsDCOn.congr {S : Set E} {f₁ f₂ : E → ℝ} (hf : IsDCOn S f₁) (hEq : Set.EqOn f₁ f₂ S) :
    IsDCOn S f₂ := by
  obtain ⟨g, h, hg, hh, hfEq⟩ := hf
  exact ⟨g, h, hg, hh, hEq.symm.trans hfEq⟩

/-- The sum of two DC functions on `S` is DC on `S`. -/
theorem IsDCOn.add {S : Set E} {f₁ f₂ : E → ℝ} (hf₁ : IsDCOn S f₁) (hf₂ : IsDCOn S f₂) :
    IsDCOn S (f₁ + f₂) := by
  obtain ⟨g₁, h₁, hg₁, hh₁, hEq₁⟩ := hf₁
  obtain ⟨g₂, h₂, hg₂, hh₂, hEq₂⟩ := hf₂
  refine ⟨g₁ + g₂, h₁ + h₂, hg₁.add hg₂, hh₁.add hh₂, fun x hx ↦ ?_⟩
  have h1 := hEq₁ hx
  have h2 := hEq₂ hx
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
  linarith

/-- The negation of a DC function on `S` is DC on `S`. -/
theorem IsDCOn.neg {S : Set E} {f : E → ℝ} (hf : IsDCOn S f) : IsDCOn S (-f) := by
  obtain ⟨g, h, hg, hh, hEq⟩ := hf
  refine ⟨h, g, hh, hg, fun x hx ↦ ?_⟩
  have hxEq := hEq hx
  simp only [Pi.neg_apply, Pi.sub_apply] at hxEq ⊢
  linarith

/-- The difference of two DC functions on `S` is DC on `S`. -/
theorem IsDCOn.sub {S : Set E} {f₁ f₂ : E → ℝ} (hf₁ : IsDCOn S f₁) (hf₂ : IsDCOn S f₂) :
    IsDCOn S (f₁ - f₂) := by
  rw [sub_eq_add_neg]
  exact hf₁.add hf₂.neg

/-- Real scalar multiplication preserves DC functions on `S` for every `c : ℝ`. -/
theorem IsDCOn.smul {S : Set E} {f : E → ℝ} (hf : IsDCOn S f) (c : ℝ) : IsDCOn S (c • f) := by
  obtain ⟨g, h, hg, hh, hEq⟩ := hf
  rcases le_or_gt 0 c with hc | hc
  · refine ⟨c • g, c • h, hg.smul hc, hh.smul hc, fun x hx ↦ ?_⟩
    have hxEq := hEq hx
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hxEq ⊢
    rw [hxEq, mul_sub]
  · have hnc : 0 ≤ -c := by linarith
    refine ⟨(-c) • h, (-c) • g, hh.smul hnc, hg.smul hnc, fun x hx ↦ ?_⟩
    have hxEq := hEq hx
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hxEq ⊢
    rw [hxEq]
    ring

/-- The pointwise maximum of two DC functions on `S` is DC on `S`, via
`max (g₁ - h₁) (g₂ - h₂) = max (g₁ + h₂) (g₂ + h₁) - (h₁ + h₂)`. -/
theorem IsDCOn.sup {S : Set E} {f₁ f₂ : E → ℝ} (hf₁ : IsDCOn S f₁) (hf₂ : IsDCOn S f₂) :
    IsDCOn S (fun x ↦ max (f₁ x) (f₂ x)) := by
  obtain ⟨g₁, h₁, hg₁, hh₁, hEq₁⟩ := hf₁
  obtain ⟨g₂, h₂, hg₂, hh₂, hEq₂⟩ := hf₂
  refine ⟨(g₁ + h₂) ⊔ (g₂ + h₁), h₁ + h₂, (hg₁.add hh₂).sup (hg₂.add hh₁), hh₁.add hh₂,
    fun x hx ↦ ?_⟩
  have h1 := hEq₁ hx
  have h2 := hEq₂ hx
  simp only [Pi.sub_apply, Pi.sup_apply, Pi.add_apply] at h1 h2 ⊢
  change max (f₁ x) (f₂ x) = max (g₁ x + h₂ x) (g₂ x + h₁ x) - (h₁ x + h₂ x)
  rw [h1, h2]
  rcases le_total (g₁ x - h₁ x) (g₂ x - h₂ x) with hle | hle
  · rw [max_eq_right hle, max_eq_right (by linarith : g₁ x + h₂ x ≤ g₂ x + h₁ x)]
    ring
  · rw [max_eq_left hle, max_eq_left (by linarith : g₂ x + h₁ x ≤ g₁ x + h₂ x)]
    ring

/-- The pointwise minimum of two DC functions on `S` is DC on `S`. -/
theorem IsDCOn.inf {S : Set E} {f₁ f₂ : E → ℝ} (hf₁ : IsDCOn S f₁) (hf₂ : IsDCOn S f₂) :
    IsDCOn S (fun x ↦ min (f₁ x) (f₂ x)) := by
  have hsup : IsDCOn S (fun x ↦ max (-f₁ x) (-f₂ x)) := hf₁.neg.sup hf₂.neg
  refine hsup.neg.congr fun x _ ↦ ?_
  simp only [Pi.neg_apply, ← min_neg_neg, neg_neg]

/-- Every globally convex function is globally DC. -/
theorem ConvexOn.isDC {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) : IsDC f :=
  ConvexOn.isDCOn hf

/-- Every globally concave function is globally DC. -/
theorem ConcaveOn.isDC {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) : IsDC f :=
  ConcaveOn.isDCOn hf

/-- The sum of two globally DC functions is globally DC. -/
theorem IsDC.add {f₁ f₂ : E → ℝ} (hf₁ : IsDC f₁) (hf₂ : IsDC f₂) : IsDC (f₁ + f₂) :=
  IsDCOn.add hf₁ hf₂

/-- The negation of a globally DC function is globally DC. -/
theorem IsDC.neg {f : E → ℝ} (hf : IsDC f) : IsDC (-f) :=
  IsDCOn.neg hf

/-- The difference of two globally DC functions is globally DC. -/
theorem IsDC.sub {f₁ f₂ : E → ℝ} (hf₁ : IsDC f₁) (hf₂ : IsDC f₂) : IsDC (f₁ - f₂) :=
  IsDCOn.sub hf₁ hf₂

/-- Real scalar multiplication preserves globally DC functions. -/
theorem IsDC.smul {f : E → ℝ} (hf : IsDC f) (c : ℝ) : IsDC (c • f) :=
  IsDCOn.smul hf c

/-- The pointwise maximum of two globally DC functions is globally DC. -/
theorem IsDC.sup {f₁ f₂ : E → ℝ} (hf₁ : IsDC f₁) (hf₂ : IsDC f₂) :
    IsDC (fun x ↦ max (f₁ x) (f₂ x)) :=
  IsDCOn.sup hf₁ hf₂

/-- The pointwise minimum of two globally DC functions is globally DC. -/
theorem IsDC.inf {f₁ f₂ : E → ℝ} (hf₁ : IsDC f₁) (hf₂ : IsDC f₂) :
    IsDC (fun x ↦ min (f₁ x) (f₂ x)) :=
  IsDCOn.inf hf₁ hf₂

/-- Concrete witness on `ℝ`: the ramp `x ↦ max 0 x - max 0 (x - 1)` is globally DC yet neither
convex nor concave on `Set.univ`. -/
theorem exists_isDC_not_convexOn_not_concaveOn :
    ∃ f : ℝ → ℝ, IsDC f ∧ ¬ ConvexOn ℝ Set.univ f ∧ ¬ ConcaveOn ℝ Set.univ f := by
  let g : ℝ → ℝ := fun x ↦ max 0 x
  let h : ℝ → ℝ := fun x ↦ max 0 (x - 1)
  have hg : ConvexOn ℝ Set.univ g :=
    (convexOn_const (0 : ℝ) convex_univ).sup (convexOn_id convex_univ)
  have hh : ConvexOn ℝ Set.univ h :=
    (convexOn_const (0 : ℝ) convex_univ).sup
      ((convexOn_id convex_univ).add (convexOn_const (-1 : ℝ) convex_univ))
  refine ⟨g - h, isDC_iff.mpr ⟨g, h, hg, hh, rfl⟩, ?_, ?_⟩
  · intro hconv
    have hmid := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [Pi.sub_apply, g, h, smul_eq_mul] at hmid
    norm_num at hmid
  · intro hconc
    have hmid := hconc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [Pi.sub_apply, g, h, smul_eq_mul] at hmid
    norm_num at hmid

end DifferenceOfConvex

/-! ### Max-affine (MA) and difference-of-max-affine (DMA) envelopes -/

section MaxAffineEnvelopes

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι]

/-- Max-affine (MA) envelope $x \mapsto \max_{k \in s} (b_k + a_k \cdot x)$ on `ι → ℝ` over a
nonempty finite index set `s`. -/
def maEnvelope (s : Finset κ) (hs : s.Nonempty) (b : κ → ℝ) (a : κ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  s.sup' hs (fun k ↦ b k + a k ⬝ᵥ x)

/-- Definitional unfolding lemma for `maEnvelope`. -/
lemma maEnvelope_def (s : Finset κ) (hs : s.Nonempty) (b : κ → ℝ) (a : κ → ι → ℝ) (x : ι → ℝ) :
    maEnvelope s hs b a x = s.sup' hs (fun k ↦ b k + a k ⬝ᵥ x) :=
  rfl

/-- A singleton max-affine envelope evaluates to its unique affine term. -/
@[simp, grind =]
lemma maEnvelope_singleton (k : κ) (b : κ → ℝ) (a : κ → ι → ℝ) (x : ι → ℝ) :
    maEnvelope {k} (Finset.singleton_nonempty k) b a x = b k + a k ⬝ᵥ x :=
  rfl

/-- Every affine component `b k + a k ⬝ᵥ x` with `k ∈ s` lies below `maEnvelope s hs b a x`. -/
theorem le_maEnvelope {s : Finset κ} (hs : s.Nonempty) (b : κ → ℝ) (a : κ → ι → ℝ) {k : κ}
    (hk : k ∈ s) (x : ι → ℝ) :
    b k + a k ⬝ᵥ x ≤ maEnvelope s hs b a x :=
  Finset.le_sup' (f := fun j ↦ b j + a j ⬝ᵥ x) hk

/-- Upper-bound characterization of `maEnvelope`. -/
@[simp, grind =]
lemma maEnvelope_le_iff {s : Finset κ} (hs : s.Nonempty) (b : κ → ℝ) (a : κ → ι → ℝ)
    (x : ι → ℝ) (r : ℝ) :
    maEnvelope s hs b a x ≤ r ↔ ∀ k ∈ s, b k + a k ⬝ᵥ x ≤ r :=
  Finset.sup'_le_iff hs (fun k ↦ b k + a k ⬝ᵥ x)

/-- Attainment of `maEnvelope`: at every `x : ι → ℝ`, some index `k ∈ s` attains the maximum. -/
theorem exists_mem_maEnvelope_eq {s : Finset κ} (hs : s.Nonempty) (b : κ → ℝ) (a : κ → ι → ℝ)
    (x : ι → ℝ) :
    ∃ k ∈ s, b k + a k ⬝ᵥ x = maEnvelope s hs b a x := by
  obtain ⟨k, hk, hmax⟩ := s.exists_mem_eq_sup' hs (fun j ↦ b j + a j ⬝ᵥ x)
  exact ⟨k, hk, hmax.symm⟩

private lemma affineDot_convex_combo (b₀ : ℝ) (a₀ x y : ι → ℝ) {u v : ℝ} (huv : u + v = 1) :
    b₀ + a₀ ⬝ᵥ (u • x + v • y) = u * (b₀ + a₀ ⬝ᵥ x) + v * (b₀ + a₀ ⬝ᵥ y) := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc
    b₀ + (u * (a₀ ⬝ᵥ x) + v * (a₀ ⬝ᵥ y))
      = (u + v) * b₀ + (u * (a₀ ⬝ᵥ x) + v * (a₀ ⬝ᵥ y)) := by rw [huv, one_mul]
    _ = u * (b₀ + a₀ ⬝ᵥ x) + v * (b₀ + a₀ ⬝ᵥ y) := by ring

private lemma continuous_affineDot (b₀ : ℝ) (a₀ : ι → ℝ) :
    Continuous (fun x : ι → ℝ ↦ b₀ + a₀ ⬝ᵥ x) := by
  unfold dotProduct
  fun_prop

/-- Every max-affine envelope `maEnvelope s hs b a` is convex on `Set.univ`. -/
theorem convexOn_univ_maEnvelope (s : Finset κ) (hs : s.Nonempty) (b : κ → ℝ) (a : κ → ι → ℝ) :
    ConvexOn ℝ Set.univ (maEnvelope s hs b a) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  rw [maEnvelope_le_iff]
  intro k hk
  simp only [smul_eq_mul]
  rw [affineDot_convex_combo (b k) (a k) x y huv]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_maEnvelope hs b a hk x) hu)
    (mul_le_mul_of_nonneg_left (le_maEnvelope hs b a hk y) hv)

/-- Every max-affine envelope `maEnvelope s hs b a` is continuous on `ι → ℝ`. -/
theorem continuous_maEnvelope (s : Finset κ) (hs : s.Nonempty) (b : κ → ℝ) (a : κ → ι → ℝ) :
    Continuous (maEnvelope s hs b a) :=
  Continuous.finset_sup'_apply hs fun k _ ↦ continuous_affineDot (b k) (a k)

/-- Every max-affine envelope `maEnvelope s hs b a` is globally DC. -/
theorem isDC_maEnvelope (s : Finset κ) (hs : s.Nonempty) (b : κ → ℝ) (a : κ → ι → ℝ) :
    IsDC (maEnvelope s hs b a) :=
  ConvexOn.isDC (convexOn_univ_maEnvelope s hs b a)

/-- Difference-of-max-affine (DMA) envelope
$x \mapsto \max_{k \in s_1} (b_k + a_k \cdot x) - \max_{j \in s_2} (h_j + g_j \cdot x)$
on `ι → ℝ`. -/
def dmaEnvelope (s₁ : Finset κ₁) (hs₁ : s₁.Nonempty) (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ)
    (s₂ : Finset κ₂) (hs₂ : s₂.Nonempty) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  maEnvelope s₁ hs₁ b a x - maEnvelope s₂ hs₂ h g x

/-- Definitional unfolding lemma for `dmaEnvelope`. -/
lemma dmaEnvelope_def (s₁ : Finset κ₁) (hs₁ : s₁.Nonempty) (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ)
    (s₂ : Finset κ₂) (hs₂ : s₂.Nonempty) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ) (x : ι → ℝ) :
    dmaEnvelope s₁ hs₁ b a s₂ hs₂ h g x =
      maEnvelope s₁ hs₁ b a x - maEnvelope s₂ hs₂ h g x :=
  rfl

/-- Every difference-of-max-affine envelope is globally DC. -/
theorem isDC_dmaEnvelope (s₁ : Finset κ₁) (hs₁ : s₁.Nonempty) (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ)
    (s₂ : Finset κ₂) (hs₂ : s₂.Nonempty) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ) :
    IsDC (dmaEnvelope s₁ hs₁ b a s₂ hs₂ h g) :=
  isDC_iff.mpr ⟨maEnvelope s₁ hs₁ b a, maEnvelope s₂ hs₂ h g,
    convexOn_univ_maEnvelope s₁ hs₁ b a, convexOn_univ_maEnvelope s₂ hs₂ h g, rfl⟩

/-- Every difference-of-max-affine envelope is continuous on `ι → ℝ`. -/
theorem continuous_dmaEnvelope (s₁ : Finset κ₁) (hs₁ : s₁.Nonempty) (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ)
    (s₂ : Finset κ₂) (hs₂ : s₂.Nonempty) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ) :
    Continuous (dmaEnvelope s₁ hs₁ b a s₂ hs₂ h g) :=
  (continuous_maEnvelope s₁ hs₁ b a).sub (continuous_maEnvelope s₂ hs₂ h g)

/-- Concrete witness on `Fin 1 → ℝ`: there exists a DMA envelope whose epigraph and hypograph
are both non-convex (equivalently, it is neither convex nor concave on `Set.univ`). -/
theorem exists_dmaEnvelope_not_convex_not_concave :
    ∃ (b : Fin 2 → ℝ) (a : Fin 2 → Fin 1 → ℝ) (h : Fin 2 → ℝ) (g : Fin 2 → Fin 1 → ℝ),
      let hs : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
      let f := dmaEnvelope Finset.univ hs b a Finset.univ hs h g
      ¬ Convex ℝ {p : (Fin 1 → ℝ) × ℝ | f p.1 ≤ p.2} ∧
        ¬ Convex ℝ {p : (Fin 1 → ℝ) × ℝ | p.2 ≤ f p.1} := by
  let b : Fin 2 → ℝ := ![0, 0]
  let a : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1]
  let h : Fin 2 → ℝ := ![0, -1]
  let g : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1]
  have hs : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
  have hval (t : ℝ) :
      dmaEnvelope Finset.univ hs b a Finset.univ hs h g (fun _ ↦ t) =
        max 0 t - max 0 (t - 1) := by
    have h1 : maEnvelope Finset.univ hs b a (fun _ ↦ t) = max 0 t := by
      refine le_antisymm ?_ (max_le ?_ ?_)
      · rw [maEnvelope_le_iff]
        intro k _
        fin_cases k
        · simp [b, a, dotProduct]
        · simp [b, a, dotProduct]
      · simpa [b, a, dotProduct] using
          le_maEnvelope hs b a (Finset.mem_univ (0 : Fin 2)) (fun _ ↦ t)
      · simpa [b, a, dotProduct] using
          le_maEnvelope hs b a (Finset.mem_univ (1 : Fin 2)) (fun _ ↦ t)
    have h2 : maEnvelope Finset.univ hs h g (fun _ ↦ t) = max 0 (t - 1) := by
      refine le_antisymm ?_ (max_le ?_ ?_)
      · rw [maEnvelope_le_iff]
        intro k _
        fin_cases k
        · simp [h, g, dotProduct]
        · have hterm : h 1 + g 1 ⬝ᵥ (fun _ : Fin 1 ↦ t) = t - 1 := by
            simp [h, g, dotProduct]
            ring
          change h 1 + g 1 ⬝ᵥ (fun _ : Fin 1 ↦ t) ≤ max 0 (t - 1)
          rw [hterm]
          exact le_max_right 0 (t - 1)
      · simpa [h, g, dotProduct] using
          le_maEnvelope hs h g (Finset.mem_univ (0 : Fin 2)) (fun _ ↦ t)
      · have hle := le_maEnvelope hs h g (Finset.mem_univ (1 : Fin 2)) (fun _ ↦ t)
        have hterm : h 1 + g 1 ⬝ᵥ (fun _ : Fin 1 ↦ t) = t - 1 := by
          simp [h, g, dotProduct]
          ring
        linarith
    rw [dmaEnvelope_def, h1, h2]
  refine ⟨b, a, h, g, ?_, ?_⟩
  · intro hepi
    have hconv : ConvexOn ℝ Set.univ (dmaEnvelope Finset.univ hs b a Finset.univ hs h g) :=
      convexOn_of_convex_epigraph (by simpa [Set.mem_univ] using hepi)
    have hmid := hconv.2 (Set.mem_univ (fun _ : Fin 1 ↦ (0 : ℝ)))
      (Set.mem_univ (fun _ : Fin 1 ↦ (2 : ℝ)))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hcomb :
        (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (0 : ℝ)) + (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (2 : ℝ)) =
          fun _ : Fin 1 ↦ (1 : ℝ) := by
      ext i
      norm_num
    rw [hcomb, hval 1, hval 0, hval 2] at hmid
    simp only [smul_eq_mul] at hmid
    norm_num at hmid
  · intro hhypo
    have hconc : ConcaveOn ℝ Set.univ (dmaEnvelope Finset.univ hs b a Finset.univ hs h g) :=
      concaveOn_of_convex_hypograph (by simpa [Set.mem_univ] using hhypo)
    have hmid := hconc.2 (Set.mem_univ (fun _ : Fin 1 ↦ (-1 : ℝ)))
      (Set.mem_univ (fun _ : Fin 1 ↦ (1 : ℝ)))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hcomb :
        (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (-1 : ℝ)) + (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (1 : ℝ)) =
          fun _ : Fin 1 ↦ (0 : ℝ) := by
      ext i
      norm_num
    rw [hcomb, hval 0, hval (-1), hval 1] at hmid
    simp only [smul_eq_mul] at hmid
    norm_num at hmid

end MaxAffineEnvelopes

/-! ### Softmax-affine (SMA) and difference-of-softmax-affine (SDMA) envelopes -/

section SoftMaxAffineEnvelopes

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι]

/-- Softmax-affine (SMA) envelope
$x \mapsto \alpha^{-1} \log \sum_{k \in s} \exp(\alpha (b_k + a_k \cdot x))$ on `ι → ℝ`,
expressed via `Finset.logSumExp`. -/
noncomputable def smaEnvelope (α : ℝ) (s : Finset κ) (b : κ → ℝ) (a : κ → ι → ℝ)
    (x : ι → ℝ) : ℝ :=
  s.logSumExp (fun k ↦ α * (b k + a k ⬝ᵥ x)) / α

/-- Definitional unfolding lemma for `smaEnvelope`. -/
lemma smaEnvelope_def (α : ℝ) (s : Finset κ) (b : κ → ℝ) (a : κ → ι → ℝ) (x : ι → ℝ) :
    smaEnvelope α s b a x = s.logSumExp (fun k ↦ α * (b k + a k ⬝ᵥ x)) / α :=
  rfl

/-- On a singleton index set `{k}` and `α ≠ 0`, `smaEnvelope α {k} b a x` equals `b k + a k ⬝ᵥ x`.
-/
@[simp, grind =]
lemma smaEnvelope_singleton {α : ℝ} (hα : α ≠ 0) (k : κ) (b : κ → ℝ) (a : κ → ι → ℝ)
    (x : ι → ℝ) :
    smaEnvelope α {k} b a x = b k + a k ⬝ᵥ x := by
  rw [smaEnvelope_def, Finset.logSumExp_singleton, mul_div_cancel_left₀ _ hα]

/-- Exponential recovery for `smaEnvelope`: on a nonempty finite set `s` and `α ≠ 0`,
`Real.exp (α * smaEnvelope α s b a x) = ∑ k ∈ s, Real.exp (α * (b k + a k ⬝ᵥ x))`. -/
theorem exp_mul_smaEnvelope {α : ℝ} {s : Finset κ} (hs : s.Nonempty) (hα : α ≠ 0)
    (b : κ → ℝ) (a : κ → ι → ℝ) (x : ι → ℝ) :
    Real.exp (α * smaEnvelope α s b a x) = ∑ k ∈ s, Real.exp (α * (b k + a k ⬝ᵥ x)) := by
  rw [smaEnvelope_def, mul_div_cancel₀ _ hα, Finset.exp_logSumExp hs]

/-- For `0 < α` and nonempty `s`, the softmax-affine envelope `smaEnvelope α s b a` is convex on
`Set.univ`. -/
theorem convexOn_univ_smaEnvelope {α : ℝ} {s : Finset κ} (hα : 0 < α) (hs : s.Nonempty)
    (b : κ → ℝ) (a : κ → ι → ℝ) :
    ConvexOn ℝ Set.univ (smaEnvelope α s b a) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hLSE := (Finset.convexOn_univ_logSumExp hs).2
    (Set.mem_univ (fun k ↦ α * (b k + a k ⬝ᵥ x)))
    (Set.mem_univ (fun k ↦ α * (b k + a k ⬝ᵥ y))) hu hv huv
  have hfun :
      u • (fun k ↦ α * (b k + a k ⬝ᵥ x)) + v • (fun k ↦ α * (b k + a k ⬝ᵥ y)) =
        fun k ↦ α * (b k + a k ⬝ᵥ (u • x + v • y)) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [affineDot_convex_combo (b k) (a k) x y huv]
    ring
  rw [hfun] at hLSE
  simp only [smaEnvelope_def, smul_eq_mul] at hLSE ⊢
  calc
    s.logSumExp (fun k ↦ α * (b k + a k ⬝ᵥ (u • x + v • y))) / α
      ≤ (u * s.logSumExp (fun k ↦ α * (b k + a k ⬝ᵥ x)) +
          v * s.logSumExp (fun k ↦ α * (b k + a k ⬝ᵥ y))) / α :=
        div_le_div_of_nonneg_right hLSE hα.le
    _ = u * (s.logSumExp (fun k ↦ α * (b k + a k ⬝ᵥ x)) / α) +
          v * (s.logSumExp (fun k ↦ α * (b k + a k ⬝ᵥ y)) / α) := by
        ring

private lemma contDiff_affineDot (b₀ : ℝ) (a₀ : ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ι → ℝ ↦ b₀ + a₀ ⬝ᵥ x) := by
  unfold dotProduct
  exact contDiff_const.add <| ContDiff.sum fun i _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)

/-- Every softmax-affine envelope on a nonempty index set `s` is $C^\infty$-smooth (`ContDiff ℝ ⊤`)
on `ι → ℝ`. -/
theorem contDiff_smaEnvelope {α : ℝ} {s : Finset κ} (hs : s.Nonempty) (b : κ → ℝ) (a : κ → ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smaEnvelope α s b a) := by
  have hfun : smaEnvelope α s b a =
      fun x ↦ Real.log (∑ k ∈ s, Real.exp (α * (b k + a k ⬝ᵥ x))) / α := by
    ext x
    rw [smaEnvelope_def, Finset.logSumExp_def]
  rw [hfun]
  have hsum :
      ContDiff ℝ (⊤ : ℕ∞) (fun x : ι → ℝ ↦ ∑ k ∈ s, Real.exp (α * (b k + a k ⬝ᵥ x))) :=
    ContDiff.sum fun k _ ↦
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_affineDot (b k) (a k)))
  have hlog : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ι → ℝ ↦ Real.log (∑ k ∈ s, Real.exp (α * (b k + a k ⬝ᵥ x)))) :=
    hsum.log fun x ↦ (Finset.sum_exp_pos s hs _).ne'
  exact hlog.div_const α

private lemma sup'_mul_pos {s : Finset κ} (hs : s.Nonempty) {α : ℝ} (hα : 0 < α) (f : κ → ℝ) :
    s.sup' hs (fun k ↦ α * f k) = α * s.sup' hs f := by
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro k hk
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hk) hα.le
  · obtain ⟨k, hk, hmax⟩ := s.exists_mem_eq_sup' hs f
    rw [hmax]
    exact Finset.le_sup' (f := fun j ↦ α * f j) hk

/-- Lower smoothing bound: for `0 < α` and nonempty `s`,
`maEnvelope s hs b a x ≤ smaEnvelope α s b a x`. -/
theorem maEnvelope_le_smaEnvelope {α : ℝ} {s : Finset κ} (hα : 0 < α) (hs : s.Nonempty)
    (b : κ → ℝ) (a : κ → ι → ℝ) (x : ι → ℝ) :
    maEnvelope s hs b a x ≤ smaEnvelope α s b a x := by
  have hsup := Finset.sup'_le_logSumExp hs (fun k ↦ α * (b k + a k ⬝ᵥ x))
  rw [sup'_mul_pos hs hα (fun k ↦ b k + a k ⬝ᵥ x)] at hsup
  rw [smaEnvelope_def, maEnvelope_def, le_div_iff₀ hα]
  linarith

/-- Upper smoothing bound: for `0 < α` and nonempty `s`,
`smaEnvelope α s b a x ≤ maEnvelope s hs b a x + Real.log s.card / α`. -/
theorem smaEnvelope_le_maEnvelope_add_log_card_div {α : ℝ} {s : Finset κ} (hα : 0 < α)
    (hs : s.Nonempty) (b : κ → ℝ) (a : κ → ι → ℝ) (x : ι → ℝ) :
    smaEnvelope α s b a x ≤ maEnvelope s hs b a x + Real.log s.card / α := by
  have hsup := Finset.logSumExp_le_sup'_add_log_card hs (fun k ↦ α * (b k + a k ⬝ᵥ x))
  rw [sup'_mul_pos hs hα (fun k ↦ b k + a k ⬝ᵥ x)] at hsup
  rw [smaEnvelope_def, maEnvelope_def, div_le_iff₀ hα, add_mul, div_mul_cancel₀ _ hα.ne']
  linarith

/-- Uniform absolute smoothing bound for `smaEnvelope` relative to `maEnvelope` when `0 < α`. -/
theorem abs_smaEnvelope_sub_maEnvelope_le {α : ℝ} {s : Finset κ} (hα : 0 < α) (hs : s.Nonempty)
    (b : κ → ℝ) (a : κ → ι → ℝ) (x : ι → ℝ) :
    |smaEnvelope α s b a x - maEnvelope s hs b a x| ≤ Real.log s.card / α := by
  have hlo := maEnvelope_le_smaEnvelope hα hs b a x
  have hhi := smaEnvelope_le_maEnvelope_add_log_card_div hα hs b a x
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- Global uniform convergence: as `α → +∞`, `smaEnvelope α s b a` converges uniformly on `ι → ℝ`
to `maEnvelope s hs b a`. -/
theorem tendstoUniformly_smaEnvelope_atTop {s : Finset κ} (hs : s.Nonempty)
    (b : κ → ℝ) (a : κ → ι → ℝ) :
    TendstoUniformly (fun α : ℝ ↦ smaEnvelope α s b a) (maEnvelope s hs b a) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hdiv : Filter.Tendsto (fun α : ℝ ↦ Real.log s.card / α) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    hdiv.eventually (Iio_mem_nhds hε)] with α hα hlt x
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_smaEnvelope_sub_maEnvelope_le hα hs b a x).trans_lt hlt

/-- Difference-of-softmax-affine (SDMA) envelope
`x ↦ smaEnvelope α s₁ b a x - smaEnvelope β s₂ h g x` on `ι → ℝ`. -/
noncomputable def sdmaEnvelope (α : ℝ) (s₁ : Finset κ₁) (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ)
    (β : ℝ) (s₂ : Finset κ₂) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  smaEnvelope α s₁ b a x - smaEnvelope β s₂ h g x

/-- Definitional unfolding lemma for `sdmaEnvelope`. -/
lemma sdmaEnvelope_def (α : ℝ) (s₁ : Finset κ₁) (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ)
    (β : ℝ) (s₂ : Finset κ₂) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ) (x : ι → ℝ) :
    sdmaEnvelope α s₁ b a β s₂ h g x =
      smaEnvelope α s₁ b a x - smaEnvelope β s₂ h g x :=
  rfl

/-- For `0 < α`, `0 < β`, and nonempty index sets `s₁, s₂`, `sdmaEnvelope` is globally DC. -/
theorem isDC_sdmaEnvelope {α β : ℝ} {s₁ : Finset κ₁} {s₂ : Finset κ₂}
    (hα : 0 < α) (hβ : 0 < β) (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ) :
    IsDC (sdmaEnvelope α s₁ b a β s₂ h g) :=
  isDC_iff.mpr ⟨smaEnvelope α s₁ b a, smaEnvelope β s₂ h g,
    convexOn_univ_smaEnvelope hα hs₁ b a, convexOn_univ_smaEnvelope hβ hs₂ h g, rfl⟩

/-- For nonempty index sets `s₁, s₂`, `sdmaEnvelope` is $C^\infty$-smooth (`ContDiff ℝ ⊤`) on
`ι → ℝ`. -/
theorem contDiff_sdmaEnvelope {α β : ℝ} {s₁ : Finset κ₁} {s₂ : Finset κ₂}
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (sdmaEnvelope α s₁ b a β s₂ h g) :=
  (contDiff_smaEnvelope hs₁ b a).sub (contDiff_smaEnvelope hs₂ h g)

/-- Two-sided uniform smoothing bounds for `sdmaEnvelope` relative to `dmaEnvelope`: for `0 < α`
and `0 < β`,
`- (Real.log s₂.card / β) ≤ sdmaEnvelope ... x - dmaEnvelope ... x ≤ Real.log s₁.card / α`. -/
theorem sdmaEnvelope_sub_dmaEnvelope_bounds {α β : ℝ} {s₁ : Finset κ₁} {s₂ : Finset κ₂}
    (hα : 0 < α) (hβ : 0 < β) (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ) (x : ι → ℝ) :
    -(Real.log s₂.card / β) ≤
        sdmaEnvelope α s₁ b a β s₂ h g x - dmaEnvelope s₁ hs₁ b a s₂ hs₂ h g x ∧
      sdmaEnvelope α s₁ b a β s₂ h g x - dmaEnvelope s₁ hs₁ b a s₂ hs₂ h g x ≤
        Real.log s₁.card / α := by
  have h1lo := maEnvelope_le_smaEnvelope hα hs₁ b a x
  have h1hi := smaEnvelope_le_maEnvelope_add_log_card_div hα hs₁ b a x
  have h2lo := maEnvelope_le_smaEnvelope hβ hs₂ h g x
  have h2hi := smaEnvelope_le_maEnvelope_add_log_card_div hβ hs₂ h g x
  rw [sdmaEnvelope_def, dmaEnvelope_def]
  constructor <;> linarith

/-- Uniform absolute smoothing bound for `sdmaEnvelope` relative to `dmaEnvelope`: for `0 < α` and
`0 < β`,
`|sdmaEnvelope ... x - dmaEnvelope ... x| ≤ max (Real.log s₁.card / α) (Real.log s₂.card / β)`. -/
theorem abs_sdmaEnvelope_sub_dmaEnvelope_le {α β : ℝ} {s₁ : Finset κ₁} {s₂ : Finset κ₂}
    (hα : 0 < α) (hβ : 0 < β) (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ) (x : ι → ℝ) :
    |sdmaEnvelope α s₁ b a β s₂ h g x - dmaEnvelope s₁ hs₁ b a s₂ hs₂ h g x| ≤
      max (Real.log s₁.card / α) (Real.log s₂.card / β) := by
  obtain ⟨hlo, hhi⟩ := sdmaEnvelope_sub_dmaEnvelope_bounds hα hβ hs₁ hs₂ b a h g x
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_right _ _)).trans hlo, hhi.trans (le_max_left _ _)⟩

end SoftMaxAffineEnvelopes

/-! ### Sublattice closure and compact-domain universal approximation -/

section UniversalApproximation

variable {ι : Type*} [Fintype ι]

private lemma finUniv_nonempty {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩

private lemma maEnvelope_add_maEnvelope_fin {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (b₁ : Fin K₁ → ℝ) (a₁ : Fin K₁ → ι → ℝ) (b₂ : Fin K₂ → ℝ) (a₂ : Fin K₂ → ι → ℝ) :
    ∃ (K : ℕ) (hK : 0 < K) (b : Fin K → ℝ) (a : Fin K → ι → ℝ),
      ∀ x : ι → ℝ,
        maEnvelope Finset.univ (finUniv_nonempty hK₁) b₁ a₁ x +
            maEnvelope Finset.univ (finUniv_nonempty hK₂) b₂ a₂ x =
          maEnvelope Finset.univ (finUniv_nonempty hK) b a x := by
  let e : Fin K₁ × Fin K₂ ≃ Fin (K₁ * K₂) := finProdFinEquiv
  let b : Fin (K₁ * K₂) → ℝ := fun k ↦ b₁ (e.symm k).1 + b₂ (e.symm k).2
  let a : Fin (K₁ * K₂) → ι → ℝ := fun k ↦ a₁ (e.symm k).1 + a₂ (e.symm k).2
  have hK : 0 < K₁ * K₂ := Nat.mul_pos hK₁ hK₂
  refine ⟨K₁ * K₂, hK, b, a, fun x ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨k₁, _, hk₁⟩ := exists_mem_maEnvelope_eq (finUniv_nonempty hK₁) b₁ a₁ x
    obtain ⟨k₂, _, hk₂⟩ := exists_mem_maEnvelope_eq (finUniv_nonempty hK₂) b₂ a₂ x
    have hle := le_maEnvelope (finUniv_nonempty hK) b a (Finset.mem_univ (e (k₁, k₂))) x
    simp only [b, a, Equiv.symm_apply_apply, add_dotProduct] at hle
    linarith
  · rw [maEnvelope_le_iff]
    intro k _
    have h1 := le_maEnvelope (finUniv_nonempty hK₁) b₁ a₁ (Finset.mem_univ (e.symm k).1) x
    have h2 := le_maEnvelope (finUniv_nonempty hK₂) b₂ a₂ (Finset.mem_univ (e.symm k).2) x
    simp only [b, a, add_dotProduct]
    linarith

private lemma maEnvelope_max_maEnvelope_fin {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (b₁ : Fin K₁ → ℝ) (a₁ : Fin K₁ → ι → ℝ) (b₂ : Fin K₂ → ℝ) (a₂ : Fin K₂ → ι → ℝ) :
    ∃ (K : ℕ) (hK : 0 < K) (b : Fin K → ℝ) (a : Fin K → ι → ℝ),
      ∀ x : ι → ℝ,
        max (maEnvelope Finset.univ (finUniv_nonempty hK₁) b₁ a₁ x)
            (maEnvelope Finset.univ (finUniv_nonempty hK₂) b₂ a₂ x) =
          maEnvelope Finset.univ (finUniv_nonempty hK) b a x := by
  let e : Fin K₁ ⊕ Fin K₂ ≃ Fin (K₁ + K₂) := finSumFinEquiv
  let b : Fin (K₁ + K₂) → ℝ := Sum.elim b₁ b₂ ∘ e.symm
  let a : Fin (K₁ + K₂) → ι → ℝ := Sum.elim a₁ a₂ ∘ e.symm
  have hK : 0 < K₁ + K₂ := Nat.add_pos_left hK₁ K₂
  refine ⟨K₁ + K₂, hK, b, a, fun x ↦ le_antisymm (max_le ?_ ?_) ?_⟩
  · rw [maEnvelope_le_iff]
    intro k₁ _
    have hle := le_maEnvelope (finUniv_nonempty hK) b a (Finset.mem_univ (e (Sum.inl k₁))) x
    simpa [b, a] using hle
  · rw [maEnvelope_le_iff]
    intro k₂ _
    have hle := le_maEnvelope (finUniv_nonempty hK) b a (Finset.mem_univ (e (Sum.inr k₂))) x
    simpa [b, a] using hle
  · rw [maEnvelope_le_iff]
    intro k _
    cases hk : e.symm k with
    | inl k₁ =>
      have h1 := le_maEnvelope (finUniv_nonempty hK₁) b₁ a₁ (Finset.mem_univ k₁) x
      simp only [b, a, Function.comp_apply, hk, Sum.elim_inl]
      exact h1.trans (le_max_left _ _)
    | inr k₂ =>
      have h2 := le_maEnvelope (finUniv_nonempty hK₂) b₂ a₂ (Finset.mem_univ k₂) x
      simp only [b, a, Function.comp_apply, hk, Sum.elim_inr]
      exact h2.trans (le_max_right _ _)

/-- Every affine function `x ↦ b₀ + a₀ ⬝ᵥ x` on `ι → ℝ` is represented exactly by a `Fin`-indexed
DMA envelope. -/
theorem exists_dmaEnvelope_fin_affine (b₀ : ℝ) (a₀ : ι → ℝ) :
    ∃ (K M : ℕ) (hK : 0 < K) (hM : 0 < M)
      (b : Fin K → ℝ) (a : Fin K → ι → ℝ) (h : Fin M → ℝ) (g : Fin M → ι → ℝ),
      ∀ x : ι → ℝ,
        dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) b a
          Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) h g x = b₀ + a₀ ⬝ᵥ x := by
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun _ ↦ b₀, fun _ ↦ a₀, fun _ ↦ 0, fun _ _ ↦ 0,
    fun x ↦ ?_⟩
  have h1 :
      maEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, zero_lt_one⟩⟩)
        (fun _ : Fin 1 ↦ b₀) (fun _ ↦ a₀) x = b₀ + a₀ ⬝ᵥ x := by
    refine le_antisymm ?_
      (le_maEnvelope _ (fun _ : Fin 1 ↦ b₀) (fun _ ↦ a₀) (Finset.mem_univ (0 : Fin 1)) x)
    rw [maEnvelope_le_iff]
    intro k _
    exact le_rfl
  have h2 :
      maEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, zero_lt_one⟩⟩)
        (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ _ ↦ 0) x = 0 := by
    refine le_antisymm ?_ ?_
    · rw [maEnvelope_le_iff]
      intro k _
      simp [dotProduct]
    · have hle := le_maEnvelope (Finset.univ_nonempty_iff.mpr ⟨⟨0, zero_lt_one⟩⟩)
        (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ _ ↦ 0) (Finset.mem_univ (0 : Fin 1)) x
      have hzero : (0 : ℝ) + (fun _ : ι ↦ (0 : ℝ)) ⬝ᵥ x = 0 := by simp [dotProduct]
      rwa [hzero] at hle
  rw [dmaEnvelope_def, h1, h2, sub_zero]

/-- `Fin`-indexed DMA envelopes are closed under negation. -/
theorem exists_dmaEnvelope_fin_neg {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (b : Fin K → ℝ) (a : Fin K → ι → ℝ) (h : Fin M → ℝ) (g : Fin M → ι → ℝ) :
    ∃ (K' M' : ℕ) (hK' : 0 < K') (hM' : 0 < M')
      (b' : Fin K' → ℝ) (a' : Fin K' → ι → ℝ) (h' : Fin M' → ℝ) (g' : Fin M' → ι → ℝ),
      ∀ x : ι → ℝ,
        dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK'⟩⟩) b' a'
          Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM'⟩⟩) h' g' x =
        -dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) b a
          Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) h g x :=
  ⟨M, K, hM, hK, h, g, b, a, fun x ↦ by simp only [dmaEnvelope_def, neg_sub]⟩

/-- `Fin`-indexed DMA envelopes are closed under pointwise addition. -/
theorem exists_dmaEnvelope_fin_add {K₁ M₁ K₂ M₂ : ℕ}
    (hK₁ : 0 < K₁) (hM₁ : 0 < M₁) (hK₂ : 0 < K₂) (hM₂ : 0 < M₂)
    (b₁ : Fin K₁ → ℝ) (a₁ : Fin K₁ → ι → ℝ) (h₁ : Fin M₁ → ℝ) (g₁ : Fin M₁ → ι → ℝ)
    (b₂ : Fin K₂ → ℝ) (a₂ : Fin K₂ → ι → ℝ) (h₂ : Fin M₂ → ℝ) (g₂ : Fin M₂ → ι → ℝ) :
    ∃ (K M : ℕ) (hK : 0 < K) (hM : 0 < M)
      (b : Fin K → ℝ) (a : Fin K → ι → ℝ) (h : Fin M → ℝ) (g : Fin M → ι → ℝ),
      ∀ x : ι → ℝ,
        dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) b a
          Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) h g x =
        dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK₁⟩⟩) b₁ a₁
          Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₁⟩⟩) h₁ g₁ x +
        dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK₂⟩⟩) b₂ a₂
          Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₂⟩⟩) h₂ g₂ x := by
  obtain ⟨K, hK, b, a, hpos⟩ := maEnvelope_add_maEnvelope_fin hK₁ hK₂ b₁ a₁ b₂ a₂
  obtain ⟨M, hM, h, g, hneg⟩ := maEnvelope_add_maEnvelope_fin hM₁ hM₂ h₁ g₁ h₂ g₂
  refine ⟨K, M, hK, hM, b, a, h, g, fun x ↦ ?_⟩
  simp only [dmaEnvelope_def]
  rw [← hpos x, ← hneg x]
  ring

/-- `Fin`-indexed DMA envelopes are closed under pointwise maximum. -/
theorem exists_dmaEnvelope_fin_sup {K₁ M₁ K₂ M₂ : ℕ}
    (hK₁ : 0 < K₁) (hM₁ : 0 < M₁) (hK₂ : 0 < K₂) (hM₂ : 0 < M₂)
    (b₁ : Fin K₁ → ℝ) (a₁ : Fin K₁ → ι → ℝ) (h₁ : Fin M₁ → ℝ) (g₁ : Fin M₁ → ι → ℝ)
    (b₂ : Fin K₂ → ℝ) (a₂ : Fin K₂ → ι → ℝ) (h₂ : Fin M₂ → ℝ) (g₂ : Fin M₂ → ι → ℝ) :
    ∃ (K M : ℕ) (hK : 0 < K) (hM : 0 < M)
      (b : Fin K → ℝ) (a : Fin K → ι → ℝ) (h : Fin M → ℝ) (g : Fin M → ι → ℝ),
      ∀ x : ι → ℝ,
        dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) b a
          Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) h g x =
        max
          (dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK₁⟩⟩) b₁ a₁
            Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₁⟩⟩) h₁ g₁ x)
          (dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK₂⟩⟩) b₂ a₂
            Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₂⟩⟩) h₂ g₂ x) := by
  obtain ⟨L₁, hL₁, p₁, q₁, hadd₁⟩ := maEnvelope_add_maEnvelope_fin hK₁ hM₂ b₁ a₁ h₂ g₂
  obtain ⟨L₂, hL₂, p₂, q₂, hadd₂⟩ := maEnvelope_add_maEnvelope_fin hK₂ hM₁ b₂ a₂ h₁ g₁
  obtain ⟨K, hK, b, a, hmax⟩ := maEnvelope_max_maEnvelope_fin hL₁ hL₂ p₁ q₁ p₂ q₂
  obtain ⟨M, hM, h, g, hden⟩ := maEnvelope_add_maEnvelope_fin hM₁ hM₂ h₁ g₁ h₂ g₂
  refine ⟨K, M, hK, hM, b, a, h, g, fun x ↦ ?_⟩
  simp only [dmaEnvelope_def]
  rw [← hmax x, ← hadd₁ x, ← hadd₂ x, ← hden x]
  set u₁ := maEnvelope Finset.univ (finUniv_nonempty hK₁) b₁ a₁ x
  set v₁ := maEnvelope Finset.univ (finUniv_nonempty hM₁) h₁ g₁ x
  set u₂ := maEnvelope Finset.univ (finUniv_nonempty hK₂) b₂ a₂ x
  set v₂ := maEnvelope Finset.univ (finUniv_nonempty hM₂) h₂ g₂ x
  rcases le_total (u₁ - v₁) (u₂ - v₂) with hle | hle
  · rw [max_eq_right hle, max_eq_right (by linarith : u₁ + v₂ ≤ u₂ + v₁)]
    ring
  · rw [max_eq_left hle, max_eq_left (by linarith : u₂ + v₁ ≤ u₁ + v₂)]
    ring

/-- `Fin`-indexed DMA envelopes are closed under pointwise minimum. -/
theorem exists_dmaEnvelope_fin_inf {K₁ M₁ K₂ M₂ : ℕ}
    (hK₁ : 0 < K₁) (hM₁ : 0 < M₁) (hK₂ : 0 < K₂) (hM₂ : 0 < M₂)
    (b₁ : Fin K₁ → ℝ) (a₁ : Fin K₁ → ι → ℝ) (h₁ : Fin M₁ → ℝ) (g₁ : Fin M₁ → ι → ℝ)
    (b₂ : Fin K₂ → ℝ) (a₂ : Fin K₂ → ι → ℝ) (h₂ : Fin M₂ → ℝ) (g₂ : Fin M₂ → ι → ℝ) :
    ∃ (K M : ℕ) (hK : 0 < K) (hM : 0 < M)
      (b : Fin K → ℝ) (a : Fin K → ι → ℝ) (h : Fin M → ℝ) (g : Fin M → ι → ℝ),
      ∀ x : ι → ℝ,
        dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) b a
          Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) h g x =
        min
          (dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK₁⟩⟩) b₁ a₁
            Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₁⟩⟩) h₁ g₁ x)
          (dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK₂⟩⟩) b₂ a₂
            Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₂⟩⟩) h₂ g₂ x) := by
  obtain ⟨K₁', M₁', hK₁', hM₁', b₁', a₁', h₁', g₁', hneg₁⟩ :=
    exists_dmaEnvelope_fin_neg hK₁ hM₁ b₁ a₁ h₁ g₁
  obtain ⟨K₂', M₂', hK₂', hM₂', b₂', a₂', h₂', g₂', hneg₂⟩ :=
    exists_dmaEnvelope_fin_neg hK₂ hM₂ b₂ a₂ h₂ g₂
  obtain ⟨K', M', hK', hM', b', a', h', g', hsup⟩ :=
    exists_dmaEnvelope_fin_sup hK₁' hM₁' hK₂' hM₂' b₁' a₁' h₁' g₁' b₂' a₂' h₂' g₂'
  obtain ⟨K, M, hK, hM, b, a, h, g, hneg⟩ :=
    exists_dmaEnvelope_fin_neg hK' hM' b' a' h' g'
  refine ⟨K, M, hK, hM, b, a, h, g, fun x ↦ ?_⟩
  rw [hneg x, hsup x, hneg₁ x, hneg₂ x, ← min_neg_neg, neg_neg, neg_neg]

private lemma exists_affine_interpolate (x y : ι → ℝ) (ux uy : ℝ) (hxy : x ≠ y) :
    ∃ (b₀ : ℝ) (a₀ : ι → ℝ), b₀ + a₀ ⬝ᵥ x = ux ∧ b₀ + a₀ ⬝ᵥ y = uy := by
  classical
  have hex : ∃ i : ι, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hdiff : x i₀ - y i₀ ≠ 0 := sub_ne_zero.mpr hi₀
  let s : ℝ := (ux - uy) / (x i₀ - y i₀)
  let b₀ : ℝ := ux - s * x i₀
  let a₀ : ι → ℝ := fun i ↦ if i = i₀ then s else 0
  refine ⟨b₀, a₀, ?_, ?_⟩
  · have hdot : a₀ ⬝ᵥ x = s * x i₀ := by
      simp [dotProduct, a₀]
    rw [hdot]
    simp [b₀]
  · have hdot : a₀ ⬝ᵥ y = s * y i₀ := by
      simp [dotProduct, a₀]
    rw [hdot]
    have hmul : s * (x i₀ - y i₀) = ux - uy := div_mul_cancel₀ _ hdiff
    dsimp only [b₀]
    linarith

/-- Universal approximation on compact sets by `Fin`-indexed DMA envelopes: every continuous
function on a compact set `C ⊆ (ι → ℝ)` is uniformly approximated within any `ε > 0` by a
`Fin`-indexed difference-of-max-affine envelope. -/
theorem exists_dmaEnvelope_fin_approx_on_isCompact {C : Set (ι → ℝ)} (hC : IsCompact C)
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K M : ℕ) (hK : 0 < K) (hM : 0 < M)
      (b : Fin K → ℝ) (a : Fin K → ι → ℝ) (h : Fin M → ℝ) (g : Fin M → ι → ℝ),
      ∀ x ∈ C,
        |dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) b a
            Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) h g x - f x| < ε := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let L : Set C(C, ℝ) :=
    {φ | ∃ (K M : ℕ) (hK : 0 < K) (hM : 0 < M)
      (b : Fin K → ℝ) (a : Fin K → ι → ℝ) (h : Fin M → ℝ) (g : Fin M → ι → ℝ),
      ∀ x : C, φ x =
        dmaEnvelope Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) b a
          Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) h g x}
  have hL_nonempty : L.Nonempty := by
    obtain ⟨K, M, hK, hM, b, a, h, g, haff⟩ := exists_dmaEnvelope_fin_affine (0 : ℝ) (0 : ι → ℝ)
    refine ⟨⟨fun x : C ↦
        dmaEnvelope Finset.univ (finUniv_nonempty hK) b a Finset.univ (finUniv_nonempty hM) h g x,
      (continuous_dmaEnvelope _ _ b a _ _ h g).comp continuous_subtypeVal⟩,
      K, M, hK, hM, b, a, h, g, fun _ ↦ rfl⟩
  have hL_inf : ∀ φ₁ ∈ L, ∀ φ₂ ∈ L, φ₁ ⊓ φ₂ ∈ L := by
    rintro φ₁ ⟨K₁, M₁, hK₁, hM₁, b₁, a₁, h₁, g₁, hEq₁⟩
      φ₂ ⟨K₂, M₂, hK₂, hM₂, b₂, a₂, h₂, g₂, hEq₂⟩
    obtain ⟨K, M, hK, hM, b, a, h, g, hinf⟩ :=
      exists_dmaEnvelope_fin_inf hK₁ hM₁ hK₂ hM₂ b₁ a₁ h₁ g₁ b₂ a₂ h₂ g₂
    refine ⟨K, M, hK, hM, b, a, h, g, fun x ↦ ?_⟩
    change min (φ₁ x) (φ₂ x) = _
    rw [hEq₁ x, hEq₂ x, hinf x]
  have hL_sup : ∀ φ₁ ∈ L, ∀ φ₂ ∈ L, φ₁ ⊔ φ₂ ∈ L := by
    rintro φ₁ ⟨K₁, M₁, hK₁, hM₁, b₁, a₁, h₁, g₁, hEq₁⟩
      φ₂ ⟨K₂, M₂, hK₂, hM₂, b₂, a₂, h₂, g₂, hEq₂⟩
    obtain ⟨K, M, hK, hM, b, a, h, g, hsup⟩ :=
      exists_dmaEnvelope_fin_sup hK₁ hM₁ hK₂ hM₂ b₁ a₁ h₁ g₁ b₂ a₂ h₂ g₂
    refine ⟨K, M, hK, hM, b, a, h, g, fun x ↦ ?_⟩
    change max (φ₁ x) (φ₂ x) = _
    rw [hEq₁ x, hEq₂ x, hsup x]
  have hL_sep : L.SeparatesPointsStrongly := by
    intro v x y
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨K, M, hK, hM, b, a, h, g, haff⟩ :=
        exists_dmaEnvelope_fin_affine (v x) (0 : ι → ℝ)
      let φ : C(C, ℝ) :=
        ⟨fun z : C ↦
            dmaEnvelope Finset.univ (finUniv_nonempty hK) b a
              Finset.univ (finUniv_nonempty hM) h g z,
          (continuous_dmaEnvelope _ _ b a _ _ h g).comp continuous_subtypeVal⟩
      refine ⟨φ, ⟨K, M, hK, hM, b, a, h, g, fun _ ↦ rfl⟩, ?_, ?_⟩ <;>
        simp [φ, haff, dotProduct]
    · have hne : (x : ι → ℝ) ≠ (y : ι → ℝ) := fun hval ↦ hxy (Subtype.ext hval)
      obtain ⟨b₀, a₀, hbx, hby⟩ :=
        exists_affine_interpolate (x : ι → ℝ) (y : ι → ℝ) (v x) (v y) hne
      obtain ⟨K, M, hK, hM, b, a, h, g, haff⟩ := exists_dmaEnvelope_fin_affine b₀ a₀
      let φ : C(C, ℝ) :=
        ⟨fun z : C ↦
            dmaEnvelope Finset.univ (finUniv_nonempty hK) b a
              Finset.univ (finUniv_nonempty hM) h g z,
          (continuous_dmaEnvelope _ _ b a _ _ h g).comp continuous_subtypeVal⟩
      refine ⟨φ, ⟨K, M, hK, hM, b, a, h, g, fun _ ↦ rfl⟩, ?_, ?_⟩
      · simpa [φ, haff] using hbx
      · simpa [φ, haff] using hby
  have hdense : closure L = ⊤ :=
    ContinuousMap.sublattice_closure_eq_top L hL_nonempty hL_inf hL_sup hL_sep
  let fC : C(C, ℝ) := ⟨fun x : C ↦ f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have hf_mem : fC ∈ closure L := by
    rw [hdense]
    trivial
  obtain ⟨φ, hφL, hdist⟩ := Metric.mem_closure_iff.mp hf_mem ε hε
  obtain ⟨K, M, hK, hM, b, a, h, g, hEq⟩ := hφL
  refine ⟨K, M, hK, hM, b, a, h, g, fun x hx ↦ ?_⟩
  have hpt : dist (fC ⟨x, hx⟩) (φ ⟨x, hx⟩) ≤ dist fC φ :=
    ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : C)
  have hlt : dist (φ ⟨x, hx⟩) (fC ⟨x, hx⟩) < ε := by
    rw [dist_comm]
    exact hpt.trans_lt hdist
  have hfC_apply : fC ⟨x, hx⟩ = f x := rfl
  rwa [Real.dist_eq, hEq ⟨x, hx⟩, hfC_apply] at hlt

/-- Universal approximation on compact sets by smooth `Fin`-indexed SDMA envelopes: every continuous
function on a compact set `C ⊆ (ι → ℝ)` is uniformly approximated within any `ε > 0` by a
$C^\infty$-smooth `Fin`-indexed difference-of-softmax-affine envelope with positive temperature
parameters `0 < α` and `0 < β`. -/
theorem exists_sdmaEnvelope_fin_approx_on_isCompact {C : Set (ι → ℝ)} (hC : IsCompact C)
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K M : ℕ), 0 < K ∧ 0 < M ∧
      ∃ (α β : ℝ), 0 < α ∧ 0 < β ∧
        ∃ (b : Fin K → ℝ) (a : Fin K → ι → ℝ) (h : Fin M → ℝ) (g : Fin M → ι → ℝ),
          ∀ x ∈ C, |sdmaEnvelope α Finset.univ b a β Finset.univ h g x - f x| < ε := by
  obtain ⟨K, M, hK, hM, b, a, h, g, hdma⟩ :=
    exists_dmaEnvelope_fin_approx_on_isCompact hC hf (half_pos hε)
  have hlogK_nonneg : 0 ≤ Real.log (K : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr hK)
  have hlogM_nonneg : 0 ≤ Real.log (M : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr hM)
  have hmax_nonneg : 0 ≤ max (Real.log (K : ℝ)) (Real.log (M : ℝ)) :=
    hlogK_nonneg.trans (le_max_left _ _)
  let L : ℝ := max (Real.log (K : ℝ)) (Real.log (M : ℝ)) + 1
  have hL_pos : 0 < L := by linarith
  let α : ℝ := 2 * L / ε
  have hα : 0 < α := div_pos (mul_pos two_pos hL_pos) hε
  refine ⟨K, M, hK, hM, α, α, hα, hα, b, a, h, g, fun x hx ↦ ?_⟩
  have hsmooth := abs_sdmaEnvelope_sub_dmaEnvelope_le hα hα
    (finUniv_nonempty hK) (finUniv_nonempty hM) b a h g x
  simp only [Finset.card_univ, Fintype.card_fin] at hsmooth
  have hbound : max (Real.log (K : ℝ) / α) (Real.log (M : ℝ) / α) < ε / 2 := by
    have hK_lt : Real.log (K : ℝ) / α < ε / 2 := by
      rw [div_lt_iff₀ hα]
      have hcalc : ε / 2 * α = L := by
        dsimp only [α]
        field_simp [hε.ne']
      rw [hcalc]
      have hle : Real.log (K : ℝ) ≤ max (Real.log (K : ℝ)) (Real.log (M : ℝ)) := le_max_left _ _
      linarith
    have hM_lt : Real.log (M : ℝ) / α < ε / 2 := by
      rw [div_lt_iff₀ hα]
      have hcalc : ε / 2 * α = L := by
        dsimp only [α]
        field_simp [hε.ne']
      rw [hcalc]
      have hle : Real.log (M : ℝ) ≤ max (Real.log (K : ℝ)) (Real.log (M : ℝ)) := le_max_right _ _
      linarith
    exact max_lt hK_lt hM_lt
  have htri :
      |sdmaEnvelope α Finset.univ b a α Finset.univ h g x - f x| ≤
        |sdmaEnvelope α Finset.univ b a α Finset.univ h g x -
            dmaEnvelope Finset.univ (finUniv_nonempty hK) b a
              Finset.univ (finUniv_nonempty hM) h g x| +
          |dmaEnvelope Finset.univ (finUniv_nonempty hK) b a
              Finset.univ (finUniv_nonempty hM) h g x - f x| := by
    have hsub :
        sdmaEnvelope α Finset.univ b a α Finset.univ h g x - f x =
          (sdmaEnvelope α Finset.univ b a α Finset.univ h g x -
              dmaEnvelope Finset.univ (finUniv_nonempty hK) b a
                Finset.univ (finUniv_nonempty hM) h g x) +
            (dmaEnvelope Finset.univ (finUniv_nonempty hK) b a
                Finset.univ (finUniv_nonempty hM) h g x - f x) := by ring
    rw [hsub]
    exact abs_add_le _ _
  linarith [hdma x hx, hsmooth.trans_lt hbound]

end UniversalApproximation

end Optimization
