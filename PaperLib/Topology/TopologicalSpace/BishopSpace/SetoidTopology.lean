module

public import PaperLib.Topology.TopologicalSpace.BishopSpace.Setoid
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bishop Topologies, Bishop Spaces, Inductive Closure, and Morphisms

Function-theoretic core of Bishop topology: `BishopContinuous` on $\mathbb{R}$, uniform closeness
and boundedness (`BishopFun.UniformClose`, `BishopFun.uniformClosure`,
`BishopFun.IsBoundedRealFun`, `BishopFun.boundedPart`), `BishopTopology` and `BishopSpace` with
complete-lattice structure, inductive closures (`BishopClosurePred`, `BishopTopology.bishopClosure`)
with Galois insertion, and morphisms, $\bigvee$-lifting, open morphisms, and isomorphisms
(`BishopHom`, `BishopHom.IsOpen`, `BishopIso`, `BishopSpace.Iso`).

## Main declarations

- `PaperLib.Topology.BishopContinuous`, `PaperLib.Topology.bishopContinuous_iff_continuous`,
  `PaperLib.Topology.bishopContinuous_id`, `PaperLib.Topology.bishopContinuous_const`,
  `PaperLib.Topology.BishopContinuous.add`, `PaperLib.Topology.BishopContinuous.mul`,
  `PaperLib.Topology.BishopContinuous.abs`, `PaperLib.Topology.BishopContinuous.comp`,
  `PaperLib.Topology.BishopFun.UniformClose`, `PaperLib.Topology.BishopFun.uniformClosure`,
  `PaperLib.Topology.BishopFun.IsBoundedRealFun`, `PaperLib.Topology.BishopFun.boundedPart`,
  `PaperLib.Topology.BishopFun.uniformClosure_idempotent`,
  `PaperLib.Topology.BishopFun.isBoundedRealFun_of_mem_uniformClosure`.
- `PaperLib.Topology.BishopTopology`, `PaperLib.Topology.BishopTopology.ofComp`,
  `PaperLib.Topology.BishopTopology.trivial`, `PaperLib.Topology.BishopTopology.discrete`,
  `PaperLib.Topology.BishopTopology.bounded`, `PaperLib.Topology.BishopTopology.bicReal`,
  `PaperLib.Topology.BishopTopology.instCompleteLattice`,
  `PaperLib.Topology.BishopTopology.strict_chain_real`, `PaperLib.Topology.BishopSpace`,
  `PaperLib.Topology.BishopSpace.real`, `PaperLib.Topology.BishopSpace.bounded`,
  `PaperLib.Topology.BishopSpace.trivial`, `PaperLib.Topology.BishopSpace.discrete`,
  `PaperLib.Topology.BishopSpace.topologySet`, `PaperLib.Topology.BishopClosurePred`,
  `PaperLib.Topology.BishopTopology.bishopClosure`,
  `PaperLib.Topology.BishopTopology.bishopClosure_induction`,
  `PaperLib.Topology.BishopTopology.bishopClosure_le_iff`,
  `PaperLib.Topology.BishopTopology.bishopClosureGI`,
  `PaperLib.Topology.BishopTopology.bishopClosure_eq_sInf`, `PaperLib.Topology.BishopHom`,
  `PaperLib.Topology.BishopHom.spaceSet`, `PaperLib.Topology.BishopHom.pullbackMap`,
  `PaperLib.Topology.BishopHom.realEquivTopology`,
  `PaperLib.Topology.bishopHom_real_equiv_topology`, `PaperLib.Topology.bishopHom_vee_lifting`,
  `PaperLib.Topology.BishopHom.IsOpen`, `PaperLib.Topology.BishopIso`,
  `PaperLib.Topology.BishopSpace.Iso`,
  `PaperLib.Topology.BishopHom.isOpen_iff_exists_iso_of_bishopEquiv`.

## References

* Iosif Petrakis, *Direct spectra of Bishop spaces and their limits*, arXiv:1907.03273 (2021)
  (source licensed under CC BY 4.0).
-/
public section

namespace PaperLib.Topology

universe u v w t
/-! ### Bishop Continuous Functions on `ℝ` -/

/-- A function `φ : ℝ → ℝ` is *Bishop continuous* if on every interval `[-n, n]` (`0 < n`) it
admits a modulus of uniform continuity `ω : ℝ⁺ → ℝ⁺`. -/
@[expose] def BishopContinuous (φ : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∃ ω : {ε : ℝ // 0 < ε} → {δ : ℝ // 0 < δ},
    ∀ ε (hε : 0 < ε), ∀ x ∈ Set.Icc (-(n : ℝ)) n, ∀ y ∈ Set.Icc (-(n : ℝ)) n,
      |x - y| < (ω ⟨ε, hε⟩).val → |φ x - φ y| ≤ ε

/-- Definitional unfolding of `BishopContinuous`. -/
lemma bishopContinuous_def (φ : ℝ → ℝ) : BishopContinuous φ = ∀ (n : ℕ), 0 < n →
    ∃ ω : {ε : ℝ // 0 < ε} → {δ : ℝ // 0 < δ}, ∀ ε (hε : 0 < ε),
      ∀ x ∈ Set.Icc (-(n : ℝ)) n, ∀ y ∈ Set.Icc (-(n : ℝ)) n,
        |x - y| < (ω ⟨ε, hε⟩).val → |φ x - φ y| ≤ ε := rfl

/-- Characterization of `BishopContinuous`. -/
lemma bishopContinuous_iff {φ : ℝ → ℝ} : BishopContinuous φ ↔ ∀ (n : ℕ), 0 < n →
    ∃ ω : {ε : ℝ // 0 < ε} → {δ : ℝ // 0 < δ}, ∀ ε (hε : 0 < ε),
      ∀ x ∈ Set.Icc (-(n : ℝ)) n, ∀ y ∈ Set.Icc (-(n : ℝ)) n,
        |x - y| < (ω ⟨ε, hε⟩).val → |φ x - φ y| ≤ ε := Iff.rfl

/-- A function `φ : ℝ → ℝ` is Bishop continuous iff it is Euclidean continuous on `ℝ`. -/
theorem bishopContinuous_iff_continuous (φ : ℝ → ℝ) : BishopContinuous φ ↔ Continuous φ := by
  classical
  refine ⟨fun hφ ↦ Metric.continuous_iff.mpr fun x₀ ε hε ↦ ?_, fun hφ n _ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (|x₀| + 1)
    obtain ⟨ω, hω⟩ := hφ n (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn))
    let δ₁ : ℝ := (ω ⟨ε / 2, half_pos hε⟩).val
    refine ⟨min 1 δ₁, lt_min zero_lt_one (ω ⟨ε / 2, half_pos hε⟩).property, fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hxn : |x| ≤ n := by
      have := abs_add_le (x - x₀) x₀; rw [sub_add_cancel] at this
      linarith [lt_of_lt_of_le hx (min_le_left _ _), hn]
    linarith [hω (ε / 2) (half_pos hε) x (abs_le.mp hxn) x₀
      (abs_le.mp (le_trans (le_add_of_nonneg_right zero_le_one) hn.le))
      (lt_of_lt_of_le hx (min_le_right _ _))]
  · have huc : UniformContinuousOn φ (Set.Icc (-(n : ℝ)) n) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc; choose δ hδ_pos hδ_bound using huc
    refine ⟨fun r ↦ ⟨δ r.val r.property, hδ_pos r.val r.property⟩, fun ε hε x hx y hy hxy ↦ ?_⟩
    rw [← Real.dist_eq] at hxy
    exact le_of_lt (by simpa [Real.dist_eq] using hδ_bound ε hε x hx y hy hxy)

/-- The identity function on `ℝ` is Bishop continuous. -/
theorem bishopContinuous_id : BishopContinuous id :=
  (bishopContinuous_iff_continuous id).mpr continuous_id

/-- Every constant function on `ℝ` is Bishop continuous. -/
theorem bishopContinuous_const (a : ℝ) : BishopContinuous (fun _ ↦ a) :=
  (bishopContinuous_iff_continuous _).mpr continuous_const

namespace BishopContinuous
private lemma of_cont {φ : ℝ → ℝ} (h : Continuous φ) : BishopContinuous φ :=
  (bishopContinuous_iff_continuous φ).mpr h

private lemma to_cont {φ : ℝ → ℝ} (h : BishopContinuous φ) : Continuous φ :=
  (bishopContinuous_iff_continuous φ).mp h

/-- Pointwise sum of Bishop continuous functions on `ℝ` is Bishop continuous. -/
theorem add {φ ψ : ℝ → ℝ} (hφ : BishopContinuous φ) (hψ : BishopContinuous ψ) :
    BishopContinuous (fun x ↦ φ x + ψ x) := of_cont ((to_cont hφ).add (to_cont hψ))

/-- Pointwise negation of a Bishop continuous function on `ℝ` is Bishop continuous. -/
theorem neg {φ : ℝ → ℝ} (hφ : BishopContinuous φ) : BishopContinuous (fun x ↦ -φ x) :=
  of_cont (to_cont hφ).neg

/-- Pointwise difference of Bishop continuous functions on `ℝ` is Bishop continuous. -/
theorem sub {φ ψ : ℝ → ℝ} (hφ : BishopContinuous φ) (hψ : BishopContinuous ψ) :
    BishopContinuous (fun x ↦ φ x - ψ x) := of_cont ((to_cont hφ).sub (to_cont hψ))

/-- Pointwise product of Bishop continuous functions on `ℝ` is Bishop continuous. -/
theorem mul {φ ψ : ℝ → ℝ} (hφ : BishopContinuous φ) (hψ : BishopContinuous ψ) :
    BishopContinuous (fun x ↦ φ x * ψ x) := of_cont ((to_cont hφ).mul (to_cont hψ))

/-- Pointwise scalar multiple of a Bishop continuous function on `ℝ` is Bishop continuous. -/
theorem smul (c : ℝ) {φ : ℝ → ℝ} (hφ : BishopContinuous φ) : BishopContinuous (fun x ↦ c * φ x) :=
  of_cont (continuous_const.mul (to_cont hφ))

/-- Pointwise absolute value of a Bishop continuous function on `ℝ` is Bishop continuous. -/
theorem abs {φ : ℝ → ℝ} (hφ : BishopContinuous φ) : BishopContinuous (fun x ↦ |φ x|) :=
  of_cont (to_cont hφ).abs

/-- Composition of Bishop continuous functions on `ℝ` is Bishop continuous. -/
theorem comp {φ ψ : ℝ → ℝ} (hφ : BishopContinuous φ) (hψ : BishopContinuous ψ) :
    BishopContinuous (φ ∘ ψ) := of_cont ((to_cont hφ).comp (to_cont hψ))

private lemma exists_bound_Icc {φ : ℝ → ℝ} (hφ : BishopContinuous φ) (M : ℝ) :
    ∃ B : ℝ, ∀ t ∈ Set.Icc (-M) M, |φ t| ≤ B :=
  let ⟨B, hB⟩ := (isCompact_Icc.image (continuous_abs.comp (to_cont hφ))).bddAbove
  ⟨B, fun t ht ↦ hB ⟨t, ht, rfl⟩⟩
end BishopContinuous
/-! ### Uniform Closeness, Uniform Closure, and Bounded Functions -/
namespace BishopFun
section UniformAndBounded
variable {X : BishopSet.{u}} {Y : BishopSet.{v}}
private lemma abs_add_real (a b : ℝ) : |a + b| ≤ |a| + |b| := abs_add_le a b

private lemma abs_sub_real (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg]; simpa [abs_neg] using abs_add_le a (-b)

private lemma abs_neg_real (a : ℝ) : |-a| = |a| := abs_neg a

private lemma abs_mul_real (a b : ℝ) : |a * b| = |a| * |b| := abs_mul a b

private lemma abs_abs_real (a : ℝ) : |(|a|)| = |a| := abs_abs a

private lemma abs_sub_tri_real (a b c : ℝ) : |c - a| ≤ |c - b| + |b - a| := by
  simpa [sub_add_sub_cancel] using abs_add_le (c - b) (b - a)

private lemma sub_eq_add_neg_real (a b : ℝ) : a - b = a + -b := sub_eq_add_neg a b

/-- Real-valued Bishop functions `f` and `g` on `X` are *`ε`-uniformly close* if
`|g x - f x| ≤ ε` for every `x : X`. -/
@[expose] def UniformClose (f g : BishopFun X BishopSet.real) (ε : ℝ) : Prop :=
  ∀ x : X, @abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (g x) (f x)) ≤ ε

/-- Definitional unfolding of `BishopFun.UniformClose`. -/
lemma uniformClose_def (f g : BishopFun X BishopSet.real) (ε : ℝ) :
    UniformClose f g ε = ∀ x : X, @abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (g x) (f x)) ≤ ε := rfl

/-- Characterization of `BishopFun.UniformClose`. -/
lemma uniformClose_iff {f g : BishopFun X BishopSet.real} {ε : ℝ} :
    UniformClose f g ε ↔ ∀ x : X, @abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (g x) (f x)) ≤ ε := Iff.rfl

/-- Reflexivity of `BishopFun.UniformClose` for `0 ≤ ε`. -/
lemma UniformClose.refl (f : BishopFun X BishopSet.real) {ε : ℝ} (hε : 0 ≤ ε) :
    f.UniformClose f ε := fun x ↦ by let a : ℝ := f x; change |a - a| ≤ ε; simpa using hε

/-- Symmetry of `BishopFun.UniformClose`. -/
lemma UniformClose.symm {f g : BishopFun X BishopSet.real} {ε : ℝ} (h : f.UniformClose g ε) :
    g.UniformClose f ε := fun x ↦ by
  let a : ℝ := f x; let b : ℝ := g x; change |a - b| ≤ ε; rw [abs_sub_comm]; exact h x

/-- Triangle inequality for `BishopFun.UniformClose`. -/
lemma UniformClose.trans {f g k : BishopFun X BishopSet.real} {ε₁ ε₂ : ℝ}
    (h₁ : f.UniformClose g ε₁) (h₂ : g.UniformClose k ε₂) : f.UniformClose k (ε₁ + ε₂) :=
  fun x ↦ le_trans (abs_sub_tri_real (f x) (g x) (k x)) (by linarith [h₁ x, h₂ x])

/-- Monotonicity of `BishopFun.UniformClose` in `ε`. -/
lemma UniformClose.mono {f g : BishopFun X BishopSet.real} {ε₁ ε₂ : ℝ}
    (h : f.UniformClose g ε₁) (hle : ε₁ ≤ ε₂) : f.UniformClose g ε₂ := fun x ↦ le_trans (h x) hle

/-- Pre-composition preserves `ε`-uniform closeness. -/
lemma UniformClose.comp {f g : BishopFun Y BishopSet.real} {ε : ℝ}
    (h : f.UniformClose g ε) (u : BishopFun X Y) : (f.comp u).UniformClose (g.comp u) ε :=
  fun x ↦ h (u x)

/-- The *uniform closure* of a set `Φ` of real-valued Bishop functions on `X`. -/
@[expose] def uniformClosure (Φ : Set (BishopFun X BishopSet.real)) :
    Set (BishopFun X BishopSet.real) :=
  {f | ∀ ε > 0, ∃ g ∈ Φ, f.UniformClose g ε}

/-- Membership characterization for `BishopFun.uniformClosure`. -/
lemma mem_uniformClosure_iff {Φ : Set (BishopFun X BishopSet.real)}
    {f : BishopFun X BishopSet.real} :
    f ∈ uniformClosure Φ ↔ ∀ ε > 0, ∃ g ∈ Φ, f.UniformClose g ε := Iff.rfl

/-- Every set of real-valued Bishop functions is contained in its uniform closure. -/
theorem subset_uniformClosure (Φ : Set (BishopFun X BishopSet.real)) : Φ ⊆ uniformClosure Φ :=
  fun f hf _ hε ↦ ⟨f, hf, UniformClose.refl f hε.le⟩

/-- Monotonicity of `BishopFun.uniformClosure`. -/
theorem uniformClosure_mono {Φ Ψ : Set (BishopFun X BishopSet.real)} (h : Φ ⊆ Ψ) :
    uniformClosure Φ ⊆ uniformClosure Ψ := fun _ hf ε hε ↦
  let ⟨g, hg, hfg⟩ := hf ε hε; ⟨g, h hg, hfg⟩

/-- Idempotence of `BishopFun.uniformClosure`. -/
@[simp] theorem uniformClosure_idempotent (Φ : Set (BishopFun X BishopSet.real)) :
    uniformClosure (uniformClosure Φ) = uniformClosure Φ := by
  refine Set.Subset.antisymm (fun f hf ε hε ↦ ?_) (subset_uniformClosure _)
  obtain ⟨g, hg, hfg⟩ := hf (ε / 2) (half_pos hε); obtain ⟨k, hk, hgk⟩ := hg (ε / 2) (half_pos hε)
  exact ⟨k, hk, by simpa [add_halves] using hfg.trans hgk⟩

/-- A real-valued Bishop function `f` on `X` is *bounded* if `∃ M : ℝ, ∀ x : X, |f x| ≤ M`. -/
@[expose] def IsBoundedRealFun (f : BishopFun X BishopSet.real) : Prop :=
  ∃ M : ℝ, ∀ x : X, @abs ℝ _ _ (f x) ≤ M

/-- Definitional unfolding of `BishopFun.IsBoundedRealFun`. -/
lemma isBoundedRealFun_def (f : BishopFun X BishopSet.real) :
    f.IsBoundedRealFun = ∃ M : ℝ, ∀ x : X, @abs ℝ _ _ (f x) ≤ M := rfl

/-- Characterization of `BishopFun.IsBoundedRealFun`. -/
lemma isBoundedRealFun_iff {f : BishopFun X BishopSet.real} :
    f.IsBoundedRealFun ↔ ∃ M : ℝ, ∀ x : X, @abs ℝ _ _ (f x) ≤ M := Iff.rfl

private lemma isBoundedRealFun_iff_pos {f : BishopFun X BishopSet.real} :
    f.IsBoundedRealFun ↔ ∃ M > 0, ∀ x : X, @abs ℝ _ _ (f x) ≤ M :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨max M (1 : ℝ), lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x ↦ le_trans (hM x) (le_max_left _ _)⟩, fun ⟨M, _, hM⟩ ↦ ⟨M, hM⟩⟩

/-- Constant real-valued Bishop functions are bounded. -/
theorem isBoundedRealFun_const (X : BishopSet.{u}) (a : ℝ) :
    (BishopFun.const X a).IsBoundedRealFun := ⟨|a|, fun _ ↦ le_rfl⟩

/-- Pointwise sum of bounded real-valued Bishop functions is bounded. -/
theorem IsBoundedRealFun.add {f g : BishopFun X BishopSet.real}
    (hf : f.IsBoundedRealFun) (hg : g.IsBoundedRealFun) : (f + g).IsBoundedRealFun :=
  let ⟨M₁, h₁⟩ := hf; let ⟨M₂, h₂⟩ := hg
  ⟨M₁ + M₂, fun x ↦ le_trans (abs_add_real (f x) (g x)) (add_le_add (h₁ x) (h₂ x))⟩

/-- Pointwise negation of a bounded real-valued Bishop function is bounded. -/
theorem IsBoundedRealFun.neg {f : BishopFun X BishopSet.real}
    (hf : f.IsBoundedRealFun) : (-f).IsBoundedRealFun :=
  let ⟨M, h⟩ := hf; ⟨M, fun x ↦ (abs_neg_real (f x)).symm ▸ h x⟩

/-- Pointwise difference of bounded real-valued Bishop functions is bounded. -/
theorem IsBoundedRealFun.sub {f g : BishopFun X BishopSet.real}
    (hf : f.IsBoundedRealFun) (hg : g.IsBoundedRealFun) : (f - g).IsBoundedRealFun :=
  let ⟨M₁, h₁⟩ := hf; let ⟨M₂, h₂⟩ := hg
  ⟨M₁ + M₂, fun x ↦ le_trans (abs_sub_real (f x) (g x)) (add_le_add (h₁ x) (h₂ x))⟩

/-- Pointwise product of bounded real-valued Bishop functions is bounded. -/
theorem IsBoundedRealFun.mul {f g : BishopFun X BishopSet.real}
    (hf : f.IsBoundedRealFun) (hg : g.IsBoundedRealFun) : (f * g).IsBoundedRealFun :=
  let ⟨M₁, hM₁, h₁⟩ := isBoundedRealFun_iff_pos.mp hf
  let ⟨M₂, _, h₂⟩ := isBoundedRealFun_iff_pos.mp hg; ⟨M₁ * M₂, fun x ↦
    (abs_mul_real (f x) (g x)).symm ▸ mul_le_mul (h₁ x) (h₂ x) (abs_nonneg _) hM₁.le⟩

/-- Pointwise scalar multiple of a bounded real-valued Bishop function is bounded. -/
theorem IsBoundedRealFun.smul (c : ℝ) {f : BishopFun X BishopSet.real}
    (hf : f.IsBoundedRealFun) : (c • f).IsBoundedRealFun :=
  let ⟨M, h⟩ := hf; ⟨|c| * M, fun x ↦
    (abs_mul_real c (f x)).symm ▸ mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)⟩

/-- Pointwise absolute value of a bounded real-valued Bishop function is bounded. -/
theorem IsBoundedRealFun.absFun {f : BishopFun X BishopSet.real}
    (hf : f.IsBoundedRealFun) : f.absFun.IsBoundedRealFun :=
  let ⟨M, h⟩ := hf; ⟨M, fun x ↦ (abs_abs_real (f x)).symm ▸ h x⟩

/-- Pre-composition preserves boundedness of real-valued Bishop functions. -/
theorem IsBoundedRealFun.comp {f : BishopFun Y BishopSet.real}
    (hf : f.IsBoundedRealFun) (u : BishopFun X Y) : (f.comp u).IsBoundedRealFun :=
  let ⟨M, h⟩ := hf; ⟨M, fun x ↦ h (u x)⟩

/-- Post-composition of a bounded function with a Bishop continuous `ℝ → ℝ` is bounded. -/
theorem IsBoundedRealFun.compReal {f : BishopFun X BishopSet.real}
    (hf : f.IsBoundedRealFun) {φ : ℝ → ℝ} (hφ : BishopContinuous φ) :
    (f.compReal φ).IsBoundedRealFun :=
  let ⟨M, h⟩ := hf; let ⟨B, hB⟩ := hφ.exists_bound_Icc M; ⟨B, fun x ↦ hB (f x) (abs_le.mp (h x))⟩

/-- Uniform limits of uniformly bounded collections of real-valued Bishop functions are bounded. -/
theorem isBoundedRealFun_of_mem_uniformClosure {Φ : Set (BishopFun X BishopSet.real)}
    (hΦ : ∀ g ∈ Φ, g.IsBoundedRealFun) {f : BishopFun X BishopSet.real}
    (hf : f ∈ uniformClosure Φ) : f.IsBoundedRealFun := by
  obtain ⟨g, hg, hfg⟩ := hf 1 zero_lt_one; obtain ⟨M, hM⟩ := hΦ g hg
  exact ⟨M + 1, fun x ↦ by
    let a : ℝ := f x; let b : ℝ := g x
    have := abs_add_le (a - b) b; rw [sub_add_cancel, abs_sub_comm a b] at this
    linarith [hfg x, hM x]⟩

/-- The *bounded part* of a set `Φ` of real-valued Bishop functions on `X`. -/
@[expose] def boundedPart (Φ : Set (BishopFun X BishopSet.real)) :
    Set (BishopFun X BishopSet.real) :=
  {f ∈ Φ | f.IsBoundedRealFun}

/-- Membership characterization for `BishopFun.boundedPart`. -/
@[simp] lemma mem_boundedPart_iff {Φ : Set (BishopFun X BishopSet.real)}
    {f : BishopFun X BishopSet.real} : f ∈ boundedPart Φ ↔ f ∈ Φ ∧ f.IsBoundedRealFun := Iff.rfl
end UniformAndBounded
end BishopFun
/-! ### Bishop Topologies and Bishop Spaces -/
/-- A *Bishop topology* on a Bishop set `X` is a collection of real-valued Bishop functions on `X`
containing all constants and closed under pointwise addition, post-composition with Bishop
continuous functions `ℝ → ℝ`, and uniform approximation. -/
structure BishopTopology (X : BishopSet.{u}) where
  /-- The underlying set of real-valued Bishop functions belonging to the topology. -/
  carrier : Set (BishopFun X BishopSet.real)
  /-- Closure under constant real-valued functions (`BS₁`). -/
  const_mem' : ∀ a : ℝ, BishopFun.const X a ∈ carrier
  /-- Closure under pointwise addition (`BS₂`). -/
  add_mem' : ∀ ⦃f g : BishopFun X BishopSet.real⦄, f ∈ carrier → g ∈ carrier → f + g ∈ carrier
  /-- Closure under post-composition with Bishop continuous functions `ℝ → ℝ` (`BS₃`). -/
  compReal_mem' : ∀ ⦃φ : ℝ → ℝ⦄ ⦃f : BishopFun X BishopSet.real⦄,
    BishopContinuous φ → f ∈ carrier → f.compReal φ ∈ carrier
  /-- Closure under uniform approximation (`BS₄`). -/
  uniformClosure_subset' : BishopFun.uniformClosure carrier ⊆ carrier

namespace BishopTopology
section BasicAPI
variable {X : BishopSet.{u}}
/-- `SetLike` instance for `BishopTopology X`. -/
instance instSetLike : SetLike (BishopTopology X) (BishopFun X BishopSet.real) where
  coe F := F.carrier; coe_injective F G h := by cases F; cases G; congr

/-- Inclusion partial order on `BishopTopology X`. -/
instance instPartialOrder : PartialOrder (BishopTopology X) := .ofSetLike (BishopTopology X)

/-- Extensionality for Bishop topologies on `X`. -/
@[ext] theorem ext {F G : BishopTopology X} (h : ∀ f, f ∈ F ↔ f ∈ G) : F = G := SetLike.ext h

/-- Membership in `BishopTopology.mk s ...` coincides with membership in `s`. -/
@[simp] lemma mem_mk {s : Set (BishopFun X BishopSet.real)} {hc ha hcomp hu}
    {f : BishopFun X BishopSet.real} : f ∈ mk s hc ha hcomp hu ↔ f ∈ s := Iff.rfl

/-- Construct a `BishopTopology X` from an inhabited set satisfying `(BS₂)`, `(BS₃)`, `(BS₄)`. -/
@[expose] def ofComp (carrier : Set (BishopFun X BishopSet.real)) (nonempty' : carrier.Nonempty)
    (add_mem' : ∀ ⦃f g : BishopFun X BishopSet.real⦄, f ∈ carrier → g ∈ carrier → f + g ∈ carrier)
    (compReal_mem' : ∀ ⦃φ : ℝ → ℝ⦄ ⦃f : BishopFun X BishopSet.real⦄,
      BishopContinuous φ → f ∈ carrier → f.compReal φ ∈ carrier)
    (uniformClosure_subset' : BishopFun.uniformClosure carrier ⊆ carrier) :
    BishopTopology X :=
  ⟨carrier, fun a ↦ let ⟨f₀, hf₀⟩ := nonempty'
    (BishopFun.ext fun _ ↦ rfl : f₀.compReal (fun _ ↦ a) = BishopFun.const X a) ▸
      compReal_mem' (bishopContinuous_const a) hf₀,
    add_mem', compReal_mem', uniformClosure_subset'⟩

/-- Every Bishop topology on `X` contains all constant real-valued Bishop functions. -/
theorem const_mem (F : BishopTopology X) (a : ℝ) : BishopFun.const X a ∈ F := F.const_mem' a

/-- Every Bishop topology on `X` contains the zero function. -/
theorem zero_mem (F : BishopTopology X) : (0 : BishopFun X BishopSet.real) ∈ F :=
  (BishopFun.ext fun _ ↦ rfl : BishopFun.const X 0 = 0) ▸ F.const_mem 0

/-- Every Bishop topology on `X` contains the constant `1` function. -/
theorem one_mem (F : BishopTopology X) : (1 : BishopFun X BishopSet.real) ∈ F :=
  (BishopFun.ext fun _ ↦ rfl : BishopFun.const X 1 = 1) ▸ F.const_mem 1

/-- A Bishop topology is closed under pointwise addition. -/
theorem add_mem (F : BishopTopology X) {f g : BishopFun X BishopSet.real}
    (hf : f ∈ F) (hg : g ∈ F) : f + g ∈ F := F.add_mem' hf hg

/-- A Bishop topology is closed under post-composition with Bishop continuous functions `ℝ → ℝ`. -/
theorem compReal_mem (F : BishopTopology X) {φ : ℝ → ℝ} {f : BishopFun X BishopSet.real}
    (hφ : BishopContinuous φ) (hf : f ∈ F) : f.compReal φ ∈ F := F.compReal_mem' hφ hf

/-- A Bishop topology is closed under post-composition with Euclidean continuous `ℝ → ℝ`. -/
theorem comp_continuous_mem (F : BishopTopology X) {φ : ℝ → ℝ} {f : BishopFun X BishopSet.real}
    (hφ : Continuous φ) (hf : f ∈ F) : f.compReal φ ∈ F :=
  F.compReal_mem ((bishopContinuous_iff_continuous φ).mpr hφ) hf

/-- A Bishop topology is closed under pointwise `ℝ`-scalar multiplication. -/
theorem smul_mem (F : BishopTopology X) (c : ℝ) {f : BishopFun X BishopSet.real}
    (hf : f ∈ F) : c • f ∈ F :=
  (BishopFun.ext fun _ ↦ rfl : f.compReal (fun t ↦ c * t) = c • f) ▸
    F.comp_continuous_mem (continuous_const.mul continuous_id) hf

/-- A Bishop topology is closed under pointwise negation. -/
theorem neg_mem (F : BishopTopology X) {f : BishopFun X BishopSet.real} (hf : f ∈ F) : -f ∈ F :=
  (BishopFun.ext fun _ ↦ rfl : f.compReal (fun t ↦ -t) = -f) ▸
    F.comp_continuous_mem continuous_neg hf

/-- A Bishop topology is closed under pointwise subtraction. -/
theorem sub_mem (F : BishopTopology X) {f g : BishopFun X BishopSet.real}
    (hf : f ∈ F) (hg : g ∈ F) : f - g ∈ F :=
  (BishopFun.ext fun x ↦ (BishopFun.sub_eq_add_neg_real (f x) (g x)).symm : f + (-g) = f - g) ▸
    F.add_mem hf (F.neg_mem hg)

/-- A Bishop topology is closed under pointwise absolute value. -/
theorem absFun_mem (F : BishopTopology X) {f : BishopFun X BishopSet.real} (hf : f ∈ F) :
    f.absFun ∈ F :=
  (BishopFun.ext fun _ ↦ rfl : f.compReal abs = f.absFun) ▸
    F.comp_continuous_mem continuous_abs hf

/-- A Bishop topology is closed under pointwise squaring. -/
theorem sq_mem (F : BishopTopology X) {f : BishopFun X BishopSet.real} (hf : f ∈ F) :
    f * f ∈ F :=
  (BishopFun.ext fun _ ↦ rfl : f.compReal (fun t ↦ t * t) = f * f) ▸
    F.comp_continuous_mem (continuous_id.mul continuous_id) hf

private lemma eq_mul_of_sq (a b : ℝ) :
    (1 / 2 : ℝ) * ((a + b) * (a + b) - a * a - b * b) = a * b := by ring

private lemma eq_max_of_abs (a b : ℝ) : (1 / 2 : ℝ) * (a + b + |a - b|) = max a b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; ring

private lemma eq_min_of_abs (a b : ℝ) : (1 / 2 : ℝ) * (a + b - |a - b|) = min a b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring

/-- A Bishop topology is closed under pointwise multiplication. -/
theorem mul_mem (F : BishopTopology X) {f g : BishopFun X BishopSet.real}
    (hf : f ∈ F) (hg : g ∈ F) : f * g ∈ F :=
  (BishopFun.ext fun x ↦ eq_mul_of_sq (f x) (g x) :
    (1 / 2 : ℝ) • ((f + g) * (f + g) - f * f - g * g) = f * g) ▸ F.smul_mem (1 / 2)
      (F.sub_mem (F.sub_mem (F.sq_mem (F.add_mem hf hg)) (F.sq_mem hf)) (F.sq_mem hg))

/-- A Bishop topology is closed under pointwise maxima. -/
theorem maxFun_mem (F : BishopTopology X) {f g : BishopFun X BishopSet.real}
    (hf : f ∈ F) (hg : g ∈ F) : f.maxFun g ∈ F :=
  (BishopFun.ext fun x ↦ eq_max_of_abs (f x) (g x) :
    (1 / 2 : ℝ) • (f + g + (f - g).absFun) = f.maxFun g) ▸
      F.smul_mem (1 / 2) (F.add_mem (F.add_mem hf hg) (F.absFun_mem (F.sub_mem hf hg)))

/-- A Bishop topology is closed under pointwise minima. -/
theorem minFun_mem (F : BishopTopology X) {f g : BishopFun X BishopSet.real}
    (hf : f ∈ F) (hg : g ∈ F) : f.minFun g ∈ F :=
  (BishopFun.ext fun x ↦ eq_min_of_abs (f x) (g x) :
    (1 / 2 : ℝ) • (f + g - (f - g).absFun) = f.minFun g) ▸
      F.smul_mem (1 / 2) (F.sub_mem (F.add_mem hf hg) (F.absFun_mem (F.sub_mem hf hg)))

/-- Any function in the uniform closure of `F` belongs to `F`. -/
theorem mem_of_uniformClosure (F : BishopTopology X) {f : BishopFun X BishopSet.real}
    (hf : f ∈ BishopFun.uniformClosure F) : f ∈ F := F.uniformClosure_subset' hf

/-- Any function uniformly approximable by elements of `F` belongs to `F`. -/
theorem mem_of_uniformClose (F : BishopTopology X) {f : BishopFun X BishopSet.real}
    (hf : ∀ ε > 0, ∃ g ∈ F, f.UniformClose g ε) : f ∈ F := F.uniformClosure_subset' hf

/-- A Bishop topology coincides with its own uniform closure. -/
@[simp] theorem uniformClosure_eq (F : BishopTopology X) :
    BishopFun.uniformClosure (F : Set (BishopFun X BishopSet.real)) = F :=
  Set.Subset.antisymm F.uniformClosure_subset'
    (BishopFun.subset_uniformClosure (F : Set (BishopFun X BishopSet.real)))

/-- Membership in a Bishop topology respects pointwise equivalence of Bishop functions. -/
theorem mem_of_equiv (F : BishopTopology X) {f g : BishopFun X BishopSet.real}
    (h : f ≈ g) (hf : f ∈ F) : g ∈ F := (BishopFun.real_equiv_iff_eq.mp h) ▸ hf

/-- Membership in a Bishop topology is an extensional predicate on `X.funSet BishopSet.real`. -/
theorem isExtensional_mem (F : BishopTopology X) :
    (X.funSet BishopSet.real).IsExtensional (· ∈ F) :=
  BishopSet.isExtensional_iff.mpr fun _ _ h hf ↦ F.mem_of_equiv h hf
end BasicAPI
section ConcreteTopologies
/-- The *trivial* (indiscrete) Bishop topology on `X`, consisting solely of constant functions. -/
@[expose] def trivial (X : BishopSet.{u}) : BishopTopology X where
  carrier := {f : BishopFun X BishopSet.real | ∃ a : ℝ, f = BishopFun.const X a}
  const_mem' a := ⟨a, rfl⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, BishopFun.ext fun _ ↦ rfl⟩
  compReal_mem' := by rintro φ _ _ ⟨a, rfl⟩; exact ⟨φ a, BishopFun.ext fun _ ↦ rfl⟩
  uniformClosure_subset' f hf := by
    by_cases hne : Nonempty X
    · obtain ⟨x₀⟩ := hne; refine ⟨f x₀, BishopFun.ext fun x ↦ ?_⟩; by_contra hneq
      let fx : ℝ := f x; let fx₀ : ℝ := f x₀
      have hlt : 0 < |fx - fx₀| := abs_pos.mpr (sub_ne_zero.mpr (fun h ↦ hneq h))
      obtain ⟨g, ⟨a, rfl⟩, hfg⟩ := hf (|fx - fx₀| / 3) (by positivity)
      have h1 : |fx - a| ≤ |fx - fx₀| / 3 := by simpa [abs_sub_comm] using (hfg x : |a - fx| ≤ _)
      have h2 : |a - fx₀| ≤ |fx - fx₀| / 3 := hfg x₀
      linarith [BishopFun.abs_sub_tri_real fx₀ a fx]
    · exact ⟨0, BishopFun.ext fun x ↦ (hne ⟨x⟩).elim⟩

/-- Membership characterization for `BishopTopology.trivial`. -/
lemma mem_trivial_iff {X : BishopSet.{u}} {f : BishopFun X BishopSet.real} :
    f ∈ trivial X ↔ ∃ a : ℝ, f = BishopFun.const X a := Iff.rfl

/-- Every Bishop topology on `X` contains `BishopTopology.trivial X`. -/
theorem trivial_le {X : BishopSet.{u}} (F : BishopTopology X) : trivial X ≤ F := by
  rintro f ⟨a, rfl⟩; exact F.const_mem a

/-- The *discrete* Bishop topology on `X`, containing all real-valued Bishop functions on `X`. -/
@[expose] def discrete (X : BishopSet.{u}) : BishopTopology X where
  carrier := Set.univ
  const_mem' _ := Set.mem_univ _; add_mem' _ _ _ _ := Set.mem_univ _
  compReal_mem' _ _ _ _ := Set.mem_univ _; uniformClosure_subset' _ _ := Set.mem_univ _

/-- Every real-valued Bishop function belongs to `BishopTopology.discrete X`. -/
@[simp] lemma mem_discrete {X : BishopSet.{u}} (f : BishopFun X BishopSet.real) :
    f ∈ discrete X := Set.mem_univ f

/-- Every Bishop topology on `X` is contained in `BishopTopology.discrete X`. -/
theorem le_discrete {X : BishopSet.{u}} (F : BishopTopology X) : F ≤ discrete X :=
  fun _ _ ↦ Set.mem_univ _

/-- The *bounded part* `F*` of a Bishop topology `F` on `X`, itself a Bishop topology. -/
@[expose] def bounded {X : BishopSet.{u}} (F : BishopTopology X) : BishopTopology X where
  carrier := BishopFun.boundedPart F
  const_mem' a := ⟨F.const_mem a, BishopFun.isBoundedRealFun_const X a⟩
  add_mem' _ _ hf hg := ⟨F.add_mem hf.1 hg.1, hf.2.add hg.2⟩
  compReal_mem' _ _ hφ hf := ⟨F.compReal_mem hφ hf.1, hf.2.compReal hφ⟩
  uniformClosure_subset' _ hf := ⟨F.mem_of_uniformClosure (BishopFun.uniformClosure_mono
      (fun _ h ↦ (BishopFun.mem_boundedPart_iff.mp h).1) hf),
    BishopFun.isBoundedRealFun_of_mem_uniformClosure
      (fun _ hg ↦ (BishopFun.mem_boundedPart_iff.mp hg).2) hf⟩

/-- Membership characterization for `BishopTopology.bounded`. -/
@[simp] lemma mem_bounded_iff {X : BishopSet.{u}} {F : BishopTopology X}
    {f : BishopFun X BishopSet.real} : f ∈ F.bounded ↔ f ∈ F ∧ f.IsBoundedRealFun := Iff.rfl

/-- The bounded topology `F.bounded` is contained in `F`. -/
theorem bounded_le {X : BishopSet.{u}} (F : BishopTopology X) : F.bounded ≤ F := fun _ hf ↦ hf.1

/-- The canonical Bishop topology `Bic(ℝ)` on `BishopSet.real`. -/
@[expose] def bicReal : BishopTopology BishopSet.real where
  carrier := {f : BishopFun BishopSet.real BishopSet.real | BishopContinuous f}
  const_mem' a := bishopContinuous_const a
  add_mem' _ _ hf hg := hf.add hg
  compReal_mem' _ _ hφ hf := hφ.comp hf
  uniformClosure_subset' f hf := (bishopContinuous_iff_continuous f).mpr <|
    Metric.continuous_iff.mpr fun x₀ ε hε ↦ by
      obtain ⟨g, hg, hfg⟩ := hf (ε / 3) (by positivity); let gfn : ℝ → ℝ := g
      obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuous_iff.mp
        ((bishopContinuous_iff_continuous gfn).mp hg) x₀ (ε / 3) (by positivity)
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      let ffn : ℝ → ℝ := f; change dist (ffn x) (ffn x₀) < ε; rw [Real.dist_eq]
      have h3 : |gfn x - gfn x₀| < ε / 3 := by simpa [Real.dist_eq] using hδ_bound x hx
      have htri := BishopFun.abs_sub_tri_real (ffn x₀) (gfn x) (ffn x)
      rw [abs_sub_comm (ffn x) (gfn x)] at htri
      linarith [hfg x, hfg x₀, htri, BishopFun.abs_sub_tri_real (ffn x₀) (gfn x₀) (gfn x)]

/-- Membership in `BishopTopology.bicReal` coincides with `BishopContinuous`. -/
@[simp] lemma mem_bicReal_iff {f : BishopFun BishopSet.real BishopSet.real} :
    f ∈ bicReal ↔ BishopContinuous f := Iff.rfl

/-- Membership in `BishopTopology.bicReal` coincides with Euclidean continuity on `ℝ`. -/
theorem mem_bicReal_iff_continuous {f : BishopFun BishopSet.real BishopSet.real} :
    f ∈ bicReal ↔ Continuous (X := ℝ) (Y := ℝ) f := bishopContinuous_iff_continuous f

/-- The identity function on `BishopSet.real` belongs to `BishopTopology.bicReal`. -/
theorem id_mem_bicReal : BishopFun.id BishopSet.real ∈ bicReal := bishopContinuous_id
end ConcreteTopologies
section CompleteLattice
variable {X : BishopSet.{u}}
/-- Bottom element of `BishopTopology X`, equal to `BishopTopology.trivial X`. -/
instance instBot : Bot (BishopTopology X) := ⟨trivial X⟩

/-- Top element of `BishopTopology X`, equal to `BishopTopology.discrete X`. -/
instance instTop : Top (BishopTopology X) := ⟨discrete X⟩

/-- Membership characterization for `⊥ : BishopTopology X`. -/
@[simp] lemma mem_bot {f : BishopFun X BishopSet.real} :
    f ∈ (⊥ : BishopTopology X) ↔ ∃ a : ℝ, f = BishopFun.const X a := Iff.rfl

/-- Every real-valued Bishop function belongs to `⊤ : BishopTopology X`. -/
@[simp] lemma mem_top (f : BishopFun X BishopSet.real) : f ∈ (⊤ : BishopTopology X) :=
  Set.mem_univ f

/-- Binary meet (intersection) of two Bishop topologies on `X`. -/
instance instMin : Min (BishopTopology X) where
  min F G := ⟨(F : Set (BishopFun X BishopSet.real)) ∩ G, fun a ↦ ⟨F.const_mem a, G.const_mem a⟩,
    fun _ _ hf hg ↦ ⟨F.add_mem hf.1 hg.1, G.add_mem hf.2 hg.2⟩,
    fun _ _ hφ hf ↦ ⟨F.compReal_mem hφ hf.1, G.compReal_mem hφ hf.2⟩,
    fun _ hf ↦ ⟨F.mem_of_uniformClosure (BishopFun.uniformClosure_mono Set.inter_subset_left hf),
      G.mem_of_uniformClosure (BishopFun.uniformClosure_mono Set.inter_subset_right hf)⟩⟩

/-- Membership characterization for binary infima of Bishop topologies. -/
@[simp] lemma mem_inf {F G : BishopTopology X} {f : BishopFun X BishopSet.real} :
    f ∈ F ⊓ G ↔ f ∈ F ∧ f ∈ G := Iff.rfl

/-- Arbitrary infimum (intersection) of a set of Bishop topologies on `X`. -/
instance instInfSet : InfSet (BishopTopology X) where
  sInf S := ⟨⋂ F ∈ S, (F : Set (BishopFun X BishopSet.real)),
    fun a ↦ Set.mem_iInter₂.mpr fun F _ ↦ F.const_mem a,
    fun _ _ hf hg ↦ Set.mem_iInter₂.mpr fun F hF ↦
      F.add_mem (Set.mem_iInter₂.mp hf F hF) (Set.mem_iInter₂.mp hg F hF),
    fun _ _ hφ hf ↦ Set.mem_iInter₂.mpr fun F hF ↦ F.compReal_mem hφ (Set.mem_iInter₂.mp hf F hF),
    fun _ hf ↦ Set.mem_iInter₂.mpr fun F hF ↦
      F.mem_of_uniformClosure (BishopFun.uniformClosure_mono (Set.biInter_subset_of_mem hF) hf)⟩

/-- Membership characterization for `sInf` of Bishop topologies. -/
@[simp] lemma mem_sInf {S : Set (BishopTopology X)} {f : BishopFun X BishopSet.real} :
    f ∈ sInf S ↔ ∀ F ∈ S, f ∈ F := Set.mem_iInter₂

/-- Bishop topologies on `X` form a complete lattice under inclusion. -/
instance instCompleteLattice : CompleteLattice (BishopTopology X) :=
  { completeLatticeOfInf (BishopTopology X) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    bot := ⊥, bot_le := trivial_le, top := ⊤, le_top := le_discrete, inf := (· ⊓ ·),
    inf_le_left := fun _ _ _ hf ↦ hf.1, inf_le_right := fun _ _ _ hf ↦ hf.2,
    le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩ }
end CompleteLattice
section StrictChain
private def realFun (φ : ℝ → ℝ) : BishopFun BishopSet.real BishopSet.real :=
  ⟨φ, fun _ _ h ↦ congrArg φ (BishopSet.real_equiv_iff.mp h)⟩

/-- On `BishopSet.real`, the trivial topology is strictly contained in `bicReal.bounded`. -/
theorem trivial_lt_bicReal_bounded : trivial BishopSet.real < bicReal.bounded := by
  refine lt_iff_le_and_exists_mem_notMem.mpr ⟨trivial_le _, ?_⟩
  let σfn : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  refine ⟨realFun σfn, ⟨mem_bicReal_iff_continuous.mpr
      (continuous_const.max (continuous_const.min continuous_id)),
      ⟨1, fun x ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩⟩, ?_⟩
  rintro ⟨a, ha⟩
  have h0 : σfn 0 = a := DFunLike.congr_fun ha (0 : ℝ)
  have h1 : σfn 1 = a := DFunLike.congr_fun ha (1 : ℝ); norm_num [σfn] at h0 h1; linarith

/-- On `BishopSet.real`, `bicReal.bounded` is strictly contained in `bicReal`. -/
theorem bicReal_bounded_lt_bicReal : bicReal.bounded < bicReal := by
  refine lt_iff_le_and_exists_mem_notMem.mpr ⟨bounded_le _, BishopFun.id BishopSet.real,
    id_mem_bicReal, fun ⟨_, ⟨M, hM⟩⟩ ↦ ?_⟩
  let val : ℝ := (BishopFun.id BishopSet.real) (max M 0 + 1 : ℝ)
  have hval := hM (max M 0 + 1 : ℝ); change |val| ≤ M at hval
  have hid : val = max M 0 + 1 := rfl
  rw [hid, abs_of_nonneg (by positivity [le_max_right M 0])] at hval; linarith [le_max_left M 0]

/-- On `BishopSet.real`, `bicReal` is strictly contained in the discrete topology. -/
theorem bicReal_lt_discrete : bicReal < discrete BishopSet.real := by
  classical
  refine lt_iff_le_and_exists_mem_notMem.mpr ⟨le_discrete _, ?_⟩
  let χfn : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else 0
  refine ⟨realFun χfn, mem_discrete _, fun hχ ↦ ?_⟩
  have hc : Continuous χfn := mem_bicReal_iff_continuous.mp hχ
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hc 0 (1 / 2) (by norm_num)
  let x : ℝ := -min 1 (δ / 2)
  have hx_neg : x < 0 := neg_neg_of_pos (lt_min zero_lt_one (half_pos hδ))
  have hdist : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg (le_min zero_le_one (half_pos hδ).le)]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hbad := hball x hdist; rw [Real.dist_eq] at hbad
  simp [χfn, hx_neg.not_ge] at hbad; norm_num at hbad

/-- Strict four-step chain of Bishop topologies on `BishopSet.real`. -/
theorem strict_chain_real :
    trivial BishopSet.real < bicReal.bounded ∧
      bicReal.bounded < bicReal ∧ bicReal < discrete BishopSet.real :=
  ⟨trivial_lt_bicReal_bounded, bicReal_bounded_lt_bicReal, bicReal_lt_discrete⟩
end StrictChain
end BishopTopology
/-- A *Bishop space* pairs a Bishop set `set` with a Bishop topology `topology` on `set`. -/
structure BishopSpace where
  /-- The underlying Bishop set of the Bishop space. -/
  set : BishopSet.{u}
  /-- The Bishop topology on `set`. -/
  topology : BishopTopology set
namespace BishopSpace
/-- The Bishop set of functions in `F.topology`, as a subset of `BishopFun F.set BishopSet.real`. -/
@[expose] def topologySet (F : BishopSpace.{u}) : BishopSet.{u} :=
  ⟨{f : BishopFun F.set BishopSet.real // f ∈ F.topology}, ⟨fun f g ↦ f.val ≈ g.val,
    ⟨fun f ↦ Setoid.refl f.val, fun h ↦ Setoid.symm h, fun h₁ h₂ ↦ Setoid.trans h₁ h₂⟩⟩⟩

/-- Equivalence in `F.topologySet` coincides with equality of the underlying Bishop functions. -/
@[simp] lemma topologySet_equiv_iff {F : BishopSpace.{u}} {f g : F.topologySet} :
    f ≈ g ↔ f.val = g.val := BishopFun.real_equiv_iff_eq

/-- The canonical Bishop space of real numbers `ℝ` equipped with `BishopTopology.bicReal`. -/
@[expose] def real : BishopSpace.{0} := ⟨BishopSet.real, BishopTopology.bicReal⟩

/-- Underlying Bishop set of `BishopSpace.real`. -/
@[simp] lemma real_set : BishopSpace.real.set = BishopSet.real := rfl

/-- Underlying Bishop topology of `BishopSpace.real`. -/
@[simp] lemma real_topology : BishopSpace.real.topology = BishopTopology.bicReal := rfl

/-- The bounded Bishop space `(F.set, F.topology.bounded)` associated to `F`. -/
@[expose] def bounded (F : BishopSpace.{u}) : BishopSpace.{u} := ⟨F.set, F.topology.bounded⟩

/-- Underlying Bishop set of `F.bounded`. -/
@[simp] lemma bounded_set (F : BishopSpace.{u}) : F.bounded.set = F.set := rfl

/-- Underlying Bishop topology of `F.bounded`. -/
@[simp] lemma bounded_topology (F : BishopSpace.{u}) :
    F.bounded.topology = F.topology.bounded := rfl

/-- The trivial Bishop space on `X`. -/
@[expose] def trivial (X : BishopSet.{u}) : BishopSpace.{u} := ⟨X, BishopTopology.trivial X⟩

/-- Underlying Bishop set of `BishopSpace.trivial X`. -/
@[simp] lemma trivial_set (X : BishopSet.{u}) : (BishopSpace.trivial X).set = X := rfl

/-- Underlying Bishop topology of `BishopSpace.trivial X`. -/
@[simp] lemma trivial_topology (X : BishopSet.{u}) :
    (BishopSpace.trivial X).topology = BishopTopology.trivial X := rfl

/-- The discrete Bishop space on `X`. -/
@[expose] def discrete (X : BishopSet.{u}) : BishopSpace.{u} := ⟨X, BishopTopology.discrete X⟩

/-- Underlying Bishop set of `BishopSpace.discrete X`. -/
@[simp] lemma discrete_set (X : BishopSet.{u}) : (BishopSpace.discrete X).set = X := rfl

/-- Underlying Bishop topology of `BishopSpace.discrete X`. -/
@[simp] lemma discrete_topology (X : BishopSet.{u}) :
    (BishopSpace.discrete X).topology = BishopTopology.discrete X := rfl
end BishopSpace
/-! ### Inductive Bishop Closure and Galois Insertion -/
/-- Inductive predicate defining membership in the Bishop topology generated by a subbase
`F₀ : Set (BishopFun X BishopSet.real)`. -/
inductive BishopClosurePred {X : BishopSet.{u}}
    (F₀ : Set (BishopFun X BishopSet.real)) : BishopFun X BishopSet.real → Prop where
  | mem_subbase ⦃f⦄ : f ∈ F₀ → BishopClosurePred F₀ f
  | const (a : ℝ) : BishopClosurePred F₀ (BishopFun.const X a)
  | add ⦃f g⦄ : BishopClosurePred F₀ f → BishopClosurePred F₀ g → BishopClosurePred F₀ (f + g)
  | compReal ⦃φ : ℝ → ℝ⦄ ⦃f⦄ :
      BishopContinuous φ → BishopClosurePred F₀ f → BishopClosurePred F₀ (f.compReal φ)
  | uniformLimit ⦃f⦄ (g : ℕ → BishopFun X BishopSet.real) : (∀ n, BishopClosurePred F₀ (g n)) →
      (∀ n, f.UniformClose (g n) ((1 / 2 : ℝ) ^ (n + 1))) → BishopClosurePred F₀ f
namespace BishopTopology
section Closure
variable {X : BishopSet.{u}}
/-- The *inductive Bishop closure* `⋁ F₀` generated by `F₀ : Set (BishopFun X BishopSet.real)`. -/
@[expose] def bishopClosure (F₀ : Set (BishopFun X BishopSet.real)) : BishopTopology X where
  carrier := {f | BishopClosurePred F₀ f}
  const_mem' a := BishopClosurePred.const a
  add_mem' _ _ hf hg := BishopClosurePred.add hf hg
  compReal_mem' _ _ hφ hf := BishopClosurePred.compReal hφ hf
  uniformClosure_subset' _ hf := by
    choose g hg hfg using fun n : ℕ ↦ hf ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
    exact BishopClosurePred.uniformLimit g hg hfg

/-- Membership characterization for `BishopTopology.bishopClosure`. -/
lemma mem_bishopClosure_iff {F₀ : Set (BishopFun X BishopSet.real)}
    {f : BishopFun X BishopSet.real} : f ∈ bishopClosure F₀ ↔ BishopClosurePred F₀ f := Iff.rfl

/-- Every function in the subbase `F₀` belongs to `bishopClosure F₀`. -/
theorem subset_bishopClosure (F₀ : Set (BishopFun X BishopSet.real)) : F₀ ⊆ bishopClosure F₀ :=
  fun _ hf ↦ BishopClosurePred.mem_subbase hf

/-- If `f ∈ F₀`, then `f ∈ bishopClosure F₀`. -/
theorem mem_bishopClosure_of_mem {F₀ : Set (BishopFun X BishopSet.real)}
    {f : BishopFun X BishopSet.real} (hf : f ∈ F₀) : f ∈ bishopClosure F₀ :=
  BishopClosurePred.mem_subbase hf

/-- Induction principle for the inductive Bishop closure `bishopClosure F₀`. -/
theorem bishopClosure_induction {F₀ : Set (BishopFun X BishopSet.real)}
    {P : BishopFun X BishopSet.real → Prop}
    (h_subbase : ∀ ⦃f⦄, f ∈ F₀ → P f) (h_const : ∀ a : ℝ, P (BishopFun.const X a))
    (h_add : ∀ ⦃f g⦄, f ∈ bishopClosure F₀ → g ∈ bishopClosure F₀ → P f → P g → P (f + g))
    (h_comp : ∀ ⦃φ : ℝ → ℝ⦄ ⦃f⦄,
      BishopContinuous φ → f ∈ bishopClosure F₀ → P f → P (f.compReal φ))
    (h_limit : ∀ ⦃f⦄ (g : ℕ → BishopFun X BishopSet.real), (∀ n, g n ∈ bishopClosure F₀) →
      (∀ n, P (g n)) → (∀ n, f.UniformClose (g n) ((1 / 2 : ℝ) ^ (n + 1))) → P f)
    {f : BishopFun X BishopSet.real} (hf : f ∈ bishopClosure F₀) : P f := by
  change BishopClosurePred F₀ f at hf; induction hf with
  | mem_subbase h => exact h_subbase h | const a => exact h_const a
  | add hf₁ hf₂ ih₁ ih₂ => exact h_add hf₁ hf₂ ih₁ ih₂
  | compReal hφ hf₁ ih => exact h_comp hφ hf₁ ih
  | uniformLimit g hg hfg ih => exact h_limit g hg ih hfg

/-- `bishopClosure F₀` is the least Bishop topology on `X` containing `F₀`. -/
theorem bishopClosure_le_iff {F₀ : Set (BishopFun X BishopSet.real)} {G : BishopTopology X} :
    bishopClosure F₀ ≤ G ↔ F₀ ⊆ G := by
  refine ⟨fun h _ hf ↦ h (mem_bishopClosure_of_mem hf), fun hF₀ f hf ↦ ?_⟩
  refine bishopClosure_induction hF₀ G.const_mem (fun _ _ _ _ ↦ G.add_mem)
    (fun _ _ hφ _ ↦ G.compReal_mem hφ)
    (fun _ g _ hgG hfg ↦ G.mem_of_uniformClose fun ε hε ↦ ?_) hf
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by norm_num)
  exact ⟨g n, hgG n, (hfg n).mono (le_trans hpow hn.le)⟩

/-- Monotonicity of `bishopClosure` with respect to subbase inclusion. -/
theorem bishopClosure_mono {F₀ F₁ : Set (BishopFun X BishopSet.real)} (h : F₀ ⊆ F₁) :
    bishopClosure F₀ ≤ bishopClosure F₁ :=
  bishopClosure_le_iff.mpr (h.trans (subset_bishopClosure F₁))

/-- Applying `bishopClosure` to an existing Bishop topology returns the same topology. -/
@[simp] theorem bishopClosure_self (F : BishopTopology X) :
    bishopClosure (F : Set (BishopFun X BishopSet.real)) = F :=
  le_antisymm (bishopClosure_le_iff.mpr Set.Subset.rfl)
    (SetLike.coe_subset_coe.mp (subset_bishopClosure (F : Set (BishopFun X BishopSet.real))))

/-- `bishopClosure` is idempotent. -/
theorem bishopClosure_idem (F₀ : Set (BishopFun X BishopSet.real)) :
    bishopClosure (bishopClosure F₀ : Set (BishopFun X BishopSet.real)) = bishopClosure F₀ :=
  bishopClosure_self _

/-- `BishopTopology.bishopClosure` and `SetLike.coe` form a Galois insertion. -/
@[expose] def bishopClosureGI (X : BishopSet.{u}) :
    GaloisInsertion (bishopClosure (X := X)) SetLike.coe where
  choice F₀ hF₀ := ⟨F₀, fun a ↦ hF₀ (.const a),
    fun _ _ hf hg ↦ hF₀ (.add (.mem_subbase hf) (.mem_subbase hg)),
    fun _ _ hφ hf ↦ hF₀ (.compReal hφ (.mem_subbase hf)), fun _ hf ↦ by
      choose g hg hfg using fun n : ℕ ↦ hf ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
      exact hF₀ (.uniformLimit g (fun n ↦ .mem_subbase (hg n)) hfg)⟩
  gc _ _ := bishopClosure_le_iff
  le_l_u G :=
    SetLike.coe_subset_coe.mp (subset_bishopClosure (G : Set (BishopFun X BishopSet.real)))
  choice_eq F₀ hF₀ := by ext f; exact ⟨fun hf ↦ mem_bishopClosure_of_mem hf, fun hf ↦ hF₀ hf⟩

/-- The inductive closure `bishopClosure F₀` equals the intersection of topologies over `F₀`. -/
theorem bishopClosure_eq_sInf (F₀ : Set (BishopFun X BishopSet.real)) :
    bishopClosure F₀ = sInf {G : BishopTopology X | F₀ ⊆ G} :=
  le_antisymm (le_sInf fun _ hG ↦ bishopClosure_le_iff.mpr hG) (sInf_le (subset_bishopClosure F₀))

/-- Binary supremum of two Bishop topologies is the closure of their union. -/
theorem sup_eq_bishopClosure (F G : BishopTopology X) :
    F ⊔ G = bishopClosure ((F : Set (BishopFun X BishopSet.real)) ∪ G) :=
  le_antisymm
    (sup_le (fun _ hf ↦ mem_bishopClosure_of_mem (.inl hf))
      (fun _ hg ↦ mem_bishopClosure_of_mem (.inr hg)))
    (bishopClosure_le_iff.mpr (Set.union_subset (SetLike.coe_subset_coe.mpr le_sup_left)
      (SetLike.coe_subset_coe.mpr le_sup_right)))

/-- Arbitrary supremum of Bishop topologies is the closure of their union. -/
theorem sSup_eq_bishopClosure (S : Set (BishopTopology X)) :
    sSup S = bishopClosure (⋃ F ∈ S, (F : Set (BishopFun X BishopSet.real))) :=
  le_antisymm (sSup_le fun _ hF _ hf ↦ mem_bishopClosure_of_mem (Set.mem_biUnion hF hf))
    (bishopClosure_le_iff.mpr
      (Set.iUnion₂_subset fun _ hF ↦ SetLike.coe_subset_coe.mpr (le_sSup hF)))
end Closure
end BishopTopology
/-! ### Bishop Morphisms, Pullbacks, Open Morphisms, and Isomorphisms -/

/-- A *Bishop morphism* from `F` to `G` is a Bishop function `h : BishopFun F.set G.set` whose
pullback `g ↦ g.comp h` maps `G.topology` into `F.topology`. -/
structure BishopHom (F : BishopSpace.{u}) (G : BishopSpace.{v}) where
  /-- The underlying Bishop function from `F.set` to `G.set`. -/
  toFun : BishopFun F.set G.set
  /-- Pullback preservation: pre-composition with `toFun` sends `G.topology` into `F.topology`. -/
  pullback_mem' :
    ∀ ⦃g : BishopFun G.set BishopSet.real⦄, g ∈ G.topology → g.comp toFun ∈ F.topology

namespace BishopHom
section Basic
variable {F : BishopSpace.{u}} {G : BishopSpace.{v}} {H : BishopSpace.{w}}
/-- `FunLike` coercion from `BishopHom F G` to operations `F.set → G.set`. -/
instance instFunLike : FunLike (BishopHom F G) F.set G.set where
  coe h := h.toFun
  coe_injective h₁ h₂ h := by cases h₁; cases h₂; congr; exact BishopFun.coe_injective h

/-- Underlying `toFun` agrees pointwise with coercion. -/
@[simp] lemma toFun_apply (h : BishopHom F G) (x : F.set) : h.toFun x = h x := rfl

/-- Evaluation of `BishopHom.mk f hf`. -/
@[simp] lemma mk_apply (f : BishopFun F.set G.set) (hf) (x : F.set) : mk f hf x = f x := rfl

/-- Extensionality for Bishop morphisms: two morphisms agreeing at every point are equal. -/
@[ext] theorem ext {h₁ h₂ : BishopHom F G} (h : ∀ x : F.set, h₁ x = h₂ x) : h₁ = h₂ :=
  DFunLike.ext h₁ h₂ h

/-- A Bishop morphism preserves Bishop equality on the underlying Bishop sets. -/
lemma map_rel (h : BishopHom F G) {x y : F.set} (hxy : x ≈ y) : h x ≈ h y := h.toFun.map_rel hxy

/-- Pullback of any `g ∈ G.topology` along `h : BishopHom F G` lies in `F.topology`. -/
lemma pullback_mem (h : BishopHom F G) {g : BishopFun G.set BishopSet.real}
    (hg : g ∈ G.topology) : g.comp h.toFun ∈ F.topology := h.pullback_mem' hg

/-- Pointwise Bishop equivalence on `BishopHom F G`. -/
instance instSetoid : Setoid (BishopHom F G) where
  r h₁ h₂ := h₁.toFun ≈ h₂.toFun
  iseqv := ⟨fun h ↦ Setoid.refl h.toFun, fun h ↦ Setoid.symm h, fun h₁ h₂ ↦ Setoid.trans h₁ h₂⟩

/-- Equivalence of Bishop morphisms holds pointwise on `F.set`. -/
lemma equiv_iff {h₁ h₂ : BishopHom F G} : h₁ ≈ h₂ ↔ ∀ x : F.set, h₁ x ≈ h₂ x := Iff.rfl

/-- The Bishop set `Mor(F, G)` of all Bishop morphisms from `F` to `G`. -/
@[expose] def spaceSet (F : BishopSpace.{u}) (G : BishopSpace.{v}) : BishopSet.{max u v} :=
  ⟨BishopHom F G, inferInstance⟩

/-- `FunLike` coercion on `BishopHom.spaceSet F G`. -/
instance instFunLikeSpaceSet : FunLike (spaceSet F G) F.set G.set :=
  inferInstanceAs (FunLike (BishopHom F G) F.set G.set)

/-- Equivalence in `BishopHom.spaceSet F G` holds pointwise on `F.set`. -/
lemma spaceSet_equiv_iff {h₁ h₂ : spaceSet F G} : h₁ ≈ h₂ ↔ ∀ x : F.set, h₁ x ≈ h₂ x :=
  Iff.rfl

/-- The identity Bishop morphism on a Bishop space `F`. -/
@[expose] def id (F : BishopSpace.{u}) : BishopHom F F := ⟨BishopFun.id F.set, fun _ hg ↦ hg⟩

/-- Underlying Bishop function of `BishopHom.id F`. -/
@[simp] lemma id_toFun (F : BishopSpace.{u}) : (BishopHom.id F).toFun = BishopFun.id F.set := rfl

/-- Evaluation of `BishopHom.id F`. -/
@[simp] lemma id_apply (F : BishopSpace.{u}) (x : F.set) : BishopHom.id F x = x := rfl

/-- Composition of Bishop morphisms `k : BishopHom G H` and `h : BishopHom F G`. -/
@[expose] def comp (k : BishopHom G H) (h : BishopHom F G) : BishopHom F H :=
  ⟨k.toFun.comp h.toFun, fun _ hg ↦ h.pullback_mem (k.pullback_mem hg)⟩

/-- Underlying Bishop function of `k.comp h`. -/
@[simp] lemma comp_toFun (k : BishopHom G H) (h : BishopHom F G) :
    (k.comp h).toFun = k.toFun.comp h.toFun := rfl

/-- Evaluation of `k.comp h`. -/
@[simp] lemma comp_apply (k : BishopHom G H) (h : BishopHom F G) (x : F.set) :
    (k.comp h) x = k (h x) := rfl

/-- Left identity law for `BishopHom.comp`. -/
@[simp] lemma id_comp (h : BishopHom F G) : (BishopHom.id G).comp h = h := rfl

/-- Right identity law for `BishopHom.comp`. -/
@[simp] lemma comp_id (h : BishopHom F G) : h.comp (BishopHom.id F) = h := rfl

/-- Associativity of `BishopHom.comp`. -/
@[simp] lemma comp_assoc {K : BishopSpace.{u}} {F : BishopSpace.{v}} {G : BishopSpace.{w}}
    {H : BishopSpace.{t}} (l : BishopHom G H) (k : BishopHom F G) (h : BishopHom K F) :
    (l.comp k).comp h = l.comp (k.comp h) := rfl

/-- The induced pullback Bishop function `h* : BishopFun G.topologySet F.topologySet`. -/
@[expose] def pullbackMap (h : BishopHom F G) : BishopFun G.topologySet F.topologySet where
  toFun g := ⟨g.val.comp h.toFun, h.pullback_mem g.property⟩
  map_rel' _ _ hg := BishopSpace.topologySet_equiv_iff.mpr
    (congrArg (·.comp h.toFun) (BishopSpace.topologySet_equiv_iff.mp hg))

/-- Evaluation of `BishopHom.pullbackMap`. -/
@[simp] lemma pullbackMap_apply (h : BishopHom F G) (g : G.topologySet) :
    (h.pullbackMap g).val = g.val.comp h.toFun := rfl
end Basic
section LiftingAndOpenness
/-- Explicit Bishop isomorphism between `F.topologySet` and `BishopHom.spaceSet F BishopSpace.real`
identifying the topology `F` with morphisms `F → ℝ`. -/
@[expose] def realEquivTopology (F : BishopSpace.{u}) :
    BishopEquiv F.topologySet (spaceSet F BishopSpace.real) where
  toFun := ⟨fun f ↦ ⟨f.val, fun g hg ↦ (rfl : g.comp f.val = f.val.compReal g) ▸
      F.topology.compReal_mem (BishopTopology.mem_bicReal_iff.mp hg) f.property⟩,
    fun _ _ hf x ↦ BishopSet.real_equiv_iff.mpr
      (DFunLike.congr_fun (BishopSpace.topologySet_equiv_iff.mp hf) x)⟩
  invFun := ⟨fun h ↦
      ⟨h.toFun, BishopFun.id_comp h.toFun ▸ h.pullback_mem BishopTopology.id_mem_bicReal⟩,
    fun _ _ hh ↦ BishopSpace.topologySet_equiv_iff.mpr
      (BishopFun.ext fun x ↦ BishopSet.real_equiv_iff.mp (hh x))⟩
  left_inv _ := BishopSpace.topologySet_equiv_iff.mpr rfl
  right_inv _ _ := BishopSet.real_equiv_iff.mpr rfl

/-- Underlying function of the forward map of `BishopHom.realEquivTopology`. -/
@[simp] lemma realEquivTopology_toFun_toFun (F : BishopSpace.{u}) (f : F.topologySet) :
    ((realEquivTopology F).toFun f).toFun = f.val := rfl

/-- Evaluation of the inverse map of `BishopHom.realEquivTopology`. -/
@[simp] lemma realEquivTopology_invFun_apply (F : BishopSpace.{u})
    (h : spaceSet F BishopSpace.real) : ((realEquivTopology F).invFun h).val = h.toFun := rfl
end LiftingAndOpenness
end BishopHom

/-- For every Bishop space `F`, `F.topologySet` is Bishop equivalent to `BishopHom.spaceSet F ℝ`. -/
theorem bishopHom_real_equiv_topology (F : BishopSpace.{u}) :
    BishopSet.Equiv F.topologySet (BishopHom.spaceSet F BishopSpace.real) :=
  ⟨BishopHom.realEquivTopology F⟩

/-- The $\bigvee$-lifting theorem for Bishop morphisms: `h : BishopFun F.set Y` pulls back
`BishopTopology.bishopClosure G₀` into `F.topology` iff it pulls back every `g₀ ∈ G₀`. -/
theorem bishopHom_vee_lifting (F : BishopSpace.{u}) {Y : BishopSet.{v}}
    (G₀ : Set (BishopFun Y BishopSet.real)) (h : BishopFun F.set Y) :
    (∀ g ∈ BishopTopology.bishopClosure G₀, g.comp h ∈ F.topology) ↔
      (∀ g₀ ∈ G₀, g₀.comp h ∈ F.topology) := by
  refine ⟨fun hg g₀ hg₀ ↦ hg g₀ (BishopTopology.mem_bishopClosure_of_mem hg₀), fun hg₀ g hg ↦ ?_⟩
  refine BishopTopology.bishopClosure_induction hg₀ (fun a ↦ by simpa using F.topology.const_mem a)
    (fun _ _ _ _ ih₁ ih₂ ↦ by simpa using F.topology.add_mem ih₁ ih₂)
    (fun _ _ hφ _ ih ↦ by simpa using F.topology.compReal_mem hφ ih)
    (fun _ gₙ _ hgₙF hggₙ ↦ F.topology.mem_of_uniformClose fun ε hε ↦ ?_) hg
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by norm_num)
  exact ⟨(gₙ n).comp h, hgₙF n, ((hggₙ n).comp h).mono (le_trans hpow hn.le)⟩

namespace BishopHom
section LiftingAndOpenness
/-- Construct a Bishop morphism into `⟨Y, BishopTopology.bishopClosure G₀⟩` via subbase check. -/
@[expose] def ofVeeLifting (F : BishopSpace.{u}) {Y : BishopSet.{v}}
    (G₀ : Set (BishopFun Y BishopSet.real)) (h : BishopFun F.set Y)
    (hh : ∀ g₀ ∈ G₀, g₀.comp h ∈ F.topology) :
    BishopHom F ⟨Y, BishopTopology.bishopClosure G₀⟩ :=
  ⟨h, fun _ hg ↦ (bishopHom_vee_lifting F G₀ h).mpr hh _ hg⟩

/-- A Bishop morphism `h : BishopHom F G` is *open* if every function `f ∈ F.topology` factors as
`g.comp h.toFun` for some `g ∈ G.topology`. -/
@[expose] def IsOpen {F : BishopSpace.{u}} {G : BishopSpace.{v}} (h : BishopHom F G) : Prop :=
  ∀ f ∈ F.topology, ∃ g ∈ G.topology, f = g.comp h.toFun

/-- Definitional unfolding of `BishopHom.IsOpen`. -/
lemma isOpen_def {F : BishopSpace.{u}} {G : BishopSpace.{v}} (h : BishopHom F G) :
    h.IsOpen = ∀ f ∈ F.topology, ∃ g ∈ G.topology, f = g.comp h.toFun := rfl

/-- Characterization of `BishopHom.IsOpen`. -/
lemma isOpen_iff {F : BishopSpace.{u}} {G : BishopSpace.{v}} (h : BishopHom F G) :
    h.IsOpen ↔ ∀ f ∈ F.topology, ∃ g ∈ G.topology, f = g.comp h.toFun := Iff.rfl

/-- A Bishop morphism `h : BishopHom F G` is open iff `h.pullbackMap` is surjective. -/
theorem isOpen_iff_isSurjective_pullbackMap {F : BishopSpace.{u}} {G : BishopSpace.{v}}
    (h : BishopHom F G) : h.IsOpen ↔ h.pullbackMap.IsSurjective :=
  ⟨fun hopen f ↦ let ⟨g, hg, hfg⟩ := hopen f.val f.property
    ⟨⟨g, hg⟩, BishopSpace.topologySet_equiv_iff.mpr hfg.symm⟩,
   fun hsurj f hf ↦ let ⟨g, hg⟩ := hsurj ⟨f, hf⟩
    ⟨g.val, g.property, (BishopSpace.topologySet_equiv_iff.mp hg).symm⟩⟩

/-- The identity Bishop morphism is open. -/
theorem isOpen_id (F : BishopSpace.{u}) : (BishopHom.id F).IsOpen := fun f hf ↦ ⟨f, hf, rfl⟩

/-- The composition of two open Bishop morphisms is open. -/
theorem IsOpen.comp {F : BishopSpace.{u}} {G : BishopSpace.{v}} {H : BishopSpace.{w}}
    {k : BishopHom G H} {h : BishopHom F G} (hk : k.IsOpen) (hh : h.IsOpen) :
    (k.comp h).IsOpen := fun _ hf ↦ by
  obtain ⟨g, hg, rfl⟩ := hh _ hf; obtain ⟨l, hl, rfl⟩ := hk g hg; exact ⟨l, hl, rfl⟩
end LiftingAndOpenness
end BishopHom
/-! ### Bishop Isomorphisms and Openness Characterization -/
/-- A *Bishop isomorphism* between Bishop spaces `F` and `G` consists of mutually inverse Bishop
morphisms `toHom : BishopHom F G` and `invHom : BishopHom G F`. -/
structure BishopIso (F : BishopSpace.{u}) (G : BishopSpace.{v}) where
  /-- The forward Bishop morphism from `F` to `G`. -/
  toHom : BishopHom F G
  /-- The inverse Bishop morphism from `G` to `F`. -/
  invHom : BishopHom G F
  /-- Left-inverse law up to Bishop equivalence on `F.set`. -/
  left_inv : ∀ x : F.set, invHom (toHom x) ≈ x
  /-- Right-inverse law up to Bishop equivalence on `G.set`. -/
  right_inv : ∀ y : G.set, toHom (invHom y) ≈ y
namespace BishopIso
variable {F : BishopSpace.{u}} {G : BishopSpace.{v}} {H : BishopSpace.{w}}
/-- Forget the topological data of a `BishopIso` to obtain a `BishopEquiv`. -/
@[expose] def toBishopEquiv (e : BishopIso F G) : BishopEquiv F.set G.set :=
  ⟨e.toHom.toFun, e.invHom.toFun, e.left_inv, e.right_inv⟩

/-- Identity Bishop isomorphism on a Bishop space `F`. -/
@[expose] def refl (F : BishopSpace.{u}) : BishopIso F F :=
  ⟨BishopHom.id F, BishopHom.id F, Setoid.refl, Setoid.refl⟩

/-- Forward morphism of `BishopIso.refl F`. -/
@[simp] lemma refl_toHom (F : BishopSpace.{u}) : (BishopIso.refl F).toHom = BishopHom.id F := rfl

/-- Inverse morphism of `BishopIso.refl F`. -/
@[simp] lemma refl_invHom (F : BishopSpace.{u}) : (BishopIso.refl F).invHom = BishopHom.id F := rfl

/-- Symmetry (inversion) of a Bishop isomorphism. -/
@[expose] def symm (e : BishopIso F G) : BishopIso G F :=
  ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

/-- Forward morphism of `e.symm`. -/
@[simp] lemma symm_toHom (e : BishopIso F G) : e.symm.toHom = e.invHom := rfl

/-- Inverse morphism of `e.symm`. -/
@[simp] lemma symm_invHom (e : BishopIso F G) : e.symm.invHom = e.toHom := rfl

/-- Double symmetry of a Bishop isomorphism is the identity. -/
@[simp] lemma symm_symm (e : BishopIso F G) : e.symm.symm = e := rfl

/-- Transitivity (composition) of Bishop isomorphisms. -/
@[expose] def trans (e₁ : BishopIso F G) (e₂ : BishopIso G H) : BishopIso F H :=
  ⟨e₂.toHom.comp e₁.toHom, e₁.invHom.comp e₂.invHom,
    fun x ↦ Setoid.trans (e₁.invHom.map_rel (e₂.left_inv (e₁.toHom x))) (e₁.left_inv x),
    fun z ↦ Setoid.trans (e₂.toHom.map_rel (e₁.right_inv (e₂.invHom z))) (e₂.right_inv z)⟩

/-- Forward morphism of `e₁.trans e₂`. -/
@[simp] lemma trans_toHom (e₁ : BishopIso F G) (e₂ : BishopIso G H) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := rfl

/-- Inverse morphism of `e₁.trans e₂`. -/
@[simp] lemma trans_invHom (e₁ : BishopIso F G) (e₂ : BishopIso G H) :
    (e₁.trans e₂).invHom = e₁.invHom.comp e₂.invHom := rfl
end BishopIso
namespace BishopSpace
/-- Two Bishop spaces `F` and `G` are *isomorphic* (`F.Iso G`) if `Nonempty (BishopIso F G)`. -/
@[expose] def Iso (F : BishopSpace.{u}) (G : BishopSpace.{v}) : Prop := Nonempty (BishopIso F G)

/-- Definitional unfolding of `BishopSpace.Iso`. -/
lemma iso_def (F : BishopSpace.{u}) (G : BishopSpace.{v}) :
    F.Iso G = Nonempty (BishopIso F G) := rfl

/-- Characterization of `BishopSpace.Iso`. -/
lemma iso_iff (F : BishopSpace.{u}) (G : BishopSpace.{v}) :
    F.Iso G ↔ Nonempty (BishopIso F G) := Iff.rfl

/-- Every Bishop space is isomorphic to itself. -/
theorem iso_refl (F : BishopSpace.{u}) : F.Iso F := ⟨BishopIso.refl F⟩

/-- Symmetry of `BishopSpace.Iso`. -/
theorem iso_symm {F : BishopSpace.{u}} {G : BishopSpace.{v}} (h : F.Iso G) : G.Iso F :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `BishopSpace.Iso`. -/
theorem iso_trans {F : BishopSpace.{u}} {G : BishopSpace.{v}} {H : BishopSpace.{w}}
    (h₁ : F.Iso G) (h₂ : G.Iso H) : F.Iso H :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩
end BishopSpace
namespace BishopHom
/-- A Bishop morphism `h : BishopHom F G` whose underlying Bishop function is an invertible
`e : BishopEquiv F.set G.set` extends to a Bishop isomorphism `BishopIso F G` iff `h` is open. -/
theorem isOpen_iff_exists_iso_of_bishopEquiv {F : BishopSpace.{u}} {G : BishopSpace.{v}}
    (h : BishopHom F G) (e : BishopEquiv F.set G.set) (he : e.toFun = h.toFun) :
    h.IsOpen ↔ ∃ iso : BishopIso F G, iso.toHom = h := by
  refine ⟨fun hopen ↦ ?_, fun ⟨iso, hiso⟩ f hf ↦ ?_⟩
  · refine ⟨⟨h, ⟨e.invFun, fun f hf ↦ ?_⟩, fun x ↦ ?_, fun y ↦ ?_⟩, rfl⟩
    · obtain ⟨g, hg, hfg⟩ := hopen f hf
      have hfe : f.comp e.invFun = g := BishopFun.ext fun y ↦ by
        have c := DFunLike.congr_fun hfg (e.invFun y); rw [BishopFun.comp_apply] at c
        rw [BishopFun.comp_apply, c, ← he]
        exact BishopSet.real_equiv_iff.mp (g.map_rel (e.right_inv y))
      exact hfe ▸ hg
    · change e.invFun (h.toFun x) ≈ x; rw [← he]; exact e.left_inv x
    · change h.toFun (e.invFun y) ≈ y; rw [← he]; exact e.right_inv y
  · subst hiso
    refine ⟨f.comp iso.invHom.toFun, iso.invHom.pullback_mem hf, BishopFun.ext fun x ↦ ?_⟩
    simpa using (BishopSet.real_equiv_iff.mp (f.map_rel (iso.left_inv x))).symm

/-- Non-open bijective morphism witness: the identity map from `BishopSpace.discrete BishopSet.real`
to `BishopSpace.trivial BishopSet.real` is a Bishop morphism whose underlying map is a
`BishopEquiv`, yet it is not open. -/
theorem id_discrete_to_trivial_real_not_isOpen :
    ∃ h : BishopHom (BishopSpace.discrete BishopSet.real) (BishopSpace.trivial BishopSet.real),
      h.toFun = BishopFun.id BishopSet.real ∧ ¬ h.IsOpen := by
  let h : BishopHom (BishopSpace.discrete BishopSet.real) (BishopSpace.trivial BishopSet.real) :=
    ⟨BishopFun.id BishopSet.real, fun _ _ ↦ Set.mem_univ _⟩
  refine ⟨h, rfl, fun hopen ↦ ?_⟩
  obtain ⟨g, hg, hid⟩ := hopen (BishopFun.id BishopSet.real) (Set.mem_univ _)
  obtain ⟨a, ha⟩ := BishopTopology.mem_trivial_iff.mp hg
  have eval (r : ℝ) : r = a := by
    have c := DFunLike.congr_fun hid r; change r = g (h r) at c; rw [ha] at c; exact c
  linarith [eval 0, eval 1]

/-- Concrete non-discrete Bishop space witness on `BishopSet.intModTwo`: the closure generated by
`BishopFun.intModTwoParity` separates `0` and `1` while respecting congruence modulo `2`. -/
theorem intModTwo_parity_mem_bishopClosure :
    BishopFun.intModTwoParity ∈ BishopTopology.bishopClosure
        ({BishopFun.intModTwoParity} : Set (BishopFun BishopSet.intModTwo BishopSet.real)) ∧
      BishopFun.intModTwoParity (0 : ℤ) ≠ BishopFun.intModTwoParity (1 : ℤ) :=
  ⟨BishopTopology.mem_bishopClosure_of_mem (Set.mem_singleton _),
    BishopFun.intModTwoParity_not_const⟩
end BishopHom

end PaperLib.Topology
