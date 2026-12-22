module

public import PaperLib.Analysis.Normed.Rosenthal
public import PaperLib.Analysis.LocallyConvex.LocalCompleteness
public import PaperLib.Topology.Compactness.Angelic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.Analysis.LocallyConvex.WeakAngelic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Weak and Strong `p`-Summability, `(q, p)`-Convergent Maps, `p`-Angelicity, and Compactness

Sequence-space summability (`lp.IsSeqInLpOrC0`, `WeakSpace.IsWeaklyPSummable`,
`WeakDual.IsWeakStarPSummable`, `LocallyConvex.IsStronglyPSummable`), `(q, p)`-convergent linear
maps (`LinearMap.IsQPConvergent`), weak sequential `p`-compactness / `p`-angelicity, the Schur
property (`LocallyConvex.HasSchurProperty`), weak-to-norm finite-rank rigidity, `ℓ_p` / `c₀`
compactness criteria, and nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)`, `ℓ²(ℕ, ℝ)`, and
`ℓ¹(ℕ, ℝ)`.

## Main declarations

- `lp.IsSeqInLpOrC0`, `lp.IsSeqInLpOrC0.mono`, `lp.IsSeqInLpOrC0.coord_of_basis`,
  `Finset.exists_sum_norm_ge`
- `WeakSpace.IsWeaklyPSummable`, `WeakSpace.IsWeaklyPConvergent`, `WeakSpace.IsWeaklyPCauchySeq`,
  `WeakDual.IsWeakStarPSummable`, `LocallyConvex.IsStronglyPSummable`, `LinearMap.IsQPConvergent`
- `WeakSpace.IsWeaklySeqPCompact`, `WeakSpace.IsRelWeaklySeqPCompact`,
  `WeakSpace.IsWeaklySeqPPrecompact`, `WeakSpace.IsWeaklySeqPComplete`,
  `WeakSpace.IsWeaklySeqPAngelic`, `WeakSpace.IsWeaklyPAngelic`
- `LocallyConvex.HasSchurProperty`, `LocallyConvex.hasSchurProperty_iff_isRelSeqCompact`,
  `LocallyConvex.IsSeqPrecompact`, `ContinuousLinearMap.finiteDimensional_range_of_le_weakSpace`,
  `lp.isCompact_closure_iff_tendsto_tail`,
  `ZeroAtInftyContinuousMap.isCompact_closure_iff_tendsto_coord`
- `LocallyConvex.weakSequence_witness_euclidean_fin_two`,
  `LocallyConvex.weakSequence_witness_lp_two`, `LocallyConvex.weakSequence_witness_lp_one`

## References

* Saak Gabriyelyan, *Limited type subsets of locally convex spaces*, arXiv:2403.02016 (2024)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Bornology Filter Function LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal ZeroAtInfty

/-! ### 1. Scalar `ℓ_p / c₀` Sequence Membership, Finite-Dimensional Range, and Rudin 6.3 -/

namespace lp
section IsSeqInLpOrC0
variable {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p q : ℝ≥0∞} {a b : ℕ → 𝕜}

/-- Membership of `a : ℕ → 𝕜` in `ℓ_p` (`p < ∞`) or `c₀` (`p = ∞`, meaning `a n → 0`). -/
def IsSeqInLpOrC0 (p : ℝ≥0∞) (a : ℕ → 𝕜) : Prop :=
  if p = ∞ then Tendsto a atTop (𝓝 0) else Memℓp a p

/-- Definitional unfolding of `lp.IsSeqInLpOrC0`. -/
theorem isSeqInLpOrC0_def (p : ℝ≥0∞) (a : ℕ → 𝕜) :
    IsSeqInLpOrC0 p a = if p = ∞ then Tendsto a atTop (𝓝 0) else Memℓp a p := rfl

/-- Propositional unfolding of `lp.IsSeqInLpOrC0`. -/
theorem isSeqInLpOrC0_iff {p : ℝ≥0∞} {a : ℕ → 𝕜} :
    IsSeqInLpOrC0 p a ↔ if p = ∞ then Tendsto a atTop (𝓝 0) else Memℓp a p := Iff.rfl

@[simp] theorem isSeqInLpOrC0_top_iff : IsSeqInLpOrC0 ∞ a ↔ Tendsto a atTop (𝓝 0) := by
  simp [IsSeqInLpOrC0]

/-- Constructor for `lp.IsSeqInLpOrC0` at `p = ∞`. -/
theorem IsSeqInLpOrC0.of_top (ha : Tendsto a atTop (𝓝 0)) : IsSeqInLpOrC0 ∞ a :=
  isSeqInLpOrC0_top_iff.2 ha

/-- Characterization of `lp.IsSeqInLpOrC0` for `p ≠ ∞`. -/
@[simp] theorem isSeqInLpOrC0_of_ne_top (hp : p ≠ ∞) : IsSeqInLpOrC0 p a ↔ Memℓp a p := by
  simp [IsSeqInLpOrC0, hp]

/-- Constructor for `lp.IsSeqInLpOrC0` when `p ≠ ∞`. -/
theorem IsSeqInLpOrC0.of_ne_top (hp : p ≠ ∞) (ha : Memℓp a p) : IsSeqInLpOrC0 p a :=
  (isSeqInLpOrC0_of_ne_top hp).2 ha

/-- The zero sequence lies in `lp.IsSeqInLpOrC0 p`. -/
theorem IsSeqInLpOrC0.zero (p : ℝ≥0∞) : IsSeqInLpOrC0 p (0 : ℕ → 𝕜) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact .of_top tendsto_const_nhds
  · exact .of_ne_top hp zero_memℓp

/-- Closure of `lp.IsSeqInLpOrC0 p` under addition. -/
theorem IsSeqInLpOrC0.add (ha : IsSeqInLpOrC0 p a) (hb : IsSeqInLpOrC0 p b) :
    IsSeqInLpOrC0 p (a + b) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact .of_top ((add_zero (0 : 𝕜)) ▸ (isSeqInLpOrC0_top_iff.1 ha).add
      (isSeqInLpOrC0_top_iff.1 hb))
  · exact .of_ne_top hp (((isSeqInLpOrC0_of_ne_top hp).1 ha).add
      ((isSeqInLpOrC0_of_ne_top hp).1 hb))

/-- Closure of `lp.IsSeqInLpOrC0 p` under negation. -/
theorem IsSeqInLpOrC0.neg (ha : IsSeqInLpOrC0 p a) : IsSeqInLpOrC0 p (-a) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact .of_top ((neg_zero : -(0 : 𝕜) = 0) ▸ (isSeqInLpOrC0_top_iff.1 ha).neg)
  · exact .of_ne_top hp ((isSeqInLpOrC0_of_ne_top hp).1 ha).neg

/-- Closure of `lp.IsSeqInLpOrC0 p` under subtraction. -/
theorem IsSeqInLpOrC0.sub (ha : IsSeqInLpOrC0 p a) (hb : IsSeqInLpOrC0 p b) :
    IsSeqInLpOrC0 p (a - b) := sub_eq_add_neg a b ▸ ha.add hb.neg

/-- Closure of `lp.IsSeqInLpOrC0 p` under bounded scalar multiplication. -/
theorem IsSeqInLpOrC0.smul {R : Type*} [NormedRing R] [Module R 𝕜] [IsBoundedSMul R 𝕜]
    (c : R) (ha : IsSeqInLpOrC0 p a) : IsSeqInLpOrC0 p (c • a) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact .of_top ((smul_zero c : c • (0 : 𝕜) = 0) ▸
      (tendsto_const_nhds.smul (isSeqInLpOrC0_top_iff.1 ha)))
  · exact .of_ne_top hp (((isSeqInLpOrC0_of_ne_top hp).1 ha).const_smul c)

/-- Pointwise norm comparison for `lp.IsSeqInLpOrC0`. -/
theorem IsSeqInLpOrC0.norm_le {F : Type*} [NormedAddCommGroup F] {g : ℕ → F}
    (hg : IsSeqInLpOrC0 p g) (hfg : ∀ n, ‖a n‖ ≤ ‖g n‖) : IsSeqInLpOrC0 p a := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact .of_top (squeeze_zero_norm hfg (by simpa using (isSeqInLpOrC0_top_iff.1 hg).norm))
  · exact .of_ne_top hp (((isSeqInLpOrC0_of_ne_top hp).1 hg).mono' hfg)

/-- A sequence lies in `lp.IsSeqInLpOrC0 p` if and only if its norms do. -/
theorem isSeqInLpOrC0_norm_iff : IsSeqInLpOrC0 p (fun n ↦ ‖a n‖) ↔ IsSeqInLpOrC0 p a :=
  ⟨fun h ↦ h.norm_le fun n ↦ by simp, fun h ↦ h.norm_le fun n ↦ by simp⟩

/-- Monotonicity of `lp.IsSeqInLpOrC0` for `0 ≤ p ≤ q ≤ ∞`. -/
theorem IsSeqInLpOrC0.mono (ha : IsSeqInLpOrC0 p a) (hpq : p ≤ q) : IsSeqInLpOrC0 q a := by
  rcases eq_or_ne q ∞ with rfl | hq
  · rcases p.trichotomy with rfl | rfl | hp
    · rw [isSeqInLpOrC0_of_ne_top ENNReal.zero_ne_top] at ha
      obtain ⟨N, hN⟩ := ha.finite_dsupport.bddAbove
      exact isSeqInLpOrC0_top_iff.2 (tendsto_const_nhds.congr' (eventually_atTop.2
        ⟨N + 1, fun n hn ↦ by by_contra hne; exact absurd (hN (Ne.symm hne)) (by omega)⟩))
    · exact ha
    · have hp_top : p ≠ ∞ := (ENNReal.toReal_pos_iff.1 hp).2.ne
      have hnorm0 := ((((isSeqInLpOrC0_of_ne_top hp_top).1 ha).summable
        hp).tendsto_atTop_zero).rpow_const (Or.inr (inv_pos.2 hp).le)
      rw [Real.zero_rpow (inv_ne_zero hp.ne')] at hnorm0
      refine isSeqInLpOrC0_top_iff.2 (tendsto_zero_iff_norm_tendsto_zero.2
        (hnorm0.congr fun n ↦ ?_))
      rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  · exact .of_ne_top hq
      (((isSeqInLpOrC0_of_ne_top (ne_top_of_le_ne_top hq hpq)).1 ha).of_exponent_ge hpq)

/-- Every sequence in `lp.IsSeqInLpOrC0 p` satisfies `Memℓp a p`. -/
theorem IsSeqInLpOrC0.memℓp (ha : IsSeqInLpOrC0 p a) : Memℓp a p := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact memℓp_infty (isSeqInLpOrC0_top_iff.1 ha).norm.bddAbove_range
  · exact (isSeqInLpOrC0_of_ne_top hp).1 ha

/-- Every sequence in `lp.IsSeqInLpOrC0 p` has norm-bounded range. -/
theorem IsSeqInLpOrC0.bddAbove (ha : IsSeqInLpOrC0 p a) : BddAbove (Set.range fun n ↦ ‖a n‖) :=
  (ha.mono le_top).memℓp.bddAbove

/-- Preservation of `lp.IsSeqInLpOrC0 p` under injective reindexings. -/
theorem IsSeqInLpOrC0.comp_injective (ha : IsSeqInLpOrC0 p a) {φ : ℕ → ℕ} (hφ : Injective φ) :
    IsSeqInLpOrC0 p (a ∘ φ) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact .of_top ((isSeqInLpOrC0_top_iff.1 ha).comp hφ.nat_tendsto_atTop)
  · rcases eq_or_ne p 0 with rfl | hp0
    · exact .of_ne_top hp (memℓp_zero
        (((isSeqInLpOrC0_of_ne_top hp).1 ha).finite_dsupport.preimage hφ.injOn))
    · exact .of_ne_top hp (memℓp_gen ((((isSeqInLpOrC0_of_ne_top hp).1 ha).summable
        (ENNReal.toReal_pos hp0 hp)).comp_injective hφ))

/-- Preservation of `lp.IsSeqInLpOrC0 p` under strictly increasing subsequences. -/
theorem IsSeqInLpOrC0.comp_strictMono (ha : IsSeqInLpOrC0 p a) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsSeqInLpOrC0 p (a ∘ φ) := ha.comp_injective hφ.injective
end IsSeqInLpOrC0

section FiniteDimRange
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Finite-dimensional range lemma (basis form)**: any sequence `x : ℕ → E` in
`lp.IsSeqInLpOrC0 p` lying in a subspace `V` with finite basis `b` has `lp.IsSeqInLpOrC0 p`
coordinate sequences along `b`. -/
theorem IsSeqInLpOrC0.coord_of_basis {ι : Type*} [Finite ι] {V : Submodule 𝕜 E}
    (b : Module.Basis ι 𝕜 V) {p : ℝ≥0∞} {x : ℕ → E} (hx : IsSeqInLpOrC0 p x)
    (hxV : ∀ n, x n ∈ V) (i : ι) : IsSeqInLpOrC0 p (fun n ↦ b.coord i ⟨x n, hxV n⟩) := by
  have : FiniteDimensional 𝕜 V := b.finiteDimensional_of_finite
  let f : V →L[𝕜] 𝕜 := (b.coord i).toContinuousLinearMap
  refine ((isSeqInLpOrC0_norm_iff.2 hx).smul ‖f‖).norm_le fun n ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact f.le_opNorm ⟨x n, hxV n⟩

/-- Any sequence `x : ℕ → E` in `lp.IsSeqInLpOrC0 p` taking values in a finite-dimensional
subspace `V` is a finite linear combination of a basis of `V` with `lp.IsSeqInLpOrC0 p` scalar
coefficient sequences. -/
theorem IsSeqInLpOrC0.exists_basis_sum_of_mem_submodule {V : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 V] {p : ℝ≥0∞} {x : ℕ → E} (hx : IsSeqInLpOrC0 p x)
    (hxV : ∀ n, x n ∈ V) :
    ∃ (b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V)
      (c : Fin (Module.finrank 𝕜 V) → ℕ → 𝕜),
      (∀ i, IsSeqInLpOrC0 p (c i)) ∧ ∀ n, x n = ∑ i, c i n • (b i : E) := by
  let b := Module.finBasis 𝕜 V
  refine ⟨b, fun i n ↦ b.coord i ⟨x n, hxV n⟩, fun i ↦ hx.coord_of_basis b hxV i, fun n ↦ ?_⟩
  simpa only [Submodule.coe_sum, SetLike.val_smul, Module.Basis.coord_apply] using
    (congrArg Subtype.val (b.sum_repr ⟨x n, hxV n⟩)).symm
end FiniteDimRange
end lp

section RudinLemma63
private lemma sum_abs_part_le_norm {ι 𝕜 : Type*} [RCLike 𝕜] (s : Finset ι) (f : ι → 𝕜)
    (g : 𝕜 →+ ℝ) (hg : ∀ z, |g z| ≤ ‖z‖) :
    ∑ i ∈ s, |g (f i)| ≤ ‖∑ i ∈ s.filter (fun i ↦ 0 ≤ g (f i)), f i‖ +
      ‖∑ i ∈ s.filter (fun i ↦ g (f i) < 0), f i‖ := by
  classical
  let sp := s.filter fun i ↦ 0 ≤ g (f i); let sn := s.filter fun i ↦ g (f i) < 0
  have h1 : ∑ i ∈ sp, |g (f i)| ≤ ‖∑ i ∈ sp, f i‖ := by
    rw [Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Finset.mem_filter.1 hi).2, ← map_sum]
    exact (le_abs_self _).trans (hg _)
  have h2 : ∑ i ∈ sn, |g (f i)| ≤ ‖∑ i ∈ sn, f i‖ := by
    rw [Finset.sum_congr rfl fun i hi ↦ abs_of_neg (Finset.mem_filter.1 hi).2,
      Finset.sum_neg_distrib, ← map_sum]
    exact (neg_le_abs _).trans (hg _)
  have hsplit : ∑ i ∈ s, |g (f i)| = ∑ i ∈ sp, |g (f i)| + ∑ i ∈ sn, |g (f i)| := by
    simpa [sp, sn, not_le] using (Finset.sum_filter_add_sum_filter_not s
      (fun i ↦ 0 ≤ g (f i)) (fun i ↦ |g (f i)|)).symm
  linarith

/-- **Rudin's Lemma 6.3**: for any `s : Finset ι` and `f : ι → 𝕜` with `[RCLike 𝕜]`, there exists
a subset `t ⊆ s` such that `∑ i ∈ s, ‖f i‖ ≤ 4 * ‖∑ i ∈ t, f i‖`. -/
theorem Finset.exists_sum_norm_ge {ι 𝕜 : Type*} [RCLike 𝕜] (s : Finset ι) (f : ι → 𝕜) :
    ∃ t ⊆ s, ∑ i ∈ s, ‖f i‖ ≤ 4 * ‖∑ i ∈ t, f i‖ := by
  classical
  let s₁ := s.filter fun i ↦ 0 ≤ RCLike.re (f i); let s₂ := s.filter fun i ↦ RCLike.re (f i) < 0
  let s₃ := s.filter fun i ↦ 0 ≤ RCLike.im (f i); let s₄ := s.filter fun i ↦ RCLike.im (f i) < 0
  have hre := sum_abs_part_le_norm s f RCLike.re RCLike.abs_re_le_norm
  have him := sum_abs_part_le_norm s f RCLike.im RCLike.abs_im_le_norm
  have hnorm_le (z : 𝕜) : ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| := le_of_sq_le_sq
    (by have hz := RCLike.norm_sq_eq_def (z := z)
        nlinarith [abs_nonneg (RCLike.re z), abs_nonneg (RCLike.im z),
          sq_abs (RCLike.re z), sq_abs (RCLike.im z)]) (by positivity)
  have htot : ∑ i ∈ s, ‖f i‖ ≤
      ‖∑ i ∈ s₁, f i‖ + ‖∑ i ∈ s₂, f i‖ + ‖∑ i ∈ s₃, f i‖ + ‖∑ i ∈ s₄, f i‖ := by
    have hsum : ∑ i ∈ s, ‖f i‖ ≤ ∑ i ∈ s, |RCLike.re (f i)| + ∑ i ∈ s, |RCLike.im (f i)| := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ hnorm_le (f i)
    linarith
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image ({s₁, s₂, s₃, s₄} : Finset (Finset ι))
    (fun t ↦ ‖∑ i ∈ t, f i‖) (Finset.insert_nonempty _ _)
  have hts : t ⊆ s := by
    rcases (by simpa using ht : t = s₁ ∨ t = s₂ ∨ t = s₃ ∨ t = s₄) with
      rfl | rfl | rfl | rfl <;> exact Finset.filter_subset _ _
  have h1 := hmax s₁ (by simp); have h2 := hmax s₂ (by simp)
  have h3 := hmax s₃ (by simp); have h4 := hmax s₄ (by simp)
  exact ⟨t, hts, by linarith⟩
end RudinLemma63

/-! ### 2. Weakly, Weak-`*`, and Strongly `p`-Summable, `p`-Convergent, and `p`-Cauchy Sequences -/

section WeakAndStrongSeq
section WeakDefs
variable (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A sequence `x : ℕ → E` is *weakly `p`-summable* if `(φ (x n))` lies in `lp.IsSeqInLpOrC0 p`
for every `φ : StrongDual 𝕜 E`. -/
def WeakSpace.IsWeaklyPSummable (p : ℝ≥0∞) (x : ℕ → E) : Prop :=
  ∀ φ : StrongDual 𝕜 E, lp.IsSeqInLpOrC0 p (fun n ↦ φ (x n))

/-- A sequence `x : ℕ → E` is *weakly `p`-convergent* to `a` if `fun n ↦ x n - a` is weakly
`p`-summable. -/
def WeakSpace.IsWeaklyPConvergent (p : ℝ≥0∞) (x : ℕ → E) (a : E) : Prop :=
  WeakSpace.IsWeaklyPSummable 𝕜 p (fun n ↦ x n - a)

/-- A sequence `x : ℕ → E` is *weakly `p`-Cauchy* if `fun n ↦ x (k n) - x (j n)` is weakly
`p`-summable for all strictly increasing `k, j : ℕ → ℕ`. -/
def WeakSpace.IsWeaklyPCauchySeq (p : ℝ≥0∞) (x : ℕ → E) : Prop :=
  ∀ k j : ℕ → ℕ, StrictMono k → StrictMono j →
    WeakSpace.IsWeaklyPSummable 𝕜 p (fun n ↦ x (k n) - x (j n))

/-- A sequence `χ : ℕ → StrongDual 𝕜 E` is *weak-`*` `p`-summable* if `(χ n x)` lies in
`lp.IsSeqInLpOrC0 p` for every `x : E`. -/
def WeakDual.IsWeakStarPSummable (p : ℝ≥0∞) (χ : ℕ → StrongDual 𝕜 E) : Prop :=
  ∀ x : E, lp.IsSeqInLpOrC0 p (fun n ↦ χ n x)

/-- A sequence `x : ℕ → E` is *strongly `p`-summable* if `(s (x n))` lies in `lp.IsSeqInLpOrC0 p`
for every continuous `𝕜`-seminorm `s` on `E`. -/
def LocallyConvex.IsStronglyPSummable (p : ℝ≥0∞) (x : ℕ → E) : Prop :=
  ∀ s : Seminorm 𝕜 E, Continuous s → lp.IsSeqInLpOrC0 p (fun n ↦ s (x n))
end WeakDefs

namespace WeakSpace

/-- The zero sequence is weakly `p`-summable. -/
theorem isWeaklyPSummable_zero (𝕜 : Type*) [NormedField 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (p : ℝ≥0∞) : IsWeaklyPSummable 𝕜 p (0 : ℕ → E) := fun φ ↦
  (funext fun _ ↦ map_zero φ : (fun n ↦ φ ((0 : ℕ → E) n)) = 0) ▸
    lp.IsSeqInLpOrC0.zero (𝕜 := 𝕜) p

section BasicAPI
variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {p q : ℝ≥0∞} {x y : ℕ → E} {a : E}

/-- Definitional unfolding of `WeakSpace.IsWeaklyPSummable`. -/
theorem isWeaklyPSummable_def :
    IsWeaklyPSummable 𝕜 p x ↔ ∀ φ : StrongDual 𝕜 E, lp.IsSeqInLpOrC0 p (fun n ↦ φ (x n)) := Iff.rfl

theorem isWeaklyPSummable_iff :
    IsWeaklyPSummable 𝕜 p x ↔ ∀ φ : StrongDual 𝕜 E, lp.IsSeqInLpOrC0 p (fun n ↦ φ (x n)) := Iff.rfl

/-- At `p = ∞`, weak `p`-summability coincides with weak convergence to `0`. -/
theorem isWeaklyPSummable_top_iff :
    IsWeaklyPSummable 𝕜 ∞ x ↔ Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) := by
  rw [← map_zero (toWeakSpace 𝕜 E), TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  exact forall_congr' fun φ ↦ by simp [map_zero]

/-- Monotonicity of weak `p`-summability in `p ≤ q`. -/
theorem IsWeaklyPSummable.mono (hx : IsWeaklyPSummable 𝕜 p x) (hpq : p ≤ q) :
    IsWeaklyPSummable 𝕜 q x := fun φ ↦ (hx φ).mono hpq

/-- Continuous linear maps preserve weak `p`-summability. -/
theorem IsWeaklyPSummable.comp_clm (hx : IsWeaklyPSummable 𝕜 p x) (T : E →L[𝕜] F) :
    IsWeaklyPSummable 𝕜 p (T ∘ x) := fun φ ↦ hx (φ.comp T)

/-- Subsequences of weakly `p`-summable sequences are weakly `p`-summable. -/
theorem IsWeaklyPSummable.comp_strictMono (hx : IsWeaklyPSummable 𝕜 p x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsWeaklyPSummable 𝕜 p (x ∘ φ) := fun ψ ↦ (hx ψ).comp_strictMono hφ

/-- Sums of weakly `p`-summable sequences are weakly `p`-summable. -/
theorem IsWeaklyPSummable.add (hx : IsWeaklyPSummable 𝕜 p x) (hy : IsWeaklyPSummable 𝕜 p y) :
    IsWeaklyPSummable 𝕜 p (x + y) := fun φ ↦
  (funext fun n ↦ map_add φ (x n) (y n) :
      (fun n ↦ φ ((x + y) n)) = (fun n ↦ φ (x n)) + fun n ↦ φ (y n)) ▸ (hx φ).add (hy φ)

/-- Negations of weakly `p`-summable sequences are weakly `p`-summable. -/
theorem IsWeaklyPSummable.neg (hx : IsWeaklyPSummable 𝕜 p x) : IsWeaklyPSummable 𝕜 p (-x) :=
  fun φ ↦ (funext fun n ↦ map_neg φ (x n) :
    (fun n ↦ φ ((-x) n)) = -fun n ↦ φ (x n)) ▸ (hx φ).neg

/-- Differences of weakly `p`-summable sequences are weakly `p`-summable. -/
theorem IsWeaklyPSummable.sub (hx : IsWeaklyPSummable 𝕜 p x) (hy : IsWeaklyPSummable 𝕜 p y) :
    IsWeaklyPSummable 𝕜 p (x - y) := sub_eq_add_neg x y ▸ hx.add hy.neg

/-- Scalar multiples of weakly `p`-summable sequences are weakly `p`-summable. -/
theorem IsWeaklyPSummable.smul (c : 𝕜) (hx : IsWeaklyPSummable 𝕜 p x) :
    IsWeaklyPSummable 𝕜 p (c • x) := fun φ ↦
  (funext fun n ↦ map_smul φ c (x n) :
      (fun n ↦ φ ((c • x) n)) = c • fun n ↦ φ (x n)) ▸ (hx φ).smul c

/-- Definitional unfolding of `WeakSpace.IsWeaklyPConvergent`. -/
theorem isWeaklyPConvergent_def :
    IsWeaklyPConvergent 𝕜 p x a ↔ IsWeaklyPSummable 𝕜 p (fun n ↦ x n - a) := Iff.rfl

theorem isWeaklyPConvergent_iff :
    IsWeaklyPConvergent 𝕜 p x a ↔ IsWeaklyPSummable 𝕜 p (fun n ↦ x n - a) := Iff.rfl

/-- At `p = ∞`, weak `p`-convergence coincides with weak convergence. -/
theorem isWeaklyPConvergent_top_iff :
    IsWeaklyPConvergent 𝕜 ∞ x a ↔
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a)) := by
  rw [isWeaklyPConvergent_iff, isWeaklyPSummable_top_iff]; simp_rw [map_sub]
  exact tendsto_sub_nhds_zero_iff

/-- Monotonicity of weak `p`-convergence in `p ≤ q`. -/
theorem IsWeaklyPConvergent.mono (hx : IsWeaklyPConvergent 𝕜 p x a) (hpq : p ≤ q) :
    IsWeaklyPConvergent 𝕜 q x a := IsWeaklyPSummable.mono hx hpq

/-- Continuous linear maps preserve weak `p`-convergence. -/
theorem IsWeaklyPConvergent.comp_clm (hx : IsWeaklyPConvergent 𝕜 p x a) (T : E →L[𝕜] F) :
    IsWeaklyPConvergent 𝕜 p (T ∘ x) (T a) := by
  simpa only [IsWeaklyPConvergent, Function.comp_def, ← map_sub] using
    IsWeaklyPSummable.comp_clm hx T

/-- Subsequences of weakly `p`-convergent sequences remain weakly `p`-convergent. -/
theorem IsWeaklyPConvergent.comp_strictMono (hx : IsWeaklyPConvergent 𝕜 p x a) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsWeaklyPConvergent 𝕜 p (x ∘ φ) a :=
  IsWeaklyPSummable.comp_strictMono hx hφ

/-- Every weakly `p`-convergent sequence is weakly `p`-Cauchy. -/
theorem IsWeaklyPConvergent.isWeaklyPCauchySeq (hx : IsWeaklyPConvergent 𝕜 p x a) :
    IsWeaklyPCauchySeq 𝕜 p x := fun k j hk hj ↦
  (funext fun n ↦ (sub_sub_sub_cancel_right (x (k n)) (x (j n)) a).symm :
      (fun n ↦ x (k n) - x (j n)) = (fun n ↦ x (k n) - a) - fun n ↦ x (j n) - a) ▸
    (hx.comp_strictMono hk).sub (hx.comp_strictMono hj)

/-- Definitional unfolding of `WeakSpace.IsWeaklyPCauchySeq`. -/
theorem isWeaklyPCauchySeq_def : IsWeaklyPCauchySeq 𝕜 p x ↔
    ∀ k j : ℕ → ℕ, StrictMono k → StrictMono j →
      IsWeaklyPSummable 𝕜 p (fun n ↦ x (k n) - x (j n)) := Iff.rfl

theorem isWeaklyPCauchySeq_iff : IsWeaklyPCauchySeq 𝕜 p x ↔
    ∀ k j : ℕ → ℕ, StrictMono k → StrictMono j →
      IsWeaklyPSummable 𝕜 p (fun n ↦ x (k n) - x (j n)) := Iff.rfl

/-- Monotonicity of weak `p`-Cauchyness in `p ≤ q`. -/
theorem IsWeaklyPCauchySeq.mono (hx : IsWeaklyPCauchySeq 𝕜 p x) (hpq : p ≤ q) :
    IsWeaklyPCauchySeq 𝕜 q x := fun k j hk hj ↦ (hx k j hk hj).mono hpq

/-- Continuous linear maps preserve weakly `p`-Cauchy sequences. -/
theorem IsWeaklyPCauchySeq.comp_clm (hx : IsWeaklyPCauchySeq 𝕜 p x) (T : E →L[𝕜] F) :
    IsWeaklyPCauchySeq 𝕜 p (T ∘ x) := fun k j hk hj ↦ by
  simpa only [Function.comp_def, ← map_sub] using (hx k j hk hj).comp_clm T

/-- Subsequences of weakly `p`-Cauchy sequences are weakly `p`-Cauchy. -/
theorem IsWeaklyPCauchySeq.comp_strictMono (hx : IsWeaklyPCauchySeq 𝕜 p x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsWeaklyPCauchySeq 𝕜 p (x ∘ φ) := fun k j hk hj ↦
  hx (φ ∘ k) (φ ∘ j) (hφ.comp hk) (hφ.comp hj)
end BasicAPI

/-- At `p = ∞`, weak `p`-Cauchyness coincides with `WeakSpace.IsWeaklyCauchySeq`. -/
theorem isWeaklyPCauchySeq_top_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {x : ℕ → E} : IsWeaklyPCauchySeq 𝕜 ∞ x ↔ IsWeaklyCauchySeq 𝕜 x := by
  rw [isWeaklyCauchySeq_iff_tendsto_toWeakSpace]
  exact forall₄_congr fun _ _ _ _ ↦ isWeaklyPSummable_top_iff

section LocallyConvexAPI
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] {p : ℝ≥0∞} {x : ℕ → E} {a : E}

/-- Every weakly `p`-summable sequence in a locally convex space has von Neumann bounded range. -/
theorem IsWeaklyPSummable.isVonNBounded (hx : IsWeaklyPSummable 𝕜 p x) :
    IsVonNBounded 𝕜 (Set.range x) :=
  (Bornology.isVonNBounded_iff_forall_strongDual_isBounded (𝕜 := 𝕜)).2 fun φ ↦
    isBounded_iff_forall_norm_le.2 ⟨max 0 (sSup (Set.range fun n ↦ ‖φ (x n)‖)), by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact (le_csSup (hx φ).bddAbove ⟨n, rfl⟩).trans (le_max_right _ _)⟩

/-- Every weakly `p`-convergent sequence in a locally convex space has von Neumann bounded range. -/
theorem IsWeaklyPConvergent.isVonNBounded (hx : IsWeaklyPConvergent 𝕜 p x a) :
    IsVonNBounded 𝕜 (Set.range x) :=
  (Bornology.isVonNBounded_iff_forall_strongDual_isBounded (𝕜 := 𝕜)).2 fun φ ↦
    isBounded_iff_forall_norm_le.2
      ⟨max 0 (sSup (Set.range fun n ↦ ‖φ (x n - a)‖)) + ‖φ a‖, by
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        calc ‖φ (x n)‖ = ‖φ (x n - a) + φ a‖ := by rw [← map_add, sub_add_cancel]
          _ ≤ ‖φ (x n - a)‖ + ‖φ a‖ := norm_add_le _ _
          _ ≤ _ := add_le_add ((le_csSup (hx φ).bddAbove ⟨n, rfl⟩).trans (le_max_right _ _)) le_rfl⟩

/-- Every weakly `p`-Cauchy sequence in a locally convex space has von Neumann bounded range. -/
theorem IsWeaklyPCauchySeq.isVonNBounded (hx : IsWeaklyPCauchySeq 𝕜 p x) :
    IsVonNBounded 𝕜 (Set.range x) :=
  (Bornology.isVonNBounded_iff_forall_strongDual_isBounded (𝕜 := 𝕜)).2 fun φ ↦ by
    simpa only [← Set.range_comp'] using
      ((isWeaklyPCauchySeq_top_iff.1 (hx.mono le_top)) φ).totallyBounded_range.isBounded
end LocallyConvexAPI
end WeakSpace

namespace WeakDual
section WeakStarAPI
variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {p q : ℝ≥0∞} {χ : ℕ → StrongDual 𝕜 E}

/-- Definitional unfolding of `WeakDual.IsWeakStarPSummable`. -/
theorem isWeakStarPSummable_def :
    IsWeakStarPSummable 𝕜 p χ ↔ ∀ x : E, lp.IsSeqInLpOrC0 p (fun n ↦ χ n x) := Iff.rfl

theorem isWeakStarPSummable_iff :
    IsWeakStarPSummable 𝕜 p χ ↔ ∀ x : E, lp.IsSeqInLpOrC0 p (fun n ↦ χ n x) := Iff.rfl

/-- At `p = ∞`, weak-`*` `p`-summability coincides with weak-`*` convergence to `0`. -/
theorem isWeakStarPSummable_top_iff : IsWeakStarPSummable 𝕜 ∞ χ ↔
    Tendsto (fun n ↦ (StrongDual.toWeakDual (χ n) : WeakDual 𝕜 E)) atTop (𝓝 0) := by
  rw [WeakDual.tendsto_iff_forall_eval_tendsto]
  exact forall_congr' fun x ↦ lp.isSeqInLpOrC0_top_iff

/-- Monotonicity of weak-`*` `p`-summability in `p ≤ q`. -/
theorem IsWeakStarPSummable.mono (hχ : IsWeakStarPSummable 𝕜 p χ) (hpq : p ≤ q) :
    IsWeakStarPSummable 𝕜 q χ := fun x ↦ (hχ x).mono hpq

/-- Subsequences of weak-`*` `p`-summable sequences are weak-`*` `p`-summable. -/
theorem IsWeakStarPSummable.comp_strictMono (hχ : IsWeakStarPSummable 𝕜 p χ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsWeakStarPSummable 𝕜 p (χ ∘ φ) := fun x ↦ (hχ x).comp_strictMono hφ

/-- Precomposition with a continuous linear map preserves weak-`*` `p`-summability. -/
theorem IsWeakStarPSummable.comp_clm (hχ : IsWeakStarPSummable 𝕜 p χ) (T : F →L[𝕜] E) :
    IsWeakStarPSummable 𝕜 p (fun n ↦ (χ n).comp T) := fun y ↦ hχ (T y)
end WeakStarAPI

/-- Weak-`*` `p`-summability of `(χ n)` in `StrongDual 𝕜 E` is equivalent to weak `p`-summability
of `(StrongDual.toWeakDual (χ n))` in `WeakDual 𝕜 E`. -/
theorem isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {p : ℝ≥0∞} {χ : ℕ → StrongDual 𝕜 E} : IsWeakStarPSummable 𝕜 p χ ↔
      WeakSpace.IsWeaklyPSummable 𝕜 p (fun n ↦ (StrongDual.toWeakDual (χ n) : WeakDual 𝕜 E)) := by
  refine ⟨fun h l ↦ ?_, fun h x ↦
    h ⟨⟨⟨fun φ ↦ φ x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, WeakDual.continuous_eval continuous_id x⟩⟩
  obtain ⟨x, hx⟩ := WeakDual.exists_forall_apply_eq_apply l
  simpa only [hx, StrongDual.toWeakDual_apply] using h x
end WeakDual

namespace LocallyConvex
/-- The zero sequence is strongly `p`-summable. -/
theorem isStronglyPSummable_zero (𝕜 : Type*) [NormedField 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (p : ℝ≥0∞) : IsStronglyPSummable 𝕜 p (0 : ℕ → E) := fun s _ ↦
  (funext fun _ ↦ map_zero s : (fun n ↦ s ((0 : ℕ → E) n)) = 0) ▸
    lp.IsSeqInLpOrC0.zero (𝕜 := ℝ) p

section StronglyPSummable
variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {p q : ℝ≥0∞} {x y : ℕ → E}

/-- Definitional unfolding of `LocallyConvex.IsStronglyPSummable`. -/
theorem isStronglyPSummable_def : IsStronglyPSummable 𝕜 p x ↔
    ∀ s : Seminorm 𝕜 E, Continuous s → lp.IsSeqInLpOrC0 p (fun n ↦ s (x n)) := Iff.rfl

theorem isStronglyPSummable_iff : IsStronglyPSummable 𝕜 p x ↔
    ∀ s : Seminorm 𝕜 E, Continuous s → lp.IsSeqInLpOrC0 p (fun n ↦ s (x n)) := Iff.rfl

/-- Monotonicity of strong `p`-summability in `p ≤ q`. -/
theorem IsStronglyPSummable.mono (hx : IsStronglyPSummable 𝕜 p x) (hpq : p ≤ q) :
    IsStronglyPSummable 𝕜 q x := fun s hs ↦ (hx s hs).mono hpq

/-- Continuous linear maps preserve strong `p`-summability. -/
theorem IsStronglyPSummable.comp_clm (hx : IsStronglyPSummable 𝕜 p x) (T : E →L[𝕜] F) :
    IsStronglyPSummable 𝕜 p (T ∘ x) := fun s hs ↦ hx (s.comp T.toLinearMap) (hs.comp T.continuous)

/-- Subsequences of strongly `p`-summable sequences are strongly `p`-summable. -/
theorem IsStronglyPSummable.comp_strictMono (hx : IsStronglyPSummable 𝕜 p x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsStronglyPSummable 𝕜 p (x ∘ φ) := fun s hs ↦ (hx s hs).comp_strictMono hφ

/-- Every strongly `p`-summable sequence is weakly `p`-summable. -/
theorem IsStronglyPSummable.isWeaklyPSummable (hx : IsStronglyPSummable 𝕜 p x) :
    WeakSpace.IsWeaklyPSummable 𝕜 p x := fun φ ↦
  lp.isSeqInLpOrC0_norm_iff.1 <| hx ((normSeminorm 𝕜 𝕜).comp φ.toLinearMap) φ.continuous.norm

/-- Sums of strongly `p`-summable sequences are strongly `p`-summable. -/
theorem IsStronglyPSummable.add (hx : IsStronglyPSummable 𝕜 p x) (hy : IsStronglyPSummable 𝕜 p y) :
    IsStronglyPSummable 𝕜 p (x + y) := fun s hs ↦
  ((hx s hs).add (hy s hs)).norm_le fun n ↦ by
    simpa [Real.norm_of_nonneg (apply_nonneg s _),
      Real.norm_of_nonneg (add_nonneg (apply_nonneg s _) (apply_nonneg s _))] using
      map_add_le_add s (x n) (y n)

/-- Negations of strongly `p`-summable sequences are strongly `p`-summable. -/
theorem IsStronglyPSummable.neg (hx : IsStronglyPSummable 𝕜 p x) : IsStronglyPSummable 𝕜 p (-x) :=
  fun s hs ↦ by simpa using hx s hs

/-- Differences of strongly `p`-summable sequences are strongly `p`-summable. -/
theorem IsStronglyPSummable.sub (hx : IsStronglyPSummable 𝕜 p x) (hy : IsStronglyPSummable 𝕜 p y) :
    IsStronglyPSummable 𝕜 p (x - y) := sub_eq_add_neg x y ▸ hx.add hy.neg

/-- Scalar multiples of strongly `p`-summable sequences are strongly `p`-summable. -/
theorem IsStronglyPSummable.smul (c : 𝕜) (hx : IsStronglyPSummable 𝕜 p x) :
    IsStronglyPSummable 𝕜 p (c • x) := fun s hs ↦
  (funext fun n ↦ map_smul_eq_mul s c (x n) :
      (fun n ↦ s ((c • x) n)) = ‖c‖ • fun n ↦ s (x n)) ▸ (hx s hs).smul ‖c‖
end StronglyPSummable

/-- On a normed space, strong `p`-summability reduces to `lp.IsSeqInLpOrC0 p` of the norms. -/
theorem isStronglyPSummable_iff_norm {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} {x : ℕ → E} :
    IsStronglyPSummable 𝕜 p x ↔ lp.IsSeqInLpOrC0 p (fun n ↦ ‖x n‖) := by
  refine ⟨fun h ↦ h (normSeminorm 𝕜 E) continuous_norm, fun hx s hs ↦ ?_⟩
  obtain ⟨C, _, hC⟩ := s.bound_of_continuous_normedSpace hs
  exact (hx.smul C).norm_le fun n ↦ by
    simpa [Real.norm_of_nonneg (apply_nonneg s _), Real.norm_of_nonneg
      (mul_nonneg (by positivity : 0 ≤ C) (norm_nonneg (x n)))] using hC (x n)

/-- On a normed space, strong `p`-summability coincides with `lp.IsSeqInLpOrC0 p x`. -/
theorem isStronglyPSummable_iff_isSeqInLpOrC0 {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} {x : ℕ → E} :
    IsStronglyPSummable 𝕜 p x ↔ lp.IsSeqInLpOrC0 p x :=
  isStronglyPSummable_iff_norm.trans lp.isSeqInLpOrC0_norm_iff

/-- In a locally convex space over `𝕜 ∈ {ℝ, ℂ}`, strong `∞`-summability coincides with convergence
to `0` in `E`. -/
theorem isStronglyPSummable_top_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] {x : ℕ → E} :
    IsStronglyPSummable 𝕜 ∞ x ↔ Tendsto x atTop (𝓝 0) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.2 inferInstance
  have : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
  rw [(PolynormableSpace.withSeminorms 𝕜 E).tendsto_nhds x 0]
  exact ⟨fun h s ε hε ↦ by simpa [sub_zero, Real.norm_of_nonneg (apply_nonneg s.val _)] using
      NormedAddGroup.tendsto_nhds_zero.1 (lp.isSeqInLpOrC0_top_iff.1 (h s.val s.property)) ε hε,
    fun h s hs ↦ lp.isSeqInLpOrC0_top_iff.2 (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε ↦ by
      simpa [sub_zero, Real.norm_of_nonneg (apply_nonneg s _)] using h ⟨s, hs⟩ ε hε)⟩
end LocallyConvex

/-- In a Hausdorff locally convex space over `𝕜 ∈ {ℝ, ℂ}`, every weakly `p`-summable sequence
taking values in a finite-dimensional subspace is strongly `p`-summable. -/
theorem WeakSpace.IsWeaklyPSummable.isStronglyPSummable_of_mem_submodule {𝕜 E : Type*}
    [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    [T2Space E] {V : Submodule 𝕜 E} [FiniteDimensional 𝕜 V] {p : ℝ≥0∞} {x : ℕ → E}
    (hx : WeakSpace.IsWeaklyPSummable 𝕜 p x) (hxV : ∀ n, x n ∈ V) :
    IsStronglyPSummable 𝕜 p x := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.2 inferInstance
  have : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
  let b := Module.finBasis 𝕜 V
  choose φ hφ using fun i ↦
    StrongDual.exists_extension V (LinearMap.toContinuousLinearMap (b.coord i))
  intro s _
  have hle_sum (n : ℕ) (t : Finset (Fin (Module.finrank 𝕜 V))) :
      s (∑ i ∈ t, φ i (x n) • (b i : E)) ≤ ∑ i ∈ t, s (φ i (x n) • (b i : E)) := by
    classical
    refine t.induction_on (by simp) fun i t hi ih ↦ ?_
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add s _ _).trans (add_le_add le_rfl ih)
  have hle (n : ℕ) : ‖s (x n)‖ ≤ ‖∑ i, ‖φ i (x n)‖ * s (b i : E)‖ := by
    have hcoord (i) : φ i (x n) = b.repr ⟨x n, hxV n⟩ i := hφ i ⟨x n, hxV n⟩
    have hxn : x n = ∑ i, φ i (x n) • (b i : E) := by
      simp_rw [hcoord, ← SetLike.val_smul, ← Submodule.coe_sum, b.sum_repr ⟨x n, hxV n⟩]
    have h1 : s (x n) ≤ ∑ i, ‖φ i (x n)‖ * s (b i : E) := by
      conv_lhs => rw [hxn]
      exact (hle_sum n Finset.univ).trans (Finset.sum_le_sum fun i _ ↦ (map_smul_eq_mul _ _ _).le)
    rw [Real.norm_of_nonneg (apply_nonneg s _), Real.norm_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg s _))]
    exact h1
  have hsum : lp.IsSeqInLpOrC0 p (∑ i, fun n ↦ ‖φ i (x n)‖ * s (b i : E)) := by
    classical
    refine Finset.univ.sum_induction (fun i n ↦ ‖φ i (x n)‖ * s (b i : E))
      (fun g : ℕ → ℝ ↦ lp.IsSeqInLpOrC0 p g) (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂)
      (lp.IsSeqInLpOrC0.zero p) fun i _ ↦ ?_
    exact (funext fun n ↦ mul_comm _ _ :
      (fun n ↦ ‖φ i (x n)‖ * s (b i : E)) = s (b i : E) • fun n ↦ ‖φ i (x n)‖) ▸
      (lp.isSeqInLpOrC0_norm_iff.2 (hx (φ i))).smul (s (b i : E))
  exact hsum.norm_le fun n ↦ by simpa using hle n

/-- On a finite-dimensional Hausdorff locally convex space over `𝕜 ∈ {ℝ, ℂ}`, weak and strong
`p`-summability coincide. -/
theorem LocallyConvex.isWeaklyPSummable_iff_isStronglyPSummable_of_finiteDimensional {𝕜 E : Type*}
    [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]
    [FiniteDimensional 𝕜 E] {p : ℝ≥0∞} {x : ℕ → E} :
    WeakSpace.IsWeaklyPSummable 𝕜 p x ↔ IsStronglyPSummable 𝕜 p x :=
  ⟨fun hx ↦ hx.isStronglyPSummable_of_mem_submodule (V := ⊤) fun _ ↦ trivial,
    IsStronglyPSummable.isWeaklyPSummable⟩
end WeakAndStrongSeq

/-! ### 3. `(q, p)`-Convergent Linear Maps -/

namespace LinearMap
section IsQPConvergent
variable {𝕜 E F G : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [AddCommGroup G] [Module 𝕜 G]
  [TopologicalSpace G]

/-- A `𝕜`-linear map `T : E →ₗ[𝕜] F` is *`(q, p)`-convergent* if it maps every weakly
`p`-summable sequence in `E` to a strongly `q`-summable sequence in `F`. -/
def IsQPConvergent (T : E →ₗ[𝕜] F) (q p : ℝ≥0∞) : Prop :=
  ∀ x : ℕ → E, WeakSpace.IsWeaklyPSummable 𝕜 p x → IsStronglyPSummable 𝕜 q (T ∘ x)

/-- Definitional unfolding of `LinearMap.IsQPConvergent`. -/
theorem isQPConvergent_def (T : E →ₗ[𝕜] F) (q p : ℝ≥0∞) : T.IsQPConvergent q p ↔
    ∀ x : ℕ → E, WeakSpace.IsWeaklyPSummable 𝕜 p x → IsStronglyPSummable 𝕜 q (T ∘ x) := Iff.rfl

theorem isQPConvergent_iff {T : E →ₗ[𝕜] F} {q p : ℝ≥0∞} : T.IsQPConvergent q p ↔
    ∀ x : ℕ → E, WeakSpace.IsWeaklyPSummable 𝕜 p x → IsStronglyPSummable 𝕜 q (T ∘ x) := Iff.rfl

/-- Monotonicity of `(q, p)`-convergence: antitone in `p` and monotone in `q`. -/
theorem IsQPConvergent.mono {T : E →ₗ[𝕜] F} {p p' q q' : ℝ≥0∞} (hT : T.IsQPConvergent q p)
    (hp : p' ≤ p) (hq : q ≤ q') : T.IsQPConvergent q' p' := fun x hx ↦ (hT x (hx.mono hp)).mono hq

/-- Precomposition with a continuous linear map preserves `(q, p)`-convergence. -/
theorem IsQPConvergent.comp_clm_right {T : E →ₗ[𝕜] F} {q p : ℝ≥0∞} (hT : T.IsQPConvergent q p)
    (S : G →L[𝕜] E) : (T.comp S.toLinearMap).IsQPConvergent q p := fun x hx ↦ by
  simpa only [Function.comp_def, LinearMap.coe_comp, ContinuousLinearMap.coe_coe] using
    hT (S ∘ x) (hx.comp_clm S)

/-- Postcomposition with a continuous linear map preserves `(q, p)`-convergence. -/
theorem IsQPConvergent.comp_clm_left {T : E →ₗ[𝕜] F} {q p : ℝ≥0∞} (hT : T.IsQPConvergent q p)
    (U : F →L[𝕜] G) : (U.toLinearMap.comp T).IsQPConvergent q p := fun x hx ↦ by
  simpa only [Function.comp_def, LinearMap.coe_comp, ContinuousLinearMap.coe_coe] using
    (hT x hx).comp_clm U

/-- Composition of an `(r, q)`-convergent map with a `(q, p)`-convergent map is
`(r, p)`-convergent. -/
theorem IsQPConvergent.comp {S : F →ₗ[𝕜] G} {T : E →ₗ[𝕜] F} {r q p : ℝ≥0∞}
    (hS : S.IsQPConvergent r q) (hT : T.IsQPConvergent q p) :
    (S.comp T).IsQPConvergent r p := fun x hx ↦ by
  simpa only [Function.comp_def, LinearMap.coe_comp] using hS (T ∘ x) (hT x hx).isWeaklyPSummable
end IsQPConvergent
end LinearMap

/-- Every continuous linear map into a Hausdorff locally convex space over `𝕜 ∈ {ℝ, ℂ}` with
finite-dimensional range is `(p, p)`-convergent for every `p : ℝ≥0∞`. -/
theorem ContinuousLinearMap.isQPConvergent_of_finiteDimensional_range {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [LocallyConvexSpace ℝ F] [T2Space F] (T : E →L[𝕜] F)
    [FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)] (p : ℝ≥0∞) :
    T.toLinearMap.IsQPConvergent p p := fun x hx ↦
  (hx.comp_clm T).isStronglyPSummable_of_mem_submodule (V := LinearMap.range T.toLinearMap)
    fun n ↦ ⟨x n, rfl⟩

/-! ### 4. Weakly Sequentially `p`-Compact, `p`-Angelic, Schur, Weak-to-Norm, and `ℓ_p / c₀` -/

namespace WeakSpace
section PCompactAndPAngelicDefs
variable (𝕜 : Type*) [NormedField 𝕜]

/-- A subset `A ⊆ E` is *weakly sequentially `p`-compact* if every sequence in `A` has a
subsequence weakly `p`-convergent to a point of `A`. -/
def IsWeaklySeqPCompact {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (p : ℝ≥0∞)
    (A : Set E) : Prop := ∀ x : ℕ → E, (∀ n, x n ∈ A) →
  ∃ a ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPConvergent 𝕜 p (x ∘ φ) a

/-- A subset `A ⊆ E` is *relatively weakly sequentially `p`-compact* if every sequence in `A` has
a subsequence weakly `p`-convergent to a point of `E`. -/
def IsRelWeaklySeqPCompact {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (p : ℝ≥0∞)
    (A : Set E) : Prop := ∀ x : ℕ → E, (∀ n, x n ∈ A) →
  ∃ a : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPConvergent 𝕜 p (x ∘ φ) a

/-- A subset `A ⊆ E` is *weakly sequentially `p`-precompact* if every sequence in `A` has a
weakly `p`-Cauchy subsequence. -/
def IsWeaklySeqPPrecompact {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (p : ℝ≥0∞) (A : Set E) : Prop :=
  ∀ x : ℕ → E, (∀ n, x n ∈ A) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPCauchySeq 𝕜 p (x ∘ φ)

/-- A space `E` is *weakly sequentially `p`-complete* if every weakly `p`-Cauchy sequence in `E`
is weakly `p`-convergent in `E`. -/
class IsWeaklySeqPComplete (p : ℝ≥0∞) (E : Type*) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  isWeaklyPConvergent_of_isWeaklyPCauchySeq :
    ∀ x : ℕ → E, IsWeaklyPCauchySeq 𝕜 p x → ∃ a : E, IsWeaklyPConvergent 𝕜 p x a

/-- A space `E` is *weakly sequentially `p`-angelic* if every weakly convergent sequence admits a
subsequence weakly `p`-convergent to its limit. -/
class IsWeaklySeqPAngelic (p : ℝ≥0∞) (E : Type*) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  exists_subseq_isWeaklyPConvergent : ∀ (x : ℕ → E) (a : E),
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPConvergent 𝕜 p (x ∘ φ) a

/-- A space `E` is *weakly `p`-angelic* if every relatively weakly countably compact subset
`A ⊆ E` is relatively weakly compact and every `z` in its weak closure is a weak `p`-limit from
`A`. -/
class IsWeaklyPAngelic (p : ℝ≥0∞) (E : Type*) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  isRelCompact_of_isRelCountablyCompact :
    ∀ A : Set E, IsRelCountablyCompact (toWeakSpace 𝕜 E '' A) → IsRelCompact (toWeakSpace 𝕜 E '' A)
  exists_seq_isWeaklyPConvergent :
    ∀ A : Set E, IsRelCountablyCompact (toWeakSpace 𝕜 E '' A) → ∀ z : E,
      toWeakSpace 𝕜 E z ∈ closure (toWeakSpace 𝕜 E '' A) →
        ∃ u : ℕ → E, (∀ n, u n ∈ A) ∧ IsWeaklyPConvergent 𝕜 p u z
end PCompactAndPAngelicDefs

/-- Every space is weakly sequentially `∞`-angelic. -/
theorem isWeaklySeqPAngelic_top (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : IsWeaklySeqPAngelic 𝕜 ∞ E where
  exists_subseq_isWeaklyPConvergent _ _ hx := ⟨id, strictMono_id, isWeaklyPConvergent_top_iff.2 hx⟩

section PCompactAndPAngelicAPI
variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  {p q : ℝ≥0∞} {A K : Set E}

/-- Definitional unfolding of `WeakSpace.IsWeaklySeqPCompact`. -/
theorem isWeaklySeqPCompact_def : IsWeaklySeqPCompact 𝕜 p A ↔ ∀ x : ℕ → E, (∀ n, x n ∈ A) →
    ∃ a ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPConvergent 𝕜 p (x ∘ φ) a := Iff.rfl

theorem isWeaklySeqPCompact_iff : IsWeaklySeqPCompact 𝕜 p A ↔ ∀ x : ℕ → E,
    (∀ n, x n ∈ A) → ∃ a ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPConvergent 𝕜 p (x ∘ φ) a :=
  Iff.rfl

/-- Definitional unfolding of `WeakSpace.IsRelWeaklySeqPCompact`. -/
theorem isRelWeaklySeqPCompact_def : IsRelWeaklySeqPCompact 𝕜 p A ↔ ∀ x : ℕ → E, (∀ n, x n ∈ A) →
    ∃ a : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPConvergent 𝕜 p (x ∘ φ) a := Iff.rfl

theorem isRelWeaklySeqPCompact_iff : IsRelWeaklySeqPCompact 𝕜 p A ↔ ∀ x : ℕ → E,
    (∀ n, x n ∈ A) → ∃ a : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPConvergent 𝕜 p (x ∘ φ) a :=
  Iff.rfl

/-- Definitional unfolding of `WeakSpace.IsWeaklySeqPPrecompact`. -/
theorem isWeaklySeqPPrecompact_def : IsWeaklySeqPPrecompact 𝕜 p A ↔ ∀ x : ℕ → E, (∀ n, x n ∈ A) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPCauchySeq 𝕜 p (x ∘ φ) := Iff.rfl

@[simp, grind =] theorem isWeaklySeqPPrecompact_iff : IsWeaklySeqPPrecompact 𝕜 p A ↔ ∀ x : ℕ → E,
    (∀ n, x n ∈ A) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPCauchySeq 𝕜 p (x ∘ φ) := Iff.rfl

@[simp, grind =] theorem isWeaklySeqPComplete_iff : IsWeaklySeqPComplete 𝕜 p E ↔
    ∀ x : ℕ → E, IsWeaklyPCauchySeq 𝕜 p x → ∃ a : E, IsWeaklyPConvergent 𝕜 p x a :=
  ⟨(·.isWeaklyPConvergent_of_isWeaklyPCauchySeq), (⟨·⟩)⟩

@[simp, grind =] theorem isWeaklySeqPAngelic_iff : IsWeaklySeqPAngelic 𝕜 p E ↔ ∀ x : ℕ → E, ∀ a,
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPConvergent 𝕜 p (x ∘ φ) a :=
  ⟨(·.exists_subseq_isWeaklyPConvergent), (⟨·⟩)⟩

/-- Weak sequential `p`-angelicity is equivalent to extracting weakly `p`-summable subsequences
from weakly null sequences. -/
theorem isWeaklySeqPAngelic_iff_isWeaklyPSummable : IsWeaklySeqPAngelic 𝕜 p E ↔ ∀ x : ℕ → E,
    IsWeaklyPSummable 𝕜 ∞ x → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPSummable 𝕜 p (x ∘ φ) := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨fun x a hx ↦ ?_⟩⟩
  · simpa only [isWeaklyPConvergent_iff, sub_zero] using h.exists_subseq_isWeaklyPConvergent x 0
      (by simpa [map_zero] using isWeaklyPSummable_top_iff.1 hx)
  · exact h (fun n ↦ x n - a) (isWeaklyPSummable_top_iff.2
      (by simpa only [map_sub] using tendsto_sub_nhds_zero_iff.2 hx))

@[simp, grind =] theorem isWeaklyPAngelic_iff : IsWeaklyPAngelic 𝕜 p E ↔
    (∀ A : Set E, IsRelCountablyCompact (toWeakSpace 𝕜 E '' A) →
      IsRelCompact (toWeakSpace 𝕜 E '' A)) ∧
    (∀ A : Set E, IsRelCountablyCompact (toWeakSpace 𝕜 E '' A) → ∀ z : E,
      toWeakSpace 𝕜 E z ∈ closure (toWeakSpace 𝕜 E '' A) →
        ∃ u : ℕ → E, (∀ n, u n ∈ A) ∧ IsWeaklyPConvergent 𝕜 p u z) :=
  ⟨fun h ↦ ⟨h.isRelCompact_of_isRelCountablyCompact, h.exists_seq_isWeaklyPConvergent⟩,
    fun h ↦ ⟨h.1, h.2⟩⟩

/-- Monotonicity of weak `p`-angelicity in `p ≤ q`. -/
theorem IsWeaklyPAngelic.mono (h : IsWeaklyPAngelic 𝕜 p E) (hpq : p ≤ q) :
    IsWeaklyPAngelic 𝕜 q E where
  isRelCompact_of_isRelCountablyCompact := h.isRelCompact_of_isRelCountablyCompact
  exists_seq_isWeaklyPConvergent A hA z hz :=
    let ⟨u, huA, huz⟩ := h.exists_seq_isWeaklyPConvergent A hA z hz; ⟨u, huA, huz.mono hpq⟩

/-- Every `AngelicSpace (WeakSpace 𝕜 E)` is weakly `∞`-angelic. -/
theorem IsWeaklyPAngelic.of_angelicSpace_top [AngelicSpace (WeakSpace 𝕜 E)] :
    IsWeaklyPAngelic 𝕜 ∞ E where
  isRelCompact_of_isRelCountablyCompact _ := AngelicSpace.isRelCompact_of_isRelCountablyCompact _
  exists_seq_isWeaklyPConvergent _ hA z hz := by
    obtain ⟨v, hvA, hvlim⟩ := AngelicSpace.exists_seq_tendsto_of_isRelCountablyCompact hA hz
    choose u huA huv using hvA
    exact ⟨u, huA, isWeaklyPConvergent_top_iff.2 (hvlim.congr fun n ↦ (huv n).symm)⟩

/-- If `WeakSpace 𝕜 E` is angelic and `E` is weakly sequentially `p`-angelic, then `E` is weakly
`p`-angelic. -/
theorem IsWeaklyPAngelic.of_angelicSpace [AngelicSpace (WeakSpace 𝕜 E)]
    [hseq : IsWeaklySeqPAngelic 𝕜 p E] : IsWeaklyPAngelic 𝕜 p E where
  isRelCompact_of_isRelCountablyCompact :=
    (IsWeaklyPAngelic.of_angelicSpace_top (𝕜 := 𝕜) (E := E)).isRelCompact_of_isRelCountablyCompact
  exists_seq_isWeaklyPConvergent A hA z hz := by
    obtain ⟨v, hvA, hv⟩ := (IsWeaklyPAngelic.of_angelicSpace_top (𝕜 := 𝕜)
      (E := E)).exists_seq_isWeaklyPConvergent A hA z hz
    obtain ⟨φ, _, hvφ⟩ :=
      hseq.exists_subseq_isWeaklyPConvergent v z (isWeaklyPConvergent_top_iff.1 hv)
    exact ⟨v ∘ φ, fun n ↦ hvA (φ n), hvφ⟩

/-- If `WeakDual 𝕜 E` is angelic, then `WeakDual 𝕜 E` is weakly `∞`-angelic. -/
theorem IsWeaklyPAngelic.of_angelicSpace_weakDual_top [AngelicSpace (WeakDual 𝕜 E)] :
    IsWeaklyPAngelic 𝕜 ∞ (WeakDual 𝕜 E) := by
  let e : WeakDual 𝕜 E ≃ₜ WeakSpace 𝕜 (WeakDual 𝕜 E) :=
    { toEquiv := (toWeakSpace 𝕜 (WeakDual 𝕜 E)).toEquiv
      continuous_toFun := (toWeakSpaceCLM 𝕜 (WeakDual 𝕜 E)).continuous
      continuous_invFun := WeakDual.continuous_of_continuous_eval fun x ↦
        LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing 𝕜 (WeakDual 𝕜 E)).flip)
          ⟨⟨⟨fun φ ↦ φ x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
            WeakDual.continuous_eval continuous_id x⟩ }
  have : AngelicSpace (WeakSpace 𝕜 (WeakDual 𝕜 E)) := e.angelicSpace_iff.1 inferInstance
  exact IsWeaklyPAngelic.of_angelicSpace_top

/-- In a weakly `p`-angelic space, if `K` is weakly compact, `A ⊆ K`, and `z` lies in the weak
closure of `A`, then there exists a sequence in `A` that weakly `p`-converges to `z`. -/
theorem IsWeaklyPAngelic.exists_seq_isWeaklyPConvergent_of_mem_closure
    (h : IsWeaklyPAngelic 𝕜 p E) (hK : IsCompact (toWeakSpace 𝕜 E '' K)) (hAK : A ⊆ K)
    {z : E} (hz : toWeakSpace 𝕜 E z ∈ closure (toWeakSpace 𝕜 E '' A)) :
    ∃ u : ℕ → E, (∀ n, u n ∈ A) ∧ IsWeaklyPConvergent 𝕜 p u z :=
  h.exists_seq_isWeaklyPConvergent A (hK.isRelCountablyCompact.mono (Set.image_mono hAK)) z hz

private lemma extract_strictMono_of_finite_fibers {f : ℕ → ℕ}
    (hf : ∀ m : ℕ, {k : ℕ | f k = m}.Finite) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ StrictMono (f ∘ σ) := by
  have hstep (N M : ℕ) : ∃ k : ℕ, N < k ∧ M < f k := by
    by_contra hnot; push Not at hnot
    exact absurd (((Set.finite_le_nat M).biUnion fun m _ ↦ hf m).subset
      fun k hk ↦ Set.mem_iUnion₂.2 ⟨f k, hnot k hk, rfl⟩) (Set.Ioi_infinite N)
  choose next hnext_k hnext_f using hstep
  let g : ℕ → ℕ := Nat.rec (next 0 0) fun _ p ↦ next p (f p)
  exact ⟨g, strictMono_nat_of_lt_succ fun n ↦ hnext_k (g n) (f (g n)),
    strictMono_nat_of_lt_succ fun n ↦ hnext_f (g n) (f (g n))⟩

private lemma exists_subseq_isWeaklyPConvergent_of_clusterPt
    (h : IsWeaklyPAngelic 𝕜 p E) (hA : IsRelCountablyCompact (toWeakSpace 𝕜 E '' A))
    {x : ℕ → E} (hxA : ∀ n, x n ∈ A) {z : E}
    (hz : MapClusterPt (toWeakSpace 𝕜 E z) atTop (fun n ↦ toWeakSpace 𝕜 E (x n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyPConvergent 𝕜 p (x ∘ φ) z := by
  classical
  let S : Set ℕ := {n : ℕ | ∀ φ : StrongDual 𝕜 E, φ (x n) = φ z}
  by_cases hS : S.Infinite
  · have : Infinite S := hS.to_subtype; let e := Nat.Subtype.orderIsoOfNat S
    refine ⟨fun k ↦ (e k).val, fun _ _ hlt ↦ e.strictMono hlt, fun ψ ↦ ?_⟩
    exact (funext fun k ↦ by rw [Function.comp_apply, map_sub, (e k).property ψ, sub_self]; rfl :
      (fun k ↦ ψ ((x ∘ fun k ↦ (e k).val) k - z)) = 0) ▸ lp.IsSeqInLpOrC0.zero (𝕜 := 𝕜) p
  · obtain ⟨N, hN⟩ := (Set.not_infinite.1 hS).bddAbove
    let B : Set E := {y : E | ∃ n ≥ N + 1, x n = y}
    have hzB : toWeakSpace 𝕜 E z ∈ closure (toWeakSpace 𝕜 E '' B) := mem_closure_iff_nhds.2
      fun U hU ↦ let ⟨n, hnU, hnN⟩ := ((mapClusterPt_iff_frequently.1 hz U hU).and_eventually
        (eventually_ge_atTop (N + 1))).exists
      ⟨toWeakSpace 𝕜 E (x n), hnU, x n, ⟨n, hnN, rfl⟩, rfl⟩
    obtain ⟨u, huB, huz⟩ := h.exists_seq_isWeaklyPConvergent B
      (hA.mono (Set.image_mono (by rintro _ ⟨n, _, rfl⟩; exact hxA n))) z hzB
    choose idx hidxN hidx_eq using huB
    have hfin_fib (m : ℕ) : {k : ℕ | idx k = m}.Finite := by
      by_contra hnotfin
      have hinf : {k : ℕ | idx k = m}.Infinite := hnotfin
      have hmN : N + 1 ≤ m := let ⟨k, hk⟩ := hinf.nonempty; hk ▸ hidxN k
      have : Infinite {k : ℕ | idx k = m} := hinf.to_subtype
      let e := Nat.Subtype.orderIsoOfNat {k : ℕ | idx k = m}
      have hmS : m ∈ S := fun ψ ↦ by
        have hstrict : StrictMono fun r ↦ (e r).val := fun _ _ hlt ↦ e.strictMono hlt
        have htend : Tendsto (fun r ↦ ψ (u (e r).val)) atTop (𝓝 (ψ z)) :=
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1
            (isWeaklyPConvergent_top_iff.1 (huz.mono le_top)) ψ).comp hstrict.tendsto_atTop
        have hconst : (fun r ↦ ψ (u (e r).val)) = fun _ ↦ ψ (x m) := funext fun r ↦ by
          rw [← hidx_eq (e r).val, (e r).property]
        exact (tendsto_nhds_unique (hconst ▸ htend) tendsto_const_nhds).symm
      exact absurd (hN hmS) (by omega)
    obtain ⟨σ, hσ, hidxσ⟩ := extract_strictMono_of_finite_fibers hfin_fib
    exact ⟨idx ∘ σ, hidxσ,
      (funext fun r ↦ hidx_eq (σ r) : x ∘ (idx ∘ σ) = u ∘ σ) ▸ huz.comp_strictMono hσ⟩

/-- Every weakly `p`-angelic space is weakly sequentially `p`-angelic. -/
theorem IsWeaklyPAngelic.isWeaklySeqPAngelic (h : IsWeaklyPAngelic 𝕜 p E) :
    IsWeaklySeqPAngelic 𝕜 p E where
  exists_subseq_isWeaklyPConvergent x a hx := by
    have hK : IsCompact (toWeakSpace 𝕜 E '' insert a (Set.range x)) := by
      simpa only [Set.image_insert_eq, ← Set.range_comp'] using hx.isCompact_insert_range
    exact exists_subseq_isWeaklyPConvergent_of_clusterPt h hK.isRelCountablyCompact
      (fun n ↦ Set.mem_insert_of_mem _ ⟨n, rfl⟩) hx.mapClusterPt

/-- In a weakly `p`-angelic space, every relatively weakly countably compact set is relatively
weakly sequentially `p`-compact. -/
theorem IsWeaklyPAngelic.isRelWeaklySeqPCompact_of_isRelCountablyCompact
    (h : IsWeaklyPAngelic 𝕜 p E) (hA : IsRelCountablyCompact (toWeakSpace 𝕜 E '' A)) :
    IsRelWeaklySeqPCompact 𝕜 p A := fun x hxA ↦ by
  have hrel : IsCompact (closure (toWeakSpace 𝕜 E '' A)) :=
    isRelCompact_iff.1 (h.isRelCompact_of_isRelCountablyCompact A hA)
  obtain ⟨w, -, hw⟩ := hrel.exists_mapClusterPt (f := atTop) (u := fun n ↦ toWeakSpace 𝕜 E (x n))
    (Filter.tendsto_principal.2 (Eventually.of_forall fun n ↦
      subset_closure (Set.mem_image_of_mem _ (hxA n))))
  obtain ⟨φ, hφ, hlim⟩ := exists_subseq_isWeaklyPConvergent_of_clusterPt h hA hxA
    ((toWeakSpace 𝕜 E).apply_symm_apply w ▸ hw)
  exact ⟨(toWeakSpace 𝕜 E).symm w, φ, hφ, hlim⟩

/-- In a weakly `p`-angelic space, every weakly compact set is weakly sequentially `p`-compact. -/
theorem IsWeaklyPAngelic.isWeaklySeqPCompact_of_isCompact (h : IsWeaklyPAngelic 𝕜 p E)
    (hK : IsCompact (toWeakSpace 𝕜 E '' K)) : IsWeaklySeqPCompact 𝕜 p K := fun x hxK ↦ by
  obtain ⟨w, ⟨z, hzK, hzw⟩, hw⟩ := hK.exists_mapClusterPt (f := atTop)
    (u := fun n ↦ toWeakSpace 𝕜 E (x n))
    (Filter.tendsto_principal.2 (Eventually.of_forall fun n ↦ Set.mem_image_of_mem _ (hxK n)))
  obtain ⟨φ, hφ, hlim⟩ :=
    exists_subseq_isWeaklyPConvergent_of_clusterPt h hK.isRelCountablyCompact hxK (hzw ▸ hw)
  exact ⟨z, hzK, φ, hφ, hlim⟩
end PCompactAndPAngelicAPI
end WeakSpace

section SchurProperty
private lemma cauchySeq_of_forall_strictMono_tendsto_sub_zero {E : Type*} [AddCommGroup E]
    [UniformSpace E] [IsUniformAddGroup E] {y : ℕ → E}
    (hy : ∀ k j : ℕ → ℕ, StrictMono k → StrictMono j →
      Tendsto (fun n ↦ y (k n) - y (j n)) atTop (𝓝 0)) : CauchySeq y := by
  by_contra hnot
  rw [CauchySeq, IsUniformAddGroup.cauchy_map_iff_tendsto] at hnot
  have hnt : ¬ Tendsto (fun p : ℕ × ℕ ↦ y p.1 - y p.2) (atTop ×ˢ atTop) (𝓝 0) :=
    fun h ↦ hnot ⟨inferInstance, h⟩
  rw [Filter.tendsto_def] at hnt; push Not at hnt
  obtain ⟨U, hU, hnotU⟩ := hnt
  have hfreq : ∀ N : ℕ, ∃ m ≥ N, ∃ n ≥ N, y m - y n ∉ U := fun N ↦ by
    by_contra hcon; push Not at hcon
    exact hnotU (Filter.mem_of_superset (Filter.prod_mem_prod (Ici_mem_atTop N) (Ici_mem_atTop N))
      fun p ⟨hp1, hp2⟩ ↦ hcon p.1 hp1 p.2 hp2)
  let s : ℕ → ℕ × ℕ := Nat.rec ((hfreq 0).choose, (hfreq 0).choose_spec.2.choose) fun _ p ↦
    ((hfreq (max p.1 p.2 + 1)).choose, (hfreq (max p.1 p.2 + 1)).choose_spec.2.choose)
  have hs (n : ℕ) : max (s n).1 (s n).2 + 1 ≤ (s (n + 1)).1 ∧
      max (s n).1 (s n).2 + 1 ≤ (s (n + 1)).2 ∧ y (s (n + 1)).1 - y (s (n + 1)).2 ∉ U :=
    ⟨(hfreq _).choose_spec.1, (hfreq _).choose_spec.2.choose_spec.1,
      (hfreq _).choose_spec.2.choose_spec.2⟩
  obtain ⟨n, hn⟩ := ((hy (fun n ↦ (s n).1) (fun n ↦ (s n).2)
    (strictMono_nat_of_lt_succ fun n ↦
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) (hs n).1)
    (strictMono_nat_of_lt_succ fun n ↦
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) (hs n).2.1)).eventually hU).exists
  cases n with
  | zero => exact (hfreq 0).choose_spec.2.choose_spec.2 hn
  | succ m => exact (hs m).2.2 hn

namespace LocallyConvex
/-- A topological vector space `E` over `𝕜` has the *Schur property* if every weakly null
sequence in `E` converges to `0` in `E`. -/
class HasSchurProperty (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] : Prop where
  tendsto_zero_of_tendsto_toWeakSpace :
    ∀ x : ℕ → E, Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) → Tendsto x atTop (𝓝 0)

/-- Definitional unfolding of `LocallyConvex.HasSchurProperty`. -/
theorem hasSchurProperty_def (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    HasSchurProperty 𝕜 E = (∀ x : ℕ → E,
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) → Tendsto x atTop (𝓝 0)) :=
  propext ⟨fun h ↦ h.tendsto_zero_of_tendsto_toWeakSpace, fun h ↦ ⟨h⟩⟩

@[simp, grind =] theorem hasSchurProperty_iff (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : HasSchurProperty 𝕜 E ↔
      ∀ x : ℕ → E, Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) → Tendsto x atTop (𝓝 0) :=
  ⟨fun h ↦ h.tendsto_zero_of_tendsto_toWeakSpace, fun h ↦ ⟨h⟩⟩

/-- In a topological vector space with `HasSchurProperty 𝕜 E`, every weakly convergent sequence
converges in `E` to the same limit. -/
theorem HasSchurProperty.tendsto_of_tendsto_toWeakSpace {𝕜 E : Type*} [CommRing 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [HasSchurProperty 𝕜 E]
    {x : ℕ → E} {a : E}
    (hx : Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a))) :
    Tendsto x atTop (𝓝 a) :=
  tendsto_sub_nhds_zero_iff.1 (HasSchurProperty.tendsto_zero_of_tendsto_toWeakSpace (𝕜 := 𝕜)
    (fun n ↦ x n - a) (by simpa only [map_sub] using tendsto_sub_nhds_zero_iff.2 hx))

/-- A space with a Hausdorff weak topology has the Schur property if and only if `E` and
`WeakSpace 𝕜 E` share the same relatively sequentially compact subsets. -/
theorem hasSchurProperty_iff_isRelSeqCompact {𝕜 E : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space (WeakSpace 𝕜 E)] :
    HasSchurProperty 𝕜 E ↔
      ∀ A : Set E, IsRelSeqCompact A ↔ IsRelSeqCompact (toWeakSpace 𝕜 E '' A) := by
  refine ⟨fun h A ↦ ⟨fun hA ↦ hA.image (toWeakSpaceCLM 𝕜 E).continuous.seqContinuous,
    fun hAw x hxA ↦ ?_⟩, fun h ↦ ⟨fun x hx ↦ ?_⟩⟩
  · obtain ⟨w, φ, hφ, hw⟩ := hAw (fun n ↦ toWeakSpace 𝕜 E (x n))
      (fun n ↦ Set.mem_image_of_mem _ (hxA n))
    exact ⟨(toWeakSpace 𝕜 E).symm w, φ, hφ, HasSchurProperty.tendsto_of_tendsto_toWeakSpace
      (𝕜 := 𝕜) (by simpa only [Function.comp_def, LinearEquiv.apply_symm_apply] using hw)⟩
  · have hA_weak : IsRelSeqCompact (toWeakSpace 𝕜 E '' Set.range x) := by
      intro u hu
      choose idx hidx_eq using fun k ↦ show ∃ n, toWeakSpace 𝕜 E (x n) = u k from
        let ⟨_, ⟨n, rfl⟩, hy⟩ := hu k; ⟨n, hy⟩
      by_cases hfib : ∃ n₀ : ℕ, {k : ℕ | idx k = n₀}.Infinite
      · obtain ⟨n₀, hinf⟩ := hfib
        have : Infinite {k : ℕ | idx k = n₀} := hinf.to_subtype
        let e := Nat.Subtype.orderIsoOfNat {k : ℕ | idx k = n₀}
        exact ⟨toWeakSpace 𝕜 E (x n₀), fun r ↦ (e r).val, fun _ _ hlt ↦ e.strictMono hlt,
          tendsto_const_nhds.congr fun r ↦ by
            rw [Function.comp_apply, ← hidx_eq (e r).val, (e r).property]⟩
      · push Not at hfib
        obtain ⟨σ, hσ, hidxσ⟩ := WeakSpace.extract_strictMono_of_finite_fibers hfib
        exact ⟨0, σ, hσ, (hx.comp hidxσ.tendsto_atTop).congr fun r ↦ hidx_eq (σ r)⟩
    have hA : IsRelSeqCompact (Set.range x) := (h (Set.range x)).2 hA_weak
    by_contra hnot
    obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
    obtain ⟨φ, hφ, hxφ⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨a, ψ, hψ, ha⟩ := hA (x ∘ φ) fun _ ↦ Set.mem_range_self _
    have ha0 : a = 0 := (toWeakSpace 𝕜 E).injective ((tendsto_nhds_unique
      (((toWeakSpaceCLM 𝕜 E).continuous.tendsto a).comp ha)
      (hx.comp (hφ.comp hψ).tendsto_atTop)).trans (map_zero (toWeakSpace 𝕜 E)).symm)
    obtain ⟨k, hk⟩ := (ha.eventually (ha0 ▸ hU)).exists
    exact hxφ (ψ k) hk

/-- A subset `A` of a uniform space `E` is *sequentially precompact* if every sequence in `A`
admits a Cauchy subsequence. -/
def IsSeqPrecompact {E : Type*} [UniformSpace E] (A : Set E) : Prop :=
  ∀ x : ℕ → E, (∀ n, x n ∈ A) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (x ∘ φ)

/-- Definitional unfolding of `LocallyConvex.IsSeqPrecompact`. -/
theorem isSeqPrecompact_def {E : Type*} [UniformSpace E] (A : Set E) : IsSeqPrecompact A ↔
    ∀ x : ℕ → E, (∀ n, x n ∈ A) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (x ∘ φ) := Iff.rfl

@[simp, grind =] theorem isSeqPrecompact_iff {E : Type*} [UniformSpace E] {A : Set E} :
    IsSeqPrecompact A ↔
      ∀ x : ℕ → E, (∀ n, x n ∈ A) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (x ∘ φ) := Iff.rfl

/-- In a sequentially complete uniform topological vector space over `𝕜 ∈ {ℝ, ℂ}` with the Schur
property, every weakly Cauchy sequence converges weakly (and in `E`). -/
theorem HasSchurProperty.tendsto_toWeakSpace_of_isWeaklyCauchySeq {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [IsSeqComplete E]
    [HasSchurProperty 𝕜 E] {x : ℕ → E} (hx : WeakSpace.IsWeaklyCauchySeq 𝕜 x) :
    ∃ a : E, Tendsto (toWeakSpace 𝕜 E ∘ x) atTop (𝓝 (toWeakSpace 𝕜 E a)) := by
  obtain ⟨a, ha⟩ := IsSeqComplete.cauchySeq_tendsto x
    (cauchySeq_of_forall_strictMono_tendsto_sub_zero fun k j hk hj ↦
      HasSchurProperty.tendsto_zero_of_tendsto_toWeakSpace (𝕜 := 𝕜) _
        ((WeakSpace.isWeaklyCauchySeq_iff_tendsto_toWeakSpace.1 hx) k j hk hj))
  exact ⟨a, ((toWeakSpaceCLM 𝕜 E).continuous.tendsto a).comp ha⟩
end LocallyConvex

/-- In a uniform topological vector space with the Schur property, every weakly sequentially
`p`-precompact subset is sequentially precompact. -/
theorem WeakSpace.IsWeaklySeqPPrecompact.isSeqPrecompact_of_hasSchurProperty {𝕜 E : Type*}
    [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [HasSchurProperty 𝕜 E] {p : ℝ≥0∞} {A : Set E} (hA : WeakSpace.IsWeaklySeqPPrecompact 𝕜 p A) :
    IsSeqPrecompact A := fun x hxA ↦ by
  obtain ⟨φ, hφ, hwc⟩ := hA x hxA
  exact ⟨φ, hφ, cauchySeq_of_forall_strictMono_tendsto_sub_zero fun k j hk hj ↦
    HasSchurProperty.tendsto_zero_of_tendsto_toWeakSpace (𝕜 := 𝕜) _
      (WeakSpace.isWeaklyPSummable_top_iff.1 ((hwc k j hk hj).mono le_top))⟩
end SchurProperty

section WeakToNormFiniteDim

/-- **Weak-to-norm finite-rank rigidity**: if `(toWeakSpace 𝕜 E).symm : WeakSpace 𝕜 E → E` is
continuous, every continuous linear map `T : E →L[𝕜] L` into a normed space `L` has
finite-dimensional range. -/
theorem ContinuousLinearMap.finiteDimensional_range_of_le_weakSpace {𝕜 E L : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    (hle : Continuous ((toWeakSpace 𝕜 E).symm : WeakSpace 𝕜 E → E)) (T : E →L[𝕜] L) :
    FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) := by
  have hmem : (T ∘ (toWeakSpace 𝕜 E).symm) ⁻¹' Metric.ball (0 : L) 1 ∈ 𝓝 (0 : WeakSpace 𝕜 E) :=
    (T.continuous.comp hle).continuousAt.preimage_mem_nhds
      (by simpa using Metric.ball_mem_nhds (0 : L) one_pos)
  let q : StrongDual 𝕜 E → Seminorm 𝕜 (WeakSpace 𝕜 E) :=
    LinearMap.toSeminormFamily (WeakSpace.pairing 𝕜 E)
  obtain ⟨F, r, hr, hsub⟩ :=
    ((LinearMap.IsWeak.withSeminorms (WeakSpace.pairing 𝕜 E)).mem_nhds_iff 0 _).mp hmem
  have hker : (⨅ φ ∈ F, LinearMap.ker (φ : StrongDual 𝕜 E).toLinearMap) ≤
      LinearMap.ker T.toLinearMap := by
    intro x hx; by_contra hTx; rw [LinearMap.mem_ker] at hTx
    have hpos : 0 < ‖T x‖ := norm_pos_iff.2 hTx
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (‖T x‖⁻¹)
    have hball : toWeakSpace 𝕜 E (c • x) ∈ (F.sup q).ball 0 r := by
      rw [Seminorm.mem_ball_zero]
      exact Seminorm.finset_sup_apply_lt hr fun φ hφ ↦ by
        have hφx : φ x = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hx φ) hφ
        have hq : q φ (toWeakSpace 𝕜 E (c • x)) = ‖φ (c • x)‖ := by
          simp [q, WeakSpace.pairing_apply_toWeakSpace_apply]
        rw [hq, map_smul, hφx, smul_zero, norm_zero]; exact hr
    have hmem_ball :
        (T ∘ (toWeakSpace 𝕜 E).symm) (toWeakSpace 𝕜 E (c • x)) ∈ Metric.ball (0 : L) 1 :=
      hsub hball
    have hlt : ‖T (c • x)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hmem_ball
    rw [map_smul, norm_smul] at hlt
    have hc1 : 1 < ‖c‖ * ‖T x‖ := by
      simpa [inv_mul_cancel₀ hpos.ne'] using mul_lt_mul_of_pos_right hc hpos
    linarith
  let Φ : E →ₗ[𝕜] (↥F → 𝕜) :=
    { toFun := fun x φ ↦ (φ : StrongDual 𝕜 E) x
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  have hkerΦ : LinearMap.ker Φ = ⨅ φ ∈ F, LinearMap.ker (φ : StrongDual 𝕜 E).toLinearMap := by
    ext x; simp [Φ, funext_iff, Submodule.mem_iInf]
  have : FiniteDimensional 𝕜 (E ⧸ LinearMap.ker Φ) := Φ.quotKerEquivRange.symm.finiteDimensional
  have : FiniteDimensional 𝕜 (E ⧸ LinearMap.ker T.toLinearMap) :=
    Module.Finite.of_surjective _ (Submodule.factor_surjective (hkerΦ ▸ hker))
  exact T.toLinearMap.quotKerEquivRange.finiteDimensional

/-- Every continuous linear map `T : WeakSpace 𝕜 F →L[𝕜] L` into a normed space `L` has
finite-dimensional range. -/
theorem ContinuousLinearMap.finiteDimensional_range_of_weakSpace {𝕜 F L : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : WeakSpace 𝕜 F →L[𝕜] L) :
    FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) := by
  refine ContinuousLinearMap.finiteDimensional_range_of_le_weakSpace ?_ T
  refine WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 F).flip fun φ ↦ ?_
  let ψ : StrongDual 𝕜 (WeakSpace 𝕜 F) :=
    { toLinearMap := φ.toLinearMap.comp (toWeakSpace 𝕜 F).symm.toLinearMap
      cont := LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing 𝕜 F).flip) φ }
  exact LinearMap.IsWeak.continuous_eval
    (WeakBilin.pairing (topDualPairing 𝕜 (WeakSpace 𝕜 F)).flip) ψ

end WeakToNormFiniteDim

section CompactCriteriaLpC0

/-- **Compactness criterion in `ℓ_p(ℕ, 𝕜)` (`1 ≤ p < ∞`)**: a nonempty bounded subset `A` of
`lp (fun _ : ℕ ↦ 𝕜) p` over a proper normed field has compact closure if and only if its
tail sums `∑' n, ‖x (n + m)‖ ^ p.toReal` converge to `0` uniformly over `x ∈ A`. -/
theorem lp.isCompact_closure_iff_tendsto_tail {𝕜 : Type*} [NormedField 𝕜] [ProperSpace 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {A : Set (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) : IsCompact (closure A) ↔
      Tendsto (fun m : ℕ ↦
        sSup ((fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ ∑' n : ℕ, ‖x (n + m)‖ ^ p.toReal) '' A))
        atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let tail (m : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) : ℝ := ∑' n : ℕ, ‖x (n + m)‖ ^ p.toReal
  let trunc (m : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) : lp (fun _ : ℕ ↦ 𝕜) p :=
    ∑ i ∈ Finset.range m, lp.single p i (x i)
  have htail_eq (m : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) : tail m x = ‖x - trunc m x‖ ^ p.toReal := by
    have hsplit : ∑ i ∈ Finset.range m, ‖x i‖ ^ p.toReal + tail m x = ‖x‖ ^ p.toReal :=
      (((lp.memℓp x).summable hp_pos).sum_add_tsum_nat_add m).trans
        (lp.hasSum_norm hp_pos x).tsum_eq
    rw [lp.norm_compl_sum_single hp_pos x (Finset.range m)]; linarith
  have htail_nonneg (m : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) : 0 ≤ tail m x :=
    tsum_nonneg fun _ ↦ by positivity
  have htrunc_le (m : ℕ) (z : lp (fun _ : ℕ ↦ 𝕜) p) : ‖z - trunc m z‖ ≤ ‖z‖ := by
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp_pos).1 ?_
    rw [lp.norm_compl_sum_single hp_pos z (Finset.range m)]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range m) ↦
      Real.rpow_nonneg (norm_nonneg (z i)) p.toReal]
  have hbdd_tail (m : ℕ) : BddAbove (tail m '' A) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hAbdd
    exact ⟨(max C 0) ^ p.toReal, by
      rintro _ ⟨x, hx, rfl⟩; rw [htail_eq]
      exact (Real.rpow_le_rpow (norm_nonneg _) (htrunc_le m x) hp_pos.le).trans
        (Real.rpow_le_rpow (norm_nonneg _) ((hC x hx).trans (le_max_left _ _)) hp_pos.le)⟩
  have htrunc_sub (m : ℕ) (x y : lp (fun _ : ℕ ↦ 𝕜) p) :
      trunc m (x - y) = trunc m x - trunc m y := by
    simp [trunc, lp.single_sub, Finset.sum_sub_distrib]
  refine ⟨fun hcpt ↦ Metric.tendsto_atTop.2 fun ε hε ↦ ?_, fun hlim ↦ ?_⟩
  · set η : ℝ := (ε / 2) ^ p.toReal⁻¹ / 2 with hη_def
    have hη_pos : 0 < η := by positivity
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1
      (hcpt.totallyBounded.subset subset_closure) η hη_pos
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ht_fin.eventually_all.2 fun y _ ↦
      (Metric.tendsto_nhds.1 (lp.hasSum_single hp y).tendsto_sum_nat η hη_pos).mono fun m hm ↦ by
        simpa only [trunc, dist_eq_norm, norm_sub_rev] using hm)
    refine ⟨M, fun m hm ↦ ?_⟩
    have h0 : 0 ≤ sSup (tail m '' A) :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact htail_nonneg m _)
    dsimp only [tail] at h0 ⊢; rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    refine ((csSup_le_iff (hbdd_tail m) (hAne.image (tail m))).2 ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht_cov hxA)
    rw [Metric.mem_ball, dist_eq_norm] at hxy
    have hdiff : ‖x - trunc m x‖ ≤ 2 * η :=
      calc ‖x - trunc m x‖ = ‖((x - y) - trunc m (x - y)) + (y - trunc m y)‖ := by
            rw [htrunc_sub]; congr 1; abel
        _ ≤ ‖(x - y) - trunc m (x - y)‖ + ‖y - trunc m y‖ := norm_add_le _ _
        _ ≤ ‖x - y‖ + ‖y - trunc m y‖ := add_le_add (htrunc_le m (x - y)) le_rfl
        _ ≤ η + η := (add_lt_add hxy (hM m hm y hy)).le
        _ = 2 * η := by ring
    rw [htail_eq]
    calc ‖x - trunc m x‖ ^ p.toReal ≤ (2 * η) ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) hdiff hp_pos.le
      _ = ((ε / 2) ^ p.toReal⁻¹) ^ p.toReal := by rw [hη_def]; ring_nf
      _ = ε / 2 := by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  · refine TotallyBounded.isCompact_of_isComplete
      (TotallyBounded.closure ?_) isClosed_closure.isComplete
    refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hAbdd
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hlim ((ε / 2) ^ p.toReal) (by positivity)
    have hsup_lt : sSup (tail m '' A) < (ε / 2) ^ p.toReal := by
      have h0 : 0 ≤ sSup (tail m '' A) :=
        Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact htail_nonneg m _)
      have hlt := hm m le_rfl; dsimp only [tail] at h0 ⊢
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hlt
    let R_map : (Fin m → 𝕜) → lp (fun _ : ℕ ↦ 𝕜) p := fun c ↦ ∑ i : Fin m, lp.single p i.val (c i)
    have hK_cpt : IsCompact (R_map '' Set.univ.pi fun _ ↦ Metric.closedBall (0 : 𝕜) (max C 0)) :=
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : 𝕜) (max C 0)).image
        (continuous_finsetSum _ fun i _ ↦
          (lp.isometry_single i.val).continuous.comp (continuous_apply i))
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.1 hK_cpt.totallyBounded (ε / 2) (half_pos hε)
    refine ⟨t, ht_fin, fun x hxA ↦ ?_⟩
    have htrunc_mem :
        trunc m x ∈ R_map '' Set.univ.pi fun _ ↦ Metric.closedBall (0 : 𝕜) (max C 0) :=
      ⟨fun i : Fin m ↦ x i.val, fun i _ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' x i.val).trans
          ((hC x hxA).trans (le_max_left _ _)),
        by dsimp only [R_map, trunc]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ lp.single p i (x i))]⟩
    obtain ⟨y, hy_t, hy_ball⟩ := Set.mem_iUnion₂.1 (ht_cov htrunc_mem)
    have hxt : ‖x - trunc m x‖ < ε / 2 := (Real.rpow_lt_rpow_iff (norm_nonneg _)
      (by positivity) hp_pos).1
      (htail_eq m x ▸ (le_csSup (hbdd_tail m) ⟨x, hxA, rfl⟩).trans_lt hsup_lt)
    rw [Metric.mem_ball] at hy_ball
    exact Set.mem_iUnion₂.2 ⟨y, hy_t, Metric.mem_ball.2 ((dist_triangle _ _ _).trans_lt
      ((add_lt_add (by rwa [dist_eq_norm]) hy_ball).trans_eq (add_halves ε)))⟩

/-- **Compactness criterion in `C₀(ℕ, 𝕜)`**: a nonempty bounded subset `A` of `C₀(ℕ, 𝕜)` over a
proper normed field has compact closure if and only if its coordinate suprema `sSup ((‖· n‖) '' A)`
tend to `0` as `n → ∞`. -/
theorem ZeroAtInftyContinuousMap.isCompact_closure_iff_tendsto_coord {𝕜 : Type*}
    [NormedField 𝕜] [ProperSpace 𝕜] {A : Set C₀(ℕ, 𝕜)}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) : IsCompact (closure A) ↔
      Tendsto (fun n : ℕ ↦ sSup ((fun x : C₀(ℕ, 𝕜) ↦ ‖x n‖) '' A)) atTop (𝓝 0) := by
  have hbdd_coord (n : ℕ) : BddAbove ((fun x : C₀(ℕ, 𝕜) ↦ ‖x n‖) '' A) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hAbdd
    exact ⟨C, fun _ ⟨x, hx, heq⟩ ↦ heq ▸ (norm_coe_le_norm x n).trans (hC x hx)⟩
  have hsup_nonneg (n : ℕ) : 0 ≤ sSup ((fun x : C₀(ℕ, 𝕜) ↦ ‖x n‖) '' A) :=
    Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ norm_nonneg _
  refine ⟨fun hcpt ↦ Metric.tendsto_atTop.2 fun ε hε ↦ ?_, fun hlim ↦ ?_⟩
  · obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1
      (hcpt.totallyBounded.subset subset_closure) (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht_fin.eventually_all.2 fun y _ ↦
      (Metric.tendsto_nhds.1 (Nat.cofinite_eq_atTop ▸ y.tendsto_cofinite) (ε / 4) (by positivity))
        |>.mono fun n hn ↦ by simpa [dist_zero_right] using hn)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsup_nonneg n)]
    refine ((csSup_le_iff (hbdd_coord n) (hAne.image _)).2 ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht_cov hxA)
    rw [Metric.mem_ball, dist_eq_norm] at hxy
    calc ‖x n‖ = ‖(x - y) n + y n‖ := by simp
      _ ≤ ‖(x - y) n‖ + ‖y n‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + ‖y n‖ := add_le_add (norm_coe_le_norm (x - y) n) le_rfl
      _ ≤ ε / 4 + ε / 4 := (add_lt_add hxy (hN n hn y hy)).le
      _ = ε / 2 := by ring
  · refine TotallyBounded.isCompact_of_isComplete
      (TotallyBounded.closure ?_) isClosed_closure.isComplete
    refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hAbdd
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by positivity)
    let trunc (x : C₀(ℕ, 𝕜)) : C₀(ℕ, 𝕜) :=
      ZeroAtInftyContinuousMap.indicatorCLM 𝕜 (Finset.range N : Set ℕ) x
    let R_map : (Fin N → 𝕜) → C₀(ℕ, 𝕜) :=
      fun c ↦ ∑ i : Fin N, ZeroAtInftyContinuousMap.singleCLM 𝕜 i.val (c i)
    have hK_cpt : IsCompact (R_map '' Set.univ.pi fun _ ↦ Metric.closedBall (0 : 𝕜) (max C 0)) :=
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : 𝕜) (max C 0)).image
        (continuous_finsetSum _ fun i _ ↦
          (ZeroAtInftyContinuousMap.singleCLM 𝕜 i.val).continuous.comp (continuous_apply i))
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.1 hK_cpt.totallyBounded (ε / 2) (half_pos hε)
    refine ⟨t, ht_fin, fun x hxA ↦ ?_⟩
    have htrunc_mem :
        trunc x ∈ R_map '' Set.univ.pi fun _ ↦ Metric.closedBall (0 : 𝕜) (max C 0) :=
      ⟨fun i : Fin N ↦ x i.val, fun i _ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_coe_le_norm x i.val).trans ((hC x hxA).trans (le_max_left _ _)), by
        dsimp only [R_map, trunc]
        simp_rw [ZeroAtInftyContinuousMap.singleCLM_apply]
        rw [ZeroAtInftyContinuousMap.indicatorCLM_finset_apply,
          Fin.sum_univ_eq_sum_range (fun i ↦ ZeroAtInftyContinuousMap.single i (x i))]⟩
    obtain ⟨y, hy_t, hy_ball⟩ := Set.mem_iUnion₂.1 (ht_cov htrunc_mem)
    have hxt : ‖x - trunc x‖ ≤ ε / 3 := by
      refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun n ↦ ?_
      change ‖x n - (ZeroAtInftyContinuousMap.indicatorCLM 𝕜 (Finset.range N : Set ℕ) x) n‖ ≤ _
      rw [ZeroAtInftyContinuousMap.coe_indicatorCLM]
      by_cases hn : n < N
      · rw [Set.indicator_of_mem (Finset.mem_coe.2 (Finset.mem_range.2 hn)), sub_self, norm_zero]
        positivity
      · rw [Set.indicator_of_notMem (by simp [hn]), sub_zero]
        have hlt := hN n (Nat.le_of_not_lt hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsup_nonneg n)] at hlt
        exact (le_csSup (hbdd_coord n) ⟨x, hxA, rfl⟩).trans hlt.le
    rw [Metric.mem_ball] at hy_ball
    exact Set.mem_iUnion₂.2 ⟨y, hy_t, Metric.mem_ball.2 ((dist_triangle _ (trunc x) _).trans_lt
      (by rw [dist_eq_norm]; linarith))⟩
end CompactCriteriaLpC0

/-! ### 5. Nontrivial Witnesses and Separation Examples -/

namespace LocallyConvex
section Witnesses

private lemma summable_add_one_rpow_neg_two : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 : ℝ) :=
  ((Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 2)).comp_injective
    Nat.succ_injective).congr fun n ↦ by simp [Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1)]

private lemma not_summable_add_one_inv {f : ℕ → ℝ} (hf : ∀ n : ℕ, f n = ((n : ℝ) + 1)⁻¹) :
    ¬ Summable f := fun hsum ↦ Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1
  (hsum.congr fun n ↦ by simp [hf n, Nat.cast_add]))

/-- Nontrivial finite-dimensional witness on `EuclideanSpace ℝ (Fin 2)`: the space has the
Schur property, `id` is `(p, p)`-convergent for every `p`, and `n ↦ (n + 1)⁻¹ • single 0 1` is
weakly and strongly `2`-summable without being weakly `1`-summable. -/
theorem weakSequence_witness_euclidean_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ HasSchurProperty ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ p : ℝ≥0∞, (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap.IsQPConvergent
        p p) ∧
      (let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
        ((n : ℝ) + 1)⁻¹ • PiLp.single 2 (0 : Fin 2) (1 : ℝ)
      WeakSpace.IsWeaklyPSummable ℝ 2 x ∧ IsStronglyPSummable ℝ 2 x ∧
        ¬ WeakSpace.IsWeaklyPSummable ℝ 1 x) := by
  have : SeparatingDual ℝ (EuclideanSpace ℝ (Fin 2)) := inferInstance
  have : FiniteDimensional ℝ (WeakSpace ℝ (EuclideanSpace ℝ (Fin 2))) :=
    (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))).finiteDimensional
  have hle : Continuous ((toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))).symm :
      WeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)) :=
    (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))).symm.toLinearMap.continuous_of_finiteDimensional
  have hschur : HasSchurProperty ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x hx ↦ by simpa [Function.comp_def] using (hle.tendsto 0).comp hx⟩
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ ((n : ℝ) + 1)⁻¹ • PiLp.single 2 (0 : Fin 2) 1
  have hx2 : IsStronglyPSummable ℝ 2 x := by
    rw [isStronglyPSummable_iff_norm]
    refine lp.IsSeqInLpOrC0.of_ne_top (by norm_num) (memℓp_gen ?_)
    exact summable_add_one_rpow_neg_two.congr fun n ↦ by
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      simp [x, norm_smul, PiLp.norm_single, abs_of_pos hpos, Real.rpow_neg hpos.le]
  have hx_not1 : ¬ WeakSpace.IsWeaklyPSummable ℝ 1 x := fun h1 ↦ by
    let φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        cont := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0 }
    have hsum : Summable fun n : ℕ ↦ ‖φ (x n)‖ := by
      simpa using ((lp.isSeqInLpOrC0_of_ne_top ENNReal.one_ne_top).1 (h1 φ)).summable
    have hsingle : φ (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) = 1 :=
      PiLp.single_eq_same (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0 1
    exact not_summable_add_one_inv (fun n ↦ by
      have hval : φ (x n) = ((n : ℝ) + 1)⁻¹ := by
        rw [show x n = ((n : ℝ) + 1)⁻¹ • PiLp.single 2 (0 : Fin 2) (1 : ℝ) from rfl,
          map_smul, hsingle, smul_eq_mul, mul_one]
      rw [hval, Real.norm_of_nonneg (by positivity)]) hsum
  exact ⟨inferInstance, hschur,
    fun p ↦ (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin 2))).isQPConvergent_of_finiteDimensional_range p,
    ⟨hx2.isWeaklyPSummable, hx2, hx_not1⟩⟩

/-- Nontrivial infinite-dimensional separation witnesses on `lp (fun _ : ℕ ↦ ℝ) 2` and
`WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
theorem weakSequence_witness_lp_two :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
      WeakSpace.IsWeaklyPSummable ℝ 2 e ∧ ¬ IsStronglyPSummable ℝ ∞ e ∧
        ¬ HasSchurProperty ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        ¬ (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).toLinearMap.IsQPConvergent ∞ 2 ∧
        WeakSpace.IsWeaklyPAngelic ℝ ∞ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        ¬ WeakSpace.IsWeaklySeqPAngelic ℝ 1 (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        ¬ Continuous ((toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm :
          WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) → lp (fun _ : ℕ ↦ ℝ) 2) ∧
        (∀ {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
          (T : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] L),
          FiniteDimensional ℝ (LinearMap.range T.toLinearMap)) ∧
        ¬ IsCompact (closure (Set.range e))) := by
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨⟨lp.single 2 (0 : ℕ) (1 : ℝ), 0, fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h)⟩⟩
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he2 : WeakSpace.IsWeaklyPSummable ℝ 2 e := fun φ ↦
    lp.IsSeqInLpOrC0.of_ne_top (by norm_num) (memℓp_gen' (C := ‖φ‖ ^ (2 : ℝ)) fun s ↦ by
      simpa only [ENNReal.toReal_ofNat] using
        ContinuousLinearMap.sum_norm_lp_single_rpow_le (p := 2) (q := 2) (by norm_num) φ s)
  have he_not_strong : ¬ IsStronglyPSummable ℝ ∞ e := fun h ↦ by
    rw [isStronglyPSummable_iff_norm, lp.isSeqInLpOrC0_top_iff] at h
    have h1 : (fun n : ℕ ↦ ‖e n‖) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by
      simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    exact one_ne_zero (tendsto_const_nhds_iff.1 (h1 ▸ h))
  have hnot_schur : ¬ HasSchurProperty ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun h ↦
    he_not_strong (isStronglyPSummable_top_iff.2 (h.tendsto_zero_of_tendsto_toWeakSpace e
      (WeakSpace.isWeaklyPSummable_top_iff.1 (he2.mono le_top))))
  have hnot_seq1 : ¬ WeakSpace.IsWeaklySeqPAngelic ℝ 1 (lp (fun _ : ℕ ↦ ℝ) 2) := fun h ↦ by
    obtain ⟨φ, hφ, hφ1⟩ := h.exists_subseq_isWeaklyPConvergent e 0
      (WeakSpace.isWeaklyPSummable_top_iff.1 (he2.mono le_top))
    classical
    let F : ℕ → ℝ := fun n ↦ if h : ∃ k, φ k = n then ((h.choose : ℝ) + 1)⁻¹ else 0
    have hF_eval (k : ℕ) : F (φ k) = ((k : ℝ) + 1)⁻¹ := by
      have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩; simp [F, hex, hφ.injective hex.choose_spec]
    have hF_mem : Memℓp F 2 := memℓp_gen ((hφ.injective.summable_iff fun n hn ↦ by
      have hnex : ¬ ∃ k, φ k = n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk⟩; simp [F, hnex]).1
      (summable_add_one_rpow_neg_two.congr fun k ↦ by
        have hpos : 0 < (k : ℝ) + 1 := by positivity
        dsimp only [Function.comp_apply]
        rw [hF_eval, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), ← Real.rpow_neg_one,
          ← Real.rpow_mul hpos.le]; norm_num))
    let ψ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := lp.dualEquiv ℝ ℕ 2 2 (by norm_num) ⟨F, hF_mem⟩
    have hm : Memℓp (fun k ↦ ψ (e (φ k))) 1 := by
      simpa only [Function.comp_apply, sub_zero, ← lp.isSeqInLpOrC0_of_ne_top ENNReal.one_ne_top]
        using hφ1 ψ
    have hψ_sum : Summable fun k : ℕ ↦ ‖ψ (e (φ k))‖ := by
      simpa only [ENNReal.toReal_one, Real.rpow_one] using hm.summable (by norm_num)
    exact not_summable_add_one_inv (fun k ↦ by
      have hval : ψ (e (φ k)) = ((k : ℝ) + 1)⁻¹ := by
        change lp.dualEquiv ℝ ℕ 2 2 (by norm_num) ⟨F, hF_mem⟩ (lp.single 2 (φ k) 1) = _
        rw [lp.dualEquiv_apply_single, mul_one]; exact hF_eval k
      rw [hval, Real.norm_of_nonneg (by positivity)]) hψ_sum
  have hnot_cont : ¬ Continuous ((toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm :
      WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) → lp (fun _ : ℕ ↦ ℝ) 2) := fun hcont ↦ by
    have htop := (ContinuousLinearMap.id ℝ
      (lp (fun _ : ℕ ↦ ℝ) 2)).finiteDimensional_range_of_le_weakSpace hcont
    rw [ContinuousLinearMap.coe_id, LinearMap.range_id] at htop
    have : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      (Submodule.topEquiv (R := ℝ) (M := lp (fun _ : ℕ ↦ ℝ) 2)).finiteDimensional
    exact Infinite.not_finite (lp.linearIndependent_single_one (𝕜 := ℝ) (ι := ℕ) (p := 2)).finite
  have hnot_cpt : ¬ IsCompact (closure (Set.range e)) := fun hcpt ↦ by
    have hAbdd : Bornology.IsBounded (Set.range e) :=
      isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨n, rfl⟩; simp [e, lp.norm_single]⟩
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 ((lp.isCompact_closure_iff_tendsto_tail (𝕜 := ℝ)
      (p := 2) (by norm_num) (Set.range_nonempty e) hAbdd).1 hcpt) (1 / 2) (by norm_num)
    have h1 : (1 : ℝ) ≤ sSup ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ∑' n : ℕ, ‖x (n + m)‖ ^ (2 : ℝ≥0∞).toReal) '' Set.range e) := by
      refine le_csSup ⟨1, ?_⟩ ⟨e m, ⟨m, rfl⟩, ?_⟩
      · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        have hsum : Summable fun n : ℕ ↦ ‖e k (n + m)‖ ^ (2 : ℝ≥0∞).toReal :=
          ((lp.memℓp (e k)).summable (by norm_num)).comp_injective (add_left_injective m)
        calc ∑' n : ℕ, ‖e k (n + m)‖ ^ (2 : ℝ≥0∞).toReal
            ≤ ∑' n : ℕ, ‖e k n‖ ^ (2 : ℝ≥0∞).toReal := hsum.tsum_le_tsum_of_inj
              (fun n ↦ n + m) (add_left_injective m) (fun _ _ ↦ by positivity)
              (fun _ ↦ le_rfl) ((lp.memℓp (e k)).summable (by norm_num))
          _ = 1 := by rw [(lp.hasSum_norm (by norm_num) (e k)).tsum_eq]; simp [e, lp.norm_single]
      · have he0 : (fun n : ℕ ↦ ‖e m (n + m)‖ ^ (2 : ℝ≥0∞).toReal) = Pi.single 0 (1 : ℝ) := by
          ext n; cases n <;> simp [e, lp.single_apply]
        dsimp only; rw [he0, tsum_pi_single]
    have h0 : 0 ≤ sSup ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ∑' n : ℕ, ‖x (n + m)‖ ^ (2 : ℝ≥0∞).toReal) '' Set.range e) :=
      Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ tsum_nonneg fun _ ↦ by positivity
    have hlt := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hlt; linarith
  exact ⟨hnt, he2, he_not_strong, hnot_schur, fun h ↦ he_not_strong (h e he2),
    WeakSpace.IsWeaklyPAngelic.of_angelicSpace_top, hnot_seq1, hnot_cont,
    fun T ↦ T.finiteDimensional_range_of_weakSpace, hnot_cpt⟩

/-- Nontrivial infinite-dimensional Schur witness on `lp (fun _ : ℕ ↦ ℝ) 1`. -/
theorem weakSequence_witness_lp_one :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) ∧ ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      HasSchurProperty ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).toLinearMap.IsQPConvergent ∞ ∞ := by
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) := ⟨⟨lp.single 1 (0 : ℕ) (1 : ℝ), 0, fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f 0) h)⟩⟩
  have hnf : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := fun _ ↦
    Infinite.not_finite (lp.linearIndependent_single_one (𝕜 := ℝ) (ι := ℕ) (p := 1)).finite
  have hschur : HasSchurProperty ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    ⟨fun x hx ↦ lp.tendsto_of_tendsto_toWeakSpace_one (by simpa only [map_zero] using hx)⟩
  exact ⟨hnt, hnf, hschur, fun x hx ↦ isStronglyPSummable_top_iff.2
    (hschur.tendsto_zero_of_tendsto_toWeakSpace x (WeakSpace.isWeaklyPSummable_top_iff.1 hx))⟩
end Witnesses
end LocallyConvex
