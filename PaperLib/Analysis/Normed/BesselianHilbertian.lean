module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Normed.Lp.Basis
public import TauCeti.Analysis.Normed.Lp.L2Norm
public import TauCeti.Analysis.Normed.Module.Bases.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Dual.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Dual.BoundedlyComplete
public import TauCeti.Analysis.Normed.Module.Bases.Reflexive
public import TauCeti.Analysis.Normed.Module.Bases.Subsequence
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Boundedly-Complete Duality and Besselian/Hilbertian Schauder Bases

This module develops boundedly-complete Schauder basis duality (Albiac–Kalton Theorem 3.2.10)
and Besselian/Hilbertian Schauder basis theory including Holub's duality theorem (Lemma 3.1):

1. **Boundedly-complete subsequences and Albiac–Kalton duality**:
   heredity of `IsBoundedlyComplete` to strictly increasing subsequences
   (`SchauderBasis.IsBoundedlyComplete.subsequence`), Hilbert-space automatic bounded
   completeness (`SchauderBasis.isBoundedlyComplete_of_hilbert`), and Albiac–Kalton
   Theorem 3.2.10 (`SchauderBasis.isBoundedlyComplete_tfae`) identifying bounded completeness of
   `b`, shrinkingness of `b.dualBasis`, and bijectivity (hence topological isomorphism) of the
   canonical evaluation map `X →L[ℝ] StrongDual ℝ (closure span b.coord)`.
2. **Besselian and Hilbertian Schauder bases and Holub's duality theorem**:
   `SchauderBasis.IsBesselian`, `SchauderBasis.IsHilbertian`, bounded `ℓ²` analysis/synthesis
   operators (`IsBesselian.analysisCLM`, `IsHilbertian.synthesisCLM`), isomorphism with `ℓ²`
   when both hold (`equivLpTwo`), and Holub's Lemma 3.1 (`isBesselian_iff_isHilbertian_dualBasis`,
   `isHilbertian_iff_isBesselian_dualBasis`, and full-dual versions for shrinking bases).
3. **Examples and counterexamples**:
   Besselian and Hilbertian properties of the standard basis on `ℓ²(ℕ, ℝ)`, non-existence of
   boundedly-complete bases and non-Besselianity on `C₀(ℕ, ℝ)`, and a Schauder basis of
   `ℓ²(ℕ, ℝ)` that is neither Besselian nor Hilbertian.

## Main declarations

- `SchauderBasis.IsBoundedlyComplete.subsequence`, `SchauderBasis.IsShrinking.subsequence`,
  `SchauderBasis.isBoundedlyComplete_of_hilbert`, `SchauderBasis.evalToDualBasisDual`,
  `SchauderBasis.isBoundedlyComplete_tfae`, `SchauderBasis.IsBoundedlyComplete.equivDualBasisDual`.
- `SchauderBasis.IsBesselian`, `SchauderBasis.IsHilbertian`,
  `SchauderBasis.IsBesselian.subsequence`, `SchauderBasis.IsHilbertian.subsequence`,
  `SchauderBasis.IsBesselian.analysisCLM`, `SchauderBasis.IsHilbertian.synthesisCLM`,
  `SchauderBasis.equivLpTwo`, `SchauderBasis.isBesselian_iff_isHilbertian_dualBasis`,
  `SchauderBasis.isHilbertian_iff_isBesselian_dualBasis`,
  `SchauderBasis.IsShrinking.isBesselian_iff_isHilbertian_dualBasis`,
  `SchauderBasis.IsShrinking.isHilbertian_iff_isBesselian_dualBasis`.
- `SchauderBasis.isBesselian_lp_two`, `SchauderBasis.isHilbertian_lp_two`,
  `SchauderBasis.not_isBoundedlyComplete_c0`, `SchauderBasis.not_isBesselian_c0`,
  `SchauderBasis.exists_lp_two_not_isBesselian_not_isHilbertian`.

## References

* Ewa M. Bednarczuk, Krzysztof W. Leśniewski, Krzysztof E. Rutkowski, *Abadie condition for
  infinite programming problems under Relaxed Constant Rank Constraint Qualification Plus*,
  arXiv:2112.07460 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

namespace SchauderBasis

/-! ### Part 1: Boundedly-Complete Subsequences and Albiac–Kalton Theorem 3.2.10 -/

section BoundedlyCompleteDuality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def zeroPad (u : ℕ → ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ := by
  classical
  exact if h : ∃ l, u l = k then a h.choose else 0

private lemma zeroPad_apply (u : ℕ → ℕ) (hu : StrictMono u) (a : ℕ → ℝ) (l : ℕ) :
    zeroPad u a (u l) = a l := by
  classical
  have h : ∃ j, u j = u l := ⟨l, rfl⟩
  simp only [zeroPad, h, ↓reduceDIte]
  exact congrArg a (hu.injective h.choose_spec)

private lemma zeroPad_zero (u : ℕ → ℕ) (a : ℕ → ℝ) (k : ℕ) (hk : ∀ l, u l ≠ k) :
    zeroPad u a k = 0 := by
  classical
  have h : ¬ ∃ l, u l = k := fun ⟨l, hl⟩ ↦ hk l hl
  simp only [zeroPad, h, ↓reduceDIte]

private lemma subsequence_zeroPad_partialSum_eq (b : SchauderBasis ℝ X) (u : ℕ → ℕ)
    (hu : StrictMono u) (a : ℕ → ℝ) (N : ℕ) :
    ∃ M : ℕ,
      ∑ k ∈ Finset.range N, zeroPad u a k • b k = ∑ l ∈ Finset.range M, a l • b (u l) := by
  classical
  let S := (Finset.range N).filter (fun l ↦ u l < N)
  refine ⟨S.card, ?_⟩
  have hS_eq : S = Finset.range S.card := by
    have hdown : ∀ m n, n ∈ S → m < n → m ∈ S := fun m n hn hmn ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact ⟨hmn.trans hn.1, (hu hmn).trans hn.2⟩
    have hsub : ∀ k, k ∈ S ↔ k < S.card := by
      have hlt_card : ∀ n ∈ S, n < S.card := fun n hn ↦ by
        have hsub_n : Finset.range (n + 1) ⊆ S := fun m hm ↦ by
          rw [Finset.mem_range] at hm
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
          · exact hdown m n hn hlt
          · exact hn
        have hle := Finset.card_le_card hsub_n
        rw [Finset.card_range] at hle
        omega
      intro k
      constructor
      · exact hlt_card k
      · intro hk
        by_contra hnot
        have hsub_k : S ⊆ Finset.range k := fun m hm ↦ by
          rw [Finset.mem_range]
          by_contra hge
          have hle : k ≤ m := le_of_not_gt hge
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact hnot (hdown k m hm hlt)
          · exact hnot hm
        have hle := Finset.card_le_card hsub_k
        rw [Finset.card_range] at hle
        omega
    ext k; simp [hsub]
  rw [← hS_eq]
  have hfilter : ∑ k ∈ Finset.range N, zeroPad u a k • b k =
      ∑ k ∈ (Finset.range N).filter (fun k ↦ ∃ l, u l = k), zeroPad u a k • b k := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
    simp only [Finset.mem_filter, hk, true_and] at hnot
    rw [zeroPad_zero u a k (fun l hl ↦ hnot ⟨l, hl⟩), zero_smul]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun l _ ↦ u l) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [S, Finset.mem_filter, Finset.mem_range] at hl
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hl.2, l, rfl⟩
  · intro l₁ _ l₂ _ h; exact hu.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkN, l, rfl⟩ := hk
    refine ⟨l, ?_, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_le_of_lt (hu.id_le l) hkN, hkN⟩
  · intro l _; rw [zeroPad_apply u hu]

/-- Every strictly increasing subsequence of a boundedly-complete Schauder basis is
boundedly complete. -/
theorem IsBoundedlyComplete.subsequence {b : SchauderBasis ℝ X} (hb : b.IsBoundedlyComplete)
    (u : ℕ → ℕ) (hu : StrictMono u) : (b.subsequence u hu).IsBoundedlyComplete := by
  rw [isBoundedlyComplete_iff] at hb ⊢
  intro a ⟨C, hC⟩
  have hsum_eq := subsequence_zeroPad_partialSum_eq b u hu a
  have hbdd : BddAbove (range fun N ↦ ‖∑ k ∈ Finset.range N, zeroPad u a k • b k‖) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨N, rfl⟩
    dsimp only
    obtain ⟨M, hM⟩ := hsum_eq N
    rw [hM]
    have hM_bound := hC (mem_range_self M)
    simpa only [← Submodule.norm_coe, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      coe_subsequence_apply] using hM_bound
  obtain ⟨x, hx⟩ := hb (zeroPad u a) hbdd
  have hx_mem : x ∈ (Submodule.span ℝ (range fun i ↦ b (u i))).topologicalClosure := by
    refine mem_closure_of_tendsto (b.tendsto_proj x) (Eventually.of_forall fun N ↦ ?_)
    rw [SetLike.mem_coe, proj_apply]
    simp only [hx]
    obtain ⟨M, hM⟩ := hsum_eq N
    rw [hM]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self l))
  refine ⟨⟨x, hx_mem⟩, fun l ↦ ?_⟩
  simp only [subsequence_coord_apply, hx, zeroPad_apply u hu a l]

/-- Every strictly increasing subsequence of a shrinking Schauder basis is shrinking. -/
theorem IsShrinking.subsequence {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {b : SchauderBasis 𝕜 E} (hb : b.IsShrinking) (u : ℕ → ℕ) (hu : StrictMono u) :
    (b.subsequence u hu).IsShrinking := by
  have _ : CompleteSpace
      (Submodule.span 𝕜 (range fun i ↦ b (u i))).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [isShrinking_iff_tendsto_comp_proj]
  intro f
  obtain ⟨g, hg⟩ := exists_extension_norm_eq
    (Submodule.span 𝕜 (range fun i ↦ b (u i))).topologicalClosure f
  have hg_tendsto : Tendsto (fun n ↦ g.comp (b.proj n)) atTop (𝓝 g) :=
    b.isShrinking_iff_tendsto_comp_proj.mp hb g
  have hsub : Tendsto (fun n ↦ g.comp (b.proj (u n))) atTop (𝓝 g) :=
    hg_tendsto.comp hu.tendsto_atTop
  let rest : StrongDual 𝕜 E →L[𝕜]
      StrongDual 𝕜 (Submodule.span 𝕜 (range fun i ↦ b (u i))).topologicalClosure :=
    ContinuousLinearMap.precomp 𝕜 (Submodule.subtypeL _)
  have hrest : Tendsto (fun n ↦ rest (g.comp (b.proj (u n)))) atTop (𝓝 (rest g)) :=
    (rest.continuous.tendsto g).comp hsub
  have hf_eq : rest g = f := by
    ext x
    exact hg.1 x
  have hproj_eq : ∀ n, rest (g.comp (b.proj (u n))) = f.comp ((b.subsequence u hu).proj n) := by
    intro n
    ext x
    change g (b.proj (u n) (x : E)) = f ((b.subsequence u hu).proj n x)
    rw [← b.coe_subsequence_proj u hu n x, hg.1]
  rw [hf_eq] at hrest
  exact hrest.congr hproj_eq

/-- Every Schauder basis of a real Hilbert space is boundedly complete (Albiac–Kalton
Corollary 3.2.11). -/
theorem isBoundedlyComplete_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : SchauderBasis ℝ H) :
    b.IsBoundedlyComplete :=
  b.isBoundedlyComplete_of_surjective_inclusionInDoubleDual
    (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace)

/-- The canonical evaluation map `X →L[ℝ] StrongDual ℝ (closure span b.coord)` sending `x` to
`f ↦ f x`. -/
def evalToDualBasisDual (b : SchauderBasis ℝ X) :
    X →L[ℝ] StrongDual ℝ (Submodule.span ℝ (range b.coord)).topologicalClosure :=
  (ContinuousLinearMap.precomp ℝ
    (Submodule.span ℝ (range b.coord)).topologicalClosure.subtypeL).comp
    (NormedSpace.inclusionInDoubleDual ℝ X)

/-- Definitional unfolding of `SchauderBasis.evalToDualBasisDual`. -/
theorem evalToDualBasisDual_def (b : SchauderBasis ℝ X) :
    b.evalToDualBasisDual =
      (ContinuousLinearMap.precomp ℝ
        (Submodule.span ℝ (range b.coord)).topologicalClosure.subtypeL).comp
        (NormedSpace.inclusionInDoubleDual ℝ X) := rfl

@[simp, grind =]
theorem evalToDualBasisDual_apply (b : SchauderBasis ℝ X) (x : X)
    (f : (Submodule.span ℝ (range b.coord)).topologicalClosure) :
    b.evalToDualBasisDual x f = (f : StrongDual ℝ X) x := rfl

theorem injective_evalToDualBasisDual (b : SchauderBasis ℝ X) :
    Injective b.evalToDualBasisDual := by
  intro x₁ x₂ h
  have hcoord : ∀ n, b.coord n x₁ = b.coord n x₂ := fun n ↦ by
    have hf : b.coord n ∈ (Submodule.span ℝ (range b.coord)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))
    exact DFunLike.congr_fun h ⟨b.coord n, hf⟩
  have h1 := b.expansion x₁
  have h2 := b.expansion x₂
  simp only [hcoord] at h1
  exact h1.unique h2

/-- **Albiac–Kalton Theorem 3.2.10**: for a Schauder basis `b` of a real Banach space `X`, the
following are equivalent:
1. `b` is boundedly complete;
2. the dual basic sequence `b.dualBasis` is shrinking;
3. the canonical evaluation map `b.evalToDualBasisDual : X →L[ℝ] (closure span b.coord)*` is
   bijective (hence a topological isomorphism). -/
theorem isBoundedlyComplete_tfae [CompleteSpace X] (b : SchauderBasis ℝ X) :
    List.TFAE
      [ b.IsBoundedlyComplete,
        b.dualBasis.IsShrinking,
        Bijective b.evalToDualBasisDual ] := by
  tfae_have 1 → 3 := fun hb ↦ by
    refine ⟨b.injective_evalToDualBasisDual, fun Φ ↦ ?_⟩
    have hbdd : BddAbove (range fun N ↦ ‖∑ i ∈ Finset.range N, Φ (b.dualBasis i) • b i‖) := by
      refine ⟨‖Φ‖ * b.nnNormProjBound, ?_⟩
      rintro _ ⟨N, rfl⟩
      apply NormedSpace.norm_le_dual_bound ℝ _ (by positivity)
      intro f
      have hf_mem : f.comp (b.proj N) ∈ (Submodule.span ℝ (range b.coord)).topologicalClosure :=
        Submodule.le_topologicalClosure _ (by
          rw [b.comp_proj_eq_sum]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
      have heq : f (∑ i ∈ Finset.range N, Φ (b.dualBasis i) • b i) =
          Φ ⟨f.comp (b.proj N), hf_mem⟩ := by
        have hsum_eq : (⟨f.comp (b.proj N), hf_mem⟩ :
            (Submodule.span ℝ (range b.coord)).topologicalClosure) =
            ∑ i ∈ Finset.range N, f (b i) • b.dualBasis i := by
          ext x
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_dualBasis_apply,
            b.comp_proj_eq_sum]
        rw [hsum_eq, map_sum]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      rw [heq]
      calc ‖Φ ⟨f.comp (b.proj N), hf_mem⟩‖
          ≤ ‖Φ‖ * ‖(⟨f.comp (b.proj N), hf_mem⟩ :
              (Submodule.span ℝ (range b.coord)).topologicalClosure)‖ := Φ.le_opNorm _
        _ = ‖Φ‖ * ‖f.comp (b.proj N)‖ := rfl
        _ ≤ ‖Φ‖ * (‖f‖ * b.nnNormProjBound) :=
            mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.opNorm_comp_le f (b.proj N)).trans
                (mul_le_mul_of_nonneg_left (b.norm_proj_le_nnNormProjBound N) (norm_nonneg f)))
              (norm_nonneg Φ)
        _ = (‖Φ‖ * b.nnNormProjBound) * ‖f‖ := by ring
    obtain ⟨x, hx⟩ := (b.isBoundedlyComplete_iff.mp hb) _ hbdd
    refine ⟨x, ?_⟩
    apply ContinuousLinearMap.ext_on b.dualBasis.dense_span
    rintro _ ⟨i, rfl⟩
    simpa [evalToDualBasisDual_apply, coe_dualBasis_apply] using hx i
  tfae_have 3 → 2 := fun hbij ↦ by
    rw [isShrinking_iff, Submodule.eq_top_iff']
    intro Φ
    obtain ⟨x, rfl⟩ := hbij.2 Φ
    have ht : Tendsto (fun N ↦ b.evalToDualBasisDual (b.proj N x)) atTop
        (𝓝 (b.evalToDualBasisDual x)) :=
      (b.evalToDualBasisDual.continuous.tendsto x).comp (b.tendsto_proj x)
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht
      (Eventually.of_forall fun N ↦ ?_)
    have heq : b.evalToDualBasisDual (b.proj N x) =
        ∑ i ∈ Finset.range N, b.coord i x • b.dualBasis.coord i := by
      ext f
      simp only [evalToDualBasisDual_apply, proj_apply, map_sum, map_smul,
        FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, dualBasis_coord_apply]
    rw [heq]
    exact Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
  tfae_have 2 → 1 := fun hsh ↦ by
    rw [isBoundedlyComplete_iff]
    intro a ⟨C, hC⟩
    have hbound : ∀ N, ‖∑ i ∈ Finset.range N, a i • b i‖ ≤ C := fun N ↦ hC (mem_range_self N)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
    have h_exists_lim : ∀ f : (Submodule.span ℝ (range b.coord)).topologicalClosure,
        ∃ y : ℝ, Tendsto (fun N ↦ (f : StrongDual ℝ X) (∑ i ∈ Finset.range N, a i • b i))
          atTop (𝓝 y) := by
      intro f
      have hcauchy : CauchySeq
          (fun N ↦ (f : StrongDual ℝ X) (∑ i ∈ Finset.range N, a i • b i)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have hdense : Tendsto (fun N ↦ b.dualBasis.proj N f) atTop (𝓝 f) :=
          b.dualBasis.tendsto_proj f
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hdense)
          (ε / (4 * (C + 1))) (by positivity)
        refine ⟨K, fun m hm n hn ↦ ?_⟩
        set s : ℕ → X := fun k ↦ ∑ i ∈ Finset.range k, a i • b i
        have hproj_eq : (b.dualBasis.proj K f : StrongDual ℝ X) (s m) =
            (b.dualBasis.proj K f : StrongDual ℝ X) (s n) := by
          rw [b.coe_dualBasis_proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
          congr 1
          rw [proj_apply, proj_apply]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i ∈ Finset.range m :=
            Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hm)
          have hin : i ∈ Finset.range n :=
            Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hn)
          rw [b.coord_sum a him, b.coord_sum a hin]
        rw [Real.dist_eq]
        have hdiff : (f : StrongDual ℝ X) (s m) - (f : StrongDual ℝ X) (s n) =
            ((f - b.dualBasis.proj K f : (Submodule.span ℝ (range b.coord)).topologicalClosure) :
              StrongDual ℝ X) (s m) -
            ((f - b.dualBasis.proj K f : (Submodule.span ℝ (range b.coord)).topologicalClosure) :
              StrongDual ℝ X) (s n) := by
          simp only [AddSubgroupClass.coe_sub, sub_apply]
          linarith
        rw [hdiff]
        have hnormK : ‖(f - b.dualBasis.proj K f :
            (Submodule.span ℝ (range b.coord)).topologicalClosure)‖ < ε / (4 * (C + 1)) := by
          simpa [dist_eq_norm, norm_sub_rev] using hK K le_rfl
        have h1 : |((f - b.dualBasis.proj K f :
            (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s m)| ≤
            ‖f - b.dualBasis.proj K f‖ * ‖s m‖ :=
          (f - b.dualBasis.proj K f : StrongDual ℝ X).le_opNorm _
        have h2 : |((f - b.dualBasis.proj K f :
            (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s n)| ≤
            ‖f - b.dualBasis.proj K f‖ * ‖s n‖ :=
          (f - b.dualBasis.proj K f : StrongDual ℝ X).le_opNorm _
        calc |((f - b.dualBasis.proj K f :
              (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s m) -
              ((f - b.dualBasis.proj K f :
              (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s n)|
            ≤ |((f - b.dualBasis.proj K f :
              (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s m)| +
              |((f - b.dualBasis.proj K f :
              (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s n)| :=
              abs_sub _ _
          _ ≤ ‖f - b.dualBasis.proj K f‖ * ‖s m‖ + ‖f - b.dualBasis.proj K f‖ * ‖s n‖ :=
              add_le_add h1 h2
          _ ≤ ‖f - b.dualBasis.proj K f‖ * C + ‖f - b.dualBasis.proj K f‖ * C :=
              add_le_add (mul_le_mul_of_nonneg_left (hbound m) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg _))
          _ = 2 * C * ‖f - b.dualBasis.proj K f‖ := by ring
          _ ≤ 2 * (C + 1) * ‖f - b.dualBasis.proj K f‖ := by
              nlinarith [norm_nonneg (f - b.dualBasis.proj K f)]
          _ < 2 * (C + 1) * (ε / (4 * (C + 1))) :=
              mul_lt_mul_of_pos_left hnormK (by positivity)
          _ = ε / 2 := by field_simp; ring
          _ < ε := half_lt_self hε
      exact cauchySeq_tendsto_of_complete hcauchy
    choose Φfun hΦlim using h_exists_lim
    let Φ : StrongDual ℝ (Submodule.span ℝ (range b.coord)).topologicalClosure :=
      LinearMap.mkContinuous
        { toFun := Φfun
          map_add' := fun f g ↦ tendsto_nhds_unique (hΦlim (f + g))
            (((hΦlim f).add (hΦlim g)).congr fun N ↦ rfl)
          map_smul' := fun c f ↦ tendsto_nhds_unique (hΦlim (c • f))
            (((hΦlim f).const_mul c).congr fun N ↦ rfl) }
        C (fun f ↦ by
          refine le_of_tendsto (hΦlim f).norm (Eventually.of_forall fun N ↦ ?_)
          calc ‖(f : StrongDual ℝ X) (∑ i ∈ Finset.range N, a i • b i)‖
              ≤ ‖(f : StrongDual ℝ X)‖ * ‖∑ i ∈ Finset.range N, a i • b i‖ :=
                (f : StrongDual ℝ X).le_opNorm _
            _ ≤ ‖f‖ * C := mul_le_mul_of_nonneg_left (hbound N) (norm_nonneg _)
            _ = C * ‖f‖ := mul_comm _ _)
    have hΦ_basis : ∀ i, Φ (b.dualBasis i) = a i := fun i ↦ by
      refine tendsto_nhds_unique (hΦlim (b.dualBasis i)) ?_
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨i + 1, fun N hN ↦ ?_⟩)
      change a i = (b.dualBasis i : StrongDual ℝ X) (∑ j ∈ Finset.range N, a j • b j)
      rw [b.coe_dualBasis_apply]
      exact (b.coord_sum a (Finset.mem_range.2 (Nat.lt_of_succ_le hN))).symm
    have hΦ_exp :
        Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i • b.dualBasis.coord i) atTop (𝓝 Φ) := by
      have h := hsh.dualBasis.tendsto_proj Φ
      simp only [proj_apply, IsShrinking.dualBasis_apply, IsShrinking.dualBasis_coord_apply,
        hΦ_basis] at h
      exact h
    have h_eval_lower : ∀ y : X, ‖y‖ ≤ b.nnNormProjBound * ‖b.evalToDualBasisDual y‖ := fun y ↦ by
      apply NormedSpace.norm_le_dual_bound ℝ _ (by positivity)
      intro f
      have ht : Tendsto (fun N ↦ f (b.proj N y)) atTop (𝓝 (f y)) :=
        (f.continuous.tendsto y).comp (b.tendsto_proj y)
      refine le_of_tendsto ht.norm (Eventually.of_forall fun N ↦ ?_)
      have hf_mem : f.comp (b.proj N) ∈ (Submodule.span ℝ (range b.coord)).topologicalClosure :=
        Submodule.le_topologicalClosure _ (by
          rw [b.comp_proj_eq_sum]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
      have heq : f (b.proj N y) = b.evalToDualBasisDual y ⟨f.comp (b.proj N), hf_mem⟩ := rfl
      rw [heq]
      calc ‖b.evalToDualBasisDual y ⟨f.comp (b.proj N), hf_mem⟩‖
          ≤ ‖b.evalToDualBasisDual y‖ * ‖f.comp (b.proj N)‖ :=
            (b.evalToDualBasisDual y).le_opNorm _
        _ ≤ ‖b.evalToDualBasisDual y‖ * (‖f‖ * b.nnNormProjBound) :=
            mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.opNorm_comp_le f (b.proj N)).trans
                (mul_le_mul_of_nonneg_left (b.norm_proj_le_nnNormProjBound N) (norm_nonneg f)))
              (norm_nonneg _)
        _ = (b.nnNormProjBound * ‖b.evalToDualBasisDual y‖) * ‖f‖ := by ring
    have hs_cauchy : CauchySeq (fun N ↦ ∑ i ∈ Finset.range N, a i • b i) := by
      have hΦ_cauchy := hΦ_exp.cauchySeq
      rw [Metric.cauchySeq_iff] at hΦ_cauchy ⊢
      intro ε hε
      have hK_pos : (0 : ℝ) < (b.nnNormProjBound : ℝ) + 1 := by positivity
      obtain ⟨N₀, hN₀⟩ := hΦ_cauchy (ε / ((b.nnNormProjBound : ℝ) + 1)) (by positivity)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have heval_sum : ∀ k, b.evalToDualBasisDual (∑ i ∈ Finset.range k, a i • b i) =
          ∑ i ∈ Finset.range k, a i • b.dualBasis.coord i := fun k ↦ by
        ext f; simp [evalToDualBasisDual_apply]
      have hle := h_eval_lower ((∑ i ∈ Finset.range m, a i • b i) - ∑ i ∈ Finset.range n, a i • b i)
      rw [map_sub, heval_sum, heval_sum] at hle
      have hdist : ‖(∑ i ∈ Finset.range m, a i • b.dualBasis.coord i) -
          ∑ i ∈ Finset.range n, a i • b.dualBasis.coord i‖ < ε / ((b.nnNormProjBound : ℝ) + 1) := by
        simpa [dist_eq_norm] using hN₀ m hm n hn
      calc ‖(∑ i ∈ Finset.range m, a i • b i) - ∑ i ∈ Finset.range n, a i • b i‖
          ≤ b.nnNormProjBound * ‖(∑ i ∈ Finset.range m, a i • b.dualBasis.coord i) -
              ∑ i ∈ Finset.range n, a i • b.dualBasis.coord i‖ := hle
        _ ≤ ((b.nnNormProjBound : ℝ) + 1) * ‖(∑ i ∈ Finset.range m, a i • b.dualBasis.coord i) -
              ∑ i ∈ Finset.range n, a i • b.dualBasis.coord i‖ := by
            nlinarith [norm_nonneg ((∑ i ∈ Finset.range m, a i • b.dualBasis.coord i) -
              ∑ i ∈ Finset.range n, a i • b.dualBasis.coord i)]
        _ < ((b.nnNormProjBound : ℝ) + 1) * (ε / ((b.nnNormProjBound : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hdist hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hs_cauchy
    have hhs : HasSum (fun i ↦ a i • b i) x (SummationFilter.conditional ℕ) := by
      rwa [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact ⟨x, fun i ↦
      b.coord_eq_of_hasSum hhs i (SummationFilter.support_eq_univ (.conditional ℕ) ▸ trivial)⟩
  tfae_finish

/-- For a boundedly-complete Schauder basis `b` of a real Banach space `X`, `b.evalToDualBasisDual`
upgrades to a topological isomorphism `X ≃L[ℝ] StrongDual ℝ (closure span b.coord)`. -/
def IsBoundedlyComplete.equivDualBasisDual [CompleteSpace X] {b : SchauderBasis ℝ X}
    (hb : b.IsBoundedlyComplete) :
    X ≃L[ℝ] StrongDual ℝ (Submodule.span ℝ (range b.coord)).topologicalClosure :=
  let hbij : Bijective b.evalToDualBasisDual := (b.isBoundedlyComplete_tfae.out 1 3).mp hb
  ContinuousLinearEquiv.ofBijective b.evalToDualBasisDual
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

@[simp]
theorem IsBoundedlyComplete.equivDualBasisDual_apply [CompleteSpace X] {b : SchauderBasis ℝ X}
    (hb : b.IsBoundedlyComplete) (x : X)
    (f : (Submodule.span ℝ (range b.coord)).topologicalClosure) :
    hb.equivDualBasisDual x f = (f : StrongDual ℝ X) x := rfl

end BoundedlyCompleteDuality

/-! ### Part 2: Besselian and Hilbertian Schauder Bases and Holub's Duality Lemma -/

section BesselianHilbertian

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real Schauder basis `b` is **Besselian** if the coordinate sequence of every `x : X` is
square-summable (equivalently, whenever `∑ n, a n • b n` converges conditionally, `∑ n, (a n)^2`
converges). -/
def IsBesselian (b : SchauderBasis ℝ X) : Prop :=
  ∀ x : X, Summable fun n ↦ (b.coord n x) ^ 2

/-- Definitional unfolding of `SchauderBasis.IsBesselian`. -/
theorem isBesselian_def (b : SchauderBasis ℝ X) :
    b.IsBesselian = (∀ x : X, Summable fun n ↦ (b.coord n x) ^ 2) := rfl

theorem isBesselian_iff (b : SchauderBasis ℝ X) :
    b.IsBesselian ↔ ∀ x : X, Summable fun n ↦ (b.coord n x) ^ 2 := Iff.rfl

/-- Series-convergence characterization of `SchauderBasis.IsBesselian` (Singer, Definition 11.1). -/
theorem isBesselian_iff_forall_hasSum (b : SchauderBasis ℝ X) :
    b.IsBesselian ↔
      ∀ (a : ℕ → ℝ) (x : X),
        HasSum (fun n ↦ a n • b n) x (SummationFilter.conditional ℕ) →
        Summable fun n ↦ (a n) ^ 2 := by
  constructor
  · intro hb a x hx
    have hcoord : ∀ n, a n = b.coord n x := fun n ↦
      (b.coord_eq_of_hasSum hx n (SummationFilter.support_eq_univ (.conditional ℕ) ▸ trivial)).symm
    simpa only [hcoord] using hb x
  · intro h x
    exact h (fun n ↦ b.coord n x) x (b.expansion x)

/-- A real Schauder basis `b` is **Hilbertian** if for every square-summable scalar sequence
`a : ℕ → ℝ`, the series `∑ n, a n • b n` converges conditionally in `X`. -/
def IsHilbertian (b : SchauderBasis ℝ X) : Prop :=
  ∀ a : ℕ → ℝ, Summable (fun n ↦ (a n) ^ 2) →
    ∃ x : X, HasSum (fun n ↦ a n • b n) x (SummationFilter.conditional ℕ)

/-- Definitional unfolding of `SchauderBasis.IsHilbertian`. -/
theorem isHilbertian_def (b : SchauderBasis ℝ X) :
    b.IsHilbertian =
      (∀ a : ℕ → ℝ, Summable (fun n ↦ (a n) ^ 2) →
        ∃ x : X, HasSum (fun n ↦ a n • b n) x (SummationFilter.conditional ℕ)) := rfl

theorem isHilbertian_iff (b : SchauderBasis ℝ X) :
    b.IsHilbertian ↔
      ∀ a : ℕ → ℝ, Summable (fun n ↦ (a n) ^ 2) →
        ∃ x : X, HasSum (fun n ↦ a n • b n) x (SummationFilter.conditional ℕ) := Iff.rfl

/-- Coordinate characterization of `SchauderBasis.IsHilbertian`. -/
theorem isHilbertian_iff_forall_exists_coord (b : SchauderBasis ℝ X) :
    b.IsHilbertian ↔
      ∀ a : ℕ → ℝ, Summable (fun n ↦ (a n) ^ 2) → ∃ x : X, ∀ n, b.coord n x = a n := by
  constructor
  · intro hb a ha
    obtain ⟨x, hx⟩ := hb a ha
    exact ⟨x, fun n ↦
      b.coord_eq_of_hasSum hx n (SummationFilter.support_eq_univ (.conditional ℕ) ▸ trivial)⟩
  · intro h a ha
    obtain ⟨x, hx⟩ := h a ha
    exact ⟨x, by simpa only [hx] using b.expansion x⟩

/-- Every strictly increasing subsequence of a Besselian Schauder basis is Besselian. -/
theorem IsBesselian.subsequence {b : SchauderBasis ℝ X} (hb : b.IsBesselian)
    (u : ℕ → ℕ) (hu : StrictMono u) : (b.subsequence u hu).IsBesselian := fun x ↦ by
  simp only [subsequence_coord_apply]
  exact (hb (x : X)).comp_injective hu.injective

/-- Every strictly increasing subsequence of a Hilbertian Schauder basis is Hilbertian. -/
theorem IsHilbertian.subsequence {b : SchauderBasis ℝ X} (hb : b.IsHilbertian)
    (u : ℕ → ℕ) (hu : StrictMono u) : (b.subsequence u hu).IsHilbertian := by
  classical
  rw [isHilbertian_iff_forall_exists_coord]
  intro a ha
  have hzero : Summable fun k ↦ (zeroPad u a k) ^ 2 := by
    refine summable_of_sum_le (c := ∑' l, (a l) ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    let s' : Finset ℕ := (s.filter (fun k ↦ ∃ l, u l = k)).image
      fun k ↦ if h : ∃ l, u l = k then h.choose else 0
    calc ∑ k ∈ s, (zeroPad u a k) ^ 2
        = ∑ k ∈ s.filter (fun k ↦ ∃ l, u l = k), (zeroPad u a k) ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
          simp only [Finset.mem_filter, hk, true_and] at hnot
          rw [zeroPad_zero u a k (fun l hl ↦ hnot ⟨l, hl⟩), sq, mul_zero]
      _ = ∑ l ∈ s', (a l) ^ 2 := by
          symm
          refine Finset.sum_bij (fun l _ ↦ u l) ?_ ?_ ?_ ?_
          · intro l hl
            simp only [s', Finset.mem_image, Finset.mem_filter] at hl
            rcases hl with ⟨k, ⟨hks, hk⟩, hkl⟩
            have heq : u l = k := by
              rw [← hkl]
              simp only [hk, ↓reduceDIte]
              exact hk.choose_spec
            exact Finset.mem_filter.mpr ⟨heq ▸ hks, l, rfl⟩
          · intro l₁ _ l₂ _ h; exact hu.injective h
          · intro k hk
            simp only [Finset.mem_filter] at hk
            obtain ⟨hks, l, rfl⟩ := hk
            refine ⟨l, Finset.mem_image.mpr ⟨u l, Finset.mem_filter.mpr ⟨hks, l, rfl⟩, ?_⟩, rfl⟩
            have hex : ∃ j, u j = u l := ⟨l, rfl⟩
            simp only [hex, ↓reduceDIte]
            exact hu.injective hex.choose_spec
          · intro l _; rw [zeroPad_apply u hu]
      _ ≤ ∑' l, (a l) ^ 2 := ha.sum_le_tsum s' fun _ _ ↦ sq_nonneg _
  obtain ⟨x, hx⟩ := hb (zeroPad u a) hzero
  have hcoord_x : ∀ k, b.coord k x = zeroPad u a k := fun k ↦
    b.coord_eq_of_hasSum hx k (SummationFilter.support_eq_univ (.conditional ℕ) ▸ trivial)
  have hsum_eq := subsequence_zeroPad_partialSum_eq b u hu a
  have hx_mem : x ∈ (Submodule.span ℝ (range fun i ↦ b (u i))).topologicalClosure := by
    refine mem_closure_of_tendsto (b.tendsto_proj x) (Eventually.of_forall fun N ↦ ?_)
    rw [SetLike.mem_coe, proj_apply]
    simp only [hcoord_x]
    obtain ⟨M, hM⟩ := hsum_eq N
    rw [hM]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self l))
  refine ⟨⟨x, hx_mem⟩, fun l ↦ ?_⟩
  simp only [subsequence_coord_apply, hcoord_x, zeroPad_apply u hu]

section CompleteBesselianHilbertian

variable [CompleteSpace X]

/-- Bounded `ℓ²` analysis operator `X →L[ℝ] ℓ²(ℕ, ℝ)` of a Besselian Schauder basis on a real
Banach space, obtained by the Closed Graph Theorem. -/
def IsBesselian.analysisCLM {b : SchauderBasis ℝ X} (hb : b.IsBesselian) :
    X →L[ℝ] ℓ^2(ℕ, ℝ) := by
  let Tlin : X →ₗ[ℝ] ℓ^2(ℕ, ℝ) :=
    { toFun := fun x ↦ ⟨fun n ↦ b.coord n x, TauCeti.memℓp_two_iff_summable_sq.mpr (hb x)⟩
      map_add' := fun x y ↦ by
        ext n; simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk, map_add]
      map_smul' := fun c x ↦ by
        ext n; simp only [FunLike.coe_smul, Pi.smul_apply, lp.coe_mk, map_smul, RingHom.id_apply] }
  have hgraph : IsClosed (Tlin.graph : Set (X × ℓ^2(ℕ, ℝ))) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u l hu hlim
    change l.2 = Tlin l.1
    ext n
    have ht1 : Tendsto (fun k ↦ b.coord n (u k).1) atTop (𝓝 (b.coord n l.1)) :=
      ((b.coord n).continuous.tendsto l.1).comp ((continuous_fst.tendsto l).comp hlim)
    have ht2 : Tendsto (fun k ↦ (u k).2 n) atTop (𝓝 (l.2 n)) :=
      ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.tendsto l.2).comp
        ((continuous_snd.tendsto l).comp hlim)
    have heq : ∀ k, (u k).2 n = b.coord n (u k).1 := fun k ↦ by
      have hk : (u k).2 = Tlin (u k).1 := hu k
      exact congrArg (fun y : ℓ^2(ℕ, ℝ) ↦ y n) hk
    exact tendsto_nhds_unique (ht2.congr heq) ht1
  exact ⟨Tlin, Tlin.continuous_of_isClosed_graph hgraph⟩

@[simp, grind =]
theorem IsBesselian.analysisCLM_apply {b : SchauderBasis ℝ X} (hb : b.IsBesselian)
    (x : X) (n : ℕ) : hb.analysisCLM x n = b.coord n x := rfl

/-- Bounded `ℓ²` synthesis operator `ℓ²(ℕ, ℝ) →L[ℝ] X` of a Hilbertian Schauder basis on a real
Banach space, obtained by the Closed Graph Theorem. -/
def IsHilbertian.synthesisCLM {b : SchauderBasis ℝ X} (hb : b.IsHilbertian) :
    ℓ^2(ℕ, ℝ) →L[ℝ] X := by
  have hsum : ∀ y : ℓ^2(ℕ, ℝ),
      ∃ x : X, HasSum (fun n ↦ y n • b n) x (SummationFilter.conditional ℕ) :=
    fun y ↦ hb y (TauCeti.memℓp_two_iff_summable_sq.mp y.memℓp)
  let Slin : ℓ^2(ℕ, ℝ) →ₗ[ℝ] X :=
    { toFun := fun y ↦ (hsum y).choose
      map_add' := fun y₁ y₂ ↦ (hsum (y₁ + y₂)).choose_spec.unique (by
        simpa [add_smul] using (hsum y₁).choose_spec.add (hsum y₂).choose_spec)
      map_smul' := fun c y ↦ (hsum (c • y)).choose_spec.unique (by
        simpa [mul_smul] using (hsum y).choose_spec.const_smul c) }
  have hcoord : ∀ (y : ℓ^2(ℕ, ℝ)) (n : ℕ), b.coord n (Slin y) = y n := fun y n ↦
    b.coord_eq_of_hasSum (hsum y).choose_spec n
      (SummationFilter.support_eq_univ (.conditional ℕ) ▸ trivial)
  have hgraph : IsClosed (Slin.graph : Set (ℓ^2(ℕ, ℝ) × X)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u l hu hlim
    change l.2 = Slin l.1
    have hEqCoord : ∀ n, b.coord n (Slin l.1) = b.coord n l.2 := fun n ↦ by
      rw [hcoord]
      have ht1 : Tendsto (fun k ↦ (u k).1 n) atTop (𝓝 (l.1 n)) :=
        ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.tendsto l.1).comp
          ((continuous_fst.tendsto l).comp hlim)
      have ht2 : Tendsto (fun k ↦ b.coord n (u k).2) atTop (𝓝 (b.coord n l.2)) :=
        ((b.coord n).continuous.tendsto l.2).comp ((continuous_snd.tendsto l).comp hlim)
      have heq : ∀ k, (u k).1 n = b.coord n (u k).2 := fun k ↦ by
        have hk : (u k).2 = Slin (u k).1 := hu k
        rw [hk, hcoord]
      exact tendsto_nhds_unique (ht1.congr heq) ht2
    have h1 := b.expansion (Slin l.1)
    have h2 := b.expansion l.2
    simp only [hEqCoord] at h1
    exact (h1.unique h2).symm
  exact ⟨Slin, Slin.continuous_of_isClosed_graph hgraph⟩

theorem IsHilbertian.hasSum_synthesisCLM {b : SchauderBasis ℝ X} (hb : b.IsHilbertian)
    (y : ℓ^2(ℕ, ℝ)) :
    HasSum (fun n ↦ y n • b n) (hb.synthesisCLM y) (SummationFilter.conditional ℕ) :=
  (hb y (TauCeti.memℓp_two_iff_summable_sq.mp y.memℓp)).choose_spec

@[simp, grind =]
theorem IsHilbertian.coord_synthesisCLM {b : SchauderBasis ℝ X} (hb : b.IsHilbertian)
    (y : ℓ^2(ℕ, ℝ)) (n : ℕ) : b.coord n (hb.synthesisCLM y) = y n :=
  b.coord_eq_of_hasSum (hb.hasSum_synthesisCLM y) n
    (SummationFilter.support_eq_univ (.conditional ℕ) ▸ trivial)

@[simp, grind =]
theorem IsHilbertian.synthesisCLM_single {b : SchauderBasis ℝ X} (hb : b.IsHilbertian) (n : ℕ) :
    hb.synthesisCLM (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1) = b n := by
  have h1 := hb.hasSum_synthesisCLM (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)
  have h2 : HasSum (fun k ↦ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 k) • b k) (b n)
      (SummationFilter.conditional ℕ) := by
    have : (fun k ↦ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 k) • b k) = Pi.single n (b n) := by
      ext k; by_cases hk : k = n <;> simp [lp.single_apply, hk]
    rw [this]
    exact (hasSum_pi_single n (b n)).mono_left SummationFilter.le_atTop
  exact h1.unique h2

/-- A Schauder basis of a real Banach space that is both Besselian and Hilbertian yields a
topological isomorphism `X ≃L[ℝ] ℓ²(ℕ, ℝ)` sending `b n` to the `n`-th unit vector. -/
def equivLpTwo {b : SchauderBasis ℝ X} (hB : b.IsBesselian) (hH : b.IsHilbertian) :
    X ≃L[ℝ] ℓ^2(ℕ, ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap hB.analysisCLM hH.synthesisCLM
    (by ext y n; simp)
    (by
      ext x
      have h1 := b.expansion (hH.synthesisCLM (hB.analysisCLM x))
      have h2 := b.expansion x
      simp only [hH.coord_synthesisCLM, hB.analysisCLM_apply] at h1
      exact h1.unique h2)

@[simp]
theorem equivLpTwo_apply {b : SchauderBasis ℝ X} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    (x : X) (n : ℕ) : equivLpTwo hB hH x n = b.coord n x := rfl

@[simp]
theorem equivLpTwo_symm_apply {b : SchauderBasis ℝ X} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    (y : ℓ^2(ℕ, ℝ)) : (equivLpTwo hB hH).symm y = hH.synthesisCLM y := rfl

private lemma summable_sq_eval_single_of_strongDual (ψ : StrongDual ℝ ℓ^2(ℕ, ℝ)) :
    Summable fun n : ℕ ↦ (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1)) ^ 2 := by
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := ‖ψ‖ ^ 2) fun N ↦ ?_
  let v : ℓ^2(ℕ, ℝ) :=
    ∑ i ∈ Finset.range N, ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1) •
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1
  have hv_eval : ψ v = ∑ i ∈ Finset.range N, (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) ^ 2 := by
    simp only [v, map_sum, map_smul, smul_eq_mul, sq]
  have hv_norm :
      ‖v‖ = Real.sqrt (∑ i ∈ Finset.range N, (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) ^ 2) := by
    have hsum_single : v = ∑ i ∈ Finset.range N,
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsum_single]
    have h := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num)
      (fun i ↦ ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) (Finset.range N)
    have hpow : ‖∑ i ∈ Finset.range N,
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1))‖ ^ (2 : ℝ) =
        ∑ i ∈ Finset.range N, (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using h
    rw [Real.rpow_two] at hpow
    rw [← hpow, Real.sqrt_sq (norm_nonneg _)]
  have hle : ∑ i ∈ Finset.range N, (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) ^ 2 ≤ ‖ψ‖ * ‖v‖ := by
    rw [← hv_eval]
    exact (le_abs_self _).trans (ψ.le_opNorm v)
  rw [hv_norm] at hle
  by_cases h0 : ∑ i ∈ Finset.range N, (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) ^ 2 = 0
  · rw [h0]; positivity
  · have hpos : 0 < ∑ i ∈ Finset.range N, (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
    have hsq_pos :
        0 < Real.sqrt (∑ i ∈ Finset.range N, (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) ^ 2) :=
      Real.sqrt_pos.mpr hpos
    have hsqrt_le :
        Real.sqrt (∑ i ∈ Finset.range N, (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) ^ 2) ≤ ‖ψ‖ := by
      have hmul :
          Real.sqrt (∑ i ∈ Finset.range N, (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) ^ 2) *
          Real.sqrt (∑ i ∈ Finset.range N, (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) ^ 2) ≤
          ‖ψ‖ * Real.sqrt
            (∑ i ∈ Finset.range N, (ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) ^ 2) := by
        rwa [Real.mul_self_sqrt hpos.le]
      exact le_of_mul_le_mul_right hmul hsq_pos
    have hsq := sq_le_sq' (by linarith [norm_nonneg ψ]) hsqrt_le
    rwa [Real.sq_sqrt hpos.le] at hsq

/-- **Holub's Duality Lemma (part 1, Holub 1970/71, Lemma 3.1)**: a Schauder basis `b` of a real
Banach space `X` is Besselian if and only if its dual basic sequence `b.dualBasis` in `X*` is
Hilbertian. -/
theorem isBesselian_iff_isHilbertian_dualBasis (b : SchauderBasis ℝ X) :
    b.IsBesselian ↔ b.dualBasis.IsHilbertian := by
  constructor
  · intro hB a ha
    let aLp : ℓ^2(ℕ, ℝ) := ⟨a, TauCeti.memℓp_two_iff_summable_sq.mpr ha⟩
    let T := hB.analysisCLM
    let φ : StrongDual ℝ X :=
      ((InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) aLp) : StrongDual ℝ ℓ^2(ℕ, ℝ)).comp T
    have hφ_apply : ∀ x : X, φ x = ∑' n, a n * b.coord n x := fun x ↦ by
      change @inner ℝ ℓ^2(ℕ, ℝ) _ aLp (T x) = ∑' n, a n * b.coord n x
      rw [lp.inner_eq_tsum]
      congr 1; ext n; simp [aLp, T, mul_comm]
    have hφ_basis : ∀ n, φ (b n) = a n := fun n ↦ by
      rw [hφ_apply, tsum_eq_single n]
      · simp [b.ortho]
      · intro k hkn; simp [b.ortho, hkn.symm]
    have hφ_mem : φ ∈ (Submodule.span ℝ (range b.coord)).topologicalClosure := by
      rw [b.mem_closure_span_coord_iff, Metric.tendsto_atTop]
      intro ε hε
      let eLp := (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) (by norm_num)).toSchauderBasis
      have htail := eLp.tendsto_proj aLp
      rw [Metric.tendsto_atTop] at htail
      obtain ⟨N₀, hN₀⟩ := htail (ε / (‖T‖ + 1)) (by positivity)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      have hbound : ‖φ - φ.comp (b.proj N)‖ ≤ ‖aLp - eLp.proj N aLp‖ * ‖T‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        have hcoord_proj : ∀ n, b.coord n (b.proj N x) = if n < N then b.coord n x else 0 :=
            fun n ↦ by
          rw [proj_apply, map_sum]
          by_cases hn : n < N
          · rw [Finset.sum_eq_single n]
            · simp [b.ortho, hn]
            · intro k _ hkn; simp [b.ortho, hkn]
            · intro hn'; exact absurd (Finset.mem_range.mpr hn) hn'
          · simp only [hn, ↓reduceIte]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkn : k ≠ n := fun h ↦ hn (h ▸ Finset.mem_range.mp hk)
            simp [b.ortho, hkn]
        have hsub_lp : ∀ n, (aLp - eLp.proj N aLp) n = if n < N then 0 else a n := fun n ↦ by
          simp only [FunLike.coe_sub, Pi.sub_apply, eLp,
            UnconditionalSchauderBasis.toSchauderBasis_proj,
            lp.unconditionalBasis_proj_apply, Finset.mem_range]
          by_cases hn : n < N <;> simp [aLp, hn]
        have hsum_x : Summable (fun n ↦ a n * b.coord n x) := by
          have := lp.summable_inner (𝕜 := ℝ) aLp (T x)
          refine this.congr fun n ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial, aLp, T, IsBesselian.analysisCLM_apply,
            lp.coe_mk, mul_comm]
        have hsum_p : Summable (fun n ↦ a n * b.coord n (b.proj N x)) := by
          have := lp.summable_inner (𝕜 := ℝ) aLp (T (b.proj N x))
          refine this.congr fun n ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial, aLp, T, IsBesselian.analysisCLM_apply,
            lp.coe_mk, mul_comm]
        have heq : (φ - φ.comp (b.proj N)) x =
            @inner ℝ ℓ^2(ℕ, ℝ) _ (aLp - eLp.proj N aLp) (T x) := by
          have hsub_val : (φ - φ.comp (b.proj N)) x = φ x - φ (b.proj N x) := rfl
          rw [hsub_val, hφ_apply, hφ_apply, lp.inner_eq_tsum, ← hsum_x.tsum_sub hsum_p]
          congr 1; ext n
          simp only [hcoord_proj, hsub_lp, T, IsBesselian.analysisCLM_apply, RCLike.inner_apply,
            conj_trivial]
          by_cases hn : n < N <;> simp [hn, mul_comm]
        rw [heq]
        calc ‖@inner ℝ ℓ^2(ℕ, ℝ) _ (aLp - eLp.proj N aLp) (T x)‖
            ≤ ‖aLp - eLp.proj N aLp‖ * ‖T x‖ := norm_inner_le_norm _ _
          _ ≤ ‖aLp - eLp.proj N aLp‖ * (‖T‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)
          _ = ‖aLp - eLp.proj N aLp‖ * ‖T‖ * ‖x‖ := by ring
      have hdist : ‖aLp - eLp.proj N aLp‖ < ε / (‖T‖ + 1) := by
        simpa [dist_eq_norm, norm_sub_rev] using hN₀ N hN
      calc ‖φ - φ.comp (b.proj N)‖ ≤ ‖aLp - eLp.proj N aLp‖ * ‖T‖ := hbound
        _ ≤ ‖aLp - eLp.proj N aLp‖ * (‖T‖ + 1) := by nlinarith [norm_nonneg (aLp - eLp.proj N aLp)]
        _ < (ε / (‖T‖ + 1)) * (‖T‖ + 1) := mul_lt_mul_of_pos_right hdist (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    refine ⟨⟨φ, hφ_mem⟩, ?_⟩
    have hexp := b.dualBasis.expansion ⟨φ, hφ_mem⟩
    simpa only [dualBasis_coord_apply, hφ_basis] using hexp
  · intro hH x
    let S := hH.synthesisCLM
    let ψ : StrongDual ℝ ℓ^2(ℕ, ℝ) :=
      ((ContinuousLinearMap.apply ℝ ℝ x).comp (Submodule.subtypeL _)).comp S
    have hψ_single : ∀ n, ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1) = b.coord n x := fun n ↦ by
      simp [ψ, S, hH.synthesisCLM_single]
    simpa only [hψ_single] using summable_sq_eval_single_of_strongDual ψ

/-- **Holub's Duality Lemma (part 2, Holub 1970/71, Lemma 3.1)**: a Schauder basis `b` of a real
Banach space `X` is Hilbertian if and only if its dual basic sequence `b.dualBasis` in `X*` is
Besselian. -/
theorem isHilbertian_iff_isBesselian_dualBasis (b : SchauderBasis ℝ X) :
    b.IsHilbertian ↔ b.dualBasis.IsBesselian := by
  constructor
  · intro hH f
    let S := hH.synthesisCLM
    let ψ : StrongDual ℝ ℓ^2(ℕ, ℝ) := (f : StrongDual ℝ X).comp S
    have hψ_single : ∀ n, ψ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1) = b.dualBasis.coord n f :=
      fun n ↦ by simp [ψ, S, hH.synthesisCLM_single]
    simpa only [hψ_single] using summable_sq_eval_single_of_strongDual ψ
  · intro hB a ha
    let T := hB.analysisCLM
    have hcauchy : CauchySeq (fun N ↦ ∑ i ∈ Finset.range N, a i • b i) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hC : (0 : ℝ) < 2 * (b.nnNormProjBound : ℝ) * ‖T‖ + 1 := by positivity
      have ht := ha.hasSum.tendsto_sum_nat
      rw [Metric.tendsto_atTop] at ht
      obtain ⟨N₀, hN₀⟩ := ht ((ε / (2 * (b.nnNormProjBound : ℝ) * ‖T‖ + 1)) ^ 2 / 2) (by positivity)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      rw [dist_eq_norm, norm_sub_rev]
      have hdiff : (∑ i ∈ Finset.range n, a i • b i) - (∑ i ∈ Finset.range m, a i • b i) =
          ∑ i ∈ Finset.Ico m n, a i • b i := by
        rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
      rw [hdiff]
      have htail_sq : ∑ i ∈ Finset.Ico m n, (a i) ^ 2 <
          (ε / (2 * (b.nnNormProjBound : ℝ) * ‖T‖ + 1)) ^ 2 := by
        have htail : ∑ i ∈ Finset.Ico m n, a i ^ 2 =
            (∑ i ∈ Finset.range n, a i ^ 2) - (∑ i ∈ Finset.range m, a i ^ 2) := by
          rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
        rw [htail]
        have hdm : |∑ i ∈ Finset.range m, a i ^ 2 - ∑' i, a i ^ 2| <
            (ε / (2 * (b.nnNormProjBound : ℝ) * ‖T‖ + 1)) ^ 2 / 2 := by
          simpa [Real.dist_eq] using hN₀ m hm
        have hdn : |∑ i ∈ Finset.range n, a i ^ 2 - ∑' i, a i ^ 2| <
            (ε / (2 * (b.nnNormProjBound : ℝ) * ‖T‖ + 1)) ^ 2 / 2 := by
          simpa [Real.dist_eq] using hN₀ n hn
        linarith [(abs_lt.mp hdm).1, (abs_lt.mp hdn).2]
      have hnorm_le : ‖∑ i ∈ Finset.Ico m n, a i • b i‖ ≤
          2 * (b.nnNormProjBound : ℝ) * ‖T‖ * Real.sqrt (∑ i ∈ Finset.Ico m n, (a i) ^ 2) := by
        apply NormedSpace.norm_le_dual_bound ℝ _ (by positivity)
        intro g
        let Pdiff : X →L[ℝ] X := b.proj n - b.proj m
        have hPdiff_mem : g.comp Pdiff ∈ (Submodule.span ℝ (range b.coord)).topologicalClosure := by
          have heq : g.comp Pdiff = g.comp (b.proj n) - g.comp (b.proj m) := by
            ext x; simp [Pdiff]
          rw [heq]
          refine Submodule.sub_mem _ ?_ ?_
          · exact Submodule.le_topologicalClosure _ (by
              rw [b.comp_proj_eq_sum]
              exact Submodule.sum_mem _ fun i _ ↦
                Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
          · exact Submodule.le_topologicalClosure _ (by
              rw [b.comp_proj_eq_sum]
              exact Submodule.sum_mem _ fun i _ ↦
                Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
        let f : (Submodule.span ℝ (range b.coord)).topologicalClosure := ⟨g.comp Pdiff, hPdiff_mem⟩
        have hf_norm : ‖f‖ ≤ 2 * (b.nnNormProjBound : ℝ) * ‖g‖ := by
          change ‖g.comp Pdiff‖ ≤ 2 * (b.nnNormProjBound : ℝ) * ‖g‖
          have hPnorm : ‖Pdiff‖ ≤ 2 * (b.nnNormProjBound : ℝ) := by
            calc ‖b.proj n - b.proj m‖ ≤ ‖b.proj n‖ + ‖b.proj m‖ := norm_sub_le _ _
              _ ≤ b.nnNormProjBound + b.nnNormProjBound :=
                  add_le_add (b.norm_proj_le_nnNormProjBound n) (b.norm_proj_le_nnNormProjBound m)
              _ = 2 * b.nnNormProjBound := by ring
          calc ‖g.comp Pdiff‖ ≤ ‖g‖ * ‖Pdiff‖ := ContinuousLinearMap.opNorm_comp_le g Pdiff
            _ ≤ ‖g‖ * (2 * b.nnNormProjBound) :=
                mul_le_mul_of_nonneg_left hPnorm (norm_nonneg g)
            _ = 2 * b.nnNormProjBound * ‖g‖ := by ring
        have hfg : g (∑ i ∈ Finset.Ico m n, a i • b i) =
            ∑ i ∈ Finset.Ico m n, a i * (f : StrongDual ℝ X) (b i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          simp only [map_smul, smul_eq_mul, f, ContinuousLinearMap.comp_apply, Pdiff, sub_apply]
          have hpn : b.proj n (b i) = b i := by
            rw [proj_apply, Finset.sum_eq_single i]
            · simp [b.ortho]
            · intro k _ hki; simp [b.ortho, hki.symm]
            · intro hi'; exact absurd (Finset.mem_range.mpr hi.2) hi'
          have hpm : b.proj m (b i) = 0 := by
            rw [proj_apply]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hki : k ≠ i := fun h ↦ by
              have := Finset.mem_range.mp hk; omega
            simp [b.ortho, hki.symm]
          rw [hpn, hpm, sub_zero]
        rw [hfg, Real.norm_eq_abs]
        have hcs : |∑ i ∈ Finset.Ico m n, a i * (f : StrongDual ℝ X) (b i)| ≤
            Real.sqrt (∑ i ∈ Finset.Ico m n, (a i) ^ 2) *
              Real.sqrt (∑ i ∈ Finset.Ico m n, ((f : StrongDual ℝ X) (b i)) ^ 2) := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico m n) a
            (fun i ↦ (f : StrongDual ℝ X) (b i))
          have hsqrt := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsqrt
          exact hsqrt
        have hTf : Real.sqrt (∑ i ∈ Finset.Ico m n, ((f : StrongDual ℝ X) (b i)) ^ 2) ≤
            ‖T‖ * ‖f‖ := by
          have hTnorm : ‖T f‖ = Real.sqrt (∑' i, ((f : StrongDual ℝ X) (b i)) ^ 2) := by
            rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
            simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div,
              T, IsBesselian.analysisCLM_apply, dualBasis_coord_apply]
            rw [Real.sqrt_eq_rpow, one_div]
          have hsum_f : Summable (fun i ↦ ((f : StrongDual ℝ X) (b i)) ^ 2) := by
            simpa [dualBasis_coord_apply] using hB f
          calc Real.sqrt (∑ i ∈ Finset.Ico m n, ((f : StrongDual ℝ X) (b i)) ^ 2)
              ≤ Real.sqrt (∑' i, ((f : StrongDual ℝ X) (b i)) ^ 2) :=
                Real.sqrt_le_sqrt (hsum_f.sum_le_tsum (Finset.Ico m n) fun _ _ ↦ sq_nonneg _)
            _ = ‖T f‖ := hTnorm.symm
            _ ≤ ‖T‖ * ‖f‖ := T.le_opNorm f
        calc |∑ i ∈ Finset.Ico m n, a i * (f : StrongDual ℝ X) (b i)|
            ≤ Real.sqrt (∑ i ∈ Finset.Ico m n, a i ^ 2) * (‖T‖ * ‖f‖) :=
              hcs.trans (mul_le_mul_of_nonneg_left hTf (Real.sqrt_nonneg _))
          _ ≤ Real.sqrt (∑ i ∈ Finset.Ico m n, a i ^ 2) *
                (‖T‖ * (2 * b.nnNormProjBound * ‖g‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_norm (norm_nonneg T))
                (Real.sqrt_nonneg _)
          _ = 2 * b.nnNormProjBound * ‖T‖ * Real.sqrt (∑ i ∈ Finset.Ico m n, a i ^ 2) * ‖g‖ := by
              ring
      have hsqrt_lt : Real.sqrt (∑ i ∈ Finset.Ico m n, (a i) ^ 2) <
          ε / (2 * (b.nnNormProjBound : ℝ) * ‖T‖ + 1) := by
        calc Real.sqrt (∑ i ∈ Finset.Ico m n, (a i) ^ 2)
            < Real.sqrt ((ε / (2 * (b.nnNormProjBound : ℝ) * ‖T‖ + 1)) ^ 2) :=
              Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) htail_sq
          _ = ε / (2 * (b.nnNormProjBound : ℝ) * ‖T‖ + 1) := Real.sqrt_sq (by positivity)
      calc ‖∑ i ∈ Finset.Ico m n, a i • b i‖
          ≤ 2 * (b.nnNormProjBound : ℝ) * ‖T‖ * Real.sqrt (∑ i ∈ Finset.Ico m n, a i ^ 2) :=
            hnorm_le
        _ ≤ (2 * (b.nnNormProjBound : ℝ) * ‖T‖ + 1) *
              Real.sqrt (∑ i ∈ Finset.Ico m n, a i ^ 2) := by
            nlinarith [Real.sqrt_nonneg (∑ i ∈ Finset.Ico m n, a i ^ 2)]
        _ < (2 * (b.nnNormProjBound : ℝ) * ‖T‖ + 1) *
              (ε / (2 * (b.nnNormProjBound : ℝ) * ‖T‖ + 1)) :=
            mul_lt_mul_of_pos_left hsqrt_lt hC
        _ = ε := mul_div_cancel₀ ε hC.ne'
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨x, ?_⟩
    rwa [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]

/-- Holub's duality for the full dual basis of a shrinking Schauder basis (Besselian side). -/
theorem IsShrinking.isBesselian_iff_isHilbertian_dualBasis {b : SchauderBasis ℝ X}
    (hb : b.IsShrinking) : b.IsBesselian ↔ hb.dualBasis.IsHilbertian := by
  rw [b.isBesselian_iff_isHilbertian_dualBasis]
  constructor
  · intro hH a ha
    obtain ⟨f, hf⟩ := hH a ha
    refine ⟨(f : StrongDual ℝ X), ?_⟩
    simpa [IsShrinking.dualBasis_apply] using (Submodule.subtypeL _).hasSum hf
  · intro hH a ha
    obtain ⟨f, hf⟩ := hH a ha
    have hf_mem : f ∈ (Submodule.span ℝ (range b.coord)).topologicalClosure := by
      rw [b.isShrinking_iff.mp hb]; trivial
    refine ⟨⟨f, hf_mem⟩, ?_⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hf ⊢
    exact tendsto_subtype_rng.mpr (by
      simpa only [Function.comp_def, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        coe_dualBasis_apply, IsShrinking.dualBasis_apply] using hf)

/-- Holub's duality for the full dual basis of a shrinking Schauder basis (Hilbertian side). -/
theorem IsShrinking.isHilbertian_iff_isBesselian_dualBasis {b : SchauderBasis ℝ X}
    (hb : b.IsShrinking) : b.IsHilbertian ↔ hb.dualBasis.IsBesselian := by
  rw [b.isHilbertian_iff_isBesselian_dualBasis]
  constructor
  · intro hB f
    have hf_mem : f ∈ (Submodule.span ℝ (range b.coord)).topologicalClosure := by
      rw [b.isShrinking_iff.mp hb]; trivial
    simpa [IsShrinking.dualBasis_coord_apply] using hB ⟨f, hf_mem⟩
  · intro hB f
    simpa [dualBasis_coord_apply, IsShrinking.dualBasis_coord_apply] using hB (f : StrongDual ℝ X)

end CompleteBesselianHilbertian

end BesselianHilbertian

/-! ### Part 3: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The canonical Schauder basis of `ℓ²(ℕ, ℝ)` is Besselian. -/
theorem isBesselian_lp_two :
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2)
      (by norm_num)).toSchauderBasis.IsBesselian := by
  intro x
  simpa using TauCeti.memℓp_two_iff_summable_sq.mp x.memℓp

/-- The canonical Schauder basis of `ℓ²(ℕ, ℝ)` is Hilbertian. -/
theorem isHilbertian_lp_two :
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2)
      (by norm_num)).toSchauderBasis.IsHilbertian := by
  intro a ha
  have hmem : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using ha
  refine ⟨⟨a, hmem⟩, ?_⟩
  simpa using (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2)
    (by norm_num)).toSchauderBasis.expansion ⟨a, hmem⟩

/-- No Schauder basis of `C₀(ℕ, ℝ)` is boundedly complete (Albiac–Kalton Corollary 3.2.11). -/
theorem not_isBoundedlyComplete_c0 (b : SchauderBasis ℝ C₀(ℕ, ℝ)) :
    ¬ b.IsBoundedlyComplete := by
  intro hb
  let Z := (Submodule.span ℝ (range b.coord)).topologicalClosure
  have _ : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hsh : b.dualBasis.IsShrinking := (b.isBoundedlyComplete_tfae.out 1 2).mp hb
  let w : ℕ → Z := fun n ↦ ‖b.dualBasis n‖⁻¹ • b.dualBasis n
  have hw_norm : ∀ n, ‖w n‖ = 1 := fun n ↦ by
    have hne : ‖b.dualBasis n‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (b.dualBasis.linearIndependent.ne_zero n)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne]
  let e1 : ℓ^1(ℕ, ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
  let u : ℕ → ℓ^1(ℕ, ℝ) := fun n ↦ e1.symm (w n : StrongDual ℝ C₀(ℕ, ℝ))
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro ψ
    rw [map_zero]
    let Φ : StrongDual ℝ Z :=
      (ψ.comp e1.symm.toLinearIsometry.toContinuousLinearMap).comp Z.subtypeL
    have hproj : Tendsto (fun n ↦ Φ - Φ.comp (b.dualBasis.proj n)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := Φ)).sub (b.dualBasis.isShrinking_iff_tendsto_comp_proj.mp hsh Φ)
    have hzero : Tendsto (fun n ↦ ‖Φ - Φ.comp (b.dualBasis.proj n)‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hproj.norm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero)
    have hpn : b.dualBasis.proj n (w n) = 0 := by
      simp only [w, map_smul, proj_apply_basis_mem, lt_irrefl, ↓reduceIte, smul_zero]
    have heval : ψ (u n) = (Φ - Φ.comp (b.dualBasis.proj n)) (w n) := by
      simp only [Φ, u, sub_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, hpn, map_zero, sub_zero]
    rw [heval]
    calc ‖(Φ - Φ.comp (b.dualBasis.proj n)) (w n)‖
        ≤ ‖Φ - Φ.comp (b.dualBasis.proj n)‖ * ‖w n‖ :=
          (Φ - Φ.comp (b.dualBasis.proj n)).le_opNorm (w n)
      _ = ‖Φ - Φ.comp (b.dualBasis.proj n)‖ := by rw [hw_norm n, mul_one]
  have hu_norm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (lp.tendsto_of_tendsto_toWeakSpace_one hu_weak).norm
  have hu_one : ∀ n, ‖u n‖ = 1 := fun n ↦ by
    change ‖e1.symm (w n : StrongDual ℝ C₀(ℕ, ℝ))‖ = 1
    rw [e1.symm.norm_map, Submodule.norm_coe, hw_norm n]
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (hu_norm.congr hu_one) tendsto_const_nhds
  norm_num at h01

/-- The canonical Schauder basis of `C₀(ℕ, ℝ)` is not Besselian: `(n + 1)⁻¹/²` belongs to
`C₀(ℕ, ℝ)` while its squared coordinates form the divergent harmonic series. -/
theorem not_isBesselian_c0 :
    ¬ (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ)
      (𝕜 := ℝ)).toSchauderBasis.IsBesselian := by
  intro hB
  have hdecay : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  let x : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.mkOfDiscrete _ hdecay
  have hsum := hB x
  have hsq : (fun n : ℕ ↦
      ((ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ)
        (𝕜 := ℝ)).toSchauderBasis.coord n x) ^ 2) =
      fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
    ext n
    simp only [UnconditionalSchauderBasis.toSchauderBasis_coord,
      ZeroAtInftyContinuousMap.unconditionalBasis_coord, ZeroAtInftyContinuousMap.evalCLM_apply,
      x, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  rw [hsq] at hsum
  have hharm : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
    have h := Real.not_summable_natCast_inv
    rw [← summable_nat_add_iff 1] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  exact hharm hsum

/-- There exists a Schauder basis of `ℓ²(ℕ, ℝ)` that is neither Besselian nor Hilbertian. -/
theorem exists_lp_two_not_isBesselian_not_isHilbertian :
    ∃ b : SchauderBasis ℝ ℓ^2(ℕ, ℝ), ¬ b.IsBesselian ∧ ¬ b.IsHilbertian := by
  let e : SchauderBasis ℝ ℓ^2(ℕ, ℝ) :=
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) (by norm_num)).toSchauderBasis
  let s : ℕ → ℝ := fun n ↦ if Even n then (n : ℝ) + 1 else ((n : ℝ) + 1)⁻¹
  have hs_pos : ∀ n, 0 < s n := fun n ↦ by dsimp [s]; split_ifs <;> positivity
  have hs_ne : ∀ n, s n ≠ 0 := fun n ↦ (hs_pos n).ne'
  let b : SchauderBasis ℝ ℓ^2(ℕ, ℝ) :=
    { basis := fun n ↦ s n • e n
      coord := fun n ↦ (s n)⁻¹ • e.coord n
      ortho := fun i j ↦ by
        simp only [smul_apply, map_smul, e.ortho, smul_eq_mul, Pi.single_apply]
        by_cases hij : i = j
        · subst hij; simp [hs_ne i]
        · simp [hij]
      expansion := fun x ↦ (e.expansion x).congr_fun fun n ↦ by
        simp only [smul_apply, smul_eq_mul]
        rw [smul_smul]
        congr 1
        field_simp [hs_ne n] }
  have hu_sum : Summable (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
      simp
    rw [← summable_nat_add_iff 1] at hp
    exact hp.congr fun n ↦ by push_cast; rw [inv_pow]
  refine ⟨b, ?_, ?_⟩
  · intro hB
    have hmem : Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hu_sum
    let x : ℓ^2(ℕ, ℝ) := ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, hmem⟩
    have hodd : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun i j hij ↦ by dsimp; omega
    have ht0 : Tendsto (fun k : ℕ ↦ (b.coord (2 * k + 1) x) ^ 2) atTop (𝓝 0) :=
      (hB x).tendsto_atTop_zero.comp hodd.tendsto_atTop
    have h1 : ∀ k : ℕ, (b.coord (2 * k + 1) x) ^ 2 = 1 := fun k ↦ by
      have hnot_even : ¬ Even (2 * k + 1) := by simp
      have hec : e.coord (2 * k + 1) x = (((2 * k + 1 : ℕ) : ℝ) + 1)⁻¹ := by
        simp [e, x, UnconditionalSchauderBasis.toSchauderBasis_coord, lp.unconditionalBasis_coord]
      have hbc : b.coord (2 * k + 1) x = 1 := by
        change (s (2 * k + 1))⁻¹ * e.coord (2 * k + 1) x = 1
        simp only [s, hnot_even, ↓reduceIte, inv_inv, hec]
        exact mul_inv_cancel₀ (by positivity)
      rw [hbc, one_pow]
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (ht0.congr h1) tendsto_const_nhds
    norm_num at h01
  · intro hH
    obtain ⟨y, hy⟩ := hH (fun n ↦ ((n : ℝ) + 1)⁻¹) hu_sum
    have hpart : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, ((i : ℝ) + 1)⁻¹ • b i) atTop (𝓝 y) := by
      rwa [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hy
    have hterm : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • b n) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1)⁻¹ • b i) -
          ∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹ • b i) atTop (𝓝 (y - y)) :=
        (hpart.comp (tendsto_add_atTop_nat 1)).sub hpart
      rw [sub_self] at hsub
      exact hsub.congr fun n ↦ by rw [Finset.sum_range_succ, add_sub_cancel_left]
    have heven : StrictMono (fun k : ℕ ↦ 2 * k) := fun i j hij ↦ by dsimp; omega
    have ht0 : Tendsto (fun k : ℕ ↦ ‖(((2 * k : ℕ) : ℝ) + 1)⁻¹ • b (2 * k)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using (hterm.comp heven.tendsto_atTop).norm
    have h1 : ∀ k : ℕ, ‖(((2 * k : ℕ) : ℝ) + 1)⁻¹ • b (2 * k)‖ = 1 := fun k ↦ by
      have hev : Even (2 * k) := even_two_mul k
      have hterm_eq : (((2 * k : ℕ) : ℝ) + 1)⁻¹ • b (2 * k) = e (2 * k) := by
        change (((2 * k : ℕ) : ℝ) + 1)⁻¹ • (s (2 * k) • e (2 * k)) = e (2 * k)
        simp only [s, hev, ↓reduceIte]
        rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [hterm_eq]
      simp [e, UnconditionalSchauderBasis.coe_toSchauderBasis, lp.unconditionalBasis_apply,
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (ht0.congr h1) tendsto_const_nhds
    norm_num at h01

end Witnesses

end SchauderBasis
