/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal

import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis

/-!
# Ordered Discrete Eigenbases and Lower Ky Fan Inequalities for Unbounded Operators

Spectral ordering, quadratic-form extensions, lower Ky Fan (Schur--Horn) trace inequalities, and
weighted eigenvector rigidity for densely defined symmetric and self-adjoint operators admitting
an ordered discrete eigenbasis on an infinite-dimensional complex Hilbert space.

## Main declarations

* `LinearPMap.IsOrderedEigenbasis`: predicate expressing that `(e, lam)` is a Hilbert basis of
  eigenvectors of `A : H →ₗ.[ℂ] H` with nondecreasing eigenvalues diverging to `+∞`.
* `LinearPMap.exists_isOrderedEigenbasis`: every lower-semibounded self-adjoint operator with
  compact resolvent on an infinite-dimensional complex Hilbert space admits an ordered
  discrete eigenbasis.
* `LinearPMap.sortedEigenvalue`: canonical sorted nondecreasing eigenvalue sequence `ℕ → ℝ` of an
  operator admitting an ordered discrete eigenbasis, with `sortedEigenvalue_mono`,
  `tendsto_sortedEigenvalue_atTop`, and `IsOrderedEigenbasis.sortedEigenvalue_eq`.
* `LinearPMap.MemQuadFormDomain`, `LinearPMap.spectralQuadForm`: spectral quadratic-form domain
  and quadratic form `q_A(ψ) = ∑' m, λ_m(A) ‖⟨e_m, ψ⟩‖²`, agreeing with `Re ⟪ψ, A ψ⟫` on
  `A.domain`.
* `LinearPMap.sum_sortedEigenvalue_le_sum_spectralQuadForm`,
  `LinearPMap.sum_sortedEigenvalue_le_sum_re_inner`: unbounded lower Ky Fan trace inequality.
* `LinearPMap.weighted_sum_sortedEigenvalue_le`,
  `LinearPMap.weighted_sum_eq_iff_eigenvector_of_strictAnti`: summation-by-parts weighted lower Ky
  Fan inequality for nonincreasing nonnegative weights and exact eigenvector rigidity for strictly
  decreasing positive weights.
* `LinearPMap.isOrderedEigenbasis_diagonalPMap`, `LinearPMap.kyFan_strict_gap_witness`,
  `LinearPMap.kyFan_degenerate_gap_counterexample`: concrete diagonal witnesses and sharpness
  counterexamples on `ℓ²(ℕ; ℂ)` via `HilbertBasis.diagonalPMap`.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 5.
* M. Bownik, J. Jasper, and B. Siudeja, *The Schur–Horn theorem for unbounded operators with
  discrete spectrum*, Bull. London Math. Soc. **49** (2017), 148–164.
* I. Schur, *Über eine Klasse von Mittelbildungen mit Anwendungen auf die Determinantentheorie*,
  Sitzungsber. Berl. Math. Ges. **22** (1923), 9–20.
* Mitchell Rimerman, Nate Strawn, *Numerical Approximation of Andrews Plots with Optimal
  Spatial-Spectral Smoothing*, arXiv:2304.13239 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Module Submodule
open scoped ENNReal InnerProductSpace LinearPMap Topology

namespace LinearPMap

section OrderedEigenbasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An *ordered discrete eigenbasis* for a partial linear map `A : H →ₗ.[ℂ] H` consists of a
Hilbert orthonormal basis `e : HilbertBasis ℕ ℂ H` and a nondecreasing sequence `lam : ℕ → ℝ`
diverging to `+∞` such that each `e m` lies in `A.domain` with `A (e m) = lam m • e m`. -/
def IsOrderedEigenbasis (A : H →ₗ.[ℂ] H) (e : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) : Prop :=
  Monotone lam ∧ Tendsto lam atTop atTop ∧
    ∀ m : ℕ, ∃ hm : e m ∈ A.domain, A ⟨e m, hm⟩ = (lam m : ℂ) • e m

lemma isOrderedEigenbasis_def (A : H →ₗ.[ℂ] H) (e : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) :
    A.IsOrderedEigenbasis e lam ↔
      Monotone lam ∧ Tendsto lam atTop atTop ∧
        ∀ m : ℕ, ∃ hm : e m ∈ A.domain, A ⟨e m, hm⟩ = (lam m : ℂ) • e m :=
  Iff.rfl

lemma IsOrderedEigenbasis.monotone {A : H →ₗ.[ℂ] H} {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (h : A.IsOrderedEigenbasis e lam) : Monotone lam :=
  h.1

lemma IsOrderedEigenbasis.tendsto_atTop {A : H →ₗ.[ℂ] H} {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (h : A.IsOrderedEigenbasis e lam) : Tendsto lam atTop atTop :=
  h.2.1

lemma IsOrderedEigenbasis.mem_domain {A : H →ₗ.[ℂ] H} {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (h : A.IsOrderedEigenbasis e lam) (m : ℕ) : e m ∈ A.domain :=
  (h.2.2 m).1

lemma IsOrderedEigenbasis.apply_eq {A : H →ₗ.[ℂ] H} {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (h : A.IsOrderedEigenbasis e lam) (m : ℕ) :
    A ⟨e m, h.mem_domain m⟩ = (lam m : ℂ) • e m :=
  (h.2.2 m).2

/-- A symmetric operator with an ordered discrete eigenbasis is densely defined. -/
theorem IsOrderedEigenbasis.dense_domain {A : H →ₗ.[ℂ] H} {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (h : A.IsOrderedEigenbasis e lam) : Dense (A.domain : Set H) := by
  have hle : Submodule.span ℂ (Set.range e) ≤ A.domain :=
    Submodule.span_le.mpr (by rintro _ ⟨m, rfl⟩; exact h.mem_domain m)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  exact e.dense_span.ge.trans (Submodule.topologicalClosure_mono hle)

/-- Every vector in `A.domain` has Fourier coefficients along an ordered eigenbasis matching
`A x` scaled by the eigenvalues. -/
lemma IsOrderedEigenbasis.repr_apply {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (he : A.IsOrderedEigenbasis e lam)
    (x : A.domain) (m : ℕ) :
    e.repr (A x) m = (lam m : ℂ) * e.repr (x : H) m := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  have hadj := hA ⟨e m, he.mem_domain m⟩ x
  rw [he.apply_eq m, inner_smul_left, Complex.conj_ofReal] at hadj
  exact hadj.symm

private lemma finite_sublevel_of_tendsto {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop)
    (t : ℝ) : {m : ℕ | lam m ≤ t}.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (t + 1))
  refine (Set.finite_lt_nat N).subset fun m hm ↦ ?_
  change m < N
  by_contra! hle
  have := hN m hle
  simp only [Set.mem_ofPred_eq] at hm
  linarith

private lemma inner_eigenbasis_eq_zero_of_ne {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {ea eb : HilbertBasis ℕ ℂ H} {la lb : ℕ → ℝ}
    (ha : A.IsOrderedEigenbasis ea la) (hb : A.IsOrderedEigenbasis eb lb)
    {k n : ℕ} (hne : la k ≠ lb n) : ⟪eb n, ea k⟫_ℂ = 0 := by
  have h1 := hb.repr_apply hA ⟨ea k, ha.mem_domain k⟩ n
  rw [ha.apply_eq k, HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    inner_smul_right] at h1
  have hne_c : (la k : ℂ) - (lb n : ℂ) ≠ 0 := by
    intro heq
    have hreal := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hreal
    exact hne (sub_eq_zero.mp hreal)
  exact (mul_eq_zero.mp
    (by linear_combination h1 : ((la k : ℂ) - (lb n : ℂ)) * ⟪eb n, ea k⟫_ℂ = 0)).resolve_left
    hne_c

private lemma ncard_sublevel_eq {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e₁ e₂ : HilbertBasis ℕ ℂ H} {lam₁ lam₂ : ℕ → ℝ}
    (h₁ : A.IsOrderedEigenbasis e₁ lam₁) (h₂ : A.IsOrderedEigenbasis e₂ lam₂) (t : ℝ) :
    Set.ncard {m : ℕ | lam₁ m ≤ t} = Set.ncard {m : ℕ | lam₂ m ≤ t} := by
  classical
  have hfin₁ := finite_sublevel_of_tendsto h₁.tendsto_atTop t
  have hfin₂ := finite_sublevel_of_tendsto h₂.tendsto_atTop t
  have hspan_eq :
      Submodule.span ℂ (e₁ '' {m : ℕ | lam₁ m ≤ t}) =
        Submodule.span ℂ (e₂ '' {m : ℕ | lam₂ m ≤ t}) := by
    suffices hsub : ∀ {ea eb : HilbertBasis ℕ ℂ H} {la lb : ℕ → ℝ},
        A.IsOrderedEigenbasis ea la → A.IsOrderedEigenbasis eb lb →
        {m : ℕ | lb m ≤ t}.Finite →
        Submodule.span ℂ (ea '' {m : ℕ | la m ≤ t}) ≤
          Submodule.span ℂ (eb '' {m : ℕ | lb m ≤ t}) from
      le_antisymm (hsub h₁ h₂ hfin₂) (hsub h₂ h₁ hfin₁)
    intro ea eb la lb ha hb hfinb
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk : la k ≤ t, rfl⟩
    have horth : ∀ n : ℕ, n ∉ {m : ℕ | lb m ≤ t} → ⟪eb n, ea k⟫_ℂ = 0 := fun n hn ↦ by
      simp only [Set.mem_ofPred_eq, not_le] at hn
      exact inner_eigenbasis_eq_zero_of_ne hA ha hb (by linarith)
    have hfin_sum : ∑ n ∈ hfinb.toFinset, eb.repr (ea k) n • eb n = ea k := by
      refine ((eb.hasSum_repr (ea k)).unique (hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_)).symm
      rw [Set.Finite.mem_toFinset] at hn
      rw [HilbertBasis.repr_apply_apply, horth n hn, zero_smul]
    rw [← hfin_sum]
    refine Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨n, hfinb.mem_toFinset.mp hn, rfl⟩
  have hli₁ : LinearIndependent ℂ (fun x : {m : ℕ | lam₁ m ≤ t} ↦ e₁ x.val) :=
    e₁.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  have hli₂ : LinearIndependent ℂ (fun x : {m : ℕ | lam₂ m ≤ t} ↦ e₂ x.val) :=
    e₂.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  have _ : Fintype {m : ℕ | lam₁ m ≤ t} := hfin₁.fintype
  have _ : Fintype {m : ℕ | lam₂ m ≤ t} := hfin₂.fintype
  have hd₁ : Module.finrank ℂ (Submodule.span ℂ (e₁ '' {m : ℕ | lam₁ m ≤ t})) =
      Set.ncard {m : ℕ | lam₁ m ≤ t} := by
    rw [Set.image_eq_range, finrank_span_eq_card hli₁, Fintype.card_eq_nat_card,
      Nat.card_coe_set_eq]
  have hd₂ : Module.finrank ℂ (Submodule.span ℂ (e₂ '' {m : ℕ | lam₂ m ≤ t})) =
      Set.ncard {m : ℕ | lam₂ m ≤ t} := by
    rw [Set.image_eq_range, finrank_span_eq_card hli₂, Fintype.card_eq_nat_card,
      Nat.card_coe_set_eq]
  rw [← hd₁, hspan_eq, hd₂]

private lemma monotone_eq_of_ncard_sublevel_eq {la lb : ℕ → ℝ}
    (hma : Monotone la) (hmb : Monotone lb)
    (hta : Tendsto la atTop atTop) (htb : Tendsto lb atTop atTop)
    (hnc : ∀ t : ℝ, Set.ncard {m : ℕ | la m ≤ t} = Set.ncard {m : ℕ | lb m ≤ t}) :
    la = lb := by
  have hle : ∀ {u v : ℕ → ℝ}, Monotone u → Monotone v →
      Tendsto u atTop atTop → Tendsto v atTop atTop →
      (∀ t : ℝ, Set.ncard {m : ℕ | u m ≤ t} = Set.ncard {m : ℕ | v m ≤ t}) →
      ∀ k : ℕ, v k ≤ u k := by
    intro u v hmu hmv htu htv huv k
    by_contra! hlt
    have hsub_u : (Finset.range (k + 1) : Set ℕ) ⊆ {m : ℕ | u m ≤ u k} := fun m hm ↦
      hmu (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    have hk_le : k + 1 ≤ Set.ncard {m : ℕ | v m ≤ u k} := by
      rw [← huv (u k)]
      calc k + 1 = ((Finset.range (k + 1) : Set ℕ)).ncard := by
            rw [Set.ncard_coe_finset, Finset.card_range]
        _ ≤ {m : ℕ | u m ≤ u k}.ncard :=
            Set.ncard_le_ncard hsub_u (finite_sublevel_of_tendsto htu (u k))
    have hsub_v : {m : ℕ | v m ≤ u k} ⊆ (Finset.range k : Set ℕ) := fun m hm ↦ by
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hm ⊢
      by_contra! hkm
      linarith [hmv hkm]
    have hnc_lt : Set.ncard {m : ℕ | v m ≤ u k} ≤ k := by
      calc Set.ncard {m : ℕ | v m ≤ u k}
          ≤ ((Finset.range k : Set ℕ)).ncard := Set.ncard_le_ncard hsub_v (Finset.finite_toSet _)
        _ = k := by rw [Set.ncard_coe_finset, Finset.card_range]
    omega
  exact funext fun k ↦ le_antisymm
    (hle hmb hma htb hta (fun t ↦ (hnc t).symm) k)
    (hle hma hmb hta htb hnc k)

/-- Uniqueness of the sorted eigenvalue sequence for any symmetric operator admitting an ordered
discrete eigenbasis. -/
theorem IsOrderedEigenbasis.eq_of_isOrderedEigenbasis {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e₁ e₂ : HilbertBasis ℕ ℂ H} {lam₁ lam₂ : ℕ → ℝ}
    (h₁ : A.IsOrderedEigenbasis e₁ lam₁) (h₂ : A.IsOrderedEigenbasis e₂ lam₂) :
    lam₁ = lam₂ :=
  monotone_eq_of_ncard_sublevel_eq h₁.monotone h₂.monotone h₁.tendsto_atTop h₂.tendsto_atTop
    (ncard_sublevel_eq hA h₁ h₂)

private lemma exists_equiv_monotone_tendsto {κ : Type} [Infinite κ]
    (μ : κ → ℝ) (hfin : ∀ t : ℝ, {k : κ | μ k ≤ t}.Finite) :
    ∃ σ : ℕ ≃ κ, Monotone (μ ∘ σ) ∧ Tendsto (μ ∘ σ) atTop atTop := by
  classical
  have hex : ∀ (n : ℕ) (prev : Fin n → κ),
      ∃ k : κ, k ∉ Set.range prev ∧
        ∀ y : κ, y ∉ Set.range prev → μ k ≤ μ y := by
    intro n prev
    obtain ⟨x₀, _, hx₀⟩ := (Set.infinite_univ.sdiff (Set.finite_range prev)).nonempty
    let S : Set κ := {y : κ | y ∉ Set.range prev ∧ μ y ≤ μ x₀}
    have hS_fin : S.Finite := (hfin (μ x₀)).subset fun _ hy ↦ hy.2
    obtain ⟨k, hk_mem, hk_min⟩ :=
      Finset.exists_min_image hS_fin.toFinset μ ⟨x₀, hS_fin.mem_toFinset.mpr ⟨hx₀, le_rfl⟩⟩
    rw [Set.Finite.mem_toFinset] at hk_mem
    refine ⟨k, hk_mem.1, fun y hy ↦ ?_⟩
    by_cases hy_le : μ y ≤ μ x₀
    · exact hk_min y (hS_fin.mem_toFinset.mpr ⟨hy, hy_le⟩)
    · exact hk_mem.2.trans (le_of_not_ge hy_le)
  let seq : ℕ → κ := fun n ↦ Nat.strongRecOn (motive := fun _ ↦ κ) n fun n ih ↦
    (hex n (fun i : Fin n ↦ ih i.val i.isLt)).choose
  have hseq_spec : ∀ n : ℕ,
      seq n ∉ Set.range (fun i : Fin n ↦ seq i.val) ∧
        ∀ y : κ, y ∉ Set.range (fun i : Fin n ↦ seq i.val) → μ (seq n) ≤ μ y := fun n ↦ by
    have hunfold : seq n = (hex n (fun i : Fin n ↦ seq i.val)).choose := by
      simp only [seq, Nat.strongRecOn]; rw [WellFounded.fix_eq]
    rw [hunfold]; exact (hex n (fun i : Fin n ↦ seq i.val)).choose_spec
  have hinj : Function.Injective seq := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim ((hseq_spec j).1 ⟨⟨i, hlt⟩, hij⟩)
    · rfl
    · exact False.elim ((hseq_spec i).1 ⟨⟨j, hgt⟩, hij.symm⟩)
  have hmono : Monotone (μ ∘ seq) := monotone_nat_of_le_succ fun n ↦
    (hseq_spec n).2 (seq (n + 1)) fun ⟨⟨i, hi⟩, hEq⟩ ↦
      (hseq_spec (n + 1)).1 ⟨⟨i, Nat.lt_succ_of_lt hi⟩, hEq⟩
  have hsurj : Function.Surjective seq := fun y ↦ by
    by_contra! hy
    have hmem_T : ∀ n : ℕ, seq n ∈ {x : κ | μ x ≤ μ y} := fun n ↦
      (hseq_spec n).2 y fun ⟨i, hi⟩ ↦ hy i.val hi
    exact (Set.infinite_range_of_injective hinj)
      ((hfin (μ y)).subset (Set.range_subset_iff.mpr hmem_T))
  let σ : ℕ ≃ κ := Equiv.ofBijective seq ⟨hinj, hsurj⟩
  have htend : Tendsto (μ ∘ σ) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have hfinB : {n : ℕ | μ (σ n) ≤ B}.Finite :=
      ((hfin B).preimage σ.injective.injOn).subset fun _ hn ↦ hn
    obtain ⟨N, hN⟩ := hfinB.bddAbove
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra! hlt
    have : n ≤ N := hN hlt.le
    omega
  exact ⟨σ, hmono, htend⟩

/-- Every lower-semibounded self-adjoint operator with compact resolvent on an
infinite-dimensional complex Hilbert space admits an ordered discrete eigenbasis. -/
theorem exists_isOrderedEigenbasis [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hres : A.HasCompactResolvent)
    {γ : ℝ} (hlb : A.HasLowerBound γ) :
    ∃ (e : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ), A.IsOrderedEigenbasis e lam := by
  obtain ⟨κ, b, μ, hb⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hres
  have hκ_inf : Infinite κ := by
    by_contra! hfin
    have : Fintype κ := Fintype.ofFinite κ
    have _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have hcl : (Submodule.span ℂ (Set.range b)).topologicalClosure =
        Submodule.span ℂ (Set.range b) :=
      SetLike.coe_injective
        (Submodule.span ℂ (Set.range b)).isClosed_of_finiteDimensional.closure_eq
    have htop : Submodule.span ℂ (Set.range b) = ⊤ := hcl.symm.trans b.dense_span
    have _ : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ inferInstance
    exact hinf (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := H)))
  have hγ_le : ∀ k : κ, γ ≤ μ k := fun k ↦ by
    obtain ⟨hk, heq⟩ := hb k
    have h1 := hlb ⟨b k, hk⟩
    rw [heq, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k] at h1
    simpa using h1
  have hfin_sub : ∀ t : ℝ, {k : κ | μ k ≤ t}.Finite := fun t ↦ by
    by_contra! hinf_set
    have : Infinite {k : κ | μ k ≤ t} := Set.infinite_coe_iff.mpr hinf_set
    let f := Infinite.natEmbedding {k : κ | μ k ≤ t}
    let B : ℝ := max (|γ|) (|t|)
    have hnorm_ge : ∀ n : ℕ, (1 + B ^ 2)⁻¹ ≤ ‖A.resolvent Complex.I (b (f n))‖ ^ 2 := fun n ↦ by
      obtain ⟨hk, heq⟩ := hb (f n)
      rw [A.resolvent_apply_of_apply_eq_smul hA.I_mem_continuousResolventSet ⟨b (f n), hk⟩ heq,
        norm_smul, b.orthonormal.1 (f n), mul_one, norm_inv, inv_pow]
      have hsq : ‖Complex.I - (μ (f n) : ℂ)‖ ^ 2 = 1 + (μ (f n)) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.I_re, Complex.ofReal_re, zero_sub, Complex.sub_im,
          Complex.I_im, Complex.ofReal_im, sub_zero, mul_one, neg_mul, mul_neg, neg_neg]
        ring
      rw [hsq]
      have habs : |μ (f n)| ≤ B := abs_le.mpr
        ⟨(by linarith [neg_abs_le γ, le_max_left (|γ|) (|t|)] : -B ≤ γ).trans (hγ_le (f n)),
          ((f n).property).trans ((le_abs_self t).trans (le_max_right (|γ|) (|t|)))⟩
      exact inv_anti₀ (by positivity) (by nlinarith [sq_abs (μ (f n)), abs_nonneg (μ (f n))])
    have hcomp : IsCompactOperator (A.resolvent Complex.I) :=
      (hA.hasCompactResolvent_iff_isCompactOperator_resolvent
        (by simp : RCLike.im Complex.I ≠ 0)).mp hres
    have hcomp_img :
        IsCompact (_root_.closure (⇑(A.resolvent Complex.I) '' Metric.ball (0 : H) 2)) :=
      (isCompactOperator_iff_isCompact_closure_image_ball
        (A.resolvent Complex.I).toLinearMap (by norm_num : (0 : ℝ) < 2)).mp hcomp
    obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hcomp_img.isSeqCompact fun n ↦ subset_closure
      ⟨b (f n), by simp [Metric.mem_ball, dist_zero_right, b.orthonormal.1 (f n)], rfl⟩
    let δ : ℝ := Real.sqrt (2 * (1 + B ^ 2)⁻¹)
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp hφ_tend.cauchySeq δ (Real.sqrt_pos.mpr (by positivity))
    have hdist := hN N le_rfl (N + 1) (Nat.le_succ N)
    rw [dist_eq_norm] at hdist
    have hne_idx : (f (φ N) : κ) ≠ (f (φ (N + 1)) : κ) :=
      Subtype.coe_injective.ne
        (f.injective.ne (hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))))
    have horth_res :
        ⟪A.resolvent Complex.I (b (f (φ N))),
          A.resolvent Complex.I (b (f (φ (N + 1))))⟫_ℂ = 0 := by
      obtain ⟨hk₁, heq₁⟩ := hb (f (φ N))
      obtain ⟨hk₂, heq₂⟩ := hb (f (φ (N + 1)))
      rw [A.resolvent_apply_of_apply_eq_smul hA.I_mem_continuousResolventSet
          ⟨b (f (φ N)), hk₁⟩ heq₁,
        A.resolvent_apply_of_apply_eq_smul hA.I_mem_continuousResolventSet
          ⟨b (f (φ (N + 1))), hk₂⟩ heq₂,
        inner_smul_left, inner_smul_right, b.orthonormal.2 hne_idx, mul_zero, mul_zero]
    have hpyth :
        ‖A.resolvent Complex.I (b (f (φ N))) -
          A.resolvent Complex.I (b (f (φ (N + 1))))‖ ^ 2 =
          ‖A.resolvent Complex.I (b (f (φ N)))‖ ^ 2 +
            ‖A.resolvent Complex.I (b (f (φ (N + 1))))‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, horth_res, Complex.zero_re]; ring
    have hge_sq : δ ^ 2 ≤
        ‖A.resolvent Complex.I (b (f (φ N))) -
          A.resolvent Complex.I (b (f (φ (N + 1))))‖ ^ 2 := by
      rw [hpyth, Real.sq_sqrt (by positivity)]; linarith [hnorm_ge (φ N), hnorm_ge (φ (N + 1))]
    have hlt_sq :
        ‖A.resolvent Complex.I (b (f (φ N))) -
          A.resolvent Complex.I (b (f (φ (N + 1))))‖ ^ 2 < δ ^ 2 :=
      pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
    linarith
  obtain ⟨σ, hσ_mono, hσ_tend⟩ := exists_equiv_monotone_tendsto μ hfin_sub
  have hspan_top : (⊤ : Submodule ℂ H) ≤
      (Submodule.span ℂ (Set.range (fun m : ℕ ↦ b (σ m)))).topologicalClosure := by
    have hrange : Set.range (fun m : ℕ ↦ b (σ m)) = Set.range b :=
      (Set.range_comp b σ).trans (by rw [Equiv.range_eq_univ σ, Set.image_univ])
    rw [hrange, b.dense_span]
  let e : HilbertBasis ℕ ℂ H := HilbertBasis.mk (b.orthonormal.comp σ σ.injective) hspan_top
  refine ⟨e, μ ∘ σ, hσ_mono, hσ_tend, fun m ↦ ?_⟩
  have he_m : e m = b (σ m) := congrFun (HilbertBasis.coe_mk _ hspan_top) m
  rw [he_m]
  exact hb (σ m)

private lemma hasSum_lp_norm_sq (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun n : ℕ ↦ ‖f n‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma summable_lp_norm_sq (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun n : ℕ ↦ ‖f n‖ ^ 2) :=
  (hasSum_lp_norm_sq f).summable

/-- The canonical sorted nondecreasing eigenvalue sequence `λ_0(A) ≤ λ_1(A) ≤ ⋯` of an operator
`A : H →ₗ.[ℂ] H` admitting an ordered discrete eigenbasis (defaulting to `0` otherwise). -/
def sortedEigenvalue (A : H →ₗ.[ℂ] H) : ℕ → ℝ :=
  by
    classical
    exact if h : ∃ (e : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ), A.IsOrderedEigenbasis e lam then
      h.choose_spec.choose
    else
      0

/-- If `A` is symmetric and `(e, lam)` is an ordered discrete eigenbasis for `A`, then
`A.sortedEigenvalue` equals `lam`. -/
theorem IsOrderedEigenbasis.sortedEigenvalue_eq {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (h : A.IsOrderedEigenbasis e lam) :
    A.sortedEigenvalue = lam := by
  classical
  have hex : ∃ (e' : HilbertBasis ℕ ℂ H) (lam' : ℕ → ℝ), A.IsOrderedEigenbasis e' lam' :=
    ⟨e, lam, h⟩
  have hdef : A.sortedEigenvalue = hex.choose_spec.choose := by
    unfold sortedEigenvalue; exact dite_eq_left hex
  rw [hdef]
  exact hex.choose_spec.choose_spec.eq_of_isOrderedEigenbasis hA h

theorem sortedEigenvalue_monotone {A : H →ₗ.[ℂ] H}
    (h : ∃ (e : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ), A.IsOrderedEigenbasis e lam) :
    Monotone A.sortedEigenvalue := by
  classical
  have hdef : A.sortedEigenvalue = h.choose_spec.choose := by
    unfold sortedEigenvalue; exact dite_eq_left h
  rw [hdef]
  exact h.choose_spec.choose_spec.monotone

theorem tendsto_sortedEigenvalue_atTop {A : H →ₗ.[ℂ] H}
    (h : ∃ (e : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ), A.IsOrderedEigenbasis e lam) :
    Tendsto A.sortedEigenvalue atTop atTop := by
  classical
  have hdef : A.sortedEigenvalue = h.choose_spec.choose := by
    unfold sortedEigenvalue; exact dite_eq_left h
  rw [hdef]
  exact h.choose_spec.choose_spec.tendsto_atTop

/-- Membership in the spectral quadratic-form domain `dom(q_A)` of `A`. -/
def MemQuadFormDomain (A : H →ₗ.[ℂ] H) (ψ : H) : Prop :=
  ∃ (e : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ),
    A.IsOrderedEigenbasis e lam ∧ Summable (fun m : ℕ ↦ |lam m| * ‖e.repr ψ m‖ ^ 2)

lemma memQuadFormDomain_def (A : H →ₗ.[ℂ] H) (ψ : H) :
    A.MemQuadFormDomain ψ ↔
      ∃ (e : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ),
        A.IsOrderedEigenbasis e lam ∧ Summable (fun m : ℕ ↦ |lam m| * ‖e.repr ψ m‖ ^ 2) := by
  unfold MemQuadFormDomain; exact Iff.rfl

lemma memQuadFormDomain_of_isOrderedEigenbasis {A : H →ₗ.[ℂ] H}
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (he : A.IsOrderedEigenbasis e lam)
    {ψ : H} (hsum : Summable (fun m : ℕ ↦ |lam m| * ‖e.repr ψ m‖ ^ 2)) :
    A.MemQuadFormDomain ψ :=
  (memQuadFormDomain_def A ψ).mpr ⟨e, lam, he, hsum⟩

/-- The spectral quadratic form `q_A(ψ) = ∑' m, λ_m(A) ‖⟨e_m, ψ⟩‖²`. -/
def spectralQuadForm (A : H →ₗ.[ℂ] H) (ψ : H) : ℝ :=
  by
    classical
    exact if h : ∃ (e : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ), A.IsOrderedEigenbasis e lam then
      ∑' m : ℕ, h.choose_spec.choose m * ‖h.choose.repr ψ m‖ ^ 2
    else
      0

private lemma eigenspace_level_repr_sq_eq {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {ea eb : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (ha : A.IsOrderedEigenbasis ea lam) (hb : A.IsOrderedEigenbasis eb lam)
    (ψ : H) (μ : ℝ) :
    (∑' m : ℕ, if lam m = μ then ‖ea.repr ψ m‖ ^ 2 else 0) =
      ∑' m : ℕ, if lam m = μ then ‖eb.repr ψ m‖ ^ 2 else 0 := by
  classical
  have hfin : {m : ℕ | lam m = μ}.Finite :=
    (finite_sublevel_of_tendsto ha.tendsto_atTop μ).subset fun _ hm ↦ le_of_eq hm
  have hsp : Submodule.span ℂ (ea '' {m : ℕ | lam m = μ}) =
      Submodule.span ℂ (eb '' {m : ℕ | lam m = μ}) := by
    suffices hsub : ∀ {ex ey : HilbertBasis ℕ ℂ H},
        A.IsOrderedEigenbasis ex lam → A.IsOrderedEigenbasis ey lam →
        Submodule.span ℂ (ex '' {m : ℕ | lam m = μ}) ≤
          Submodule.span ℂ (ey '' {m : ℕ | lam m = μ}) from
      le_antisymm (hsub ha hb) (hsub hb ha)
    intro ex ey hx hy
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk : lam k = μ, rfl⟩
    have horth : ∀ n : ℕ, n ∉ {m : ℕ | lam m = μ} → ⟪ey n, ex k⟫_ℂ = 0 := fun n hn ↦
      inner_eigenbasis_eq_zero_of_ne hA hx hy fun hEq ↦ hn (hk.symm.trans hEq).symm
    have hfin_sum : ∑ n ∈ hfin.toFinset, ey.repr (ex k) n • ey n = ex k := by
      refine ((ey.hasSum_repr (ex k)).unique (hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_)).symm
      rw [Set.Finite.mem_toFinset] at hn
      rw [HilbertBasis.repr_apply_apply, horth n hn, zero_smul]
    rw [← hfin_sum]
    refine Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨n, hfin.mem_toFinset.mp hn, rfl⟩
  let pa : H := ∑ m ∈ hfin.toFinset, ea.repr ψ m • ea m
  let pb : H := ∑ m ∈ hfin.toFinset, eb.repr ψ m • eb m
  have hsq_sum : ∀ (ex : HilbertBasis ℕ ℂ H) (c : ℕ → ℂ),
      ‖∑ m ∈ hfin.toFinset, c m • ex m‖ ^ 2 = ∑ m ∈ hfin.toFinset, ‖c m‖ ^ 2 := fun ex c ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    have hterm : ∀ m ∈ hfin.toFinset,
        ⟪c m • ex m, ∑ n ∈ hfin.toFinset, c n • ex n⟫_ℂ = ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
      intro m hm
      rw [inner_sum, Finset.sum_eq_single m]
      · rw [inner_self_eq_norm_sq_to_K, norm_smul, ex.orthonormal.1 m, mul_one]; norm_cast
      · intro n _ hnm
        rw [inner_smul_left, inner_smul_right, ex.orthonormal.2 hnm.symm, mul_zero, mul_zero]
      · intro hm'; exact absurd hm hm'
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]
  have hpa_pb : pb = pa := by
    refine ea.repr.injective (lp.ext (funext fun n ↦ ?_))
    by_cases hn : n ∈ hfin.toFinset
    · have ha_n : ea.repr pa n = ea.repr ψ n := by
        rw [HilbertBasis.repr_apply_apply, inner_sum,
          Finset.sum_eq_single n _ (fun h ↦ absurd hn h)]
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ea.orthonormal.1 n]; simp
        · intro m _ hmn
          rw [inner_smul_right, ea.orthonormal.2 (Ne.symm hmn), mul_zero]
      have htsum_eq :
          ⟪ea n, ψ⟫_ℂ = ∑ m ∈ hfin.toFinset, star (eb.repr (ea n) m) * eb.repr ψ m := by
        rw [← eb.repr.inner_map_map (ea n) ψ, lp.inner_eq_tsum]
        simp_rw [RCLike.inner_apply]
        rw [tsum_eq_sum (s := hfin.toFinset)]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Complex.star_def, mul_comm]
        · intro m hm
          have h0 : ⟪eb m, ea n⟫_ℂ = 0 := inner_eigenbasis_eq_zero_of_ne hA ha hb fun hEq ↦
            hm (hfin.mem_toFinset.mpr (hEq.symm.trans (hfin.mem_toFinset.mp hn)))
          simp [HilbertBasis.repr_apply_apply, h0]
      rw [ha_n, HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, htsum_eq, inner_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [HilbertBasis.repr_apply_apply, Complex.star_def, inner_smul_right, mul_comm,
        HilbertBasis.repr_apply_apply]
      congr 1
      exact (inner_conj_symm _ _).symm
    · have ha_n : ea.repr pa n = 0 := by
        rw [HilbertBasis.repr_apply_apply, inner_sum, Finset.sum_eq_zero]
        intro m hm
        rw [inner_smul_right, ea.orthonormal.2 (ne_of_mem_of_not_mem hm hn).symm, mul_zero]
      have hpb_mem : pb ∈ Submodule.span ℂ (ea '' {m : ℕ | lam m = μ}) := hsp ▸
        Submodule.sum_mem _ fun m hm ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hfin.mem_toFinset.mp hm, rfl⟩)
      rw [ha_n, HilbertBasis.repr_apply_apply]
      refine Submodule.span_induction (p := fun y _ ↦ ⟪ea n, y⟫_ℂ = 0) ?_ (inner_zero_right _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hpb_mem
      rintro _ ⟨k, hk : lam k = μ, rfl⟩
      exact ea.orthonormal.2 fun hnk ↦ hn (hfin.mem_toFinset.mpr (hnk ▸ hk))
  have hsq_pa : ‖pa‖ ^ 2 = ∑ m ∈ hfin.toFinset, ‖ea.repr ψ m‖ ^ 2 :=
    hsq_sum ea (fun m ↦ ea.repr ψ m)
  have hsq_pb : ‖pb‖ ^ 2 = ∑ m ∈ hfin.toFinset, ‖eb.repr ψ m‖ ^ 2 :=
    hsq_sum eb (fun m ↦ eb.repr ψ m)
  have hsum_eq : (∑ m ∈ hfin.toFinset, ‖ea.repr ψ m‖ ^ 2) =
      ∑ m ∈ hfin.toFinset, ‖eb.repr ψ m‖ ^ 2 := by
    rw [← hsq_pa, ← hsq_pb, hpa_pb]
  have hrw : ∀ ex : HilbertBasis ℕ ℂ H,
      (∑' m : ℕ, if lam m = μ then ‖ex.repr ψ m‖ ^ 2 else 0) =
        ∑ m ∈ hfin.toFinset, ‖ex.repr ψ m‖ ^ 2 := fun ex ↦ by
    rw [tsum_eq_sum (s := hfin.toFinset)]
    · exact Finset.sum_congr rfl fun m hm ↦ by
        have hEq : lam m = μ := hfin.mem_toFinset.mp hm
        simp only [hEq, ↓reduceIte]
    · intro m hm; exact ite_eq_right_iff.mpr fun hEq ↦ absurd (hfin.mem_toFinset.mpr hEq) hm
  rw [hrw ea, hrw eb, hsum_eq]

private lemma summable_abs_mul_repr_sq_of_isOrderedEigenbasis {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) {ea eb : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (ha : A.IsOrderedEigenbasis ea lam) (hb : A.IsOrderedEigenbasis eb lam)
    {ψ : H} (hsum_b : Summable (fun m : ℕ ↦ |lam m| * ‖eb.repr ψ m‖ ^ 2)) :
    Summable (fun m : ℕ ↦ |lam m| * ‖ea.repr ψ m‖ ^ 2) := by
  classical
  refine summable_of_sum_le (c := ∑' m : ℕ, |lam m| * ‖eb.repr ψ m‖ ^ 2)
    (fun m ↦ by positivity) fun F ↦ ?_
  let U := F.image lam
  calc ∑ m ∈ F, |lam m| * ‖ea.repr ψ m‖ ^ 2
      = ∑ μ ∈ U, ∑ m ∈ F with lam m = μ, |lam m| * ‖ea.repr ψ m‖ ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := lam) (t := U)
          (fun m hm ↦ Finset.mem_image_of_mem lam hm)]
    _ ≤ ∑ μ ∈ U, |μ| * ∑' m : ℕ, (if lam m = μ then ‖ea.repr ψ m‖ ^ 2 else 0) := by
        refine Finset.sum_le_sum fun μ _ ↦ ?_
        have hrewrite : ∑ m ∈ F with lam m = μ, |lam m| * ‖ea.repr ψ m‖ ^ 2 =
            |μ| * ∑ m ∈ F with lam m = μ, ‖ea.repr ψ m‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
        rw [hrewrite]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg μ)
        have hsum_term : Summable (fun m : ℕ ↦ if lam m = μ then ‖ea.repr ψ m‖ ^ 2 else 0) :=
          (summable_lp_norm_sq (ea.repr ψ)).of_nonneg_of_le
            (fun m ↦ by split_ifs <;> positivity)
            (fun m ↦ by split_ifs <;> simp)
        calc ∑ m ∈ F with lam m = μ, ‖ea.repr ψ m‖ ^ 2
            = ∑ m ∈ F with lam m = μ, (if lam m = μ then ‖ea.repr ψ m‖ ^ 2 else 0) :=
              Finset.sum_congr rfl fun m hm ↦ by
                have hhm : lam m = μ := (Finset.mem_filter.mp hm).2
                simp [hhm]
          _ ≤ ∑' m : ℕ, (if lam m = μ then ‖ea.repr ψ m‖ ^ 2 else 0) :=
              hsum_term.sum_le_tsum _ (fun m _ ↦ by split_ifs <;> positivity)
    _ = ∑ μ ∈ U, |μ| * ∑' m : ℕ, (if lam m = μ then ‖eb.repr ψ m‖ ^ 2 else 0) := by
        simp_rw [eigenspace_level_repr_sq_eq hA ha hb ψ]
    _ ≤ ∑' m : ℕ, |lam m| * ‖eb.repr ψ m‖ ^ 2 := by
        have htsum_eq :
            ∑ μ ∈ U, |μ| * ∑' m : ℕ, (if lam m = μ then ‖eb.repr ψ m‖ ^ 2 else 0) =
              ∑ μ ∈ U, ∑' m : ℕ, (if lam m = μ then |lam m| * ‖eb.repr ψ m‖ ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [← tsum_mul_left]
          exact tsum_congr fun m ↦ by split_ifs with hm <;> simp [hm]
        rw [htsum_eq]
        have hsum_fiber : ∀ μ ∈ U,
            Summable (fun m : ℕ ↦ if lam m = μ then |lam m| * ‖eb.repr ψ m‖ ^ 2 else 0) :=
          fun μ _ ↦ hsum_b.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
            (fun m ↦ by split_ifs <;> [exact le_rfl; positivity])
        rw [← Summable.tsum_finsetSum hsum_fiber]
        refine Summable.tsum_le_tsum (fun m ↦ ?_) (summable_sum hsum_fiber) hsum_b
        by_cases hmU : lam m ∈ U
        · rw [Finset.sum_eq_single (lam m)]
          · simp
          · intro μ _ hμ; simp [Ne.symm hμ]
          · intro habs; exact absurd hmU habs
        · rw [Finset.sum_eq_zero]
          · positivity
          · intro μ hμ; simp [show lam m ≠ μ from fun heq ↦ hmU (heq ▸ hμ)]

/-- On `dom(q_A)`, the spectral quadratic form equals `∑' m, lam m * ‖e.repr ψ m‖ ^ 2` for any
ordered discrete eigenbasis `(e, lam)` of a symmetric operator `A`. -/
theorem spectralQuadForm_eq_tsum_of_isOrderedEigenbasis {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (he : A.IsOrderedEigenbasis e lam) {ψ : H} (hψ : A.MemQuadFormDomain ψ) :
    A.spectralQuadForm ψ = ∑' m : ℕ, lam m * ‖e.repr ψ m‖ ^ 2 := by
  classical
  have hex : ∃ (e' : HilbertBasis ℕ ℂ H) (lam' : ℕ → ℝ), A.IsOrderedEigenbasis e' lam' :=
    ⟨e, lam, he⟩
  set e₀ := hex.choose
  set lam₀ := hex.choose_spec.choose
  have hdef : A.spectralQuadForm ψ = ∑' m : ℕ, lam₀ m * ‖e₀.repr ψ m‖ ^ 2 := by
    unfold spectralQuadForm; exact dite_eq_left hex
  rw [hdef]
  have he₀ : A.IsOrderedEigenbasis e₀ lam₀ := hex.choose_spec.choose_spec
  have hlam_eq : lam₀ = lam := he₀.eq_of_isOrderedEigenbasis hA he
  obtain ⟨e₁, lam₁, he₁, hsum₁⟩ := hψ
  have hlam₁_eq : lam₁ = lam := he₁.eq_of_isOrderedEigenbasis hA he
  have he₀' : A.IsOrderedEigenbasis e₀ lam := by simpa [hlam_eq] using he₀
  have he₁' : A.IsOrderedEigenbasis e₁ lam := by simpa [hlam₁_eq] using he₁
  have hsum_e₁ : Summable (fun m : ℕ ↦ |lam m| * ‖e₁.repr ψ m‖ ^ 2) := by
    simpa [hlam₁_eq] using hsum₁
  have hsum_e₀ := summable_abs_mul_repr_sq_of_isOrderedEigenbasis hA he₀' he₁' hsum_e₁
  have hsum_e := summable_abs_mul_repr_sq_of_isOrderedEigenbasis hA he he₁' hsum_e₁
  have hsigned₀ : Summable (fun m : ℕ ↦ lam m * ‖e₀.repr ψ m‖ ^ 2) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul] using hsum_e₀)
  have hsigned : Summable (fun m : ℕ ↦ lam m * ‖e.repr ψ m‖ ^ 2) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul] using hsum_e)
  rw [hlam_eq, ← (hsigned₀.hasSum.tsum_fiberwise lam).tsum_eq,
    ← (hsigned.hasSum.tsum_fiberwise lam).tsum_eq]
  refine tsum_congr fun μ ↦ ?_
  have hfib : ∀ (ea : HilbertBasis ℕ ℂ H),
      (∑' x : ↑(lam ⁻¹' {μ}), lam x.val * ‖ea.repr ψ x.val‖ ^ 2) =
        μ * ∑' m : ℕ, (if lam m = μ then ‖ea.repr ψ m‖ ^ 2 else 0) := fun ea ↦ by
    rw [tsum_subtype (lam ⁻¹' {μ}) (fun m ↦ lam m * ‖ea.repr ψ m‖ ^ 2), ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : lam m = μ <;> simp [Set.indicator, hm]
  rw [hfib e₀, hfib e, eigenspace_level_repr_sq_eq hA he₀' he ψ μ]

/-- Every vector in `A.domain` lies in `dom(q_A)`. -/
theorem memQuadFormDomain_of_mem_domain {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (he : A.IsOrderedEigenbasis e lam)
    {ψ : H} (hψ : ψ ∈ A.domain) :
    A.MemQuadFormDomain ψ := by
  refine ⟨e, lam, he, ?_⟩
  have hdom : Summable (fun m : ℕ ↦ ((1 : ℝ) / 2) * (‖e.repr ψ m‖ ^ 2 +
      ‖e.repr (A ⟨ψ, hψ⟩) m‖ ^ 2)) :=
    ((summable_lp_norm_sq (e.repr ψ)).add (summable_lp_norm_sq (e.repr (A ⟨ψ, hψ⟩)))).mul_left _
  refine hdom.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
  rw [he.repr_apply hA ⟨ψ, hψ⟩ m, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  nlinarith [sq_nonneg (|lam m| - 1), sq_nonneg ‖e.repr ψ m‖]

/-- On `A.domain`, the spectral quadratic form `q_A(ψ)` equals `Re ⟪ψ, A ψ⟫`. -/
theorem spectralQuadForm_eq_re_inner {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (he : A.IsOrderedEigenbasis e lam)
    {ψ : H} (hψ : ψ ∈ A.domain) :
    A.spectralQuadForm ψ = RCLike.re ⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ := by
  rw [spectralQuadForm_eq_tsum_of_isOrderedEigenbasis hA he
    (memQuadFormDomain_of_mem_domain hA he hψ)]
  have hinner : ⟪ψ, A ⟨ψ, hψ⟩⟫_ℂ = ∑' m : ℕ, star (e.repr ψ m) * e.repr (A ⟨ψ, hψ⟩) m := by
    rw [← e.repr.inner_map_map ψ (A ⟨ψ, hψ⟩), lp.inner_eq_tsum]
    exact tsum_congr fun m ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [hinner, RCLike.re_to_complex, Complex.re_tsum]
  · refine tsum_congr fun m ↦ ?_
    rw [he.repr_apply hA ⟨ψ, hψ⟩ m, ← mul_assoc, mul_comm (star (e.repr ψ m)) (lam m : ℂ),
      mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  · exact (lp.summable_inner (e.repr ψ) (e.repr (A ⟨ψ, hψ⟩))).congr fun m ↦ by
      simp [RCLike.inner_apply, mul_comm]

/-- If all Fourier coefficients of `ψ` along an ordered eigenbasis vanish outside `{m | lam m = μ}`,
then `ψ ∈ A.domain` and `A ψ = μ • ψ`. -/
theorem mem_domain_of_orth_ne_eigenvalue {A : H →ₗ.[ℂ] H}
    {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} (he : A.IsOrderedEigenbasis e lam)
    {ψ : H} {μ : ℝ} (horth : ∀ m : ℕ, lam m ≠ μ → e.repr ψ m = 0) :
    ∃ hψ : ψ ∈ A.domain, A ⟨ψ, hψ⟩ = (μ : ℂ) • ψ := by
  classical
  have hfin : {m : ℕ | lam m = μ}.Finite :=
    (finite_sublevel_of_tendsto he.tendsto_atTop μ).subset fun _ hm ↦ le_of_eq hm
  have hsum : ψ = ∑ m ∈ hfin.toFinset, e.repr ψ m • e m := by
    refine (e.hasSum_repr ψ).unique (hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_)
    rw [Set.Finite.mem_toFinset] at hm
    rw [horth m hm, zero_smul]
  have hmem : ψ ∈ A.domain := by
    rw [hsum]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (he.mem_domain m)
  refine ⟨hmem, ?_⟩
  have happ : ∀ (s : Finset ℕ) (hs : ∑ m ∈ s, e.repr ψ m • e m ∈ A.domain),
      A ⟨∑ m ∈ s, e.repr ψ m • e m, hs⟩ =
        ∑ m ∈ s, e.repr ψ m • A ⟨e m, he.mem_domain m⟩ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      intro hs
      have h0 : (⟨∑ m ∈ (∅ : Finset ℕ), e.repr ψ m • e m, hs⟩ : A.domain) = 0 := by ext; simp
      rw [h0, map_zero, Finset.sum_empty]
    | @insert a s ha ih =>
      intro hs
      have h1 : e.repr ψ a • e a ∈ A.domain := Submodule.smul_mem _ _ (he.mem_domain a)
      have h2 : ∑ x ∈ s, e.repr ψ x • e x ∈ A.domain :=
        Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (he.mem_domain x)
      have heq_sub : (⟨∑ m ∈ insert a s, e.repr ψ m • e m, hs⟩ : A.domain) =
          ⟨e.repr ψ a • e a, h1⟩ + ⟨∑ x ∈ s, e.repr ψ x • e x, h2⟩ := by
        ext; exact Finset.sum_insert ha
      have hsmul : A ⟨e.repr ψ a • e a, h1⟩ = e.repr ψ a • A ⟨e a, he.mem_domain a⟩ :=
        A.map_smul (e.repr ψ a) ⟨e a, he.mem_domain a⟩
      rw [heq_sub, map_add, Finset.sum_insert ha, ih h2, hsmul]
  have hcongr : A ⟨ψ, hmem⟩ =
      A ⟨∑ m ∈ hfin.toFinset, e.repr ψ m • e m,
        Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (he.mem_domain m)⟩ := by
    congr 1; exact Subtype.ext hsum
  rw [hcongr, happ]
  conv_rhs => rw [hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hlam_m : lam m = μ := hfin.mem_toFinset.mp hm
  rw [he.apply_eq m, hlam_m, smul_comm]

/-! ### Lower Ky Fan Trace Inequalities and Rigidity -/

/-- **Bessel-weight residual identity** for an orthonormal `k`-tuple `(φ_0, …, φ_{k-1})` in
`dom(q_A)`. -/
theorem sum_spectralQuadForm_sub_sum_sortedEigenvalue_eq {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (he : A.IsOrderedEigenbasis e lam) {k : ℕ}
    {φ : Fin k → H} (hφ : Orthonormal ℂ φ) (hdom : ∀ j : Fin k, A.MemQuadFormDomain (φ j)) :
    ∑ j : Fin k, A.spectralQuadForm (φ j) - ∑ m ∈ Finset.range k, A.sortedEigenvalue m =
      ∑ m ∈ Finset.range k,
        (A.sortedEigenvalue (k - 1) - A.sortedEigenvalue m) *
          (1 - ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) +
      ∑' m : ℕ,
        (if k ≤ m then
          (A.sortedEigenvalue m - A.sortedEigenvalue (k - 1)) *
            (∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2)
        else 0) := by
  have hlam_eq : A.sortedEigenvalue = lam := he.sortedEigenvalue_eq hA
  rw [hlam_eq]
  let c : ℕ → ℝ := fun m ↦ ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2
  have hc_sum_m : ∀ j : Fin k, HasSum (fun m : ℕ ↦ ‖e.repr (φ j) m‖ ^ 2) 1 := fun j ↦ by
    have h1 := e.repr.norm_map (φ j)
    rw [hφ.1 j] at h1
    simpa [h1] using hasSum_lp_norm_sq (e.repr (φ j))
  have hc_hasSum : HasSum c (k : ℝ) := by
    simpa [c] using hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) ↦ hc_sum_m j
  have hsumm_j : ∀ j : Fin k, Summable (fun m : ℕ ↦ lam m * ‖e.repr (φ j) m‖ ^ 2) := fun j ↦ by
    obtain ⟨e₁, lam₁, he₁, hsum₁⟩ := hdom j
    have hlam₁ : lam₁ = lam := he₁.eq_of_isOrderedEigenbasis hA he
    have he₁' : A.IsOrderedEigenbasis e₁ lam := by simpa [hlam₁] using he₁
    have habs := summable_abs_mul_repr_sq_of_isOrderedEigenbasis hA he he₁'
      (by simpa [hlam₁] using hsum₁)
    exact Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul] using habs)
  have hsumm_lam_c : Summable (fun m : ℕ ↦ lam m * c m) := by
    have : (fun m : ℕ ↦ lam m * c m) = fun m ↦ ∑ j : Fin k, lam m * ‖e.repr (φ j) m‖ ^ 2 := by
      ext m; simp [c, Finset.mul_sum]
    rw [this]; exact summable_sum fun j _ ↦ hsumm_j j
  have hq_eq : ∑ j : Fin k, A.spectralQuadForm (φ j) = ∑' m : ℕ, lam m * c m := by
    simp_rw [spectralQuadForm_eq_tsum_of_isOrderedEigenbasis hA he (hdom _),
      ← Summable.tsum_finsetSum (fun j _ ↦ hsumm_j j), c, Finset.mul_sum]
  have htail_eq :
      ∑ m ∈ Finset.range k, (1 - c m) = ∑' m : ℕ, (if k ≤ m then c m else 0) := by
    have hsplit := hc_hasSum.summable.sum_add_tsum_compl (s := Finset.range k)
    rw [tsum_subtype (Finset.range k)ᶜ c, hc_hasSum.tsum_eq] at hsplit
    have hind : (∑' m : ℕ, (Finset.range k : Set ℕ)ᶜ.indicator c m) =
        ∑' m : ℕ, (if k ≤ m then c m else 0) :=
      tsum_congr fun m ↦ by
        simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
    rw [hind] at hsplit
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith
  have hsum_c_tail : Summable (fun m : ℕ ↦ if k ≤ m then c m else 0) :=
    hc_hasSum.summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by
        split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_lam_tail : Summable (fun m : ℕ ↦ if k ≤ m then lam m * c m else 0) :=
    hsumm_lam_c.norm.of_norm_bounded_eventually
      (Filter.Eventually.of_forall fun m ↦ by
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _)
  have hsplit_lam : ∑' m : ℕ, lam m * c m =
      ∑ m ∈ Finset.range k, lam m * c m + ∑' m : ℕ, (if k ≤ m then lam m * c m else 0) := by
    have hs := hsumm_lam_c.sum_add_tsum_compl (s := Finset.range k)
    rw [tsum_subtype (Finset.range k)ᶜ (fun m ↦ lam m * c m)] at hs
    have hind : (∑' m : ℕ, (Finset.range k : Set ℕ)ᶜ.indicator (fun m ↦ lam m * c m) m) =
        ∑' m : ℕ, (if k ≤ m then lam m * c m else 0) :=
      tsum_congr fun m ↦ by
        simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
    linarith
  have htail_diff :
      ∑' m : ℕ, (if k ≤ m then (lam m - lam (k - 1)) * c m else 0) =
        ∑' m : ℕ, (if k ≤ m then lam m * c m else 0) -
          lam (k - 1) * ∑' m : ℕ, (if k ≤ m then c m else 0) := by
    have h1 : (fun m : ℕ ↦ if k ≤ m then (lam m - lam (k - 1)) * c m else 0) =
        fun m : ℕ ↦ (if k ≤ m then lam m * c m else 0) -
          lam (k - 1) * (if k ≤ m then c m else 0) := by
      ext m; split_ifs <;> ring
    rw [h1, Summable.tsum_sub hsum_lam_tail (hsum_c_tail.mul_left _), tsum_mul_left]
  change ∑ j : Fin k, A.spectralQuadForm (φ j) - ∑ m ∈ Finset.range k, lam m =
    ∑ m ∈ Finset.range k, (lam (k - 1) - lam m) * (1 - c m) +
    ∑' m : ℕ, (if k ≤ m then (lam m - lam (k - 1)) * c m else 0)
  rw [hq_eq, hsplit_lam, htail_diff, ← htail_eq]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring_nf

private lemma bessel_sum_le_one {e : HilbertBasis ℕ ℂ H} {k : ℕ}
    {φ : Fin k → H} (hφ : Orthonormal ℂ φ) (m : ℕ) :
    ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2 ≤ 1 := by
  have hbessel := hφ.sum_inner_products_le (e m) (s := Finset.univ)
  rw [e.orthonormal.1 m, one_pow] at hbessel
  convert hbessel using 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm, Complex.norm_conj]

/-- **Unbounded lower Ky Fan trace inequality** in spectral quadratic-form version: for any
orthonormal `k`-tuple `(φ_0, …, φ_{k-1})` in `dom(q_A)`,
`∑_{j < k} λ_j(A) ≤ ∑_{j < k} q_A(φ_j)`. -/
theorem sum_sortedEigenvalue_le_sum_spectralQuadForm {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (he : A.IsOrderedEigenbasis e lam) {k : ℕ}
    {φ : Fin k → H} (hφ : Orthonormal ℂ φ) (hdom : ∀ j : Fin k, A.MemQuadFormDomain (φ j)) :
    ∑ m ∈ Finset.range k, A.sortedEigenvalue m ≤ ∑ j : Fin k, A.spectralQuadForm (φ j) := by
  have hid := sum_spectralQuadForm_sub_sum_sortedEigenvalue_eq hA he hφ hdom
  have hlam_eq : A.sortedEigenvalue = lam := he.sortedEigenvalue_eq hA
  rw [hlam_eq] at hid ⊢
  have h1 : 0 ≤ ∑ m ∈ Finset.range k,
      (lam (k - 1) - lam m) * (1 - ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) :=
    Finset.sum_nonneg fun m hm ↦ mul_nonneg
      (sub_nonneg.mpr (he.monotone (Nat.le_pred_of_lt (Finset.mem_range.mp hm))))
      (sub_nonneg.mpr (bessel_sum_le_one hφ m))
  have h2 : 0 ≤ ∑' m : ℕ,
      (if k ≤ m then (lam m - lam (k - 1)) * (∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) else 0) := by
    refine tsum_nonneg fun m ↦ ?_
    split_ifs with hm
    · exact mul_nonneg (sub_nonneg.mpr (he.monotone ((Nat.sub_le k 1).trans hm)))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · exact le_rfl
  linarith

/-- **Unbounded lower Ky Fan trace inequality** on `A.domain`: for any orthonormal `k`-tuple
`(φ_0, …, φ_{k-1})` in `A.domain`, `∑_{j < k} λ_j(A) ≤ ∑_{j < k} Re ⟪φ_j, A φ_j⟫`. -/
theorem sum_sortedEigenvalue_le_sum_re_inner {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (he : A.IsOrderedEigenbasis e lam) {k : ℕ}
    {φ : Fin k → H} (hφ : Orthonormal ℂ φ) (hdom : ∀ j : Fin k, φ j ∈ A.domain) :
    ∑ m ∈ Finset.range k, A.sortedEigenvalue m ≤
      ∑ j : Fin k, RCLike.re ⟪φ j, A ⟨φ j, hdom j⟩⟫_ℂ := by
  have hq : ∀ j : Fin k, A.spectralQuadForm (φ j) = RCLike.re ⟪φ j, A ⟨φ j, hdom j⟩⟫_ℂ :=
    fun j ↦ spectralQuadForm_eq_re_inner hA he (hdom j)
  simp_rw [← hq]
  exact sum_sortedEigenvalue_le_sum_spectralQuadForm hA he hφ
    (fun j ↦ memQuadFormDomain_of_mem_domain hA he (hdom j))

/-- **Spectral-gap rigidity**: if `k ≥ 1` and `λ_{k-1}(A) < λ_k(A)`, an orthonormal `k`-tuple
`(φ_0, …, φ_{k-1})` in `dom(q_A)` attains `∑_{j < k} q_A(φ_j) = ∑_{j < k} λ_j(A)` if and only if
`span {φ_0, …, φ_{k-1}} = span {e_0, …, e_{k-1}}`. -/
theorem eq_iff_span_eq_of_spectralGap {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (he : A.IsOrderedEigenbasis e lam) {k : ℕ} (hk : 1 ≤ k)
    (hgap : A.sortedEigenvalue (k - 1) < A.sortedEigenvalue k)
    {φ : Fin k → H} (hφ : Orthonormal ℂ φ) (hdom : ∀ j : Fin k, A.MemQuadFormDomain (φ j)) :
    ∑ j : Fin k, A.spectralQuadForm (φ j) = ∑ m ∈ Finset.range k, A.sortedEigenvalue m ↔
      Submodule.span ℂ (Set.range φ) =
        Submodule.span ℂ (Set.range fun j : Fin k ↦ e j) := by
  have hlam_eq : A.sortedEigenvalue = lam := he.sortedEigenvalue_eq hA
  rw [hlam_eq] at hgap ⊢
  constructor
  · intro heq
    have hid := sum_spectralQuadForm_sub_sum_sortedEigenvalue_eq hA he hφ hdom
    rw [hlam_eq] at hid
    have hzero :
        ∑ m ∈ Finset.range k,
          (lam (k - 1) - lam m) * (1 - ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) +
        ∑' m : ℕ,
          (if k ≤ m then (lam m - lam (k - 1)) * (∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2)
           else 0) = 0 := by linarith
    have h1_nonneg : 0 ≤ ∑ m ∈ Finset.range k,
        (lam (k - 1) - lam m) * (1 - ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) :=
      Finset.sum_nonneg fun m hm ↦ mul_nonneg
        (sub_nonneg.mpr (he.monotone (Nat.le_sub_one_of_lt (Finset.mem_range.mp hm))))
        (sub_nonneg.mpr (bessel_sum_le_one hφ m))
    have hsumm_tail : Summable (fun m : ℕ ↦
        if k ≤ m then (lam m - lam (k - 1)) * (∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) else 0) := by
      have hsumm_j : ∀ j : Fin k, Summable (fun m : ℕ ↦ |lam m| * ‖e.repr (φ j) m‖ ^ 2) := by
        intro j
        obtain ⟨e₁, lam₁, he₁, hsum₁⟩ := hdom j
        have hlam₁ : lam₁ = lam := he₁.eq_of_isOrderedEigenbasis hA he
        have he₁' : A.IsOrderedEigenbasis e₁ lam := by simpa [hlam₁] using he₁
        exact summable_abs_mul_repr_sq_of_isOrderedEigenbasis hA he he₁'
          (by simpa [hlam₁] using hsum₁)
      have hsumm_c : Summable (fun m : ℕ ↦ ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) :=
        summable_sum fun j _ ↦ summable_lp_norm_sq (e.repr (φ j))
      have hsumm_lc : Summable (fun m : ℕ ↦ |lam m| * ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) := by
        have : (fun m : ℕ ↦ |lam m| * ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) =
            fun m ↦ ∑ j : Fin k, |lam m| * ‖e.repr (φ j) m‖ ^ 2 := by ext m; simp [Finset.mul_sum]
        rw [this]; exact summable_sum fun j _ ↦ hsumm_j j
      refine (hsumm_lc.add (hsumm_c.mul_left |lam (k - 1)|)).of_nonneg_of_le
        (fun m ↦ by
          split_ifs with hm
          · exact mul_nonneg (sub_nonneg.mpr (he.monotone ((Nat.sub_le k 1).trans hm)))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          · exact le_rfl)
        (fun m ↦ by
          split_ifs with hm
          · have habs : lam m - lam (k - 1) ≤ |lam m| + |lam (k - 1)| := by
              linarith [le_abs_self (lam m), neg_abs_le (lam (k - 1))]
            have hcs : 0 ≤ ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            nlinarith
          · positivity)
    have h2_nonneg : 0 ≤ ∑' m : ℕ,
        (if k ≤ m then (lam m - lam (k - 1)) * (∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) else 0) :=
      tsum_nonneg fun m ↦ by
        split_ifs with hm
        · exact mul_nonneg (sub_nonneg.mpr (he.monotone ((Nat.sub_le k 1).trans hm)))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · exact le_rfl
    have h2_zero : ∑' m : ℕ,
        (if k ≤ m then (lam m - lam (k - 1)) * (∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) else 0) = 0 := by
      linarith
    have hterm_zero : ∀ m ≥ k, ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2 = 0 := by
      intro m hm
      have hterm_nonneg : ∀ n : ℕ, 0 ≤
          (if k ≤ n then (lam n - lam (k - 1)) * (∑ j : Fin k, ‖e.repr (φ j) n‖ ^ 2) else 0) := by
        intro n
        split_ifs with hn
        · exact mul_nonneg (sub_nonneg.mpr (he.monotone ((Nat.sub_le k 1).trans hn)))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · exact le_rfl
      have hle_z : (if k ≤ m then (lam m - lam (k - 1)) *
          (∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) else 0) ≤ 0 := by
        calc (if k ≤ m then (lam m - lam (k - 1)) *
              (∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) else 0)
            ≤ ∑' n : ℕ, (if k ≤ n then (lam n - lam (k - 1)) *
              (∑ j : Fin k, ‖e.repr (φ j) n‖ ^ 2) else 0) :=
              hsumm_tail.le_tsum m fun n _ ↦ hterm_nonneg n
          _ = 0 := h2_zero
      have hz : (if k ≤ m then (lam m - lam (k - 1)) *
          (∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) else 0) = 0 :=
        le_antisymm hle_z (hterm_nonneg m)
      simp only [hm, ↓reduceIte, mul_eq_zero] at hz
      refine hz.resolve_left ?_
      have hlt : lam (k - 1) < lam m := lt_of_lt_of_le hgap (he.monotone hm)
      linarith
    have hsub_le : Submodule.span ℂ (Set.range φ) ≤
        Submodule.span ℂ (Set.range fun j : Fin k ↦ e j) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hrepr_zero : ∀ m ≥ k, e.repr (φ j) m = 0 := by
        intro m hm
        have hsum_z := hterm_zero m hm
        have hle := Finset.single_le_sum (f := fun i : Fin k ↦ ‖e.repr (φ i) m‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        have hsq_z : ‖e.repr (φ j) m‖ ^ 2 = 0 := le_antisymm (hle.trans hsum_z.le) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_z)
      have hfin_sum : ∑ m ∈ Finset.range k, e.repr (φ j) m • e m = φ j := by
        refine ((e.hasSum_repr (φ j)).unique (hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_)).symm
        rw [Finset.mem_range, not_lt] at hm
        rw [hrepr_zero m hm, zero_smul]
      rw [← hfin_sum]
      refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨m, Finset.mem_range.mp hm⟩, rfl⟩
    have hcomp : (fun j : Fin k ↦ e j) = (⇑e ∘ fun j : Fin k ↦ (j : ℕ)) := rfl
    have hdim_e : Module.finrank ℂ (Submodule.span ℂ (Set.range fun j : Fin k ↦ e j)) = k := by
      rw [hcomp, finrank_span_eq_card
        (e.orthonormal.linearIndependent.comp (fun j : Fin k ↦ (j : ℕ)) Fin.val_injective),
        Fintype.card_fin]
    have hfin_e : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j : Fin k ↦ e j)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_eq hsub_le ?_
    rw [finrank_span_eq_card hφ.linearIndependent, Fintype.card_fin, hdim_e]
  · intro hspan
    have hid := sum_spectralQuadForm_sub_sum_sortedEigenvalue_eq hA he hφ hdom
    rw [hlam_eq] at hid
    have hsupp_lt : ∀ (j : Fin k) (m : ℕ), k ≤ m → e.repr (φ j) m = 0 := by
      intro j m hm
      have hmem : φ j ∈ Submodule.span ℂ (Set.range fun i : Fin k ↦ e i) := by
        rw [← hspan]; exact Submodule.subset_span ⟨j, rfl⟩
      rw [HilbertBasis.repr_apply_apply]
      refine Submodule.span_induction (p := fun y _ ↦ ⟪e m, y⟫_ℂ = 0) ?_ (inner_zero_right _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hmem
      rintro _ ⟨i, rfl⟩
      exact e.orthonormal.2 (by omega)
    have hsum_one_lt : ∀ m ∈ Finset.range k, ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2 = 1 := by
      have hc_sum_m : ∀ j : Fin k, HasSum (fun m : ℕ ↦ ‖e.repr (φ j) m‖ ^ 2) 1 := by
        intro j
        have h1 := e.repr.norm_map (φ j)
        rw [hφ.1 j] at h1
        simpa [h1] using hasSum_lp_norm_sq (e.repr (φ j))
      have htot : ∑ m ∈ Finset.range k, ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2 = (k : ℝ) := by
        rw [Finset.sum_comm]
        have h1 : ∀ j : Fin k, ∑ m ∈ Finset.range k, ‖e.repr (φ j) m‖ ^ 2 = 1 := by
          intro j
          refine ((hc_sum_m j).unique (hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_)).symm
          rw [Finset.mem_range, not_lt] at hm
          simp [hsupp_lt j m hm]
        simp [h1]
      intro m hm
      by_contra! hne
      have hlt : ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2 < 1 :=
        lt_of_le_of_ne (bessel_sum_le_one hφ m) hne
      have hsum_lt : ∑ i ∈ Finset.range k, ∑ j : Fin k, ‖e.repr (φ j) i‖ ^ 2 <
          ∑ _i ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_lt_sum (fun i _ ↦ bessel_sum_le_one hφ i) ⟨m, hm, hlt⟩
      simp at hsum_lt
      linarith
    have htail_zero : ∑' m : ℕ, (if k ≤ m then
        (lam m - lam (k - 1)) * (∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) else 0) = 0 := by
      have hz : ∀ m : ℕ, (if k ≤ m then
          (lam m - lam (k - 1)) * (∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) else 0) = 0 := by
        intro m
        split_ifs with hm
        · simp [hsupp_lt _ m hm]
        · rfl
      simp_rw [hz, tsum_zero]
    have hfront_zero : ∑ m ∈ Finset.range k,
        (lam (k - 1) - lam m) * (1 - ∑ j : Fin k, ‖e.repr (φ j) m‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [hsum_one_lt m hm]
    have hlt_k : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
    linarith [hlt_k]

private lemma abel_sum_fin_succ {n : ℕ} (a w : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), a j * w j =
      ∑ j : Fin n, a j.castSucc * (w j.castSucc - w (Fin.last n)) +
        w (Fin.last n) * (∑ j : Fin n, a j.castSucc + a (Fin.last n)) := by
  rw [Fin.sum_univ_castSucc]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.mul_sum]
  ring_nf

/-- **Weighted lower Ky Fan inequality**: for nonincreasing nonnegative weights
`w_0 ≥ w_1 ≥ ⋯ ≥ w_{d-1} ≥ 0` and any orthonormal `d`-tuple `(φ_0, …, φ_{d-1})` in `dom(q_A)`,
`∑_{j < d} λ_j(A) w_j ≤ ∑_{j < d} q_A(φ_j) w_j`. -/
theorem weighted_sum_sortedEigenvalue_le {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (he : A.IsOrderedEigenbasis e lam) {d : ℕ}
    {w : Fin d → ℝ} (hw_anti : Antitone w) (hw_nonneg : ∀ j : Fin d, 0 ≤ w j)
    {φ : Fin d → H} (hφ : Orthonormal ℂ φ) (hdom : ∀ j : Fin d, A.MemQuadFormDomain (φ j)) :
    ∑ j : Fin d, A.sortedEigenvalue j * w j ≤ ∑ j : Fin d, A.spectralQuadForm (φ j) * w j := by
  induction d with
  | zero => simp
  | succ n ih =>
    let φ' : Fin n → H := fun j ↦ φ j.castSucc
    let w' : Fin n → ℝ := fun j ↦ w j.castSucc - w (Fin.last n)
    have hφ' : Orthonormal ℂ φ' := hφ.comp Fin.castSucc (Fin.castSucc_injective n)
    have hw'_anti : Antitone w' := fun i j hij ↦ sub_le_sub_right (hw_anti hij) _
    have hw'_nonneg : ∀ j : Fin n, 0 ≤ w' j := fun j ↦
      sub_nonneg.mpr (hw_anti (Fin.le_last j.castSucc))
    have hih := ih hw'_anti hw'_nonneg hφ' (fun j ↦ hdom j.castSucc)
    have hfull := sum_sortedEigenvalue_le_sum_spectralQuadForm hA he hφ hdom
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_castSucc] at hfull
    rw [abel_sum_fin_succ (fun j : Fin (n + 1) ↦ A.sortedEigenvalue j) w,
      abel_sum_fin_succ (fun j : Fin (n + 1) ↦ A.spectralQuadForm (φ j)) w]
    simp only [Fin.val_castSucc, Fin.val_last] at hfull ⊢
    have h1 : w (Fin.last n) *
        (∑ j : Fin n, A.sortedEigenvalue j + A.sortedEigenvalue n) ≤
        w (Fin.last n) *
          (∑ j : Fin n, A.spectralQuadForm (φ j.castSucc) + A.spectralQuadForm (φ (Fin.last n))) :=
      mul_le_mul_of_nonneg_left hfull (hw_nonneg (Fin.last n))
    linarith

/-- **Eigenvector rigidity under strictly decreasing positive weights**: when
`w_0 > w_1 > ⋯ > w_{d-1} > 0`, an orthonormal `d`-tuple `(φ_0, …, φ_{d-1})` in `dom(q_A)` attains
`∑_{j < d} q_A(φ_j) w_j = ∑_{j < d} λ_j(A) w_j` if and only if each `φ_j ∈ A.domain` is an
eigenvector of `A` with eigenvalue `λ_j(A)` (even when eigenvalues of `A` have multiplicity > 1). -/
theorem weighted_sum_eq_iff_eigenvector_of_strictAnti {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (he : A.IsOrderedEigenbasis e lam) {d : ℕ}
    {w : Fin d → ℝ} (hw_strict : StrictAnti w) (hw_pos : ∀ j : Fin d, 0 < w j)
    {φ : Fin d → H} (hφ : Orthonormal ℂ φ) (hdom : ∀ j : Fin d, A.MemQuadFormDomain (φ j)) :
    ∑ j : Fin d, A.spectralQuadForm (φ j) * w j = ∑ j : Fin d, A.sortedEigenvalue j * w j ↔
      ∀ j : Fin d, ∃ hj : φ j ∈ A.domain,
        A ⟨φ j, hj⟩ = (A.sortedEigenvalue j : ℂ) • φ j := by
  classical
  have hlam_eq : A.sortedEigenvalue = lam := he.sortedEigenvalue_eq hA
  constructor
  · intro heq
    have hq_diag : ∀ j : Fin d, A.spectralQuadForm (φ j) = A.sortedEigenvalue j := by
      induction d with
      | zero => intro j; exact Fin.elim0 j
      | succ n ih =>
        let φ' : Fin n → H := fun j ↦ φ j.castSucc
        let w' : Fin n → ℝ := fun j ↦ w j.castSucc - w (Fin.last n)
        have hφ' : Orthonormal ℂ φ' := hφ.comp Fin.castSucc (Fin.castSucc_injective n)
        have hw'_strict : StrictAnti w' := fun i j hij ↦ sub_lt_sub_right (hw_strict hij) _
        have hw'_pos : ∀ j : Fin n, 0 < w' j := fun j ↦
          sub_pos.mpr (hw_strict (Fin.castSucc_lt_last j))
        have hle1 := weighted_sum_sortedEigenvalue_le hA he hw'_strict.antitone
          (fun j ↦ (hw'_pos j).le) hφ' (fun j ↦ hdom j.castSucc)
        have hfull := sum_sortedEigenvalue_le_sum_spectralQuadForm hA he hφ hdom
        rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_castSucc] at hfull
        have hlast_pos : 0 < w (Fin.last n) := hw_pos (Fin.last n)
        rw [abel_sum_fin_succ (fun j : Fin (n + 1) ↦ A.spectralQuadForm (φ j)) w,
          abel_sum_fin_succ (fun j : Fin (n + 1) ↦ A.sortedEigenvalue j) w] at heq
        simp only [Fin.val_castSucc, Fin.val_last] at heq hfull
        have hprod_le :
            w (Fin.last n) *
              (∑ j : Fin n, A.sortedEigenvalue j + A.sortedEigenvalue n) ≤
            w (Fin.last n) *
              (∑ j : Fin n, A.spectralQuadForm (φ j.castSucc) +
                A.spectralQuadForm (φ (Fin.last n))) :=
          mul_le_mul_of_nonneg_left hfull hlast_pos.le
        have heq_prefix :
            ∑ j : Fin n, A.spectralQuadForm (φ' j) * w' j =
              ∑ j : Fin n, A.sortedEigenvalue j * w' j := by
          dsimp only [φ', w']; linarith
        have heq_full :
            ∑ j : Fin n, A.spectralQuadForm (φ j.castSucc) +
              A.spectralQuadForm (φ (Fin.last n)) =
              ∑ j : Fin n, A.sortedEigenvalue j + A.sortedEigenvalue n := by
          have : w (Fin.last n) *
              ((∑ j : Fin n, A.spectralQuadForm (φ j.castSucc) +
                A.spectralQuadForm (φ (Fin.last n))) -
               (∑ j : Fin n, A.sortedEigenvalue j + A.sortedEigenvalue n)) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hlast_pos.ne')
        have hih_res := ih hw'_strict hw'_pos hφ' (fun j ↦ hdom j.castSucc) heq_prefix
        intro j
        refine Fin.lastCases ?_ (fun i ↦ hih_res i) j
        simp only [Fin.val_last]
        have hsum_n : ∑ i : Fin n, A.spectralQuadForm (φ i.castSucc) =
            ∑ i : Fin n, A.sortedEigenvalue i :=
          Finset.sum_congr rfl fun i _ ↦ hih_res i
        linarith
    have hprefix_eq : ∀ k : ℕ, (hk : k ≤ d) →
        ∑ i : Fin k, A.spectralQuadForm (φ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) =
          ∑ m ∈ Finset.range k, A.sortedEigenvalue m := by
      intro k hk
      simp_rw [hq_diag, Fin.sum_univ_eq_sum_range]
    intro j
    rw [hlam_eq]
    refine mem_domain_of_orth_ne_eigenvalue he fun m hm ↦ ?_
    let μ := lam j
    have hj_lt : j.val < d := j.isLt
    have horth_lt : ∀ n : ℕ, lam n < μ → e.repr (φ j) n = 0 := by
      intro n hn_lt
      have hn_lt_j : n < j.val := by
        by_contra! hle
        linarith [he.monotone hle]
      let S := (Finset.range (j.val + 1)).filter (fun q ↦ lam q = μ)
      have hS : S.Nonempty :=
        ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩⟩
      let p := S.min' hS
      have hp_mem : p ∈ S := Finset.min'_mem S hS
      have hp_le : p ≤ j.val :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1)
      have hp_eq : lam p = μ := (Finset.mem_filter.mp hp_mem).2
      have hn_lt_p : n < p := by
        by_contra! hle
        linarith [he.monotone hle, hp_eq]
      have hp_pos : 1 ≤ p := by omega
      have hgap_p : A.sortedEigenvalue (p - 1) < A.sortedEigenvalue p := by
        rw [hlam_eq]
        by_contra! hge
        have heq_p : lam (p - 1) = μ :=
          (le_antisymm (he.monotone (Nat.sub_le p 1)) hge).trans hp_eq
        have hp1_mem : p - 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq_p⟩
        exact Nat.not_lt_of_ge (Finset.min'_le S (p - 1) hp1_mem) (by omega)
      let φp : Fin p → H := fun i ↦ φ ⟨i.val, by omega⟩
      have hφp : Orthonormal ℂ φp :=
        hφ.comp (fun i : Fin p ↦ (⟨i.val, by omega⟩ : Fin d)) (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
      have hspan_p := (eq_iff_span_eq_of_spectralGap hA he hp_pos hgap_p hφp
        (fun i ↦ hdom _)).mp (hprefix_eq p (by omega))
      have he_mem : e n ∈ Submodule.span ℂ (Set.range φp) := by
        rw [hspan_p]; exact Submodule.subset_span ⟨⟨n, hn_lt_p⟩, rfl⟩
      rw [HilbertBasis.repr_apply_apply]
      have h0 : ⟪φ j, e n⟫_ℂ = 0 := by
        refine Submodule.span_induction (p := fun y _ ↦ ⟪φ j, y⟫_ℂ = 0) ?_ (inner_zero_right _)
          (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
          (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) he_mem
        rintro _ ⟨i, rfl⟩
        exact hφ.2 (by simp [Fin.ext_iff]; omega)
      rw [← inner_conj_symm, h0]; simp
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · exact horth_lt m hlt
    · obtain ⟨e₁, lam₁, he₁, hsum₁⟩ := hdom j
      have hlam₁ : lam₁ = lam := he₁.eq_of_isOrderedEigenbasis hA he
      have he₁' : A.IsOrderedEigenbasis e₁ lam := by simpa [hlam₁] using he₁
      have habs := summable_abs_mul_repr_sq_of_isOrderedEigenbasis hA he he₁'
        (by simpa [hlam₁] using hsum₁)
      have hsumm_lam : Summable (fun n : ℕ ↦ lam n * ‖e.repr (φ j) n‖ ^ 2) :=
        Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul] using habs)
      have hsumm_norm : Summable (fun n : ℕ ↦ ‖e.repr (φ j) n‖ ^ 2) :=
        summable_lp_norm_sq (e.repr (φ j))
      have hq_val : ∑' n : ℕ, lam n * ‖e.repr (φ j) n‖ ^ 2 = μ := by
        rw [← spectralQuadForm_eq_tsum_of_isOrderedEigenbasis hA he (hdom j), hq_diag j, hlam_eq]
      have hnorm_val : ∑' n : ℕ, ‖e.repr (φ j) n‖ ^ 2 = 1 := by
        have h1 := e.repr.norm_map (φ j)
        rw [hφ.1 j] at h1
        simpa [h1] using (hasSum_lp_norm_sq (e.repr (φ j))).tsum_eq
      have hdiff_sum : Summable (fun n : ℕ ↦ (lam n - μ) * ‖e.repr (φ j) n‖ ^ 2) := by
        have : (fun n : ℕ ↦ (lam n - μ) * ‖e.repr (φ j) n‖ ^ 2) =
            fun n : ℕ ↦ lam n * ‖e.repr (φ j) n‖ ^ 2 - μ * ‖e.repr (φ j) n‖ ^ 2 := by
          ext n; ring
        rw [this]; exact hsumm_lam.sub (hsumm_norm.mul_left μ)
      have hdiff_zero : ∑' n : ℕ, (lam n - μ) * ‖e.repr (φ j) n‖ ^ 2 = 0 := by
        have : (fun n : ℕ ↦ (lam n - μ) * ‖e.repr (φ j) n‖ ^ 2) =
            fun n : ℕ ↦ lam n * ‖e.repr (φ j) n‖ ^ 2 - μ * ‖e.repr (φ j) n‖ ^ 2 := by
          ext n; ring
        rw [this, Summable.tsum_sub hsumm_lam (hsumm_norm.mul_left μ), tsum_mul_left,
          hq_val, hnorm_val]
        ring
      have hnonneg : ∀ n : ℕ, 0 ≤ (lam n - μ) * ‖e.repr (φ j) n‖ ^ 2 := by
        intro n
        by_cases hlt_n : lam n < μ
        · simp [horth_lt n hlt_n]
        · push Not at hlt_n
          exact mul_nonneg (sub_nonneg.mpr hlt_n) (sq_nonneg _)
      have hle_zero : (lam m - μ) * ‖e.repr (φ j) m‖ ^ 2 ≤ 0 := by
        calc (lam m - μ) * ‖e.repr (φ j) m‖ ^ 2
            ≤ ∑' n : ℕ, (lam n - μ) * ‖e.repr (φ j) n‖ ^ 2 :=
              hdiff_sum.le_tsum m fun n _ ↦ hnonneg n
          _ = 0 := hdiff_zero
      have hz_m : (lam m - μ) * ‖e.repr (φ j) m‖ ^ 2 = 0 := le_antisymm hle_zero (hnonneg m)
      rw [mul_eq_zero] at hz_m
      have hsq_z : ‖e.repr (φ j) m‖ ^ 2 = 0 := hz_m.resolve_left (by linarith)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_z)
  · intro heig
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨hj, happ⟩ := heig j
    rw [spectralQuadForm_eq_re_inner hA he hj, happ, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hφ.1 j, hlam_eq]
    simp

end OrderedEigenbasis

/-! ### Concrete Unbounded Diagonal Witnesses and Sharpness Counterexamples -/

section DiagonalWitnesses

/-- When `ν : ℕ → ℝ` is monotone and diverges to `+∞`, `b` is an ordered discrete eigenbasis of
`b.diagonalPMap (fun m ↦ (ν m : ℂ))` with `sortedEigenvalue = ν`. -/
theorem isOrderedEigenbasis_diagonalPMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) {ν : ℕ → ℝ} (hmono : Monotone ν)
    (htend : Tendsto ν atTop atTop) :
    (b.diagonalPMap (fun m ↦ (ν m : ℂ))).IsOrderedEigenbasis b ν :=
  ⟨hmono, htend, fun m ↦ ⟨b.self_mem_diagonalPMap_domain _ m, b.diagonalPMap_apply_self _ m⟩⟩

/-- **Concrete lower Ky Fan witness** on `ℓ²(ℕ; ℂ)` for `ν_m = m`: the orthonormal pair
`((e_0 + e_2)/√2, e_1)` yields spectral quadratic-form sum `2 > 1 = λ_0 + λ_1`. -/
theorem kyFan_strict_gap_witness :
    let e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
    let D := e.diagonalPMap (fun m : ℕ ↦ ((m : ℝ) : ℂ))
    let φ : Fin 2 → lp (fun _ : ℕ ↦ ℂ) 2 :=
      ![((1 / Real.sqrt 2 : ℝ) : ℂ) • (e 0 + e 2), e 1]
    Orthonormal ℂ φ ∧
      D.sortedEigenvalue 0 + D.sortedEigenvalue 1 = 1 ∧
      D.spectralQuadForm (φ 0) + D.spectralQuadForm (φ 1) = 2 := by
  intro e D φ
  let ν₀ : ℕ → ℝ := fun m ↦ (m : ℝ)
  have hord : D.IsOrderedEigenbasis e ν₀ :=
    isOrderedEigenbasis_diagonalPMap e (fun m n (h : m ≤ n) ↦ Nat.cast_le.mpr h)
      tendsto_natCast_atTop_atTop
  have hadj : D.IsFormalAdjoint D :=
    (e.isSelfAdjoint_diagonalPMap (by rw [IsSelfAdjoint]; ext m; simp)).isFormalAdjoint
  have hsort : D.sortedEigenvalue = ν₀ := hord.sortedEigenvalue_eq hadj
  have hφ0_mem : φ 0 ∈ D.domain :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ (hord.mem_domain 0) (hord.mem_domain 2))
  have hφ1_mem : φ 1 ∈ D.domain := hord.mem_domain 1
  have hdiag : ∀ i : ℕ, ⟪e i, e i⟫_ℂ = 1 := fun i ↦ by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
  have h01 : ⟪e 0, e 1⟫_ℂ = 0 := e.orthonormal.2 (by decide)
  have h21 : ⟪e 2, e 1⟫_ℂ = 0 := e.orthonormal.2 (by decide)
  have h02 : ⟪e 0, e 2⟫_ℂ = 0 := e.orthonormal.2 (by decide)
  have h20 : ⟪e 2, e 0⟫_ℂ = 0 := e.orthonormal.2 (by decide)
  have horth01 : ⟪φ 0, φ 1⟫_ℂ = 0 := by
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left, inner_add_left,
      h01, h21, add_zero, mul_zero]
  have horth10 : ⟪φ 1, φ 0⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth01]; simp
  have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp; linarith
  have hhalf : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, hr]; norm_num
  have hnorm0 : ‖φ 0‖ = 1 := by
    have hsq : ‖φ 0‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hinner : ⟪φ 0, φ 0⟫_ℂ = 1 := by
        simp only [φ, Matrix.cons_val_zero, inner_smul_left, inner_smul_right, inner_add_left,
          inner_add_right, h02, h20, hdiag 0, hdiag 2, add_zero, zero_add, Complex.conj_ofReal]
        linear_combination (2 : ℂ) * hhalf
      exact congrArg Complex.re hinner
    nlinarith [norm_nonneg (φ 0)]
  refine ⟨⟨fun i ↦ ?_, fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩, ?_, ?_⟩
  · fin_cases i
    · exact hnorm0
    · exact e.orthonormal.1 1
  · simp [hsort, ν₀]
  · rw [spectralQuadForm_eq_re_inner hadj hord hφ0_mem,
      spectralQuadForm_eq_re_inner hadj hord hφ1_mem]
    have hD1 : D ⟨φ 1, hφ1_mem⟩ = (1 : ℂ) • e 1 := by
      have h1 : (⟨φ 1, hφ1_mem⟩ : D.domain) = ⟨e 1, hord.mem_domain 1⟩ := rfl
      rw [h1, hord.apply_eq 1]; simp [ν₀]
    have hD0 : D ⟨φ 0, hφ0_mem⟩ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • ((2 : ℂ) • e 2) := by
      rw [show (⟨φ 0, hφ0_mem⟩ : D.domain) = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          (⟨e 0, hord.mem_domain 0⟩ + ⟨e 2, hord.mem_domain 2⟩) from rfl,
        map_smul, map_add, hord.apply_eq 0, hord.apply_eq 2]
      simp [ν₀]
    rw [hD0, hD1]
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left, inner_smul_right,
      inner_add_left, h02, hdiag 1, hdiag 2, zero_add, Complex.conj_ofReal, RCLike.re_to_complex,
      mul_one, Complex.one_re]
    have hre : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = 1 := by
      linear_combination (2 : ℂ) * hhalf
    rw [hre, Complex.one_re]
    norm_num

/-- **Sharpness counterexample without a spectral gap**: for `ν = (0, 1, 1, 2, 3, …)`
(`λ_1 = λ_2 = 1`), the orthonormal pair `(e_0, e_2)` attains the minimal trace `1 = λ_0 + λ_1`
even though `span {e_0, e_2} ≠ span {e_0, e_1}`. -/
theorem kyFan_degenerate_gap_counterexample :
    let e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
    let ν : ℕ → ℝ := fun m ↦ match m with | 0 => 0 | 1 => 1 | k + 2 => (k + 1 : ℝ)
    let D := e.diagonalPMap (fun m ↦ (ν m : ℂ))
    let φ : Fin 2 → lp (fun _ : ℕ ↦ ℂ) 2 := ![e 0, e 2]
    Orthonormal ℂ φ ∧
      D.spectralQuadForm (φ 0) + D.spectralQuadForm (φ 1) =
        D.sortedEigenvalue 0 + D.sortedEigenvalue 1 ∧
      Submodule.span ℂ (Set.range φ) ≠
        Submodule.span ℂ (Set.range fun j : Fin 2 ↦ e j) := by
  intro e ν D φ
  have hmono : Monotone ν := monotone_nat_of_le_succ fun n ↦ by
    rcases n with _ | _ | m <;> norm_num [ν]
  have htend : Tendsto ν atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun B ↦
      let ⟨N, hN⟩ := exists_nat_gt B
      ⟨N + 2, fun n hn ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [show N + 2 + k = (N + k) + 2 by omega]
        have hlt : N ≤ N + k + 1 := by omega
        simpa [ν] using (lt_of_lt_of_le hN (Nat.cast_le.mpr hlt)).le⟩
  have hord : D.IsOrderedEigenbasis e ν := isOrderedEigenbasis_diagonalPMap e hmono htend
  have hadj : D.IsFormalAdjoint D :=
    (e.isSelfAdjoint_diagonalPMap (by rw [IsSelfAdjoint]; ext m; simp)).isFormalAdjoint
  have hsort : D.sortedEigenvalue = ν := hord.sortedEigenvalue_eq hadj
  have hdiag : ∀ i : ℕ, ⟪e i, e i⟫_ℂ = 1 := fun i ↦ by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
  refine ⟨⟨fun i ↦ by fin_cases i <;> exact e.orthonormal.1 _, fun {i j} hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact e.orthonormal.2 (by decide)⟩, ?_, ?_⟩
  · change D.spectralQuadForm (e 0) + D.spectralQuadForm (e 2) =
      D.sortedEigenvalue 0 + D.sortedEigenvalue 1
    rw [spectralQuadForm_eq_re_inner hadj hord (hord.mem_domain 0),
      spectralQuadForm_eq_re_inner hadj hord (hord.mem_domain 2),
      hord.apply_eq 0, hord.apply_eq 2, hsort]
    simp only [ν, inner_smul_right, hdiag 0, hdiag 2, mul_one, RCLike.re_to_complex,
      Complex.ofReal_re]
    norm_num
  · intro heq
    have hb1 : e 1 ∈ Submodule.span ℂ (Set.range φ) := by
      rw [heq]; exact Submodule.subset_span ⟨1, rfl⟩
    have horth : ⟪e 1, e 1⟫_ℂ = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ ⟪e 1, y⟫_ℂ = 0) ?_
        (inner_zero_right _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hb1
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> exact e.orthonormal.2 (by decide)
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 1] at horth
    norm_num at horth

end DiagonalWitnesses

end LinearPMap
