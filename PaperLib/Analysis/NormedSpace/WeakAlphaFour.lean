module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Order.Filter.AtTopBot.Finite
import PaperLib.Analysis.NormedSpace.WeakTopology
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Norming
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Strong Fréchet–Urysohn ($\alpha_4$) Property of Weakly Compact Sets and Dual Null Sequences

This module develops Whitley's separable reduction for antitone sequences of subsets in real and
complex normed spaces, deduces the strong Fréchet–Urysohn ($\alpha_4$) property for weakly compact
sets (including simultaneous convergence of shifted norms), and establishes dual norm-attainment and
existence of weak-$*$ null unit-sphere sequences in infinite-dimensional reflexive real normed
spaces.

## Main declarations

- `NormedSpace.exists_seq_inclusionInDoubleDualWeak_eq_of_antitone`: Whitley's separable reduction
  for an antitone sequence `S : ℕ → Set E`, selecting `u n ∈ S n` whose weak subsequential
  limits map to the prescribed weak-$*$ bidual cluster point.
- `NormedSpace.exists_seq_tendsto_toWeakSpace_of_antitone`: strong Fréchet–Urysohn ($\alpha_4$)
  property for weakly compact sets `X : Set E`.
- `NormedSpace.exists_seq_tendsto_toWeakSpace_and_norm`: simultaneous weak convergence and shifted
  norm convergence `(‖u n - o‖) → r` along an antitone sequence in a weakly compact set.
- `StrongDual.exists_norm_eq_one_apply_eq_one`: every norm-one continuous linear functional on a
  reflexive real normed space attains its norm at a unit vector.
- `StrongDual.exists_seq_norm_one_tendsto_zero`: every infinite-dimensional reflexive real normed
  space admits a weak-$*$ null sequence of unit functionals in `StrongDual ℝ E`.
- `StrongDual.not_exists_seq_norm_one_tendsto_zero_real`: sharpness witness showing infinite
  dimensionality cannot be dropped on `ℝ`.

## References

* Armando W. Gutiérrez, Olavi Nevanlinna, *Subinvariant metric functionals for nonexpansive
  mappings*, arXiv:2407.04234 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology

namespace NormedSpace

section AlphaFour

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Whitley's separable reduction for an antitone sequence of sets `S : ℕ → Set E`: if `φ` lies
in the weak-$*$ closure of the bidual image of `S n` for every `n`, then there exists a sequence
`u n ∈ S n` every weak subsequential limit of which embeds to `φ`. -/
theorem exists_seq_inclusionInDoubleDualWeak_eq_of_antitone
    {S : ℕ → Set E} (hS : Antitone S)
    {φ : WeakDual 𝕜 (StrongDual 𝕜 E)}
    (hφ : φ ∈ ⋂ n, closure (inclusionInDoubleDualWeak 𝕜 E '' (toWeakSpace 𝕜 E '' S n))) :
    ∃ u : ℕ → E, (∀ n, u n ∈ S n) ∧
      ∀ (x : E) (σ : ℕ → ℕ), StrictMono σ →
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u (σ n))) atTop (𝓝 (toWeakSpace 𝕜 E x)) →
        inclusionInDoubleDualWeak 𝕜 E (toWeakSpace 𝕜 E x) = φ := by
  classical
  let : NormedAddCommGroup (StrongDual 𝕜 E) := ContinuousLinearMap.normedAddCommGroup
  let : NormedAddCommGroup (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    ContinuousLinearMap.normedAddCommGroup
  let J := inclusionInDoubleDual 𝕜 E
  let Φ := WeakDual.toStrongDual φ
  let M (s : Finset E) : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    Submodule.span 𝕜 (insert Φ (J '' (s : Set E)))
  have hfinite (s : Finset E) : FiniteDimensional 𝕜 (M s) :=
    FiniteDimensional.span_of_finite 𝕜 ((s.finite_toSet.image J).insert Φ)
  have hnorming (s : Finset E) : ∃ t : Finset (StrongDual 𝕜 E),
      (∀ f ∈ t, ‖f‖ ≤ 1) ∧ ∀ ψ ∈ M s, ∃ f ∈ t, ‖ψ‖ ≤ 2 * ‖ψ f‖ := by
    let := hfinite s
    exact (M s).exists_finset_norming (by norm_num)
  choose t ht hnorm using hnorming
  have happ (n : ℕ) (p : Finset E × Finset (StrongDual 𝕜 E)) :
      ∃ x ∈ S n, ∀ f ∈ p.2 ∪ t p.1, ‖f x - Φ f‖ < 1 / ((n : ℝ) + 1) := by
    let U : Set (WeakDual 𝕜 (StrongDual 𝕜 E)) :=
      ⋂ f ∈ p.2 ∪ t p.1, {ψ | ‖ψ f - φ f‖ < 1 / ((n : ℝ) + 1)}
    have hU : IsOpen U := isOpen_biInter_finset fun f _ ↦
      isOpen_lt ((WeakDual.continuous_eval continuous_id f).sub continuous_const).norm
        continuous_const
    have hφU : φ ∈ U := by
      simp only [U, mem_iInter, mem_ofPred_eq, sub_self, norm_zero]
      intro f _
      positivity
    obtain ⟨_, hxU, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩ :=
      mem_closure_iff.mp (mem_iInter.mp hφ n) U hU hφU
    exact ⟨x, hx, by simpa [U, Φ, inclusionInDoubleDualWeak_apply] using hxU⟩
  choose a ha happly using happ
  let p : ℕ → Finset E × Finset (StrongDual 𝕜 E) :=
    Nat.rec (∅, ∅) (fun n q ↦ (insert (a n q) q.1, q.2 ∪ t q.1))
  let u (n : ℕ) := a n (p n)
  have hp (n : ℕ) : p (n + 1) = (insert (u n) (p n).1, (p n).2 ∪ t (p n).1) := rfl
  have hmono₁ : Monotone (fun n ↦ (p n).1) := monotone_nat_of_le_succ fun n ↦ by
    rw [hp]; exact Finset.subset_insert _ _
  have hmono₂ : Monotone (fun n ↦ (p n).2) := monotone_nat_of_le_succ fun n ↦ by
    rw [hp]; exact Finset.subset_union_left
  refine ⟨u, fun n ↦ ha n (p n), fun x σ hσ hlim ↦ ?_⟩
  have hsubseq_mem (n : ℕ) : u (σ n) ∈ S n := hS (hσ.id_le n) (ha (σ n) (p (σ n)))
  have heval (n : ℕ) (f : StrongDual 𝕜 E) (hf : f ∈ t (p n).1) : Φ f = f x := by
    have happrox : Tendsto (fun m ↦ f (u m) - Φ f) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      have hf' : f ∈ (p m).2 := hmono₂ hm
        (by simpa only [hp] using Finset.mem_union_right (p n).2 hf)
      exact (happly m (p m) f (Finset.mem_union_left _ hf')).le
    have h₁ := ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) f).tendsto
      (toWeakSpace 𝕜 E x)).comp hlim
    have h₂ := happrox.comp hσ.tendsto_atTop
    have hdiff : f x - Φ f = 0 := tendsto_nhds_unique (h₁.sub_const (Φ f)) h₂
    exact (sub_eq_zero.mp hdiff).symm
  let ψ := Φ - J x
  have hzero (n : ℕ) (f : StrongDual 𝕜 E) (hf : f ∈ t (p n).1) : ψ f = 0 := by
    simp [ψ, J, heval n f hf]
  have hMmono : Monotone (fun n ↦ M (p n).1) := fun i j hij ↦
    Submodule.span_mono (insert_subset_insert (image_mono (hmono₁ hij)))
  let L : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    (⨆ n, M (p n).1).topologicalClosure
  have hL : ψ ∈ L := by
    have hΦ : Φ ∈ L := Submodule.le_topologicalClosure _
      ((le_iSup (fun n ↦ M (p n).1) 0) (Submodule.subset_span (mem_insert _ _)))
    have hJu (n : ℕ) : J (u n) ∈ L := Submodule.le_topologicalClosure _
      ((le_iSup (fun n ↦ M (p n).1) (n + 1))
        (Submodule.subset_span (mem_insert_of_mem _ ⟨u n, by simp [hp], rfl⟩)))
    let N := L.comap J.toLinearMap
    have hNclosed : IsClosed (N : Set E) :=
      (⨆ n, M (p n).1).isClosed_topologicalClosure.preimage J.continuous
    have hxN : x ∈ N := by
      let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
      let : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
      exact (N.restrictScalars ℝ).convex.mem_of_tendsto_weak hNclosed
        (fun n ↦ hJu (σ n)) hlim
    exact L.sub_mem hΦ hxN
  have hψ : ψ = 0 := ψ.eq_zero_of_mem_topologicalClosure_iSup_of_norming hMmono
    (by norm_num) (fun n ↦ ht (p n).1) (fun n ↦ hnorm (p n).1) hL hzero
  have hJ : inclusionInDoubleDual 𝕜 E x = WeakDual.toStrongDual φ :=
    (sub_eq_zero.mp hψ).symm
  simpa only [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
    WeakDual.toWeakDual_toStrongDual] using congrArg StrongDual.toWeakDual hJ

/-- **Strong Fréchet–Urysohn ($\alpha_4$) property for weakly compact sets**: if `X : Set E` is
weakly compact, `S : ℕ → Set E` is antitone with `∀ n, S n ⊆ X`, and `toWeakSpace 𝕜 E a` lies in
the weak closure of `S n` for every `n`, then there exists a sequence `u n ∈ S n` converging
weakly to `a`. -/
theorem exists_seq_tendsto_toWeakSpace_of_antitone
    {X : Set E} (hX : IsCompact (toWeakSpace 𝕜 E '' X))
    {S : ℕ → Set E} (hS : Antitone S) (hSX : ∀ n, S n ⊆ X)
    {a : E} (ha : ∀ n, toWeakSpace 𝕜 E a ∈ closure (toWeakSpace 𝕜 E '' S n)) :
    ∃ u : ℕ → E, (∀ n, u n ∈ S n) ∧
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E a)) := by
  have hφ : inclusionInDoubleDualWeak 𝕜 E (toWeakSpace 𝕜 E a) ∈
      ⋂ n, closure (inclusionInDoubleDualWeak 𝕜 E '' (toWeakSpace 𝕜 E '' S n)) :=
    mem_iInter.2 fun n ↦
      mem_closure_image (inclusionInDoubleDualWeak 𝕜 E).continuous.continuousAt (ha n)
  obtain ⟨u, hu, huniq⟩ := exists_seq_inclusionInDoubleDualWeak_eq_of_antitone hS hφ
  refine ⟨u, hu, tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  obtain ⟨ks, hks, hns_mono⟩ := strictMono_subseq_of_tendsto_atTop hns
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hX
  obtain ⟨_, ⟨x, -, rfl⟩, ms, hms, hlim⟩ :=
    hseq (fun n ↦ mem_image_of_mem (toWeakSpace 𝕜 E) (hSX (ns (ks n)) (hu (ns (ks n)))))
  have heq : toWeakSpace 𝕜 E x = toWeakSpace 𝕜 E a :=
    (isEmbedding_inclusionInDoubleDualWeak 𝕜 E).injective
      (huniq x ((ns ∘ ks) ∘ ms) (StrictMono.comp hns_mono hms) hlim)
  exact ⟨ks ∘ ms, heq ▸ hlim⟩

/-- Simultaneous weak convergence and shifted norm convergence along an antitone sequence in a
weakly compact set: under the hypotheses of `exists_seq_tendsto_toWeakSpace_of_antitone` and for
any basepoint `o : E`, one may extract `u n ∈ S n` and `r : ℝ` with `u n → a` weakly and
`‖u n - o‖ → r`. -/
theorem exists_seq_tendsto_toWeakSpace_and_norm
    {X : Set E} (hX : IsCompact (toWeakSpace 𝕜 E '' X))
    {S : ℕ → Set E} (hS : Antitone S) (hSX : ∀ n, S n ⊆ X)
    {a : E} (o : E) (ha : ∀ n, toWeakSpace 𝕜 E a ∈ closure (toWeakSpace 𝕜 E '' S n)) :
    ∃ (u : ℕ → E) (r : ℝ), (∀ n, u n ∈ S n) ∧
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E a)) ∧
      Tendsto (fun n ↦ ‖u n - o‖) atTop (𝓝 r) := by
  obtain ⟨v, hv, hv_lim⟩ := exists_seq_tendsto_toWeakSpace_of_antitone hX hS hSX ha
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.1 hv_lim.isBounded_range_of_toWeakSpace
  have hmem : ∀ n : ℕ, ‖v n - o‖ ∈ Icc (0 : ℝ) (max C 0 + ‖o‖) := fun n ↦
    ⟨norm_nonneg _, (norm_sub_le (v n) o).trans
      (add_le_add ((hC (v n) (mem_range_self n)).trans (le_max_left C 0)) le_rfl)⟩
  obtain ⟨r, -, φ, hφ, hr_lim⟩ := isCompact_Icc.isSeqCompact hmem
  exact ⟨v ∘ φ, r, fun n ↦ hS (hφ.id_le n) (hv (φ n)),
    hv_lim.comp hφ.tendsto_atTop, hr_lim⟩

end AlphaFour

end NormedSpace

namespace StrongDual

section ReflexiveDual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a reflexive real normed space, every continuous linear functional `f` with `‖f‖ = 1` attains
its norm at some unit vector `u : E`. -/
theorem exists_norm_eq_one_apply_eq_one
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (f : StrongDual ℝ E) (hf : ‖f‖ = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ f u = 1 := by
  have hK : IsCompact (toWeakSpace ℝ E '' closedBall (0 : E) 1) :=
    TauCeti.isCompact_toWeakSpace_closedBall href 0 1
  have hKne : (toWeakSpace ℝ E '' closedBall (0 : E) 1).Nonempty :=
    ⟨toWeakSpace ℝ E 0, 0, mem_closedBall_self zero_le_one, rfl⟩
  let g : WeakSpace ℝ E → ℝ := LinearMap.IsWeak.eval (WeakSpace.pairing ℝ E) f
  have hg_cont : Continuous g := LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) f
  obtain ⟨_, ⟨u, hu_ball, rfl⟩, hmax⟩ := hK.exists_isMaxOn hKne hg_cont.continuousOn
  have hu_le : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu_ball
  have hfu_bound : ∀ x ∈ closedBall (0 : E) 1, f x ≤ f u := fun x hx ↦
    hmax (mem_image_of_mem (toWeakSpace ℝ E) hx)
  have hfu_nonneg : 0 ≤ f u := by
    simpa only [map_zero] using hfu_bound 0 (mem_closedBall_self zero_le_one)
  have hop : ‖f‖ ≤ f u := by
    refine ContinuousLinearMap.opNorm_le_bound f hfu_nonneg fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      let y : E := ‖x‖⁻¹ • x
      have hy_norm : ‖y‖ = 1 := norm_smul_inv_norm hx
      have hy1 : f y ≤ f u := hfu_bound y (mem_closedBall_zero_iff.2 hy_norm.le)
      have hy2 : -f y ≤ f u := by
        simpa only [map_neg] using
          hfu_bound (-y) (mem_closedBall_zero_iff.2 (by rw [norm_neg]; exact hy_norm.le))
      have habs : ‖f y‖ ≤ f u := abs_le.2 ⟨by linarith, hy1⟩
      calc ‖f x‖ = ‖f (‖x‖ • y)‖ := by rw [smul_inv_smul₀ hxpos.ne']
        _ = ‖x‖ * ‖f y‖ := by rw [map_smul, norm_smul_of_nonneg hxpos.le]
        _ ≤ ‖x‖ * f u := mul_le_mul_of_nonneg_left habs hxpos.le
        _ = f u * ‖x‖ := mul_comm _ _
  have hfu_eq : f u = 1 := by
    refine le_antisymm ?_ (hf ▸ hop)
    have hle := (f.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg f) hu_le)
    rw [hf, Real.norm_eq_abs] at hle
    exact (abs_le.1 hle).2
  have hu_eq : ‖u‖ = 1 := by
    refine le_antisymm hu_le ?_
    have h1 : (1 : ℝ) ≤ ‖f‖ * ‖u‖ := by
      simpa only [hfu_eq, Real.norm_eq_abs, abs_one] using f.le_opNorm u
    simpa only [hf, one_mul] using h1
  exact ⟨u, hu_eq, hfu_eq⟩

/-- Every infinite-dimensional reflexive real normed space admits a sequence of unit functionals in
`StrongDual ℝ E` converging weak-$*$ to `0`. -/
theorem exists_seq_norm_one_tendsto_zero
    (hinf : ¬ FiniteDimensional ℝ E)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    ∃ f : ℕ → StrongDual ℝ E,
      (∀ n, ‖f n‖ = 1) ∧ ∀ x : E, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  classical
  have hinf_dual : ¬ FiniteDimensional ℝ (StrongDual ℝ E) :=
    NormedSpace.not_finiteDimensional_strongDual_of_not_finiteDimensional hinf
  have hstep : ∀ s : Finset (StrongDual ℝ E),
      ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ ∀ y ∈ s, (1 / 2 : ℝ) ≤ ‖g - y‖ := by
    intro s
    let M : Submodule ℝ (StrongDual ℝ E) := Submodule.span ℝ (s : Set (StrongDual ℝ E))
    have hfinM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ s.finite_toSet
    have hclosedM : IsClosed (M : Set (StrongDual ℝ E)) := M.isClosed_of_finiteDimensional
    have hne_top : M ≠ ⊤ := fun htop ↦
      hinf_dual (FiniteDimensional.of_surjective (Submodule.subtype M)
        (LinearMap.range_eq_top.1 (by simp [htop])))
    have hex : ∃ g : StrongDual ℝ E, g ∉ M := by
      by_contra! h
      exact hne_top (eq_top_iff.2 fun g _ ↦ h g)
    obtain ⟨g, -, hg_norm, hg_sep⟩ :=
      riesz_lemma_of_lt_one hclosedM hex (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨g, hg_norm, fun y hy ↦ hg_sep y (Submodule.subset_span hy)⟩
  choose step hstep_norm hstep_sep using hstep
  let P : ℕ → Finset (StrongDual ℝ E) := Nat.rec ∅ (fun _ s ↦ insert (step s) s)
  let h : ℕ → StrongDual ℝ E := fun n ↦ step (P n)
  have hP_succ (n : ℕ) : P (n + 1) = insert (h n) (P n) := rfl
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun n ↦ by
    rw [hP_succ]; exact Finset.subset_insert _ _
  have hh_sep {m n : ℕ} (hmn : m < n) : (1 / 2 : ℝ) ≤ ‖h n - h m‖ :=
    hstep_sep (P n) (h m) (hP_mono hmn (by rw [hP_succ]; exact Finset.mem_insert_self _ _))
  have href_dual : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual href
  have hK : IsCompact (toWeakSpace ℝ (StrongDual ℝ E) '' closedBall (0 : StrongDual ℝ E) 1) :=
    TauCeti.isCompact_toWeakSpace_closedBall href_dual 0 1
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
  obtain ⟨_, ⟨h₀, -, rfl⟩, σ, hσ, hlim⟩ :=
    hseq (fun n ↦ mem_image_of_mem (toWeakSpace ℝ (StrongDual ℝ E))
      (mem_closedBall_zero_iff.2 (hstep_norm (P n)).le))
  let d : ℕ → StrongDual ℝ E := fun k ↦ h (σ (k + 1)) - h (σ k)
  have hd_ge (k : ℕ) : (1 / 2 : ℝ) ≤ ‖d k‖ := hh_sep (hσ (Nat.lt_succ_self k))
  have hd_ne (k : ℕ) : d k ≠ 0 := norm_ne_zero_iff.1 (by linarith [hd_ge k])
  let f : ℕ → StrongDual ℝ E := fun k ↦ ‖d k‖⁻¹ • d k
  refine ⟨f, fun k ↦ norm_smul_inv_norm (hd_ne k), fun x ↦ ?_⟩
  let Φ : StrongDual ℝ (StrongDual ℝ E) := NormedSpace.inclusionInDoubleDual ℝ E x
  have hΦ_lim : Tendsto (fun k ↦ Φ (h (σ k))) atTop (𝓝 (Φ h₀)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim Φ
  have hΦ_shift : Tendsto (fun k ↦ Φ (h (σ (k + 1)))) atTop (𝓝 (Φ h₀)) :=
    hΦ_lim.comp (tendsto_add_atTop_nat 1)
  have hd_lim : Tendsto (fun k ↦ d k x) atTop (𝓝 0) := by
    simpa only [d, sub_apply, sub_self, Φ, NormedSpace.dual_def] using
      hΦ_shift.sub hΦ_lim
  refine squeeze_zero_norm (fun k ↦ ?_)
    (by simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hd_lim.norm)
  have hinv_le : ‖d k‖⁻¹ ≤ 2 :=
    inv_le_of_inv_le₀ (by norm_num) (by simpa only [one_div] using hd_ge k)
  calc ‖f k x‖ = ‖d k‖⁻¹ * ‖d k x‖ := by
        simp only [f, smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_norm]
    _ ≤ 2 * ‖d k x‖ := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)

/-- Sharpness witness: on the finite-dimensional reflexive space `ℝ`, no sequence of unit
functionals in `StrongDual ℝ ℝ` converges weak-$*$ to `0`. -/
theorem not_exists_seq_norm_one_tendsto_zero_real :
    ¬ ∃ f : ℕ → StrongDual ℝ ℝ,
      (∀ n, ‖f n‖ = 1) ∧ ∀ x : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  rintro ⟨f, hf_norm, hf_lim⟩
  have h1 : ∀ n : ℕ, ‖f n 1‖ = 1 := fun n ↦ by
    have hle : ‖f n 1‖ ≤ 1 := by
      simpa only [hf_norm n, norm_one, mul_one] using (f n).le_opNorm 1
    have hge : 1 ≤ ‖f n 1‖ := by
      calc 1 = ‖f n‖ := (hf_norm n).symm
        _ ≤ ‖f n 1‖ := by
          refine ContinuousLinearMap.opNorm_le_bound (f n) (norm_nonneg _) fun x ↦ ?_
          have hx : f n x = x * f n 1 := by
            simpa only [smul_eq_mul, mul_one] using (f n).map_smul x (1 : ℝ)
          rw [hx, norm_mul, mul_comm]
    exact le_antisymm hle hge
  have hlim_norm : Tendsto (fun n ↦ ‖f n 1‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using (hf_lim 1).norm
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [h1] using hlim_norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

end ReflexiveDual

end StrongDual
