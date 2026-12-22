module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Egorov
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.Exhaustion
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Weak `L²` Sequential Compactness, Compact Exhaustions, and Egorov Lower Semicontinuity

standard Lean axioms Hilbert-space weak sequential compactness, diagonal weak `L²_loc`
extraction on open
subsets `U ⊆ ι → ℂ`, preservation of distributional `∂̄`-equations under weak limits, and
Egorov weighted `L²` lower semicontinuity along approximating weights.
-/

@[expose] public section

open ComplexConjugate Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Finset NNReal Topology

namespace Complex

/-! ### Hilbert-Space Weak Sequential Compactness -/

section HilbertWeakCompactness

/-- Weak sequential compactness of closed balls in any complex Hilbert space. -/
theorem exists_weak_tendsto_subseq_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : ℝ} {x : ℕ → H}
    (hx : ∀ k, ‖x k‖ ≤ R) :
    ∃ (y : H) (σ : ℕ → ℕ), ‖y‖ ≤ R ∧ StrictMono σ ∧
      ∀ z : H, Tendsto (fun k ↦ ⟪z, x (σ k)⟫_ℂ) atTop (𝓝 ⟪z, y⟫_ℂ) := by
  have : UniformConvexSpace H :=
    @InnerProductSpace.toUniformConvexSpace H _ (InnerProductSpace.rclikeToReal ℂ H)
  have hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℂ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hSeq : IsSeqCompact (toWeakSpace ℂ H '' closedBall (0 : H) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hRefl 0 R)
  have hx_mem : ∀ k, toWeakSpace ℂ H (x k) ∈ toWeakSpace ℂ H '' closedBall (0 : H) R :=
    fun k ↦ ⟨x k, mem_closedBall_zero_iff.2 (hx k), rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, σ, hσ, hlim⟩ := hSeq hx_mem
  refine ⟨y, σ, mem_closedBall_zero_iff.1 hy, hσ, fun z ↦ ?_⟩
  have heval : Continuous (fun w : WeakSpace ℂ H ↦
      WeakSpace.pairing ℂ H w (innerSL ℂ z)) :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℂ H) (innerSL ℂ z)
  have hcomp := (heval.tendsto (toWeakSpace ℂ H y)).comp hlim
  have h_eq : ∀ w : H,
      WeakSpace.pairing ℂ H (toWeakSpace ℂ H w) (innerSL ℂ z) = ⟪z, w⟫_ℂ :=
    fun _ ↦ rfl
  simpa only [Function.comp_def, h_eq] using hcomp

/-- Weak lower semicontinuity of the norm in a complex Hilbert space. -/
theorem norm_le_of_weak_tendsto_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {x : ℕ → H} {y : H} {M : ℝ} (hM : 0 ≤ M)
    (hlim : ∀ z : H, Tendsto (fun k ↦ ⟪z, x k⟫_ℂ) atTop (𝓝 ⟪z, y⟫_ℂ))
    (hbdd : ∀ᶠ k in atTop, ‖x k‖ ≤ M) :
    ‖y‖ ≤ M := by
  have hre_lim : Tendsto (fun k ↦ (⟪y, x k⟫_ℂ).re) atTop (𝓝 (‖y‖ ^ 2)) := by
    have h1 := (Complex.continuous_re.tendsto ⟪y, y⟫_ℂ).comp (hlim y)
    have h2 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    simpa only [Function.comp_def, h2] using h1
  have hle : ‖y‖ ^ 2 ≤ ‖y‖ * M := by
    refine le_of_tendsto hre_lim ?_
    filter_upwards [hbdd] with k hk
    calc (⟪y, x k⟫_ℂ).re ≤ ‖⟪y, x k⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖y‖ * ‖x k‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * M := mul_le_mul_of_nonneg_left hk (norm_nonneg _)
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hypos
  · linarith
  · nlinarith

end HilbertWeakCompactness

/-! ### Compact Exhaustion of Open Sets in `ι → ℂ` -/

section OpenExhaustion

variable {ι : Type*} [Finite ι]

/-- Every open subset `U ⊆ ι → ℂ` admits a monotone compact exhaustion `K : ℕ → Set (ι → ℂ)`
with `K m ⊆ interior (K (m + 1))` and every compact subset of `U` contained in some `K m`. -/
theorem exists_compact_exhaustion_open {U : Set (ι → ℂ)} (hU : IsOpen U) :
    ∃ K : ℕ → Set (ι → ℂ),
      Monotone K ∧ (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ U) ∧
      (∀ m, K m ⊆ interior (K (m + 1))) ∧ (⋃ m, K m) = U ∧
      ∀ C ⊆ U, IsCompact C → ∃ m, C ⊆ K m := by
  have : Fintype ι := Fintype.ofFinite ι
  exact ⟨TauCeti.filledExhaustion U, TauCeti.filledExhaustion_monotone U,
    TauCeti.isCompact_filledExhaustion U, TauCeti.filledExhaustion_subset U,
    TauCeti.filledExhaustion_subset_interior_succ U, hU.iUnion_filledExhaustion,
    fun _ hCU hC ↦ hU.exists_subset_filledExhaustion hC hCU⟩

end OpenExhaustion

/-! ### Diagonal Weak `L²_loc` Extraction on Open Sets -/

section DiagonalWeakL2

variable {ι α : Type*} [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

omit [BorelSpace (ι → ℂ)] in
/-- Helper: inner product in `PiLp 2 (fun _ : α ↦ Lp ℂ 2 ν)` evaluates as the finite sum
of `L²` integrals. -/
private lemma piLp_inner_eq_sum_integral [Fintype α] {ν : Measure (ι → ℂ)}
    (x y : PiLp 2 (fun _ : α ↦ Lp ℂ 2 ν)) :
    ⟪x, y⟫_ℂ =
      ∑ a : α, ∫ z,
        conj ((x a : (ι → ℂ) → ℂ) z) * (y a : (ι → ℂ) → ℂ) z ∂ν := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [RCLike.inner_apply]; ring)

omit [BorelSpace (ι → ℂ)] in
/-- Helper: norm squared in `PiLp 2 (fun _ : α ↦ Lp ℂ 2 ν)` equals the finite sum of `L²`
integrals of `‖·‖²`. -/
private lemma piLp_norm_sq_eq_sum_integral [Fintype α] {ν : Measure (ι → ℂ)}
    (x : PiLp 2 (fun _ : α ↦ Lp ℂ 2 ν)) :
    ‖x‖ ^ 2 = ∑ a : α, ∫ z, ‖(x a : (ι → ℂ) → ℂ) z‖ ^ 2 ∂ν := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ‖x a‖ ^ 2 = (⟪x a, x a⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (x a)).symm
  rw [h1, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (x a) (x a))]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ((x a : (ι → ℂ) → ℂ) z)

/-- Diagonal weak `L²_loc` compactness on an open set `U ⊆ ι → ℂ` for finite-index families
of complex-valued functions along a compact exhaustion `K m ↑ U`. -/
theorem exists_weak_l2_loc_subseq [Finite ι] [Finite α] {μ : Measure (ι → ℂ)}
    [IsLocallyFiniteMeasure μ] {U : Set (ι → ℂ)} (hU : IsOpen U)
    {K : ℕ → Set (ι → ℂ)}
    (hK_mono : Monotone K) (hK_cpt : ∀ m, IsCompact (K m)) (hK_sub : ∀ m, K m ⊆ U)
    (hK_union : (⋃ m, K m) = U) (hK_cov : ∀ C ⊆ U, IsCompact C → ∃ m, C ⊆ K m)
    {u : ℕ → α → (ι → ℂ) → ℂ} {M : ℕ → ℝ} {N : ℕ → ℕ}
    (hu_bdd : ∀ m, ∀ k ≥ N m, ∀ a : α,
      MemLp (u k a) 2 (μ.restrict (K m)) ∧ ∫ z in K m, ‖u k a z‖ ^ 2 ∂μ ≤ M m) :
    ∃ (u_lim : α → (ι → ℂ) → ℂ) (σ : ℕ → ℕ),
      StrictMono σ ∧
      (∀ a, LocallyIntegrableOn (u_lim a) U μ) ∧
      (∀ m a, MemLp (u_lim a) 2 (μ.restrict (K m))) ∧
      (∀ m a, ∀ g : (ι → ℂ) → ℂ, MemLp g 2 (μ.restrict (K m)) →
        Tendsto (fun k ↦ ∫ z in K m, conj (g z) * u (σ k) a z ∂μ) atTop
          (𝓝 (∫ z in K m, conj (g z) * u_lim a z ∂μ))) ∧
      (∀ a, ∀ ψ : (ι → ℂ) → ℂ, Continuous ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ U →
        Tendsto (fun k ↦ ∫ z, u (σ k) a z * ψ z ∂μ) atTop
          (𝓝 (∫ z, u_lim a z * ψ z ∂μ))) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype α := Fintype.ofFinite α
  let H (m : ℕ) := PiLp 2 (fun _ : α ↦ Lp ℂ 2 (μ.restrict (K m)))
  have hmk (m k : ℕ) (hk : N m ≤ k) :
      ∃ x : H m, (∀ a : α, (x a : (ι → ℂ) → ℂ) =ᵐ[μ.restrict (K m)] u k a) ∧
        ‖x‖ ≤ √(max ((Fintype.card α : ℝ) * M m) 0) := by
    let x : H m := WithLp.toLp 2 fun a : α ↦ (hu_bdd m k hk a).1.toLp (u k a)
    have hx_ae (a : α) : (x a : (ι → ℂ) → ℂ) =ᵐ[μ.restrict (K m)] u k a :=
      (hu_bdd m k hk a).1.coeFn_toLp
    have hnsq : ‖x‖ ^ 2 ≤ max ((Fintype.card α : ℝ) * M m) 0 := by
      rw [piLp_norm_sq_eq_sum_integral]
      calc ∑ a : α, ∫ z in K m, ‖(x a : (ι → ℂ) → ℂ) z‖ ^ 2 ∂μ
          = ∑ a : α, ∫ z in K m, ‖u k a z‖ ^ 2 ∂μ :=
            Finset.sum_congr rfl fun a _ ↦ integral_congr_ae <|
              (hx_ae a).mono fun z hz ↦ by dsimp only; rw [hz]
        _ ≤ ∑ _a : α, M m := Finset.sum_le_sum fun a _ ↦ (hu_bdd m k hk a).2
        _ = (Fintype.card α : ℝ) * M m := by simp
        _ ≤ max ((Fintype.card α : ℝ) * M m) 0 := le_max_left _ _
    refine ⟨x, hx_ae, ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt hnsq
  -- Recursive extraction of nested subsequences `τ m` with weak limits `y m : H m`.
  have hstep : ∀ (m : ℕ) (τ : ℕ → ℕ), StrictMono τ →
      ∃ (link : ℕ → ℕ) (y : H m), StrictMono link ∧ (∀ k, N m ≤ τ (link k)) ∧
        ∀ z : H m, Tendsto (fun k ↦ ∑ a : α,
            ∫ w in K m, conj ((z a : (ι → ℂ) → ℂ) w) * u (τ (link k)) a w ∂μ)
          atTop (𝓝 ⟪z, y⟫_ℂ) := by
    intro m τ hτ
    let shift (k : ℕ) : ℕ := k + N m
    have hshift_ge (k : ℕ) : N m ≤ τ (shift k) :=
      (Nat.le_add_left (N m) k).trans (hτ.id_le (shift k))
    choose xm hxm_ae hxm_norm using fun k ↦ hmk m (τ (shift k)) (hshift_ge k)
    obtain ⟨y, ρ, _, hρ, hlim⟩ := exists_weak_tendsto_subseq_hilbert hxm_norm
    refine ⟨fun k ↦ shift (ρ k), y, fun a b hab ↦ Nat.add_lt_add_right (hρ hab) _,
      fun k ↦ hshift_ge (ρ k), fun z ↦ ?_⟩
    refine (hlim z).congr fun k ↦ ?_
    rw [piLp_inner_eq_sum_integral]
    refine Finset.sum_congr rfl fun a _ ↦ integral_congr_ae ?_
    filter_upwards [hxm_ae (ρ k) a] with w hw
    rw [hw]
  -- Define `(τ m, y m)` recursively on `m : ℕ` via `Nat.rec`.
  let P (m : ℕ) :=
    { p : (ℕ → ℕ) × H m // StrictMono p.1 ∧ (∀ k, N m ≤ p.1 k) ∧
      ∀ z : H m, Tendsto (fun k ↦ ∑ a : α,
          ∫ w in K m, conj ((z a : (ι → ℂ) → ℂ) w) * u (p.1 k) a w ∂μ)
        atTop (𝓝 ⟪z, p.2⟫_ℂ) }
  let base : P 0 :=
    let h := hstep 0 id strictMono_id
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
      let hs := Classical.choose_spec (Classical.choose_spec h)
      ⟨hs.1, hs.2.1, hs.2.2⟩⟩
  let next (m : ℕ) (prev : P m) : P (m + 1) :=
    let h := hstep (m + 1) prev.val.1 prev.property.1
    let link := Classical.choose h
    let y := Classical.choose (Classical.choose_spec h)
    let hs := Classical.choose_spec (Classical.choose_spec h)
    ⟨(fun k ↦ prev.val.1 (link k), y), ⟨prev.property.1.comp hs.1, hs.2.1, hs.2.2⟩⟩
  let build : (m : ℕ) → P m := Nat.rec base next
  let τ (m : ℕ) : ℕ → ℕ := (build m).val.1
  let y (m : ℕ) : H m := (build m).val.2
  have hτ_mono (m : ℕ) : StrictMono (τ m) := (build m).property.1
  have hτ_lim (m : ℕ) (z : H m) :
      Tendsto (fun k ↦ ∑ a : α,
          ∫ w in K m, conj ((z a : (ι → ℂ) → ℂ) w) * u (τ m k) a w ∂μ)
        atTop (𝓝 ⟪z, y m⟫_ℂ) := (build m).property.2.2 z
  -- Linking maps between `τ (m + 1)` and `τ m`.
  have hlink_succ (m : ℕ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ τ (m + 1) = τ m ∘ φ := by
    let prev := build m
    let h := hstep (m + 1) prev.val.1 prev.property.1
    exact ⟨Classical.choose h, (Classical.choose_spec (Classical.choose_spec h)).1, rfl⟩
  choose stepLink hstepLink_mono hstepLink_eq using hlink_succ
  have hlink_le : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ τ m₂ = τ m₁ ∘ φ := by
    intro m₁ m₂ hle
    induction hle with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m₂ _ ih =>
      obtain ⟨φ, hφ_m, hφ_eq⟩ := ih
      refine ⟨φ ∘ stepLink m₂, hφ_m.comp (hstepLink_mono m₂), ?_⟩
      rw [hstepLink_eq m₂, hφ_eq]; rfl
  -- Diagonal subsequence `σ k = τ k k`.
  let σ : ℕ → ℕ := fun k ↦ τ k k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
    change τ k k < τ (k + 1) (k + 1)
    rw [hstepLink_eq k, Function.comp_apply]
    exact hτ_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) ((hstepLink_mono k).id_le (k + 1)))
  -- For each `m`, `σ` eventually factors through `τ m` with indices tending to `∞`.
  have hσ_lim (m : ℕ) (z : H m) :
      Tendsto (fun k ↦ ∑ a : α,
          ∫ w in K m, conj ((z a : (ι → ℂ) → ℂ) w) * u (σ k) a w ∂μ)
        atTop (𝓝 ⟪z, y m⟫_ℂ) := by
    let idx (k : ℕ) : ℕ :=
      if h : m ≤ k then Classical.choose (hlink_le h) k else 0
    have hidx_top : Tendsto idx atTop atTop := tendsto_atTop_atTop.2 fun b ↦
      ⟨max m b, fun k hk ↦ by
        have hmk' : m ≤ k := (le_max_left m b).trans hk
        simp only [idx, hmk', ↓reduceDIte]
        have hsm := (Classical.choose_spec (hlink_le hmk')).1
        exact (le_max_right m b).trans (hk.trans (hsm.id_le k))⟩
    refine ((hτ_lim m z).comp hidx_top).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m] with k hk
    have heq : σ k = τ m (idx k) := by
      simp only [σ, idx, hk, ↓reduceDIte]
      exact congrFun (Classical.choose_spec (hlink_le hk)).2 k
    simp only [Function.comp_apply, heq]
  -- Compatibility: for `m₁ ≤ m₂`, `y m₁ a =ᵐ y m₂ a` on `K m₁`.
  have hcompat {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (a : α) :
      (y m₁ a : (ι → ℂ) → ℂ) =ᵐ[μ.restrict (K m₁)]
        (y m₂ a : (ι → ℂ) → ℂ) := by
    have hpair (g : Lp ℂ 2 (μ.restrict (K m₁))) :
        ∫ w in K m₁, conj ((g : (ι → ℂ) → ℂ) w) *
            (y m₁ a : (ι → ℂ) → ℂ) w ∂μ =
          ∫ w in K m₁, conj ((g : (ι → ℂ) → ℂ) w) *
            (y m₂ a : (ι → ℂ) → ℂ) w ∂μ := by
      let z₁ : H m₁ := WithLp.toLp 2 fun b ↦ if b = a then g else 0
      have hK₁_meas : MeasurableSet (K m₁) := (hK_cpt m₁).isClosed.measurableSet
      let g_ext : (ι → ℂ) → ℂ := (K m₁).indicator (g : (ι → ℂ) → ℂ)
      have hg_ext_mem : MemLp g_ext 2 (μ.restrict (K m₂)) := by
        have h1 : MemLp (g : (ι → ℂ) → ℂ) 2
            ((μ.restrict (K m₂)).restrict (K m₁)) := by
          rw [Measure.restrict_restrict_of_subset (hK_mono hle)]; exact Lp.memLp g
        exact (memLp_indicator_iff_restrict hK₁_meas.nullMeasurableSet).2 h1
      let z₂ : H m₂ := WithLp.toLp 2 fun b ↦ if b = a then hg_ext_mem.toLp g_ext else 0
      have hlim₁ :
          Tendsto
            (fun k ↦ ∫ w in K m₁, conj ((g : (ι → ℂ) → ℂ) w) * u (σ k) a w ∂μ)
            atTop (𝓝 (∫ w in K m₁, conj ((g : (ι → ℂ) → ℂ) w) *
              (y m₁ a : (ι → ℂ) → ℂ) w ∂μ)) := by
        have h1 := hσ_lim m₁ z₁
        have hterm (k : ℕ) : (∑ b : α,
              ∫ w in K m₁, conj ((z₁ b : (ι → ℂ) → ℂ) w) * u (σ k) b w ∂μ) =
            ∫ w in K m₁, conj ((g : (ι → ℂ) → ℂ) w) * u (σ k) a w ∂μ := by
          rw [Finset.sum_eq_single a (fun b _ hba ↦ by
            have h0 : (z₁ b : (ι → ℂ) → ℂ) =ᵐ[μ.restrict (K m₁)] 0 := by
              change ((if b = a then g else 0 : Lp ℂ 2 _) : (ι → ℂ) → ℂ) =ᵐ[_] 0
              simp only [hba, ↓reduceIte]; exact Lp.coeFn_zero ℂ 2 _
            calc ∫ w in K m₁, conj ((z₁ b : (ι → ℂ) → ℂ) w) * u (σ k) b w ∂μ
                = ∫ _ in K m₁, (0 : ℂ) ∂μ :=
                  integral_congr_ae (h0.mono fun w hw ↦ by dsimp only; simp [hw])
              _ = 0 := integral_zero _ _)
            (by simp)]
          simp [z₁]
        have htarget : ⟪z₁, y m₁⟫_ℂ =
            ∫ w in K m₁, conj ((g : (ι → ℂ) → ℂ) w) *
              (y m₁ a : (ι → ℂ) → ℂ) w ∂μ := by
          rw [piLp_inner_eq_sum_integral, Finset.sum_eq_single a (fun b _ hba ↦ by
            have h0 : (z₁ b : (ι → ℂ) → ℂ) =ᵐ[μ.restrict (K m₁)] 0 := by
              change ((if b = a then g else 0 : Lp ℂ 2 _) : (ι → ℂ) → ℂ) =ᵐ[_] 0
              simp only [hba, ↓reduceIte]; exact Lp.coeFn_zero ℂ 2 _
            calc ∫ w in K m₁, conj ((z₁ b : (ι → ℂ) → ℂ) w) *
                    (y m₁ b : (ι → ℂ) → ℂ) w ∂μ
                = ∫ _ in K m₁, (0 : ℂ) ∂μ :=
                  integral_congr_ae (h0.mono fun w hw ↦ by dsimp only; simp [hw])
              _ = 0 := integral_zero _ _)
            (by simp)]
          simp [z₁]
        simpa only [hterm, htarget] using h1
      have hlim₂ :
          Tendsto
            (fun k ↦ ∫ w in K m₁, conj ((g : (ι → ℂ) → ℂ) w) * u (σ k) a w ∂μ)
            atTop (𝓝 (∫ w in K m₁, conj ((g : (ι → ℂ) → ℂ) w) *
              (y m₂ a : (ι → ℂ) → ℂ) w ∂μ)) := by
        have h2 := hσ_lim m₂ z₂
        have hterm (k : ℕ) : (∑ b : α,
              ∫ w in K m₂, conj ((z₂ b : (ι → ℂ) → ℂ) w) * u (σ k) b w ∂μ) =
            ∫ w in K m₁, conj ((g : (ι → ℂ) → ℂ) w) * u (σ k) a w ∂μ := by
          rw [Finset.sum_eq_single a (fun b _ hba ↦ by
            have h0 : (z₂ b : (ι → ℂ) → ℂ) =ᵐ[μ.restrict (K m₂)] 0 := by
              change ((if b = a then hg_ext_mem.toLp g_ext else 0 : Lp ℂ 2 _) :
                (ι → ℂ) → ℂ) =ᵐ[_] 0
              simp only [hba, ↓reduceIte]; exact Lp.coeFn_zero ℂ 2 _
            calc ∫ w in K m₂, conj ((z₂ b : (ι → ℂ) → ℂ) w) * u (σ k) b w ∂μ
                = ∫ _ in K m₂, (0 : ℂ) ∂μ :=
                  integral_congr_ae (h0.mono fun w hw ↦ by dsimp only; simp [hw])
              _ = 0 := integral_zero _ _)
            (by simp)]
          have h1 : ∫ w in K m₂, conj ((z₂ a : (ι → ℂ) → ℂ) w) * u (σ k) a w ∂μ =
              ∫ w in K m₂, conj (g_ext w) * u (σ k) a w ∂μ :=
            integral_congr_ae <| hg_ext_mem.coeFn_toLp.mono fun w hw ↦ by
              dsimp only [z₂]; simp only [↓reduceIte]; rw [hw]
          rw [h1]
          have hind : (fun w ↦ conj (g_ext w) * u (σ k) a w) =
              (K m₁).indicator fun w ↦ conj ((g : (ι → ℂ) → ℂ) w) * u (σ k) a w := by
            ext w; by_cases hw : w ∈ K m₁ <;> simp [g_ext, hw]
          rw [hind, integral_indicator hK₁_meas,
            Measure.restrict_restrict_of_subset (hK_mono hle)]
        have htarget : ⟪z₂, y m₂⟫_ℂ =
            ∫ w in K m₁, conj ((g : (ι → ℂ) → ℂ) w) *
              (y m₂ a : (ι → ℂ) → ℂ) w ∂μ := by
          rw [piLp_inner_eq_sum_integral, Finset.sum_eq_single a (fun b _ hba ↦ by
            have h0 : (z₂ b : (ι → ℂ) → ℂ) =ᵐ[μ.restrict (K m₂)] 0 := by
              change ((if b = a then hg_ext_mem.toLp g_ext else 0 : Lp ℂ 2 _) :
                (ι → ℂ) → ℂ) =ᵐ[_] 0
              simp only [hba, ↓reduceIte]; exact Lp.coeFn_zero ℂ 2 _
            calc ∫ w in K m₂, conj ((z₂ b : (ι → ℂ) → ℂ) w) *
                    (y m₂ b : (ι → ℂ) → ℂ) w ∂μ
                = ∫ _ in K m₂, (0 : ℂ) ∂μ :=
                  integral_congr_ae (h0.mono fun w hw ↦ by dsimp only; simp [hw])
              _ = 0 := integral_zero _ _)
            (by simp)]
          have h1 : ∫ w in K m₂, conj ((z₂ a : (ι → ℂ) → ℂ) w) *
                (y m₂ a : (ι → ℂ) → ℂ) w ∂μ =
              ∫ w in K m₂, conj (g_ext w) * (y m₂ a : (ι → ℂ) → ℂ) w ∂μ :=
            integral_congr_ae <| hg_ext_mem.coeFn_toLp.mono fun w hw ↦ by
              dsimp only [z₂]; simp only [↓reduceIte]; rw [hw]
          rw [h1]
          have hind : (fun w ↦ conj (g_ext w) * (y m₂ a : (ι → ℂ) → ℂ) w) =
              (K m₁).indicator fun w ↦
                conj ((g : (ι → ℂ) → ℂ) w) * (y m₂ a : (ι → ℂ) → ℂ) w := by
            ext w; by_cases hw : w ∈ K m₁ <;> simp [g_ext, hw]
          rw [hind, integral_indicator hK₁_meas,
            Measure.restrict_restrict_of_subset (hK_mono hle)]
        simpa only [hterm, htarget] using h2
      exact tendsto_nhds_unique hlim₁ hlim₂
    have hy₂_mem : MemLp (y m₂ a : (ι → ℂ) → ℂ) 2 (μ.restrict (K m₁)) :=
      (Lp.memLp (y m₂ a)).mono_measure (Measure.restrict_mono (hK_mono hle) le_rfl)
    let d : Lp ℂ 2 (μ.restrict (K m₁)) := y m₁ a - hy₂_mem.toLp _
    have hd_zero : ⟪d, d⟫_ℂ = 0 := by
      have h1 : ⟪d, y m₁ a⟫_ℂ = ⟪d, hy₂_mem.toLp _⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        have hL :
            ∫ w in K m₁,
                ⟪(d : (ι → ℂ) → ℂ) w, (y m₁ a : (ι → ℂ) → ℂ) w⟫_ℂ ∂μ =
              ∫ w in K m₁, conj ((d : (ι → ℂ) → ℂ) w) *
                (y m₁ a : (ι → ℂ) → ℂ) w ∂μ :=
          integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [RCLike.inner_apply]; ring)
        have hR :
            ∫ w in K m₁, ⟪(d : (ι → ℂ) → ℂ) w,
                (hy₂_mem.toLp _ : (ι → ℂ) → ℂ) w⟫_ℂ ∂μ =
              ∫ w in K m₁, conj ((d : (ι → ℂ) → ℂ) w) *
                (y m₂ a : (ι → ℂ) → ℂ) w ∂μ :=
          integral_congr_ae <| hy₂_mem.coeFn_toLp.mono fun w hw ↦ by
            dsimp only; rw [hw, RCLike.inner_apply]; ring
        rw [hL, hR]
        exact hpair d
      rw [show d = y m₁ a - hy₂_mem.toLp _ from rfl, inner_sub_right, h1, sub_self]
    have hd0 : d = 0 := inner_self_eq_zero.1 hd_zero
    have hd_ae : (d : (ι → ℂ) → ℂ) =ᵐ[μ.restrict (K m₁)] 0 := by
      rw [hd0]; exact Lp.coeFn_zero ℂ 2 _
    filter_upwards [Lp.coeFn_sub (y m₁ a) (hy₂_mem.toLp _), hy₂_mem.coeFn_toLp, hd_ae]
      with w hsub h2 h0
    have : (y m₁ a : (ι → ℂ) → ℂ) w - (y m₂ a : (ι → ℂ) → ℂ) w = 0 := by
      rw [← h2, ← Pi.sub_apply, ← hsub]; exact h0
    exact sub_eq_zero.1 this
  -- Glue `y m` on `U` using the minimal index `m` with `w ∈ K m`.
  let u_lim (a : α) (w : ι → ℂ) : ℂ :=
    if hw : w ∈ U then
      (y (Nat.find (mem_iUnion.1 (hK_union.symm ▸ hw))) a : (ι → ℂ) → ℂ) w
    else 0
  have hu_lim_ae (m : ℕ) (a : α) :
      u_lim a =ᵐ[μ.restrict (K m)] (y m a : (ι → ℂ) → ℂ) := by
    have hK_meas (j : ℕ) : MeasurableSet (K j) := (hK_cpt j).isClosed.measurableSet
    have hall : ∀ j ≤ m, ∀ᵐ w ∂μ, w ∈ K j →
        (y j a : (ι → ℂ) → ℂ) w = (y m a : (ι → ℂ) → ℂ) w := fun j hj ↦
      (ae_restrict_iff' (hK_meas j)).1 (hcompat hj a)
    have hfin : ∀ᵐ w ∂μ, ∀ j ∈ Finset.range (m + 1), w ∈ K j →
        (y j a : (ι → ℂ) → ℂ) w = (y m a : (ι → ℂ) → ℂ) w :=
      ae_ball_iff (Finset.countable_toSet _) |>.2 fun j hj ↦
        hall j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    refine (ae_restrict_iff' (hK_meas m)).2 ?_
    filter_upwards [hfin] with w hw hwKm
    have hwU : w ∈ U := hK_sub m hwKm
    simp only [u_lim, hwU, ↓reduceDIte]
    let j := Nat.find (mem_iUnion.1 (hK_union.symm ▸ hwU))
    have hj_mem : w ∈ K j := Nat.find_spec (mem_iUnion.1 (hK_union.symm ▸ hwU))
    have hj_le : j ≤ m := Nat.find_min' (mem_iUnion.1 (hK_union.symm ▸ hwU)) hwKm
    exact hw j (Finset.mem_range.2 (Nat.lt_succ_of_le hj_le)) hj_mem
  have hu_lim_mem (m : ℕ) (a : α) : MemLp (u_lim a) 2 (μ.restrict (K m)) :=
    (Lp.memLp (y m a)).ae_eq (hu_lim_ae m a).symm
  have hu_lim_loc (a : α) : LocallyIntegrableOn (u_lim a) U μ := by
    intro w hw
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU w hw
    obtain ⟨m, hm⟩ := hK_cov (closedBall w (r / 2))
      ((closedBall_subset_ball (half_lt_self hr)).trans hball) (isCompact_closedBall _ _)
    have hint_m : IntegrableOn (u_lim a) (K m) μ := by
      have : Fact (μ (K m) < (∞ : ℝ≥0∞)) := ⟨(hK_cpt m).measure_lt_top⟩
      exact (hu_lim_mem m a).integrable one_le_two
    exact ⟨closedBall w (r / 2), nhdsWithin_le_nhds (closedBall_mem_nhds w (half_pos hr)),
      hint_m.mono_set hm⟩
  have hpair_Km (m : ℕ) (a : α) (g : (ι → ℂ) → ℂ) (hg : MemLp g 2 (μ.restrict (K m))) :
      Tendsto (fun k ↦ ∫ w in K m, conj (g w) * u (σ k) a w ∂μ) atTop
        (𝓝 (∫ w in K m, conj (g w) * u_lim a w ∂μ)) := by
    let z : H m := WithLp.toLp 2 fun b ↦ if b = a then hg.toLp g else 0
    have h1 := hσ_lim m z
    have hterm (k : ℕ) : (∑ b : α,
          ∫ w in K m, conj ((z b : (ι → ℂ) → ℂ) w) * u (σ k) b w ∂μ) =
        ∫ w in K m, conj (g w) * u (σ k) a w ∂μ := by
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by
        have h0 : (z b : (ι → ℂ) → ℂ) =ᵐ[μ.restrict (K m)] 0 := by
          change ((if b = a then hg.toLp g else 0 : Lp ℂ 2 _) : (ι → ℂ) → ℂ) =ᵐ[_] 0
          simp only [hba, ↓reduceIte]; exact Lp.coeFn_zero ℂ 2 _
        calc ∫ w in K m, conj ((z b : (ι → ℂ) → ℂ) w) * u (σ k) b w ∂μ
            = ∫ _ in K m, (0 : ℂ) ∂μ :=
              integral_congr_ae (h0.mono fun w hw ↦ by dsimp only; simp [hw])
          _ = 0 := integral_zero _ _)
        (by simp)]
      refine integral_congr_ae <| hg.coeFn_toLp.mono fun w hw ↦ by
        dsimp only [z]; simp only [↓reduceIte]; rw [hw]
    have htarget : ⟪z, y m⟫_ℂ = ∫ w in K m, conj (g w) * u_lim a w ∂μ := by
      rw [piLp_inner_eq_sum_integral, Finset.sum_eq_single a (fun b _ hba ↦ by
        have h0 : (z b : (ι → ℂ) → ℂ) =ᵐ[μ.restrict (K m)] 0 := by
          change ((if b = a then hg.toLp g else 0 : Lp ℂ 2 _) : (ι → ℂ) → ℂ) =ᵐ[_] 0
          simp only [hba, ↓reduceIte]; exact Lp.coeFn_zero ℂ 2 _
        calc ∫ w in K m, conj ((z b : (ι → ℂ) → ℂ) w) *
                (y m b : (ι → ℂ) → ℂ) w ∂μ
            = ∫ _ in K m, (0 : ℂ) ∂μ :=
              integral_congr_ae (h0.mono fun w hw ↦ by dsimp only; simp [hw])
          _ = 0 := integral_zero _ _)
        (by simp)]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp, hu_lim_ae m a] with w hw1 hw2
      dsimp only [z]; simp only [↓reduceIte]; rw [hw1, hw2]
    simpa only [hterm, htarget] using h1
  refine ⟨u_lim, σ, hσ_mono, hu_lim_loc, hu_lim_mem, hpair_Km, fun a ψ hψ hψc hψs ↦ ?_⟩
  obtain ⟨m, hm⟩ := hK_cov (tsupport ψ) hψs hψc
  have hg_mem : MemLp (fun w ↦ conj (ψ w)) 2 (μ.restrict (K m)) := by
    have : Fact (μ (K m) < (∞ : ℝ≥0∞)) := ⟨(hK_cpt m).measure_lt_top⟩
    obtain ⟨C, hC⟩ :=
      (hK_cpt m).exists_bound_of_continuousOn (continuous_conj.comp hψ).continuousOn
    exact MemLp.of_bound
      ((continuous_conj.comp hψ).aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
      ((ae_restrict_iff' (hK_cpt m).isClosed.measurableSet).2 (.of_forall hC))
  have h1 := hpair_Km m a (fun w ↦ conj (ψ w)) hg_mem
  have hconv (f : (ι → ℂ) → ℂ) :
      ∫ w in K m, conj (conj (ψ w)) * f w ∂μ = ∫ w, f w * ψ w ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hw (hm hmem)]]
    exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [conj_conj, mul_comm])
  simpa only [hconv] using h1

end DiagonalWeakL2

/-! ### Preservation of Distributional `∂̄` Under Weak Limits -/

section WeakDelBarLimit

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [MeasurableSpace (ι → ℂ)]

/-- Distributional `∂̄ u = f` on `U` is preserved under weak limits against `C⁰_c(U)` test
functions, even along an increasing open exhaustion `U_k ↑ U`. -/
theorem hasWeakDelBarFormOn_of_weak_tendsto {μ : Measure (ι → ℂ)} {U : Set (ι → ℂ)}
    {q : ℕ} {U_seq : ℕ → Set (ι → ℂ)} (hU_open : ∀ k, IsOpen (U_seq k))
    (hU_mono : Monotone U_seq) (hU_union : (⋃ k, U_seq k) = U)
    {u_seq : ℕ → Finset ι → (ι → ℂ) → ℂ} {u f : Finset ι → (ι → ℂ) → ℂ}
    (hu_weak : ∀ k, HasWeakDelBarFormOn μ (U_seq k) q (u_seq k) f)
    (hu_loc : ∀ K ∈ Finset.powersetCard q (Finset.univ : Finset ι),
      LocallyIntegrableOn (u K) U μ)
    (hf_loc : ∀ I ∈ Finset.powersetCard (q + 1) (Finset.univ : Finset ι),
      LocallyIntegrableOn (f I) U μ)
    (hlim : ∀ K ∈ Finset.powersetCard q (Finset.univ : Finset ι),
      ∀ ψ : (ι → ℂ) → ℂ, Continuous ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ U →
        Tendsto (fun k ↦ ∫ z, u_seq k K z * ψ z ∂μ) atTop
          (𝓝 (∫ z, u K z * ψ z ∂μ))) :
    HasWeakDelBarFormOn μ U q u f := by
  refine ⟨hu_loc, hf_loc, fun η hη hηc hηs I hI ↦ ?_⟩
  have hcov : tsupport η ⊆ ⋃ k, U_seq k := hU_union.symm ▸ hηs
  obtain ⟨s, hs⟩ := hηc.elim_finite_subcover U_seq hU_open hcov
  let k₀ : ℕ := s.sup id
  have hsub_ge (k : ℕ) (hk : k₀ ≤ k) : tsupport η ⊆ U_seq k := fun z hz ↦ by
    obtain ⟨j, hj_s, hzj⟩ := mem_iUnion₂.1 (hs hz)
    exact hU_mono ((Finset.le_sup (f := id) hj_s).trans hk) hzj
  have hev : ∀ᶠ k in atTop,
      ∫ z, f I z * η z ∂μ =
        -∑ j ∈ I, (-1 : ℂ) ^ #{i ∈ I | i < j} *
          ∫ z, u_seq k (I.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ :=
    (Filter.eventually_ge_atTop k₀).mono fun k hk ↦
      (hu_weak k).2.2 η hη hηc (hsub_ge k hk) I hI
  have hR_lim : Tendsto (fun k ↦ -∑ j ∈ I, (-1 : ℂ) ^ #{i ∈ I | i < j} *
        ∫ z, u_seq k (I.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ) atTop
      (𝓝 (-∑ j ∈ I, (-1 : ℂ) ^ #{i ∈ I | i < j} *
        ∫ z, u (I.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ)) := by
    refine Tendsto.neg (tendsto_finsetSum I fun j hj ↦ ?_)
    have hKm : I.erase j ∈ Finset.powersetCard q (Finset.univ : Finset ι) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hI).2]; rfl⟩
    have hc_dbar : Continuous fun z ↦ conjWirtingerDeriv η z (Pi.single j 1) := by
      have d := (hη.of_le (by simp)).continuous_fderiv one_ne_zero
      simp only [conjWirtingerDeriv_apply]
      exact (((d.clm_apply continuous_const).add
        ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
    have hts_dbar : tsupport (fun z ↦ conjWirtingerDeriv η z (Pi.single j 1)) ⊆ tsupport η :=
      closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz <| by
        change conjWirtingerDeriv η z (Pi.single j 1) = 0
        rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq,
          conjWirtingerDeriv_apply]
        simp) isClosed_closure
    have hcpt_dbar : HasCompactSupport fun z ↦ conjWirtingerDeriv η z (Pi.single j 1) :=
      HasCompactSupport.of_support_subset_isCompact hηc ((subset_tsupport _).trans hts_dbar)
    exact (hlim _ hKm _ hc_dbar hcpt_dbar (hts_dbar.trans hηs)).const_mul _
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hR_lim

end WeakDelBarLimit

/-! ### Egorov Weighted `L²` Lower Semicontinuity and Exhaustion Integrability -/

section EgorovLowerSemicontinuity

variable {ι α : Type*} [Fintype α] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

/-- Egorov weighted `L²` lower semicontinuity on a compact set `K`: if `u_k ⇀ u` weakly in
`L²(K, μ)` on each component `a : α`, `ρ_k → ρ` pointwise on `K` with `ρ` continuous on `K`,
`ρ_k` eventually continuous on `K`, and `∑ a, ∫_K ‖u_k a‖² e^{-ρ_k} ≤ B` eventually,
then `∑ a, ∫_K ‖u a‖² e^{-ρ} ≤ B`. -/
theorem sum_integral_norm_sq_exp_neg_le_of_weak_tendsto_weight {μ : Measure (ι → ℂ)}
    [IsLocallyFiniteMeasure μ] {K : Set (ι → ℂ)} (hK : IsCompact K)
    {ρ : (ι → ℂ) → ℝ} (hρ : ContinuousOn ρ K)
    {ρ_seq : ℕ → (ι → ℂ) → ℝ}
    (hρ_seq_cont : ∀ᶠ k in atTop, ContinuousOn (ρ_seq k) K)
    (hρ_lim : ∀ z ∈ K, Tendsto (fun k ↦ ρ_seq k z) atTop (𝓝 (ρ z)))
    {u_seq : ℕ → α → (ι → ℂ) → ℂ} {u : α → (ι → ℂ) → ℂ}
    (hu_mem : ∀ a, MemLp (u a) 2 (μ.restrict K))
    (hu_seq_mem : ∀ᶠ k in atTop, ∀ a, MemLp (u_seq k a) 2 (μ.restrict K))
    (hweak : ∀ a, ∀ g : (ι → ℂ) → ℂ, MemLp g 2 (μ.restrict K) →
      Tendsto (fun k ↦ ∫ z in K, conj (g z) * u_seq k a z ∂μ) atTop
        (𝓝 (∫ z in K, conj (g z) * u a z ∂μ)))
    {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ᶠ k in atTop,
      ∑ a : α, ∫ z in K, ‖u_seq k a z‖ ^ 2 * Real.exp (-ρ_seq k z) ∂μ ≤ B) :
    ∑ a : α, ∫ z in K, ‖u a z‖ ^ 2 * Real.exp (-ρ z) ∂μ ≤ B := by
  classical
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (hρ_seq_cont.and (hu_seq_mem.and hbdd))
  -- Bound `e^{-ρ}` on compact `K`.
  have hexp_cont : ContinuousOn (fun z ↦ Real.exp (-ρ z)) K :=
    Real.continuous_exp.comp_continuousOn hρ.neg
  obtain ⟨Mexp, hMexp⟩ := hK.exists_bound_of_continuousOn hexp_cont
  -- Step 1: On any measurable subset `E ⊆ K` where `ρ_seq → ρ` uniformly, the weighted
  -- integral of `u` over `E` is `≤ B`.
  have hE_bound : ∀ {E : Set (ι → ℂ)}, E ⊆ K → MeasurableSet E →
      TendstoUniformlyOn (fun j ↦ ρ_seq (j + k₀)) ρ atTop E →
      ∑ a : α, ∫ z in E, ‖u a z‖ ^ 2 * Real.exp (-ρ z) ∂μ ≤ B := by
    intro E hEK hE_meas hunif
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨η, hη_pos, hη_small⟩ : ∃ η : ℝ, 0 < η ∧ Real.exp η * B ≤ B + ε := by
      by_cases hB0 : B = 0
      · exact ⟨1, zero_lt_one, by simp [hB0, hε.le]⟩
      · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
        refine ⟨Real.log (1 + ε / B), Real.log_pos (by linarith [div_pos hε hBpos]), ?_⟩
        rw [Real.exp_log (by linarith [div_pos hε hBpos])]
        field_simp; linarith
    have hev_unif : ∀ᶠ j in atTop, ∀ z ∈ E, ρ_seq (j + k₀) z ≤ ρ z + η := by
      have h1 := Metric.tendstoUniformlyOn_iff.1 hunif η hη_pos
      filter_upwards [h1] with j hj z hz
      have hdist := hj z hz
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    -- Work in `PiLp 2 (fun _ : α ↦ Lp ℂ 2 (μ.restrict E))` weighted by `e^{-ρ / 2}`.
    let w (z : ι → ℂ) : ℝ := Real.exp (-ρ z / 2)
    have hw_cont : ContinuousOn w K :=
      Real.continuous_exp.comp_continuousOn (hρ.neg.div_const 2)
    obtain ⟨Mw, hMw⟩ := hK.exists_bound_of_continuousOn hw_cont
    have hmul_mem {f : (ι → ℂ) → ℂ} (hf : MemLp f 2 (μ.restrict K)) :
        MemLp (fun z ↦ (w z : ℂ) * f z) 2 (μ.restrict E) := by
      have hfE : MemLp f 2 (μ.restrict E) := hf.mono_measure (Measure.restrict_mono hEK le_rfl)
      have hw_meas : AEStronglyMeasurable (fun z ↦ (w z : ℂ)) (μ.restrict E) :=
        (Complex.continuous_ofReal.comp_continuousOn (hw_cont.mono hEK)).aestronglyMeasurable
          hE_meas
      refine MemLp.of_le_mul (c := max Mw 0) hfE (hw_meas.mul hfE.aestronglyMeasurable) ?_
      refine (ae_restrict_iff' hE_meas).2 (.of_forall fun z hzE ↦ ?_)
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right ((hMw z (hEK hzE)).trans (le_max_left _ _)) (norm_nonneg _)
    let H := PiLp 2 (fun _ : α ↦ Lp ℂ 2 (μ.restrict E))
    let y : H := WithLp.toLp 2 fun a ↦ (hmul_mem (hu_mem a)).toLp _
    let x (j : ℕ) : H := WithLp.toLp 2 fun a ↦
      (hmul_mem ((hk₀ (j + k₀) (Nat.le_add_left k₀ j)).2.1 a)).toLp _
    have hx_weak (z : H) : Tendsto (fun j ↦ ⟪z, x j⟫_ℂ) atTop (𝓝 ⟪z, y⟫_ℂ) := by
      have hinner (p : H) : ⟪z, p⟫_ℂ =
          ∑ a : α, ∫ q in E,
            conj ((z a : (ι → ℂ) → ℂ) q) * (p a : (ι → ℂ) → ℂ) q ∂μ :=
        piLp_inner_eq_sum_integral z p
      simp_rw [hinner]
      refine tendsto_finsetSum Finset.univ fun a _ ↦ ?_
      let g (p : ι → ℂ) : ℂ :=
        E.indicator (fun q ↦ (w q : ℂ) * (z a : (ι → ℂ) → ℂ) q) p
      have hg_mem : MemLp g 2 (μ.restrict K) := by
        have h1 : MemLp (fun q ↦ (w q : ℂ) * (z a : (ι → ℂ) → ℂ) q) 2
            ((μ.restrict K).restrict E) := by
          rw [Measure.restrict_restrict_of_subset hEK]
          have hw_meas : AEStronglyMeasurable (fun q ↦ (w q : ℂ)) (μ.restrict E) :=
            (Complex.continuous_ofReal.comp_continuousOn (hw_cont.mono hEK)).aestronglyMeasurable
              hE_meas
          refine MemLp.of_le_mul (c := max Mw 0) (Lp.memLp (z a))
            (hw_meas.mul (Lp.memLp (z a)).aestronglyMeasurable) ?_
          refine (ae_restrict_iff' hE_meas).2 (.of_forall fun q hqE ↦ ?_)
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right ((hMw q (hEK hqE)).trans (le_max_left _ _))
            (norm_nonneg _)
        exact (memLp_indicator_iff_restrict hE_meas.nullMeasurableSet).2 h1
      have h1 := (hweak a g hg_mem).comp (tendsto_add_atTop_nat k₀)
      have hEq (f : (ι → ℂ) → ℂ) :
          ∫ p in K, conj (g p) * f p ∂μ =
            ∫ p in E, conj ((z a : (ι → ℂ) → ℂ) p) * ((w p : ℂ) * f p) ∂μ := by
        have hind : (fun p ↦ conj (g p) * f p) =
            E.indicator fun p ↦ conj ((z a : (ι → ℂ) → ℂ) p) * ((w p : ℂ) * f p) := by
          ext p
          by_cases hp : p ∈ E
          · simp only [g, Set.indicator_of_mem hp, map_mul, conj_ofReal]; ring
          · simp [g, hp]
        rw [hind, integral_indicator hE_meas, Measure.restrict_restrict_of_subset hEK]
      have hterm (j : ℕ) :
          ∫ p in E, conj ((z a : (ι → ℂ) → ℂ) p) *
              ((x j a : (ι → ℂ) → ℂ) p) ∂μ =
            ∫ p in K, conj (g p) * u_seq (j + k₀) a p ∂μ := by
        rw [hEq]
        refine integral_congr_ae ?_
        filter_upwards [(hmul_mem ((hk₀ (j + k₀) (Nat.le_add_left k₀ j)).2.1 a)).coeFn_toLp]
          with p hp
        dsimp only [x]; rw [hp]
      have htarget :
          ∫ p in E, conj ((z a : (ι → ℂ) → ℂ) p) *
              ((y a : (ι → ℂ) → ℂ) p) ∂μ =
            ∫ p in K, conj (g p) * u a p ∂μ := by
        rw [hEq]
        refine integral_congr_ae ?_
        filter_upwards [(hmul_mem (hu_mem a)).coeFn_toLp] with p hp
        dsimp only [y]; rw [hp]
      simpa only [Function.comp_def, hterm, htarget] using h1
    have hx_norm_bdd : ∀ᶠ j in atTop, ‖x j‖ ≤ √(Real.exp η * B) := by
      filter_upwards [hev_unif] with j hj
      have hnsq : ‖x j‖ ^ 2 ≤ Real.exp η * B := by
        rw [piLp_norm_sq_eq_sum_integral]
        have heq_a (a : α) :
            ∫ z in E, ‖(x j a : (ι → ℂ) → ℂ) z‖ ^ 2 ∂μ =
              ∫ z in E, ‖u_seq (j + k₀) a z‖ ^ 2 * Real.exp (-ρ z) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [(hmul_mem ((hk₀ (j + k₀) (Nat.le_add_left k₀ j)).2.1 a)).coeFn_toLp]
            with z hz
          dsimp only [x]
          rw [hz, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
            ← Real.exp_natCast_mul]
          have h2 : (2 : ℕ) * (-ρ z / 2) = -ρ z := by push_cast; ring
          rw [h2, mul_comm]
        simp_rw [heq_a]
        have hle_a (a : α) :
            ∫ z in E, ‖u_seq (j + k₀) a z‖ ^ 2 * Real.exp (-ρ z) ∂μ ≤
              Real.exp η * ∫ z in K, ‖u_seq (j + k₀) a z‖ ^ 2 *
                Real.exp (-ρ_seq (j + k₀) z) ∂μ := by
          have hint_K : IntegrableOn (fun z ↦ ‖u_seq (j + k₀) a z‖ ^ 2 *
              Real.exp (-ρ_seq (j + k₀) z)) K μ := by
            have hcont_k : ContinuousOn (fun z ↦ Real.exp (-ρ_seq (j + k₀) z)) K :=
              Real.continuous_exp.comp_continuousOn
                (hk₀ (j + k₀) (Nat.le_add_left k₀ j)).1.neg
            obtain ⟨Mk, hMk⟩ := hK.exists_bound_of_continuousOn hcont_k
            have hsq := (memLp_two_iff_integrable_sq_norm
              ((hk₀ (j + k₀) (Nat.le_add_left k₀ j)).2.1 a).aestronglyMeasurable).1
              ((hk₀ (j + k₀) (Nat.le_add_left k₀ j)).2.1 a)
            refine (hsq.const_mul (max Mk 0)).mono'
              (hsq.aestronglyMeasurable.mul (hcont_k.aestronglyMeasurable hK_meas)) ?_
            refine (ae_restrict_iff' hK_meas).2 (.of_forall fun z hz ↦ ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)), mul_comm]
            exact mul_le_mul_of_nonneg_right
              ((Real.norm_of_nonneg (Real.exp_nonneg _) ▸ hMk z hz).trans (le_max_left _ _))
              (sq_nonneg _)
          have hint_E :
              IntegrableOn (fun z ↦ ‖u_seq (j + k₀) a z‖ ^ 2 * Real.exp (-ρ z)) E μ := by
            have hsq := (memLp_two_iff_integrable_sq_norm
              (((hk₀ (j + k₀) (Nat.le_add_left k₀ j)).2.1 a).mono_measure
                (Measure.restrict_mono hEK le_rfl)).aestronglyMeasurable).1
              (((hk₀ (j + k₀) (Nat.le_add_left k₀ j)).2.1 a).mono_measure
                (Measure.restrict_mono hEK le_rfl))
            refine (hsq.const_mul (max Mexp 0)).mono'
              (hsq.aestronglyMeasurable.mul ((hexp_cont.mono hEK).aestronglyMeasurable hE_meas)) ?_
            refine (ae_restrict_iff' hE_meas).2 (.of_forall fun z hz ↦ ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)), mul_comm]
            exact mul_le_mul_of_nonneg_right
              ((Real.norm_of_nonneg (Real.exp_nonneg _) ▸ hMexp z (hEK hz)).trans
                (le_max_left _ _))
              (sq_nonneg _)
          calc ∫ z in E, ‖u_seq (j + k₀) a z‖ ^ 2 * Real.exp (-ρ z) ∂μ
              ≤ ∫ z in E, Real.exp η * (‖u_seq (j + k₀) a z‖ ^ 2 *
                  Real.exp (-ρ_seq (j + k₀) z)) ∂μ := by
                refine setIntegral_mono_on hint_E ((hint_K.mono_set hEK).const_mul _) hE_meas
                  fun z hz ↦ ?_
                have h1 : Real.exp (-ρ z) ≤ Real.exp η * Real.exp (-ρ_seq (j + k₀) z) := by
                  rw [← Real.exp_add]
                  exact Real.exp_le_exp.2 (by linarith [hj z hz])
                have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖u_seq (j + k₀) a z‖)
                linarith
            _ = Real.exp η * ∫ z in E, ‖u_seq (j + k₀) a z‖ ^ 2 *
                  Real.exp (-ρ_seq (j + k₀) z) ∂μ := integral_const_mul _ _
            _ ≤ Real.exp η * ∫ z in K, ‖u_seq (j + k₀) a z‖ ^ 2 *
                  Real.exp (-ρ_seq (j + k₀) z) ∂μ :=
                mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_K
                  (.of_forall fun z ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
                  (.of_forall hEK)) (Real.exp_nonneg _)
        calc ∑ a : α, ∫ z in E, ‖u_seq (j + k₀) a z‖ ^ 2 * Real.exp (-ρ z) ∂μ
            ≤ ∑ a : α, Real.exp η * ∫ z in K, ‖u_seq (j + k₀) a z‖ ^ 2 *
                Real.exp (-ρ_seq (j + k₀) z) ∂μ := Finset.sum_le_sum fun a _ ↦ hle_a a
          _ = Real.exp η * ∑ a : α, ∫ z in K, ‖u_seq (j + k₀) a z‖ ^ 2 *
                Real.exp (-ρ_seq (j + k₀) z) ∂μ := (Finset.mul_sum _ _ _).symm
          _ ≤ Real.exp η * B :=
              mul_le_mul_of_nonneg_left
                (hk₀ (j + k₀) (Nat.le_add_left k₀ j)).2.2 (Real.exp_nonneg _)
      rw [← Real.sqrt_sq (norm_nonneg (x j))]
      exact Real.sqrt_le_sqrt hnsq
    have hy_norm : ‖y‖ ≤ √(Real.exp η * B) :=
      norm_le_of_weak_tendsto_hilbert (Real.sqrt_nonneg _) hx_weak hx_norm_bdd
    have hy_sq : ‖y‖ ^ 2 ≤ Real.exp η * B :=
      (pow_le_pow_left₀ (norm_nonneg y) hy_norm 2).trans_eq
        (Real.sq_sqrt (mul_nonneg (Real.exp_nonneg _) hB))
    have hy_eq :
        ‖y‖ ^ 2 = ∑ a : α, ∫ z in E, ‖u a z‖ ^ 2 * Real.exp (-ρ z) ∂μ := by
      rw [piLp_norm_sq_eq_sum_integral]
      refine Finset.sum_congr rfl fun a _ ↦ integral_congr_ae ?_
      filter_upwards [(hmul_mem (hu_mem a)).coeFn_toLp] with z hz
      dsimp only [y]
      rw [hz, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← Real.exp_natCast_mul]
      have h2 : (2 : ℕ) * (-ρ z / 2) = -ρ z := by push_cast; ring
      rw [h2, mul_comm]
    linarith
  -- Step 2: Apply Egorov's theorem with `ε_m = 2^{-(m + 1)}` on `μ.restrict K` and pass to `K`.
  have heg (m : ℕ) : ∃ t : Set (ι → ℂ), MeasurableSet t ∧
      (μ.restrict K) t ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + 1) ∧
      TendstoUniformlyOn (fun j ↦ ρ_seq (j + k₀)) ρ atTop tᶜ := by
    have hmeas (j : ℕ) : AEStronglyMeasurable (ρ_seq (j + k₀)) (μ.restrict K) :=
      (hk₀ (j + k₀) (Nat.le_add_left k₀ j)).1.aestronglyMeasurable hK_meas
    have hae : ∀ᵐ z ∂(μ.restrict K),
        Tendsto (fun j ↦ ρ_seq (j + k₀) z) atTop (𝓝 (ρ z)) :=
      (ae_restrict_iff' hK_meas).2 (.of_forall fun z hz ↦
        (hρ_lim z hz).comp (tendsto_add_atTop_nat k₀))
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ (m + 1) :=
      ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
    exact tendstoUniformlyOn_of_ae_tendsto' hmeas hae hpos
  choose t ht_meas ht_le ht_unif using heg
  -- Nested `E m := K \ ⋃ j ≥ m, t j`: monotone, `E m ⊆ K \ t m`, `μ (K \ ⋃ m, E m) = 0`.
  let bad (m : ℕ) : Set (ι → ℂ) := ⋃ j : ℕ, t (j + m)
  let E (m : ℕ) : Set (ι → ℂ) := K \ bad m
  have hE_meas (m : ℕ) : MeasurableSet (E m) :=
    hK_meas.diff (MeasurableSet.iUnion fun j ↦ ht_meas (j + m))
  have hE_sub (m : ℕ) : E m ⊆ K := sdiff_subset
  have hE_unif (m : ℕ) : TendstoUniformlyOn (fun j ↦ ρ_seq (j + k₀)) ρ atTop (E m) :=
    (ht_unif m).mono fun z hz ↦ fun hzm ↦ hz.2 (mem_iUnion.2 ⟨0, by simpa using hzm⟩)
  have hbad_meas_le (m : ℕ) : (μ.restrict K) (bad m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
    calc (μ.restrict K) (bad m)
        ≤ ∑' j : ℕ, (μ.restrict K) (t (j + m)) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (j + m + 1) :=
          tsum_le_tsum fun j ↦ ht_le (j + m)
      _ = (2 : ℝ≥0∞)⁻¹ ^ (m + 1) * ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          rw [← pow_add]; congr 1; omega
      _ = (2 : ℝ≥0∞)⁻¹ ^ (m + 1) * (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := by
          rw [ENNReal.tsum_geometric]
      _ = (2 : ℝ≥0∞)⁻¹ ^ m := by
          rw [pow_succ, mul_assoc]
          have h1 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 two_ne_zero)]
            ring_nf
            rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
          rw [h1, ENNReal.mul_inv_cancel (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top).ne'
            (ENNReal.inv_ne_top.2 two_ne_zero), mul_one]
  have hbad_inter_zero : (μ.restrict K) (⋂ m, bad m) = 0 := by
    refine le_antisymm ?_ zero_le
    have hlim0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ m) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact ge_of_tendsto' hlim0 fun m ↦ (measure_mono (iInter_subset bad m)).trans (hbad_meas_le m)
  have hlim_a (a : α) :
      Tendsto (fun m ↦ ∫ z in E m, ‖u a z‖ ^ 2 * Real.exp (-ρ z) ∂μ) atTop
        (𝓝 (∫ z in K, ‖u a z‖ ^ 2 * Real.exp (-ρ z) ∂μ)) := by
    have hint_K : IntegrableOn (fun z ↦ ‖u a z‖ ^ 2 * Real.exp (-ρ z)) K μ := by
      have hsq := (memLp_two_iff_integrable_sq_norm (hu_mem a).aestronglyMeasurable).1 (hu_mem a)
      refine (hsq.const_mul (max Mexp 0)).mono'
        (hsq.aestronglyMeasurable.mul (hexp_cont.aestronglyMeasurable hK_meas)) ?_
      refine (ae_restrict_iff' hK_meas).2 (.of_forall fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_of_nonneg (Real.exp_nonneg _) ▸ hMexp z hz).trans (le_max_left _ _))
        (sq_nonneg _)
    have heq_m (m : ℕ) :
        ∫ z in E m, ‖u a z‖ ^ 2 * Real.exp (-ρ z) ∂μ =
          ∫ z in K, (E m).indicator (fun w ↦ ‖u a w‖ ^ 2 * Real.exp (-ρ w)) z ∂μ := by
      rw [integral_indicator (hE_meas m), Measure.restrict_restrict_of_subset (hE_sub m)]
    simp_rw [heq_m]
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖u a z‖ ^ 2 * Real.exp (-ρ z))
      (fun m ↦ hint_K.aestronglyMeasurable.indicator (hE_meas m)) hint_K
      (fun m ↦ .of_forall fun z ↦ by
        by_cases hz : z ∈ E m
        · simp [hz, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
        · simp [hz, mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)]) ?_
    have hae_good : ∀ᵐ z ∂(μ.restrict K), z ∉ ⋂ m, bad m :=
      compl_mem_ae_iff.2 (by simpa [compl_compl] using hbad_inter_zero)
    filter_upwards [hae_good, ae_restrict_mem hK_meas] with z hz_good hzK
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, z ∉ bad m₀ := by
      simpa only [mem_iInter, not_forall] using hz_good
    refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop m₀).mono fun m hm ↦ ?_)
    have hzEm : z ∈ E m := ⟨hzK, fun hzm ↦ hm₀ <| by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hzm
      refine mem_iUnion.2 ⟨j + (m - m₀), ?_⟩
      rwa [show j + (m - m₀) + m₀ = j + m by omega]⟩
    simp [hzEm]
  exact le_of_tendsto (tendsto_finsetSum Finset.univ fun a _ ↦ hlim_a a)
    (.of_forall fun m ↦ hE_bound (hE_sub m) (hE_meas m) (hE_unif m))

/-- Monotone exhaustion integrability: if `K m ↑ U` is a monotone compact exhaustion of an open
set `U`, `ρ` is continuous on `U`, `u a ∈ L²(K m)` for every `m`, and
`∑ a, ∫_{K m} ‖u a‖² e^{-ρ} ≤ B` for all `m`, then `(∑ a, ‖u a‖²) e^{-ρ}` is integrable on
`U` with integral `≤ B`. -/
theorem integrableOn_and_integral_sum_norm_sq_exp_neg_le_of_compact_exhaustion
    {μ : Measure (ι → ℂ)} {U : Set (ι → ℂ)} (hU : IsOpen U)
    {K : ℕ → Set (ι → ℂ)} (hK_mono : Monotone K) (hK_cpt : ∀ m, IsCompact (K m))
    (hK_sub : ∀ m, K m ⊆ U) (hK_union : (⋃ m, K m) = U)
    {ρ : (ι → ℂ) → ℝ} (hρ : ContinuousOn ρ U) {u : α → (ι → ℂ) → ℂ}
    (hu_mem : ∀ m a, MemLp (u a) 2 (μ.restrict (K m))) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ m, ∑ a : α, ∫ z in K m, ‖u a z‖ ^ 2 * Real.exp (-ρ z) ∂μ ≤ B) :
    IntegrableOn (fun z ↦ (∑ a : α, ‖u a z‖ ^ 2) * Real.exp (-ρ z)) U μ ∧
      ∫ z in U, (∑ a : α, ‖u a z‖ ^ 2) * Real.exp (-ρ z) ∂μ ≤ B := by
  let f (z : ι → ℂ) : ℝ := (∑ a : α, ‖u a z‖ ^ 2) * Real.exp (-ρ z)
  have hf_nn (z : ι → ℂ) : 0 ≤ f z :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _)
  have hf_int_m (m : ℕ) : IntegrableOn f (K m) μ := by
    have hK_meas : MeasurableSet (K m) := (hK_cpt m).isClosed.measurableSet
    have hexp_cont : ContinuousOn (fun z ↦ Real.exp (-ρ z)) (K m) :=
      Real.continuous_exp.comp_continuousOn (hρ.mono (hK_sub m)).neg
    obtain ⟨Mexp, hMexp⟩ := (hK_cpt m).exists_bound_of_continuousOn hexp_cont
    have hterm (a : α) : IntegrableOn (fun z ↦ ‖u a z‖ ^ 2 * Real.exp (-ρ z)) (K m) μ := by
      have hsq :=
        (memLp_two_iff_integrable_sq_norm (hu_mem m a).aestronglyMeasurable).1 (hu_mem m a)
      refine (hsq.const_mul (max Mexp 0)).mono'
        (hsq.aestronglyMeasurable.mul (hexp_cont.aestronglyMeasurable hK_meas)) ?_
      refine (ae_restrict_iff' hK_meas).2 (.of_forall fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_of_nonneg (Real.exp_nonneg _) ▸ hMexp z hz).trans (le_max_left _ _))
        (sq_nonneg _)
    exact (integrable_finsetSum Finset.univ fun a _ ↦ hterm a).congr
      (.of_forall fun z ↦ by simp only [f, Finset.sum_mul])
  have hf_meas : AEStronglyMeasurable f (μ.restrict U) := by
    rw [← hK_union]
    exact aestronglyMeasurable_iUnion_iff.2 fun m ↦ (hf_int_m m).aestronglyMeasurable
  have hf_int_le (m : ℕ) : ∫ z in K m, f z ∂μ ≤ B := by
    have heq : ∫ z in K m, f z ∂μ =
        ∑ a : α, ∫ z in K m, ‖u a z‖ ^ 2 * Real.exp (-ρ z) ∂μ := by
      have hpt (z : ι → ℂ) : f z = ∑ a : α, ‖u a z‖ ^ 2 * Real.exp (-ρ z) := by
        simp only [f, Finset.sum_mul]
      simp_rw [hpt]
      refine integral_finsetSum Finset.univ fun a _ ↦ ?_
      have hK_meas : MeasurableSet (K m) := (hK_cpt m).isClosed.measurableSet
      have hexp_cont : ContinuousOn (fun z ↦ Real.exp (-ρ z)) (K m) :=
        Real.continuous_exp.comp_continuousOn (hρ.mono (hK_sub m)).neg
      obtain ⟨Mexp, hMexp⟩ := (hK_cpt m).exists_bound_of_continuousOn hexp_cont
      have hsq :=
        (memLp_two_iff_integrable_sq_norm (hu_mem m a).aestronglyMeasurable).1 (hu_mem m a)
      refine (hsq.const_mul (max Mexp 0)).mono'
        (hsq.aestronglyMeasurable.mul (hexp_cont.aestronglyMeasurable hK_meas)) ?_
      refine (ae_restrict_iff' hK_meas).2 (.of_forall fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_of_nonneg (Real.exp_nonneg _) ▸ hMexp z hz).trans (le_max_left _ _))
        (sq_nonneg _)
    rw [heq]; exact hbdd m
  have hlint_le : ∫⁻ z in U, ENNReal.ofReal (f z) ∂μ ≤ ENNReal.ofReal B := by
    have hK_meas (m : ℕ) : MeasurableSet (K m) := (hK_cpt m).isClosed.measurableSet
    have hsup : (fun z ↦ U.indicator (fun w ↦ ENNReal.ofReal (f w)) z) =
        fun z ↦ ⨆ m : ℕ, (K m).indicator (fun w ↦ ENNReal.ofReal (f w)) z := by
      ext z
      by_cases hz : z ∈ U
      · rw [Set.indicator_of_mem hz]
        obtain ⟨m₀, hm₀⟩ := mem_iUnion.1 (hK_union.symm ▸ hz)
        refine le_antisymm (le_iSup_of_le m₀ (by simp [hm₀])) (iSup_le fun m ↦ ?_)
        by_cases hzm : z ∈ K m <;> simp [hzm]
      · rw [Set.indicator_of_notMem hz]
        symm
        exact le_antisymm
          (iSup_le fun m ↦ by simp [Set.indicator_of_notMem (fun hm ↦ hz (hK_sub m hm))])
          zero_le
    have hmono_ind : Monotone fun m : ℕ ↦ (K m).indicator (fun w ↦ ENNReal.ofReal (f w)) :=
      fun m₁ m₂ hle z ↦ by
        by_cases hz : z ∈ K m₁
        · simp [hz, hK_mono hle hz]
        · simp [hz]
    have hae_m (m : ℕ) : AEMeasurable ((K m).indicator (fun w ↦ ENNReal.ofReal (f w))) μ :=
      (aemeasurable_indicator_iff (hK_meas m)).2
        (hf_int_m m).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [← lintegral_indicator hU.measurableSet, hsup,
      lintegral_iSup' hae_m (.of_forall fun z _ _ hle ↦ hmono_ind hle z)]
    refine iSup_le fun m ↦ ?_
    rw [lintegral_indicator (hK_meas m),
      ← ofReal_integral_eq_lintegral_ofReal (hf_int_m m) (.of_forall hf_nn)]
    exact ENNReal.ofReal_le_ofReal (hf_int_le m)
  have hf_int_U : IntegrableOn f U μ := by
    refine ⟨hf_meas, ?_⟩
    rw [HasFiniteIntegral]
    have h_enorm : (fun z ↦ ‖f z‖ₑ) = fun z ↦ ENNReal.ofReal (f z) :=
      funext fun z ↦ Real.eNorm_eq_ofReal (hf_nn z)
    rw [h_enorm]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf_int_U, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB,
    ofReal_integral_eq_lintegral_ofReal hf_int_U (.of_forall hf_nn)]
  exact hlint_le

end EgorovLowerSemicontinuity

end Complex
