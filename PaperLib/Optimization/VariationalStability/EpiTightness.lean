module

public import PaperLib.Topology.Hyperspace.CompactLimits
public import TauCeti.Topology.Semicontinuity.GammaConvergence

/-!
# Epi-Convergence Tightness, Coercive Attainment, and Painlevé–Kuratowski Recovery

This module develops tightness for sequences of extended-real functionals on topological spaces,
the fundamental convergence theorems of Γ-convergence for infima and approximate minimizers,
compact-sublevel attainment for lower semicontinuous functionals, Painlevé–Kuratowski sequential
recovery in pseudometric spaces, and concrete witnesses on $\mathbb{R}$.

## Main declarations

- `TauCeti.Tight`, `TauCeti.tight_def`, `TauCeti.tight_iff`,
  `TauCeti.Equicoercive.tight`, `TauCeti.Equicoercive.tight_of_eventually_iInf_le`,
  `TauCeti.Equicoercive.tight_of_tendstoGamma`, `TauCeti.Tight.comp`,
  `TauCeti.Tight.of_eventually_exists_isMinOn_mem`: tightness predicate and permanence API.
- `TauCeti.limsup_iInf_le_of_exists_recovery`,
  `TauCeti.TendstoGamma.le_iInf_add_of_tendsto_of_limsup_le`,
  `TauCeti.TendstoGamma.isMinOn_of_tendsto_of_tendsto_zero`,
  `TauCeti.TendstoGamma.tendsto_iInf_of_tendsto_of_tendsto_zero`: upper infimum semicontinuity
  from recovery sequences, cluster points of approximate minimizers, and infimum convergence along
  convergent approximate minimizers.
- `TauCeti.TendstoGamma.tendsto_iInf_of_tight`,
  `TauCeti.TendstoGamma.exists_eventually_epsMinimizer_tendsto`,
  `TauCeti.TendstoGamma.exists_epsMinimizer_tendsto`,
  `LowerSemicontinuous.exists_isMinOn_of_isCompact_sublevel`: infimum convergence under
  tightness, extraction of convergent approximate minimizer sequences, and coercive attainment.
- `TopologicalSpace.exists_mem_tendsto_of_tendsto_infDist`,
  `TopologicalSpace.exists_mem_tendsto_of_forall_nonempty_tendsto_infDist`: Painlevé–Kuratowski
  sequential recovery from vanishing `Metric.infDist`.
- `TauCeti.exists_tight_tendstoGamma_real_witness`,
  `TauCeti.exists_tendstoGamma_not_tight_real_witness`,
  `TauCeti.exists_equicoercive_not_tight_real_witness`: positive, negative, and sharpness
  witnesses on $\mathbb{R}$.

## References

* Johannes O. Royset, *On Stability in Optimistic Bilevel Optimization*, arXiv:2408.13323 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace TauCeti

section Tightness

variable {X : Type*} [TopologicalSpace X] {F : ℕ → X → EReal} {f : X → EReal}

/-- A sequence of extended-real functionals `F : ℕ → X → EReal` is *tight* if for every
`ε > 0`, there exists a compact set `K ⊆ X` capturing the infima of `F n` up to `ε` eventually. -/
def Tight (F : ℕ → X → EReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
    ∀ᶠ n in atTop, ⨅ x ∈ K, F n x ≤ (⨅ x, F n x) + (ε : EReal)

/-- Definitional equality for `TauCeti.Tight`. -/
theorem tight_def (F : ℕ → X → EReal) :
    Tight F = ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ n in atTop, ⨅ x ∈ K, F n x ≤ (⨅ x, F n x) + (ε : EReal) :=
  rfl

/-- Logical characterization of `TauCeti.Tight`. -/
@[simp, grind =]
theorem tight_iff (F : ℕ → X → EReal) :
    Tight F ↔ ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ n in atTop, ⨅ x ∈ K, F n x ≤ (⨅ x, F n x) + (ε : EReal) :=
  Iff.rfl

private lemma ereal_le_add_coe_of_nonneg (a : EReal) {ε : ℝ} (hε : 0 ≤ ε) :
    a ≤ a + (ε : EReal) := by
  induction a with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  | top => simp

private lemma ereal_add_lt_add_coe_right {a b : EReal} (hab : a < b) (ε : ℝ) :
    a + (ε : EReal) < b + (ε : EReal) := by
  induction a with
  | bot =>
    induction b with
    | bot => exact absurd hab (lt_irrefl _)
    | coe r => simp [← EReal.coe_add]
    | top => simp
  | coe r =>
    induction b with
    | bot => exact absurd hab (not_lt_of_ge bot_le)
    | coe s =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      rw [EReal.coe_lt_coe_iff] at hab
      linarith
    | top =>
      rw [← EReal.coe_add, EReal.top_add_coe]
      exact EReal.coe_lt_top _
  | top => exact absurd hab (not_lt_of_ge le_top)

private lemma ereal_le_add_coe_iff {a b : EReal} (ε : ℝ) :
    a ≤ b + (ε : EReal) ↔ a - (ε : EReal) ≤ b := by
  induction a with
  | bot => simp
  | coe r =>
    induction b with
    | bot => simp [← EReal.coe_sub]
    | coe s =>
      rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    | top => simp
  | top => simp

/-- An equicoercive sequence whose infima are eventually bounded above by a real constant `t` is
tight. Without an upper bound on `⨅ x, F n x`, equicoercivity alone does not imply tightness (see
`TauCeti.exists_equicoercive_not_tight_real_witness`). -/
theorem Equicoercive.tight_of_eventually_iInf_le (hF : Equicoercive F) {t : ℝ}
    (ht : ∀ᶠ n in atTop, ⨅ x, F n x ≤ (t : EReal)) : Tight F := by
  intro ε hε
  obtain ⟨K, hK, hFK⟩ := equicoercive_def.1 hF (t + 1)
  refine ⟨K, hK, ht.mono fun n hn ↦ ?_⟩
  have hlt : ⨅ x, F n x < ((t + 1 : ℝ) : EReal) :=
    hn.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one t))
  have hle : ⨅ x ∈ K, F n x ≤ ⨅ x, F n x := by
    refine le_of_forall_gt fun c hc ↦ ?_
    obtain ⟨y, hy⟩ := iInf_lt_iff.1 (lt_min hlt hc)
    have hyK : y ∈ K := hFK n y (hy.le.trans (min_le_left _ _))
    exact (iInf₂_le y hyK).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  exact hle.trans (ereal_le_add_coe_of_nonneg _ hε.le)

/-- An equicoercive sequence with `limsup (fun n ↦ ⨅ x, F n x) atTop < ⊤` is tight. -/
theorem Equicoercive.tight (hF : Equicoercive F)
    (hb : limsup (fun n ↦ ⨅ x, F n x) atTop < ⊤) : Tight F := by
  obtain ⟨t, ht, -⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  exact hF.tight_of_eventually_iInf_le
    ((eventually_lt_of_limsup_lt ht).mono fun _ hn ↦ hn.le)

/-- An equicoercive Γ-convergent sequence whose Γ-limit has infimum strictly below `⊤` is
tight. -/
theorem Equicoercive.tight_of_tendstoGamma (hF : Equicoercive F) (hg : TendstoGamma F f)
    (hf : ⨅ x, f x < ⊤) : Tight F :=
  hF.tight (hg.limsup_iInf_le.trans_lt hf)

/-- Tightness passes to reindexings tending to infinity, in particular to subsequences. -/
theorem Tight.comp (h : Tight F) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tight (fun k ↦ F (φ k)) := by
  intro ε hε
  obtain ⟨K, hK, hev⟩ := h ε hε
  exact ⟨K, hK, hφ.eventually hev⟩

/-- If a compact set `K` eventually contains a global minimizer of `F n`, then `F` is tight. -/
theorem Tight.of_eventually_exists_isMinOn_mem {K : Set X} (hK : IsCompact K)
    (hmin : ∀ᶠ n in atTop, ∃ x ∈ K, IsMinOn (F n) univ x) : Tight F := by
  intro ε hε
  refine ⟨K, hK, hmin.mono fun n ⟨x, hxK, hxmin⟩ ↦ ?_⟩
  have hle : ⨅ y ∈ K, F n y ≤ ⨅ y, F n y :=
    (iInf₂_le x hxK).trans (le_iInf fun y ↦ hxmin (mem_univ y))
  exact hle.trans (ereal_le_add_coe_of_nonneg _ hε.le)

end Tightness

section InfimaAndApproximateMinimizers

variable {X : Type*} [TopologicalSpace X] {F : ℕ → X → EReal} {f : X → EReal}

/-- Existence of recovery sequences for `f` (without requiring the `liminf` half of
`TauCeti.TendstoGamma`) implies `limsup (fun n ↦ ⨅ x, F n x) atTop ≤ ⨅ x, f x`. -/
theorem limsup_iInf_le_of_exists_recovery
    (hrec : ∀ x, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ limsup (fun n ↦ F n (u n)) atTop ≤ f x) :
    limsup (fun n ↦ ⨅ x, F n x) atTop ≤ ⨅ x, f x :=
  le_iInf fun x ↦ by
    obtain ⟨u, -, hle⟩ := hrec x
    exact (limsup_le_limsup (Eventually.of_forall fun n ↦ iInf_le _ (u n))).trans hle

namespace TendstoGamma

/-- Any cluster point `x₀` of `ε (φ k)`-minimizers along a sequence `φ k → ∞`, where
`limsup (ε (φ k)) ≤ ε₀`, satisfies `f x₀ ≤ (⨅ x, f x) + ε₀`. -/
theorem le_iInf_add_of_tendsto_of_limsup_le (h : TendstoGamma F f) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {u : ℕ → X} {x₀ : X} (hx₀ : Tendsto (u ∘ φ) atTop (𝓝 x₀))
    {ε : ℕ → ℝ} {ε₀ : ℝ}
    (hmin : ∀ᶠ k in atTop, F (φ k) (u (φ k)) ≤ (⨅ x, F (φ k) x) + (ε (φ k) : EReal))
    (hε : limsup (fun k ↦ (ε (φ k) : EReal)) atTop ≤ (ε₀ : EReal)) :
    f x₀ ≤ (⨅ x, f x) + (ε₀ : EReal) := by
  have hpoint : ∀ y, f x₀ ≤ f y + (ε₀ : EReal) := by
    intro y
    rcases eq_or_ne (f y) ⊤ with htop | hntop
    · rw [htop, EReal.top_add_coe]
      exact le_top
    obtain ⟨v, -, hv⟩ := (h.comp hφ).exists_tendsto_limsup_le y
    have hv_ne_top : limsup (fun k ↦ F (φ k) (v k)) atTop ≠ ⊤ :=
      (hv.trans_lt (lt_top_iff_ne_top.2 hntop)).ne
    have hε_ne_top : limsup (fun k ↦ (ε (φ k) : EReal)) atTop ≠ ⊤ :=
      (hε.trans_lt (EReal.coe_lt_top ε₀)).ne
    calc
      f x₀ ≤ liminf (fun k ↦ F (φ k) (u (φ k))) atTop := (h.comp hφ).le_liminf hx₀
      _ ≤ liminf (fun k ↦ (⨅ x, F (φ k) x) + (ε (φ k) : EReal)) atTop := liminf_le_liminf hmin
      _ ≤ liminf (fun k ↦ F (φ k) (v k) + (ε (φ k) : EReal)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k ↦ add_le_add (iInf_le _ (v k)) le_rfl)
      _ ≤ limsup (fun k ↦ F (φ k) (v k) + (ε (φ k) : EReal)) atTop := liminf_le_limsup
      _ ≤ limsup (fun k ↦ F (φ k) (v k)) atTop + limsup (fun k ↦ (ε (φ k) : EReal)) atTop :=
          EReal.limsup_add_le (.inr hε_ne_top) (.inl hv_ne_top)
      _ ≤ f y + (ε₀ : EReal) := add_le_add hv hε
  rw [ereal_le_add_coe_iff]
  exact le_iInf fun y ↦ (ereal_le_add_coe_iff ε₀).1 (hpoint y)

/-- A cluster point of `ε (φ k)`-minimizers with `ε (φ k) → 0` minimizes the Γ-limit `f`. -/
theorem isMinOn_of_tendsto_of_tendsto_zero (h : TendstoGamma F f) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {u : ℕ → X} {x₀ : X} (hx₀ : Tendsto (u ∘ φ) atTop (𝓝 x₀))
    {ε : ℕ → ℝ}
    (hmin : ∀ᶠ k in atTop, F (φ k) (u (φ k)) ≤ (⨅ x, F (φ k) x) + (ε (φ k) : EReal))
    (hε : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0)) :
    IsMinOn f univ x₀ := by
  have hεlim : limsup (fun k ↦ (ε (φ k) : EReal)) atTop ≤ ((0 : ℝ) : EReal) := by
    rw [(EReal.tendsto_coe.2 hε).limsup_eq]
  have hle : f x₀ ≤ ⨅ x, f x := by
    simpa only [EReal.coe_zero, add_zero] using
      h.le_iInf_add_of_tendsto_of_limsup_le hφ hx₀ hmin hεlim
  exact fun y _ ↦ hle.trans (iInf_le f y)

/-- Along a subsequence `φ k → ∞` admitting a convergent sequence of `ε (φ k)`-minimizers with
`ε (φ k) → 0`, the infima `⨅ x, F (φ k) x` converge to `⨅ x, f x` (including `⊥` and `⊤`). -/
theorem tendsto_iInf_of_tendsto_of_tendsto_zero (h : TendstoGamma F f) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {u : ℕ → X} {x₀ : X} (hx₀ : Tendsto (u ∘ φ) atTop (𝓝 x₀))
    {ε : ℕ → ℝ}
    (hmin : ∀ᶠ k in atTop, F (φ k) (u (φ k)) ≤ (⨅ x, F (φ k) x) + (ε (φ k) : EReal))
    (hε : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ⨅ x, F (φ k) x) atTop (𝓝 (⨅ x, f x)) := by
  have hmin_f : IsMinOn f univ x₀ := h.isMinOn_of_tendsto_of_tendsto_zero hφ hx₀ hmin hε
  have hfx₀ : f x₀ = ⨅ x, f x := le_antisymm (le_iInf fun y ↦ hmin_f (mem_univ y)) (iInf_le f x₀)
  have hεlim : limsup (fun k ↦ (ε (φ k) : EReal)) atTop = (0 : EReal) :=
    (EReal.tendsto_coe.2 hε).limsup_eq
  refine tendsto_of_le_liminf_of_limsup_le ?_ (h.comp hφ).limsup_iInf_le
  calc
    ⨅ x, f x = f x₀ := hfx₀.symm
    _ ≤ liminf (fun k ↦ F (φ k) (u (φ k))) atTop := (h.comp hφ).le_liminf hx₀
    _ ≤ liminf (fun k ↦ (ε (φ k) : EReal) + ⨅ x, F (φ k) x) atTop := by
        refine liminf_le_liminf (hmin.mono fun k hk ↦ ?_)
        simpa only [add_comm] using hk
    _ ≤ limsup (fun k ↦ (ε (φ k) : EReal)) atTop + liminf (fun k ↦ ⨅ x, F (φ k) x) atTop :=
        EReal.liminf_add_le (.inl (by rw [hεlim]; exact EReal.zero_ne_bot))
          (.inl (by rw [hεlim]; exact EReal.zero_ne_top))
    _ = liminf (fun k ↦ ⨅ x, F (φ k) x) atTop := by rw [hεlim, zero_add]

/-- On a first-countable space, if `F` Γ-converges to `f` and `F` is tight, then the infima
`⨅ x, F n x` converge to `⨅ x, f x` (including `⊥` and `⊤`). -/
theorem tendsto_iInf_of_tight [FirstCountableTopology X] (h : TendstoGamma F f)
    (htight : Tight F) :
    Tendsto (fun n ↦ ⨅ x, F n x) atTop (𝓝 (⨅ x, f x)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ h.limsup_iInf_le
  by_contra! hlt
  obtain ⟨t₁, ht₁_low, ht₁_high⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨t₂, ht₁₂, ht₂_high⟩ := EReal.lt_iff_exists_real_btwn.1 ht₁_high
  have hε : 0 < t₂ - t₁ := sub_pos.2 (EReal.coe_lt_coe_iff.1 ht₁₂)
  obtain ⟨K, hK, hK_ev⟩ := htight (t₂ - t₁) hε
  have hfreq_inf : ∃ᶠ n in atTop, ⨅ x, F n x < (t₁ : EReal) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) ht₁_low
  have hfreq : ∃ᶠ n in atTop, ∃ y ∈ K, F n y < (t₂ : EReal) := by
    refine (hfreq_inf.and_eventually hK_ev).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_
    have hlt₂ : ⨅ x ∈ K, F n x < (t₂ : EReal) := by
      have hadd := ereal_add_lt_add_coe_right hn₁ (t₂ - t₁)
      have hsum : (t₁ : EReal) + ((t₂ - t₁ : ℝ) : EReal) = (t₂ : EReal) := by
        rw [← EReal.coe_add, add_sub_cancel]
      exact hn₂.trans_lt (hsum ▸ hadd)
    simpa only [iInf_lt_iff, exists_prop] using hlt₂
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hfreq
  choose y hyK hyF using hφP
  obtain ⟨x₀, -, ψ, hψ, hx₀⟩ := hK.tendsto_subseq hyK
  have hfx₀ : f x₀ ≤ (t₂ : EReal) := by
    calc
      f x₀ ≤ liminf (fun j ↦ F (φ (ψ j)) (y (ψ j))) atTop :=
          (h.comp (hφ.comp hψ).tendsto_atTop).le_liminf hx₀
      _ ≤ (t₂ : EReal) :=
          (liminf_le_liminf (Eventually.of_forall fun j ↦ (hyF (ψ j)).le)).trans_eq
            (liminf_const _)
  exact ht₂_high.not_ge ((iInf_le f x₀).trans hfx₀)

/-- If `F` Γ-converges to `f`, `⨅ x, F n x → ⨅ x, f x`, and `x₀` minimizes `f` with finite
value `f x₀ ≠ ⊥, ⊤`, then there exist `ε n ≥ 0` with `ε n → 0` and `u n → x₀` such that `u n`
is eventually a finite-valued `ε n`-minimizer of `F n`. -/
theorem exists_eventually_epsMinimizer_tendsto (h : TendstoGamma F f)
    (hinf : Tendsto (fun n ↦ ⨅ x, F n x) atTop (𝓝 (⨅ x, f x)))
    {x₀ : X} (hx₀ : IsMinOn f univ x₀) (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) :
    ∃ (ε : ℕ → ℝ) (u : ℕ → X),
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 x₀) ∧
      ∀ᶠ n in atTop, F n (u n) < ⊤ ∧ F n (u n) ≤ (⨅ x, F n x) + (ε n : EReal) := by
  have hm : ⨅ x, f x = f x₀ := le_antisymm (iInf_le f x₀) (le_iInf fun y ↦ hx₀ (mem_univ y))
  obtain ⟨u, hu, hrec⟩ := h.exists_tendsto_limsup_le x₀
  have hFu : Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (f x₀)) :=
    tendsto_of_le_liminf_of_limsup_le (h.le_liminf hu) hrec
  have hFu_real : Tendsto (fun n ↦ (F n (u n)).toReal) atTop (𝓝 (f x₀).toReal) :=
    (EReal.tendsto_toReal htop hbot).comp hFu
  have hinf_real : Tendsto (fun n ↦ (⨅ x, F n x).toReal) atTop (𝓝 (f x₀).toReal) :=
    (EReal.tendsto_toReal htop hbot).comp (hm ▸ hinf)
  let ε : ℕ → ℝ := fun n ↦ max ((F n (u n)).toReal - (⨅ x, F n x).toReal) 0
  refine ⟨ε, u, fun n ↦ le_max_right _ _, ?_, hu, ?_⟩
  · have hdiff : Tendsto (fun n ↦ (F n (u n)).toReal - (⨅ x, F n x).toReal) atTop (𝓝 0) := by
      simpa only [sub_self] using hFu_real.sub hinf_real
    simpa only [ε, max_self] using hdiff.max (tendsto_const_nhds (x := (0 : ℝ)))
  · have hFu_fin : ∀ᶠ n in atTop, F n (u n) ≠ ⊥ ∧ F n (u n) ≠ ⊤ := by
      have hmem : ({⊥, ⊤}ᶜ : Set EReal) ∈ 𝓝 (f x₀) :=
        ({⊥, ⊤} : Set EReal).toFinite.isClosed.compl_mem_nhds
          (by simp [hbot, htop])
      exact (hFu.eventually hmem).mono fun n hn ↦ by
        simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using hn
    have hinf_fin : ∀ᶠ n in atTop, (⨅ x, F n x) ≠ ⊥ ∧ (⨅ x, F n x) ≠ ⊤ := by
      have hmem : ({⊥, ⊤}ᶜ : Set EReal) ∈ 𝓝 (⨅ x, f x) :=
        hm ▸ ({⊥, ⊤} : Set EReal).toFinite.isClosed.compl_mem_nhds
          (by simp [hbot, htop])
      exact (hinf.eventually hmem).mono fun n hn ↦ by
        simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using hn
    filter_upwards [hFu_fin, hinf_fin] with n ⟨hFu_bot, hFu_top⟩ ⟨hinf_bot, hinf_top⟩
    refine ⟨lt_top_iff_ne_top.2 hFu_top, ?_⟩
    rw [← EReal.coe_toReal hFu_top hFu_bot, ← EReal.coe_toReal hinf_top hinf_bot,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hle : (F n (u n)).toReal - (⨅ x, F n x).toReal ≤ ε n := le_max_left _ _
    linarith

/-- Under the hypotheses of `TauCeti.TendstoGamma.exists_eventually_epsMinimizer_tendsto`, if
every `F n` admits a finite `1`-minimizer, then `u n` can be chosen to be a finite
`ε n`-minimizer for all `n : ℕ`. -/
theorem exists_epsMinimizer_tendsto (h : TendstoGamma F f)
    (hinf : Tendsto (fun n ↦ ⨅ x, F n x) atTop (𝓝 (⨅ x, f x)))
    {x₀ : X} (hx₀ : IsMinOn f univ x₀) (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤)
    (hw : ∀ n, ∃ w, F n w < ⊤ ∧ F n w ≤ (⨅ x, F n x) + (1 : EReal)) :
    ∃ (ε : ℕ → ℝ) (u : ℕ → X),
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 x₀) ∧
      ∀ n, F n (u n) < ⊤ ∧ F n (u n) ≤ (⨅ x, F n x) + (ε n : EReal) := by
  classical
  obtain ⟨ε₀, u₀, hε₀_nonneg, hε₀_lim, hu₀_lim, hev⟩ :=
    h.exists_eventually_epsMinimizer_tendsto hinf hx₀ hbot htop
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  choose w hw_fin hw_min using hw
  let ε : ℕ → ℝ := fun n ↦ if n < N then 1 else ε₀ n
  let u : ℕ → X := fun n ↦ if n < N then w n else u₀ n
  refine ⟨ε, u, fun n ↦ ?_, ?_, ?_, fun n ↦ ?_⟩
  · by_cases hn : n < N
    · simp [ε, hn]
    · simp [ε, hn, hε₀_nonneg n]
  · refine hε₀_lim.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    simp [ε, not_lt.2 hn]
  · refine hu₀_lim.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    simp [u, not_lt.2 hn]
  · by_cases hn : n < N
    · simpa [ε, u, hn] using ⟨hw_fin n, hw_min n⟩
    · simp only [ε, u, hn, ↓reduceIte]
      exact hN n (not_lt.1 hn)

end TendstoGamma

/-- A lower semicontinuous functional `f : X → EReal` with compact real sublevel sets and at
least one finite-below point attains its global minimum. -/
theorem _root_.LowerSemicontinuous.exists_isMinOn_of_isCompact_sublevel
    (hf : LowerSemicontinuous f)
    (hcomp : ∀ t : ℝ, IsCompact {x : X | f x ≤ (t : EReal)})
    (hne : ∃ x, f x < ⊤) :
    ∃ x₀, IsMinOn f univ x₀ := by
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨t, hxt, -⟩ := EReal.lt_iff_exists_real_btwn.1 hx₁
  let K : Set X := {x : X | f x ≤ (t : EReal)}
  have hK_ne : K.Nonempty := ⟨x₁, hxt.le⟩
  obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
    (hf.lowerSemicontinuousOn K).exists_isMinOn hK_ne (hcomp t)
  refine ⟨x₀, fun y _ ↦ ?_⟩
  by_cases hyK : y ∈ K
  · exact hx₀_min hyK
  · have hty : (t : EReal) < f y := lt_of_not_ge hyK
    exact hx₀K.trans hty.le

end InfimaAndApproximateMinimizers

end TauCeti

namespace TopologicalSpace

section PainleveKuratowskiRecovery

variable {X : Type*} [PseudoMetricSpace X]

/-- In a pseudometric space, if `K n` is eventually nonempty and `Metric.infDist x (K n) → 0`,
then there exists `u n → x` with `u n ∈ K n` eventually. -/
theorem exists_mem_tendsto_of_tendsto_infDist {K : ℕ → Set X} {x : X}
    (hK : ∀ᶠ n in atTop, (K n).Nonempty)
    (hdist : Tendsto (fun n ↦ Metric.infDist x (K n)) atTop (𝓝 0)) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, u n ∈ K n := by
  have hx : x ∈ seqSetLiminf K := by
    rw [seqSetLiminf_eq_setOf_tendsto_infDist_zero hK]
    exact hdist
  exact mem_seqSetLiminf_iff_exists_tendsto.1 hx

/-- In a pseudometric space, if every `K n` is nonempty and `Metric.infDist x (K n) → 0`,
then there exists `u n → x` with `u n ∈ K n` for all `n : ℕ`. -/
theorem exists_mem_tendsto_of_forall_nonempty_tendsto_infDist {K : ℕ → Set X} {x : X}
    (hK : ∀ n, (K n).Nonempty)
    (hdist : Tendsto (fun n ↦ Metric.infDist x (K n)) atTop (𝓝 0)) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ n, u n ∈ K n := by
  classical
  obtain ⟨u₀, hu₀, hev⟩ := exists_mem_tendsto_of_tendsto_infDist (Eventually.of_forall hK) hdist
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  choose w hw using hK
  let u : ℕ → X := fun n ↦ if n < N then w n else u₀ n
  refine ⟨u, hu₀.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩), fun n ↦ ?_⟩
  · simp [u, not_lt.2 hn]
  · by_cases hn : n < N
    · simp [u, hn, hw n]
    · simp only [u, hn, ↓reduceIte]
      exact hN n (not_lt.1 hn)

end PainleveKuratowskiRecovery

end TopologicalSpace

namespace TauCeti

section Witnesses

/-- Positive tight Γ-convergent witness on `ℝ`: `F n x = min ((x - 1 / (n + 1)) ^ 2) 1`
Γ-converges to `f x = min (x ^ 2) 1`, is tight (while not equicoercive), and has
`⨅ x, F n x → ⨅ x, f x = 0`. -/
theorem exists_tight_tendstoGamma_real_witness :
    ∃ (F : ℕ → ℝ → EReal) (f : ℝ → EReal),
      TendstoGamma F f ∧ Tight F ∧ ¬ Equicoercive F ∧
      Tendsto (fun n ↦ ⨅ x, F n x) atTop (𝓝 (⨅ x, f x)) ∧ ⨅ x, f x = 0 := by
  let F : ℕ → ℝ → EReal := fun n x ↦ ((min ((x - 1 / ((n : ℝ) + 1)) ^ 2) 1 : ℝ) : EReal)
  let f : ℝ → EReal := fun x ↦ ((min (x ^ 2) 1 : ℝ) : EReal)
  have hGamma : TendstoGamma F f := by
    have h0 : TendstoGamma (fun _ (_ : ℝ) ↦ (0 : EReal)) (fun _ ↦ 0) :=
      lowerSemicontinuous_const.tendstoGamma_const
    have hg : ∀ ⦃x : ℝ⦄ ⦃u : ℕ → ℝ⦄, Tendsto u atTop (𝓝 x) →
        Tendsto (fun n ↦ min ((u n - 1 / ((n : ℝ) + 1)) ^ 2) 1) atTop (𝓝 (min (x ^ 2) 1)) := by
      intro x u hu
      have hsub : Tendsto (fun n ↦ u n - 1 / ((n : ℝ) + 1)) atTop (𝓝 (x - 0)) :=
        hu.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [sub_zero] using (hsub.pow 2).min tendsto_const_nhds
    simpa only [F, f, zero_add, one_div] using h0.add_tendsto (by simpa only [one_div] using hg)
  have htight : Tight F := by
    refine Tight.of_eventually_exists_isMinOn_mem (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨1 / ((n : ℝ) + 1), ⟨by positivity, ?_⟩, fun y _ ↦ ?_⟩
    · rw [div_le_one hn_pos]; linarith
    · simp only [F, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        EReal.coe_le_coe_iff]
      exact min_le_min (sq_nonneg (y - 1 / ((n : ℝ) + 1))) le_rfl
  have hnot_eq : ¬ Equicoercive F := by
    intro heq
    obtain ⟨K, hK, hFK⟩ := equicoercive_def.1 heq 1
    have hKuniv : K = univ := eq_univ_iff_forall.2 fun x ↦ hFK 0 x <| by
      exact EReal.coe_le_coe_iff.2 (min_le_right _ _)
    exact not_compactSpace_iff.2 inferInstance (isCompact_univ_iff.1 (hKuniv ▸ hK))
  have hinf_f : ⨅ x, f x = 0 := by
    refine le_antisymm ?_ (le_iInf fun x ↦ ?_)
    · simpa [f] using iInf_le f 0
    · simp only [f, EReal.coe_nonneg, le_min_iff, zero_le_one, and_true]
      exact sq_nonneg x
  exact ⟨F, f, hGamma, htight, hnot_eq, hGamma.tendsto_iInf_of_tight htight, hinf_f⟩

/-- Negative non-tight witness on `ℝ`: `F n x = if x = n then 0 else 1` Γ-converges to the
constant `1`, yet `¬ Tight F` and `⨅ x, F n x = 0` fails to converge to `⨅ x, f x = 1`. -/
theorem exists_tendstoGamma_not_tight_real_witness :
    ∃ (F : ℕ → ℝ → EReal) (f : ℝ → EReal),
      TendstoGamma F f ∧ ¬ Tight F ∧
      ¬ Tendsto (fun n ↦ ⨅ x, F n x) atTop (𝓝 (⨅ x, f x)) := by
  classical
  let F : ℕ → ℝ → EReal := fun n x ↦ if x = (n : ℝ) then 0 else 1
  let f : ℝ → EReal := fun _ ↦ 1
  have hGamma : TendstoGamma F f := by
    refine ⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
    · obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds x one_pos))
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (|x| + 1)
      have hev : ∀ᶠ n in atTop, F n (u n) = 1 := by
        refine eventually_atTop.2 ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        have hu_bd : |u n| < |x| + 1 := by
          have hd : dist (u n) x < 1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
          rw [Real.dist_eq] at hd
          linarith [abs_sub_abs_le_abs_sub (u n) x]
        have hn_gt : |x| + 1 < (n : ℝ) :=
          hN₂.trans_le (Nat.cast_le.2 ((le_max_right N₁ N₂).trans hn))
        have hne : u n ≠ (n : ℝ) := by
          intro heq
          have h1 : |u n| = (n : ℝ) := by rw [heq, abs_of_nonneg (Nat.cast_nonneg n)]
          linarith
        simp [F, hne]
      rw [liminf_congr hev, liminf_const]
    · exact (limsup_le_limsup (Eventually.of_forall fun n ↦ by
        by_cases hxn : x = (n : ℝ) <;> simp [F, hxn])).trans_eq (limsup_const 1)
  have hinf_F : ∀ n, ⨅ x, F n x = 0 := fun n ↦ by
    refine le_antisymm ?_ (le_iInf fun x ↦ ?_)
    · simpa [F] using iInf_le (F n) (n : ℝ)
    · by_cases hxn : x = (n : ℝ) <;> simp [F, hxn]
  have hinf_f : ⨅ x, f x = 1 := by
    simp [f]
  have hnot_lim : ¬ Tendsto (fun n ↦ ⨅ x, F n x) atTop (𝓝 (⨅ x, f x)) := by
    intro hlim
    simp only [hinf_F, hinf_f] at hlim
    have h01 : (0 : EReal) = 1 := tendsto_nhds_unique (tendsto_const_nhds (x := (0 : EReal))) hlim
    exact zero_ne_one h01
  exact ⟨F, f, hGamma, fun ht ↦ hnot_lim (hGamma.tendsto_iInf_of_tight ht), hnot_lim⟩

/-- Sharpness witness for `TauCeti.Equicoercive.tight` on `ℝ`: `F n x = if x = n then n else ⊤`
is equicoercive, yet `¬ Tight F` because `⨅ x, F n x = n → ⊤`. -/
theorem exists_equicoercive_not_tight_real_witness :
    ∃ F : ℕ → ℝ → EReal, Equicoercive F ∧ ¬ Tight F := by
  classical
  let F : ℕ → ℝ → EReal := fun n x ↦ if x = (n : ℝ) then (n : EReal) else ⊤
  have hEq : Equicoercive F := by
    rw [equicoercive_def]
    intro t
    refine ⟨Set.Icc 0 (max t 0), isCompact_Icc, fun n x hx ↦ ?_⟩
    by_cases hxn : x = (n : ℝ)
    · simp only [F, hxn, ↓reduceIte] at hx
      have hnt : (n : ℝ) ≤ t := EReal.coe_le_coe_iff.1 (by simpa using hx)
      rw [hxn]
      exact ⟨Nat.cast_nonneg n, hnt.trans (le_max_left t 0)⟩
    · simp [F, hxn] at hx
  have hnot : ¬ Tight F := by
    intro ht
    obtain ⟨K, hK, hev⟩ := ht 1 one_pos
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨M, hM⟩ := exists_nat_gt R
    let n := max N M
    have hn_gt : R < (n : ℝ) := hM.trans_le (Nat.cast_le.2 (le_max_right N M))
    have hnK : (n : ℝ) ∉ K := fun hn ↦ by
      have hd := hKR hn
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hd
      linarith
    have hinfK : ⨅ x ∈ K, F n x = ⊤ := by
      refine eq_top_iff.2 (le_iInf₂ fun x hxK ↦ ?_)
      have hxn : x ≠ (n : ℝ) := fun heq ↦ hnK (heq ▸ hxK)
      simp [F, hxn]
    have hinf : ⨅ x, F n x ≤ (n : EReal) := by
      simpa [F] using iInf_le (F n) (n : ℝ)
    have hle := hN n (le_max_left N M)
    rw [hinfK, top_le_iff, EReal.coe_one] at hle
    have hlt : (⨅ x, F n x) + 1 < ⊤ :=
      (add_le_add hinf le_rfl).trans_lt
        (EReal.add_lt_top (EReal.natCast_ne_top n) (EReal.coe_one ▸ EReal.coe_ne_top 1))
    exact hlt.ne hle
  exact ⟨F, hEq, hnot⟩

end Witnesses

end TauCeti
