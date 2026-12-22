module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Algebra
public import TauCeti.Analysis.Normed.Group.LocallyBounded
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.Analysis.Normed.MulAction

/-!
# Semicontinuous Envelopes, Local Boundedness, and Dense Extensions

Complete-lattice neighborhood semicontinuous envelopes, constant-sequence `Γ`-relaxation,
neighborhood-wise local boundedness into normed carriers (`TauCeti.IsLocallyBoundedOn` bridge),
relative upper/lower semicontinuous envelopes on subsets, dense-subset semicontinuous extensions,
and a compact metric counterexample to open-dense domain invariance without continuity.

## Main declarations

* `upperSemicontinuous_iInf_nhds`, `iSup_iInf_nhds_le`, `le_iInf_iSup_nhds`,
  `isGreatest_iSup_iInf_nhds`, `isLeast_iInf_iSup_nhds`, `gammaLiminf_const`,
  `isGreatest_gammaLiminf_const`, `tendstoGamma_const_iff_eq_gammaLiminf_const`.
* `IsLocallyBoundedOn`, `isLocallyBoundedOn_empty`, `IsLocallyBoundedOn.mono`,
  `IsLocallyBoundedOn.neg`, `IsLocallyBoundedOn.add`, `IsLocallyBoundedOn.sub`,
  `IsLocallyBoundedOn.smul`, `IsLocallyBoundedOn.tauCeti_isLocallyBoundedOn`,
  `IsLocallyBoundedOn.exists_nonneg_norm_le_of_isCompact`.
* `uscNbhdSet`, `lscNbhdSet`, `uscEnvelope`, `lscEnvelope`, `uscEnvelope_neg`, `lscEnvelope_neg`,
  `upperSemicontinuousOn_uscEnvelope`, `lowerSemicontinuousOn_lscEnvelope`,
  `uscEnvelope_le_of_upperSemicontinuousOn`, `le_lscEnvelope_of_lowerSemicontinuousOn`,
  `uscEnvelope_eqOn_iff_upperSemicontinuousOn`, `lscEnvelope_eqOn_iff_lowerSemicontinuousOn`.
* `uscEnvelope_eq_sInf_nhds`, `lscEnvelope_eq_sSup_nhds`, `lscEnvelope_le_uscEnvelope_of_dense`,
  `upperSemicontinuous_uscEnvelope_of_dense`, `lowerSemicontinuous_lscEnvelope_of_dense`,
  `isLeast_uscEnvelope_majorant_of_dense`, `isLeast_uscEnvelope_extension_of_upperSemicontinuousOn`,
  `uscEnvelope_add_continuous_of_dense`, `uscEnvelope_eq_of_dense_subset_of_continuousOn`,
  `uscEnvelope_iccPuncturedSet_ne_uscEnvelope_univ`.

## References

* Rafael R. Costa, Ginaldo S. Sá, *Regularity estimates for fully nonlinear dead-core problems
  with a Hamiltonian Term*, arXiv:2505.10778 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

section NhdsInfAndConstantGamma
open Filter Set Topology

section CompleteLatticeEnvelope
variable {X β : Type*} [TopologicalSpace X] [CompleteLinearOrder β]

/-- A neighborhood infimum `x ↦ ⨅ s ∈ 𝓝 x, G s` into a complete linear order is USC. -/
theorem upperSemicontinuous_iInf_nhds (G : Set X → β) :
    UpperSemicontinuous fun x ↦ ⨅ s ∈ 𝓝 x, G s := TauCeti.lowerSemicontinuous_iSup_nhds (β := βᵒᵈ) G

/-- Pointwise upper bound `(⨆ s ∈ 𝓝 x, ⨅ y ∈ s, h y) ≤ h x` in a complete linear order. -/
theorem iSup_iInf_nhds_le (h : X → β) (x : X) : (⨆ s ∈ 𝓝 x, ⨅ y ∈ s, h y) ≤ h x :=
  iSup₂_le fun _ hs ↦ iInf₂_le x (mem_of_mem_nhds hs)

/-- Pointwise lower bound `h x ≤ ⨅ s ∈ 𝓝 x, ⨆ y ∈ s, h y` in a complete linear order. -/
theorem le_iInf_iSup_nhds (h : X → β) (x : X) : h x ≤ ⨅ s ∈ 𝓝 x, ⨆ y ∈ s, h y :=
  iSup_iInf_nhds_le (β := βᵒᵈ) h x

/-- If `v ≤ h` and `v` is lower semicontinuous at `x`, then `v x ≤ ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, h y`. -/
theorem le_iSup_iInf_nhds_of_lowerSemicontinuousAt {h v : X → β} {x : X}
    (hv : LowerSemicontinuousAt v x) (hvh : v ≤ h) : v x ≤ ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, h y := by
  by_contra! hlt; set a := ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, h y
  by_cases hmid : ∃ c, a < c ∧ c < v x
  · obtain ⟨c, hac, hcv⟩ := hmid
    have hs : {y | c ≤ h y} ∈ 𝓝 x := (hv c hcv).mono fun y hy ↦ (hy.trans_le (hvh y)).le
    exact hac.not_ge (le_iSup₂_of_le {y | c ≤ h y} hs (le_iInf₂ fun _ hy ↦ hy))
  · have hstep : ∀ z, a < z → v x ≤ z := fun z haz ↦ not_lt.mp fun hzv ↦ hmid ⟨z, haz, hzv⟩
    have hs : {y | v x ≤ h y} ∈ 𝓝 x := (hv a hlt).mono fun y hy ↦ (hstep (v y) hy).trans (hvh y)
    exact hlt.not_ge (le_iSup₂_of_le {y | v x ≤ h y} hs (le_iInf₂ fun _ hy ↦ hy))

/-- If `h ≤ v` and `v` is upper semicontinuous at `x`, then `(⨅ s ∈ 𝓝 x, ⨆ y ∈ s, h y) ≤ v x`. -/
theorem iInf_iSup_nhds_le_of_upperSemicontinuousAt {h v : X → β} {x : X}
    (hv : UpperSemicontinuousAt v x) (hhv : h ≤ v) : (⨅ s ∈ 𝓝 x, ⨆ y ∈ s, h y) ≤ v x :=
  le_iSup_iInf_nhds_of_lowerSemicontinuousAt (β := βᵒᵈ) hv hhv

/-- Every lower semicontinuous minorant `v ≤ h` lies below `x ↦ ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, h y`. -/
theorem le_iSup_iInf_nhds_of_lowerSemicontinuous {h v : X → β}
    (hv : LowerSemicontinuous v) (hvh : v ≤ h) : v ≤ fun x ↦ ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, h y :=
  fun x ↦ le_iSup_iInf_nhds_of_lowerSemicontinuousAt (hv x) hvh

/-- Every upper semicontinuous majorant `h ≤ v` lies above `x ↦ ⨅ s ∈ 𝓝 x, ⨆ y ∈ s, h y`. -/
theorem iInf_iSup_nhds_le_of_upperSemicontinuous {h v : X → β}
    (hv : UpperSemicontinuous v) (hhv : h ≤ v) : (fun x ↦ ⨅ s ∈ 𝓝 x, ⨆ y ∈ s, h y) ≤ v :=
  fun x ↦ iInf_iSup_nhds_le_of_upperSemicontinuousAt (hv x) hhv

/-- Greatest lower semicontinuous minorant property of `x ↦ ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, h y`. -/
theorem isGreatest_iSup_iInf_nhds (h : X → β) :
    IsGreatest {v : X → β | LowerSemicontinuous v ∧ v ≤ h} (fun x ↦ ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, h y) :=
  ⟨⟨TauCeti.lowerSemicontinuous_iSup_nhds _, iSup_iInf_nhds_le h⟩,
    fun _ hv ↦ le_iSup_iInf_nhds_of_lowerSemicontinuous hv.1 hv.2⟩

/-- Least upper semicontinuous majorant property of `x ↦ ⨅ s ∈ 𝓝 x, ⨆ y ∈ s, h y`. -/
theorem isLeast_iInf_iSup_nhds (h : X → β) :
    IsLeast {v : X → β | UpperSemicontinuous v ∧ h ≤ v} (fun x ↦ ⨅ s ∈ 𝓝 x, ⨆ y ∈ s, h y) :=
  ⟨⟨upperSemicontinuous_iInf_nhds _, le_iInf_iSup_nhds h⟩,
    fun _ hv ↦ iInf_iSup_nhds_le_of_upperSemicontinuous hv.1 hv.2⟩
end CompleteLatticeEnvelope

section ConstantGamma
variable {X : Type*} [TopologicalSpace X]

/-- The lower `Γ`-limit of `(fun _ ↦ f)` at `x` equals `⨆ s ∈ 𝓝 x, ⨅ y ∈ s, f y`. -/
theorem gammaLiminf_const (f : X → EReal) (x : X) :
    TauCeti.gammaLiminf (fun _ ↦ f) x = ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, f y := by
  simp only [TauCeti.gammaLiminf_def, liminf_const]

/-- The upper `Γ`-limit of `(fun _ ↦ f)` at `x` equals `⨆ s ∈ 𝓝 x, ⨅ y ∈ s, f y`. -/
theorem gammaLimsup_const (f : X → EReal) (x : X) :
    TauCeti.gammaLimsup (fun _ ↦ f) x = ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, f y := by
  simp only [TauCeti.gammaLimsup_def, limsup_const]

/-- For a constant sequence `(fun _ ↦ f)`, the lower and upper `Γ`-limits coincide. -/
theorem gammaLiminf_const_eq_gammaLimsup_const (f : X → EReal) :
    TauCeti.gammaLiminf (fun _ ↦ f) = TauCeti.gammaLimsup (fun _ ↦ f) := by
  ext x; rw [gammaLiminf_const, gammaLimsup_const]

/-- The constant-sequence lower `Γ`-limit `TauCeti.gammaLiminf (fun _ ↦ f)` lies below `f`. -/
theorem gammaLiminf_const_le (f : X → EReal) (x : X) : TauCeti.gammaLiminf (fun _ ↦ f) x ≤ f x :=
  gammaLiminf_const f x ▸ iSup_iInf_nhds_le f x

/-- Every lower semicontinuous minorant `g ≤ f` lies below `TauCeti.gammaLiminf (fun _ ↦ f)`. -/
theorem le_gammaLiminf_const_of_lowerSemicontinuous {f g : X → EReal}
    (hg : LowerSemicontinuous g) (hgf : g ≤ f) : g ≤ TauCeti.gammaLiminf (fun _ ↦ f) :=
  fun x ↦ gammaLiminf_const f x ▸ le_iSup_iInf_nhds_of_lowerSemicontinuous hg hgf x

/-- `TauCeti.gammaLiminf (fun _ ↦ f)` is the greatest lower semicontinuous minorant of `f`. -/
theorem isGreatest_gammaLiminf_const (f : X → EReal) :
    IsGreatest {g : X → EReal | LowerSemicontinuous g ∧ g ≤ f} (TauCeti.gammaLiminf (fun _ ↦ f)) :=
  ⟨⟨TauCeti.lowerSemicontinuous_gammaLiminf _, gammaLiminf_const_le f⟩,
    fun _ hg ↦ le_gammaLiminf_const_of_lowerSemicontinuous hg.1 hg.2⟩

/-- `TauCeti.gammaLiminf (fun _ ↦ f)` agrees with `f` at every point of lower semicontinuity. -/
theorem gammaLiminf_const_eq_of_lowerSemicontinuousAt {f : X → EReal} {x : X}
    (hf : LowerSemicontinuousAt f x) : TauCeti.gammaLiminf (fun _ ↦ f) x = f x :=
  le_antisymm (gammaLiminf_const_le f x)
    (gammaLiminf_const f x ▸ le_iSup_iInf_nhds_of_lowerSemicontinuousAt hf le_rfl)

/-- On first-countable `X`, `(fun _ ↦ f)` `Γ`-converges to `g` iff `g` equals its `Γ`-relaxation. -/
theorem tendstoGamma_const_iff_eq_gammaLiminf_const [FirstCountableTopology X] {f g : X → EReal} :
    TauCeti.TendstoGamma (fun _ ↦ f) g ↔ g = TauCeti.gammaLiminf (fun _ ↦ f) := by
  rw [TauCeti.tendstoGamma_iff_gammaLiminf_eq_and_gammaLimsup_eq,
    ← gammaLiminf_const_eq_gammaLimsup_const, and_self, eq_comm]
end ConstantGamma
end NhdsInfAndConstantGamma

section LocalBoundedness
open Filter Set Topology

/-- Neighborhood-wise local boundedness of `u : E → F` on `s ⊆ E`. -/
def IsLocallyBoundedOn {E F : Type*} [TopologicalSpace E] [Norm F] (u : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U ∩ s, ‖u y‖ ≤ M

/-- Definitional equality for `IsLocallyBoundedOn`. -/
theorem isLocallyBoundedOn_def {E F : Type*} [TopologicalSpace E] [Norm F] (u : E → F) (s : Set E) :
    IsLocallyBoundedOn u s = (∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U ∩ s, ‖u y‖ ≤ M) := rfl

/-- Equivalence characterization of `IsLocallyBoundedOn`. -/
@[grind =]
theorem isLocallyBoundedOn_iff {E F : Type*} [TopologicalSpace E] [Norm F] {u : E → F} {s : Set E} :
    IsLocallyBoundedOn u s ↔ ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U ∩ s, ‖u y‖ ≤ M := Iff.rfl

/-- Real-valued specialization of `IsLocallyBoundedOn` in terms of `|u y| ≤ M`. -/
theorem isLocallyBoundedOn_real_iff {E : Type*} [TopologicalSpace E] {u : E → ℝ} {s : Set E} :
    IsLocallyBoundedOn u s ↔ ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U ∩ s, |u y| ≤ M := by
  simp only [isLocallyBoundedOn_iff, Real.norm_eq_abs]

/-- Every map into a normed carrier is locally bounded on `∅`. -/
theorem isLocallyBoundedOn_empty {E F : Type*} [TopologicalSpace E] [Norm F] (u : E → F) :
    IsLocallyBoundedOn u ∅ := fun _ hx ↦ hx.elim

/-- Monotonicity of `IsLocallyBoundedOn` under subset inclusion `s₁ ⊆ s₂`. -/
theorem IsLocallyBoundedOn.mono {E F : Type*} [TopologicalSpace E] [Norm F]
    {u : E → F} {s₁ s₂ : Set E} (h : IsLocallyBoundedOn u s₂) (hsub : s₁ ⊆ s₂) :
    IsLocallyBoundedOn u s₁ := fun x hx ↦ by
  obtain ⟨U, hU, M, hM⟩ := h x (hsub hx); exact ⟨U, hU, M, fun y hy ↦ hM y ⟨hy.1, hsub hy.2⟩⟩

/-- Local boundedness on `s` into a seminormed additive group is preserved under negation. -/
theorem IsLocallyBoundedOn.neg {E F : Type*} [TopologicalSpace E] [SeminormedAddGroup F]
    {u : E → F} {s : Set E} (h : IsLocallyBoundedOn u s) : IsLocallyBoundedOn (-u) s :=
  fun x hx ↦ by
    obtain ⟨U, hU, M, hM⟩ := h x hx
    exact ⟨U, hU, M, fun y hy ↦ by simpa only [Pi.neg_apply, norm_neg] using hM y hy⟩

/-- Local boundedness on `s` into a seminormed additive group is preserved under addition. -/
theorem IsLocallyBoundedOn.add {E F : Type*} [TopologicalSpace E] [SeminormedAddGroup F]
    {u v : E → F} {s : Set E} (hu : IsLocallyBoundedOn u s) (hv : IsLocallyBoundedOn v s) :
    IsLocallyBoundedOn (u + v) s := fun x hx ↦ by
  obtain ⟨U₁, hU₁, M₁, hM₁⟩ := hu x hx; obtain ⟨U₂, hU₂, M₂, hM₂⟩ := hv x hx
  exact ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, M₁ + M₂, fun y hy ↦
    (norm_add_le (u y) (v y)).trans (add_le_add (hM₁ y ⟨hy.1.1, hy.2⟩) (hM₂ y ⟨hy.1.2, hy.2⟩))⟩

/-- Local boundedness on `s` into a seminormed additive group is preserved under subtraction. -/
theorem IsLocallyBoundedOn.sub {E F : Type*} [TopologicalSpace E] [SeminormedAddGroup F]
    {u v : E → F} {s : Set E} (hu : IsLocallyBoundedOn u s) (hv : IsLocallyBoundedOn v s) :
    IsLocallyBoundedOn (u - v) s := sub_eq_add_neg u v ▸ hu.add hv.neg

/-- Every constant map into a normed carrier is locally bounded on any subset `s`. -/
theorem isLocallyBoundedOn_const {E F : Type*} [TopologicalSpace E] [Norm F] (c : F) (s : Set E) :
    IsLocallyBoundedOn (fun _ : E ↦ c) s := fun _ _ ↦ ⟨univ, univ_mem, ‖c‖, fun _ _ ↦ le_rfl⟩

/-- Pointwise scalar multiplication preserves local boundedness on `s` under a bounded action. -/
theorem IsLocallyBoundedOn.smul {E 𝕜 F : Type*} [TopologicalSpace E]
    [SeminormedAddGroup 𝕜] [SeminormedAddGroup F] [SMulZeroClass 𝕜 F] [IsBoundedSMul 𝕜 F]
    {u : E → 𝕜} {v : E → F} {s : Set E}
    (hu : IsLocallyBoundedOn u s) (hv : IsLocallyBoundedOn v s) :
    IsLocallyBoundedOn (fun x ↦ u x • v x) s := fun x hx ↦ by
  obtain ⟨U₁, hU₁, M₁, hM₁⟩ := hu x hx; obtain ⟨U₂, hU₂, M₂, hM₂⟩ := hv x hx
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, max M₁ 0 * max M₂ 0, fun y hy ↦
    (norm_smul_le (u y) (v y)).trans ?_⟩
  exact mul_le_mul ((hM₁ y ⟨hy.1.1, hy.2⟩).trans (le_max_left M₁ 0))
    ((hM₂ y ⟨hy.1.2, hy.2⟩).trans (le_max_left M₂ 0)) (norm_nonneg (v y)) (le_max_right M₁ 0)

/-- Left scalar multiplication by a constant preserves local boundedness on `s`. -/
theorem IsLocallyBoundedOn.const_smul {E 𝕜 F : Type*} [TopologicalSpace E]
    [SeminormedAddGroup 𝕜] [SeminormedAddGroup F] [SMulZeroClass 𝕜 F] [IsBoundedSMul 𝕜 F]
    {u : E → F} {s : Set E} (hu : IsLocallyBoundedOn u s) (c : 𝕜) :
    IsLocallyBoundedOn (fun x ↦ c • u x) s := (isLocallyBoundedOn_const c s).smul hu

/-- Neighborhood-wise `IsLocallyBoundedOn` implies `TauCeti.IsLocallyBoundedOn`. -/
theorem IsLocallyBoundedOn.tauCeti_isLocallyBoundedOn {E F : Type*} [TopologicalSpace E] [Norm F]
    {u : E → F} {s : Set E} (hu : IsLocallyBoundedOn u s) :
    TauCeti.IsLocallyBoundedOn (fun _ : Unit ↦ u) s := by
  rw [TauCeti.isLocallyBoundedOn_def]; intro K hKs hK
  choose! U hU hUM using hu; choose! M hM using hUM
  obtain ⟨t, hts, ht⟩ := hK.elim_nhds_subcover U fun x hxK ↦ hU x (hKs hxK)
  by_cases ht_ne : t.Nonempty
  · refine ⟨t.sup' ht_ne M, fun _ z hzK ↦ ?_⟩
    obtain ⟨x, hxt, hzU⟩ := mem_iUnion₂.mp (ht hzK)
    exact (hM x (hKs (hts x hxt)) z ⟨hzU, hKs hzK⟩).trans (Finset.le_sup' M hxt)
  · exact ⟨0, fun _ _ hzK ↦ by
      obtain ⟨x, hxt, -⟩ := mem_iUnion₂.mp (ht hzK); exact (ht_ne ⟨x, hxt⟩).elim⟩

/-- Uniform nonnegative norm bound on any compact subset `K ⊆ s` under `IsLocallyBoundedOn u s`. -/
theorem IsLocallyBoundedOn.exists_nonneg_norm_le_of_isCompact {E F : Type*} [TopologicalSpace E]
    [Norm F] {u : E → F} {s K : Set E} (hu : IsLocallyBoundedOn u s) (hKs : K ⊆ s)
    (hK : IsCompact K) : ∃ M ≥ 0, ∀ y ∈ K, ‖u y‖ ≤ M := by
  obtain ⟨C, hC⟩ := TauCeti.isLocallyBoundedOn_def.mp hu.tauCeti_isLocallyBoundedOn K hKs hK
  exact ⟨max C 0, le_max_right C 0, fun y hy ↦ (hC () y hy).trans (le_max_left C 0)⟩

/-- Lower boundedness of `u '' K` on any compact subset `K ⊆ s` for locally bounded `u : E → ℝ`. -/
theorem IsLocallyBoundedOn.bddBelow_image_of_isCompact {E : Type*} [TopologicalSpace E]
    {u : E → ℝ} {s K : Set E} (hu : IsLocallyBoundedOn u s) (hKs : K ⊆ s) (hK : IsCompact K) :
    BddBelow (u '' K) := by
  obtain ⟨M, _, hM⟩ := hu.exists_nonneg_norm_le_of_isCompact hKs hK
  exact ⟨-M, by rintro r ⟨y, hy, rfl⟩; exact neg_le_of_abs_le (Real.norm_eq_abs (u y) ▸ hM y hy)⟩

/-- Upper boundedness of `u '' K` on any compact subset `K ⊆ s` for locally bounded `u : E → ℝ`. -/
theorem IsLocallyBoundedOn.bddAbove_image_of_isCompact {E : Type*} [TopologicalSpace E]
    {u : E → ℝ} {s K : Set E} (hu : IsLocallyBoundedOn u s) (hKs : K ⊆ s) (hK : IsCompact K) :
    BddAbove (u '' K) := by
  obtain ⟨M, _, hM⟩ := hu.exists_nonneg_norm_le_of_isCompact hKs hK
  exact ⟨M, by rintro r ⟨y, hy, rfl⟩; exact le_of_abs_le (Real.norm_eq_abs (u y) ▸ hM y hy)⟩

/-- The reciprocal map `x ↦ x⁻¹` is not locally bounded on `[0, ∞)`. -/
theorem not_isLocallyBoundedOn_inv_Ici :
    ¬ IsLocallyBoundedOn (fun x : ℝ ↦ x⁻¹) (Ici (0 : ℝ)) := fun hbdd ↦ by
  obtain ⟨U, hU, M, hM⟩ := isLocallyBoundedOn_real_iff.mp hbdd 0 (le_refl (0 : ℝ))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min (r / 2) ((max M 0 + 1)⁻¹)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (inv_pos.mpr (by positivity))
  have hδ_mem : δ ∈ U ∩ Ici (0 : ℝ) := ⟨hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)), hδ_pos.le⟩
  have hle_M : δ⁻¹ ≤ M := by simpa only [abs_of_pos (inv_pos.mpr hδ_pos)] using hM δ hδ_mem
  have hge_M : max M 0 + 1 ≤ δ⁻¹ := (le_inv_comm₀ (by positivity) hδ_pos).mpr (min_le_right _ _)
  linarith [le_max_left M 0]

/-- Existential non-vacuity witness for `IsLocallyBoundedOn` on `[0, ∞)`. -/
theorem exists_isLocallyBoundedOn_Ici : ∃ u : ℝ → ℝ, IsLocallyBoundedOn u (Ici (0 : ℝ)) :=
  ⟨fun _ ↦ 1, isLocallyBoundedOn_const 1 (Ici (0 : ℝ))⟩

/-- Existential non-tautology witness for `IsLocallyBoundedOn` on `[0, ∞)`. -/
theorem exists_not_isLocallyBoundedOn_Ici : ∃ u : ℝ → ℝ, ¬ IsLocallyBoundedOn u (Ici (0 : ℝ)) :=
  ⟨fun x ↦ x⁻¹, not_isLocallyBoundedOn_inv_Ici⟩
end LocalBoundedness

section SemicontinuousEnvelope
open Filter Set Topology
open scoped Pointwise

private lemma neg_image_comp {α : Type*} (u : α → ℝ) (t : Set α) : (-u) '' t = -(u '' t) := by
  ext r; simp only [mem_image, Set.mem_neg, Pi.neg_apply, neg_eq_iff_eq_neg]

private lemma bddBelow_image_neg {α : Type*} {s : Set α} {g : α → ℝ} (h : BddAbove (g '' s)) :
    BddBelow ((-g) '' s) := by
  obtain ⟨M, hM⟩ := h; exact ⟨-M, by rintro r ⟨y, hy, rfl⟩; exact neg_le_neg (hM ⟨y, hy, rfl⟩)⟩

private lemma bddAbove_image_neg {α : Type*} {s : Set α} {g : α → ℝ} (h : BddBelow (g '' s)) :
    BddAbove ((-g) '' s) := by
  obtain ⟨m, hm⟩ := h; exact ⟨-m, by rintro r ⟨y, hy, rfl⟩; exact neg_le_neg (hm ⟨y, hy, rfl⟩)⟩

private lemma sInf_image_sSup_neg {α : Type*} (s : Set α) (u : α → ℝ) (ℱ : Set (Set α)) :
    sInf ((fun U : Set α ↦ sSup ((-u) '' (U ∩ s))) '' ℱ) =
      -sSup ((fun U : Set α ↦ sInf (u '' (U ∩ s))) '' ℱ) := by
  rw [← Real.sInf_neg]; congr 1; ext r
  simp only [Set.mem_neg, mem_image, neg_image_comp, Real.sSup_neg, neg_eq_iff_eq_neg]

variable {E : Type*} [TopologicalSpace E]

/-- Open neighborhoods `U` of `x` on which `u` is bounded above on `U ∩ s`. -/
def uscNbhdSet (s : Set E) (u : E → ℝ) (x : E) : Set (Set E) :=
  {U : Set E | IsOpen U ∧ x ∈ U ∧ BddAbove (u '' (U ∩ s))}

/-- Explicit set-builder unfolding of `uscNbhdSet`. -/
theorem uscNbhdSet_def (s : Set E) (u : E → ℝ) (x : E) :
    uscNbhdSet s u x = {U : Set E | IsOpen U ∧ x ∈ U ∧ BddAbove (u '' (U ∩ s))} := rfl

/-- Membership characterization for `uscNbhdSet`. -/
@[grind =]
theorem mem_uscNbhdSet_iff {s : Set E} {u : E → ℝ} {x : E} {U : Set E} :
    U ∈ uscNbhdSet s u x ↔ IsOpen U ∧ x ∈ U ∧ BddAbove (u '' (U ∩ s)) := Iff.rfl

/-- Open neighborhoods `U` of `x` on which `u` is bounded below on `U ∩ s`. -/
def lscNbhdSet (s : Set E) (u : E → ℝ) (x : E) : Set (Set E) :=
  {U : Set E | IsOpen U ∧ x ∈ U ∧ BddBelow (u '' (U ∩ s))}

/-- Explicit set-builder unfolding of `lscNbhdSet`. -/
theorem lscNbhdSet_def (s : Set E) (u : E → ℝ) (x : E) :
    lscNbhdSet s u x = {U : Set E | IsOpen U ∧ x ∈ U ∧ BddBelow (u '' (U ∩ s))} := rfl

/-- Membership characterization for `lscNbhdSet`. -/
@[grind =]
theorem mem_lscNbhdSet_iff {s : Set E} {u : E → ℝ} {x : E} {U : Set E} :
    U ∈ lscNbhdSet s u x ↔ IsOpen U ∧ x ∈ U ∧ BddBelow (u '' (U ∩ s)) := Iff.rfl

/-- Upper semicontinuous envelope of `u : E → ℝ` relative to `s ⊆ E` at `x`. -/
noncomputable def uscEnvelope (s : Set E) (u : E → ℝ) (x : E) : ℝ :=
  sInf ((fun U ↦ sSup (u '' (U ∩ s))) '' uscNbhdSet s u x)

/-- Function-level unfolding of `uscEnvelope`. -/
theorem uscEnvelope_def (s : Set E) (u : E → ℝ) :
    uscEnvelope s u = fun x ↦ sInf ((fun U ↦ sSup (u '' (U ∩ s))) '' uscNbhdSet s u x) := rfl

/-- Pointwise unfolding of `uscEnvelope`. -/
@[grind =]
theorem uscEnvelope_apply (s : Set E) (u : E → ℝ) (x : E) :
    uscEnvelope s u x = sInf ((fun U ↦ sSup (u '' (U ∩ s))) '' uscNbhdSet s u x) := rfl

/-- Lower semicontinuous envelope of `u : E → ℝ` relative to `s ⊆ E` at `x`. -/
noncomputable def lscEnvelope (s : Set E) (u : E → ℝ) (x : E) : ℝ :=
  sSup ((fun U ↦ sInf (u '' (U ∩ s))) '' lscNbhdSet s u x)

/-- Function-level unfolding of `lscEnvelope`. -/
theorem lscEnvelope_def (s : Set E) (u : E → ℝ) :
    lscEnvelope s u = fun x ↦ sSup ((fun U ↦ sInf (u '' (U ∩ s))) '' lscNbhdSet s u x) := rfl

/-- Pointwise unfolding of `lscEnvelope`. -/
@[grind =]
theorem lscEnvelope_apply (s : Set E) (u : E → ℝ) (x : E) :
    lscEnvelope s u x = sSup ((fun U ↦ sInf (u '' (U ∩ s))) '' lscNbhdSet s u x) := rfl

/-- Membership negation duality between `uscNbhdSet s (-u) x` and `lscNbhdSet s u x`. -/
@[grind =]
theorem mem_uscNbhdSet_neg_iff {s : Set E} {u : E → ℝ} {x : E} {U : Set E} :
    U ∈ uscNbhdSet s (-u) x ↔ U ∈ lscNbhdSet s u x :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by simpa only [neg_neg] using bddBelow_image_neg h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, bddAbove_image_neg h3⟩⟩

/-- Membership negation duality between `lscNbhdSet s (-u) x` and `uscNbhdSet s u x`. -/
@[grind =]
theorem mem_lscNbhdSet_neg_iff {s : Set E} {u : E → ℝ} {x : E} {U : Set E} :
    U ∈ lscNbhdSet s (-u) x ↔ U ∈ uscNbhdSet s u x := by rw [← mem_uscNbhdSet_neg_iff, neg_neg]

/-- The upper neighborhood collection of `-u` coincides with `lscNbhdSet` of `u`. -/
@[simp, grind =]
theorem uscNbhdSet_neg (s : Set E) (u : E → ℝ) (x : E) : uscNbhdSet s (-u) x = lscNbhdSet s u x :=
  Set.ext fun _ ↦ mem_uscNbhdSet_neg_iff

/-- The lower neighborhood collection of `-u` coincides with `uscNbhdSet` of `u`. -/
@[simp, grind =]
theorem lscNbhdSet_neg (s : Set E) (u : E → ℝ) (x : E) : lscNbhdSet s (-u) x = uscNbhdSet s u x :=
  Set.ext fun _ ↦ mem_lscNbhdSet_neg_iff

/-- Pointwise negation duality `uscEnvelope s (-u) x = -lscEnvelope s u x`. -/
@[simp, grind =]
theorem uscEnvelope_neg (s : Set E) (u : E → ℝ) (x : E) :
    uscEnvelope s (-u) x = -lscEnvelope s u x := by
  rw [uscEnvelope_apply, lscEnvelope_apply, uscNbhdSet_neg, sInf_image_sSup_neg]

/-- Pointwise negation duality `lscEnvelope s (-u) x = -uscEnvelope s u x`. -/
@[simp, grind =]
theorem lscEnvelope_neg (s : Set E) (u : E → ℝ) (x : E) :
    lscEnvelope s (-u) x = -uscEnvelope s u x := by
  have h := uscEnvelope_neg s (-u) x; rw [neg_neg] at h; linarith

/-- Nonemptiness of `uscNbhdSet s u x` at `x ∈ s` when `u` is locally bounded on `s`. -/
theorem IsLocallyBoundedOn.uscNbhdSet_nonempty {u : E → ℝ} {s : Set E}
    (hu : IsLocallyBoundedOn u s) {x : E} (hx : x ∈ s) : (uscNbhdSet s u x).Nonempty := by
  obtain ⟨W, hW, M, hM⟩ := isLocallyBoundedOn_real_iff.mp hu x hx
  obtain ⟨U, hUW, hU_open, hxU⟩ := mem_nhds_iff.mp hW
  exact ⟨U, hU_open, hxU, M, by
    rintro r ⟨y, hy, rfl⟩; exact (le_abs_self (u y)).trans (hM y ⟨hUW hy.1, hy.2⟩)⟩

/-- Nonemptiness of `lscNbhdSet s u x` at `x ∈ s` when `u` is locally bounded on `s`. -/
theorem IsLocallyBoundedOn.lscNbhdSet_nonempty {u : E → ℝ} {s : Set E}
    (hu : IsLocallyBoundedOn u s) {x : E} (hx : x ∈ s) : (lscNbhdSet s u x).Nonempty := by
  simpa only [uscNbhdSet_neg] using hu.neg.uscNbhdSet_nonempty hx

/-- Upper bound `uscEnvelope s u x ≤ sSup (u '' (U ∩ s))` for `x ∈ s` and `U ∈ uscNbhdSet s u x`. -/
theorem uscEnvelope_le_sSup {u : E → ℝ} {s : Set E} {x : E} (hx : x ∈ s)
    {U : Set E} (hU : U ∈ uscNbhdSet s u x) : uscEnvelope s u x ≤ sSup (u '' (U ∩ s)) :=
  csInf_le ⟨u x, by rintro r ⟨V, ⟨_, hxV, hbdd⟩, rfl⟩; exact le_csSup hbdd ⟨x, ⟨hxV, hx⟩, rfl⟩⟩
    ⟨U, hU, rfl⟩

/-- Lower bound `sInf (u '' (U ∩ s)) ≤ lscEnvelope s u x` for `x ∈ s` and `U ∈ lscNbhdSet s u x`. -/
theorem sInf_le_lscEnvelope {u : E → ℝ} {s : Set E} {x : E} (hx : x ∈ s)
    {U : Set E} (hU : U ∈ lscNbhdSet s u x) : sInf (u '' (U ∩ s)) ≤ lscEnvelope s u x :=
  le_csSup ⟨u x, by rintro r ⟨V, ⟨_, hxV, hbdd⟩, rfl⟩; exact csInf_le hbdd ⟨x, ⟨hxV, hx⟩, rfl⟩⟩
    ⟨U, hU, rfl⟩

/-- A function locally bounded on `s` lies below its upper semicontinuous envelope on `s`. -/
theorem le_uscEnvelope {u : E → ℝ} {s : Set E} (hu : IsLocallyBoundedOn u s) {x : E} (hx : x ∈ s) :
    u x ≤ uscEnvelope s u x :=
  le_csInf ((hu.uscNbhdSet_nonempty hx).image _) <| by
    rintro r ⟨U, ⟨_, hxU, hbdd⟩, rfl⟩; exact le_csSup hbdd ⟨x, ⟨hxU, hx⟩, rfl⟩

/-- A function locally bounded on `s` lies above its lower semicontinuous envelope on `s`. -/
theorem lscEnvelope_le {u : E → ℝ} {s : Set E} (hu : IsLocallyBoundedOn u s) {x : E} (hx : x ∈ s) :
    lscEnvelope s u x ≤ u x := by
  simpa only [uscEnvelope_neg, Pi.neg_apply, neg_le_neg_iff] using le_uscEnvelope hu.neg hx

/-- When `u` is locally bounded on `s`, `uscEnvelope s u` is upper semicontinuous on `s`. -/
theorem upperSemicontinuousOn_uscEnvelope {u : E → ℝ} {s : Set E} (hu : IsLocallyBoundedOn u s) :
    UpperSemicontinuousOn (uscEnvelope s u) s := fun x hx c hc ↦ by
  have hne := (hu.uscNbhdSet_nonempty hx).image (fun U : Set E ↦ sSup (u '' (U ∩ s)))
  obtain ⟨r, ⟨U, ⟨hU_open, hxU, hbdd⟩, rfl⟩, hrc⟩ := (csInf_lt_iff ⟨u x, by
    rintro r ⟨V, ⟨_, hxV, hbdd⟩, rfl⟩; exact le_csSup hbdd ⟨x, ⟨hxV, hx⟩, rfl⟩⟩ hne).mp hc
  rw [eventually_nhdsWithin_iff]; filter_upwards [hU_open.mem_nhds hxU] with y hyU hys
  exact (uscEnvelope_le_sSup hys ⟨hU_open, hyU, hbdd⟩).trans_lt hrc

/-- When `u` is locally bounded on `s`, `lscEnvelope s u` is lower semicontinuous on `s`. -/
theorem lowerSemicontinuousOn_lscEnvelope {u : E → ℝ} {s : Set E} (hu : IsLocallyBoundedOn u s) :
    LowerSemicontinuousOn (lscEnvelope s u) s := by
  rw [← upperSemicontinuousOn_neg_iff]
  have hEq : -lscEnvelope s u = uscEnvelope s (-u) := funext fun x ↦ (uscEnvelope_neg s u x).symm
  rw [hEq]; exact upperSemicontinuousOn_uscEnvelope hu.neg

/-- Monotonicity of `uscEnvelope` across locally bounded functions on `s`. -/
theorem uscEnvelope_mono {u v : E → ℝ} {s : Set E} (hu : IsLocallyBoundedOn u s)
    (hv : IsLocallyBoundedOn v s) (huv : ∀ y ∈ s, u y ≤ v y) {x : E} (hx : x ∈ s) :
    uscEnvelope s u x ≤ uscEnvelope s v x := by
  refine le_csInf ((hv.uscNbhdSet_nonempty hx).image _) ?_
  rintro r ⟨U, ⟨hU_open, hxU, hbdd_v⟩, rfl⟩
  obtain ⟨W, hW, M, hM⟩ := isLocallyBoundedOn_real_iff.mp hu x hx
  obtain ⟨V, hVW, hV_open, hxV⟩ := mem_nhds_iff.mp hW
  have hbdd_u : BddAbove (u '' ((U ∩ V) ∩ s)) := ⟨M, by
    rintro q ⟨y, ⟨⟨_, hyV⟩, hys⟩, rfl⟩; exact (le_abs_self (u y)).trans (hM y ⟨hVW hyV, hys⟩)⟩
  refine (uscEnvelope_le_sSup hx ⟨hU_open.inter hV_open, ⟨hxU, hxV⟩, hbdd_u⟩).trans
    (csSup_le ⟨u x, x, ⟨⟨hxU, hxV⟩, hx⟩, rfl⟩ ?_)
  rintro q ⟨y, ⟨⟨hyU, _⟩, hys⟩, rfl⟩
  exact (huv y hys).trans (le_csSup hbdd_v ⟨y, ⟨hyU, hys⟩, rfl⟩)

/-- Monotonicity of `lscEnvelope` across locally bounded functions on `s`. -/
theorem lscEnvelope_mono {u v : E → ℝ} {s : Set E} (hu : IsLocallyBoundedOn u s)
    (hv : IsLocallyBoundedOn v s) (huv : ∀ y ∈ s, u y ≤ v y) {x : E} (hx : x ∈ s) :
    lscEnvelope s u x ≤ lscEnvelope s v x := by
  simpa only [uscEnvelope_neg, neg_le_neg_iff] using
    uscEnvelope_mono hv.neg hu.neg (fun y hy ↦ neg_le_neg (huv y hy)) hx

/-- Minimality of `uscEnvelope` below any upper semicontinuous majorant on `s`. -/
theorem uscEnvelope_le_of_upperSemicontinuousOn {u v : E → ℝ} {s : Set E}
    (hv : UpperSemicontinuousOn v s) (huv : ∀ y ∈ s, u y ≤ v y) {x : E} (hx : x ∈ s) :
    uscEnvelope s u x ≤ v x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hv x hx (v x + ε) (lt_add_of_pos_right (v x) hε)))
  have hle : ∀ r ∈ u '' (U ∩ s), r ≤ v x + ε := by
    rintro r ⟨y, hy, rfl⟩; exact (huv y hy.2).trans (hU_sub hy.1 hy.2).le
  exact (uscEnvelope_le_sSup hx ⟨hU_open, hxU, ⟨v x + ε, hle⟩⟩).trans
    (csSup_le ⟨u x, x, ⟨hxU, hx⟩, rfl⟩ hle)

/-- Maximality of `lscEnvelope` above any lower semicontinuous minorant on `s`. -/
theorem le_lscEnvelope_of_lowerSemicontinuousOn {u v : E → ℝ} {s : Set E}
    (hv : LowerSemicontinuousOn v s) (hvu : ∀ y ∈ s, v y ≤ u y) {x : E} (hx : x ∈ s) :
    v x ≤ lscEnvelope s u x := by
  simpa only [uscEnvelope_neg, Pi.neg_apply, neg_le_neg_iff] using
    uscEnvelope_le_of_upperSemicontinuousOn (u := -u) (upperSemicontinuousOn_neg_iff.mpr hv)
      (fun y hy ↦ neg_le_neg (hvu y hy)) hx

/-- A locally bounded `u` agrees with `uscEnvelope s u` on `s` iff it is USC on `s`. -/
theorem uscEnvelope_eqOn_iff_upperSemicontinuousOn {u : E → ℝ} {s : Set E}
    (hu : IsLocallyBoundedOn u s) : EqOn (uscEnvelope s u) u s ↔ UpperSemicontinuousOn u s :=
  ⟨fun heq x hx ↦ UpperSemicontinuousWithinAt.congr_of_eventuallyEq
      (upperSemicontinuousOn_uscEnvelope hu x hx) hx
      (eventually_nhdsWithin_of_forall fun _ hy ↦ heq hy),
    fun husc _ hx ↦ le_antisymm
      (uscEnvelope_le_of_upperSemicontinuousOn husc (fun _ _ ↦ le_rfl) hx) (le_uscEnvelope hu hx)⟩

/-- A locally bounded `u` agrees with `lscEnvelope s u` on `s` iff it is LSC on `s`. -/
theorem lscEnvelope_eqOn_iff_lowerSemicontinuousOn {u : E → ℝ} {s : Set E}
    (hu : IsLocallyBoundedOn u s) : EqOn (lscEnvelope s u) u s ↔ LowerSemicontinuousOn u s := by
  rw [← upperSemicontinuousOn_neg_iff, ← uscEnvelope_eqOn_iff_upperSemicontinuousOn hu.neg]
  exact forall₂_congr fun x _ ↦ by rw [uscEnvelope_neg, Pi.neg_apply, neg_inj]

section DenseExtension
variable {X : Type*} [TopologicalSpace X]

/-- Congruence of `uscEnvelope U` under pointwise agreement on `U`. -/
theorem uscEnvelope_congr {U : Set X} {g₁ g₂ : X → ℝ} (h : EqOn g₁ g₂ U) :
    uscEnvelope U g₁ = uscEnvelope U g₂ := by
  have himg : ∀ V : Set X, g₁ '' (V ∩ U) = g₂ '' (V ∩ U) := fun _ ↦
    image_congr (h.mono inter_subset_right)
  ext x; simp only [uscEnvelope_apply, uscNbhdSet_def, himg]

/-- Congruence of `lscEnvelope U` under pointwise agreement on `U`. -/
theorem lscEnvelope_congr {U : Set X} {g₁ g₂ : X → ℝ} (h : EqOn g₁ g₂ U) :
    lscEnvelope U g₁ = lscEnvelope U g₂ := by
  ext x
  have hneg : uscEnvelope U (-g₁) x = uscEnvelope U (-g₂) x :=
    congr_fun (uscEnvelope_congr (g₁ := -g₁) (g₂ := -g₂) fun _ hy ↦ congr_arg Neg.neg (h hy)) x
  rwa [uscEnvelope_neg, uscEnvelope_neg, neg_inj] at hneg

/-- When `g` is bounded above on `U ⊆ X`, `uscNbhdSet U g x` consists of all open `V ∋ x`. -/
theorem uscNbhdSet_eq_of_bddAbove {U : Set X} {g : X → ℝ} (hg : BddAbove (g '' U)) (x : X) :
    uscNbhdSet U g x = {V : Set X | IsOpen V ∧ x ∈ V} :=
  Set.ext fun _ ↦ ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hg.mono (image_mono inter_subset_right)⟩⟩

/-- When `g` is bounded below on `U ⊆ X`, `lscNbhdSet U g x` consists of all open `V ∋ x`. -/
theorem lscNbhdSet_eq_of_bddBelow {U : Set X} {g : X → ℝ} (hg : BddBelow (g '' U)) (x : X) :
    lscNbhdSet U g x = {V : Set X | IsOpen V ∧ x ∈ V} := by
  rw [← uscNbhdSet_neg, uscNbhdSet_eq_of_bddAbove (bddAbove_image_neg hg) x]

/-- Any real-valued function bounded below and above on `U ⊆ X` is locally bounded on `U`. -/
theorem isLocallyBoundedOn_of_bddBelow_of_bddAbove {U : Set X} {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) : IsLocallyBoundedOn g U := by
  obtain ⟨m, hm⟩ := hbelow; obtain ⟨M, hM⟩ := habove
  refine isLocallyBoundedOn_real_iff.mpr fun _ _ ↦ ⟨univ, univ_mem, max |m| |M|, fun y hy ↦
    abs_le.mpr ⟨?_, ?_⟩⟩
  · exact (neg_le_neg (le_max_left |m| |M|)).trans ((neg_abs_le m).trans (hm ⟨y, hy.2, rfl⟩))
  · exact (hM ⟨y, hy.2, rfl⟩).trans ((le_abs_self M).trans (le_max_right |m| |M|))

private lemma bddBelow_uscNbhdSet_of_isOpen {U W₀ : Set X} (hU : Dense U) (hW₀ : IsOpen W₀)
    {g : X → ℝ} (hbel : BddBelow (g '' (W₀ ∩ U))) {x : X} (hxW₀ : x ∈ W₀) :
    BddBelow ((fun V : Set X ↦ sSup (g '' (V ∩ U))) '' uscNbhdSet U g x) := by
  obtain ⟨m, hm⟩ := hbel; refine ⟨m, ?_⟩; rintro r ⟨V, ⟨hV_open, hxV, hV_bdd⟩, rfl⟩
  obtain ⟨y, ⟨hyV, hyW₀⟩, hyU⟩ :=
    hU.inter_open_nonempty (V ∩ W₀) (hV_open.inter hW₀) ⟨x, hxV, hxW₀⟩
  exact (hm ⟨y, ⟨hyW₀, hyU⟩, rfl⟩).trans (le_csSup hV_bdd ⟨y, ⟨hyV, hyU⟩, rfl⟩)

private lemma sInf_le_sSup_nhds_of_dense {U V : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) {x : X} (hV : V ∈ 𝓝 x) :
    sInf (g '' U) ≤ sSup (g '' (V ∩ U)) := by
  obtain ⟨W, hWV, hW_open, hxW⟩ := mem_nhds_iff.mp hV
  obtain ⟨y, hyW, hyU⟩ := hU.inter_open_nonempty W hW_open ⟨x, hxW⟩
  exact (csInf_le hbelow ⟨y, hyU, rfl⟩).trans
    (le_csSup (habove.mono (image_mono inter_subset_right)) ⟨y, ⟨hWV hyW, hyU⟩, rfl⟩)

/-- Lower boundedness of local suprema over `uscNbhdSet U g x` when `U` is dense. -/
lemma bddBelow_image_sSup_uscNbhdSet_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (x : X) :
    BddBelow ((fun V : Set X ↦ sSup (g '' (V ∩ U))) '' uscNbhdSet U g x) :=
  bddBelow_uscNbhdSet_of_isOpen hU isOpen_univ
    (by simpa only [univ_inter] using hbelow) (mem_univ x)

/-- Upper boundedness of local infima over `lscNbhdSet U g x` when `U` is dense. -/
lemma bddAbove_image_sInf_lscNbhdSet_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (habove : BddAbove (g '' U)) (x : X) :
    BddAbove ((fun V : Set X ↦ sInf (g '' (V ∩ U))) '' lscNbhdSet U g x) := by
  obtain ⟨m, hm⟩ := bddBelow_image_sSup_uscNbhdSet_of_dense hU (bddBelow_image_neg habove) x
  refine ⟨-m, ?_⟩; rintro r ⟨V, hV, rfl⟩
  simpa only [neg_image_comp, Real.sSup_neg, le_neg] using
    hm ⟨V, (uscNbhdSet_neg U g x).symm ▸ hV, rfl⟩

/-- Lower boundedness of local suprema over `𝓝 x` when `U` is dense and `g` is bounded on `U`. -/
lemma bddBelow_image_sSup_nhds_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (x : X) :
    BddBelow ((fun V : Set X ↦ sSup (g '' (V ∩ U))) '' {V : Set X | V ∈ 𝓝 x}) :=
  ⟨sInf (g '' U), by rintro r ⟨V, hV, rfl⟩; exact sInf_le_sSup_nhds_of_dense hU hbelow habove hV⟩

/-- Upper boundedness of local infima over `𝓝 x` when `U` is dense and `g` is bounded on `U`. -/
lemma bddAbove_image_sInf_nhds_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (x : X) :
    BddAbove ((fun V : Set X ↦ sInf (g '' (V ∩ U))) '' {V : Set X | V ∈ 𝓝 x}) := by
  obtain ⟨m, hm⟩ := bddBelow_image_sSup_nhds_of_dense hU (bddBelow_image_neg habove)
    (bddAbove_image_neg hbelow) x
  refine ⟨-m, ?_⟩; rintro r ⟨V, hV, rfl⟩
  simpa only [neg_image_comp, Real.sSup_neg, le_neg] using hm ⟨V, hV, rfl⟩

/-- Open-neighborhood formula for `uscEnvelope` when `g` is bounded above on `U`. -/
theorem uscEnvelope_eq_sInf_isOpen {U : Set X} {g : X → ℝ} (habove : BddAbove (g '' U)) (x : X) :
    uscEnvelope U g x =
      sInf ((fun V : Set X ↦ sSup (g '' (V ∩ U))) '' {V : Set X | IsOpen V ∧ x ∈ V}) := by
  rw [uscEnvelope_apply, uscNbhdSet_eq_of_bddAbove habove x]

/-- Open-neighborhood formula for `lscEnvelope` when `g` is bounded below on `U`. -/
theorem lscEnvelope_eq_sSup_isOpen {U : Set X} {g : X → ℝ} (hbelow : BddBelow (g '' U)) (x : X) :
    lscEnvelope U g x =
      sSup ((fun V : Set X ↦ sInf (g '' (V ∩ U))) '' {V : Set X | IsOpen V ∧ x ∈ V}) := by
  rw [lscEnvelope_apply, lscNbhdSet_eq_of_bddBelow hbelow x]

/-- Filter-neighborhood characterization of `uscEnvelope U g x` on a dense subset `U ⊆ X`. -/
theorem uscEnvelope_eq_sInf_nhds {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (x : X) :
    uscEnvelope U g x =
      sInf ((fun V : Set X ↦ sSup (g '' (V ∩ U))) '' {V : Set X | V ∈ 𝓝 x}) := by
  rw [uscEnvelope_eq_sInf_isOpen habove x]
  have hbdd_open :
      BddBelow ((fun V : Set X ↦ sSup (g '' (V ∩ U))) '' {V : Set X | IsOpen V ∧ x ∈ V}) :=
    uscNbhdSet_eq_of_bddAbove habove x ▸ bddBelow_image_sSup_uscNbhdSet_of_dense hU hbelow x
  refine le_antisymm (le_csInf ⟨_, ⟨univ, univ_mem, rfl⟩⟩ ?_)
    (le_csInf ⟨_, ⟨univ, ⟨isOpen_univ, mem_univ x⟩, rfl⟩⟩ ?_)
  · rintro r ⟨V, hV, rfl⟩; obtain ⟨W, hWV, hW_open, hxW⟩ := mem_nhds_iff.mp hV
    obtain ⟨y, hyW, hyU⟩ := hU.inter_open_nonempty W hW_open ⟨x, hxW⟩
    refine (csInf_le hbdd_open ⟨W, ⟨hW_open, hxW⟩, rfl⟩).trans
      (csSup_le ⟨g y, y, ⟨hyW, hyU⟩, rfl⟩ ?_)
    rintro q ⟨z, ⟨hzW, hzU⟩, rfl⟩
    exact le_csSup (habove.mono (image_mono inter_subset_right)) ⟨z, ⟨hWV hzW, hzU⟩, rfl⟩
  · rintro r ⟨W, ⟨hW_open, hxW⟩, rfl⟩
    exact csInf_le (bddBelow_image_sSup_nhds_of_dense hU hbelow habove x)
      ⟨W, hW_open.mem_nhds hxW, rfl⟩

/-- Filter-neighborhood characterization of `lscEnvelope U g x` on a dense subset `U ⊆ X`. -/
theorem lscEnvelope_eq_sSup_nhds {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (x : X) :
    lscEnvelope U g x =
      sSup ((fun V : Set X ↦ sInf (g '' (V ∩ U))) '' {V : Set X | V ∈ 𝓝 x}) := by
  have h := uscEnvelope_eq_sInf_nhds hU (bddBelow_image_neg habove) (bddAbove_image_neg hbelow) x
  rwa [uscEnvelope_neg, sInf_image_sSup_neg, neg_inj] at h

/-- Global lower bound `sInf (g '' U) ≤ uscEnvelope U g x` on a dense subset `U ⊆ X`. -/
theorem sInf_image_le_uscEnvelope_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (x : X) :
    sInf (g '' U) ≤ uscEnvelope U g x := by
  rw [uscEnvelope_eq_sInf_nhds hU hbelow habove x]
  exact le_csInf ⟨_, ⟨univ, univ_mem, rfl⟩⟩ <| by
    rintro r ⟨V, hV, rfl⟩; exact sInf_le_sSup_nhds_of_dense hU hbelow habove hV

/-- Global upper bound `uscEnvelope U g x ≤ sSup (g '' U)` on a dense subset `U ⊆ X`. -/
theorem uscEnvelope_le_sSup_image_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (x : X) :
    uscEnvelope U g x ≤ sSup (g '' U) := by
  rw [uscEnvelope_eq_sInf_nhds hU hbelow habove x]
  simpa only [univ_inter] using
    csInf_le (bddBelow_image_sSup_nhds_of_dense hU hbelow habove x) ⟨univ, univ_mem, rfl⟩

/-- Boundedness from below of `range (uscEnvelope U g)` for `g` bounded on dense `U`. -/
theorem bddBelow_range_uscEnvelope_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) :
    BddBelow (range (uscEnvelope U g)) :=
  ⟨sInf (g '' U), by rintro r ⟨x, rfl⟩; exact sInf_image_le_uscEnvelope_of_dense hU hbelow habove x⟩

/-- Boundedness from above of `range (uscEnvelope U g)` for `g` bounded on dense `U`. -/
theorem bddAbove_range_uscEnvelope_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) :
    BddAbove (range (uscEnvelope U g)) :=
  ⟨sSup (g '' U), by rintro r ⟨x, rfl⟩; exact uscEnvelope_le_sSup_image_of_dense hU hbelow habove x⟩

/-- Uniform absolute-value bound `|uscEnvelope U g x| ≤ M` when `|g| ≤ M` on dense `U`. -/
theorem abs_uscEnvelope_le_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ} {M : ℝ}
    (hM : ∀ y ∈ U, |g y| ≤ M) (x : X) : |uscEnvelope U g x| ≤ M := by
  obtain ⟨y₀, _, hy₀⟩ := hU.inter_open_nonempty univ isOpen_univ ⟨x, mem_univ x⟩
  have hbelow : BddBelow (g '' U) := ⟨-M, by rintro r ⟨y, hy, rfl⟩; exact (abs_le.mp (hM y hy)).1⟩
  have habove : BddAbove (g '' U) := ⟨M, by rintro r ⟨y, hy, rfl⟩; exact (abs_le.mp (hM y hy)).2⟩
  refine abs_le.mpr ⟨(le_csInf (s := g '' U) ⟨g y₀, y₀, hy₀, rfl⟩ ?_).trans
    (sInf_image_le_uscEnvelope_of_dense hU hbelow habove x),
    (uscEnvelope_le_sSup_image_of_dense hU hbelow habove x).trans
      (csSup_le (s := g '' U) ⟨g y₀, y₀, hy₀, rfl⟩ ?_)⟩
  · rintro r ⟨y, hy, rfl⟩; exact (abs_le.mp (hM y hy)).1
  · rintro r ⟨y, hy, rfl⟩; exact (abs_le.mp (hM y hy)).2

/-- Pointwise ordering `lscEnvelope U g x ≤ uscEnvelope U g x` for bounded `g` on dense `U`. -/
theorem lscEnvelope_le_uscEnvelope_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (x : X) :
    lscEnvelope U g x ≤ uscEnvelope U g x := by
  rw [lscEnvelope_eq_sSup_isOpen hbelow x, uscEnvelope_eq_sInf_isOpen habove x]
  refine csSup_le ⟨_, ⟨univ, ⟨isOpen_univ, mem_univ x⟩, rfl⟩⟩ ?_; rintro r₁ ⟨W₁, ⟨hW₁, hx₁⟩, rfl⟩
  refine le_csInf ⟨_, ⟨univ, ⟨isOpen_univ, mem_univ x⟩, rfl⟩⟩ ?_; rintro r₂ ⟨W₂, ⟨hW₂, hx₂⟩, rfl⟩
  obtain ⟨y, ⟨hy₁, hy₂⟩, hyU⟩ := hU.inter_open_nonempty (W₁ ∩ W₂) (hW₁.inter hW₂) ⟨x, hx₁, hx₂⟩
  exact (csInf_le (hbelow.mono (image_mono inter_subset_right)) ⟨y, ⟨hy₁, hyU⟩, rfl⟩).trans
    (le_csSup (habove.mono (image_mono inter_subset_right)) ⟨y, ⟨hy₂, hyU⟩, rfl⟩)

/-- Global lower bound `sInf (g '' U) ≤ lscEnvelope U g x` on a dense subset `U ⊆ X`. -/
theorem sInf_image_le_lscEnvelope_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (x : X) :
    sInf (g '' U) ≤ lscEnvelope U g x := by
  simpa only [uscEnvelope_neg, neg_image_comp, Real.sSup_neg, neg_le_neg_iff] using
    uscEnvelope_le_sSup_image_of_dense hU (bddBelow_image_neg habove) (bddAbove_image_neg hbelow) x

/-- Global upper bound `lscEnvelope U g x ≤ sSup (g '' U)` on a dense subset `U ⊆ X`. -/
theorem lscEnvelope_le_sSup_image_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (x : X) :
    lscEnvelope U g x ≤ sSup (g '' U) :=
  (lscEnvelope_le_uscEnvelope_of_dense hU hbelow habove x).trans
    (uscEnvelope_le_sSup_image_of_dense hU hbelow habove x)

/-- Boundedness from below of `range (lscEnvelope U g)` for `g` bounded on dense `U`. -/
theorem bddBelow_range_lscEnvelope_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) :
    BddBelow (range (lscEnvelope U g)) :=
  ⟨sInf (g '' U), by
    rintro r ⟨x, rfl⟩; exact sInf_image_le_lscEnvelope_of_dense hU hbelow habove x⟩

/-- Boundedness from above of `range (lscEnvelope U g)` for `g` bounded on dense `U`. -/
theorem bddAbove_range_lscEnvelope_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) :
    BddAbove (range (lscEnvelope U g)) :=
  ⟨sSup (g '' U), by
    rintro r ⟨x, rfl⟩; exact lscEnvelope_le_sSup_image_of_dense hU hbelow habove x⟩

/-- Uniform absolute-value bound `|lscEnvelope U g x| ≤ M` when `|g| ≤ M` on dense `U`. -/
theorem abs_lscEnvelope_le_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ} {M : ℝ}
    (hM : ∀ y ∈ U, |g y| ≤ M) (x : X) : |lscEnvelope U g x| ≤ M := by
  simpa only [uscEnvelope_neg, abs_neg] using abs_uscEnvelope_le_of_dense hU (g := -g)
    (fun y hy ↦ by simpa only [Pi.neg_apply, abs_neg] using hM y hy) x

private lemma upperSemicontinuousAt_uscEnvelope_of_isOpen {U W₀ : Set X} (hU : Dense U)
    (hW₀ : IsOpen W₀) {g : X → ℝ} (hbel : BddBelow (g '' (W₀ ∩ U)))
    (habv : BddAbove (g '' (W₀ ∩ U))) {x : X} (hxW₀ : x ∈ W₀) :
    UpperSemicontinuousAt (uscEnvelope U g) x := fun c hc ↦ by
  obtain ⟨r, ⟨V, ⟨hV_open, hxV, hV_bdd⟩, rfl⟩, hrc⟩ :=
    (csInf_lt_iff (bddBelow_uscNbhdSet_of_isOpen hU hW₀ hbel hxW₀)
      ⟨_, ⟨W₀, ⟨hW₀, hxW₀, habv⟩, rfl⟩⟩).mp hc
  filter_upwards [(hV_open.inter hW₀).mem_nhds ⟨hxV, hxW₀⟩] with z ⟨hzV, hzW₀⟩
  exact (csInf_le (bddBelow_uscNbhdSet_of_isOpen hU hW₀ hbel hzW₀)
    ⟨V, ⟨hV_open, hzV, hV_bdd⟩, rfl⟩).trans_lt hrc

/-- Global upper semicontinuity of `uscEnvelope U g` when `U` is dense and `g` is bounded on `U`. -/
theorem upperSemicontinuous_uscEnvelope_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) :
    UpperSemicontinuous (uscEnvelope U g) := fun x ↦
  upperSemicontinuousAt_uscEnvelope_of_isOpen hU isOpen_univ
    (by simpa only [univ_inter] using hbelow) (by simpa only [univ_inter] using habove) (mem_univ x)

/-- Global lower semicontinuity of `lscEnvelope U g` when `U` is dense and `g` is bounded on `U`. -/
theorem lowerSemicontinuous_lscEnvelope_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) :
    LowerSemicontinuous (lscEnvelope U g) := by
  rw [← lowerSemicontinuousOn_univ_iff, ← upperSemicontinuousOn_neg_iff,
    upperSemicontinuousOn_univ_iff]
  have hEq : -lscEnvelope U g = uscEnvelope U (-g) := funext fun x ↦ (uscEnvelope_neg U g x).symm
  rw [hEq]; exact upperSemicontinuous_uscEnvelope_of_dense hU (bddBelow_image_neg habove)
    (bddAbove_image_neg hbelow)

/-- Agreement `EqOn (uscEnvelope U g) g U` when `g` is bounded and upper semicontinuous on `U`. -/
theorem uscEnvelope_eqOn_of_upperSemicontinuousOn {U : Set X} {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (hg : UpperSemicontinuousOn g U) :
    EqOn (uscEnvelope U g) g U := fun _ hx ↦
  le_antisymm (uscEnvelope_le_of_upperSemicontinuousOn hg (fun _ _ ↦ le_rfl) hx)
    (le_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbelow habove) hx)

/-- Agreement `EqOn (uscEnvelope U g) g U` when `g` is bounded and continuous on `U`. -/
theorem uscEnvelope_eqOn_of_continuousOn {U : Set X} {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (hg : ContinuousOn g U) :
    EqOn (uscEnvelope U g) g U :=
  uscEnvelope_eqOn_of_upperSemicontinuousOn hbelow habove hg.upperSemicontinuousOn

/-- Agreement `EqOn (lscEnvelope U g) g U` when `g` is bounded and lower semicontinuous on `U`. -/
theorem lscEnvelope_eqOn_of_lowerSemicontinuousOn {U : Set X} {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (hg : LowerSemicontinuousOn g U) :
    EqOn (lscEnvelope U g) g U :=
  (lscEnvelope_eqOn_iff_lowerSemicontinuousOn
    (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbelow habove)).mpr hg

/-- Agreement `EqOn (lscEnvelope U g) g U` when `g` is bounded and continuous on `U`. -/
theorem lscEnvelope_eqOn_of_continuousOn {U : Set X} {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (hg : ContinuousOn g U) :
    EqOn (lscEnvelope U g) g U :=
  lscEnvelope_eqOn_of_lowerSemicontinuousOn hbelow habove hg.lowerSemicontinuousOn

/-- Piecewise formula for `uscEnvelope U g` when `g` is bounded and upper semicontinuous on `U`. -/
theorem uscEnvelope_eq_ite_of_upperSemicontinuousOn {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U))
    (hg : UpperSemicontinuousOn g U) [DecidablePred (· ∈ U)] (x : X) :
    uscEnvelope U g x = if x ∈ U then g x
      else sInf ((fun V : Set X ↦ sSup (g '' (V ∩ U))) '' {V : Set X | V ∈ 𝓝 x}) := by
  split_ifs with hx
  · exact uscEnvelope_eqOn_of_upperSemicontinuousOn hbelow habove hg hx
  · exact uscEnvelope_eq_sInf_nhds hU hbelow habove x

private lemma uscEnvelope_le_of_upperSemicontinuousAt_of_isOpen {U W₀ : Set X} (hU : Dense U)
    (hW₀ : IsOpen W₀) {g h : X → ℝ} (hbel : BddBelow (g '' (W₀ ∩ U))) {x : X} (hxW₀ : x ∈ W₀)
    (hh : UpperSemicontinuousAt h x) (hgh : ∀ y ∈ W₀ ∩ U, g y ≤ h y) : uscEnvelope U g x ≤ h x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨V₁, hV₁_sub, hV₁_open, hxV₁⟩ :=
    mem_nhds_iff.mp (hh (h x + ε) (lt_add_of_pos_right (h x) hε))
  have hle : ∀ r ∈ g '' ((V₁ ∩ W₀) ∩ U), r ≤ h x + ε := by
    rintro r ⟨y, ⟨⟨hyV₁, hyW₀⟩, hyU⟩, rfl⟩; exact (hgh y ⟨hyW₀, hyU⟩).trans (hV₁_sub hyV₁).le
  obtain ⟨y₀, hy₀VW, hy₀U⟩ :=
    hU.inter_open_nonempty (V₁ ∩ W₀) (hV₁_open.inter hW₀) ⟨x, hxV₁, hxW₀⟩
  exact (csInf_le (bddBelow_uscNbhdSet_of_isOpen hU hW₀ hbel hxW₀)
    ⟨V₁ ∩ W₀, ⟨hV₁_open.inter hW₀, ⟨hxV₁, hxW₀⟩, ⟨h x + ε, hle⟩⟩, rfl⟩).trans
    (csSup_le ⟨g y₀, y₀, ⟨hy₀VW, hy₀U⟩, rfl⟩ hle)

/-- `uscEnvelope U g` lies below any global upper semicontinuous majorant of `g` on `U`. -/
theorem uscEnvelope_le_of_upperSemicontinuous_of_dense {U : Set X} (hU : Dense U) {g h : X → ℝ}
    (hbelow : BddBelow (g '' U)) (hh : UpperSemicontinuous h) (hgh : ∀ y ∈ U, g y ≤ h y) :
    uscEnvelope U g ≤ h := fun x ↦
  uscEnvelope_le_of_upperSemicontinuousAt_of_isOpen hU isOpen_univ
    (by simpa only [univ_inter] using hbelow) (mem_univ x) (hh x) fun y hy ↦ hgh y hy.2

/-- `uscEnvelope U g` is the least global upper semicontinuous majorant of `g` on dense `U`. -/
theorem isLeast_uscEnvelope_majorant_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) :
    IsLeast {h : X → ℝ | UpperSemicontinuous h ∧ ∀ y ∈ U, g y ≤ h y} (uscEnvelope U g) :=
  ⟨⟨upperSemicontinuous_uscEnvelope_of_dense hU hbelow habove,
      fun _ hy ↦ le_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbelow habove) hy⟩,
    fun _ hh ↦ uscEnvelope_le_of_upperSemicontinuous_of_dense hU hbelow hh.1 hh.2⟩

/-- `uscEnvelope U g` is the least global upper semicontinuous extension of `g` from dense `U`. -/
theorem isLeast_uscEnvelope_extension_of_upperSemicontinuousOn {U : Set X} (hU : Dense U)
    {g : X → ℝ} (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U))
    (hg : UpperSemicontinuousOn g U) :
    IsLeast {h : X → ℝ | UpperSemicontinuous h ∧ EqOn h g U} (uscEnvelope U g) :=
  ⟨⟨upperSemicontinuous_uscEnvelope_of_dense hU hbelow habove,
      uscEnvelope_eqOn_of_upperSemicontinuousOn hbelow habove hg⟩,
    fun _ hh ↦ uscEnvelope_le_of_upperSemicontinuous_of_dense hU hbelow hh.1
      fun _ hy ↦ (hh.2 hy).ge⟩

/-- Global monotonicity of `uscEnvelope U` on a dense subset `U ⊆ X`. -/
theorem uscEnvelope_mono_of_dense {U : Set X} (hU : Dense U) {g₁ g₂ : X → ℝ}
    (hbelow₁ : BddBelow (g₁ '' U)) (habove₂ : BddAbove (g₂ '' U)) (h₁₂ : ∀ y ∈ U, g₁ y ≤ g₂ y) :
    uscEnvelope U g₁ ≤ uscEnvelope U g₂ := by
  have ⟨m, hm⟩ := hbelow₁
  have hbelow₂ : BddBelow (g₂ '' U) :=
    ⟨m, by rintro r ⟨y, hy, rfl⟩; exact (hm ⟨y, hy, rfl⟩).trans (h₁₂ y hy)⟩
  exact uscEnvelope_le_of_upperSemicontinuous_of_dense hU hbelow₁
    (upperSemicontinuous_uscEnvelope_of_dense hU hbelow₂ habove₂) fun y hy ↦ (h₁₂ y hy).trans
      (le_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbelow₂ habove₂) hy)

/-- The upper semicontinuous envelope of a constant function on dense `U` is constant. -/
theorem uscEnvelope_const_of_dense {U : Set X} (hU : Dense U) (c : ℝ) :
    uscEnvelope U (fun _ : X ↦ c) = fun _ : X ↦ c := by
  ext x
  have hbel : BddBelow ((fun _ : X ↦ c) '' U) := ⟨c, by rintro r ⟨_, _, rfl⟩; exact le_rfl⟩
  have habv : BddAbove ((fun _ : X ↦ c) '' U) := ⟨c, by rintro r ⟨_, _, rfl⟩; exact le_rfl⟩
  refine le_antisymm (uscEnvelope_le_of_upperSemicontinuous_of_dense hU hbel
    upperSemicontinuous_const (fun _ _ ↦ le_rfl) x) ?_
  obtain ⟨y₀, _, hy₀⟩ := hU.inter_open_nonempty univ isOpen_univ ⟨x, mem_univ x⟩
  exact (le_csInf (s := (fun _ : X ↦ c) '' U) ⟨c, y₀, hy₀, rfl⟩
    (by rintro r ⟨_, _, rfl⟩; exact le_rfl)).trans
    (sInf_image_le_uscEnvelope_of_dense hU hbel habv x)

/-- Subadditivity `uscEnvelope U (g₁ + g₂) ≤ uscEnvelope U g₁ + uscEnvelope U g₂` on dense `U`. -/
theorem uscEnvelope_add_le_of_dense {U : Set X} (hU : Dense U) {g₁ g₂ : X → ℝ}
    (hbelow₁ : BddBelow (g₁ '' U)) (habove₁ : BddAbove (g₁ '' U))
    (hbelow₂ : BddBelow (g₂ '' U)) (habove₂ : BddAbove (g₂ '' U)) :
    uscEnvelope U (g₁ + g₂) ≤ uscEnvelope U g₁ + uscEnvelope U g₂ := by
  have ⟨m₁, hm₁⟩ := hbelow₁; have ⟨m₂, hm₂⟩ := hbelow₂
  exact uscEnvelope_le_of_upperSemicontinuous_of_dense hU
    ⟨m₁ + m₂, by rintro r ⟨y, hy, rfl⟩; exact add_le_add (hm₁ ⟨y, hy, rfl⟩) (hm₂ ⟨y, hy, rfl⟩)⟩
    ((upperSemicontinuous_uscEnvelope_of_dense hU hbelow₁ habove₁).add
      (upperSemicontinuous_uscEnvelope_of_dense hU hbelow₂ habove₂)) fun y hy ↦
    add_le_add (le_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbelow₁ habove₁) hy)
      (le_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbelow₂ habove₂) hy)

/-- Nonnegative homogeneity `uscEnvelope U (c * ·) = c * uscEnvelope U g` on dense `U`. -/
theorem uscEnvelope_const_mul_of_nonneg_of_dense {U : Set X} (hU : Dense U) {g : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) {c : ℝ} (hc : 0 ≤ c) :
    uscEnvelope U (fun y ↦ c * g y) = fun x ↦ c * uscEnvelope U g x := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_mul, uscEnvelope_const_of_dense hU]
  · have hscale : ∀ {f : X → ℝ}, BddBelow (f '' U) → BddAbove (f '' U) →
        ∀ {a : ℝ}, 0 ≤ a → uscEnvelope U (fun y ↦ a * f y) ≤ fun x ↦ a * uscEnvelope U f x := by
      intro f hf_bel hf_abv a ha; have ⟨m, hm⟩ := hf_bel
      exact uscEnvelope_le_of_upperSemicontinuous_of_dense hU
        ⟨a * m, by rintro r ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hm ⟨y, hy, rfl⟩) ha⟩
        ((continuous_const.mul continuous_id).comp_upperSemicontinuous
          (upperSemicontinuous_uscEnvelope_of_dense hU hf_bel hf_abv)
          (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha)) fun y hy ↦
        mul_le_mul_of_nonneg_left
          (le_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hf_bel hf_abv) hy) ha
    ext x; refine le_antisymm (hscale hbelow habove hc_pos.le x) ?_
    have ⟨m, hm⟩ := hbelow; have ⟨M, hM⟩ := habove
    have hinv := hscale (f := fun y ↦ c * g y)
      ⟨c * m, by rintro r ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hm ⟨y, hy, rfl⟩) hc_pos.le⟩
      ⟨c * M, by rintro r ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨y, hy, rfl⟩) hc_pos.le⟩
      (inv_nonneg.mpr hc_pos.le) x
    have hEq : (fun y ↦ c⁻¹ * (c * g y)) = g := funext fun y ↦ inv_mul_cancel_left₀ hc_pos.ne' (g y)
    rw [hEq] at hinv; exact (le_inv_mul_iff₀ hc_pos).mp hinv

/-- Additive shift equivariance `uscEnvelope U (g + ψ) = uscEnvelope U g + ψ` for continuous `ψ`. -/
theorem uscEnvelope_add_continuous_of_dense {U : Set X} (hU : Dense U) {g ψ : X → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) (hψ : Continuous ψ) :
    uscEnvelope U (g + ψ) = uscEnvelope U g + ψ := by
  ext x; have ⟨m, hm⟩ := hbelow; have ⟨M, hM⟩ := habove
  obtain ⟨W₀, hW₀_sub, hW₀_open, hxW₀⟩ :=
    mem_nhds_iff.mp (hψ.continuousAt (Metric.ball_mem_nhds (ψ x) zero_lt_one))
  have hψW : ∀ y ∈ W₀, |ψ y - ψ x| < 1 := fun y hy ↦ by
    simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using hW₀_sub hy
  have hgψ_bel : BddBelow ((g + ψ) '' (W₀ ∩ U)) := ⟨m + (ψ x - 1), by
    rintro r ⟨y, ⟨hyW₀, hyU⟩, rfl⟩
    exact add_le_add (hm ⟨y, hyU, rfl⟩) (by linarith [(abs_lt.mp (hψW y hyW₀)).1])⟩
  have hgψ_abv : BddAbove ((g + ψ) '' (W₀ ∩ U)) := ⟨M + (ψ x + 1), by
    rintro r ⟨y, ⟨hyW₀, hyU⟩, rfl⟩
    exact add_le_add (hM ⟨y, hyU, rfl⟩) (by linarith [(abs_lt.mp (hψW y hyW₀)).2])⟩
  refine le_antisymm (uscEnvelope_le_of_upperSemicontinuousAt_of_isOpen hU hW₀_open hgψ_bel hxW₀
    (((upperSemicontinuous_uscEnvelope_of_dense hU hbelow habove).add hψ.upperSemicontinuous) x)
    fun y ⟨_, hyU⟩ ↦ add_le_add
      (le_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbelow habove) hyU) le_rfl) ?_
  have hle : uscEnvelope U g x ≤ (uscEnvelope U (g + ψ) + -ψ) x :=
    uscEnvelope_le_of_upperSemicontinuousAt_of_isOpen hU hW₀_open
      (hbelow.mono (image_mono inter_subset_right)) hxW₀
      ((upperSemicontinuousAt_uscEnvelope_of_isOpen hU hW₀_open hgψ_bel hgψ_abv hxW₀).add
        hψ.neg.continuousAt.upperSemicontinuousAt) fun y ⟨hyW₀, hyU⟩ ↦ by
      have hgy : (g + ψ) y ≤ uscEnvelope U (g + ψ) y :=
        le_csInf ⟨_, ⟨W₀, ⟨hW₀_open, hyW₀, hgψ_abv⟩, rfl⟩⟩ <| by
          rintro r ⟨V, ⟨_, hyV, hbdd⟩, rfl⟩; exact le_csSup hbdd ⟨y, ⟨hyV, hyU⟩, rfl⟩
      dsimp only [Pi.add_apply, Pi.neg_apply] at hgy ⊢; linarith
  dsimp only [Pi.add_apply, Pi.neg_apply] at hle ⊢; linarith

/-- Uniform Lipschitz bound `|uscEnvelope U g₁ x - uscEnvelope U g₂ x| ≤ C` on dense `U`. -/
theorem abs_uscEnvelope_sub_uscEnvelope_le_of_dense {U : Set X} (hU : Dense U) {g₁ g₂ : X → ℝ}
    (hbelow₁ : BddBelow (g₁ '' U)) (habove₁ : BddAbove (g₁ '' U))
    (hbelow₂ : BddBelow (g₂ '' U)) (habove₂ : BddAbove (g₂ '' U)) {C : ℝ}
    (hC : ∀ y ∈ U, |g₁ y - g₂ y| ≤ C) (x : X) :
    |uscEnvelope U g₁ x - uscEnvelope U g₂ x| ≤ C := by
  have hstep : ∀ {f₁ f₂ : X → ℝ}, BddBelow (f₁ '' U) → BddBelow (f₂ '' U) → BddAbove (f₂ '' U) →
      (∀ y ∈ U, f₁ y ≤ (f₂ + fun _ : X ↦ C) y) → uscEnvelope U f₁ x - uscEnvelope U f₂ x ≤ C := by
    intro f₁ f₂ hb₁ hb₂ ha₂ hle; have ⟨M₂, hM₂⟩ := ha₂
    have h1 := uscEnvelope_mono_of_dense hU hb₁ (g₂ := f₂ + fun _ : X ↦ C)
      ⟨M₂ + C, by rintro r ⟨y, hy, rfl⟩; exact add_le_add (hM₂ ⟨y, hy, rfl⟩) le_rfl⟩ hle x
    rwa [uscEnvelope_add_continuous_of_dense hU hb₂ ha₂ continuous_const,
      Pi.add_apply, ← sub_le_iff_le_add'] at h1
  exact abs_sub_le_iff.mpr
    ⟨hstep hbelow₁ hbelow₂ habove₂ fun y hy ↦ sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hC y hy)).1,
     hstep hbelow₂ hbelow₁ habove₁ fun y hy ↦ sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hC y hy)).2⟩

/-- Open-dense domain invariance `uscEnvelope U₁ g = uscEnvelope U g` for continuous `g` on `U`. -/
theorem uscEnvelope_eq_of_dense_subset_of_continuousOn {U U₁ : Set X}
    (hU_open : IsOpen U) (hU_dense : Dense U) (hU₁_dense : Dense U₁) (hsub : U₁ ⊆ U)
    {g : X → ℝ} (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U))
    (hg : ContinuousOn g U) : uscEnvelope U₁ g = uscEnvelope U g := by
  have hbelow₁ := hbelow.mono (image_mono hsub); have habove₁ := habove.mono (image_mono hsub)
  refine le_antisymm (uscEnvelope_le_of_upperSemicontinuous_of_dense hU₁_dense hbelow₁
    (upperSemicontinuous_uscEnvelope_of_dense hU_dense hbelow habove) fun _ hy ↦
      le_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbelow habove) (hsub hy)) ?_
  refine uscEnvelope_le_of_upperSemicontinuous_of_dense hU_dense hbelow
    (upperSemicontinuous_uscEnvelope_of_dense hU₁_dense hbelow₁ habove₁) fun y hy ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨W, hW_sub, hW_open, hyW⟩ := mem_nhds_iff.mp
    (((hg y hy).continuousAt (hU_open.mem_nhds hy)) (Metric.ball_mem_nhds (g y) hε))
  rw [uscEnvelope_eq_sInf_isOpen habove₁ y]
  suffices g y - ε ≤
      sInf ((fun V : Set X ↦ sSup (g '' (V ∩ U₁))) '' {V : Set X | IsOpen V ∧ y ∈ V}) by linarith
  refine le_csInf ⟨_, ⟨univ, ⟨isOpen_univ, mem_univ y⟩, rfl⟩⟩ ?_; rintro r ⟨V, ⟨hV_open, hyV⟩, rfl⟩
  obtain ⟨z, ⟨hzV, hzW⟩, hzU₁⟩ :=
    hU₁_dense.inter_open_nonempty (V ∩ W) (hV_open.inter hW_open) ⟨y, hyV, hyW⟩
  have hd : |g z - g y| < ε := by
    simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using hW_sub hzW
  exact (show g y - ε ≤ g z by linarith [(abs_lt.mp hd).1]).trans
    (le_csSup (habove₁.mono (image_mono inter_subset_right)) ⟨z, ⟨hzV, hzU₁⟩, rfl⟩)
end DenseExtension
end SemicontinuousEnvelope

section InvarianceCounterexample
open Set

namespace Topology

/-- Nontriviality of the compact metric interval `[-1, 1] ⊆ ℝ`. -/
scoped instance instNontrivialIccNegOneOne : Nontrivial (Icc (-1 : ℝ) 1) :=
  ⟨⟨-1, by norm_num⟩, ⟨1, by norm_num⟩, fun h ↦ by
    have hv : (-1 : ℝ) = 1 := congr_arg Subtype.val h; norm_num at hv⟩

end Topology

/-- The origin `0` as a point of `[-1, 1]`. -/
def iccOrigin : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩

/-- Explicit subtype constructor unfolding of `iccOrigin`. -/
theorem iccOrigin_def : iccOrigin = ⟨0, by norm_num⟩ := rfl

/-- Coercion of `iccOrigin` to `ℝ` equals `0`. -/
@[simp, grind =]
theorem coe_iccOrigin : (iccOrigin : ℝ) = 0 := rfl

/-- The punctured open dense subset `[-1, 1] \ {0}` of `[-1, 1]`. -/
def iccPuncturedSet : Set (Icc (-1 : ℝ) 1) := {iccOrigin}ᶜ

/-- Explicit complement unfolding of `iccPuncturedSet`. -/
theorem iccPuncturedSet_def : iccPuncturedSet = {iccOrigin}ᶜ := rfl

/-- Membership characterization for `iccPuncturedSet`. -/
@[simp, grind =]
theorem mem_iccPuncturedSet_iff {x : Icc (-1 : ℝ) 1} :
    x ∈ iccPuncturedSet ↔ x ≠ iccOrigin := Iff.rfl

/-- Singleton indicator at `iccOrigin` on `[-1, 1]`. -/
noncomputable def iccOriginIndicator : Icc (-1 : ℝ) 1 → ℝ := indicator {iccOrigin} 1

/-- Explicit indicator unfolding of `iccOriginIndicator`. -/
theorem iccOriginIndicator_def : iccOriginIndicator = indicator {iccOrigin} 1 := rfl

/-- Evaluation of `iccOriginIndicator` at `iccOrigin` equals `1`. -/
@[simp, grind =]
theorem iccOriginIndicator_origin : iccOriginIndicator iccOrigin = 1 := by
  simp [iccOriginIndicator_def]

/-- Evaluation of `iccOriginIndicator` away from `iccOrigin` equals `0`. -/
theorem iccOriginIndicator_of_ne {x : Icc (-1 : ℝ) 1} (hx : x ≠ iccOrigin) :
    iccOriginIndicator x = 0 := indicator_of_notMem hx 1

/-- Nonnegativity of `iccOriginIndicator` everywhere on `[-1, 1]`. -/
theorem zero_le_iccOriginIndicator (x : Icc (-1 : ℝ) 1) : 0 ≤ iccOriginIndicator x := by
  by_cases hx : x = iccOrigin <;> simp [hx, iccOriginIndicator_of_ne]

/-- Upper bound `iccOriginIndicator x ≤ 1` everywhere on `[-1, 1]`. -/
theorem iccOriginIndicator_le_one (x : Icc (-1 : ℝ) 1) : iccOriginIndicator x ≤ 1 := by
  by_cases hx : x = iccOrigin <;> simp [hx, iccOriginIndicator_of_ne]

/-- Openness of `iccPuncturedSet` in `[-1, 1]`. -/
theorem isOpen_iccPuncturedSet : IsOpen iccPuncturedSet := isClosed_singleton.isOpen_compl

/-- Density of `iccPuncturedSet` in `[-1, 1]`. -/
theorem dense_iccPuncturedSet : Dense iccPuncturedSet := by
  rw [Metric.dense_iff]; intro x r hr
  by_cases hx : x = iccOrigin
  · subst hx; let t : ℝ := min (r / 2) 1
    have ht : 0 < t := lt_min (half_pos hr) zero_lt_one
    refine ⟨⟨t, ⟨by linarith, min_le_right _ _⟩⟩, ?_, fun h ↦ by
      linarith [show t = 0 by simpa only [coe_iccOrigin] using congr_arg Subtype.val h]⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simpa only [coe_iccOrigin, sub_zero, abs_of_pos ht] using
      (min_le_left (r / 2) 1).trans_lt (half_lt_self hr)
  · exact ⟨x, Metric.mem_ball_self hr, hx⟩

/-- Upper semicontinuity of `iccOriginIndicator` on `[-1, 1]`. -/
theorem upperSemicontinuous_iccOriginIndicator : UpperSemicontinuous iccOriginIndicator :=
  isClosed_singleton.upperSemicontinuous_indicator zero_le_one

/-- Discontinuity of `iccOriginIndicator` on `[-1, 1]`. -/
theorem not_continuous_iccOriginIndicator : ¬ Continuous iccOriginIndicator := fun hcont ↦ by
  obtain ⟨y, hy_open, hy_punc⟩ := dense_iccPuncturedSet.inter_open_nonempty
    (iccOriginIndicator ⁻¹' Ioi (1 / 2 : ℝ)) (isOpen_Ioi.preimage hcont)
    ⟨iccOrigin, by simp only [mem_preimage, iccOriginIndicator_origin, mem_Ioi]; norm_num⟩
  have hy_gt : (1 / 2 : ℝ) < iccOriginIndicator y := hy_open
  linarith [iccOriginIndicator_of_ne hy_punc]

/-- Evaluation of `uscEnvelope univ iccOriginIndicator` at `iccOrigin` equals `1`. -/
theorem uscEnvelope_univ_iccOriginIndicator_origin :
    uscEnvelope univ iccOriginIndicator iccOrigin = 1 := by
  rw [uscEnvelope_eqOn_of_upperSemicontinuousOn
    ⟨0, by rintro r ⟨x, _, rfl⟩; exact zero_le_iccOriginIndicator x⟩
    ⟨1, by rintro r ⟨x, _, rfl⟩; exact iccOriginIndicator_le_one x⟩
    (upperSemicontinuous_iccOriginIndicator.upperSemicontinuousOn univ) (mem_univ iccOrigin),
    iccOriginIndicator_origin]

/-- Evaluation of `uscEnvelope iccPuncturedSet iccOriginIndicator` at `iccOrigin` equals `0`. -/
theorem uscEnvelope_iccPuncturedSet_iccOriginIndicator_origin :
    uscEnvelope iccPuncturedSet iccOriginIndicator iccOrigin = 0 := by
  rw [uscEnvelope_congr fun _ hx ↦ iccOriginIndicator_of_ne hx,
    uscEnvelope_const_of_dense dense_iccPuncturedSet 0]

/-- Open-dense domain invariance fails on `[-1, 1]` without continuity. -/
theorem uscEnvelope_iccPuncturedSet_ne_uscEnvelope_univ :
    uscEnvelope iccPuncturedSet iccOriginIndicator ≠ uscEnvelope univ iccOriginIndicator :=
  fun hEq ↦ by
    have hval := congr_fun hEq iccOrigin
    rw [uscEnvelope_iccPuncturedSet_iccOriginIndicator_origin,
      uscEnvelope_univ_iccOriginIndicator_origin] at hval; norm_num at hval
end InvarianceCounterexample
