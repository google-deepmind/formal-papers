module

public import PaperLib.Analysis.Sobolev.BesselKernel
public import PaperLib.Analysis.Sobolev.WkpReflexive
public import TauCeti.MeasureTheory.Function.Lp.Duality

import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Higher-Order Sobolev Positive Cones, Non-Normality, and `L^p ↪ W^{-k,p}`

This module builds on `PaperLib.Analysis.Sobolev.WkpReflexive` and
`PaperLib.Analysis.Sobolev.BesselKernel` (both re-exported via `public import`) to establish
the order-theoretic and negative-Sobolev structure of `TauCeti.Wkp` and `TauCeti.Wkp0`:

1. **Canonical pointwise a.e. order and closed positive cones**: `Wkp` and `Wkp0` carry the
   pointwise a.e. order pulled back along `Wkp.value k`, making them ordered real vector spaces
   (`IsOrderedAddMonoid`, `IsOrderedModule ℝ`) with norm-closed positive cones `{u | 0 ≤ u}`.
2. **Generating cone of `W^{k,q}(E)` and non-normality for `k ≥ 1`**: via `TauCeti.besselKernel`,
   every `f ∈ W^{k,q}(E)` (`1 < q < ∞`, `k : ℕ`) writes as `f = f₁ - f₂` with `f₁, f₂ ≥ 0`.
   Conversely, for `k ≥ 1`, `1 ≤ q ≤ ∞`, nonempty open `Ω`, and nontrivial `E`, oscillating test
   functions `χ(x) (1 + cos(n ⟪x - x₀, e⟫))` prove that the positive cone of `W^{k,q}_0(Ω)` and
   `W^{k,q}(Ω)` is not normal.
3. **Canonical embedding `L^p(Ω) →L[ℝ] StrongDual ℝ (Wkp0 μ Ω q k)`**: for Hölder conjugate
   `p, q`, `TauCeti.lpToNegativeSobolev` is contractive, injective, bipositive, and (for
   `1 < q < ∞`) has dense range.

## Main declarations

* `TauCeti.SobolevStage.instPartialOrder`, `TauCeti.Wkp.instPartialOrder`,
  `TauCeti.Wkp.instIsOrderedAddMonoid`, `TauCeti.Wkp.instPosSMulMono`,
  `TauCeti.Wkp.instSMulPosMono`, `TauCeti.Wkp.instIsOrderedModule`,
  `TauCeti.Wkp0.instIsOrderedAddMonoid`, `TauCeti.Wkp0.instPosSMulMono`,
  `TauCeti.Wkp0.instSMulPosMono`, `TauCeti.Wkp0.instIsOrderedModule`,
  `TauCeti.Wkp.isClosed_nonneg`, `TauCeti.Wkp0.isClosed_nonneg`
* `TauCeti.Wkp.exists_sub_nonneg_top`, `TauCeti.Wkp0.exists_oscillating_nonneg_le_tendsto_norm`,
  `TauCeti.Wkp0.not_isNormal_cone`, `TauCeti.Wkp.not_isNormal_cone`
* `TauCeti.lpToNegativeSobolev`, `TauCeti.norm_lpToNegativeSobolev_le`,
  `TauCeti.lpToNegativeSobolev_injective`, `TauCeti.lpToNegativeSobolev_denseRange`,
  `TauCeti.lpToNegativeSobolev_nonneg_iff`

## References

* Flank D. M. Bezerra, Silvia Sastre-Gómez, *Non-autonomous problem for a $2m$-th order
  semilinear nonlocal parabolic equation*, arXiv:2507.20257 (2025) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace TauCeti

/-! ### Canonical pointwise a.e. order and closed positive cones on `Wkp` and `Wkp0` -/

section WkpOrder

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Canonical pointwise a.e. partial order on `(sobolevStage j).Space = W^{j+1,p}(Ω, μ)`. -/
@[instance_reducible, expose] def SobolevStage.instPartialOrder (j : ℕ) :
    PartialOrder (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).Space where
  le u v := Wkp.value (j + 1) u ≤ Wkp.value (j + 1) v
  lt u v := Wkp.value (j + 1) u < Wkp.value (j + 1) v
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := Wkp.ext (j + 1) (le_antisymm h₁ h₂)

attribute [instance] SobolevStage.instPartialOrder

/-- Canonical pointwise a.e. partial order on `W^{k,p}(Ω, μ)` (definitionally `Lp`'s order at
`k = 0`, pulled back along `Wkp.value (j + 1)` at `k = j + 1`). -/
@[instance_reducible, expose] def Wkp.instPartialOrder :
    (k : ℕ) → PartialOrder (Wkp mu Omega p k)
  | 0 => inferInstance
  | j + 1 => SobolevStage.instPartialOrder j

attribute [instance] Wkp.instPartialOrder

/-- Order comparison on `W^{k,p}(Ω, μ)` is order comparison of `L^p` value components. -/
@[simp, grind =]
theorem Wkp.le_iff_value_le :
    ∀ (k : ℕ) {u v : Wkp mu Omega p k}, u ≤ v ↔ Wkp.value k u ≤ Wkp.value k v
  | 0, _, _ => by simp only [Wkp.value_zero]
  | _ + 1, _, _ => Iff.rfl

/-- Nonnegativity on `W^{k,p}(Ω, μ)` is nonnegativity of the `L^p` value component. -/
@[grind =]
theorem Wkp.nonneg_iff_value_nonneg (k : ℕ) {u : Wkp mu Omega p k} :
    0 ≤ u ↔ 0 ≤ Wkp.value k u := by
  rw [Wkp.le_iff_value_le, ← Wkp.valueL_apply, map_zero]

/-- Order comparison on `W^{k,p}(Ω, μ)` expressed almost everywhere on `(Ω, μ)`. -/
theorem Wkp.le_iff_ae (k : ℕ) {u v : Wkp mu Omega p k} :
    u ≤ v ↔ ∀ᵐ x ∂mu.restrict Omega, Wkp.value k u x ≤ Wkp.value k v x := by
  rw [Wkp.le_iff_value_le, ← Lp.coeFn_le]; rfl

/-- Nonnegativity on `W^{k,p}(Ω, μ)` expressed almost everywhere on `(Ω, μ)`. -/
theorem Wkp.nonneg_iff_ae (k : ℕ) {u : Wkp mu Omega p k} :
    0 ≤ u ↔ ∀ᵐ x ∂mu.restrict Omega, 0 ≤ Wkp.value k u x := by
  rw [Wkp.nonneg_iff_value_nonneg, ← Lp.coeFn_nonneg]; rfl

/-- Addition preserves the canonical a.e. order on `(sobolevStage j).Space`. -/
@[instance] theorem SobolevStage.instIsOrderedAddMonoid (j : ℕ) :
    IsOrderedAddMonoid (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).Space where
  add_le_add_left _ _ h c := by
    rw [Wkp.le_iff_value_le (j + 1), Wkp.value_add, Wkp.value_add]
    exact add_le_add_left ((Wkp.le_iff_value_le (j + 1)).mp h) (Wkp.value (j + 1) c)
  add_le_add_right _ _ h c := by
    rw [Wkp.le_iff_value_le (j + 1), Wkp.value_add, Wkp.value_add]
    exact add_le_add_right ((Wkp.le_iff_value_le (j + 1)).mp h) (Wkp.value (j + 1) c)

/-- Addition preserves the canonical a.e. order on `W^{k,p}(Ω, μ)`. -/
@[instance] theorem Wkp.instIsOrderedAddMonoid :
    (k : ℕ) → IsOrderedAddMonoid (Wkp mu Omega p k)
  | 0 => inferInstance
  | j + 1 => SobolevStage.instIsOrderedAddMonoid j

/-- Nonnegative scalar multiplication preserves the a.e. order on `(sobolevStage j).Space`. -/
@[instance] theorem SobolevStage.instPosSMulMono (j : ℕ) :
    PosSMulMono ℝ (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).Space where
  smul_le_smul_of_nonneg_left c hc _ _ h := by
    rw [Wkp.le_iff_value_le (j + 1), Wkp.value_smul, Wkp.value_smul]
    exact smul_le_smul_of_nonneg_left ((Wkp.le_iff_value_le (j + 1)).mp h) hc

/-- Nonnegative scalar multiplication preserves the canonical a.e. order on `W^{k,p}(Ω, μ)`. -/
@[instance] theorem Wkp.instPosSMulMono : (k : ℕ) → PosSMulMono ℝ (Wkp mu Omega p k)
  | 0 => inferInstance
  | j + 1 => SobolevStage.instPosSMulMono j

/-- Scalar multiplication of a nonnegative element is monotone on `(sobolevStage j).Space`. -/
@[instance] theorem SobolevStage.instSMulPosMono (j : ℕ) :
    SMulPosMono ℝ (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).Space where
  smul_le_smul_of_nonneg_right u hu c d hcd := by
    rw [Wkp.le_iff_value_le (j + 1), Wkp.value_smul, Wkp.value_smul]
    exact smul_le_smul_of_nonneg_right hcd ((Wkp.nonneg_iff_value_nonneg (j + 1)).mp hu)

/-- Scalar multiplication of a nonnegative `W^{k,p}(Ω, μ)` element is monotone in the scalar. -/
@[instance] theorem Wkp.instSMulPosMono : (k : ℕ) → SMulPosMono ℝ (Wkp mu Omega p k)
  | 0 => inferInstance
  | j + 1 => SobolevStage.instSMulPosMono j

/-- `(sobolevStage j).Space` is an ordered real vector space. -/
@[instance] theorem SobolevStage.instIsOrderedModule (j : ℕ) :
    IsOrderedModule ℝ (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).Space where

/-- `W^{k,p}(Ω, μ)` is an ordered real vector space under the canonical pointwise a.e. order. -/
@[instance] theorem Wkp.instIsOrderedModule : (k : ℕ) → IsOrderedModule ℝ (Wkp mu Omega p k)
  | 0 => inferInstance
  | j + 1 => SobolevStage.instIsOrderedModule j

/-- Order comparison on `W^{k,p}_0(Ω, μ)` is inherited from `W^{k,p}(Ω, μ)`. -/
@[grind =]
theorem Wkp0.le_iff_coe_le (k : ℕ) {u v : Wkp0 mu Omega p k} :
    u ≤ v ↔ (u : Wkp mu Omega p k) ≤ (v : Wkp mu Omega p k) :=
  Iff.rfl

/-- Order comparison on `W^{k,p}_0(Ω, μ)` is order comparison of `L^p` value components. -/
theorem Wkp0.le_iff_value_le (k : ℕ) {u v : Wkp0 mu Omega p k} :
    u ≤ v ↔ Wkp.value k (u : Wkp mu Omega p k) ≤ Wkp.value k (v : Wkp mu Omega p k) :=
  Wkp.le_iff_value_le k

/-- Nonnegativity on `W^{k,p}_0(Ω, μ)` is nonnegativity of the `L^p` value component. -/
@[grind =]
theorem Wkp0.nonneg_iff_value_nonneg (k : ℕ) {u : Wkp0 mu Omega p k} :
    0 ≤ u ↔ 0 ≤ Wkp.value k (u : Wkp mu Omega p k) :=
  Wkp.nonneg_iff_value_nonneg k

/-- Nonnegativity on `W^{k,p}_0(Ω, μ)` expressed almost everywhere on `(Ω, μ)`. -/
theorem Wkp0.nonneg_iff_ae (k : ℕ) {u : Wkp0 mu Omega p k} :
    0 ≤ u ↔ ∀ᵐ x ∂mu.restrict Omega, 0 ≤ Wkp.value k (u : Wkp mu Omega p k) x :=
  Wkp.nonneg_iff_ae k

/-- Addition preserves the canonical a.e. order on `W^{k,p}_0(Ω, μ)`. -/
instance Wkp0.instIsOrderedAddMonoid (k : ℕ) : IsOrderedAddMonoid (Wkp0 mu Omega p k) where
  add_le_add_left u v h c := by
    rw [Wkp0.le_iff_coe_le, Submodule.coe_add, Submodule.coe_add]
    exact add_le_add_left (show (u : Wkp mu Omega p k) ≤ v from h) (c : Wkp mu Omega p k)
  add_le_add_right u v h c := by
    rw [Wkp0.le_iff_coe_le, Submodule.coe_add, Submodule.coe_add]
    exact add_le_add_right (show (u : Wkp mu Omega p k) ≤ v from h) (c : Wkp mu Omega p k)

/-- Nonnegative scalar multiplication preserves the canonical a.e. order on `W^{k,p}_0(Ω, μ)`. -/
instance Wkp0.instPosSMulMono (k : ℕ) : PosSMulMono ℝ (Wkp0 mu Omega p k) where
  smul_le_smul_of_nonneg_left c hc u v h := by
    rw [Wkp0.le_iff_coe_le, Submodule.coe_smul, Submodule.coe_smul]
    exact smul_le_smul_of_nonneg_left (show (u : Wkp mu Omega p k) ≤ v from h) hc

/-- Scalar multiplication of a nonnegative `W^{k,p}_0(Ω, μ)` element is monotone in the scalar. -/
instance Wkp0.instSMulPosMono (k : ℕ) : SMulPosMono ℝ (Wkp0 mu Omega p k) where
  smul_le_smul_of_nonneg_right u hu c d hcd := by
    rw [Wkp0.le_iff_coe_le, Submodule.coe_smul, Submodule.coe_smul]
    exact smul_le_smul_of_nonneg_right hcd (show (0 : Wkp mu Omega p k) ≤ u from hu)

/-- `W^{k,p}_0(Ω, μ)` is an ordered real vector space under the canonical pointwise a.e. order. -/
instance Wkp0.instIsOrderedModule (k : ℕ) : IsOrderedModule ℝ (Wkp0 mu Omega p k) where

/-- The positive cone `{u : W^{k,p}(Ω, μ) | 0 ≤ u}` is norm-closed. -/
theorem Wkp.isClosed_nonneg (k : ℕ) : IsClosed {u : Wkp mu Omega p k | 0 ≤ u} := by
  have heq : {u : Wkp mu Omega p k | 0 ≤ u} =
      Wkp.valueL k ⁻¹' Ici (0 : Lp ℝ p (mu.restrict Omega)) := by
    ext u; simp only [mem_ofPred_eq, mem_preimage, mem_Ici, Wkp.valueL_apply]
    exact Wkp.nonneg_iff_value_nonneg k
  exact heq ▸ isClosed_Ici.preimage (Wkp.valueL k).continuous

/-- The positive cone `{u : W^{k,p}_0(Ω, μ) | 0 ≤ u}` is norm-closed. -/
theorem Wkp0.isClosed_nonneg (k : ℕ) : IsClosed {u : Wkp0 mu Omega p k | 0 ≤ u} :=
  (Wkp.isClosed_nonneg (mu := mu) (Omega := Omega) (p := p) k).preimage continuous_subtypeVal

end WkpOrder

/-! ### Generating cone and non-normality of `W^{k,q}` -/

section GeneratingAndNonNormal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma lp_eq_posPart_sub_negPart {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} (g : Lp ℝ q μ) : g = (g ⊔ 0) - ((-g) ⊔ 0) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (g ⊔ 0) ((-g) ⊔ 0), Lp.coeFn_sup g 0, Lp.coeFn_sup (-g) 0,
    Lp.coeFn_neg g, Lp.coeFn_zero ℝ q μ] with x hsub h1 h2 hneg h0
  rw [hsub, Pi.sub_apply, h1, h2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0,
    Pi.zero_apply]
  rcases le_total (g x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring

/-- **Generating positive cone of whole-space Sobolev spaces.** For `1 < q < ∞` and every order
`k : ℕ`, every `f ∈ W^{k,q}(E)` decomposes as `f = f₁ - f₂` with `f₁, f₂ ∈ W^{k,q}(E)` and
`0 ≤ f₁`, `0 ≤ f₂`. -/
theorem Wkp.exists_sub_nonneg_top {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤)
    (k : ℕ) (f : Wkp (volume : Measure E) ⊤ q k) :
    ∃ f₁ f₂ : Wkp (volume : Measure E) ⊤ q k, 0 ≤ f₁ ∧ 0 ≤ f₂ ∧ f = f₁ - f₂ := by
  cases k with
  | zero =>
    let f₀ : Lp ℝ q ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := f
    exact ⟨f₀ ⊔ 0, (-f₀) ⊔ 0, le_sup_right, le_sup_right, lp_eq_posPart_sub_negPart f₀⟩
  | succ k =>
    obtain ⟨g, hg⟩ := exists_convolutionLp_besselKernel_eq_value hq hq_top (Nat.succ_pos k) f
    let g₁ : Lp ℝ q (volume : Measure E) := g ⊔ 0
    let g₂ : Lp ℝ q (volume : Measure E) := (-g) ⊔ 0
    obtain ⟨f₁, hf₁⟩ :=
      exists_wkp_value_eq_convolutionLp_besselKernel hq hq_top (Nat.succ_pos k) g₁
    obtain ⟨f₂, hf₂⟩ :=
      exists_wkp_value_eq_convolutionLp_besselKernel hq hq_top (Nat.succ_pos k) g₂
    have hnonneg_of : ∀ (w : Wkp (volume : Measure E) ⊤ q (k + 1))
        (u : Lp ℝ q (volume : Measure E)), 0 ≤ u → (Wkp.value (k + 1) w : E → ℝ) =ᵐ[volume]
          convolutionLp hq_top (besselKernel ((k + 1 : ℕ) : ℝ)) volume u → 0 ≤ w := by
      intro w u hu hw
      rw [Wkp.nonneg_iff_ae]
      have hconv := (Lp.coeFn_nonneg _).mpr
        (convolutionLp_besselKernel_nonneg (Nat.cast_pos.mpr (Nat.succ_pos k)) hq_top hu)
      filter_upwards [ae_restrict_of_ae hw, ae_restrict_of_ae hconv] with x h1 h2
      rw [h1]; exact h2
    refine ⟨f₁, f₂, hnonneg_of f₁ g₁ le_sup_right hf₁, hnonneg_of f₂ g₂ le_sup_right hf₂, ?_⟩
    apply Wkp.ext (k + 1); apply Lp.ext
    have hlin : convolutionLp hq_top (besselKernel ((k + 1 : ℕ) : ℝ)) volume g =
        convolutionLp hq_top (besselKernel ((k + 1 : ℕ) : ℝ)) volume g₁ -
          convolutionLp hq_top (besselKernel ((k + 1 : ℕ) : ℝ)) volume g₂ := by
      rw [← map_sub, ← lp_eq_posPart_sub_negPart g]
    have hval_sub : Wkp.value (k + 1) (f₁ - f₂) =
        Wkp.value (k + 1) f₁ - Wkp.value (k + 1) f₂ := by
      rw [← Wkp.valueL_apply, ← Wkp.valueL_apply, ← Wkp.valueL_apply, map_sub]
    rw [hval_sub]
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_of_ae hf₁, ae_restrict_of_ae hf₂,
      Lp.coeFn_sub (Wkp.value (k + 1) f₁) (Wkp.value (k + 1) f₂),
      ae_restrict_of_ae (Lp.coeFn_sub
        (convolutionLp hq_top (besselKernel ((k + 1 : ℕ) : ℝ)) volume g₁)
        (convolutionLp hq_top (besselKernel ((k + 1 : ℕ) : ℝ)) volume g₂))]
      with x hxg h1 h2 hsub1 hsub2
    rw [hsub1, Pi.sub_apply, h1, h2, ← hxg, hlin, hsub2, Pi.sub_apply]

private lemma measure_Ioo_abs_sin_ge_half {r : ℝ} (hr : 0 < r) {n : ℕ}
    (hn : 2 ≤ (n : ℝ) * r) :
    ENNReal.ofReal (r / 8) ≤
      volume {t : ℝ | t ∈ Ioo 0 r ∧ (1 / 2 : ℝ) ≤ |Real.sin (n * t)|} := by
  have hn_pos : (0 : ℝ) < n := by nlinarith
  let s : Set ℝ := {t : ℝ | t ∈ Ioo 0 r ∧ (1 / 2 : ℝ) ≤ |Real.sin (n * t)|}
  have hs_meas : MeasurableSet s :=
    measurableSet_Ioo.inter (measurableSet_le measurable_const
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.measurable))
  have hs_sub : s ⊆ Ioo 0 r := fun _ ht ↦ ht.1
  have hs_fin : volume s < ⊤ :=
    (measure_mono hs_sub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  let F : ℝ → ℝ := fun t ↦ t / 2 - Real.sin (2 * n * t) / (4 * n)
  have hderiv : ∀ t ∈ uIcc 0 r, HasDerivAt F ((Real.sin (n * t)) ^ 2) t := fun t _ ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * n * x) / (4 * n))
        (Real.cos (2 * n * t) * (2 * n * 1) / (4 * n)) t :=
      ((Real.hasDerivAt_sin (2 * n * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * (n : ℝ)))).div_const (4 * n)
    refine (((hasDerivAt_id t).div_const 2).sub h2).congr_deriv ?_
    have hcos : Real.cos (2 * n * t) = 1 - 2 * (Real.sin (n * t)) ^ 2 := by
      have := Real.cos_two_mul' (n * t)
      have hsq := Real.sin_sq_add_cos_sq (n * t)
      rw [show 2 * (n : ℝ) * t = 2 * (n * t) by ring]; linarith
    rw [hcos]; field_simp [hn_pos.ne']; ring
  have hint_ge : 3 * r / 8 ≤ ∫ t in Ioo 0 r, (Real.sin (n * t)) ^ 2 := by
    have hcont : Continuous fun t : ℝ ↦ (Real.sin (n * t)) ^ 2 := by fun_prop
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 r)]
    simp only [F, mul_zero, Real.sin_zero, zero_div, sub_zero]
    have hsin : Real.sin (2 * n * r) / (4 * n) ≤ 1 / (4 * n) :=
      div_le_div_of_nonneg_right (Real.sin_le_one _) (by positivity)
    have hnr : 1 / (4 * (n : ℝ)) ≤ r / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hfinIoo : volume (Ioo (0 : ℝ) r) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hle : ∫ t in Ioo 0 r, (Real.sin (n * t)) ^ 2 ≤
      ∫ t in Ioo 0 r, ((1 / 4 : ℝ) + s.indicator (fun _ ↦ (1 : ℝ)) t) := by
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      ((integrableOn_const hfinIoo).add ((integrableOn_const hfinIoo).indicator hs_meas))
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    dsimp only
    by_cases hts : t ∈ s
    · rw [indicator_of_mem hts]; linarith [Real.sin_sq_le_one (n * t)]
    · rw [indicator_of_notMem hts, add_zero]
      have hlt : |Real.sin (n * t)| < 1 / 2 := not_le.mp fun hge ↦ hts ⟨ht, hge⟩
      have hsq : (Real.sin (n * t)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        sq_abs (Real.sin (n * t)) ▸ pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      linarith
  have hrhs : ∫ t in Ioo 0 r, ((1 / 4 : ℝ) + s.indicator (fun _ ↦ (1 : ℝ)) t) =
      r / 4 + (volume s).toReal := by
    rw [integral_add (integrableOn_const hfinIoo)
        ((integrableOn_const hfinIoo).indicator hs_meas),
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hr.le, integral_indicator hs_meas, Measure.restrict_restrict hs_meas,
      inter_eq_self_of_subset_left hs_sub, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
    ring
  rw [hrhs] at hle
  calc ENNReal.ofReal (r / 8) ≤ ENNReal.ofReal (volume s).toReal :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = volume s := ENNReal.ofReal_toReal hs_fin.ne

private lemma measure_ball_abs_sin_ge_half [Nontrivial E] (x₀ : E) {R : ℝ} (hR : 0 < R) :
    let d := Module.finrank ℝ E
    let r : ℝ := R / (8 * Real.sqrt d)
    let e : E := stdOrthonormalBasis ℝ E ⟨0, Module.finrank_pos⟩
    ∀ n : ℕ, 2 ≤ (n : ℝ) * r →
      ENNReal.ofReal (r / 8) * (ENNReal.ofReal r) ^ (d - 1) ≤
        volume {x : E | x ∈ Metric.ball x₀ (R / 4) ∧
          (1 / 2 : ℝ) ≤ |Real.sin (n * ⟪x - x₀, e⟫_ℝ)|} := by
  intro d r e n hn
  have hd : 0 < d := Module.finrank_pos
  have hr : 0 < r := by positivity
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin d := ⟨0, hd⟩
  let S : Set E :=
    {x : E | x ∈ Metric.ball x₀ (R / 4) ∧ (1 / 2 : ℝ) ≤ |Real.sin (n * ⟪x - x₀, e⟫_ℝ)|}
  have hS_meas : MeasurableSet S :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_le measurable_const
      ((Real.continuous_sin.comp (continuous_const.mul
        ((continuous_id.sub continuous_const).inner continuous_const))).abs.measurable))
  let A : Set ℝ := {t : ℝ | t ∈ Ioo 0 r ∧ (1 / 2 : ℝ) ≤ |Real.sin (n * t)|}
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ if i = i₀ then A else Ioo 0 r
  have hQ_sub : (fun y : Fin d → ℝ ↦ x₀ + b.repr.symm (WithLp.toLp 2 y)) '' Q ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_coord : ∀ i, y i ∈ Ioo 0 r := fun i ↦ by
      have hi := hy i (mem_univ i); dsimp only at hi
      by_cases h : i = i₀
      · subst h; simp only [↓reduceIte] at hi; exact hi.1
      · simp only [h, ↓reduceIte] at hi; exact hi
    have hdist : ‖b.repr.symm (WithLp.toLp 2 y)‖ < R / 4 := by
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin d, ‖y i‖ ^ 2 ≤ d * r ^ 2 := by
        calc ∑ i : Fin d, ‖y i‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [Real.norm_of_nonneg (hy_coord i).1.le]
                exact pow_le_pow_left₀ (hy_coord i).1.le (hy_coord i).2.le 2
          _ = d * r ^ 2 := by simp [d]
      calc Real.sqrt (∑ i : Fin d, ‖y i‖ ^ 2) ≤ Real.sqrt (d * r ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt d * r := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr.le]
        _ = R / 8 := by dsimp only [r]; field_simp [Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hd)]
        _ < R / 4 := by linarith
    refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hdist, ?_⟩
    have hinner_eq : ⟪x₀ + b.repr.symm (WithLp.toLp 2 y) - x₀, e⟫_ℝ = y i₀ := by
      rw [add_sub_cancel_left]
      simpa [e, b, i₀, EuclideanSpace.inner_single_right] using
        (b.repr.inner_map_map (b.repr.symm (WithLp.toLp 2 y)) (b i₀)).symm
    rw [hinner_eq]
    have hi0 := hy i₀ (mem_univ i₀); dsimp only at hi0; simp only [↓reduceIte] at hi0; exact hi0.2
  have hmp : MeasurePreserving (fun y : Fin d → ℝ ↦ x₀ + b.repr.symm (WithLp.toLp 2 y))
      volume volume :=
    (measurePreserving_add_left volume x₀).comp
      (b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin d)))
  have hvol_Q : volume Q = volume A * (ENNReal.ofReal r) ^ (d - 1) := by
    rw [volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [ite_true]
    congr 1
    have hrest : ∀ i ∈ Finset.univ.erase i₀,
        volume (if i = i₀ then A else Ioo 0 r) = ENNReal.ofReal r := fun i hi ↦ by
      simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, Real.volume_Ioo, sub_zero]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  calc ENNReal.ofReal (r / 8) * (ENNReal.ofReal r) ^ (d - 1)
      ≤ volume A * (ENNReal.ofReal r) ^ (d - 1) := by
        gcongr; exact measure_Ioo_abs_sin_ge_half hr hn
    _ = volume Q := hvol_Q.symm
    _ ≤ volume ((fun y : Fin d → ℝ ↦ x₀ + b.repr.symm (WithLp.toLp 2 y)) ⁻¹' S) :=
        measure_mono (Set.image_subset_iff.mp hQ_sub)
    _ = volume S := hmp.measure_preimage hS_meas.nullMeasurableSet

private lemma eLpNorm_ge_mul_rpow_of_norm_ge_on {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : α → F}
    (hf : AEStronglyMeasurable f μ) {S : Set α} (hS : MeasurableSet S) {a : ℝ} {c : ℝ≥0∞}
    (hc_pos : 0 < c) (hc : c ≤ μ S) (hpt : ∀ x ∈ S, a ≤ ‖f x‖) :
    ENNReal.ofReal a * c ^ q.toReal⁻¹ ≤ eLpNorm f q μ := by
  by_cases hqt : q = ⊤
  · subst hqt
    rw [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, mul_one, eLpNorm_exponent_top hf]
    by_contra hlt; push Not at hlt
    have hae : ∀ᵐ x ∂μ, ‖f x‖ₑ < ENNReal.ofReal a :=
      (ae_le_eLpNormEssSup (f := f) (μ := μ)).mono fun x hx ↦ hx.trans_lt hlt
    have hzero : μ S = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq, not_lt, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hpt x hx)
    exact hc_pos.ne' (le_antisymm (hc.trans_eq hzero) zero_le)
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hf, one_div]
    have hlint : (ENNReal.ofReal a) ^ q.toReal * c ≤ ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂μ := by
      calc (ENNReal.ofReal a) ^ q.toReal * c
          ≤ (ENNReal.ofReal a) ^ q.toReal * μ S := by gcongr
        _ = ∫⁻ _ in S, (ENNReal.ofReal a) ^ q.toReal ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in S, ‖f x‖ₑ ^ q.toReal ∂μ :=
            setLIntegral_mono' hS fun x hx ↦ by
              gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt x hx)
        _ ≤ ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂μ := setLIntegral_le_lintegral _ _
    calc ENNReal.ofReal a * c ^ q.toReal⁻¹
        = ((ENNReal.ofReal a) ^ q.toReal * c) ^ q.toReal⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_rpow_inv hqr.ne']
      _ ≤ (∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂μ) ^ q.toReal⁻¹ :=
          ENNReal.rpow_le_rpow hlint (by positivity)

/-- **Non-normality of the positive cone in `W^{k,q}_0(Ω)`** (`k ≥ 1`, `1 ≤ q ≤ ∞`, nonempty open
`Ω`, nontrivial `E`): there exist a fixed nonnegative `v ∈ W^{k,q}_0(Ω)` and a sequence
`u_n ∈ W^{k,q}_0(Ω)` with `0 ≤ u_n ≤ v` whose `W^{k,q}` norms tend to `∞`. -/
theorem Wkp0.exists_oscillating_nonneg_le_tendsto_norm [Nontrivial E]
    {Omega : Opens E} (hΩ : (Omega : Set E).Nonempty)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {k : ℕ} (hk : 1 ≤ k) :
    ∃ v : Wkp0 volume Omega q k, 0 ≤ v ∧
      ∃ u : ℕ → Wkp0 volume Omega q k,
        (∀ n, 0 ≤ u n ∧ u n ≤ v) ∧ Tendsto (fun n ↦ ‖u n‖) atTop atTop := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp Omega.isOpen x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hχ_supp : tsupport (χ : E → ℝ) ⊆ Omega :=
    χ.tsupport_eq.symm ▸
      (Metric.closedBall_subset_ball (show χ.rOut < R by dsimp only [χ]; linarith)).trans hball
  let χ_test : 𝓓(Omega, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ_supp⟩
  let d := Module.finrank ℝ E
  let e : E := stdOrthonormalBasis ℝ E ⟨0, Module.finrank_pos⟩
  have he_norm : ‖e‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, Module.finrank_pos⟩
  let φ : ℕ → 𝓓(Omega, ℝ) := fun n ↦
    { toFun := fun x ↦ χ x * (1 + Real.cos (n * ⟪x - x₀, e⟫_ℝ))
      contDiff' := χ.contDiff.mul (contDiff_const.add (Real.contDiff_cos.comp
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const))))
      hasCompactSupport' := χ.hasCompactSupport.mul_right
      tsupport_subset' :=
        (tsupport_mul_subset_left (f := (χ : E → ℝ))
          (g := fun x ↦ 1 + Real.cos (n * ⟪x - x₀, e⟫_ℝ))).trans hχ_supp }
  let v : Wkp0 volume Omega q k :=
    Wkp0.ofTestFunctionₗ (mu := volume) (p := q) k ((2 : ℝ) • χ_test)
  let u : ℕ → Wkp0 volume Omega q k := fun n ↦
    Wkp0.ofTestFunctionₗ (mu := volume) (p := q) k (φ n)
  have hv_nonneg : 0 ≤ v := by
    rw [Wkp0.nonneg_iff_ae]
    filter_upwards [testFunctionLp_apply_ae (mu := volume) q ((2 : ℝ) • χ_test)] with x hx
    rw [Wkp0.coe_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ, hx]
    exact mul_nonneg zero_le_two (χ.nonneg' x)
  have hu_bounds : ∀ n, 0 ≤ u n ∧ u n ≤ v := fun n ↦ by
    refine ⟨?_, ?_⟩
    · rw [Wkp0.nonneg_iff_ae]
      filter_upwards [testFunctionLp_apply_ae (mu := volume) q (φ n)] with x hx
      rw [Wkp0.coe_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ, hx]
      exact mul_nonneg (χ.nonneg' x) (by linarith [Real.neg_one_le_cos (n * ⟪x - x₀, e⟫_ℝ)])
    · rw [Wkp0.le_iff_value_le, ← Lp.coeFn_le]
      filter_upwards [testFunctionLp_apply_ae (mu := volume) q (φ n),
        testFunctionLp_apply_ae (mu := volume) q ((2 : ℝ) • χ_test)] with x h1 h2
      rw [Wkp0.coe_ofTestFunctionₗ, Wkp0.coe_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ,
        Wkp.value_ofTestFunctionₗ, h1, h2]
      change χ x * (1 + Real.cos (n * ⟪x - x₀, e⟫_ℝ)) ≤ 2 * χ x
      nlinarith [χ.nonneg' x, Real.cos_le_one (n * ⟪x - x₀, e⟫_ℝ)]
  refine ⟨v, hv_nonneg, u, hu_bounds, ?_⟩
  let r : ℝ := R / (8 * Real.sqrt d)
  have hd : 0 < d := Module.finrank_pos
  have hr : 0 < r := by positivity
  let S : ℕ → Set E := fun n ↦
    {x : E | x ∈ Metric.ball x₀ (R / 4) ∧ (1 / 2 : ℝ) ≤ |Real.sin (n * ⟪x - x₀, e⟫_ℝ)|}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    Metric.isOpen_ball.measurableSet.inter (measurableSet_le measurable_const
      ((Real.continuous_sin.comp (continuous_const.mul
        ((continuous_id.sub continuous_const).inner continuous_const))).abs.measurable))
  let c : ℝ≥0∞ := ENNReal.ofReal (r / 8) * (ENNReal.ofReal r) ^ (d - 1)
  have hc_pos : 0 < c :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hr) _).ne'
  have hc_ne_top : c ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hnorm_ge : ∀ n : ℕ, 2 ≤ (n : ℝ) * r →
      (n : ℝ) / 2 * (c ^ q.toReal⁻¹).toReal ≤ ‖u n‖ := by
    intro n hn
    have hlp : lpNorm (iteratedFDeriv ℝ 1 (φ n : E → ℝ)) q (volume.restrict Omega) ≤ ‖u n‖ := by
      have hu_eq : (Wkp.value k (u n : Wkp volume Omega q k) : E → ℝ) =ᵐ[volume.restrict Omega]
          (φ n : E → ℝ) := by
        rw [Wkp0.coe_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]
        exact testFunctionLp_apply_ae (mu := volume) q (φ n)
      exact Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k (u n : Wkp volume Omega q k)
        ((φ n).contDiff.of_le (by simp)).contDiffOn hu_eq 1 hk
    have hpt : ∀ x ∈ S n, (n : ℝ) / 2 ≤ ‖iteratedFDeriv ℝ 1 (φ n : E → ℝ) x‖ := by
      intro x hx
      have hev : (φ n : E → ℝ) =ᶠ[𝓝 x] fun y ↦ 1 + Real.cos (n * ⟪y - x₀, e⟫_ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx.1] with y hy
        change χ y * (1 + Real.cos (n * ⟪y - x₀, e⟫_ℝ)) = _
        rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
      have hd1 : HasFDerivAt (fun y : E ↦ 1 + Real.cos (n * ⟪y - x₀, e⟫_ℝ))
          ((-Real.sin (n * ⟪x - x₀, e⟫_ℝ) * n) • innerSL ℝ e) x := by
        have hlin : HasFDerivAt (fun y : E ↦ (n : ℝ) * ⟪y - x₀, e⟫_ℝ)
            ((n : ℝ) • innerSL ℝ e) x := by
          simpa [real_inner_comm] using ((innerSL ℝ e).hasFDerivAt.comp x
            ((hasFDerivAt_id x).sub_const x₀)).const_mul (n : ℝ)
        simpa [smul_smul, mul_comm] using
          ((Real.hasDerivAt_cos _).comp_hasFDerivAt x hlin).const_add 1
      rw [norm_iteratedFDeriv_one, (hd1.congr_of_eventuallyEq hev).fderiv]
      have hle := ContinuousLinearMap.le_opNorm
        (((-Real.sin (n * ⟪x - x₀, e⟫_ℝ) * n) • innerSL ℝ e)) e
      have hn0 : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
      rw [he_norm, mul_one, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, he_norm, one_pow, smul_eq_mul, mul_one, Real.norm_eq_abs,
        abs_mul, abs_neg, hn0] at hle
      nlinarith [hx.2]
    have hS_sub_Ω : S n ⊆ Omega := fun _ hx ↦ hball (Metric.ball_subset_ball (by linarith) hx.1)
    have hvol_restrict : c ≤ volume.restrict Omega (S n) := by
      rw [Measure.restrict_apply (hS_meas n), inter_eq_self_of_subset_left hS_sub_Ω]
      exact measure_ball_abs_sin_ge_half x₀ hR n hn
    have hel_le := eLpNorm_ge_mul_rpow_of_norm_ge_on (q := q)
      ((φ n).contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (hS_meas n) hc_pos hvol_restrict hpt
    have hfin : eLpNorm (iteratedFDeriv ℝ 1 (φ n : E → ℝ)) q (volume.restrict Omega) ≠ ⊤ :=
      (((φ n).contDiff.continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport
        ((φ n).hasCompactSupport.iteratedFDeriv 1)).eLpNorm_ne_top
    calc (n : ℝ) / 2 * (c ^ q.toReal⁻¹).toReal
        = (ENNReal.ofReal ((n : ℝ) / 2) * c ^ q.toReal⁻¹).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      _ ≤ lpNorm (iteratedFDeriv ℝ 1 (φ n : E → ℝ)) q (volume.restrict Omega) :=
          ENNReal.toReal_mono hfin hel_le
      _ ≤ ‖u n‖ := hlp
  have hc_pow_pos : 0 < (c ^ q.toReal⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.rpow_pos hc_pos hc_ne_top).ne'
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hc_ne_top).ne
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_natCast_atTop_atTop.atTop_div_const two_pos).atTop_mul_const hc_pow_pos)
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 / r))] with n hn
  exact hnorm_ge n ((div_le_iff₀ hr).mp ((Nat.le_ceil (2 / r)).trans (Nat.cast_le.mpr hn)))

/-- For `k ≥ 1`, `1 ≤ q ≤ ∞`, nonempty open `Ω`, and nontrivial `E`, the positive cone of
`W^{k,q}_0(Ω)` is not normal: no constant `C` bounds `‖u‖ ≤ C ‖v‖` for all `0 ≤ u ≤ v`. -/
theorem Wkp0.not_isNormal_cone [Nontrivial E] {Omega : Opens E} (hΩ : (Omega : Set E).Nonempty)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    ∃ u v : Wkp0 volume Omega q k, 0 ≤ u ∧ u ≤ v ∧ C * ‖v‖ < ‖u‖ := by
  obtain ⟨v, _, u, huv, htend⟩ := Wkp0.exists_oscillating_nonneg_le_tendsto_norm (q := q) hΩ hk
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp htend (C * ‖v‖ + 1)).exists
  exact ⟨u n, v, (huv n).1, (huv n).2, by linarith⟩

/-- For `k ≥ 1`, `1 ≤ q ≤ ∞`, nonempty open `Ω`, and nontrivial `E`, the positive cone of
`W^{k,q}(Ω)` is not normal: no constant `C` bounds `‖u‖ ≤ C ‖v‖` for all `0 ≤ u ≤ v`. -/
theorem Wkp.not_isNormal_cone [Nontrivial E] {Omega : Opens E} (hΩ : (Omega : Set E).Nonempty)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    ∃ u v : Wkp volume Omega q k, 0 ≤ u ∧ u ≤ v ∧ C * ‖v‖ < ‖u‖ := by
  obtain ⟨u, v, hu, huv, hnorm⟩ := Wkp0.not_isNormal_cone (q := q) hΩ hk C
  exact ⟨(u : Wkp volume Omega q k), (v : Wkp volume Omega q k), hu, huv, hnorm⟩

end GeneratingAndNonNormal

/-! ### Canonical `L^p(Ω) →L[ℝ] (W^{k,q}_0(Ω))^*` embedding -/

section NegativeSobolevEmbedding

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Canonical continuous linear embedding `L^p(Ω, μ) →L[ℝ] StrongDual ℝ (W^{k,q}_0(Ω, μ))`
sending `f` to `u ↦ ∫_Ω f(x) u(x) dμ(x)` for Hölder conjugate exponents `p, q`. -/
def lpToNegativeSobolev (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (k : ℕ) :
    Lp ℝ p (mu.restrict Omega) →L[ℝ] StrongDual ℝ (Wkp0 mu Omega q k) :=
  (((Wkp.valueL (mu := mu) (Omega := Omega) (p := q) k).comp
      (wkp0Submodule mu Omega q k).toSubmodule.subtypeL).precomp ℝ).comp
    (Lp.toDual ℝ (mu.restrict Omega) p q).toContinuousLinearMap

/-- Explicit composition formula for `TauCeti.lpToNegativeSobolev`. -/
theorem lpToNegativeSobolev_def (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (k : ℕ) :
    lpToNegativeSobolev mu Omega p q k =
      (((Wkp.valueL (mu := mu) (Omega := Omega) (p := q) k).comp
          (wkp0Submodule mu Omega q k).toSubmodule.subtypeL).precomp ℝ).comp
        (Lp.toDual ℝ (mu.restrict Omega) p q).toContinuousLinearMap := by
  rfl

/-- Integral evaluation formula for `TauCeti.lpToNegativeSobolev`. -/
@[simp, grind =]
theorem lpToNegativeSobolev_apply {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (k : ℕ)
    (f : Lp ℝ p (mu.restrict Omega)) (u : Wkp0 mu Omega q k) :
    lpToNegativeSobolev mu Omega p q k f u =
      ∫ x in Omega, f x * Wkp.value k (u : Wkp mu Omega q k) x ∂mu := by
  simp [lpToNegativeSobolev_def]

/-- Evaluation of `lpToNegativeSobolev` on an embedded test function `φ ∈ C_c^∞(Ω)`. -/
theorem lpToNegativeSobolev_apply_ofTestFunctionₗ {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (k : ℕ) (f : Lp ℝ p (mu.restrict Omega)) (φ : 𝓓(Omega, ℝ)) :
    lpToNegativeSobolev mu Omega p q k f (Wkp0.ofTestFunctionₗ (mu := mu) (p := q) k φ) =
      ∫ x in Omega, f x * φ x ∂mu := by
  rw [lpToNegativeSobolev_apply, Wkp0.coe_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]
  refine integral_congr_ae ?_
  filter_upwards [testFunctionLp_apply_ae (mu := mu) q φ] with x hx
  rw [hx]

/-- `lpToNegativeSobolev` is contractive: `‖lpToNegativeSobolev f‖ ≤ ‖f‖`. -/
theorem norm_lpToNegativeSobolev_le {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (k : ℕ)
    (f : Lp ℝ p (mu.restrict Omega)) :
    ‖lpToNegativeSobolev mu Omega p q k f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u ↦ ?_
  have hval : lpToNegativeSobolev mu Omega p q k f u =
      Lp.toDual ℝ (mu.restrict Omega) p q f (Wkp.value k (u : Wkp mu Omega q k)) := by
    simp [lpToNegativeSobolev_def]
  rw [hval]
  calc ‖Lp.toDual ℝ (mu.restrict Omega) p q f (Wkp.value k (u : Wkp mu Omega q k))‖
      ≤ ‖Lp.toDual ℝ (mu.restrict Omega) p q f‖ * ‖Wkp.value k (u : Wkp mu Omega q k)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖f‖ * ‖Wkp.value k (u : Wkp mu Omega q k)‖ := by rw [LinearIsometry.norm_map]
    _ ≤ ‖f‖ * ‖u‖ := mul_le_mul_of_nonneg_left (Wkp.norm_value_le k _) (norm_nonneg f)

/-- Operator norm bound `‖lpToNegativeSobolev‖ ≤ 1`. -/
theorem norm_lpToNegativeSobolev_op_le {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (k : ℕ) :
    ‖lpToNegativeSobolev mu Omega p q k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_lpToNegativeSobolev_le k f

/-- `lpToNegativeSobolev` is injective: `f ∈ L^p(Ω, μ)` is uniquely determined by its pairing
against all `W^{k,q}_0(Ω, μ)` functions. -/
theorem lpToNegativeSobolev_injective {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (k : ℕ) :
    Function.Injective (lpToNegativeSobolev mu Omega p q k) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ Lp.ext ?_
  have hzero := Omega.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (Lp.locallyIntegrableOn f Fact.out) fun g hg hgc hg_sub ↦ ?_
  · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, ae_restrict_of_ae hzero,
      Lp.coeFn_zero ℝ p (mu.restrict Omega)] with x hxΩ hx h0
    rw [h0, Pi.zero_apply]; exact hx hxΩ
  · have htest := congrArg (fun Λ ↦ Λ (Wkp0.ofTestFunctionₗ (mu := mu) (p := q) k
      ⟨g, hg, hgc, hg_sub⟩)) hf
    rw [lpToNegativeSobolev_apply_ofTestFunctionₗ, zero_apply] at htest
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Omega)]
    · exact (integral_congr_ae (.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])).trans htest
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg_sub h), zero_smul]

/-- For Hölder conjugate exponents `1 < p, q < ∞`, `lpToNegativeSobolev` has dense range in
`StrongDual ℝ (Wkp0 mu Omega q k)`. -/
theorem lpToNegativeSobolev_denseRange {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq : 1 < q) (hq_top : q ≠ ⊤) (k : ℕ) :
    DenseRange (lpToNegativeSobolev mu Omega p q k) := by
  let S : Submodule ℝ (StrongDual ℝ (Wkp0 mu Omega q k)) :=
    LinearMap.range (lpToNegativeSobolev mu Omega p q k).toLinearMap
  intro Λ
  change Λ ∈ S.topologicalClosure
  rw [S.mem_topologicalClosure_iff_forall_dual_eq_zero]
  intro Ψ hΨ
  obtain ⟨u, rfl⟩ := Wkp0.surjective_inclusionInDoubleDual hq hq_top k Ψ
  have hu : u = 0 := by
    apply Subtype.ext; apply Wkp.ext k
    have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
    apply (Lp.toDual ℝ (mu.restrict Omega) q p).injective
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hzero := hΨ (lpToNegativeSobolev mu Omega p q k f) ⟨f, rfl⟩
    rw [NormedSpace.dual_def, lpToNegativeSobolev_apply] at hzero
    have hv0 : Wkp.value k ((0 : Wkp0 mu Omega q k) : Wkp mu Omega q k) = 0 := by
      rw [Submodule.coe_zero, ← Wkp.valueL_apply, map_zero]
    rw [hv0, map_zero, zero_apply, Lp.toDual_apply]
    simpa only [mul_comm] using hzero
  simp [hu]

private lemma ae_nonneg_of_forall_integral_nonneg_testFunction
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {f : E → ℝ} (hf : LocallyIntegrableOn f Omega mu)
    (h : ∀ φ : 𝓓(Omega, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x in Omega, f x * φ x ∂mu) :
    ∀ᵐ x ∂mu.restrict Omega, 0 ≤ f x := by
  have hcompact : ∀ K : Set E, IsCompact K → K ⊆ Omega → 0 ≤ ∫ x in K, f x ∂mu := by
    intro K hK hKΩ
    have hdist : ∃ δ > 0, IsCompact (cthickening δ K) ∧ cthickening δ K ⊆ Omega := by
      obtain ⟨δ₁, hδ₁, hcth⟩ := hK.exists_isCompact_cthickening
      by_cases hKc : (Omega : Set E)ᶜ.Nonempty
      · obtain ⟨δ₂, hδ₂, hsub⟩ := hK.exists_cthickening_subset_open Omega.isOpen hKΩ
        exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, hcth.of_isClosed_subset isClosed_cthickening
          (cthickening_mono (min_le_left _ _) K),
          (cthickening_mono (min_le_right _ _) K).trans hsub⟩
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hKc
        exact ⟨δ₁, hδ₁, hcth, hKc.symm ▸ subset_univ _⟩
    obtain ⟨δ, hδ, hK'_comp, hK'_sub⟩ := hdist
    obtain ⟨a, _, ha_mem, ha_lim⟩ := exists_seq_strictAnti_tendsto' hδ
    let K' := cthickening δ K
    have hvK : ∀ n, thickening (a n) K ⊆ K' := fun n ↦
      thickening_subset_cthickening_of_le (ha_mem n).2.le K
    have hex : ∀ n, ∃ g : E → ℝ, Function.support g = thickening (a n) K ∧
        ContDiff ℝ (⊤ : ℕ∞) g ∧ range g ⊆ Icc 0 1 ∧ ∀ x ∈ K, g x = 1 := fun n ↦ by
      obtain ⟨g, hgd, hgr, hgs, hg1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E)
        isOpen_thickening hK.isClosed (self_subset_thickening (ha_mem n).1 K)
      exact ⟨g, hgs, hgd.contDiff, hgr, fun x hx ↦ (hg1 x).1 hx⟩
    choose g g_supp g_diff g_range hg1 using hex
    have htend : Tendsto (fun n ↦ ∫ x in Omega, f x * g n x ∂mu) atTop
        (𝓝 (∫ x in K, f x ∂mu)) := by
      have hrewrite : ∫ x in K, f x ∂mu = ∫ x in Omega, K.indicator f x ∂mu := by
        rw [integral_indicator hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
          inter_eq_self_of_subset_left hKΩ]
      rw [hrewrite]
      refine tendsto_integral_of_dominated_convergence (K'.indicator (fun x ↦ ‖f x‖))
        (fun n ↦ hf.aestronglyMeasurable.mul (g_diff n).continuous.aestronglyMeasurable) ?_ ?_ ?_
      · rw [integrable_indicator_iff hK'_comp.measurableSet, IntegrableOn,
          Measure.restrict_restrict hK'_comp.measurableSet,
          inter_eq_self_of_subset_left hK'_sub]
        exact (hf.integrableOn_compact_subset hK'_sub hK'_comp).norm
      · refine fun n ↦ .of_forall fun x ↦ ?_
        rw [norm_mul]
        refine le_indicator_apply (fun _ ↦ ?_) (fun hxK' ↦ ?_)
        · have hmem := g_range n (mem_range_self x)
          exact mul_le_of_le_one_right (norm_nonneg _)
            (by rw [Real.norm_of_nonneg hmem.1]; exact hmem.2)
        · have hgx : g n x = 0 := Function.notMem_support.mp fun h ↦ hxK' (hvK n (g_supp n ▸ h))
          simp [hgx]
      · refine .of_forall fun x ↦ ?_
        by_cases hxK : x ∈ K
        · simp [hg1 _ x hxK, indicator_of_mem hxK]
        · rw [indicator_of_notMem hxK]
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨ε, hε, hxε⟩ : ∃ ε > 0, x ∉ thickening ε K := by
            rw [← hK.isClosed.closure_eq, closure_eq_iInter_thickening K] at hxK; simpa using hxK
          filter_upwards [(tendsto_order.1 ha_lim).2 _ hε] with n hn
          have hgx : g n x = 0 :=
            Function.notMem_support.mp fun h ↦ hxε (thickening_mono hn.le K (g_supp n ▸ h))
          simp [hgx]
    refine ge_of_tendsto' htend fun n ↦ h ⟨g n, g_diff n,
      HasCompactSupport.of_support_subset_isCompact hK'_comp (g_supp n ▸ hvK n),
      (closure_minimal (g_supp n ▸ hvK n) hK'_comp.isClosed).trans hK'_sub⟩
      fun x ↦ (g_range n (mem_range_self x)).1
  let f' := hf.aestronglyMeasurable.mk f
  have hf'_meas : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfeq : f =ᵐ[mu.restrict Omega] f' := hf.aestronglyMeasurable.ae_eq_mk
  suffices h0 : mu.restrict Omega {x | f' x < 0} = 0 by
    filter_upwards [hfeq, compl_mem_ae_iff.mpr h0] with x hxeq hx; exact hxeq ▸ not_lt.mp hx
  have hunion : {x : E | f' x < 0} =
      ⋃ (m : ℕ), ⋃ (N : ℕ), {x : E | f' x ≤ -((m : ℝ) + 1)⁻¹ ∧ x ∈ closedBall (0 : E) N} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨m, _, hm, _⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
      exact ⟨m, Nat.ceil ‖x‖, by rw [one_div] at hm; linarith,
        mem_closedBall_zero_iff.mpr (Nat.le_ceil _)⟩
    · have : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      linarith
  rw [hunion]
  refine measure_iUnion_null fun m ↦ measure_iUnion_null fun N ↦ ?_
  set A : Set E := Omega ∩ {x : E | f' x ≤ -((m : ℝ) + 1)⁻¹ ∧ x ∈ closedBall (0 : E) N}
  have hAm_rhs : MeasurableSet {x : E | f' x ≤ -((m : ℝ) + 1)⁻¹ ∧ x ∈ closedBall (0 : E) N} :=
    (measurableSet_le hf'_meas measurable_const).inter isClosed_closedBall.measurableSet
  have hAm : MeasurableSet A := Omega.isOpen.measurableSet.inter hAm_rhs
  have hAfin : mu A < ⊤ := (measure_mono (fun x (hx : x ∈ A) ↦ hx.2.2)).trans_lt
    (isCompact_closedBall (0 : E) (N : ℝ)).measure_lt_top
  rw [Measure.restrict_apply hAm_rhs, inter_comm]
  change mu A = 0
  by_contra hpos
  obtain ⟨K, hKA, hK_comp, hK_pos⟩ := hAm.exists_isCompact_lt_add hAfin.ne hpos
  have hKΩ : K ⊆ Omega := hKA.trans Set.inter_subset_left
  have hK_nonneg : 0 ≤ ∫ x in K, f x ∂mu := hcompact K hK_comp hKΩ
  have hK_ae : ∀ᵐ x ∂mu.restrict K, f x = f' x :=
    (ae_restrict_iff' hK_comp.measurableSet).mpr
      ((ae_restrict_iff' Omega.isOpen.measurableSet).mp hfeq |>.mono fun _ hx hxK ↦ hx (hKΩ hxK))
  have hK_eq : ∫ x in K, f x ∂mu = ∫ x in K, f' x ∂mu := integral_congr_ae hK_ae
  have hK_le : ∫ x in K, f' x ∂mu ≤ -((m : ℝ) + 1)⁻¹ * (mu K).toReal := by
    have hconst : ∫ _ in K, (-((m : ℝ) + 1)⁻¹ : ℝ) ∂mu = -((m : ℝ) + 1)⁻¹ * (mu K).toReal := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on ((hf.integrableOn_compact_subset hKΩ hK_comp).congr_fun_ae hK_ae)
      (integrableOn_const (hs := hK_comp.measure_lt_top.ne) (hC := eNorm_ne_top))
      hK_comp.measurableSet fun x hx ↦ (hKA hx).2.1
  have hmuK_pos : 0 < (mu K).toReal := by
    refine ENNReal.toReal_pos ?_ hK_comp.measure_lt_top.ne
    intro h0
    rw [h0, zero_add] at hK_pos
    exact hK_pos.not_ge le_rfl
  have : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
  nlinarith

/-- **Bipositivity of `lpToNegativeSobolev`.** An `L^p(Ω, μ)` function `f` is a.e. nonnegative iff
its canonical negative-Sobolev image is nonnegative on all nonnegative `u ∈ W^{k,q}_0(Ω, μ)`. -/
theorem lpToNegativeSobolev_nonneg_iff {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (k : ℕ) (f : Lp ℝ p (mu.restrict Omega)) :
    0 ≤ f ↔ ∀ u : Wkp0 mu Omega q k, 0 ≤ u → 0 ≤ lpToNegativeSobolev mu Omega p q k f u := by
  refine ⟨fun hf u hu ↦ ?_, fun h ↦ ?_⟩
  · rw [lpToNegativeSobolev_apply]
    refine integral_nonneg_of_ae ?_
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf, (Wkp0.nonneg_iff_ae k).mp hu] with x hfx hux
    exact mul_nonneg hfx hux
  · rw [← Lp.coeFn_nonneg]
    refine ae_nonneg_of_forall_integral_nonneg_testFunction (Lp.locallyIntegrableOn f Fact.out)
      fun φ hφ ↦ ?_
    rw [← lpToNegativeSobolev_apply_ofTestFunctionₗ (p := p) (q := q) k f φ]
    refine h (Wkp0.ofTestFunctionₗ (mu := mu) (p := q) k φ) ?_
    rw [Wkp0.nonneg_iff_ae]
    filter_upwards [testFunctionLp_apply_ae (mu := mu) q φ] with x hx
    rw [Wkp0.coe_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ, hx]
    exact hφ x

end NegativeSobolevEmbedding

end TauCeti
