module

public import PaperLib.Analysis.BanachLocalTheory.Injective.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.BanachLocalTheory.Injective.SeparableDualEmbedding
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod
import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Subtype

/-!
# Metric Injectivity, Squareness, and $\ell_\infty$ Embeddings for $L^\infty([0, 1])$

This module establishes the metric Banach-space geometry of $L^\infty([0, 1], \mathbb{K})$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (in both the `unitInterval` and
`volume.restrict (Set.Icc (0 : ℝ) 1)` models):

1. Combining separability of the predual $L^1([0, 1], \mathbb{K})$
   (`MeasureTheory.Lp.SecondCountableTopology`) with the isometric duality
   $L^\infty([0, 1], \mathbb{K}) \simeq_{\mathrm{iso}} L^1([0, 1], \mathbb{K})^*$
   (`MeasureTheory.Lp.dualEquiv`) yields a linear isometric embedding
   $L^\infty([0, 1], \mathbb{K}) \hookrightarrow \ell_\infty(\mathbb{N}, \mathbb{K})$.
2. Partitioning $(0, 1]$ into the disjoint positive-measure geometric shells
   $(2^{-(n+1)}, 2^{-n}]$ gives an explicit linear isometric embedding
   $\ell_\infty(\mathbb{N}, \mathbb{K}) \hookrightarrow L^\infty([0, 1], \mathbb{K})$.
3. Bisecting $[0, 1]$ into $[0, 1/2]$ and $(1/2, 1]$ gives a surjective linear isometry
   $L^\infty([0, 1], \mathbb{K}) \simeq_{\mathrm{iso}} L^\infty([0, 1], \mathbb{K}) \oplus_\infty
   L^\infty([0, 1], \mathbb{K})$, so $L^\infty([0, 1], \mathbb{K})$ is isometrically square.
4. Extending dyadic cell averages by Hahn–Banach, taking a weak-$*$ cluster point along a
   nonprincipal ultrafilter on $\mathbb{N}$ via $L^\infty([0, 1]) \simeq L^1([0, 1])^*$, and
   applying $L^1$-convergence of dyadic conditional expectations proves $1$-injectivity of
   $L^\infty([0, 1], \mathbb{K})$.
5. Transporting along `MeasureTheory.Lp.comapSubtypeEquivₗᵢ` yields the corresponding results on
   `volume.restrict (Set.Icc (0 : ℝ) 1)` and mutual $1$-complemented isometric copies between
   $\ell_\infty(\mathbb{N}, \mathbb{K})$ and $L^\infty([0, 1], \mathbb{K})$.

All definitions and theorems are established under standard Lean axioms.

## Main declarations

- `MeasureTheory.Lp.nonempty_linearIsometry_LInfty_unitInterval_lp_infty`: isometric embedding of
  `Lp 𝕜 ∞ (volume : Measure unitInterval)` into `lp (fun _ : ℕ ↦ 𝕜) ∞`.
- `MeasureTheory.Lp.lpInftyToLInftyUnitInterval`,
  `MeasureTheory.Lp.coeFn_lpInftyToLInftyUnitInterval`,
  `MeasureTheory.Lp.ae_lpInftyToLInftyUnitInterval_eq_of_mem`: explicit dyadic-shell linear
  isometric embedding `lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗᵢ[𝕜] Lp 𝕜 ∞ (volume : Measure unitInterval)`.
- `MeasureTheory.Lp.LInftyUnitIntervalSquareEquiv`,
  `MeasureTheory.Lp.coeFn_LInftyUnitIntervalSquareEquiv_fst`,
  `MeasureTheory.Lp.coeFn_LInftyUnitIntervalSquareEquiv_snd`,
  `MeasureTheory.Lp.isIsometricallySquare_LInfty_unitInterval`: bisection linear isometric
  equivalence and isometric squareness of `Lp 𝕜 ∞ (volume : Measure unitInterval)`.
- `MeasureTheory.Lp.isBanachInjective_one_LInfty_unitInterval`: $1$-injectivity of
  `Lp 𝕜 ∞ (volume : Measure unitInterval)`.
- `MeasureTheory.Lp.isIsometricallySquare_LInfty_Icc`,
  `MeasureTheory.Lp.isBanachInjective_one_LInfty_Icc`,
  `MeasureTheory.Lp.exists_oneComplemented_lp_infty_equiv_LInfty_unitInterval`,
  `MeasureTheory.Lp.exists_oneComplemented_LInfty_unitInterval_equiv_lp_infty`,
  `MeasureTheory.Lp.exists_oneComplemented_lp_infty_equiv_LInfty_Icc`,
  `MeasureTheory.Lp.exists_oneComplemented_LInfty_Icc_equiv_lp_infty`: transport to
  `volume.restrict (Set.Icc (0 : ℝ) 1)` and mutual $1$-complemented isometric embeddings.

## References

* Tomasz Kania, Grzegorz Lewicki, *$(λ^+)$-injective Banach spaces*, arXiv:2603.09710 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology unitInterval

universe u

namespace MeasureTheory.Lp

section SeparableL1AndDualEmbedding

/-- **Isometric embedding `L^∞([0, 1], 𝕜) ↪ ℓ_∞(ℕ, 𝕜)`.** Over `𝕜 ∈ {ℝ, ℂ}`, the Banach space
`Lp 𝕜 ∞ (volume : Measure unitInterval)` embeds linearly and isometrically into
`lp (fun _ : ℕ ↦ 𝕜) ∞`. -/
theorem nonempty_linearIsometry_LInfty_unitInterval_lp_infty (𝕜 : Type u) [RCLike 𝕜] :
    Nonempty (Lp 𝕜 ∞ (volume : Measure unitInterval) →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  have _ : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨j⟩ := NormedSpace.nonempty_linearIsometry_strongDual_lp_infty 𝕜
    (Lp 𝕜 1 (volume : Measure unitInterval))
  exact ⟨j.comp (MeasureTheory.Lp.dualEquiv 𝕜 (volume : Measure unitInterval) ∞ 1
    ENNReal.one_ne_top).toLinearIsometry⟩

end SeparableL1AndDualEmbedding

section DyadicShellEmbedding

private noncomputable def shellIdx (x : unitInterval) : ℕ :=
  Nat.log 2 ⌊(x : ℝ)⁻¹⌋₊

private theorem measurable_shellIdx : Measurable shellIdx :=
  (measurable_from_top (f := Nat.log 2)).comp
    (Nat.measurable_floor.comp measurable_subtypeVal.inv)

private def geometricShell (n : ℕ) : Set unitInterval :=
  {x : unitInterval | (2 : ℝ)⁻¹ ^ (n + 1) < (x : ℝ) ∧ (x : ℝ) ≤ (2 : ℝ)⁻¹ ^ n}

private theorem shellIdx_eq_of_mem_geometricShell {n : ℕ} {x : unitInterval}
    (hx : x ∈ geometricShell n) : shellIdx x = n := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
  have hx_pos : (0 : ℝ) < (x : ℝ) := hpow_pos.trans hx.1
  have hlow : (2 ^ n : ℝ) ≤ (x : ℝ)⁻¹ := by
    simpa [inv_pow] using inv_anti₀ hx_pos hx.2
  have hhigh : (x : ℝ)⁻¹ < (2 ^ (n + 1) : ℝ) := by
    simpa [inv_pow] using inv_strictAnti₀ hpow_pos hx.1
  exact Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_floor (by exact_mod_cast hlow))
    ((Nat.floor_lt (inv_nonneg.2 hx_pos.le)).2 (by exact_mod_cast hhigh))

private theorem volume_geometricShell_pos (n : ℕ) :
    0 < (volume : Measure unitInterval) (geometricShell n) := by
  have ha : (2 : ℝ)⁻¹ ^ (n + 1) ∈ unitInterval :=
    ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
  have hb : (2 : ℝ)⁻¹ ^ n ∈ unitInterval :=
    ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
  have hset : geometricShell n = Set.Ioc (⟨_, ha⟩ : unitInterval) ⟨_, hb⟩ := by
    ext x; simp [geometricShell, Set.mem_Ioc, ← Subtype.coe_lt_coe, ← Subtype.coe_le_coe]
  rw [hset, unitInterval.volume_Ioc]
  have hdiff : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n - (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity]
  exact ENNReal.ofReal_pos.2 hdiff

private theorem memLp_comp_shellIdx {𝕜 : Type u} [RCLike 𝕜] (a : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    MemLp (fun x : unitInterval ↦ a (shellIdx x)) ∞ (volume : Measure unitInterval) :=
  memLp_top_of_bound
    ((StronglyMeasurable.of_discrete (f := fun n : ℕ ↦ a n)).comp_measurable
      measurable_shellIdx).aestronglyMeasurable
    ‖a‖ (ae_of_all _ fun x ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero a (shellIdx x))

/-- **Explicit dyadic-shell isometric embedding `ℓ_∞(ℕ, 𝕜) ↪ L^∞([0, 1], 𝕜)`.** Each sequence
`a ∈ ℓ_∞(ℕ, 𝕜)` is sent to the step function taking the constant value `a n` on the geometric
shell `(2^{-(n + 1)}, 2^{-n}] ⊆ [0, 1]`. -/
noncomputable def lpInftyToLInftyUnitInterval (𝕜 : Type u) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗᵢ[𝕜] Lp 𝕜 ∞ (volume : Measure unitInterval) where
  toLinearMap :=
    { toFun := fun a ↦ (memLp_comp_shellIdx a).toLp (fun x ↦ a (shellIdx x))
      map_add' := fun _ _ ↦ by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq rfl)
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq rfl) }
  norm_map' := fun a ↦ by
    set u : Lp 𝕜 ∞ (volume : Measure unitInterval) :=
      (memLp_comp_shellIdx a).toLp (fun x ↦ a (shellIdx x))
    change ‖u‖ = ‖a‖
    refine le_antisymm ?_ ?_
    · rw [Lp.norm_toLp, eLpNorm_exponent_top (memLp_comp_shellIdx a).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg a) (eLpNormEssSup_le_of_ae_bound
        (ae_of_all _ fun x ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero a (shellIdx x)))
    · refine lp.norm_le_of_forall_le (norm_nonneg u) fun n ↦ ?_
      have hbad : (volume : Measure unitInterval)
          {x | ¬ (u x = a (shellIdx x) ∧ ‖u x‖ₑ ≤ eLpNormEssSup (⇑u) volume)} = 0 :=
        ae_iff.1 (((memLp_comp_shellIdx a).coeFn_toLp).and ae_le_eLpNormEssSup)
      have hne : (volume : Measure unitInterval) (geometricShell n \
          {x | ¬ (u x = a (shellIdx x) ∧ ‖u x‖ₑ ≤ eLpNormEssSup (⇑u) volume)}) ≠ 0 := by
        rw [measure_sdiff_null hbad]; exact (volume_geometricShell_pos n).ne'
      obtain ⟨x, hx_shell, hx_good⟩ := nonempty_of_measure_ne_zero hne
      have hx_prop : u x = a (shellIdx x) ∧ ‖u x‖ₑ ≤ eLpNormEssSup (⇑u) volume := by
        simpa using hx_good
      have hen : ‖a n‖ₑ ≤ eLpNorm (⇑u) ∞ volume := by
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u),
          ← shellIdx_eq_of_mem_geometricShell hx_shell, ← hx_prop.1]
        exact hx_prop.2
      simpa [Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) hen

/-- Almost everywhere on `unitInterval`, `lpInftyToLInftyUnitInterval 𝕜 a` evaluates `a` via the
dyadic-shell index `Nat.log 2 ⌊(x : ℝ)⁻¹⌋₊`. -/
theorem coeFn_lpInftyToLInftyUnitInterval (𝕜 : Type u) [RCLike 𝕜] (a : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    (lpInftyToLInftyUnitInterval 𝕜 a : unitInterval → 𝕜) =ᵐ[volume]
      fun x ↦ a (Nat.log 2 ⌊(x : ℝ)⁻¹⌋₊) :=
  (memLp_comp_shellIdx a).coeFn_toLp

/-- Almost everywhere on `unitInterval`, `lpInftyToLInftyUnitInterval 𝕜 a` takes the constant value
`a n` on the geometric shell `(2^{-(n + 1)}, 2^{-n}]`. -/
theorem ae_lpInftyToLInftyUnitInterval_eq_of_mem (𝕜 : Type u) [RCLike 𝕜]
    (a : lp (fun _ : ℕ ↦ 𝕜) ∞) (n : ℕ) :
    ∀ᵐ (x : unitInterval) ∂(volume : Measure unitInterval),
      (2 : ℝ)⁻¹ ^ (n + 1) < (x : ℝ) → (x : ℝ) ≤ (2 : ℝ)⁻¹ ^ n →
        lpInftyToLInftyUnitInterval 𝕜 a x = a n := by
  filter_upwards [coeFn_lpInftyToLInftyUnitInterval 𝕜 a] with x hx hlt hle
  rw [hx]
  exact congrArg (⇑a) (shellIdx_eq_of_mem_geometricShell ⟨hlt, hle⟩)

end DyadicShellEmbedding

section IsometricSquareness

private theorem ae_smul_measure_eq_of_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℝ≥0∞} (hc : c ≠ 0) : ae (c • μ) = ae μ := by
  ext s; simp [mem_ae_iff, hc]

private theorem ae_eq_smul_measure_iff {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ≥0∞} (hc : c ≠ 0) {f g : α → β} : f =ᵐ[c • μ] g ↔ f =ᵐ[μ] g := by
  simp only [Filter.EventuallyEq, ae_smul_measure_eq_of_ne_zero hc]

private noncomputable def unitHalf : unitInterval := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩

private noncomputable def leftHalf (s : unitInterval) : unitInterval :=
  ⟨(s : ℝ) / 2, by linarith [s.property.1], by linarith [s.property.2]⟩

private noncomputable def rightHalf (s : unitInterval) : unitInterval :=
  unitInterval.symm (leftHalf (unitInterval.symm s))

private noncomputable def leftHalfInv (x : unitInterval) : unitInterval :=
  ⟨min (2 * (x : ℝ)) 1, le_min (by linarith [x.property.1]) zero_le_one, min_le_right _ _⟩

private noncomputable def rightHalfInv (x : unitInterval) : unitInterval :=
  unitInterval.symm (leftHalfInv (unitInterval.symm x))

private theorem rightHalf_coe (s : unitInterval) : (rightHalf s : ℝ) = ((s : ℝ) + 1) / 2 := by
  change 1 - (1 - (s : ℝ)) / 2 = ((s : ℝ) + 1) / 2; ring

private theorem measurable_leftHalf : Measurable leftHalf :=
  (measurable_subtypeVal.div_const 2).subtype_mk

private theorem measurable_leftHalfInv : Measurable leftHalfInv :=
  ((measurable_const.mul measurable_subtypeVal).min measurable_const).subtype_mk

private theorem measurePreserving_leftHalf :
    MeasurePreserving leftHalf (volume : Measure unitInterval)
      ((2 : ℝ≥0∞) • (volume : Measure unitInterval).restrict (Set.Iic unitHalf)) := by
  refine ⟨measurable_leftHalf, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply measurable_leftHalf hA, smul_apply, smul_eq_mul,
    Measure.restrict_apply hA, unitInterval.volume_apply, unitInterval.volume_apply]
  have hset : Subtype.val '' (leftHalf ⁻¹' A) =
      (fun t : ℝ ↦ (2 : ℝ)⁻¹ * t) ⁻¹' (Subtype.val '' (A ∩ Set.Iic unitHalf)) := by
    ext t; constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨leftHalf s, ⟨hs, by change (s : ℝ) / 2 ≤ 1 / 2; linarith [s.property.2]⟩,
        by change (s : ℝ) / 2 = (2 : ℝ)⁻¹ * (s : ℝ); ring⟩
    · rintro ⟨x, ⟨hxA, hxle⟩, htx⟩
      have hxle' : (x : ℝ) ≤ 1 / 2 := hxle
      have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [x.property.1, htx], by linarith [hxle', htx]⟩
      have heq : leftHalf ⟨t, htI⟩ = x := Subtype.ext (by change t / 2 = (x : ℝ); linarith)
      exact ⟨⟨t, htI⟩, by simpa [Set.mem_preimage, heq] using hxA, rfl⟩
  rw [hset, Real.volume_preimage_mul_left (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)]
  simp

private theorem measurePreserving_leftHalfInv :
    MeasurePreserving leftHalfInv
      ((2 : ℝ≥0∞) • (volume : Measure unitInterval).restrict (Set.Iic unitHalf))
      (volume : Measure unitInterval) := by
  refine ⟨measurable_leftHalfInv, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply measurable_leftHalfInv hB, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurable_leftHalfInv hB), unitInterval.volume_apply,
    unitInterval.volume_apply]
  have hset : Subtype.val '' (leftHalfInv ⁻¹' B ∩ Set.Iic unitHalf) =
      (fun t : ℝ ↦ (2 : ℝ) * t) ⁻¹' (Subtype.val '' B) := by
    ext t; constructor
    · rintro ⟨x, ⟨hxB, hxle⟩, rfl⟩
      have hxle' : (x : ℝ) ≤ 1 / 2 := hxle
      exact ⟨leftHalfInv x, hxB, by
        change min (2 * (x : ℝ)) 1 = 2 * (x : ℝ); exact min_eq_left (by linarith)⟩
    · rintro ⟨s, hsB, hts⟩
      have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [s.property.1, hts], by linarith [s.property.2, hts]⟩
      have hinv : leftHalfInv ⟨t, htI⟩ = s := Subtype.ext <| by
        change min (2 * t) 1 = (s : ℝ); rw [min_eq_left (by linarith [s.property.2, hts])]; linarith
      exact ⟨⟨t, htI⟩, ⟨by simpa [Set.mem_preimage, hinv] using hsB,
        by change t ≤ 1 / 2; linarith [s.property.2, hts]⟩, rfl⟩
  rw [hset, Real.volume_preimage_mul_left (show (2 : ℝ) ≠ 0 by norm_num), abs_inv,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num),
    ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 by norm_num), ENNReal.ofReal_ofNat, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem leftHalf_comp_leftHalfInv_ae :
    leftHalf ∘ leftHalfInv =ᵐ[(2 : ℝ≥0∞) •
      (volume : Measure unitInterval).restrict (Set.Iic unitHalf)] id := by
  rw [Filter.EventuallyEq, ae_smul_measure_eq_of_ne_zero (by norm_num)]
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hx' : (x : ℝ) ≤ 1 / 2 := hx
  apply Subtype.ext
  change min (2 * (x : ℝ)) 1 / 2 = (x : ℝ)
  rw [min_eq_left (by linarith)]; ring

private theorem measurePreserving_symm_restrict {s t : Set unitInterval} (ht : MeasurableSet t)
    (hpre : unitInterval.symm ⁻¹' t = s) :
    MeasurePreserving unitInterval.symm
      ((2 : ℝ≥0∞) • (volume : Measure unitInterval).restrict s)
      ((2 : ℝ≥0∞) • (volume : Measure unitInterval).restrict t) := by
  refine ⟨unitInterval.measurable_symm, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply unitInterval.measurable_symm hA, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.restrict_apply (unitInterval.measurable_symm hA),
    Measure.restrict_apply hA, ← hpre, ← Set.preimage_inter]
  exact congrArg (2 * ·) (unitInterval.measurePreserving_symm.measure_preimage
    (hA.inter ht).nullMeasurableSet)

private theorem preimage_symm_Ici :
    unitInterval.symm ⁻¹' Set.Ici unitHalf = Set.Iic unitHalf := by
  ext x; change (1 : ℝ) / 2 ≤ 1 - (x : ℝ) ↔ (x : ℝ) ≤ 1 / 2; constructor <;> intro h <;> linarith

private theorem preimage_symm_Iic :
    unitInterval.symm ⁻¹' Set.Iic unitHalf = Set.Ici unitHalf := by
  ext x; change 1 - (x : ℝ) ≤ (1 : ℝ) / 2 ↔ (1 : ℝ) / 2 ≤ (x : ℝ)
  constructor <;> intro h <;> linarith

private theorem measurePreserving_symm_Iic_Ioi :
    MeasurePreserving unitInterval.symm
      ((2 : ℝ≥0∞) • (volume : Measure unitInterval).restrict (Set.Iic unitHalf))
      ((2 : ℝ≥0∞) • (volume : Measure unitInterval).restrict (Set.Ioi unitHalf)) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact measurePreserving_symm_restrict measurableSet_Ici preimage_symm_Ici

private theorem measurePreserving_symm_Ioi_Iic :
    MeasurePreserving unitInterval.symm
      ((2 : ℝ≥0∞) • (volume : Measure unitInterval).restrict (Set.Ioi unitHalf))
      ((2 : ℝ≥0∞) • (volume : Measure unitInterval).restrict (Set.Iic unitHalf)) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact measurePreserving_symm_restrict measurableSet_Iic preimage_symm_Iic

private theorem measurePreserving_rightHalf :
    MeasurePreserving rightHalf (volume : Measure unitInterval)
      ((2 : ℝ≥0∞) • (volume : Measure unitInterval).restrict (Set.Ioi unitHalf)) :=
  measurePreserving_symm_Iic_Ioi.comp
    (measurePreserving_leftHalf.comp unitInterval.measurePreserving_symm)

private theorem measurePreserving_rightHalfInv :
    MeasurePreserving rightHalfInv
      ((2 : ℝ≥0∞) • (volume : Measure unitInterval).restrict (Set.Ioi unitHalf))
      (volume : Measure unitInterval) :=
  unitInterval.measurePreserving_symm.comp
    (measurePreserving_leftHalfInv.comp measurePreserving_symm_Ioi_Iic)

private theorem rightHalf_comp_rightHalfInv_ae :
    rightHalf ∘ rightHalfInv =ᵐ[(2 : ℝ≥0∞) •
      (volume : Measure unitInterval).restrict (Set.Ioi unitHalf)] id := by
  filter_upwards [measurePreserving_symm_Ioi_Iic.quasiMeasurePreserving.ae_eq_comp
    leftHalf_comp_leftHalfInv_ae] with x hx
  change unitInterval.symm (leftHalf (unitInterval.symm (unitInterval.symm
    (leftHalfInv (unitInterval.symm x))))) = x
  have hx' : leftHalf (leftHalfInv (unitInterval.symm x)) = unitInterval.symm x := hx
  rw [unitInterval.symm_symm, hx', unitInterval.symm_symm]

private theorem memLp_smul_measure_top {α : Type*} [MeasurableSpace α] {𝕜 : Type u} [RCLike 𝕜]
    {μ : Measure α} {c : ℝ≥0∞} (hc : c ≠ 0) {f : α → 𝕜} (hf : MemLp f ∞ μ) :
    MemLp f ∞ (c • μ) := by
  rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero, eLpNorm_smul_measure_of_ne_zero hc]
  simpa using hf.eLpNorm_lt_top

private theorem memLp_of_smul_measure_top {α : Type*} [MeasurableSpace α] {𝕜 : Type u} [RCLike 𝕜]
    {μ : Measure α} {c : ℝ≥0∞} (hc : c ≠ 0) {f : α → 𝕜} (hf : MemLp f ∞ (c • μ)) :
    MemLp f ∞ μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero]
  have h := hf.eLpNorm_lt_top
  rw [eLpNorm_smul_measure_of_ne_zero hc] at h
  simpa using h

private noncomputable def lpInftySmulMeasureEquiv {α : Type*} [MeasurableSpace α] (𝕜 : Type u)
    [RCLike 𝕜] (μ : Measure α) (c : ℝ≥0∞) (hc : c ≠ 0) :
    Lp 𝕜 ∞ μ ≃ₗᵢ[𝕜] Lp 𝕜 ∞ (c • μ) where
  toFun u := (memLp_smul_measure_top hc (Lp.memLp u)).toLp (⇑u)
  invFun v := (memLp_of_smul_measure_top hc (Lp.memLp v)).toLp (⇑v)
  map_add' u₁ u₂ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ ((ae_eq_smul_measure_iff hc).2 (Lp.coeFn_add u₁ u₂))
  map_smul' a u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ ((ae_eq_smul_measure_iff hc).2 (Lp.coeFn_smul a u))
  left_inv u :=
    Lp.ext <| (MemLp.coeFn_toLp _).trans ((ae_eq_smul_measure_iff hc).1 (MemLp.coeFn_toLp _))
  right_inv v :=
    Lp.ext <| (MemLp.coeFn_toLp _).trans ((ae_eq_smul_measure_iff hc).2 (MemLp.coeFn_toLp _))
  norm_map' u := by
    change ‖(memLp_smul_measure_top hc (Lp.memLp u)).toLp (⇑u)‖ = ‖u‖
    rw [Lp.norm_toLp, eLpNorm_smul_measure_of_ne_zero hc]; simp [Lp.norm_def]

private theorem ae_restrict_extendByZero_add {α : Type*} [MeasurableSpace α] {𝕜 : Type u}
    [RCLike 𝕜] {μ : Measure α} {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hdisj : Disjoint s t) (v₁ : Lp 𝕜 ∞ (μ.restrict s)) (v₂ : Lp 𝕜 ∞ (μ.restrict t)) :
    (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (Measure.restrict_univ (μ := μ))
        (TauCeti.extendByZeroLpₗᵢ 𝕜 μ hs.nullMeasurableSet (subset_univ s) v₁ +
          TauCeti.extendByZeroLpₗᵢ 𝕜 μ ht.nullMeasurableSet (subset_univ t) v₂) : α → 𝕜)
        =ᵐ[μ.restrict s] ⇑v₁ := by
  have hzero : ∀ᵐ x ∂μ, x ∉ t →
      TauCeti.extendByZeroLpₗᵢ 𝕜 μ ht.nullMeasurableSet (subset_univ t) v₂ x = 0 := by
    simpa only [Measure.restrict_univ] using
      TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem 𝕜 ht.nullMeasurableSet (subset_univ t) v₂
  have hadd : (⇑(TauCeti.extendByZeroLpₗᵢ 𝕜 μ hs.nullMeasurableSet (subset_univ s) v₁ +
      TauCeti.extendByZeroLpₗᵢ 𝕜 μ ht.nullMeasurableSet (subset_univ t) v₂)) =ᵐ[μ]
      ⇑(TauCeti.extendByZeroLpₗᵢ 𝕜 μ hs.nullMeasurableSet (subset_univ s) v₁) +
      ⇑(TauCeti.extendByZeroLpₗᵢ 𝕜 μ ht.nullMeasurableSet (subset_univ t) v₂) := by
    simpa only [Measure.restrict_univ] using
      Lp.coeFn_add (TauCeti.extendByZeroLpₗᵢ 𝕜 μ hs.nullMeasurableSet (subset_univ s) v₁)
        (TauCeti.extendByZeroLpₗᵢ 𝕜 μ ht.nullMeasurableSet (subset_univ t) v₂)
  filter_upwards [ae_restrict_of_ae (Filter.Eventually.of_forall
      (TauCeti.coeFn_castLpₗᵢ (𝕜 := 𝕜) (p := ∞) (Measure.restrict_univ (μ := μ))
        (TauCeti.extendByZeroLpₗᵢ 𝕜 μ hs.nullMeasurableSet (subset_univ s) v₁ +
          TauCeti.extendByZeroLpₗᵢ 𝕜 μ ht.nullMeasurableSet (subset_univ t) v₂))),
    ae_restrict_of_ae hadd,
    TauCeti.coeFn_extendByZeroLpₗᵢ_restrict 𝕜 hs.nullMeasurableSet (subset_univ s) v₁,
    ae_restrict_of_ae hzero, ae_restrict_mem hs] with x hcast haddx h1 h2 hxs
  rw [hcast, haddx, Pi.add_apply, h1, h2 (Set.disjoint_left.1 hdisj hxs), add_zero]

private noncomputable def lpInftySplitRestrictEquiv {α : Type*} [MeasurableSpace α] (𝕜 : Type u)
    [RCLike 𝕜] (μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    Lp 𝕜 ∞ μ ≃ₗᵢ[𝕜] Lp 𝕜 ∞ (μ.restrict s) × Lp 𝕜 ∞ (μ.restrict sᶜ) where
  toFun u := (LpToLpRestrictCLM α 𝕜 𝕜 μ ∞ s u, LpToLpRestrictCLM α 𝕜 𝕜 μ ∞ sᶜ u)
  invFun p :=
    TauCeti.castLpₗᵢ (𝕜 := 𝕜) (Measure.restrict_univ (μ := μ))
      (TauCeti.extendByZeroLpₗᵢ 𝕜 μ hs.nullMeasurableSet (subset_univ s) p.1 +
        TauCeti.extendByZeroLpₗᵢ 𝕜 μ hs.compl.nullMeasurableSet (subset_univ sᶜ) p.2)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv u := by
    refine Lp.ext <| ae_of_ae_restrict_of_ae_restrict_compl s ?_ ?_
    · exact (ae_restrict_extendByZero_add hs hs.compl disjoint_compl_right
        (LpToLpRestrictCLM α 𝕜 𝕜 μ ∞ s u) (LpToLpRestrictCLM α 𝕜 𝕜 μ ∞ sᶜ u)).trans
        (LpToLpRestrictCLM_coeFn 𝕜 s u)
    · dsimp only
      rw [add_comm]
      exact (ae_restrict_extendByZero_add hs.compl hs disjoint_compl_left
        (LpToLpRestrictCLM α 𝕜 𝕜 μ ∞ sᶜ u) (LpToLpRestrictCLM α 𝕜 𝕜 μ ∞ s u)).trans
        (LpToLpRestrictCLM_coeFn 𝕜 sᶜ u)
  right_inv p := by
    ext : 1
    · exact Lp.ext <| (LpToLpRestrictCLM_coeFn 𝕜 s _).trans
        (ae_restrict_extendByZero_add hs hs.compl disjoint_compl_right p.1 p.2)
    · refine Lp.ext <| (LpToLpRestrictCLM_coeFn 𝕜 sᶜ _).trans ?_
      dsimp only
      rw [add_comm]
      exact ae_restrict_extendByZero_add hs.compl hs disjoint_compl_left p.2 p.1
  norm_map' u := by
    change ‖(LpToLpRestrictCLM α 𝕜 𝕜 μ ∞ s u, LpToLpRestrictCLM α 𝕜 𝕜 μ ∞ sᶜ u)‖ = ‖u‖
    rw [Prod.norm_def, Lp.norm_def, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn 𝕜 s u),
      eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn 𝕜 sᶜ u),
      eLpNorm_exponent_top (Lp.aestronglyMeasurable u),
      eLpNorm_exponent_top (Lp.aestronglyMeasurable u).restrict,
      eLpNorm_exponent_top (Lp.aestronglyMeasurable u).restrict]
    set f : α → 𝕜 := ⇑u
    have hsplit : eLpNormEssSup f μ =
        max (eLpNormEssSup f (μ.restrict s)) (eLpNormEssSup f (μ.restrict sᶜ)) := by
      conv_lhs => rw [← Measure.restrict_add_restrict_compl hs (μ := μ)]
      exact eLpNormEssSup_add_measure
    have hne1 : eLpNormEssSup f (μ.restrict s) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u).restrict]
      exact ((Lp.memLp u).restrict s).eLpNorm_ne_top
    have hne2 : eLpNormEssSup f (μ.restrict sᶜ) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u).restrict]
      exact ((Lp.memLp u).restrict sᶜ).eLpNorm_ne_top
    rw [hsplit]
    exact (ENNReal.toReal_max hne1 hne2).symm

/-- **Bisection linear isometric equivalence for `L^∞([0, 1], 𝕜)`.** Sending `u ∈ L^∞([0, 1], 𝕜)`
to `(s ↦ u (s / 2), s ↦ u ((s + 1) / 2))` defines a surjective `𝕜`-linear isometry
`Lp 𝕜 ∞ (volume : Measure unitInterval) ≃ₗᵢ[𝕜] Lp 𝕜 ∞ volume × Lp 𝕜 ∞ volume`. -/
noncomputable def LInftyUnitIntervalSquareEquiv (𝕜 : Type u) [RCLike 𝕜] :
    Lp 𝕜 ∞ (volume : Measure unitInterval) ≃ₗᵢ[𝕜]
      Lp 𝕜 ∞ (volume : Measure unitInterval) × Lp 𝕜 ∞ (volume : Measure unitInterval) :=
  (lpInftySplitRestrictEquiv 𝕜 (volume : Measure unitInterval) measurableSet_Iic).trans <|
    LinearIsometryEquiv.prodCongr
      ((lpInftySmulMeasureEquiv 𝕜 ((volume : Measure unitInterval).restrict (Set.Iic unitHalf))
          2 (by norm_num)).trans
        (compMeasurePreservingₗᵢEquiv 𝕜 measurePreserving_leftHalf measurePreserving_leftHalfInv
          leftHalf_comp_leftHalfInv_ae))
      ((TauCeti.castLpₗᵢ (𝕜 := 𝕜)
          (congrArg (volume : Measure unitInterval).restrict compl_Iic)).trans <|
        (lpInftySmulMeasureEquiv 𝕜 ((volume : Measure unitInterval).restrict (Set.Ioi unitHalf))
            2 (by norm_num)).trans
          (compMeasurePreservingₗᵢEquiv 𝕜 measurePreserving_rightHalf measurePreserving_rightHalfInv
            rightHalf_comp_rightHalfInv_ae))

/-- Almost everywhere on `[0, 1]`, the first coordinate of `LInftyUnitIntervalSquareEquiv 𝕜 u`
evaluates `u` on the left half `[0, 1 / 2]` via `s ↦ u (s / 2)`. -/
theorem coeFn_LInftyUnitIntervalSquareEquiv_fst (𝕜 : Type u) [RCLike 𝕜]
    (u : Lp 𝕜 ∞ (volume : Measure unitInterval)) :
    ((LInftyUnitIntervalSquareEquiv 𝕜 u).1 : unitInterval → 𝕜) =ᵐ[volume]
      fun s ↦ u ⟨(s : ℝ) / 2, by linarith [s.property.1], by linarith [s.property.2]⟩ := by
  have h1 := coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := 𝕜) measurePreserving_leftHalf
    measurePreserving_leftHalfInv leftHalf_comp_leftHalfInv_ae
    (lpInftySmulMeasureEquiv 𝕜 _ 2 (by norm_num) (LpToLpRestrictCLM _ _ 𝕜 volume ∞ _ u))
  have h2 := measurePreserving_leftHalf.quasiMeasurePreserving.ae_eq_comp
    (MemLp.coeFn_toLp (memLp_smul_measure_top (by norm_num)
      (Lp.memLp (LpToLpRestrictCLM _ _ 𝕜 volume ∞ (Set.Iic unitHalf) u))))
  have h3 := measurePreserving_leftHalf.quasiMeasurePreserving.ae_eq_comp
    ((ae_eq_smul_measure_iff (by norm_num)).2 (LpToLpRestrictCLM_coeFn 𝕜 (Set.Iic unitHalf) u))
  rw [LInftyUnitIntervalSquareEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.prodCongr_apply]
  exact (h1.trans h2).trans h3

/-- Almost everywhere on `[0, 1]`, the second coordinate of `LInftyUnitIntervalSquareEquiv 𝕜 u`
evaluates `u` on the right half `(1 / 2, 1]` via `s ↦ u ((s + 1) / 2)`. -/
theorem coeFn_LInftyUnitIntervalSquareEquiv_snd (𝕜 : Type u) [RCLike 𝕜]
    (u : Lp 𝕜 ∞ (volume : Measure unitInterval)) :
    ((LInftyUnitIntervalSquareEquiv 𝕜 u).2 : unitInterval → 𝕜) =ᵐ[volume]
      fun s ↦ u ⟨((s : ℝ) + 1) / 2, by linarith [s.property.1], by linarith [s.property.2]⟩ := by
  set uR := LpToLpRestrictCLM unitInterval 𝕜 𝕜 volume ∞ (Set.Iic unitHalf)ᶜ u
  set uC := TauCeti.castLpₗᵢ (𝕜 := 𝕜)
    (congrArg (volume : Measure unitInterval).restrict compl_Iic) uR
  have h1 := coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := 𝕜) measurePreserving_rightHalf
    measurePreserving_rightHalfInv rightHalf_comp_rightHalfInv_ae
    (lpInftySmulMeasureEquiv 𝕜 _ 2 (by norm_num) uC)
  have h2 := measurePreserving_rightHalf.quasiMeasurePreserving.ae_eq_comp
    (MemLp.coeFn_toLp (memLp_smul_measure_top (by norm_num) (Lp.memLp uC)))
  have hc : (uC : unitInterval → 𝕜) =ᵐ[(volume : Measure unitInterval).restrict (Set.Ioi unitHalf)]
      ⇑uR := Filter.Eventually.of_forall (TauCeti.coeFn_castLpₗᵢ (𝕜 := 𝕜) _ uR)
  have h3 : (uC : unitInterval → 𝕜) =ᵐ[(volume : Measure unitInterval).restrict (Set.Ioi unitHalf)]
      ⇑u :=
    hc.trans (by simpa only [compl_Iic] using LpToLpRestrictCLM_coeFn 𝕜 (Set.Iic unitHalf)ᶜ u)
  have h4 := measurePreserving_rightHalf.quasiMeasurePreserving.ae_eq_comp
    ((ae_eq_smul_measure_iff (by norm_num)).2 h3)
  rw [LInftyUnitIntervalSquareEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.prodCongr_apply]
  exact ((h1.trans h2).trans h4).trans
    (Filter.Eventually.of_forall fun s ↦ congrArg (⇑u) (Subtype.ext (rightHalf_coe s)))

/-- **Isometric squareness of `L^∞([0, 1], 𝕜)`.** Over `𝕜 ∈ {ℝ, ℂ}`, the Banach space
`Lp 𝕜 ∞ (volume : Measure unitInterval)` is linearly isometric to its `ℓ_∞`-direct square. -/
theorem isIsometricallySquare_LInfty_unitInterval (𝕜 : Type u) [RCLike 𝕜] :
    NormedSpace.IsIsometricallySquare 𝕜 (Lp 𝕜 ∞ (volume : Measure unitInterval)) :=
  NormedSpace.isIsometricallySquare_iff_prod.2 ⟨LInftyUnitIntervalSquareEquiv 𝕜⟩

end IsometricSquareness

section OneInjectivity

private noncomputable def dyadicCellAvgCLM (𝕜 : Type u) [RCLike 𝕜] (m : ℕ) :
    Lp 𝕜 ∞ (volume : Measure unitInterval) →L[𝕜] 𝕜 :=
  ((((volume : Measure unitInterval).real (TauCeti.unitInterval.dyadicCell m))⁻¹ : ℝ) : 𝕜) •
    Set.setIntegralLp (𝕜 := 𝕜) (TauCeti.unitInterval.dyadicCell m) (measure_lt_top _ _)

private theorem dyadicCellAvgCLM_apply {𝕜 : Type u} [RCLike 𝕜] (m : ℕ)
    (u : Lp 𝕜 ∞ (volume : Measure unitInterval)) :
    dyadicCellAvgCLM 𝕜 m u = ⨍ x in TauCeti.unitInterval.dyadicCell m, u x ∂volume := by
  rw [dyadicCellAvgCLM, smul_apply, Set.setIntegralLp_apply, setAverage_eq,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]

private theorem norm_dyadicCellAvgCLM_le_one (𝕜 : Type u) [RCLike 𝕜] (m : ℕ) :
    ‖dyadicCellAvgCLM 𝕜 m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul, dyadicCellAvgCLM_apply, setAverage_eq]
  set s : Set unitInterval := TauCeti.unitInterval.dyadicCell m
  have hae : ∀ᵐ x ∂(volume : Measure unitInterval).restrict s, ‖u x‖ ≤ ‖u‖ := by
    filter_upwards [ae_restrict_of_ae (ae_le_eLpNormEssSup (f := ⇑u) (μ := volume))] with x hx
    have h1 : ‖u x‖ₑ ≤ eLpNorm (⇑u) ∞ volume := by
      rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
    simpa [Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) h1
  have hint : Integrable (fun x ↦ ‖u x‖) ((volume : Measure unitInterval).restrict s) :=
    ((Lp.memLp u).mono_exponent le_top).integrable le_rfl |>.norm.integrableOn
  have hle : ‖∫ x in s, u x ∂volume‖ ≤ volume.real s * ‖u‖ := by
    calc ‖∫ x in s, u x ∂volume‖
        ≤ ∫ x in s, ‖u x‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in s, ‖u‖ ∂volume :=
          integral_mono_ae hint (integrableOn_const (measure_lt_top _ _).ne) hae
      _ = volume.real s * ‖u‖ := by rw [setIntegral_const, smul_eq_mul]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := (volume : Measure unitInterval)) (s := s))
      with h0 | hpos
  · rw [← h0, inv_zero, zero_mul]; exact norm_nonneg u
  · calc (volume.real s)⁻¹ * ‖∫ x in s, u x ∂volume‖
        ≤ (volume.real s)⁻¹ * (volume.real s * ‖u‖) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hpos.le)
      _ = ‖u‖ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private theorem tendsto_limUnder_of_norm_le {𝕜 : Type u} [RCLike 𝕜]
    (U : Ultrafilter ℕ) {a : ℕ → 𝕜} {R : ℝ} (hR : ∀ N, ‖a N‖ ≤ R) :
    Tendsto a U (𝓝 (Filter.limUnder (U : Filter ℕ) a)) ∧
      ‖Filter.limUnder (U : Filter ℕ) a‖ ≤ R := by
  have _ : ProperSpace 𝕜 := FiniteDimensional.proper_real 𝕜
  have hmem : Metric.closedBall (0 : 𝕜) R ∈ U.map a := by
    change a ⁻¹' Metric.closedBall (0 : 𝕜) R ∈ (U : Filter ℕ)
    exact Filter.mem_of_superset Filter.univ_mem fun N _ ↦ mem_closedBall_zero_iff.2 (hR N)
  obtain ⟨x, hxR, hxt⟩ := (isCompact_closedBall (0 : 𝕜) R).ultrafilter_le_nhds' (U.map a) hmem
  have hxt' : Tendsto a U (𝓝 x) := hxt
  rw [hxt'.limUnder_eq]
  exact ⟨hxt', mem_closedBall_zero_iff.1 hxR⟩

private theorem biUnion_dyadicCell_Ico {M : ℕ} (hM : 0 < M) :
    (⋃ m ∈ Finset.Ico M (2 * M), TauCeti.unitInterval.dyadicCell m) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_univ, iff_true]
  exact ⟨TauCeti.unitInterval.dyadicAtom M x, TauCeti.unitInterval.dyadicAtom_mem_Ico hM x,
    TauCeti.unitInterval.mem_dyadicCell_dyadicAtom M x⟩

private theorem pairwiseDisjoint_dyadicCell_Ico {M : ℕ} :
    (Finset.Ico M (2 * M) : Set ℕ).PairwiseDisjoint TauCeti.unitInterval.dyadicCell := by
  intro m₁ hm₁ m₂ hm₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (((TauCeti.unitInterval.dyadicAtom_eq_iff (Finset.mem_Ico.1 hm₁)).2 hx₁).symm.trans
    ((TauCeti.unitInterval.dyadicAtom_eq_iff (Finset.mem_Ico.1 hm₂)).2 hx₂))

private theorem integral_dyadicStep_eq_integral_condExp {𝕜 : Type u} [RCLike 𝕜]
    (u : Lp 𝕜 ∞ (volume : Measure unitInterval)) (h : Lp 𝕜 1 (volume : Measure unitInterval))
    {M : ℕ} (hM : 0 < M) {c : ℕ → 𝕜}
    (hc : ∀ m, c m = ⨍ y in TauCeti.unitInterval.dyadicCell m, u y ∂volume)
    (hint : Integrable (fun x ↦ c (TauCeti.unitInterval.dyadicAtom M x) * h x)
      (volume : Measure unitInterval)) :
    ∫ x, c (TauCeti.unitInterval.dyadicAtom M x) * h x ∂volume =
      ∫ y, u y * (volume[(⇑h : unitInterval → 𝕜) |
        TauCeti.unitInterval.dyadicFiltration M]) y ∂volume := by
  have hcond :=
    TauCeti.unitInterval.condExp_dyadicFiltration_ae_eq M (memLp_one_iff_integrable.1 (Lp.memLp h))
  have havg_int : Integrable
      (fun y ↦ u y * ⨍ x in TauCeti.unitInterval.dyadicCell
        (TauCeti.unitInterval.dyadicAtom M y), h x ∂volume) (volume : Measure unitInterval) :=
    (Lp.memLp u).integrable_mul (memLp_one_iff_integrable.2 (integrable_condExp.congr hcond))
  calc ∫ x, c (TauCeti.unitInterval.dyadicAtom M x) * h x ∂volume
      = ∫ x in (⋃ m ∈ Finset.Ico M (2 * M), TauCeti.unitInterval.dyadicCell m),
          c (TauCeti.unitInterval.dyadicAtom M x) * h x ∂volume := by
        rw [biUnion_dyadicCell_Ico hM, setIntegral_univ]
    _ = ∑ m ∈ Finset.Ico M (2 * M),
          ∫ x in TauCeti.unitInterval.dyadicCell m,
            c (TauCeti.unitInterval.dyadicAtom M x) * h x ∂volume :=
        integral_biUnion_finset _ (fun m _ ↦ TauCeti.unitInterval.measurableSet_dyadicCell m)
          pairwiseDisjoint_dyadicCell_Ico (fun _ _ ↦ hint.integrableOn)
    _ = ∑ m ∈ Finset.Ico M (2 * M),
          ∫ y in TauCeti.unitInterval.dyadicCell m,
            u y * ⨍ x in TauCeti.unitInterval.dyadicCell
              (TauCeti.unitInterval.dyadicAtom M y), h x ∂volume ∂volume := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hcell_meas := TauCeti.unitInterval.measurableSet_dyadicCell m
        have hQ_on : Set.EqOn (fun x ↦ c (TauCeti.unitInterval.dyadicAtom M x) * h x)
            (fun x ↦ (⨍ y in TauCeti.unitInterval.dyadicCell m, u y ∂volume) * h x)
            (TauCeti.unitInterval.dyadicCell m) := fun x hx ↦ by
          simp only [(TauCeti.unitInterval.dyadicAtom_eq_iff (Finset.mem_Ico.1 hm)).2 hx, hc m]
        have hR_on : Set.EqOn
            (fun y ↦ u y * ⨍ x in TauCeti.unitInterval.dyadicCell
              (TauCeti.unitInterval.dyadicAtom M y), h x ∂volume)
            (fun y ↦ u y * ⨍ x in TauCeti.unitInterval.dyadicCell m, h x ∂volume)
            (TauCeti.unitInterval.dyadicCell m) := fun y hy ↦ by
          simp only [(TauCeti.unitInterval.dyadicAtom_eq_iff (Finset.mem_Ico.1 hm)).2 hy]
        rw [setIntegral_congr_fun hcell_meas hQ_on, setIntegral_congr_fun hcell_meas hR_on,
          integral_const_mul, integral_mul_const, setAverage_eq, setAverage_eq,
          RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
          smul_eq_mul, smul_eq_mul]
        ring
    _ = ∫ y in (⋃ m ∈ Finset.Ico M (2 * M), TauCeti.unitInterval.dyadicCell m),
          u y * ⨍ x in TauCeti.unitInterval.dyadicCell
            (TauCeti.unitInterval.dyadicAtom M y), h x ∂volume ∂volume :=
        (integral_biUnion_finset _ (fun m _ ↦ TauCeti.unitInterval.measurableSet_dyadicCell m)
          pairwiseDisjoint_dyadicCell_Ico (fun _ _ ↦ havg_int.integrableOn)).symm
    _ = ∫ y, u y * (volume[(⇑h : unitInterval → 𝕜) |
          TauCeti.unitInterval.dyadicFiltration M]) y ∂volume := by
        rw [biUnion_dyadicCell_Ico hM, setIntegral_univ]
        refine integral_congr_ae ?_
        filter_upwards [hcond] with y hy
        rw [hy]

private theorem tendsto_integral_mul_condExp_dyadicFiltration {𝕜 : Type u} [RCLike 𝕜]
    (u : Lp 𝕜 ∞ (volume : Measure unitInterval)) (h : Lp 𝕜 1 (volume : Measure unitInterval)) :
    Tendsto
      (fun N : ℕ ↦ ∫ y, u y * (volume[(⇑h : unitInterval → 𝕜) |
        TauCeti.unitInterval.dyadicFiltration (N + 1)]) y ∂volume)
      Filter.atTop (𝓝 (∫ y, u y * h y ∂volume)) := by
  have hconv : Tendsto
      (fun N : ℕ ↦ eLpNorm
        (volume[(⇑h : unitInterval → 𝕜) | TauCeti.unitInterval.dyadicFiltration (N + 1)] - ⇑h)
        1 (volume : Measure unitInterval))
      Filter.atTop (𝓝 0) :=
    (TauCeti.unitInterval.tendsto_eLpNorm_condExp_dyadicFiltration le_rfl ENNReal.one_ne_top
      (Lp.memLp h)).comp (tendsto_add_atTop_nat 1)
  have hmul_zero : Tendsto
      (fun N : ℕ ↦ eLpNorm (⇑u) ∞ (volume : Measure unitInterval) *
        eLpNorm
          (volume[(⇑h : unitInterval → 𝕜) | TauCeti.unitInterval.dyadicFiltration (N + 1)] - ⇑h)
          1 (volume : Measure unitInterval))
      Filter.atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul hconv (Or.inr (Lp.eLpNorm_ne_top u)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hmul_zero.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with N hN
  rw [_root_.dist_eq_norm]
  have hdiff : (∫ y, u y * (volume[(⇑h : unitInterval → 𝕜) |
        TauCeti.unitInterval.dyadicFiltration (N + 1)]) y ∂volume) -
      ∫ y, u y * h y ∂volume =
      ∫ y, u y * (volume[(⇑h : unitInterval → 𝕜) |
        TauCeti.unitInterval.dyadicFiltration (N + 1)] y - h y) ∂volume := by
    have hint1 : Integrable (fun y ↦ u y * (volume[(⇑h : unitInterval → 𝕜) |
        TauCeti.unitInterval.dyadicFiltration (N + 1)]) y) (volume : Measure unitInterval) :=
      (Lp.memLp u).integrable_mul (memLp_one_iff_integrable.2 integrable_condExp)
    have hint2 : Integrable (fun y ↦ u y * h y) (volume : Measure unitInterval) :=
      (Lp.memLp u).integrable_mul (Lp.memLp h)
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hen : ‖(∫ y, u y * (volume[(⇑h : unitInterval → 𝕜) |
        TauCeti.unitInterval.dyadicFiltration (N + 1)]) y ∂volume) -
      ∫ y, u y * h y ∂volume‖ₑ < ENNReal.ofReal ε := by
    rw [hdiff]; exact (TauCeti.enorm_integral_mul_le (p := ∞) (q := 1)).trans_lt hN
  rw [← ofReal_norm] at hen
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 hen

/-- **`1`-injectivity of `L^∞([0, 1], 𝕜)`.** Over `𝕜 ∈ {ℝ, ℂ}`, the Banach space
`Lp 𝕜 ∞ (volume : Measure unitInterval)` is `1`-injective: every continuous `𝕜`-linear operator
from a subspace of a Banach space into `L^∞([0, 1], 𝕜)` extends to the ambient space without
increasing its operator norm. -/
theorem isBanachInjective_one_LInfty_unitInterval (𝕜 : Type u) [RCLike 𝕜] :
    NormedSpace.IsBanachInjective 𝕜 1 (Lp 𝕜 ∞ (volume : Measure unitInterval)) := by
  rw [NormedSpace.isBanachInjective_iff]
  intro Z _ _ _ E T
  choose ψ hψ_ext hψ_norm using fun m : ℕ ↦
    exists_extension_norm_eq E ((dyadicCellAvgCLM 𝕜 m).comp T)
  have hψ_le : ∀ m : ℕ, ‖ψ m‖ ≤ ‖T‖ := fun m ↦ by
    rw [hψ_norm m]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_dyadicCellAvgCLM_le_one 𝕜 m) (norm_nonneg T)).trans_eq
        (one_mul _))
  let Q : ℕ → Z → unitInterval → 𝕜 := fun N z x ↦ ψ (TauCeti.unitInterval.dyadicAtom N x) z
  have hQ_bound : ∀ N z x, ‖Q N z x‖ ≤ ‖T‖ * ‖z‖ := fun N z x ↦
    ((ψ _).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hψ_le _) (norm_nonneg z))
  have hQ_memLp : ∀ N z, MemLp (Q N z) ∞ (volume : Measure unitInterval) := fun N z ↦
    memLp_top_of_bound
      ((StronglyMeasurable.of_discrete (f := fun m : ℕ ↦ ψ m z)).comp_measurable
        (TauCeti.unitInterval.measurable_dyadicAtom N)).aestronglyMeasurable
      (‖T‖ * ‖z‖) (ae_of_all _ (hQ_bound N z))
  have hQh_int : ∀ N z (h : Lp 𝕜 1 (volume : Measure unitInterval)),
      Integrable (fun x ↦ Q N z x * h x) (volume : Measure unitInterval) := fun N z h ↦
    (hQ_memLp N z).integrable_mul (Lp.memLp h)
  have hQh_norm : ∀ N z (h : Lp 𝕜 1 (volume : Measure unitInterval)),
      ‖∫ x, Q N z x * h x ∂volume‖ ≤ (‖T‖ * ‖z‖) * ‖h‖ := fun N z h ↦ by
    have hen : ‖∫ x, Q N z x * h x ∂volume‖ₑ ≤ ENNReal.ofReal (‖T‖ * ‖z‖) * ‖h‖ₑ := by
      calc ‖∫ x, Q N z x * h x ∂volume‖ₑ
          ≤ eLpNorm (Q N z) ∞ volume * eLpNorm (⇑h) 1 volume :=
            TauCeti.enorm_integral_mul_le (p := ∞) (q := 1)
        _ ≤ ENNReal.ofReal (‖T‖ * ‖z‖) * ‖h‖ₑ := by
            rw [← MeasureTheory.Lp.eNorm_def]
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [eLpNorm_exponent_top (hQ_memLp N z).aestronglyMeasurable]
            exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ (hQ_bound N z))
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hen
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg T) (norm_nonneg z)),
      toReal_eNorm, toReal_eNorm] at hreal
  let U : Ultrafilter ℕ := Ultrafilter.of (Filter.atTop : Filter ℕ)
  let pairSeq : Z → Lp 𝕜 1 (volume : Measure unitInterval) → ℕ → 𝕜 :=
    fun z h N ↦ ∫ x, Q (N + 1) z x * h x ∂volume
  let Λfun : Z → Lp 𝕜 1 (volume : Measure unitInterval) → 𝕜 :=
    fun z h ↦ Filter.limUnder (U : Filter ℕ) (pairSeq z h)
  have hΛ_tendsto : ∀ z h, Tendsto (pairSeq z h) U (𝓝 (Λfun z h)) := fun z h ↦
    (tendsto_limUnder_of_norm_le U fun N ↦ hQh_norm (N + 1) z h).1
  have hΛ_norm : ∀ z h, ‖Λfun z h‖ ≤ (‖T‖ * ‖z‖) * ‖h‖ := fun z h ↦
    (tendsto_limUnder_of_norm_le U fun N ↦ hQh_norm (N + 1) z h).2
  let Λdual : Z → StrongDual 𝕜 (Lp 𝕜 1 (volume : Measure unitInterval)) := fun z ↦
    LinearMap.mkContinuous
      { toFun := Λfun z
        map_add' := fun h₁ h₂ ↦ by
          have heq : pairSeq z (h₁ + h₂) = fun N ↦ pairSeq z h₁ N + pairSeq z h₂ N := by
            ext N; dsimp only [pairSeq]
            rw [← integral_add (hQh_int (N + 1) z h₁) (hQh_int (N + 1) z h₂)]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add h₁ h₂] with x hx
            rw [hx, Pi.add_apply, mul_add]
          exact (heq ▸ (hΛ_tendsto z h₁).add (hΛ_tendsto z h₂)).limUnder_eq
        map_smul' := fun c h ↦ by
          have heq : pairSeq z (c • h) = fun N ↦ c * pairSeq z h N := by
            ext N; dsimp only [pairSeq]; rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c h] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul]; ring
          exact (heq ▸ (hΛ_tendsto z h).const_mul c).limUnder_eq }
      (‖T‖ * ‖z‖) (hΛ_norm z)
  have hΛdual_norm : ∀ z : Z, ‖Λdual z‖ ≤ ‖T‖ * ‖z‖ := fun z ↦
    LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg z)) _
  let Λ : Z →L[𝕜] StrongDual 𝕜 (Lp 𝕜 1 (volume : Measure unitInterval)) :=
    LinearMap.mkContinuous
      { toFun := Λdual
        map_add' := fun z₁ z₂ ↦ by
          ext h; change Λfun (z₁ + z₂) h = Λfun z₁ h + Λfun z₂ h
          have heq : pairSeq (z₁ + z₂) h = fun N ↦ pairSeq z₁ h N + pairSeq z₂ h N := by
            ext N; dsimp only [pairSeq]
            rw [← integral_add (hQh_int (N + 1) z₁ h) (hQh_int (N + 1) z₂ h)]
            exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [Q, map_add, add_mul])
          exact (heq ▸ (hΛ_tendsto z₁ h).add (hΛ_tendsto z₂ h)).limUnder_eq
        map_smul' := fun c z ↦ by
          ext h; change Λfun (c • z) h = c * Λfun z h
          have heq : pairSeq (c • z) h = fun N ↦ c * pairSeq z h N := by
            ext N; dsimp only [pairSeq]; rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun _ ↦ by
              simp only [Q, map_smul, smul_eq_mul, mul_assoc])
          exact (heq ▸ (hΛ_tendsto z h).const_mul c).limUnder_eq }
      ‖T‖ hΛdual_norm
  let eDual :=
    MeasureTheory.Lp.dualEquiv 𝕜 (volume : Measure unitInterval) ∞ 1 ENNReal.one_ne_top
  let T' : Z →L[𝕜] Lp 𝕜 ∞ (volume : Measure unitInterval) :=
    eDual.symm.toLinearIsometry.toContinuousLinearMap.comp Λ
  refine ⟨T', ?_, ?_⟩
  · intro e
    apply eDual.injective
    ext h
    change eDual (eDual.symm (Λ e)) h = eDual (T e) h
    rw [LinearIsometryEquiv.apply_symm_apply, MeasureTheory.Lp.dualEquiv_apply]
    change Λfun e h = ∫ x, T e x * h x ∂volume
    have hseq_eq : pairSeq e h = fun N ↦ ∫ y, T e y * (volume[(⇑h : unitInterval → 𝕜) |
        TauCeti.unitInterval.dyadicFiltration (N + 1)]) y ∂volume := funext fun N ↦
      integral_dyadicStep_eq_integral_condExp (T e) h (Nat.succ_pos N)
        (fun m ↦ by simpa [dyadicCellAvgCLM_apply] using hψ_ext m e) (hQh_int (N + 1) e h)
    have htendsto : Tendsto (pairSeq e h) Filter.atTop (𝓝 (∫ y, T e y * h y ∂volume)) :=
      hseq_eq ▸ tendsto_integral_mul_condExp_dyadicFiltration (T e) h
    exact (htendsto.mono_left (Ultrafilter.of_le Filter.atTop)).limUnder_eq
  · rw [one_mul]
    have hΛ_le : ‖Λ‖ ≤ ‖T‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun z ↦ ?_).trans hΛ_le
    simpa [T'] using Λ.le_opNorm z

end OneInjectivity

section RestrictIccAndMutualComplementation

/-- **Isometric squareness of `L^∞(volume.restrict [0, 1], 𝕜)`.** -/
theorem isIsometricallySquare_LInfty_Icc (𝕜 : Type u) [RCLike 𝕜] :
    NormedSpace.IsIsometricallySquare 𝕜
      (Lp 𝕜 ∞ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
  (comapSubtypeEquivₗᵢ 𝕜 (volume : Measure ℝ) measurableSet_Icc).symm.isIsometricallySquare_iff.1
    (isIsometricallySquare_LInfty_unitInterval 𝕜)

/-- **`1`-injectivity of `L^∞(volume.restrict [0, 1], 𝕜)`.** -/
theorem isBanachInjective_one_LInfty_Icc (𝕜 : Type u) [RCLike 𝕜] :
    NormedSpace.IsBanachInjective 𝕜 1
      (Lp 𝕜 ∞ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
  (comapSubtypeEquivₗᵢ 𝕜 (volume : Measure ℝ) measurableSet_Icc).symm.isBanachInjective_iff.1
    (isBanachInjective_one_LInfty_unitInterval 𝕜)

/-- There exists a `1`-complemented subspace of `ℓ_∞(ℕ, 𝕜)` that is linearly isometric to
`L^∞(unitInterval, 𝕜)`. -/
theorem exists_oneComplemented_lp_infty_equiv_LInfty_unitInterval (𝕜 : Type u) [RCLike 𝕜] :
    ∃ M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      M.IsContractiveComplemented ∧ Nonempty (M ≃ₗᵢ[𝕜] Lp 𝕜 ∞ (volume : Measure unitInterval)) := by
  obtain ⟨j⟩ := nonempty_linearIsometry_LInfty_unitInterval_lp_infty 𝕜
  exact ⟨LinearMap.range j.toLinearMap,
    (isBanachInjective_one_LInfty_unitInterval 𝕜).isContractiveComplemented_range_linearIsometry j,
    ⟨j.equivRange.symm⟩⟩

/-- There exists a `1`-complemented subspace of `L^∞(unitInterval, 𝕜)` that is linearly isometric
to `ℓ_∞(ℕ, 𝕜)`. -/
theorem exists_oneComplemented_LInfty_unitInterval_equiv_lp_infty (𝕜 : Type u) [RCLike 𝕜] :
    ∃ M : Submodule 𝕜 (Lp 𝕜 ∞ (volume : Measure unitInterval)),
      M.IsContractiveComplemented ∧ Nonempty (M ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  let j := lpInftyToLInftyUnitInterval 𝕜
  exact ⟨LinearMap.range j.toLinearMap,
    (NormedSpace.isBanachInjective_lp_infty ℕ).isContractiveComplemented_range_linearIsometry j,
    ⟨j.equivRange.symm⟩⟩

/-- There exists a `1`-complemented subspace of `ℓ_∞(ℕ, 𝕜)` that is linearly isometric to
`L^∞(volume.restrict [0, 1], 𝕜)`. -/
theorem exists_oneComplemented_lp_infty_equiv_LInfty_Icc (𝕜 : Type u) [RCLike 𝕜] :
    ∃ M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      M.IsContractiveComplemented ∧
        Nonempty (M ≃ₗᵢ[𝕜] Lp 𝕜 ∞ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_oneComplemented_lp_infty_equiv_LInfty_unitInterval 𝕜
  exact ⟨M, hM,
    ⟨e.trans (comapSubtypeEquivₗᵢ 𝕜 (volume : Measure ℝ) measurableSet_Icc).symm⟩⟩

/-- There exists a `1`-complemented subspace of `L^∞(volume.restrict [0, 1], 𝕜)` that is linearly
isometric to `ℓ_∞(ℕ, 𝕜)`. -/
theorem exists_oneComplemented_LInfty_Icc_equiv_lp_infty (𝕜 : Type u) [RCLike 𝕜] :
    ∃ M : Submodule 𝕜 (Lp 𝕜 ∞ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))),
      M.IsContractiveComplemented ∧ Nonempty (M ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  let j : lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗᵢ[𝕜]
      Lp 𝕜 ∞ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    (comapSubtypeEquivₗᵢ 𝕜 (volume : Measure ℝ) measurableSet_Icc).symm.toLinearIsometry.comp
      (lpInftyToLInftyUnitInterval 𝕜)
  exact ⟨LinearMap.range j.toLinearMap,
    (NormedSpace.isBanachInjective_lp_infty ℕ).isContractiveComplemented_range_linearIsometry j,
    ⟨j.equivRange.symm⟩⟩

end RestrictIccAndMutualComplementation

end MeasureTheory.Lp
