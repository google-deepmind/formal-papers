module

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generalized Young Inverses, Banach Orlicz Spaces, and Conditional Expectation Contraction

Extending `PaperLib.MeasureTheory.Function.OrliczSpace`, this module develops:

1. **Generalized right-continuous Young inverse** `MeasureTheory.youngInv`
   ($\Phi^{-1}(y) = \inf \{x \ge 0 : \Phi(x) > y\}$) for any extended Young function
   $\Phi : \mathbb{R}_{\ge 0} \to [0, \infty]$, establishing monotonicity, left-inverse bound
   $\Phi(\Phi^{-1}(y)) \le y$, right-inverse bound $x \le \Phi^{-1}(\Phi(x))$ when
   $\Phi(x) < \infty$, characterization of $\Phi^{-1}(0) = 0$, and exact formulas for
   `powerYoung` and `barrierYoung`.
2. **Banach quotient Orlicz spaces** `MeasureTheory.OrliczLp` over $\mu$-a.e. equivalence classes
   `α →ₘ[μ] E` for any extended Young function $\Phi$ (`IsYoungFunction Φ`), equipped with the
   Luxemburg norm, normed vector space structure over any normed field `𝕜`, Riesz–Fischer
   completeness `OrliczLp.instCompleteSpace`, and constant indicator embeddings
   `OrliczLp.indicatorConst`.
3. **Conditional expectation contraction in Orlicz spaces** via Fenchel–Moreau polyhedral
   approximants and conditional Jensen's inequality: `MeasureTheory.eLuxemburgNorm_condExp_le`,
   `MeasureTheory.MemOrlicz.condExp`, and the contractive projection
   `MeasureTheory.OrliczLp.condExpCLM`.

## Main declarations

* `MeasureTheory.youngInv`, `MeasureTheory.youngInv_def`, `MeasureTheory.youngInv_apply`,
  `MeasureTheory.IsYoungFunction.monotone_youngInv`,
  `MeasureTheory.IsYoungFunction.apply_youngInv_le`,
  `MeasureTheory.IsYoungFunction.le_youngInv_apply`,
  `MeasureTheory.IsYoungFunction.youngInv_zero_eq_zero_iff`,
  `MeasureTheory.youngInv_powerYoung`, `MeasureTheory.youngInv_barrierYoung`.
* `MeasureTheory.OrliczLp`, `MeasureTheory.MemOrlicz.toOrliczLp`,
  `MeasureTheory.OrliczLp.coeFn_toOrliczLp`, `MeasureTheory.OrliczLp.instNormedAddCommGroup`,
  `MeasureTheory.OrliczLp.instModule`, `MeasureTheory.OrliczLp.instNormedSpace`,
  `MeasureTheory.OrliczLp.instCompleteSpace`, `MeasureTheory.OrliczLp.indicatorConst`.
* `MeasureTheory.eLuxemburgNorm_condExp_le_of_integrable`,
  `MeasureTheory.MemOrlicz.integrable_of_isFiniteMeasure`,
  `MeasureTheory.eLuxemburgNorm_condExp_le`, `MeasureTheory.MemOrlicz.condExp`,
  `MeasureTheory.OrliczLp.condExpCLM`.

## References

* S. Nojoumi, S. Shamsigamchi, *Ascent and descent of WCT operators on Orlicz spaces*,
  arXiv:2305.09364 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section YoungInverse

/-- The *generalized right-continuous inverse* of an extended Young function
`Φ : ℝ≥0 → ℝ≥0∞`, defined for `y : ℝ≥0` as `inf {x ≥ 0 | y < Φ x}`. -/
noncomputable def youngInv (Φ : ℝ≥0 → ℝ≥0∞) (y : ℝ≥0) : ℝ≥0 :=
  sInf {x : ℝ≥0 | (y : ℝ≥0∞) < Φ x}

/-- Definitional unfolding of `MeasureTheory.youngInv`. -/
theorem youngInv_def (Φ : ℝ≥0 → ℝ≥0∞) :
    youngInv Φ = fun y : ℝ≥0 ↦ sInf {x : ℝ≥0 | (y : ℝ≥0∞) < Φ x} := rfl

/-- Pointwise evaluation of `MeasureTheory.youngInv`. -/
@[simp, grind =] theorem youngInv_apply (Φ : ℝ≥0 → ℝ≥0∞) (y : ℝ≥0) :
    youngInv Φ y = sInf {x : ℝ≥0 | (y : ℝ≥0∞) < Φ x} := rfl

private lemma IsYoungFunction.superlevel_nonempty {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (y : ℝ≥0) : {x : ℝ≥0 | (y : ℝ≥0∞) < Φ x}.Nonempty := by
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.tendsto_atTop y)
  exact ⟨M, hM M le_rfl⟩

/-- The generalized inverse `youngInv Φ` is monotone increasing on `ℝ≥0`. -/
theorem IsYoungFunction.monotone_youngInv {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    Monotone (youngInv Φ) := by
  intro y₁ y₂ hy
  refine csInf_le_csInf (OrderBot.bddBelow _) (hΦ.superlevel_nonempty y₂) fun x hx ↦ ?_
  exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 hy) hx

/-- Left-inverse bound: `Φ (youngInv Φ y) ≤ y` for every `y : ℝ≥0`. -/
theorem IsYoungFunction.apply_youngInv_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (y : ℝ≥0) : Φ (youngInv Φ y) ≤ (y : ℝ≥0∞) := by
  set x₀ := youngInv Φ y
  rcases eq_or_ne x₀ 0 with hx0 | hx0
  · rw [hx0, hΦ.map_zero]; exact bot_le
  have hx₀_pos : 0 < x₀ := pos_iff_ne_zero.2 hx0
  let s : ℕ → ℝ≥0 := fun n ↦ x₀ * (1 - 1 / ((n : ℝ≥0) + 2))
  have hs_lt : ∀ n, s n < x₀ := fun n ↦ mul_lt_of_lt_one_right hx₀_pos <| by
    have h2 : (1 : ℝ≥0) < (n : ℝ≥0) + 2 := by exact_mod_cast (by omega : 1 < n + 2)
    exact tsub_lt_self zero_lt_one (one_div_pos.2 (zero_lt_one.trans h2))
  have hΦs_le : ∀ n, Φ (s n) ≤ (y : ℝ≥0∞) := fun n ↦ by
    by_contra! hgt
    exact (hs_lt n).not_ge (csInf_le (OrderBot.bddBelow _) hgt)
  have htend_s : Tendsto s atTop (𝓝 x₀) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ≥0) + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp
        (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h1
    have h1 : Tendsto (fun n : ℕ ↦ x₀ * (1 - 1 / ((n : ℝ≥0) + 2))) atTop (𝓝 (x₀ * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
    simpa [s] using h1
  have htend_within : Tendsto s atTop (𝓝[≤] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_s
      (Eventually.of_forall fun n ↦ (hs_lt n).le)
  exact le_of_tendsto ((hΦ.continuousWithinAt_Iic x₀).tendsto.comp htend_within)
    (Eventually.of_forall hΦs_le)

/-- Right-inverse bound: `x ≤ youngInv Φ (Φ x).toNNReal` whenever `Φ x < ∞`. -/
theorem IsYoungFunction.le_youngInv_apply {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {x : ℝ≥0} (hx : Φ x < ∞) : x ≤ youngInv Φ (Φ x).toNNReal := by
  refine le_csInf (hΦ.superlevel_nonempty _) fun z hz ↦ ?_
  rw [ENNReal.coe_toNNReal hx.ne] at hz
  by_contra! hzx
  exact hz.not_ge (hΦ.monotone hzx.le)

/-- `youngInv Φ 0 = 0` if and only if `Φ` vanishes only at `0`. -/
theorem IsYoungFunction.youngInv_zero_eq_zero_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    youngInv Φ 0 = 0 ↔ ∀ x : ℝ≥0, 0 < x → 0 < Φ x := by
  constructor
  · intro h0 x hx
    by_contra! hle
    have hΦx0 : Φ x = 0 := nonpos_iff_eq_zero.1 hle
    have hx_le := hΦ.le_youngInv_apply (hΦx0 ▸ ENNReal.zero_lt_top)
    rw [hΦx0, ENNReal.toNNReal_zero, h0] at hx_le
    exact hx.not_ge hx_le
  · intro hpos
    refine nonpos_iff_eq_zero.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    have hmem : ε ∈ {x : ℝ≥0 | ((0 : ℝ≥0) : ℝ≥0∞) < Φ x} := by
      simpa using hpos ε hε
    exact csInf_le (OrderBot.bddBelow _) hmem

/-- Exact generalized inverse of `powerYoung p` (`0 < p`):
`youngInv (powerYoung p) y = y ^ (1 / p)`. -/
theorem youngInv_powerYoung {p : ℝ} (hp : 0 < p) (y : ℝ≥0) :
    youngInv (powerYoung p) y = y ^ (1 / p) := by
  have hsuper : {x : ℝ≥0 | (y : ℝ≥0∞) < powerYoung p x} = Ioi (y ^ (1 / p)) := by
    ext x
    simp only [Set.mem_ofPred_eq, powerYoung_apply, mem_Ioi]
    rw [← ENNReal.coe_rpow_of_nonneg _ hp.le, ENNReal.coe_lt_coe]
    constructor
    · intro h
      have h1 := NNReal.rpow_lt_rpow h (one_div_pos.2 hp)
      rwa [← NNReal.rpow_mul, mul_one_div_cancel hp.ne', NNReal.rpow_one] at h1
    · intro h
      have h1 := NNReal.rpow_lt_rpow h hp
      rwa [← NNReal.rpow_mul, one_div_mul_cancel hp.ne', NNReal.rpow_one] at h1
  rw [youngInv_apply, hsuper, csInf_Ioi]

/-- Exact generalized inverse of `barrierYoung`: `youngInv barrierYoung y = 1`. -/
theorem youngInv_barrierYoung (y : ℝ≥0) : youngInv barrierYoung y = 1 := by
  have hsuper : {x : ℝ≥0 | (y : ℝ≥0∞) < barrierYoung x} = Ioi 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, barrierYoung_apply, mem_Ioi]
    split_ifs with hx
    · simp [hx.not_gt]
    · simp [not_le.1 hx]
  rw [youngInv_apply, hsuper, csInf_Ioi]

end YoungInverse

section OrliczBanachSpace

/-- The *Orlicz space* `OrliczLp Φ E μ` of `μ`-a.e. equivalence classes in `α →ₘ[μ] E` having
finite Luxemburg norm with respect to an extended Young function `Φ` (`IsYoungFunction Φ`). -/
def OrliczLp {α : Type*} (E : Type*) [MeasurableSpace α] [NormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (hΦ : IsYoungFunction Φ) (μ : Measure α := by volume_tac) :
    AddSubgroup (α →ₘ[μ] E) where
  carrier := {f | eLuxemburgNorm Φ f μ < ∞}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eLuxemburgNorm_congr_ae AEEqFun.coeFn_zero,
      eLuxemburgNorm_zero_of_map_zero hΦ.map_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eLuxemburgNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eLuxemburgNorm_add_le hΦ f.aestronglyMeasurable g.aestronglyMeasurable).trans_lt
      (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  neg_mem' {f} hf := by
    rwa [Set.mem_ofPred_eq, eLuxemburgNorm_congr_ae (AEEqFun.coeFn_neg f), eLuxemburgNorm_neg]

section QuotientOrliczLp

variable {α 𝕜 E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {Φ : ℝ≥0 → ℝ≥0∞} {hΦ : IsYoungFunction Φ} {μ : Measure α}

/-- Construct an element of `OrliczLp E Φ hΦ μ` from a representative function in `MemOrlicz`. -/
noncomputable def MemOrlicz.toOrliczLp (hΦ : IsYoungFunction Φ) (f : α → E) (hf : MemOrlicz Φ f μ) :
    OrliczLp E Φ hΦ μ :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, by
    change eLuxemburgNorm Φ (AEEqFun.mk f hf.aestronglyMeasurable) μ < ∞
    rw [eLuxemburgNorm_congr_ae (AEEqFun.coeFn_mk f hf.aestronglyMeasurable)]
    exact hf.eLuxemburgNorm_lt_top⟩

namespace OrliczLp

/-- Coercion of an element of `OrliczLp E Φ hΦ μ` to its canonical `AEEqFun` representative. -/
noncomputable instance instCoeFun : CoeFun (OrliczLp E Φ hΦ μ) (fun _ ↦ α → E) :=
  ⟨fun f ↦ ((f : α →ₘ[μ] E) : α → E)⟩

@[ext high] theorem ext {f g : OrliczLp E Φ hΦ μ} (h : (f : α → E) =ᵐ[μ] g) : f = g := by
  ext; exact h

@[simp, grind =] theorem mem_iff {f : α →ₘ[μ] E} :
    f ∈ OrliczLp E Φ hΦ μ ↔ eLuxemburgNorm Φ f μ < ∞ := Iff.rfl

/-- Every element of `OrliczLp E Φ hΦ μ` has finite extended Luxemburg norm. -/
theorem eLuxemburgNorm_lt_top (f : OrliczLp E Φ hΦ μ) : eLuxemburgNorm Φ f μ < ∞ := f.prop

/-- The extended Luxemburg norm of an element of `OrliczLp E Φ hΦ μ` is non-top. -/
theorem eLuxemburgNorm_ne_top (f : OrliczLp E Φ hΦ μ) : eLuxemburgNorm Φ f μ ≠ ∞ :=
  (eLuxemburgNorm_lt_top f).ne

/-- Representatives of `OrliczLp E Φ hΦ μ` are strongly measurable. -/
@[fun_prop] protected theorem stronglyMeasurable (f : OrliczLp E Φ hΦ μ) :
    StronglyMeasurable f := f.val.stronglyMeasurable

/-- Representatives of `OrliczLp E Φ hΦ μ` are `μ`-a.e. strongly measurable. -/
@[fun_prop] protected theorem aestronglyMeasurable (f : OrliczLp E Φ hΦ μ) :
    AEStronglyMeasurable f μ := f.val.aestronglyMeasurable

/-- Every element of `OrliczLp E Φ hΦ μ` satisfies `MemOrlicz`. -/
protected theorem memOrlicz (f : OrliczLp E Φ hΦ μ) : MemOrlicz Φ f μ :=
  memOrlicz_iff.2 ⟨OrliczLp.aestronglyMeasurable f, eLuxemburgNorm_lt_top f⟩

/-- The representative of `0` in `OrliczLp E Φ hΦ μ` vanishes `μ`-a.e. -/
theorem coeFn_zero : ⇑(0 : OrliczLp E Φ hΦ μ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero

/-- The representative of `-f` in `OrliczLp E Φ hΦ μ` equals `-⇑f` `μ`-a.e. -/
theorem coeFn_neg (f : OrliczLp E Φ hΦ μ) : ⇑(-f) =ᵐ[μ] -f := AEEqFun.coeFn_neg _

/-- The representative of `f + g` in `OrliczLp E Φ hΦ μ` equals `⇑f + ⇑g` `μ`-a.e. -/
theorem coeFn_add (f g : OrliczLp E Φ hΦ μ) : ⇑(f + g) =ᵐ[μ] f + g := AEEqFun.coeFn_add _ _

/-- The representative of `f - g` in `OrliczLp E Φ hΦ μ` equals `⇑f - ⇑g` `μ`-a.e. -/
theorem coeFn_sub (f g : OrliczLp E Φ hΦ μ) : ⇑(f - g) =ᵐ[μ] f - g := AEEqFun.coeFn_sub _ _

/-- The representative of a finite sum in `OrliczLp E Φ hΦ μ` equals the pointwise sum `μ`-a.e. -/
theorem coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → OrliczLp E Φ hΦ μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, ⇑(f i) := by
  simpa using AEEqFun.coeFn_finsetSum s (fun i ↦ (f i : α →ₘ[μ] E))

/-- The representative of `hf.toOrliczLp hΦ f` agrees `μ`-a.e. with `f`. -/
theorem coeFn_toOrliczLp {f : α → E} (hf : MemOrlicz Φ f μ) :
    ⇑(hf.toOrliczLp hΦ f) =ᵐ[μ] f := AEEqFun.coeFn_mk f hf.aestronglyMeasurable

/-- Almost-everywhere equal `MemOrlicz` functions yield equal elements of `OrliczLp E Φ hΦ μ`. -/
theorem toOrliczLp_congr {f g : α → E} (hf : MemOrlicz Φ f μ) (hg : MemOrlicz Φ g μ)
    (hfg : f =ᵐ[μ] g) : hf.toOrliczLp hΦ f = hg.toOrliczLp hΦ g :=
  ext <| (coeFn_toOrliczLp hf).trans (hfg.trans (coeFn_toOrliczLp hg).symm)

@[simp] theorem toOrliczLp_coeFn (f : OrliczLp E Φ hΦ μ) :
    (OrliczLp.memOrlicz f).toOrliczLp hΦ f = f := ext (coeFn_toOrliczLp _)

/-- Luxemburg norm `(eLuxemburgNorm Φ f μ).toReal` on `OrliczLp E Φ hΦ μ`. -/
noncomputable instance instNorm : Norm (OrliczLp E Φ hΦ μ) where
  norm f := (eLuxemburgNorm Φ f μ).toReal

/-- Nonnegative Luxemburg norm on `OrliczLp E Φ hΦ μ`. -/
noncomputable instance instNNNorm : NNNorm (OrliczLp E Φ hΦ μ) where
  nnNorm f := ⟨‖f‖, ENNReal.toReal_nonneg⟩

/-- Metric distance induced by the Luxemburg norm on `OrliczLp E Φ hΦ μ`. -/
noncomputable instance instDist : Dist (OrliczLp E Φ hΦ μ) where dist f g := ‖-f + g‖

/-- Extended metric distance induced by `eLuxemburgNorm` on `OrliczLp E Φ hΦ μ`. -/
noncomputable instance instEDist : EDist (OrliczLp E Φ hΦ μ) where
  edist f g := eLuxemburgNorm Φ (-⇑f + ⇑g) μ

/-- Definitional unfolding of the Luxemburg norm on `OrliczLp E Φ hΦ μ`. -/
theorem norm_def (f : OrliczLp E Φ hΦ μ) : ‖f‖ = (eLuxemburgNorm Φ f μ).toReal := rfl

@[simp] theorem norm_toOrliczLp {f : α → E} (hf : MemOrlicz Φ f μ) :
    ‖hf.toOrliczLp hΦ f‖ = (eLuxemburgNorm Φ f μ).toReal := by
  rw [norm_def, eLuxemburgNorm_congr_ae (coeFn_toOrliczLp hf)]

/-- An element of `OrliczLp E Φ hΦ μ` is zero if and only if its representative vanishes `μ`-a.e. -/
theorem eq_zero_iff_ae_eq_zero {f : OrliczLp E Φ hΦ μ} : f = 0 ↔ (f : α → E) =ᵐ[μ] 0 := by
  rw [OrliczLp.ext_iff]; exact EventuallyEq.congr_right coeFn_zero

/-- Compatibility of `edist` and `dist` on `OrliczLp E Φ hΦ μ`. -/
protected theorem edist_dist (f g : OrliczLp E Φ hΦ μ) : edist f g = .ofReal (dist f g) := by
  change eLuxemburgNorm Φ (-⇑f + ⇑g) μ = .ofReal (eLuxemburgNorm Φ ⇑(-f + g) μ).toReal
  rw [ENNReal.ofReal_toReal (eLuxemburgNorm_ne_top (-f + g))]
  exact eLuxemburgNorm_congr_ae ((coeFn_add (-f) g).trans ((coeFn_neg f).add .rfl)).symm

/-- `OrliczLp E Φ hΦ μ` is a normed abelian group under the Luxemburg norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (OrliczLp E Φ hΦ μ) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : OrliczLp E Φ hΦ μ → ℝ)
        map_zero' := by
          rw [norm_def, eLuxemburgNorm_congr_ae coeFn_zero,
            eLuxemburgNorm_zero_of_map_zero hΦ.map_zero, ENNReal.toReal_zero]
        neg' := fun f ↦ by
          rw [norm_def, norm_def, eLuxemburgNorm_congr_ae (coeFn_neg f), eLuxemburgNorm_neg]
        add_le' := fun f g ↦ by
          rw [norm_def, norm_def, norm_def, eLuxemburgNorm_congr_ae (coeFn_add f g),
            ← ENNReal.toReal_add (eLuxemburgNorm_ne_top f) (eLuxemburgNorm_ne_top g)]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.2 ⟨eLuxemburgNorm_ne_top f, eLuxemburgNorm_ne_top g⟩)
            (eLuxemburgNorm_add_le hΦ (OrliczLp.aestronglyMeasurable f)
              (OrliczLp.aestronglyMeasurable g))
        eq_zero_of_map_eq_zero' := fun f hf ↦ eq_zero_iff_ae_eq_zero.2 <|
          (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ (OrliczLp.aestronglyMeasurable f)).1 <|
            ((ENNReal.toReal_eq_zero_iff (x := eLuxemburgNorm Φ f μ)).1 hf).resolve_right
              (eLuxemburgNorm_ne_top f) } with
    edist := edist, edist_dist := OrliczLp.edist_dist }

/-- The extended norm on `OrliczLp E Φ hΦ μ` equals `eLuxemburgNorm`. -/
theorem enorm_def (f : OrliczLp E Φ hΦ μ) : ‖f‖ₑ = eLuxemburgNorm Φ f μ := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_toReal (eLuxemburgNorm_ne_top f)]

/-- Pointwise a.e. norm domination implies Luxemburg norm domination in `OrliczLp`. -/
theorem norm_le_norm_of_ae_le {f : OrliczLp E Φ hΦ μ} {g : OrliczLp F Φ hΦ μ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : ‖f‖ ≤ ‖g‖ := by
  rw [norm_def, norm_def]
  exact ENNReal.toReal_mono (eLuxemburgNorm_ne_top g) (eLuxemburgNorm_mono_ae hΦ.monotone h)

/-- `OrliczLp E Φ hΦ μ` as a `𝕜`-submodule of `α →ₘ[μ] E`. -/
def submoduleAEEqFun (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E] :
    Submodule 𝕜 (α →ₘ[μ] E) :=
  { OrliczLp E Φ hΦ μ with
    smul_mem' := fun k f hf ↦ by
      change eLuxemburgNorm Φ ⇑(k • f) μ < ∞
      rw [eLuxemburgNorm_congr_ae (AEEqFun.coeFn_smul k f), eLuxemburgNorm_const_smul hΦ]
      exact ENNReal.mul_lt_top eNorm_lt_top hf }

/-- `𝕜`-module structure on `OrliczLp E Φ hΦ μ` inherited from `α →ₘ[μ] E`. -/
instance instModule [NormedField 𝕜] [NormedSpace 𝕜 E] : Module 𝕜 (OrliczLp E Φ hΦ μ) :=
  fast_instance% (submoduleAEEqFun (E := E) (Φ := Φ) (hΦ := hΦ) (μ := μ) 𝕜).module

/-- The representative of `k • f` in `OrliczLp E Φ hΦ μ` equals `k • ⇑f` `μ`-a.e. -/
theorem coeFn_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (k : 𝕜) (f : OrliczLp E Φ hΦ μ) :
    ⇑(k • f) =ᵐ[μ] k • ⇑f := AEEqFun.coeFn_smul k (f : α →ₘ[μ] E)

/-- `OrliczLp E Φ hΦ μ` is a normed `𝕜`-vector space for any normed field `𝕜`. -/
instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 E] : NormedSpace 𝕜 (OrliczLp E Φ hΦ μ) where
  norm_smul_le k f := by
    rw [norm_def, norm_def, eLuxemburgNorm_congr_ae (coeFn_smul k f),
      eLuxemburgNorm_const_smul hΦ, ENNReal.toReal_mul, toReal_eNorm]

private lemma young_sum_div_le (hΦ : IsYoungFunction Φ) {N : ℕ}
    {a r : ℕ → ℝ≥0} {R : ℝ≥0} (hr : ∀ k, 0 < r k) (hR : 0 < R)
    (hsum : ∑ k ∈ Finset.range N, r k ≤ R) :
    Φ ((∑ k ∈ Finset.range N, a k) / R) ≤
      ∑ k ∈ Finset.range N, ((r k / R : ℝ≥0) : ℝ≥0∞) * Φ (a k / r k) := by
  induction N generalizing R with
  | zero => simp [hΦ.map_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ] at hsum ⊢
    set S_N := ∑ k ∈ Finset.range N, r k
    set A_N := ∑ k ∈ Finset.range N, a k
    set R' := S_N + r N
    have hR'_pos : 0 < R' := add_pos_of_nonneg_of_pos zero_le (hr N)
    have hθ : R' / R ≤ 1 := div_le_one_of_le₀ hsum hR.le
    have h1 : Φ ((A_N + a N) / R) ≤ (R' / R : ℝ≥0) * Φ ((A_N + a N) / R') := by
      have heq : (A_N + a N) / R = (R' / R) * ((A_N + a N) / R') := by
        rw [div_mul_div_comm, mul_comm R', mul_div_mul_right _ _ hR'_pos.ne']
      rw [heq]; exact hΦ.map_mul_le hθ _
    have h2 : Φ ((A_N + a N) / R') ≤
        (S_N / R' : ℝ≥0) * Φ (A_N / S_N) + (r N / R' : ℝ≥0) * Φ (a N / r N) := by
      rcases eq_or_ne S_N 0 with hSN | hSN
      · have hAN : A_N = 0 := by
          rw [Finset.sum_eq_zero_iff] at hSN ⊢
          intro k hk; exact absurd (hSN k hk) (hr k).ne'
        simp [R', hSN, hAN, hΦ.map_zero, div_self (hr N).ne']
      · have ht : S_N / R' + r N / R' = 1 := by rw [← add_div, div_self hR'_pos.ne']
        have harg : (A_N + a N) / R' = (S_N / R') * (A_N / S_N) + (r N / R') * (a N / r N) := by
          rw [div_mul_div_comm, mul_comm S_N, mul_div_mul_right _ _ hSN,
            div_mul_div_comm, mul_comm (r N), mul_div_mul_right _ _ (hr N).ne', ← add_div]
        rw [harg]; exact hΦ.convex_le ht
    have h3 : (S_N / R' : ℝ≥0) * Φ (A_N / S_N) ≤
        ∑ k ∈ Finset.range N, ((r k / R' : ℝ≥0) : ℝ≥0∞) * Φ (a k / r k) := by
      rcases eq_or_ne S_N 0 with hSN | hSN
      · have hSN' : ∀ k ∈ Finset.range N, r k = 0 := Finset.sum_eq_zero_iff.1 hSN
        simp [hSN]
      · refine (mul_le_mul_of_nonneg_left (ih (pos_iff_ne_zero.2 hSN) le_rfl) zero_le).trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, ← ENNReal.coe_mul, div_mul_div_comm, mul_comm S_N,
          mul_div_mul_right _ _ hSN]
    have hdist : ((R' / R : ℝ≥0) : ℝ≥0∞) *
        ∑ k ∈ Finset.range N, ((r k / R' : ℝ≥0) : ℝ≥0∞) * Φ (a k / r k) =
        ∑ k ∈ Finset.range N, ((r k / R : ℝ≥0) : ℝ≥0∞) * Φ (a k / r k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← ENNReal.coe_mul, div_mul_div_comm, mul_comm R',
        mul_div_mul_right _ _ hR'_pos.ne']
    rw [Finset.sum_range_succ]
    exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left h3 _))
      zero_le).trans_eq (by
        rw [mul_add, hdist, ← mul_assoc, ← ENNReal.coe_mul, div_mul_div_comm, mul_comm R',
          mul_div_mul_right _ _ hR'_pos.ne']))

/-- **Riesz–Fischer completeness**: `OrliczLp E Φ hΦ μ` is a Banach space when `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (OrliczLp E Φ hΦ μ) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun n ↦ by positivity) fun x hx ↦ ?_
  let u : ℕ → OrliczLp E Φ hΦ μ := fun n ↦ x (n + 1) - x n
  let r : ℕ → ℝ≥0 := fun n ↦ (1 / 2 : ℝ≥0) ^ n
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by positivity
  have hu_le : ∀ n, ∫⁻ a, Φ (‖u n a‖₊ / r n) ∂μ ≤ 1 := fun n ↦ by
    refine (eLuxemburgNorm_le_coe_iff hΦ (OrliczLp.aestronglyMeasurable (u n)) (hr_pos n)).1 ?_
    have h := hx n (n + 1) n (Nat.le_succ n) le_rfl
    rw [dist_eq_norm] at h; rw [← OrliczLp.enorm_def (u n), eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.1 (by simpa [u, r] using h.le)
  have hsum_r : ∀ m N, ∑ k ∈ Finset.range N, r (m + k) ≤ 2 * r m := fun m N ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_ofNat]
    have hgeom : ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity,
        show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
    calc ∑ k ∈ Finset.range N, (r (m + k) : ℝ)
        = (r m : ℝ) * ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [r, pow_add, mul_comm]
      _ ≤ 2 * (r m : ℝ) := by nlinarith [(r m).coe_nonneg]
  have hpart : ∀ m N, ∫⁻ a, Φ ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊) / (2 * r m)) ∂μ ≤ 1 := by
    intro m N
    let fterm : ℕ → α → ℝ≥0∞ := fun k a ↦
      ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) * Φ (‖u (m + k) a‖₊ / r (m + k))
    have hpt : ∀ a, Φ ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊) / (2 * r m)) ≤
        ∑ k ∈ Finset.range N, fterm k a := fun a ↦
      young_sum_div_le hΦ (fun k ↦ hr_pos (m + k)) (by positivity) (hsum_r m N)
    calc ∫⁻ a, Φ ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊) / (2 * r m)) ∂μ
        ≤ ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ a, Φ (‖u (m + k) a‖₊ / r (m + k)) ∂μ := by
          refine (lintegral_mono hpt).trans_eq ?_
          rw [lintegral_finsetSum (f := fterm) _ fun k _ ↦ (hΦ.measurable.comp
            (((OrliczLp.stronglyMeasurable (u (m + k))).nnNorm).measurable.div_const
              _)).const_mul _]
          exact Finset.sum_congr rfl fun k _ ↦ lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ ≤ ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) * 1 := by
          gcongr with k _; exact hu_le (m + k)
      _ ≤ 1 := by
          simp only [mul_one, show ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) =
            ((∑ k ∈ Finset.range N, r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
            ENNReal.coe_le_one_iff, ← Finset.sum_div]
          exact div_le_one_of_le₀ (hsum_r m N) zero_le
  have hmeas_part : ∀ m N, Measurable fun a ↦
      Φ ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊) / (2 * r m)) := fun m N ↦
    hΦ.measurable.comp <|
      (Finset.measurable_sum _ fun k _ ↦
        (OrliczLp.stronglyMeasurable (u (m + k))).nnNorm.measurable).div_const _
  have hsup_le : ∀ m,
      ∫⁻ a, (⨆ N, Φ ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊) / (2 * r m))) ∂μ ≤ 1 := fun m ↦ by
    rw [lintegral_iSup (hmeas_part m) (fun N₁ N₂ hN a ↦ hΦ.monotone
      (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset (Finset.range_mono hN)) zero_le))]
    exact iSup_le (hpart m)
  have hae_summable_norm : ∀ᵐ a ∂μ, Summable (fun k ↦ ‖u k a‖) := by
    filter_upwards [ae_lt_top (Measurable.iSup (hmeas_part 0))
      ((hsup_le 0).trans_lt ENNReal.one_lt_top).ne] with a ha
    lift (⨆ N, Φ ((∑ k ∈ Finset.range N, ‖u (0 + k) a‖₊) / (2 * r 0)))
      to ℝ≥0 using ha.ne with B hB
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.tendsto_atTop B)
    refine summable_of_sum_range_le (c := (M * (2 * r 0) : ℝ≥0)) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hNle : (∑ k ∈ Finset.range N, ‖u k a‖₊) / (2 * r 0) ≤ M := by
      by_contra hgt; push Not at hgt
      have h2 : Φ ((∑ k ∈ Finset.range N, ‖u k a‖₊) / (2 * r 0)) ≤ (B : ℝ≥0∞) := by
        rw [hB]; simpa only [zero_add] using le_iSup
          (fun N ↦ Φ ((∑ k ∈ Finset.range N, ‖u (0 + k) a‖₊) / (2 * r 0))) N
      exact ((hM _ hgt.le).trans_le h2).false
    simpa only [NNReal.coe_sum, coe_nnNorm] using
      NNReal.coe_le_coe.2 ((div_le_iff₀ (show 0 < 2 * r 0 by positivity)).1 hNle)
  have hae_summable : ∀ᵐ a ∂μ, Summable (fun k ↦ u k a) :=
    hae_summable_norm.mono fun _ h ↦ h.of_norm
  let v : α → E := fun a ↦ x 0 a + ∑' k, u k a
  have hv_meas : AEStronglyMeasurable v μ :=
    (OrliczLp.aestronglyMeasurable (x 0)).add <| aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        OrliczLp.aestronglyMeasurable (u k))
      (hae_summable.mono fun a ha ↦ ha.hasSum.tendsto_sum_nat)
  have hae_diff : ∀ m, ∀ᵐ a ∂μ, v a - x m a = ∑' k, u (m + k) a := fun m ↦ by
    have hsum : x m - x 0 = ∑ k ∈ Finset.range m, u k := by
      induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ← ih]; simp [u]
    filter_upwards [OrliczLp.coeFn_sub (x m) (x 0),
      OrliczLp.coeFn_finsetSum (Finset.range m) u, OrliczLp.ext_iff.1 hsum, hae_summable]
      with a h1 h2 h3 h4
    simp only [Pi.sub_apply, Finset.sum_apply] at h1 h2
    rw [show v a - x m a = (∑' k, u k a) - (x m a - x 0 a) by dsimp [v]; abel, ← h1, h3, h2,
      ← h4.sum_add_tsum_nat_add m, add_sub_cancel_left]
    simp_rw [add_comm _ m]
  have htail_le : ∀ m, eLuxemburgNorm Φ (v - ⇑(x m)) μ ≤ (2 * r m : ℝ≥0) := by
    intro m
    rw [eLuxemburgNorm_le_coe_iff hΦ (hv_meas.sub (OrliczLp.aestronglyMeasurable (x m)))
      (by positivity)]
    have hpt : ∀ᵐ a ∂μ, Φ (‖(v - ⇑(x m)) a‖₊ / (2 * r m)) ≤
        ⨆ N, Φ ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊) / (2 * r m)) := by
      filter_upwards [hae_diff m, hae_summable_norm] with a ha1 ha2
      have hsum_m : Summable (fun k ↦ ‖u (m + k) a‖₊) :=
        NNReal.summable_coe.1 (ha2.comp_injective (add_right_injective m))
      have hnorm : ‖(v - ⇑(x m)) a‖₊ ≤ ∑' k, ‖u (m + k) a‖₊ := by
        rw [← NNReal.coe_le_coe, NNReal.coe_tsum]
        calc ‖v a - x m a‖ = ‖∑' k, u (m + k) a‖ := by rw [ha1]
          _ ≤ ∑' k, ‖u (m + k) a‖ :=
            norm_tsum_le_tsum_norm (ha2.comp_injective (add_right_injective m))
      let sN : ℕ → ℝ≥0 := fun N ↦ (∑ k ∈ Finset.range N, ‖u (m + k) a‖₊) / (2 * r m)
      have hsN_mono : Monotone sN := fun N₁ N₂ hN ↦
        div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset (Finset.range_mono hN)) zero_le
      have hsN_tendsto : Tendsto sN atTop (𝓝 ((∑' k, ‖u (m + k) a‖₊) / (2 * r m))) :=
        hsum_m.hasSum.tendsto_sum_nat.div_const (2 * r m)
      have hsN_within : Tendsto sN atTop (𝓝[≤] ((∑' k, ‖u (m + k) a‖₊) / (2 * r m))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsN_tendsto
          (Eventually.of_forall fun N ↦ hsN_mono.ge_of_tendsto hsN_tendsto N)
      refine (hΦ.monotone (div_le_div_of_nonneg_right hnorm zero_le)).trans ?_
      exact le_of_tendsto ((hΦ.continuousWithinAt_Iic _).tendsto.comp hsN_within)
        (Eventually.of_forall fun N ↦ le_iSup
          (fun N ↦ Φ ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊) / (2 * r m))) N)
    exact (lintegral_mono_ae hpt).trans (hsup_le m)
  have hv_mem : MemOrlicz Φ v μ := by
    refine memOrlicz_iff.2 ⟨hv_meas, ?_⟩
    have hv_eq : v = ⇑(x 0) + (v - ⇑(x 0)) := by ext a; simp
    rw [hv_eq]
    exact (eLuxemburgNorm_add_le hΦ (OrliczLp.aestronglyMeasurable (x 0))
      (hv_meas.sub (OrliczLp.aestronglyMeasurable (x 0)))).trans_lt
      (ENNReal.add_lt_top.2 ⟨OrliczLp.eLuxemburgNorm_lt_top (x 0),
        (htail_le 0).trans_lt ENNReal.coe_lt_top⟩)
  refine ⟨hv_mem.toOrliczLp hΦ v, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [dist_eq_norm, norm_def]
  have hnorm_le : eLuxemburgNorm Φ ⇑(x m - hv_mem.toOrliczLp hΦ v) μ ≤ (2 * r m : ℝ≥0) := by
    calc eLuxemburgNorm Φ ⇑(x m - hv_mem.toOrliczLp hΦ v) μ
        = eLuxemburgNorm Φ (⇑(x m) - v) μ :=
          eLuxemburgNorm_congr_ae
            ((coeFn_sub (x m) _).trans (EventuallyEq.rfl.sub (coeFn_toOrliczLp hv_mem)))
      _ = eLuxemburgNorm Φ (v - ⇑(x m)) μ := by
          rw [← neg_sub v ⇑(x m), eLuxemburgNorm_neg]
      _ ≤ (2 * r m : ℝ≥0) := htail_le m
  have hreal_le :
      (eLuxemburgNorm Φ ⇑(x m - hv_mem.toOrliczLp hΦ v) μ).toReal ≤ 2 * (1 / 2 : ℝ) ^ m := by
    have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top hnorm_le
    simpa [r] using h1
  have hpow : (2 : ℝ) ^ m ≥ (m : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := m))
  have h2m : 2 * (1 / 2 : ℝ) ^ m < ε := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have hm' : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
    nlinarith [div_lt_iff₀ hε |>.1 hM]
  exact hreal_le.trans_lt h2m

/-- Constant indicator element `indicatorConst s hs hμs c` in `OrliczLp E Φ hΦ μ` when
`μ s < ∞` and `Φ` is a Young function. -/
noncomputable def indicatorConst (s : Set α) (hs : MeasurableSet s) (hμs : μ s < ∞) (c : E) :
    OrliczLp E Φ hΦ μ :=
  MemOrlicz.toOrliczLp hΦ (s.indicator fun _ ↦ c) <| by
    refine memOrlicz_iff.2 ⟨(aestronglyMeasurable_const).indicator hs, ?_⟩
    obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hΦ.exists_lt_top
    lift μ s to ℝ≥0 using hμs.ne with m hm
    lift Φ x₁ to ℝ≥0 using hx₁_lt.ne with B hB
    set R : ℝ≥0 := max 1 (m * B)
    have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left 1 _)
    have hR1 : 1 ≤ R := le_max_left 1 _
    set k : ℝ≥0 := (‖c‖₊ / x₁) * R
    rcases eq_or_ne c 0 with rfl | hc
    · rw [show (s.indicator fun _ ↦ (0 : E)) = 0 by ext; simp,
        eLuxemburgNorm_zero_of_map_zero hΦ.map_zero]
      exact ENNReal.zero_lt_top
    · have hk_pos : 0 < k := mul_pos (div_pos (nnNorm_pos.2 hc) hx₁_pos) hR_pos
      rw [eLuxemburgNorm_def]
      refine (iInf₂_le_of_le k hk_pos (iInf_le _ ?_)).trans_lt ENNReal.coe_lt_top
      have hdiv_le : ∀ x ∈ s, ‖(s.indicator fun _ ↦ c) x‖₊ / k ≤ (1 / R) * x₁ := fun x hx ↦ by
        simp only [Set.indicator_of_mem hx, k, ← NNReal.coe_le_coe]
        push_cast
        have hc_pos : (0 : ℝ) < ‖c‖ := norm_pos_iff.2 hc
        have hx₁_r : (0 : ℝ) < x₁ := hx₁_pos
        have hR_r : (0 : ℝ) < R := hR_pos
        field_simp [hc_pos.ne', hx₁_r.ne', hR_r.ne']
        exact le_rfl
      calc ∫⁻ x, Φ (‖(s.indicator fun _ ↦ c) x‖₊ / k) ∂μ
          = ∫⁻ x in s, Φ (‖(s.indicator fun _ ↦ c) x‖₊ / k) ∂μ := by
            rw [← lintegral_indicator hs]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : x ∈ s <;> simp [hx, hΦ.map_zero]
        _ ≤ ∫⁻ _ in s, ((1 / R : ℝ≥0) : ℝ≥0∞) * Φ x₁ ∂μ := by
            refine setLIntegral_mono' hs fun x hx ↦ ?_
            exact (hΦ.monotone (hdiv_le x hx)).trans
              (hΦ.map_mul_le (div_le_one_of_le₀ hR1 zero_le) x₁)
        _ = ((1 / R : ℝ≥0) : ℝ≥0∞) * Φ x₁ * μ s := by rw [setLIntegral_const]
        _ ≤ 1 := by
            rw [← hB, ← hm, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_one_iff,
              one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_one₀ hR_pos, mul_comm]
            exact le_max_right (1 : ℝ≥0) (m * B)

@[simp] theorem coeFn_indicatorConst (s : Set α) (hs : MeasurableSet s) (hμs : μ s < ∞) (c : E) :
    ⇑(indicatorConst (Φ := Φ) (hΦ := hΦ) (μ := μ) s hs hμs c) =ᵐ[μ] s.indicator fun _ ↦ c :=
  coeFn_toOrliczLp _

end OrliczLp

end QuotientOrliczLp

end OrliczBanachSpace

section ConditionalExpectationContraction

variable {Φ : ℝ≥0 → ℝ≥0∞}

private lemma youngComplement_youngComplement_eq (hΦ : IsYoungFunction Φ) :
    youngComplement (youngComplement Φ) = Φ := by
  classical
  ext t
  refine le_antisymm ?_ ?_
  · rw [youngComplement_apply, iSup_le_iff]; intro s
    rw [tsub_le_iff_right, add_comm, mul_comm]
    exact (mul_le_add_youngComplement Φ t s).trans_eq (add_comm _ _)
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    let epi : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ Φ p.1.toNNReal ≤ ENNReal.ofReal p.2}
    have hconv : Convex ℝ epi := by
      rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁0, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂0, hy₂⟩ a b ha hb hab
      dsimp only [epi, Set.mem_ofPred_eq] at hx₁ hy₁0 hy₁ hx₂ hy₂0 hy₂ ⊢
      refine ⟨add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂),
        add_nonneg (mul_nonneg ha hy₁0) (mul_nonneg hb hy₂0), ?_⟩
      have htoNN : (a * x₁ + b * x₂).toNNReal =
          a.toNNReal * x₁.toNNReal + b.toNNReal * x₂.toNNReal := by
        ext; simp [max_eq_left hx₁, max_eq_left hx₂,
          max_eq_left (add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)),
          max_eq_left ha, max_eq_left hb]
      have hab' : a.toNNReal + b.toNNReal = 1 := by
        ext; simp [max_eq_left ha, max_eq_left hb, hab]
      simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul, htoNN]
      refine (hΦ.convex_le hab').trans ?_
      have ha' : (a.toNNReal : ℝ≥0∞) = ENNReal.ofReal a := by
        rw [ENNReal.ofReal_eq_coe_nnreal ha]; congr; ext; simp [max_eq_left ha]
      have hb' : (b.toNNReal : ℝ≥0∞) = ENNReal.ofReal b := by
        rw [ENNReal.ofReal_eq_coe_nnreal hb]; congr; ext; simp [max_eq_left hb]
      calc (a.toNNReal : ℝ≥0∞) * Φ x₁.toNNReal + (b.toNNReal : ℝ≥0∞) * Φ x₂.toNNReal
          ≤ ENNReal.ofReal a * ENNReal.ofReal y₁ + ENNReal.ofReal b * ENNReal.ofReal y₂ := by
            rw [ha', hb']; gcongr
        _ = ENNReal.ofReal (a * y₁ + b * y₂) := by
            rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
              ← ENNReal.ofReal_add (mul_nonneg ha hy₁0) (mul_nonneg hb hy₂0)]
    have hclosed : IsClosed epi := by
      rw [← isSeqClosed_iff_isClosed]
      intro u p hu htend
      have ht1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) := (Prod.tendsto_iff u p).1 htend |>.1
      have ht2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) := (Prod.tendsto_iff u p).1 htend |>.2
      refine ⟨ge_of_tendsto' ht1 fun n ↦ (hu n).1, ge_of_tendsto' ht2 fun n ↦ (hu n).2.1, ?_⟩
      have htoNN : Tendsto (fun n ↦ (u n).1.toNNReal) atTop (𝓝 p.1.toNNReal) :=
        (continuous_real_toNNReal.tendsto p.1).comp ht1
      have hlim_rhs : Tendsto (fun n ↦ ENNReal.ofReal (u n).2) atTop (𝓝 (ENNReal.ofReal p.2)) :=
        (ENNReal.continuous_ofReal.tendsto p.2).comp ht2
      have hle_lim :
          ∀ n, Φ (min ((u n).1.toNNReal) p.1.toNNReal) ≤ ENNReal.ofReal (u n).2 := fun n ↦
        (hΦ.monotone (min_le_left _ _)).trans (hu n).2.2
      have hmin_within :
          Tendsto (fun n ↦ min (u n).1.toNNReal p.1.toNNReal) atTop (𝓝[≤] p.1.toNNReal) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using htoNN.min (tendsto_const_nhds (x := p.1.toNNReal)))
          (Eventually.of_forall fun _ ↦ min_le_right _ _)
      exact le_of_tendsto_of_tendsto ((hΦ.continuousWithinAt_Iic _).tendsto.comp hmin_within)
        hlim_rhs (Eventually.of_forall hle_lim)
    have hnotmem : ((t : ℝ), (r : ℝ)) ∉ epi := by
      rintro ⟨_, _, hle⟩
      rw [Real.toNNReal_coe, ENNReal.ofReal_coe_nnreal] at hle
      exact hr2.not_ge hle
    obtain ⟨L, u, hL_pt, hL_epi⟩ := geometric_hahn_banach_point_closed hconv hclosed hnotmem
    let α : ℝ := L (1, 0)
    let β : ℝ := L (0, 1)
    have hL_eq : ∀ x y : ℝ, L (x, y) = α * x + β * y := fun x y ↦ by
      have hdecomp : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm x, mul_comm y]
    have hu_neg : u < 0 := by
      have h0 : (0, 0) ∈ epi := ⟨le_rfl, le_rfl, by simp [hΦ.map_zero]⟩
      simpa [hL_eq] using hL_epi (0, 0) h0
    have hβ_nonneg : 0 ≤ β := by
      by_contra! hβ
      let y : ℝ := (|u| + 1) / (-β)
      have hy0 : 0 ≤ y := div_nonneg (by positivity) (neg_pos.2 hβ).le
      have hmem : (0, y) ∈ epi := ⟨le_rfl, hy0, by simp [hΦ.map_zero]⟩
      have hgt := hL_epi (0, y) hmem
      rw [hL_eq, mul_zero, zero_add, show β * y = -(|u| + 1) by
        dsimp [y]; field_simp [hβ.ne]] at hgt
      linarith [neg_abs_le u]
    rcases eq_or_lt_of_le hβ_nonneg with hβ0 | hβ_pos
    · rw [hL_eq, ← hβ0, zero_mul, add_zero] at hL_pt
      have ht_pos : 0 < t := by
        by_contra! ht0
        rw [nonpos_iff_eq_zero.1 ht0, NNReal.coe_zero, mul_zero] at hL_pt
        linarith
      have hα_neg : α < 0 := by
        by_contra! hα0
        have : 0 ≤ α * (t : ℝ) := mul_nonneg hα0 t.coe_nonneg
        linarith
      let x₀ : ℝ≥0 := (u / α).toNNReal
      have hx₀_pos : 0 < x₀ := Real.toNNReal_pos.2 (div_pos_of_neg_of_neg hu_neg hα_neg)
      have hx₀_lt : x₀ < t := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg_of_nonpos hu_neg.le hα_neg.le),
          div_lt_iff_of_neg hα_neg]
        linarith
      have hΨ_le : ∀ N : ℝ≥0, youngComplement Φ N ≤ (x₀ : ℝ≥0∞) * N := fun N ↦ by
        rw [youngComplement_apply, iSup_le_iff]; intro x
        rcases eq_or_ne (Φ x) ∞ with htop | hfin
        · simp [htop]
        · have hx_epi : ((x : ℝ), (Φ x).toReal) ∈ epi :=
            ⟨x.coe_nonneg, ENNReal.toReal_nonneg, by simp [ENNReal.ofReal_toReal hfin]⟩
          have hx_gt := hL_epi _ hx_epi
          rw [hL_eq, ← hβ0, zero_mul, add_zero] at hx_gt
          have hx_lt_x₀ : x ≤ x₀ := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg_of_nonpos hu_neg.le hα_neg.le),
              le_div_iff_of_neg hα_neg]
            linarith
          exact tsub_le_self.trans
            (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hx_lt_x₀) zero_le)
      obtain ⟨N, hN⟩ := exists_nat_gt ((r : ℝ) / ((t : ℝ) - (x₀ : ℝ)))
      have hd_pos : 0 < t - x₀ := tsub_pos_of_lt hx₀_lt
      have hN_nn : r < (t - x₀) * (N : ℝ≥0) := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_sub hx₀_lt.le, NNReal.coe_natCast]
        have hN' := (div_lt_iff₀ (show (0 : ℝ) < (t : ℝ) - (x₀ : ℝ) by exact_mod_cast hd_pos)).1 hN
        linarith
      have hlt_main : (r : ℝ≥0∞) < youngComplement (youngComplement Φ) t := by
        refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hN_nn) ?_
        have hΨN_ne_top : youngComplement Φ (N : ℝ≥0) ≠ ∞ :=
          ((hΨ_le _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)).ne
        have hle1 : (((t - x₀) * (N : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤
            (N : ℝ≥0∞) * (t : ℝ≥0∞) - youngComplement Φ (N : ℝ≥0) := by
          refine ENNReal.le_sub_of_add_le_right hΨN_ne_top ?_
          rw [add_comm]
          calc youngComplement Φ (N : ℝ≥0) + (((t - x₀) * (N : ℝ≥0) : ℝ≥0) : ℝ≥0∞)
              ≤ (x₀ : ℝ≥0∞) * (N : ℝ≥0∞) + (((t - x₀) * (N : ℝ≥0) : ℝ≥0) : ℝ≥0∞) :=
                add_le_add_left (hΨ_le _) _
            _ = (((x₀ + (t - x₀)) * (N : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
            _ = (N : ℝ≥0∞) * (t : ℝ≥0∞) := by
                rw [add_tsub_cancel_of_le hx₀_lt.le, ENNReal.coe_mul, mul_comm]; push_cast; rfl
        rw [youngComplement_apply]
        exact hle1.trans (le_iSup (fun s : ℝ≥0 ↦ (s : ℝ≥0∞) * t - youngComplement Φ s) (N : ℝ≥0))
      exact hr1.not_ge hlt_main.le
    · let s : ℝ≥0 := (-α / β).toNNReal
      let c₀ : ℝ≥0 := (-u / β).toNNReal
      have hc₀_eq : (c₀ : ℝ) = -u / β :=
        Real.coe_toNNReal _ (div_nonneg (neg_nonneg.2 hu_neg.le) hβ_pos.le)
      have hΨs_le : youngComplement Φ s ≤ (c₀ : ℝ≥0∞) := by
        rw [youngComplement_apply, iSup_le_iff]; intro x
        rcases eq_or_ne (Φ x) ∞ with htop | hfin
        · simp [htop]
        · have hx_epi : ((x : ℝ), (Φ x).toReal) ∈ epi :=
            ⟨x.coe_nonneg, ENNReal.toReal_nonneg, by simp [ENNReal.ofReal_toReal hfin]⟩
          have hx_gt := hL_epi _ hx_epi
          rw [hL_eq] at hx_gt
          have hs_eq : (s : ℝ) = max (-α / β) 0 := Real.coe_toNNReal' _
          have h1 : (s : ℝ) * (x : ℝ) - (Φ x).toReal ≤ (c₀ : ℝ) := by
            rw [hc₀_eq, le_div_iff₀ hβ_pos]
            rcases le_max_iff.1 (le_of_eq hs_eq) with hs1 | hs0
            · have hmul : (s : ℝ) * β ≤ -α := (le_div_iff₀ hβ_pos).1 hs1
              nlinarith [x.coe_nonneg]
            · have hs_eq0 : (s : ℝ) = 0 := le_antisymm hs0 s.coe_nonneg
              rw [hs_eq0, zero_mul, zero_sub]
              have h0x : (0, (Φ x).toReal) ∈ epi :=
                ⟨le_rfl, ENNReal.toReal_nonneg, by simp [hΦ.map_zero, ENNReal.ofReal_toReal hfin]⟩
              have := hL_epi _ h0x; rw [hL_eq, mul_zero, zero_add] at this; linarith
          rw [tsub_le_iff_right, ← ENNReal.ofReal_toReal hfin,
            ← ENNReal.ofReal_coe_nnreal (p := c₀),
            ← ENNReal.ofReal_add c₀.coe_nonneg ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_coe_nnreal (p := s), ← ENNReal.ofReal_coe_nnreal (p := x),
            mul_comm (ENNReal.ofReal (x : ℝ)) (ENNReal.ofReal (s : ℝ)),
            ← ENNReal.ofReal_mul s.coe_nonneg]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      have hpt_lt : (r : ℝ) + (c₀ : ℝ) < (t : ℝ) * (s : ℝ) := by
        rw [hL_eq] at hL_pt
        have hs_ge : -α / β ≤ (s : ℝ) := Real.le_coe_toNNReal _
        have hmul : -α ≤ (s : ℝ) * β := (div_le_iff₀ hβ_pos).1 hs_ge
        rw [hc₀_eq]
        have h1 : (r : ℝ) + (-u / β) < (-α / β) * (t : ℝ) := by
          rw [add_div' _ _ _ hβ_pos.ne', div_lt_iff₀ hβ_pos]
          have hmul2 : (-α / β * (t : ℝ)) * β = -α * (t : ℝ) := by field_simp [hβ_pos.ne']
          linarith
        nlinarith [t.coe_nonneg]
      have hlt_enn : (r : ℝ≥0∞) < (s : ℝ≥0∞) * (t : ℝ≥0∞) - youngComplement Φ s := by
        rw [lt_tsub_iff_right, add_comm]
        calc youngComplement Φ s + (r : ℝ≥0∞)
            ≤ (c₀ : ℝ≥0∞) + (r : ℝ≥0∞) := add_le_add_left hΨs_le _
          _ < (s : ℝ≥0∞) * (t : ℝ≥0∞) := by
              rw [← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_lt_coe, add_comm, mul_comm]
              exact NNReal.coe_lt_coe.1 hpt_lt
      have hlt_main : (r : ℝ≥0∞) < youngComplement (youngComplement Φ) t := by
        rw [youngComplement_apply]
        exact hlt_enn.trans_le (le_iSup (fun s' : ℝ≥0 ↦ (s' : ℝ≥0∞) * t - youngComplement Φ s') s)
      exact hr1.not_ge hlt_main.le

private lemma young_eq_iSup_rat (hΦ : IsYoungFunction Φ) (u : ℝ≥0) :
    Φ u = ⨆ (q : ℚ≥0) (_ : youngComplement Φ (q : ℝ≥0) < ∞),
      (((q : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) - youngComplement Φ (q : ℝ≥0)) := by
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [← youngComplement_youngComplement_eq hΦ]
    rw [youngComplement_apply, iSup_le_iff]
    intro s
    rcases eq_or_ne (youngComplement Φ s) ∞ with htop | hfin
    · rw [htop, ENNReal.sub_top]; exact bot_le
    · rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · rcases eq_or_ne s 0 with rfl | hs0
        · refine le_trans ?_
            (le_iSup₂ (f := fun (q' : ℚ≥0) (_ : youngComplement Φ (q' : ℝ≥0) < ∞) ↦
              (((q' : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) - youngComplement Φ (q' : ℝ≥0))) (0 : ℚ≥0)
              (by simp))
          simp
        · have hu_pos : 0 < u := pos_iff_ne_zero.2 hu0
          have hs_pos : 0 < s := pos_iff_ne_zero.2 hs0
          refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
          obtain ⟨q, hq_le, hq_gt⟩ := exists_rat_btwn
            (show max 0 ((s : ℝ) - (ε : ℝ) / (u : ℝ)) < (s : ℝ) from
              max_lt (NNReal.coe_pos.2 hs_pos)
                (sub_lt_self _ (div_pos (NNReal.coe_pos.2 hε) (NNReal.coe_pos.2 hu_pos))))
          have hq0 : (0 : ℚ) ≤ q := by
            exact_mod_cast (le_max_left (0 : ℝ) ((s : ℝ) - (ε : ℝ) / (u : ℝ))).trans hq_le.le
          let qnn : ℚ≥0 := ⟨q, hq0⟩
          have hqnn_le : (qnn : ℝ≥0) ≤ s := NNReal.coe_le_coe.1 hq_gt.le
          have hΨq_fin : youngComplement Φ (qnn : ℝ≥0) < ∞ :=
            (monotone_youngComplement Φ hqnn_le).trans_lt hfin.lt_top
          refine le_trans ?_ (add_le_add_left
            (le_iSup₂ (f := fun (q' : ℚ≥0) (_ : youngComplement Φ (q' : ℝ≥0) < ∞) ↦
              (((q' : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) - youngComplement Φ (q' : ℝ≥0))) qnn hΨq_fin) _)
          refine tsub_le_iff_right.2 ?_
          calc (s : ℝ≥0∞) * (u : ℝ≥0∞)
              ≤ ((qnn : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) + (ε : ℝ≥0∞) := by
                rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe,
                  ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_mul]
                have hq1 : (s : ℝ) - (ε : ℝ) / (u : ℝ) ≤ (qnn : ℝ) :=
                  (le_max_right _ _).trans hq_le.le
                have hu_r : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.2 hu_pos
                have hq2 : ((s : ℝ) - (qnn : ℝ)) * (u : ℝ) ≤ (ε : ℝ) :=
                  (le_div_iff₀ hu_r).1 (sub_le_comm.1 hq1)
                have hq3 : (s : ℝ) * (u : ℝ) - (qnn : ℝ) * (u : ℝ) ≤ (ε : ℝ) := by
                  linarith [show ((s : ℝ) - (qnn : ℝ)) * (u : ℝ) =
                    (s : ℝ) * (u : ℝ) - (qnn : ℝ) * (u : ℝ) by ring]
                exact sub_le_iff_le_add'.1 hq3
            _ ≤ ((((qnn : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) - youngComplement Φ (qnn : ℝ≥0)) +
                  youngComplement Φ (qnn : ℝ≥0)) + (ε : ℝ≥0∞) :=
                add_le_add_left le_tsub_add _
            _ ≤ ((((qnn : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) - youngComplement Φ (qnn : ℝ≥0)) + (ε : ℝ≥0∞)) +
                  youngComplement Φ s := by
                rw [add_right_comm]
                exact add_le_add_right (monotone_youngComplement Φ hqnn_le) _
  · refine iSup₂_le fun q _ ↦ ?_
    rw [tsub_le_iff_right, add_comm, mul_comm]
    exact (mul_le_add_youngComplement Φ u (q : ℝ≥0)).trans_eq (add_comm _ _)

private lemma lintegral_young_condExp_le_of_isFiniteMeasure {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : @Measure α m₀} [IsFiniteMeasure μ] (hm : m ≤ m₀) (hΦ : IsYoungFunction Φ)
    {f : α → E} (hf : Integrable f μ) {c : ℝ≥0} (_hc : 0 < c) :
    ∫⁻ x, Φ (‖μ[f | m] x‖₊ / c) ∂μ ≤ ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ := by
  let S : Set ℚ≥0 := {q : ℚ≥0 | youngComplement Φ (q : ℝ≥0) < ∞}
  have : Nonempty S := ⟨⟨0, by simp [S]⟩⟩
  have : Countable ℚ≥0 := Nonneg.val_injective.countable
  obtain ⟨seq_sub, hseq⟩ := exists_surjective_nat S
  let seq : ℕ → ℚ≥0 := fun k ↦ (seq_sub k).val
  let term : ℕ → ℝ≥0 → ℝ≥0∞ := fun k u ↦
    (((seq k : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) - youngComplement Φ (seq k : ℝ≥0))
  have hΦ_eq : ∀ u, Φ u = ⨆ k, term k u := fun u ↦ by
    rw [young_eq_iSup_rat hΦ u]
    refine le_antisymm (iSup₂_le fun q hq ↦ ?_) (iSup_le fun k ↦ ?_)
    · obtain ⟨k, hk⟩ := hseq ⟨q, hq⟩
      have hk_val : seq k = q := congrArg Subtype.val hk
      rw [← hk_val]
      exact le_iSup (fun k ↦ term k u) k
    · exact le_iSup₂ (f := fun (q : ℚ≥0) (_ : youngComplement Φ (q : ℝ≥0) < ∞) ↦
        (((q : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) -
            youngComplement Φ (q : ℝ≥0))) (seq k) (seq_sub k).property
  let partMax : ℕ → ℝ≥0 → ℝ≥0∞ := fun N u ↦ ⨆ k ∈ Finset.range (N + 1), term k u
  have hpart_mono : ∀ u, Monotone (fun N ↦ partMax N u) := fun u M N hMN ↦
    biSup_mono fun k hk ↦
      Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.add_le_add_right hMN 1))
  have hpart_sup : ∀ u, (⨆ N, partMax N u) = Φ u := fun u ↦ by
    rw [hΦ_eq u]
    refine le_antisymm (iSup_le fun N ↦ iSup₂_le fun k _ ↦ le_iSup (fun k ↦ term k u) k)
      (iSup_le fun k ↦ (le_iSup₂ (f := fun j (_ : j ∈ Finset.range (k + 1)) ↦ term j u) k
        (Finset.self_mem_range_succ k)).trans (le_iSup (fun N ↦ partMax N u) k))
  have hterm_meas : ∀ k, Measurable (term k) := fun k ↦
    ((measurable_const.mul measurable_coe_nnreal_ennreal).sub measurable_const)
  have hpart_meas : ∀ N, Measurable (partMax N) := fun N ↦ by
    have hsup_eq : partMax N = fun u ↦ (Finset.range (N + 1)).sup (fun k ↦ term k u) := by
      ext u; simp [partMax, Finset.sup_eq_iSup]
    rw [hsup_eq]
    refine Finset.induction_on (Finset.range (N + 1)) (by simp) fun a s _ ih ↦ ?_
    simp_rw [Finset.sup_insert]
    exact (hterm_meas a).sup ih
  have hpart_int_le : ∀ N, ∫⁻ x, partMax N (‖μ[f | m] x‖₊ / c) ∂μ ≤ ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ := by
    intro N
    have hm_ce : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
    have hm_div : Measurable[m] (fun x ↦ ‖μ[f | m] x‖₊ / c) :=
      hm_ce.nnNorm.measurable.div_const c
    let B : ℕ → Set α := fun k ↦
      {x | term k (‖μ[f | m] x‖₊ / c) = partMax N (‖μ[f | m] x‖₊ / c)}
    have hB_meas : ∀ k, MeasurableSet[m] (B k) := fun k ↦
      measurableSet_eq_fun ((hterm_meas k).comp hm_div) ((hpart_meas N).comp hm_div)
    let A : ℕ → Set α := fun k ↦ B k \ ⋃ j ∈ Finset.range k, B j
    have hA_meas : ∀ k, MeasurableSet[m] (A k) := fun k ↦
      (hB_meas k).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hB_meas j)
    have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · refine Set.disjoint_left.2 fun x hxi hxj ↦ hxj.2 ?_
        exact Set.mem_biUnion (Finset.mem_range.2 hlt) hxi.1
      · exact absurd rfl hij
      · refine Set.disjoint_left.2 fun x hxi hxj ↦ hxi.2 ?_
        exact Set.mem_biUnion (Finset.mem_range.2 hgt) hxj.1
    have hB_cover : ∀ x, ∃ k ∈ Finset.range (N + 1), x ∈ B k := fun x ↦ by
      obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image (Finset.range (N + 1))
        (fun k ↦ term k (‖μ[f | m] x‖₊ / c)) Finset.nonempty_range_add_one
      refine ⟨k, hk_mem, ?_⟩
      exact le_antisymm (le_iSup₂ (f := fun j (_ : j ∈ Finset.range (N + 1)) ↦
        term j (‖μ[f | m] x‖₊ / c)) k hk_mem) (iSup₂_le hk_max)
    have hA_cover : (⋃ k ∈ Finset.range (N + 1), A k) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      classical
      let Sx : Finset ℕ := (Finset.range (N + 1)).filter (fun k ↦ x ∈ B k)
      have hSx_ne : Sx.Nonempty := by
        obtain ⟨k, hk1, hk2⟩ := hB_cover x
        exact ⟨k, Finset.mem_filter.2 ⟨hk1, hk2⟩⟩
      let k₀ := Sx.min' hSx_ne
      have hk₀_mem : k₀ ∈ Sx := Finset.min'_mem Sx hSx_ne
      refine ⟨k₀, (Finset.mem_filter.1 hk₀_mem).1, (Finset.mem_filter.1 hk₀_mem).2, ?_⟩
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro j hj hxj
      have hj_in : j ∈ Sx := Finset.mem_filter.2 ⟨(Finset.mem_range.1 hj).trans
        (Finset.mem_range.1 (Finset.mem_filter.1 hk₀_mem).1) |> Finset.mem_range.2, hxj⟩
      exact (Finset.mem_range.1 hj).not_ge (Finset.min'_le Sx j hj_in)
    have hsingle : ∀ k ∈ Finset.range (N + 1),
        ∫⁻ x in A k, term k (‖μ[f | m] x‖₊ / c) ∂μ ≤ ∫⁻ x in A k, term k (‖f x‖₊ / c) ∂μ := by
      intro k _
      have hkS : youngComplement Φ (seq k : ℝ≥0) < ∞ := (seq_sub k).property
      let r_k : ℝ := (youngComplement Φ (seq k : ℝ≥0)).toReal
      let s_k : ℝ := ((seq k : ℝ≥0) : ℝ)
      let φ : ℝ → ℝ := fun y ↦ s_k * y - r_k
      have hφ_cvx : ConvexOn ℝ Set.univ φ :=
        ((convexOn_id convex_univ).smul (NNReal.coe_nonneg _)).sub (concaveOn_const r_k convex_univ)
      have hφ_cont : LowerSemicontinuous φ :=
        (continuous_const.mul continuous_id |>.sub continuous_const).lowerSemicontinuous
      have hg_int : Integrable (fun x ↦ ‖f x‖ / (c : ℝ)) μ := hf.norm.div_const (c : ℝ)
      have hφg_int : Integrable (φ ∘ fun x ↦ ‖f x‖ / (c : ℝ)) μ :=
        (hg_int.const_mul s_k).sub (integrable_const r_k)
      have hjensen := hφ_cvx.map_condExp_le_univ hm hφ_cont hg_int hφg_int
      have hnorm_ce : ∀ᵐ x ∂μ, ‖μ[f | m] x‖ ≤ μ[fun y ↦ ‖f y‖ | m] x := norm_condExp_le f
      have hae_le : ∀ᵐ x ∂μ, term k (‖μ[f | m] x‖₊ / c) ≤
          ENNReal.ofReal (μ[φ ∘ fun y ↦ ‖f y‖ / (c : ℝ) | m] x) := by
        filter_upwards [hjensen, hnorm_ce, condExp_smul ((c : ℝ)⁻¹) (fun y ↦ ‖f y‖) m]
          with x hx1 hx2 hx3
        have hstep1 : φ (‖μ[f | m] x‖ / (c : ℝ)) ≤ μ[φ ∘ fun y ↦ ‖f y‖ / (c : ℝ) | m] x := by
          have hdiv : ‖μ[f | m] x‖ / (c : ℝ) ≤ μ[fun y ↦ ‖f y‖ | m] x / (c : ℝ) :=
            div_le_div_of_nonneg_right hx2 c.coe_nonneg
          have hmono : φ (‖μ[f | m] x‖ / (c : ℝ)) ≤ φ (μ[fun y ↦ ‖f y‖ | m] x / (c : ℝ)) :=
            sub_le_sub_right (mul_le_mul_of_nonneg_left hdiv (NNReal.coe_nonneg _)) r_k
          have hce_div : μ[fun y ↦ ‖f y‖ / (c : ℝ) | m] x = μ[fun y ↦ ‖f y‖ | m] x / (c : ℝ) := by
            simp only [div_eq_inv_mul]
            exact hx3
          exact hmono.trans (by simpa [Function.comp_def, hce_div] using hx1)
        have hterm_eq :
            term k (‖μ[f | m] x‖₊ / c) = ENNReal.ofReal (φ (‖μ[f | m] x‖ / (c : ℝ))) := by
          dsimp [term, φ, s_k, r_k]
          rw [← ENNReal.ofReal_toReal hkS.ne, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
            ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
          simp [NNReal.coe_div, coe_nnNorm]
        rw [hterm_eq]; exact ENNReal.ofReal_le_ofReal hstep1
      have hce_int_eq :
          ∫⁻ x in A k, ENNReal.ofReal (μ[φ ∘ fun y ↦ ‖f y‖ / (c : ℝ) | m] x) ∂μ ≤
            ∫⁻ x in A k, term k (‖f x‖₊ / c) ∂μ := by
        let g : α → ℝ := φ ∘ fun y ↦ ‖f y‖ / (c : ℝ)
        let gpos : α → ℝ := fun y ↦ max (g y) 0
        have hgpos_int : Integrable gpos μ := hφg_int.pos_part
        have hce_pos_le : ∀ᵐ x ∂μ, max (μ[g | m] x) 0 ≤ μ[gpos | m] x := by
          have h1 := condExp_mono (m := m) hφg_int hgpos_int
            (Eventually.of_forall fun y ↦ le_max_left (g y) 0)
          have h2 : (0 : α → ℝ) ≤ᵐ[μ] μ[gpos | m] :=
            condExp_nonneg (Eventually.of_forall fun y ↦ le_max_right (g y) 0)
          filter_upwards [h1, h2] with x hx1 hx2
          exact max_le hx1 hx2
        have hpos_int_le : ∫ x in A k, max (μ[g | m] x) 0 ∂μ ≤ ∫ x in A k, gpos x ∂μ := by
          calc ∫ x in A k, max (μ[g | m] x) 0 ∂μ
              ≤ ∫ x in A k, μ[gpos | m] x ∂μ :=
                setIntegral_mono_ae_restrict integrable_condExp.pos_part.integrableOn
                  integrable_condExp.integrableOn (ae_restrict_of_ae hce_pos_le)
            _ = ∫ x in A k, gpos x ∂μ := setIntegral_condExp hm hgpos_int (hA_meas k)
        have h1_lint : ∫⁻ x in A k, ENNReal.ofReal (μ[g | m] x) ∂μ =
            ENNReal.ofReal (∫ x in A k, max (μ[g | m] x) 0 ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal integrable_condExp.pos_part.integrableOn
            (Eventually.of_forall fun _ ↦ le_max_right _ _)]
          refine setLIntegral_congr_fun (hm _ (hA_meas k)) fun x _ ↦ ?_
          rcases le_total 0 (μ[g | m] x) with h | h
          · rw [max_eq_left h]
          · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
        have h2_lint : ∫⁻ x in A k, term k (‖f x‖₊ / c) ∂μ =
            ENNReal.ofReal (∫ x in A k, gpos x ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hgpos_int.integrableOn
            (Eventually.of_forall fun _ ↦ le_max_right _ _)]
          refine setLIntegral_congr_fun (hm _ (hA_meas k)) fun x _ ↦ ?_
          have hterm_f : term k (‖f x‖₊ / c) = ENNReal.ofReal (g x) := by
            dsimp [term, g, φ, s_k, r_k]
            rw [← ENNReal.ofReal_toReal hkS.ne, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
              ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
            simp [NNReal.coe_div, coe_nnNorm]
          rw [hterm_f]
          rcases le_total 0 (g x) with h | h
          · simp [gpos, max_eq_left h]
          · simp [gpos, max_eq_right h, ENNReal.ofReal_of_nonpos h]
        rw [h1_lint, h2_lint]
        exact ENNReal.ofReal_le_ofReal hpos_int_le
      exact (setLIntegral_mono_ae' (hm _ (hA_meas k))
        (hae_le.mono fun x hx _ ↦ hx)).trans hce_int_eq
    have hsplit_lhs : ∫⁻ x, partMax N (‖μ[f | m] x‖₊ / c) ∂μ =
        ∑ k ∈ Finset.range (N + 1), ∫⁻ x in A k, term k (‖μ[f | m] x‖₊ / c) ∂μ := by
      rw [← setLIntegral_univ, ← hA_cover,
        lintegral_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun k _ ↦ hm _ (hA_meas k))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine setLIntegral_congr_fun (hm _ (hA_meas k)) fun x hx ↦ ?_
      exact hx.1.symm
    have hsplit_rhs : ∑ k ∈ Finset.range (N + 1), ∫⁻ x in A k, term k (‖f x‖₊ / c) ∂μ ≤
        ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ := by
      calc ∑ k ∈ Finset.range (N + 1), ∫⁻ x in A k, term k (‖f x‖₊ / c) ∂μ
          ≤ ∑ k ∈ Finset.range (N + 1), ∫⁻ x in A k, Φ (‖f x‖₊ / c) ∂μ := by
            gcongr with k _
            rw [hΦ_eq]
            exact le_iSup (fun j ↦ term j (‖f x‖₊ / c)) k
        _ = ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ := by
            rw [← lintegral_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij)
              (fun k _ ↦ hm _ (hA_meas k)), hA_cover, setLIntegral_univ]
    exact hsplit_lhs.le.trans ((Finset.sum_le_sum hsingle).trans hsplit_rhs)
  have hmeas_ce : Measurable fun x ↦ ‖μ[f | m] x‖₊ / c :=
    ((stronglyMeasurable_condExp (m := m) (μ := μ) (f := f)).mono hm).nnNorm.measurable.div_const c
  have hmct := lintegral_iSup (μ := μ) (fun N ↦ (hpart_meas N).comp hmeas_ce)
    (fun M N hMN x ↦ hpart_mono _ hMN)
  simp only [Function.comp_apply, hpart_sup] at hmct
  exact hmct ▸ iSup_le hpart_int_le

private lemma lintegral_young_condExp_le_of_integrable {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : @Measure α m₀} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hΦ : IsYoungFunction Φ)
    {f : α → E} (hf : Integrable f μ) {c : ℝ≥0} (hc : 0 < c) :
    ∫⁻ x, Φ (‖μ[f | m] x‖₊ / c) ∂μ ≤ ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ := by
  let S : ℕ → Set α := spanningSets (μ.trim hm)
  have hS_meas_m : ∀ n, MeasurableSet[m] (S n) := fun n ↦ measurableSet_spanningSets (μ.trim hm) n
  have hS_meas : ∀ n, MeasurableSet[m₀] (S n) := fun n ↦ hm _ (hS_meas_m n)
  have hS_mono : Monotone S := monotone_spanningSets (μ.trim hm)
  have hS_union : (⋃ n, S n) = Set.univ := iUnion_spanningSets (μ.trim hm)
  have hpiece : ∀ n, ∫⁻ x in S n, Φ (‖μ[f | m] x‖₊ / c) ∂μ ≤ ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ := fun n ↦ by
    let ν : @Measure α m₀ := μ.restrict (S n)
    have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2
      ((le_trim hm).trans_lt (measure_spanningSets_lt_top (μ.trim hm) n)).ne
    have hce_eq : μ[f | m] =ᵐ[ν] ν[f | m] :=
      (condExp_restrict_ae_eq_restrict (μ := μ) hm (hS_meas_m n) hf).symm
    calc ∫⁻ x in S n, Φ (‖μ[f | m] x‖₊ / c) ∂μ
        = ∫⁻ x, Φ (‖ν[f | m] x‖₊ / c) ∂ν :=
          lintegral_congr_ae (hce_eq.mono fun x hx ↦ by simp [hx])
      _ ≤ ∫⁻ x, Φ (‖f x‖₊ / c) ∂ν :=
          lintegral_young_condExp_le_of_isFiniteMeasure hm hΦ hf.restrict hc
      _ ≤ ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ :=
          setLIntegral_le_lintegral (S n) _
  have hmeas_lhs : Measurable[m₀] fun x ↦ Φ (‖μ[f | m] x‖₊ / c) :=
    hΦ.measurable.comp
      (((stronglyMeasurable_condExp (m := m) (μ := μ) (f := f)).mono hm).nnNorm.measurable.div_const
        c)
  have hsup_eq : (⨆ n, (S n).indicator fun x ↦ Φ (‖μ[f | m] x‖₊ / c)) =
      fun x ↦ Φ (‖μ[f | m] x‖₊ / c) := by
    ext x; rw [iSup_apply]
    refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ x) ?_
    have hx : x ∈ ⋃ n, S n := hS_union ▸ Set.mem_univ x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    calc Φ (‖μ[f | m] x‖₊ / c) = (S n).indicator (fun y ↦ Φ (‖μ[f | m] y‖₊ / c)) x :=
          (Set.indicator_of_mem hn (fun y ↦ Φ (‖μ[f | m] y‖₊ / c))).symm
      _ ≤ ⨆ k, (S k).indicator (fun y ↦ Φ (‖μ[f | m] y‖₊ / c)) x :=
          le_iSup (fun k ↦ (S k).indicator (fun y ↦ Φ (‖μ[f | m] y‖₊ / c)) x) n
  have hlint_eq := lintegral_iSup (μ := μ) (fun n ↦ hmeas_lhs.indicator (hS_meas n))
    (fun k n hkn x ↦ Set.indicator_le_indicator_of_subset (hS_mono hkn) (fun _ ↦ zero_le) x)
  calc ∫⁻ x, Φ (‖μ[f | m] x‖₊ / c) ∂μ
      = ∫⁻ x, ⨆ n, (S n).indicator (fun y ↦ Φ (‖μ[f | m] y‖₊ / c)) x ∂μ :=
        lintegral_congr fun x ↦ (congrFun hsup_eq x).symm.trans (iSup_apply)
    _ = ⨆ n, ∫⁻ x, (S n).indicator (fun y ↦ Φ (‖μ[f | m] y‖₊ / c)) x ∂μ := hlint_eq
    _ ≤ ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ := iSup_le fun n ↦ by
        rw [lintegral_indicator (hS_meas n)]
        exact hpiece n

/-- **Conditional expectation contraction in Orlicz spaces for integrable functions**:
`eLuxemburgNorm Φ (μ[f | m]) μ ≤ eLuxemburgNorm Φ f μ` for any `Integrable f μ` and
sub-`σ`-algebra `m ≤ m₀` on which `μ` is `σ`-finite. -/
theorem eLuxemburgNorm_condExp_le_of_integrable {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : @Measure α m₀} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hΦ : IsYoungFunction Φ)
    {f : α → E} (hf : Integrable f μ) :
    eLuxemburgNorm Φ (μ[f | m]) μ ≤ eLuxemburgNorm Φ f μ := by
  rw [eLuxemburgNorm_def (f := f)]
  refine le_iInf₂ fun c hc ↦ le_iInf fun hbound ↦ ?_
  rw [eLuxemburgNorm_le_coe_iff hΦ
    ((stronglyMeasurable_condExp (m := m) (μ := μ) (f := f)).mono hm).aestronglyMeasurable hc]
  exact (lintegral_young_condExp_le_of_integrable hm hΦ hf hc).trans hbound

/-- Every element of an Orlicz space on a finite measure space is Bochner integrable
(`L^Φ ⊆ L^1`). -/
theorem MemOrlicz.integrable_of_isFiniteMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    (hΦ : IsYoungFunction Φ) {f : α → E} (hf : MemOrlicz Φ f μ) :
    Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hΨ : IsYoungFunction (youngComplement Φ) := hΦ.youngComplement
  obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hΨ.exists_lt_top
  let g : α → ℝ := fun _ ↦ 1
  have hg_norm : eLuxemburgNorm (youngComplement Φ) g μ < ∞ := by
    lift (youngComplement Φ) x₁ to ℝ≥0 using hx₁_lt.ne with B hB
    lift μ Set.univ to ℝ≥0 using measure_ne_top μ Set.univ with M hM
    set R : ℝ≥0 := max 1 (M * B)
    have hR1 : 1 ≤ R := le_max_left 1 _
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    set k : ℝ≥0 := (1 / x₁) * R
    have hk_pos : 0 < k := mul_pos (div_pos zero_lt_one hx₁_pos) hR_pos
    rw [eLuxemburgNorm_def]
    refine (iInf₂_le_of_le k hk_pos (iInf_le _ ?_)).trans_lt ENNReal.coe_lt_top
    have hdiv : ∀ x : α, ‖g x‖₊ / k = (1 / R) * x₁ := fun _ ↦ by
      simp [g, k, div_eq_inv_mul]
    simp_rw [hdiv]
    calc ∫⁻ _ : α, youngComplement Φ ((1 / R) * x₁) ∂μ
        ≤ ∫⁻ _ : α, ((1 / R : ℝ≥0) : ℝ≥0∞) * youngComplement Φ x₁ ∂μ :=
          lintegral_mono fun _ ↦ hΨ.map_mul_le (div_le_one_of_le₀ hR1 zero_le) x₁
      _ = ((1 / R : ℝ≥0) : ℝ≥0∞) * youngComplement Φ x₁ * μ Set.univ := by rw [lintegral_const]
      _ ≤ 1 := by
          rw [← hB, ← hM, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_one_iff,
            one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_one₀ hR_pos, mul_comm]
          exact le_max_right (1 : ℝ≥0) (M * B)
  have hholder := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ
    hf.aestronglyMeasurable (aestronglyMeasurable_const (b := (1 : ℝ)))
  have h1 : (∫⁻ x, ‖f x‖ₑ ∂μ) = ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ := by
    refine lintegral_congr fun x ↦ ?_; simp [g]
  rw [HasFiniteIntegral, h1]
  exact hholder.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLuxemburgNorm_lt_top) hg_norm)

private lemma memOrlicz_restrict {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Set α) {f : α → E} (hf : MemOrlicz Φ f μ) :
    MemOrlicz Φ f (μ.restrict s) := by
  refine memOrlicz_iff.2 ⟨hf.aestronglyMeasurable.restrict, ?_⟩
  refine lt_of_le_of_lt ?_ hf.eLuxemburgNorm_lt_top
  rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
  exact le_iInf₂ fun d hd ↦ le_iInf fun hd_int ↦
    iInf₂_le_of_le d hd (iInf_le _ ((setLIntegral_le_lintegral s _).trans hd_int))

/-- **Unconditional conditional expectation contraction in Orlicz spaces**:
`eLuxemburgNorm Φ (μ[f | m]) μ ≤ eLuxemburgNorm Φ f μ` for every `f : α → E`. -/
theorem eLuxemburgNorm_condExp_le {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : @Measure α m₀} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hΦ : IsYoungFunction Φ)
    {f : α → E} (_hf : AEStronglyMeasurable f μ) :
    eLuxemburgNorm Φ (μ[f | m]) μ ≤ eLuxemburgNorm Φ f μ := by
  by_cases hf_int : Integrable f μ
  · exact eLuxemburgNorm_condExp_le_of_integrable hm hΦ hf_int
  · rw [condExp_of_not_integrable hf_int, eLuxemburgNorm_zero_of_map_zero hΦ.map_zero]
    exact bot_le

/-- Conditional expectation preserves Orlicz membership `MemOrlicz Φ · μ`. -/
theorem MemOrlicz.condExp {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : @Measure α m₀} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hΦ : IsYoungFunction Φ)
    {f : α → E} (hf : MemOrlicz Φ f μ) :
    MemOrlicz Φ (μ[f | m]) μ :=
  memOrlicz_iff.2
    ⟨((stronglyMeasurable_condExp (m := m) (μ := μ) (f := f)).mono hm).aestronglyMeasurable,
      (eLuxemburgNorm_condExp_le hm hΦ hf.aestronglyMeasurable).trans_lt hf.eLuxemburgNorm_lt_top⟩

/-- Pointwise conditional expectation on an Orlicz space over a `σ`-finite sub-`σ`-algebra `m`,
obtained by gluing conditional expectations over the canonical spanning sets of `μ.trim hm`. -/
noncomputable def condExpOrliczRaw {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : @Measure α m₀) (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (f : α → E) (x : α) : E := by
  classical
  let n := Nat.find (Set.mem_iUnion.1 (iUnion_spanningSets (μ.trim hm) ▸ Set.mem_univ x))
  exact (μ.restrict (spanningSets (μ.trim hm) n))[f | m] x

/-- Pointwise unfolding of `MeasureTheory.condExpOrliczRaw`. -/
theorem condExpOrliczRaw_apply {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : @Measure α m₀) (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (f : α → E) (x : α) :
    condExpOrliczRaw μ hm f x =
      (μ.restrict (spanningSets (μ.trim hm)
        (@Nat.find (fun k ↦ x ∈ spanningSets (μ.trim hm) k) (Classical.decPred _)
          (Set.mem_iUnion.1 (iUnion_spanningSets (μ.trim hm) ▸ Set.mem_univ x)))))[f | m] x :=
  rfl

private lemma condExpOrliczRaw_ae_eq_restrict {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : @Measure α m₀) (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hΦ : IsYoungFunction Φ) {f : α → E} (hf : MemOrlicz Φ f μ) (n : ℕ) :
    condExpOrliczRaw μ hm f =ᵐ[μ.restrict (spanningSets (μ.trim hm) n)]
      (μ.restrict (spanningSets (μ.trim hm) n))[f | m] := by
  classical
  let S := spanningSets (μ.trim hm)
  have hS_meas_m : ∀ k, MeasurableSet[m] (S k) := fun k ↦ measurableSet_spanningSets (μ.trim hm) k
  have hS_meas : ∀ k, MeasurableSet[m₀] (S k) := fun k ↦ hm _ (hS_meas_m k)
  have hS_mono : Monotone S := monotone_spanningSets (μ.trim hm)
  let ν : @Measure α m₀ := μ.restrict (S n)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2
    ((le_trim hm).trans_lt (measure_spanningSets_lt_top (μ.trim hm) n)).ne
  have hf_int_ν : Integrable f ν := (memOrlicz_restrict (S n) hf).integrable_of_isFiniteMeasure hΦ
  have hagree_k : ∀ k ∈ Finset.range (n + 1),
      ∀ᵐ x ∂ν, x ∈ S k → (μ.restrict (S k))[f | m] x = ν[f | m] x := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hrest : ν.restrict (S k) = μ.restrict (S k) :=
      Measure.restrict_restrict_of_subset (hS_mono hkn)
    have hae := condExp_restrict_ae_eq_restrict (μ := ν) hm (hS_meas_m k) hf_int_ν
    rw [hrest] at hae
    exact ae_restrict_of_ae ((ae_restrict_iff' (hS_meas k)).1 hae)
  have hall : ∀ᵐ x ∂ν, ∀ k ∈ Finset.range (n + 1),
      x ∈ S k → (μ.restrict (S k))[f | m] x = ν[f | m] x :=
    (ae_ball_iff (Finset.countable_toSet _)).2 hagree_k
  filter_upwards [hall, self_mem_ae_restrict (hS_meas n)] with x hx hxn
  let hx_ex : ∃ k, x ∈ S k := Set.mem_iUnion.1 (iUnion_spanningSets (μ.trim hm) ▸ Set.mem_univ x)
  let idx := Nat.find hx_ex
  have hidx_le : idx ≤ n := Nat.find_min' hx_ex hxn
  have hidx_mem : x ∈ S idx := Nat.find_spec hx_ex
  exact hx idx (Finset.mem_range.2 (Nat.lt_succ_of_le hidx_le)) hidx_mem

lemma memOrlicz_condExpOrliczRaw {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : @Measure α m₀) (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hΦ : IsYoungFunction Φ) {f : α → E} (hf : MemOrlicz Φ f μ) :
    MemOrlicz Φ (condExpOrliczRaw μ hm f) μ ∧
      eLuxemburgNorm Φ (condExpOrliczRaw μ hm f) μ ≤ eLuxemburgNorm Φ f μ := by
  let S := spanningSets (μ.trim hm)
  have hS_meas_m : ∀ n, MeasurableSet[m] (S n) := fun n ↦ measurableSet_spanningSets (μ.trim hm) n
  have hS_meas : ∀ n, MeasurableSet[m₀] (S n) := fun n ↦ hm _ (hS_meas_m n)
  have hS_mono : Monotone S := monotone_spanningSets (μ.trim hm)
  have hS_union : (⋃ n, S n) = Set.univ := iUnion_spanningSets (μ.trim hm)
  have haes : AEStronglyMeasurable (condExpOrliczRaw μ hm f) μ := by
    have huniv : μ.restrict (⋃ n, S n) = μ := by rw [hS_union, Measure.restrict_univ]
    have haes' : AEStronglyMeasurable (condExpOrliczRaw μ hm f) (μ.restrict (⋃ n, S n)) := by
      rw [aestronglyMeasurable_iUnion_iff (s := S)]
      intro n
      have hsub : AEStronglyMeasurable ((μ.restrict (S n))[f | m]) (μ.restrict (S n)) :=
        ((stronglyMeasurable_condExp (m := m) (μ := μ.restrict (S n))
          (f := f)).mono hm).aestronglyMeasurable
      exact hsub.congr (condExpOrliczRaw_ae_eq_restrict μ hm hΦ hf n).symm
    rwa [huniv] at haes'
  have hnorm_le : eLuxemburgNorm Φ (condExpOrliczRaw μ hm f) μ ≤ eLuxemburgNorm Φ f μ := by
    rw [eLuxemburgNorm_def (f := f)]
    refine le_iInf₂ fun c hc ↦ le_iInf fun hbound ↦ ?_
    rw [eLuxemburgNorm_le_coe_iff hΦ haes hc]
    have hpiece : ∀ n, ∫⁻ x in S n, Φ (‖condExpOrliczRaw μ hm f x‖₊ / c) ∂μ ≤ 1 := fun n ↦ by
      let ν : @Measure α m₀ := μ.restrict (S n)
      have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2
        ((le_trim hm).trans_lt (measure_spanningSets_lt_top (μ.trim hm) n)).ne
      have hf_int_ν : Integrable f ν :=
        (memOrlicz_restrict (S n) hf).integrable_of_isFiniteMeasure hΦ
      have hbound_ν : eLuxemburgNorm Φ f ν ≤ (c : ℝ≥0∞) := by
        rw [eLuxemburgNorm_def]
        exact iInf₂_le_of_le c hc (iInf_le _ ((setLIntegral_le_lintegral (S n) _).trans hbound))
      have hce_meas : AEStronglyMeasurable (ν[f | m]) ν :=
        ((stronglyMeasurable_condExp (m := m) (μ := ν) (f := f)).mono hm).aestronglyMeasurable
      calc ∫⁻ x in S n, Φ (‖condExpOrliczRaw μ hm f x‖₊ / c) ∂μ
          = ∫⁻ x, Φ (‖ν[f | m] x‖₊ / c) ∂ν :=
            lintegral_congr_ae ((condExpOrliczRaw_ae_eq_restrict μ hm hΦ hf n).mono fun x hx ↦ by
              dsimp [ν]; rw [hx])
        _ ≤ 1 :=
            (eLuxemburgNorm_le_coe_iff hΦ hce_meas hc).1
              ((eLuxemburgNorm_condExp_le_of_integrable hm hΦ hf_int_ν).trans hbound_ν)
    obtain ⟨g, hg_meas, hg_ae⟩ := haes
    have hmeas_lhs : Measurable[m₀] fun x ↦ Φ (‖g x‖₊ / c) :=
      hΦ.measurable.comp (hg_meas.nnNorm.measurable.div_const c)
    have hsup_eq : (⨆ n, (S n).indicator fun x ↦ Φ (‖g x‖₊ / c)) =
        fun x ↦ Φ (‖g x‖₊ / c) := by
      ext x; rw [iSup_apply]
      refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ x) ?_
      have hx : x ∈ ⋃ n, S n := hS_union ▸ Set.mem_univ x
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      calc Φ (‖g x‖₊ / c) = (S n).indicator (fun y ↦ Φ (‖g y‖₊ / c)) x :=
            (Set.indicator_of_mem hn (fun y ↦ Φ (‖g y‖₊ / c))).symm
        _ ≤ ⨆ k, (S k).indicator (fun y ↦ Φ (‖g y‖₊ / c)) x :=
            le_iSup (fun k ↦ (S k).indicator (fun y ↦ Φ (‖g y‖₊ / c)) x) n
    have hlint_eq := lintegral_iSup (μ := μ) (fun n ↦ hmeas_lhs.indicator (hS_meas n))
      (fun k n hkn x ↦ Set.indicator_le_indicator_of_subset (hS_mono hkn) (fun _ ↦ zero_le) x)
    calc ∫⁻ x, Φ (‖condExpOrliczRaw μ hm f x‖₊ / c) ∂μ
        = ∫⁻ x, Φ (‖g x‖₊ / c) ∂μ := lintegral_congr_ae (hg_ae.mono fun x hx ↦ by simp [hx])
      _ = ∫⁻ x, ⨆ n, (S n).indicator (fun y ↦ Φ (‖g y‖₊ / c)) x ∂μ :=
          lintegral_congr fun x ↦ (congrFun hsup_eq x).symm.trans (iSup_apply)
      _ = ⨆ n, ∫⁻ x, (S n).indicator (fun y ↦ Φ (‖g y‖₊ / c)) x ∂μ := hlint_eq
      _ ≤ 1 := iSup_le fun n ↦ by
          rw [lintegral_indicator (hS_meas n)]
          calc ∫⁻ x in S n, Φ (‖g x‖₊ / c) ∂μ
              = ∫⁻ x in S n, Φ (‖condExpOrliczRaw μ hm f x‖₊ / c) ∂μ :=
                lintegral_congr_ae ((ae_restrict_of_ae hg_ae.symm).mono fun x hx ↦ by simp [hx])
            _ ≤ 1 := hpiece n
  exact ⟨memOrlicz_iff.2 ⟨haes, hnorm_le.trans_lt hf.eLuxemburgNorm_lt_top⟩, hnorm_le⟩

/-- Conditional expectation as a contractive `𝕜`-linear operator on `OrliczLp E Φ hΦ μ`
(valid for any `σ`-finite measure on `m`). -/
noncomputable def OrliczLp.condExpCLM {α : Type*} (𝕜 E : Type*) {m m₀ : MeasurableSpace α}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace 𝕜 E]
    {μ : @Measure α m₀} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hΦ : IsYoungFunction Φ) :
    OrliczLp E Φ hΦ μ →L[𝕜] OrliczLp E Φ hΦ μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memOrlicz_condExpOrliczRaw μ hm hΦ (OrliczLp.memOrlicz f)).1.toOrliczLp hΦ
          (condExpOrliczRaw μ hm (⇑f))
      map_add' := fun f g ↦ by
        refine OrliczLp.ext ?_
        have hf_int : ∀ n, Integrable (⇑f) (μ.restrict (spanningSets (μ.trim hm) n)) := fun n ↦
          have : IsFiniteMeasure (μ.restrict (spanningSets (μ.trim hm) n)) :=
            isFiniteMeasure_restrict.2
              ((le_trim hm).trans_lt (measure_spanningSets_lt_top (μ.trim hm) n)).ne
          (memOrlicz_restrict _ (OrliczLp.memOrlicz f)).integrable_of_isFiniteMeasure hΦ
        have hg_int : ∀ n, Integrable (⇑g) (μ.restrict (spanningSets (μ.trim hm) n)) := fun n ↦
          have : IsFiniteMeasure (μ.restrict (spanningSets (μ.trim hm) n)) :=
            isFiniteMeasure_restrict.2
              ((le_trim hm).trans_lt (measure_spanningSets_lt_top (μ.trim hm) n)).ne
          (memOrlicz_restrict _ (OrliczLp.memOrlicz g)).integrable_of_isFiniteMeasure hΦ
        refine (isCountablySpanning_spanningSets (μ.trim hm)).null_of_forall_restrict_null
          (by rintro _ ⟨n, rfl⟩; exact hm _ (measurableSet_spanningSets (μ.trim hm) n)) ?_
        rintro _ ⟨n, rfl⟩
        let S := spanningSets (μ.trim hm) n
        have hfg_int : Integrable (⇑(f + g)) (μ.restrict S) :=
          ((hf_int n).add (hg_int n)).congr (ae_restrict_of_ae (OrliczLp.coeFn_add f g).symm)
        refine ae_iff.1 ?_
        have h1 := ae_restrict_of_ae (s := S) (OrliczLp.coeFn_toOrliczLp (hΦ := hΦ)
          (memOrlicz_condExpOrliczRaw μ hm hΦ (OrliczLp.memOrlicz (f + g))).1)
        have h2 := condExpOrliczRaw_ae_eq_restrict μ hm hΦ (OrliczLp.memOrlicz (f + g)) n
        have h3 := condExp_congr_ae (m := m) (ae_restrict_of_ae (s := S) (OrliczLp.coeFn_add f g))
        have h4 := condExp_add (hf_int n) (hg_int n) m
        have h5 := (condExpOrliczRaw_ae_eq_restrict μ hm hΦ (OrliczLp.memOrlicz f) n).symm
        have h6 := (condExpOrliczRaw_ae_eq_restrict μ hm hΦ (OrliczLp.memOrlicz g) n).symm
        have h7 := ae_restrict_of_ae (s := S) (OrliczLp.coeFn_add
          ((memOrlicz_condExpOrliczRaw μ hm hΦ (OrliczLp.memOrlicz f)).1.toOrliczLp hΦ
            (condExpOrliczRaw μ hm (⇑f)))
          ((memOrlicz_condExpOrliczRaw μ hm hΦ (OrliczLp.memOrlicz g)).1.toOrliczLp hΦ
            (condExpOrliczRaw μ hm (⇑g))))
        have h8 := ae_restrict_of_ae (s := S) (OrliczLp.coeFn_toOrliczLp (hΦ := hΦ)
          (memOrlicz_condExpOrliczRaw μ hm hΦ (OrliczLp.memOrlicz f)).1)
        have h9 := ae_restrict_of_ae (s := S) (OrliczLp.coeFn_toOrliczLp (hΦ := hΦ)
          (memOrlicz_condExpOrliczRaw μ hm hΦ (OrliczLp.memOrlicz g)).1)
        filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9] with
          x hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9
        simp only [Pi.add_apply] at hx3 hx4 hx7
        rw [hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9]
      map_smul' := fun c f ↦ by
        refine OrliczLp.ext ?_
        have hf_int : ∀ n, Integrable (⇑f) (μ.restrict (spanningSets (μ.trim hm) n)) := fun n ↦
          have : IsFiniteMeasure (μ.restrict (spanningSets (μ.trim hm) n)) :=
            isFiniteMeasure_restrict.2
              ((le_trim hm).trans_lt (measure_spanningSets_lt_top (μ.trim hm) n)).ne
          (memOrlicz_restrict _ (OrliczLp.memOrlicz f)).integrable_of_isFiniteMeasure hΦ
        refine (isCountablySpanning_spanningSets (μ.trim hm)).null_of_forall_restrict_null
          (by rintro _ ⟨n, rfl⟩; exact hm _ (measurableSet_spanningSets (μ.trim hm) n)) ?_
        rintro _ ⟨n, rfl⟩
        let S := spanningSets (μ.trim hm) n
        have hcf_int : Integrable (⇑(c • f)) (μ.restrict S) :=
          ((hf_int n).smul c).congr (ae_restrict_of_ae (OrliczLp.coeFn_smul c f).symm)
        refine ae_iff.1 ?_
        have h1 := ae_restrict_of_ae (s := S) (OrliczLp.coeFn_toOrliczLp (hΦ := hΦ)
          (memOrlicz_condExpOrliczRaw μ hm hΦ (OrliczLp.memOrlicz (c • f))).1)
        have h2 := condExpOrliczRaw_ae_eq_restrict μ hm hΦ (OrliczLp.memOrlicz (c • f)) n
        have h3 := condExp_congr_ae (m := m) (ae_restrict_of_ae (s := S) (OrliczLp.coeFn_smul c f))
        have h4 := condExp_smul (μ := μ.restrict S) c (⇑f) m
        have h5 := (condExpOrliczRaw_ae_eq_restrict μ hm hΦ (OrliczLp.memOrlicz f) n).symm
        have h6 := ae_restrict_of_ae (s := S) (OrliczLp.coeFn_smul c
          ((memOrlicz_condExpOrliczRaw μ hm hΦ (OrliczLp.memOrlicz f)).1.toOrliczLp hΦ
            (condExpOrliczRaw μ hm (⇑f))))
        have h7 := ae_restrict_of_ae (s := S) (OrliczLp.coeFn_toOrliczLp (hΦ := hΦ)
          (memOrlicz_condExpOrliczRaw μ hm hΦ (OrliczLp.memOrlicz f)).1)
        filter_upwards [h1, h2, h3, h4, h5, h6, h7] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7
        simp only [RingHom.id_apply, Pi.smul_apply] at hx3 hx4 hx6 ⊢
        rw [hx1, hx2, hx3, hx4, hx5, hx6, hx7] }
    1 fun f ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [OrliczLp.norm_toOrliczLp, OrliczLp.norm_def]
      exact ENNReal.toReal_mono (OrliczLp.eLuxemburgNorm_ne_top f)
        (memOrlicz_condExpOrliczRaw μ hm hΦ (OrliczLp.memOrlicz f)).2

theorem OrliczLp.coeFn_condExpCLM_restrict {α : Type*} (𝕜 E : Type*) {m m₀ : MeasurableSpace α}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace 𝕜 E]
    {μ : @Measure α m₀} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hΦ : IsYoungFunction Φ) (f : OrliczLp E Φ hΦ μ) (n : ℕ) :
    ⇑(OrliczLp.condExpCLM (Φ := Φ) 𝕜 E hm hΦ f) =ᵐ[μ.restrict (spanningSets (μ.trim hm) n)]
      (μ.restrict (spanningSets (μ.trim hm) n))[f | m] := by
  calc ⇑(OrliczLp.condExpCLM (Φ := Φ) 𝕜 E hm hΦ f)
      =ᵐ[μ.restrict (spanningSets (μ.trim hm) n)] condExpOrliczRaw μ hm (⇑f) :=
        ae_restrict_of_ae (OrliczLp.coeFn_toOrliczLp (hΦ := hΦ)
          (memOrlicz_condExpOrliczRaw μ hm hΦ (OrliczLp.memOrlicz f)).1)
    _ =ᵐ[μ.restrict (spanningSets (μ.trim hm) n)]
        (μ.restrict (spanningSets (μ.trim hm) n))[f | m] :=
        condExpOrliczRaw_ae_eq_restrict μ hm hΦ (OrliczLp.memOrlicz f) n

theorem OrliczLp.coeFn_condExpCLM_of_integrable {α : Type*} (𝕜 E : Type*) {m m₀ : MeasurableSpace α}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace 𝕜 E]
    {μ : @Measure α m₀} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hΦ : IsYoungFunction Φ) {f : OrliczLp E Φ hΦ μ} (hf : Integrable (⇑f) μ) :
    ⇑(OrliczLp.condExpCLM (Φ := Φ) 𝕜 E hm hΦ f) =ᵐ[μ] μ[f | m] := by
  refine (isCountablySpanning_spanningSets (μ.trim hm)).null_of_forall_restrict_null
    (by rintro _ ⟨n, rfl⟩; exact hm _ (measurableSet_spanningSets (μ.trim hm) n)) ?_
  rintro _ ⟨n, rfl⟩
  exact (OrliczLp.coeFn_condExpCLM_restrict (Φ := Φ) 𝕜 E hm hΦ f n).trans
    (condExp_restrict_ae_eq_restrict (μ := μ) hm (measurableSet_spanningSets (μ.trim hm) n) hf)

@[simp] theorem OrliczLp.coeFn_condExpCLM {α : Type*} (𝕜 E : Type*) {m m₀ : MeasurableSpace α}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace 𝕜 E]
    {μ : @Measure α m₀} [IsFiniteMeasure μ] (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hΦ : IsYoungFunction Φ) (f : OrliczLp E Φ hΦ μ) :
    ⇑(OrliczLp.condExpCLM (Φ := Φ) 𝕜 E hm hΦ f) =ᵐ[μ] μ[f | m] :=
  OrliczLp.coeFn_condExpCLM_of_integrable (Φ := Φ) 𝕜 E hm hΦ
    ((OrliczLp.memOrlicz f).integrable_of_isFiniteMeasure hΦ)

theorem OrliczLp.norm_condExpCLM_le_one {α : Type*} (𝕜 E : Type*) {m m₀ : MeasurableSpace α}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace 𝕜 E]
    {μ : @Measure α m₀} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hΦ : IsYoungFunction Φ) :
    ‖OrliczLp.condExpCLM (Φ := Φ) (μ := μ) 𝕜 E hm hΦ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end ConditionalExpectationContraction

end MeasureTheory
