module

public import PaperLib.Analysis.Distribution.TemperedSupport
public import Mathlib.Analysis.Fourier.PoissonSummation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Meyer–Kolountzakis Spectral-Gap Periodic Measures

This module develops weighted Schwartz seminorms, spatial translation of tempered distributions,
$M$-periodic grid measures supported on $M^{-1}\mathbb{Z}$, the distributional Poisson summation
formula, the Meyer–Kolountzakis spectral-gap existence theorem, and a quantitative shift-difference
seminorm estimate:

1. **Weighted Schwartz seminorms and duality bounds** (`SchwartzMap.weightedSeminorm`,
   `TemperedDistribution.exists_weightedSeminorm_bound`,
   `SchwartzMap.mkTemperedDistributionOfWeightedBound`): equivalence between the standard Schwartz
   seminorm family on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and the weighted norms
   $\sup_{x \in \mathbb{R},\, k \le m} (1 + |x|^n) \|\varphi^{(k)}(x)\|$.
2. **Translation of tempered distributions** (`TemperedDistribution.translate`,
   `TemperedDistribution.fourier_translate`, `TemperedDistribution.dsupport_translate`,
   `TemperedDistribution.dsupport_fourier_translate`): spatial translation on $\mathcal{S}'(E,
   \mathbb{C})$ shifts physical support by $+a$, acts on the Fourier side by multiplication by the
   unit-modulus character $\xi \mapsto e^{-2\pi i \langle a, \xi \rangle}$, and preserves the
   distributional support of $\widehat{u}$.
3. **$M$-periodic grid measures and distributional Poisson summation**
   (`SchwartzMap.periodGridTemperedDistribution`, `SchwartzMap.discreteDualCoeff`,
   `SchwartzMap.fourier_periodGridTemperedDistribution`,
   `SchwartzMap.dsupport_periodGridTemperedDistribution`,
   `SchwartzMap.dsupport_periodGrid_subset_compl_Icc`): for $M \ge 1$ and $c \in
   \mathbb{C}^{\mathrm{Fin}(M^2)}$, the $M$-periodic Dirac comb
   $\sum_{k \in \mathbb{Z}} \sum_{j=0}^{M^2 - 1} c_j \delta_{kM + j/M}$ has Fourier transform
   given by the grid measure with discrete dual coefficients $\widehat{c}_r$, and central spectral
   gaps in $c$ exclude $[-\alpha M, \alpha M]$ from its distributional support.
4. **Meyer–Kolountzakis spectral-gap existence theorem**
   (`SchwartzMap.exists_meyerKolountzakis_periodGrid`): for $0 < \alpha < 1/6$ and $M > 2$,
   dimension counting on the finite Fourier restriction map produces a normalized nonzero
   coefficient vector $c$ vanishing on the boundary bands $j \le \alpha M^2$ and
   $(1 - \alpha)M^2 \le j$ together with its discrete dual $\widehat{c}$, forcing both
   $\mathrm{supp}(\mu_c)$ and $\mathrm{supp}(\widehat{\mu}_c)$ to lie in
   $M^{-1}\mathbb{Z} \setminus [-\alpha M, \alpha M]$.
5. **Quantitative shift-difference bound** (`SchwartzMap.norm_periodGrid_shift_sub_le`): for
   $M > 2$, $|h| < M / 3$, and $0 < \tau < 1$,
   $|\langle \tau_{h+\tau}\mu_c - \tau_h\mu_c, \varphi \rangle| \le
   6 M^2 \|\varphi\|_{2,1} \|c\|_\infty \tau$.

## Main declarations

* `SchwartzMap.weightedSeminorm`, `SchwartzMap.weightedSeminorm_def`,
  `SchwartzMap.weightedSeminorm_nonneg`, `SchwartzMap.le_weightedSeminorm`,
  `SchwartzMap.seminorm_le_weightedSeminorm`,
  `SchwartzMap.weightedSeminorm_le_two_mul_sup_seminorm`,
  `TemperedDistribution.exists_weightedSeminorm_bound`,
  `SchwartzMap.mkTemperedDistributionOfWeightedBound`,
  `SchwartzMap.mkTemperedDistributionOfWeightedBound_apply`
* `TemperedDistribution.translate`, `TemperedDistribution.translate_def`,
  `TemperedDistribution.translate_apply`, `TemperedDistribution.translate_zero`,
  `TemperedDistribution.translate_translate`, `TemperedDistribution.translate_add`,
  `TemperedDistribution.translate_sub`, `TemperedDistribution.translate_neg`,
  `TemperedDistribution.translate_smul`, `TemperedDistribution.translate_delta`,
  `TemperedDistribution.fourier_translate`, `TemperedDistribution.dsupport_translate`,
  `TemperedDistribution.dsupport_fourier_translate`
* `SchwartzMap.periodGridTemperedDistribution`, `SchwartzMap.periodGridTemperedDistribution_apply`,
  `SchwartzMap.discreteDualCoeff`, `SchwartzMap.discreteDualCoeff_def`,
  `SchwartzMap.discreteDualCoeff_apply`, `SchwartzMap.fourier_periodGridTemperedDistribution`,
  `SchwartzMap.dsupport_periodGridTemperedDistribution`,
  `SchwartzMap.dsupport_periodGrid_subset_compl_Icc`
* `SchwartzMap.exists_meyerKolountzakis_periodGrid`
* `SchwartzMap.norm_periodGrid_shift_sub_le`

## References

* Serhii Favorov, *The crystalline measure that is not a Fourier Quasicrystal*, arXiv:2401.01121
  (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Weighted Schwartz Seminorms and Duality Bounds -/

namespace SchwartzMap

section WeightedSeminorm

/-- Weighted $(1 + |x|^n)$-derivative seminorm on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ up to
derivative order `m`. -/
@[expose] def weightedSeminorm (n m : ℕ) (φ : 𝓢(ℝ, ℂ)) : ℝ :=
  sSup (Set.range fun p : ℝ × Fin (m + 1) ↦
    (1 + |p.1| ^ n) * ‖iteratedDeriv p.2.val φ p.1‖)

/-- Definitional unfolding of `SchwartzMap.weightedSeminorm`. -/
theorem weightedSeminorm_def (n m : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    weightedSeminorm n m φ =
      sSup (Set.range fun p : ℝ × Fin (m + 1) ↦
        (1 + |p.1| ^ n) * ‖iteratedDeriv p.2.val φ p.1‖) := rfl

private theorem bddAbove_range_weightedSeminorm (n m : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    BddAbove (Set.range fun p : ℝ × Fin (m + 1) ↦
      (1 + |p.1| ^ n) * ‖iteratedDeriv p.2.val φ p.1‖) := by
  refine ⟨∑ k : Fin (m + 1),
    (SchwartzMap.seminorm ℝ 0 k.val φ + SchwartzMap.seminorm ℝ n k.val φ), ?_⟩
  rintro _ ⟨⟨x, k⟩, rfl⟩
  have h0 : ‖iteratedDeriv k.val φ x‖ ≤ SchwartzMap.seminorm ℝ 0 k.val φ := by
    simpa using SchwartzMap.le_seminorm' ℝ 0 k.val φ x
  have hn : |x| ^ n * ‖iteratedDeriv k.val φ x‖ ≤ SchwartzMap.seminorm ℝ n k.val φ :=
    SchwartzMap.le_seminorm' ℝ n k.val φ x
  have hterm : (1 + |x| ^ n) * ‖iteratedDeriv k.val φ x‖ ≤
      SchwartzMap.seminorm ℝ 0 k.val φ + SchwartzMap.seminorm ℝ n k.val φ := by
    calc (1 + |x| ^ n) * ‖iteratedDeriv k.val φ x‖
        = ‖iteratedDeriv k.val φ x‖ + |x| ^ n * ‖iteratedDeriv k.val φ x‖ := by ring
      _ ≤ SchwartzMap.seminorm ℝ 0 k.val φ + SchwartzMap.seminorm ℝ n k.val φ := add_le_add h0 hn
  refine hterm.trans (Finset.single_le_sum
    (f := fun i : Fin (m + 1) ↦
      SchwartzMap.seminorm ℝ 0 i.val φ + SchwartzMap.seminorm ℝ n i.val φ)
    (fun i _ ↦ add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) (Finset.mem_univ k))

/-- `SchwartzMap.weightedSeminorm` is always nonnegative. -/
theorem weightedSeminorm_nonneg (n m : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    0 ≤ weightedSeminorm n m φ := by
  rw [weightedSeminorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨p, rfl⟩
  positivity

/-- Every weighted derivative value $(1 + |x|^n) \|\varphi^{(k)}(x)\|$ with `k ≤ m` is bounded by
`SchwartzMap.weightedSeminorm n m φ`. -/
theorem le_weightedSeminorm {n m k : ℕ} (hk : k ≤ m) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (1 + |x| ^ n) * ‖iteratedDeriv k φ x‖ ≤ weightedSeminorm n m φ := by
  rw [weightedSeminorm_def]
  exact le_csSup (bddAbove_range_weightedSeminorm n m φ)
    ⟨(x, ⟨k, Nat.lt_succ_of_le hk⟩), rfl⟩

/-- Any standard Schwartz seminorm of order `(a, k)` with `a ≤ n` and `k ≤ m` is bounded by
`SchwartzMap.weightedSeminorm n m φ`. -/
theorem seminorm_le_weightedSeminorm {a k n m : ℕ} (ha : a ≤ n) (hk : k ≤ m) (φ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℝ a k φ ≤ weightedSeminorm n m φ := by
  refine SchwartzMap.seminorm_le_bound' ℝ a k φ (weightedSeminorm_nonneg n m φ) fun x ↦ ?_
  have hpow : |x| ^ a ≤ 1 + |x| ^ n := by
    rcases le_total |x| 1 with hx1 | hx1
    · exact (pow_le_one₀ (abs_nonneg x) hx1).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ hx1 ha).trans (le_add_of_nonneg_left zero_le_one)
  calc |x| ^ a * ‖iteratedDeriv k φ x‖
      ≤ (1 + |x| ^ n) * ‖iteratedDeriv k φ x‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ weightedSeminorm n m φ := le_weightedSeminorm hk φ x

/-- `SchwartzMap.weightedSeminorm n m φ` is bounded by twice the supremum of standard Schwartz
seminorms over `Finset.Iic (n, m)`. -/
theorem weightedSeminorm_le_two_mul_sup_seminorm (n m : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    weightedSeminorm n m φ ≤
      2 * (Finset.Iic (n, m)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) φ := by
  rw [weightedSeminorm_def]
  refine Real.sSup_le ?_ (mul_nonneg zero_le_two (apply_nonneg _ _))
  rintro _ ⟨⟨x, k⟩, rfl⟩
  have hk_mem0 : (0, k.val) ∈ Finset.Iic (n, m) :=
    Finset.mem_Iic.mpr ⟨Nat.zero_le n, Nat.lt_succ_iff.mp k.isLt⟩
  have hk_memn : (n, k.val) ∈ Finset.Iic (n, m) :=
    Finset.mem_Iic.mpr ⟨le_rfl, Nat.lt_succ_iff.mp k.isLt⟩
  have h0 : ‖iteratedDeriv k.val φ x‖ ≤
      (Finset.Iic (n, m)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) φ := by
    have h1 : ‖iteratedDeriv k.val φ x‖ ≤ SchwartzMap.seminorm ℝ 0 k.val φ := by
      simpa using SchwartzMap.le_seminorm' ℝ 0 k.val φ x
    exact h1.trans (Seminorm.le_def.mp
      (Finset.le_sup (f := fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ p.1 p.2) hk_mem0) φ)
  have hn : |x| ^ n * ‖iteratedDeriv k.val φ x‖ ≤
      (Finset.Iic (n, m)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) φ :=
    (SchwartzMap.le_seminorm' ℝ n k.val φ x).trans (Seminorm.le_def.mp
      (Finset.le_sup (f := fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ p.1 p.2) hk_memn) φ)
  calc (1 + |x| ^ n) * ‖iteratedDeriv k.val φ x‖
      = ‖iteratedDeriv k.val φ x‖ + |x| ^ n * ‖iteratedDeriv k.val φ x‖ := by ring
    _ ≤ (Finset.Iic (n, m)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) φ +
          (Finset.Iic (n, m)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) φ := add_le_add h0 hn
    _ = 2 * (Finset.Iic (n, m)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) φ := by ring

/-- Construct a tempered distribution on `ℝ` from a `ℂ`-linear functional bounded by a weighted
Schwartz seminorm. -/
@[expose] def mkTemperedDistributionOfWeightedBound (A : 𝓢(ℝ, ℂ) → ℂ)
    (hadd : ∀ φ ψ : 𝓢(ℝ, ℂ), A (φ + ψ) = A φ + A ψ)
    (hsmul : ∀ (a : ℂ) (φ : 𝓢(ℝ, ℂ)), A (a • φ) = a • A φ)
    {C : ℝ} {n m : ℕ} (hC : 0 ≤ C)
    (hbound : ∀ φ : 𝓢(ℝ, ℂ), ‖A φ‖ ≤ C * weightedSeminorm n m φ) : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ
    (SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ) A hadd hsmul
      ⟨Finset.Iic (n, m), 2 * C, by positivity, fun φ ↦ by
        have hsup : (Finset.Iic (n, m)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) φ ≤
            (Finset.Iic (n, m)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ := by
          refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun p hp ↦ ?_
          refine SchwartzMap.seminorm_le_bound' ℝ p.1 p.2 φ (apply_nonneg _ _) fun x ↦ ?_
          have hle := SchwartzMap.le_seminorm' ℂ p.1 p.2 φ x
          rw [← SchwartzMap.schwartzSeminormFamily_apply] at hle
          exact hle.trans (Seminorm.le_def.mp
            (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) hp) φ)
        calc ‖A φ‖ ≤ C * weightedSeminorm n m φ := hbound φ
          _ ≤ C * (2 * (Finset.Iic (n, m)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) φ) :=
              mul_le_mul_of_nonneg_left (weightedSeminorm_le_two_mul_sup_seminorm n m φ) hC
          _ ≤ 2 * C * (Finset.Iic (n, m)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ := by
              nlinarith⟩)

/-- Evaluation of `SchwartzMap.mkTemperedDistributionOfWeightedBound` on a Schwartz test
function. -/
@[simp, grind =]
theorem mkTemperedDistributionOfWeightedBound_apply (A : 𝓢(ℝ, ℂ) → ℂ)
    (hadd : ∀ φ ψ : 𝓢(ℝ, ℂ), A (φ + ψ) = A φ + A ψ)
    (hsmul : ∀ (a : ℂ) (φ : 𝓢(ℝ, ℂ)), A (a • φ) = a • A φ)
    {C : ℝ} {n m : ℕ} (hC : 0 ≤ C)
    (hbound : ∀ φ : 𝓢(ℝ, ℂ), ‖A φ‖ ≤ C * weightedSeminorm n m φ) (φ : 𝓢(ℝ, ℂ)) :
    mkTemperedDistributionOfWeightedBound A hadd hsmul hC hbound φ = A φ := rfl

end WeightedSeminorm

end SchwartzMap

namespace TemperedDistribution

/-- Every tempered distribution on `ℝ` is bounded in norm by a constant multiple of some
`SchwartzMap.weightedSeminorm n m`. -/
theorem exists_weightedSeminorm_bound (u : 𝓢'(ℝ, ℂ)) :
    ∃ (C : ℝ) (n m : ℕ), 0 ≤ C ∧
      ∀ φ : 𝓢(ℝ, ℂ), ‖u φ‖ ≤ C * SchwartzMap.weightedSeminorm n m φ := by
  let q : Seminorm ℝ 𝓢(ℝ, ℂ) := (normSeminorm ℝ ℂ).comp (u.toLinearMap.restrictScalars ℝ)
  have hq : Continuous q := continuous_norm.comp u.continuous
  obtain ⟨s, C₀, -, hbound⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ ℝ ℂ) q hq
  refine ⟨(C₀ : ℝ), s.sup Prod.fst, s.sup Prod.snd, C₀.coe_nonneg, fun φ ↦ ?_⟩
  have hsup : (s.sup (schwartzSeminormFamily ℝ ℝ ℂ)) φ ≤
      SchwartzMap.weightedSeminorm (s.sup Prod.fst) (s.sup Prod.snd) φ := by
    refine Seminorm.finset_sup_apply_le
      (SchwartzMap.weightedSeminorm_nonneg (s.sup Prod.fst) (s.sup Prod.snd) φ) fun p hp ↦ ?_
    rw [SchwartzMap.schwartzSeminormFamily_apply]
    exact SchwartzMap.seminorm_le_weightedSeminorm
      (Finset.le_sup (f := Prod.fst) hp) (Finset.le_sup (f := Prod.snd) hp) φ
  calc ‖u φ‖ = q φ := rfl
    _ ≤ (C₀ : ℝ) * (s.sup (schwartzSeminormFamily ℝ ℝ ℂ)) φ := hbound φ
    _ ≤ (C₀ : ℝ) * SchwartzMap.weightedSeminorm (s.sup Prod.fst) (s.sup Prod.snd) φ :=
        mul_le_mul_of_nonneg_left hsup C₀.coe_nonneg

/-! ### 2. Spatial Translation of Tempered Distributions -/

section Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial translation $\tau_a u$ of a tempered distribution $u \in \mathcal{S}'(E, \mathbb{C})$
by $a \in E$, defined by $(\tau_a u)(\varphi) = u(x \mapsto \varphi(x + a))$. -/
@[expose] def translate (a : E) (u : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compSubConstCLM ℂ (-a)) u

/-- Definitional unfolding of `TemperedDistribution.translate`. -/
theorem translate_def (a : E) (u : 𝓢'(E, ℂ)) :
    u.translate a = PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compSubConstCLM ℂ (-a)) u := rfl

/-- Evaluation of `TemperedDistribution.translate` on a Schwartz test function. -/
@[simp, grind =]
theorem translate_apply (a : E) (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    (u.translate a) φ = u (φ.compSubConstCLM ℂ (-a)) := rfl

/-- Translation by `0` leaves a tempered distribution unchanged. -/
@[simp]
theorem translate_zero (u : 𝓢'(E, ℂ)) :
    u.translate 0 = u := by
  ext φ
  simp [SchwartzMap.compSubConstCLM_zero]

/-- Repeated spatial translations add their shift vectors. -/
theorem translate_translate (a b : E) (u : 𝓢'(E, ℂ)) :
    (u.translate a).translate b = u.translate (a + b) := by
  ext φ
  rw [translate_apply, translate_apply, translate_apply,
    SchwartzMap.compSubConstCLM_comp, neg_add_rev]

/-- Spatial translation distributes over addition of tempered distributions. -/
theorem translate_add (a : E) (u v : 𝓢'(E, ℂ)) :
    (u + v).translate a = u.translate a + v.translate a := by
  ext φ; rfl

/-- Spatial translation distributes over subtraction of tempered distributions. -/
theorem translate_sub (a : E) (u v : 𝓢'(E, ℂ)) :
    (u - v).translate a = u.translate a - v.translate a := by
  ext φ; rfl

/-- Spatial translation commutes with negation. -/
theorem translate_neg (a : E) (u : 𝓢'(E, ℂ)) :
    (-u).translate a = -u.translate a := by
  ext φ; rfl

/-- Spatial translation commutes with scalar multiplication. -/
theorem translate_smul (a : E) (c : ℂ) (u : 𝓢'(E, ℂ)) :
    (c • u).translate a = c • u.translate a := by
  ext φ; rfl

/-- Spatial translation by `a` sends the Dirac measure `δ_x` to `δ_{x + a}`. -/
@[simp]
theorem translate_delta (x a : E) :
    (TemperedDistribution.delta x).translate a = TemperedDistribution.delta (x + a) := by
  ext φ
  simp [TemperedDistribution.delta_apply, SchwartzMap.compSubConstCLM_apply]

/-- Spatial translation by `a` shifts the distributional support by `+a`. -/
theorem dsupport_translate (a : E) (u : 𝓢'(E, ℂ)) :
    Distribution.dsupport (u.translate a) = (fun x ↦ x + a) '' Distribution.dsupport u := by
  have hvan : ∀ (U : Set E),
      Distribution.IsVanishingOn (u.translate a) U ↔
        Distribution.IsVanishingOn u ((fun x ↦ x - a) '' U) := by
    intro U
    constructor
    · intro hU φ hφ
      have hψ : tsupport (φ.compSubConstCLM ℂ a : E → ℂ) ⊆ U := by
        intro y hy
        have hcont : Continuous fun z : E ↦ z - a := continuous_id.sub continuous_const
        have hsub : (fun z : E ↦ z - a) '' closure (Function.support (φ.compSubConstCLM ℂ a)) ⊆
            closure ((fun z : E ↦ z - a) '' Function.support (φ.compSubConstCLM ℂ a)) :=
          image_closure_subset_closure_image hcont
        have hy' : y - a ∈ tsupport (φ : E → ℂ) := by
          refine closure_mono ?_ (hsub ⟨y, hy, rfl⟩)
          rintro _ ⟨z, hz, rfl⟩
          simpa [Function.mem_support, SchwartzMap.compSubConstCLM_apply] using hz
        rcases hφ hy' with ⟨z, hzU, hza⟩
        have hzy : z = y := sub_left_injective hza
        exact hzy ▸ hzU
      have h0 := hU (φ.compSubConstCLM ℂ a) hψ
      rw [translate_apply, SchwartzMap.compSubConstCLM_comp, add_neg_cancel,
        SchwartzMap.compSubConstCLM_zero] at h0
      exact h0
    · intro hU φ hφ
      rw [translate_apply]
      refine hU (φ.compSubConstCLM ℂ (-a)) ?_
      intro y hy
      have hcont : Continuous fun z : E ↦ z + a := continuous_id.add continuous_const
      have hsub : (fun z : E ↦ z + a) '' closure (Function.support (φ.compSubConstCLM ℂ (-a))) ⊆
          closure ((fun z : E ↦ z + a) '' Function.support (φ.compSubConstCLM ℂ (-a))) :=
        image_closure_subset_closure_image hcont
      have hy' : y + a ∈ tsupport (φ : E → ℂ) := by
        refine closure_mono ?_ (hsub ⟨y, hy, rfl⟩)
        rintro _ ⟨z, hz, rfl⟩
        simpa [Function.mem_support, SchwartzMap.compSubConstCLM_apply] using hz
      exact ⟨y + a, hφ hy', add_sub_cancel_right y a⟩
  ext y
  rw [Distribution.mem_dsupport_iff_not_isVanishingOn]
  constructor
  · intro hy
    refine ⟨y - a, ?_, sub_add_cancel y a⟩
    rw [Distribution.mem_dsupport_iff_not_isVanishingOn]
    intro V hyV hV hvanV
    have hUopen : IsOpen ((fun z : E ↦ z - a) ⁻¹' V) :=
      hV.preimage (continuous_id.sub continuous_const)
    have hUimg : (fun x : E ↦ x - a) '' ((fun z : E ↦ z - a) ⁻¹' V) = V := by
      ext w
      refine ⟨?_, fun hw ↦ ⟨w + a, by simp [hw], add_sub_cancel_right w a⟩⟩
      rintro ⟨z, hz, rfl⟩
      exact hz
    have hvanU : Distribution.IsVanishingOn (u.translate a) ((fun z : E ↦ z - a) ⁻¹' V) :=
      (hvan _).mpr (by rwa [hUimg])
    exact hy ((fun z : E ↦ z - a) ⁻¹' V) hyV hUopen hvanU
  · rintro ⟨x, hx, rfl⟩ U hxaU hU hvanU
    rw [Distribution.mem_dsupport_iff_not_isVanishingOn] at hx
    have hVopen : IsOpen ((fun z : E ↦ z - a) '' U) := by
      have heq : (fun z : E ↦ z - a) '' U = (fun z : E ↦ z + a) ⁻¹' U := by
        ext w; simp [sub_eq_iff_eq_add]
      rw [heq]
      exact hU.preimage (continuous_id.add continuous_const)
    exact hx ((fun z : E ↦ z - a) '' U) ⟨x + a, hxaU, add_sub_cancel_right x a⟩
      hVopen ((hvan U).mp hvanU)

end Translate

section FourierTranslate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasTemperateGrowth_fourierChar_neg_inner (a : E) :
    Function.HasTemperateGrowth (fun ξ : E ↦ (Real.fourierChar (-inner ℝ a ξ) : ℂ)) := by
  have hcos : Function.HasTemperateGrowth (fun t : ℝ ↦ (Real.cos (2 * Real.pi * t) : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp
      (Real.hasTemperateGrowth_cos.comp
        ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)
  have hsin :
      Function.HasTemperateGrowth
        (fun t : ℝ ↦ (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I) :=
    (Complex.hasTemperateGrowth_ofReal.comp
      (Real.hasTemperateGrowth_sin.comp
        ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)).mul
      (Function.HasTemperateGrowth.const Complex.I)
  have hchar : Function.HasTemperateGrowth (fun t : ℝ ↦ (Real.fourierChar t : ℂ)) := by
    have heq : (fun t : ℝ ↦ (Real.fourierChar t : ℂ)) =
        fun t : ℝ ↦ (Real.cos (2 * Real.pi * t) : ℂ) +
          (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I := by
      ext t
      rw [Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_mul, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [heq]
    exact hcos.add hsin
  exact hchar.comp (-innerSL ℝ a).hasTemperateGrowth

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Fourier modulation under spatial translation.** Translating a tempered distribution by `a`
multiplies its Fourier transform by $\xi \mapsto e^{-2\pi i \langle a, \xi \rangle}$. -/
theorem fourier_translate (a : E) (u : 𝓢'(E, ℂ)) :
    𝓕 (u.translate a) =
      smulLeftCLM ℂ (fun ξ : E ↦ (Real.fourierChar (-inner ℝ a ξ) : ℂ)) (𝓕 u) := by
  have hg := hasTemperateGrowth_fourierChar_neg_inner a
  ext φ
  rw [TemperedDistribution.fourier_apply, translate_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply]
  congr 1
  ext x
  rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, sub_neg_eq_add, inner_add_right,
    real_inner_comm ξ a, neg_add, AddChar.map_add_eq_mul, Circle.smul_def, Circle.smul_def,
    Circle.coe_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Spatial translation preserves the distributional support of the Fourier transform. -/
theorem dsupport_fourier_translate (a : E) (u : 𝓢'(E, ℂ)) :
    Distribution.dsupport (𝓕 (u.translate a) : 𝓢'(E, ℂ)) =
      Distribution.dsupport (𝓕 u : 𝓢'(E, ℂ)) := by
  apply subset_antisymm
  · rw [fourier_translate]
    exact Distribution.TemperedDistribution.dsupport_smulLeftCLM_subset
      (hasTemperateGrowth_fourierChar_neg_inner a)
  · have hback : u = (u.translate a).translate (-a) := by
      rw [translate_translate, add_neg_cancel, translate_zero]
    conv_lhs => rw [hback, fourier_translate]
    exact Distribution.TemperedDistribution.dsupport_smulLeftCLM_subset
      (hasTemperateGrowth_fourierChar_neg_inner (-a))

end FourierTranslate

end TemperedDistribution

/-! ### 3. $M$-Periodic Grid Measures and Distributional Poisson Summation -/

namespace SchwartzMap

section PeriodGrid

private theorem one_add_int_sq_le_four_mul_grid (M : ℕ) (k : ℤ) (j : Fin (M ^ 2)) :
    1 + |(k : ℝ)| ^ 2 ≤ 4 * (1 + |(k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)| ^ 2) := by
  have hM_pos_nat : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ by
    have := j.isLt; simp [hM0] at this
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos_nat
  have hM0 : (0 : ℝ) < (M : ℝ) := by linarith
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg j.val) hM0.le
  have hjM : (j : ℝ) / (M : ℝ) < (M : ℝ) := by
    rw [div_lt_iff₀ hM0]
    have hjlt : (j : ℝ) < ((M ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr j.isLt
    simpa [sq] using hjlt
  set x : ℝ := (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)
  rcases le_or_gt k (-2) with hk_m2 | hk_gt
  · have hk_le : (k : ℝ) ≤ -2 := by exact_mod_cast hk_m2
    have hx_le : x ≤ ((k : ℝ) + 1) * (M : ℝ) := by dsimp [x]; nlinarith
    have hk1_neg : (k : ℝ) + 1 ≤ -1 := by linarith
    have hx_le_k1 : x ≤ (k : ℝ) + 1 := by nlinarith
    have habs_x : -((k : ℝ) + 1) ≤ |x| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    have hk_half : -(k : ℝ) ≤ 2 * |x| := by linarith
    have hsq : |(k : ℝ)| ^ 2 ≤ 4 * |x| ^ 2 := by
      rw [sq_abs]; nlinarith [abs_nonneg x]
    linarith [sq_nonneg |x|]
  · rcases eq_or_ne k (-1) with rfl | hk_ne1
    · norm_num; linarith [sq_nonneg x]
    · rcases eq_or_ne k 0 with rfl | hk_ne0
      · norm_num; linarith [sq_nonneg x]
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
          have : (1 : ℤ) ≤ k := by omega
          exact_mod_cast this
        have hx_ge : (k : ℝ) ≤ x := by dsimp [x]; nlinarith
        have hsq : |(k : ℝ)| ^ 2 ≤ |x| ^ 2 := by
          rw [sq_abs, sq_abs]; nlinarith
        linarith [sq_nonneg |x|]

private theorem hasSum_inv_sub_inv_succ :
    HasSum (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by linarith))]
  have hsum_eq : (fun N : ℕ ↦
      ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))) =
      fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1) := by
    ext N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  rw [hsum_eq]
  have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub hlim

private theorem summable_inv_one_add_int_sq :
    Summable (fun k : ℤ ↦ (1 + |(k : ℝ)| ^ 2)⁻¹) := by
  have hpos : Summable (fun n : ℕ ↦ (1 + ((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      hasSum_inv_sub_inv_succ.summable
    push_cast
    rw [← one_div, div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : (1 : ℝ) * ((n : ℝ) + 2) - ((n : ℝ) + 1) * 1 = 1 := by ring
    rw [hnum]
    nlinarith [sq_nonneg (n : ℝ)]
  have hnat : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 2).mp hpos
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hnat, by simpa using hnat⟩

private theorem norm_eval_grid_le (M : ℕ) (φ : 𝓢(ℝ, ℂ)) (k : ℤ) (j : Fin (M ^ 2)) :
    ‖φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))‖ ≤
      4 * weightedSeminorm 2 0 φ * (1 + |(k : ℝ)| ^ 2)⁻¹ := by
  set x : ℝ := (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)
  have h2 : (1 + |x| ^ 2) * ‖φ x‖ ≤ weightedSeminorm 2 0 φ := by
    simpa [iteratedDeriv_zero] using le_weightedSeminorm (n := 2) (m := 0) (k := 0) le_rfl φ x
  have h3 : 1 + |(k : ℝ)| ^ 2 ≤ 4 * (1 + |x| ^ 2) := one_add_int_sq_le_four_mul_grid M k j
  have h4 : (1 + |x| ^ 2)⁻¹ ≤ 4 * (1 + |(k : ℝ)| ^ 2)⁻¹ := by
    have hdiv : (1 + |(k : ℝ)| ^ 2) / 4 ≤ 1 + |x| ^ 2 := by linarith
    calc (1 + |x| ^ 2)⁻¹ ≤ ((1 + |(k : ℝ)| ^ 2) / 4)⁻¹ := inv_anti₀ (by positivity) hdiv
      _ = 4 * (1 + |(k : ℝ)| ^ 2)⁻¹ := by rw [inv_div]; ring
  have hmul : ‖φ x‖ ≤ weightedSeminorm 2 0 φ * (1 + |x| ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  calc ‖φ x‖ ≤ weightedSeminorm 2 0 φ * (1 + |x| ^ 2)⁻¹ := hmul
    _ ≤ weightedSeminorm 2 0 φ * (4 * (1 + |(k : ℝ)| ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h4 (weightedSeminorm_nonneg 2 0 φ)
    _ = 4 * weightedSeminorm 2 0 φ * (1 + |(k : ℝ)| ^ 2)⁻¹ := by ring

private theorem summable_periodGrid_term (M : ℕ) (c : Fin (M ^ 2) → ℂ)
    (φ : 𝓢(ℝ, ℂ)) (j : Fin (M ^ 2)) :
    Summable (fun k : ℤ ↦
      c j * φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))) := by
  refine Summable.of_norm_bounded (g := fun k : ℤ ↦
      (‖c j‖ * (4 * weightedSeminorm 2 0 φ)) * (1 + |(k : ℝ)| ^ 2)⁻¹)
    (summable_inv_one_add_int_sq.mul_left _) fun k ↦ ?_
  rw [norm_mul]
  calc ‖c j‖ * ‖φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))‖
      ≤ ‖c j‖ * (4 * weightedSeminorm 2 0 φ * (1 + |(k : ℝ)| ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (norm_eval_grid_le M φ k j) (norm_nonneg _)
    _ = ‖c j‖ * (4 * weightedSeminorm 2 0 φ) * (1 + |(k : ℝ)| ^ 2)⁻¹ := by ring

/-- The $M$-periodic Dirac-comb tempered distribution on $M^{-1}\mathbb{Z}$ with periodic
weights `c : Fin (M ^ 2) → ℂ`, acting by
$\langle \mu_c, \varphi \rangle =
\sum_{k \in \mathbb{Z}} \sum_{j=0}^{M^2 - 1} c_j \varphi(kM + j/M)$. -/
@[expose] def periodGridTemperedDistribution (M : ℕ) (c : Fin (M ^ 2) → ℂ) :
    𝓢'(ℝ, ℂ) :=
  mkTemperedDistributionOfWeightedBound
    (fun φ : 𝓢(ℝ, ℂ) ↦
      ∑' k : ℤ, ∑ j : Fin (M ^ 2), c j * φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)))
    (fun φ ψ ↦ by
      have hsumφ : Summable (fun k : ℤ ↦
          ∑ j : Fin (M ^ 2), c j * φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))) :=
        summable_sum fun j _ ↦ summable_periodGrid_term M c φ j
      have hsumψ : Summable (fun k : ℤ ↦
          ∑ j : Fin (M ^ 2), c j * ψ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))) :=
        summable_sum fun j _ ↦ summable_periodGrid_term M c ψ j
      simp_rw [add_apply, mul_add, Finset.sum_add_distrib]
      exact hsumφ.tsum_add hsumψ)
    (fun a φ ↦ by
      have heq : (fun k : ℤ ↦
          ∑ j : Fin (M ^ 2), c j * ((a • φ) ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)))) =
          fun k : ℤ ↦ a * ∑ j : Fin (M ^ 2), c j * φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)) := by
        ext k
        simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq, tsum_mul_left, smul_eq_mul])
    (C := 4 * (∑ j : Fin (M ^ 2), ‖c j‖) *
      ∑' k : ℤ, (1 + |(k : ℝ)| ^ 2)⁻¹)
    (n := 2) (m := 0)
    (by positivity)
    (fun φ ↦ by
      have hsum : Summable (fun k : ℤ ↦
          ∑ j : Fin (M ^ 2), c j * φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))) :=
        summable_sum fun j _ ↦ summable_periodGrid_term M c φ j
      have hdom : Summable (fun k : ℤ ↦
          (4 * (∑ j : Fin (M ^ 2), ‖c j‖) * weightedSeminorm 2 0 φ) * (1 + |(k : ℝ)| ^ 2)⁻¹) :=
        summable_inv_one_add_int_sq.mul_left _
      refine (norm_tsum_le_tsum_norm hsum.norm).trans ((Summable.tsum_le_tsum (fun k ↦ ?_)
        hsum.norm hdom).trans_eq ?_)
      · calc ‖∑ j : Fin (M ^ 2), c j * φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))‖
            ≤ ∑ j : Fin (M ^ 2), ‖c j * φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j : Fin (M ^ 2),
                ‖c j‖ * (4 * weightedSeminorm 2 0 φ) * (1 + |(k : ℝ)| ^ 2)⁻¹ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul]
              calc ‖c j‖ * ‖φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))‖
                  ≤ ‖c j‖ * (4 * weightedSeminorm 2 0 φ * (1 + |(k : ℝ)| ^ 2)⁻¹) :=
                    mul_le_mul_of_nonneg_left (norm_eval_grid_le M φ k j) (norm_nonneg _)
                _ = ‖c j‖ * (4 * weightedSeminorm 2 0 φ) * (1 + |(k : ℝ)| ^ 2)⁻¹ := by ring
          _ = (4 * (∑ j : Fin (M ^ 2), ‖c j‖) * weightedSeminorm 2 0 φ) *
                (1 + |(k : ℝ)| ^ 2)⁻¹ := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      · rw [tsum_mul_left]; ring)

/-- Evaluation of `SchwartzMap.periodGridTemperedDistribution` on a Schwartz test function. -/
@[simp, grind =]
theorem periodGridTemperedDistribution_apply (M : ℕ) (c : Fin (M ^ 2) → ℂ)
    (φ : 𝓢(ℝ, ℂ)) :
    periodGridTemperedDistribution M c φ =
      ∑' k : ℤ, ∑ j : Fin (M ^ 2), c j * φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)) := by
  rw [periodGridTemperedDistribution, mkTemperedDistributionOfWeightedBound_apply]

/-- Discrete Fourier dual coefficients $\widehat{c}_r$ on $\mathrm{Fin}(M^2)$ associated with
an $M$-periodic grid measure. -/
@[expose] def discreteDualCoeff (M : ℕ) (c : Fin (M ^ 2) → ℂ) (r : Fin (M ^ 2)) : ℂ :=
  (1 / (M : ℂ)) * ∑ j : Fin (M ^ 2),
    c j * Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) * (r : ℝ) / (M : ℝ) ^ 2)

/-- Definitional unfolding of `SchwartzMap.discreteDualCoeff`. -/
theorem discreteDualCoeff_def (M : ℕ) (c : Fin (M ^ 2) → ℂ) :
    discreteDualCoeff M c = fun r : Fin (M ^ 2) ↦
      (1 / (M : ℂ)) * ∑ j : Fin (M ^ 2),
        c j * Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) * (r : ℝ) / (M : ℝ) ^ 2) := rfl

/-- Evaluation of `SchwartzMap.discreteDualCoeff` at index `r`. -/
@[simp, grind =]
theorem discreteDualCoeff_apply (M : ℕ) (c : Fin (M ^ 2) → ℂ) (r : Fin (M ^ 2)) :
    discreteDualCoeff M c r =
      (1 / (M : ℂ)) * ∑ j : Fin (M ^ 2),
        c j * Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) * (r : ℝ) / (M : ℝ) ^ 2) := rfl

private def intModEquivProd (N : ℕ) [NeZero N] : ℤ × Fin N ≃ ℤ where
  toFun p := p.1 * (N : ℤ) + (p.2.val : ℤ)
  invFun n :=
    (n / (N : ℤ),
      ⟨(n % (N : ℤ)).toNat, by
        have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
        have h1 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n hN.ne'
        have h2 : n % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos n hN
        omega⟩)
  left_inv p := by
    ext
    · dsimp only
      have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
      rw [Int.mul_add_ediv_right _ _ hN.ne', Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _)
        (Nat.cast_lt.mpr p.2.isLt), add_zero]
    · dsimp only
      have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _)
        (Nat.cast_lt.mpr p.2.isLt), Int.toNat_natCast]
  right_inv n := by
    dsimp only
    have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg n hN.ne')]
    linarith [Int.mul_ediv_add_emod n (N : ℤ)]

/-- **Distributional Poisson summation formula for $M$-periodic grid measures.** -/
theorem fourier_periodGridTemperedDistribution (M : ℕ) [NeZero M] (c : Fin (M ^ 2) → ℂ) :
    𝓕 (periodGridTemperedDistribution M c) =
      periodGridTemperedDistribution M (discreteDualCoeff M c) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMC_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  ext φ
  rw [TemperedDistribution.fourier_apply, periodGridTemperedDistribution_apply,
    periodGridTemperedDistribution_apply]
  rw [Summable.tsum_finsetSum fun j _ ↦ summable_periodGrid_term M c (𝓕 φ) j]
  let eM : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t ↦ (M : ℝ) * t
      invFun := fun t ↦ (M : ℝ)⁻¹ * t
      left_inv := fun t ↦ inv_mul_cancel_left₀ hM_ne t
      right_inv := fun t ↦ mul_inv_cancel_left₀ hM_ne t
      map_add' := fun x y ↦ mul_add (M : ℝ) x y
      map_smul' := fun r x ↦ by simp [smul_eq_mul, mul_left_comm] }
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eM (𝓕 φ)
  have hg_apply : ∀ t : ℝ, g t = (𝓕 φ) ((M : ℝ) * t) := fun _ ↦ rfl
  have hFg : ∀ n : ℤ, (𝓕 g) (n : ℝ) = (1 / (M : ℂ)) * φ (-(n : ℝ) / (M : ℝ)) := by
    intro n
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    have hrew : (fun t : ℝ ↦ Real.fourierChar (-inner ℝ t (n : ℝ)) • g t) =
        fun t : ℝ ↦ Real.fourierChar (-inner ℝ ((M : ℝ) * t) ((n : ℝ) / (M : ℝ))) •
          (𝓕 φ) ((M : ℝ) * t) := by
      ext t
      rw [hg_apply]
      have hinner : inner ℝ ((M : ℝ) * t) ((n : ℝ) / (M : ℝ)) = inner ℝ t (n : ℝ) := by
        simp only [RCLike.inner_apply, conj_trivial]
        field_simp [hM_ne]
      rw [hinner]
    have hcov := MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Real.fourierChar (-inner ℝ u ((n : ℝ) / (M : ℝ))) • (𝓕 φ) u) (M : ℝ)
    rw [hrew, hcov]
    have habs : |(M : ℝ)⁻¹| = (M : ℝ)⁻¹ := abs_of_pos (inv_pos.mpr hM_pos)
    rw [habs, ← Real.fourier_eq, ← SchwartzMap.fourier_coe]
    have hinv : (𝓕 (𝓕 φ)) ((n : ℝ) / (M : ℝ)) = φ (-(n : ℝ) / (M : ℝ)) := by
      have h1 : (𝓕 (𝓕 φ)) ((n : ℝ) / (M : ℝ)) =
          (𝓕⁻ (𝓕 φ)) (-((n : ℝ) / (M : ℝ))) := by
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe,
          Real.fourierInv_eq_fourier_comp_neg, Real.fourier_eq, Real.fourier_eq]
        rw [← integral_neg_eq_self]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [RCLike.inner_apply, conj_trivial]
        congr 2
        ring
      rw [h1, FourierPair.fourierInv_fourier_eq]
      congr 1
      ring
    rw [hinv, Complex.real_smul, Complex.ofReal_inv]
    push_cast
    ring
  have hinner_poisson : ∀ j : Fin (M ^ 2),
      (∑' k : ℤ, (𝓕 φ) ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))) =
        ∑' k : ℤ, ∑ r : Fin (M ^ 2),
          (1 / (M : ℂ)) * φ ((k : ℝ) * (M : ℝ) + (r : ℝ) / (M : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) * (r : ℝ) / (M : ℝ) ^ 2) := by
    intro j
    have hshift : (fun k : ℤ ↦ (𝓕 φ) ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))) =
        fun k : ℤ ↦ g ((j : ℝ) / (M : ℝ) ^ 2 + (k : ℝ)) := by
      ext k
      rw [hg_apply]
      congr 1
      field_simp [hM_ne]
      ring
    rw [hshift, SchwartzMap.tsum_eq_tsum_fourier g ((j : ℝ) / (M : ℝ) ^ 2)]
    have hterm_eq : (fun n : ℤ ↦
        (𝓕 g) (n : ℝ) * AddCircle.fourier n (((j : ℝ) / (M : ℝ) ^ 2 : ℝ) : UnitAddCircle)) =
        fun n : ℤ ↦ (1 / (M : ℂ)) * φ (-(n : ℝ) / (M : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * ((j : ℝ) / (M : ℝ) ^ 2)) := by
      ext n
      rw [hFg n, AddCircle.fourier_coe_apply]
      congr 1
      push_cast
      ring_nf
    rw [hterm_eq, ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦
      (1 / (M : ℂ)) * φ (-(n : ℝ) / (M : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * ((j : ℝ) / (M : ℝ) ^ 2)))]
    have hneg_eq : (fun n : ℤ ↦
        (1 / (M : ℂ)) * φ (-(((Equiv.neg ℤ) n : ℤ) : ℝ) / (M : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((Equiv.neg ℤ) n : ℤ) : ℝ) *
            ((j : ℝ) / (M : ℝ) ^ 2))) =
        fun n : ℤ ↦ (1 / (M : ℂ)) * φ ((n : ℝ) / (M : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) * (n : ℝ) / (M : ℝ) ^ 2) := by
      ext n
      simp only [Equiv.neg_apply, Int.cast_neg, neg_neg, Complex.ofReal_neg]
      congr 2
      ring
    rw [hneg_eq, ← (intModEquivProd (M ^ 2)).tsum_eq (fun n : ℤ ↦
      (1 / (M : ℂ)) * φ ((n : ℝ) / (M : ℝ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) * (n : ℝ) / (M : ℝ) ^ 2))]
    have harg_fn : ∀ (k : ℤ) (r : Fin (M ^ 2)),
        ((intModEquivProd (M ^ 2) (k, r) : ℤ) : ℝ) / (M : ℝ) =
          (k : ℝ) * (M : ℝ) + (r : ℝ) / (M : ℝ) := by
      intro k r
      simp only [intModEquivProd, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, Nat.cast_pow, Int.cast_pow]
      field_simp [hM_ne]
    have hprod_sum : Summable (fun p : ℤ × Fin (M ^ 2) ↦
        (1 / (M : ℂ)) * φ (((intModEquivProd (M ^ 2) p : ℤ) : ℝ) / (M : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) *
            ((intModEquivProd (M ^ 2) p : ℤ) : ℝ) / (M : ℝ) ^ 2)) := by
      rw [← summable_norm_iff, summable_prod_of_nonneg]
      · constructor
        · intro k; exact Summable.of_finite
        · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
            (fun k ↦ ?_)
            (summable_inv_one_add_int_sq.mul_left
              (∑ _r : Fin (M ^ 2), (1 / (M : ℝ)) * (4 * weightedSeminorm 2 0 φ)))
          rw [tsum_fintype, Finset.sum_mul]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hexp_norm : ‖Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) *
              ((intModEquivProd (M ^ 2) (k, r) : ℤ) : ℝ) / (M : ℝ) ^ 2)‖ = 1 := by
            have hre : (-2 * Real.pi * Complex.I * (j : ℝ) *
                ((intModEquivProd (M ^ 2) (k, r) : ℤ) : ℝ) / (M : ℝ) ^ 2).re = 0 := by
              rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
              simp
            rw [Complex.norm_exp, hre, Real.exp_zero]
          rw [norm_mul, norm_mul, hexp_norm, mul_one, harg_fn k r]
          have hnormM : ‖(1 / (M : ℂ))‖ = 1 / (M : ℝ) := by
            rw [norm_div, norm_one, Complex.norm_natCast]
          rw [hnormM]
          calc (1 / (M : ℝ)) * ‖φ ((k : ℝ) * (M : ℝ) + (r : ℝ) / (M : ℝ))‖
              ≤ (1 / (M : ℝ)) * (4 * weightedSeminorm 2 0 φ * (1 + |(k : ℝ)| ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left (norm_eval_grid_le M φ k r) (by positivity)
            _ = (1 / (M : ℝ)) * (4 * weightedSeminorm 2 0 φ) * (1 + |(k : ℝ)| ^ 2)⁻¹ := by ring
      · intro _; exact norm_nonneg _
    rw [Summable.tsum_prod (f := fun p : ℤ × Fin (M ^ 2) ↦
        (1 / (M : ℂ)) * φ (((intModEquivProd (M ^ 2) p : ℤ) : ℝ) / (M : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) *
            ((intModEquivProd (M ^ 2) p : ℤ) : ℝ) / (M : ℝ) ^ 2)) hprod_sum]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) *
        ((intModEquivProd (M ^ 2) (k, r) : ℤ) : ℝ) / (M : ℝ) ^ 2) =
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) * (r : ℝ) / (M : ℝ) ^ 2) := by
      have hsplit : -2 * Real.pi * Complex.I * (j : ℝ) *
          ((intModEquivProd (M ^ 2) (k, r) : ℤ) : ℝ) / (M : ℝ) ^ 2 =
          (-((j.val : ℤ) * k : ℤ) : ℤ) * (2 * Real.pi * Complex.I) +
            (-2 * Real.pi * Complex.I * (j : ℝ) * (r : ℝ) / (M : ℝ) ^ 2) := by
        simp only [intModEquivProd, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, Nat.cast_pow]
        push_cast
        field_simp [hMC_ne]
        ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [harg_fn k r, hexp]
  simp_rw [tsum_mul_left]
  have hsum_rewrite :
      (∑ j : Fin (M ^ 2), c j * ∑' k : ℤ, (𝓕 φ) ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))) =
        ∑ j : Fin (M ^ 2), c j * ∑' k : ℤ, ∑ r : Fin (M ^ 2),
          (1 / (M : ℂ)) * φ ((k : ℝ) * (M : ℝ) + (r : ℝ) / (M : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) * (r : ℝ) / (M : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ congrArg (c j * ·) (hinner_poisson j)
  rw [hsum_rewrite]
  have hsummable_j : ∀ j : Fin (M ^ 2), Summable (fun k : ℤ ↦
      c j * ∑ r : Fin (M ^ 2),
        (1 / (M : ℂ)) * φ ((k : ℝ) * (M : ℝ) + (r : ℝ) / (M : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) * (r : ℝ) / (M : ℝ) ^ 2)) := by
    intro j
    refine Summable.of_norm_bounded
      (g := fun k : ℤ ↦ ‖c j‖ * (∑ _r : Fin (M ^ 2), (1 / (M : ℝ)) * (4 * weightedSeminorm 2 0 φ)) *
        (1 + |(k : ℝ)| ^ 2)⁻¹)
      (summable_inv_one_add_int_sq.mul_left _) fun k ↦ ?_
    rw [norm_mul, mul_assoc ‖c j‖]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hexp_norm :
        ‖Complex.exp (-2 * Real.pi * Complex.I * (j : ℝ) * (r : ℝ) / (M : ℝ) ^ 2)‖ = 1 := by
      have hre : (-2 * Real.pi * Complex.I * (j : ℝ) * (r : ℝ) / (M : ℝ) ^ 2).re = 0 := by
        rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
        simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [norm_mul, norm_mul, hexp_norm, mul_one]
    have hnormM : ‖(1 / (M : ℂ))‖ = 1 / (M : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hnormM]
    calc (1 / (M : ℝ)) * ‖φ ((k : ℝ) * (M : ℝ) + (r : ℝ) / (M : ℝ))‖
        ≤ (1 / (M : ℝ)) * (4 * weightedSeminorm 2 0 φ * (1 + |(k : ℝ)| ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (norm_eval_grid_le M φ k r) (by positivity)
      _ = (1 / (M : ℝ)) * (4 * weightedSeminorm 2 0 φ) * (1 + |(k : ℝ)| ^ 2)⁻¹ := by ring
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun j _ ↦ hsummable_j j]
  refine tsum_congr fun k ↦ ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [discreteDualCoeff_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact distributional support of an $M$-periodic grid measure. -/
theorem dsupport_periodGridTemperedDistribution (M : ℕ) [NeZero M] (c : Fin (M ^ 2) → ℂ) :
    Distribution.dsupport (periodGridTemperedDistribution M c) =
      {x : ℝ | ∃ (k : ℤ) (j : Fin (M ^ 2)),
        c j ≠ 0 ∧ x = (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)} := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  set S : Set ℝ :=
    {x : ℝ | ∃ (k : ℤ) (j : Fin (M ^ 2)), c j ≠ 0 ∧ x = (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)}
  have hsep : ∀ {k₁ k₂ : ℤ} {j₁ j₂ : Fin (M ^ 2)},
      (k₁, j₁) ≠ (k₂, j₂) →
        1 / (M : ℝ) ≤
          |((k₁ : ℝ) * (M : ℝ) + (j₁ : ℝ) / (M : ℝ)) -
            ((k₂ : ℝ) * (M : ℝ) + (j₂ : ℝ) / (M : ℝ))| := by
    intro k₁ k₂ j₁ j₂ hne
    have hdiff : ((k₁ : ℝ) * (M : ℝ) + (j₁ : ℝ) / (M : ℝ)) -
        ((k₂ : ℝ) * (M : ℝ) + (j₂ : ℝ) / (M : ℝ)) =
        (((k₁ * ((M ^ 2 : ℕ) : ℤ) + (j₁.val : ℤ)) -
          (k₂ * ((M ^ 2 : ℕ) : ℤ) + (j₂.val : ℤ)) : ℤ) : ℝ) / (M : ℝ) := by
      push_cast
      field_simp [hM_ne]
    have hint_ne :
        (k₁ * ((M ^ 2 : ℕ) : ℤ) + (j₁.val : ℤ)) -
          (k₂ * ((M ^ 2 : ℕ) : ℤ) + (j₂.val : ℤ)) ≠ 0 := by
      intro heq
      have h1 : (j₁.val : ℤ) < ((M ^ 2 : ℕ) : ℤ) := Nat.cast_lt.mpr j₁.isLt
      have h2 : (j₂.val : ℤ) < ((M ^ 2 : ℕ) : ℤ) := Nat.cast_lt.mpr j₂.isLt
      have hk_eq : k₁ = k₂ := by
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have : k₁ + 1 ≤ k₂ := by omega
          nlinarith [show (0 : ℤ) ≤ (j₁.val : ℤ) from Nat.cast_nonneg _]
        · have : k₂ + 1 ≤ k₁ := by omega
          nlinarith [show (0 : ℤ) ≤ (j₂.val : ℤ) from Nat.cast_nonneg _]
      subst hk_eq
      have hj_eq : j₁ = j₂ := by ext; omega
      exact hne (congrArg (k₁, ·) hj_eq)
    have habs_int : (1 : ℝ) ≤
        |(((k₁ * ((M ^ 2 : ℕ) : ℤ) + (j₁.val : ℤ)) -
          (k₂ * ((M ^ 2 : ℕ) : ℤ) + (j₂.val : ℤ)) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hint_ne
    rw [hdiff, abs_div, abs_of_pos hM_pos]
    exact div_le_div_of_nonneg_right habs_int hM_pos.le
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hfin : Set.Finite (S ∩ Metric.closedBall x 1) := by
      have himg : S ∩ Metric.closedBall x 1 ⊆
          (fun p : ℤ × Fin (M ^ 2) ↦ (p.1 : ℝ) * (M : ℝ) + (p.2 : ℝ) / (M : ℝ)) ''
            (Set.Icc (⌊(x - 1) / (M : ℝ) - (M : ℝ)⌋) (⌈(x + 1) / (M : ℝ)⌉) ×ˢ
              (Set.univ : Set (Fin (M ^ 2)))) := by
        rintro y ⟨⟨k, j, _, rfl⟩, hy⟩
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
        have hj0 : (0 : ℝ) ≤ (j : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg _) hM_pos.le
        have hjM : (j : ℝ) / (M : ℝ) < (M : ℝ) := by
          rw [div_lt_iff₀ hM_pos]
          simpa [sq] using (Nat.cast_lt.mpr j.isLt : (j : ℝ) < ((M ^ 2 : ℕ) : ℝ))
        refine ⟨(k, j), ⟨⟨?_, ?_⟩, trivial⟩, rfl⟩
        · rw [Int.floor_le_iff]
          have h1 : (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) < ((k : ℝ) + 1) * (M : ℝ) := by
            linarith
          have h2 : ((k : ℝ) + 1) * (M : ℝ) ≤ ((k : ℝ) + (M : ℝ)) * (M : ℝ) := by
            have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (NeZero.pos M)
            nlinarith
          have hlt : (x - 1) / (M : ℝ) - (M : ℝ) < (k : ℝ) := by
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hM_pos]
            linarith
          linarith
        · rw [Int.le_ceil_iff]
          have hle : (k : ℝ) ≤ (x + 1) / (M : ℝ) := by
            rw [le_div_iff₀ hM_pos]
            nlinarith
          linarith
      exact ((Set.finite_Icc _ _).prod Set.finite_univ).image _ |>.subset himg
    have hcompl_open : IsOpen ((S ∩ Metric.closedBall x 1)ᶜ ∩ Metric.ball x 1) :=
      hfin.isClosed.isOpen_compl.inter Metric.isOpen_ball
    refine Filter.mem_of_superset
      (hcompl_open.mem_nhds ⟨fun hmem ↦ hx hmem.1, Metric.mem_ball_self zero_lt_one⟩) ?_
    rintro y ⟨hy1, hy2⟩ hyS
    exact hy1 ⟨hyS, Metric.ball_subset_closedBall hy2⟩
  apply subset_antisymm
  · intro x hx
    rw [Distribution.mem_dsupport_iff] at hx
    refine hx S (fun φ hφ ↦ ?_) hS_closed
    rw [periodGridTemperedDistribution_apply]
    have hzero : ∀ (k : ℤ) (j : Fin (M ^ 2)),
        c j * φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)) = 0 := by
      intro k j
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hmem : (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) ∈ S := ⟨k, j, hcj, rfl⟩
        have hnot : (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) ∉ tsupport (φ : ℝ → ℂ) :=
          fun ht ↦ hφ ht hmem
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    simp [hzero]
  · rintro _ ⟨k₀, j₀, hcj₀, rfl⟩
    rw [Distribution.mem_dsupport_iff_forall_exists_ne]
    intro U hxU hU
    set x₀ : ℝ := (k₀ : ℝ) * (M : ℝ) + (j₀ : ℝ) / (M : ℝ)
    have hVopen : IsOpen (U ∩ Metric.ball x₀ (1 / (M : ℝ))) := hU.inter Metric.isOpen_ball
    have hxV : x₀ ∈ U ∩ Metric.ball x₀ (1 / (M : ℝ)) :=
      ⟨hxU, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨u, hu_supp, hu_comp, hu_smooth, -, hu_x₀⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (hVopen.mem_nhds hxV)
    have hu_supp' : tsupport (Complex.ofRealCLM ∘ u) ⊆ U ∩ Metric.ball x₀ (1 / (M : ℝ)) :=
      (tsupport_comp_subset rfl _).trans hu_supp
    have hu_comp' : HasCompactSupport (Complex.ofRealCLM ∘ u) := hu_comp.comp_left rfl
    let φ : 𝓢(ℝ, ℂ) := hu_comp'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu_smooth)
    refine ⟨φ, hu_supp'.trans Set.inter_subset_left, ?_⟩
    rw [periodGridTemperedDistribution_apply]
    have hterm_zero : ∀ (k : ℤ) (j : Fin (M ^ 2)), (k, j) ≠ (k₀, j₀) →
        c j * φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)) = 0 := by
      intro k j hne
      have hdist : 1 / (M : ℝ) ≤ dist ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ)) x₀ := by
        rw [Real.dist_eq]
        exact hsep hne
      have hnot_ball : (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) ∉ Metric.ball x₀ (1 / (M : ℝ)) := by
        rw [Metric.mem_ball, not_lt]
        exact hdist
      have hnot_supp : (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) ∉ tsupport (φ : ℝ → ℂ) :=
        fun ht ↦ hnot_ball (hu_supp' ht).2
      rw [image_eq_zero_of_notMem_tsupport hnot_supp, mul_zero]
    have hsum_k : ∀ k : ℤ,
        (∑ j : Fin (M ^ 2), c j * φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))) =
          if k = k₀ then c j₀ * φ x₀ else 0 := by
      intro k
      split_ifs with hk
      · subst hk
        rw [Finset.sum_eq_single j₀]
        · intro j _ hne
          exact hterm_zero k j (by simp [hne])
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        exact hterm_zero k j (by simp [hk])
    simp_rw [hsum_k]
    rw [tsum_ite_eq]
    have hφx₀ : φ x₀ = 1 := by
      change (u x₀ : ℂ) = 1
      rw [hu_x₀, Complex.ofReal_one]
    rw [hφx₀, mul_one]
    exact hcj₀

/-- If `c` vanishes on the boundary bands $j \le \alpha M^2$ and $(1 - \alpha)M^2 \le j$, then the
distributional support of `periodGridTemperedDistribution M c` lies in
$M^{-1}\mathbb{Z} \setminus [-\alpha M, \alpha M]$. -/
theorem dsupport_periodGrid_subset_compl_Icc {α : ℝ} (M : ℕ) [NeZero M] (c : Fin (M ^ 2) → ℂ)
    (hc_van : ∀ j : Fin (M ^ 2),
      (j : ℝ) ≤ α * (M : ℝ) ^ 2 ∨ (1 - α) * (M : ℝ) ^ 2 ≤ (j : ℝ) → c j = 0) :
    Distribution.dsupport (periodGridTemperedDistribution M c) ⊆
      {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / (M : ℝ)} \ Set.Icc (-α * (M : ℝ)) (α * (M : ℝ)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [dsupport_periodGridTemperedDistribution]
  rintro _ ⟨k, j, hcj, rfl⟩
  have hj_bounds : α * (M : ℝ) ^ 2 < (j : ℝ) ∧ (j : ℝ) < (1 - α) * (M : ℝ) ^ 2 := by
    by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    exact hcj (hc_van j hnot)
  refine ⟨⟨k * ((M ^ 2 : ℕ) : ℤ) + (j.val : ℤ), ?_⟩, ?_⟩
  · push_cast
    field_simp [hM_ne]
  · rw [Set.mem_Icc, not_and_or, not_le, not_le]
    rcases le_or_gt 0 k with hk0 | hk_neg
    · right
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      have hj_gt : α * (M : ℝ) < (j : ℝ) / (M : ℝ) := by
        rw [lt_div_iff₀ hM_pos]
        linarith [show α * (M : ℝ) * (M : ℝ) = α * (M : ℝ) ^ 2 by ring]
      nlinarith
    · left
      have hk_le : (k : ℝ) ≤ -1 := by
        have : k ≤ -1 := by omega
        exact_mod_cast this
      have hj_lt : (j : ℝ) / (M : ℝ) < (1 - α) * (M : ℝ) := by
        rw [div_lt_iff₀ hM_pos]
        linarith [show (1 - α) * (M : ℝ) * (M : ℝ) = (1 - α) * (M : ℝ) ^ 2 by ring]
      nlinarith

end PeriodGrid

/-! ### 4. Meyer–Kolountzakis Spectral-Gap Existence Theorem -/

section SpectralGap

/-- **Meyer–Kolountzakis spectral-gap existence theorem.** For any $0 < \alpha < 1/6$ and any
integer $M > 2$, there exists a normalized nonzero weight vector
$c \in \mathbb{C}^{\mathrm{Fin}(M^2)}$ vanishing on the boundary bands $j \le \alpha M^2$ and
$(1 - \alpha) M^2 \le j$ together with its discrete Fourier dual $\widehat{c}$, so that both
$\mu_c$ and $\widehat{\mu}_c$ are supported in
$M^{-1}\mathbb{Z} \setminus [-\alpha M, \alpha M]$. -/
theorem exists_meyerKolountzakis_periodGrid {α : ℝ} (hα0 : 0 < α) (hα6 : α < 1 / 6)
    {M : ℕ} (hM : 2 < M) :
    ∃ (c : Fin (M ^ 2) → ℂ) (j₀ : Fin (M ^ 2)),
      c j₀ = 1 ∧
      (∀ j : Fin (M ^ 2), ‖c j‖ ≤ 1) ∧
      (∀ j : Fin (M ^ 2),
        (j : ℝ) ≤ α * (M : ℝ) ^ 2 ∨ (1 - α) * (M : ℝ) ^ 2 ≤ (j : ℝ) → c j = 0) ∧
      (∀ r : Fin (M ^ 2),
        (r : ℝ) ≤ α * (M : ℝ) ^ 2 ∨ (1 - α) * (M : ℝ) ^ 2 ≤ (r : ℝ) →
          discreteDualCoeff M c r = 0) ∧
      Distribution.dsupport (periodGridTemperedDistribution M c) ⊆
        {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / (M : ℝ)} \ Set.Icc (-α * (M : ℝ)) (α * (M : ℝ)) ∧
      Distribution.dsupport (𝓕 (periodGridTemperedDistribution M c) : 𝓢'(ℝ, ℂ)) ⊆
        {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / (M : ℝ)} \ Set.Icc (-α * (M : ℝ)) (α * (M : ℝ)) := by
  have hM_nezero : NeZero M := ⟨by omega⟩
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 3 ≤ M by omega)
  let B : Finset (Fin (M ^ 2)) :=
    Finset.univ.filter fun j : Fin (M ^ 2) ↦
      (j : ℝ) ≤ α * (M : ℝ) ^ 2 ∨ (1 - α) * (M : ℝ) ^ 2 ≤ (j : ℝ)
  have hB_card : 2 * B.card < M ^ 2 := by
    let K : ℕ := ⌊α * (M : ℝ) ^ 2⌋₊
    let B₁ : Finset (Fin (M ^ 2)) :=
      Finset.univ.filter fun j : Fin (M ^ 2) ↦ (j : ℝ) ≤ α * (M : ℝ) ^ 2
    let B₂ : Finset (Fin (M ^ 2)) :=
      Finset.univ.filter fun j : Fin (M ^ 2) ↦ (1 - α) * (M : ℝ) ^ 2 ≤ (j : ℝ)
    have hB_sub : B ⊆ B₁ ∪ B₂ := by
      intro j hj
      simp only [B, B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
      exact hj
    have hB₁_card : B₁.card ≤ K + 1 := by
      calc B₁.card ≤ (Finset.Icc 0 K).card := by
            refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ ?_)
              (fun _ _ _ _ h ↦ Fin.ext h)
            simp only [B₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Icc] at hj ⊢
            exact ⟨Nat.zero_le _, Nat.le_floor hj⟩
        _ = K + 1 := by simp
    have hB₂_card : B₂.card ≤ K := by
      calc B₂.card ≤ (Finset.Icc 1 K).card := by
            refine Finset.card_le_card_of_injOn (fun j : Fin (M ^ 2) ↦ M ^ 2 - j.val)
              (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
            · simp only [B₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_Icc] at hj ⊢
              refine ⟨by have := j.isLt; omega, Nat.le_floor ?_⟩
              rw [Nat.cast_sub j.isLt.le, Nat.cast_pow]
              linarith
            · ext
              have h1 := j₁.isLt
              have h2 := j₂.isLt
              dsimp only at h
              omega
        _ = K := by simp
    have hB_le : B.card ≤ 2 * K + 1 :=
      (Finset.card_le_card hB_sub).trans ((Finset.card_union_le B₁ B₂).trans (by omega))
    have hK_real : (K : ℝ) ≤ α * (M : ℝ) ^ 2 := Nat.floor_le (by positivity)
    have hB_real : (2 * B.card : ℝ) < ((M ^ 2 : ℕ) : ℝ) := by
      have hcast : (B.card : ℝ) ≤ 2 * (K : ℝ) + 1 := by exact_mod_cast hB_le
      rw [Nat.cast_pow]
      nlinarith
    exact_mod_cast hB_real
  let resB : (Fin (M ^ 2) → ℂ) →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun c j ↦ c j.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hresB_surj : Function.Surjective resB := by
    intro y
    classical
    refine ⟨fun j : Fin (M ^ 2) ↦ if hj : j ∈ B then y ⟨j, hj⟩ else 0, ?_⟩
    ext ⟨j, hj⟩
    simp [resB, hj]
  have hrange_resB : Module.finrank ℂ (LinearMap.range resB) = B.card := by
    rw [LinearMap.range_eq_top.mpr hresB_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe]
  have hker_resB : B.card + Module.finrank ℂ (LinearMap.ker resB) = M ^ 2 := by
    have hdim := LinearMap.finrank_range_add_finrank_ker resB
    rw [hrange_resB, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    exact hdim
  let dualResB : LinearMap.ker resB →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun c r ↦ discreteDualCoeff M c.val r.val
      map_add' := fun c₁ c₂ ↦ by
        ext r
        simp [discreteDualCoeff_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun a c ↦ by
        ext r
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, discreteDualCoeff_apply,
          RingHom.id_apply]
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hker_dual_pos : 0 < Module.finrank ℂ (LinearMap.ker dualResB) := by
    have hdim := LinearMap.finrank_range_add_finrank_ker dualResB
    have hrange_le : Module.finrank ℂ (LinearMap.range dualResB) ≤ B.card := by
      calc Module.finrank ℂ (LinearMap.range dualResB)
          ≤ Module.finrank ℂ (B → ℂ) := Submodule.finrank_le _
        _ = B.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  obtain ⟨c₀, hc₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_dual_pos
  have hc₀_fun_ne : c₀.val.val ≠ 0 := by
    intro hzero
    apply hc₀_ne
    ext j
    exact congrFun hzero j
  have huniv_ne : (Finset.univ : Finset (Fin (M ^ 2))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by positivity⟩⟩
  obtain ⟨j₀, -, hj₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin (M ^ 2) ↦ ‖c₀.val.val j‖) huniv_ne
  have hcj₀_ne : c₀.val.val j₀ ≠ 0 := by
    intro hzero
    apply hc₀_fun_ne
    ext j
    have hle : ‖c₀.val.val j‖ ≤ 0 := by
      simpa [hzero] using hj₀_max j (Finset.mem_univ j)
    exact norm_le_zero_iff.mp hle
  let c : Fin (M ^ 2) → ℂ := fun j ↦ (c₀.val.val j₀)⁻¹ * c₀.val.val j
  have hc_j₀ : c j₀ = 1 := inv_mul_cancel₀ hcj₀_ne
  have hc_norm : ∀ j : Fin (M ^ 2), ‖c j‖ ≤ 1 := by
    intro j
    dsimp [c]
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hcj₀_ne), mul_one]
    exact hj₀_max j (Finset.mem_univ j)
  have hc_van : ∀ j : Fin (M ^ 2),
      (j : ℝ) ≤ α * (M : ℝ) ^ 2 ∨ (1 - α) * (M : ℝ) ^ 2 ≤ (j : ℝ) → c j = 0 := by
    intro j hj
    have hjB : j ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    have hker : c₀.val.val j = 0 := congrFun c₀.val.property ⟨j, hjB⟩
    simp [c, hker]
  have hdual_van : ∀ r : Fin (M ^ 2),
      (r : ℝ) ≤ α * (M : ℝ) ^ 2 ∨ (1 - α) * (M : ℝ) ^ 2 ≤ (r : ℝ) →
        discreteDualCoeff M c r = 0 := by
    intro r hr
    have hrB : r ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hr
    have hker : discreteDualCoeff M c₀.val.val r = 0 := congrFun c₀.property ⟨r, hrB⟩
    have hlin : discreteDualCoeff M c r = (c₀.val.val j₀)⁻¹ * discreteDualCoeff M c₀.val.val r := by
      simp only [discreteDualCoeff_apply, c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, hker, mul_zero]
  refine ⟨c, j₀, hc_j₀, hc_norm, hc_van, hdual_van,
    @dsupport_periodGrid_subset_compl_Icc α M hM_nezero c hc_van, ?_⟩
  rw [@fourier_periodGridTemperedDistribution M hM_nezero c]
  exact @dsupport_periodGrid_subset_compl_Icc α M hM_nezero (discreteDualCoeff M c) hdual_van

end SpectralGap

/-! ### 5. Quantitative Shift-Difference Seminorm Estimate -/

section ShiftDifference

private def shiftTailBound (k : ℤ) : ℝ :=
  if k = 0 ∨ k = -1 ∨ k = -2 then 1 else 1 / ((k : ℝ) ^ 2)

private theorem shiftTailBound_nonneg (k : ℤ) : 0 ≤ shiftTailBound k := by
  dsimp [shiftTailBound]
  split_ifs <;> positivity

private theorem summable_shiftTailBound : Summable shiftTailBound := by
  refine Summable.of_nonneg_of_le shiftTailBound_nonneg (fun k ↦ ?_)
    (summable_inv_one_add_int_sq.mul_left 5)
  dsimp [shiftTailBound]
  split_ifs with hk
  · have hpos : (0 : ℝ) < 1 + |(k : ℝ)| ^ 2 := by positivity
    have hle : 1 + |(k : ℝ)| ^ 2 ≤ 5 := by
      rcases hk with rfl | rfl | rfl <;> norm_num
    rw [← div_eq_mul_inv, one_le_div hpos]
    exact hle
  · push Not at hk
    have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk.1
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk.1
    have hpos : (0 : ℝ) < 1 + |(k : ℝ)| ^ 2 := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_ne_zero hk_ne) hpos, ← sq_abs (k : ℝ)]
    nlinarith

private theorem tsum_shiftTailBound_le_six : (∑' k : ℤ, shiftTailBound k) ≤ 6 := by
  have htele := hasSum_inv_sub_inv_succ
  have hsumm_nat : Summable (fun n : ℕ ↦ shiftTailBound (n : ℤ)) :=
    summable_shiftTailBound.comp_injective Nat.cast_injective
  have hpos_sum : (∑' n : ℕ, shiftTailBound ((n + 1 : ℕ) : ℤ)) ≤ 2 := by
    have hsumm_lhs : Summable (fun n : ℕ ↦ shiftTailBound ((n + 1 : ℕ) : ℤ)) :=
      (summable_nat_add_iff 1).mpr hsumm_nat
    have hsumm_tail : Summable (fun m : ℕ ↦ shiftTailBound ((m + 2 : ℕ) : ℤ)) :=
      (summable_nat_add_iff 1).mpr hsumm_lhs
    have hbound : ∀ m : ℕ, shiftTailBound ((m + 2 : ℕ) : ℤ) ≤
        1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
      intro m
      have hne0 : ((m + 2 : ℕ) : ℤ) ≠ 0 := by omega
      have hne1 : ((m + 2 : ℕ) : ℤ) ≠ -1 := by omega
      have hne2 : ((m + 2 : ℕ) : ℤ) ≠ -2 := by omega
      simp only [shiftTailBound, hne0, hne1, hne2, or_self, ↓reduceIte]
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : (1 : ℝ) * ((m : ℝ) + 2) - ((m : ℝ) + 1) * 1 = 1 := by ring
      rw [hnum]
      nlinarith [sq_nonneg (m : ℝ)]
    have htail_le : (∑' m : ℕ, shiftTailBound ((m + 2 : ℕ) : ℤ)) ≤ 1 :=
      (hsumm_tail.tsum_le_tsum hbound htele.summable).trans_eq htele.tsum_eq
    have h1 : shiftTailBound (1 : ℤ) = 1 := by simp [shiftTailBound]
    rw [Summable.tsum_eq_zero_add hsumm_lhs]
    push_cast at h1 htail_le ⊢
    simp only [add_assoc, Int.reduceAdd] at htail_le ⊢
    linarith
  have hsumm_neg : Summable (fun n : ℕ ↦ shiftTailBound (-((n : ℤ) + 1))) :=
    summable_shiftTailBound.comp_injective (fun _ _ h ↦ by omega)
  have hneg_sum : (∑' n : ℕ, shiftTailBound (-((n : ℤ) + 1))) ≤ 3 := by
    have hsumm_tail1 : Summable (fun m : ℕ ↦ shiftTailBound (-((m : ℤ) + 2))) :=
      summable_shiftTailBound.comp_injective (fun _ _ h ↦ by omega)
    have hsumm_tail2 : Summable (fun m : ℕ ↦ shiftTailBound (-((m : ℤ) + 3))) :=
      summable_shiftTailBound.comp_injective (fun _ _ h ↦ by omega)
    have hbound : ∀ m : ℕ, shiftTailBound (-((m : ℤ) + 3)) ≤
        1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
      intro m
      have hne0 : -((m : ℤ) + 3) ≠ 0 := by omega
      have hne1 : -((m : ℤ) + 3) ≠ -1 := by omega
      have hne2 : -((m : ℤ) + 3) ≠ -2 := by omega
      simp only [shiftTailBound, hne0, hne1, hne2, or_self, ↓reduceIte]
      push_cast
      have hne_r : (-((m : ℝ) + 3)) ≠ 0 := by linarith
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (sq_pos_of_ne_zero hne_r) (by positivity)]
      have hnum : (1 : ℝ) * ((m : ℝ) + 2) - ((m : ℝ) + 1) * 1 = 1 := by ring
      rw [hnum]
      nlinarith [sq_nonneg (m : ℝ)]
    have htail_le : (∑' m : ℕ, shiftTailBound (-((m : ℤ) + 3))) ≤ 1 :=
      (hsumm_tail2.tsum_le_tsum hbound htele.summable).trans_eq htele.tsum_eq
    have hm1 : shiftTailBound (-1 : ℤ) = 1 := by simp [shiftTailBound]
    have hm2 : shiftTailBound (-2 : ℤ) = 1 := by simp [shiftTailBound]
    rw [Summable.tsum_eq_zero_add hsumm_neg]
    push_cast
    simp only [add_assoc, Int.reduceAdd]
    rw [Summable.tsum_eq_zero_add hsumm_tail1]
    push_cast
    simp only [add_assoc, Int.reduceAdd]
    linarith
  rw [tsum_of_nat_of_neg_add_one hsumm_nat hsumm_neg, Summable.tsum_eq_zero_add hsumm_nat]
  have h0 : shiftTailBound (0 : ℕ) = 1 := by simp [shiftTailBound]
  push_cast at h0 hpos_sum hneg_sum ⊢
  linarith

/-- **Quantitative shift-difference seminorm estimate.** For $M > 2$, $|h| < M / 3$, and
$0 < \tau < 1$, the difference of translates $(\tau_{h+\tau} \mu_c - \tau_h \mu_c)(\varphi)$ is
bounded by $6 M^2 \|\varphi\|_{2,1} \|c\|_\infty \tau$. -/
theorem norm_periodGrid_shift_sub_le {M : ℕ} (hM : 2 < M) (c : Fin (M ^ 2) → ℂ)
    {h τ : ℝ} (hh : |h| < (M : ℝ) / 3) (hτ0 : 0 < τ) (hτ1 : τ < 1) (φ : 𝓢(ℝ, ℂ)) :
    ‖((periodGridTemperedDistribution M c).translate (h + τ) -
      (periodGridTemperedDistribution M c).translate h) φ‖ ≤
      6 * (M : ℝ) ^ 2 * weightedSeminorm 2 1 φ *
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by positivity⟩⟩)
          fun j ↦ ‖c j‖) * τ := by
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 3 ≤ M by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  set W : ℝ := weightedSeminorm 2 1 φ
  set Cinf : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by positivity⟩⟩)
    fun j ↦ ‖c j‖
  have hW_nonneg : 0 ≤ W := weightedSeminorm_nonneg 2 1 φ
  have hCinf_nonneg : 0 ≤ Cinf :=
    (norm_nonneg (c ⟨0, by positivity⟩)).trans
      (Finset.le_sup' (fun j ↦ ‖c j‖) (Finset.mem_univ ⟨0, by positivity⟩))
  have hh_bounds : -(M : ℝ) / 3 < h ∧ h < (M : ℝ) / 3 := by
    have := abs_lt.mp hh
    exact ⟨by linarith, this.2⟩
  have hstep : ∀ (k : ℤ) (j : Fin (M ^ 2)),
      ‖φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + (h + τ)) -
        φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + h)‖ ≤ W * shiftTailBound k * τ := by
    intro k j
    set x₀ : ℝ := (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + h
    have hx_eq : (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + (h + τ) = x₀ + τ := by
      dsimp [x₀]; ring
    rw [hx_eq]
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg _) hM_pos.le
    have hjM : (j : ℝ) / (M : ℝ) < (M : ℝ) := by
      rw [div_lt_iff₀ hM_pos]
      simpa [sq] using (Nat.cast_lt.mpr j.isLt : (j : ℝ) < ((M ^ 2 : ℕ) : ℝ))
    have hderiv_bound : ∀ t ∈ Set.Icc x₀ (x₀ + τ), ‖deriv φ t‖ ≤ W * shiftTailBound k := by
      intro t ht
      rw [Set.mem_Icc] at ht
      have hW_t : (1 + |t| ^ 2) * ‖deriv φ t‖ ≤ W := by
        simpa [iteratedDeriv_one] using le_weightedSeminorm (n := 2) (m := 1) (k := 1) le_rfl φ t
      have hinv_t : ‖deriv φ t‖ ≤ W * (1 + |t| ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        linarith
      have htail : (1 + |t| ^ 2)⁻¹ ≤ shiftTailBound k := by
        dsimp [shiftTailBound]
        split_ifs with hk
        · rw [inv_le_one_iff₀]
          right
          linarith [sq_nonneg |t|]
        · push Not at hk
          have ht_ge : |(k : ℝ)| ≤ |t| := by
            rcases le_or_gt k (-3) with hk_m3 | hk_gt
            · have hk_le : (k : ℝ) ≤ -3 := by exact_mod_cast hk_m3
              have ht_le : t ≤ (k : ℝ) := by dsimp [x₀] at ht; nlinarith
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
              linarith
            · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
                have : (1 : ℤ) ≤ k := by omega
                exact_mod_cast this
              have ht_ge' : (k : ℝ) ≤ t := by dsimp [x₀] at ht; nlinarith
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
              exact ht_ge'
          have hsq : (k : ℝ) ^ 2 ≤ 1 + |t| ^ 2 := by
            rw [← sq_abs (k : ℝ)]
            nlinarith [abs_nonneg (k : ℝ), abs_nonneg t]
          rw [one_div, inv_le_inv₀ (by positivity) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk.1))]
          exact hsq
      exact hinv_t.trans (mul_le_mul_of_nonneg_left htail hW_nonneg)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun _ _ ↦ φ.differentiableAt) hderiv_bound (convex_Icc x₀ (x₀ + τ))
      (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
    have hnorm_τ : ‖(x₀ + τ) - x₀‖ = τ := by
      rw [add_sub_cancel_left, Real.norm_of_nonneg hτ0.le]
    rwa [hnorm_τ] at hmvt
  have hdiff_eval :
      ((periodGridTemperedDistribution M c).translate (h + τ) -
        (periodGridTemperedDistribution M c).translate h) φ =
        ∑' k : ℤ, ∑ j : Fin (M ^ 2),
          c j * (φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + (h + τ)) -
            φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + h)) := by
    rw [sub_apply, TemperedDistribution.translate_apply,
      TemperedDistribution.translate_apply, periodGridTemperedDistribution_apply,
      periodGridTemperedDistribution_apply]
    have hsum1 : Summable (fun k : ℤ ↦
        ∑ j : Fin (M ^ 2), c j *
          (φ.compSubConstCLM ℂ (-(h + τ))) ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))) :=
      summable_sum fun j _ ↦ summable_periodGrid_term M c (φ.compSubConstCLM ℂ (-(h + τ))) j
    have hsum2 : Summable (fun k : ℤ ↦
        ∑ j : Fin (M ^ 2), c j *
          (φ.compSubConstCLM ℂ (-h)) ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))) :=
      summable_sum fun j _ ↦ summable_periodGrid_term M c (φ.compSubConstCLM ℂ (-h)) j
    rw [← hsum1.tsum_sub hsum2]
    refine tsum_congr fun k ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
    ring
  rw [hdiff_eval]
  have hk_bound : ∀ k : ℤ,
      ‖∑ j : Fin (M ^ 2),
        c j * (φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + (h + τ)) -
          φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + h))‖ ≤
        ((M : ℝ) ^ 2 * Cinf * W * τ) * shiftTailBound k := by
    intro k
    calc ‖∑ j : Fin (M ^ 2),
            c j * (φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + (h + τ)) -
              φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + h))‖
        ≤ ∑ j : Fin (M ^ 2),
            ‖c j * (φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + (h + τ)) -
              φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + h))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (M ^ 2), Cinf * (W * shiftTailBound k * τ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (Finset.le_sup' (fun i ↦ ‖c i‖) (Finset.mem_univ j))
            (hstep k j) (norm_nonneg _) hCinf_nonneg
      _ = ((M : ℝ) ^ 2 * Cinf * W * τ) * shiftTailBound k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow]
          ring
  have hsum_diff : Summable (fun k : ℤ ↦
      ∑ j : Fin (M ^ 2),
        c j * (φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + (h + τ)) -
          φ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + h))) :=
    Summable.of_norm_bounded (summable_shiftTailBound.mul_left _) hk_bound
  refine (norm_tsum_le_tsum_norm hsum_diff.norm).trans
    ((hsum_diff.norm.tsum_le_tsum hk_bound (summable_shiftTailBound.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  calc ((M : ℝ) ^ 2 * Cinf * W * τ) * (∑' k : ℤ, shiftTailBound k)
      ≤ ((M : ℝ) ^ 2 * Cinf * W * τ) * 6 :=
        mul_le_mul_of_nonneg_left tsum_shiftTailBound_le_six (by positivity)
    _ = 6 * (M : ℝ) ^ 2 * W * Cinf * τ := by ring

end ShiftDifference

end SchwartzMap
