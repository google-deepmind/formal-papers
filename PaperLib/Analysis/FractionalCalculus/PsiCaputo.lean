module

public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Generalized $\psi$-Riemann–Liouville and $\psi$-Caputo Fractional Calculus

Develops left-sided $\psi$-Riemann–Liouville fractional calculus properties and left-sided
$\psi$-Caputo fractional derivatives on Banach spaces over $\mathbb{R}$ with respect to an
increasing $C^1$ scale function $\psi : \mathbb{R} \to \mathbb{R}$ (Kilbas–Srivastava–Trujillo
2006, §2.5; Almeida 2017), building directly on
`PaperLib.MeasureTheory.IsPsiScale`, `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral`, and
`PaperLib.MeasureTheory.PsiRiemannLiouvilleIntegrable` from
`PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace`:
increasing $C^1$ scales, their exact bridge to `PaperLib.MeasureTheory.IsPsiScale`, concrete
witnesses, Jacobian change-of-variables conjugation to classical Riemann–Liouville integrals,
continuity, $L^\infty$ bounds, Euler Beta $\psi$-power rules, the fractional semigroup law,
Caputo–Volterra right- and left-inversion with basepoint sharpness, the $\psi$-Taylor formula with
fractional integral remainder, and Almeida's polynomial-in-$\psi$ kernel characterization.

## Main declarations

- `MeasureTheory.IsIncreasingC1On`, `MeasureTheory.IsIncreasingC1On.of_isPsiScale`,
  `MeasureTheory.IsIncreasingC1On.exists_isPsiScale_eqOn`,
  `MeasureTheory.isIncreasingC1On_iff_exists_isPsiScale`,
  `MeasureTheory.isIncreasingC1On_id`, `MeasureTheory.isIncreasingC1On_log`,
  `MeasureTheory.not_isIncreasingC1On_const`.
- `MeasureTheory.psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral`,
  `MeasureTheory.psiRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable`.
- `MeasureTheory.continuousOn_psiRiemannLiouvilleIntegral`,
  `MeasureTheory.norm_psiRiemannLiouvilleIntegral_le_of_norm_le`,
  `MeasureTheory.psiRiemannLiouvilleIntegral_sub_rpow_of_add_ne_zero`,
  `MeasureTheory.psiRiemannLiouvilleIntegral_sub_rpow_of_nonneg`,
  `MeasureTheory.psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral`.
- `MeasureTheory.psiDeriv`, `MeasureTheory.iteratedPsiDeriv`, `MeasureTheory.psiDerivWithin`,
  `MeasureTheory.iteratedPsiDerivWithin`, `MeasureTheory.psiCaputoDerivOrder`,
  `MeasureTheory.psiCaputoDeriv`.
- `MeasureTheory.psiRiemannLiouvilleIntegral_psiCaputoDeriv`,
  `MeasureTheory.eq_sub_psiRiemannLiouvilleIntegral_of_psiCaputoDeriv_eq_neg`,
  `MeasureTheory.psiCaputoDeriv_psiRiemannLiouvilleIntegral`,
  `MeasureTheory.psiCaputoDeriv_psiRiemannLiouvilleIntegral_of_ne_ceil`,
  `MeasureTheory.psiCaputoDeriv_psiRiemannLiouvilleIntegral_zero_half_ne`.
- `MeasureTheory.eq_sum_psi_taylor_add_psiRiemannLiouvilleIntegral`,
  `MeasureTheory.psiCaputoDeriv_eq_iff_exists_psi_poly`.

## References

* Nguyen Minh Dien, *Nonlinear sequential fractional boundary value problems involving
  generalized $\psi$-Caputo fractional derivatives*, arXiv:2110.03911 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Increasing $C^1$ Scale Functions on Compact Intervals -/

section ScaleFunction

/-- Predicate asserting that $\psi : \mathbb{R} \to \mathbb{R}$ belongs to $C^1_+([a, b])$, i.e.,
$\psi$ is $C^1$ on $[a, b]$ with strictly positive within-interval derivative on $[a, b]$. -/
@[expose]
def IsIncreasingC1On (a b : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ψ (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < derivWithin ψ (Icc a b) t

lemma isIncreasingC1On_def (a b : ℝ) (ψ : ℝ → ℝ) :
    IsIncreasingC1On a b ψ =
      (ContDiffOn ℝ 1 ψ (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < derivWithin ψ (Icc a b) t) := rfl

@[simp, grind =] theorem isIncreasingC1On_iff {a b : ℝ} {ψ : ℝ → ℝ} :
    IsIncreasingC1On a b ψ ↔
      ContDiffOn ℝ 1 ψ (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < derivWithin ψ (Icc a b) t := Iff.rfl

/-- An `IsIncreasingC1On` scale function is $C^1$ on `[a, b]`. -/
theorem IsIncreasingC1On.contDiffOn {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ) :
    ContDiffOn ℝ 1 ψ (Icc a b) := hψ.1

/-- An `IsIncreasingC1On` scale function is continuous on `[a, b]`. -/
theorem IsIncreasingC1On.continuousOn {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ) :
    ContinuousOn ψ (Icc a b) := hψ.contDiffOn.continuousOn

/-- An `IsIncreasingC1On` scale function has strictly positive within-interval derivative. -/
theorem IsIncreasingC1On.derivWithin_pos {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ)
    {t : ℝ} (ht : t ∈ Icc a b) : 0 < derivWithin ψ (Icc a b) t := hψ.2 t ht

private lemma IsIncreasingC1On.hasDerivWithinAt {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ)
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt ψ (derivWithin ψ (Icc a b) t) (Icc a b) t :=
  ((hψ.contDiffOn.differentiableOn one_ne_zero) t ht).hasDerivWithinAt

/-- On $(a, b)$, `deriv ψ` coincides with `derivWithin ψ (Icc a b)`. -/
theorem IsIncreasingC1On.deriv_eq_derivWithin {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ)
    {t : ℝ} (ht : t ∈ Ioo a b) : deriv ψ t = derivWithin ψ (Icc a b) t :=
  ((hψ.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv

private lemma IsIncreasingC1On.hasDerivAt {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt ψ (deriv ψ t) t :=
  hψ.deriv_eq_derivWithin ht ▸
    (hψ.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- At every interior point $t \in (a, b)$, `deriv ψ t > 0`. -/
theorem IsIncreasingC1On.deriv_pos {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ)
    {t : ℝ} (ht : t ∈ Ioo a b) : 0 < deriv ψ t :=
  hψ.deriv_eq_derivWithin ht ▸ hψ.derivWithin_pos (Ioo_subset_Icc_self ht)

/-- Restriction of `IsIncreasingC1On` to $[c, d] \subseteq [a, b]$ with $c < d$. -/
theorem IsIncreasingC1On.mono {a b c d : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ)
    (hsub : Icc c d ⊆ Icc a b) (hcd : c < d) : IsIncreasingC1On c d ψ :=
  ⟨hψ.contDiffOn.mono hsub, fun t ht ↦ by
    rw [((hψ.hasDerivWithinAt (hsub ht)).mono hsub).derivWithin (uniqueDiffOn_Icc hcd t ht)]
    exact hψ.derivWithin_pos (hsub ht)⟩

/-- An `IsIncreasingC1On` scale function is strictly increasing on `[a, b]`. -/
theorem IsIncreasingC1On.strictMonoOn {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ) :
    StrictMonoOn ψ (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hψ.continuousOn fun _ ht ↦
    hψ.deriv_pos (interior_Icc (a := a) (b := b) ▸ ht)

/-- For $a < b$, an `IsIncreasingC1On` scale function satisfies $\psi(b) - \psi(a) > 0$. -/
theorem IsIncreasingC1On.sub_pos {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ)
    (hab : a < b) : 0 < ψ b - ψ a :=
  _root_.sub_pos.mpr (hψ.strictMonoOn ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)

/-- Monotonicity of differences $\psi(t_2) - \psi(t_1) \ge 0$ for $t_1 \le t_2$ in $[a, b]$. -/
theorem IsIncreasingC1On.sub_nonneg {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (h12 : t₁ ≤ t₂) : 0 ≤ ψ t₂ - ψ t₁ :=
  _root_.sub_nonneg.mpr (hψ.strictMonoOn.monotoneOn ht₁ ht₂ h12)

/-- `deriv ψ` is Lebesgue integrable on `(a, b)` whenever `IsIncreasingC1On a b ψ`. -/
theorem IsIncreasingC1On.integrableOn_deriv {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsIncreasingC1On a b ψ) :
    IntegrableOn (deriv ψ) (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty_of_le hba]; exact integrableOn_empty
  · exact ((hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hab)
      le_rfl).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun _ ht ↦ (hψ.deriv_eq_derivWithin ht).symm) measurableSet_Ioo

/-- Fundamental theorem of calculus: for $a \le b$,
$\int_{(a, b)} \psi'(\tau)\,\mathrm{d}\tau = \psi(b) - \psi(a)$. -/
theorem IsIncreasingC1On.integral_deriv_eq_sub {a b : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsIncreasingC1On a b ψ) (hab : a ≤ b) : ∫ τ in Ioo a b, deriv ψ τ = ψ b - ψ a := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_deriv_of_contDiffOn_Icc hψ.contDiffOn hab

/-- Every `PaperLib.MeasureTheory.IsPsiScale ψ a b` satisfies `IsIncreasingC1On a b ψ`. -/
theorem IsIncreasingC1On.of_isPsiScale {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScale ψ a b) :
    IsIncreasingC1On a b ψ := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hψ.lt
  have hderiv : ∀ t ∈ Icc a b, derivWithin ψ (Icc a b) t = deriv ψ t := fun t ht ↦
    (hψ.hasDerivWithinAt t ht).derivWithin (huniq t ht)
  refine ⟨(contDiffOn_succ_iff_derivWithin (n := 0) huniq).mpr ?_, fun t ht ↦
    hderiv t ht ▸ hψ.deriv_pos t ht⟩
  refine ⟨fun t ht ↦ (hψ.hasDerivWithinAt t ht).differentiableWithinAt,
    fun h ↦ by simp at h, contDiffOn_zero.mpr (hψ.continuousOn_deriv.congr hderiv)⟩

/-- Any `IsIncreasingC1On a b ψ` with $a \le b$ admits a global $C^1$ linear extension
$\Psi$ satisfying `PaperLib.MeasureTheory.IsPsiScale Ψ a b` and coinciding with $\psi$ on
$[a, b]$. -/
theorem IsIncreasingC1On.exists_isPsiScale_eqOn {a b : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsIncreasingC1On a b ψ) (hab : a ≤ b) :
    ∃ Ψ : ℝ → ℝ, IsPsiScale Ψ a b ∧ EqOn Ψ ψ (Icc a b) := by
  have hlt : a < b := lt_of_le_of_ne hab fun h ↦ by
    subst h
    have hpos := hψ.derivWithin_pos (⟨le_rfl, le_rfl⟩ : a ∈ Icc a a)
    have hnot : ¬ AccPt a (𝓟 ({a} : Set ℝ)) := fun ha ↦ by
      have hmem : ({a}ᶜ ∩ {a} : Set ℝ) ∈ 𝓝[≠] a ⊓ 𝓟 ({a} : Set ℝ) :=
        inter_mem_inf self_mem_nhdsWithin (mem_principal_self _)
      rw [compl_inter_self] at hmem
      exact ha.ne (empty_mem_iff_bot.mp hmem)
    rw [Icc_self, derivWithin_zero_of_not_accPt hnot] at hpos
    exact lt_irrefl 0 hpos
  let d₀ := derivWithin ψ (Icc a b) a
  let d₁ := derivWithin ψ (Icc a b) b
  let Ψ : ℝ → ℝ := fun t ↦
    if t < a then ψ a + d₀ * (t - a) else if t ≤ b then ψ t else ψ b + d₁ * (t - b)
  have heq : EqOn Ψ ψ (Icc a b) := fun t ht ↦ by
    dsimp only [Ψ]; split_ifs with h1 h2 <;> [linarith [ht.1]; rfl; linarith [ht.2]]
  have heq_left : EqOn Ψ (fun t ↦ ψ a + d₀ * (t - a)) (Iic a) := fun t ht ↦ by
    dsimp only [Ψ]; split_ifs with h1 h2
    · rfl
    · have hta : t = a := le_antisymm ht (not_lt.mp h1)
      subst hta; simp
    · linarith [mem_Iic.mp ht, hlt]
  have heq_right : EqOn Ψ (fun t ↦ ψ b + d₁ * (t - b)) (Ici b) := fun t ht ↦ by
    dsimp only [Ψ]; split_ifs with h1 h2
    · linarith [mem_Ici.mp ht, hlt]
    · have htb : t = b := le_antisymm h2 ht
      subst htb; simp
    · rfl
  have hhd : ∀ t ∈ Icc a b, HasDerivAt Ψ (derivWithin ψ (Icc a b) t) t := fun t ht ↦ by
    have hcc : HasDerivWithinAt Ψ (derivWithin ψ (Icc a b) t) (Icc a b) t :=
      (hψ.hasDerivWithinAt ht).congr heq (heq ht)
    rcases eq_or_lt_of_le ht.1 with rfl | hta
    · have hlin : HasDerivWithinAt Ψ d₀ (Iic a) a := by
        have hbase : HasDerivAt (fun s ↦ ψ a + d₀ * (s - a)) d₀ a := by
          simpa using (((hasDerivAt_id a).sub_const a).const_mul d₀).const_add (ψ a)
        exact hbase.hasDerivWithinAt.congr heq_left (heq_left le_rfl)
      have hunion : Iic a ∪ Icc a b = Iic b := by
        ext s; simp only [mem_union, mem_Iic, mem_Icc]; constructor
        · rintro (h | ⟨_, h⟩)
          · exact h.trans hlt.le
          · exact h
        · intro h; rcases le_or_gt s a with hsa | has
          · exact Or.inl hsa
          · exact Or.inr ⟨has.le, h⟩
      exact (hlin.union hcc).hasDerivAt (hunion ▸ Iic_mem_nhds hlt)
    · rcases eq_or_lt_of_le ht.2 with rfl | htb
      · have hlin : HasDerivWithinAt Ψ d₁ (Ici t) t := by
          have hbase : HasDerivAt (fun s ↦ ψ t + d₁ * (s - t)) d₁ t := by
            simpa using (((hasDerivAt_id t).sub_const t).const_mul d₁).const_add (ψ t)
          exact hbase.hasDerivWithinAt.congr heq_right (heq_right le_rfl)
        have hunion : Icc a t ∪ Ici t = Ici a := by
          ext s; simp only [mem_union, mem_Icc, mem_Ici]; constructor
          · rintro (⟨h, _⟩ | h)
            · exact h
            · exact hlt.le.trans h
          · intro h; rcases le_or_gt s t with hst | hts
            · exact Or.inl ⟨h, hst⟩
            · exact Or.inr hts.le
        exact (hcc.union hlin).hasDerivAt (hunion ▸ Ici_mem_nhds hlt)
      · exact hcc.hasDerivAt (Icc_mem_nhds hta htb)
  have hderiv_eq : EqOn (deriv Ψ) (derivWithin ψ (Icc a b)) (Icc a b) :=
    fun t ht ↦ (hhd t ht).deriv
  refine ⟨Ψ, IsPsiScale.of_hasDerivAt hlt (fun t ht ↦ (hhd t ht).differentiableAt)
    ((hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).congr hderiv_eq)
    (fun t ht ↦ (hderiv_eq ht).symm ▸ hψ.derivWithin_pos ht), heq⟩

/-- Characterization of `IsIncreasingC1On a b ψ` (for $a \le b$) in terms of the canonical scale
class `PaperLib.MeasureTheory.IsPsiScale`: $\psi \in C^1_+([a, b])$ iff $\psi$ agrees on $[a, b]$
with some `IsPsiScale Ψ a b`. -/
theorem isIncreasingC1On_iff_exists_isPsiScale {a b : ℝ} {ψ : ℝ → ℝ} (hab : a ≤ b) :
    IsIncreasingC1On a b ψ ↔ ∃ Ψ : ℝ → ℝ, IsPsiScale Ψ a b ∧ EqOn Ψ ψ (Icc a b) := by
  refine ⟨fun h ↦ h.exists_isPsiScale_eqOn hab, ?_⟩
  rintro ⟨Ψ, hΨ, heq⟩
  have hΨ' := IsIncreasingC1On.of_isPsiScale hΨ
  refine ⟨hΨ'.contDiffOn.congr heq.symm, fun t ht ↦ ?_⟩
  rw [derivWithin_congr heq.symm (heq.symm ht)]
  exact hΨ'.derivWithin_pos ht

/-- Positive witness: the identity function satisfies `IsIncreasingC1On a b id` whenever $a < b$. -/
theorem isIncreasingC1On_id {a b : ℝ} (hab : a < b) : IsIncreasingC1On a b id :=
  IsIncreasingC1On.of_isPsiScale (IsPsiScale.id hab)

/-- Positive witness: $\psi = \log$ satisfies `IsIncreasingC1On a b Real.log` when $0 < a < b$. -/
theorem isIncreasingC1On_log {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsIncreasingC1On a b Real.log :=
  ⟨(Real.contDiffOn_log.of_le le_top).mono fun _ ht h0 ↦ (ha.trans_le ht.1).ne' h0, fun t ht ↦ by
    rw [(Real.hasDerivAt_log (ha.trans_le ht.1).ne').hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab t ht)]
    exact inv_pos.mpr (ha.trans_le ht.1)⟩

/-- Negative witness: a constant function never satisfies `IsIncreasingC1On a b` when $a < b$. -/
theorem not_isIncreasingC1On_const {a b : ℝ} (hab : a < b) (c : ℝ) :
    ¬ IsIncreasingC1On a b (fun _ ↦ c) := fun h ↦ by have := h.sub_pos hab; simp at this

end ScaleFunction

/-! ### Left-Sided $\psi$-Riemann–Liouville Fractional Integral and Conjugation -/

section PsiRiemannLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Whenever $t \le a$, every function is vacuously $\psi$-Riemann–Liouville integrable at $t$. -/
theorem psiRiemannLiouvilleIntegrable_of_le {α a t : ℝ} (h : t ≤ a) (ψ : ℝ → ℝ) (f : ℝ → E) :
    PsiRiemannLiouvilleIntegrable ψ α a f t := by
  rw [psiRiemannLiouvilleIntegrable_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- The zero function is $\psi$-Riemann–Liouville integrable everywhere. -/
theorem psiRiemannLiouvilleIntegrable_zero (α a : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    PsiRiemannLiouvilleIntegrable ψ α a (0 : ℝ → E) t := by simp [psiRiemannLiouvilleIntegrable_iff]

/-- `PsiRiemannLiouvilleIntegrable` is closed under negation. -/
theorem PsiRiemannLiouvilleIntegrable.neg {α a t : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable ψ α a f t) :
    PsiRiemannLiouvilleIntegrable ψ α a (-f) t := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

/-- `PsiRiemannLiouvilleIntegrable` is closed under real scalar multiplication. -/
theorem PsiRiemannLiouvilleIntegrable.smul {α a t : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E} (c : ℝ)
    (hf : PsiRiemannLiouvilleIntegrable ψ α a f t) :
    PsiRiemannLiouvilleIntegrable ψ α a (c • f) t := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf ⊢
  simp_rw [Pi.smul_apply, smul_comm _ c]; exact hf.smul c

/-- `PsiRiemannLiouvilleIntegrable` is closed under addition. -/
theorem PsiRiemannLiouvilleIntegrable.add {α a t : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable ψ α a f t)
    (hg : PsiRiemannLiouvilleIntegrable ψ α a g t) :
    PsiRiemannLiouvilleIntegrable ψ α a (f + g) t := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf hg ⊢
  simp_rw [Pi.add_apply, smul_add]; exact hf.add hg

/-- `PsiRiemannLiouvilleIntegrable` is closed under subtraction. -/
theorem PsiRiemannLiouvilleIntegrable.sub {α a t : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable ψ α a f t)
    (hg : PsiRiemannLiouvilleIntegrable ψ α a g t) :
    PsiRiemannLiouvilleIntegrable ψ α a (f - g) t := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf hg ⊢
  simp_rw [Pi.sub_apply, smul_sub]; exact hf.sub hg

/-- `PsiRiemannLiouvilleIntegrable` depends only on the values of $f$ on $(a, t)$. -/
theorem PsiRiemannLiouvilleIntegrable.congr {α a t : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable ψ α a f t) (h : EqOn f g (Ioo a t)) :
    PsiRiemannLiouvilleIntegrable ψ α a g t :=
  psiRiemannLiouvilleIntegrable_iff.mpr <|
    (psiRiemannLiouvilleIntegrable_iff.mp hf).congr_fun
      (fun _ hτ ↦ by dsimp only; rw [h hτ]) measurableSet_Ioo

@[grind =] theorem psiRiemannLiouvilleIntegrable_id {α a : ℝ} {f : ℝ → E} {t : ℝ} :
    PsiRiemannLiouvilleIntegrable id α a f t ↔ RiemannLiouvilleIntegrable α a f t := by
  simp [psiRiemannLiouvilleIntegrable_iff, riemannLiouvilleIntegrable_iff]

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_neg (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E)
    (t : ℝ) :
    psiRiemannLiouvilleIntegral ψ α a (-f) t = -psiRiemannLiouvilleIntegral ψ α a f t := by
  simp [psiRiemannLiouvilleIntegral_def, integral_neg]

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_id (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleIntegral id α a f t = riemannLiouvilleIntegral α a f t := by
  simp [psiRiemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_one (a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleIntegral ψ 1 a f t = ∫ τ in Ioo a t, deriv ψ τ • f τ := by
  simp [psiRiemannLiouvilleIntegral_def]

/-- **Jacobian integrability conjugation**: for `IsIncreasingC1On a b ψ` and $t \in [a, b]$,
$f$ is $\psi$-Riemann–Liouville integrable at $t$ iff $f \circ \psi^{-1}$ is classically
Riemann–Liouville integrable at $\psi(t)$ with anchor $\psi(a)$. -/
theorem psiRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable {α a b t : ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → E} (hψ : IsIncreasingC1On a b ψ) (ht : t ∈ Icc a b) :
    PsiRiemannLiouvilleIntegrable ψ α a f t ↔
      RiemannLiouvilleIntegrable α (ψ a) (f ∘ Function.invFunOn ψ (Icc a b)) (ψ t) := by
  have heq : EqOn f ((f ∘ Function.invFunOn ψ (Icc a b)) ∘ ψ) (Ioo a t) := fun τ hτ ↦ by
    dsimp only [Function.comp_apply]
    rw [hψ.strictMonoOn.injOn.leftInvOn_invFunOn ⟨hτ.1.le, hτ.2.le.trans ht.2⟩]
  rw [psiRiemannLiouvilleIntegrable_congr_scale (eqOn_refl ψ _) heq]
  exact psiRiemannLiouvilleIntegrable_comp_iff ht.1
    (hψ.continuousOn.mono (Icc_subset_Icc_right ht.2))
    (fun _ hτ ↦ (hψ.hasDerivAt ⟨hτ.1, hτ.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
    fun _ hτ ↦ hψ.deriv_pos ⟨hτ.1, hτ.2.trans_le ht.2⟩

/-- **Change-of-variables conjugation theorem**: for `IsIncreasingC1On a b ψ` and $t \in [a, b]$,
$(I_{a^+}^{\alpha, \psi} f)(t) = (I_{\psi(a)^+}^\alpha (f \circ \psi^{-1}))(\psi(t))$, where
$\psi^{-1} = \mathrm{invFunOn}\,\psi\,[a, b]$. -/
theorem psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral {α a b t : ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → E} (hψ : IsIncreasingC1On a b ψ) (ht : t ∈ Icc a b) :
    psiRiemannLiouvilleIntegral ψ α a f t =
      riemannLiouvilleIntegral α (ψ a) (f ∘ Function.invFunOn ψ (Icc a b)) (ψ t) := by
  have heq : EqOn f ((f ∘ Function.invFunOn ψ (Icc a b)) ∘ ψ) (Ioo a t) := fun τ hτ ↦ by
    dsimp only [Function.comp_apply]
    rw [hψ.strictMonoOn.injOn.leftInvOn_invFunOn ⟨hτ.1.le, hτ.2.le.trans ht.2⟩]
  rw [psiRiemannLiouvilleIntegral_congr heq]
  exact psiRiemannLiouvilleIntegral_comp ht.1
    (hψ.continuousOn.mono (Icc_subset_Icc_right ht.2))
    (fun _ hτ ↦ (hψ.hasDerivAt ⟨hτ.1, hτ.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
    fun _ hτ ↦ hψ.deriv_pos ⟨hτ.1, hτ.2.trans_le ht.2⟩

/-- Hadamard log-scale specialization: for $0 < a < b$ and $t \in [a, b]$, the $\log$-Riemann–
Liouville integral conjugates via $\exp$ to the classical Riemann–Liouville integral at $\log a$. -/
theorem psiRiemannLiouvilleIntegral_log {α a b t : ℝ} {f : ℝ → E}
    (ha : 0 < a) (hab : a < b) (ht : t ∈ Icc a b) :
    psiRiemannLiouvilleIntegral Real.log α a f t =
      riemannLiouvilleIntegral α (Real.log a) (f ∘ Real.exp) (Real.log t) := by
  have hlog := isIncreasingC1On_log ha hab
  rw [psiRiemannLiouvilleIntegral_congr (g := (f ∘ Real.exp) ∘ Real.log) fun τ hτ ↦ by
    dsimp only [Function.comp_apply]; rw [Real.exp_log (ha.trans hτ.1)]]
  exact psiRiemannLiouvilleIntegral_comp ht.1
    (hlog.continuousOn.mono (Icc_subset_Icc_right ht.2))
    (fun _ hτ ↦
      (hlog.hasDerivAt ⟨hτ.1, hτ.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
    fun _ hτ ↦ hlog.deriv_pos ⟨hτ.1, hτ.2.trans_le ht.2⟩

/-- For $\alpha > 0$ and `IsIncreasingC1On a b ψ`, every function continuous on $[a, b]$ satisfies
`PsiRiemannLiouvilleIntegrable ψ α a f t` at every $t \in [a, b]$. -/
theorem ContinuousOn.psiRiemannLiouvilleIntegrable {α a b t : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hα : 0 < α) (hψ : IsIncreasingC1On a b ψ) (hf : ContinuousOn f (Icc a b))
    (ht : t ∈ Icc a b) : PsiRiemannLiouvilleIntegrable ψ α a f t := by
  obtain ⟨Ψ, hΨ, heq⟩ := hψ.exists_isPsiScale_eqOn (ht.1.trans ht.2)
  rw [← psiRiemannLiouvilleIntegrable_congr_scale (heq.mono (Icc_subset_Icc_right ht.2))
    (eqOn_refl f _)]
  exact psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hα zero_lt_one
    (MemPsiWeightedContinuousOn.of_continuousOn le_rfl hΨ.continuousOn hf) ht

/-- For $\alpha > 0$, `IsIncreasingC1On a b ψ`, and $f : \mathbb{R} \to E$ continuous on $[a, b]$,
the $\psi$-Riemann–Liouville fractional integral is continuous on $[a, b]$. -/
theorem continuousOn_psiRiemannLiouvilleIntegral {α a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hα : 0 < α) (hψ : IsIncreasingC1On a b ψ) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (psiRiemannLiouvilleIntegral ψ α a f) (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty (not_le.mpr hba)]
  · obtain ⟨Ψ, hΨ, heq⟩ := hψ.exists_isPsiScale_eqOn hab
    exact (continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt hΨ hα zero_lt_one hα
      (MemPsiWeightedContinuousOn.of_continuousOn le_rfl hΨ.continuousOn hf)).congr fun _ ht ↦
      psiRiemannLiouvilleIntegral_congr_scale (heq.symm.mono (Icc_subset_Icc_right ht.2))
        (eqOn_refl f _)

/-- Quantitative $L^\infty$ norm bound
$\|(I_{a^+}^{\alpha, \psi} f)(t)\| \le M (\psi(t) - \psi(a))^\alpha / \Gamma(\alpha + 1)$. -/
theorem norm_psiRiemannLiouvilleIntegral_le_of_norm_le {α a b t M : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hα : 0 < α) (hψ : IsIncreasingC1On a b ψ) (ht : t ∈ Icc a b)
    (hM : ∀ τ ∈ Ioo a t, ‖f τ‖ ≤ M) :
    ‖psiRiemannLiouvilleIntegral ψ α a f t‖ ≤ M * (ψ t - ψ a) ^ α / Real.Gamma (α + 1) := by
  obtain ⟨Ψ, hΨ, heq⟩ := hψ.exists_isPsiScale_eqOn (ht.1.trans ht.2)
  rw [← psiRiemannLiouvilleIntegral_congr_scale (heq.mono (Icc_subset_Icc_right ht.2))
    (eqOn_refl f _), ← heq ht, ← heq ⟨le_rfl, hΨ.lt.le⟩,
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ ht]
  refine norm_riemannLiouvilleIntegral_le hα
    (hΨ.strictMonoOn.monotoneOn ⟨le_rfl, hΨ.lt.le⟩ ht ht.1) fun u hu ↦ ?_
  rw [← hΨ.image_Ioo ht] at hu
  rcases hu with ⟨τ, hτ, rfl⟩
  dsimp only [Function.comp_apply]
  rw [hΨ.invFun_apply ⟨hτ.1.le, hτ.2.le.trans ht.2⟩]; exact hM τ hτ

private lemma riemannLiouvilleIntegrable_sub_rpow_smul {α γ A y : ℝ}
    (hα : 0 < α) (hγ : -1 < γ) (hay : A < y) (v : E) :
    RiemannLiouvilleIntegrable α A (fun u ↦ (u - A) ^ γ • v) y := by
  have hscalar : IntegrableOn
      (fun u : ℝ ↦ ((y - u) ^ (α - 1) / Real.Gamma α) * (u - A) ^ γ) (Ioo A y) := by
    have hpos : 0 < Real.Gamma (γ + 1) / Real.Gamma (α + γ + 1) * (y - A) ^ (α + γ) :=
      mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.Gamma_pos_of_pos (by linarith))) (Real.rpow_pos_of_pos (sub_pos.mpr hay) _)
    rw [← riemannLiouvilleIntegral_sub_rpow hα hγ hay, riemannLiouvilleIntegral_def] at hpos
    by_contra hnot
    exact hpos.ne' (integral_undef hnot)
  exact IntegrableOn.congr_fun (hscalar.smul_const v) (fun _ _ ↦ (smul_smul _ _ v).symm)
    measurableSet_Ioo

end PsiRiemannLiouville

section PsiBanachCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma riemannLiouvilleIntegral_sub_rpow_smul {α γ A y : ℝ}
    (hα : 0 < α) (hγ : -1 < γ) (hay : A < y) (v : E) :
    riemannLiouvilleIntegral α A (fun u ↦ (u - A) ^ γ • v) y =
      (Real.Gamma (γ + 1) / Real.Gamma (α + γ + 1) * (y - A) ^ (α + γ)) • v := by
  rw [riemannLiouvilleIntegral_def,
    show (fun u : ℝ ↦ ((y - u) ^ (α - 1) / Real.Gamma α) • (u - A) ^ γ • v) =
      fun u : ℝ ↦ (((y - u) ^ (α - 1) / Real.Gamma α) * (u - A) ^ γ) • v from
      funext fun _ ↦ smul_smul _ _ v,
    integral_smul_const, ← riemannLiouvilleIntegral_sub_rpow hα hγ hay,
    riemannLiouvilleIntegral_def]; rfl

/-- Euler Beta $\psi$-power rule on $[a, b]$ when $\alpha + \gamma \neq 0$. -/
theorem psiRiemannLiouvilleIntegral_sub_rpow_of_add_ne_zero {α γ a b t : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hγ : -1 < γ) (hαγ : α + γ ≠ 0) (hψ : IsIncreasingC1On a b ψ)
    (ht : t ∈ Icc a b) (v : E) :
    psiRiemannLiouvilleIntegral ψ α a (fun τ ↦ (ψ τ - ψ a) ^ γ • v) t =
      (Real.Gamma (γ + 1) / Real.Gamma (α + γ + 1) * (ψ t - ψ a) ^ (α + γ)) • v := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp [Real.zero_rpow hαγ]
  · change psiRiemannLiouvilleIntegral ψ α a ((fun u ↦ (u - ψ a) ^ γ • v) ∘ ψ) t = _
    rw [psiRiemannLiouvilleIntegral_comp ht.1 (hψ.continuousOn.mono (Icc_subset_Icc_right ht.2))
        (fun _ hτ ↦
          (hψ.hasDerivAt ⟨hτ.1, hτ.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
        (fun _ hτ ↦ hψ.deriv_pos ⟨hτ.1, hτ.2.trans_le ht.2⟩),
      riemannLiouvilleIntegral_sub_rpow_smul hα hγ
        (hψ.strictMonoOn ⟨le_rfl, ht.1.trans ht.2⟩ ht hat) v]

/-- Euler Beta $\psi$-power rule on $[a, b]$ for nonnegative exponents $\gamma \ge 0$. -/
theorem psiRiemannLiouvilleIntegral_sub_rpow_of_nonneg {α γ a b t : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hψ : IsIncreasingC1On a b ψ) (ht : t ∈ Icc a b) (v : E) :
    psiRiemannLiouvilleIntegral ψ α a (fun τ ↦ (ψ τ - ψ a) ^ γ • v) t =
      (Real.Gamma (γ + 1) / Real.Gamma (α + γ + 1) * (ψ t - ψ a) ^ (α + γ)) • v :=
  psiRiemannLiouvilleIntegral_sub_rpow_of_add_ne_zero hα (by linarith) (by linarith) hψ ht v

/-- **$\psi$-Riemann–Liouville fractional semigroup theorem**: on a real Banach space $E$, for
$\alpha, \beta > 0$, `IsIncreasingC1On a b ψ`, $f$ continuous on $[a, b]$, and $t \in [a, b]$,
$(I_{a^+}^{\alpha, \psi} (I_{a^+}^{\beta, \psi} f))(t) = (I_{a^+}^{\alpha + \beta, \psi} f)(t)$. -/
theorem psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral {α β a b t : ℝ}
    {ψ : ℝ → ℝ} {f : ℝ → E} (hα : 0 < α) (hβ : 0 < β) (hψ : IsIncreasingC1On a b ψ)
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    psiRiemannLiouvilleIntegral ψ α a (psiRiemannLiouvilleIntegral ψ β a f) t =
      psiRiemannLiouvilleIntegral ψ (α + β) a f t := by
  obtain ⟨Ψ, hΨ, heq⟩ := hψ.exists_isPsiScale_eqOn (ht.1.trans ht.2)
  have hcongr : EqOn (psiRiemannLiouvilleIntegral Ψ β a f)
      (psiRiemannLiouvilleIntegral ψ β a f) (Ioo a t) := fun τ hτ ↦
    psiRiemannLiouvilleIntegral_congr_scale
      (heq.mono (Icc_subset_Icc_right (hτ.2.le.trans ht.2))) (eqOn_refl f _)
  rw [← psiRiemannLiouvilleIntegral_congr_scale (heq.mono (Icc_subset_Icc_right ht.2)) hcongr,
    ← psiRiemannLiouvilleIntegral_congr_scale (heq.mono (Icc_subset_Icc_right ht.2))
      (eqOn_refl f _)]
  exact psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn hΨ hα hβ zero_lt_one
    (MemPsiWeightedContinuousOn.of_continuousOn le_rfl hΨ.continuousOn hf) ht

end PsiBanachCalculus

/-! ### Iterated $\psi$-Derivatives and Left-Sided $\psi$-Caputo Fractional Derivatives -/

section PsiCaputoDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order $\psi$-derivative $(\delta_\psi f)(t) = \psi'(t)^{-1} f'(t)$. -/
@[expose]
noncomputable def psiDeriv (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E := (deriv ψ t)⁻¹ • deriv f t

lemma psiDeriv_def (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiDeriv ψ f t = (deriv ψ t)⁻¹ • deriv f t := rfl

/-- Iterated $\psi$-derivative $\delta_\psi^n f$ of order $n \in \mathbb{N}$. -/
@[expose]
noncomputable def iteratedPsiDeriv (n : ℕ) (ψ : ℝ → ℝ) (f : ℝ → E) : ℝ → E := (psiDeriv ψ)^[n] f

lemma iteratedPsiDeriv_def (n : ℕ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDeriv n ψ f = (psiDeriv ψ)^[n] f := rfl

/-- Within-set first-order $\psi$-derivative $(\delta_{\psi, s} f)(t)$. -/
@[expose]
noncomputable def psiDerivWithin (s : Set ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  (derivWithin ψ s t)⁻¹ • derivWithin f s t

lemma psiDerivWithin_def (s : Set ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiDerivWithin s ψ f t = (derivWithin ψ s t)⁻¹ • derivWithin f s t := rfl

/-- Within-set iterated $\psi$-derivative $\delta_{\psi, s}^n f$ of order $n \in \mathbb{N}$. -/
@[expose]
noncomputable def iteratedPsiDerivWithin (n : ℕ) (s : Set ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) : ℝ → E :=
  (psiDerivWithin s ψ)^[n] f

lemma iteratedPsiDerivWithin_def (n : ℕ) (s : Set ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDerivWithin n s ψ f = (psiDerivWithin s ψ)^[n] f := rfl

/-- Higher-order left-sided $\psi$-Caputo fractional derivative
$({}^C D_{a^+}^{m, \alpha, \psi} f)(t) = (I_{a^+}^{m - \alpha, \psi} (\delta_\psi^m f))(t)$. -/
@[expose]
noncomputable def psiCaputoDerivOrder (m : ℕ) (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  psiRiemannLiouvilleIntegral ψ ((m : ℝ) - α) a (iteratedPsiDeriv m ψ f) t

lemma psiCaputoDerivOrder_def (m : ℕ) (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiCaputoDerivOrder m α a ψ f t =
      psiRiemannLiouvilleIntegral ψ ((m : ℝ) - α) a (iteratedPsiDeriv m ψ f) t := rfl

/-- Left-sided $\psi$-Caputo fractional derivative of real order $\alpha \in \mathbb{R}$ anchored at
$a \in \mathbb{R}$: equal to $(\delta_\psi^{\lceil \alpha \rceil_+} f)(t)$ when
$\alpha = \lceil \alpha \rceil_+ \in \mathbb{N}$, and
$(I_{a^+}^{\lceil \alpha \rceil_+ - \alpha, \psi} (\delta_\psi^{\lceil \alpha \rceil_+} f))(t)$
otherwise. -/
@[expose]
noncomputable def psiCaputoDeriv (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if α = (Nat.ceil α : ℝ) then iteratedPsiDeriv (Nat.ceil α) ψ f t
  else psiCaputoDerivOrder (Nat.ceil α) α a ψ f t

lemma psiCaputoDeriv_def (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiCaputoDeriv α a ψ f t =
      if α = (Nat.ceil α : ℝ) then iteratedPsiDeriv (Nat.ceil α) ψ f t
      else psiCaputoDerivOrder (Nat.ceil α) α a ψ f t := rfl

@[simp, grind =] theorem psiDeriv_id (f : ℝ → E) (t : ℝ) :
    psiDeriv id f t = deriv f t := by simp [psiDeriv_def]

@[simp, grind =] theorem psiDeriv_zero (ψ : ℝ → ℝ) (t : ℝ) :
    psiDeriv ψ (0 : ℝ → E) t = 0 := by simp [psiDeriv_def]

/-- The first-order $\psi$-derivative of a constant function vanishes identically. -/
theorem psiDeriv_const (ψ : ℝ → ℝ) (c : E) (t : ℝ) :
    psiDeriv ψ (fun _ ↦ c) t = 0 := by simp [psiDeriv_def]

@[simp, grind =] theorem psiDeriv_neg (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiDeriv ψ (-f) t = -psiDeriv ψ f t := by rw [psiDeriv_def, psiDeriv_def, deriv.neg, smul_neg]

@[simp, grind =] theorem psiDeriv_const_smul (ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → E) (t : ℝ) :
    psiDeriv ψ (c • f) t = c • psiDeriv ψ f t := by
  rw [psiDeriv_def, psiDeriv_def, deriv_const_smul_field, smul_comm]

@[simp, grind =] theorem iteratedPsiDeriv_zero (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDeriv 0 ψ f = f := rfl

@[simp, grind =] theorem iteratedPsiDeriv_one (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDeriv 1 ψ f = psiDeriv ψ f := rfl

@[simp, grind =] theorem iteratedPsiDeriv_succ (n : ℕ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDeriv (n + 1) ψ f = psiDeriv ψ (iteratedPsiDeriv n ψ f) :=
  Function.iterate_succ_apply' (psiDeriv ψ) n f

/-- Inner step recursion $\delta_\psi^{n + 1} f = \delta_\psi^n (\delta_\psi f)$. -/
theorem iteratedPsiDeriv_succ' (n : ℕ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDeriv (n + 1) ψ f = iteratedPsiDeriv n ψ (psiDeriv ψ f) :=
  Function.iterate_succ_apply (psiDeriv ψ) n f

@[simp, grind =] theorem iteratedPsiDeriv_id (n : ℕ) (f : ℝ → E) :
    iteratedPsiDeriv n id f = iteratedDeriv n f := by
  rw [iteratedPsiDeriv_def, show psiDeriv (id : ℝ → ℝ) = (deriv : (ℝ → E) → ℝ → E) from
    funext fun g ↦ funext (psiDeriv_id g), ← iteratedDeriv_eq_iterate]

@[simp, grind =] theorem iteratedPsiDeriv_zero_fun (n : ℕ) (ψ : ℝ → ℝ) :
    iteratedPsiDeriv n ψ (0 : ℝ → E) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [iteratedPsiDeriv_succ, ih]; ext t; exact psiDeriv_zero ψ t

@[simp, grind =] theorem iteratedPsiDeriv_neg (n : ℕ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDeriv n ψ (-f) = -iteratedPsiDeriv n ψ f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iteratedPsiDeriv_succ, iteratedPsiDeriv_succ, ih]
    ext t; exact psiDeriv_neg ψ (iteratedPsiDeriv k ψ f) t

@[simp, grind =] theorem iteratedPsiDeriv_const_smul (n : ℕ) (ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → E) :
    iteratedPsiDeriv n ψ (c • f) = c • iteratedPsiDeriv n ψ f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iteratedPsiDeriv_succ, iteratedPsiDeriv_succ, ih]
    ext t; exact psiDeriv_const_smul ψ c (iteratedPsiDeriv k ψ f) t

/-- For $n \ge 1$, the $n$-th iterated $\psi$-derivative of a constant vanishes identically. -/
theorem iteratedPsiDeriv_const {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) (c : E) :
    iteratedPsiDeriv n ψ (fun _ ↦ c) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iteratedPsiDeriv_succ', show psiDeriv ψ (fun _ : ℝ ↦ c) = 0 from funext (psiDeriv_const ψ c),
    iteratedPsiDeriv_zero_fun]

private lemma eqOn_psiDeriv_of_isOpen {s : Set ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (h : EqOn f g s) (hs : IsOpen s) : EqOn (psiDeriv ψ f) (psiDeriv ψ g) s := fun t ht ↦ by
  rw [psiDeriv_def, psiDeriv_def, (h.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq]

private lemma eqOn_iteratedPsiDeriv_of_isOpen {s : Set ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (h : EqOn f g s) (hs : IsOpen s) (n : ℕ) :
    EqOn (iteratedPsiDeriv n ψ f) (iteratedPsiDeriv n ψ g) s := by
  induction n with
  | zero => exact h
  | succ _ ih =>
    intro t ht; simpa only [iteratedPsiDeriv_succ] using eqOn_psiDeriv_of_isOpen ih hs ht

@[simp, grind =] theorem iteratedPsiDerivWithin_zero (s : Set ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDerivWithin 0 s ψ f = f := rfl

@[simp, grind =] theorem iteratedPsiDerivWithin_one (s : Set ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDerivWithin 1 s ψ f = psiDerivWithin s ψ f := rfl

@[simp, grind =] theorem iteratedPsiDerivWithin_succ (n : ℕ) (s : Set ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDerivWithin (n + 1) s ψ f =
      psiDerivWithin s ψ (iteratedPsiDerivWithin n s ψ f) :=
  Function.iterate_succ_apply' (psiDerivWithin s ψ) n f

private lemma psiDerivWithin_of_mem_nhds {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t) (ψ : ℝ → ℝ)
    (f : ℝ → E) : psiDerivWithin s ψ f t = psiDeriv ψ f t := by
  rw [psiDerivWithin_def, psiDeriv_def, derivWithin_of_mem_nhds hs, derivWithin_of_mem_nhds hs]

/-- On $(a, b)$, `iteratedPsiDeriv n ψ f` coincides with
`iteratedPsiDerivWithin n (Icc a b) ψ f` for every $n \in \mathbb{N}$. -/
theorem eqOn_iteratedPsiDeriv_iteratedPsiDerivWithin_Icc (n : ℕ) (a b : ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → E) :
    EqOn (iteratedPsiDeriv n ψ f) (iteratedPsiDerivWithin n (Icc a b) ψ f) (Ioo a b) := by
  induction n with
  | zero => exact eqOn_refl f (Ioo a b)
  | succ n ih =>
    intro t ht
    rw [iteratedPsiDeriv_succ, iteratedPsiDerivWithin_succ,
      psiDerivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact eqOn_psiDeriv_of_isOpen ih isOpen_Ioo ht

private lemma iteratedPsiDeriv_comp {U s : Set ℝ} {ψ : ℝ → ℝ} {H : ℝ → E} {n : ℕ}
    (hs : IsOpen s) (hU : IsOpen U) (hmaps : MapsTo ψ s U)
    (hψ_diff : ∀ τ ∈ s, DifferentiableAt ℝ ψ τ) (hψ_ne : ∀ τ ∈ s, deriv ψ τ ≠ 0)
    (hH : ContDiffOn ℝ n H U) :
    EqOn (iteratedPsiDeriv n ψ (H ∘ ψ)) ((iteratedDeriv n H) ∘ ψ) s := by
  induction n generalizing H with
  | zero => intro _ _; rfl
  | succ n ih =>
    change ContDiffOn ℝ ((n : ℕ∞ω) + 1) H U at hH
    have hH_succ := (contDiffOn_succ_iff_deriv_of_isOpen hU).mp hH
    have hstep : EqOn (psiDeriv ψ (H ∘ ψ)) ((deriv H) ∘ ψ) s := fun τ hτ ↦ by
      have hdH := (hH_succ.1.differentiableAt (hU.mem_nhds (hmaps hτ))).hasDerivAt
      rw [psiDeriv_def, (hdH.scomp τ (hψ_diff τ hτ).hasDerivAt).deriv, smul_smul,
        inv_mul_cancel₀ (hψ_ne τ hτ), one_smul]; rfl
    intro t ht
    rw [iteratedPsiDeriv_succ', eqOn_iteratedPsiDeriv_of_isOpen hstep hs n ht,
      ih hH_succ.2.2 ht, Function.comp_apply, Function.comp_apply, iteratedDeriv_succ']

@[grind =] theorem psiCaputoDerivOrder_of_le {m : ℕ} {α a t : ℝ} (h : t ≤ a) (ψ : ℝ → ℝ)
    (f : ℝ → E) : psiCaputoDerivOrder m α a ψ f t = 0 :=
  psiRiemannLiouvilleIntegral_of_le h (iteratedPsiDeriv m ψ f)

@[simp, grind =] theorem psiCaputoDerivOrder_same (m : ℕ) (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    psiCaputoDerivOrder m α a ψ f a = 0 := psiCaputoDerivOrder_of_le le_rfl ψ f

@[simp, grind =] theorem psiCaputoDerivOrder_zero_fun (m : ℕ) (α a : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    psiCaputoDerivOrder m α a ψ (0 : ℝ → E) t = 0 := by
  rw [psiCaputoDerivOrder_def, iteratedPsiDeriv_zero_fun, psiRiemannLiouvilleIntegral_zero]

@[simp, grind =] theorem psiCaputoDerivOrder_neg (m : ℕ) (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E)
    (t : ℝ) : psiCaputoDerivOrder m α a ψ (-f) t = -psiCaputoDerivOrder m α a ψ f t := by
  rw [psiCaputoDerivOrder_def, psiCaputoDerivOrder_def, iteratedPsiDeriv_neg,
    psiRiemannLiouvilleIntegral_neg]

@[simp, grind =] theorem psiCaputoDerivOrder_const_smul (m : ℕ) (α a c : ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → E) (t : ℝ) :
    psiCaputoDerivOrder m α a ψ (c • f) t = c • psiCaputoDerivOrder m α a ψ f t := by
  rw [psiCaputoDerivOrder_def, psiCaputoDerivOrder_def, iteratedPsiDeriv_const_smul]
  exact psiRiemannLiouvilleIntegral_const_smul ψ ((m : ℝ) - α) a c (iteratedPsiDeriv m ψ f) t

/-- `psiCaputoDerivOrder m α a ψ f t` depends only on the values of `f` on `Set.Ioo a t`. -/
theorem psiCaputoDerivOrder_congr {m : ℕ} {α a t : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (h : EqOn f g (Ioo a t)) :
    psiCaputoDerivOrder m α a ψ f t = psiCaputoDerivOrder m α a ψ g t :=
  psiRiemannLiouvilleIntegral_congr (eqOn_iteratedPsiDeriv_of_isOpen h isOpen_Ioo m)

@[simp, grind =] theorem psiCaputoDerivOrder_id (m : ℕ) (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiCaputoDerivOrder m α a id f t = caputoDerivOrder m α a f t := by
  rw [psiCaputoDerivOrder_def, caputoDerivOrder_def, iteratedPsiDeriv_id,
    psiRiemannLiouvilleIntegral_id]

@[simp, grind =] theorem psiCaputoDeriv_zero_fun (α a : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    psiCaputoDeriv α a ψ (0 : ℝ → E) t = 0 := by rw [psiCaputoDeriv_def]; split_ifs <;> simp

@[simp, grind =] theorem psiCaputoDeriv_neg (α a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiCaputoDeriv α a ψ (-f) t = -psiCaputoDeriv α a ψ f t := by
  rw [psiCaputoDeriv_def, psiCaputoDeriv_def]; split_ifs <;> simp

@[simp, grind =] theorem psiCaputoDeriv_const_smul (α a c : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E)
    (t : ℝ) : psiCaputoDeriv α a ψ (c • f) t = c • psiCaputoDeriv α a ψ f t := by
  rw [psiCaputoDeriv_def, psiCaputoDeriv_def]; split_ifs <;> simp

/-- For non-integer order $\alpha \in (m - 1, m)$, `psiCaputoDeriv` equals `psiCaputoDerivOrder`. -/
theorem psiCaputoDeriv_of_mem_Ioo {m : ℕ} {α a : ℝ} (hm1 : (m : ℝ) - 1 < α) (hm2 : α < m)
    (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiCaputoDeriv α a ψ f t = psiCaputoDerivOrder m α a ψ f t := by
  have hceil : Nat.ceil α = m := by
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · exact Nat.ceil_eq_zero.mpr (by simpa using hm2.le)
    · rw [Nat.ceil_eq_iff hm_pos.ne', Nat.cast_sub hm_pos, Nat.cast_one]; exact ⟨hm1, hm2.le⟩
  simp [psiCaputoDeriv_def, hceil, hm2.ne]

/-- For $0 < \alpha < 1$, `psiCaputoDeriv` equals
`psiRiemannLiouvilleIntegral ψ (1 - α) a (psiDeriv ψ f) t`. -/
theorem psiCaputoDeriv_of_mem_Ioo_zero_one {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiCaputoDeriv α a ψ f t = psiRiemannLiouvilleIntegral ψ (1 - α) a (psiDeriv ψ f) t := by
  simpa [psiCaputoDerivOrder_def] using
    psiCaputoDeriv_of_mem_Ioo (m := 1) (a := a) (by simpa using hα0) (by simpa using hα1) ψ f t

@[simp, grind =] theorem psiCaputoDeriv_natCast (n : ℕ) (a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiCaputoDeriv (n : ℝ) a ψ f t = iteratedPsiDeriv n ψ f t := by simp [psiCaputoDeriv_def]

@[simp, grind =] theorem psiCaputoDeriv_one (a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiCaputoDeriv 1 a ψ f t = psiDeriv ψ f t := by simpa using psiCaputoDeriv_natCast 1 a ψ f t

/-- For $\alpha > 0$, the $\psi$-Caputo derivative of any constant function vanishes identically. -/
theorem psiCaputoDeriv_const {α : ℝ} (hα : 0 < α) (a : ℝ) (ψ : ℝ → ℝ) (c : E) (t : ℝ) :
    psiCaputoDeriv α a ψ (fun _ ↦ c) t = 0 := by
  have hm : 1 ≤ Nat.ceil α := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hα).ne'
  rw [psiCaputoDeriv_def]; split_ifs
  · rw [iteratedPsiDeriv_const hm, Pi.zero_apply]
  · rw [psiCaputoDerivOrder_def, iteratedPsiDeriv_const hm, psiRiemannLiouvilleIntegral_zero]

/-- For $0 < \alpha < 1$ and $\psi = \mathrm{id}$, `psiCaputoDeriv` equals `caputoDeriv`. -/
theorem psiCaputoDeriv_id {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (f : ℝ → E) (t : ℝ) :
    psiCaputoDeriv α a id f t = caputoDeriv α a f t := by
  rw [psiCaputoDeriv_of_mem_Ioo_zero_one hα0 hα1, psiRiemannLiouvilleIntegral_id, caputoDeriv_def]
  exact riemannLiouvilleIntegral_congr fun τ _ ↦ psiDeriv_id f τ

@[grind =] theorem psiCaputoDeriv_one_id (a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiCaputoDeriv 1 a id f t = deriv f t := by simp

/-- Locality of `psiCaputoDeriv` on $(a, b)$. -/
theorem psiCaputoDeriv_congr {α a b t : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (h : EqOn f g (Ioo a b)) (ht : t ∈ Ioo a b) :
    psiCaputoDeriv α a ψ f t = psiCaputoDeriv α a ψ g t := by
  rw [psiCaputoDeriv_def, psiCaputoDeriv_def]; split_ifs
  · exact eqOn_iteratedPsiDeriv_of_isOpen h isOpen_Ioo (Nat.ceil α) ht
  · exact psiCaputoDerivOrder_congr (h.mono (Ioo_subset_Ioo_right ht.2.le))

private lemma iteratedDeriv_sub_rpow_div_gamma_smul {A B p : ℝ} (v : E) :
    ∀ {k : ℕ}, (k : ℝ) < p + 1 → ∀ s ∈ Ioo A B,
      iteratedDeriv k (fun u : ℝ ↦ ((u - A) ^ p / Real.Gamma (p + 1)) • v) s =
        ((s - A) ^ (p - k) / Real.Gamma (p + 1 - k)) • v
  | 0, _, _, _ => by simp
  | k + 1, hk, s, hs => by
    have hp_pos : 0 < p := by push_cast at hk; linarith
    have hk' : (k : ℝ) < p - 1 + 1 := by push_cast at hk; linarith
    have hderiv : EqOn (deriv fun u : ℝ ↦ ((u - A) ^ p / Real.Gamma (p + 1)) • v)
        (fun u : ℝ ↦ ((u - A) ^ (p - 1) / Real.Gamma (p - 1 + 1)) • v) (Ioo A B) := fun u hu ↦ by
      have hG : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp_pos
      have hpow : HasDerivAt (fun w : ℝ ↦ (w - A) ^ p) (1 * p * (u - A) ^ (p - 1)) u :=
        ((hasDerivAt_id' u).sub_const A).rpow_const (p := p) (Or.inl (sub_pos.mpr hu.1).ne')
      refine (((hpow.div_const (Real.Gamma (p + 1))).congr_deriv ?_).smul_const v).deriv
      rw [sub_add_cancel, Real.Gamma_add_one hp_pos.ne']; field_simp [hp_pos.ne', hG.ne']
    have h1 : p - 1 - (k : ℝ) = p - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2 : p - 1 + 1 - (k : ℝ) = p + 1 - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [iteratedDeriv_succ', (hderiv.iteratedDeriv_of_isOpen isOpen_Ioo k) hs,
      iteratedDeriv_sub_rpow_div_gamma_smul v hk' s hs, h1, h2]

private lemma iteratedDeriv_sub_pow_smul_eq_zero (A : ℝ) (v : E) :
    ∀ {n k : ℕ}, k < n → iteratedDeriv n (fun u : ℝ ↦ (u - A) ^ k • v) = 0
  | 0, _, hk => by omega
  | n + 1, 0, _ => by
    rw [iteratedDeriv_succ']; simp only [pow_zero, one_smul]
    rw [show deriv (fun _ : ℝ ↦ v) = 0 from funext fun u ↦ deriv_const u v]
    ext; exact iteratedDeriv_const_zero
  | n + 1, k + 1, hk => by
    rw [iteratedDeriv_succ']
    have hd : deriv (fun u : ℝ ↦ (u - A) ^ (k + 1) • v) =
        fun u : ℝ ↦ (u - A) ^ k • ((k + 1 : ℝ) • v) := funext fun u ↦ by
      have hp : HasDerivAt (fun w : ℝ ↦ (w - A) ^ (k + 1) • v)
          ((((k + 1 : ℕ) : ℝ) * (u - A) ^ k * 1) • v) u :=
        (((hasDerivAt_id' u).sub_const A).pow (k + 1)).smul_const v
      rw [hp.deriv]; push_cast; rw [mul_one, mul_comm, ← smul_smul]
    rw [hd, iteratedDeriv_sub_pow_smul_eq_zero A ((k + 1 : ℝ) • v) (Nat.lt_of_succ_lt_succ hk)]

private lemma contDiffOn_iteratedPsiDerivWithin {n : ℕ} {a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hab : a < b) (hψ_cn : ContDiffOn ℝ n ψ (Icc a b))
    (hψ_pos : ∀ t ∈ Icc a b, 0 < derivWithin ψ (Icc a b) t) (hf : ContDiffOn ℝ n f (Icc a b)) :
    ∀ k ≤ n, ContDiffOn ℝ (n - k : ℕ) (iteratedPsiDerivWithin k (Icc a b) ψ f) (Icc a b)
  | 0, _ => by simpa using hf
  | k + 1, hk => by
    have h_ih := contDiffOn_iteratedPsiDerivWithin hab hψ_cn hψ_pos hf k (Nat.le_of_succ_le hk)
    rw [iteratedPsiDerivWithin_succ]
    exact ((hψ_cn.derivWithin (uniqueDiffOn_Icc hab)
      (by exact_mod_cast (by omega : n - (k + 1) + 1 ≤ n))).inv
      fun t ht ↦ (hψ_pos t ht).ne').smul
      (h_ih.derivWithin (uniqueDiffOn_Icc hab)
        (by exact_mod_cast (by omega : n - (k + 1) + 1 ≤ n - k)))

private lemma eqOn_iteratedPsiDerivWithin_sub {n : ℕ} {a b : ℝ} {ψ : ℝ → ℝ} {x y : ℝ → E}
    (hab : a < b) (hψ_cn : ContDiffOn ℝ n ψ (Icc a b))
    (hψ_pos : ∀ t ∈ Icc a b, 0 < derivWithin ψ (Icc a b) t)
    (hx : ContDiffOn ℝ n x (Icc a b)) (hy : ContDiffOn ℝ n y (Icc a b)) :
    ∀ k ≤ n, EqOn (iteratedPsiDerivWithin k (Icc a b) ψ (x - y))
      (iteratedPsiDerivWithin k (Icc a b) ψ x - iteratedPsiDerivWithin k (Icc a b) ψ y) (Icc a b)
  | 0, _ => eqOn_refl (x - y) (Icc a b)
  | k + 1, hk => fun t ht ↦ by
    have hle : k ≤ n := Nat.le_of_succ_le hk
    have h1 : (1 : ℕ∞ω) ≤ ((n - k : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 1 ≤ n - k)
    have hx_d := (((contDiffOn_iteratedPsiDerivWithin hab hψ_cn hψ_pos hx k hle).of_le
      h1).differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hy_d := (((contDiffOn_iteratedPsiDerivWithin hab hψ_cn hψ_pos hy k hle).of_le
      h1).differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have h_ih := eqOn_iteratedPsiDerivWithin_sub hab hψ_cn hψ_pos hx hy k hle
    rw [iteratedPsiDerivWithin_succ, iteratedPsiDerivWithin_succ, iteratedPsiDerivWithin_succ,
      Pi.sub_apply, psiDerivWithin_def, psiDerivWithin_def, psiDerivWithin_def,
      derivWithin_congr h_ih (h_ih ht),
      (hx_d.sub hy_d).derivWithin (uniqueDiffOn_Icc hab t ht), smul_sub]

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {n : ℕ}
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) (u : ℝ) :
    iteratedDeriv n (fun w ↦ ∑ i ∈ s, f i w) u = ∑ i ∈ s, iteratedDeriv n (f i) u := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 : ContDiff ℝ n (fun w ↦ ∑ i ∈ s, f i w) :=
      ContDiff.sum (s := s) fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun w ↦ ∑ i ∈ insert j s, f i w) = f j + fun w ↦ ∑ i ∈ s, f i w := by
      ext w; simp [Finset.sum_insert hj]
    rw [hsum, iteratedDeriv_add h1.contDiffAt h2.contDiffAt, Finset.sum_insert hj,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end PsiCaputoDefs

/-! ### Caputo–Volterra Inversion, Left-Inverse, and Polynomial-in-$\psi$ Kernel -/

section PsiCaputoCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma psiRiemannLiouvilleIntegral_one_psiDerivWithin {a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hab : a < b) (hψ : IsIncreasingC1On a b ψ) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ContinuousOn (psiDerivWithin (Icc a b) ψ f) (Icc a b) ∧
      ∀ t ∈ Icc a b,
        psiRiemannLiouvilleIntegral ψ 1 a (psiDerivWithin (Icc a b) ψ f) t = f t - f a := by
  refine ⟨((hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).inv₀
    fun t ht ↦ (hψ.derivWithin_pos ht).ne').smul
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl), fun t ht ↦ ?_⟩
  rw [psiRiemannLiouvilleIntegral_one,
    setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
      have hτ_oo : τ ∈ Ioo a b := ⟨hτ.1, hτ.2.trans_le ht.2⟩
      rw [psiDerivWithin_of_mem_nhds (Icc_mem_nhds hτ_oo.1 hτ_oo.2), psiDeriv_def, smul_smul,
        mul_inv_cancel₀ (hψ.deriv_pos hτ_oo).ne', one_smul],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc (hf.mono (Icc_subset_Icc_right ht.2)) ht.1

/-- **$\psi$-Caputo–Volterra right-inverse theorem**: on a real Banach space $E$, for
$0 < \beta \le 1$, $a < b$, `IsIncreasingC1On a b ψ`, $f \in C^1([a, b]; E)$, and $t \in [a, b]$,
$(I_{a^+}^{\beta, \psi} ({}^C D_{a^+}^{\beta, \psi} f))(t) = f(t) - f(a)$. -/
theorem psiRiemannLiouvilleIntegral_psiCaputoDeriv {β a b t : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hab : a < b) (hψ : IsIncreasingC1On a b ψ)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (ht : t ∈ Icc a b) :
    psiRiemannLiouvilleIntegral ψ β a (psiCaputoDeriv β a ψ f) t = f t - f a := by
  obtain ⟨hf₁_cont, hf₁_int⟩ := psiRiemannLiouvilleIntegral_one_psiDerivWithin hab hψ hf
  rcases eq_or_lt_of_le hβ1 with rfl | hlt
  · rw [psiRiemannLiouvilleIntegral_congr (g := psiDerivWithin (Icc a b) ψ f) fun τ hτ ↦ by
      rw [psiCaputoDeriv_one,
        ← psiDerivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))],
      hf₁_int t ht]
  · rw [psiRiemannLiouvilleIntegral_congr
      (g := psiRiemannLiouvilleIntegral ψ (1 - β) a (psiDerivWithin (Icc a b) ψ f)) fun τ hτ ↦ by
        rw [psiCaputoDeriv_of_mem_Ioo_zero_one hβ0 hlt]
        exact psiRiemannLiouvilleIntegral_congr fun s hs ↦
          (psiDerivWithin_of_mem_nhds
            (Icc_mem_nhds hs.1 (hs.2.trans (hτ.2.trans_le ht.2))) ψ f).symm,
      psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral hβ0 (sub_pos.mpr hlt)
        hψ hf₁_cont ht, add_sub_cancel, hf₁_int t ht]

/-- Order-$1$ $\psi$-Caputo Volterra inversion: if $0 < \alpha \le 1$, $u \in C^1([a, b]; E)$, and
$({}^C D_{a^+}^{\alpha, \psi} u)(t) = g(t)$ on $(a, b)$, then
$u(t) = u(a) + (I_{a^+}^{\alpha, \psi} g)(t)$ on $[a, b]$. -/
theorem eq_add_psiRiemannLiouvilleIntegral_of_psiCaputoDeriv_eq {α a b : ℝ} {ψ : ℝ → ℝ}
    {u g : ℝ → E} (hα0 : 0 < α) (hα1 : α ≤ 1) (hab : a < b) (hψ : IsIncreasingC1On a b ψ)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (heq : ∀ t ∈ Ioo a b, psiCaputoDeriv α a ψ u t = g t) :
    ∀ t ∈ Icc a b, u t = u a + psiRiemannLiouvilleIntegral ψ α a g t := fun t ht ↦ by
  have hinv := psiRiemannLiouvilleIntegral_psiCaputoDeriv hα0 hα1 hab hψ hu ht
  rw [psiRiemannLiouvilleIntegral_congr fun τ hτ ↦ heq τ ⟨hτ.1, hτ.2.trans_le ht.2⟩] at hinv
  exact eq_add_of_sub_eq' hinv.symm

/-- **Order-$1$ $\psi$-Caputo Volterra inversion (negative right-hand side)**: if
$0 < \alpha \le 1$, $u \in C^1([a, b]; E)$, and $({}^C D_{a^+}^{\alpha, \psi} u)(t) = -g(t)$ on
$(a, b)$, then $u(t) = u(a) - (I_{a^+}^{\alpha, \psi} g)(t)$ on $[a, b]$. -/
theorem eq_sub_psiRiemannLiouvilleIntegral_of_psiCaputoDeriv_eq_neg {α a b : ℝ} {ψ : ℝ → ℝ}
    {u g : ℝ → E} (hα0 : 0 < α) (hα1 : α ≤ 1) (hab : a < b) (hψ : IsIncreasingC1On a b ψ)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (heq : ∀ t ∈ Ioo a b, psiCaputoDeriv α a ψ u t = -g t) :
    ∀ t ∈ Icc a b, u t = u a - psiRiemannLiouvilleIntegral ψ α a g t := fun t ht ↦ by
  have h := eq_add_psiRiemannLiouvilleIntegral_of_psiCaputoDeriv_eq (g := -g)
    hα0 hα1 hab hψ hu heq t ht
  rwa [psiRiemannLiouvilleIntegral_neg, ← sub_eq_add_neg] at h

private lemma contDiffOn_and_iteratedDeriv_rlIntegral {A B p : ℝ} {g : ℝ → E} {k : ℕ}
    (hAB : A < B) (hg : ContinuousOn g (Icc A B)) (hkp : (k : ℝ) < p) :
    ContDiffOn ℝ k (riemannLiouvilleIntegral p A g) (Ioo A B) ∧
      ∀ s ∈ Ioo A B,
        iteratedDeriv k (riemannLiouvilleIntegral p A g) s =
          riemannLiouvilleIntegral (p - k) A g s := by
  induction k generalizing p with
  | zero =>
    exact ⟨Nat.cast_zero (R := ℕ∞ω) ▸ contDiffOn_zero.mpr
      ((continuousOn_riemannLiouvilleIntegral (by simpa using hkp) hAB.le hg).mono
        Ioo_subset_Icc_self), fun _ _ ↦ by simp⟩
  | succ k ih =>
    have hp1 : 0 < p - 1 := by push_cast at hkp; linarith
    have hg_sub := continuousOn_riemannLiouvilleIntegral hp1 hAB.le hg
    have hhd : ∀ s ∈ Ioo A B, HasDerivAt (riemannLiouvilleIntegral p A g)
        (riemannLiouvilleIntegral (p - 1) A g s) s := fun s hs ↦ by
      refine (intervalIntegral.integral_hasDerivAt_right
        ((hg_sub.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        ((hg_sub.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hg_sub.continuousAt (Icc_mem_nhds hs.1 hs.2))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo,
        ← riemannLiouvilleIntegral_one,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral zero_lt_one hp1 hg
          (Ioo_subset_Icc_self hy), add_sub_cancel]
    have heq_deriv : EqOn (deriv (riemannLiouvilleIntegral p A g))
        (riemannLiouvilleIntegral (p - 1) A g) (Ioo A B) := fun s hs ↦ (hhd s hs).deriv
    obtain ⟨hcd_ih, hit_ih⟩ := ih (p := p - 1) (by push_cast at hkp; linarith)
    have hcd_succ : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (riemannLiouvilleIntegral p A g) (Ioo A B) :=
      (contDiffOn_succ_iff_deriv_of_isOpen (n := (k : ℕ∞ω)) isOpen_Ioo).mpr
        ⟨fun s hs ↦ (hhd s hs).differentiableAt.differentiableWithinAt,
          ⟨fun h ↦ by simp at h, hcd_ih.congr heq_deriv⟩⟩
    refine ⟨hcd_succ, fun s hs ↦ ?_⟩
    rw [iteratedDeriv_succ', (heq_deriv.iteratedDeriv_of_isOpen isOpen_Ioo k) hs, hit_ih s hs]
    congr 1; push_cast; ring

private lemma iteratedPsiDeriv_ceil_psiRLIntegral {α a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hα : 0 < α) (hab : a < b) (hψ : IsIncreasingC1On a b ψ) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    let m := Nat.ceil α
    let A := ψ a
    ∃ g₁ : ℝ → E, ContinuousOn g₁ (Icc A (ψ b)) ∧
      (∀ τ ∈ Icc a b, riemannLiouvilleIntegral 1 A g₁ (ψ τ) = f τ - f a) ∧
      ∀ τ ∈ Ioo a b,
        iteratedPsiDeriv m ψ (psiRiemannLiouvilleIntegral ψ α a f) τ =
          ((ψ τ - A) ^ (α - m) / Real.Gamma (α + 1 - m)) • f a +
            riemannLiouvilleIntegral (α + 1 - m) A g₁ (ψ τ) := by
  intro m A
  obtain ⟨Ψ, hΨ, heq⟩ := hψ.exists_isPsiScale_eqOn hab.le
  have hΨa : Ψ a = A := heq ⟨le_rfl, hab.le⟩
  have hΨb : Ψ b = ψ b := heq ⟨hab.le, le_rfl⟩
  have hAB : A < ψ b := sub_pos.mp (hψ.sub_pos hab)
  obtain ⟨hf₁_cont, hf₁_int⟩ := psiRiemannLiouvilleIntegral_one_psiDerivWithin hab hψ hf
  let g₁ := psiDerivWithin (Icc a b) ψ f ∘ IsPsiScale.invFun Ψ a b
  have hg₁_cont : ContinuousOn g₁ (Icc A (ψ b)) := by
    rw [← hΨa, ← hΨb]
    exact hf₁_cont.comp hΨ.continuousOn_invFun fun _ hu ↦ hΨ.invFun_mem_Icc hu
  have hg₁_int : ∀ τ ∈ Icc a b, riemannLiouvilleIntegral 1 A g₁ (ψ τ) = f τ - f a := fun τ hτ ↦ by
    rw [← hΨa, ← heq hτ, ← psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun
        hΨ hτ,
      psiRiemannLiouvilleIntegral_congr_scale (heq.mono (Icc_subset_Icc_right hτ.2))
        (eqOn_refl _ _),
      hf₁_int τ hτ]
  refine ⟨g₁, hg₁_cont, hg₁_int, fun τ hτ ↦ ?_⟩
  have hm_lt : (m : ℝ) < α + 1 := Nat.ceil_lt_add_one hα.le
  let H₁ : ℝ → E := fun s ↦ ((s - A) ^ α / Real.Gamma (α + 1)) • f a
  let H₂ : ℝ → E := riemannLiouvilleIntegral (α + 1) A g₁
  have hH_eq : EqOn (psiRiemannLiouvilleIntegral ψ α a f) ((H₁ + H₂) ∘ ψ) (Ioo a b) := fun y hy ↦ by
    have hy_cc : y ∈ Icc a b := Ioo_subset_Icc_self hy
    have hψy_cc : ψ y ∈ Icc A (ψ b) :=
      ⟨hψ.strictMonoOn.monotoneOn ⟨le_rfl, hab.le⟩ hy_cc hy.1.le,
        hψ.strictMonoOn.monotoneOn hy_cc ⟨hab.le, le_rfl⟩ hy.2.le⟩
    rw [← psiRiemannLiouvilleIntegral_congr_scale (heq.mono (Icc_subset_Icc_right hy_cc.2))
        (eqOn_refl f _),
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ hy_cc,
      hΨa, heq hy_cc,
      riemannLiouvilleIntegral_congr (g := (fun _ ↦ f a) + riemannLiouvilleIntegral 1 A g₁)
        fun u hu ↦ by
          have hu_cc : u ∈ Icc (Ψ a) (Ψ b) := by
            rw [hΨa, hΨb]; exact ⟨hu.1.le, hu.2.le.trans hψy_cc.2⟩
          have hint_u := hg₁_int _ (hΨ.invFun_mem_Icc hu_cc)
          rw [← heq (hΨ.invFun_mem_Icc hu_cc), hΨ.apply_invFun hu_cc] at hint_u
          dsimp only [Pi.add_apply, Function.comp_apply]; rw [hint_u, add_sub_cancel],
      riemannLiouvilleIntegral_add
        (ContinuousOn.riemannLiouvilleIntegrable hα continuousOn_const)
        (ContinuousOn.riemannLiouvilleIntegrable hα
          ((continuousOn_riemannLiouvilleIntegral zero_lt_one hAB.le hg₁_cont).mono
            (Icc_subset_Icc_right hψy_cc.2))),
      riemannLiouvilleIntegral_const hα hψy_cc.1 (f a),
      riemannLiouvilleIntegral_riemannLiouvilleIntegral hα zero_lt_one hg₁_cont hψy_cc]; rfl
  obtain ⟨hH₂_cd, hH₂_it⟩ := contDiffOn_and_iteratedDeriv_rlIntegral hAB hg₁_cont hm_lt
  have hH₁_cd : ContDiffOn ℝ m H₁ (Ioo A (ψ b)) :=
    ((((contDiffOn_id (s := Ioo A (ψ b))).sub contDiffOn_const).rpow_const_of_ne
      fun _ hs ↦ (sub_pos.mpr hs.1).ne').div_const _).smul contDiffOn_const |>.of_le le_top
  have hH12_cd : ContDiffOn ℝ m (H₁ + H₂) (Ioo A (ψ b)) := hH₁_cd.add hH₂_cd
  have hmaps_oo : MapsTo ψ (Ioo a b) (Ioo A (ψ b)) := fun y hy ↦
    ⟨hψ.strictMonoOn ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self hy) hy.1,
      hψ.strictMonoOn (Ioo_subset_Icc_self hy) ⟨hab.le, le_rfl⟩ hy.2⟩
  have hψτ_oo : ψ τ ∈ Ioo A (ψ b) := hmaps_oo hτ
  rw [eqOn_iteratedPsiDeriv_of_isOpen hH_eq isOpen_Ioo m hτ,
    iteratedPsiDeriv_comp isOpen_Ioo isOpen_Ioo hmaps_oo
      (fun y hy ↦ (hψ.hasDerivAt hy).differentiableAt)
      (fun y hy ↦ (hψ.deriv_pos hy).ne') hH12_cd hτ,
    Function.comp_apply,
    iteratedDeriv_add (hH₁_cd.contDiffAt (isOpen_Ioo.mem_nhds hψτ_oo))
      (hH₂_cd.contDiffAt (isOpen_Ioo.mem_nhds hψτ_oo)),
    iteratedDeriv_sub_rpow_div_gamma_smul (f a) hm_lt (ψ τ) hψτ_oo, hH₂_it (ψ τ) hψτ_oo]

/-- **Left-inverse theorem at non-integer orders on $(a, b]$**: on a real Banach space $E$, for
$\alpha > 0$ with $\alpha \neq \lceil \alpha \rceil_+$, $a < b$, `IsIncreasingC1On a b ψ`,
$f \in C^1([a, b]; E)$, and $t \in (a, b]$,
$({}^C D_{a^+}^{\alpha, \psi} (I_{a^+}^{\alpha, \psi} f))(t) = f(t)$. -/
theorem psiCaputoDeriv_psiRiemannLiouvilleIntegral_of_ne_ceil {α a b t : ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → E} (hα : 0 < α) (hne : α ≠ (Nat.ceil α : ℝ)) (hab : a < b)
    (hψ : IsIncreasingC1On a b ψ) (hf : ContDiffOn ℝ 1 f (Icc a b)) (ht : t ∈ Ioc a b) :
    psiCaputoDeriv α a ψ (psiRiemannLiouvilleIntegral ψ α a f) t = f t := by
  let m := Nat.ceil α
  let A := ψ a
  have hm_lt : α < (m : ℝ) := lt_of_le_of_ne (Nat.le_ceil α) hne
  have hm1 : (m : ℝ) - 1 < α := by have := Nat.ceil_lt_add_one hα.le; linarith
  obtain ⟨g₁, hg₁_cont, hg₁_int, hit_eq⟩ := iteratedPsiDeriv_ceil_psiRLIntegral hα hab hψ hf
  have ht_cc : t ∈ Icc a b := Ioc_subset_Icc_self ht
  have hψt_gt : A < ψ t := hψ.strictMonoOn ⟨le_rfl, hab.le⟩ ht_cc ht.1
  have hψt_cc : ψ t ∈ Icc A (ψ b) :=
    ⟨hψt_gt.le, hψ.strictMonoOn.monotoneOn ht_cc ⟨hab.le, le_rfl⟩ ht.2⟩
  let G : ℝ → E := fun u ↦ ((u - A) ^ (α - m) / Real.Gamma (α + 1 - m)) • f a +
    riemannLiouvilleIntegral (α + 1 - m) A g₁ u
  rw [psiCaputoDeriv_of_mem_Ioo hm1 hm_lt, psiCaputoDerivOrder_def,
    psiRiemannLiouvilleIntegral_congr (g := G ∘ ψ) fun τ hτ ↦
      hit_eq τ ⟨hτ.1, hτ.2.trans_le ht.2⟩,
    psiRiemannLiouvilleIntegral_comp ht_cc.1 (hψ.continuousOn.mono (Icc_subset_Icc_right ht.2))
      (fun _ hτ ↦
        (hψ.hasDerivAt ⟨hτ.1, hτ.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun _ hτ ↦ hψ.deriv_pos ⟨hτ.1, hτ.2.trans_le ht.2⟩)]
  have hma_pos : 0 < (m : ℝ) - α := sub_pos.mpr hm_lt
  have ham_gt : -1 < α - (m : ℝ) := by linarith
  have ham1_pos : 0 < α + 1 - (m : ℝ) := by linarith
  have hint_pow : RiemannLiouvilleIntegrable ((m : ℝ) - α) A
      (fun u ↦ ((u - A) ^ (α - m) / Real.Gamma (α + 1 - m)) • f a) (ψ t) :=
    ((riemannLiouvilleIntegrable_sub_rpow_smul hma_pos ham_gt hψt_gt (f a)).smul
      (Real.Gamma (α + 1 - m))⁻¹).congr_fun (fun _ _ ↦ by
      dsimp only [Pi.smul_apply]
      rw [div_eq_mul_inv, smul_smul, smul_smul, smul_smul]; congr 1; ring) measurableSet_Ioo
  have hint_rl : RiemannLiouvilleIntegrable ((m : ℝ) - α) A
      (riemannLiouvilleIntegral (α + 1 - m) A g₁) (ψ t) :=
    ContinuousOn.riemannLiouvilleIntegrable hma_pos
      ((continuousOn_riemannLiouvilleIntegral ham1_pos (sub_pos.mp (hψ.sub_pos hab)).le
        hg₁_cont).mono (Icc_subset_Icc_right hψt_cc.2))
  change riemannLiouvilleIntegral ((m : ℝ) - α) A
      ((fun u ↦ ((u - A) ^ (α - m) / Real.Gamma (α + 1 - m)) • f a) +
        riemannLiouvilleIntegral (α + 1 - m) A g₁) (ψ t) = f t
  rw [riemannLiouvilleIntegral_add hint_pow hint_rl,
    show (fun u : ℝ ↦ ((u - A) ^ (α - m) / Real.Gamma (α + 1 - m)) • f a) =
      (Real.Gamma (α + 1 - m))⁻¹ • fun u : ℝ ↦ (u - A) ^ (α - m) • f a from
      funext fun _ ↦ by simp [div_eq_mul_inv, smul_smul, mul_comm],
    riemannLiouvilleIntegral_const_smul,
    riemannLiouvilleIntegral_sub_rpow_smul hma_pos ham_gt hψt_gt (f a), smul_smul,
    show α - (m : ℝ) + 1 = α + 1 - (m : ℝ) by ring,
    show (m : ℝ) - α + (α - (m : ℝ)) + 1 = 1 by ring,
    show (m : ℝ) - α + (α - (m : ℝ)) = 0 by ring,
    Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
    inv_mul_cancel₀ (Real.Gamma_pos_of_pos ham1_pos).ne', one_smul,
    riemannLiouvilleIntegral_riemannLiouvilleIntegral hma_pos ham1_pos hg₁_cont hψt_cc,
    show (m : ℝ) - α + (α + 1 - (m : ℝ)) = 1 by ring, hg₁_int t ht_cc, add_sub_cancel]

/-- **$\psi$-Caputo left-inverse theorem**: on a real Banach space $E$, for all $\alpha > 0$,
$a < b$, `IsIncreasingC1On a b ψ`, $f \in C^1([a, b]; E)$, and $t \in (a, b)$,
$({}^C D_{a^+}^{\alpha, \psi} (I_{a^+}^{\alpha, \psi} f))(t) = f(t)$. -/
theorem psiCaputoDeriv_psiRiemannLiouvilleIntegral {α a b t : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hα : 0 < α) (hab : a < b) (hψ : IsIncreasingC1On a b ψ) (hf : ContDiffOn ℝ 1 f (Icc a b))
    (ht : t ∈ Ioo a b) :
    psiCaputoDeriv α a ψ (psiRiemannLiouvilleIntegral ψ α a f) t = f t := by
  rw [psiCaputoDeriv_def]
  split_ifs with hceil
  · obtain ⟨_, -, hg₁_int, hit_eq⟩ := iteratedPsiDeriv_ceil_psiRLIntegral hα hab hψ hf
    have hsub0 : α - (Nat.ceil α : ℝ) = 0 := sub_eq_zero.mpr hceil
    have hsub1 : α + 1 - (Nat.ceil α : ℝ) = 1 := by linarith
    have hit_t := hit_eq t ht
    rw [hsub0, hsub1] at hit_t
    rw [hit_t, Real.rpow_zero, Real.Gamma_one, div_one, one_smul,
      hg₁_int t (Ioo_subset_Icc_self ht), add_sub_cancel]
  · rw [← psiCaputoDeriv_of_mem_Ioo
      (by have := Nat.ceil_lt_add_one hα.le; linarith) (lt_of_le_of_ne (Nat.le_ceil α) hceil)]
    exact psiCaputoDeriv_psiRiemannLiouvilleIntegral_of_ne_ceil hα hceil hab hψ hf
      ⟨ht.1, ht.2.le⟩

/-- Sharpness of $t > a$ in `psiCaputoDeriv_psiRiemannLiouvilleIntegral`: at $t = 0$ with
$\alpha = 1 / 2$, $\psi = \mathrm{id}$, and $f \equiv 1$,
$({}^C D_{0^+}^{1/2, \mathrm{id}} I_{0^+}^{1/2, \mathrm{id}} 1)(0) = 0 \neq 1$. -/
theorem psiCaputoDeriv_psiRiemannLiouvilleIntegral_zero_half_ne :
    psiCaputoDeriv (1 / 2) 0 id (psiRiemannLiouvilleIntegral id (1 / 2) 0 (fun _ ↦ (1 : ℝ))) 0 =
      0 ∧
    psiCaputoDeriv (1 / 2) 0 id (psiRiemannLiouvilleIntegral id (1 / 2) 0 (fun _ ↦ (1 : ℝ))) 0 ≠
      (fun _ : ℝ ↦ (1 : ℝ)) 0 := by
  have h0 :
      psiCaputoDeriv (1 / 2) 0 id (psiRiemannLiouvilleIntegral id (1 / 2) 0 (fun _ ↦ (1 : ℝ))) 0 =
        0 := by
    rw [psiCaputoDeriv_of_mem_Ioo_zero_one (by norm_num) (by norm_num),
      psiRiemannLiouvilleIntegral_same]
  exact ⟨h0, by rw [h0]; exact zero_ne_one⟩

/-- **$\psi$-Taylor expansion with fractional integral remainder**: for $n \ge 1$, $a < b$,
$\psi \in C^n([a, b])$ with $\psi' > 0$ on $[a, b]$, $z \in C^n([a, b]; E)$, and $t \in [a, b]$,
$z(t) = \sum_{k=0}^{n - 1} \frac{(\psi(t) - \psi(a))^k}{k!}\,(\delta_{\psi, [a, b]}^k z)(a)
+ (I_{a^+}^{n, \psi} (\delta_{\psi, [a, b]}^n z))(t)$. -/
theorem eq_sum_psi_taylor_add_psiRiemannLiouvilleIntegral {n : ℕ} {a b t : ℝ} {ψ : ℝ → ℝ}
    {z : ℝ → E} (hn : 1 ≤ n) (hab : a < b) (hψ_cn : ContDiffOn ℝ n ψ (Icc a b))
    (hψ_pos : ∀ s ∈ Icc a b, 0 < derivWithin ψ (Icc a b) s) (hz : ContDiffOn ℝ n z (Icc a b))
    (ht : t ∈ Icc a b) :
    z t = (∑ k ∈ Finset.range n,
        ((ψ t - ψ a) ^ k / (k.factorial : ℝ)) • iteratedPsiDerivWithin k (Icc a b) ψ z a) +
      psiRiemannLiouvilleIntegral ψ (n : ℝ) a (iteratedPsiDerivWithin n (Icc a b) ψ z) t := by
  have hψ_c1 : IsIncreasingC1On a b ψ := ⟨hψ_cn.of_le (by exact_mod_cast hn), hψ_pos⟩
  have hstep : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ y ∈ Icc a b,
      z y = (∑ k ∈ Finset.range m,
          ((ψ y - ψ a) ^ k / (k.factorial : ℝ)) • iteratedPsiDerivWithin k (Icc a b) ψ z a) +
        psiRiemannLiouvilleIntegral ψ (m : ℝ) a (iteratedPsiDerivWithin m (Icc a b) ψ z) y := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ k ih =>
      intro y hy
      rcases k.eq_zero_or_pos with rfl | hk_pos
      · obtain ⟨_, hf₁_int⟩ := psiRiemannLiouvilleIntegral_one_psiDerivWithin hab hψ_c1
          (hz.of_le (by exact_mod_cast hmn))
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, one_smul, iteratedPsiDerivWithin_zero, zero_add,
          iteratedPsiDerivWithin_one]
        rw [hf₁_int y hy, add_sub_cancel]
      · obtain ⟨hwk1_cont, hwk1_int⟩ := psiRiemannLiouvilleIntegral_one_psiDerivWithin hab hψ_c1
          ((contDiffOn_iteratedPsiDerivWithin hab hψ_cn hψ_pos hz k (by omega)).of_le
            (by exact_mod_cast (by omega : 1 ≤ n - k)))
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        have hwk1_succ : ContinuousOn
            (iteratedPsiDerivWithin (k + 1) (Icc a b) ψ z) (Icc a b) := by
          simpa only [iteratedPsiDerivWithin_succ] using hwk1_cont
        have hconst_eq :
            psiRiemannLiouvilleIntegral ψ (k : ℝ) a
              (fun _ ↦ iteratedPsiDerivWithin k (Icc a b) ψ z a) y =
            ((ψ y - ψ a) ^ (k : ℝ) / Real.Gamma ((k : ℝ) + 1)) •
              iteratedPsiDerivWithin k (Icc a b) ψ z a := by
          simpa [div_eq_inv_mul] using
            psiRiemannLiouvilleIntegral_sub_rpow_of_nonneg hk_pos_r le_rfl hψ_c1 hy
              (iteratedPsiDerivWithin k (Icc a b) ψ z a)
        rw [ih hk_pos (by omega) y hy,
          psiRiemannLiouvilleIntegral_congr
            (g := fun u ↦ iteratedPsiDerivWithin k (Icc a b) ψ z a +
              psiRiemannLiouvilleIntegral ψ 1 a (iteratedPsiDerivWithin (k + 1) (Icc a b) ψ z) u)
            fun u hu ↦ by
              dsimp only
              rw [iteratedPsiDerivWithin_succ, hwk1_int u ⟨hu.1.le, hu.2.le.trans hy.2⟩,
                add_sub_cancel],
          psiRiemannLiouvilleIntegral_add
            (ContinuousOn.psiRiemannLiouvilleIntegrable hk_pos_r hψ_c1 continuousOn_const hy)
            (ContinuousOn.psiRiemannLiouvilleIntegrable hk_pos_r hψ_c1
              (continuousOn_psiRiemannLiouvilleIntegral zero_lt_one hψ_c1 hwk1_succ) hy),
          hconst_eq,
          psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral hk_pos_r zero_lt_one hψ_c1
            hwk1_succ hy,
          Real.rpow_natCast, Real.Gamma_nat_eq_factorial, Finset.sum_range_succ, ← Nat.cast_add_one,
          add_assoc]
  exact hstep n hn le_rfl t ht

/-- Homogeneous polynomial-in-$\psi$ kernel characterization on $C^n([a, b]; E)$. -/
theorem psiCaputoDeriv_eq_zero_iff_exists_psi_poly {n : ℕ} {α a b : ℝ} {ψ : ℝ → ℝ}
    {z : ℝ → E} (hn : 1 ≤ n) (hα1 : (n : ℝ) - 1 < α) (hα2 : α ≤ n) (hab : a < b)
    (hψ_cn : ContDiffOn ℝ n ψ (Icc a b))
    (hψ_pos : ∀ t ∈ Icc a b, 0 < derivWithin ψ (Icc a b) t)
    (hz : ContDiffOn ℝ n z (Icc a b)) :
    (∀ t ∈ Ioo a b, psiCaputoDeriv α a ψ z t = 0) ↔
      ∃ c : Fin n → E, ∀ t ∈ Icc a b, z t = ∑ k : Fin n, (ψ t - ψ a) ^ (k : ℕ) • c k := by
  have hψ_c1 : IsIncreasingC1On a b ψ := ⟨hψ_cn.of_le (by exact_mod_cast hn), hψ_pos⟩
  have hα_pos : 0 < α := lt_of_le_of_lt (sub_nonneg.mpr (by exact_mod_cast hn)) hα1
  have hceil : Nat.ceil α = n := by
    rw [Nat.ceil_eq_iff (by omega), Nat.cast_sub hn, Nat.cast_one]; exact ⟨hα1, hα2⟩
  let wn := iteratedPsiDerivWithin n (Icc a b) ψ z
  have hwn_cont : ContinuousOn wn (Icc a b) :=
    (contDiffOn_iteratedPsiDerivWithin hab hψ_cn hψ_pos hz n le_rfl).continuousOn
  constructor
  · intro hzero
    refine ⟨fun k ↦ ((k : ℕ).factorial : ℝ)⁻¹ •
        iteratedPsiDerivWithin (k : ℕ) (Icc a b) ψ z a, fun t ht ↦ ?_⟩
    have htaylor := eq_sum_psi_taylor_add_psiRiemannLiouvilleIntegral hn hab hψ_cn hψ_pos hz ht
    have hrem_zero : psiRiemannLiouvilleIntegral ψ (n : ℝ) a wn t = 0 := by
      rcases eq_or_lt_of_le hα2 with rfl | hlt
      · refine (psiRiemannLiouvilleIntegral_congr (g := 0) fun τ hτ ↦ ?_).trans
          (psiRiemannLiouvilleIntegral_zero ψ (n : ℝ) a t)
        have hτ_oo : τ ∈ Ioo a b := ⟨hτ.1, hτ.2.trans_le ht.2⟩
        dsimp only [wn]
        rw [← eqOn_iteratedPsiDeriv_iteratedPsiDerivWithin_Icc n a b ψ z hτ_oo,
          ← psiCaputoDeriv_natCast n a ψ z τ, hzero τ hτ_oo]; rfl
      · have hsem := psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral
          hα_pos (sub_pos.mpr hlt) hψ_c1 hwn_cont ht
        rw [show α + ((n : ℝ) - α) = (n : ℝ) by ring] at hsem
        rw [← hsem]
        refine (psiRiemannLiouvilleIntegral_congr (g := 0) fun τ hτ ↦ ?_).trans
          (psiRiemannLiouvilleIntegral_zero ψ α a t)
        have hτ_oo : τ ∈ Ioo a b := ⟨hτ.1, hτ.2.trans_le ht.2⟩
        have hc := hzero τ hτ_oo
        rw [psiCaputoDeriv_of_mem_Ioo hα1 hlt, psiCaputoDerivOrder_def] at hc
        rw [Pi.zero_apply, ← hc]; exact psiRiemannLiouvilleIntegral_congr fun s hs ↦
          (eqOn_iteratedPsiDeriv_iteratedPsiDerivWithin_Icc n a b ψ z
            ⟨hs.1, hs.2.trans hτ_oo.2⟩).symm
    rw [htaylor, hrem_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv, smul_smul]
  · rintro ⟨c, hc⟩ t ht
    let H : ℝ → E := fun u ↦ ∑ k : Fin n, (u - ψ a) ^ (k : ℕ) • c k
    have hH_smooth : ContDiff ℝ ⊤ H :=
      ContDiff.sum fun k _ ↦ ((contDiff_id.sub contDiff_const).pow (k : ℕ)).smul contDiff_const
    have hH_deriv_n : iteratedDeriv n H = 0 := by
      ext u
      have hit := iteratedDeriv_finset_sum (Finset.univ : Finset (Fin n))
        (n := n) (f := fun k w ↦ (w - ψ a) ^ (k : ℕ) • c k)
        (fun k _ ↦ ((contDiff_id.sub contDiff_const).pow (k : ℕ)).smul contDiff_const) u
      rw [show H = fun w ↦ ∑ k ∈ (Finset.univ : Finset (Fin n)),
            (w - ψ a) ^ (k : ℕ) • c k from rfl, hit, Pi.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [iteratedDeriv_sub_pow_smul_eq_zero (ψ a) (c k) k.isLt, Pi.zero_apply]
    have hz_eq_H : EqOn z (H ∘ ψ) (Ioo a b) := fun τ hτ ↦ hc τ (Ioo_subset_Icc_self hτ)
    have hit_z_zero : EqOn (iteratedPsiDeriv n ψ z) 0 (Ioo a b) := fun τ hτ ↦ by
      rw [eqOn_iteratedPsiDeriv_of_isOpen hz_eq_H isOpen_Ioo n hτ,
        iteratedPsiDeriv_comp isOpen_Ioo isOpen_univ (mapsTo_univ ψ _)
          (fun y hy ↦ (hψ_c1.hasDerivAt hy).differentiableAt)
          (fun y hy ↦ (hψ_c1.deriv_pos hy).ne') (hH_smooth.contDiffOn.of_le le_top) hτ,
        Function.comp_apply, hH_deriv_n, Pi.zero_apply, Pi.zero_apply]
    rw [psiCaputoDeriv_def, hceil]; split_ifs
    · exact hit_z_zero ht
    · rw [psiCaputoDerivOrder_def, psiRiemannLiouvilleIntegral_congr (g := 0) fun τ hτ ↦
        hit_z_zero ⟨hτ.1, hτ.2.trans ht.2⟩, psiRiemannLiouvilleIntegral_zero]

/-- **Almeida's polynomial-in-$\psi$ kernel characterization**: on a real Banach space $E$, for
$n \ge 1$, $n - 1 < \alpha \le n$, $a < b$, $\psi \in C^n([a, b])$ with $\psi' > 0$ on $[a, b]$,
and $x, y \in C^n([a, b]; E)$,
$({}^C D_{a^+}^{\alpha, \psi} x)(t) = ({}^C D_{a^+}^{\alpha, \psi} y)(t)$ for all $t \in (a, b)$
if and only if $x(t) = y(t) + \sum_{k=0}^{n - 1} (\psi(t) - \psi(a))^k c_k$ on $[a, b]$. -/
theorem psiCaputoDeriv_eq_iff_exists_psi_poly {n : ℕ} {α a b : ℝ} {ψ : ℝ → ℝ}
    {x y : ℝ → E} (hn : 1 ≤ n) (hα1 : (n : ℝ) - 1 < α) (hα2 : α ≤ n) (hab : a < b)
    (hψ_cn : ContDiffOn ℝ n ψ (Icc a b))
    (hψ_pos : ∀ t ∈ Icc a b, 0 < derivWithin ψ (Icc a b) t)
    (hx : ContDiffOn ℝ n x (Icc a b)) (hy : ContDiffOn ℝ n y (Icc a b)) :
    (∀ t ∈ Ioo a b, psiCaputoDeriv α a ψ x t = psiCaputoDeriv α a ψ y t) ↔
      ∃ c : Fin n → E, ∀ t ∈ Icc a b, x t = y t + ∑ k : Fin n, (ψ t - ψ a) ^ (k : ℕ) • c k := by
  have hψ_c1 : IsIncreasingC1On a b ψ := ⟨hψ_cn.of_le (by exact_mod_cast hn), hψ_pos⟩
  have hsub_cap : ∀ t ∈ Ioo a b,
      psiCaputoDeriv α a ψ (x - y) t = psiCaputoDeriv α a ψ x t - psiCaputoDeriv α a ψ y t := by
    intro t ht
    have hit_sub : ∀ τ ∈ Ioo a b,
        iteratedPsiDeriv n ψ (x - y) τ =
          iteratedPsiDeriv n ψ x τ - iteratedPsiDeriv n ψ y τ := fun τ hτ ↦ by
      rw [eqOn_iteratedPsiDeriv_iteratedPsiDerivWithin_Icc n a b ψ (x - y) hτ,
        eqOn_iteratedPsiDeriv_iteratedPsiDerivWithin_Icc n a b ψ x hτ,
        eqOn_iteratedPsiDeriv_iteratedPsiDerivWithin_Icc n a b ψ y hτ,
        eqOn_iteratedPsiDerivWithin_sub hab hψ_cn hψ_pos hx hy n le_rfl (Ioo_subset_Icc_self hτ),
        Pi.sub_apply]
    rcases eq_or_lt_of_le hα2 with rfl | hlt
    · rw [psiCaputoDeriv_natCast, psiCaputoDeriv_natCast, psiCaputoDeriv_natCast]
      exact hit_sub t ht
    · have hna_pos : 0 < (n : ℝ) - α := sub_pos.mpr hlt
      have hx_int : PsiRiemannLiouvilleIntegrable ψ ((n : ℝ) - α) a
          (iteratedPsiDeriv n ψ x) t :=
        PsiRiemannLiouvilleIntegrable.congr
          (ContinuousOn.psiRiemannLiouvilleIntegrable hna_pos hψ_c1
            (contDiffOn_iteratedPsiDerivWithin hab hψ_cn hψ_pos hx n le_rfl).continuousOn
            (Ioo_subset_Icc_self ht)) fun τ hτ ↦
            (eqOn_iteratedPsiDeriv_iteratedPsiDerivWithin_Icc n a b ψ x
              ⟨hτ.1, hτ.2.trans ht.2⟩).symm
      have hy_int : PsiRiemannLiouvilleIntegrable ψ ((n : ℝ) - α) a
          (iteratedPsiDeriv n ψ y) t :=
        PsiRiemannLiouvilleIntegrable.congr
          (ContinuousOn.psiRiemannLiouvilleIntegrable hna_pos hψ_c1
            (contDiffOn_iteratedPsiDerivWithin hab hψ_cn hψ_pos hy n le_rfl).continuousOn
            (Ioo_subset_Icc_self ht)) fun τ hτ ↦
            (eqOn_iteratedPsiDeriv_iteratedPsiDerivWithin_Icc n a b ψ y
              ⟨hτ.1, hτ.2.trans ht.2⟩).symm
      rw [psiCaputoDeriv_of_mem_Ioo hα1 hlt, psiCaputoDeriv_of_mem_Ioo hα1 hlt,
        psiCaputoDeriv_of_mem_Ioo hα1 hlt, psiCaputoDerivOrder_def, psiCaputoDerivOrder_def,
        psiCaputoDerivOrder_def,
        psiRiemannLiouvilleIntegral_congr
          (g := fun τ ↦ iteratedPsiDeriv n ψ x τ - iteratedPsiDeriv n ψ y τ)
          fun τ hτ ↦ hit_sub τ ⟨hτ.1, hτ.2.trans ht.2⟩]
      exact psiRiemannLiouvilleIntegral_sub hx_int hy_int
  have heq_iff : (∀ t ∈ Ioo a b, psiCaputoDeriv α a ψ x t = psiCaputoDeriv α a ψ y t) ↔
      ∀ t ∈ Ioo a b, psiCaputoDeriv α a ψ (x - y) t = 0 :=
    forall₂_congr fun t ht ↦ by rw [hsub_cap t ht, sub_eq_zero]
  have hxy : ContDiffOn ℝ n (x - y) (Icc a b) := hx.sub hy
  rw [heq_iff, psiCaputoDeriv_eq_zero_iff_exists_psi_poly hn hα1 hα2 hab hψ_cn hψ_pos hxy]
  exact exists_congr fun c ↦ forall₂_congr fun t _ ↦ by rw [Pi.sub_apply, sub_eq_iff_eq_add']

end PsiCaputoCalculus

end MeasureTheory
