module

public import PaperLib.Analysis.InnerProductSpace.PowerOrder
public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Operator Monotone Functions, Integral Closure, Hansen's Inequality, and Concavity

Foundational theory of operator monotone functions on subsets of the real line:

1. **Operator monotonicity predicate and stability**: universe-polymorphic predicate
   `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.{u} J f`, scalar monotonicity deduction
   `MonotoneOn f J`, domain restriction, nonnegative cone stability (`const`, `id`, `smul`,
   `add`), rational/power benchmarks (`-x⁻¹`, `-(x + s)⁻¹` for `s ≥ 0`, `x ^ p` and `-x ^ (-p)`
   for `p ∈ [0, 1]`), inversion duality (`(g x)⁻¹` and `g x⁻¹` for positive operator antitone
   `g`), and Bochner integral closure.
2. **Hansen's inequality**: for any operator monotone function
   $f \colon (0, \infty) \to [0, \infty)$, contraction $C \in \mathcal{B}(E, F)$ (`‖C‖ ≤ 1`),
   and self-adjoint operators $A \in \mathcal{B}(F)$, $B \in \mathcal{B}(E)$ with
   $\sigma_{\mathbb{R}}(A), \sigma_{\mathbb{R}}(B) \subseteq (0, \infty)$ satisfying
   $C^* A C \le B$, one has $C^* f(A) C \le f(B)$, proved via $2 \times 2$ unitary dilation on
   `WithLp 2 (E × F)` and uniform continuity on compact spectra.
3. **Scalar concavity, finite-dimensional transfer, matrix bridge, and counterexample**:
   deduction of `ConcaveOn ℝ (Set.Ioi 0) f` for nonnegative operator monotone functions on
   $(0, \infty)$, transfer of `IsOperatorMonotoneOn.{0}` to arbitrary finite-dimensional complex
   Hilbert spaces and `Matrix` continuous functional calculus
   (`PaperLib.Matrix.isOperatorMonotoneOn_le`,
   `PaperLib.Matrix.hansen_le_of_isOperatorMonotoneOn`), and the $2 \times 2$ counterexample
   refuting operator monotonicity of $x \mapsto x^2$.

## Main declarations

- `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn`,
  `PaperLib.ContinuousLinearMap.isOperatorMonotoneOn_def`,
  `PaperLib.ContinuousLinearMap.isOperatorMonotoneOn_iff`,
  `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.continuousOn`,
  `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.le`,
  `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.monotoneOn`.
- `PaperLib.ContinuousLinearMap.isOperatorMonotoneOn_const`,
  `PaperLib.ContinuousLinearMap.isOperatorMonotoneOn_id`,
  `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.mono`,
  `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.smul`,
  `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.add`,
  `PaperLib.ContinuousLinearMap.isOperatorMonotoneOn_neg_inv`,
  `PaperLib.ContinuousLinearMap.isOperatorMonotoneOn_neg_inv_add_const`,
  `PaperLib.ContinuousLinearMap.isOperatorMonotoneOn_rpow`,
  `PaperLib.ContinuousLinearMap.isOperatorMonotoneOn_neg_rpow_neg`,
  `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.inv_neg`,
  `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.comp_neg_inv`,
  `PaperLib.ContinuousLinearMap.isOperatorMonotoneOn_integral`.
- `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.hansen_le`,
  `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.concaveOn_Ioi`,
  `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn.cfc_le_of_finiteDimensional`,
  `PaperLib.ContinuousLinearMap.not_isOperatorMonotoneOn_sq`.
- `PaperLib.Matrix.isOperatorMonotoneOn_le`,
  `PaperLib.Matrix.hansen_le_of_isOperatorMonotoneOn`.

## References

* Yu Cao, Jianfeng Lu, *Tensorization of the strong data processing inequality for quantum
  chi-square divergences*, arXiv:1904.06562 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexOrder Topology ContinuousFunctionalCalculus ENNReal

namespace PaperLib

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

universe u v

/-! ### Operator monotone functions, cone stability, and benchmarks -/

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is **operator monotone** on a set
$J \subseteq \mathbb{R}$ (at Hilbert-space universe level `u`) if $f$ is continuous on $J$ and
satisfies $f(A) \le f(B)$ in the Loewner partial order whenever $A, B \in \mathcal{B}(E)$ are
self-adjoint bounded operators on a complex Hilbert space $E$ in `Type u` with
$\sigma_{\mathbb{R}}(A), \sigma_{\mathbb{R}}(B) \subseteq J$ and $A \le B$. -/
def IsOperatorMonotoneOn (J : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f J ∧
    ∀ ⦃E : Type u⦄ [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (A B : E →L[ℂ] E), IsSelfAdjoint A → IsSelfAdjoint B →
      spectrum ℝ A ⊆ J → spectrum ℝ B ⊆ J → A ≤ B → cfc f A ≤ cfc f B

/-- Explicit unfolding of `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn`. -/
theorem isOperatorMonotoneOn_def (J : Set ℝ) (f : ℝ → ℝ) :
    IsOperatorMonotoneOn.{u} J f ↔
      ContinuousOn f J ∧
        ∀ ⦃E : Type u⦄ [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
          (A B : E →L[ℂ] E), IsSelfAdjoint A → IsSelfAdjoint B →
          spectrum ℝ A ⊆ J → spectrum ℝ B ⊆ J → A ≤ B → cfc f A ≤ cfc f B :=
  Iff.rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsOperatorMonotoneOn` by continuity and
preservation of the Loewner order on self-adjoint operators with real spectra in `J`. -/
theorem isOperatorMonotoneOn_iff {J : Set ℝ} {f : ℝ → ℝ} :
    IsOperatorMonotoneOn.{u} J f ↔
      ContinuousOn f J ∧
        ∀ ⦃E : Type u⦄ [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
          (A B : E →L[ℂ] E), IsSelfAdjoint A → IsSelfAdjoint B →
          spectrum ℝ A ⊆ J → spectrum ℝ B ⊆ J → A ≤ B → cfc f A ≤ cfc f B :=
  Iff.rfl

/-- An operator monotone function on $J$ is continuous on $J$. -/
theorem IsOperatorMonotoneOn.continuousOn {J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} J f) : ContinuousOn f J :=
  hf.1

/-- Operator monotonicity applied to a pair of Loewner-ordered self-adjoint operators with
real spectra contained in $J$. -/
theorem IsOperatorMonotoneOn.le {J : Set ℝ} {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} J f)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J) (hAB : A ≤ B) :
    cfc f A ≤ cfc f B :=
  hf.2 A B hA hB hsA hsB hAB

private lemma re_inner_real_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (u v : E) : RCLike.re ⟪r • u, v⟫_ℂ = r * RCLike.re ⟪u, v⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r u, inner_smul_left]
  simp

private lemma spectrum_algebraMap_real_subset {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) :
    spectrum ℝ (algebraMap ℝ R r) ⊆ {r} := by
  intro x hx
  rw [spectrum.mem_iff] at hx
  rw [Set.mem_singleton_iff]
  by_contra hne
  apply hx
  rw [← map_sub]
  exact (IsUnit.mk0 (x - r) (sub_ne_zero.mpr hne)).map (algebraMap ℝ R)

private lemma cfc_algebraMap_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (f : ℝ → ℝ) (r : ℝ) :
    cfc f (algebraMap ℝ (E →L[ℂ] E) r) = algebraMap ℝ (E →L[ℂ] E) (f r) := by
  have hsub : spectrum ℝ (algebraMap ℝ (E →L[ℂ] E) r) ⊆ {r} := spectrum_algebraMap_real_subset r
  have heq : (spectrum ℝ (algebraMap ℝ (E →L[ℂ] E) r)).EqOn f (fun _ ↦ f r) :=
    fun _ hx ↦ congr_arg f (Set.mem_singleton_iff.mp (hsub hx))
  rw [cfc_congr heq, cfc_const (f r) _ (cfc_predicate_algebraMap r)]

/-- Every operator monotone function on $J \subseteq \mathbb{R}$ is monotone on $J$ in the
ordinary scalar sense. -/
theorem IsOperatorMonotoneOn.monotoneOn {J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} J f) : MonotoneOn f J := by
  intro x hx y hy hxy
  let E : Type u := PiLp 2 (fun _ : PUnit.{u + 1} ↦ ℂ)
  let e : E := WithLp.toLp 2 (fun _ : PUnit.{u + 1} ↦ (1 : ℂ))
  have he_re : RCLike.re ⟪e, e⟫_ℂ = 1 := by
    rw [PiLp.inner_apply]
    simp [e]
  let A : E →L[ℂ] E := algebraMap ℝ (E →L[ℂ] E) x
  let B : E →L[ℂ] E := algebraMap ℝ (E →L[ℂ] E) y
  have hA : IsSelfAdjoint A := cfc_predicate_algebraMap x
  have hB : IsSelfAdjoint B := cfc_predicate_algebraMap y
  have hsA : spectrum ℝ A ⊆ J :=
    (spectrum_algebraMap_real_subset x).trans (Set.singleton_subset_iff.mpr hx)
  have hsB : spectrum ℝ B ⊆ J :=
    (spectrum_algebraMap_real_subset y).trans (Set.singleton_subset_iff.mpr hy)
  have hAB : A ≤ B := by
    rw [le_iff_re_inner_le hA hB]
    intro z
    simp only [A, B, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      re_inner_real_smul_left]
    exact mul_le_mul_of_nonneg_right hxy (by rw [inner_self_eq_norm_sq]; positivity)
  have hle := hf.le hA hB hsA hsB hAB
  rw [cfc_algebraMap_real, cfc_algebraMap_real] at hle
  have hpair := (le_iff_re_inner_le (cfc_predicate_algebraMap (f x))
    (cfc_predicate_algebraMap (f y))).mp hle e
  simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    re_inner_real_smul_left, he_re, mul_one] at hpair
  exact hpair

/-- Every constant function $x \mapsto c$ is operator monotone on any set $J \subseteq \mathbb{R}$.
-/
theorem isOperatorMonotoneOn_const (J : Set ℝ) (c : ℝ) :
    IsOperatorMonotoneOn.{u} J (fun _ ↦ c) :=
  ⟨continuousOn_const, fun _ _ _ _ A B hA hB _ _ _ ↦ by
    rw [cfc_const c A hA, cfc_const c B hB]⟩

/-- The identity function $x \mapsto x$ is operator monotone on any set $J \subseteq \mathbb{R}$. -/
theorem isOperatorMonotoneOn_id (J : Set ℝ) :
    IsOperatorMonotoneOn.{u} J (fun x ↦ x) :=
  ⟨continuousOn_id, fun _ _ _ _ A B hA hB _ _ hAB ↦ by
    rwa [cfc_id' ℝ A hA, cfc_id' ℝ B hB]⟩

/-- Operator monotonicity is preserved under restriction to a smaller domain $J_1 \subseteq J_2$. -/
theorem IsOperatorMonotoneOn.mono {J₁ J₂ : Set ℝ} {f : ℝ → ℝ} (h : J₁ ⊆ J₂)
    (hf : IsOperatorMonotoneOn.{u} J₂ f) : IsOperatorMonotoneOn.{u} J₁ f :=
  ⟨hf.1.mono h, fun _ _ _ _ A B hA hB hsA hsB hAB ↦
    hf.2 A B hA hB (hsA.trans h) (hsB.trans h) hAB⟩

/-- Nonnegative real scalar multiples of operator monotone functions are operator monotone. -/
theorem IsOperatorMonotoneOn.smul {J : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsOperatorMonotoneOn.{u} J f) : IsOperatorMonotoneOn.{u} J (c • f) := by
  rcases eq_or_lt_of_le hc with rfl | _
  · have h0 : (0 : ℝ) • f = fun _ ↦ 0 := by ext; simp
    rw [h0]
    exact isOperatorMonotoneOn_const.{u} J 0
  · refine ⟨hf.1.const_smul c, fun E _ _ _ A B hA hB hsA hsB hAB ↦ ?_⟩
    change cfc (fun x ↦ c • f x) A ≤ cfc (fun x ↦ c • f x) B
    rw [cfc_smul c f A (hf.1.mono hsA), cfc_smul c f B (hf.1.mono hsB)]
    exact real_smul_le_real_smul hc (hf.2 A B hA hB hsA hsB hAB)

/-- Pointwise sums of operator monotone functions on any set $J \subseteq \mathbb{R}$ are operator
monotone. -/
theorem IsOperatorMonotoneOn.add {J : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} J f) (hg : IsOperatorMonotoneOn.{u} J g) :
    IsOperatorMonotoneOn.{u} J (f + g) := by
  refine ⟨hf.1.add hg.1, fun E _ _ _ A B hA hB hsA hsB hAB ↦ ?_⟩
  change cfc (fun x ↦ f x + g x) A ≤ cfc (fun x ↦ f x + g x) B
  rw [cfc_add (a := A) f g (hf.1.mono hsA) (hg.1.mono hsA),
    cfc_add (a := B) f g (hf.1.mono hsB) (hg.1.mono hsB)]
  exact add_le_add (hf.2 A B hA hB hsA hsB hAB) (hg.2 A B hA hB hsA hsB hAB)

/-- The negated reciprocal $x \mapsto -x^{-1}$ is operator monotone on $(0, \infty)$. -/
theorem isOperatorMonotoneOn_neg_inv :
    IsOperatorMonotoneOn.{u} (Set.Ioi 0) (fun x : ℝ ↦ -x⁻¹) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ -x⁻¹) (Set.Ioi 0) :=
    (continuousOn_inv₀.mono fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦
      Set.mem_compl_singleton_iff.mpr hx.ne').neg
  refine ⟨hcont, fun E _ _ _ A B hA hB hsA hsB hAB ↦ ?_⟩
  have hAsp : IsStrictlyPositive A :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA).mpr hsA
  have hBsp : IsStrictlyPositive B :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hB).mpr hsB
  rw [cfc_neg (fun x : ℝ ↦ x⁻¹) A, cfc_neg (fun x : ℝ ↦ x⁻¹) B,
    cfc_ringInverse_id A hAsp.isUnit hA, cfc_ringInverse_id B hBsp.isUnit hB]
  exact neg_le_neg (ringInverse_le_ringInverse hAsp hAB)

private lemma spectrum_add_smul_one_eq_image {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A : E →L[ℂ] E} (s : ℝ) :
    spectrum ℝ (A + s • (1 : E →L[ℂ] E)) = (· + s) '' spectrum ℝ A := by
  ext y
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_image]
  constructor
  · intro hy
    refine ⟨y - s, fun hu ↦ hy ?_, by ring⟩
    convert hu using 1
    ext x
    simp only [sub_apply, smul_apply, one_apply_eq_self, add_apply]
    module
  · rintro ⟨x, hx, rfl⟩ hu
    apply hx
    convert hu using 1
    ext z
    simp only [sub_apply, smul_apply, one_apply_eq_self, add_apply]
    module

private lemma cfc_comp_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (s : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ (A + s • (1 : E →L[ℂ] E)))) :
    cfc f (A + s • (1 : E →L[ℂ] E)) = cfc (fun x ↦ f (x + s)) A := by
  have hcont_add : ContinuousOn (fun x : ℝ ↦ x + s) (spectrum ℝ A) := by fun_prop
  have hA_eq : A + s • (1 : E →L[ℂ] E) = cfc (fun x : ℝ ↦ x + s) A := by
    rw [cfc_add_const s (fun x : ℝ ↦ x) A continuousOn_id hA, cfc_id' ℝ A hA,
      Algebra.algebraMap_eq_smul_one]
  have hspec : (fun x : ℝ ↦ x + s) '' spectrum ℝ A = spectrum ℝ (A + s • (1 : E →L[ℂ] E)) :=
    (spectrum_add_smul_one_eq_image s).symm
  rw [hA_eq, ← cfc_comp' f (fun x : ℝ ↦ x + s) A (hspec ▸ hf) hcont_add hA]

/-- For every $s \ge 0$, the shifted resolvent $x \mapsto -(x + s)^{-1}$ is operator monotone on
$(0, \infty)$. -/
theorem isOperatorMonotoneOn_neg_inv_add_const {s : ℝ} (hs : 0 ≤ s) :
    IsOperatorMonotoneOn.{u} (Set.Ioi 0) (fun x : ℝ ↦ -(x + s)⁻¹) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ -(x + s)⁻¹) (Set.Ioi 0) :=
    ((continuousOn_id.add continuousOn_const).inv₀ fun x hx ↦
      (add_pos_of_pos_of_nonneg hx hs).ne').neg
  refine ⟨hcont, fun E _ _ _ A B hA hB hsA hsB hAB ↦ ?_⟩
  have hAs_sa : IsSelfAdjoint (A + s • (1 : E →L[ℂ] E)) :=
    hA.add ((IsSelfAdjoint.all s).smul (IsSelfAdjoint.one _))
  have hBs_sa : IsSelfAdjoint (B + s • (1 : E →L[ℂ] E)) :=
    hB.add ((IsSelfAdjoint.all s).smul (IsSelfAdjoint.one _))
  have hsAs : spectrum ℝ (A + s • (1 : E →L[ℂ] E)) ⊆ Set.Ioi 0 := by
    rw [spectrum_add_smul_one_eq_image s]
    rintro _ ⟨x, hx, rfl⟩
    exact add_pos_of_pos_of_nonneg (hsA hx) hs
  have hsBs : spectrum ℝ (B + s • (1 : E →L[ℂ] E)) ⊆ Set.Ioi 0 := by
    rw [spectrum_add_smul_one_eq_image s]
    rintro _ ⟨x, hx, rfl⟩
    exact add_pos_of_pos_of_nonneg (hsB hx) hs
  have hle : A + s • (1 : E →L[ℂ] E) ≤ B + s • (1 : E →L[ℂ] E) :=
    add_le_add_left hAB _
  have hmono := isOperatorMonotoneOn_neg_inv.{u}.le hAs_sa hBs_sa hsAs hsBs hle
  rwa [cfc_comp_add_const hA s (isOperatorMonotoneOn_neg_inv.{u}.continuousOn.mono hsAs),
    cfc_comp_add_const hB s (isOperatorMonotoneOn_neg_inv.{u}.continuousOn.mono hsBs)] at hmono

/-- By the Löwner–Heinz theorem, $x \mapsto x^p$ is operator monotone on $[0, \infty)$ for every
$p \in [0, 1]$. -/
theorem isOperatorMonotoneOn_rpow {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsOperatorMonotoneOn.{u} (Set.Ici 0) (fun x : ℝ ↦ x ^ p) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp.1
  refine ⟨hcont, fun E _ _ _ A B hA hB hsA hsB hAB ↦ ?_⟩
  have hA0 : 0 ≤ A := (StarOrderedRing.nonneg_iff_spectrum_nonneg A hA).mpr fun x hx ↦ hsA hx
  have hB0 : 0 ≤ B := (StarOrderedRing.nonneg_iff_spectrum_nonneg B hB).mpr fun x hx ↦ hsB hx
  rw [← CFC.rpow_eq_cfc_real hA0, ← CFC.rpow_eq_cfc_real hB0]
  exact rpow_le_rpow_of_mem_Icc_zero_one hp hAB

/-- For every $p \in [0, 1]$, $x \mapsto -x^{-p}$ is operator monotone on $(0, \infty)$. -/
theorem isOperatorMonotoneOn_neg_rpow_neg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsOperatorMonotoneOn.{u} (Set.Ioi 0) (fun x : ℝ ↦ -(x ^ (-p))) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ -(x ^ (-p))) (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').neg
  refine ⟨hcont, fun E _ _ _ A B hA hB hsA hsB hAB ↦ ?_⟩
  have hAsp : IsStrictlyPositive A :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA).mpr hsA
  have hBsp : IsStrictlyPositive B :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hB).mpr hsB
  rw [cfc_neg (fun x : ℝ ↦ x ^ (-p)) A, cfc_neg (fun x : ℝ ↦ x ^ (-p)) B,
    ← CFC.rpow_eq_cfc_real hAsp.nonneg, ← CFC.rpow_eq_cfc_real hBsp.nonneg]
  exact neg_le_neg (rpow_le_rpow_of_mem_Icc_neg_one_zero ⟨neg_le_neg hp.2, neg_nonpos.mpr hp.1⟩
    hAsp hAB)

/-- If $-g$ is operator monotone on $J \subseteq \mathbb{R}$ and $g > 0$ on $J$, then
$x \mapsto (g(x))^{-1}$ is operator monotone on $J$. -/
theorem IsOperatorMonotoneOn.inv_neg {J : Set ℝ} {g : ℝ → ℝ}
    (hg : IsOperatorMonotoneOn.{u} J (-g)) (hg_pos : ∀ x ∈ J, 0 < g x) :
    IsOperatorMonotoneOn.{u} J (fun x ↦ (g x)⁻¹) := by
  have hcont_g : ContinuousOn g J := by simpa using hg.1.neg
  have hcont_inv : ContinuousOn (fun x ↦ (g x)⁻¹) J :=
    hcont_g.inv₀ fun x hx ↦ (hg_pos x hx).ne'
  refine ⟨hcont_inv, fun E _ _ _ A B hA hB hsA hsB hAB ↦ ?_⟩
  have hle_neg := hg.le hA hB hsA hsB hAB
  have hcontA : ContinuousOn g (spectrum ℝ A) := hcont_g.mono hsA
  have hcontB : ContinuousOn g (spectrum ℝ B) := hcont_g.mono hsB
  have hgBA : cfc g B ≤ cfc g A := by
    have h1 : cfc (-g) A = -cfc g A := cfc_neg g A
    have h2 : cfc (-g) B = -cfc g B := cfc_neg g B
    exact neg_le_neg_iff.mp (by simpa only [h1, h2] using hle_neg)
  have hgB_sp : IsStrictlyPositive (cfc g B) := by
    rw [cfc_isStrictlyPositive_iff g B hcontB hB]
    exact fun x hx ↦ hg_pos x (hsB hx)
  rw [cfc_inv g A (fun x hx ↦ (hg_pos x (hsA hx)).ne') hcontA hA,
    cfc_inv g B (fun x hx ↦ (hg_pos x (hsB hx)).ne') hcontB hB]
  exact ringInverse_le_ringInverse hgB_sp hgBA

/-- If $-g$ is operator monotone on $(0, \infty)$, then $x \mapsto g(x^{-1})$ is operator monotone
on $(0, \infty)$. -/
theorem IsOperatorMonotoneOn.comp_neg_inv {g : ℝ → ℝ}
    (hg : IsOperatorMonotoneOn.{u} (Set.Ioi 0) (-g)) :
    IsOperatorMonotoneOn.{u} (Set.Ioi 0) (fun x ↦ g x⁻¹) := by
  have hcont_g : ContinuousOn g (Set.Ioi 0) := by simpa using hg.1.neg
  have hinv_maps : Set.MapsTo (·⁻¹ : ℝ → ℝ) (Set.Ioi 0) (Set.Ioi 0) := fun _ hx ↦ inv_pos.mpr hx
  have hcont_inv_Ioi : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi 0) :=
    continuousOn_inv₀.mono fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦
      Set.mem_compl_singleton_iff.mpr hx.ne'
  have hcont_comp : ContinuousOn (fun x ↦ g x⁻¹) (Set.Ioi 0) :=
    hcont_g.comp hcont_inv_Ioi hinv_maps
  refine ⟨hcont_comp, fun E _ _ _ A B hA hB hsA hsB hAB ↦ ?_⟩
  have hAsp : IsStrictlyPositive A :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA).mpr hsA
  have hBsp : IsStrictlyPositive B :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hB).mpr hsB
  have hinv_le : Ring.inverse B ≤ Ring.inverse A := ringInverse_le_ringInverse hAsp hAB
  have hinvA : cfc (fun x : ℝ ↦ x⁻¹) A = Ring.inverse A := cfc_ringInverse_id A hAsp.isUnit hA
  have hinvB : cfc (fun x : ℝ ↦ x⁻¹) B = Ring.inverse B := cfc_ringInverse_id B hBsp.isUnit hB
  have hcontA : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ A) := hcont_inv_Ioi.mono hsA
  have hcontB : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ B) := hcont_inv_Ioi.mono hsB
  have himgA : spectrum ℝ (Ring.inverse A) = (fun x : ℝ ↦ x⁻¹) '' spectrum ℝ A := by
    have hsp : spectrum ℝ (cfc (fun x : ℝ ↦ x⁻¹) A) = (fun x : ℝ ↦ x⁻¹) '' spectrum ℝ A :=
      cfc_map_spectrum (fun x : ℝ ↦ x⁻¹) A hA hcontA
    rwa [hinvA] at hsp
  have himgB : spectrum ℝ (Ring.inverse B) = (fun x : ℝ ↦ x⁻¹) '' spectrum ℝ B := by
    have hsp : spectrum ℝ (cfc (fun x : ℝ ↦ x⁻¹) B) = (fun x : ℝ ↦ x⁻¹) '' spectrum ℝ B :=
      cfc_map_spectrum (fun x : ℝ ↦ x⁻¹) B hB hcontB
    rwa [hinvB] at hsp
  have hspAinv : spectrum ℝ (Ring.inverse A) ⊆ Set.Ioi 0 := by
    rw [himgA]
    rintro _ ⟨x, hx, rfl⟩
    exact inv_pos.mpr (hsA hx)
  have hspBinv : spectrum ℝ (Ring.inverse B) ⊆ Set.Ioi 0 := by
    rw [himgB]
    rintro _ ⟨x, hx, rfl⟩
    exact inv_pos.mpr (hsB hx)
  have hAinv_sa : IsSelfAdjoint (Ring.inverse A) := hAsp.ringInverse.isSelfAdjoint
  have hBinv_sa : IsSelfAdjoint (Ring.inverse B) := hBsp.ringInverse.isSelfAdjoint
  have hle_neg := hg.le hBinv_sa hAinv_sa hspBinv hspAinv hinv_le
  have hle_g : cfc g (Ring.inverse A) ≤ cfc g (Ring.inverse B) := by
    have h1 : cfc (-g) (Ring.inverse B) = -cfc g (Ring.inverse B) := cfc_neg g _
    have h2 : cfc (-g) (Ring.inverse A) = -cfc g (Ring.inverse A) := cfc_neg g _
    exact neg_le_neg_iff.mp (by simpa only [h1, h2] using hle_neg)
  have hcompA : cfc (fun x ↦ g x⁻¹) A = cfc g (Ring.inverse A) := by
    rw [cfc_comp' g (fun x : ℝ ↦ x⁻¹) A (himgA ▸ hcont_g.mono hspAinv) hcontA hA, hinvA]
  have hcompB : cfc (fun x ↦ g x⁻¹) B = cfc g (Ring.inverse B) := by
    rw [cfc_comp' g (fun x : ℝ ↦ x⁻¹) B (himgB ▸ hcont_g.mono hspBinv) hcontB hB, hinvB]
  rwa [hcompA, hcompB]

private def reInnerCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ξ : E) :
    (E →L[ℂ] E) →L[ℝ] ℝ where
  toFun T := RCLike.re ⟪T ξ, ξ⟫_ℂ
  map_add' T₁ T₂ := by simp [add_apply, inner_add_left]
  map_smul' r T := by
    change RCLike.re ⟪(r • T) ξ, ξ⟫_ℂ = r • RCLike.re ⟪T ξ, ξ⟫_ℂ
    rw [smul_apply, re_inner_real_smul_left, smul_eq_mul]
  cont := (RCLike.continuous_re.comp
    ((ContinuousLinearMap.apply ℂ E ξ).continuous.inner continuous_const))

private def cfcHomCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) : C(spectrum ℝ A, ℝ) →L[ℝ] (E →L[ℂ] E) where
  toLinearMap := (cfcHom hA).toLinearMap
  cont := cfcHom_continuous hA

private lemma cfc_integral_eq_integral_cfc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {J : Set ℝ} (hsA : spectrum ℝ A ⊆ J)
    {g : α → ℝ → ℝ} (hcont_each : ∀ a, ContinuousOn (g a) J)
    (hcont_int : ContinuousOn (fun x ↦ ∫ a, g a x ∂μ) J)
    (hmeas : AEStronglyMeasurable
      (fun a ↦ (⟨fun x : spectrum ℝ A ↦ g a x.val, ((hcont_each a).mono hsA).domRestrict⟩ :
        C(spectrum ℝ A, ℝ))) μ)
    (hbdd : ∃ b : α → ℝ, Integrable b μ ∧ ∀ᵐ a ∂μ, ∀ x ∈ spectrum ℝ A, |g a x| ≤ b a)
    (ξ : E) :
    RCLike.re ⟪cfc (fun x ↦ ∫ a, g a x ∂μ) A ξ, ξ⟫_ℂ =
      ∫ a, RCLike.re ⟪cfc (g a) A ξ, ξ⟫_ℂ ∂μ := by
  let G : α → C(spectrum ℝ A, ℝ) :=
    fun a ↦ ⟨fun x : spectrum ℝ A ↦ g a x.val, ((hcont_each a).mono hsA).domRestrict⟩
  obtain ⟨b, hb_int, hgb⟩ := hbdd
  obtain ⟨x₀, hx₀⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA
  have hG_int : Integrable G μ := by
    refine Integrable.mono' hb_int hmeas ?_
    filter_upwards [hgb] with a ha
    have hb0 : 0 ≤ b a := (abs_nonneg _).trans (ha x₀ hx₀)
    rw [ContinuousMap.norm_le _ hb0]
    intro x
    exact ha x.val x.property
  let F : C(spectrum ℝ A, ℝ) :=
    ⟨fun x : spectrum ℝ A ↦ ∫ a, g a x.val ∂μ, (hcont_int.mono hsA).domRestrict⟩
  have hInt_G : ∫ a, G a ∂μ = F := by
    ext x
    change (ContinuousMap.evalCLM ℝ x) (∫ a, G a ∂μ) = ∫ a, g a x.val ∂μ
    rw [← ContinuousLinearMap.integral_comp_comm (ContinuousMap.evalCLM ℝ x) hG_int]
    rfl
  have hcfc_F : cfc (fun x ↦ ∫ a, g a x ∂μ) A = cfcHomCLM hA F :=
    cfc_apply (fun x ↦ ∫ a, g a x ∂μ) A hA (hcont_int.mono hsA)
  have hcfc_G (a : α) : cfc (g a) A = cfcHomCLM hA (G a) :=
    cfc_apply (g a) A hA ((hcont_each a).mono hsA)
  change (reInnerCLM ξ) (cfc (fun x ↦ ∫ a, g a x ∂μ) A) = ∫ a, (reInnerCLM ξ) (cfc (g a) A) ∂μ
  have hint_op : Integrable (fun a ↦ cfcHomCLM hA (G a)) μ := (cfcHomCLM hA).integrable_comp hG_int
  rw [hcfc_F, ← hInt_G, ← ContinuousLinearMap.integral_comp_comm (cfcHomCLM hA) hG_int,
    ← ContinuousLinearMap.integral_comp_comm (reInnerCLM ξ) hint_op]
  refine integral_congr_ae (ae_of_all μ fun a ↦ ?_)
  dsimp only
  rw [hcfc_G a]

/-- Bochner integral closure of operator monotonicity: if `g a` is continuous on `J` for all `a`
and operator monotone on `J` for `μ`-a.e. `a`, `fun x ↦ ∫ a, g a x ∂μ` is continuous on `J`, and
on every compact `K ⊆ J` the family `a ↦ (g a)|_K` is measurable in `C(K, ℝ)` with an integrable
uniform bound, then `fun x ↦ ∫ a, g a x ∂μ` is operator monotone on `J`. -/
theorem isOperatorMonotoneOn_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {J : Set ℝ} {g : α → ℝ → ℝ}
    (hcont_each : ∀ a, ContinuousOn (g a) J)
    (hg : ∀ᵐ a ∂μ, IsOperatorMonotoneOn.{u} J (g a))
    (hcont_int : ContinuousOn (fun x ↦ ∫ a, g a x ∂μ) J)
    (hmeas : ∀ ⦃K : Set ℝ⦄ [CompactSpace K] (hKJ : K ⊆ J),
      AEStronglyMeasurable
        (fun a ↦ (⟨fun x : K ↦ g a x.val, ((hcont_each a).mono hKJ).domRestrict⟩ : C(K, ℝ))) μ)
    (hbdd : ∀ ⦃K : Set ℝ⦄, IsCompact K → K ⊆ J →
      ∃ b : α → ℝ, Integrable b μ ∧ ∀ᵐ a ∂μ, ∀ x ∈ K, |g a x| ≤ b a) :
    IsOperatorMonotoneOn.{u} J (fun x ↦ ∫ a, g a x ∂μ) := by
  refine ⟨hcont_int, fun E _ _ _ A B hA hB hsA hsB hAB ↦ ?_⟩
  obtain hE | hE := subsingleton_or_nontrivial E
  · exact le_of_eq (Subsingleton.elim _ _)
  · have hKA : IsCompact (spectrum ℝ A) := ContinuousFunctionalCalculus.isCompact_spectrum A
    have hKB : IsCompact (spectrum ℝ B) := ContinuousFunctionalCalculus.isCompact_spectrum B
    have hSA_sa : IsSelfAdjoint (cfc (fun x ↦ ∫ a, g a x ∂μ) A) := cfc_predicate _ _
    have hSB_sa : IsSelfAdjoint (cfc (fun x ↦ ∫ a, g a x ∂μ) B) := cfc_predicate _ _
    rw [le_iff_re_inner_le hSA_sa hSB_sa]
    intro ξ
    rw [cfc_integral_eq_integral_cfc μ hA hsA hcont_each hcont_int (hmeas hsA) (hbdd hKA hsA) ξ,
      cfc_integral_eq_integral_cfc μ hB hsB hcont_each hcont_int (hmeas hsB) (hbdd hKB hsB) ξ]
    have hG_A_int : Integrable (fun a ↦ RCLike.re ⟪cfc (g a) A ξ, ξ⟫_ℂ) μ := by
      let GA : α → C(spectrum ℝ A, ℝ) :=
        fun a ↦ ⟨fun x : spectrum ℝ A ↦ g a x.val, ((hcont_each a).mono hsA).domRestrict⟩
      have hG_int : Integrable GA μ := by
        obtain ⟨b, hb_int, hgb⟩ := hbdd hKA hsA
        obtain ⟨x₀, hx₀⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA
        refine Integrable.mono' hb_int (hmeas hsA) ?_
        filter_upwards [hgb] with a ha
        rw [ContinuousMap.norm_le _ ((abs_nonneg _).trans (ha x₀ hx₀))]
        intro x
        exact ha x.val x.property
      have hcfc_GA (a : α) : cfc (g a) A = cfcHomCLM hA (GA a) :=
        cfc_apply (g a) A hA ((hcont_each a).mono hsA)
      have := (reInnerCLM ξ).integrable_comp ((cfcHomCLM hA).integrable_comp hG_int)
      refine this.congr (ae_of_all μ fun a ↦ ?_)
      change (reInnerCLM ξ) (cfcHomCLM hA (GA a)) = (reInnerCLM ξ) (cfc (g a) A)
      rw [hcfc_GA a]
    have hG_B_int : Integrable (fun a ↦ RCLike.re ⟪cfc (g a) B ξ, ξ⟫_ℂ) μ := by
      let GB : α → C(spectrum ℝ B, ℝ) :=
        fun a ↦ ⟨fun x : spectrum ℝ B ↦ g a x.val, ((hcont_each a).mono hsB).domRestrict⟩
      have hG_int : Integrable GB μ := by
        obtain ⟨b, hb_int, hgb⟩ := hbdd hKB hsB
        obtain ⟨x₀, hx₀⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) B hB
        refine Integrable.mono' hb_int (hmeas hsB) ?_
        filter_upwards [hgb] with a ha
        rw [ContinuousMap.norm_le _ ((abs_nonneg _).trans (ha x₀ hx₀))]
        intro x
        exact ha x.val x.property
      have hcfc_GB (a : α) : cfc (g a) B = cfcHomCLM hB (GB a) :=
        cfc_apply (g a) B hB ((hcont_each a).mono hsB)
      have := (reInnerCLM ξ).integrable_comp ((cfcHomCLM hB).integrable_comp hG_int)
      refine this.congr (ae_of_all μ fun a ↦ ?_)
      change (reInnerCLM ξ) (cfcHomCLM hB (GB a)) = (reInnerCLM ξ) (cfc (g a) B)
      rw [hcfc_GB a]
    refine integral_mono_ae hG_A_int hG_B_int ?_
    filter_upwards [hg] with a ha
    exact (le_iff_re_inner_le (cfc_predicate (g a) A) (cfc_predicate (g a) B)).mp
      (ha.le hA hB hsA hsB hAB) ξ

/-! ### Hansen's inequality via 2×2 unitary dilation -/

section Hansen

private lemma comp_cfc_real_eq_cfc_comp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (X : E →L[ℂ] F) {a : E →L[ℂ] E} {b : F →L[ℂ] F}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : X ∘L a = b ∘L X) (f : ℝ → ℝ)
    (hfa : ContinuousOn f (spectrum ℝ a)) (hfb : ContinuousOn f (spectrum ℝ b)) :
    X ∘L cfc f a = cfc f b ∘L X := by
  have h_star : X ∘L star a = star b ∘L X := by rwa [ha.star_eq, hb.star_eq]
  have hfaC : ContinuousOn (fun z : ℂ ↦ (f z.re : ℂ)) (spectrum ℂ a) :=
    Complex.continuous_ofReal.comp_continuousOn <|
      hfa.comp Complex.continuous_re.continuousOn fun z hz ↦
        ha.spectrumRestricts.image ▸ Set.mem_image_of_mem Complex.reCLM hz
  have hfbC : ContinuousOn (fun z : ℂ ↦ (f z.re : ℂ)) (spectrum ℂ b) :=
    Complex.continuous_ofReal.comp_continuousOn <|
      hfb.comp Complex.continuous_re.continuousOn fun z hz ↦
        hb.spectrumRestricts.image ▸ Set.mem_image_of_mem Complex.reCLM hz
  rw [cfc_real_eq_complex f ha, cfc_real_eq_complex f hb]
  exact comp_cfc_eq_cfc_comp X h h_star (fun z : ℂ ↦ (f z.re : ℂ)) hfaC hfbC
    ha.isStarNormal hb.isStarNormal

private lemma cfc_blockOp_diag
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {X : E₁ →L[ℂ] E₁} {Y : E₂ →L[ℂ] E₂} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (f : ℝ → ℝ) (hfX : ContinuousOn f (spectrum ℝ X)) (hfY : ContinuousOn f (spectrum ℝ Y))
    (hfXY : ContinuousOn f (spectrum ℝ (blockOp X 0 0 Y))) :
    cfc f (blockOp X 0 0 Y) = blockOp (cfc f X) 0 0 (cfc f Y) := by
  have hXY : IsSelfAdjoint (blockOp X 0 0 Y) :=
    isSelfAdjoint_blockOp_iff.mpr ⟨hX, hY, by simp⟩
  have h1 : (WithLp.inlL 2 ℂ E₁ E₂) ∘L X = (blockOp X 0 0 Y) ∘L (WithLp.inlL 2 ℂ E₁ E₂) := by
    ext ξ; simp
  have h2 : (WithLp.inrL 2 ℂ E₁ E₂) ∘L Y = (blockOp X 0 0 Y) ∘L (WithLp.inrL 2 ℂ E₁ E₂) := by
    ext ξ; simp
  have hi1 := comp_cfc_real_eq_cfc_comp (WithLp.inlL 2 ℂ E₁ E₂) hX hXY h1 f hfX hfXY
  have hi2 := comp_cfc_real_eq_cfc_comp (WithLp.inrL 2 ℂ E₁ E₂) hY hXY h2 f hfY hfXY
  have hid := WithLp.inlL_comp_fstL_add_inrL_comp_sndL (2 : ℝ≥0∞) ℂ E₁ E₂
  calc cfc f (blockOp X 0 0 Y)
      = cfc f (blockOp X 0 0 Y) ∘L
          (WithLp.inlL 2 ℂ E₁ E₂ ∘L WithLp.fstL 2 ℂ E₁ E₂ +
            WithLp.inrL 2 ℂ E₁ E₂ ∘L WithLp.sndL 2 ℂ E₁ E₂) := by
          rw [hid, comp_id]
    _ = (cfc f (blockOp X 0 0 Y) ∘L WithLp.inlL 2 ℂ E₁ E₂) ∘L WithLp.fstL 2 ℂ E₁ E₂ +
          (cfc f (blockOp X 0 0 Y) ∘L WithLp.inrL 2 ℂ E₁ E₂) ∘L WithLp.sndL 2 ℂ E₁ E₂ := by
          rw [comp_add, comp_assoc, comp_assoc]
    _ = WithLp.inlL 2 ℂ E₁ E₂ ∘L cfc f X ∘L WithLp.fstL 2 ℂ E₁ E₂ +
          WithLp.inrL 2 ℂ E₁ E₂ ∘L cfc f Y ∘L WithLp.sndL 2 ℂ E₁ E₂ := by
          rw [← hi1, ← hi2, comp_assoc, comp_assoc]
    _ = blockOp (cfc f X) 0 0 (cfc f Y) := by
          ext z
          exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

private lemma isStrictlyPositive_blockOp_diag
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {X : E₁ →L[ℂ] E₁} {Y : E₂ →L[ℂ] E₂}
    (hX : IsStrictlyPositive X) (hY : IsStrictlyPositive Y) :
    IsStrictlyPositive (blockOp X 0 0 Y) := by
  have hblk : blockOp X (0 : E₂ →L[ℂ] E₁) 0 Y =
      blockOp X (0 : E₂ →L[ℂ] E₁) (0 : E₂ →L[ℂ] E₁).adjoint Y := by
    simp
  rw [hblk, isStrictlyPositive_blockOp_iff_11]
  refine ⟨hX, ?_⟩
  have hS : opSchurComplement11 (Ring.inverse X) (0 : E₂ →L[ℂ] E₁)
      (0 : E₂ →L[ℂ] E₁).adjoint Y = Y := by
    ext ξ; simp [opSchurComplement11_apply]
  rwa [hS]

private lemma isSelfAdjoint_adjoint_comp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (X : E →L[ℂ] F) {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (X.adjoint ∘L A ∘L X) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint, hA.adjoint_eq, comp_assoc]

private lemma hansen_dilation_unitary
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (C : E →L[ℂ] F) (S : E →L[ℂ] E) (T : F →L[ℂ] F)
    (hSsa : IsSelfAdjoint S) (hTsa : IsSelfAdjoint T)
    (hSS : S ∘L S = 1 - C.adjoint ∘L C) (hTT : T ∘L T = 1 - C ∘L C.adjoint)
    (hCS : C ∘L S = T ∘L C) (hSCadj : S ∘L C.adjoint = C.adjoint ∘L T) :
    let U : WithLp 2 (E × F) →L[ℂ] WithLp 2 (F × E) := blockOp C T S (-C.adjoint)
    U.adjoint ∘L U = 1 ∧ U ∘L U.adjoint = 1 := by
  intro U
  have hUadj : U.adjoint = blockOp C.adjoint S T (-C) := by
    simp [U, adjoint_blockOp, hSsa.adjoint_eq, hTsa.adjoint_eq]
  refine ⟨?_, ?_⟩
  · rw [hUadj, blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x; simp [hSS]
    · ext y
      have h0 : C.adjoint ∘L T + S ∘L (-C.adjoint) = 0 := by
        rw [comp_neg, ← hSCadj, add_neg_cancel]
      exact DFunLike.congr_fun h0 y
    · ext x
      have h0 : T ∘L C + (-C) ∘L S = 0 := by
        rw [neg_comp, ← hCS, add_neg_cancel]
      exact DFunLike.congr_fun h0 x
    · ext y; simp [hTT]
  · rw [hUadj, blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext y; simp [hTT]
    · ext x
      have h0 : C ∘L S + T ∘L (-C) = 0 := by
        rw [comp_neg, hCS, add_neg_cancel]
      exact DFunLike.congr_fun h0 x
    · ext y
      have h0 : S ∘L C.adjoint + (-C.adjoint) ∘L T = 0 := by
        rw [neg_comp, hSCadj, add_neg_cancel]
      exact DFunLike.congr_fun h0 y
    · ext x; simp [hSS]

private lemma hansen_dilation_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (C : E →L[ℂ] F) (S : E →L[ℂ] E) (T : F →L[ℂ] F)
    (A : F →L[ℂ] F) (B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (_hSsa : IsSelfAdjoint S) (hTsa : IsSelfAdjoint T)
    (hS_norm : ‖S‖ ≤ 1) (hCAB : C.adjoint.comp (A.comp C) ≤ B)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    let ε : ℝ := δ / 2
    let K : E →L[ℂ] F := T ∘L A ∘L C - ε • (C ∘L S)
    let M : ℝ := ‖T ∘L A ∘L T + ε • (C ∘L C.adjoint)‖ + (2 / δ) * ‖K‖ ^ 2 + 1
    let U : WithLp 2 (E × F) →L[ℂ] WithLp 2 (F × E) := blockOp C T S (-C.adjoint)
    let D : WithLp 2 (F × E) →L[ℂ] WithLp 2 (F × E) := blockOp A 0 0 (ε • (1 : E →L[ℂ] E))
    let R : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
      blockOp (B + δ • (1 : E →L[ℂ] E)) 0 0 (M • (1 : F →L[ℂ] F))
    U.adjoint ∘L D ∘L U ≤ R := by
  intro ε K M U D R
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hD_sa : IsSelfAdjoint D := isSelfAdjoint_blockOp_iff.mpr ⟨hA,
    by rw [← Algebra.algebraMap_eq_smul_one]; exact cfc_predicate_algebraMap ε, by simp⟩
  have hUDU_sa : IsSelfAdjoint (U.adjoint ∘L D ∘L U) := isSelfAdjoint_adjoint_comp U hD_sa
  have hR_sa : IsSelfAdjoint R := isSelfAdjoint_blockOp_iff.mpr
    ⟨hB.add ((IsSelfAdjoint.all δ).smul (IsSelfAdjoint.one _)),
      by rw [← Algebra.algebraMap_eq_smul_one]; exact cfc_predicate_algebraMap M, by simp⟩
  rw [le_iff_re_inner_le hUDU_sa hR_sa]
  intro z
  let x : E := z.fst
  let y : F := z.snd
  have hD_re : RCLike.re ⟪(U.adjoint ∘L D ∘L U) z, z⟫_ℂ =
      RCLike.re ⟪(C.adjoint ∘L A ∘L C) x, x⟫_ℂ + ε * ‖S x‖ ^ 2 + 2 * RCLike.re ⟪K x, y⟫_ℂ +
        RCLike.re ⟪(T ∘L A ∘L T + ε • (C ∘L C.adjoint)) y, y⟫_ℂ := by
    have hUx : U z = WithLp.toLp 2 (C x + T y, S x + (-C.adjoint) y) := rfl
    have hDU : D (U z) = WithLp.toLp 2 (A (C x + T y), ε • (S x - C.adjoint y)) := by
      simp [D, hUx, sub_eq_add_neg]
    have h1 : ⟪(U.adjoint ∘L D ∘L U) z, z⟫_ℂ = ⟪D (U z), U z⟫_ℂ := by
      rw [comp_apply, comp_apply, adjoint_inner_left]
    have hre_hp1 : RCLike.re ⟪A (C x + T y), C x + T y⟫_ℂ =
        RCLike.re ⟪(C.adjoint ∘L A ∘L C) x, x⟫_ℂ + 2 * RCLike.re ⟪(T ∘L A ∘L C) x, y⟫_ℂ +
          RCLike.re ⟪(T ∘L A ∘L T) y, y⟫_ℂ := by
      have hC_symm : ⟪A (C x), T y⟫_ℂ = ⟪(T ∘L A ∘L C) x, y⟫_ℂ := by
        rw [comp_apply, comp_apply, ← adjoint_inner_left T, hTsa.adjoint_eq]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add]
      have h11 : RCLike.re ⟪A (C x), C x⟫_ℂ = RCLike.re ⟪(C.adjoint ∘L A ∘L C) x, x⟫_ℂ := by
        rw [comp_apply, comp_apply, adjoint_inner_left]
      have h12 : RCLike.re ⟪A (C x), T y⟫_ℂ = RCLike.re ⟪(T ∘L A ∘L C) x, y⟫_ℂ :=
        congrArg RCLike.re hC_symm
      have h21 : RCLike.re ⟪A (T y), C x⟫_ℂ = RCLike.re ⟪(T ∘L A ∘L C) x, y⟫_ℂ := by
        rw [← hA.adjoint_eq, adjoint_inner_left, hA.adjoint_eq, inner_re_symm, h12]
      have h22 : RCLike.re ⟪A (T y), T y⟫_ℂ = RCLike.re ⟪(T ∘L A ∘L T) y, y⟫_ℂ := by
        rw [comp_apply, comp_apply, ← adjoint_inner_left T, hTsa.adjoint_eq]
      rw [h11, h12, h21, h22]; ring
    have hre_hp2 : RCLike.re ⟪ε • (S x - C.adjoint y), S x + (-C.adjoint) y⟫_ℂ =
        ε * ‖S x‖ ^ 2 - 2 * RCLike.re ⟪(ε • (C ∘L S)) x, y⟫_ℂ +
          RCLike.re ⟪(ε • (C ∘L C.adjoint)) y, y⟫_ℂ := by
      have hsub : S x + (-C.adjoint) y = S x - C.adjoint y := by rw [neg_apply, sub_eq_add_neg]
      rw [hsub, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal,
        RCLike.re_ofReal_mul, inner_sub_left, inner_sub_right, inner_sub_right, map_sub, map_sub,
        map_sub]
      have hs_norm : RCLike.re ⟪S x, S x⟫_ℂ = ‖S x‖ ^ 2 := inner_self_eq_norm_sq (S x)
      have hc1 : RCLike.re ⟪S x, C.adjoint y⟫_ℂ = RCLike.re ⟪(C ∘L S) x, y⟫_ℂ := by
        rw [comp_apply, adjoint_inner_right C (S x) y]
      have hc2 : RCLike.re ⟪C.adjoint y, S x⟫_ℂ = RCLike.re ⟪(C ∘L S) x, y⟫_ℂ := by
        rw [inner_re_symm, hc1]
      have hc3 : RCLike.re ⟪C.adjoint y, C.adjoint y⟫_ℂ =
          RCLike.re ⟪(C ∘L C.adjoint) y, y⟫_ℂ := by
        rw [comp_apply, adjoint_inner_right C (C.adjoint y) y]
      have hsm1 : RCLike.re ⟪(ε • (C ∘L S)) x, y⟫_ℂ = ε * RCLike.re ⟪(C ∘L S) x, y⟫_ℂ := by
        rw [smul_apply, re_inner_real_smul_left]
      have hsm2 : RCLike.re ⟪(ε • (C ∘L C.adjoint)) y, y⟫_ℂ =
          ε * RCLike.re ⟪(C ∘L C.adjoint) y, y⟫_ℂ := by
        rw [smul_apply, re_inner_real_smul_left]
      rw [hs_norm, hc1, hc2, hc3, hsm1, hsm2]; ring
    rw [h1, hDU, hUx, WithLp.prod_inner_apply, map_add, hre_hp1, hre_hp2]
    have hK_re : RCLike.re ⟪K x, y⟫_ℂ =
        RCLike.re ⟪(T ∘L A ∘L C) x, y⟫_ℂ - RCLike.re ⟪(ε • (C ∘L S)) x, y⟫_ℂ := by
      rw [show K x = (T ∘L A ∘L C) x - (ε • (C ∘L S)) x from rfl, inner_sub_left, map_sub]
    have hY_re : RCLike.re ⟪(T ∘L A ∘L T + ε • (C ∘L C.adjoint)) y, y⟫_ℂ =
        RCLike.re ⟪(T ∘L A ∘L T) y, y⟫_ℂ + RCLike.re ⟪(ε • (C ∘L C.adjoint)) y, y⟫_ℂ := by
      rw [add_apply, inner_add_left, map_add]
    rw [hK_re, hY_re]; ring
  have hpart1 : RCLike.re ⟪(C.adjoint ∘L A ∘L C) x, x⟫_ℂ ≤ RCLike.re ⟪B x, x⟫_ℂ :=
    (le_iff_re_inner_le (isSelfAdjoint_adjoint_comp C hA) hB).mp hCAB x
  have hpart2 : ε * ‖S x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
    have hSx : ‖S x‖ ≤ ‖x‖ := (le_opNorm S x).trans (mul_le_of_le_one_left (norm_nonneg x) hS_norm)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hSx 2) hε_pos.le
  have hpart3 : 2 * RCLike.re ⟪K x, y⟫_ℂ ≤ ε * ‖x‖ ^ 2 + (2 / δ) * ‖K‖ ^ 2 * ‖y‖ ^ 2 := by
    have hcs : RCLike.re ⟪K x, y⟫_ℂ ≤ ‖K‖ * ‖x‖ * ‖y‖ :=
      (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <|
        mul_le_mul_of_nonneg_right (le_opNorm K x) (norm_nonneg y)
    have hyoung : 2 * ε * (‖K‖ * ‖x‖ * ‖y‖) ≤ ε ^ 2 * ‖x‖ ^ 2 + (‖K‖ * ‖y‖) ^ 2 := by
      have hsq : 0 ≤ (ε * ‖x‖ - ‖K‖ * ‖y‖) ^ 2 := sq_nonneg _
      have hexp : (ε * ‖x‖ - ‖K‖ * ‖y‖) ^ 2 =
          ε ^ 2 * ‖x‖ ^ 2 - 2 * ε * (‖K‖ * ‖x‖ * ‖y‖) + (‖K‖ * ‖y‖) ^ 2 := by ring
      linarith only [hsq, hexp]
    have hdiv := mul_le_mul_of_nonneg_left hyoung (inv_pos.mpr hε_pos).le
    have hε_id : ε⁻¹ * (ε ^ 2 * ‖x‖ ^ 2 + (‖K‖ * ‖y‖) ^ 2) =
        ε * ‖x‖ ^ 2 + (2 / δ) * ‖K‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [show ε = δ / 2 from rfl]
      field_simp [hδ_pos.ne']
    have h2_id : ε⁻¹ * (2 * ε * (‖K‖ * ‖x‖ * ‖y‖)) = 2 * (‖K‖ * ‖x‖ * ‖y‖) := by
      field_simp [hε_pos.ne']
    rw [h2_id, hε_id] at hdiv
    linarith
  have hpart4 : RCLike.re ⟪(T ∘L A ∘L T + ε • (C ∘L C.adjoint)) y, y⟫_ℂ ≤
      ‖T ∘L A ∘L T + ε • (C ∘L C.adjoint)‖ * ‖y‖ ^ 2 := by
    refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
    have hnorm := mul_le_mul_of_nonneg_right
      (le_opNorm (T ∘L A ∘L T + ε • (C ∘L C.adjoint)) y) (norm_nonneg y)
    rwa [mul_assoc, ← sq] at hnorm
  have hM_bound : ‖T ∘L A ∘L T + ε • (C ∘L C.adjoint)‖ * ‖y‖ ^ 2 +
      (2 / δ) * ‖K‖ ^ 2 * ‖y‖ ^ 2 ≤ M * ‖y‖ ^ 2 := by
    have hle : ‖T ∘L A ∘L T + ε • (C ∘L C.adjoint)‖ + (2 / δ) * ‖K‖ ^ 2 ≤ M := by
      dsimp only [M]; linarith
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖y‖)
    rwa [add_mul] at hmul
  have hR_re : RCLike.re ⟪R z, z⟫_ℂ = RCLike.re ⟪B x, x⟫_ℂ + δ * ‖x‖ ^ 2 + M * ‖y‖ ^ 2 := by
    have hRx : R z = WithLp.toLp 2 ((B + δ • (1 : E →L[ℂ] E)) x, M • y) := by
      simp [R, x, y]
    rw [hRx, WithLp.prod_inner_apply, map_add]
    have h1 : RCLike.re ⟪(B + δ • (1 : E →L[ℂ] E)) x, x⟫_ℂ =
        RCLike.re ⟪B x, x⟫_ℂ + δ * ‖x‖ ^ 2 := by
      rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, map_add,
        re_inner_real_smul_left, inner_self_eq_norm_sq]
    have h2 : RCLike.re ⟪M • y, y⟫_ℂ = M * ‖y‖ ^ 2 := by
      rw [re_inner_real_smul_left, inner_self_eq_norm_sq]
    change RCLike.re ⟪(B + δ • (1 : E →L[ℂ] E)) x, z.fst⟫_ℂ + RCLike.re ⟪M • y, z.snd⟫_ℂ = _
    dsimp only [x, y] at h1 h2
    rw [h1, h2]
  have hδx : ε * ‖x‖ ^ 2 + ε * ‖x‖ ^ 2 = δ * ‖x‖ ^ 2 := by
    rw [← add_mul, show ε + ε = δ from by dsimp only [ε]; ring]
  rw [hD_re, hR_re]
  linarith only [hpart1, hpart2, hpart3, hpart4, hM_bound, hδx]

private lemma hansen_cfc_block_le {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{max u v} (Set.Ioi 0) f)
    {E₁ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    {E₂ : Type v} [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (U : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₂ × E₁))
    (hUU_left : U.adjoint ∘L U = 1) (hUU_right : U ∘L U.adjoint = 1)
    {X₁ : E₂ →L[ℂ] E₂} {X₂ : E₁ →L[ℂ] E₁} {Y₁ : E₁ →L[ℂ] E₁} {Y₂ : E₂ →L[ℂ] E₂}
    (hX₁ : IsStrictlyPositive X₁) (hX₂ : IsStrictlyPositive X₂)
    (hY₁ : IsStrictlyPositive Y₁) (hY₂ : IsStrictlyPositive Y₂)
    (hle : U.adjoint ∘L blockOp X₁ 0 0 X₂ ∘L U ≤ blockOp Y₁ 0 0 Y₂) :
    U.adjoint ∘L blockOp (cfc f X₁) 0 0 (cfc f X₂) ∘L U ≤
      blockOp (cfc f Y₁) 0 0 (cfc f Y₂) := by
  have hD_sp : IsStrictlyPositive (blockOp X₁ 0 0 X₂) := isStrictlyPositive_blockOp_diag hX₁ hX₂
  have hR_sp : IsStrictlyPositive (blockOp Y₁ 0 0 Y₂) := isStrictlyPositive_blockOp_diag hY₁ hY₂
  have hUDU_sa : IsSelfAdjoint (U.adjoint ∘L blockOp X₁ 0 0 X₂ ∘L U) :=
    isSelfAdjoint_adjoint_comp U hD_sp.isSelfAdjoint
  have hUDU_sp : IsStrictlyPositive (U.adjoint ∘L blockOp X₁ 0 0 X₂ ∘L U) := by
    rw [isStrictlyPositive_iff_exists_coercive]
    obtain ⟨_, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hD_sp
    refine ⟨hUDU_sa, c, hc, fun z ↦ ?_⟩
    have hU_iso : ‖U z‖ = ‖z‖ := by
      have hin : ⟪U z, U z⟫_ℂ = ⟪z, z⟫_ℂ := by
        rw [← adjoint_inner_left]
        change ⟪(U.adjoint ∘L U) z, z⟫_ℂ = ⟪z, z⟫_ℂ
        rw [hUU_left]; rfl
      have hsq : ‖U z‖ ^ 2 = ‖z‖ ^ 2 := by
        have hre := congrArg RCLike.re hin
        rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    simpa only [hU_iso, comp_apply, adjoint_inner_right] using hcoer (U z)
  have hsD : spectrum ℝ (blockOp X₁ 0 0 X₂) ⊆ Set.Ioi 0 :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos _ hD_sp.isSelfAdjoint).mp hD_sp
  have hsUDU : spectrum ℝ (U.adjoint ∘L blockOp X₁ 0 0 X₂ ∘L U) ⊆ Set.Ioi 0 :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos _ hUDU_sa).mp hUDU_sp
  have hsR : spectrum ℝ (blockOp Y₁ 0 0 Y₂) ⊆ Set.Ioi 0 :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos _ hR_sp.isSelfAdjoint).mp hR_sp
  have hsX₁ : spectrum ℝ X₁ ⊆ Set.Ioi 0 :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos _ hX₁.isSelfAdjoint).mp hX₁
  have hsX₂ : spectrum ℝ X₂ ⊆ Set.Ioi 0 :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos _ hX₂.isSelfAdjoint).mp hX₂
  have hsY₁ : spectrum ℝ Y₁ ⊆ Set.Ioi 0 :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos _ hY₁.isSelfAdjoint).mp hY₁
  have hsY₂ : spectrum ℝ Y₂ ⊆ Set.Ioi 0 :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos _ hY₂.isSelfAdjoint).mp hY₂
  have hle_cfc := hf.le hUDU_sa hR_sp.isSelfAdjoint hsUDU hsR hle
  have hinter : U ∘L (U.adjoint ∘L blockOp X₁ 0 0 X₂ ∘L U) = blockOp X₁ 0 0 X₂ ∘L U := by
    rw [← comp_assoc, ← comp_assoc, hUU_right]; rfl
  have hcfc_inter := comp_cfc_real_eq_cfc_comp U hUDU_sa hD_sp.isSelfAdjoint hinter f
    (hf.continuousOn.mono hsUDU) (hf.continuousOn.mono hsD)
  have hcfc_UDU : cfc f (U.adjoint ∘L blockOp X₁ 0 0 X₂ ∘L U) =
      U.adjoint ∘L cfc f (blockOp X₁ 0 0 X₂) ∘L U := by
    calc cfc f (U.adjoint ∘L blockOp X₁ 0 0 X₂ ∘L U)
        = (1 : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)) ∘L
            cfc f (U.adjoint ∘L blockOp X₁ 0 0 X₂ ∘L U) := rfl
      _ = (U.adjoint ∘L U) ∘L cfc f (U.adjoint ∘L blockOp X₁ 0 0 X₂ ∘L U) := by rw [hUU_left]
      _ = U.adjoint ∘L (U ∘L cfc f (U.adjoint ∘L blockOp X₁ 0 0 X₂ ∘L U)) := by rw [comp_assoc]
      _ = U.adjoint ∘L (cfc f (blockOp X₁ 0 0 X₂) ∘L U) := by rw [hcfc_inter]
      _ = U.adjoint ∘L cfc f (blockOp X₁ 0 0 X₂) ∘L U := rfl
  have hD_cfc := cfc_blockOp_diag hX₁.isSelfAdjoint hX₂.isSelfAdjoint f
    (hf.continuousOn.mono hsX₁) (hf.continuousOn.mono hsX₂) (hf.continuousOn.mono hsD)
  have hR_cfc := cfc_blockOp_diag hY₁.isSelfAdjoint hY₂.isSelfAdjoint f
    (hf.continuousOn.mono hsY₁) (hf.continuousOn.mono hsY₂) (hf.continuousOn.mono hsR)
  rwa [hcfc_UDU, hD_cfc, hR_cfc] at hle_cfc

private lemma isStrictlyPositive_smul_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {r : ℝ} (hr : 0 < r) : IsStrictlyPositive (r • (1 : H →L[ℂ] H)) :=
  isStrictlyPositive_real_smul hr (IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩)

private lemma hansen_block_compression {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{max u v} (Set.Ioi 0) f)
    (hf_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (C : E →L[ℂ] F) (S : E →L[ℂ] E) (T : F →L[ℂ] F)
    {A : F →L[ℂ] F} {B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Ioi 0) (hsB : spectrum ℝ B ⊆ Set.Ioi 0)
    (hSsa : IsSelfAdjoint S) (hTsa : IsSelfAdjoint T)
    (hSS : S ∘L S = 1 - C.adjoint ∘L C) (hTT : T ∘L T = 1 - C ∘L C.adjoint)
    (hS_norm : ‖S‖ ≤ 1) (hCS : C ∘L S = T ∘L C) (hSCadj : S ∘L C.adjoint = C.adjoint ∘L T)
    (hCAB : C.adjoint.comp (A.comp C) ≤ B)
    {δ : ℝ} (hδ_pos : 0 < δ) (ξ₀ : E) :
    RCLike.re ⟪(C.adjoint ∘L cfc f A ∘L C) ξ₀, ξ₀⟫_ℂ ≤
      RCLike.re ⟪cfc (fun x ↦ f (x + δ)) B ξ₀, ξ₀⟫_ℂ := by
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  let K : E →L[ℂ] F := T ∘L A ∘L C - ε • (C ∘L S)
  let M : ℝ := ‖T ∘L A ∘L T + ε • (C ∘L C.adjoint)‖ + (2 / δ) * ‖K‖ ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  let U : WithLp 2 (E × F) →L[ℂ] WithLp 2 (F × E) := blockOp C T S (-C.adjoint)
  obtain ⟨hUU_left, hUU_right⟩ := hansen_dilation_unitary C S T hSsa hTsa hSS hTT hCS hSCadj
  have hAsp : IsStrictlyPositive A :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA).mpr hsA
  have hBsp : IsStrictlyPositive B :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hB).mpr hsB
  have hUDU_le_R := hansen_dilation_le C S T A B hA hB hSsa hTsa hS_norm hCAB hδ_pos
  have hle_cfc := hansen_cfc_block_le hf U hUU_left hUU_right hAsp
    (isStrictlyPositive_smul_one hε_pos)
    (isStrictlyPositive_add hBsp (isStrictlyPositive_smul_one hδ_pos))
    (isStrictlyPositive_smul_one hM_pos) hUDU_le_R
  have hBδ_sp : spectrum ℝ (B + δ • (1 : E →L[ℂ] E)) ⊆ Set.Ioi 0 := by
    rw [spectrum_add_smul_one_eq_image δ]; rintro _ ⟨x, hx, rfl⟩; exact add_pos (hsB hx) hδ_pos
  have hε_eq : cfc f (ε • (1 : E →L[ℂ] E)) = f ε • (1 : E →L[ℂ] E) := by
    rw [← Algebra.algebraMap_eq_smul_one ε, cfc_algebraMap_real, Algebra.algebraMap_eq_smul_one]
  have hM_eq : cfc f (M • (1 : F →L[ℂ] F)) = f M • (1 : F →L[ℂ] F) := by
    rw [← Algebra.algebraMap_eq_smul_one M, cfc_algebraMap_real, Algebra.algebraMap_eq_smul_one]
  have hBδ_cfc : cfc f (B + δ • (1 : E →L[ℂ] E)) = cfc (fun x ↦ f (x + δ)) B :=
    cfc_comp_add_const hB δ (hf.continuousOn.mono hBδ_sp)
  rw [hε_eq, hM_eq, hBδ_cfc] at hle_cfc
  have hUDUf_sa : IsSelfAdjoint
      (U.adjoint ∘L blockOp (cfc f A) 0 0 (f ε • (1 : E →L[ℂ] E)) ∘L U) :=
    isSelfAdjoint_adjoint_comp U
      (isSelfAdjoint_blockOp_iff.mpr
        ⟨cfc_predicate f A, (IsSelfAdjoint.all (f ε)).smul (IsSelfAdjoint.one _),
          (map_zero ContinuousLinearMap.adjoint).symm⟩)
  have hRf_sa : IsSelfAdjoint
      (blockOp (cfc (fun x ↦ f (x + δ)) B) 0 0 (f M • (1 : F →L[ℂ] F))) :=
    isSelfAdjoint_blockOp_iff.mpr
      ⟨cfc_predicate _ B, (IsSelfAdjoint.all (f M)).smul (IsSelfAdjoint.one _),
        (map_zero ContinuousLinearMap.adjoint).symm⟩
  have hcomp := (le_iff_re_inner_le hUDUf_sa hRf_sa).mp hle_cfc (WithLp.inlL 2 ℂ E F ξ₀)
  have hlhs_eq : RCLike.re
      ⟪(U.adjoint ∘L blockOp (cfc f A) 0 0 (f ε • (1 : E →L[ℂ] E)) ∘L U)
          (WithLp.inlL 2 ℂ E F ξ₀),
        WithLp.inlL 2 ℂ E F ξ₀⟫_ℂ =
      RCLike.re ⟪(C.adjoint ∘L cfc f A ∘L C) ξ₀, ξ₀⟫_ℂ + f ε * ‖S ξ₀‖ ^ 2 := by
    have hUinl : U (WithLp.inlL 2 ℂ E F ξ₀) = WithLp.toLp 2 (C ξ₀, S ξ₀) :=
      WithLp.ofLp_injective 2 <| by
        simp only [U, blockOp_apply, WithLp.inlL_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_zero,
          add_zero]
    rw [comp_apply, comp_apply, adjoint_inner_left, hUinl]
    simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, add_zero, zero_add,
      WithLp.prod_inner_apply, map_add, smul_apply, one_apply_eq_self, comp_apply,
      adjoint_inner_left]
    rw [re_inner_real_smul_left, inner_self_eq_norm_sq]
  have hrhs_eq : RCLike.re
      ⟪blockOp (cfc (fun x ↦ f (x + δ)) B) 0 0 (f M • (1 : F →L[ℂ] F))
          (WithLp.inlL 2 ℂ E F ξ₀),
        WithLp.inlL 2 ℂ E F ξ₀⟫_ℂ =
      RCLike.re ⟪cfc (fun x ↦ f (x + δ)) B ξ₀, ξ₀⟫_ℂ := by
    simp only [blockOp_apply, WithLp.inlL_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply,
      add_zero, map_zero, WithLp.prod_inner_apply, inner_zero_left]
  have hfε_nonneg : 0 ≤ f ε * ‖S ξ₀‖ ^ 2 :=
    mul_nonneg (hf_nonneg ε hε_pos) (sq_nonneg _)
  rw [hlhs_eq, hrhs_eq] at hcomp
  linarith only [hcomp, hfε_nonneg]

private lemma hansen_le_with_defect {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{max u v} (Set.Ioi 0) f)
    (hf_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (C : E →L[ℂ] F) (S : E →L[ℂ] E) (T : F →L[ℂ] F)
    {A : F →L[ℂ] F} {B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Ioi 0) (hsB : spectrum ℝ B ⊆ Set.Ioi 0)
    (hSsa : IsSelfAdjoint S) (hTsa : IsSelfAdjoint T)
    (hSS : S ∘L S = 1 - C.adjoint ∘L C) (hTT : T ∘L T = 1 - C ∘L C.adjoint)
    (hS_norm : ‖S‖ ≤ 1) (hCS : C ∘L S = T ∘L C) (hSCadj : S ∘L C.adjoint = C.adjoint ∘L T)
    (hCAB : C.adjoint.comp (A.comp C) ≤ B) :
    C.adjoint.comp ((cfc f A).comp C) ≤ cfc f B := by
  have hCFC_sa : IsSelfAdjoint (C.adjoint.comp ((cfc f A).comp C)) :=
    isSelfAdjoint_adjoint_comp C (cfc_predicate f A)
  have hB_cfc_sa : IsSelfAdjoint (cfc f B) := cfc_predicate f B
  rw [le_iff_re_inner_le hCFC_sa hB_cfc_sa]
  intro ξ₀
  by_cases hξ₀ : ξ₀ = 0
  · simp [hξ₀]
  have hξ₀_sq_pos : 0 < ‖ξ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ₀)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hKB_cpct : IsCompact (spectrum ℝ B) := ContinuousFunctionalCalculus.isCompact_spectrum B
  have hKB_ne : (spectrum ℝ B).Nonempty :=
    ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) B hB
  let mB : ℝ := sInf (spectrum ℝ B)
  let MB : ℝ := sSup (spectrum ℝ B)
  have hmB_mem : mB ∈ spectrum ℝ B := hKB_cpct.sInf_mem hKB_ne
  have hmB_pos : 0 < mB := hsB hmB_mem
  have hIcc_sub : Set.Icc mB (MB + 1) ⊆ Set.Ioi 0 := fun x hx ↦ hmB_pos.trans_le hx.1
  have hunif : UniformContinuousOn f (Set.Icc mB (MB + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn.mono hIcc_sub)
  let η' : ℝ := η / ‖ξ₀‖ ^ 2
  have hη' : 0 < η' := div_pos hη hξ₀_sq_pos
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hunif η' hη'
  let δ : ℝ := min 1 (δ' / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hδ'_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left 1 (δ' / 2)
  have hδ_lt : δ < δ' := (min_le_right 1 (δ' / 2)).trans_lt (half_lt_self hδ'_pos)
  have hBδ_sp : spectrum ℝ (B + δ • (1 : E →L[ℂ] E)) ⊆ Set.Ioi 0 := by
    rw [spectrum_add_smul_one_eq_image δ]
    rintro _ ⟨x, hx, rfl⟩
    exact add_pos (hsB hx) hδ_pos
  have hB_shift_le : cfc (fun x ↦ f (x + δ)) B ≤ cfc f B + η' • (1 : E →L[ℂ] E) := by
    have hcont_add : ContinuousOn (fun x ↦ f (x + δ)) (spectrum ℝ B) := by
      have himg : (fun x ↦ x + δ) '' spectrum ℝ B = spectrum ℝ (B + δ • (1 : E →L[ℂ] E)) :=
        (spectrum_add_smul_one_eq_image δ).symm
      exact (hf.continuousOn.mono hBδ_sp).comp (by fun_prop) fun x hx ↦
        himg ▸ Set.mem_image_of_mem _ hx
    have hcont_fη : ContinuousOn (fun x ↦ f x + η') (spectrum ℝ B) :=
      (hf.continuousOn.mono hsB).add continuousOn_const
    have hle_pt : ∀ x ∈ spectrum ℝ B, f (x + δ) ≤ f x + η' := fun x hx ↦ by
      have hx_mM : x ∈ Set.Icc mB (MB + 1) :=
        ⟨csInf_le hKB_cpct.bddBelow hx,
          le_add_of_le_of_nonneg (le_csSup hKB_cpct.bddAbove hx) zero_le_one⟩
      have hxδ_mM : x + δ ∈ Set.Icc mB (MB + 1) :=
        ⟨le_add_of_le_of_nonneg (csInf_le hKB_cpct.bddBelow hx) hδ_pos.le,
          add_le_add (le_csSup hKB_cpct.bddAbove hx) hδ_le1⟩
      have hdist : dist (x + δ) x < δ' := by
        simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt
      have hdiff := hδ' (x + δ) hxδ_mM x hx_mM hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
      linarith only [hdiff]
    have hmono := cfc_mono (a := B) (hf := hcont_add) (hg := hcont_fη) hle_pt
    rwa [cfc_add_const η' f B (hf.continuousOn.mono hsB) hB,
      Algebra.algebraMap_eq_smul_one] at hmono
  have hB_re_le : RCLike.re ⟪cfc (fun x ↦ f (x + δ)) B ξ₀, ξ₀⟫_ℂ ≤
      RCLike.re ⟪cfc f B ξ₀, ξ₀⟫_ℂ + η := by
    have hη1_sa : IsSelfAdjoint (cfc f B + η' • (1 : E →L[ℂ] E)) :=
      (cfc_predicate f B).add ((IsSelfAdjoint.all η').smul (IsSelfAdjoint.one _))
    have hle_in := (le_iff_re_inner_le (cfc_predicate _ B) hη1_sa).mp hB_shift_le ξ₀
    have hη'_eq : RCLike.re ⟪(cfc f B + η' • (1 : E →L[ℂ] E)) ξ₀, ξ₀⟫_ℂ =
        RCLike.re ⟪cfc f B ξ₀, ξ₀⟫_ℂ + η := by
      rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, map_add,
        re_inner_real_smul_left, inner_self_eq_norm_sq, div_mul_cancel₀ η hξ₀_sq_pos.ne']
    linarith only [hle_in, hη'_eq]
  exact (hansen_block_compression hf hf_nonneg C S T hA hB hsA hsB hSsa hTsa hSS hTT
    hS_norm hCS hSCadj hCAB hδ_pos ξ₀).trans hB_re_le

/-- **Hansen's inequality**: if $f \colon (0, \infty) \to [0, \infty)$ is operator monotone and
nonnegative on $(0, \infty)$, $C \in \mathcal{B}(E, F)$ is a contraction ($\|C\| \le 1$), and
$A \in \mathcal{B}(F)$, $B \in \mathcal{B}(E)$ are self-adjoint with real spectra in
$(0, \infty)$ satisfying $C^* A C \le B$, then $C^* f(A) C \le f(B)$. -/
theorem IsOperatorMonotoneOn.hansen_le {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{max u v} (Set.Ioi 0) f)
    (hf_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {C : E →L[ℂ] F} (hC : ‖C‖ ≤ 1)
    {A : F →L[ℂ] F} {B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Ioi 0) (hsB : spectrum ℝ B ⊆ Set.Ioi 0)
    (hCAB : C.adjoint.comp (A.comp C) ≤ B) :
    C.adjoint.comp ((cfc f A).comp C) ≤ cfc f B := by
  obtain hE | hE := subsingleton_or_nontrivial E
  · exact le_of_eq (Subsingleton.elim _ _)
  · have hCadjC_le : C.adjoint ∘L C ≤ 1 := ((contraction_blockOp_tfae C).out 1 2).mp hC
    have hCCadj_le : C ∘L C.adjoint ≤ 1 := ((contraction_blockOp_tfae C).out 1 3).mp hC
    have h1CC_nonneg : 0 ≤ (1 : E →L[ℂ] E) - C.adjoint ∘L C := sub_nonneg.mpr hCadjC_le
    have h1CC'_nonneg : 0 ≤ (1 : F →L[ℂ] F) - C ∘L C.adjoint := sub_nonneg.mpr hCCadj_le
    let S : E →L[ℂ] E := CFC.sqrt ((1 : E →L[ℂ] E) - C.adjoint ∘L C)
    let T : F →L[ℂ] F := CFC.sqrt ((1 : F →L[ℂ] F) - C ∘L C.adjoint)
    have hSsa : IsSelfAdjoint S := .of_nonneg (CFC.sqrt_nonneg _)
    have hTsa : IsSelfAdjoint T := .of_nonneg (CFC.sqrt_nonneg _)
    have hSS : S ∘L S = 1 - C.adjoint ∘L C := CFC.sqrt_mul_sqrt_self _ h1CC_nonneg
    have hTT : T ∘L T = 1 - C ∘L C.adjoint := CFC.sqrt_mul_sqrt_self _ h1CC'_nonneg
    have hS_norm : ‖S‖ ≤ 1 := by
      refine ((contraction_blockOp_tfae S).out 2 1).mp ?_
      rw [hSsa.adjoint_eq, hSS, sub_le_self_iff]
      exact nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self C)
    have hcomm : C ∘L ((1 : E →L[ℂ] E) - C.adjoint ∘L C) =
        ((1 : F →L[ℂ] F) - C ∘L C.adjoint) ∘L C := by
      ext ξ; simp [sub_apply, comp_apply]
    have hCS : C ∘L S = T ∘L C := by
      have h1sa : IsSelfAdjoint ((1 : E →L[ℂ] E) - C.adjoint ∘L C) := .of_nonneg h1CC_nonneg
      have h2sa : IsSelfAdjoint ((1 : F →L[ℂ] F) - C ∘L C.adjoint) := .of_nonneg h1CC'_nonneg
      have hS_eq : S = cfc Real.sqrt ((1 : E →L[ℂ] E) - C.adjoint ∘L C) := by
        dsimp only [S]
        rw [CFC.sqrt_eq_real_sqrt _ h1CC_nonneg,
          cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero)]
      have hT_eq : T = cfc Real.sqrt ((1 : F →L[ℂ] F) - C ∘L C.adjoint) := by
        dsimp only [T]
        rw [CFC.sqrt_eq_real_sqrt _ h1CC'_nonneg,
          cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero)]
      rw [hS_eq, hT_eq]
      exact comp_cfc_real_eq_cfc_comp C h1sa h2sa hcomm Real.sqrt
        Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn
    have hSCadj : S ∘L C.adjoint = C.adjoint ∘L T := by
      have hadj := congrArg ContinuousLinearMap.adjoint hCS
      simpa only [adjoint_comp, hSsa.adjoint_eq, hTsa.adjoint_eq] using hadj
    exact hansen_le_with_defect hf hf_nonneg C S T hA hB hsA hsB hSsa hTsa hSS hTT hS_norm hCS
      hSCadj hCAB

end Hansen

/-! ### Scalar concavity, finite-dimensional transfer, matrix bridge, and counterexample -/

/-- Every operator monotone function $f \colon (0, \infty) \to [0, \infty)$ is scalar concave on
$(0, \infty)$. -/
theorem IsOperatorMonotoneOn.concaveOn_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Set.Ioi 0) f)
    (hf_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x) :
    ConcaveOn ℝ (Set.Ioi 0) f := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let E₁ : Type u := PiLp 2 (fun _ : PUnit.{u + 1} ↦ ℂ)
  let E₂ : Type u := WithLp 2 (E₁ × E₁)
  let ι₁ : E₁ →L[ℂ] E₂ := WithLp.inlL 2 ℂ E₁ E₁
  let ι₂ : E₁ →L[ℂ] E₂ := WithLp.inrL 2 ℂ E₁ E₁
  let C : E₁ →L[ℂ] E₂ := (Real.sqrt a : ℂ) • ι₁ + (Real.sqrt b : ℂ) • ι₂
  have hadjC : C.adjoint = (Real.sqrt a : ℂ) • WithLp.fstL 2 ℂ E₁ E₁ +
      (Real.sqrt b : ℂ) • WithLp.sndL 2 ℂ E₁ E₁ := by
    dsimp only [C, ι₁, ι₂]
    rw [map_add, map_smulₛₗ ContinuousLinearMap.adjoint,
      map_smulₛₗ ContinuousLinearMap.adjoint, Complex.conj_ofReal, Complex.conj_ofReal,
      WithLp.adjoint_inlL, WithLp.adjoint_inrL]
  have hCC : C.adjoint ∘L C = 1 := by
    rw [hadjC]
    dsimp only [C]
    simp only [add_comp, comp_add, smul_comp, comp_smul]
    dsimp only [ι₁, ι₂]
    rw [WithLp.fstL_comp_inlL, WithLp.fstL_comp_inrL, WithLp.sndL_comp_inlL,
      WithLp.sndL_comp_inrL]
    simp only [smul_zero, add_zero, zero_add]
    rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt ha,
      Real.mul_self_sqrt hb, ← add_smul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_smul]
    rfl
  have hC_norm : ‖C‖ ≤ 1 := ((contraction_blockOp_tfae C).out 2 1).mp (by rw [hCC])
  let X : E₁ →L[ℂ] E₁ := x • (1 : E₁ →L[ℂ] E₁)
  let Y : E₁ →L[ℂ] E₁ := y • (1 : E₁ →L[ℂ] E₁)
  let A : E₂ →L[ℂ] E₂ := blockOp X 0 0 Y
  let B : E₁ →L[ℂ] E₁ := (a * x + b * y) • (1 : E₁ →L[ℂ] E₁)
  have hX_sa : IsSelfAdjoint X := by
    rw [show X = algebraMap ℝ (E₁ →L[ℂ] E₁) x from (Algebra.algebraMap_eq_smul_one x).symm]
    exact cfc_predicate_algebraMap x
  have hY_sa : IsSelfAdjoint Y := by
    rw [show Y = algebraMap ℝ (E₁ →L[ℂ] E₁) y from (Algebra.algebraMap_eq_smul_one y).symm]
    exact cfc_predicate_algebraMap y
  have hA_sa : IsSelfAdjoint A := isSelfAdjoint_blockOp_iff.mpr ⟨hX_sa, hY_sa, by simp⟩
  have hB_sa : IsSelfAdjoint B := by
    rw [show B = algebraMap ℝ (E₁ →L[ℂ] E₁) (a * x + b * y) from
      (Algebra.algebraMap_eq_smul_one _).symm]
    exact cfc_predicate_algebraMap _
  have hsA : spectrum ℝ A ⊆ Set.Ioi 0 := by
    intro r hr
    by_contra hr_le
    apply hr
    change IsUnit (algebraMap ℝ (E₂ →L[ℂ] E₂) r - A)
    have hdiff : algebraMap ℝ (E₂ →L[ℂ] E₂) r - A =
        blockOp ((r - x) • (1 : E₁ →L[ℂ] E₁)) 0 0 ((r - y) • (1 : E₁ →L[ℂ] E₁)) := by
      rw [Algebra.algebraMap_eq_smul_one, real_smul_eq_coe_smul, ← blockOp_one, ← blockOp_smul,
        show A = blockOp X 0 0 Y from rfl, ← blockOp_sub, blockOp_eq_iff]
      refine ⟨?_, by simp, by simp, ?_⟩
      · dsimp only [X]; rw [← real_smul_eq_coe_smul, ← sub_smul]
      · dsimp only [Y]; rw [← real_smul_eq_coe_smul, ← sub_smul]
    rw [hdiff, isUnit_blockOp_diag_iff]
    have hrx : (r - x : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp hx, not_lt.mp (by
      intro hlt; exact hr_le hlt)]
    have hry : (r - y : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp hy, not_lt.mp (by
      intro hlt; exact hr_le hlt)]
    refine ⟨?_, ?_⟩
    · rw [← Algebra.algebraMap_eq_smul_one]
      exact (IsUnit.mk0 (r - x) hrx).map (algebraMap ℝ (E₁ →L[ℂ] E₁))
    · rw [← Algebra.algebraMap_eq_smul_one]
      exact (IsUnit.mk0 (r - y) hry).map (algebraMap ℝ (E₁ →L[ℂ] E₁))
  have hsB : spectrum ℝ B ⊆ Set.Ioi 0 := by
    rw [show B = algebraMap ℝ (E₁ →L[ℂ] E₁) (a * x + b * y) from
      (Algebra.algebraMap_eq_smul_one _).symm]
    refine (spectrum_algebraMap_real_subset _).trans (Set.singleton_subset_iff.mpr ?_)
    have hxy_pos : 0 < a * x + b * y := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb (Set.mem_Ioi.mp hy).le)
    exact hxy_pos
  have hCAC_eq : ∀ u v : ℝ, C.adjoint ∘L blockOp (u • (1 : E₁ →L[ℂ] E₁)) 0 0
      (v • (1 : E₁ →L[ℂ] E₁)) ∘L C = (a * u + b * v) • (1 : E₁ →L[ℂ] E₁) := fun u v ↦ by
    have hC_app (ξ : E₁) :
        C ξ = WithLp.toLp 2 ((Real.sqrt a : ℂ) • ξ, (Real.sqrt b : ℂ) • ξ) := by
      apply WithLp.ofLp_injective 2
      change (Real.sqrt a : ℂ) • (ξ, (0 : E₁)) + (Real.sqrt b : ℂ) • ((0 : E₁), ξ) = _
      simp
    have hadjC_app (p : E₁ × E₁) :
        C.adjoint (WithLp.toLp 2 p) = (Real.sqrt a : ℂ) • p.1 + (Real.sqrt b : ℂ) • p.2 := by
      rw [hadjC]
      rfl
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    rw [comp_apply, comp_apply, hC_app, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    simp only [zero_apply, add_zero, zero_add, smul_apply, one_apply_eq_self]
    rw [hadjC_app]
    dsimp only
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) u, RCLike.real_smul_eq_coe_smul (K := ℂ) v,
      RCLike.real_smul_eq_coe_smul (K := ℂ) (a * u + b * v),
      smul_smul, smul_smul, smul_smul, smul_smul]
    change ((Real.sqrt a : ℂ) * (u : ℂ) * (Real.sqrt a : ℂ)) • ξ +
        ((Real.sqrt b : ℂ) * (v : ℂ) * (Real.sqrt b : ℂ)) • ξ =
      ((a * u + b * v : ℝ) : ℂ) • ξ
    rw [← add_smul]
    congr 1
    norm_cast
    rw [mul_right_comm (Real.sqrt a), Real.mul_self_sqrt ha,
      mul_right_comm (Real.sqrt b), Real.mul_self_sqrt hb]
  have hCAB : C.adjoint.comp (A.comp C) ≤ B := by
    rw [show C.adjoint.comp (A.comp C) = (a * x + b * y) • (1 : E₁ →L[ℂ] E₁) from hCAC_eq x y]
  have hhan := hf.hansen_le hf_nonneg hC_norm hA_sa hB_sa hsA hsB hCAB
  have hX_sp : spectrum ℝ X ⊆ Set.Ioi 0 :=
    (Algebra.algebraMap_eq_smul_one (A := E₁ →L[ℂ] E₁) x ▸
      spectrum_algebraMap_real_subset (R := E₁ →L[ℂ] E₁) x).trans
      (Set.singleton_subset_iff.mpr hx)
  have hY_sp : spectrum ℝ Y ⊆ Set.Ioi 0 :=
    (Algebra.algebraMap_eq_smul_one (A := E₁ →L[ℂ] E₁) y ▸
      spectrum_algebraMap_real_subset (R := E₁ →L[ℂ] E₁) y).trans
      (Set.singleton_subset_iff.mpr hy)
  have hA_cfc : cfc f A = blockOp (f x • (1 : E₁ →L[ℂ] E₁)) 0 0 (f y • (1 : E₁ →L[ℂ] E₁)) := by
    rw [show A = blockOp X 0 0 Y from rfl,
      cfc_blockOp_diag hX_sa hY_sa f (hf.continuousOn.mono hX_sp) (hf.continuousOn.mono hY_sp)
        (hf.continuousOn.mono hsA)]
    simp only [X, Y, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap_real]
  have hB_cfc : cfc f B = f (a * x + b * y) • (1 : E₁ →L[ℂ] E₁) := by
    rw [show B = algebraMap ℝ (E₁ →L[ℂ] E₁) (a * x + b * y) from
      (Algebra.algebraMap_eq_smul_one _).symm, cfc_algebraMap_real, Algebra.algebraMap_eq_smul_one]
  rw [hA_cfc, hB_cfc, show C.adjoint.comp ((blockOp (f x • (1 : E₁ →L[ℂ] E₁)) 0 0
      (f y • (1 : E₁ →L[ℂ] E₁))).comp C) = (a * f x + b * f y) • (1 : E₁ →L[ℂ] E₁) from
      hCAC_eq (f x) (f y)] at hhan
  let e : E₁ := WithLp.toLp 2 (fun _ : PUnit.{u + 1} ↦ (1 : ℂ))
  have he_re : RCLike.re ⟪e, e⟫_ℂ = 1 := by
    rw [PiLp.inner_apply]; simp [e]
  have hsa1 : IsSelfAdjoint ((a * f x + b * f y) • (1 : E₁ →L[ℂ] E₁)) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact cfc_predicate_algebraMap _
  have hsa2 : IsSelfAdjoint (f (a * x + b * y) • (1 : E₁ →L[ℂ] E₁)) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact cfc_predicate_algebraMap _
  have hpair := (le_iff_re_inner_le hsa1 hsa2).mp hhan e
  simp only [smul_apply, one_apply_eq_self, re_inner_real_smul_left, he_re, mul_one] at hpair
  exact hpair

/-- Transfer of universe-`0` operator monotonicity `IsOperatorMonotoneOn.{0}` to any
finite-dimensional complex Hilbert space $E$ in an arbitrary universe. -/
theorem IsOperatorMonotoneOn.cfc_le_of_finiteDimensional {J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{0} J f)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E]
    {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J) (hAB : A ≤ B) :
    cfc f A ≤ cfc f B := by
  let d : ℕ := Module.finrank ℂ E
  let U : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) := (stdOrthonormalBasis ℂ E).repr
  let Φ : (E →L[ℂ] E) ≃⋆ₐ[ℝ]
      (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
    { toEquiv := U.conjStarAlgEquiv.toEquiv
      map_mul' := U.conjStarAlgEquiv.map_mul'
      map_add' := U.conjStarAlgEquiv.map_add'
      map_smul' := fun r T ↦ by
        change U.conjStarAlgEquiv (r • T) = r • U.conjStarAlgEquiv T
        rw [real_smul_eq_coe_smul, map_smul, ← real_smul_eq_coe_smul]
      map_star' := U.conjStarAlgEquiv.map_star' }
  have hΦ_cont : Continuous Φ := LinearIsometryEquiv.continuous_conjStarAlgEquiv U
  have hΦ_le : ∀ {S T : E →L[ℂ] E}, S ≤ T ↔ Φ S ≤ Φ T := fun {S T} ↦ by
    change S ≤ T ↔ U.conjStarAlgEquiv S ≤ U.conjStarAlgEquiv T
    simp_rw [_root_.ContinuousLinearMap.le_def]
    have hpos : (U.conjStarAlgEquiv T - U.conjStarAlgEquiv S).IsPositive ↔
        (T - S).IsPositive := by
      have hconj : (U.conjStarAlgEquiv T - U.conjStarAlgEquiv S).toLinearMap =
          U.toLinearMap ∘ₗ (T - S).toLinearMap ∘ₗ U.symm.toLinearMap := by
        ext x
        simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
      rw [← isPositive_toLinearMap_iff, ← isPositive_toLinearMap_iff, hconj]
      exact LinearMap.isPositive_linearIsometryEquiv_conj_iff (T := (T - S).toLinearMap) U
    exact hpos.symm
  have hΦ_sa : ∀ {T : E →L[ℂ] E}, IsSelfAdjoint T → IsSelfAdjoint (Φ T) := fun hT ↦
    hT.map Φ.toStarAlgHom
  have hΦ_spec : ∀ T : E →L[ℂ] E, spectrum ℝ (Φ T) = spectrum ℝ T := fun T ↦
    AlgEquiv.spectrum_eq Φ.toAlgEquiv T
  have hΦ_cfc : ∀ {T : E →L[ℂ] E}, IsSelfAdjoint T → spectrum ℝ T ⊆ J →
      cfc f (Φ T) = Φ (cfc f T) := fun {T} hT hs ↦
    (Φ.toStarAlgHom.map_cfc f T (hf.continuousOn.mono hs) hΦ_cont hT (hΦ_sa hT)).symm
  have hle := hf.le (hΦ_sa hA) (hΦ_sa hB) ((hΦ_spec A).symm ▸ hsA) ((hΦ_spec B).symm ▸ hsB)
    (hΦ_le.mp hAB)
  rw [hΦ_cfc hA hsA, hΦ_cfc hB hsB] at hle
  exact hΦ_le.mpr hle

/-- Sharpness counterexample: the squaring map $x \mapsto x^2$ is continuous and scalar monotone on
$(0, \infty)$, yet is not operator monotone on $(0, \infty)$. -/
theorem not_isOperatorMonotoneOn_sq :
    ¬ IsOperatorMonotoneOn.{0} (Set.Ioi 0) (fun x : ℝ ↦ x ^ 2) := by
  intro hsq
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 2]]
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![1, 2]]
  have h := Matrix.not_sq_le_sq_fin_two (𝕜 := ℂ)
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) A₀
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) B₀
  have hAsp : IsStrictlyPositive A := (Matrix.toEuclideanCLM_isStrictlyPositive_iff A₀).mpr h.1
  have hBsp : IsStrictlyPositive B := (Matrix.toEuclideanCLM_isStrictlyPositive_iff B₀).mpr h.2.1
  have hsA : spectrum ℝ A ⊆ Set.Ioi 0 :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hAsp.isSelfAdjoint).mp hAsp
  have hsB : spectrum ℝ B ⊆ Set.Ioi 0 :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hBsp.isSelfAdjoint).mp hBsp
  have hAB : A ≤ B := (Matrix.toEuclideanCLM_le_iff A₀ B₀).mpr h.2.2.1
  have hle := hsq.le hAsp.isSelfAdjoint hBsp.isSelfAdjoint hsA hsB hAB
  rw [cfc_pow_id A 2 hAsp.isSelfAdjoint, cfc_pow_id B 2 hBsp.isSelfAdjoint] at hle
  have hA2 : A ^ 2 = Matrix.toEuclideanCLM (𝕜 := ℂ) (A₀ ^ 2) :=
    (map_pow (Matrix.toEuclideanCLM (𝕜 := ℂ)) A₀ 2).symm
  have hB2 : B ^ 2 = Matrix.toEuclideanCLM (𝕜 := ℂ) (B₀ ^ 2) :=
    (map_pow (Matrix.toEuclideanCLM (𝕜 := ℂ)) B₀ 2).symm
  rw [hA2, hB2, Matrix.toEuclideanCLM_le_iff] at hle
  exact h.2.2.2.1 hle

end ContinuousLinearMap

section MatrixBridge

open _root_.PaperLib.ContinuousLinearMap _root_.ContinuousLinearMap _root_.Matrix
open scoped MatrixOrder

namespace Matrix

private def submatrixStarAlgEquiv {m n : Type*} [Fintype m] [Fintype n] (e : n ≃ m) :
    Matrix m m ℂ ≃⋆ₐ[ℝ] Matrix n n ℂ where
  toFun A := A.submatrix e e
  invFun B := B.submatrix e.symm e.symm
  left_inv A := by ext i j; simp
  right_inv B := by ext i j; simp
  map_mul' A B := by
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e fun k ↦ A (e i) k * B k (e j)).symm
  map_add' A B := by ext; simp
  map_smul' r A := by ext; simp
  map_star' A := by ext; simp [star_eq_conjTranspose]

private lemma cfc_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (f : ℝ → ℝ) {A : Matrix m m ℂ}
    (hA : A.IsHermitian) :
    cfc f (A.submatrix e e) = (cfc f A).submatrix e e := by
  let Φ := submatrixStarAlgEquiv e
  have hΦ_cont : Continuous Φ := continuous_id.matrix_submatrix e e
  have hcont : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have hA_sa : IsSelfAdjoint A := isHermitian_iff_isSelfAdjoint.mpr hA
  have hAe_sa : IsSelfAdjoint (Φ A) := hA_sa.map Φ.toStarAlgHom
  exact (Φ.toStarAlgHom.map_cfc f A hcont hΦ_cont hA_sa hAe_sa).symm

private def toEuclideanCLMReal {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℂ ≃⋆ₐ[ℝ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) where
  toEquiv := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toEquiv
  map_mul' := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).map_mul'
  map_add' := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).map_add'
  map_smul' := fun r A ↦ by
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (r • A) = r • Matrix.toEuclideanCLM (𝕜 := ℂ) A
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
      ← ContinuousLinearMap.real_smul_eq_coe_smul]
  map_star' := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).map_star'

private lemma toEuclideanCLM_cfc {n : Type*} [Fintype n] [DecidableEq n] (f : ℝ → ℝ)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc f (Matrix.toEuclideanCLM (𝕜 := ℂ) A) = Matrix.toEuclideanCLM (𝕜 := ℂ) (cfc f A) := by
  let Φ := toEuclideanCLMReal (n := n)
  have hΦ_cont : Continuous Φ := Matrix.continuous_toEuclideanCLM
  have hcont : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have hA_sa : IsSelfAdjoint A := isHermitian_iff_isSelfAdjoint.mpr hA
  have hΦA_sa : IsSelfAdjoint (Φ A) := hA_sa.map Φ.toStarAlgHom
  exact (Φ.toStarAlgHom.map_cfc f A hcont hΦ_cont hA_sa hΦA_sa).symm

/-- Matrix Loewner monotonicity from operator monotonicity: if $f$ is operator monotone on $J$ at
universe level $0$, and $A, B \in M_n(\mathbb{C})$ are Hermitian with $\sigma_{\mathbb{R}}(A),
\sigma_{\mathbb{R}}(B) \subseteq J$ and $A \le B$, then $f(A) \le f(B)$. -/
theorem isOperatorMonotoneOn_le {n : Type*} [Fintype n] [DecidableEq n]
    {J : Set ℝ} {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{0} J f)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J) (hAB : A ≤ B) :
    cfc f A ≤ cfc f B := by
  let Φ := toEuclideanCLMReal (n := n)
  have hA_sa : IsSelfAdjoint A := isHermitian_iff_isSelfAdjoint.mpr hA
  have hB_sa : IsSelfAdjoint B := isHermitian_iff_isSelfAdjoint.mpr hB
  have hAsa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) A) := hA_sa.map Φ.toStarAlgHom
  have hBsa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) B) := hB_sa.map Φ.toStarAlgHom
  have hsA' : spectrum ℝ (Matrix.toEuclideanCLM (𝕜 := ℂ) A) ⊆ J := by
    change spectrum ℝ (Φ.toAlgEquiv A) ⊆ J
    rwa [AlgEquiv.spectrum_eq Φ.toAlgEquiv A]
  have hsB' : spectrum ℝ (Matrix.toEuclideanCLM (𝕜 := ℂ) B) ⊆ J := by
    change spectrum ℝ (Φ.toAlgEquiv B) ⊆ J
    rwa [AlgEquiv.spectrum_eq Φ.toAlgEquiv B]
  have hle := hf.cfc_le_of_finiteDimensional hAsa hBsa hsA' hsB'
    ((Matrix.toEuclideanCLM_le_iff A B).mpr hAB)
  rw [toEuclideanCLM_cfc f hA, toEuclideanCLM_cfc f hB, Matrix.toEuclideanCLM_le_iff] at hle
  exact hle

private lemma submatrix_mul_submatrix {p q r p' q' r' : Type*} [Fintype q] [Fintype q']
    (ep : p' ≃ p) (eq : q' ≃ q) (er : r' ≃ r) (X : Matrix p q ℂ) (Y : Matrix q r ℂ) :
    X.submatrix ep eq * Y.submatrix eq er = (X * Y).submatrix ep er := by
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply]
  exact Equiv.sum_comp eq fun k ↦ X (ep i) k * Y k (er j)

private lemma toContinuousLinearMap_toEuclideanLin_comp
    {p q r : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) (Y : Matrix (Fin q) (Fin r) ℂ) :
    X.toEuclideanLin.toContinuousLinearMap ∘L Y.toEuclideanLin.toContinuousLinearMap =
      (X * Y).toEuclideanLin.toContinuousLinearMap := by
  ext v i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma conj_toEuclideanCLM {p q : ℕ}
    (C : Matrix (Fin p) (Fin q) ℂ) (M : Matrix (Fin p) (Fin p) ℂ) :
    Cᴴ.toEuclideanLin.toContinuousLinearMap ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) M ∘L
        C.toEuclideanLin.toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Cᴴ * M * C) := by
  have hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M = M.toEuclideanLin.toContinuousLinearMap := by
    ext v i; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  rw [hM, toContinuousLinearMap_toEuclideanLin_comp, toContinuousLinearMap_toEuclideanLin_comp,
    ← Matrix.mul_assoc]
  ext v i; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]

/-- **Matrix Hansen's inequality**: if $f \colon (0, \infty) \to [0, \infty)$ is operator monotone
on $(0, \infty)$ at universe level $0$ and nonnegative on $(0, \infty)$, $A \in M_m(\mathbb{C})$
and $B \in M_n(\mathbb{C})$ are positive definite, and $C \in M_{m \times n}(\mathbb{C})$
satisfies $C^{\mathrm{H}} C \le \mathbf{1}_n$ and $C^{\mathrm{H}} A C \le B$, then
$C^{\mathrm{H}} f(A) C \le f(B)$. -/
theorem hansen_le_of_isOperatorMonotoneOn {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{0} (Set.Ioi 0) f)
    (hf_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x)
    {C : Matrix m n ℂ} (hC : Cᴴ * C ≤ 1)
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hCAB : Cᴴ * A * C ≤ B) :
    Cᴴ * cfc f A * C ≤ cfc f B := by
  let dm := Fintype.card m
  let dn := Fintype.card n
  let em : Fin dm ≃ m := (Fintype.equivFin m).symm
  let en : Fin dn ≃ n := (Fintype.equivFin n).symm
  let A' : Matrix (Fin dm) (Fin dm) ℂ := A.submatrix em em
  let B' : Matrix (Fin dn) (Fin dn) ℂ := B.submatrix en en
  let C' : Matrix (Fin dm) (Fin dn) ℂ := C.submatrix em en
  have hCC'_eq : C'ᴴ * C' = (Cᴴ * C).submatrix en en := by
    rw [show C'ᴴ = Cᴴ.submatrix en em from rfl]
    exact submatrix_mul_submatrix en em en Cᴴ C
  have hCAC'_eq : C'ᴴ * A' * C' = (Cᴴ * A * C).submatrix en en := by
    rw [show C'ᴴ = Cᴴ.submatrix en em from rfl, submatrix_mul_submatrix en em em Cᴴ A,
      submatrix_mul_submatrix en em en (Cᴴ * A) C]
  have hC' : C'ᴴ * C' ≤ 1 := by
    rw [Matrix.le_iff, show (1 : Matrix (Fin dn) (Fin dn) ℂ) - C'ᴴ * C' =
      (1 - Cᴴ * C).submatrix en en from by
      ext i j; simp [hCC'_eq, Matrix.one_apply, en.injective.eq_iff]]
    exact (posSemidef_submatrix_equiv (M := 1 - Cᴴ * C) en).mpr (Matrix.le_iff.mp hC)
  have hA' : A'.PosDef := hA.submatrix em.injective
  have hB' : B'.PosDef := hB.submatrix en.injective
  have hCAB' : C'ᴴ * A' * C' ≤ B' := by
    rw [Matrix.le_iff, show B' - C'ᴴ * A' * C' = (B - Cᴴ * A * C).submatrix en en from by
      simp [B', hCAC'_eq]; rfl]
    exact (posSemidef_submatrix_equiv (M := B - Cᴴ * A * C) en).mpr (Matrix.le_iff.mp hCAB)
  let TC : EuclideanSpace ℂ (Fin dn) →L[ℂ] EuclideanSpace ℂ (Fin dm) :=
    C'.toEuclideanLin.toContinuousLinearMap
  let TA : EuclideanSpace ℂ (Fin dm) →L[ℂ] EuclideanSpace ℂ (Fin dm) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) A'
  let TB : EuclideanSpace ℂ (Fin dn) →L[ℂ] EuclideanSpace ℂ (Fin dn) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) B'
  have hTC_adj : TC.adjoint = C'ᴴ.toEuclideanLin.toContinuousLinearMap := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change ⟪C'ᴴ.toEuclideanLin x, y⟫_ℂ = ⟪x, C'.toEuclideanLin y⟫_ℂ
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hTC_sq : TC.adjoint ∘L TC = Matrix.toEuclideanCLM (𝕜 := ℂ) (C'ᴴ * C') := by
    rw [hTC_adj]
    simpa only [map_one, one_def, id_comp, Matrix.mul_one] using conj_toEuclideanCLM C' 1
  have hTC_norm : ‖TC‖ ≤ 1 := by
    refine ((contraction_blockOp_tfae TC).out 2 1).mp ?_
    rw [hTC_sq, show (1 : EuclideanSpace ℂ (Fin dn) →L[ℂ] EuclideanSpace ℂ (Fin dn)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin dn) (Fin dn) ℂ) from
      (map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))).symm, Matrix.toEuclideanCLM_le_iff]
    exact hC'
  have hTA_sp : IsStrictlyPositive TA := (Matrix.toEuclideanCLM_isStrictlyPositive_iff A').mpr hA'
  have hTB_sp : IsStrictlyPositive TB := (Matrix.toEuclideanCLM_isStrictlyPositive_iff B').mpr hB'
  have hsTA : spectrum ℝ TA ⊆ Set.Ioi 0 :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos TA hTA_sp.isSelfAdjoint).mp hTA_sp
  have hsTB : spectrum ℝ TB ⊆ Set.Ioi 0 :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos TB hTB_sp.isSelfAdjoint).mp hTB_sp
  have hTCAB : TC.adjoint.comp (TA.comp TC) ≤ TB := by
    change TC.adjoint ∘L TA ∘L TC ≤ TB
    rw [hTC_adj, conj_toEuclideanCLM C' A']
    exact (Matrix.toEuclideanCLM_le_iff _ _).mpr hCAB'
  have hhan := hf.hansen_le hf_nonneg hTC_norm hTA_sp.isSelfAdjoint hTB_sp.isSelfAdjoint
    hsTA hsTB hTCAB
  have hTCfAT : TC.adjoint ∘L cfc f TA ∘L TC =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (C'ᴴ * cfc f A' * C') := by
    rw [hTC_adj, show TA = Matrix.toEuclideanCLM (𝕜 := ℂ) A' from rfl,
      toEuclideanCLM_cfc f hA'.isHermitian, conj_toEuclideanCLM C' (cfc f A')]
  change TC.adjoint ∘L cfc f TA ∘L TC ≤ cfc f TB at hhan
  rw [hTCfAT, show TB = Matrix.toEuclideanCLM (𝕜 := ℂ) B' from rfl,
    toEuclideanCLM_cfc f hB'.isHermitian, Matrix.toEuclideanCLM_le_iff] at hhan
  rw [cfc_submatrix_equiv em f hA.isHermitian, cfc_submatrix_equiv en f hB.isHermitian,
    show C'ᴴ = Cᴴ.submatrix en em from rfl, submatrix_mul_submatrix en em em Cᴴ (cfc f A),
    submatrix_mul_submatrix en em en (Cᴴ * cfc f A) C] at hhan
  rw [Matrix.le_iff] at hhan ⊢
  change ((cfc f B - Cᴴ * cfc f A * C).submatrix en en).PosSemidef at hhan
  exact (posSemidef_submatrix_equiv (M := cfc f B - Cᴴ * cfc f A * C) en).mp hhan

end Matrix

end MatrixBridge

end PaperLib
