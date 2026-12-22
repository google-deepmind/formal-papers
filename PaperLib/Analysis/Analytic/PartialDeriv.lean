module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import PaperLib.Data.Finset.MultiIndex

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.IteratedFDeriv.SymmetricFinite
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.ImplicitFunction
import TauCeti.Analysis.Complex.PiBall

/-!
# Scalar Complexification, Coordinate Partial Derivatives, and Constant-Rank Factorization

This module provides the finite-dimensional coordinate differentiation, scalar-embedding,
real-analytic complexification, real-slice identity, and constant-rank holomorphic factorization
tools used to pass between real-analytic maps on $\mathbb{R}^d$ and holomorphic maps on open
neighborhoods in $\mathbb{C}^d$.

## Main definitions

* `cplxEmbed`, `cplxEmbedCLM`, `cplxEmbedSymm`, `cplxEmbedSymmCLM`: canonical isometric ring
  embedding $\mathbb{K} \hookrightarrow \mathbb{C}$ for `[RCLike 𝕜]` together with its
  continuous $\mathbb{R}$-linear retraction $\mathbb{C} \to \mathbb{K}$.
* `ofRealPi`, `ofRealPiCLM`: isometric real-slice inclusion
  $\mathbb{R}^d \hookrightarrow \mathbb{C}^d$.
* `MultiIndex.coordList`, `MultiIndex.coordFun`, `partialDerivVec`: canonical coordinate index
  sequence of length `α.degree` and multi-index coordinate partial derivative
  $\partial^\alpha f = D^{|\alpha|} f(x)(e_{\sigma(0)}, \dots, e_{\sigma(|\alpha|-1)})$.

## Main results

* `cplxEmbed_apply`, `cplxEmbed_re`, `cplxEmbed_im`, `cplxEmbed_ofReal`, `cplxEmbedCLM_apply`,
  `norm_cplxEmbed`, `cplxEmbed_injective`, `cplxEmbedSymm_apply`, `cplxEmbedSymmCLM_apply`,
  `cplxEmbedSymm_cplxEmbed`, `cplxEmbed_cplxEmbedSymm`, `norm_cplxEmbedSymm_le`,
  `cplxEmbedSymm_mul_cplxEmbed`, `cplxEmbedSymm_ofReal`: basic algebraic and norm API for
  `cplxEmbed` and `cplxEmbedSymm`.
* `ofRealPi_apply`, `ofRealPiCLM_apply`, `ofRealPi_zero`, `ofRealPi_add`, `ofRealPi_sub`,
  `ofRealPi_smul`, `ofRealPi_single`, `norm_ofRealPi`, `dist_ofRealPi`, `isometry_ofRealPi`,
  `continuous_ofRealPi`, `ofRealPi_injective`: algebraic and metric API for `ofRealPi`.
* `MultiIndex.card_coordFun_eq`, `partialDerivVec_def`, `partialDerivVec_zero`,
  `partialDerivVec_congr_of_eventuallyEq`, `partialDerivVec_zero_fun`, `partialDerivVec_add`,
  `partialDerivVec_neg`, `partialDerivVec_smul`, `partialDerivVec_single_add`,
  `partialDerivVec_eq_ofReal`: multiplicity, germ invariance, linearity, differentiation step, and
  holomorphic-extension compatibility of `partialDerivVec`.
* `partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff`, `norm_partialDerivVec_le_of_bound`,
  `norm_partialDerivVec_real_le_of_bound`: exact combinatorial bridge $\partial^\alpha F(c) =
  \alpha! \, c_\alpha(F, c)$ to `Complex.holomorphicTaylorCoeff` and Cauchy derivative bounds.
* `PaperLib.Analysis.Analytic.exists_complexification_of_analyticAt`: complexification of
  real-analytic maps into a complex Banach space.
* `PaperLib.Analysis.Analytic.analyticOnNhd_eqOn_zero_of_realSlice`: multivariable identity
  theorem from the totally real slice $\mathbb{R}^d \subset \mathbb{C}^d$.
* `PaperLib.Analysis.Analytic.finrank_range_le_of_realSlice_finrank_le`,
  `PaperLib.Analysis.Analytic.holomorphic_constant_rank_factor`: complex Jacobian rank propagation
  from the real slice and local constant-rank holomorphic factorization.
-/

public section

open Filter Finset Function Metric Set Topology

/-! ### Section 1: Scalar Complexification Embedding and Real-Slice Inclusion -/

section Embeddings

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Canonical isometric ring embedding $\mathbb{K} \hookrightarrow \mathbb{C}$ for `[RCLike 𝕜]`,
sending $c \mapsto \mathrm{Re}(c) + i\,\mathrm{Im}(c)$. -/
@[expose] def cplxEmbed : 𝕜 →+* ℂ where
  toFun c := (RCLike.re c : ℂ) + Complex.I * (RCLike.im c : ℂ)
  map_one' := by simp
  map_mul' a b := by
    rw [RCLike.mul_re, RCLike.mul_im]
    apply Complex.ext <;> simp
  map_zero' := by simp
  map_add' a b := by simp only [map_add, Complex.ofReal_add]; ring

/-- Definitional unfolding of `cplxEmbed`. -/
theorem cplxEmbed_apply (c : 𝕜) :
    cplxEmbed 𝕜 c = (RCLike.re c : ℂ) + Complex.I * (RCLike.im c : ℂ) := rfl

@[simp] theorem cplxEmbed_re (c : 𝕜) : (cplxEmbed 𝕜 c).re = RCLike.re c := by
  simp [cplxEmbed_apply]

@[simp] theorem cplxEmbed_im (c : 𝕜) : (cplxEmbed 𝕜 c).im = RCLike.im c := by
  simp [cplxEmbed_apply]

@[simp] theorem cplxEmbed_ofReal (r : ℝ) : cplxEmbed 𝕜 (r : 𝕜) = (r : ℂ) := by
  simp [cplxEmbed_apply]

/-- `cplxEmbed 𝕜` as a continuous `ℝ`-linear map. -/
@[expose] noncomputable def cplxEmbedCLM : 𝕜 →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp RCLike.reCLM) +
    ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp RCLike.imCLM)

@[simp] theorem cplxEmbedCLM_apply (c : 𝕜) : cplxEmbedCLM 𝕜 c = cplxEmbed 𝕜 c := by
  simp [cplxEmbedCLM, cplxEmbed_apply, smul_eq_mul]

/-- `cplxEmbed 𝕜` is isometric on `𝕜`. -/
@[simp] theorem norm_cplxEmbed (c : 𝕜) : ‖cplxEmbed 𝕜 c‖ = ‖c‖ := by
  have hsq : ‖cplxEmbed 𝕜 c‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, cplxEmbed_re, cplxEmbed_im,
      RCLike.norm_sq_eq_def]
  nlinarith [norm_nonneg (cplxEmbed 𝕜 c), norm_nonneg c]

/-- `cplxEmbed 𝕜` is injective. -/
theorem cplxEmbed_injective : Function.Injective (cplxEmbed 𝕜) :=
  (injective_iff_map_eq_zero _).mpr fun c hc ↦
    norm_eq_zero.mp (by rw [← norm_cplxEmbed 𝕜 c, hc, norm_zero])

/-- `ℝ`-linear left inverse `ℂ →ₗ[ℝ] 𝕜` to `cplxEmbed 𝕜`, sending
$z \mapsto \mathrm{Re}(z) + \mathrm{Im}(z)\cdot I_{\mathbb{K}}$. -/
@[expose] def cplxEmbedSymm : ℂ →ₗ[ℝ] 𝕜 where
  toFun z := (z.re : 𝕜) + z.im • (RCLike.I : 𝕜)
  map_add' z w := by simp only [Complex.add_re, Complex.add_im, RCLike.ofReal_add, add_smul]; abel
  map_smul' r z := by
    simp [Complex.mul_re, Complex.mul_im, RCLike.real_smul_eq_coe_mul, mul_assoc]

/-- Definitional unfolding of `cplxEmbedSymm`. -/
theorem cplxEmbedSymm_apply (z : ℂ) :
    cplxEmbedSymm 𝕜 z = (z.re : 𝕜) + z.im • (RCLike.I : 𝕜) := rfl

/-- `cplxEmbedSymm 𝕜` as a continuous `ℝ`-linear map. -/
@[expose] noncomputable def cplxEmbedSymmCLM : ℂ →L[ℝ] 𝕜 :=
  (RCLike.ofRealCLM.comp Complex.reCLM) + Complex.imCLM.smulRight (RCLike.I : 𝕜)

@[simp] theorem cplxEmbedSymmCLM_apply (z : ℂ) : cplxEmbedSymmCLM 𝕜 z = cplxEmbedSymm 𝕜 z := rfl

@[simp] theorem cplxEmbedSymm_cplxEmbed (c : 𝕜) : cplxEmbedSymm 𝕜 (cplxEmbed 𝕜 c) = c := by
  rw [cplxEmbedSymm_apply, cplxEmbed_re, cplxEmbed_im, RCLike.real_smul_eq_coe_mul,
    RCLike.re_add_im]

/-- On `ℂ` scalars satisfying the reality condition (`I = 0 → z.im = 0`), `cplxEmbed 𝕜` is a right
inverse to `cplxEmbedSymm 𝕜`. -/
theorem cplxEmbed_cplxEmbedSymm {z : ℂ} (hz : (RCLike.I : 𝕜) = 0 → z.im = 0) :
    cplxEmbed 𝕜 (cplxEmbedSymm 𝕜 z) = z := by
  apply Complex.ext
  · rw [cplxEmbed_re, cplxEmbedSymm_apply, map_add, RCLike.ofReal_re, RCLike.smul_re, RCLike.I_re,
      mul_zero, add_zero]
  · rw [cplxEmbed_im, cplxEmbedSymm_apply, map_add, RCLike.ofReal_im, zero_add, RCLike.smul_im]
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
    · simp [hI, hz hI]
    · simp [hI]

/-- `cplxEmbedSymm 𝕜` is a contraction on `ℂ`. -/
theorem norm_cplxEmbedSymm_le (z : ℂ) : ‖cplxEmbedSymm 𝕜 z‖ ≤ ‖z‖ := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · rw [cplxEmbedSymm_apply, hI, smul_zero, add_zero, RCLike.norm_ofReal]
    exact Complex.abs_re_le_norm z
  · rw [← norm_cplxEmbed 𝕜, cplxEmbed_cplxEmbedSymm 𝕜 (fun h ↦ by simp [h] at hI)]

/-- `cplxEmbedSymm 𝕜` respects multiplication by `cplxEmbed 𝕜 c` under the reality condition. -/
theorem cplxEmbedSymm_mul_cplxEmbed {c : 𝕜} {z : ℂ} (hz : (RCLike.I : 𝕜) = 0 → z.im = 0) :
    cplxEmbedSymm 𝕜 (cplxEmbed 𝕜 c * z) = c * cplxEmbedSymm 𝕜 z := by
  apply cplxEmbed_injective 𝕜
  have h1 := cplxEmbed_cplxEmbedSymm 𝕜 (z := cplxEmbed 𝕜 c * z) fun hI ↦ by
    have him : RCLike.im c = 0 := by
      have h := RCLike.re_add_im c; rw [hI, mul_zero, add_zero] at h; rw [← h, RCLike.ofReal_im]
    simp [Complex.mul_im, hz hI, him]
  rw [h1, map_mul, cplxEmbed_cplxEmbedSymm 𝕜 hz]

@[simp] theorem cplxEmbedSymm_ofReal (r : ℝ) : cplxEmbedSymm 𝕜 (r : ℂ) = (r : 𝕜) := by
  simp [cplxEmbedSymm_apply]

end Embeddings

section RealSlice

/-- Canonical real-slice inclusion $\mathbb{R}^d \hookrightarrow \mathbb{C}^d$ sending
$x \mapsto (i \mapsto (x_i : \mathbb{C}))$. -/
@[expose] def ofRealPi {d : ℕ} (x : Fin d → ℝ) : Fin d → ℂ := fun i ↦ (x i : ℂ)

/-- Continuous `ℝ`-linear map realizing `ofRealPi`. -/
@[expose] noncomputable def ofRealPiCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.piMap fun _ : Fin d ↦ Complex.ofRealCLM

@[simp] theorem ofRealPi_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    ofRealPi x i = (x i : ℂ) := rfl

@[simp] theorem ofRealPiCLM_apply {d : ℕ} (x : Fin d → ℝ) : ofRealPiCLM d x = ofRealPi x := rfl

@[simp] theorem ofRealPi_zero {d : ℕ} : ofRealPi (0 : Fin d → ℝ) = 0 := by ext; simp

@[simp] theorem ofRealPi_add {d : ℕ} (x y : Fin d → ℝ) :
    ofRealPi (x + y) = ofRealPi x + ofRealPi y := by ext i; simp

@[simp] theorem ofRealPi_sub {d : ℕ} (x y : Fin d → ℝ) :
    ofRealPi (x - y) = ofRealPi x - ofRealPi y := by ext i; simp

@[simp] theorem ofRealPi_smul {d : ℕ} (r : ℝ) (x : Fin d → ℝ) :
    ofRealPi (r • x) = r • ofRealPi x := by ext i; simp [Complex.real_smul]

@[simp] theorem ofRealPi_single {d : ℕ} (i : Fin d) (r : ℝ) :
    ofRealPi (Pi.single i r) = Pi.single i (r : ℂ) := by
  ext j; by_cases h : j = i <;> simp [h]

@[simp] theorem norm_ofRealPi {d : ℕ} (x : Fin d → ℝ) : ‖ofRealPi x‖ = ‖x‖ := by
  simp only [Pi.norm_def, ofRealPi_apply, Complex.nnNorm_real]

@[simp] theorem dist_ofRealPi {d : ℕ} (x y : Fin d → ℝ) :
    dist (ofRealPi x) (ofRealPi y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← ofRealPi_sub, norm_ofRealPi]

/-- `ofRealPi` is an isometry. -/
theorem isometry_ofRealPi (d : ℕ) : Isometry (ofRealPi (d := d)) :=
  Isometry.of_dist_eq fun x y ↦ dist_ofRealPi x y

/-- `ofRealPi` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofRealPi (d : ℕ) : Continuous (ofRealPi (d := d)) :=
  (isometry_ofRealPi d).continuous

/-- `ofRealPi` is injective. -/
theorem ofRealPi_injective (d : ℕ) : Function.Injective (ofRealPi (d := d)) :=
  (isometry_ofRealPi d).injective

end RealSlice

/-! ### Section 2: Multivariate Partial Derivatives and Cauchy--Taylor Bridge -/

section PartialDerivVec

/-- Flattened coordinate list with each coordinate `i : Fin d` repeated `α i` times. -/
@[expose] def MultiIndex.coordList {d : ℕ} (α : MultiIndex d) : List (Fin d) :=
  (List.ofFn fun i : Fin d ↦ List.replicate (α i) i).flatten

private lemma length_coordList {d : ℕ} (α : MultiIndex d) :
    α.coordList.length = α.degree := by
  rw [MultiIndex.coordList, List.length_flatten, List.map_ofFn, List.sum_ofFn,
    MultiIndex.degree_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma count_coordList {d : ℕ} (α : MultiIndex d) (j : Fin d) :
    α.coordList.count j = α j := by
  rw [MultiIndex.coordList, List.count_flatten, List.map_ofFn, List.sum_ofFn,
    Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [List.count_replicate, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Canonical coordinate index sequence of length `α.degree` in which each coordinate `j : Fin d`
appears with multiplicity `α j`. -/
@[expose] def MultiIndex.coordFun {d : ℕ} (α : MultiIndex d) : Fin α.degree → Fin d :=
  fun k ↦ α.coordList[k.val]'(by rw [length_coordList]; exact k.isLt)

/-- Fiber cardinality of `Fin.cons i a` at `j`. -/
private lemma card_fiber_cons {d m : ℕ} (i j : Fin d) (a : Fin m → Fin d) :
    Fintype.card {k : Fin (m + 1) // Fin.cons (α := fun _ ↦ Fin d) i a k = j} =
      (if j = i then 1 else 0) + Fintype.card {k : Fin m // a k = j} := by
  simp only [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, eq_comm (a := i) (b := j)]

private lemma card_filter_eq_count_list {d : ℕ} (j : Fin d) :
    ∀ l : List (Fin d), Fintype.card {k : Fin l.length // l[k.val] = j} = l.count j
  | [] => by simp
  | a :: t => by
    rw [Fintype.card_subtype, Finset.card_filter]
    change (∑ i : Fin (t.length + 1), if (a :: t)[i.val] = j then 1 else 0) = List.count j (a :: t)
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin t.length, if (a :: t)[i.succ.val] = j then 1 else 0) = t.count j := by
      simpa only [Fin.val_succ, List.getElem_cons_succ, ← Finset.card_filter,
        ← Fintype.card_subtype] using card_filter_eq_count_list j t
    rw [htail, List.count_cons]
    by_cases h : a = j
    · simp [h, add_comm]
    · simp [h]

/-- Each coordinate `j : Fin d` appears exactly `α j` times in `α.coordFun`. -/
theorem MultiIndex.card_coordFun_eq {d : ℕ} (α : MultiIndex d) (j : Fin d) :
    Fintype.card {k : Fin α.degree // α.coordFun k = j} = α j := by
  rw [← count_coordList α j, ← card_filter_eq_count_list j α.coordList]
  have hcast : ∀ (m : ℕ) (hm : m = α.coordList.length)
      (f : Fin m → Fin d), (∀ k, f k = α.coordList[k.val]'(hm ▸ k.isLt)) →
      Fintype.card {k : Fin m // f k = j} =
        Fintype.card {k : Fin α.coordList.length // α.coordList[k.val] = j} := by
    rintro _ rfl f hf
    exact Fintype.card_congr
      { toFun k := ⟨k.val, (hf k.val).symm.trans k.property⟩
        invFun k := ⟨k.val, (hf k.val).trans k.property⟩
        left_inv _ := rfl, right_inv _ := rfl }
  exact hcast α.degree (length_coordList α).symm α.coordFun fun _ ↦ rfl

private lemma exists_perm_comp_eq_of_card_eq {d m : ℕ} {a b : Fin m → Fin d}
    (h : ∀ j : Fin d, Fintype.card {k // a k = j} = Fintype.card {k // b k = j}) :
    ∃ σ : Equiv.Perm (Fin m), a ∘ σ = b := by
  let e : ∀ j : Fin d, {k // a k = j} ≃ {k // b k = j} :=
    fun j ↦ Classical.choice ⟨Fintype.equivOfCardEq (h j)⟩
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sigmaFiberEquiv b).symm.trans
      ((Equiv.sigmaCongrRight fun j ↦ (e j).symm).trans (Equiv.sigmaFiberEquiv a))
  refine ⟨σ, funext fun k ↦ ?_⟩
  have h1 : ∀ s : Σ j, {k // a k = j}, a (Equiv.sigmaFiberEquiv a s) = s.1 := fun s ↦ s.2.property
  have h2 := h1 ((Equiv.sigmaCongrRight fun j ↦ (e j).symm) ((Equiv.sigmaFiberEquiv b).symm k))
  change a (Equiv.sigmaFiberEquiv a
    ((Equiv.sigmaCongrRight fun j ↦ (e j).symm) ((Equiv.sigmaFiberEquiv b).symm k))) = b k
  rw [h2]; exact ((Equiv.sigmaFiberEquiv b).symm k).2.property

/-- Coordinate multi-index partial derivative $\partial^\alpha f$ of `f : (Fin d → 𝕜) → F`, defined
by evaluating `iteratedFDeriv 𝕜 α.degree f x` on the canonical tuple of standard basis vectors with
multiplicity `α`. -/
@[expose] noncomputable def partialDerivVec (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {d : ℕ}
    (α : MultiIndex d) (f : (Fin d → 𝕜) → F) : (Fin d → 𝕜) → F :=
  fun x ↦ iteratedFDeriv 𝕜 α.degree f x fun k ↦ Pi.single (α.coordFun k) 1

/-- Definitional unfolding of `partialDerivVec`. -/
theorem partialDerivVec_def (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {d : ℕ}
    (α : MultiIndex d) (f : (Fin d → 𝕜) → F) (x : Fin d → 𝕜) :
    partialDerivVec 𝕜 α f x =
      iteratedFDeriv 𝕜 α.degree f x fun k ↦ Pi.single (α.coordFun k) 1 := rfl

section PartialDerivBasic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {d : ℕ}

/-- The zeroth multi-index partial derivative is the function itself. -/
@[simp, grind =]
theorem partialDerivVec_zero (f : (Fin d → 𝕜) → F) (x : Fin d → 𝕜) :
    partialDerivVec 𝕜 (0 : MultiIndex d) f x = f x := by
  have hcast : ∀ (m : ℕ), m = 0 → ∀ (v : Fin m → Fin d → 𝕜),
      iteratedFDeriv 𝕜 m f x v = f x := by
    rintro _ rfl v; exact iteratedFDeriv_zero_apply v
  rw [partialDerivVec_def]
  exact hcast (0 : MultiIndex d).degree MultiIndex.degree_zero _

/-- `partialDerivVec` depends only on the germ of `f` at `x`. -/
theorem partialDerivVec_congr_of_eventuallyEq {f g : (Fin d → 𝕜) → F} {x : Fin d → 𝕜}
    (h : f =ᶠ[𝓝 x] g) (α : MultiIndex d) :
    partialDerivVec 𝕜 α f x = partialDerivVec 𝕜 α g x := by
  rw [partialDerivVec_def, partialDerivVec_def,
    (Filter.EventuallyEq.iteratedFDeriv 𝕜 h α.degree).self_of_nhds]

@[simp] theorem partialDerivVec_zero_fun (α : MultiIndex d) (x : Fin d → 𝕜) :
    partialDerivVec 𝕜 α (0 : (Fin d → 𝕜) → F) x = 0 := by simp [partialDerivVec_def]

/-- Additivity of `partialDerivVec` at a point of `ContDiffAt 𝕜 α.degree`. -/
theorem partialDerivVec_add {f g : (Fin d → 𝕜) → F} {x : Fin d → 𝕜} {α : MultiIndex d}
    (hf : ContDiffAt 𝕜 α.degree f x) (hg : ContDiffAt 𝕜 α.degree g x) :
    partialDerivVec 𝕜 α (f + g) x = partialDerivVec 𝕜 α f x + partialDerivVec 𝕜 α g x := by
  simp only [partialDerivVec_def, iteratedFDeriv_add_apply hf hg, add_apply]

/-- Negation commutes with `partialDerivVec`. -/
@[simp] theorem partialDerivVec_neg (α : MultiIndex d) (f : (Fin d → 𝕜) → F) (x : Fin d → 𝕜) :
    partialDerivVec 𝕜 α (-f) x = -partialDerivVec 𝕜 α f x := by
  simp only [partialDerivVec_def, iteratedFDeriv_neg_apply, neg_apply]

/-- Constant scalar multiplication commutes with `partialDerivVec` at `ContDiffAt 𝕜 α.degree`. -/
theorem partialDerivVec_smul {f : (Fin d → 𝕜) → F} {x : Fin d → 𝕜} {α : MultiIndex d}
    (c : 𝕜) (hf : ContDiffAt 𝕜 α.degree f x) :
    partialDerivVec 𝕜 α (c • f) x = c • partialDerivVec 𝕜 α f x := by
  simp only [partialDerivVec_def, iteratedFDeriv_const_smul_apply hf, smul_apply]

/-- Incrementing coordinate `i` of `α` differentiates `partialDerivVec 𝕜 α f` in the `i`-th
coordinate direction, at any point where `f` is `C^{|α| + 1}` (over `ℝ` or `ℂ`). -/
theorem partialDerivVec_single_add [IsRCLikeNormedField 𝕜] {f : (Fin d → 𝕜) → F}
    {x : Fin d → 𝕜} (i : Fin d) (α : MultiIndex d)
    (hf : ContDiffAt 𝕜 (α.degree + 1 : ℕ) f x) :
    partialDerivVec 𝕜 (Pi.single i 1 + α) f x =
      fderiv 𝕜 (partialDerivVec 𝕜 α f) x (Pi.single i 1) := by
  let β : MultiIndex d := Pi.single i 1 + α
  have hdeg : β.degree = α.degree + 1 := by
    change (Pi.single i 1 + α : MultiIndex d).degree = α.degree + 1
    rw [MultiIndex.degree_add, MultiIndex.degree_single, add_comm]
  let e : Fin β.degree ≃ Fin (α.degree + 1) := finCongr hdeg
  let a : Fin (α.degree + 1) → Fin d := fun k ↦ β.coordFun (e.symm k)
  let b : Fin (α.degree + 1) → Fin d := Fin.cons (α := fun _ ↦ Fin d) i α.coordFun
  have hcard (j : Fin d) : Fintype.card {k // a k = j} = Fintype.card {k // b k = j} := by
    have ha : Fintype.card {k // a k = j} = β j := by
      rw [← MultiIndex.card_coordFun_eq β j]
      exact Fintype.card_congr
        { toFun k := ⟨e.symm k.val, k.property⟩
          invFun k := ⟨e k.val, by simpa [a] using k.property⟩
          left_inv k := Subtype.ext (e.apply_symm_apply k.val)
          right_inv k := Subtype.ext (e.symm_apply_apply k.val) }
    have hb : Fintype.card {k // b k = j} = β j := by
      dsimp [b]; rw [card_fiber_cons, MultiIndex.card_coordFun_eq]
      by_cases hji : j = i <;> simp [β, hji, add_comm]
    rw [ha, hb]
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_card_eq hcard
  have hcast : ∀ (m : ℕ) (hm : m = α.degree + 1) (c : Fin m → Fin d),
      iteratedFDeriv 𝕜 m f x (fun k ↦ Pi.single (c k) 1) =
        iteratedFDeriv 𝕜 (α.degree + 1) f x (fun k ↦ Pi.single (c ((finCongr hm).symm k)) 1) := by
    rintro _ rfl c; rfl
  change partialDerivVec 𝕜 β f x = _
  rw [partialDerivVec_def, hcast β.degree hdeg β.coordFun]
  change iteratedFDeriv 𝕜 (α.degree + 1) f x (fun k ↦ Pi.single (a k) 1) = _
  rw [← hf.iteratedFDeriv_comp_perm_of_le (by rw [minSmoothness_of_isRCLikeNormedField])
    (fun k ↦ Pi.single (a k) 1) σ]
  have hfun : (fun k ↦ Pi.single (a k) (1 : 𝕜)) ∘ σ =
      fun k ↦ Pi.single (M := fun _ ↦ 𝕜) (b k) (1 : 𝕜) := by
    funext k; simp only [Function.comp_apply, ← congr_fun hσ k]
  rw [hfun]
  have hdiff : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 α.degree f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt one_ne_zero
  rw [hdiff.iteratedFDeriv_succ_apply_left']
  simp only [b, Fin.cons_zero]
  rfl

/-- `partialDerivVec` of a real function agrees with the complex `partialDerivVec` of any
holomorphic extension along `ofRealPi` via `cplxEmbed 𝕜`. -/
theorem partialDerivVec_eq_ofReal {𝕜 : Type*} [RCLike 𝕜] {f : (Fin d → ℝ) → 𝕜}
    {F : (Fin d → ℂ) → ℂ} {x : Fin d → ℝ}
    (hF : AnalyticAt ℂ F (ofRealPi x))
    (hFf : ∀ᶠ y in 𝓝 x, F (ofRealPi y) = cplxEmbed 𝕜 (f y)) (α : MultiIndex d) :
    partialDerivVec ℂ α F (ofRealPi x) = cplxEmbed 𝕜 (partialDerivVec ℝ α f x) := by
  have hF_cd : ContDiffAt ℂ α.degree F (ofRealPi x) := hF.contDiffAt.of_le le_top
  have hF_cdR : ContDiffAt ℝ α.degree F (ofRealPi x) := hF_cd.restrict_scalars ℝ
  have hcomp_ev : (F ∘ ofRealPiCLM d) =ᶠ[𝓝 x] (cplxEmbedCLM 𝕜 ∘ f) := by
    filter_upwards [hFf] with y hy; simp [hy]
  have hcomp_cd : ContDiffAt ℝ α.degree (F ∘ ofRealPiCLM d) x :=
    hF_cdR.comp x (ofRealPiCLM d).contDiff.contDiffAt
  have hf_cd : ContDiffAt ℝ α.degree f x := by
    have hev : f =ᶠ[𝓝 x] (cplxEmbedSymmCLM 𝕜 ∘ (F ∘ ofRealPiCLM d)) := by
      filter_upwards [hFf] with y hy
      simp only [Function.comp_apply, ofRealPiCLM_apply, hy, cplxEmbedSymmCLM_apply,
        cplxEmbedSymm_cplxEmbed]
    exact ((cplxEmbedSymmCLM 𝕜).contDiff.contDiffAt.comp x hcomp_cd).congr_of_eventuallyEq hev
  have hleft := (cplxEmbedCLM 𝕜).iteratedFDeriv_comp_left hf_cd le_rfl
  have hright : iteratedFDeriv ℝ α.degree (F ∘ ofRealPiCLM d) x =
      (iteratedFDeriv ℝ α.degree F (ofRealPi x)).compContinuousLinearMap
        (fun _ ↦ ofRealPiCLM d) := by
    obtain ⟨U, hU_nhds, hU_cd⟩ := hF_cdR.contDiffOn (m := α.degree) le_rfl (by simp)
    obtain ⟨V, hVU, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    have hW_open : IsOpen ((ofRealPiCLM d) ⁻¹' V) := hV_open.preimage (ofRealPiCLM d).continuous
    have hxW : x ∈ (ofRealPiCLM d) ⁻¹' V := hxV
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hW_open.uniqueDiffOn hcomp_cd hxW,
      ← iteratedFDerivWithin_eq_iteratedFDeriv hV_open.uniqueDiffOn hF_cdR hxV]
    exact (ofRealPiCLM d).iteratedFDerivWithin_comp_right (hU_cd.mono hVU) hV_open.uniqueDiffOn
      hW_open.uniqueDiffOn hxW le_rfl
  have hres := hF_cd.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  rw [partialDerivVec_def, partialDerivVec_def, ← cplxEmbedCLM_apply]
  calc
    iteratedFDeriv ℂ α.degree F (ofRealPi x) (fun k ↦ Pi.single (α.coordFun k) 1)
        = iteratedFDeriv ℝ α.degree F (ofRealPi x)
            (fun k ↦ ofRealPiCLM d (Pi.single (α.coordFun k) 1)) := by
          rw [← hres]; simp [ofRealPi_single]
    _ = iteratedFDeriv ℝ α.degree (F ∘ ofRealPiCLM d) x (fun k ↦ Pi.single (α.coordFun k) 1) := by
          rw [hright]; rfl
    _ = iteratedFDeriv ℝ α.degree (cplxEmbedCLM 𝕜 ∘ f) x (fun k ↦ Pi.single (α.coordFun k) 1) := by
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hcomp_ev α.degree).self_of_nhds]
    _ = cplxEmbedCLM 𝕜 (iteratedFDeriv ℝ α.degree f x (fun k ↦ Pi.single (α.coordFun k) 1)) := by
          rw [hleft]; rfl

end PartialDerivBasic

/-! ### Section 2b: Bridge to `Complex.holomorphicTaylorCoeff` and Cauchy Derivative Bounds -/

section CauchyTaylorBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ}

private lemma card_coordSeq_filter (α : MultiIndex d) :
    (Finset.univ.filter (fun a : Fin α.degree → Fin d ↦
      ∀ j, Fintype.card {k // a k = j} = α j)).card = Nat.multinomial Finset.univ α := by
  set S := Finset.univ.filter (fun a : Fin α.degree → Fin d ↦
    ∀ j, Fintype.card {k // a k = j} = α j)
  have hmul : α.factorial * S.card = α.degree.factorial := by
    let φ : Equiv.Perm (Fin α.degree) → (Fin α.degree → Fin d) := fun σ ↦ α.coordFun ∘ σ
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin α.degree))), φ σ ∈ S := by
      intro σ _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, φ]
      intro j
      rw [← MultiIndex.card_coordFun_eq α j]
      exact Fintype.card_congr
        { toFun k := ⟨σ k.val, k.property⟩
          invFun k := ⟨σ.symm k.val, by simp [k.property]⟩
          left_inv k := Subtype.ext (σ.symm_apply_apply k.val)
          right_inv k := Subtype.ext (σ.apply_symm_apply k.val) }
    have hfiber (a : Fin α.degree → Fin d) (ha : a ∈ S) :
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin α.degree) ↦ φ σ = a)).card =
          α.factorial := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨σ₀, hσ₀⟩ := exists_perm_comp_eq_of_card_eq (a := α.coordFun) (b := a)
        (fun j ↦ (MultiIndex.card_coordFun_eq α j).trans (ha j).symm)
      let stab := Finset.univ.filter (fun τ : Equiv.Perm (Fin α.degree) ↦
        α.coordFun ∘ τ = α.coordFun)
      have hcard_eq : (Finset.univ.filter (fun σ ↦ φ σ = a)).card = stab.card := by
        refine Finset.card_bij (fun σ _ ↦ σ * σ₀⁻¹) ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hσ
          simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and]
          funext k
          have h1 := congr_fun hσ (σ₀⁻¹ k)
          have h2 := congr_fun hσ₀ (σ₀⁻¹ k)
          simp only [Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢
          rw [h1, ← h2, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        · intro _ _ _ _ h; exact mul_right_cancel h
        · intro τ hτ
          simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
          refine ⟨τ * σ₀, ?_, mul_inv_cancel_right τ σ₀⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
          funext k
          rw [Function.comp_apply, Equiv.Perm.mul_apply,
            show α.coordFun (τ (σ₀ k)) = (α.coordFun ∘ τ) (σ₀ k) from rfl, congr_fun hτ]
          exact congr_fun hσ₀ k
      rw [hcard_eq]
      let e : {τ : Equiv.Perm (Fin α.degree) // α.coordFun ∘ τ = α.coordFun} ≃
          (∀ j : Fin d, Equiv.Perm {k : Fin α.degree // α.coordFun k = j}) :=
        { toFun τ j :=
            { toFun k := ⟨τ.val k.val, (congr_fun τ.property k.val).trans k.property⟩
              invFun k := ⟨τ.val.symm k.val,
                ((congr_fun τ.property (τ.val.symm k.val)).symm.trans (by simp)).trans k.property⟩
              left_inv k := Subtype.ext (τ.val.symm_apply_apply k.val)
              right_inv k := Subtype.ext (τ.val.apply_symm_apply k.val) }
          invFun f :=
            ⟨(Equiv.sigmaFiberEquiv α.coordFun).symm.trans
              ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv α.coordFun)),
              funext fun k ↦ by
                have h1 (s : Σ j, {k // α.coordFun k = j}) :
                    α.coordFun (Equiv.sigmaFiberEquiv α.coordFun s) = s.1 := s.2.property
                simpa using h1 ((Equiv.sigmaCongrRight f)
                  ((Equiv.sigmaFiberEquiv α.coordFun).symm k))⟩
          left_inv τ := by ext k; simp
          right_inv f := funext fun j ↦ Equiv.Perm.ext fun ⟨x, hx⟩ ↦ by subst hx; rfl }
      have hstab_card : stab.card =
          Fintype.card {τ : Equiv.Perm (Fin α.degree) // α.coordFun ∘ τ = α.coordFun} := by
        rw [Fintype.card_subtype]
      rw [hstab_card, Fintype.card_congr e, Fintype.card_pi, MultiIndex.factorial_def]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Fintype.card_perm, MultiIndex.card_coordFun_eq]
    have htotal := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := S) (f := φ) hmaps
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htotal
    rw [htotal, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  have hspec : α.factorial * Nat.multinomial Finset.univ α = α.degree.factorial := by
    simpa [MultiIndex.factorial_def, MultiIndex.degree_def] using
      Nat.multinomial_spec Finset.univ α
  exact Nat.eq_of_mul_eq_mul_left α.factorial_pos (hmul.trans hspec.symm)

/-- **Cauchy--Taylor derivative identification.** At any point `c` where `F : (Fin d → ℂ) → E` is
complex-analytic, `partialDerivVec ℂ α F c = α! • Complex.holomorphicTaylorCoeff F c α`. -/
theorem partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff [CompleteSpace E]
    {F : (Fin d → ℂ) → E} {c : Fin d → ℂ} (hF : AnalyticAt ℂ F c) (α : MultiIndex d) :
    partialDerivVec ℂ α F c = (α.factorial : ℂ) • Complex.holomorphicTaylorCoeff F c α := by
  rw [Complex.holomorphicTaylorCoeff_def, partialDerivVec_def]
  change iteratedFDeriv ℂ α.degree F c (fun k ↦ Pi.single (α.coordFun k) 1) =
    (α.factorial : ℂ) • ((α.degree.factorial : ℂ)⁻¹ •
      ∑ a ∈ Finset.univ.filter (fun a : Fin α.degree → Fin d ↦
        ∀ j, Fintype.card {k // a k = j} = α j),
        iteratedFDeriv ℂ α.degree F c (fun k ↦ Pi.single (a k) 1))
  set S := Finset.univ.filter (fun a : Fin α.degree → Fin d ↦
    ∀ j, Fintype.card {k // a k = j} = α j)
  have hconst (a : Fin α.degree → Fin d) (ha : a ∈ S) :
      iteratedFDeriv ℂ α.degree F c (fun k ↦ Pi.single (a k) 1) =
        iteratedFDeriv ℂ α.degree F c (fun k ↦ Pi.single (α.coordFun k) 1) := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_card_eq (a := α.coordFun) (b := a)
      (fun j ↦ (MultiIndex.card_coordFun_eq α j).trans (ha j).symm)
    have hfun : (fun k ↦ Pi.single (a k) (1 : ℂ)) =
        (fun k ↦ Pi.single (M := fun _ ↦ ℂ) (α.coordFun k) (1 : ℂ)) ∘ σ := by
      funext k; simp only [Function.comp_apply, ← congr_fun hσ k]
    rw [hfun]
    exact hF.contDiffAt.iteratedFDeriv_comp_perm _ σ
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    smul_smul, card_coordSeq_filter α]
  have hspec : (α.factorial : ℂ) * (Nat.multinomial Finset.univ α : ℂ) =
      (α.degree.factorial : ℂ) := by
    exact_mod_cast (by
      simpa [MultiIndex.factorial_def, MultiIndex.degree_def] using
        Nat.multinomial_spec Finset.univ α)
  have hfac_ne : (α.degree.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcoeff : (α.factorial : ℂ) * (α.degree.factorial : ℂ)⁻¹ *
      (Nat.multinomial Finset.univ α : ℂ) = 1 := by
    rw [mul_assoc, mul_comm ((α.degree.factorial : ℂ)⁻¹), ← mul_assoc, hspec,
      mul_inv_cancel₀ hfac_ne]
  rw [hcoeff, one_smul]

/-- **Complex Cauchy derivative bound.** If `F : (Fin d → ℂ) → E` is holomorphic on an open set `U`
containing `closedBall c r` (`r > 0`) with `‖F z‖ ≤ M` on `U`, then for every multi-index `α`,
`‖partialDerivVec ℂ α F c‖ ≤ M * α! * r⁻¹ ^ |α|`. -/
theorem norm_partialDerivVec_le_of_bound [CompleteSpace E] {F : (Fin d → ℂ) → E}
    {U : Set (Fin d → ℂ)} {c : Fin d → ℂ} {r M : ℝ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hr : 0 < r) (hsub : closedBall c r ⊆ U) (hb : ∀ z ∈ U, ‖F z‖ ≤ M) (α : MultiIndex d) :
    ‖partialDerivVec ℂ α F c‖ ≤ M * (α.factorial : ℝ) * r⁻¹ ^ α.degree := by
  have hF_an : AnalyticAt ℂ F c :=
    hF.analyticAt_of_finiteDimensional (hU.mem_nhds (hsub (mem_closedBall_self hr.le)))
  rw [partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff hF_an α, norm_smul,
    Complex.norm_natCast]
  have hpi : (univ.pi fun j : Fin d ↦ closedBall (c j) r) ⊆ U := by rwa [← closedBall_pi c hr.le]
  have hcauchy := Complex.norm_holomorphicTaylorCoeff_le hU hF (R := fun _ ↦ r) (fun _ ↦ hr) hpi
    (fun ζ hζ ↦ hb ζ (hpi (pi_mono (fun _ _ ↦ sphere_subset_closedBall) hζ))) α
  rw [show (∏ _ : Fin d, r⁻¹ ^ α _) = r⁻¹ ^ α.degree by
    rw [MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum]] at hcauchy
  calc (α.factorial : ℝ) * ‖Complex.holomorphicTaylorCoeff F c α‖
      ≤ (α.factorial : ℝ) * (M * r⁻¹ ^ α.degree) :=
        mul_le_mul_of_nonneg_left hcauchy (Nat.cast_nonneg _)
    _ = M * (α.factorial : ℝ) * r⁻¹ ^ α.degree := by ring

/-- **Real Cauchy derivative bound via complexification.** -/
theorem norm_partialDerivVec_real_le_of_bound {𝕜 : Type*} [RCLike 𝕜] {f : (Fin d → ℝ) → 𝕜}
    {F : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)} {x : Fin d → ℝ} {r M : ℝ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hr : 0 < r)
    (hsub : closedBall (ofRealPi x) r ⊆ U) (hb : ∀ z ∈ U, ‖F z‖ ≤ M)
    (hFf : ∀ᶠ y in 𝓝 x, F (ofRealPi y) = cplxEmbed 𝕜 (f y)) (α : MultiIndex d) :
    ‖partialDerivVec ℝ α f x‖ ≤ M * (α.factorial : ℝ) * r⁻¹ ^ α.degree := by
  have hF_an : AnalyticAt ℂ F (ofRealPi x) :=
    hF.analyticAt_of_finiteDimensional (hU.mem_nhds (hsub (mem_closedBall_self hr.le)))
  rw [← norm_cplxEmbed 𝕜, ← partialDerivVec_eq_ofReal hF_an hFf α]
  exact norm_partialDerivVec_le_of_bound hU hF hr hsub hb α

end CauchyTaylorBridge

end PartialDerivVec

/-! ### Section 3: Complexification, Real-Slice Identity, and Constant-Rank Factorization -/

namespace PaperLib.Analysis.Analytic

open scoped BigOperators NNReal ENNReal

section Complexification

private def rePi {d : ℕ} (z : Fin d → ℂ) : Fin d → ℝ := fun i ↦ (z i).re

private def imPi {d : ℕ} (z : Fin d → ℂ) : Fin d → ℝ := fun i ↦ (z i).im

private lemma norm_rePi_le {d : ℕ} (z : Fin d → ℂ) : ‖rePi z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i
  exact (Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)

private lemma norm_imPi_le {d : ℕ} (z : Fin d → ℂ) : ‖imPi z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i
  exact (Complex.abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)

private noncomputable def complexifyCLM {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : (Fin d → ℝ) →L[ℝ] G) : (Fin d → ℂ) →L[ℂ] G :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ T (rePi z) + Complex.I • T (imPi z)
      map_add' := fun z w ↦ by
        have hre : rePi (z + w) = rePi z + rePi w := by ext i; simp [rePi]
        have him : imPi (z + w) = imPi z + imPi w := by ext i; simp [imPi]
        rw [hre, him, T.map_add, T.map_add, smul_add]
        abel
      map_smul' := fun c z ↦ by
        have hre : rePi (c • z) = c.re • rePi z - c.im • imPi z := by
          ext i; simp [rePi, imPi, sub_eq_add_neg]
        have him : imPi (c • z) = c.re • imPi z + c.im • rePi z := by
          ext i; simp [rePi, imPi]
        rw [hre, him, T.map_sub, T.map_add, T.map_smul, T.map_smul, T.map_smul, T.map_smul]
        simp only [RingHom.id_apply, ← Complex.coe_smul]
        set u := T (rePi z)
        set v := T (imPi z)
        have hc1 : (c.re : ℂ) + Complex.I * (c.im : ℂ) = c := by
          rw [mul_comm]; exact Complex.re_add_im c
        have hc2 : -(c.im : ℂ) + Complex.I * (c.re : ℂ) = c * Complex.I := by
          calc -(c.im : ℂ) + Complex.I * (c.re : ℂ)
              = Complex.I * (c.re : ℂ) + (Complex.I * Complex.I) * (c.im : ℂ) := by
                  rw [Complex.I_mul_I]; ring
            _ = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) * Complex.I := by ring
            _ = c * Complex.I := by rw [hc1]
        calc (c.re : ℂ) • u - (c.im : ℂ) • v + Complex.I • ((c.re : ℂ) • v + (c.im : ℂ) • u)
            = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • u +
                (-(c.im : ℂ) + Complex.I * (c.re : ℂ)) • v := by
              rw [sub_eq_add_neg]; simp only [add_smul, neg_smul, smul_add, smul_smul]; abel
          _ = c • u + (c * Complex.I) • v := by rw [hc1, hc2]
          _ = c • (u + Complex.I • v) := by rw [smul_add, mul_smul] }
    (2 * ‖T‖)
    (fun z ↦ by
      calc ‖T (rePi z) + Complex.I • T (imPi z)‖
          ≤ ‖T (rePi z)‖ + ‖Complex.I • T (imPi z)‖ := norm_add_le _ _
        _ = ‖T (rePi z)‖ + ‖T (imPi z)‖ := by rw [norm_smul, Complex.norm_I, one_mul]
        _ ≤ ‖T‖ * ‖rePi z‖ + ‖T‖ * ‖imPi z‖ := add_le_add (T.le_opNorm _) (T.le_opNorm _)
        _ ≤ ‖T‖ * ‖z‖ + ‖T‖ * ‖z‖ := add_le_add
            (mul_le_mul_of_nonneg_left (norm_rePi_le z) (norm_nonneg T))
            (mul_le_mul_of_nonneg_left (norm_imPi_le z) (norm_nonneg T))
        _ = 2 * ‖T‖ * ‖z‖ := by ring)

private lemma complexifyCLM_apply {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : (Fin d → ℝ) →L[ℝ] G) (z : Fin d → ℂ) :
    complexifyCLM T z = T (rePi z) + Complex.I • T (imPi z) := rfl

private lemma complexifyCLM_ofRealPi {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : (Fin d → ℝ) →L[ℝ] G) (x : Fin d → ℝ) :
    complexifyCLM T (ofRealPi x) = T x := by
  have hre : rePi (ofRealPi x) = x := by ext i; simp [rePi]
  have him : imPi (ofRealPi x) = 0 := by ext; simp [imPi]
  rw [complexifyCLM_apply, hre, him, T.map_zero, smul_zero, add_zero]

private lemma norm_complexifyCLM_le {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : (Fin d → ℝ) →L[ℝ] G) :
    ‖complexifyCLM T‖ ≤ 2 * ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Complex-multilinear extension of a real continuous `k`-multilinear map into a complex
normed space `F`, defined recursively on `k` by splitting each argument via `rePi` and `imPi`. -/
private noncomputable def complexifyMultilinearMap (d : ℕ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    ∀ k : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) F →L[ℝ]
      ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin d → ℂ) F
  | 0 =>
    LinearMap.mkContinuous
      { toFun := fun M ↦
          ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 ↦ Fin d → ℂ) (M 0)
        map_add' := fun _ _ ↦ by ext v; simp
        map_smul' := fun _ _ ↦ by ext v; simp }
      1
      (fun M ↦ by
        change ‖ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 ↦ Fin d → ℂ) (M 0)‖ ≤
          1 * ‖M‖
        rw [ContinuousMultilinearMap.norm_constOfIsEmpty, one_mul]
        exact (M.le_opNorm 0).trans_eq (by simp))
  | k + 1 =>
    let L := complexifyMultilinearMap d F k
    LinearMap.mkContinuous
      { toFun := fun M ↦
          (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
            (complexifyCLM (L.comp M.curryLeft))
        map_add' := fun M₁ M₂ ↦ by
          ext v
          have hadd : ∀ x : Fin d → ℝ,
              (M₁ + M₂).curryLeft x = M₁.curryLeft x + M₂.curryLeft x := fun x ↦ by
            ext m; simp [ContinuousMultilinearMap.curryLeft_apply]
          change ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
            (complexifyCLM (L.comp (M₁ + M₂).curryLeft))) v =
            ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
              (complexifyCLM (L.comp M₁.curryLeft)) +
              (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
                (complexifyCLM (L.comp M₂.curryLeft))) v
          rw [add_apply, continuousMultilinearCurryLeftEquiv_symm_apply,
            continuousMultilinearCurryLeftEquiv_symm_apply,
            continuousMultilinearCurryLeftEquiv_symm_apply,
            complexifyCLM_apply, complexifyCLM_apply, complexifyCLM_apply]
          simp only [ContinuousLinearMap.comp_apply, hadd, L.map_add, add_apply, smul_add]
          abel
        map_smul' := fun r M ↦ by
          ext v
          have hsmul : ∀ x : Fin d → ℝ, (r • M).curryLeft x = r • M.curryLeft x := fun x ↦ by
            ext m; simp [ContinuousMultilinearMap.curryLeft_apply]
          change ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
            (complexifyCLM (L.comp (r • M).curryLeft))) v =
            (r • (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
              (complexifyCLM (L.comp M.curryLeft))) v
          rw [smul_apply, continuousMultilinearCurryLeftEquiv_symm_apply,
            continuousMultilinearCurryLeftEquiv_symm_apply,
            complexifyCLM_apply, complexifyCLM_apply]
          simp only [ContinuousLinearMap.comp_apply, hsmul, L.map_smul, add_apply, smul_apply,
            smul_add, smul_comm r Complex.I] }
      (2 * ‖L‖)
      (fun M ↦ by
        change ‖(continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
          (complexifyCLM (L.comp M.curryLeft))‖ ≤ 2 * ‖L‖ * ‖M‖
        rw [LinearIsometryEquiv.norm_map]
        refine (norm_complexifyCLM_le _).trans ?_
        calc 2 * ‖L.comp M.curryLeft‖
            ≤ 2 * (‖L‖ * ‖M.curryLeft‖) :=
              mul_le_mul_of_nonneg_left (L.opNorm_comp_le M.curryLeft) (by norm_num)
          _ = 2 * ‖L‖ * ‖M‖ := by rw [M.curryLeft_norm]; ring)

private noncomputable abbrev complexifyMultilinear {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) F) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin d → ℂ) F :=
  complexifyMultilinearMap d F k M

private lemma complexifyMultilinear_ofRealPi {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) F)
    (x : Fin k → Fin d → ℝ) :
    complexifyMultilinear M (fun m ↦ ofRealPi (x m)) = M x := by
  induction k with
  | zero =>
    simp [complexifyMultilinear, complexifyMultilinearMap, Subsingleton.elim x 0]
  | succ k ih =>
    change ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ Fin d → ℂ) F).symm
      (complexifyCLM ((complexifyMultilinearMap d F k).comp M.curryLeft)))
      (fun m ↦ ofRealPi (x m)) = M x
    rw [continuousMultilinearCurryLeftEquiv_symm_apply, complexifyCLM_ofRealPi]
    change complexifyMultilinear (M.curryLeft (x 0)) (fun m ↦ ofRealPi (x m.succ)) = M x
    have ih' := ih (M.curryLeft (x 0)) (Fin.tail x)
    dsimp only [Fin.tail] at ih'
    rw [ih', ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail]

private lemma norm_complexifyMultilinear_le {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) F) :
    ‖complexifyMultilinear M‖ ≤ (2 : ℝ) ^ k * ‖M‖ := by
  have hL : ∀ n : ℕ, ‖complexifyMultilinearMap d F n‖ ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simpa [complexifyMultilinearMap] using LinearMap.mkContinuous_norm_le _ zero_le_one _
    | succ n ih =>
      dsimp only [complexifyMultilinearMap]
      refine (LinearMap.mkContinuous_norm_le _
        (mul_nonneg zero_le_two (norm_nonneg (complexifyMultilinearMap d F n))) _).trans ?_
      calc 2 * ‖complexifyMultilinearMap d F n‖ ≤ 2 * (2 : ℝ) ^ n := by gcongr
        _ = (2 : ℝ) ^ (n + 1) := by ring
  exact (ContinuousLinearMap.le_opNorm _ M).trans
    (mul_le_mul_of_nonneg_right (hL k) (norm_nonneg M))

/-- Complexification of a real-analytic map `f : (Fin d → ℝ) → F` into a complex Banach space `F`:
there exist `r > 0` and a map `fℂ : (Fin d → ℂ) → F` that is `ℂ`-analytic on
`ball (ofRealPi x₀) r` and agrees with `f` on `ball x₀ r`. -/
theorem exists_complexification_of_analyticAt {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : (Fin d → ℝ) → F} {x₀ : Fin d → ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ (r : ℝ) (fℂ : (Fin d → ℂ) → F), 0 < r ∧
      AnalyticOnNhd ℂ fℂ (ball (ofRealPi x₀) r) ∧
      ∀ x ∈ ball x₀ r, fℂ (ofRealPi x) = f x := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ : ∃ r₀ : ℝ≥0, 0 < r₀ ∧ (r₀ : ℝ≥0∞) < R := by
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos with ⟨r₀, hr₀_pos, hr₀_lt⟩
    exact ⟨r₀, by exact_mod_cast hr₀_pos, hr₀_lt⟩
  let pℂ : FormalMultilinearSeries ℂ (Fin d → ℂ) F := fun k ↦ complexifyMultilinear (p k)
  have hbound : ∃ C : ℝ, ∀ k : ℕ, ‖p k‖ * (r₀ : ℝ) ^ k ≤ C := by
    have hsum : Summable fun k : ℕ ↦ ‖p k‖ * (r₀ : ℝ) ^ k := by
      have hlt : (r₀ : ℝ≥0∞) < p.radius := hr₀_lt.trans_le hp.r_le
      simpa only [NNReal.coe_mul, coe_nnNorm, NNReal.coe_pow] using
        NNReal.summable_coe.mpr (p.summable_nnNorm_mul_pow hlt)
    obtain ⟨C, hC⟩ := hsum.tendsto_atTop_zero.bddAbove_range
    exact ⟨max C 0, fun k ↦ (hC ⟨k, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨C, hC⟩ := hbound
  let r₁ : ℝ≥0 := r₀ / 2
  have hr₁_pos : 0 < (r₁ : ℝ) := half_pos hr₀_pos
  have hr₁_le : (r₁ : ℝ≥0∞) ≤ pℂ.radius := by
    refine pℂ.le_radius_of_bound C fun k ↦ ?_
    calc ‖pℂ k‖ * (r₁ : ℝ) ^ k
        ≤ ((2 : ℝ) ^ k * ‖p k‖) * ((r₀ : ℝ) / 2) ^ k :=
          mul_le_mul_of_nonneg_right (norm_complexifyMultilinear_le (p k)) (by positivity)
      _ = ‖p k‖ * (r₀ : ℝ) ^ k := by rw [div_pow]; field_simp
      _ ≤ C := hC k
  let fℂ : (Fin d → ℂ) → F := fun z ↦ pℂ.sum (z - ofRealPi x₀)
  refine ⟨(r₁ : ℝ), fℂ, hr₁_pos, ?_, ?_⟩
  · intro z hz
    have hz_eball : z - ofRealPi x₀ ∈ Metric.eball (0 : Fin d → ℂ) pℂ.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      have hdist : ‖z - ofRealPi x₀‖ < (r₁ : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h1 : ‖z - ofRealPi x₀‖ₑ < (r₁ : ℝ≥0∞) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mpr hdist
      exact h1.trans_le hr₁_le
    exact AnalyticAt.comp (g := pℂ.sum) (f := fun w : Fin d → ℂ ↦ w - ofRealPi x₀)
      (pℂ.analyticOnNhd _ hz_eball) (analyticAt_id.sub analyticAt_const)
  · intro x hx
    have hx_sub : x - x₀ ∈ Metric.eball (0 : Fin d → ℝ) R := by
      rw [Metric.mem_eball, edist_zero_right]
      have hdist : ‖x - x₀‖ < (r₁ : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have h1 : ‖x - x₀‖ₑ < (r₀ : ℝ≥0∞) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr₀_pos)).mpr
          (hdist.trans (half_lt_self hr₀_pos))
      exact h1.trans hr₀_lt
    have hfx : f x = p.sum (x - x₀) := by
      have := hp.sum hx_sub
      rwa [add_sub_cancel] at this
    rw [hfx]
    dsimp only [fℂ, FormalMultilinearSeries.sum]
    rw [← ofRealPi_sub]
    congr 1
    ext k
    exact complexifyMultilinear_ofRealPi (p k) (fun _ ↦ x - x₀)

end Complexification

section RealSliceIdentity

/-- Multivariable identity theorem from the totally real slice `ℝ^d ⊂ ℂ^d`: a complex-analytic
map on a polydisc centered at a real point `ofRealPi x₀` that vanishes on the real ball
`ball x₀ r` vanishes identically on `ball (ofRealPi x₀) r`. -/
theorem analyticOnNhd_eqOn_zero_of_realSlice {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (Fin d → ℂ) → E} {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (ball (ofRealPi x₀) r))
    (hreal : ∀ x ∈ ball x₀ r, F (ofRealPi x) = 0) :
    ∀ z ∈ ball (ofRealPi x₀) r, F z = 0 := by
  induction d with
  | zero =>
    intro z _
    rw [Subsingleton.elim z (ofRealPi x₀)]
    exact hreal x₀ (mem_ball_self hr)
  | succ d ih =>
    have hsplit : ∀ (z : Fin (d + 1) → ℂ) (x : Fin (d + 1) → ℝ),
        z ∈ ball (ofRealPi x) r ↔
          z 0 ∈ ball (x 0 : ℂ) r ∧ (fun i : Fin d ↦ z i.succ) ∈
            ball (ofRealPi (fun i : Fin d ↦ x i.succ)) r := by
      intro z x
      simp only [Metric.mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_succ, ofRealPi_apply]
    have hstep1 : ∀ (y : Fin d → ℝ), y ∈ ball (fun i : Fin d ↦ x₀ i.succ) r →
        ∀ ζ ∈ ball (x₀ 0 : ℂ) r, F (Fin.cons ζ (ofRealPi y)) = 0 := by
      intro y hy ζ hζ
      let g : ℂ → E := fun w ↦ F (Fin.cons w (ofRealPi y))
      let emb : ℂ → (Fin (d + 1) → ℂ) := fun w ↦ Fin.cons w (ofRealPi y)
      have hemb_mem : ∀ w ∈ ball (x₀ 0 : ℂ) r, emb w ∈ ball (ofRealPi x₀) r := fun w hw ↦ by
        rw [hsplit]
        refine ⟨by simpa [emb] using hw, ?_⟩
        rw [Metric.mem_ball, ← dist_ofRealPi] at hy
        exact hy
      have hemb_an : ∀ w : ℂ, AnalyticAt ℂ emb w := fun w ↦ by
        have heq : emb = fun u : ℂ ↦
            Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) (ofRealPi y) +
              u • Pi.single (0 : Fin (d + 1)) (1 : ℂ) := by
          ext u j
          refine Fin.cases (by simp [emb]) (fun i ↦ by simp [emb]) j
        rw [heq]
        exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hg_an : AnalyticOnNhd ℂ g (ball (x₀ 0 : ℂ) r) := fun w hw ↦
        (hF _ (hemb_mem w hw)).comp (hemb_an w)
      have hfreq : ∃ᶠ w in 𝓝[≠] (x₀ 0 : ℂ), g w = 0 := by
        rw [Filter.frequently_iff]
        intro U hU
        obtain ⟨V, hV_open, hx₀V, hVU⟩ := mem_nhdsWithin.mp hU
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open (x₀ 0 : ℂ) hx₀V
        let ε : ℝ := min (r / 2) (δ / 2)
        have hε_pos : 0 < ε := lt_min (half_pos hr) (half_pos hδ_pos)
        refine ⟨((x₀ 0 + ε : ℝ) : ℂ), hVU ⟨hδ_sub ?_, ?_⟩, ?_⟩
        · simp only [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
          rw [show ‖x₀ 0 + ε - x₀ 0‖ = ε by rw [add_sub_cancel_left, Real.norm_of_nonneg hε_pos.le]]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
        · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
          linarith
        · have hx_mem : Fin.cons (x₀ 0 + ε) y ∈ ball x₀ r := by
            rw [Metric.mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_succ]
            refine ⟨?_, fun i ↦ by simpa using (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hy) i⟩
            simp only [Fin.cons_zero, dist_eq_norm, add_sub_cancel_left,
              Real.norm_of_nonneg hε_pos.le]
            exact (min_le_left _ _).trans_lt (half_lt_self hr)
          have hcons : emb ((x₀ 0 + ε : ℝ) : ℂ) = ofRealPi (Fin.cons (x₀ 0 + ε) y) := by
            ext j; refine Fin.cases (by simp [emb]) (fun i ↦ by simp [emb]) j
          change F (emb ((x₀ 0 + ε : ℝ) : ℂ)) = 0
          rw [hcons]
          exact hreal _ hx_mem
      exact hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball _ _).isPreconnected (mem_ball_self hr) hfreq hζ
    intro z hz
    obtain ⟨hz0, hz_tail⟩ := (hsplit z x₀).mp hz
    let H : (Fin d → ℂ) → E := fun w ↦ F (Fin.cons (α := fun _ ↦ ℂ) (z 0) w)
    have hH_an : AnalyticOnNhd ℂ H (ball (ofRealPi (fun i : Fin d ↦ x₀ i.succ)) r) := by
      intro w hw
      have hmem : Fin.cons (α := fun _ ↦ ℂ) (z 0) w ∈ ball (ofRealPi x₀) r := by
        rw [hsplit]
        exact ⟨by simpa using hz0, by simpa using hw⟩
      let Ltail : (Fin d → ℂ) →L[ℂ] (Fin (d + 1) → ℂ) :=
        ContinuousLinearMap.pi fun j ↦
          Fin.cases (0 : (Fin d → ℂ) →L[ℂ] ℂ)
            (fun i ↦ ContinuousLinearMap.proj (R := ℂ) i) j
      have hcons_an : AnalyticAt ℂ (fun u : Fin d → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) (z 0) u) w := by
        have heq : (fun u : Fin d → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) (z 0) u) =
            fun u ↦ Fin.cons (α := fun _ ↦ ℂ) (z 0) (0 : Fin d → ℂ) + Ltail u := by
          ext u j; refine Fin.cases (by simp [Ltail]) (fun i ↦ by simp [Ltail]) j
        rw [heq]
        exact analyticAt_const.add (Ltail.analyticAt w)
      exact (hF _ hmem).fun_comp hcons_an
    have hH_real : ∀ y ∈ ball (fun i : Fin d ↦ x₀ i.succ) r, H (ofRealPi y) = 0 := fun y hy ↦
      hstep1 y hy (z 0) hz0
    have hres := ih hH_an hH_real (fun i : Fin d ↦ z i.succ) hz_tail
    have hz_eq : Fin.cons (α := fun _ ↦ ℂ) (z 0) (fun i : Fin d ↦ z i.succ) = z := by
      ext j; refine Fin.cases (by simp) (fun i ↦ by simp) j
    simpa only [H, hz_eq] using hres

end RealSliceIdentity

section ConstantRankFactor

private lemma exists_fin_linearIndependent_range {ι V : Type*} [Finite ι]
    [AddCommGroup V] [Module ℂ V] (φ : ι → V) {m : ℕ}
    (hm : m ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range φ))) :
    ∃ idx : Fin m → ι, LinearIndependent ℂ (φ ∘ idx) := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent ℂ (Set.range φ)
  have hfin : Finite s := (Set.finite_range φ).subset hs_sub
  have : Fintype s := Fintype.ofFinite s
  have hcard : m ≤ Fintype.card s := by
    have hfr := finrank_span_eq_card hs_indep
    rw [Subtype.range_coe, hs_span] at hfr
    exact hm.trans_eq hfr
  let emb : Fin m → s := fun j ↦ (Fintype.equivFin s).symm (Fin.castLE hcard j)
  choose idx hidx using fun j ↦ hs_sub (emb j).property
  refine ⟨idx, ?_⟩
  rw [show φ ∘ idx = Subtype.val ∘ emb from funext hidx]
  exact hs_indep.comp emb ((Fintype.equivFin s).symm.injective.comp (Fin.castLE_injective _))

/-- If a `ℂ`-analytic map on `ball 0 r ⊂ ℂ^N` has complex Jacobian rank `≤ m₀` along the real
slice `ball 0 r ⊂ ℝ^N`, then it has complex Jacobian rank `≤ m₀` on the entire complex ball. -/
theorem finrank_range_le_of_realSlice_finrank_le {N d : ℕ} (m₀ : ℕ)
    {F : (Fin N → ℂ) → (Fin d → ℂ)} {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (ball (0 : Fin N → ℂ) r))
    (hreal : ∀ x ∈ ball (0 : Fin N → ℝ) r,
      Module.finrank ℂ (LinearMap.range (fderiv ℂ F (ofRealPi x)).toLinearMap) ≤ m₀) :
    ∀ z ∈ ball (0 : Fin N → ℂ) r,
      Module.finrank ℂ (LinearMap.range (fderiv ℂ F z).toLinearMap) ≤ m₀ := by
  classical
  have hminor : ∀ (rows : Fin (m₀ + 1) → Fin d) (cols : Fin (m₀ + 1) → Fin N),
      ∀ z ∈ ball (0 : Fin N → ℂ) r,
        (Matrix.of fun i j ↦ fderiv ℂ F z (Pi.single (cols j) 1) (rows i)).det = 0 := by
    intro rows cols z hz
    let g : (Fin N → ℂ) → ℂ := fun u ↦
      (Matrix.of fun i j ↦ fderiv ℂ F u (Pi.single (cols j) 1) (rows i)).det
    have hg_an : AnalyticOnNhd ℂ g (ball (ofRealPi (0 : Fin N → ℝ)) r) := by
      rw [ofRealPi_zero]
      intro u hu
      have hentry : ∀ i j,
          AnalyticAt ℂ (fun v ↦ fderiv ℂ F v (Pi.single (cols j) 1) (rows i)) u := fun i j ↦
        ((ContinuousLinearMap.proj (R := ℂ) (rows i)).comp
          (ContinuousLinearMap.apply ℂ (Fin d → ℂ) (Pi.single (cols j) 1))).analyticAt _
          |>.fun_comp (hF u hu).fderiv
      have hg_eq : g = fun v ↦ ∑ σ : Equiv.Perm (Fin (m₀ + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin (m₀ + 1), fderiv ℂ F v (Pi.single (cols i) 1) (rows (σ i)) := by
        ext v; simp only [g, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
      rw [hg_eq]
      exact Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul
        (Finset.analyticAt_fun_prod _ fun i _ ↦ hentry (σ i) i)
    have hg_real : ∀ x ∈ ball (0 : Fin N → ℝ) r, g (ofRealPi x) = 0 := by
      intro x hx
      let L := (fderiv ℂ F (ofRealPi x)).toLinearMap
      let v : Fin (m₀ + 1) → LinearMap.range L :=
        fun j ↦ ⟨L (Pi.single (cols j) 1), ⟨Pi.single (cols j) 1, rfl⟩⟩
      have hdep : ¬ LinearIndependent ℂ v := fun hind ↦ by
        have hle := hind.fintype_card_le_finrank
        simp only [Fintype.card_fin] at hle
        exact absurd (hle.trans (hreal x hx)) (Nat.not_succ_le_self m₀)
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨c, hcsum, j₀, hcj₀⟩ := hdep
      have hmul : (Matrix.of fun i j ↦ L (Pi.single (cols j) 1) (rows i)).mulVec c = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
        simpa [v, Finset.sum_apply, mul_comm] using
          congrArg (fun u : LinearMap.range L ↦ u.val (rows i)) hcsum
      by_contra hdet
      exact (fun hc ↦ hcj₀ (congrFun hc j₀)) (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)
    exact analyticOnNhd_eqOn_zero_of_realSlice hr hg_an hg_real z (by rwa [ofRealPi_zero])
  intro z hz
  by_contra hgt
  push Not at hgt
  let L := (fderiv ℂ F z).toLinearMap
  have hspan : Submodule.span ℂ (Set.range fun j : Fin N ↦ L (Pi.single j 1)) =
      LinearMap.range L := by
    refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, rfl⟩)) ?_
    rintro _ ⟨v, rfl⟩
    have hdecomp : v = ∑ j : Fin N, v j • Pi.single j (1 : ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_sum]
    exact Submodule.sum_mem _ fun j _ ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨cols, hcols_indep⟩ := exists_fin_linearIndependent_range
    (fun j : Fin N ↦ L (Pi.single j 1)) (m := m₀ + 1)
    (by rw [hspan]; exact Nat.succ_le_of_lt hgt)
  let rowVec : Fin d → (Fin (m₀ + 1) → ℂ) := fun i j ↦ L (Pi.single (cols j) 1) i
  have hrow_span : Submodule.span ℂ (Set.range rowVec) = ⊤ := by
    let T_mat : (Fin (m₀ + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
      Matrix.mulVecLin (Matrix.of fun i j ↦ L (Pi.single (cols j) 1) i)
    have hT_inj : Function.Injective T_mat := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have hlin : ∑ j : Fin (m₀ + 1), c j • L (Pi.single (cols j) 1) = 0 := by
        ext i
        simpa [T_mat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          mul_comm] using congrFun (LinearMap.mem_ker.mp hc) i
      exact funext (Fintype.linearIndependent_iff.mp hcols_indep c hlin)
    have hrank_le : Module.finrank ℂ (Submodule.span ℂ (Set.range rowVec)) = m₀ + 1 := by
      by_contra hne
      have hlt : Module.finrank ℂ (Submodule.span ℂ (Set.range rowVec)) < m₀ + 1 :=
        lt_of_le_of_ne ((Submodule.finrank_le _).trans (by simp)) hne
      have hne_top : Submodule.span ℂ (Set.range rowVec) ≠ ⊤ := fun htop ↦ by
        rw [htop, finrank_top, Module.finrank_fin_fun] at hlt; omega
      obtain ⟨φ, hφ_ne, hφ_zero⟩ := Submodule.exists_le_ker_of_lt_top _
        (lt_top_iff_ne_top.mpr hne_top)
      let c : Fin (m₀ + 1) → ℂ := fun j ↦ φ (Pi.single j 1)
      have hc_ne : c ≠ 0 := fun hc ↦ hφ_ne (by ext j; exact congrFun hc j)
      have hTc : T_mat c = 0 := by
        ext i
        have hri : φ (rowVec i) = 0 :=
          LinearMap.mem_ker.mp (hφ_zero (Submodule.subset_span ⟨i, rfl⟩))
        have hdec : rowVec i = ∑ j : Fin (m₀ + 1), rowVec i j • Pi.single j (1 : ℂ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hdec, map_sum] at hri
        simpa [T_mat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, c] using hri
      exact hc_ne (hT_inj (hTc.trans (map_zero T_mat).symm))
    exact Submodule.eq_top_of_finrank_eq (by rw [hrank_le, Module.finrank_fin_fun])
  obtain ⟨rows, hrows_indep⟩ := exists_fin_linearIndependent_range rowVec (m := m₀ + 1)
    (by rw [hrow_span, finrank_top, Module.finrank_fin_fun])
  let M_minor : Matrix (Fin (m₀ + 1)) (Fin (m₀ + 1)) ℂ :=
    Matrix.of fun i j ↦ L (Pi.single (cols j) 1) (rows i)
  have hdet_ne : M_minor.det ≠ 0 :=
    (M_minor.isUnit_iff_isUnit_det.mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hrows_indep)).ne_zero
  exact hdet_ne (hminor rows cols z hz)

/-- Local holomorphic constant-rank factorization: if `F : ℂ^{m₀} × ℂ^{k₀} → ℂ^d` is holomorphic
near `(0, 0)`, its first-variable partial derivative in rows `β : Fin m₀ → Fin d` is invertible at
`0`, and `rank_ℂ(DF) ≤ m₀` near `(0, 0)`, then locally `F (w, ξ) = ι (R (w, ξ))` where
`ι w = F (w, 0)` is an immersion at `0` and `R (w, 0) = w`. -/
theorem holomorphic_constant_rank_factor {m₀ k₀ d : ℕ}
    {F : (Fin m₀ → ℂ) × (Fin k₀ → ℂ) → (Fin d → ℂ)} {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (ball (0 : (Fin m₀ → ℂ) × (Fin k₀ → ℂ)) r))
    (β : Fin m₀ → Fin d)
    (hβ : (fderiv ℂ (fun w : Fin m₀ → ℂ ↦ fun i : Fin m₀ ↦ F (w, 0) (β i)) 0).IsInvertible)
    (hrank : ∀ p ∈ ball (0 : (Fin m₀ → ℂ) × (Fin k₀ → ℂ)) r,
      Module.finrank ℂ (LinearMap.range (fderiv ℂ F p).toLinearMap) ≤ m₀) :
    ∃ (δ_in δ_out : ℝ) (ι : (Fin m₀ → ℂ) → (Fin d → ℂ))
      (R : (Fin m₀ → ℂ) × (Fin k₀ → ℂ) → (Fin m₀ → ℂ)),
      0 < δ_in ∧ 0 < δ_out ∧ δ_in ≤ δ_out ∧ δ_out ≤ r ∧
      AnalyticOnNhd ℂ ι (ball (0 : Fin m₀ → ℂ) δ_out) ∧
      AnalyticOnNhd ℂ R (ball (0 : (Fin m₀ → ℂ) × (Fin k₀ → ℂ)) δ_in) ∧
      (∀ w ∈ ball (0 : Fin m₀ → ℂ) δ_out, ι w = F (w, 0)) ∧
      R (0, 0) = 0 ∧
      Function.Injective (fderiv ℂ ι 0) ∧
      (∀ p ∈ ball (0 : (Fin m₀ → ℂ) × (Fin k₀ → ℂ)) δ_in,
        R p ∈ ball (0 : Fin m₀ → ℂ) δ_out ∧ F p = ι (R p)) ∧
      (∀ w ∈ ball (0 : Fin m₀ → ℂ) δ_in, R (w, 0) = w) := by
  classical
  let πβ : (Fin d → ℂ) →L[ℂ] (Fin m₀ → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℂ) (β i)
  let swap : ((Fin k₀ → ℂ) × (Fin m₀ → ℂ)) →L[ℂ] ((Fin m₀ → ℂ) × (Fin k₀ → ℂ)) :=
    (ContinuousLinearMap.snd ℂ _ _).prod (ContinuousLinearMap.fst ℂ _ _)
  let G : (Fin k₀ → ℂ) × (Fin m₀ → ℂ) → (Fin m₀ → ℂ) := fun q ↦ πβ (F (q.2, q.1))
  have hG_an : AnalyticOnNhd ℂ G (ball (0 : (Fin k₀ → ℂ) × (Fin m₀ → ℂ)) r) := fun q hq ↦ by
    have hswap : swap q ∈ ball (0 : (Fin m₀ → ℂ) × (Fin k₀ → ℂ)) r := by
      simpa [swap, mem_ball, dist_zero_right, Prod.norm_def, max_comm] using hq
    exact (πβ.analyticAt _).comp ((hF (swap q) hswap).comp (swap.analyticAt q))
  have hG_diff : ∀ᶠ q in 𝓝 (0 : (Fin k₀ → ℂ) × (Fin m₀ → ℂ)), DifferentiableAt ℂ G q := by
    filter_upwards [ball_mem_nhds 0 hr] with q hq; exact (hG_an q hq).differentiableAt
  have hG_inv : (fderiv ℂ G (0, 0) ∘L ContinuousLinearMap.inr ℂ (Fin k₀ → ℂ) (Fin m₀ → ℂ)
      ).IsInvertible := by
    have h1 : HasFDerivAt (fun w : Fin m₀ → ℂ ↦ ((0 : Fin k₀ → ℂ), w))
        (ContinuousLinearMap.inr ℂ (Fin k₀ → ℂ) (Fin m₀ → ℂ)) 0 :=
      (hasFDerivAt_const 0 0).prodMk (hasFDerivAt_id 0)
    have h2 : HasFDerivAt G (fderiv ℂ G (0, 0)) (0, 0) :=
      (hG_an (0, 0) (mem_ball_self hr)).differentiableAt.hasFDerivAt
    have hfd : fderiv ℂ (fun w : Fin m₀ → ℂ ↦ fun i : Fin m₀ ↦ F (w, 0) (β i)) 0 =
        (fderiv ℂ G (0, 0)).comp (ContinuousLinearMap.inr ℂ (Fin k₀ → ℂ) (Fin m₀ → ℂ)) :=
      (h2.comp 0 h1).fderiv
    rwa [← hfd]
  obtain ⟨Φ, hΦ_an, hΦ_zero, hGΦ, hiff⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hG_diff hG_inv
  let ζ₀ : Fin m₀ → ℂ := G (0, 0)
  let H : (Fin k₀ → ℂ) × (Fin m₀ → ℂ) → (Fin d → ℂ) := fun q ↦ F (Φ q, q.1)
  have hΦ_ball : ∀ᶠ q in 𝓝 ((0 : Fin k₀ → ℂ), ζ₀),
      (Φ q, q.1) ∈ ball (0 : (Fin m₀ → ℂ) × (Fin k₀ → ℂ)) r := by
    have hc : ContinuousAt (fun q : (Fin k₀ → ℂ) × (Fin m₀ → ℂ) ↦ (Φ q, q.1)) (0, ζ₀) :=
      hΦ_an.self_of_nhds.continuousAt.prodMk continuousAt_fst
    have h00 : (Φ (0, ζ₀), (0 : Fin k₀ → ℂ)) = (0 : (Fin m₀ → ℂ) × (Fin k₀ → ℂ)) :=
      Prod.ext hΦ_zero rfl
    exact hc.preimage_mem_nhds (by rw [h00]; exact ball_mem_nhds 0 hr)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff_ball.mp (hΦ_an.and (hGΦ.and hΦ_ball))
  have hH_indep : ∀ ξ ∈ ball (0 : Fin k₀ → ℂ) ε, ∀ ζ ∈ ball ζ₀ ε, H (ξ, ζ) = H (0, ζ) := by
    intro ξ₀ hξ₀ ζ hζ
    have hq_mem : ∀ {ξ}, ξ ∈ ball (0 : Fin k₀ → ℂ) ε →
        (ξ, ζ) ∈ ball ((0 : Fin k₀ → ℂ), ζ₀) ε := fun {ξ} hξ ↦ by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨mem_ball.mp hξ, mem_ball.mp hζ⟩
    have hH_an : ∀ ξ ∈ ball (0 : Fin k₀ → ℂ) ε, AnalyticAt ℂ H (ξ, ζ) := fun ξ hξ ↦ by
      let ψ : (Fin k₀ → ℂ) × (Fin m₀ → ℂ) → (Fin m₀ → ℂ) × (Fin k₀ → ℂ) := fun q ↦ (Φ q, q.1)
      have hq := hq_mem hξ
      exact (hF (ψ (ξ, ζ)) (hε (ξ, ζ) hq).2.2).comp ((hε (ξ, ζ) hq).1.prod analyticAt_fst)
    have hH_slice_zero : ∀ ξ ∈ ball (0 : Fin k₀ → ℂ) ε,
        fderiv ℂ (fun ξ' ↦ H (ξ', ζ)) ξ = 0 := by
      intro ξ hξ
      have hq := hq_mem hξ
      let L : ((Fin k₀ → ℂ) × (Fin m₀ → ℂ)) →L[ℂ] (Fin d → ℂ) := fderiv ℂ H (ξ, ζ)
      have hL_rank : Module.finrank ℂ (LinearMap.range L.toLinearMap) ≤ m₀ := by
        have h1 := ((hε (ξ, ζ) hq).1.differentiableAt.prodMk differentiableAt_fst).hasFDerivAt
        have h2 := (hF _ (hε (ξ, ζ) hq).2.2).differentiableAt.hasFDerivAt
        have hLeq : L = (fderiv ℂ F (Φ (ξ, ζ), ξ)).comp
            (fderiv ℂ (fun q ↦ (Φ q, q.1)) (ξ, ζ)) := (h2.comp (ξ, ζ) h1).fderiv
        refine (Submodule.finrank_mono ?_).trans (hrank _ (hε (ξ, ζ) hq).2.2)
        rintro _ ⟨v, rfl⟩; rw [hLeq]; exact ⟨_, rfl⟩
      have hπβH : (fun q ↦ πβ (H q)) =ᶠ[𝓝 (ξ, ζ)] Prod.snd := by
        filter_upwards [isOpen_ball.mem_nhds hq] with q hq'; exact (hε q hq').2.1
      have hπβL : πβ.comp L = ContinuousLinearMap.snd ℂ (Fin k₀ → ℂ) (Fin m₀ → ℂ) :=
        ((πβ.hasFDerivAt.comp (ξ, ζ)
          (hH_an ξ hξ).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          hπβH.symm).unique hasFDerivAt_snd
      let v : Fin m₀ → (Fin d → ℂ) := fun a ↦ L ((0 : Fin k₀ → ℂ), Pi.single a 1)
      have hv_proj : ∀ a i, v a (β i) = (Pi.single a (1 : ℂ) : Fin m₀ → ℂ) i := fun a i ↦ by
        simpa [πβ, v] using congrFun (congrArg (fun M ↦ M ((0 : Fin k₀ → ℂ), Pi.single a 1)) hπβL) i
      have hv_indep : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]
        intro c hc a
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv_proj, Pi.single_apply] using
          congrFun hc (β a)
      have hspan_eq : Submodule.span ℂ (Set.range v) = LinearMap.range L.toLinearMap :=
        Submodule.eq_of_le_of_finrank_le
          (Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact ⟨(0, Pi.single a 1), rfl⟩))
          (hL_rank.trans (by rw [finrank_span_eq_card hv_indep, Fintype.card_fin]))
      ext u j
      have hLu_eq : fderiv ℂ (fun ξ' ↦ H (ξ', ζ)) ξ u = L (u, 0) := by
        change fderiv ℂ (H ∘ fun x : Fin k₀ → ℂ ↦ (id x, ζ)) ξ u = L (u, 0)
        rw [((hH_an ξ hξ).differentiableAt.hasFDerivAt.comp ξ
          ((hasFDerivAt_id ξ).prodMk (hasFDerivAt_const ζ ξ))).fderiv]
        rfl
      rw [hLu_eq, zero_apply, Pi.zero_apply]
      have hmem : L (u, 0) ∈ Submodule.span ℂ (Set.range v) := by
        rw [hspan_eq]; exact ⟨(u, 0), rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hc0 : ∀ i, c i = 0 := fun i ↦ by
        have hi := congrFun (congrArg (fun M ↦ M (u, (0 : Fin m₀ → ℂ))) hπβL) i
        simp only [ContinuousLinearMap.comp_apply, πβ, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd'] at hi
        rw [← hc] at hi
        simpa [Finset.sum_apply, hv_proj, Pi.single_apply] using hi
      rw [← hc]; simp [hc0]
    have hdiff : DifferentiableOn ℂ (fun ξ' ↦ H (ξ', ζ)) (ball (0 : Fin k₀ → ℂ) ε) := fun ξ hξ ↦ by
      change DifferentiableWithinAt ℂ (H ∘ fun ξ' : Fin k₀ → ℂ ↦ (ξ', ζ)) _ ξ
      exact ((hH_an ξ hξ).differentiableAt.comp ξ
        (differentiableAt_id.prodMk (differentiableAt_const ζ))).differentiableWithinAt
    exact (convex_ball (0 : Fin k₀ → ℂ) ε).is_const_of_fderivWithin_eq_zero hdiff
      (fun ξ hξ ↦ by
        rw [(hdiff ξ hξ).differentiableAt (isOpen_ball.mem_nhds hξ) |>.fderivWithin
          (isOpen_ball.uniqueDiffWithinAt hξ)]
        exact hH_slice_zero ξ hξ)
      hξ₀ (mem_ball_self hε_pos)
  let ι : (Fin m₀ → ℂ) → (Fin d → ℂ) := fun w ↦ F (w, 0)
  let R : (Fin m₀ → ℂ) × (Fin k₀ → ℂ) → (Fin m₀ → ℂ) := fun p ↦ Φ (0, πβ (F p))
  have hι_an : AnalyticOnNhd ℂ ι (ball (0 : Fin m₀ → ℂ) r) := fun w hw ↦
    AnalyticAt.comp (g := F) (f := fun u : Fin m₀ → ℂ ↦ (u, (0 : Fin k₀ → ℂ)))
      (hF (w, 0) (by simpa [mem_ball, dist_zero_right, Prod.norm_def] using hw))
      (analyticAt_id.prod analyticAt_const)
  have hR_zero : R (0, 0) = 0 := hΦ_zero
  have hι_inj : Function.Injective (fderiv ℂ ι 0) := by
    have hfd : fderiv ℂ (fun w : Fin m₀ → ℂ ↦ fun i : Fin m₀ ↦ F (w, 0) (β i)) 0 =
        πβ.comp (fderiv ℂ ι 0) :=
      (πβ.hasFDerivAt.comp 0 (hι_an 0 (mem_ball_self hr)).differentiableAt.hasFDerivAt).fderiv
    obtain ⟨e, he⟩ := hβ
    intro u₁ u₂ hu
    exact e.injective (by
      have := congrArg πβ hu
      change (πβ.comp (fderiv ℂ ι 0)) u₁ = (πβ.comp (fderiv ℂ ι 0)) u₂ at this
      rwa [← hfd, ← he] at this)
  have hπF_cont : ContinuousAt (fun p ↦ πβ (F p)) (0, 0) :=
    πβ.continuous.continuousAt.comp (hF (0, 0) (mem_ball_self hr)).continuousAt
  have hR_an_nhd : ∀ᶠ p in 𝓝 (0 : (Fin m₀ → ℂ) × (Fin k₀ → ℂ)), AnalyticAt ℂ R p := by
    have hc : ContinuousAt (fun p : (Fin m₀ → ℂ) × (Fin k₀ → ℂ) ↦ ((0 : Fin k₀ → ℂ), πβ (F p)))
        (0, 0) := continuousAt_const.prodMk hπF_cont
    filter_upwards [ball_mem_nhds 0 hr, hc.preimage_mem_nhds (ball_mem_nhds (0, ζ₀) hε_pos)]
      with p hp hq
    let ψR : (Fin m₀ → ℂ) × (Fin k₀ → ℂ) → (Fin k₀ → ℂ) × (Fin m₀ → ℂ) :=
      fun q ↦ (0, πβ (F q))
    have hψR : AnalyticAt ℂ ψR p := analyticAt_const.prod ((πβ.analyticAt _).comp (hF p hp))
    change AnalyticAt ℂ (Φ ∘ ψR) p
    exact (hε (ψR p) hq).1.comp hψR
  have hfact_nhd : ∀ᶠ p in 𝓝 (0 : (Fin m₀ → ℂ) × (Fin k₀ → ℂ)),
      R p ∈ ball (0 : Fin m₀ → ℂ) r ∧ F p = ι (R p) := by
    have hmap_iff : ContinuousAt (fun p : (Fin m₀ → ℂ) × (Fin k₀ → ℂ) ↦
        (((p.2, p.1) : (Fin k₀ → ℂ) × (Fin m₀ → ℂ)), πβ (F p))) (0, 0) :=
      (continuousAt_snd.prodMk continuousAt_fst).prodMk hπF_cont
    have hR_cont : ContinuousAt R (0, 0) := hR_an_nhd.self_of_nhds.continuousAt
    filter_upwards [hmap_iff.preimage_mem_nhds hiff,
      continuousAt_snd.preimage_mem_nhds (ball_mem_nhds (0 : Fin k₀ → ℂ) hε_pos),
      hπF_cont.preimage_mem_nhds (ball_mem_nhds ζ₀ hε_pos),
      hR_cont.preimage_mem_nhds (by simpa [hR_zero] using ball_mem_nhds (0 : Fin m₀ → ℂ) hr)]
      with p hp_iff hp_ξ hp_ζ hp_R
    refine ⟨hp_R, ?_⟩
    have hΦp : Φ (p.2, πβ (F p)) = p.1 := hp_iff.mp rfl
    calc F p = F (Φ (p.2, πβ (F p)), p.2) := by rw [hΦp]
      _ = H (0, πβ (F p)) := hH_indep p.2 hp_ξ (πβ (F p)) hp_ζ
      _ = ι (R p) := rfl
  have hRw0_nhd : ∀ᶠ w in 𝓝 (0 : Fin m₀ → ℂ), R (w, 0) = w := by
    have hmap : ContinuousAt (fun w : Fin m₀ → ℂ ↦
        (((0 : Fin k₀ → ℂ), w), πβ (F (w, 0)))) 0 :=
      (continuousAt_const.prodMk continuousAt_id).prodMk
        (πβ.continuous.continuousAt.comp (hι_an 0 (mem_ball_self hr)).continuousAt)
    filter_upwards [hmap.preimage_mem_nhds hiff] with w hw; exact hw.mp rfl
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff_ball.mp (hR_an_nhd.and hfact_nhd)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff_ball.mp hRw0_nhd
  let δ_in : ℝ := min (min δ₁ δ₂) r
  refine ⟨δ_in, r, ι, R, lt_min (lt_min hδ₁_pos hδ₂_pos) hr, hr, min_le_right _ _, le_rfl,
    hι_an, ?_, fun _ _ ↦ rfl, hR_zero, hι_inj, ?_, ?_⟩
  · exact fun p hp ↦ (hδ₁ p (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp)).1
  · exact fun p hp ↦ (hδ₁ p (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp)).2
  · exact fun w hw ↦ hδ₂ w (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw)

end ConstantRankFactor

end PaperLib.Analysis.Analytic
