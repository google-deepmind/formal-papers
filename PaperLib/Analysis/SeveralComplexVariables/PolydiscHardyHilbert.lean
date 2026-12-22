/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation
public import PaperLib.Analysis.OperatorDilation.HardyMultidisk
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.Normalize

import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscCauchy
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscTensor
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Hilbert Hardy Spaces on Unit Polydiscs

This module develops the Hilbert space theory of the analytic Hardy space $H^2(\mathbb{D}^n)$ on
the open unit polydisc $\mathbb{D}^n \subset \mathbb{C}^n$, establishing its Parseval Taylor
isomorphism with $\ell^2(\mathbb{N}^n, \mathbb{C})$, the orthonormal monomial basis, the Szegő
reproducing kernel, and the standard antiunitary conjugation under standard Lean axioms.

## Main declarations

* `Complex.PolydiscHardySpace`: bundled Hilbert Hardy space $H^2(\mathbb{D}^n)$ of holomorphic
  functions on `unitPolydisc n` with bounded poly-radial $L^2$ torus means, normalized to `0`
  outside `unitPolydisc n`.
* `Complex.satisfiesPolydiscHardyBound_two_iff_diag`,
  `Complex.PolydiscHardySpace.mkOfDifferentiableOn`,
  `Complex.PolydiscHardySpace.mkOfDiagBound`: equivalence between multi-radius $[0, 1)^n$ and
  diagonal $(0, 1)$ radial $L^2$ mean bounds for holomorphic functions on $\mathbb{D}^n$, together
  with constructors from functions defined on $\mathbb{C}^n$.
* `Complex.PolydiscHardySpace.taylorEquiv`,
  `Complex.PolydiscHardySpace.norm_eq_toPolydisc`,
  `Complex.PolydiscHardySpace.norm_sq_eq_sSup_diag`,
  `Complex.PolydiscHardySpace.inner_eq_tsum`,
  `Complex.PolydiscHardySpace.hasSum_taylorCoeff_mul_monomial`: isometric isomorphism
  $H^2(\mathbb{D}^n) \simeq_{\mathbb{C}} \ell^2(\mathrm{Fin}\,n \to \mathbb{N}, \mathbb{C})$,
  Parseval identity, diagonal supremum norm formula, and unconditional Taylor series convergence.
* `Complex.PolydiscHardySpace.monomialBasis`,
  `Complex.PolydiscHardySpace.toHardyMultidiskEquiv`: orthonormal `HilbertBasis` of coordinate
  monomials $z^\alpha$ and unitary identification with `HardyMultidisk.HardySpace (Fin n) ℂ`.
* `Complex.PolydiscHardySpace.reproducingKernel`,
  `Complex.PolydiscHardySpace.normalizedReproducingKernel`,
  `Complex.PolydiscHardySpace.inner_reproducingKernel`,
  `Complex.PolydiscHardySpace.norm_reproducingKernel_sq`,
  `Complex.PolydiscHardySpace.dense_span_reproducingKernel`,
  `Complex.PolydiscHardySpace.ext_clm_of_reproducingKernel`: Szegő reproducing kernel
  $K_w(z) = \prod_{i=1}^n (1 - \overline{w_i} z_i)^{-1}$, normalized kernel, reproducing identity,
  closed-form norm, linear-span density, and bounded operator extensionality.
* `Complex.PolydiscHardySpace.standardConj`,
  `Complex.PolydiscHardySpace.standardConj_apply`,
  `Complex.PolydiscHardySpace.isConjugation_standardConj`: standard antiunitary conjugation
  $(\mathcal{J}f)(z) = \overline{f(\overline{z})}$ fixing every monomial basis element and sending
  $K_w$ to $K_{\overline{w}}$.
* `Complex.PolydiscHardySpace.bidisk_reproducingKernel_benchmark`: concrete $n = 2$ non-vacuity
  verification at $w = (1/2, i/3) \in \mathbb{D}^2$ computing $\|K_w\| = \sqrt{3/2}$, reproducing
  $(z_0 + 2 z_1)^2$, and witnessing $\mathcal{J} K_w \ne K_w$.

## References

* Molla Basir Ahamed, Vasudevarao Allu, Taimur Rahman, *Generalized weighted composition
  operators on Hardy space $H^2(\mathbb{D}^n)$*, arXiv:2312.01615 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Uniformity lp

namespace Complex

/-! ### Carrier, diagonal radial characterization, and constructors -/

local instance instFactZeroLtTwoPolydiscHardy : Fact ((0 : ℝ) < 2) := ⟨by positivity⟩

/-- For any holomorphic function on the open unit polydisc `unitPolydisc n`, uniform boundedness
of the multi-radius $L^2$ torus means over $[0, 1)^n$ is equivalent to uniform boundedness of the
diagonal radial $L^2$ means over $r \in (0, 1)$. -/
theorem satisfiesPolydiscHardyBound_two_iff_diag {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) :
    SatisfiesPolydiscHardyBound 2 n f ↔
      ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, polydiscRadialMean 2 f (fun _ ↦ r) ≤ M := by
  rw [satisfiesPolydiscHardyBound_iff]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun r hr ↦ hM (fun _ ↦ r) fun _ ↦ ⟨hr.1.le, hr.2⟩⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  refine ⟨M, fun r hr ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : r = fun _ : Fin 0 ↦ (1 / 2 : ℝ) := funext fun i ↦ Fin.elim0 i
    rw [heq]
    exact hM (1 / 2) ⟨by norm_num, by norm_num⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set R : ℝ := max (1 / 2) (Finset.univ.sup' hne r)
    have hR_gt : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
    have hR_lt : R < 1 := max_lt (by norm_num) ((Finset.sup'_lt_iff hne).mpr fun i _ ↦ (hr i).2)
    have hrR : ∀ i : Fin n, r i ≤ R := fun i ↦
      (Finset.le_sup' r (Finset.mem_univ i)).trans (le_max_right _ _)
    exact (PolydiscHardy.polydiscRadialMean_mono (by norm_num : (0 : ℝ) < 2) hf
      (fun i ↦ (hr i).1) hrR (fun _ ↦ hR_lt)).trans (hM R ⟨hR_gt, hR_lt⟩)

/-- The Hilbert Hardy space $H^2(\mathbb{D}^n)$ of holomorphic functions on the open unit polydisc
`unitPolydisc n` with uniformly bounded poly-radial $L^2$ torus means, canonically extended by `0`
outside `unitPolydisc n`. -/
structure PolydiscHardySpace (n : ℕ) where
  /-- The underlying analytic function in `PolydiscHardy 2 n`. -/
  toPolydisc : PolydiscHardy 2 n

namespace PolydiscHardySpace

/-- Coercion of elements of `PolydiscHardySpace n` to functions `(Fin n → ℂ) → ℂ`. -/
instance instFunLike {n : ℕ} : FunLike (PolydiscHardySpace n) (Fin n → ℂ) ℂ where
  coe f := f.toPolydisc
  coe_injective := by rintro ⟨f⟩ ⟨g⟩ h; congr 1; exact DFunLike.coe_injective h

@[simp]
theorem coe_mk {n : ℕ} (f : PolydiscHardy 2 n) :
    ((⟨f⟩ : PolydiscHardySpace n) : (Fin n → ℂ) → ℂ) = f := by rfl

/-- Evaluation of `f : PolydiscHardySpace n` agrees with evaluation of `f.toPolydisc`. -/
theorem apply_eq_toPolydisc {n : ℕ} (f : PolydiscHardySpace n) (z : Fin n → ℂ) :
    f z = f.toPolydisc z := by rfl

/-- The projection `PolydiscHardySpace.toPolydisc` is injective. -/
theorem toPolydisc_injective {n : ℕ} :
    Function.Injective (PolydiscHardySpace.toPolydisc (n := n)) := by
  rintro ⟨f⟩ ⟨g⟩ h; simpa using h

/-- Two elements of `PolydiscHardySpace n` agreeing on `unitPolydisc n` are equal. -/
@[ext]
theorem ext {n : ℕ} {f g : PolydiscHardySpace n} (h : ∀ z ∈ unitPolydisc n, f z = g z) : f = g :=
  toPolydisc_injective (PolydiscHardy.ext h)

/-- Elements of `PolydiscHardySpace n` vanish outside `unitPolydisc n`. -/
theorem eq_zero_of_notMem {n : ℕ} (f : PolydiscHardySpace n) {z : Fin n → ℂ}
    (hz : z ∉ unitPolydisc n) : f z = 0 :=
  f.toPolydisc.eq_zero_of_notMem hz

/-- Every element of `PolydiscHardySpace n` is complex differentiable on `unitPolydisc n`. -/
theorem differentiableOn {n : ℕ} (f : PolydiscHardySpace n) :
    DifferentiableOn ℂ f (unitPolydisc n) :=
  f.toPolydisc.differentiableOn

/-- Every element of `PolydiscHardySpace n` is analytic on `unitPolydisc n`. -/
theorem analyticOnNhd {n : ℕ} (f : PolydiscHardySpace n) :
    AnalyticOnNhd ℂ f (unitPolydisc n) :=
  (_root_.TauCeti.analyticOnNhd_iff_differentiableOn_of_finiteDimensional
    (isOpen_unitPolydisc n)).mpr f.differentiableOn

/-- Every element of `PolydiscHardySpace n` is continuous on `unitPolydisc n`. -/
theorem continuousOn {n : ℕ} (f : PolydiscHardySpace n) : ContinuousOn f (unitPolydisc n) :=
  f.toPolydisc.continuousOn

/-- Construct an element of `PolydiscHardySpace n` from a function complex differentiable on
`unitPolydisc n` satisfying `SatisfiesPolydiscHardyBound 2 n f`, normalizing values outside
`unitPolydisc n` to `0`. -/
noncomputable def mkOfDifferentiableOn {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) (hb : SatisfiesPolydiscHardyBound 2 n f) :
    PolydiscHardySpace n :=
  ⟨PolydiscHardy.mkOfDifferentiableOn f hf hb⟩

/-- Definitional expansion of `PolydiscHardySpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) (hb : SatisfiesPolydiscHardyBound 2 n f) :
    mkOfDifferentiableOn f hf hb = ⟨PolydiscHardy.mkOfDifferentiableOn f hf hb⟩ := by rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) (hb : SatisfiesPolydiscHardyBound 2 n f)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    mkOfDifferentiableOn f hf hb z = f z := by
  exact PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hf hb hz

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_notMem {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) (hb : SatisfiesPolydiscHardyBound 2 n f)
    {z : Fin n → ℂ} (hz : z ∉ unitPolydisc n) :
    mkOfDifferentiableOn f hf hb z = 0 := by
  exact PolydiscHardy.mkOfDifferentiableOn_apply_of_notMem hf hb hz

/-- Construct an element of `PolydiscHardySpace n` from a holomorphic function on `unitPolydisc n`
with uniformly bounded diagonal radial $L^2$ means over $r \in (0, 1)$. -/
noncomputable def mkOfDiagBound {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hb : ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, polydiscRadialMean 2 f (fun _ ↦ r) ≤ M) :
    PolydiscHardySpace n :=
  mkOfDifferentiableOn f hf ((satisfiesPolydiscHardyBound_two_iff_diag hf).mpr hb)

/-- Definitional expansion of `PolydiscHardySpace.mkOfDiagBound`. -/
theorem mkOfDiagBound_def {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hb : ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, polydiscRadialMean 2 f (fun _ ↦ r) ≤ M) :
    mkOfDiagBound f hf hb =
      mkOfDifferentiableOn f hf ((satisfiesPolydiscHardyBound_two_iff_diag hf).mpr hb) := by rfl

@[simp, grind =]
theorem mkOfDiagBound_apply_of_mem {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hb : ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, polydiscRadialMean 2 f (fun _ ↦ r) ≤ M)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    mkOfDiagBound f hf hb z = f z := by
  exact mkOfDifferentiableOn_apply_of_mem hf _ hz

@[simp, grind =]
theorem mkOfDiagBound_apply_of_notMem {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hb : ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, polydiscRadialMean 2 f (fun _ ↦ r) ≤ M)
    {z : Fin n → ℂ} (hz : z ∉ unitPolydisc n) :
    mkOfDiagBound f hf hb z = 0 := by
  exact mkOfDifferentiableOn_apply_of_notMem hf _ hz

/-! ### Algebraic operations on `PolydiscHardySpace n` -/

/-- Zero element of `PolydiscHardySpace n`. -/
noncomputable instance instZero {n : ℕ} : Zero (PolydiscHardySpace n) := ⟨⟨0⟩⟩

/-- Addition on `PolydiscHardySpace n`. -/
noncomputable instance instAdd {n : ℕ} : Add (PolydiscHardySpace n) :=
  ⟨fun f g ↦ ⟨f.toPolydisc + g.toPolydisc⟩⟩

/-- Negation on `PolydiscHardySpace n`. -/
noncomputable instance instNeg {n : ℕ} : Neg (PolydiscHardySpace n) :=
  ⟨fun f ↦ ⟨-f.toPolydisc⟩⟩

/-- Subtraction on `PolydiscHardySpace n`. -/
noncomputable instance instSub {n : ℕ} : Sub (PolydiscHardySpace n) :=
  ⟨fun f g ↦ ⟨f.toPolydisc - g.toPolydisc⟩⟩

/-- Scalar multiplication by `ℕ` on `PolydiscHardySpace n`. -/
noncomputable instance instSMulNat {n : ℕ} : SMul ℕ (PolydiscHardySpace n) :=
  ⟨fun k f ↦ ⟨k • f.toPolydisc⟩⟩

/-- Scalar multiplication by `ℤ` on `PolydiscHardySpace n`. -/
noncomputable instance instSMulInt {n : ℕ} : SMul ℤ (PolydiscHardySpace n) :=
  ⟨fun k f ↦ ⟨k • f.toPolydisc⟩⟩

/-- Complex scalar multiplication on `PolydiscHardySpace n`. -/
noncomputable instance instSMulComplex {n : ℕ} : SMul ℂ (PolydiscHardySpace n) :=
  ⟨fun c f ↦ ⟨c • f.toPolydisc⟩⟩

@[simp, grind =]
theorem zero_apply {n : ℕ} (z : Fin n → ℂ) : (0 : PolydiscHardySpace n) z = 0 := by
  exact PolydiscHardy.zero_apply z

@[simp, grind =]
theorem add_apply {n : ℕ} (f g : PolydiscHardySpace n) (z : Fin n → ℂ) :
    (f + g) z = f z + g z := by
  exact PolydiscHardy.add_apply f.toPolydisc g.toPolydisc z

@[simp, grind =]
theorem neg_apply {n : ℕ} (f : PolydiscHardySpace n) (z : Fin n → ℂ) : (-f) z = -f z := by
  exact PolydiscHardy.neg_apply f.toPolydisc z

@[simp, grind =]
theorem sub_apply {n : ℕ} (f g : PolydiscHardySpace n) (z : Fin n → ℂ) :
    (f - g) z = f z - g z := by
  exact PolydiscHardy.sub_apply f.toPolydisc g.toPolydisc z

@[simp, grind =]
theorem smul_apply {n : ℕ} (c : ℂ) (f : PolydiscHardySpace n) (z : Fin n → ℂ) :
    (c • f) z = c * f z := by
  exact PolydiscHardy.smul_apply c f.toPolydisc z

/-- Additive commutative group structure on `PolydiscHardySpace n`. -/
noncomputable instance instAddCommGroup {n : ℕ} : AddCommGroup (PolydiscHardySpace n) :=
  toPolydisc_injective.addCommGroup _ (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Complex vector space structure on `PolydiscHardySpace n`. -/
noncomputable instance instModuleComplex {n : ℕ} : Module ℂ (PolydiscHardySpace n) :=
  Function.Injective.module ℂ
    { toFun := toPolydisc, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
    toPolydisc_injective (fun _ _ ↦ by rfl)

/-! ### Torus monomial orthogonality and Parseval's identity -/

private lemma fourier_one_pow (m : ℕ) (t : AddCircle (1 : ℝ)) :
    (AddCircle.fourier (T := 1) (1 : ℤ) t) ^ m = AddCircle.fourier (T := 1) (m : ℤ) t := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← AddCircle.fourier_add]; push_cast; rfl

private lemma integral_conj_fourier_mul_fourier (a b : ℕ) :
    ∫ t : AddCircle (1 : ℝ),
      star (AddCircle.fourier (T := 1) (a : ℤ) t) * AddCircle.fourier (T := 1) (b : ℤ) t
        ∂PolydiscHardyCore.unitCircleMeasure =
      if a = b then 1 else 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  have horth := orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T :=
      (1 : ℝ))) (a : ℤ) (b : ℤ)
  rw [ContinuousMap.inner_toLp] at horth
  have hcongr : (∫ t : AddCircle (1 : ℝ),
      star (AddCircle.fourier (T := 1) (a : ℤ) t) * AddCircle.fourier (T :=
          1) (b : ℤ) t ∂AddCircle.haarAddCircle) =
      ∫ t : AddCircle (1 : ℝ),
        AddCircle.fourier (T := 1) (b : ℤ) t * starRingEnd ℂ (AddCircle.fourier (T := 1) (a : ℤ) t)
          ∂AddCircle.haarAddCircle :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only
      rw [starRingEnd_apply, mul_comm])
  rw [hcongr]
  simpa [RCLike.inner_apply, Int.ofNat_inj] using horth

private noncomputable def torusMonomial {n : ℕ} (α : Fin n → ℕ)
    (θ : Fin n → AddCircle (1 : ℝ)) : ℂ :=
  ∏ i : Fin n, AddCircle.fourier (T := 1) (α i : ℤ) (θ i)

private lemma continuous_torusMonomial {n : ℕ} (α : Fin n → ℕ) :
    Continuous (torusMonomial α) := by
  unfold torusMonomial; fun_prop

private lemma integral_conj_torusMonomial_mul {n : ℕ} (α β : Fin n → ℕ) :
    ∫ θ, star (torusMonomial α θ) * torusMonomial β θ ∂(polydiscTorusMeasure n) =
      if α = β then 1 else 0 := by
  induction n with
  | zero =>
    rw [PolydiscHardy.integral_polydiscTorusMeasure_zero]
    simp [torusMonomial, Subsingleton.elim α β]
  | succ d ih =>
    have hcont : Continuous fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
        star (torusMonomial α θ) * torusMonomial β θ :=
      (continuous_torusMonomial α).star.mul (continuous_torusMonomial β)
    rw [PolydiscHardy.integral_polydiscTorusMeasure_succ_left hcont]
    have hsplit : ∀ (θ₀ : AddCircle (1 : ℝ)) (θ' : Fin d → AddCircle (1 : ℝ)),
        star (torusMonomial α (Fin.cons θ₀ θ')) * torusMonomial β (Fin.cons θ₀ θ') =
          (star (AddCircle.fourier (T := 1) (α 0 : ℤ) θ₀) * AddCircle.fourier (T :=
              1) (β 0 : ℤ) θ₀) *
            (star (torusMonomial (Fin.tail α) θ') *
              torusMonomial (Fin.tail β) θ') := fun θ₀ θ' ↦ by
      simp only [torusMonomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, star_mul,
        Fin.tail]
      ring
    simp_rw [hsplit, MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
    rw [integral_conj_fourier_mul_fourier (α 0) (β 0), ih (Fin.tail α) (Fin.tail β)]
    by_cases h0 : α 0 = β 0
    · by_cases ht : Fin.tail α = Fin.tail β
      · have heq : α = β := by rw [← Fin.cons_self_tail α, ← Fin.cons_self_tail β, h0, ht]
        simp [heq]
      · have hne : α ≠ β := fun h ↦ ht (congr_arg Fin.tail h)
        simp [h0, ht, hne]
    · have hne : α ≠ β := fun h ↦ h0 (congr_arg (fun v ↦ v 0) h)
      simp [h0, hne]

private lemma integral_norm_sum_torusMonomial_sq {n : ℕ} (F : Finset (Fin n → ℕ))
    (b : (Fin n → ℕ) → ℂ) :
    ∫ θ, ‖∑ α ∈ F, b α * torusMonomial α θ‖ ^ 2 ∂(polydiscTorusMeasure n) =
      ∑ α ∈ F, ‖b α‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hint :
      ((∫ θ, ‖∑ α ∈ F, b α * torusMonomial α θ‖ ^ 2 ∂(polydiscTorusMeasure n) : ℝ) : ℂ) =
        ∫ θ, ((‖∑ α ∈ F, b α * torusMonomial α θ‖ ^ 2 : ℝ) : ℂ) ∂(polydiscTorusMeasure n) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  have hexp : ∀ θ : Fin n → AddCircle (1 : ℝ),
      ((‖∑ α ∈ F, b α * torusMonomial α θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ α ∈ F, ∑ β ∈ F,
          (star (b α) * b β) * (star (torusMonomial α θ) * torusMonomial β θ) := fun θ ↦ by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm, starRingEnd_apply, star_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [star_mul]; ring
  rw [hint, MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [MeasureTheory.integral_finsetSum F (f := fun α θ ↦
      ∑ β ∈ F, (star (b α) * b β) * (star (torusMonomial α θ) * torusMonomial β θ))
    fun α _ ↦ MeasureTheory.integrable_finsetSum F (f := fun β θ ↦
      (star (b α) * b β) * (star (torusMonomial α θ) * torusMonomial β θ)) fun β _ ↦
      PolydiscHardy.integrable_of_continuous_polydiscTorus <|
        continuous_const.mul ((continuous_torusMonomial α).star.mul (continuous_torusMonomial β))]
  have hrow : ∀ α ∈ F,
      ∫ θ, (∑ β ∈ F, (star (b α) * b β) * (star (torusMonomial α θ) * torusMonomial β θ))
          ∂(polydiscTorusMeasure n) =
        ((‖b α‖ ^ 2 : ℝ) : ℂ) := fun α hα ↦ by
    rw [MeasureTheory.integral_finsetSum F (f := fun β θ ↦
        (star (b α) * b β) * (star (torusMonomial α θ) * torusMonomial β θ)) fun β _ ↦
      PolydiscHardy.integrable_of_continuous_polydiscTorus <|
        continuous_const.mul ((continuous_torusMonomial α).star.mul (continuous_torusMonomial β))]
    simp_rw [MeasureTheory.integral_const_mul, integral_conj_torusMonomial_mul]
    have hite : ∀ β : Fin n → ℕ,
        (star (b α) * b β) * (if α = β then (1 : ℂ) else 0) =
          if β = α then star (b α) * b α else 0 := fun β ↦ by
      by_cases h : β = α
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hite]
    rw [Finset.sum_ite_eq' F α, ite_eq_left_iff.mpr fun h ↦ (h hα).elim, mul_comm,
      ← starRingEnd_apply, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [Finset.sum_congr rfl hrow, Complex.ofReal_sum]

private lemma polydiscRadialMean_two_sum_monomial {n : ℕ} (F : Finset (Fin n → ℕ))
    (a : (Fin n → ℕ) → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    polydiscRadialMean 2 (fun z : Fin n → ℂ ↦ ∑ α ∈ F, a α * ∏ i : Fin n, z i ^ α i)
        (fun _ ↦ r) =
      ∑ α ∈ F, ‖a α‖ ^ 2 * r ^ (2 * ∑ i : Fin n, α i) := by
  rw [polydiscRadialMean_def]
  have hpt : ∀ θ : Fin n → AddCircle (1 : ℝ),
      ‖∑ α ∈ F, a α * ∏ i : Fin n, polydiscRadialPoint (fun _ ↦ r) θ i ^ α i‖ ^ (2 : ℝ) =
        ‖∑ α ∈ F, (a α * (r : ℂ) ^ (∑ i : Fin n, α i)) * torusMonomial α θ‖ ^ 2 := fun θ ↦ by
    rw [Real.rpow_ofNat]; congr 2
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [polydiscRadialPoint_apply, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, torusMonomial, fourier_one_pow]
    ring
  simp_rw [hpt]
  rw [integral_norm_sum_torusMonomial_sq]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr, mul_pow, ← pow_mul,
    mul_comm 2]

private lemma taylorCoeffFun_eq_taylorCoeffCLM {n : ℕ} (f : PolydiscHardy 2 n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (α : Fin n → ℕ) :
    PolydiscHardy.taylorCoeffFun s α f = PolydiscHardy.taylorCoeffCLM 2 n α f := by
  set ρ : ℝ := s / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρs : ρ < s := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := hρs.trans hs1
  have hρ : ρ ∈ Set.Ico (0 : ℝ) 1 := ⟨hρ0.le, hρ1⟩
  let g : ℕ → PolydiscHardy 2 n := fun N ↦
    PolydiscHardy.ofEntire 2 n le_rfl
      (fun z ↦ PolydiscHardy.taylorPoly s N f (fun i ↦ (ρ : ℂ) * z i))
      ((PolydiscHardy.differentiable_taylorPoly s N f).comp
        (differentiable_pi.mpr fun i ↦ (differentiable_const _).mul (differentiable_apply i)))
  have htend_norm := PolydiscHardy.tendsto_ofEntire_taylorPoly_dilate
    (p := 2) le_rfl f hρ0.le hρs hs1
  have hdil_eq : PolydiscHardy.dilate f hρ = PolydiscHardy.radDil hρ0.le hρ1 f := by
    ext z hz
    rw [PolydiscHardy.dilate_apply_of_mem f hρ hz,
      PolydiscHardy.radDil_apply_of_mem hρ0.le hρ1 f hz]
  have htend_g : Tendsto g atTop (𝓝 (PolydiscHardy.radDil hρ0.le hρ1 f)) := by
    rw [(PolydiscHardy.nhds_hasBasis (PolydiscHardy.radDil hρ0.le hρ1 f)).tendsto_right_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp htend_norm) ε hε] with N hN
    rw [PolydiscHardy.norm_sub_rev, ← hdil_eq]
    simpa [Real.dist_eq, abs_of_nonneg (PolydiscHardy.norm_nonneg _)] using hN
  have htend_clm : Tendsto (fun N ↦ PolydiscHardy.taylorCoeffCLM 2 n α (g N)) atTop
      (𝓝 (((ρ : ℂ) ^ ∑ i : Fin n, α i) * PolydiscHardy.taylorCoeffCLM 2 n α f)) := by
    rw [← PolydiscHardy.taylorCoeffCLM_dilate hρ0.le hρ1 f α]
    exact ((PolydiscHardy.taylorCoeffCLM 2 n α).continuous.tendsto _).comp htend_g
  have hg_eq : ∀ N : ℕ, (∑ i : Fin n, α i) < N →
      PolydiscHardy.taylorCoeffCLM 2 n α (g N) =
        ((ρ : ℂ) ^ ∑ i : Fin n, α i) * PolydiscHardy.taylorCoeffFun s α f := by
    intro N hN
    let box : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n ↦ Finset.range N
    have hdecomp : g N = ∑ β ∈ box,
        (PolydiscHardy.taylorCoeffFun s β f * (ρ : ℂ) ^ ∑ i : Fin n, β i) •
          PolydiscHardy.monomial 2 n β := by
      ext z hz
      rw [PolydiscHardy.ofEntire_apply_of_mem _ _ _ _ _ hz, PolydiscHardy.taylorPoly_def]
      have hsum_apply : ∀ u : Finset (Fin n → ℕ),
          (∑ β ∈ u, (PolydiscHardy.taylorCoeffFun s β f * (ρ : ℂ) ^ ∑ i : Fin n, β i) •
              PolydiscHardy.monomial 2 n β) z =
            ∑ β ∈ u, (PolydiscHardy.taylorCoeffFun s β f * (ρ : ℂ) ^ ∑ i : Fin n, β i) *
              PolydiscHardy.monomial 2 n β z := fun u ↦ by
        classical
        induction u using Finset.induction_on with
        | empty => simp [PolydiscHardy.zero_apply]
        | insert β u hβ ih =>
          rw [Finset.sum_insert hβ, Finset.sum_insert hβ, PolydiscHardy.add_apply,
            PolydiscHardy.smul_apply, ih]
      rw [hsum_apply]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [PolydiscHardy.monomial_apply_of_mem β hz]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    have hα_mem : α ∈ box := by
      simp only [box, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i ↦ lt_of_le_of_lt
        (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)) hN
    rw [hdecomp, map_sum]
    simp_rw [map_smul, PolydiscHardy.taylorCoeffCLM_monomial, smul_eq_mul]
    have hite : ∀ β : Fin n → ℕ,
        (PolydiscHardy.taylorCoeffFun s β f * (ρ : ℂ) ^ ∑ i : Fin n, β i) *
          (if α = β then (1 : ℂ) else 0) =
        if β = α then ((ρ : ℂ) ^ ∑ i : Fin n, α i) *
          PolydiscHardy.taylorCoeffFun s α f else 0 := by
      intro β
      by_cases h : β = α
      · subst h; simp [mul_comm]
      · simp [h, Ne.symm h]
    simp_rw [hite]
    rw [Finset.sum_ite_eq' box α, ite_eq_left_iff.mpr fun h ↦ (h hα_mem).elim]
  have hev : (fun N ↦ PolydiscHardy.taylorCoeffCLM 2 n α (g N)) =ᶠ[atTop]
      fun _ ↦ ((ρ : ℂ) ^ ∑ i : Fin n, α i) * PolydiscHardy.taylorCoeffFun s α f :=
    eventually_atTop.mpr ⟨(∑ i : Fin n, α i) + 1, fun N hN ↦ hg_eq N (Nat.lt_of_succ_le hN)⟩
  have heq_mul : ((ρ : ℂ) ^ ∑ i : Fin n, α i) * PolydiscHardy.taylorCoeffFun s α f =
      ((ρ : ℂ) ^ ∑ i : Fin n, α i) * PolydiscHardy.taylorCoeffCLM 2 n α f :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) htend_clm
  exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ0.ne')) heq_mul

private lemma tendsto_sum_box_polydiscRadialMean {n : ℕ} (f : PolydiscHardy 2 n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range N),
        ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2 * r ^ (2 * ∑ i : Fin n, α i))
      atTop (𝓝 (polydiscRadialMean 2 f (fun _ ↦ r))) := by
  set s : ℝ := (r + 1) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hs0 : 0 < s := hr0.trans hrs
  obtain ⟨C, hC0, hC⟩ := PolydiscHardy.norm_sub_taylorPoly_le hr0.le hrs hs1 f.differentiableOn
  have hterm_eq : ∀ N : ℕ,
      (∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range N),
          ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2 * r ^ (2 * ∑ i : Fin n, α i)) =
        polydiscRadialMean 2 (PolydiscHardy.taylorPoly s N f) (fun _ ↦ r) := fun N ↦ by
    rw [← polydiscRadialMean_two_sum_monomial _ _ hr0.le]
    congr 1; funext z; rw [PolydiscHardy.taylorPoly_def]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [taylorCoeffFun_eq_taylorCoeffCLM f hs0 hs1 α]
  simp_rw [hterm_eq]
  have hcont_f : Continuous fun θ : Fin n → AddCircle (1 : ℝ) ↦
      f (polydiscRadialPoint (fun _ ↦ r) θ) :=
    f.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
      (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hr0.le, hr1⟩)
  obtain ⟨Mf, hMf⟩ := (isCompact_univ.image hcont_f.norm).isBounded.subset_closedBall 0
  have hbd_f : ∀ θ : Fin n → AddCircle (1 : ℝ),
      ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ≤ Mf := fun θ ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hMf ⟨θ, mem_univ _, rfl⟩
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hbd_f 0)
  let err : ℕ → ℝ := fun N ↦ C * (r / s) ^ N
  have herr_nn : ∀ N, 0 ≤ err N := fun N ↦
    mul_nonneg hC0 (pow_nonneg (div_nonneg hr0.le hs0.le) N)
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0.le hs0.le)
        ((div_lt_one hs0).mpr hrs))
  have hdiff_le : ∀ N : ℕ,
      |polydiscRadialMean 2 (PolydiscHardy.taylorPoly s N f) (fun _ ↦ r) -
          polydiscRadialMean 2 f (fun _ ↦ r)| ≤
        (2 * Mf + err N) * err N := fun N ↦ by
    rw [polydiscRadialMean_def, polydiscRadialMean_def]
    have hcont_P : Continuous fun θ : Fin n → AddCircle (1 : ℝ) ↦
        PolydiscHardy.taylorPoly s N f (polydiscRadialPoint (fun _ ↦ r) θ) :=
      (PolydiscHardy.differentiable_taylorPoly s N f).continuous.comp
        (continuous_polydiscRadialPoint _)
    rw [← MeasureTheory.integral_sub
      (PolydiscHardy.integrable_of_continuous_polydiscTorus
        (hcont_P.norm.rpow_const fun _ ↦ Or.inr (by norm_num)))
      (PolydiscHardy.integrable_of_continuous_polydiscTorus
        (hcont_f.norm.rpow_const fun _ ↦ Or.inr (by norm_num))),
      ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ θ : Fin n → AddCircle (1 : ℝ),
        ‖‖PolydiscHardy.taylorPoly s N f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ (2 : ℝ) -
            ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ (2 : ℝ)‖ ≤
          (2 * Mf + err N) * err N := fun θ ↦ by
      rw [Real.rpow_ofNat, Real.rpow_ofNat, Real.norm_eq_abs]
      set a := ‖PolydiscHardy.taylorPoly s N f (polydiscRadialPoint (fun _ ↦ r) θ)‖
      set b := ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖
      have hrad : ∀ i : Fin n, ‖polydiscRadialPoint (fun _ ↦ r) θ i‖ ≤ r := fun i ↦ by
        rw [norm_polydiscRadialPoint_apply, abs_of_nonneg hr0.le]
      have hab_diff : |a - b| ≤ err N := by
        rw [abs_sub_comm]
        exact (abs_norm_sub_norm_le _ _).trans (hC N _ hrad)
      have hab_sum : a + b ≤ 2 * Mf + err N := by
        have h1 : a - b ≤ err N := (le_abs_self _).trans hab_diff
        linarith [hbd_f θ]
      have hsq : |a ^ 2 - b ^ 2| = (a + b) * |a - b| := by
        rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hsq]
      exact mul_le_mul hab_sum hab_diff (abs_nonneg _) (by linarith [herr_nn N])
    calc ∫ θ, ‖‖PolydiscHardy.taylorPoly s N f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ (2 : ℝ) -
            ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ (2 : ℝ)‖ ∂(polydiscTorusMeasure n)
        ≤ ∫ _θ, (2 * Mf + err N) * err N ∂(polydiscTorusMeasure n) :=
          MeasureTheory.integral_mono
            (PolydiscHardy.integrable_of_continuous_polydiscTorus <|
              ((hcont_P.norm.rpow_const fun _ ↦ Or.inr (by norm_num)).sub
                (hcont_f.norm.rpow_const fun _ ↦ Or.inr (by norm_num))).norm)
            (integrable_const _) hpt
      _ = (2 * Mf + err N) * err N := by
          rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hzero : Tendsto (fun N ↦ (2 * Mf + err N) * err N) atTop (𝓝 0) := by
    simpa [add_zero, mul_zero] using (tendsto_const_nhds.add herr_tend).mul herr_tend
  filter_upwards [(Metric.tendsto_nhds.mp hzero) ε hε] with N hN
  have hbd_nn : 0 ≤ (2 * Mf + err N) * err N :=
    mul_nonneg (by linarith [herr_nn N]) (herr_nn N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hbd_nn] at hN
  rw [Real.dist_eq]
  exact (hdiff_le N).trans_lt hN

private lemma memℓp_and_parseval_polydiscHardy {n : ℕ} (f : PolydiscHardy 2 n) :
    Memℓp (fun α : Fin n → ℕ ↦ PolydiscHardy.taylorCoeffCLM 2 n α f) 2 ∧
      ‖f‖ ^ 2 = ∑' α : Fin n → ℕ, ‖PolydiscHardy.taylorCoeffCLM 2 n α f‖ ^ 2 := by
  let c : (Fin n → ℕ) → ℂ := fun α ↦ PolydiscHardy.taylorCoeffCLM 2 n α f
  have hfin_le : ∀ F : Finset (Fin n → ℕ), ∑ α ∈ F, ‖c α‖ ^ 2 ≤ ‖f‖ ^ 2 := fun F ↦ by
    let N₀ : ℕ := F.sup (fun α ↦ Finset.univ.sup α) + 1
    have hF_sub : F ⊆ Fintype.piFinset (fun _ : Fin n ↦ Finset.range N₀) := fun α hα ↦ by
      simp only [Fintype.mem_piFinset, Finset.mem_range]
      exact fun i ↦ Nat.lt_succ_of_le
        ((Finset.le_sup (Finset.mem_univ i)).trans (Finset.le_sup hα))
    have hr_le : ∀ r : ℝ, 0 < r → r < 1 →
        ∑ α ∈ F, ‖c α‖ ^ 2 * r ^ (2 * ∑ i : Fin n, α i) ≤ ‖f‖ ^ 2 := fun r hr0 hr1 ↦ by
      have htend := tendsto_sum_box_polydiscRadialMean f hr0 hr1
      have hge : ∀ N : ℕ, N₀ ≤ N →
          ∑ α ∈ F, ‖c α‖ ^ 2 * r ^ (2 * ∑ i : Fin n, α i) ≤
            ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range N),
              ‖c α‖ ^ 2 * r ^ (2 * ∑ i : Fin n, α i) := fun N hN ↦ by
        refine Finset.sum_le_sum_of_subset_of_nonneg (hF_sub.trans fun α hα ↦ ?_) fun _ _ _ ↦
          mul_nonneg (sq_nonneg _) (pow_nonneg hr0.le _)
        simp only [Fintype.mem_piFinset, Finset.mem_range] at hα ⊢
        exact fun i ↦ lt_of_lt_of_le (hα i) hN
      refine (ge_of_tendsto htend (eventually_atTop.mpr ⟨N₀, hge⟩)).trans ?_
      simpa [Real.rpow_ofNat] using PolydiscHardy.polydiscRadialMean_le_norm_rpow f
        (r := fun _ ↦ r) (fun _ ↦ ⟨hr0.le, hr1⟩)
    have hcont : Continuous fun r : ℝ ↦ ∑ α ∈ F, ‖c α‖ ^ 2 * r ^ (2 * ∑ i : Fin n, α i) := by
      fun_prop
    have htend_r : Tendsto (fun r : ℝ ↦ ∑ α ∈ F, ‖c α‖ ^ 2 * r ^ (2 * ∑ i : Fin n, α i))
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ α ∈ F, ‖c α‖ ^ 2)) := by
      have h1 : ∑ α ∈ F, ‖c α‖ ^ 2 =
          ∑ α ∈ F, ‖c α‖ ^ 2 * (1 : ℝ) ^ (2 * ∑ i : Fin n, α i) := by simp
      rw [h1]
      exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend_r
      (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ hr_le r hr.1 hr.2)
  have hsum : Summable (fun α : Fin n → ℕ ↦ ‖c α‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  have hmem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [Real.rpow_ofNat] using hsum
  have hnorm_le : ‖f‖ ^ 2 ≤ ∑' α : Fin n → ℕ, ‖c α‖ ^ 2 := by
    have hrad_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        polydiscRadialMean 2 f (fun _ ↦ r) ≤ ∑' α : Fin n → ℕ, ‖c α‖ ^ 2 := fun r hr ↦ by
      refine le_of_tendsto (tendsto_sum_box_polydiscRadialMean f hr.1 hr.2)
        (Eventually.of_forall fun N ↦ ?_)
      refine (Finset.sum_le_sum fun α _ ↦
        mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)).trans ?_
      exact hsum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have htend_diag := PolydiscHardy.tendsto_polydiscRadialMean_diag f
    rw [Real.rpow_ofNat] at htend_diag
    exact le_of_tendsto htend_diag (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) hrad_le)
  exact ⟨hmem, le_antisymm hnorm_le (hsum.tsum_le_of_sum_le hfin_le)⟩

private lemma exists_polydiscHardy_of_lp {n : ℕ} (c : ℓ²(Fin n → ℕ, ℂ)) :
    ∃ f : PolydiscHardy 2 n, ∀ α : Fin n → ℕ, PolydiscHardy.taylorCoeffCLM 2 n α f = c α := by
  have hsum : Summable (fun α : Fin n → ℕ ↦ ‖c α‖ ^ 2) := by
    have h := (lp.memℓp c).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simpa [Real.rpow_ofNat] using h
  let S : Finset (Fin n → ℕ) → PolydiscHardy 2 n :=
    fun F ↦ ∑ α ∈ F, c α • PolydiscHardy.monomial 2 n α
  have hcoeff_S : ∀ (F : Finset (Fin n → ℕ)) (α : Fin n → ℕ),
      PolydiscHardy.taylorCoeffCLM 2 n α (S F) = if α ∈ F then c α else 0 := fun F α ↦ by
    dsimp [S]
    rw [map_sum]
    simp_rw [map_smul, PolydiscHardy.taylorCoeffCLM_monomial, smul_eq_mul]
    have hite : ∀ β : Fin n → ℕ,
        c β * (if α = β then (1 : ℂ) else 0) = if β = α then c α else 0 := fun β ↦ by
      by_cases h : β = α
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hite]
    rw [Finset.sum_ite_eq' F α]
  have hcauchy : Cauchy (Filter.map S atTop) := by
    rw [PolydiscHardy.uniformity_hasBasis.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    have hhas := hsum.hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
    obtain ⟨F₀, hF₀⟩ := hhas (ε ^ 2 / 2) (by positivity)
    refine ⟨S '' {F | F₀ ⊆ F}, ?_, ?_⟩
    · rw [Filter.mem_map]
      filter_upwards [Filter.eventually_ge_atTop F₀] with F hF
      exact ⟨F, hF, rfl⟩
    · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
      change ‖S F₁ - S F₂‖ < ε
      classical
      let K : Finset (Fin n → ℕ) := (F₁ ∪ F₂) \ F₀
      have hparseval := (memℓp_and_parseval_polydiscHardy (S F₁ - S F₂)).2
      have hvanish : ∀ α ∉ K,
          PolydiscHardy.taylorCoeffCLM 2 n α (S F₁ - S F₂) = 0 := fun α hα ↦ by
        rw [map_sub, hcoeff_S, hcoeff_S]
        by_cases h0 : α ∈ F₀
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (hF₁ h0)).elim,
            ite_eq_left_iff.mpr fun h ↦ (h (hF₂ h0)).elim, sub_self]
        · have hnot1 : α ∉ F₁ :=
            fun h1 ↦ hα (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h1, h0⟩)
          have hnot2 : α ∉ F₂ :=
            fun h2 ↦ hα (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h2, h0⟩)
          rw [ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hnot2 h).elim, sub_self]
      rw [tsum_eq_sum (s := K) (fun α hα ↦ by simp [hvanish α hα])] at hparseval
      have hK_le : ∑ α ∈ K, ‖PolydiscHardy.taylorCoeffCLM 2 n α (S F₁ - S F₂)‖ ^ 2 ≤
          ∑ α ∈ K, ‖c α‖ ^ 2 := Finset.sum_le_sum fun α _ ↦ by
        rw [map_sub, hcoeff_S, hcoeff_S]
        by_cases h1 : α ∈ F₁ <;> by_cases h2 : α ∈ F₂ <;> simp [h1, h2]
      have hsum_K : ∑ α ∈ K, ‖c α‖ ^ 2 =
          (∑ α ∈ F₀ ∪ K, ‖c α‖ ^ 2) - ∑ α ∈ F₀, ‖c α‖ ^ 2 := by
        rw [Finset.sum_union Finset.disjoint_sdiff, add_sub_cancel_left]
      have hle_tsum : ∑ α ∈ F₀ ∪ K, ‖c α‖ ^ 2 ≤ ∑' α, ‖c α‖ ^ 2 :=
        hsum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      have hF₀_dist := hF₀ F₀ Subset.rfl
      rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hsum.sum_le_tsum F₀ fun _ _ ↦ sq_nonneg _))] at hF₀_dist
      have hε_sq : 0 < ε ^ 2 := sq_pos_of_pos hε
      have hsq_lt : ‖S F₁ - S F₂‖ ^ 2 < ε ^ 2 := by
        linarith [hparseval, hK_le, hsum_K, hle_tsum, hF₀_dist, hε_sq]
      nlinarith [PolydiscHardy.norm_nonneg (S F₁ - S F₂)]
  obtain ⟨f, hf⟩ := CompleteSpace.complete hcauchy
  refine ⟨f, fun α ↦ ?_⟩
  have htend_clm : Tendsto (fun F ↦ PolydiscHardy.taylorCoeffCLM 2 n α (S F)) atTop
      (𝓝 (PolydiscHardy.taylorCoeffCLM 2 n α f)) :=
    ((PolydiscHardy.taylorCoeffCLM 2 n α).continuous.tendsto f).comp hf
  have hev : (fun F ↦ PolydiscHardy.taylorCoeffCLM 2 n α (S F)) =ᶠ[atTop] fun _ ↦ c α := by
    filter_upwards [Filter.eventually_ge_atTop ({α} : Finset (Fin n → ℕ))] with F hF
    rw [hcoeff_S, ite_eq_left_iff.mpr fun h ↦ (h (hF (Finset.mem_singleton_self α))).elim]
  exact tendsto_nhds_unique htend_clm (tendsto_const_nhds.congr' hev.symm)

/-! ### Hilbert space structure and `taylorEquiv` -/

/-- For every `f : PolydiscHardySpace n`, its Taylor coefficient family at the origin belongs to
`ℓ²(Fin n → ℕ, ℂ)`. -/
theorem memℓp_taylorCoeff {n : ℕ} (f : PolydiscHardySpace n) :
    Memℓp (fun α : Fin n → ℕ ↦ Complex.holomorphicTaylorCoeff f 0 α) 2 := by
  have h := (memℓp_and_parseval_polydiscHardy f.toPolydisc).1
  simp only [PolydiscHardy.taylorCoeffCLM_apply] at h
  exact h

private lemma holomorphicTaylorCoeff_add_zero {n : ℕ} (f g : PolydiscHardySpace n)
    (α : Fin n → ℕ) :
    Complex.holomorphicTaylorCoeff (f + g) 0 α =
      Complex.holomorphicTaylorCoeff f 0 α + Complex.holomorphicTaylorCoeff g 0 α := by
  have hf := PolydiscHardy.taylorCoeffCLM_apply 2 n α f.toPolydisc
  have hg := PolydiscHardy.taylorCoeffCLM_apply 2 n α g.toPolydisc
  have hfg := PolydiscHardy.taylorCoeffCLM_apply 2 n α (f + g).toPolydisc
  have hmap := map_add (PolydiscHardy.taylorCoeffCLM 2 n α) f.toPolydisc g.toPolydisc
  rw [hf, hg] at hmap
  exact hfg.symm.trans hmap

private lemma holomorphicTaylorCoeff_smul_zero {n : ℕ} (c : ℂ) (f : PolydiscHardySpace n)
    (α : Fin n → ℕ) :
    Complex.holomorphicTaylorCoeff (c • f) 0 α = c * Complex.holomorphicTaylorCoeff f 0 α := by
  have hf := PolydiscHardy.taylorCoeffCLM_apply 2 n α f.toPolydisc
  have hcf := PolydiscHardy.taylorCoeffCLM_apply 2 n α (c • f).toPolydisc
  have hmap := map_smul (PolydiscHardy.taylorCoeffCLM 2 n α) c f.toPolydisc
  rw [hf, smul_eq_mul] at hmap
  exact hcf.symm.trans hmap

private lemma injective_toLp_taylorCoeff {n : ℕ} :
    Function.Injective (fun f : PolydiscHardySpace n ↦
      (⟨fun α ↦ Complex.holomorphicTaylorCoeff f 0 α, memℓp_taylorCoeff f⟩ :
        ℓ²(Fin n → ℕ, ℂ))) := by
  intro f g h
  refine toPolydisc_injective (PolydiscHardy.ext_of_taylorCoeffCLM_eq fun α ↦ ?_)
  have hα := congr_arg (fun x : ℓ²(Fin n → ℕ, ℂ) ↦ x α) h
  rw [PolydiscHardy.taylorCoeffCLM_apply, PolydiscHardy.taylorCoeffCLM_apply]
  exact hα

/-- Normed additive group structure on `PolydiscHardySpace n` induced via its Taylor embedding
into `ℓ²(Fin n → ℕ, ℂ)`. -/
noncomputable instance instNormedAddCommGroup {n : ℕ} :
    NormedAddCommGroup (PolydiscHardySpace n) :=
  NormedAddCommGroup.induced (PolydiscHardySpace n) (ℓ²(Fin n → ℕ, ℂ))
    ({ toFun := fun f ↦ ⟨fun α ↦ Complex.holomorphicTaylorCoeff f 0 α, memℓp_taylorCoeff f⟩
       map_zero' := by
         ext α
         change Complex.holomorphicTaylorCoeff (0 : PolydiscHardy 2 n) 0 α = 0
         rw [← PolydiscHardy.taylorCoeffCLM_apply 2 n α (0 : PolydiscHardy 2 n), map_zero]
       map_add' := fun f g ↦ by ext α; exact holomorphicTaylorCoeff_add_zero f g α } :
      PolydiscHardySpace n →+ ℓ²(Fin n → ℕ, ℂ))
    (by exact injective_toLp_taylorCoeff)

/-- Complex inner product structure on `PolydiscHardySpace n`. -/
noncomputable instance instInnerProductSpace {n : ℕ} :
    InnerProductSpace ℂ (PolydiscHardySpace n) where
  norm_smul_le c f := by
    have hsmul : (⟨fun α ↦ Complex.holomorphicTaylorCoeff (c • f) 0 α,
        memℓp_taylorCoeff (c • f)⟩ : ℓ²(Fin n → ℕ, ℂ)) =
        c • (⟨fun α ↦ Complex.holomorphicTaylorCoeff f 0 α, memℓp_taylorCoeff f⟩ :
          ℓ²(Fin n → ℕ, ℂ)) := by ext α; exact holomorphicTaylorCoeff_smul_zero c f α
    change ‖(⟨fun α ↦ Complex.holomorphicTaylorCoeff (c • f) 0 α,
      memℓp_taylorCoeff (c • f)⟩ : ℓ²(Fin n → ℕ, ℂ))‖ ≤
      ‖c‖ * ‖(⟨fun α ↦ Complex.holomorphicTaylorCoeff f 0 α,
        memℓp_taylorCoeff f⟩ : ℓ²(Fin n → ℕ, ℂ))‖
    rw [hsmul, norm_smul]
  inner f g :=
    ⟪(⟨fun α ↦ Complex.holomorphicTaylorCoeff f 0 α, memℓp_taylorCoeff f⟩ : ℓ²(Fin n → ℕ, ℂ)),
     (⟨fun α ↦ Complex.holomorphicTaylorCoeff g 0 α, memℓp_taylorCoeff g⟩ : ℓ²(Fin n → ℕ, ℂ))⟫_ℂ
  norm_sq_eq_re_inner f :=
    norm_sq_eq_re_inner (𝕜 := ℂ)
      (⟨fun α ↦ Complex.holomorphicTaylorCoeff f 0 α, memℓp_taylorCoeff f⟩ : ℓ²(Fin n → ℕ, ℂ))
  conj_inner_symm f g :=
    inner_conj_symm
      (⟨fun α ↦ Complex.holomorphicTaylorCoeff f 0 α, memℓp_taylorCoeff f⟩ : ℓ²(Fin n → ℕ, ℂ))
      (⟨fun α ↦ Complex.holomorphicTaylorCoeff g 0 α, memℓp_taylorCoeff g⟩ : ℓ²(Fin n → ℕ, ℂ))
  add_left f g h := by
    have hadd : (⟨fun α ↦ Complex.holomorphicTaylorCoeff (f + g) 0 α,
        memℓp_taylorCoeff (f + g)⟩ : ℓ²(Fin n → ℕ, ℂ)) =
        (⟨fun α ↦ Complex.holomorphicTaylorCoeff f 0 α, memℓp_taylorCoeff f⟩ : ℓ²(Fin n → ℕ, ℂ)) +
          (⟨fun α ↦ Complex.holomorphicTaylorCoeff g 0 α, memℓp_taylorCoeff g⟩ :
            ℓ²(Fin n → ℕ, ℂ)) := by ext α; exact holomorphicTaylorCoeff_add_zero f g α
    change ⟪(⟨fun α ↦ Complex.holomorphicTaylorCoeff (f + g) 0 α,
        memℓp_taylorCoeff (f + g)⟩ : ℓ²(Fin n → ℕ, ℂ)), _⟫_ℂ = _
    rw [hadd, inner_add_left]
  smul_left f g c := by
    have hsmul : (⟨fun α ↦ Complex.holomorphicTaylorCoeff (c • f) 0 α,
        memℓp_taylorCoeff (c • f)⟩ : ℓ²(Fin n → ℕ, ℂ)) =
        c • (⟨fun α ↦ Complex.holomorphicTaylorCoeff f 0 α, memℓp_taylorCoeff f⟩ :
          ℓ²(Fin n → ℕ, ℂ)) := by ext α; exact holomorphicTaylorCoeff_smul_zero c f α
    change ⟪(⟨fun α ↦ Complex.holomorphicTaylorCoeff (c • f) 0 α,
        memℓp_taylorCoeff (c • f)⟩ : ℓ²(Fin n → ℕ, ℂ)), _⟫_ℂ = _
    rw [hsmul, inner_smul_left]

/-- The unitary Taylor coefficient equivalence between `PolydiscHardySpace n` and
`ℓ²(Fin n → ℕ, ℂ)`. -/
noncomputable def taylorEquiv (n : ℕ) : PolydiscHardySpace n ≃ₗᵢ[ℂ] ℓ²(Fin n → ℕ, ℂ) :=
  { LinearEquiv.ofBijective
      { toFun := fun f ↦ ⟨fun α ↦ Complex.holomorphicTaylorCoeff f 0 α, memℓp_taylorCoeff f⟩
        map_add' := fun f g ↦ by ext α; exact holomorphicTaylorCoeff_add_zero f g α
        map_smul' := fun c f ↦ by ext α; exact holomorphicTaylorCoeff_smul_zero c f α }
      ⟨by exact injective_toLp_taylorCoeff,
       fun c ↦ by
        obtain ⟨f, hf⟩ := exists_polydiscHardy_of_lp c
        refine ⟨⟨f⟩, ?_⟩
        ext α
        exact (PolydiscHardy.taylorCoeffCLM_apply 2 n α f).symm.trans (hf α)⟩
    with norm_map' := fun _ ↦ by rfl }

/-- Completeness of `PolydiscHardySpace n` as a complex Hilbert space. -/
noncomputable instance instCompleteSpace {n : ℕ} : CompleteSpace (PolydiscHardySpace n) :=
  (taylorEquiv n).toIsometryEquiv.completeSpace

@[simp, grind =]
theorem taylorEquiv_apply {n : ℕ} (f : PolydiscHardySpace n) (α : Fin n → ℕ) :
    taylorEquiv n f α = Complex.holomorphicTaylorCoeff f 0 α := by rfl

/-- The Hilbert norm on `PolydiscHardySpace n` agrees with the Hardy norm on
`PolydiscHardy 2 n`. -/
theorem norm_eq_toPolydisc {n : ℕ} (f : PolydiscHardySpace n) : ‖f‖ = ‖f.toPolydisc‖ := by
  refine (sq_eq_sq₀ (norm_nonneg f) (PolydiscHardy.norm_nonneg f.toPolydisc)).mp ?_
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hlp : ‖taylorEquiv n f‖ ^ 2 = ∑' α : Fin n → ℕ, ‖taylorEquiv n f α‖ ^ 2 := by
    simpa [Real.rpow_ofNat] using lp.norm_rpow_eq_tsum hp (taylorEquiv n f)
  rw [← (taylorEquiv n).norm_map f, hlp, (memℓp_and_parseval_polydiscHardy f.toPolydisc).2]
  exact tsum_congr fun α ↦ by rw [taylorEquiv_apply, PolydiscHardy.taylorCoeffCLM_apply]; rfl

/-- The squared norm on `PolydiscHardySpace n` equals the supremum of diagonal radial $L^2$ torus
means over $r \in (0, 1)$. -/
theorem norm_sq_eq_sSup_diag {n : ℕ} (f : PolydiscHardySpace n) :
    ‖f‖ ^ 2 =
      sSup ((fun r : ℝ ↦
        ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ 2 ∂(polydiscTorusMeasure n)) ''
          Set.Ioo (0 : ℝ) 1) := by
  rw [norm_eq_toPolydisc]
  set S : Set ℝ := (fun r : ℝ ↦
    ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ 2 ∂(polydiscTorusMeasure n)) ''
      Set.Ioo (0 : ℝ) 1
  have hmean_eq : ∀ r : ℝ,
      (∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ 2 ∂(polydiscTorusMeasure n)) =
        polydiscRadialMean 2 f.toPolydisc (fun _ ↦ r) := fun r ↦ by
    rw [polydiscRadialMean_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    simp [Real.rpow_ofNat, apply_eq_toPolydisc]
  have hne : S.Nonempty := ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hupper : ∀ y ∈ S, y ≤ ‖f.toPolydisc‖ ^ 2 := by
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    rw [hmean_eq r]
    simpa [Real.rpow_ofNat] using
      PolydiscHardy.polydiscRadialMean_le_norm_rpow f.toPolydisc
        (r := fun _ ↦ r) (fun _ ↦ ⟨hr.1.le, hr.2⟩)
  have hbdd : BddAbove S := ⟨‖f.toPolydisc‖ ^ 2, hupper⟩
  refine le_antisymm ?_ (csSup_le hne hupper)
  have htend := PolydiscHardy.tendsto_polydiscRadialMean_diag f.toPolydisc
  rw [Real.rpow_ofNat] at htend
  refine le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ?_)
  change polydiscRadialMean 2 f.toPolydisc (fun _ ↦ r) ≤ sSup S
  rw [← hmean_eq r]
  exact le_csSup hbdd ⟨r, hr, rfl⟩

/-- Bound on `‖f‖` from a uniform upper bound `C ^ 2` on the diagonal radial $L^2$ torus means. -/
theorem norm_le_of_forall_diag_le {n : ℕ} (f : PolydiscHardySpace n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ 2 ∂(polydiscTorusMeasure n) ≤ C ^ 2) :
    ‖f‖ ≤ C := by
  refine (sq_le_sq₀ (norm_nonneg f) hC).mp ?_
  rw [norm_sq_eq_sSup_diag]
  refine csSup_le ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

/-- Bound on `‖f‖` from a uniform pointwise upper bound `C` on `unitPolydisc n`. -/
theorem norm_le_of_forall_mem_le {n : ℕ} (f : PolydiscHardySpace n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ unitPolydisc n, ‖f z‖ ≤ C) : ‖f‖ ≤ C := by
  refine norm_le_of_forall_diag_le f hC fun r hr ↦ ?_
  have hcont : Continuous fun θ : Fin n → AddCircle (1 : ℝ) ↦
      ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ 2 :=
    (f.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
      (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hr.1.le, hr.2⟩)).norm.pow 2
  calc ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ 2 ∂(polydiscTorusMeasure n)
      ≤ ∫ _θ, C ^ 2 ∂(polydiscTorusMeasure n) :=
        MeasureTheory.integral_mono (PolydiscHardy.integrable_of_continuous_polydiscTorus hcont)
          (integrable_const _) fun θ ↦ pow_le_pow_left₀ (norm_nonneg _)
            (h _ (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨hr.1.le, hr.2⟩) θ)) 2
    _ = C ^ 2 := by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Parseval inner product expansion of `⟪f, g⟫_ℂ` in terms of Taylor coefficients at `0`. -/
theorem inner_eq_tsum {n : ℕ} (f g : PolydiscHardySpace n) :
    ⟪f, g⟫_ℂ = ∑' α : Fin n → ℕ,
      star (Complex.holomorphicTaylorCoeff f 0 α) * Complex.holomorphicTaylorCoeff g 0 α := by
  rw [← (taylorEquiv n).inner_map_map f g, lp.inner_eq_tsum]
  exact tsum_congr fun α ↦ by simp [RCLike.inner_apply, mul_comm]

/-- Unconditional convergence of the Taylor series of `f : PolydiscHardySpace n` at every point of
`unitPolydisc n`. -/
theorem hasSum_taylorCoeff_mul_monomial {n : ℕ} (f : PolydiscHardySpace n) {z : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) :
    HasSum (fun α : Fin n → ℕ ↦ Complex.holomorphicTaylorCoeff f 0 α * ∏ i, z i ^ α i) (f z) := by
  have hzi : ∀ i : Fin n, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
  have hR_ex : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ i : Fin n, ‖z i‖ < R := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1 / 2, by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let t₀ : ℝ := Finset.univ.sup' hne (fun i ↦ ‖z i‖)
      have ht₀0 : 0 ≤ t₀ := (norm_nonneg (z ⟨0, hn⟩)).trans
        (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ ⟨0, hn⟩))
      have ht₀1 : t₀ < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hzi i
      refine ⟨(t₀ + 1) / 2, by linarith, by linarith, fun i ↦ ?_⟩
      exact lt_of_le_of_lt (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ i))
        (by linarith)
  obtain ⟨R, hR0, hR1, hzR⟩ := hR_ex
  have hsub : (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) R) ⊆ unitPolydisc n :=
    fun w hw ↦ mem_unitPolydisc_iff.mpr fun i ↦
      (by simpa [Metric.mem_closedBall] using hw i trivial : ‖w i‖ ≤ R).trans_lt hR1
  have hz_ball : z ∈ Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) R := fun i _ ↦ by
    simpa [Metric.mem_ball] using hzR i
  have hsum := Complex.hasSum_holomorphicTaylorCoeff (isOpen_unitPolydisc n) f.differentiableOn
    (c := (0 : Fin n → ℂ)) (fun _ ↦ hR0) hsub hz_ball
  exact hsum.congr_fun fun α ↦ by simp [smul_eq_mul, mul_comm]

/-! ### Orthonormal monomial basis and `HardyMultidisk.HardySpace` equivalence -/

/-- The canonical orthonormal Hilbert basis of coordinate monomials $z^\alpha$ in
`PolydiscHardySpace n`. -/
noncomputable def monomialBasis (n : ℕ) : HilbertBasis (Fin n → ℕ) ℂ (PolydiscHardySpace n) :=
  HilbertBasis.ofRepr (taylorEquiv n)

/-- Definitional expansion of `PolydiscHardySpace.monomialBasis`. -/
theorem monomialBasis_def (n : ℕ) : monomialBasis n = HilbertBasis.ofRepr (taylorEquiv n) := by
  rfl

private lemma monomialBasis_eq_mk_monomial (n : ℕ) (α : Fin n → ℕ) :
    monomialBasis n α =
      ({ toPolydisc := PolydiscHardy.monomial 2 n α } : PolydiscHardySpace n) := by
  classical
  apply (taylorEquiv n).injective
  have hrepr : taylorEquiv n (monomialBasis n α) = lp.single 2 α (1 : ℂ) := by
    simpa [monomialBasis_def] using (monomialBasis n).repr_self α
  rw [hrepr]
  ext β
  rw [lp.single_apply, Pi.single_apply, taylorEquiv_apply, coe_mk,
    ← PolydiscHardy.taylorCoeffCLM_apply 2 n β (PolydiscHardy.monomial 2 n α),
    PolydiscHardy.taylorCoeffCLM_monomial]

@[simp, grind =]
theorem monomialBasis_apply_of_mem (n : ℕ) (α : Fin n → ℕ) {z : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) :
    monomialBasis n α z = ∏ i, z i ^ α i := by
  rw [monomialBasis_eq_mk_monomial, apply_eq_toPolydisc,
    PolydiscHardy.monomial_apply_of_mem α hz]

@[simp, grind =]
theorem repr_monomialBasis (n : ℕ) (f : PolydiscHardySpace n) (α : Fin n → ℕ) :
    (monomialBasis n).repr f α = Complex.holomorphicTaylorCoeff f 0 α := by
  rw [monomialBasis_def]
  exact taylorEquiv_apply f α

@[simp, grind =]
theorem inner_monomialBasis_left (n : ℕ) (α : Fin n → ℕ) (f : PolydiscHardySpace n) :
    ⟪monomialBasis n α, f⟫_ℂ = Complex.holomorphicTaylorCoeff f 0 α := by
  rw [← (monomialBasis n).repr_apply_apply f α, repr_monomialBasis]

private noncomputable def l2FinsuppEquiv (n : ℕ) :
    ℓ²(Fin n → ℕ, ℂ) ≃ₗᵢ[ℂ] HardyMultidisk.HardySpace (Fin n) ℂ where
  toFun c :=
    ⟨fun α₀ : Fin n →₀ ℕ ↦ c α₀, by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
      change Memℓp (fun α₀ : Fin n →₀ ℕ ↦ c α₀) 2
      rw [memℓp_gen_iff hp]
      exact Finsupp.equivFunOnFinite.summable_iff.mpr ((lp.memℓp c).summable hp)⟩
  invFun g :=
    ⟨fun α : Fin n → ℕ ↦ g (Finsupp.equivFunOnFinite.symm α), by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
      change Memℓp (fun α : Fin n → ℕ ↦ g (Finsupp.equivFunOnFinite.symm α)) 2
      rw [memℓp_gen_iff hp]
      exact Finsupp.equivFunOnFinite.symm.summable_iff.mpr ((lp.memℓp g).summable hp)⟩
  map_add' _ _ := by ext α₀; rfl
  map_smul' _ _ := by ext α₀; rfl
  left_inv x := by
    ext α
    change x (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm α)) = x α
    rw [Equiv.apply_symm_apply]
  right_inv y := by
    ext α₀
    change y (Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite α₀)) = y α₀
    rw [Equiv.symm_apply_apply]
  norm_map' x := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    exact Finsupp.equivFunOnFinite.tsum_eq fun α ↦ ‖x α‖ ^ (2 : ℝ≥0∞).toReal

/-- Unitary identification of `PolydiscHardySpace n` with `HardyMultidisk.HardySpace (Fin n) ℂ`
via multi-index Taylor coefficients. -/
noncomputable def toHardyMultidiskEquiv (n : ℕ) :
    PolydiscHardySpace n ≃ₗᵢ[ℂ] HardyMultidisk.HardySpace (Fin n) ℂ :=
  (taylorEquiv n).trans (l2FinsuppEquiv n)

@[simp, grind =]
theorem toHardyMultidiskEquiv_apply {n : ℕ} (f : PolydiscHardySpace n) (α₀ : Fin n →₀ ℕ) :
    toHardyMultidiskEquiv n f α₀ = Complex.holomorphicTaylorCoeff f 0 α₀ := by
  dsimp [toHardyMultidiskEquiv, l2FinsuppEquiv]
  exact taylorEquiv_apply f α₀

/-! ### Szegő reproducing kernel and normalized reproducing kernel -/

private lemma hasSum_prod_pow_complex {n : ℕ} {u : Fin n → ℂ} (hu : ∀ i, ‖u i‖ < 1) :
    HasSum (fun α : Fin n → ℕ ↦ ∏ i : Fin n, u i ^ α i) (∏ i : Fin n, (1 - u i)⁻¹) := by
  let box : ℕ → Finset (Fin n → ℕ) := fun N ↦ Fintype.piFinset fun _ : Fin n ↦ Finset.range N
  have hnorm_sum : Summable (fun α : Fin n → ℕ ↦ ‖∏ i : Fin n, u i ^ α i‖) := by
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
      (c := ∏ i : Fin n, (1 - ‖u i‖)⁻¹) fun F ↦ ?_
    let N : ℕ := F.sup (fun α ↦ Finset.univ.sup α) + 1
    have hF_sub : F ⊆ box N := fun α hα ↦ by
      simp only [box, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i ↦ Nat.lt_succ_of_le
        ((Finset.le_sup (Finset.mem_univ i)).trans (Finset.le_sup hα))
    calc ∑ α ∈ F, ‖∏ i : Fin n, u i ^ α i‖
        ≤ ∑ α ∈ box N, ‖∏ i : Fin n, u i ^ α i‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ norm_nonneg _
      _ = ∑ α ∈ box N, ∏ i : Fin n, ‖u i‖ ^ α i := Finset.sum_congr rfl fun α _ ↦ by
          rw [norm_prod]; exact Finset.prod_congr rfl fun i _ ↦ norm_pow _ _
      _ = ∏ i : Fin n, ∑ k ∈ Finset.range N, ‖u i‖ ^ k :=
          Finset.sum_prod_piFinset (Finset.range N) fun i k ↦ ‖u i‖ ^ k
      _ ≤ ∏ i : Fin n, (1 - ‖u i‖)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun k _ ↦
            pow_nonneg (norm_nonneg _) k) fun i _ ↦ by
            rw [← tsum_geometric_of_lt_one (norm_nonneg _) (hu i)]
            exact (summable_geometric_of_lt_one (norm_nonneg _) (hu i)).sum_le_tsum _
              fun k _ ↦ pow_nonneg (norm_nonneg _) k
  have hsum : Summable (fun α : Fin n → ℕ ↦ ∏ i : Fin n, u i ^ α i) := hnorm_sum.of_norm
  have hbox_atTop : Tendsto box atTop atTop := by
    rw [tendsto_atTop_atTop]
    refine fun F ↦ ⟨F.sup (fun α ↦ Finset.univ.sup α) + 1, fun N hN α hα ↦ ?_⟩
    simp only [box, Fintype.mem_piFinset, Finset.mem_range]
    exact fun i ↦ lt_of_lt_of_le
      (Nat.lt_succ_of_le ((Finset.le_sup (Finset.mem_univ i)).trans (Finset.le_sup hα))) hN
  have hhas := hsum.hasSum
  have htend1 : Tendsto (fun N : ℕ ↦ ∑ α ∈ box N, ∏ i : Fin n, u i ^ α i)
      atTop (𝓝 (∑' α : Fin n → ℕ, ∏ i : Fin n, u i ^ α i)) := by
    have hhas' := hhas
    rw [HasSum, SummationFilter.unconditional_filter] at hhas'
    exact hhas'.comp hbox_atTop
  have htend_prod : ∀ s : Finset (Fin n),
      Tendsto (fun N : ℕ ↦ ∏ i ∈ s, ∑ k ∈ Finset.range N, u i ^ k)
        atTop (𝓝 (∏ i ∈ s, (1 - u i)⁻¹)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact ((hasSum_geometric_of_norm_lt_one (hu i)).tendsto_sum_nat).mul ih
  have htend2 : Tendsto (fun N : ℕ ↦ ∑ α ∈ box N, ∏ i : Fin n, u i ^ α i)
      atTop (𝓝 (∏ i : Fin n, (1 - u i)⁻¹)) := by
    have heq : (fun N : ℕ ↦ ∑ α ∈ box N, ∏ i : Fin n, u i ^ α i) =
        fun N : ℕ ↦ ∏ i : Fin n, ∑ k ∈ Finset.range N, u i ^ k :=
      funext fun N ↦ Finset.sum_prod_piFinset (Finset.range N) fun i k ↦ u i ^ k
    rw [heq]
    exact htend_prod Finset.univ
  rwa [tendsto_nhds_unique htend1 htend2] at hhas

private lemma hasSum_prod_norm_sq_pow {n : ℕ} {w : Fin n → ℂ} (hw : w ∈ unitPolydisc n) :
    HasSum (fun α : Fin n → ℕ ↦ ‖∏ i : Fin n, star (w i) ^ α i‖ ^ 2)
      (∏ i : Fin n, (1 - ‖w i‖ ^ 2)⁻¹) := by
  have hw_lt : ∀ i : Fin n, ‖((‖w i‖ ^ 2 : ℝ) : ℂ)‖ < 1 := fun i ↦ by
    have hi : ‖w i‖ < 1 := mem_unitPolydisc_iff.mp hw i
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (w i)]
  have hre := Complex.hasSum_re (hasSum_prod_pow_complex hw_lt)
  have hterm : ∀ α : Fin n → ℕ,
      (∏ i : Fin n, ((‖w i‖ ^ 2 : ℝ) : ℂ) ^ α i).re =
        ‖∏ i : Fin n, star (w i) ^ α i‖ ^ 2 := fun α ↦ by
    have hcast : (∏ i : Fin n, ((‖w i‖ ^ 2 : ℝ) : ℂ) ^ α i) =
        ((∏ i : Fin n, (‖w i‖ ^ 2) ^ α i : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re, norm_prod,
      ← Finset.prod_pow Finset.univ 2 (fun i : Fin n ↦ ‖star (w i) ^ α i‖)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_pow, norm_star, ← pow_mul, ← pow_mul, mul_comm 2]
  have hrhs : (∏ i : Fin n, (1 - ((‖w i‖ ^ 2 : ℝ) : ℂ))⁻¹).re =
      ∏ i : Fin n, (1 - ‖w i‖ ^ 2)⁻¹ := by
    have hcast : (∏ i : Fin n, (1 - ((‖w i‖ ^ 2 : ℝ) : ℂ))⁻¹) =
        ((∏ i : Fin n, (1 - ‖w i‖ ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  rw [hrhs] at hre
  exact hre.congr_fun fun α ↦ (hterm α).symm

private lemma memℓp_reproducingKernelCoeff {n : ℕ} {w : Fin n → ℂ} (hw : w ∈ unitPolydisc n) :
    Memℓp (fun α : Fin n → ℕ ↦ ∏ i : Fin n, star (w i) ^ α i) 2 := by
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa [Real.rpow_ofNat] using (hasSum_prod_norm_sq_pow hw).summable

/-- The Szegő reproducing kernel $K_w(z) = \prod_{i=1}^n (1 - \overline{w_i} z_i)^{-1}$ of
`PolydiscHardySpace n` at `w ∈ unitPolydisc n`. -/
noncomputable def reproducingKernel {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n) :
    PolydiscHardySpace n :=
  (taylorEquiv n).symm
    ⟨fun α ↦ ∏ i : Fin n, star (w i) ^ α i, memℓp_reproducingKernelCoeff hw⟩

@[simp, grind =]
theorem taylorCoeff_reproducingKernel {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n)
    (α : Fin n → ℕ) :
    Complex.holomorphicTaylorCoeff (reproducingKernel w hw) 0 α = ∏ i, star (w i) ^ α i := by
  rw [← taylorEquiv_apply]
  change taylorEquiv n ((taylorEquiv n).symm
    ⟨fun β ↦ ∏ i : Fin n, star (w i) ^ β i, memℓp_reproducingKernelCoeff hw⟩) α = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

@[simp, grind =]
theorem reproducingKernel_apply_of_mem {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    reproducingKernel w hw z = ∏ i, (1 - star (w i) * z i)⁻¹ := by
  have hu : ∀ i : Fin n, ‖star (w i) * z i‖ < 1 := fun i ↦ by
    rw [norm_mul, norm_star]
    have hw_i : ‖w i‖ < 1 := mem_unitPolydisc_iff.mp hw i
    have hz_i : ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz i
    nlinarith [norm_nonneg (w i), norm_nonneg (z i)]
  refine (hasSum_taylorCoeff_mul_monomial (reproducingKernel w hw) hz).unique
    ((hasSum_prod_pow_complex hu).congr_fun fun α ↦ ?_)
  rw [taylorCoeff_reproducingKernel, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (mul_pow (star (w i)) (z i) (α i)).symm

/-- Reproducing property $\langle K_w, f \rangle = f(w)$ on `PolydiscHardySpace n`. -/
@[simp, grind =]
theorem inner_reproducingKernel {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n)
    (f : PolydiscHardySpace n) :
    ⟪reproducingKernel w hw, f⟫_ℂ = f w := by
  rw [inner_eq_tsum]
  have hcongr : (fun α : Fin n → ℕ ↦
      star (Complex.holomorphicTaylorCoeff (reproducingKernel w hw) 0 α) *
        Complex.holomorphicTaylorCoeff f 0 α) =
      fun α : Fin n → ℕ ↦
        Complex.holomorphicTaylorCoeff f 0 α * ∏ i, w i ^ α i := funext fun α ↦ by
    rw [taylorCoeff_reproducingKernel, star_prod, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [star_pow, star_star]
  rw [hcongr]
  exact (hasSum_taylorCoeff_mul_monomial f hw).tsum_eq

/-- Closed-form squared norm $\|K_w\|^2 = \prod_{i=1}^n (1 - |w_i|^2)^{-1}$ of the Szegő
kernel. -/
theorem norm_reproducingKernel_sq {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n) :
    ‖reproducingKernel w hw‖ ^ 2 = ∏ i, (1 - ‖w i‖ ^ 2)⁻¹ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  change ‖(taylorEquiv n).symm
    (⟨fun α ↦ ∏ i : Fin n, star (w i) ^ α i, memℓp_reproducingKernelCoeff hw⟩ :
      ℓ²(Fin n → ℕ, ℂ))‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]
  have hlp := lp.norm_rpow_eq_tsum hp
    (⟨fun α ↦ ∏ i : Fin n, star (w i) ^ α i, memℓp_reproducingKernelCoeff hw⟩ :
      ℓ²(Fin n → ℕ, ℂ))
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at hlp
  rw [hlp]
  exact (hasSum_prod_norm_sq_pow hw).tsum_eq

/-- Closed-form norm $\|K_w\| = \prod_{i=1}^n (\sqrt{1 - |w_i|^2})^{-1}$ of the Szegő kernel. -/
theorem norm_reproducingKernel {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n) :
    ‖reproducingKernel w hw‖ = (∏ i, Real.sqrt (1 - ‖w i‖ ^ 2))⁻¹ := by
  have hpos : ∀ i : Fin n, 0 < 1 - ‖w i‖ ^ 2 := fun i ↦ by
    have hi : ‖w i‖ < 1 := mem_unitPolydisc_iff.mp hw i
    nlinarith [norm_nonneg (w i)]
  have hrhs_nn : 0 ≤ (∏ i, Real.sqrt (1 - ‖w i‖ ^ 2))⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  refine (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp ?_
  rw [norm_reproducingKernel_sq, inv_pow]
  have hprod_sq : (∏ i : Fin n, Real.sqrt (1 - ‖w i‖ ^ 2)) ^ 2 =
      ∏ i : Fin n, (1 - ‖w i‖ ^ 2) := by
    rw [sq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (hpos i).le
  rw [hprod_sq, Finset.prod_inv_distrib]

/-- Every Szegő reproducing kernel `reproducingKernel w hw` is nonzero. -/
theorem reproducingKernel_ne_zero {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n) :
    reproducingKernel w hw ≠ 0 := by
  intro h0
  have hcoeff := taylorCoeff_reproducingKernel w hw 0
  rw [h0] at hcoeff
  have hzero : Complex.holomorphicTaylorCoeff (0 : PolydiscHardySpace n) 0 0 = 0 := by
    rw [← taylorEquiv_apply, map_zero (taylorEquiv n)]; rfl
  rw [hzero] at hcoeff
  simp at hcoeff

/-- The unit-norm normalized Szegő reproducing kernel $k_w = K_w / \|K_w\|$ at
`w ∈ unitPolydisc n`. -/
noncomputable def normalizedReproducingKernel {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n) :
    PolydiscHardySpace n :=
  NormedSpace.normalize (reproducingKernel w hw)

/-- Definitional expansion of `PolydiscHardySpace.normalizedReproducingKernel`. -/
theorem normalizedReproducingKernel_def {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n) :
    normalizedReproducingKernel w hw = NormedSpace.normalize (reproducingKernel w hw) := by
  rfl

/-- Every normalized Szegő kernel has unit norm. -/
@[simp]
theorem norm_normalizedReproducingKernel {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n) :
    ‖normalizedReproducingKernel w hw‖ = 1 := by
  rw [normalizedReproducingKernel_def]
  exact NormedSpace.norm_normalize (reproducingKernel_ne_zero w hw)

@[simp, grind =]
theorem normalizedReproducingKernel_apply_of_mem {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    normalizedReproducingKernel w hw z =
      ∏ i, ((Real.sqrt (1 - ‖w i‖ ^ 2) : ℂ) * (1 - star (w i) * z i)⁻¹) := by
  have hnorm_def : NormedSpace.normalize (reproducingKernel w hw) =
      ‖reproducingKernel w hw‖⁻¹ • reproducingKernel w hw := rfl
  rw [normalizedReproducingKernel_def, hnorm_def, norm_reproducingKernel, inv_inv]
  change (((∏ i, Real.sqrt (1 - ‖w i‖ ^ 2) : ℝ) : ℂ) • reproducingKernel w hw) z = _
  rw [smul_apply, reproducingKernel_apply_of_mem w hw hz, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]

/-- The complex linear span of the Szegő reproducing kernels $\{K_w : w \in \mathbb{D}^n\}$ is
dense in `PolydiscHardySpace n`. -/
theorem dense_span_reproducingKernel (n : ℕ) :
    Dense (Submodule.span ℂ {k : PolydiscHardySpace n |
      ∃ (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n), k = reproducingKernel w hw} :
        Set (PolydiscHardySpace n)) := by
  set K : Submodule ℂ (PolydiscHardySpace n) :=
    Submodule.span ℂ {k : PolydiscHardySpace n |
      ∃ (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n), k = reproducingKernel w hw}
  suffices htop : K.topologicalClosure = ⊤ by
    intro f
    have hf : f ∈ (K.topologicalClosure : Set (PolydiscHardySpace n)) := by rw [htop]; trivial
    rwa [Submodule.topologicalClosure_coe] at hf
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  ext w hw
  rw [zero_apply, ← inner_reproducingKernel w hw f]
  exact (Submodule.mem_orthogonal K f).mp hf (reproducingKernel w hw)
    (Submodule.subset_span ⟨w, hw, rfl⟩)

/-- Two continuous complex-linear operators out of `PolydiscHardySpace n` into a Hausdorff normed
space agreeing on all Szegő reproducing kernels are equal. -/
theorem ext_clm_of_reproducingKernel {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [T2Space E] {S T : PolydiscHardySpace n →L[ℂ] E}
    (h : ∀ (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n),
      S (reproducingKernel w hw) = T (reproducingKernel w hw)) :
    S = T := by
  ext f
  have hclosed : IsClosed {g : PolydiscHardySpace n | S g = T g} :=
    isClosed_eq S.continuous T.continuous
  have hspan : (Submodule.span ℂ {k : PolydiscHardySpace n |
      ∃ (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n), k = reproducingKernel w hw} :
        Set (PolydiscHardySpace n)) ⊆ {g | S g = T g} := by
    intro g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ (map_add S x y).trans ((congr_arg₂ (· + ·) hx hy).trans
        (map_add T x y).symm))
      (fun c x _ hx ↦ (map_smul S c x).trans ((congr_arg (c • ·) hx).trans
        (map_smul T c x).symm)) hg
    rintro _ ⟨w, hw, rfl⟩
    exact h w hw
  exact (hclosed.closure_subset_iff.mpr hspan) ((dense_span_reproducingKernel n) f)

/-! ### Standard antiunitary conjugation `standardConj` -/

/-- The standard antiunitary conjugation $(\mathcal{J}f)(z) = \overline{f(\overline{z})}$ on
`PolydiscHardySpace n`, obtained by transporting coordinatewise complex conjugation on
`ℓ²(Fin n → ℕ, ℂ)` across `taylorEquiv n`. -/
noncomputable def standardConj (n : ℕ) : PolydiscHardySpace n ≃ₗᵢ⋆[ℂ] PolydiscHardySpace n :=
  PaperLib.InnerProductSpace.conjConjugation (taylorEquiv n).symm
    (PaperLib.InnerProductSpace.l2CoordConj (Fin n → ℕ))

/-- Definitional expansion of `PolydiscHardySpace.standardConj`. -/
theorem standardConj_def (n : ℕ) :
    standardConj n = PaperLib.InnerProductSpace.conjConjugation (taylorEquiv n).symm
      (PaperLib.InnerProductSpace.l2CoordConj (Fin n → ℕ)) := by
  rfl

@[simp, grind =]
theorem taylorCoeff_standardConj {n : ℕ} (f : PolydiscHardySpace n) (α : Fin n → ℕ) :
    Complex.holomorphicTaylorCoeff (standardConj n f) 0 α =
      star (Complex.holomorphicTaylorCoeff f 0 α) := by
  rw [← taylorEquiv_apply, standardConj_def, PaperLib.InnerProductSpace.conjConjugation_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply,
    PaperLib.InnerProductSpace.l2CoordConj_apply, taylorEquiv_apply, starRingEnd_apply]

@[simp, grind =]
theorem standardConj_apply {n : ℕ} (f : PolydiscHardySpace n) (z : Fin n → ℂ) :
    standardConj n f z = star (f (star z)) := by
  by_cases hz : z ∈ unitPolydisc n
  · have hz_star : star z ∈ unitPolydisc n :=
      mem_unitPolydisc_iff.mpr fun i ↦ by simpa using mem_unitPolydisc_iff.mp hz i
    have h1 := hasSum_taylorCoeff_mul_monomial (standardConj n f) hz
    have h2 := (hasSum_taylorCoeff_mul_monomial f hz_star).star
    refine h1.unique (h2.congr_fun fun α ↦ ?_)
    rw [taylorCoeff_standardConj, star_mul, mul_comm (star (∏ i, _)), star_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [star_pow, Pi.star_apply, star_star]
  · have hz_star : star z ∉ unitPolydisc n := fun h ↦
      hz (mem_unitPolydisc_iff.mpr fun i ↦ by simpa using mem_unitPolydisc_iff.mp h i)
    rw [eq_zero_of_notMem (standardConj n f) hz, eq_zero_of_notMem f hz_star, star_zero]

/-- `standardConj n` is an involutive antiunitary conjugation on `PolydiscHardySpace n`. -/
theorem isConjugation_standardConj (n : ℕ) :
    PaperLib.InnerProductSpace.IsConjugation (standardConj n) :=
  (PaperLib.InnerProductSpace.isConjugation_l2CoordConj (Fin n → ℕ)).conjConjugation

@[simp]
theorem standardConj_standardConj {n : ℕ} (f : PolydiscHardySpace n) :
    standardConj n (standardConj n f) = f :=
  isConjugation_standardConj n f

@[simp]
theorem standardConj_monomialBasis {n : ℕ} (α : Fin n → ℕ) :
    standardConj n (monomialBasis n α) = monomialBasis n α := by
  ext z hz
  have hz_star : star z ∈ unitPolydisc n :=
    mem_unitPolydisc_iff.mpr fun i ↦ by simpa using mem_unitPolydisc_iff.mp hz i
  rw [standardConj_apply, monomialBasis_apply_of_mem n α hz_star,
    monomialBasis_apply_of_mem n α hz, star_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [star_pow, Pi.star_apply, star_star]

@[simp]
theorem standardConj_reproducingKernel {n : ℕ} (w : Fin n → ℂ) (hw : w ∈ unitPolydisc n) :
    standardConj n (reproducingKernel w hw) =
      reproducingKernel (star w) (by simpa [mem_unitPolydisc_iff] using hw) := by
  ext z hz
  have hz_star : star z ∈ unitPolydisc n :=
    mem_unitPolydisc_iff.mpr fun i ↦ by simpa using mem_unitPolydisc_iff.mp hz i
  have hw_star : star w ∈ unitPolydisc n := by simpa [mem_unitPolydisc_iff] using hw
  rw [standardConj_apply, reproducingKernel_apply_of_mem w hw hz_star,
    reproducingKernel_apply_of_mem (star w) hw_star hz, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [star_inv₀, star_sub, star_one, star_mul, mul_comm, Pi.star_apply, Pi.star_apply, star_star,
    star_star]

/-! ### Explicit bidisk non-vacuity benchmark -/

/-- Concrete bidisk ($n = 2$) benchmark: at $w = (1/2, i/3) \in \mathbb{D}^2$, the Szegő
reproducing kernel $K_w$ has norm $\sqrt{3/2}$, reproduces the polynomial $(z_0 + 2 z_1)^2$
constructed via `mkOfDiagBound`, and satisfies $\mathcal{J} K_w \ne K_w$. -/
theorem bidisk_reproducingKernel_benchmark :
    let w : Fin 2 → ℂ := ![1 / 2, Complex.I / 3]
    ∃ hw : w ∈ unitPolydisc 2,
      ‖reproducingKernel w hw‖ = Real.sqrt (3 / 2) ∧
      (∃ P : PolydiscHardySpace 2,
        (∀ z ∈ unitPolydisc 2, P z = (z 0 + 2 * z 1) ^ 2) ∧
        ⟪reproducingKernel w hw, P⟫_ℂ = -7 / 36 + (2 / 3 : ℂ) * Complex.I) ∧
      standardConj 2 (reproducingKernel w hw) ≠ reproducingKernel w hw := by
  intro w
  have hw : w ∈ unitPolydisc 2 := by
    rw [mem_unitPolydisc_iff]
    intro i
    fin_cases i <;> · simp [w]; norm_num
  refine ⟨hw, ?_, ?_, ?_⟩
  · have hsq := norm_reproducingKernel_sq w hw
    rw [Fin.prod_univ_two] at hsq
    have hw0 : ‖w 0‖ = 1 / 2 := by simp [w]
    have hw1 : ‖w 1‖ = 1 / 3 := by simp [w]
    rw [hw0, hw1] at hsq
    have hval : ‖reproducingKernel w hw‖ ^ 2 = 3 / 2 := by linarith
    rw [← Real.sqrt_sq (norm_nonneg (reproducingKernel w hw)), hval]
  · let pFun : (Fin 2 → ℂ) → ℂ := fun z ↦ (z 0 + 2 * z 1) ^ 2
    have hpDiff : DifferentiableOn ℂ pFun (unitPolydisc 2) :=
      (((differentiable_apply 0).add
        ((differentiable_const (2 : ℂ)).mul (differentiable_apply 1))).pow 2).differentiableOn
    have hpDiag :
        ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, polydiscRadialMean 2 pFun (fun _ ↦ r) ≤ M := by
      refine ⟨81, fun r hr ↦ ?_⟩
      rw [polydiscRadialMean_def]
      have hcont : Continuous fun θ : Fin 2 → AddCircle (1 : ℝ) ↦
          ‖pFun (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ (2 : ℝ) :=
        ((hpDiff.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
          (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hr.1.le, hr.2⟩)).norm.rpow_const
          fun _ ↦ Or.inr (by norm_num))
      calc ∫ θ, ‖pFun (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ (2 : ℝ) ∂(polydiscTorusMeasure 2)
          ≤ ∫ _θ, (81 : ℝ) ∂(polydiscTorusMeasure 2) := by
            refine MeasureTheory.integral_mono
              (PolydiscHardy.integrable_of_continuous_polydiscTorus hcont) (integrable_const _)
              fun θ ↦ ?_
            rw [Real.rpow_ofNat]
            have h0 : ‖polydiscRadialPoint (fun _ ↦ r) θ 0‖ ≤ 1 := by
              rw [norm_polydiscRadialPoint_apply, abs_of_nonneg hr.1.le]; exact hr.2.le
            have h1 : ‖polydiscRadialPoint (fun _ ↦ r) θ 1‖ ≤ 1 := by
              rw [norm_polydiscRadialPoint_apply, abs_of_nonneg hr.1.le]; exact hr.2.le
            have hlin : ‖polydiscRadialPoint (fun _ ↦ r) θ 0 +
                2 * polydiscRadialPoint (fun _ ↦ r) θ 1‖ ≤ 3 := by
              calc ‖polydiscRadialPoint (fun _ ↦ r) θ 0 +
                      2 * polydiscRadialPoint (fun _ ↦ r) θ 1‖
                  ≤ ‖polydiscRadialPoint (fun _ ↦ r) θ 0‖ +
                      ‖(2 : ℂ) * polydiscRadialPoint (fun _ ↦ r) θ 1‖ := norm_add_le _ _
                _ = ‖polydiscRadialPoint (fun _ ↦ r) θ 0‖ +
                      2 * ‖polydiscRadialPoint (fun _ ↦ r) θ 1‖ := by simp
                _ ≤ 1 + 2 * 1 := by linarith
                _ = 3 := by norm_num
            have hp_le : ‖pFun (polydiscRadialPoint (fun _ ↦ r) θ)‖ ≤ 9 := by
              dsimp [pFun]; rw [norm_pow]
              exact (pow_le_pow_left₀ (norm_nonneg _) hlin 2).trans_eq (by norm_num)
            exact (pow_le_pow_left₀ (norm_nonneg _) hp_le 2).trans_eq (by norm_num)
        _ = 81 := by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    let P : PolydiscHardySpace 2 := mkOfDiagBound pFun hpDiff hpDiag
    refine ⟨P, fun z hz ↦ mkOfDiagBound_apply_of_mem hpDiff hpDiag hz, ?_⟩
    rw [inner_reproducingKernel w hw P, mkOfDiagBound_apply_of_mem hpDiff hpDiag hw]
    dsimp [pFun, w]
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro heq
    have hcoeff := congr_arg (fun f : PolydiscHardySpace 2 ↦
      Complex.holomorphicTaylorCoeff f 0 ![0, 1]) heq
    rw [taylorCoeff_standardConj, taylorCoeff_reproducingKernel] at hcoeff
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, pow_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pow_one, one_mul, star_star] at hcoeff
    have hw1 : w 1 = Complex.I / 3 := rfl
    rw [hw1] at hcoeff
    have him := congr_arg Complex.im hcoeff
    simp at him
    linarith

end PolydiscHardySpace

end Complex
