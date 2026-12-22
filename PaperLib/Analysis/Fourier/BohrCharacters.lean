module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Finiteness
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Bohr Characters and the Bohr Compactification of the Real Line

Characters, Haar probability measure, and Stone–Weierstrass density on the Bohr compactification
`BohrReal` of the topological additive group $\mathbb{R}$, realized directly as the closed
subgroup `bohrRealSubgroup` of all (not necessarily continuous) homomorphisms
$(\mathbb{R}, +) \to \mathbb{T}$ inside $\mathbb{T}^{\mathbb{R}}$. This self-contained construction
proves density of `realToBohr` via Kronecker's theorem (Harald Bohr's trigonometric polynomial
proof) and surjectivity of `bohrChar` directly from Stone–Weierstrass density and Haar
orthogonality. All proofs use only the standard Lean axioms.

## Main declarations

- `Fourier.bohrRealSubgroup`, `Fourier.BohrReal`, `Fourier.bohrMeasure`, `Fourier.realToBohr`:
  closed homomorphism subgroup, Bohr compactification of $\mathbb{R}$, normalized Haar probability
  measure, and dense canonical homomorphism $\mathbb{R} \to \mathbb{R}_B$.
- `Fourier.realExpChar`, `Fourier.realExpCharBCF`: real-line exponential characters
  $e_\lambda(x) = e^{i\lambda x}$.
- `Fourier.bohrChar`, `Fourier.bohrChar_injective`, `Fourier.bohrChar_surjective`,
  `Fourier.bohrChar_realToBohr`: parametrization of `PontryaginDual BohrReal` by $\mathbb{R}$.
- `Fourier.bohrCharCts`, `Fourier.bohrCharCts_sub_apply`, `Fourier.bohrCharLp`,
  `Fourier.bohrCharLinfty`: continuous and $L^p$ Bohr characters.
- `Fourier.bohrEval`, `Fourier.bohrEval_injective`, `Fourier.isInducing_bohrEval`: evaluation
  embedding `BohrReal → (ℝ → Circle)`.
- `Fourier.integral_bohrChar_eq_ite`: Haar orthogonality of Bohr characters.
- `Fourier.bohrCharStarSubalgebra`, `Fourier.bohrCharStarSubalgebra_topologicalClosure_eq_top`,
  `Fourier.mem_span_bohrCharCts_of_mem_bohrCharStarSubalgebra`,
  `Fourier.norm_eq_iSup_realToBohr`: trigonometric polynomial $*$-subalgebra density and norm
  recovery along `realToBohr`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Fourier

/-! ### 1. The Bohr compactification `BohrReal` and its Haar probability measure -/

/-- The closed subgroup of `ℝ → Circle` consisting of all (not necessarily continuous)
homomorphisms $(\mathbb{R}, +) \to \mathbb{T}$. -/
@[expose] def bohrRealSubgroup : Subgroup (ℝ → Circle) where
  carrier := {xi : ℝ → Circle | ∀ x y : ℝ, xi (x + y) = xi x * xi y}
  one_mem' x y := by simp
  mul_mem' {a b} ha hb x y := by simp [ha x y, hb x y, mul_left_comm, mul_comm]
  inv_mem' {a} ha x y := by simp [ha x y, mul_comm]

/-- Membership characterization for `bohrRealSubgroup`. -/
@[simp] theorem mem_bohrRealSubgroup_iff {xi : ℝ → Circle} :
    xi ∈ bohrRealSubgroup ↔ ∀ x y : ℝ, xi (x + y) = xi x * xi y := Iff.rfl

private theorem isClosed_bohrRealSubgroup :
    IsClosed (bohrRealSubgroup : Set (ℝ → Circle)) := by
  have heq : (bohrRealSubgroup : Set (ℝ → Circle)) =
      ⋂ p : ℝ × ℝ, {xi : ℝ → Circle | xi (p.1 + p.2) = xi p.1 * xi p.2} := by
    ext xi
    simp only [SetLike.mem_coe, mem_bohrRealSubgroup_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Prod.forall]
  rw [heq]
  exact isClosed_iInter fun p ↦
    isClosed_eq (continuous_apply (p.1 + p.2))
      ((continuous_apply p.1).mul (continuous_apply p.2))

/-- The Bohr compactification $\mathbb{R}_B$ of the topological real line, realized as the
compact Hausdorff commutative topological group `bohrRealSubgroup` equipped with its Borel
$\sigma$-algebra. -/
@[expose] def BohrReal : Type := bohrRealSubgroup

/-- Commutative group structure on `BohrReal`. -/
instance instCommGroupBohrReal : CommGroup BohrReal :=
  inferInstanceAs (CommGroup bohrRealSubgroup)

/-- Inhabited instance on `BohrReal`. -/
instance instInhabitedBohrReal : Inhabited BohrReal := ⟨1⟩

/-- Pointwise convergence topology on `BohrReal`. -/
instance instTopologicalSpaceBohrReal : TopologicalSpace BohrReal :=
  inferInstanceAs (TopologicalSpace bohrRealSubgroup)

/-- Topological group structure on `BohrReal`. -/
instance instIsTopologicalGroupBohrReal : IsTopologicalGroup BohrReal :=
  inferInstanceAs (IsTopologicalGroup bohrRealSubgroup)

/-- Hausdorff separation on `BohrReal`. -/
instance instT2SpaceBohrReal : T2Space BohrReal :=
  inferInstanceAs (T2Space bohrRealSubgroup)

/-- Compactness of `BohrReal` as a closed subset of `ℝ → Circle`. -/
instance instCompactSpaceBohrReal : CompactSpace BohrReal :=
  isCompact_iff_compactSpace.mp isClosed_bohrRealSubgroup.isCompact

/-- Borel measurable space on `BohrReal`. -/
instance instMeasurableSpaceBohrReal : MeasurableSpace BohrReal := borel BohrReal

/-- `BohrReal` is a Borel space. -/
instance instBorelSpaceBohrReal : BorelSpace BohrReal := ⟨rfl⟩

/-- Function-like coercion viewing each element of `BohrReal` as a map `ℝ → Circle`. -/
instance instFunLikeBohrReal : FunLike BohrReal ℝ Circle where
  coe xi := Subtype.val (show bohrRealSubgroup from xi)
  coe_injective _ _ h := Subtype.ext h

/-- Construct an element of `BohrReal` from a homomorphism `(ℝ, +) → Circle`. -/
@[expose] def BohrReal.mk (f : ℝ → Circle) (hf : ∀ x y : ℝ, f (x + y) = f x * f y) : BohrReal :=
  (⟨f, hf⟩ : bohrRealSubgroup)

/-- Pointwise evaluation of `BohrReal.mk`. -/
@[simp] theorem BohrReal.mk_apply (f : ℝ → Circle)
    (hf : ∀ x y : ℝ, f (x + y) = f x * f y) (lam : ℝ) :
    BohrReal.mk f hf lam = f lam := rfl

/-- Extensionality for `BohrReal`. -/
@[ext] theorem BohrReal.ext {xi eta : BohrReal} (h : ∀ lam : ℝ, xi lam = eta lam) :
    xi = eta := DFunLike.ext xi eta h

/-- Evaluation of the identity element `1 : BohrReal`. -/
@[simp] theorem BohrReal.one_apply (lam : ℝ) : (1 : BohrReal) lam = 1 := rfl

/-- Evaluation of a product in `BohrReal`. -/
@[simp] theorem BohrReal.mul_apply (xi eta : BohrReal) (lam : ℝ) :
    (xi * eta) lam = xi lam * eta lam := rfl

/-- Evaluation of an inverse in `BohrReal`. -/
@[simp] theorem BohrReal.inv_apply (xi : BohrReal) (lam : ℝ) :
    xi⁻¹ lam = (xi lam)⁻¹ := rfl

/-- Homomorphism property of `xi : BohrReal` on sums. -/
theorem BohrReal.map_add (xi : BohrReal) (x y : ℝ) : xi (x + y) = xi x * xi y :=
  (xi : bohrRealSubgroup).property x y

/-- Every element of `BohrReal` maps `0` to `1`. -/
@[simp] theorem BohrReal.map_zero (xi : BohrReal) : xi 0 = 1 := by
  have h := xi.map_add 0 0
  rw [add_zero] at h
  exact mul_left_cancel (a := xi 0) (by rw [mul_one]; exact h.symm)

/-- The coercion `BohrReal → (ℝ → Circle)` is topologically inducing. -/
theorem BohrReal.isInducing_coeFun :
    IsInducing (fun xi : BohrReal ↦ (xi : ℝ → Circle)) :=
  Topology.IsInducing.subtypeVal

/-- Evaluation at a fixed frequency `lam : ℝ` is continuous on `BohrReal`. -/
@[continuity, fun_prop]
theorem BohrReal.continuous_eval (lam : ℝ) : Continuous (fun xi : BohrReal ↦ xi lam) :=
  (continuous_apply lam).comp BohrReal.isInducing_coeFun.continuous

/-- A map into `BohrReal` is continuous iff all coordinate evaluations are continuous. -/
theorem BohrReal.continuous_iff {X : Type*} [TopologicalSpace X] {f : X → BohrReal} :
    Continuous f ↔ ∀ lam : ℝ, Continuous (fun x ↦ f x lam) := by
  rw [BohrReal.isInducing_coeFun.continuous_iff, continuous_pi_iff]
  rfl

private theorem BohrReal.map_neg (xi : BohrReal) (x : ℝ) : xi (-x) = (xi x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← xi.map_add, neg_add_cancel, xi.map_zero])

private theorem BohrReal.map_nsmul (xi : BohrReal) (n : ℕ) (x : ℝ) :
    xi ((n : ℝ) * x) = (xi x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, xi.map_add, ih, pow_succ]

private theorem BohrReal.map_zsmul (xi : BohrReal) (k : ℤ) (x : ℝ) :
    xi ((k : ℝ) * x) = (xi x) ^ k := by
  cases k with
  | ofNat n => simpa using xi.map_nsmul n x
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, xi.map_neg, xi.map_nsmul, zpow_negSucc]

private theorem BohrReal.map_sum {α : Type*} (xi : BohrReal) (s : Finset α) (f : α → ℝ) :
    xi (∑ i ∈ s, f i) = ∏ i ∈ s, xi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, xi.map_add, ih]

/-- The normalized Haar probability measure $\mu$ on the Bohr compactification `BohrReal`. -/
@[expose] def bohrMeasure : Measure BohrReal := TauCeti.haarProb BohrReal

/-- Definitional unfolding of `bohrMeasure`. -/
theorem bohrMeasure_def : bohrMeasure = TauCeti.haarProb BohrReal := rfl

/-- `bohrMeasure` is a probability measure on `BohrReal`. -/
instance instIsProbabilityMeasureBohrMeasure : IsProbabilityMeasure bohrMeasure := by
  rw [bohrMeasure_def]; infer_instance

/-- `bohrMeasure` is a Haar measure on `BohrReal`. -/
instance instIsHaarMeasureBohrMeasure : Measure.IsHaarMeasure bohrMeasure := by
  rw [bohrMeasure_def]; infer_instance

/-- `bohrMeasure` is weakly regular on `BohrReal`. -/
instance instWeaklyRegularBohrMeasure : Measure.WeaklyRegular bohrMeasure := by
  have hreg : Measure.Regular bohrMeasure := by
    rw [bohrMeasure_def, TauCeti.haarProb_def]
    exact Measure.Regular.smul (ENNReal.inv_ne_top.mpr (NeZero.ne _))
  exact Measure.InnerRegularWRT.weaklyRegular_of_finite bohrMeasure
    (fun U hU r hr ↦ let ⟨K, hKU, hKc, hKr⟩ := hreg.innerRegular hU r hr
      ⟨K, hKU, hKc.isClosed, hKr⟩)

/-! ### 2. Real-line exponential characters -/

/-- The real-line character $e_\lambda(x) = e^{i\lambda x}$ for $\lambda, x \in \mathbb{R}$. -/
@[expose] def realExpChar (lam x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ))

/-- Definitional unfolding of `realExpChar`. -/
theorem realExpChar_def (lam x : ℝ) :
    realExpChar lam x = Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) := rfl

/-- The zero-frequency real-line character is constantly `1`. -/
@[simp] theorem realExpChar_zero (x : ℝ) : realExpChar 0 x = 1 := by simp [realExpChar_def]

/-- Additivity in the frequency of `realExpChar`. -/
theorem realExpChar_add (lam1 lam2 x : ℝ) :
    realExpChar (lam1 + lam2) x = realExpChar lam1 x * realExpChar lam2 x := by
  simp only [realExpChar_def, Complex.ofReal_add, ← Complex.exp_add]; congr 1; ring

/-- Negating the frequency conjugates `realExpChar`. -/
theorem realExpChar_neg (lam x : ℝ) :
    realExpChar (-lam) x = star (realExpChar lam x) := by
  simp only [realExpChar_def, Complex.ofReal_neg, RCLike.star_def, ← Complex.exp_conj]
  congr 1; simp [mul_comm, mul_left_comm]

/-- Every real-line exponential character has unit modulus. -/
theorem norm_realExpChar (lam x : ℝ) : ‖realExpChar lam x‖ = 1 := by
  rw [realExpChar_def]
  have harg : Complex.I * (lam : ℂ) * (x : ℂ) = ((lam * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Bounded continuous real-line character $e_\lambda \in (\mathbb{R} \toᵇ \mathbb{C})$. -/
@[expose] def realExpCharBCF (lam : ℝ) : ℝ →ᵇ ℂ where
  toFun := realExpChar lam
  continuous_toFun := by rw [funext (realExpChar_def lam)]; fun_prop
  map_bounded' := ⟨2, fun x y ↦ by
    calc dist (realExpChar lam x) (realExpChar lam y)
        ≤ ‖realExpChar lam x‖ + ‖realExpChar lam y‖ := dist_le_norm_add_norm _ _
      _ = 1 + 1 := by rw [norm_realExpChar, norm_realExpChar]
      _ = 2 := by norm_num⟩

/-- Pointwise evaluation of `realExpCharBCF lam`. -/
@[simp] theorem realExpCharBCF_apply (lam x : ℝ) : realExpCharBCF lam x = realExpChar lam x := rfl

private theorem realExpChar_pow (lam x : ℝ) (n : ℕ) :
    (realExpChar lam x) ^ n = realExpChar ((n : ℝ) * lam) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, realExpChar_add]

private theorem prod_realExpChar {α : Type*} (s : Finset α) (f : α → ℝ) (x : ℝ) :
    ∏ i ∈ s, realExpChar (f i) x = realExpChar (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, realExpChar_add]

private theorem coe_circle_exp_eq_realExpChar (lam x : ℝ) :
    (Circle.exp (lam * x) : ℂ) = realExpChar lam x := by
  rw [Circle.coe_exp, realExpChar_def]
  congr 1; push_cast; ring

/-! ### 3. Canonical dense homomorphism $\mathbb{R} \to \mathbb{R}_B$ and Kronecker's theorem -/

/-- Canonical continuous homomorphism `ℝ → BohrReal`. -/
@[expose] def realToBohr (x : ℝ) : BohrReal :=
  BohrReal.mk (fun lam ↦ Circle.exp (lam * x)) fun a b ↦ by rw [add_mul, Circle.exp_add]

/-- Definitional unfolding of `realToBohr`. -/
theorem realToBohr_def (x : ℝ) :
    realToBohr x =
      BohrReal.mk (fun lam ↦ Circle.exp (lam * x)) fun a b ↦ by rw [add_mul, Circle.exp_add] := rfl

/-- Pointwise evaluation of `realToBohr x` at a frequency `lam : ℝ`. -/
@[simp] theorem realToBohr_apply (x lam : ℝ) : realToBohr x lam = Circle.exp (lam * x) := rfl

/-- `realToBohr` sends `0` to `1`. -/
@[simp] theorem realToBohr_zero : realToBohr 0 = 1 := by
  ext lam; simp

/-- `realToBohr` converts addition into multiplication in `BohrReal`. -/
theorem realToBohr_add (x y : ℝ) : realToBohr (x + y) = realToBohr x * realToBohr y := by
  ext lam
  simp [mul_add, Circle.exp_add]

/-- `realToBohr` sends negation to inversion in `BohrReal`. -/
theorem realToBohr_neg (x : ℝ) : realToBohr (-x) = (realToBohr x)⁻¹ := by
  ext lam
  simp [mul_neg, Circle.exp_neg]

/-- `realToBohr` is continuous. -/
@[continuity, fun_prop]
theorem continuous_realToBohr : Continuous realToBohr :=
  BohrReal.continuous_iff.mpr fun lam ↦ by
    simp_rw [realToBohr_apply]
    exact Circle.exp.continuous.comp (continuous_const.mul continuous_id)

private theorem tendsto_realExpChar_avg (alpha : ℝ) :
    Tendsto
      (fun R : ℝ ↦ ((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R, realExpChar alpha x)
      atTop (𝓝 (by classical exact if alpha = 0 then 1 else 0)) := by
  classical
  by_cases ha : alpha = 0
  · subst ha; simp only [↓reduceIte]
    have hev : ∀ᶠ R : ℝ in atTop,
        ((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R, realExpChar 0 x = 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      simp_rw [realExpChar_zero, intervalIntegral.integral_const]
      have hRne : (2 * (R : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hR.ne')
      have hsub : (R - -R : ℝ) • (1 : ℂ) = 2 * (R : ℂ) := by
        rw [Complex.real_smul]; push_cast; ring
      rw [hsub, inv_mul_cancel₀ hRne]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · simp only [ha, ↓reduceIte]
    have hcia : Complex.I * (alpha : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ R : ℝ in atTop,
        ‖((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R, realExpChar alpha x‖ ≤ |alpha|⁻¹ * R⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hderiv : ∀ x ∈ Set.uIcc (-R) R,
          HasDerivAt (fun t : ℝ ↦ (Complex.I * (alpha : ℂ))⁻¹ *
            Complex.exp (Complex.I * (alpha : ℂ) * (t : ℂ)))
            (realExpChar alpha x) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (alpha : ℂ) * (t : ℂ))
            (Complex.I * (alpha : ℂ)) x := by
          simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (alpha : ℂ))
        convert ((Complex.hasDerivAt_exp (Complex.I * (alpha : ℂ) * (x : ℂ))).comp x h1).const_mul
          (Complex.I * (alpha : ℂ))⁻¹ using 1
        · rfl
        · rw [realExpChar_def]
          field_simp [hcia]
      have hint : IntervalIntegrable (realExpChar alpha) MeasureTheory.volume (-R) R :=
        Continuous.intervalIntegrable (by rw [funext (realExpChar_def alpha)]; fun_prop) _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← mul_sub,
        norm_mul, norm_mul, norm_inv, norm_inv, norm_mul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
      have hexp_diff : ‖Complex.exp (Complex.I * (alpha : ℂ) * (R : ℂ)) -
          Complex.exp (Complex.I * (alpha : ℂ) * ((-R : ℝ) : ℂ))‖ ≤ 2 := by
        calc ‖Complex.exp (Complex.I * (alpha : ℂ) * (R : ℂ)) -
              Complex.exp (Complex.I * (alpha : ℂ) * ((-R : ℝ) : ℂ))‖
            ≤ ‖Complex.exp (Complex.I * (alpha : ℂ) * (R : ℂ))‖ +
                ‖Complex.exp (Complex.I * (alpha : ℂ) * ((-R : ℝ) : ℂ))‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              rw [← realExpChar_def, ← realExpChar_def, norm_realExpChar, norm_realExpChar]
          _ = 2 := by norm_num
      calc (2 * R)⁻¹ * (|alpha|⁻¹ *
            ‖Complex.exp (Complex.I * (alpha : ℂ) * (R : ℂ)) -
              Complex.exp (Complex.I * (alpha : ℂ) * ((-R : ℝ) : ℂ))‖)
          ≤ (2 * R)⁻¹ * (|alpha|⁻¹ * 2) := by gcongr
        _ = |alpha|⁻¹ * R⁻¹ := by field_simp [hR.ne']
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul |alpha|⁻¹

private theorem tendsto_finset_sum_complex {α : Type*} (s : Finset α)
    {f : α → ℝ → ℂ} {L : α → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun R ↦ ∑ i ∈ s, f i R) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum_complex {α : Type*} (s : Finset α)
    {f : α → ℝ → ℂ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    have hsum : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
      have heq : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i :=
        funext fun x ↦ (Finset.sum_apply x s f).symm
      rw [heq]
      exact IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s)) hsum).trans
      (congrArg ((∫ x in a..b, f c x) + ·) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
      2 * (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 - 2 * (∑ a ∈ s, f a) ^ 2 := by
    have hinner : ∀ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
        (s.card : ℝ) * f a ^ 2 - 2 * f a * ∑ b ∈ s, f b + ∑ b ∈ s, f b ^ 2 := fun a _ ↦ by
      have h1 : ∀ b ∈ s, (f a - f b) ^ 2 = f a ^ 2 - 2 * f a * f b + f b ^ 2 :=
        fun b _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ a ∈ s, 2 * f a * ∑ b ∈ s, f b = 2 * (∑ a ∈ s, f a) ^ 2 := by
      have h2 : ∀ a ∈ s, 2 * f a * ∑ b ∈ s, f b = f a * (2 * ∑ b ∈ s, f b) := fun a _ ↦ by ring
      rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]; ring
    rw [hmid]; ring
  linarith

private theorem exists_pow_lt_const_pow {r : ℝ} (hr : 1 < r) (d : ℕ) :
    ∃ N : ℕ, ((N + 1 : ℝ) ^ d) < r ^ N := by
  have hlim : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ d) / r ^ N) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d hr
  have hshift : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) ^ d) / r ^ (N + 1)) atTop (𝓝 0) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hmul : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) ^ d) / r ^ N) atTop (𝓝 0) := by
    have h1 := hshift.const_mul r
    rw [mul_zero] at h1
    refine h1.congr fun N ↦ ?_
    have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
    push_cast
    rw [pow_succ]
    field_simp [hr0]
  obtain ⟨N, hN⟩ := (hmul.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨N, ?_⟩
  have hrN : 0 < r ^ N := pow_pos (zero_lt_one.trans hr) N
  exact (div_lt_one hrN).mp hN

private theorem exists_norm_bohrPoly_gt {ι : Type*} [Fintype ι]
    {u : ι → ℝ} (hu : LinearIndependent ℚ u) (z : ι → Circle)
    {eta : ℝ} (heta : 0 < eta) (heta_lt : eta < (Fintype.card ι : ℝ) + 1) :
    ∃ x : ℝ, (Fintype.card ι : ℝ) + 1 - eta <
      ‖(1 : ℂ) + ∑ j : ι, star (z j : ℂ) * realExpChar (u j) x‖ := by
  classical
  let d : ℕ := Fintype.card ι
  let F : ℝ → ℂ := fun x ↦ 1 + ∑ j : ι, star (z j : ℂ) * realExpChar (u j) x
  by_contra hall
  push Not at hall
  let M : ℝ := (d : ℝ) + 1 - eta
  have hM_pos : 0 < M := sub_pos.mpr heta_lt
  have hM_lt : M < (d : ℝ) + 1 := sub_lt_self _ heta
  let r : ℝ := (((d : ℝ) + 1) / M) ^ 2
  have hr : 1 < r := by
    have hq : 1 < ((d : ℝ) + 1) / M := (one_lt_div hM_pos).mpr hM_lt
    nlinarith
  obtain ⟨N, hN⟩ := exists_pow_lt_const_pow hr d
  let B : Finset (ι → ℕ) := Fintype.piFinset fun _ : ι ↦ Finset.range (N + 1)
  let cnt : (Fin N → Option ι) → (ι → ℕ) := fun t j ↦
    (Finset.univ.filter fun k : Fin N ↦ t k = some j).card
  let mult : (ι → ℕ) → ℕ := fun m ↦
    (Finset.univ.filter fun t : Fin N → Option ι ↦ cnt t = m).card
  let phase : (ι → ℕ) → ℂ := fun m ↦ ∏ j : ι, (star (z j : ℂ)) ^ (m j)
  let coeff : (ι → ℕ) → ℂ := fun m ↦ (mult m : ℂ) * phase m
  let freq : (ι → ℕ) → ℝ := fun m ↦ ∑ j : ι, (m j : ℝ) * u j
  have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin N → Option ι)), cnt t ∈ B := fun t _ ↦ by
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
  have hfreq_inj : Function.Injective freq := by
    intro m1 m2 h
    have hzero : ∑ j : ι, ((m1 j : ℚ) - (m2 j : ℚ)) • u j = 0 := by
      have hsub : freq m1 - freq m2 = 0 := sub_eq_zero.mpr h
      rw [← hsub]
      dsimp [freq]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, sub_mul]
    have hq := Fintype.linearIndependent_iff.mp hu (fun j ↦ (m1 j : ℚ) - (m2 j : ℚ)) hzero
    ext j
    exact Nat.cast_injective (sub_eq_zero.mp (hq j))
  have hpow : ∀ x : ℝ, (F x) ^ N = ∑ m ∈ B, coeff m * realExpChar (freq m) x := fun x ↦ by
    let f : Option ι → ℂ := fun a ↦
      Option.elim a 1 fun j ↦ star (z j : ℂ) * realExpChar (u j) x
    have hFx : F x = ∑ a : Option ι, f a := by
      rw [Fintype.sum_option]; rfl
    rw [hFx, Finset.sum_pow']
    have hpi_univ :
        (Fintype.piFinset fun _ : Fin N ↦ (Finset.univ : Finset (Option ι))) = Finset.univ := by
      ext t; simp
    rw [hpi_univ]
    have hterm : ∀ t : Fin N → Option ι,
        (∏ k : Fin N, f (t k)) = phase (cnt t) * realExpChar (freq (cnt t)) x := fun t ↦ by
      rw [← Finset.prod_fiberwise_of_maps_to (g := t) (t := (Finset.univ : Finset (Option ι)))
        (fun _ _ ↦ Finset.mem_univ _)]
      rw [Fintype.prod_option]
      have hnone : ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ t k = none), f (t k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          rw [(Finset.mem_filter.mp hk).2]; rfl
      rw [hnone, one_mul]
      have hsome : ∀ j : ι,
          ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ t k = some j), f (t k) =
            (star (z j : ℂ)) ^ (cnt t j) * realExpChar ((cnt t j : ℝ) * u j) x := fun j ↦ by
        calc ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ t k = some j), f (t k)
            = ∏ _k ∈ Finset.univ.filter (fun k : Fin N ↦ t k = some j),
                (star (z j : ℂ) * realExpChar (u j) x) :=
              Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]; rfl
          _ = (star (z j : ℂ) * realExpChar (u j) x) ^ (cnt t j) := Finset.prod_const _
          _ = (star (z j : ℂ)) ^ (cnt t j) * (realExpChar (u j) x) ^ (cnt t j) := mul_pow _ _ _
          _ = (star (z j : ℂ)) ^ (cnt t j) * realExpChar ((cnt t j : ℝ) * u j) x := by
              rw [realExpChar_pow]
      simp_rw [hsome, Finset.prod_mul_distrib, prod_realExpChar]
      rfl
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc ∑ t ∈ Finset.univ.filter (fun t : Fin N → Option ι ↦ cnt t = m),
          phase (cnt t) * realExpChar (freq (cnt t)) x
        = ∑ _t ∈ Finset.univ.filter (fun t : Fin N → Option ι ↦ cnt t = m),
            (phase m * realExpChar (freq m) x) :=
          Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
      _ = (mult m : ℂ) * (phase m * realExpChar (freq m) x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = coeff m * realExpChar (freq m) x := by dsimp [coeff]; ring
  have hphase_norm : ∀ m : ι → ℕ, ‖phase m‖ = 1 := fun m ↦ by
    change ‖∏ j : ι, (star (z j : ℂ)) ^ (m j)‖ = 1
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ ↦ by
      rw [norm_pow, norm_star, Circle.norm_coe, one_pow]
  have hcoeff_mul_star : ∀ m : ι → ℕ,
      coeff m * star (coeff m) = (((mult m : ℝ) ^ 2 : ℝ) : ℂ) := fun m ↦ by
    have h1 : phase m * star (phase m) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj', hphase_norm m]; norm_num
    dsimp [coeff]
    calc ((mult m : ℂ) * phase m) * star ((mult m : ℂ) * phase m)
        = ((mult m : ℂ) * star (mult m : ℂ)) * (phase m * star (phase m)) := by
            rw [star_mul]; ring
      _ = ((mult m : ℂ) * (mult m : ℂ)) * 1 := by
            rw [h1, RCLike.star_def, Complex.conj_natCast]
      _ = (((mult m : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have havg_tendsto : Tendsto
      (fun R : ℝ ↦ (2 * R)⁻¹ * ∫ x in (-R)..R, ‖(F x) ^ N‖ ^ 2)
      atTop (𝓝 (∑ m ∈ B, (mult m : ℝ) ^ 2)) := by
    have hC : Tendsto
        (fun R : ℝ ↦ ((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R, (F x) ^ N * star ((F x) ^ N))
        atTop (𝓝 (∑ m ∈ B, (((mult m : ℝ) ^ 2 : ℝ) : ℂ))) := by
      have hterm_tendsto : ∀ m1 ∈ B, ∀ m2 ∈ B, Tendsto
          (fun R : ℝ ↦ (coeff m1 * star (coeff m2)) *
            (((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R, realExpChar (freq m1 - freq m2) x))
          atTop (𝓝 ((coeff m1 * star (coeff m2)) *
            (if freq m1 - freq m2 = 0 then (1 : ℂ) else 0))) := fun m1 _ m2 _ ↦
        (tendsto_realExpChar_avg (freq m1 - freq m2)).const_mul (coeff m1 * star (coeff m2))
      have hsum_tendsto := tendsto_finset_sum_complex B fun m1 hm1 ↦
        tendsto_finset_sum_complex B fun m2 hm2 ↦ hterm_tendsto m1 hm1 m2 hm2
      have hlim_eq : (∑ m1 ∈ B, ∑ m2 ∈ B, (coeff m1 * star (coeff m2)) *
            (if freq m1 - freq m2 = 0 then (1 : ℂ) else 0)) =
          ∑ m ∈ B, (((mult m : ℝ) ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun m1 hm1 ↦ ?_
        have hinner : (∑ m2 ∈ B, (coeff m1 * star (coeff m2)) *
            (if freq m1 - freq m2 = 0 then (1 : ℂ) else 0)) =
            coeff m1 * star (coeff m1) := by
          rw [Finset.sum_eq_single m1]
          · simp
          · intro m2 _ hm2
            have hne : freq m1 - freq m2 ≠ 0 :=
              sub_ne_zero.mpr (fun h ↦ hm2 (hfreq_inj h).symm)
            simp [hne]
          · intro hnot; exact (hnot hm1).elim
        rw [hinner, hcoeff_mul_star m1]
      rw [hlim_eq] at hsum_tendsto
      refine hsum_tendsto.congr fun R ↦ ?_
      have hexp : ∀ x : ℝ, (F x) ^ N * star ((F x) ^ N) =
          ∑ m1 ∈ B, ∑ m2 ∈ B,
            (coeff m1 * star (coeff m2)) * realExpChar (freq m1 - freq m2) x := fun x ↦ by
        rw [hpow x, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m1 _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m2 _ ↦ ?_
        rw [star_mul, ← realExpChar_neg, sub_eq_add_neg, realExpChar_add]; ring
      simp_rw [hexp]
      have hint_term : ∀ m1 m2 : ι → ℕ, IntervalIntegrable
          (fun x : ℝ ↦ (coeff m1 * star (coeff m2)) * realExpChar (freq m1 - freq m2) x)
          MeasureTheory.volume (-R) R := fun m1 m2 ↦
        Continuous.intervalIntegrable
          (by simp_rw [realExpChar_def]; fun_prop) _ _
      rw [intervalIntegral_finset_sum_complex B fun m1 _ ↦ by
            have heq : (fun x ↦ ∑ m2 ∈ B,
                  (coeff m1 * star (coeff m2)) * realExpChar (freq m1 - freq m2) x) =
                ∑ m2 ∈ B, fun x ↦
                  (coeff m1 * star (coeff m2)) * realExpChar (freq m1 - freq m2) x :=
              by ext x; rw [Finset.sum_apply]
            rw [heq]
            exact IntervalIntegrable.sum B fun m2 _ ↦ hint_term m1 m2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m1 _ ↦ ?_
      rw [intervalIntegral_finset_sum_complex B fun m2 _ ↦ hint_term m1 m2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m2 _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]; ring
    have hre := (Complex.continuous_re.tendsto _).comp hC
    have hlim_re :
        (∑ m ∈ B, (((mult m : ℝ) ^ 2 : ℝ) : ℂ)).re = ∑ m ∈ B, (mult m : ℝ) ^ 2 := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun m _ ↦ Complex.ofReal_re _
    rw [hlim_re] at hre
    refine hre.congr fun R ↦ ?_
    change (((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R, (F x) ^ N * star ((F x) ^ N)).re = _
    have hsq : ∀ x : ℝ, (F x) ^ N * star ((F x) ^ N) = ((‖(F x) ^ N‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hsq, intervalIntegral.integral_ofReal]
    have hcoef : ((2 * (R : ℂ))⁻¹) = (((2 * R)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoef, ← Complex.ofReal_mul, Complex.ofReal_re]
  have havg_le : ∀ᶠ R : ℝ in atTop,
      (2 * R)⁻¹ * ∫ x in (-R)..R, ‖(F x) ^ N‖ ^ 2 ≤ M ^ (2 * N) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hle_pt : ∀ x ∈ Set.Icc (-R) R, ‖(F x) ^ N‖ ^ 2 ≤ M ^ (2 * N) := fun x _ ↦ by
      rw [norm_pow, ← pow_mul, mul_comm N 2]
      exact pow_le_pow_left₀ (norm_nonneg _) (hall x) (2 * N)
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ ‖(F x) ^ N‖ ^ 2)
        MeasureTheory.volume (-R) R :=
      Continuous.intervalIntegrable
        (by
          have hFcont : Continuous F := by
            dsimp [F]
            simp_rw [realExpChar_def]
            fun_prop
          exact (hFcont.pow N).norm.pow 2) _ _
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ M ^ (2 * N)) MeasureTheory.volume (-R) R :=
      intervalIntegrable_const
    have hint_le : ∫ x in (-R)..R, ‖(F x) ^ N‖ ^ 2 ≤ ∫ _x in (-R)..R, M ^ (2 * N) :=
      intervalIntegral.integral_mono_on (by linarith) hint1 hint2 hle_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have h2R : 0 < 2 * R := by linarith
    calc (2 * R)⁻¹ * ∫ x in (-R)..R, ‖(F x) ^ N‖ ^ 2
        ≤ (2 * R)⁻¹ * ((R - -R) * M ^ (2 * N)) := by gcongr
      _ = M ^ (2 * N) := by field_simp [hR.ne']; ring
  have hsum_sq_le : ∑ m ∈ B, (mult m : ℝ) ^ 2 ≤ M ^ (2 * N) :=
    le_of_tendsto havg_tendsto havg_le
  have hsum_mult : ∑ m ∈ B, (mult m : ℝ) = ((d + 1 : ℝ) ^ N) := by
    have hnat : ∑ m ∈ B, mult m = (d + 1) ^ N := by
      have hcard := Finset.card_eq_sum_card_fiberwise hmaps
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin] at hcard
      exact hcard.symm
    exact_mod_cast hnat
  have hB_card : (B.card : ℝ) = ((N + 1 : ℝ) ^ d) := by
    have hnat : B.card = (N + 1) ^ d := by
      dsimp [B, d]
      rw [Fintype.card_piFinset, Finset.prod_congr rfl fun _ _ ↦ Finset.card_range (N + 1),
        Finset.prod_const, Finset.card_univ]
    exact_mod_cast hnat
  have hcs : ((d + 1 : ℝ) ^ N) ^ 2 ≤ ((N + 1 : ℝ) ^ d) * ∑ m ∈ B, (mult m : ℝ) ^ 2 := by
    rw [← hsum_mult, ← hB_card]
    exact sq_sum_le_card_mul_sum_sq_real B fun m ↦ (mult m : ℝ)
  have hle_final : r ^ N ≤ (N + 1 : ℝ) ^ d := by
    have hM2N : 0 < M ^ (2 * N) := pow_pos hM_pos (2 * N)
    have hrN : r ^ N = ((d + 1 : ℝ) ^ N) ^ 2 / M ^ (2 * N) := by
      dsimp [r]
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2 N]
    rw [hrN, div_le_iff₀ hM2N]
    calc ((d + 1 : ℝ) ^ N) ^ 2
        ≤ ((N + 1 : ℝ) ^ d) * ∑ m ∈ B, (mult m : ℝ) ^ 2 := hcs
      _ ≤ ((N + 1 : ℝ) ^ d) * M ^ (2 * N) := by gcongr
  linarith

private theorem kronecker_approx_linearIndependent {ι : Type*} [Finite ι]
    {u : ι → ℝ} (hu : LinearIndependent ℚ u) (z : ι → Circle) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ x : ℝ, ∀ j : ι, dist (Circle.exp (u j * x)) (z j) < delta := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  by_cases hne : IsEmpty ι
  · exact ⟨0, fun j ↦ (hne.false j).elim⟩
  have : Nonempty ι := not_isEmpty_iff.mp hne
  let d : ℕ := Fintype.card ι
  let eta : ℝ := min (1 / 2) (delta ^ 2 / 4)
  have heta_pos : 0 < eta := lt_min (by norm_num) (by positivity)
  have heta_le_half : eta ≤ 1 / 2 := min_le_left _ _
  have heta_le_sq : eta ≤ delta ^ 2 / 4 := min_le_right _ _
  have heta_lt : eta < (d : ℝ) + 1 := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨x, hx⟩ := exists_norm_bohrPoly_gt hu z heta_pos heta_lt
  refine ⟨x, fun j0 ↦ ?_⟩
  let w : ι → ℂ := fun j ↦ star (z j : ℂ) * realExpChar (u j) x
  have hw_norm : ∀ j : ι, ‖w j‖ = 1 := fun j ↦ by
    change ‖star (z j : ℂ) * realExpChar (u j) x‖ = 1
    rw [norm_mul, norm_star, Circle.norm_coe, norm_realExpChar, mul_one]
  have hsplit : (1 : ℂ) + ∑ j : ι, w j = (1 + w j0) + ∑ j ∈ Finset.univ.erase j0, w j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), add_assoc]
  have hcard_erase : ((Finset.univ.erase j0).card : ℝ) = (d : ℝ) - 1 := by
    have hd1 : 1 ≤ d := Fintype.card_pos
    rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Nat.cast_sub hd1,
      Nat.cast_one]
  have hsum_le : ‖(1 : ℂ) + ∑ j : ι, w j‖ ≤ ‖1 + w j0‖ + ((d : ℝ) - 1) := by
    calc ‖(1 : ℂ) + ∑ j : ι, w j‖
        = ‖(1 + w j0) + ∑ j ∈ Finset.univ.erase j0, w j‖ := by rw [hsplit]
      _ ≤ ‖1 + w j0‖ + ‖∑ j ∈ Finset.univ.erase j0, w j‖ := norm_add_le _ _
      _ ≤ ‖1 + w j0‖ + ∑ j ∈ Finset.univ.erase j0, ‖w j‖ := by
            gcongr; exact norm_sum_le _ _
      _ = ‖1 + w j0‖ + ((d : ℝ) - 1) := by
            simp_rw [hw_norm, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase]
  have h1w : 2 - eta < ‖1 + w j0‖ := by linarith
  have hpar : ‖1 + w j0‖ ^ 2 + ‖w j0 - 1‖ ^ 2 = 4 := by
    have hns1 : ‖1 + w j0‖ ^ 2 = Complex.normSq (1 + w j0) := Complex.sq_norm _
    have hns2 : ‖w j0 - 1‖ ^ 2 = Complex.normSq (w j0 - 1) := Complex.sq_norm _
    have hns0 : Complex.normSq (w j0) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hw_norm j0, one_pow]
    rw [hns1, hns2]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im] at hns0 ⊢
    nlinarith
  have hw_sub_sq : ‖w j0 - 1‖ ^ 2 < delta ^ 2 := by
    have h2eta_pos : 0 < 2 - eta := by linarith
    have hsq_lt : (2 - eta) ^ 2 < ‖1 + w j0‖ ^ 2 := by nlinarith
    nlinarith
  have hw_sub : ‖w j0 - 1‖ < delta := by
    nlinarith [norm_nonneg (w j0 - 1)]
  have hdist : dist (Circle.exp (u j0 * x)) (z j0) =
      ‖(Circle.exp (u j0 * x) : ℂ) - (z j0 : ℂ)‖ := by
    rw [← Complex.dist_eq]
    exact Subtype.dist_eq _ _
  rw [hdist]
  rw [coe_circle_exp_eq_realExpChar]
  have hmul_eq : realExpChar (u j0) x - (z j0 : ℂ) = (z j0 : ℂ) * (w j0 - 1) := by
    dsimp [w]
    have hzz : (z j0 : ℂ) * star (z j0 : ℂ) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num
    calc realExpChar (u j0) x - (z j0 : ℂ)
        = ((z j0 : ℂ) * star (z j0 : ℂ)) * realExpChar (u j0) x - (z j0 : ℂ) := by
            rw [hzz, one_mul]
      _ = (z j0 : ℂ) * (star (z j0 : ℂ) * realExpChar (u j0) x - 1) := by ring
  rw [hmul_eq, norm_mul, Circle.norm_coe, one_mul]
  exact hw_sub

private theorem exists_integrable_basis_of_finset (S : Finset ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (v : ι → ℝ) (c : ℝ → ι → ℤ),
      LinearIndependent ℚ v ∧ ∀ t ∈ S, t = ∑ i : ι, (c t i : ℝ) * v i := by
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (S : Set ℝ)
  have hfd : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ S.finite_toSet
  let bQ := IsNoetherian.finsetBasis ℚ V
  let ι := IsNoetherian.finsetBasisIndex ℚ V
  let coord : ℝ → ι → ℚ := fun t i ↦
    if ht : t ∈ S then bQ.repr ⟨t, Submodule.subset_span ht⟩ i else 0
  let D : ℕ := ∏ t ∈ S, ∏ i : ι, (coord t i).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (coord t i).den_nz
  let v : ι → ℝ := fun i ↦ (D : ℝ)⁻¹ * (bQ i : ℝ)
  have hv_li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    have hfactor : ∑ i : ι, g i • v i = (D : ℝ)⁻¹ * ∑ i : ι, g i • (bQ i : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [v, Rat.smul_def, mul_left_comm]
    rw [hfactor, mul_eq_zero, or_iff_right (inv_ne_zero hDR)] at hg
    exact Fintype.linearIndependent_iff.mp bQ.linearIndependent g (Subtype.ext (by simpa using hg))
  let coeffInt : ℝ → ι → ℤ := fun t i ↦ (coord t i).num * ((D / (coord t i).den : ℕ) : ℤ)
  refine ⟨ι, inferInstance, inferInstance, v, coeffInt, hv_li, fun t ht ↦ ?_⟩
  have htV : (⟨t, Submodule.subset_span ht⟩ : V) = ∑ i : ι, coord t i • bQ i := by
    have hc : ∀ i : ι, coord t i = bQ.repr ⟨t, Submodule.subset_span ht⟩ i :=
      fun i ↦ by simp [coord, ht]
    simp_rw [hc]; exact (bQ.sum_repr ⟨t, Submodule.subset_span ht⟩).symm
  conv_lhs => rw [show t = ∑ i : ι, (coord t i : ℝ) * (bQ i : ℝ) by
    simpa [Rat.smul_def] using congrArg Subtype.val htV]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdvd : (coord t i).den ∣ D :=
    dvd_trans (Finset.dvd_prod_of_mem (fun j : ι ↦ (coord t j).den) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun s : ℝ ↦ ∏ j : ι, (coord s j).den) ht)
  have hmul_den : ((D / (coord t i).den : ℕ) : ℝ) * ((coord t i).den : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hdenR : ((coord t i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (coord t i).den_nz
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  dsimp [coeffInt, v]; rw [Rat.cast_def (coord t i)]; push_cast
  calc ((coord t i).num : ℝ) / ((coord t i).den : ℝ) * (bQ i : ℝ)
      = ((coord t i).num : ℝ) * (((D / (coord t i).den : ℕ) : ℝ) * ((coord t i).den : ℝ) /
          ((coord t i).den : ℝ)) * ((D : ℝ)⁻¹ * (bQ i : ℝ)) := by
        rw [hmul_den]; field_simp [hDR, hdenR]
    _ = ((coord t i).num : ℝ) * ((D / (coord t i).den : ℕ) : ℝ) * ((D : ℝ)⁻¹ * (bQ i : ℝ)) := by
        rw [mul_div_cancel_right₀ _ hdenR]

/-- `realToBohr` has dense range in `BohrReal`. -/
theorem denseRange_realToBohr : DenseRange realToBohr := by
  classical
  intro xi
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [BohrReal.isInducing_coeFun.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨S, t, ht, hStV⟩ := hV
  have heps_each : ∀ lam : ℝ, ∃ eps : ℝ, 0 < eps ∧ Metric.ball (xi lam) eps ⊆ t lam := fun lam ↦
    Metric.mem_nhds_iff.mp (ht lam)
  choose eps_fn heps_pos heps_sub using heps_each
  let eps : ℝ := if hS : S.Nonempty then S.inf' hS eps_fn else 1
  have heps : 0 < eps := by
    dsimp [eps]
    split_ifs with hS
    · exact (Finset.lt_inf'_iff hS).mpr fun lam _ ↦ heps_pos lam
    · norm_num
  have hbox : ∀ eta : BohrReal, (∀ lam ∈ S, dist (eta lam) (xi lam) < eps) → eta ∈ U :=
    fun eta heta ↦ by
      refine hVU (hStV fun lam hlam ↦ heps_sub lam ?_)
      rw [Metric.mem_ball]
      refine (heta lam hlam).trans_le ?_
      have hS : S.Nonempty := ⟨lam, hlam⟩
      dsimp [eps]
      simp only [hS, ↓reduceDIte]
      exact Finset.inf'_le eps_fn hlam
  obtain ⟨ι, _, _, u, c, hu, hS_eq⟩ := exists_integrable_basis_of_finset S
  let Phi : ℝ → (ι → Circle) → Circle := fun lam w ↦ ∏ j : ι, (w j) ^ (c lam j)
  have hPhi_cont : ∀ lam : ℝ, Continuous (Phi lam) := fun lam ↦ by
    dsimp [Phi]
    have hgen : ∀ s : Finset ι, Continuous (fun w : ι → Circle ↦ ∏ j ∈ s, (w j) ^ (c lam j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((continuous_zpow (c lam a)).comp (continuous_apply a)).mul ih
    exact hgen Finset.univ
  have hPhi_eval : ∀ (eta : BohrReal) (lam : ℝ), lam ∈ S →
      eta lam = Phi lam (fun j ↦ eta (u j)) := fun eta lam hlam ↦ by
    conv_lhs => rw [hS_eq lam hlam]
    rw [eta.map_sum]
    exact Finset.prod_congr rfl fun j _ ↦ eta.map_zsmul (c lam j) (u j)
  have hdelta_each : ∀ lam : ℝ, ∃ delta : ℝ, 0 < delta ∧
      ∀ w : ι → Circle, (∀ j : ι, dist (w j) (xi (u j)) < delta) →
        dist (Phi lam w) (Phi lam (fun j ↦ xi (u j))) < eps := fun lam ↦ by
    obtain ⟨delta, hdelta, hcont⟩ :=
      Metric.continuousAt_iff.mp (hPhi_cont lam).continuousAt eps heps
    refine ⟨delta, hdelta, fun w hw ↦ hcont ?_⟩
    exact (dist_pi_lt_iff hdelta).mpr hw
  choose delta_fn hdelta_pos hdelta_sub using hdelta_each
  let delta : ℝ := if hS : S.Nonempty then S.inf' hS delta_fn else 1
  have hdelta : 0 < delta := by
    dsimp [delta]
    split_ifs with hS
    · exact (Finset.lt_inf'_iff hS).mpr fun lam _ ↦ hdelta_pos lam
    · norm_num
  obtain ⟨x, hx⟩ := kronecker_approx_linearIndependent hu (fun j ↦ xi (u j)) hdelta
  refine ⟨realToBohr x, hbox (realToBohr x) fun lam hlam ↦ ?_, ⟨x, rfl⟩⟩
  rw [hPhi_eval (realToBohr x) lam hlam, hPhi_eval xi lam hlam]
  refine hdelta_sub lam (fun j ↦ realToBohr x (u j)) fun j ↦ ?_
  rw [realToBohr_apply]
  refine (hx j).trans_le ?_
  have hS : S.Nonempty := ⟨lam, hlam⟩
  dsimp [delta]
  simp only [hS, ↓reduceDIte]
  exact Finset.inf'_le delta_fn hlam

/-! ### 4. Bohr characters on `BohrReal` -/

/-- The circle-valued exponential homomorphism `x ↦ Circle.exp (lam * x.toAdd)` on
`Multiplicative ℝ`. -/
@[expose] def realExpCircleHom (lam : ℝ) : PontryaginDual (Multiplicative ℝ) where
  toFun x := Circle.exp (lam * x.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [mul_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_toAdd)

/-- Pointwise evaluation of `realExpCircleHom lam`. -/
@[simp] theorem realExpCircleHom_apply (lam : ℝ) (x : Multiplicative ℝ) :
    realExpCircleHom lam x = Circle.exp (lam * x.toAdd) := rfl

/-- The continuous character on `BohrReal` corresponding to $e_\lambda(x) = e^{i\lambda x}$,
given by coordinate evaluation `xi ↦ xi lam`. -/
@[expose] def bohrChar (lam : ℝ) : PontryaginDual BohrReal where
  toFun xi := xi lam
  map_one' := BohrReal.one_apply lam
  map_mul' xi eta := BohrReal.mul_apply xi eta lam
  continuous_toFun := BohrReal.continuous_eval lam

/-- Definitional unfolding of `bohrChar`. -/
theorem bohrChar_def (lam : ℝ) :
    bohrChar lam =
      { toFun := fun xi ↦ xi lam
        map_one' := BohrReal.one_apply lam
        map_mul' := fun xi eta ↦ BohrReal.mul_apply xi eta lam
        continuous_toFun := BohrReal.continuous_eval lam } := rfl

/-- Pointwise evaluation of `bohrChar lam`. -/
theorem bohrChar_apply (lam : ℝ) (xi : BohrReal) : bohrChar lam xi = xi lam := rfl

/-- The zero-frequency Bohr character is the trivial character `1`. -/
@[simp] theorem bohrChar_zero : bohrChar 0 = 1 :=
  PontryaginDual.ext fun xi ↦ xi.map_zero

/-- `bohrChar` converts addition of frequencies into multiplication of characters. -/
theorem bohrChar_add (lam1 lam2 : ℝ) :
    bohrChar (lam1 + lam2) = bohrChar lam1 * bohrChar lam2 :=
  PontryaginDual.ext fun xi ↦ xi.map_add lam1 lam2

/-- Negating the frequency inverts `bohrChar`. -/
theorem bohrChar_neg (lam : ℝ) : bohrChar (-lam) = (bohrChar lam)⁻¹ :=
  PontryaginDual.ext fun xi ↦ xi.map_neg lam

/-- Agreement of `bohrChar lam` along `realToBohr x` with `realExpChar lam x`. -/
theorem bohrChar_realToBohr (lam x : ℝ) :
    ((bohrChar lam (realToBohr x) : Circle) : ℂ) = realExpChar lam x := by
  rw [bohrChar_apply, realToBohr_apply, coe_circle_exp_eq_realExpChar]

/-- Injectivity of the Bohr character map $\lambda \mapsto \chi_\lambda$. -/
theorem bohrChar_injective : Function.Injective bohrChar := by
  intro lam1 lam2 h
  by_contra hne
  let x : ℝ := Real.pi / (lam1 - lam2)
  have heq : realExpChar lam1 x = realExpChar lam2 x := by
    rw [← bohrChar_realToBohr lam1 x, ← bohrChar_realToBohr lam2 x, h]
  have h1 : realExpChar (lam1 - lam2) x = 1 := by
    rw [sub_eq_add_neg, realExpChar_add, realExpChar_neg, heq, ← realExpChar_neg,
      ← realExpChar_add, add_neg_cancel, realExpChar_zero]
  have hm1 : realExpChar (lam1 - lam2) x = -1 := by
    rw [realExpChar_def]
    have hdiffC : (lam1 : ℂ) - (lam2 : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hne)
    have harg : Complex.I * ((lam1 - lam2 : ℝ) : ℂ) * (x : ℂ) =
        (Real.pi : ℂ) * Complex.I := by
      dsimp [x]; push_cast; field_simp [hdiffC]
    rw [harg, Complex.exp_pi_mul_I]
  have hneg1 : (-1 : ℂ) = 1 := hm1.symm.trans h1
  norm_num at hneg1

/-! ### 5. Continuous and $L^p$ Bohr characters -/

/-- The character `bohrChar lam` viewed as a continuous function `C(BohrReal, ℂ)`. -/
@[expose] def bohrCharCts (lam : ℝ) : C(BohrReal, ℂ) where
  toFun xi := (bohrChar lam xi : ℂ)
  continuous_toFun :=
    continuous_subtypeVal.comp (ContinuousMapClass.map_continuous (bohrChar lam))

/-- Definitional unfolding of `bohrCharCts`. -/
theorem bohrCharCts_def (lam : ℝ) :
    bohrCharCts lam =
      ⟨fun xi ↦ (bohrChar lam xi : ℂ),
        continuous_subtypeVal.comp (ContinuousMapClass.map_continuous (bohrChar lam))⟩ := rfl

/-- Pointwise evaluation of `bohrCharCts lam`. -/
@[simp] theorem bohrCharCts_apply (lam : ℝ) (xi : BohrReal) :
    bohrCharCts lam xi = (bohrChar lam xi : ℂ) := rfl

/-- The zero-frequency continuous Bohr character is constantly `1`. -/
@[simp] theorem bohrCharCts_zero : bohrCharCts 0 = 1 := by
  ext xi; simp

/-- `bohrCharCts` converts addition of frequencies into pointwise multiplication. -/
theorem bohrCharCts_add (lam1 lam2 : ℝ) :
    bohrCharCts (lam1 + lam2) = bohrCharCts lam1 * bohrCharCts lam2 := by
  ext xi
  rw [bohrCharCts_apply, mul_apply, bohrCharCts_apply, bohrCharCts_apply,
    bohrChar_add]
  have hmul : (bohrChar lam1 * bohrChar lam2) xi = bohrChar lam1 xi * bohrChar lam2 xi := rfl
  rw [hmul, Circle.coe_mul]

/-- Negating the frequency conjugates `bohrCharCts`. -/
theorem bohrCharCts_neg (lam : ℝ) :
    bohrCharCts (-lam) = star (bohrCharCts lam) := by
  ext xi
  rw [bohrCharCts_apply, ContinuousMap.star_apply, bohrCharCts_apply, bohrChar_neg]
  have hinv : (bohrChar lam)⁻¹ xi = (bohrChar lam xi)⁻¹ := rfl
  rw [hinv, Circle.coe_inv_eq_conj]; rfl

/-- Pointwise difference-frequency formula for `bohrCharCts`. -/
theorem bohrCharCts_sub_apply (a b : ℝ) (eta : BohrReal) :
    bohrCharCts (a - b) eta = bohrCharCts a eta * star (bohrCharCts b eta) := by
  rw [sub_eq_add_neg, bohrCharCts_add, bohrCharCts_neg]; rfl

/-- The character `bohrChar lam` viewed as an element of $L^2_\mu(\mathbb{R}_B)$. -/
@[expose] def bohrCharLp (lam : ℝ) : Lp ℂ 2 bohrMeasure :=
  ContinuousMap.toLp 2 bohrMeasure ℂ (bohrCharCts lam)

/-- Definitional unfolding of `bohrCharLp`. -/
theorem bohrCharLp_def (lam : ℝ) :
    bohrCharLp lam = ContinuousMap.toLp 2 bohrMeasure ℂ (bohrCharCts lam) := rfl

/-- The character `bohrChar lam` viewed as an element of $L^\infty_\mu(\mathbb{R}_B)$. -/
@[expose] def bohrCharLinfty (lam : ℝ) : Lp ℂ ⊤ bohrMeasure :=
  ContinuousMap.toLp ⊤ bohrMeasure ℂ (bohrCharCts lam)

/-- Definitional unfolding of `bohrCharLinfty`. -/
theorem bohrCharLinfty_def (lam : ℝ) :
    bohrCharLinfty lam = ContinuousMap.toLp ⊤ bohrMeasure ℂ (bohrCharCts lam) := rfl

/-! ### 6. Pointwise circle evaluation embedding `bohrEval` -/

/-- Evaluation of `eta : BohrReal` at time/frequency `t : ℝ` via `bohrChar (2 * π * t)`. -/
@[expose] def bohrEval (eta : BohrReal) (t : ℝ) : Circle :=
  bohrChar (2 * Real.pi * t) eta

/-- Definitional unfolding of `bohrEval`. -/
theorem bohrEval_def : bohrEval = fun eta t ↦ bohrChar (2 * Real.pi * t) eta := rfl

/-- Pointwise evaluation of `bohrEval`. -/
@[simp] theorem bohrEval_apply (eta : BohrReal) (t : ℝ) :
    bohrEval eta t = bohrChar (2 * Real.pi * t) eta := rfl

/-- `bohrEval eta 0 = 1` for every `eta : BohrReal`. -/
theorem bohrEval_zero (eta : BohrReal) : bohrEval eta 0 = 1 := by simp

/-- Additivity of `bohrEval eta` in the real parameter `t`. -/
theorem bohrEval_add (eta : BohrReal) (t1 t2 : ℝ) :
    bohrEval eta (t1 + t2) = bohrEval eta t1 * bohrEval eta t2 := by
  rw [bohrEval_apply, bohrEval_apply, bohrEval_apply, mul_add, bohrChar_add]
  rfl

/-- Difference formula for `bohrEval eta`. -/
theorem bohrEval_sub (eta : BohrReal) (t1 t2 : ℝ) :
    bohrEval eta (t1 - t2) = bohrEval eta t1 / bohrEval eta t2 := by
  rw [bohrEval_apply, bohrEval_apply, bohrEval_apply, mul_sub, sub_eq_add_neg,
    bohrChar_add, bohrChar_neg, div_eq_mul_inv]
  rfl

/-- Continuity of `eta ↦ bohrEval eta t` for fixed `t : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_bohrEval_apply (t : ℝ) : Continuous (fun eta : BohrReal ↦ bohrEval eta t) :=
  ContinuousMapClass.map_continuous (bohrChar (2 * Real.pi * t))

/-- `bohrEval : BohrReal → (ℝ → Circle)` is injective. -/
theorem bohrEval_injective : Function.Injective bohrEval := by
  intro eta1 eta2 heq
  refine BohrReal.ext fun lam ↦ ?_
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpt := congrFun heq (lam / (2 * Real.pi))
  simpa only [bohrEval_apply, bohrChar_apply, mul_div_cancel₀ _ hpi] using hpt

/-- `bohrEval : BohrReal → (ℝ → Circle)` is a topological inducing map. -/
theorem isInducing_bohrEval : IsInducing bohrEval :=
  ((continuous_pi continuous_bohrEval_apply).isClosedEmbedding bohrEval_injective).isInducing

/-! ### 7. Haar orthogonality, Stone–Weierstrass density, and character surjectivity -/

/-- Haar integral of a Bohr character: `1` at frequency `0` and `0` otherwise. -/
theorem integral_bohrChar_eq_ite (lam : ℝ) :
    ∫ xi, (bohrCharCts lam xi : ℂ) ∂bohrMeasure =
      by classical exact if lam = 0 then 1 else 0 := by
  classical
  by_cases hlam : lam = 0
  · subst hlam
    simp only [↓reduceIte, bohrCharCts_zero, one_apply, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  · simp only [hlam, ↓reduceIte]
    let g : BohrReal := realToBohr (Real.pi / lam)
    have hg : (bohrChar lam g : ℂ) = -1 := by
      rw [bohrChar_realToBohr, realExpChar_def]
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
      have harg : Complex.I * (lam : ℂ) * ((Real.pi / lam : ℝ) : ℂ) =
          (Real.pi : ℂ) * Complex.I := by
        push_cast; field_simp [hlamC]
      rw [harg, Complex.exp_pi_mul_I]
    have hmul : (∫ xi, bohrCharCts lam (g * xi) ∂bohrMeasure) =
        ∫ xi, bohrCharCts lam xi ∂bohrMeasure :=
      MeasureTheory.integral_mul_left_eq_self (fun xi ↦ bohrCharCts lam xi) g
    have hneg : (∫ xi, bohrCharCts lam (g * xi) ∂bohrMeasure) =
        -(∫ xi, bohrCharCts lam xi ∂bohrMeasure) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun xi ↦ ?_)
      dsimp only
      rw [bohrCharCts_apply, map_mul, Circle.coe_mul, hg, bohrCharCts_apply]; ring
    have h2 : (2 : ℂ) * (∫ xi, bohrCharCts lam xi ∂bohrMeasure) = 0 := by
      linear_combination hmul.symm - hneg.symm
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The $*$-subalgebra of `C(BohrReal, ℂ)` generated by the Bohr characters `bohrCharCts lam`. -/
@[expose] def bohrCharStarSubalgebra : StarSubalgebra ℂ C(BohrReal, ℂ) :=
  StarAlgebra.adjoin ℂ (Set.range bohrCharCts)

/-- Definitional unfolding of `bohrCharStarSubalgebra`. -/
theorem bohrCharStarSubalgebra_def :
    bohrCharStarSubalgebra = StarAlgebra.adjoin ℂ (Set.range bohrCharCts) := rfl

/-- The $*$-subalgebra generated by Bohr characters is norm-dense in `C(BohrReal, ℂ)`. -/
theorem bohrCharStarSubalgebra_topologicalClosure_eq_top :
    bohrCharStarSubalgebra.topologicalClosure = ⊤ := by
  have hsep : bohrCharStarSubalgebra.SeparatesPoints := by
    intro x y hxy
    have hne : bohrEval x ≠ bohrEval y := fun h ↦ hxy (bohrEval_injective h)
    obtain ⟨t, ht⟩ : ∃ t : ℝ, bohrEval x t ≠ bohrEval y t := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    refine ⟨bohrCharCts (2 * Real.pi * t),
      ⟨bohrCharCts (2 * Real.pi * t),
        StarAlgebra.subset_adjoin (R := ℂ) (s := Set.range bohrCharCts) ⟨2 * Real.pi * t, rfl⟩,
        rfl⟩,
      ?_⟩
    intro hval
    exact ht (Circle.coe_inj.mp hval)
  exact ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    bohrCharStarSubalgebra hsep

/-- Every element of `bohrCharStarSubalgebra` lies in the $\mathbb{C}$-linear span of
`Set.range bohrCharCts`. -/
theorem mem_span_bohrCharCts_of_mem_bohrCharStarSubalgebra {g : C(BohrReal, ℂ)}
    (hg : g ∈ bohrCharStarSubalgebra) :
    g ∈ Submodule.span ℂ (Set.range bohrCharCts) := by
  let S : Submodule ℂ C(BohrReal, ℂ) := Submodule.span ℂ (Set.range bohrCharCts)
  have hmul : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem _ hxu =>
      obtain ⟨lam1, rfl⟩ := hxu
      induction hv using Submodule.span_induction with
      | mem _ hxv =>
        obtain ⟨lam2, rfl⟩ := hxv
        rw [← bohrCharCts_add]
        exact Submodule.subset_span ⟨lam1 + lam2, rfl⟩
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
      | smul c a _ ha => rw [mul_smul_comm]; exact S.smul_mem c ha
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact S.add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact S.smul_mem c ha
  have hstar : ∀ u ∈ S, star u ∈ S := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hxu =>
      obtain ⟨lam, rfl⟩ := hxu
      rw [← bohrCharCts_neg]
      exact Submodule.subset_span ⟨-lam, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [star_add]; exact S.add_mem ha hb
    | smul c a _ ha => rw [star_smul]; exact S.smul_mem (star c) ha
  refine StarAlgebra.adjoin_induction (R := ℂ) (A := C(BohrReal, ℂ))
    (fun _ hx ↦ Submodule.subset_span hx)
    (fun r ↦ by
      have hr : algebraMap ℂ C(BohrReal, ℂ) r = r • bohrCharCts 0 := by
        rw [bohrCharCts_zero, Algebra.algebraMap_eq_smul_one]
      rw [hr]; exact S.smul_mem r (Submodule.subset_span ⟨0, rfl⟩))
    (fun _ _ _ _ ha hb ↦ S.add_mem ha hb)
    (fun _ _ _ _ ha hb ↦ hmul _ ha _ hb)
    (fun _ _ ha ↦ hstar _ ha)
    hg

/-- The supremum norm of any continuous function on `BohrReal` is recovered along `realToBohr`. -/
theorem norm_eq_iSup_realToBohr (f : C(BohrReal, ℂ)) :
    ‖f‖ = ⨆ x : ℝ, ‖f (realToBohr x)‖ := by
  refine le_antisymm ?_ (ciSup_le fun x ↦ ContinuousMap.norm_coe_le_norm f (realToBohr x))
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ ‖f (realToBohr x)‖) :=
    ⟨‖f‖, Set.forall_mem_range.mpr fun x ↦ ContinuousMap.norm_coe_le_norm f (realToBohr x)⟩
  refine (ContinuousMap.norm_le f (Real.iSup_nonneg fun _ ↦ norm_nonneg _)).mpr fun xi ↦ ?_
  refine denseRange_realToBohr.induction_on xi
    (isClosed_le (continuous_norm.comp f.continuous) continuous_const) fun x ↦ ?_
  exact le_ciSup hbdd x

/-- Surjectivity of the Bohr character map $\lambda \mapsto \chi_\lambda$ onto
`PontryaginDual BohrReal`. -/
theorem bohrChar_surjective : Function.Surjective bohrChar := by
  intro gamma
  by_contra hnot
  push Not at hnot
  have horth_char : ∀ lam : ℝ,
      ∫ xi, (gamma xi : ℂ) * star (bohrCharCts lam xi) ∂bohrMeasure = 0 := fun lam ↦ by
    have hne : gamma ≠ bohrChar lam := (hnot lam).symm
    obtain ⟨g, hg⟩ : ∃ g : BohrReal, gamma g ≠ bohrChar lam g := by
      by_contra hall
      push Not at hall
      exact hne (PontryaginDual.ext hall)
    let c : ℂ := (gamma g : ℂ) * star (bohrCharCts lam g)
    have hc_ne : c ≠ 1 := by
      intro hc1
      apply hg
      apply Circle.coe_inj.mp
      have hmul1 : (bohrCharCts lam g : ℂ) * star (bohrCharCts lam g) = 1 := by
        rw [bohrCharCts_apply, RCLike.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num
      calc (gamma g : ℂ) = (gamma g : ℂ) * (star (bohrCharCts lam g) * (bohrCharCts lam g)) := by
            rw [mul_comm (star _), hmul1, mul_one]
        _ = c * (bohrCharCts lam g) := by dsimp [c]; ring
        _ = (bohrChar lam g : ℂ) := by rw [hc1, one_mul, bohrCharCts_apply]
    have htrans : (∫ xi, (gamma (g * xi) : ℂ) * star (bohrCharCts lam (g * xi)) ∂bohrMeasure) =
        ∫ xi, (gamma xi : ℂ) * star (bohrCharCts lam xi) ∂bohrMeasure :=
      MeasureTheory.integral_mul_left_eq_self
        (fun xi ↦ (gamma xi : ℂ) * star (bohrCharCts lam xi)) g
    have hfactor : (∫ xi, (gamma (g * xi) : ℂ) * star (bohrCharCts lam (g * xi)) ∂bohrMeasure) =
        c * ∫ xi, (gamma xi : ℂ) * star (bohrCharCts lam xi) ∂bohrMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun xi ↦ ?_)
      dsimp only [c]
      rw [map_mul, Circle.coe_mul, bohrCharCts_apply, map_mul, Circle.coe_mul, star_mul,
        bohrCharCts_apply, bohrCharCts_apply]
      ring
    have hsub : (c - 1) * ∫ xi, (gamma xi : ℂ) * star (bohrCharCts lam xi) ∂bohrMeasure = 0 := by
      linear_combination hfactor.symm - htrans.symm
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc_ne)
  have horth_span : ∀ q ∈ Submodule.span ℂ (Set.range bohrCharCts),
      ∫ xi, (gamma xi : ℂ) * star (q xi) ∂bohrMeasure = 0 := by
    have hint_of_cts : ∀ q : C(BohrReal, ℂ),
        Integrable (fun xi : BohrReal ↦ (gamma xi : ℂ) * star (q xi)) bohrMeasure := fun q ↦
      ((continuous_subtypeVal.comp (ContinuousMapClass.map_continuous gamma)).mul
        (continuous_star.comp q.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    intro q hq
    induction hq using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨lam, rfl⟩ := hmem
      exact horth_char lam
    | zero => simp
    | add a b _ _ ha hb =>
      have heq : (fun xi : BohrReal ↦ (gamma xi : ℂ) * star ((a + b) xi)) =
          fun xi ↦ (gamma xi : ℂ) * star (a xi) + (gamma xi : ℂ) * star (b xi) := by
        ext xi; simp [mul_add]
      rw [heq, integral_add (hint_of_cts a) (hint_of_cts b), ha, hb, add_zero]
    | smul r a _ ha =>
      have heq : (fun xi : BohrReal ↦ (gamma xi : ℂ) * star ((r • a) xi)) =
          fun xi ↦ star r * ((gamma xi : ℂ) * star (a xi)) := by
        ext xi; simp [smul_eq_mul]; ring
      rw [heq, integral_const_mul, ha, mul_zero]
  have horth_alg : ∀ p ∈ bohrCharStarSubalgebra,
      ∫ xi, (gamma xi : ℂ) * star (p xi) ∂bohrMeasure = 0 := fun p hp ↦
    horth_span p (mem_span_bohrCharCts_of_mem_bohrCharStarSubalgebra hp)
  let gCts : C(BohrReal, ℂ) :=
    ⟨fun xi ↦ (gamma xi : ℂ), continuous_subtypeVal.comp (ContinuousMapClass.map_continuous gamma)⟩
  have hg_mem : gCts ∈ closure (bohrCharStarSubalgebra : Set C(BohrReal, ℂ)) := by
    have htop := bohrCharStarSubalgebra_topologicalClosure_eq_top
    have : gCts ∈ bohrCharStarSubalgebra.topologicalClosure := by rw [htop]; trivial
    exact this
  obtain ⟨p, hp_mem, hp_dist⟩ :=
    Metric.mem_closure_iff.mp hg_mem (1 / 2) (by norm_num)
  have hnorm_one : ‖(1 : ℂ)‖ ≤ 1 / 2 := by
    have hone : (1 : ℂ) = ∫ xi, ((gamma xi : ℂ) * star (gCts xi) -
        (gamma xi : ℂ) * star (p xi)) ∂bohrMeasure := by
      have hint1 : Integrable (fun xi : BohrReal ↦ (gamma xi : ℂ) * star (gCts xi)) bohrMeasure :=
        ((continuous_subtypeVal.comp (ContinuousMapClass.map_continuous gamma)).mul
          (continuous_star.comp gCts.continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun xi : BohrReal ↦ (gamma xi : ℂ) * star (p xi)) bohrMeasure :=
        ((continuous_subtypeVal.comp (ContinuousMapClass.map_continuous gamma)).mul
          (continuous_star.comp p.continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [integral_sub hint1 hint2, horth_alg p hp_mem, sub_zero]
      have hconst : (fun xi : BohrReal ↦ (gamma xi : ℂ) * star (gCts xi)) = fun _ ↦ (1 : ℂ) := by
        ext xi
        change (gamma xi : ℂ) * star (gamma xi : ℂ) = 1
        rw [RCLike.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num
      rw [hconst, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hone]
    have hpt_le : ∀ xi : BohrReal,
        ‖(gamma xi : ℂ) * star (gCts xi) - (gamma xi : ℂ) * star (p xi)‖ ≤ 1 / 2 := fun xi ↦ by
      rw [← mul_sub, ← star_sub, norm_mul, Circle.norm_coe, one_mul, norm_star]
      have hdist_le : ‖gCts xi - p xi‖ ≤ dist gCts p := by
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist xi
      exact hdist_le.trans hp_dist.le
    calc ‖∫ xi, ((gamma xi : ℂ) * star (gCts xi) -
            (gamma xi : ℂ) * star (p xi)) ∂bohrMeasure‖
        ≤ ∫ xi, ‖(gamma xi : ℂ) * star (gCts xi) -
            (gamma xi : ℂ) * star (p xi)‖ ∂bohrMeasure := norm_integral_le_integral_norm _
      _ ≤ ∫ _xi, (1 / 2 : ℝ) ∂bohrMeasure := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall hpt_le)
      _ = 1 / 2 := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  norm_num at hnorm_one

end Fourier
