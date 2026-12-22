module

public import PaperLib.Analysis.Distribution.CausalConvolution.Defs
public import PaperLib.Analysis.Distribution.Homogeneous.Dilation
public import TauCeti.Analysis.Distribution.Regularization

import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Causal Convolution and Smooth Regularization on $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$

This module constructs Laurent Schwartz's causal convolution `T * S` on
`Distribution.LeftSupported`, proves cutoff independence and additive left-support propagation
`dsupport (T * S).toDistribution ⊆ Ici (a + b)`, establishes compatibility with whole-line
convolution of left-supported locally integrable functions (`ofLocallyIntegrable_convolution`) and
with pairing against locally integrable right factors (`mul_ofLocallyIntegrable_right_apply`), and
proves the smooth test-function regularization identity `mul_ofTestFunction`.

## Main declarations

* `Distribution.LeftSupported.causalCutoffFun`, `Distribution.LeftSupported.convTestPartFun`,
  `Distribution.LeftSupported.convTestPartCLM`: smooth left-cutoff test-function operator
  `φ ↦ (y ↦ causalCutoffFun b y * L (T.translatePairing φ (-y)))` on `𝓓((⊤ : Opens ℝ), ℝ)`.
* `Distribution.LeftSupported.instMul`, `Distribution.LeftSupported.mul_apply_of_subset`,
  `Distribution.LeftSupported.dsupport_mul_subset_Ici`: causal convolution `T * S` on
  `LeftSupported`, cutoff-independent evaluation formula, and support bound `Ici (a + b)`.
* `Distribution.LeftSupported.mul_ofLocallyIntegrable_right_apply`,
  `Distribution.LeftSupported.ofLocallyIntegrable_convolution`: Bochner integral formula for
  `(T * ofLocallyIntegrable g hg hb) φ` and homomorphism compatibility with
  `f ⋆[mul ℂ ℂ, volume] g`.
* `Distribution.LeftSupported.reflectTestFunction`, `Distribution.LeftSupported.regularize`,
  `Distribution.LeftSupported.contDiff_regularize`,
  `Distribution.LeftSupported.regularize_eq_zero_of_lt`,
  `Distribution.LeftSupported.mul_ofTestFunction`: smooth convolution regularization
  `T.regularize ρ x = T (y ↦ ρ (x - y))` and the identity
  `T * ofTestFunction ρ = ofLocallyIntegrable (T.regularize ρ) ...`.

## References

* Ceren Özden, Arran Fernandez, *Unique axiomatisation of fractional integral operators on the
  real line*, arXiv:2608.00021 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped CompactConvergenceCLM ContDiff Convolution Distributions Topology

namespace Distribution.LeftSupported

/-! ### Smooth causal cutoffs and translated pairing test functions -/

/-- Smooth cutoff function on `ℝ` equal to `0` on `Iic (b - 2)` and `1` on `Ici (b - 1)`. -/
def causalCutoffFun (b : ℝ) (y : ℝ) : ℝ :=
  Real.smoothTransition (y - (b - 2))

/-- Definitional unfolding of `causalCutoffFun`. -/
theorem causalCutoffFun_def (b y : ℝ) :
    causalCutoffFun b y = Real.smoothTransition (y - (b - 2)) := by rfl

/-- `causalCutoffFun b` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_causalCutoffFun (b : ℝ) : ContDiff ℝ ∞ (causalCutoffFun b) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- `causalCutoffFun b y = 1` for `b - 1 ≤ y`. -/
theorem causalCutoffFun_eq_one {b y : ℝ} (hy : b - 1 ≤ y) :
    causalCutoffFun b y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `causalCutoffFun b y = 0` for `y ≤ b - 2`. -/
theorem causalCutoffFun_eq_zero {b y : ℝ} (hy : y ≤ b - 2) :
    causalCutoffFun b y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem deriv_translatePairing_neg (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    deriv (fun y : ℝ ↦ T.translatePairing φ (-y)) =
      fun y : ℝ ↦ T.translatePairing (∂_{(1 : ℝ)} φ) (-y) := by
  ext y
  have hdiff : HasFDerivAt (T.translatePairing φ) (fderiv ℝ (T.translatePairing φ) (-y)) (-y) :=
    (T.differentiableAt_translatePairing φ (mapsTo_univ _ _)).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ T.translatePairing φ (-t))
      ((fderiv ℝ (T.translatePairing φ) (-y)) (-1)) y := by
    simpa [Function.comp_def] using hdiff.comp_hasDerivAt y (hasDerivAt_neg y)
  rw [hcomp.deriv, ContinuousLinearMap.map_neg, T.fderiv_translatePairing_apply φ (mapsTo_univ _ _)]
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := -y) (mapsTo_univ _ _) φ
  have hψ : ∀ z, ψ z = φ (z - (-y)) := fun z ↦ TauCeti.translateTestFunction_apply _ _ z
  rw [Distribution.translatePairing_eq _ (φ := ψ) (fun z ↦ by simpa [sub_neg_eq_add] using hψ z),
    Distribution.lineDerivOp_apply_apply]
  let ψ' : 𝓓((⊤ : Opens ℝ), ℝ) :=
    TauCeti.translateTestFunction (h := -y) (mapsTo_univ _ _) (∂_{(1 : ℝ)} φ)
  have heq : -∂_{(1 : ℝ)} ψ = -ψ' := by
    ext z
    change -(∂_{(1 : ℝ)} ψ z) = -(ψ' z)
    rw [TestFunction.lineDerivOp_apply, TauCeti.lineDeriv_translateTestFunction,
      TauCeti.translateTestFunction_apply, ← TestFunction.lineDerivOp_apply]
  rw [heq, map_neg, neg_neg]
  exact (Distribution.translatePairing_eq T (φ := ψ') fun z ↦
    TauCeti.translateTestFunction_apply _ _ z).symm

private theorem iteratedDeriv_translatePairing_neg (T : 𝓓'((⊤ : Opens ℝ), ℂ))
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (j : ℕ) :
    iteratedDeriv j (fun y : ℝ ↦ T.translatePairing φ (-y)) =
      fun y : ℝ ↦ T.translatePairing ((LineDeriv.lineDerivOp (1 : ℝ))^[j] φ) (-y) := by
  induction j generalizing φ with
  | zero => rfl
  | succ j ih =>
    ext y
    rw [iteratedDeriv_succ', deriv_translatePairing_neg, ih, Function.iterate_succ_apply]

/-- Compact support containment for `y ↦ causalCutoffFun b y * L (T.translatePairing φ (-y))` when
`dsupport T ⊆ Ici a` and `tsupport φ ⊆ Iic M`. -/
theorem convTestPart_support_subset (T : 𝓓'((⊤ : Opens ℝ), ℂ)) {a b M : ℝ}
    (ha : dsupport T ⊆ Ici a) (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (hM : ∀ x ∈ tsupport (φ : ℝ → ℝ), x ≤ M) (L : ℂ →L[ℝ] ℝ) :
    support (fun y ↦ causalCutoffFun b y * L (T.translatePairing φ (-y))) ⊆
      Icc (b - 2) (M - a) := by
  intro y hy
  have hcut0 : causalCutoffFun b y ≠ 0 := fun h ↦ hy (by simp [h])
  have htp0 : T.translatePairing φ (-y) ≠ 0 := fun h ↦ hy (by simp [h])
  refine ⟨by by_contra hlt; exact hcut0 (causalCutoffFun_eq_zero (le_of_not_ge hlt)), ?_⟩
  by_contra hgt
  have hlt : M - a < y := lt_of_not_ge hgt
  apply htp0
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := -y) (mapsTo_univ _ _) φ
  rw [T.translatePairing_eq (φ := ψ) fun z ↦
    by rw [TauCeti.translateTestFunction_apply]]
  refine map_eq_zero_of_disjoint_dsupport T ?_
  refine Disjoint.mono_right ha (disjoint_left.mpr fun z hz hza ↦ ?_)
  have hfun : (ψ : ℝ → ℝ) = fun w ↦ φ (w - (-y)) := funext fun w ↦
    TauCeti.translateTestFunction_apply _ _ w
  rw [hfun, TauCeti.tsupport_comp_sub_right] at hz
  have hz' : z + y ∈ tsupport (φ : ℝ → ℝ) := by simpa [sub_neg_eq_add] using hz
  linarith [hM _ hz', mem_Ici.mp hza]

/-- Pointwise auxiliary function `y ↦ causalCutoffFun b y * L (T.translatePairing φ (-y))`. -/
def convTestPartFun (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (b : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (L : ℂ →L[ℝ] ℝ) (y : ℝ) : ℝ :=
  causalCutoffFun b y * L (T.translatePairing φ (-y))

/-- Definitional unfolding of `convTestPartFun`. -/
theorem convTestPartFun_def (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (b : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (L : ℂ →L[ℝ] ℝ) (y : ℝ) :
    convTestPartFun T b φ L y = causalCutoffFun b y * L (T.translatePairing φ (-y)) := by rfl

/-- `convTestPartFun T b φ L` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_convTestPartFun (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (b : ℝ)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (L : ℂ →L[ℝ] ℝ) : ContDiff ℝ ∞ (convTestPartFun T b φ L) := by
  have hcon : ContDiffOn ℝ ∞ (T.translatePairing φ) univ := by
    simpa using T.contDiffOn_translatePairing (V := (⊤ : Opens ℝ)) φ
  exact (contDiff_causalCutoffFun b).mul
    (L.contDiff.comp ((contDiffOn_univ.mp hcon).comp contDiff_neg))

private theorem translatePairing_add_left (T : 𝓓'((⊤ : Opens ℝ), ℂ))
    (φ₁ φ₂ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    T.translatePairing (φ₁ + φ₂) x = T.translatePairing φ₁ x + T.translatePairing φ₂ x := by
  let ψ₁ : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := x) (mapsTo_univ _ _) φ₁
  let ψ₂ : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := x) (mapsTo_univ _ _) φ₂
  rw [T.translatePairing_eq (φ := ψ₁ + ψ₂) fun z ↦ by
    simp [ψ₁, ψ₂, TauCeti.translateTestFunction_apply],
    T.translatePairing_eq (φ := ψ₁) fun z ↦ TauCeti.translateTestFunction_apply _ _ z,
    T.translatePairing_eq (φ := ψ₂) fun z ↦ TauCeti.translateTestFunction_apply _ _ z, map_add]

private theorem translatePairing_smul_left (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (c : ℝ)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    T.translatePairing (c • φ) x = c • T.translatePairing φ x := by
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := x) (mapsTo_univ _ _) φ
  rw [T.translatePairing_eq (φ := c • ψ) fun z ↦ by
    simp [ψ, TauCeti.translateTestFunction_apply],
    T.translatePairing_eq (φ := ψ) fun z ↦ TauCeti.translateTestFunction_apply _ _ z, map_smul]

/-- Auxiliary continuous linear map `φ ↦ (y ↦ causalCutoffFun b y * L (T.translatePairing φ (-y)))`
from `𝓓((⊤ : Opens ℝ), ℝ)` to `𝓓((⊤ : Opens ℝ), ℝ)` used to define causal convolution. -/
def convTestPartCLM (T : 𝓓'((⊤ : Opens ℝ), ℂ)) {a : ℝ} (ha : dsupport T ⊆ Ici a) (b : ℝ)
    (L : ℂ →L[ℝ] ℝ) : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) :=
  let toFun : 𝓓((⊤ : Opens ℝ), ℝ) → 𝓓((⊤ : Opens ℝ), ℝ) := fun φ ↦
    let M : ℝ := sSup ((tsupport (φ : ℝ → ℝ)) ∪ {0})
    have hKφ : IsCompact ((tsupport (φ : ℝ → ℝ)) ∪ {0}) :=
      φ.hasCompactSupport.isCompact.union isCompact_singleton
    ⟨convTestPartFun T b φ L, contDiff_convTestPartFun T b φ L,
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (convTestPart_support_subset T ha φ (fun x hx ↦ le_csSup hKφ.bddAbove (Or.inl hx)) L),
      subset_univ _⟩
  TestFunction.limitCLM ℝ toFun
    (fun K _ ↦
      let R₀ : ℝ := sSup ((K : Set ℝ) ∪ {0})
      have hKR₀ : IsCompact ((K : Set ℝ) ∪ {0}) := K.isCompact.union isCompact_singleton
      have hK_le : ∀ x ∈ (K : Set ℝ), x ≤ R₀ := fun x hx ↦
        le_csSup hKR₀.bddAbove (Or.inl hx)
      let Kout : Compacts ℝ := ⟨Icc (b - 2) (R₀ - a), isCompact_Icc⟩
      let KL : Compacts ℝ :=
        ⟨(fun p : ℝ × ℝ ↦ p.1 - p.2) '' ((K : Set ℝ) ×ˢ (Kout : Set ℝ)),
          (K.isCompact.prod Kout.isCompact).image (by fun_prop)⟩
      let P : 𝓓^{⊤}_{K}(ℝ, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{Kout}(ℝ, ℝ) :=
        { toFun f :=
            ⟨convTestPartFun T b (TestFunction.ofSupportedIn (subset_univ _) f) L,
              contDiff_convTestPartFun T b _ L,
              fun y hy ↦ by
                have hsupp := convTestPart_support_subset T ha (b := b)
                  (TestFunction.ofSupportedIn (subset_univ _) f)
                  (fun x hx ↦ hK_le x (f.tsupport_subset (by simpa using hx))) L
                exact Function.notMem_support.mp fun hmem ↦ hy (hsupp hmem)⟩
          map_add' f₁ f₂ := ContDiffMapSupportedIn.ext fun y ↦ by
            change convTestPartFun T b
                (TestFunction.ofSupportedIn (subset_univ _) (f₁ + f₂)) L y =
              convTestPartFun T b (TestFunction.ofSupportedIn (subset_univ _) f₁) L y +
                convTestPartFun T b (TestFunction.ofSupportedIn (subset_univ _) f₂) L y
            have hadd : TestFunction.ofSupportedIn (Ω := (⊤ : Opens ℝ)) (subset_univ _) (f₁ + f₂) =
                TestFunction.ofSupportedIn (subset_univ _) f₁ +
                  TestFunction.ofSupportedIn (subset_univ _) f₂ :=
              (TestFunction.ofSupportedInCLM ℝ (Ω := (⊤ : Opens ℝ)) (subset_univ _)).map_add f₁ f₂
            rw [hadd]
            simp only [convTestPartFun, translatePairing_add_left, map_add, mul_add]
          map_smul' c f := ContDiffMapSupportedIn.ext fun y ↦ by
            change convTestPartFun T b
                (TestFunction.ofSupportedIn (subset_univ _) (c • f)) L y =
              c • convTestPartFun T b (TestFunction.ofSupportedIn (subset_univ _) f) L y
            have hsmul : TestFunction.ofSupportedIn (Ω := (⊤ : Opens ℝ)) (subset_univ _) (c • f) =
                c • TestFunction.ofSupportedIn (subset_univ _) f :=
              (TestFunction.ofSupportedInCLM ℝ (Ω := (⊤ : Opens ℝ)) (subset_univ _)).map_smul c f
            rw [hsmul]
            simp only [convTestPartFun, translatePairing_smul_left, map_smul, smul_eq_mul]
            ring }
      let PCLM : 𝓓^{⊤}_{K}(ℝ, ℝ) →L[ℝ] 𝓓^{⊤}_{Kout}(ℝ, ℝ) :=
        { toLinearMap := P
          cont := by
            obtain ⟨N, C, _, hC0, hT⟩ := T.exists_norm_apply_le (K := KL) (subset_univ _)
            refine WithSeminorms.continuous_of_isBounded
              (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K)
              (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ Kout) P (.of_real fun i ↦ ?_)
            have hcut_bd : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
                ∀ y ∈ (Kout : Set ℝ), ‖iteratedFDeriv ℝ j (causalCutoffFun b) y‖ ≤ B :=
              fun j ↦ by
                obtain ⟨B, hB⟩ := Kout.isCompact.bddAbove_image
                  (((contDiff_causalCutoffFun b).continuous_iteratedFDeriv
                    (mod_cast le_top)).norm.continuousOn)
                refine ⟨max 0 B, le_max_left _ _, fun y hy ↦ ?_⟩
                exact (hB (mem_image_of_mem _ hy)).trans (le_max_right _ _)
            choose B hB0 hB using hcut_bd
            let Ctot : ℝ := ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B j * (‖L‖ * C)
            refine ⟨Finset.Iic (N + i), Ctot, fun f ↦ ?_⟩
            have hCtot : 0 ≤ Ctot := Finset.sum_nonneg fun j _ ↦
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 j)) (mul_nonneg (norm_nonneg L) hC0)
            have hsup_nn : 0 ≤ Ctot *
                ((Finset.Iic (N + i)).sup (ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K)) f :=
              mul_nonneg hCtot (apply_nonneg _ _)
            refine ((P f).seminorm_le_iff ℝ hsup_nn i).2 fun _ y hy ↦ ?_
            let φf : 𝓓((⊤ : Opens ℝ), ℝ) :=
              TestFunction.ofSupportedIn (Ω := (⊤ : Opens ℝ)) (subset_univ _) f
            have htp : ContDiff ℝ ∞ (fun t : ℝ ↦ L (T.translatePairing φf (-t))) := by
              have hcon : ContDiffOn ℝ ∞ (T.translatePairing φf) univ := by
                simpa using T.contDiffOn_translatePairing (V := (⊤ : Opens ℝ)) φf
              exact L.contDiff.comp ((contDiffOn_univ.mp hcon).comp contDiff_neg)
            have hmul : (P f : ℝ → ℝ) =
                fun t ↦ causalCutoffFun b t • L (T.translatePairing φf (-t)) :=
              funext fun _ ↦ rfl
            rw [hmul]
            refine (norm_iteratedFDeriv_smul_le (n := i)
              ((contDiff_causalCutoffFun b).of_le (mod_cast le_top))
              (htp.of_le (mod_cast le_top)) y le_rfl).trans ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hij_le : i - j ≤ i := Nat.sub_le i j
            have hL_deriv : ∀ k (g : ℝ → ℂ), ContDiff ℝ ∞ g →
                iteratedDeriv k (fun t ↦ L (g t)) y = L (iteratedDeriv k g y) := fun k g hg ↦ by
              induction k generalizing g with
              | zero => simp
              | succ k ihk =>
                rw [iteratedDeriv_succ', iteratedDeriv_succ']
                have hd : deriv (fun t ↦ L (g t)) = fun t ↦ L (deriv g t) := funext fun t ↦
                  (L.hasFDerivAt.comp_hasDerivAt t
                    ((hg.differentiable (by simp) t).hasDerivAt)).deriv
                rw [hd]
                exact ihk (deriv g) ((contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp
                  (by simpa using hg) |>.2.2)
            have h_iter :
                ‖iteratedFDeriv ℝ (i - j) (fun t ↦ L (T.translatePairing φf (-t))) y‖ ≤
                  ‖L‖ * C *
                    ((Finset.Iic (N + i)).sup (ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K)) f := by
              have hcon : ContDiff ℝ ∞ (fun t : ℝ ↦ T.translatePairing φf (-t)) := by
                have hc : ContDiffOn ℝ ∞ (T.translatePairing φf) univ := by
                  simpa using T.contDiffOn_translatePairing (V := (⊤ : Opens ℝ)) φf
                exact (contDiffOn_univ.mp hc).comp contDiff_neg
              rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hL_deriv (i - j) _ hcon]
              refine (L.le_opNorm _).trans ?_
              rw [iteratedDeriv_translatePairing_neg]
              let fj : 𝓓((⊤ : Opens ℝ), ℝ) := (LineDeriv.lineDerivOp (1 : ℝ))^[i - j] φf
              let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
                TauCeti.translateTestFunction (h := -y) (mapsTo_univ _ _) fj
              have htp_eq : T.translatePairing fj (-y) = T ψ :=
                T.translatePairing_eq (φ := ψ) fun z ↦ TauCeti.translateTestFunction_apply _ _ z
              rw [show (fun y_1 ↦ T.translatePairing ((LineDeriv.lineDerivOp (1 : ℝ))^[i - j] φf)
                (-y_1)) y = T ψ from htp_eq]
              have hsupp_fj : tsupport (fj : ℝ → ℝ) ⊆ K := by
                have hiter : ∀ k (g : 𝓓((⊤ : Opens ℝ), ℝ)),
                    tsupport (((LineDeriv.lineDerivOp (1 : ℝ))^[k] g : 𝓓((⊤ : Opens ℝ), ℝ)) :
                      ℝ → ℝ) ⊆ tsupport (g : ℝ → ℝ) := fun k g ↦ by
                  induction k generalizing g with
                  | zero => exact Subset.rfl
                  | succ k ihk =>
                    rw [Function.iterate_succ_apply]
                    exact (ihk (∂_{(1 : ℝ)} g)).trans (TestFunction.tsupport_lineDerivOp_subset g 1)
                have hcoe : tsupport (φf : ℝ → ℝ) ⊆ K := by
                  change tsupport (f : ℝ → ℝ) ⊆ K
                  exact f.tsupport_subset
                exact (hiter (i - j) φf).trans hcoe
              have hsupp_ψ : tsupport (ψ : ℝ → ℝ) ⊆ KL := by
                have hfun : (ψ : ℝ → ℝ) = fun w ↦ fj (w - (-y)) := funext fun w ↦
                  TauCeti.translateTestFunction_apply _ _ w
                rw [hfun, TauCeti.tsupport_comp_sub_right]
                intro z hz
                refine ⟨(z + y, y), ⟨hsupp_fj (by simpa [sub_neg_eq_add] using hz), hy⟩, ?_⟩
                simp
              let Mf : ℝ :=
                ((Finset.Iic (N + i)).sup (ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K)) f
              have hMf : 0 ≤ Mf := apply_nonneg _ _
              have hbound_ψ : ∀ m ≤ N, ∀ z : ℝ, ‖iteratedFDeriv ℝ m (ψ : ℝ → ℝ) z‖ ≤ Mf := by
                intro m hm z
                rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
                have hψ_fun : (ψ : ℝ → ℝ) = fun w ↦ (fj : ℝ → ℝ) (w + y) := funext fun w ↦ by
                  simp [ψ, TauCeti.translateTestFunction_apply, sub_neg_eq_add]
                have hψm : iteratedDeriv m (ψ : ℝ → ℝ) z =
                    iteratedDeriv (m + (i - j)) (f : ℝ → ℝ) (z + y) := by
                  rw [hψ_fun, iteratedDeriv_comp_add_const]
                  have heq : (fj : ℝ → ℝ) = iteratedDeriv (i - j) (f : ℝ → ℝ) := by
                    change ⇑((LineDeriv.lineDerivOp (1 : ℝ))^[i - j] φf) =
                      iteratedDeriv (i - j) (f : ℝ → ℝ)
                    rw [TestFunction.coe_iterate_lineDerivOp_one, ← iteratedDeriv_eq_iterate]
                    rfl
                  rw [heq, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
                    iteratedDeriv_eq_iterate, Function.iterate_add_apply]
                rw [hψm, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
                have hmj : m + (i - j) ≤ N + i := add_le_add hm hij_le
                exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ
                  (by simp : ((m + (i - j) : ℕ) : ℕ∞) ≤ ⊤)).trans
                  (Seminorm.le_def.mp (Finset.le_sup (Finset.mem_Iic.mpr hmj)) f)
              calc ‖L‖ * ‖T ψ‖ ≤ ‖L‖ * (C * Mf) :=
                    mul_le_mul_of_nonneg_left (hT ψ hsupp_ψ Mf hMf hbound_ψ) (norm_nonneg L)
                _ = ‖L‖ * C * Mf := by ring
            have h1 : ‖iteratedFDeriv ℝ j (causalCutoffFun b) y‖ ≤ B j := hB j y hy
            calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (causalCutoffFun b) y‖ *
                  ‖iteratedFDeriv ℝ (i - j) (fun t ↦ L (T.translatePairing φf (-t))) y‖
                ≤ (i.choose j : ℝ) * B j * (‖L‖ * C *
                    ((Finset.Iic (N + i)).sup (ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K)) f) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h_iter
                    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB0 j))
              _ = ((i.choose j : ℝ) * B j * (‖L‖ * C)) *
                    ((Finset.Iic (N + i)).sup (ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K)) f := by
                  ring }
      (TestFunction.ofSupportedInCLM ℝ (K := Kout) (subset_univ _)).comp PCLM)
    (fun _ _ _ ↦ by
      ext y
      change causalCutoffFun b y * L (T.translatePairing _ (-y)) =
        causalCutoffFun b y * L (T.translatePairing _ (-y))
      rfl)

/-- Coercion characterization of `convTestPartCLM` via `convTestPartFun`. -/
theorem convTestPartCLM_def (T : 𝓓'((⊤ : Opens ℝ), ℂ)) {a : ℝ} (ha : dsupport T ⊆ Ici a)
    (b : ℝ) (L : ℂ →L[ℝ] ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ⇑(convTestPartCLM T ha b L φ) = convTestPartFun T b φ L := by
  unfold convTestPartCLM
  simp only [TestFunction.limitCLM_apply]
  rfl

@[simp, grind =]
theorem convTestPartCLM_apply (T : 𝓓'((⊤ : Opens ℝ), ℂ)) {a : ℝ} (ha : dsupport T ⊆ Ici a)
    (b : ℝ) (L : ℂ →L[ℝ] ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (y : ℝ) :
    convTestPartCLM T ha b L φ y = causalCutoffFun b y * L (T.translatePairing φ (-y)) := by
  rw [convTestPartCLM_def, convTestPartFun_def]

/-! ### Causal convolution `T * S` on `LeftSupported` -/

private theorem convEval_independent (T S : 𝓓'((⊤ : Opens ℝ), ℂ))
    {a₁ a₂ b₀ b₁ b₂ : ℝ} (ha₁ : dsupport T ⊆ Ici a₁) (ha₂ : dsupport T ⊆ Ici a₂)
    (hb : dsupport S ⊆ Ici b₀) (hb₁ : b₁ - 1 < b₀) (hb₂ : b₂ - 1 < b₀)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    S (convTestPartCLM T ha₁ b₁ Complex.reCLM φ) +
        Complex.I * S (convTestPartCLM T ha₁ b₁ Complex.imCLM φ) =
      S (convTestPartCLM T ha₂ b₂ Complex.reCLM φ) +
        Complex.I * S (convTestPartCLM T ha₂ b₂ Complex.imCLM φ) := by
  have heq : ∀ L : ℂ →L[ℝ] ℝ,
      S (convTestPartCLM T ha₁ b₁ L φ) = S (convTestPartCLM T ha₂ b₂ L φ) := by
    intro L
    refine map_eq_map_of_eventuallyEq S ?_
    have hU : Ioi (max (b₁ - 1) (b₂ - 1)) ∈ 𝓝ˢ (dsupport S) :=
      IsOpen.mem_nhdsSet isOpen_Ioi |>.2 fun y hy ↦ by
        have hyb : b₀ ≤ y := mem_Ici.mp (hb hy)
        exact mem_Ioi.mpr (lt_of_lt_of_le (max_lt hb₁ hb₂) hyb)
    filter_upwards [hU] with y hy
    have h1 : b₁ - 1 ≤ y := le_of_lt (lt_of_le_of_lt (le_max_left _ _) (mem_Ioi.mp hy))
    have h2 : b₂ - 1 ≤ y := le_of_lt (lt_of_le_of_lt (le_max_right _ _) (mem_Ioi.mp hy))
    simp [convTestPartCLM_apply, causalCutoffFun_eq_one h1, causalCutoffFun_eq_one h2]
  rw [heq Complex.reCLM, heq Complex.imCLM]

private theorem dsupport_convEval_subset_Ici (T S : 𝓓'((⊤ : Opens ℝ), ℂ)) {a b₀ b : ℝ}
    (ha : dsupport T ⊆ Ici a) (hb₀ : dsupport S ⊆ Ici b₀) (hb : b - 1 < b₀) :
    dsupport
      ((convTestPartCLM T ha b Complex.reCLM).precompCompactConvergenceCLM ℂ S +
        Complex.I • ((convTestPartCLM T ha b Complex.imCLM).precompCompactConvergenceCLM ℂ S)) ⊆
      Ici (a + b₀) := by
  rw [← compl_Iio (a := a + b₀), subset_compl_iff_disjoint_left,
    ← isVanishingOn_iff_disjoint_dsupport _ isOpen_Iio]
  intro φ hφ
  have hε : ∃ ε : ℝ, 0 < ε ∧ tsupport (φ : ℝ → ℝ) ⊆ Iio (a + b₀ - ε) := by
    rcases (tsupport (φ : ℝ → ℝ)).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, by simp [hemp]⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := φ.hasCompactSupport.isCompact.exists_isMaxOn hne continuousOn_id
      have hlt : x₀ < a + b₀ := hφ hx₀
      refine ⟨(a + b₀ - x₀) / 2, by linarith, fun x hx ↦ ?_⟩
      have hxle : x ≤ x₀ := hmax hx
      exact mem_Iio.mpr (by linarith)
  obtain ⟨ε, hεpos, hφε⟩ := hε
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδpos : 0 < δ := lt_min (by norm_num) (half_pos hεpos)
  let b' : ℝ := b₀ + 1 - δ
  have h_ind := convEval_independent T S ha ha hb₀ (b₁ := b) (b₂ := b') hb (by linarith [hδpos]) φ
  change S (convTestPartCLM T ha b Complex.reCLM φ) +
    Complex.I * S (convTestPartCLM T ha b Complex.imCLM φ) = 0
  rw [h_ind]
  have hzero : ∀ L : ℂ →L[ℝ] ℝ, S (convTestPartCLM T ha b' L φ) = 0 := by
    intro L
    refine map_eq_zero_of_disjoint_dsupport S ?_
    refine Disjoint.mono_right hb₀ (disjoint_left.mpr fun y hy hyb ↦ ?_)
    have hy_tsupp : y ∈ tsupport (convTestPartCLM T ha b' L φ : ℝ → ℝ) := hy
    have hsub : tsupport (convTestPartCLM T ha b' L φ : ℝ → ℝ) ⊆
        tsupport (fun z ↦ T.translatePairing φ (-z)) := by
      refine closure_mono fun z hz h0 ↦ hz ?_
      simp [convTestPartCLM_apply, h0]
    have hzt : ∀ z ∈ Ioi (b' - 1), T.translatePairing φ (-z) = 0 := by
      intro z hz
      let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := -z) (mapsTo_univ _ _) φ
      rw [T.translatePairing_eq (φ := ψ) fun w ↦ TauCeti.translateTestFunction_apply _ _ w]
      refine map_eq_zero_of_disjoint_dsupport T ?_
      refine Disjoint.mono_right ha (disjoint_left.mpr fun w hw hwa ↦ ?_)
      have hfun : (ψ : ℝ → ℝ) = fun u ↦ φ (u - (-z)) := funext fun u ↦
        TauCeti.translateTestFunction_apply _ _ u
      rw [hfun, TauCeti.tsupport_comp_sub_right] at hw
      have hwφ : w + z < a + b₀ - ε := hφε (by simpa [sub_neg_eq_add] using hw)
      have hwa' : a ≤ w := mem_Ici.mp hwa
      have hzb' : b₀ - δ < z := by
        have hz' : b' - 1 < z := mem_Ioi.mp hz
        dsimp [b'] at hz'
        linarith
      have hδle : δ ≤ ε / 2 := min_le_right _ _
      linarith
    have hy_open : y ∈ Ioi (b' - 1) := by
      have hyb' : b₀ ≤ y := mem_Ici.mp hyb
      refine mem_Ioi.mpr ?_
      dsimp [b']
      linarith
    exact notMem_tsupport_iff_eventuallyEq.mpr
      ((isOpen_Ioi.eventually_mem hy_open).mono fun z hz ↦ hzt z hz) (hsub hy_tsupp)
  rw [hzero Complex.reCLM, hzero Complex.imCLM, mul_zero, add_zero]

/-- Causal convolution `T * S` on `LeftSupported`. -/
instance instMul : Mul LeftSupported where
  mul T S :=
    let a := T.exists_dsupport_subset_Ici.choose
    let ha := T.exists_dsupport_subset_Ici.choose_spec
    let b := S.exists_dsupport_subset_Ici.choose
    let hb := S.exists_dsupport_subset_Ici.choose_spec
    { toDistribution :=
        (convTestPartCLM T.toDistribution ha b Complex.reCLM).precompCompactConvergenceCLM ℂ
            S.toDistribution +
          Complex.I •
            ((convTestPartCLM T.toDistribution ha b Complex.imCLM).precompCompactConvergenceCLM ℂ
              S.toDistribution)
      exists_dsupport_subset_Ici := by
        exact ⟨a + b,
          dsupport_convEval_subset_Ici T.toDistribution S.toDistribution ha hb (by linarith)⟩ }

/-- Cutoff-shifted evaluation formula for causal convolution `(T * S) φ` whenever
`dsupport T ⊆ Ici a`, `dsupport S ⊆ Ici b₀`, and `b - 1 < b₀`. -/
theorem mul_apply_of_lt {T S : LeftSupported} {a b₀ b : ℝ}
    (ha : dsupport T.toDistribution ⊆ Ici a) (hb₀ : dsupport S.toDistribution ⊆ Ici b₀)
    (hb : b - 1 < b₀) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (T * S) φ =
      S.toDistribution (convTestPartCLM T.toDistribution ha b Complex.reCLM φ) +
        Complex.I * S.toDistribution (convTestPartCLM T.toDistribution ha b Complex.imCLM φ) := by
  let b_def := S.exists_dsupport_subset_Ici.choose
  let hb_def := S.exists_dsupport_subset_Ici.choose_spec
  let b_max := max b₀ b_def
  have hb_max : dsupport S.toDistribution ⊆ Ici b_max := fun y hy ↦
    mem_Ici.mpr (max_le (mem_Ici.mp (hb₀ hy)) (mem_Ici.mp (hb_def hy)))
  change S.toDistribution (convTestPartCLM T.toDistribution _ b_def Complex.reCLM φ) +
      Complex.I * S.toDistribution (convTestPartCLM T.toDistribution _ b_def Complex.imCLM φ) = _
  exact convEval_independent T.toDistribution S.toDistribution
    T.exists_dsupport_subset_Ici.choose_spec ha hb_max
    (lt_of_lt_of_le (by linarith) (le_max_right b₀ b_def))
    (lt_of_lt_of_le hb (le_max_left b₀ b_def)) φ

/-- Explicit evaluation formula for causal convolution `(T * S) φ` using any left support bounds
`dsupport T ⊆ Ici a` and `dsupport S ⊆ Ici b`. -/
theorem mul_apply_of_subset {T S : LeftSupported} {a b : ℝ}
    (ha : dsupport T.toDistribution ⊆ Ici a) (hb : dsupport S.toDistribution ⊆ Ici b)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (T * S) φ =
      S.toDistribution (convTestPartCLM T.toDistribution ha b Complex.reCLM φ) +
        Complex.I * S.toDistribution (convTestPartCLM T.toDistribution ha b Complex.imCLM φ) :=
  mul_apply_of_lt ha hb (by linarith) φ

/-- Support bound for causal convolution: if `dsupport T ⊆ Ici a` and `dsupport S ⊆ Ici b`,
then `dsupport (T * S) ⊆ Ici (a + b)`. -/
theorem dsupport_mul_subset_Ici {T S : LeftSupported} {a b : ℝ}
    (ha : dsupport T.toDistribution ⊆ Ici a) (hb : dsupport S.toDistribution ⊆ Ici b) :
    dsupport (T * S).toDistribution ⊆ Ici (a + b) := by
  have heq : (T * S).toDistribution =
      (convTestPartCLM T.toDistribution ha b Complex.reCLM).precompCompactConvergenceCLM ℂ
        S.toDistribution +
      Complex.I •
        ((convTestPartCLM T.toDistribution ha b Complex.imCLM).precompCompactConvergenceCLM
          ℂ S.toDistribution) := by
    ext φ
    exact mul_apply_of_subset ha hb φ
  rw [heq]
  exact dsupport_convEval_subset_Ici T.toDistribution S.toDistribution ha hb (by linarith)

/-! ### Compatibility with locally integrable functions and smooth regularizations -/

/-- Pairing of `T * ofLocallyIntegrable g hg hb` with a test function `φ` as the Bochner integral
`∫ y, T.toDistribution.translatePairing φ (-y) * g y`. -/
theorem mul_ofLocallyIntegrable_right_apply (T : LeftSupported) {g : ℝ → ℂ}
    (hg : LocallyIntegrable g volume) (hb : ∃ b : ℝ, g =ᵐ[volume.restrict (Iio b)] 0)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (T * ofLocallyIntegrable g hg hb) φ =
      ∫ y, T.toDistribution.translatePairing φ (-y) * g y := by
  obtain ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
  obtain ⟨b, hb₀⟩ := hb
  have hsb : dsupport (ofLocallyIntegrable g hg ⟨b, hb₀⟩).toDistribution ⊆ Ici b :=
    dsupport_ofLocallyIntegrable_subset_Ici hg ⟨b, hb₀⟩ hb₀
  rw [mul_apply_of_subset ha hsb φ]
  have hgu : LocallyIntegrableOn g ((⊤ : Opens ℝ) : Set ℝ) volume := hg.locallyIntegrableOn univ
  rw [ofLocallyIntegrable_def, Distribution.ofFun_apply hgu, Distribution.ofFun_apply hgu]
  have hint : ∀ L : ℂ →L[ℝ] ℝ,
      Integrable (fun y ↦ convTestPartCLM T.toDistribution ha b L φ y • g y) volume := fun L ↦
    (convTestPartCLM T.toDistribution ha b L φ).integrable_smul hgu
  rw [← integral_const_mul, ← integral_add (hint Complex.reCLM) ((hint Complex.imCLM).const_mul _)]
  refine integral_congr_ae ?_
  have hb' : ∀ᵐ y ∂volume, y < b → g y = 0 := by
    simpa [EventuallyEq, mem_Iio] using (ae_restrict_iff' measurableSet_Iio).mp hb₀
  filter_upwards [hb'] with y hyb
  by_cases hlt : y < b
  · simp [hyb hlt]
  · have hyb' : b - 1 ≤ y := by linarith [not_lt.mp hlt]
    simp only [convTestPartCLM_apply, causalCutoffFun_eq_one hyb', one_mul, Complex.real_smul,
      Complex.reCLM_apply, Complex.imCLM_apply]
    have hreim : ((T.toDistribution.translatePairing φ (-y)).re : ℂ) +
        Complex.I * (T.toDistribution.translatePairing φ (-y)).im =
        T.toDistribution.translatePairing φ (-y) := by
      rw [mul_comm Complex.I _]
      exact Complex.re_add_im _
    calc ((T.toDistribution.translatePairing φ (-y)).re : ℂ) * g y +
          Complex.I * (((T.toDistribution.translatePairing φ (-y)).im : ℂ) * g y)
        = (((T.toDistribution.translatePairing φ (-y)).re : ℂ) +
            Complex.I * (T.toDistribution.translatePairing φ (-y)).im) * g y := by ring
      _ = T.toDistribution.translatePairing φ (-y) * g y := by rw [hreim]

/-- Compatibility of causal convolution with convolution of left-supported locally integrable
functions. -/
theorem ofLocallyIntegrable_convolution {f g : ℝ → ℂ} {a b : ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (ha : f =ᵐ[volume.restrict (Iio a)] 0) (hb : g =ᵐ[volume.restrict (Iio b)] 0) :
    ofLocallyIntegrable (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g)
        (locallyIntegrable_convolution_of_ae_eq_zero_Iio hf hg ha hb)
        ⟨a + b, ae_eq_zero_convolution_of_ae_eq_zero_Iio ha hb⟩ =
      ofLocallyIntegrable f hf ⟨a, ha⟩ * ofLocallyIntegrable g hg ⟨b, hb⟩ := by
  ext φ
  rw [ofLocallyIntegrable_apply, mul_ofLocallyIntegrable_right_apply]
  have ha' : ∀ᵐ t ∂volume, t < a → f t = 0 := by
    simpa [EventuallyEq, mem_Iio] using (ae_restrict_iff' measurableSet_Iio).mp ha
  have hb' : ∀ᵐ t ∂volume, t < b → g t = 0 := by
    simpa [EventuallyEq, mem_Iio] using (ae_restrict_iff' measurableSet_Iio).mp hb
  have htp : ∀ y : ℝ,
      (ofLocallyIntegrable f hf ⟨a, ha⟩).toDistribution.translatePairing φ (-y) =
        ∫ x, (φ (x + y) : ℂ) * f x := fun y ↦ by
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := -y) (mapsTo_univ _ _) φ
    rw [Distribution.translatePairing_eq _ (φ := ψ) fun z ↦
      TauCeti.translateTestFunction_apply _ _ z, toDistribution_apply, ofLocallyIntegrable_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [ψ, TauCeti.translateTestFunction_apply, sub_neg_eq_add]
  simp_rw [htp]
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max 0 R₀
  have hφ_le : ∀ x ∈ tsupport (φ : ℝ → ℝ), |x| ≤ M := fun x hx ↦ by
    have hn : ‖x‖ ≤ R₀ := by simpa [Real.norm_eq_abs, dist_zero_right] using hR₀ hx
    exact hn.trans (le_max_right _ _)
  have hφ_eq_zero : ∀ {x : ℝ}, M < |x| → φ x = 0 := fun hgt ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ not_le_of_gt hgt (hφ_le _ hm)
  let Kx : Set ℝ := Icc a (M - b)
  let Ky : Set ℝ := Icc b (M - a)
  have hKx_int : IntegrableOn f Kx volume := hf.integrableOn_isCompact isCompact_Icc
  have hKy_int : IntegrableOn g Ky volume := hg.integrableOn_isCompact isCompact_Icc
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (φ (p.1 + p.2) : ℂ) * (f p.1 * g p.2))
      (volume.prod volume) := by
    obtain ⟨Cφ, hCφ⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    have hfK : Integrable (Kx.indicator f) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hKx_int
    have hgK : Integrable (Ky.indicator g) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hKy_int
    have hprodK : Integrable (fun p : ℝ × ℝ ↦ (φ (p.1 + p.2) : ℂ) *
        (Kx.indicator f p.1 * Ky.indicator g p.2)) (volume.prod volume) := by
      have hmul : Integrable (fun p : ℝ × ℝ ↦ Kx.indicator f p.1 * Ky.indicator g p.2)
          (volume.prod volume) := hfK.mul_prod hgK
      refine hmul.bdd_mul (c := Cφ) ?_ (ae_of_all _ fun p ↦ ?_)
      · exact (Complex.ofRealCLM.continuous.comp
          (φ.contDiff.continuous.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
      · simpa [Real.norm_eq_abs] using hCφ (p.1 + p.2)
    refine hprodK.congr ?_
    have ha'' : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 < a → f p.1 = 0 :=
      (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae ha'
    have hb'' : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 < b → g p.2 = 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hb'
    filter_upwards [ha'', hb''] with ⟨x, y⟩ hx hy
    by_cases hxy : |x + y| ≤ M
    · by_cases hxa : x < a
      · simp [hx hxa]
      · by_cases hyb : y < b
        · simp [hy hyb]
        · have hxK : x ∈ Kx := ⟨not_lt.mp hxa, by linarith [(abs_le.mp hxy).2, not_lt.mp hyb]⟩
          have hyK : y ∈ Ky := ⟨not_lt.mp hyb, by linarith [(abs_le.mp hxy).2, not_lt.mp hxa]⟩
          simp [Kx, Ky, hxK, hyK]
    · simp [hφ_eq_zero (lt_of_not_ge hxy)]
  have h_lhs : (∫ x, (φ x : ℂ) * (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x) =
      ∫ p : ℝ × ℝ, (φ (p.1 + p.2) : ℂ) * (f p.1 * g p.2) ∂(volume.prod volume) := by
    calc ∫ x, (φ x : ℂ) * (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x
        = ∫ x, ∫ t, (φ x : ℂ) * (f t * g (x - t)) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          change (φ x : ℂ) * (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x = _
          rw [convolution_def, ← integral_const_mul]
          rfl
      _ = ∫ t, ∫ x, (φ x : ℂ) * (f t * g (x - t)) := by
          have hswap : Integrable (fun p : ℝ × ℝ ↦ (φ p.1 : ℂ) * (f p.2 * g (p.1 - p.2)))
              (volume.prod volume) := by
            have h_eq : (fun p : ℝ × ℝ ↦ (φ p.1 : ℂ) * (f p.2 * g (p.1 - p.2))) =
                (fun q : ℝ × ℝ ↦ (φ (q.2 + q.1) : ℂ) * (f q.2 * g q.1)) ∘
                  (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2)) := by
              ext ⟨x, t⟩
              simp [add_comm]
            have hprod_swap : Integrable (fun q : ℝ × ℝ ↦ (φ (q.2 + q.1) : ℂ) * (f q.2 * g q.1))
                (volume.prod volume) :=
              (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
                (ν := (volume : Measure ℝ))).integrable_comp_emb
                MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hprod
                |>.congr (ae_of_all _ fun ⟨y, x⟩ ↦ by simp [add_comm])
            rw [h_eq]
            exact (measurePreserving_sub_prod (volume : Measure ℝ)
              (volume : Measure ℝ)).integrable_comp_of_integrable hprod_swap
          exact integral_integral_swap hswap
      _ = ∫ t, ∫ y, (φ (t + y) : ℂ) * (f t * g y) := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          have hsub := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
            (fun x : ℝ ↦ (φ x : ℂ) * (f t * g (x - t))) (-t)
          simpa [sub_neg_eq_add, add_comm] using hsub.symm
      _ = ∫ p : ℝ × ℝ, (φ (p.1 + p.2) : ℂ) * (f p.1 * g p.2) ∂(volume.prod volume) :=
          (integral_prod _ hprod).symm
  have h_rhs : (∫ y, (∫ x, (φ (x + y) : ℂ) * f x) * g y) =
      ∫ p : ℝ × ℝ, (φ (p.1 + p.2) : ℂ) * (f p.1 * g p.2) ∂(volume.prod volume) := by
    calc ∫ y, (∫ x, (φ (x + y) : ℂ) * f x) * g y
        = ∫ y, ∫ x, (φ (x + y) : ℂ) * (f x * g y) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          change (∫ x, (φ (x + y) : ℂ) * f x) * g y = _
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      _ = ∫ p : ℝ × ℝ, (φ (p.1 + p.2) : ℂ) * (f p.1 * g p.2) ∂(volume.prod volume) :=
          (integral_prod_symm _ hprod).symm
  rw [h_lhs, h_rhs]

/-- Reflected test function `y ↦ ρ (-y)` on `ℝ`. -/
def reflectTestFunction (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  TestFunction.reflectCLM (hΩ := by intro _ _; exact Opens.mem_top _) ρ

/-- Definitional unfolding of `reflectTestFunction`. -/
theorem reflectTestFunction_def (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    reflectTestFunction ρ =
      TestFunction.reflectCLM (hΩ := by intro _ _; exact Opens.mem_top _) ρ := by rfl

@[simp, grind =]
theorem reflectTestFunction_apply (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) (y : ℝ) :
    reflectTestFunction ρ y = ρ (-y) := by
  rw [reflectTestFunction_def, TestFunction.reflectCLM_apply]

@[simp]
theorem reflectTestFunction_reflectTestFunction (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    reflectTestFunction (reflectTestFunction ρ) = ρ := by
  ext y; simp

/-- Smooth regularization `T.regularize ρ x = T.toDistribution.translatePairing
(reflectTestFunction ρ) x = T (y ↦ ρ (x - y))` of a left-supported distribution `T` by a real test
function `ρ`. -/
def regularize (T : LeftSupported) (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) : ℂ :=
  T.toDistribution.translatePairing (reflectTestFunction ρ) x

/-- Definitional unfolding of `LeftSupported.regularize`. -/
theorem regularize_def (T : LeftSupported) (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    T.regularize ρ = T.toDistribution.translatePairing (reflectTestFunction ρ) := by rfl

@[simp, grind =]
theorem regularize_apply (T : LeftSupported) (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    T.regularize ρ x = T.toDistribution.translatePairing (reflectTestFunction ρ) x := by rfl

/-- Regularization at `0` evaluates `T` on the reflected test function:
`T.regularize (reflectTestFunction φ) 0 = T φ`. -/
theorem regularize_reflectTestFunction_zero (T : LeftSupported) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    T.regularize (reflectTestFunction φ) 0 = T φ := by
  rw [regularize_apply, reflectTestFunction_reflectTestFunction]
  exact T.toDistribution.translatePairing_eq (φ := φ) fun y ↦ by simp

/-- Regularization of `T` by `ρ` is `C^∞`. -/
theorem contDiff_regularize (T : LeftSupported) (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ContDiff ℝ ∞ (T.regularize ρ) := by
  have hcon : ContDiffOn ℝ ∞ (T.toDistribution.translatePairing (reflectTestFunction ρ)) univ := by
    simpa using T.toDistribution.contDiffOn_translatePairing (V := (⊤ : Opens ℝ))
      (reflectTestFunction ρ)
  exact contDiffOn_univ.mp hcon

/-- Regularization of `T` by `ρ` vanishes to the left of `a + c` when `dsupport T ⊆ Ici a`
and `tsupport ρ ⊆ Ici c`. -/
theorem regularize_eq_zero_of_lt {T : LeftSupported} {ρ : 𝓓((⊤ : Opens ℝ), ℝ)} {a c x : ℝ}
    (hT : dsupport T.toDistribution ⊆ Ici a) (hρ : tsupport (ρ : ℝ → ℝ) ⊆ Ici c)
    (hx : x < a + c) : T.regularize ρ x = 0 := by
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    TauCeti.translateTestFunction (h := x) (mapsTo_univ _ _) (reflectTestFunction ρ)
  rw [regularize_apply, T.toDistribution.translatePairing_eq (φ := ψ) fun z ↦
    TauCeti.translateTestFunction_apply _ _ z]
  refine map_eq_zero_of_disjoint_dsupport T.toDistribution ?_
  refine Disjoint.mono_right hT (disjoint_left.mpr fun z hz hza ↦ ?_)
  have hfun : (ψ : ℝ → ℝ) = fun w ↦ (reflectTestFunction ρ) (w - x) := funext fun w ↦
    TauCeti.translateTestFunction_apply _ _ w
  rw [hfun, TauCeti.tsupport_comp_sub_right] at hz
  have hcoe : (reflectTestFunction ρ : ℝ → ℝ) = (ρ : ℝ → ℝ) ∘ Homeomorph.neg ℝ := by
    ext u; simp
  have hz' : z - x ∈ tsupport ((ρ : ℝ → ℝ) ∘ Homeomorph.neg ℝ) := by simpa [hcoe] using hz
  rw [tsupport_comp_eq_preimage] at hz'
  have hzc : c ≤ x - z := by simpa [neg_sub] using mem_Ici.mp (hρ hz')
  linarith [mem_Ici.mp hza]

/-- Pairing of `T * ofTestFunction ρ` with a test function `φ` as the Bochner integral
`∫ y, T.toDistribution.translatePairing φ (-y) * (ρ y : ℂ)`. -/
theorem mul_ofTestFunction_right_apply (T : LeftSupported) (ρ φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (T * ofTestFunction ρ) φ =
      ∫ y, T.toDistribution.translatePairing φ (-y) * (ρ y : ℂ) := by
  have hloc : LocallyIntegrable (fun y ↦ (ρ y : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp ρ.contDiff.continuous).locallyIntegrable
  obtain ⟨c, hc⟩ := ρ.hasCompactSupport.isCompact.bddBelow
  have hρc : (fun y ↦ (ρ y : ℂ)) =ᵐ[volume.restrict (Iio c)] 0 :=
    ae_restrict_of_forall_mem measurableSet_Iio fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ not_le_of_gt hy (hc hm)]
  have heq : ofTestFunction ρ = ofLocallyIntegrable (fun y ↦ (ρ y : ℂ)) hloc ⟨c, hρc⟩ :=
    toDistribution_injective ((ofTestFunction_def ρ).trans (ofLocallyIntegrable_def _ _ _).symm)
  rw [heq, mul_ofLocallyIntegrable_right_apply]

/-- **Regularization identity**: convolving `T` with `ofTestFunction ρ` yields the regular
distribution represented by the smooth left-supported function `x ↦ T.regularize ρ x`. -/
theorem mul_ofTestFunction (T : LeftSupported) (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    T * ofTestFunction ρ =
      ofLocallyIntegrable (T.regularize ρ) (T.contDiff_regularize ρ).continuous.locallyIntegrable
        (by
          obtain ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
          obtain ⟨c, hc⟩ := ρ.hasCompactSupport.isCompact.bddBelow
          refine ⟨a + c, ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ ?_⟩
          exact T.regularize_eq_zero_of_lt ha (fun z hz ↦ mem_Ici.mpr (hc hz)) hx) := by
  ext φ
  rw [ofLocallyIntegrable_apply, mul_ofTestFunction_right_apply]
  have hrhs_eq :
      (∫ x : ℝ, (φ x : ℂ) * T.regularize ρ x) =
        ∫ x : ℝ, φ x • T.toDistribution.translatePairing (reflectTestFunction ρ) x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [regularize_apply, Complex.real_smul])
  have hlhs_eq :
      (∫ y : ℝ, T.toDistribution.translatePairing φ (-y) * (ρ y : ℂ)) =
        ∫ y : ℝ, ρ y • T.toDistribution.translatePairing φ (-y) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [Complex.real_smul, mul_comm])
  rw [hrhs_eq, hlhs_eq]
  let ρ' : 𝓓((⊤ : Opens ℝ), ℝ) := reflectTestFunction ρ
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨(φ : ℝ → ℝ) ⋆[lsmul ℝ ℝ, volume] (ρ' : ℝ → ℝ),
      ρ'.hasCompactSupport.contDiff_convolution_right _ φ.contDiff.continuous.locallyIntegrable
        ρ'.contDiff,
      φ.hasCompactSupport.convolution _ ρ'.hasCompactSupport,
      subset_univ _⟩
  have h1 := Distribution.apply_eq_integral_smul_translatePairing T.toDistribution ρ'
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    φ.hasCompactSupport (fun _ _ _ _ ↦ Opens.mem_top _) (ψ := ψ) rfl
  have h2 := Distribution.apply_eq_integral_smul_translatePairing T.toDistribution φ
    (ρ'.contDiff.continuous.integrable_of_hasCompactSupport ρ'.hasCompactSupport)
    ρ'.hasCompactSupport (fun _ _ _ _ ↦ Opens.mem_top _) (ψ := ψ) (by
      ext x
      change (φ ⋆[lsmul ℝ ℝ, volume] ρ') x = (ρ' ⋆[lsmul ℝ ℝ, volume] φ) x
      rw [convolution_lsmul_swap (μ := volume), convolution_def]
      exact integral_congr_ae (ae_of_all _ fun t ↦ mul_comm (φ (x - t)) (ρ' t)))
  rw [← h1, h2]
  have hneg := integral_neg_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ ↦ ρ y • T.toDistribution.translatePairing φ (-y))
  rw [← hneg]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp [ρ']

end Distribution.LeftSupported

end
