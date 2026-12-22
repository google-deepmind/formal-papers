module

public import PaperLib.Analysis.Microlocal.SingularSupport
public import TauCeti.Analysis.Distribution.LineDeriv
public import TauCeti.Analysis.Distribution.WaveFrontSet.LineDeriv

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Differential Microlocality, Characteristic Sets, and Constant-Coefficient Elliptic Regularity

Localized Fourier derivative expansions along directional and iterated directional derivatives,
microlocality and pseudolocality of variable-coefficient linear partial differential operators on
`𝓓'(Ω, ℂ)`, characteristic sets and ellipticity of constant-coefficient differential operators of
arbitrary formal order, and Hörmander's microlocal elliptic regularity theorem
`WF(T) ⊆ WF(P(D) T) ∪ Char_m(P, Ω)` together with Laplacian ellipticity and planar characteristic
sharpness witnesses.

## Main declarations

* `Distribution.exists_localFourier_iteratedLineDerivOp`:
  iterated localized Fourier derivative expansion.
* `Distribution.IsMicrolocallySmoothAt.smulLeftOnCLM`,
  `Distribution.waveFrontSet_smulLeftOnCLM_subset`,
  `Distribution.waveFrontSet_sum_smulLeftOnCLM_iteratedLineDerivOp_subset`,
  `Distribution.lineDerivOp_apply_eq_integral_fderiv`,
  `Distribution.singularSupport_lineDerivOp_subset`,
  `Distribution.singularSupport_iteratedLineDerivOp_subset`,
  `Distribution.singularSupport_sum_smulLeftOnCLM_iteratedLineDerivOp_subset`:
  microlocality and pseudolocality of linear partial differential operators.
* `Distribution.constDiffOp`, `Distribution.constDiffSymbol`,
  `Distribution.constDiffPrincipalSymbol`, `Distribution.continuous_constDiffPrincipalSymbol`,
  `Distribution.constDiffPrincipalSymbol_smul`, `Distribution.constDiffCharSet`,
  `Distribution.smul_mem_constDiffCharSet_iff`, `Distribution.isOpen_diff_constDiffCharSet`,
  `Distribution.IsConstDiffElliptic`: constant-coefficient differential operators, principal
  symbols, conic/topological characteristic set properties, and ellipticity.
* `Distribution.waveFrontSet_subset_constDiffOp_union_charSet`,
  `Distribution.waveFrontSet_constDiffOp_eq`, `Distribution.singularSupport_constDiffOp_eq`,
  `Distribution.exists_contDiffOn_apply_eq_integral_of_constDiffOp`:
  Hörmander's microlocal elliptic regularity and hypoellipticity theorems.
* `Distribution.constDiffPrincipalSymbol_laplacian`, `Distribution.isConstDiffElliptic_laplacian`,
  `Distribution.waveFrontSet_laplacian_delta`, `Distribution.constDiffCharSet_lineDeriv_e0`,
  `Distribution.constDiffCharSet_lineDeriv_e0_nonempty`,
  `Distribution.not_isConstDiffElliptic_lineDeriv_e0`, `Distribution.lineDeriv_e0_surface_eq_zero`,
  `Distribution.waveFrontSet_lineDeriv_e0_surface_eq_empty`, `Distribution.waveFrontSet_surface_e0`,
  `Distribution.waveFrontSet_surface_e0_nonempty`: Laplacian and characteristic sharpness witnesses.
-/
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction LineDeriv
open scoped Distributions Topology FourierTransform RealInnerProductSpace ContDiff
  CompactConvergenceCLM

namespace Distribution

/-! ### Localized Fourier Derivatives and Microlocality of Differential Operators -/

section DifferentialLocality
section GeneralInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

/-- **Iterated localized Fourier derivative expansion.** Along `v : Fin r → E`, there exist
remainder cutoffs `ψ J` supported in `tsupport φ` for nonempty `J ⊆ Fin r` separating the
top-order monomial `(∏ j, 2πi ⟪v j, η⟫) * T.localFourier φ η` from lower-degree terms. -/
theorem exists_localFourier_iteratedLineDerivOp (φ : 𝓓(Ω, ℂ)) {r : ℕ} (v : Fin r → E) :
    ∃ ψ : Finset (Fin r) → 𝓓(Ω, ℂ),
      (∀ J : Finset (Fin r), J.Nonempty → tsupport (ψ J) ⊆ tsupport φ) ∧
      ∀ (T : 𝓓'(Ω, ℂ)) (η : E),
        (∂^{v} T).localFourier φ η =
          (∏ j : Fin r, (2 * Real.pi * Complex.I * (⟪v j, η⟫ : ℂ))) * T.localFourier φ η +
          ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin r) ↦ J.Nonempty),
            (∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v j, η⟫ : ℂ))) *
              T.localFourier (ψ J) η := by
  have hgen : ∀ {r : ℕ} (φ : 𝓓(Ω, ℂ)) (v : Fin r → E),
      ∃ ψ : Finset (Fin r) → 𝓓(Ω, ℂ), ψ ∅ = φ ∧ (∀ J, tsupport (ψ J) ⊆ tsupport φ) ∧
        ∀ (T : 𝓓'(Ω, ℂ)) (η : E), (∂^{v} T).localFourier φ η = ∑ J : Finset (Fin r),
          (∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v j, η⟫ : ℂ))) * T.localFourier (ψ J) η := by
    intro r; induction r with
    | zero =>
      intro φ v; refine ⟨fun _ ↦ φ, rfl, fun _ ↦ subset_rfl, fun T η ↦ ?_⟩
      rw [iteratedLineDerivOp_fin_zero, Finset.univ_unique, Finset.sum_singleton]
      simp [Subsingleton.elim (default : Finset (Fin 0)) ∅]
    | succ r ih =>
      intro φ v
      obtain ⟨ψ₁, hψ₁0, hψ₁s, hψ₁⟩ := ih φ (Fin.tail v)
      obtain ⟨ψ₂, _, hψ₂s, hψ₂⟩ := ih (∂_{v 0} φ) (Fin.tail v)
      let pr (J : Finset (Fin (r + 1))) : Finset (Fin r) := Finset.univ.filter (·.succ ∈ J)
      let ψ (J : Finset (Fin (r + 1))) : 𝓓(Ω, ℂ) :=
        if (0 : Fin (r + 1)) ∈ J then -ψ₂ (pr J) else ψ₁ (pr J)
      refine ⟨ψ, by simp [ψ, pr, hψ₁0], fun J ↦ ?_, fun T η ↦ ?_⟩
      · dsimp only [ψ]; split_ifs
        · have hneg : (⇑(-ψ₂ (pr J)) : E → ℂ) = -⇑(ψ₂ (pr J)) := rfl
          rw [hneg, tsupport_neg]
          exact (hψ₂s _).trans (TestFunction.tsupport_lineDerivOp_subset φ (v 0))
        · exact hψ₁s _
      · rw [iteratedLineDerivOp_succ_left, localFourier_lineDerivOp, hψ₁, hψ₂]
        let μ (j : Fin (r + 1)) : ℂ := 2 * Real.pi * Complex.I * (⟪v j, η⟫ : ℂ)
        let e : Finset (Fin r) ⊕ Finset (Fin r) ≃ Finset (Fin (r + 1)) :=
          { toFun := Sum.elim (·.map ⟨Fin.succ, Fin.succ_injective r⟩)
              (fun K ↦ insert 0 (K.map ⟨Fin.succ, Fin.succ_injective r⟩))
            invFun J := if (0 : Fin (r + 1)) ∈ J then .inr (pr J) else .inl (pr J)
            left_inv x := by rcases x with K | K <;> [simp [pr]; simp [pr, Fin.succ_ne_zero]]
            right_inv J := by
              by_cases h0 : (0 : Fin (r + 1)) ∈ J <;> simp only [h0, ↓reduceIte, Sum.elim_inr,
                Sum.elim_inl] <;> (ext y; rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨k, rfl⟩ <;>
                simp [pr, h0]) }
        symm
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.mul_sum, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun K _ ↦ ?_
        · have hp : ∏ j ∈ (e (.inl K))ᶜ, μ j = μ 0 * ∏ k ∈ Kᶜ, μ k.succ := by
            rw [← Finset.mul_prod_erase _ _ (by simp [e] : (0 : Fin (r + 1)) ∈ (e (.inl K))ᶜ)]
            congr 1; rw [show (e (.inl K))ᶜ.erase 0 = Kᶜ.map ⟨Fin.succ, Fin.succ_injective r⟩ by
              ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;>
                simp [e, Fin.succ_ne_zero], Finset.prod_map]; rfl
          have hψK : ψ (e (.inl K)) = ψ₁ K := by simp [ψ, e, pr]
          change (∏ j ∈ (e (.inl K))ᶜ, μ j) * T.localFourier (ψ (e (.inl K))) η =
            μ 0 * ((∏ k ∈ Kᶜ, μ k.succ) * T.localFourier (ψ₁ K) η)
          rw [hp, hψK]; ring
        · have hp : ∏ j ∈ (e (.inr K))ᶜ, μ j = ∏ k ∈ Kᶜ, μ k.succ := by
            rw [show (e (.inr K))ᶜ = Kᶜ.map ⟨Fin.succ, Fin.succ_injective r⟩ by
              ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;>
                simp [e, Fin.succ_ne_zero], Finset.prod_map]; rfl
          have hψK : ψ (e (.inr K)) = -ψ₂ K := by simp [ψ, e, pr, Fin.succ_ne_zero]
          have hneg : T.localFourier (-ψ₂ K) η = -T.localFourier (ψ₂ K) η := by
            simpa using localFourier_smul_cutoff T (-1) (ψ₂ K) η
          change (∏ j ∈ (e (.inr K))ᶜ, μ j) * T.localFourier (ψ (e (.inr K))) η =
            -((∏ k ∈ Kᶜ, μ k.succ) * T.localFourier (ψ₂ K) η)
          rw [hp, hψK, hneg]; ring
  obtain ⟨ψ, hψ0, hψs, hψ⟩ := hgen φ v
  refine ⟨ψ, fun J _ ↦ hψs J, fun T η ↦ ?_⟩
  rw [hψ T η, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun J : Finset (Fin r) ↦ J.Nonempty),
    show (Finset.univ.filter fun J : Finset (Fin r) ↦ ¬J.Nonempty) = {∅} by
      ext J; simp [Finset.not_nonempty_iff_eq_empty],
    Finset.sum_singleton, Finset.compl_empty, hψ0, add_comm]
end GeneralInner

section FiniteDimLocality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

/-- Multiplication by `g` smooth on `Ω` preserves microlocal smoothness at `(x, ξ)`. -/
theorem IsMicrolocallySmoothAt.smulLeftOnCLM {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySmoothAt x ξ) {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) :
    (Distribution.smulLeftOnCLM hg T).IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, hφx, Γ, hΓ, hξΓ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 h
  obtain ⟨Γ', hΓ'o, hξ', hcone', c, hc, hΓ'⟩ := IsOpen.exists_cone_closedBall_subset hΓ hcone hξΓ
  refine isMicrolocallySmoothAt_iff.2 ⟨φ, hφx, Γ', hΓ'o, hξ', hcone', fun N ↦ ?_⟩
  let ψ : 𝓓(Ω, ℂ) := TestFunction.smulLeftOnCLM hg φ
  have hloc (η : E) : (Distribution.smulLeftOnCLM hg T).localFourier φ η = T.localFourier ψ η := by
    have hpt (χ : 𝓓(Ω, ℂ)) (y : E) :
        (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) χ) y =
          χ y * 𝐞 (-⟪y, η⟫) := by
      simp [bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar, -TauCeti.fourierAtom_apply]
    rw [localFourier_eq (Distribution.smulLeftOnCLM hg T) φ (hpt φ), localFourier_eq T ψ (hpt ψ)]
    refine complexPairing_smulLeftOnCLM hg T _ _ fun y ↦ ?_
    simp only [TestFunction.smulLeftOnCLM_apply, bilinLeftCLM_apply, ContinuousLinearMap.mul_apply',
      smul_eq_mul, ψ]; ring
  simp_rw [hloc]
  exact exists_one_add_norm_pow_mul_norm_localFourier_le_of_eq_mul hg
    (fun y ↦ by simp [ψ, mul_comm]) hc hΓ' (hdecay N)

/-- Multiplication by `g : E → ℂ` smooth on `Ω` restricts `waveFrontSet` to
`T.waveFrontSet ∩ (tsupport g ×ˢ univ)`. -/
theorem waveFrontSet_smulLeftOnCLM_subset (T : 𝓓'(Ω, ℂ)) {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) :
    (smulLeftOnCLM hg T).waveFrontSet ⊆ T.waveFrontSet ∩ tsupport g ×ˢ univ := by
  rintro ⟨x, ξ⟩ hp; obtain ⟨hx, hξ, hT⟩ := mem_waveFrontSet_iff.1 hp
  refine ⟨mem_waveFrontSet_iff.2 ⟨hx, hξ, fun h ↦ hT (h.smulLeftOnCLM hg)⟩, ?_, trivial⟩
  have hxg : x ∈ dsupport (smulLeftOnCLM hg T) := (waveFrontSet_subset_dsupport _ hp).1
  by_contra hxnot
  have hvan : IsVanishingOn (smulLeftOnCLM hg T) (tsupport g)ᶜ := fun φ hφ ↦ by
    have h0 : smulLeftOnCLM hg T φ = T.complexPairing 0 := smulLeftOnCLM_def hg T φ 0 fun y ↦ by
      by_cases hy : y ∈ tsupport φ <;>
        [simp [image_eq_zero_of_notMem_tsupport (hφ hy)];
          simp [image_eq_zero_of_notMem_tsupport hy]]
    rw [h0, map_zero]
  exact (hvan.disjoint_dsupport (isClosed_tsupport g).isOpen_compl).le_bot ⟨hxnot, hxg⟩

/-- **Microlocality of variable-coefficient linear partial differential operators.** Every finite
variable-coefficient differential operator `∑ i ∈ s, smulLeftOnCLM (hc i) (∂^{v i} T)` satisfies
`WF(P T) ⊆ WF(T)`. -/
theorem waveFrontSet_sum_smulLeftOnCLM_iteratedLineDerivOp_subset {ι : Type*} {k : ι → ℕ}
    (s : Finset ι) (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ}
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) Ω) (T : 𝓓'(Ω, ℂ)) :
    (∑ i ∈ s, smulLeftOnCLM (hc i) (∂^{v i} T)).waveFrontSet ⊆ T.waveFrontSet :=
  (waveFrontSet_sum_subset s _).trans <| iUnion₂_subset fun i _ ↦
    (waveFrontSet_smulLeftOnCLM_subset (∂^{v i} T) (hc i)).trans <|
      inter_subset_left.trans (waveFrontSet_iteratedLineDerivOp_subset T (v i))

variable [MeasurableSpace E] [BorelSpace E]

/-- If `T` is represented by a `C^∞` function `f` on an open set `U`, then `∂_{v} T` is
represented on `U` by the directional derivative `y ↦ fderiv ℝ f y v`. -/
theorem lineDerivOp_apply_eq_integral_fderiv {T : 𝓓'(Ω, ℂ)} {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hT : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y) (v : E)
    {φ : 𝓓(Ω, ℝ)} (hφU : tsupport φ ⊆ U) :
    (∂_{v} T) φ = ∫ y, φ y • fderiv ℝ f y v := by
  have hdf : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ f y v) U :=
    (hf.fderiv_of_isOpen hU (le_refl ∞)).clm_apply contDiffOn_const
  obtain ⟨L, hL⟩ := (φ.contDiff.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport one_ne_zero
  let dφ : 𝓓(Ω, ℝ) := ∂_{v} φ
  have hdφ_supp : tsupport dφ ⊆ U := (TestFunction.tsupport_lineDerivOp_subset φ v).trans hφU
  rw [lineDerivOp_apply_apply, map_neg, hT dφ hdφ_supp]
  have hpart (p : ℂ →L[ℝ] ℝ) :
      p (-∫ y : E, dφ y • f y) = p (∫ y : E, φ y • fderiv ℝ f y v) := by
    let dφU : 𝓓(⟨U, hU⟩, ℝ) := ⟨dφ, dφ.contDiff, dφ.hasCompactSupport, hdφ_supp⟩
    let φU : 𝓓(⟨U, hU⟩, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφU⟩
    have hi1 : Integrable (fun y : E ↦ dφ y • f y) :=
      dφU.integrable_smul (hf.continuousOn.locallyIntegrableOn hU.measurableSet)
    have hi2 : Integrable (fun y : E ↦ φ y • fderiv ℝ f y v) :=
      φU.integrable_smul (hdf.continuousOn.locallyIntegrableOn hU.measurableSet)
    rw [map_neg, ← p.integral_comp_comm hi1, ← p.integral_comp_comm hi2]
    have hlhs : (fun y : E ↦ p (dφ y • f y)) = fun y ↦ lineDeriv ℝ (φ : E → ℝ) y v * (p ∘ f) y :=
      funext fun y ↦ by rw [map_smul, smul_eq_mul, TestFunction.lineDerivOp_apply]; rfl
    have hrhs : (fun y : E ↦ p (φ y • fderiv ℝ f y v)) =
        fun y ↦ φ y * fderiv ℝ (p ∘ f) y v := funext fun y ↦ by
      by_cases hy : y ∈ tsupport φ
      · have hfy := (hf.differentiableOn (by simp) y (hφU hy)).differentiableAt
          (hU.mem_nhds (hφU hy))
        rw [map_smul, smul_eq_mul, (p.hasFDerivAt.comp y hfy.hasFDerivAt).fderiv]; rfl
      · simp [image_eq_zero_of_notMem_tsupport hy]
    rw [hlhs, hrhs, TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) hU
      ((p.contDiff.comp_contDiffOn hf).of_le (by simp)) hL φ.hasCompactSupport hφU v, neg_neg]
  exact Complex.ext (hpart reCLM) (hpart imCLM)

/-- Directional differentiation does not enlarge `singularSupport`:
`singsupp(∂_{v} T) ⊆ singsupp(T)`. -/
theorem singularSupport_lineDerivOp_subset (T : 𝓓'(Ω, ℂ)) (v : E) :
    (∂_{v} T).singularSupport ⊆ T.singularSupport := by
  rw [← fst_image_waveFrontSet, ← fst_image_waveFrontSet]
  exact image_mono (waveFrontSet_lineDerivOp_subset T v)

/-- Iterated directional differentiation does not enlarge `singularSupport`:
`singsupp(∂^{v} T) ⊆ singsupp(T)`. -/
theorem singularSupport_iteratedLineDerivOp_subset (T : 𝓓'(Ω, ℂ)) {r : ℕ} (v : Fin r → E) :
    (∂^{v} T).singularSupport ⊆ T.singularSupport := by
  induction r with
  | zero => rw [iteratedLineDerivOp_fin_zero]
  | succ _ ih =>
    rw [iteratedLineDerivOp_succ_left]
    exact (singularSupport_lineDerivOp_subset _ _).trans (ih (Fin.tail v))

/-- **Pseudolocality of variable-coefficient linear partial differential operators.** Every finite
variable-coefficient differential operator `∑ i ∈ s, smulLeftOnCLM (hc i) (∂^{v i} T)` satisfies
`singsupp(P T) ⊆ singsupp(T)`. -/
theorem singularSupport_sum_smulLeftOnCLM_iteratedLineDerivOp_subset {ι : Type*} {k : ι → ℕ}
    (s : Finset ι) (v : ∀ i, Fin (k i) → E) {c : ι → E → ℂ}
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) Ω) (T : 𝓓'(Ω, ℂ)) :
    (∑ i ∈ s, smulLeftOnCLM (hc i) (∂^{v i} T)).singularSupport ⊆ T.singularSupport :=
  (singularSupport_sum_subset s _).trans <| iUnion₂_subset fun i _ ↦
    (singularSupport_smulLeftOnCLM_subset (∂^{v i} T) (hc i)).trans <|
      inter_subset_right.trans (singularSupport_iteratedLineDerivOp_subset T (v i))
end FiniteDimLocality
end DifferentialLocality

/-! ### Constant-Coefficient Differential Operators, Characteristic Sets, and Ellipticity -/

section ConstDiffElliptic
section Defs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constant-coefficient linear differential operator `P(D) T = ∑ i ∈ s, c(i) • ∂^{v_i} T`. -/
@[expose] def constDiffOp {Ω : Opens E} {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) (T : 𝓓'(Ω, ℂ)) : 𝓓'(Ω, ℂ) := ∑ i ∈ s, c i • ∂^{v i} T

/-- Definitional equation for `Distribution.constDiffOp`. -/
theorem constDiffOp_def {Ω : Opens E} {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) :
    constDiffOp (Ω := Ω) s v c = fun T ↦ ∑ i ∈ s, c i • ∂^{v i} T := rfl

/-- Evaluation of `constDiffOp s v c` on a distribution `T : 𝓓'(Ω, ℂ)`. -/
@[simp, grind =] theorem constDiffOp_apply {Ω : Opens E} {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) (T : 𝓓'(Ω, ℂ)) :
    constDiffOp s v c T = ∑ i ∈ s, c i • ∂^{v i} T := rfl

/-- The **full Fourier polynomial symbol** `p(η) = ∑ i ∈ s, c(i) ∏ j, (2πi ⟪v_i(j), η⟫)`. -/
@[expose] def constDiffSymbol {ι : Type*} {k : ι → ℕ} (s : Finset ι) (v : ∀ i, Fin (k i) → E)
    (c : ι → ℂ) (η : E) : ℂ :=
  ∑ i ∈ s, c i * ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))

/-- Definitional equation for `Distribution.constDiffSymbol`. -/
theorem constDiffSymbol_def {ι : Type*} {k : ι → ℕ} (s : Finset ι) (v : ∀ i, Fin (k i) → E)
    (c : ι → ℂ) : constDiffSymbol s v c =
      fun η ↦ ∑ i ∈ s, c i * ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ)) := rfl

/-- Evaluation of the full Fourier symbol `constDiffSymbol s v c` at frequency `η : E`. -/
@[simp, grind =] theorem constDiffSymbol_apply {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) (η : E) : constDiffSymbol s v c η =
      ∑ i ∈ s, c i * ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ)) := rfl

/-- The **principal symbol of formal order `m : ℕ`**, summing over `i ∈ s` with `k i = m`. -/
@[expose] def constDiffPrincipalSymbol {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) (η : E) : ℂ :=
  ∑ i ∈ s.filter (fun i ↦ k i = m),
    c i * ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))

/-- Definitional equation for `Distribution.constDiffPrincipalSymbol`. -/
theorem constDiffPrincipalSymbol_def {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) : constDiffPrincipalSymbol m s v c =
      fun η ↦ ∑ i ∈ s.filter (fun i ↦ k i = m),
        c i * ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ)) := rfl

/-- Evaluation of the order-`m` principal symbol `constDiffPrincipalSymbol m s v c` at `η : E`. -/
@[simp, grind =] theorem constDiffPrincipalSymbol_apply {ι : Type*} {k : ι → ℕ} (m : ℕ)
    (s : Finset ι) (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) (η : E) :
    constDiffPrincipalSymbol m s v c η = ∑ i ∈ s.filter (fun i ↦ k i = m),
      c i * ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ)) := rfl

/-- The **characteristic set** `Char_m(P, Ω) = {(x, ξ) ∈ Ω × (E \ {0}) | p_m(ξ) = 0}`. -/
@[expose] def constDiffCharSet {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) (Ω : Opens E) : Set (E × E) :=
  {p | p.1 ∈ Ω ∧ p.2 ≠ 0 ∧ constDiffPrincipalSymbol m s v c p.2 = 0}

/-- Definitional equation for `Distribution.constDiffCharSet`. -/
theorem constDiffCharSet_def {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) (Ω : Opens E) :
    constDiffCharSet m s v c Ω =
      {p | p.1 ∈ Ω ∧ p.2 ≠ 0 ∧ constDiffPrincipalSymbol m s v c p.2 = 0} := rfl

/-- Membership characterization of `constDiffCharSet m s v c Ω`. -/
@[simp, grind =] theorem mem_constDiffCharSet_iff {ι : Type*} {k : ι → ℕ} {m : ℕ} {s : Finset ι}
    {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} {Ω : Opens E} {x ξ : E} :
    (x, ξ) ∈ constDiffCharSet m s v c Ω ↔
      x ∈ Ω ∧ ξ ≠ 0 ∧ constDiffPrincipalSymbol m s v c ξ = 0 := Iff.rfl

/-- `P(D)` is **elliptic of formal order `m`** if `p_m(ξ) ≠ 0` for all `ξ ≠ 0`. -/
@[expose] def IsConstDiffElliptic {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) : Prop :=
  ∀ ξ : E, ξ ≠ 0 → constDiffPrincipalSymbol m s v c ξ ≠ 0

/-- Definitional equation for `Distribution.IsConstDiffElliptic`. -/
theorem isConstDiffElliptic_def {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) :
    IsConstDiffElliptic m s v c = (∀ ξ : E, ξ ≠ 0 → constDiffPrincipalSymbol m s v c ξ ≠ 0) := rfl

/-- Characterization of `IsConstDiffElliptic m s v c` by nonvanishing of the principal symbol on
nonzero frequencies `ξ ≠ 0`. -/
@[grind =] theorem isConstDiffElliptic_iff {ι : Type*} {k : ι → ℕ} {m : ℕ} {s : Finset ι}
    {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} :
    IsConstDiffElliptic m s v c ↔ ∀ ξ : E, ξ ≠ 0 → constDiffPrincipalSymbol m s v c ξ ≠ 0 :=
  Iff.rfl

/-- An elliptic constant-coefficient differential operator has empty characteristic set. -/
theorem IsConstDiffElliptic.constDiffCharSet_eq_empty {ι : Type*} {k : ι → ℕ} {m : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → ℂ}
    (hell : IsConstDiffElliptic m s v c) (Ω : Opens E) :
    constDiffCharSet m s v c Ω = ∅ :=
  eq_empty_iff_forall_notMem.2 fun ⟨_, ξ⟩ ⟨_, hξ, hp⟩ ↦ hell ξ hξ hp

/-- The order-`m` principal symbol `constDiffPrincipalSymbol m s v c` is continuous on `E`. -/
theorem continuous_constDiffPrincipalSymbol {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) :
    Continuous (constDiffPrincipalSymbol m s v c) := by rw [constDiffPrincipalSymbol_def]; fun_prop

/-- The principal symbol of formal order `m` is homogeneous of degree `m` under real scaling. -/
theorem constDiffPrincipalSymbol_smul {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) (t : ℝ) (η : E) :
    constDiffPrincipalSymbol m s v c (t • η) =
      (t : ℂ) ^ m * constDiffPrincipalSymbol m s v c η := by
  simp only [constDiffPrincipalSymbol_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h1 (j : Fin (k i)) : 2 * Real.pi * Complex.I * (⟪v i j, t • η⟫ : ℂ) =
      (t : ℂ) * (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ)) := by
    rw [real_inner_smul_right, Complex.ofReal_mul]; ring
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    (Finset.mem_filter.1 hi).2]; ring

/-- The characteristic set `constDiffCharSet m s v c Ω` is conic in the fiber variable under
nonzero real scaling. -/
theorem smul_mem_constDiffCharSet_iff {ι : Type*} {k : ι → ℕ} {m : ℕ} {s : Finset ι}
    {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} {Ω : Opens E} {x ξ : E} {t : ℝ} (ht : t ≠ 0) :
    (x, t • ξ) ∈ constDiffCharSet m s v c Ω ↔ (x, ξ) ∈ constDiffCharSet m s v c Ω := by
  simp only [mem_constDiffCharSet_iff, constDiffPrincipalSymbol_smul, ne_eq, smul_eq_zero, ht,
    false_or, mul_eq_zero, pow_ne_zero m (Complex.ofReal_ne_zero.2 ht)]

/-- The noncharacteristic locus `(Ω × (E \ {0})) \ Char_m(P, Ω)` is open in `E × E`, so
`constDiffCharSet m s v c Ω` is relatively closed in `Ω × (E \ {0})`. -/
theorem isOpen_diff_constDiffCharSet {ι : Type*} {k : ι → ℕ} (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) (Ω : Opens E) :
    IsOpen (((Ω : Set E) ×ˢ ({0}ᶜ : Set E)) \ constDiffCharSet m s v c Ω) := by
  have heq : ((Ω : Set E) ×ˢ ({0}ᶜ : Set E)) \ constDiffCharSet m s v c Ω =
      (Ω : Set E) ×ˢ ({0}ᶜ ∩ constDiffPrincipalSymbol m s v c ⁻¹' {0}ᶜ) := by
    ext ⟨x, ξ⟩
    simp only [Set.mem_sdiff, mem_prod, SetLike.mem_coe, mem_compl_iff, mem_singleton_iff,
      mem_constDiffCharSet_iff, mem_inter_iff, mem_preimage]
    tauto
  rw [heq]
  exact Ω.isOpen.prod (isClosed_singleton.isOpen_compl.inter
    (isClosed_singleton.isOpen_compl.preimage (continuous_constDiffPrincipalSymbol m s v c)))

private theorem norm_prod_inner_le {r : ℕ} (w : Fin r → E) (S : Finset (Fin r)) (η : E) :
    ‖∏ j ∈ S, (2 * Real.pi * Complex.I * (⟪w j, η⟫ : ℂ))‖ ≤
      (∏ j ∈ S, (2 * Real.pi * ‖w j‖)) * (1 + ‖η‖) ^ S.card := by
  rw [norm_prod]
  calc ∏ j ∈ S, ‖2 * Real.pi * Complex.I * (⟪w j, η⟫ : ℂ)‖
      ≤ ∏ j ∈ S, ((2 * Real.pi * ‖w j‖) * (1 + ‖η‖)) := by
        gcongr with j _
        rw [show ‖2 * (Real.pi : ℂ) * Complex.I * (⟪w j, η⟫ : ℂ)‖ = 2 * Real.pi * |⟪w j, η⟫| by
          simp [abs_of_pos Real.pi_pos]]
        calc 2 * Real.pi * |⟪w j, η⟫| ≤ 2 * Real.pi * (‖w j‖ * ‖η‖) := by
              gcongr; exact abs_real_inner_le_norm (w j) η
          _ ≤ (2 * Real.pi * ‖w j‖) * (1 + ‖η‖) := by
              have := Real.pi_pos; nlinarith [norm_nonneg (w j), norm_nonneg η]
    _ = (∏ j ∈ S, (2 * Real.pi * ‖w j‖)) * (1 + ‖η‖) ^ S.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem exists_elliptic_cone_lower_bound {ι : Type*} {k : ι → ℕ} {m : ℕ} {s : Finset ι}
    {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} (hm : ∀ i ∈ s, k i ≤ m)
    {Γ₀ : Set E} (hΓ₀_open : IsOpen Γ₀) (hΓ₀_cone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ₀, t • η ∈ Γ₀)
    {ξ₀ : E} (hξ₀_mem : ξ₀ ∈ Γ₀) (hξ₀_ne : ξ₀ ≠ 0)
    (hp_ne : constDiffPrincipalSymbol m s v c ξ₀ ≠ 0) :
    ∃ (Γ : Set E) (R c₀ : ℝ), IsOpen Γ ∧ ξ₀ ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      Γ ⊆ Γ₀ ∧ 1 ≤ R ∧ 0 < c₀ ∧
      ∀ η ∈ Γ, R ≤ ‖η‖ → c₀ * (1 + ‖η‖) ^ m ≤ ‖constDiffSymbol s v c η‖ := by
  set pm := constDiffPrincipalSymbol m s v c; set p := constDiffSymbol s v c
  set ξhat := ‖ξ₀‖⁻¹ • ξ₀; have hξ₀_pos : 0 < ‖ξ₀‖ := norm_pos_iff.2 hξ₀_ne
  have hpm_hat : pm ξhat ≠ 0 := fun h0 ↦ hp_ne <| by
    have h1 := constDiffPrincipalSymbol_smul m s v c ‖ξ₀‖ ξhat
    change pm (‖ξ₀‖ • ξhat) = (‖ξ₀‖ : ℂ) ^ m * pm ξhat at h1
    rwa [smul_smul, mul_inv_cancel₀ hξ₀_pos.ne', one_smul, h0, mul_zero] at h1
  set δ : ℝ := ‖pm ξhat‖ / 2; have hδ : 0 < δ := half_pos (norm_pos_iff.2 hpm_hat)
  let Γ : Set E := {η ∈ Γ₀ \ {0} | δ < ‖pm (‖η‖⁻¹ • η)‖}
  have hΓ_open : IsOpen Γ := by
    have hinv : ContinuousOn (fun η : E ↦ ‖η‖⁻¹ • η) (Γ₀ \ ({0} : Set E)) :=
      (continuous_norm.continuousOn.inv₀ fun _ (hη : _ ∈ Γ₀ \ ({0} : Set E)) ↦
        norm_ne_zero_iff.2 hη.2).smul continuousOn_id
    exact (continuous_norm.comp_continuousOn
      ((continuous_constDiffPrincipalSymbol m s v c).comp_continuousOn hinv)
      ).isOpen_inter_preimage (hΓ₀_open.sdiff isClosed_singleton) isOpen_Ioi
  have hξ₀_Γ : ξ₀ ∈ Γ := ⟨⟨hξ₀_mem, hξ₀_ne⟩, half_lt_self (norm_pos_iff.2 hpm_hat)⟩
  have hΓ_cone (t : ℝ) (ht : 0 < t) (η : E) (hη : η ∈ Γ) : t • η ∈ Γ := by
    refine ⟨⟨hΓ₀_cone t ht η hη.1.1, smul_ne_zero ht.ne' hη.1.2⟩, ?_⟩
    have hunit : ‖t • η‖⁻¹ • (t • η) = ‖η‖⁻¹ • η := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]; congr 1; field_simp [ht.ne']
    simpa only [mem_ofPred_eq, hunit] using hη.2
  have hpm_lower (η : E) (hη : η ∈ Γ) : δ * ‖η‖ ^ m ≤ ‖pm η‖ := by
    have hpos : 0 < ‖η‖ := norm_pos_iff.2 hη.1.2
    have h1 : pm η = (‖η‖ : ℂ) ^ m * pm (‖η‖⁻¹ • η) := by
      conv_lhs => rw [← smul_inv_smul₀ hpos.ne' η]
      exact constDiffPrincipalSymbol_smul m s v c ‖η‖ (‖η‖⁻¹ • η)
    rw [h1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_comm δ]
    exact mul_le_mul_of_nonneg_left hη.2.le (pow_nonneg hpos.le m)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hp_eq (η : E) : p η = pm η := by
      dsimp only [p, pm, constDiffSymbol, constDiffPrincipalSymbol]
      congr 1; ext i; simp only [Finset.mem_filter, iff_self_and]
      exact fun hi ↦ Nat.eq_zero_of_le_zero (hm i hi)
    refine ⟨Γ, 1, δ, hΓ_open, hξ₀_Γ, hΓ_cone, fun _ h ↦ h.1.1, le_rfl, hδ, fun η hη _ ↦ ?_⟩
    rw [hp_eq]; simpa using hpm_lower η hη
  · let slow := s.filter (fun i ↦ ¬(k i = m))
    let A₀ : ℝ := ∑ i ∈ slow, ‖c i‖ * ∏ j : Fin (k i), (2 * Real.pi * ‖v i j‖)
    have hdiff_le (η : E) : ‖p η - pm η‖ ≤ A₀ * (1 + ‖η‖) ^ (m - 1) := by
      rw [show p η - pm η = ∑ i ∈ slow,
        c i * ∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ)) by
          dsimp only [p, pm, slow, constDiffSymbol, constDiffPrincipalSymbol]
          rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ k i = m)]; ring, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      obtain ⟨his, hkim⟩ := Finset.mem_filter.1 hi
      have hk_le : k i ≤ m - 1 := by have := hm i his; omega
      rw [norm_mul, mul_assoc (‖c i‖)]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hpr : ‖∏ j : Fin (k i), (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))‖ ≤
          (∏ j : Fin (k i), (2 * Real.pi * ‖v i j‖)) * (1 + ‖η‖) ^ (k i) := by
        simpa using norm_prod_inner_le (v i) Finset.univ η
      exact hpr.trans <| mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [norm_nonneg η]) hk_le)
        (Finset.prod_nonneg fun _ _ ↦ by positivity)
    let c₁ : ℝ := δ / (2 : ℝ) ^ m; have hc₁ : 0 < c₁ := by positivity
    let R : ℝ := max 1 (2 * A₀ / c₁)
    refine ⟨Γ, R, c₁ / 2, hΓ_open, hξ₀_Γ, hΓ_cone, fun _ h ↦ h.1.1, le_max_left _ _,
      half_pos hc₁, fun η hη hηR ↦ ?_⟩
    have h1_le : 1 ≤ ‖η‖ := (le_max_left _ _).trans hηR
    have hpm_c₁ : c₁ * (1 + ‖η‖) ^ m ≤ ‖pm η‖ :=
      calc c₁ * (1 + ‖η‖) ^ m ≤ c₁ * (2 * ‖η‖) ^ m := by gcongr; linarith
        _ = δ * ‖η‖ ^ m := by dsimp only [c₁]; rw [mul_pow]; field_simp
        _ ≤ ‖pm η‖ := hpm_lower η hη
    have hA_le : A₀ * (1 + ‖η‖) ^ (m - 1) ≤ (c₁ / 2) * (1 + ‖η‖) ^ m := by
      have h2A : 2 * A₀ ≤ ‖η‖ * c₁ := (div_le_iff₀ hc₁).1 ((le_max_right _ _).trans hηR)
      conv_rhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
      nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖η‖) (m - 1)]
    have htri : ‖pm η‖ ≤ ‖p η‖ + ‖p η - pm η‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (p η) (p η - pm η)
    linarith [hdiff_le η]

private theorem exists_uniform_order_localFourier {Ω : Opens E} (T : 𝓓'(Ω, ℂ)) {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) :
    ∃ M₀ : ℕ, ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ η : E, ‖T.localFourier ψ η‖ ≤ C * (1 + ‖η‖) ^ M₀ := by
  let Λ : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := T.complexPairing ∘L ofSupportedInCLM ℂ hK
  obtain ⟨S, C₀, _, hC₀⟩ :=
    Seminorm.bound_of_continuous (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K)
      ((normSeminorm ℂ ℂ).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  let M₀ := S.sup id; refine ⟨M₀, fun ψ hψK ↦ ?_⟩
  let ψK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset ψ.contDiff
    ((subset_tsupport _).trans hψK)
  let B := ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K M₀ ψK
  refine ⟨(C₀ : ℝ) * B * (2 * Real.pi) ^ M₀, by positivity, fun η ↦ ?_⟩
  have hloc : T.localFourier ψ η = Λ (ψK.modulate (-η)) := by
    rw [ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM]
    exact localFourier_eq_complexPairing_modulate T hK
      (fun _ ↦ by simp [ψK, ContDiffMapSupportedIn.coe_of_support_subset]) η
  rw [hloc]
  have h1 : 1 ≤ 1 + 2 * Real.pi * ‖η‖ := by have := Real.pi_pos; nlinarith [norm_nonneg η]
  have h2 : 1 + 2 * Real.pi * ‖η‖ ≤ 2 * Real.pi * (1 + ‖η‖) := by
    nlinarith [Real.two_le_pi, norm_nonneg η]
  have hS : (S.sup (ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K)) (ψK.modulate (-η)) ≤
      B * (1 + 2 * Real.pi * ‖η‖) ^ M₀ := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi ↦ ?_
    have hiM : i ≤ M₀ := Finset.le_sup (f := id) hi
    refine (ψK.seminorm_modulate_le (-η) i).trans ?_; rw [norm_neg]
    exact mul_le_mul (Finset.sup_mono (f := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K)
      (Finset.Iic_subset_Iic.2 hiM) ψK) (pow_le_pow_right₀ h1 hiM) (by positivity) (by positivity)
  calc ‖Λ (ψK.modulate (-η))‖
      ≤ (C₀ : ℝ) * (S.sup (ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K)) (ψK.modulate (-η)) := hC₀ _
    _ ≤ (C₀ : ℝ) * (B * (2 * Real.pi * (1 + ‖η‖)) ^ M₀) := by gcongr; exact hS.trans (by gcongr)
    _ = (C₀ : ℝ) * B * (2 * Real.pi) ^ M₀ * (1 + ‖η‖) ^ M₀ := by rw [mul_pow]; ring

private theorem bootstrap_constDiffOp_localFourier {Ω : Opens E} {ι : Type*} {k : ι → ℕ}
    {m M₀ : ℕ} {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} (hm : ∀ i ∈ s, k i ≤ m)
    {T : 𝓓'(Ω, ℂ)} {Kset U : Set E} (hKU : Kset ⊆ U)
    {Γ Γ₀ : Set E} (hΓ_sub : Γ ⊆ Γ₀) {R c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hp_lower : ∀ η ∈ Γ, R ≤ ‖η‖ → c₀ * (1 + ‖η‖) ^ m ≤ ‖constDiffSymbol s v c η‖)
    (hPT_decay : ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → ∀ N : ℕ,
      ∃ B : ℝ, ∀ η ∈ Γ₀, (1 + ‖η‖) ^ N * ‖(constDiffOp s v c T).localFourier ψ η‖ ≤ B)
    (hM₀ : ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ Kset →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ η : E, ‖T.localFourier ψ η‖ ≤ C * (1 + ‖η‖) ^ M₀)
    (d : ℕ) {φ : 𝓓(Ω, ℂ)} (hφK : tsupport φ ⊆ Kset) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Γ, (1 + ‖η‖) ^ d * ‖T.localFourier φ η‖ ≤ C * (1 + ‖η‖) ^ M₀ := by
  induction d generalizing φ with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := hM₀ φ hφK; exact ⟨C, hC0, fun η _ ↦ by simpa using hC η⟩
  | succ d ih =>
    choose ψ hψ_supp hψ_eq using fun i : ι ↦ exists_localFourier_iteratedLineDerivOp φ (v i)
    have hp_id (η : E) : constDiffSymbol s v c η * T.localFourier φ η =
        (constDiffOp s v c T).localFourier φ η -
        ∑ i ∈ s, c i * ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (k i)) ↦ J.Nonempty),
          (∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
            T.localFourier (ψ i J) η := by
      simp only [constDiffSymbol_apply, constDiffOp_apply]
      have hsum : ∀ t : Finset ι, (∑ i ∈ t, c i • ∂^{v i} T).localFourier φ η =
          ∑ i ∈ t, (c i • ∂^{v i} T).localFourier φ η := fun t ↦ by
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert i t hi ih =>
          rw [Finset.sum_insert hi, localFourier_add, ih, Finset.sum_insert hi]
      rw [hsum s, Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [localFourier_smul, hψ_eq i T η]; ring
    have hrem : ∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∀ η ∈ Γ,
        (1 + ‖η‖) ^ (d + 1) *
          ‖∑ i ∈ s, c i * ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (k i)) ↦ J.Nonempty),
            (∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
              T.localFourier (ψ i J) η‖ ≤ C_rem * (1 + ‖η‖) ^ (M₀ + m) := by
      have h_inner (i : ι) (hi : i ∈ s) : ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ η ∈ Γ,
          (1 + ‖η‖) ^ (d + 1) *
            ‖∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (k i)) ↦ J.Nonempty),
              (∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
                T.localFourier (ψ i J) η‖ ≤ B_i * (1 + ‖η‖) ^ (M₀ + m) := by
        have hJ_b (J : Finset (Fin (k i))) (hJ : J ∈ Finset.univ.filter (·.Nonempty)) :
            ∃ B_J : ℝ, 0 ≤ B_J ∧ ∀ η ∈ Γ, (1 + ‖η‖) ^ (d + 1) *
              ‖(∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
                T.localFourier (ψ i J) η‖ ≤ B_J * (1 + ‖η‖) ^ (M₀ + m) := by
          have hJn : J.Nonempty := (Finset.mem_filter.1 hJ).2
          obtain ⟨C_ih, hC_ih0, hC_ih⟩ := ih ((hψ_supp i J hJn).trans hφK)
          let P_J : ℝ := ∏ j ∈ Jᶜ, (2 * Real.pi * ‖v i j‖)
          have : 0 ≤ P_J := Finset.prod_nonneg fun _ _ ↦ by positivity
          have hcard : Jᶜ.card + 1 ≤ m := by
            have : J.card + Jᶜ.card = k i := by simp
            have := Finset.Nonempty.card_pos hJn; have := hm i hi; omega
          refine ⟨P_J * C_ih, by positivity, fun η hη ↦ ?_⟩
          calc (1 + ‖η‖) ^ (d + 1) * ‖(∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))) *
                T.localFourier (ψ i J) η‖
              = ((1 + ‖η‖) * ‖∏ j ∈ Jᶜ, (2 * Real.pi * Complex.I * (⟪v i j, η⟫ : ℂ))‖) *
                  ((1 + ‖η‖) ^ d * ‖T.localFourier (ψ i J) η‖) := by
                rw [norm_mul, pow_succ]; ring
            _ ≤ ((1 + ‖η‖) * (P_J * (1 + ‖η‖) ^ Jᶜ.card)) * (C_ih * (1 + ‖η‖) ^ M₀) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (norm_prod_inner_le (v i) Jᶜ η)
                  (by positivity)) (hC_ih η hη) (by positivity) (by positivity)
            _ = P_J * C_ih * ((1 + ‖η‖) ^ (Jᶜ.card + 1) * (1 + ‖η‖) ^ M₀) := by rw [pow_succ]; ring
            _ ≤ P_J * C_ih * ((1 + ‖η‖) ^ m * (1 + ‖η‖) ^ M₀) := by
                gcongr; linarith [norm_nonneg η]
            _ = P_J * C_ih * (1 + ‖η‖) ^ (M₀ + m) := by rw [← pow_add, add_comm m M₀]
        choose B_J hB_J0 hB_J using fun J : Finset.univ.filter
          (fun J : Finset (Fin (k i)) ↦ J.Nonempty) ↦ hJ_b J.val J.property
        refine ⟨∑ J, B_J J, Finset.sum_nonneg fun J _ ↦ hB_J0 J, fun η hη ↦ ?_⟩
        rw [Finset.sum_mul]
        refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_)
        rw [Finset.mul_sum, ← Finset.sum_attach, Finset.univ_eq_attach]
        exact Finset.sum_le_sum fun J _ ↦ hB_J J η hη
      choose B_i hB_i0 hB_i using fun i : s ↦ h_inner i.val i.property
      refine ⟨∑ i : s, ‖c i.val‖ * B_i i, Finset.sum_nonneg fun i _ ↦
        mul_nonneg (norm_nonneg _) (hB_i0 i), fun η hη ↦ ?_⟩
      rw [Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum, ← Finset.sum_attach s, Finset.univ_eq_attach]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, ← mul_assoc, mul_comm ((1 + ‖η‖) ^ (d + 1)), mul_assoc, mul_assoc (‖c i.val‖)]
      exact mul_le_mul_of_nonneg_left (hB_i i η hη) (norm_nonneg _)
    obtain ⟨C_rem, hC_rem0, hC_rem⟩ := hrem
    obtain ⟨B_PT, hB_PT⟩ := hPT_decay φ (hφK.trans hKU) (d + 1)
    obtain ⟨C_base, hC_base0, hC_base⟩ := hM₀ φ hφK
    let C_hi : ℝ := (|B_PT| + C_rem) / c₀; let C_lo : ℝ := C_base * (1 + |R|) ^ (d + 1)
    refine ⟨C_hi + C_lo, by positivity, fun η hη ↦ ?_⟩
    by_cases hηR : R ≤ ‖η‖
    · have hPT_b : (1 + ‖η‖) ^ (d + 1) * ‖(constDiffOp s v c T).localFourier φ η‖ ≤
          |B_PT| * (1 + ‖η‖) ^ (M₀ + m) := by
        have h1 := (hB_PT η (hΓ_sub hη)).trans (le_abs_self _)
        calc (1 + ‖η‖) ^ (d + 1) * ‖(constDiffOp s v c T).localFourier φ η‖ ≤ |B_PT| * 1 := by
              linarith
          _ ≤ |B_PT| * (1 + ‖η‖) ^ (M₀ + m) :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith [norm_nonneg η])) (abs_nonneg _)
      have hmul : (c₀ * ((1 + ‖η‖) ^ (d + 1) * ‖T.localFourier φ η‖)) * (1 + ‖η‖) ^ m ≤
          ((|B_PT| + C_rem) * (1 + ‖η‖) ^ M₀) * (1 + ‖η‖) ^ m :=
        calc (c₀ * ((1 + ‖η‖) ^ (d + 1) * ‖T.localFourier φ η‖)) * (1 + ‖η‖) ^ m
            = (1 + ‖η‖) ^ (d + 1) * ((c₀ * (1 + ‖η‖) ^ m) * ‖T.localFourier φ η‖) := by ring
          _ ≤ (1 + ‖η‖) ^ (d + 1) * (‖constDiffSymbol s v c η‖ * ‖T.localFourier φ η‖) := by
              have := hp_lower η hη hηR; gcongr
          _ ≤ (1 + ‖η‖) ^ (d + 1) * ‖(constDiffOp s v c T).localFourier φ η‖ +
                (1 + ‖η‖) ^ (d + 1) * ‖_‖ := by
              rw [← norm_mul, hp_id η, ← mul_add]; gcongr; exact norm_sub_le _ _
          _ ≤ |B_PT| * (1 + ‖η‖) ^ (M₀ + m) + C_rem * (1 + ‖η‖) ^ (M₀ + m) :=
              add_le_add hPT_b (hC_rem η hη)
          _ = ((|B_PT| + C_rem) * (1 + ‖η‖) ^ M₀) * (1 + ‖η‖) ^ m := by rw [pow_add]; ring
      have hhi : (1 + ‖η‖) ^ (d + 1) * ‖T.localFourier φ η‖ ≤ C_hi * (1 + ‖η‖) ^ M₀ := by
        dsimp only [C_hi]; rw [div_mul_eq_mul_div, le_div_iff₀' hc₀_pos]
        exact le_of_mul_le_mul_right hmul (by positivity)
      have hC_lo0 : 0 ≤ C_lo := by positivity
      nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖η‖) M₀]
    · push Not at hηR; have hC_hi0 : 0 ≤ C_hi := by positivity
      calc (1 + ‖η‖) ^ (d + 1) * ‖T.localFourier φ η‖
          ≤ (1 + |R|) ^ (d + 1) * (C_base * (1 + ‖η‖) ^ M₀) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [le_abs_self R]) _)
              (hC_base η) (norm_nonneg _) (by positivity)
        _ = C_lo * (1 + ‖η‖) ^ M₀ := by ring
        _ ≤ (C_hi + C_lo) * (1 + ‖η‖) ^ M₀ := by
            nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖η‖) M₀]
end Defs

section RegularityTheorem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

/-- Constant-coefficient differential operators are microlocal: `WF(P(D) T) ⊆ WF(T)`. -/
theorem waveFrontSet_constDiffOp_subset {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (c : ι → ℂ) (T : 𝓓'(Ω, ℂ)) :
    (constDiffOp s v c T).waveFrontSet ⊆ T.waveFrontSet :=
  waveFrontSet_sum_smul_iteratedLineDerivOp_subset s c v T

/-- **Hörmander's Microlocal Elliptic Regularity Theorem for Constant-Coefficient Differential
Operators.** If `∀ i ∈ s, k i ≤ m`, then `WF(T) ⊆ WF(P(D) T) ∪ Char_m(P, Ω)`. -/
theorem waveFrontSet_subset_constDiffOp_union_charSet {ι : Type*} {k : ι → ℕ} {m : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} (hm : ∀ i ∈ s, k i ≤ m)
    (T : 𝓓'(Ω, ℂ)) :
    T.waveFrontSet ⊆ (constDiffOp s v c T).waveFrontSet ∪ constDiffCharSet m s v c Ω := by
  rintro ⟨x₀, ξ₀⟩ hp; obtain ⟨hx₀, hξ₀, hT_ns⟩ := mem_waveFrontSet_iff.1 hp
  by_contra hnot
  simp only [mem_union, mem_waveFrontSet_iff, constDiffCharSet, mem_ofPred_eq, not_or, not_and,
    not_not] at hnot
  obtain ⟨U_nhds, hU_nhds, Γ₀, hΓ₀_open, hξ₀_Γ₀, hΓ₀_cone, hPT_decay⟩ :=
    (hnot.1 hx₀ hξ₀).exists_nhds_cone
  obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ := _root_.mem_nhds_iff.1
    (inter_mem hU_nhds (Ω.isOpen.mem_nhds hx₀))
  obtain ⟨Γ, R, c₀, hΓ_open, hξ₀_Γ, hΓ_cone, hΓ_sub, _, hc₀_pos, hp_lower⟩ :=
    exists_elliptic_cone_lower_bound hm hΓ₀_open hΓ₀_cone hξ₀_Γ₀ hξ₀ (hnot.2 hx₀ hξ₀)
  obtain ⟨Kset, hK_cpt, hx₀_K, hK_U⟩ := exists_compact_between isCompact_singleton hU_open
    (singleton_subset_iff.2 hx₀_U)
  obtain ⟨M₀, hM₀⟩ := exists_uniform_order_localFourier T (K := ⟨Kset, hK_cpt⟩)
    (hK_U.trans (hU_sub.trans inter_subset_right))
  obtain ⟨φ, hφ_supp, hφx₀⟩ := TestFunction.exists_tsupport_subset_apply_eq (n := ⊤)
    (isOpen_interior.mem_nhds (hx₀_K rfl)) hx₀ (1 : ℂ)
  refine hT_ns (isMicrolocallySmoothAt_iff.2 ⟨φ, by simp [hφx₀], Γ, hΓ_open, hξ₀_Γ, hΓ_cone,
    fun N ↦ ?_⟩)
  obtain ⟨C, _, hC⟩ := bootstrap_constDiffOp_localFourier hm
    (hK_U.trans (hU_sub.trans inter_subset_left)) hΓ_sub hc₀_pos hp_lower hPT_decay hM₀
    (N + M₀) (hφ_supp.trans interior_subset)
  refine ⟨C, fun η hη ↦ ?_⟩
  have hbound := hC η hη; rw [pow_add, mul_right_comm] at hbound
  exact le_of_mul_le_mul_right hbound (by positivity)

/-- For an elliptic constant-coefficient differential operator `P(D)` of formal order `m`,
`WF(P(D) T) = WF(T)`. -/
theorem waveFrontSet_constDiffOp_eq {ι : Type*} {k : ι → ℕ} {m : ℕ} {s : Finset ι}
    {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} (hm : ∀ i ∈ s, k i ≤ m)
    (hell : IsConstDiffElliptic m s v c) (T : 𝓓'(Ω, ℂ)) :
    (constDiffOp s v c T).waveFrontSet = T.waveFrontSet := by
  refine (waveFrontSet_constDiffOp_subset s v c T).antisymm ?_
  have hsub := waveFrontSet_subset_constDiffOp_union_charSet (v := v) (c := c) hm T
  rwa [hell.constDiffCharSet_eq_empty Ω, union_empty] at hsub

variable [MeasurableSpace E] [BorelSpace E]

/-- **Hypoellipticity of elliptic constant-coefficient differential operators:**
`singsupp(P(D) T) = singsupp(T)`. -/
theorem singularSupport_constDiffOp_eq {ι : Type*} {k : ι → ℕ} {m : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} (hm : ∀ i ∈ s, k i ≤ m)
    (hell : IsConstDiffElliptic m s v c) (T : 𝓓'(Ω, ℂ)) :
    (constDiffOp s v c T).singularSupport = T.singularSupport := by
  rw [← fst_image_waveFrontSet, ← fst_image_waveFrontSet, waveFrontSet_constDiffOp_eq hm hell T]

/-- If `P(D)` is elliptic of order `m` and `P(D) T` is represented by a `C^∞` function `g` on an
open subset `U ⊆ Ω`, then `T` is represented by a `C^∞` function `f` on `U`. -/
theorem exists_contDiffOn_apply_eq_integral_of_constDiffOp {ι : Type*} {k : ι → ℕ} {m : ℕ}
    {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} (hm : ∀ i ∈ s, k i ≤ m)
    (hell : IsConstDiffElliptic m s v c) {T : 𝓓'(Ω, ℂ)} {U : Set E} (hUo : IsOpen U)
    (hUΩ : U ⊆ Ω) {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g U)
    (hrep : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → constDiffOp s v c T φ = ∫ y, φ y • g y) :
    ∃ f : E → ℂ, ContDiffOn ℝ ∞ f U ∧
      ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y := by
  have hU_sub : U ⊆ (Ω : Set E) \ T.singularSupport := fun x hx ↦ by
    refine ⟨hUΩ hx, ?_⟩
    rw [← singularSupport_constDiffOp_eq hm hell T, notMem_singularSupport_iff (hUΩ hx)]
    exact ⟨U, hUo, hx, g, hg, hrep⟩
  obtain ⟨f, hf, hT⟩ := exists_contDiffOn_apply_eq_integral T
  exact ⟨f, hf.mono hU_sub, fun φ hφ ↦ hT φ (hφ.trans hU_sub)⟩
end RegularityTheorem
end ConstDiffElliptic

/-! ### Laplacian Ellipticity and Characteristic Sharpness Witnesses -/

section Witnesses
section LaplacianSymbol
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- For any orthonormal basis `b` of `E`, the distributional Laplacian
`Δ_dist T = ∑ i, ∂_{b i}(∂_{b i} T)` has principal symbol `p_2(ξ) = -4π² ‖ξ‖²`. -/
theorem constDiffPrincipalSymbol_laplacian (b : OrthonormalBasis ι ℝ E) (ξ : E) :
    constDiffPrincipalSymbol (k := fun _ : ι ↦ 2) 2 Finset.univ
      (fun i (_ : Fin 2) ↦ b i) (fun _ ↦ 1) ξ = (-4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) := by
  rw [constDiffPrincipalSymbol_apply,
    show (Finset.univ.filter fun _ : ι ↦ (2 : ℕ) = 2) = Finset.univ by simp]
  have hterm (i : ι) : (1 : ℂ) * ∏ _j : Fin 2, (2 * Real.pi * Complex.I * (⟪b i, ξ⟫ : ℂ)) =
      ((-4 * Real.pi ^ 2 * ⟪b i, ξ⟫ ^ 2 : ℝ) : ℂ) := by
    rw [Fin.prod_univ_two]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hterm, ← Complex.ofReal_sum]; congr 1
  rw [show (∑ i : ι, -4 * Real.pi ^ 2 * ⟪b i, ξ⟫ ^ 2) =
    -4 * Real.pi ^ 2 * ∑ i : ι, ⟪b i, ξ⟫ ^ 2 by rw [Finset.mul_sum], b.sum_sq_inner_right]

/-- The distributional Laplacian along any orthonormal basis `b` of `E` is elliptic of order `2`. -/
theorem isConstDiffElliptic_laplacian (b : OrthonormalBasis ι ℝ E) :
    IsConstDiffElliptic (k := fun _ : ι ↦ 2) 2 Finset.univ
      (fun i (_ : Fin 2) ↦ b i) (fun _ ↦ 1) := by
  intro ξ hξ; rw [constDiffPrincipalSymbol_laplacian b ξ, ne_eq, Complex.ofReal_eq_zero]
  nlinarith [sq_pos_of_pos Real.pi_pos, sq_pos_of_pos (norm_pos_iff.2 hξ)]
end LaplacianSymbol

section LaplacianDelta
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {Ω : Opens E}

/-- For every `x₀ ∈ Ω`, applying the distributional Laplacian along an orthonormal basis `b` to
the Dirac distribution `δ_{x₀}` preserves its full punctured cotangent fiber `{x₀} ×ˢ {0}ᶜ`. -/
theorem waveFrontSet_laplacian_delta (b : OrthonormalBasis ι ℝ E) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    (constDiffOp (k := fun _ : ι ↦ 2) Finset.univ (fun i (_ : Fin 2) ↦ b i) (fun _ ↦ 1)
      (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ)))).waveFrontSet = {x₀} ×ˢ {0}ᶜ := by
  rw [waveFrontSet_constDiffOp_eq (fun _ _ ↦ le_rfl) (isConstDiffElliptic_laplacian b),
    waveFrontSet_delta hx₀]
end LaplacianDelta

section PlaneCharacteristicWitness
private abbrev planeE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

private abbrev planeE1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

private theorem planeE1_ne_zero : planeE1 ≠ 0 := fun h0 ↦ by
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0; simp [planeE1] at this

private theorem orthogonal_span_planeE0 : (ℝ ∙ planeE0)ᗮ = ℝ ∙ planeE1 := by
  ext ξ; rw [Submodule.mem_orthogonal_singleton_iff_inner_left, Submodule.mem_span_singleton]
  simp only [planeE0, planeE1, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  exact ⟨fun h0 ↦ ⟨ξ 1, by ext i; fin_cases i <;> simp [h0]⟩, fun ⟨t, ht⟩ ↦ by subst ht; simp⟩

/-- Exact characteristic set `Char_1(∂_{e_0}, ℝ²) = ℝ² × ((ℝ ∙ e_1) \ {0})` in `ℝ²`. -/
theorem constDiffCharSet_lineDeriv_e0 :
    constDiffCharSet (k := fun _ : Unit ↦ 1) 1 {()}
        (fun _ (_ : Fin 1) ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (fun _ ↦ 1) ⊤ =
      Set.univ ×ˢ (((ℝ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin 2))) \ {0}) := by
  ext ⟨x, ξ⟩; rw [mem_constDiffCharSet_iff, constDiffPrincipalSymbol_apply,
    show (({()} : Finset Unit).filter fun _ : Unit ↦ (1 : ℕ) = 1) = {()} by simp,
    Finset.sum_singleton, Fin.prod_univ_one]
  have hp : (1 : ℂ) * (2 * Real.pi * Complex.I * (⟪planeE0, ξ⟫ : ℂ)) = 0 ↔ ξ ∈ (ℝ ∙ planeE1) := by
    rw [← orthogonal_span_planeE0, Submodule.mem_orthogonal_singleton_iff_inner_left,
      real_inner_comm]; simp [Real.pi_ne_zero, Complex.I_ne_zero]
  change (x ∈ (⊤ : Opens _) ∧ ξ ≠ 0 ∧ (1 : ℂ) * (2 * Real.pi * Complex.I * (⟪planeE0, ξ⟫ : ℂ)) = 0)
    ↔ (x, ξ) ∈ Set.univ ×ˢ (((ℝ ∙ planeE1) : Set (EuclideanSpace ℝ (Fin 2))) \ {0})
  rw [hp]; simp [and_comm]

/-- On `EuclideanSpace ℝ (Fin 2)`, `∂_{e_0}` has nonempty characteristic set of order `1`. -/
theorem constDiffCharSet_lineDeriv_e0_nonempty :
    ((0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 1 (1 : ℝ)) ∈
      constDiffCharSet (k := fun _ : Unit ↦ 1) 1 {()}
        (fun _ (_ : Fin 1) ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (fun _ ↦ 1) ⊤ := by
  rw [constDiffCharSet_lineDeriv_e0]
  exact ⟨trivial, Submodule.mem_span_singleton_self planeE1, planeE1_ne_zero⟩

/-- On `EuclideanSpace ℝ (Fin 2)`, the directional derivative operator along
`EuclideanSpace.single 0 (1 : ℝ)` is not elliptic of order `1`. -/
theorem not_isConstDiffElliptic_lineDeriv_e0 :
    ¬IsConstDiffElliptic (k := fun _ : Unit ↦ 1) 1 {()}
      (fun _ (_ : Fin 1) ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (fun _ ↦ 1) := fun hell ↦ by
  have hmem := constDiffCharSet_lineDeriv_e0_nonempty
  rw [hell.constDiffCharSet_eq_empty ⊤] at hmem; exact notMem_empty _ hmem

/-- On `EuclideanSpace ℝ (Fin 2)`, the surface measure distribution along the coordinate line
`ℝ ∙ EuclideanSpace.single 0 (1 : ℝ)` is annihilated by `∂_{EuclideanSpace.single 0 (1 : ℝ)}`. -/
theorem lineDeriv_e0_surface_eq_zero :
    ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
      (ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (1 : EuclideanSpace ℝ (Fin 2) → ℂ)
        (volume.map ((↑) : (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) →
          EuclideanSpace ℝ (Fin 2))) ⊤) = 0 := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ planeE0
  have hce : Topology.IsClosedEmbedding ((↑) : V → EuclideanSpace ℝ (Fin 2)) :=
    V.isClosedEmbedding_subtype V.isClosed_of_finiteDimensional
  have : IsFiniteMeasureOnCompacts (volume.map ((↑) : V → EuclideanSpace ℝ (Fin 2))) :=
    Measure.isFiniteMeasureOnCompacts_map_of_isProperMap volume hce.isProperMap
  let v₀ : V := ⟨planeE0, Submodule.mem_span_singleton_self planeE0⟩
  ext φ; rw [lineDerivOp_apply_apply, map_neg,
    ofFun_apply (f := (1 : EuclideanSpace ℝ (Fin 2) → ℂ))
      ((locallyIntegrable_const 1).locallyIntegrableOn _), hce.measurableEmbedding.integral_map]
  simp only [Pi.one_apply, zero_apply]
  let g : V → ℂ := fun w ↦ (φ (w : EuclideanSpace ℝ (Fin 2)) : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g :=
    ofRealCLM.contDiff.comp (φ.contDiff.comp V.subtypeL.contDiff)
  have hg_cpt : HasCompactSupport g :=
    (φ.hasCompactSupport.comp_isClosedEmbedding hce).comp_left (map_zero ofRealCLM)
  have hderiv_eq (w : V) :
      ∂_{planeE0} φ (w : EuclideanSpace ℝ (Fin 2)) • (1 : ℂ) = fderiv ℝ g w v₀ := by
    rw [Complex.real_smul, mul_one, TestFunction.lineDerivOp_apply_eq_fderiv]
    have hcomp : HasFDerivAt g
        ((ofRealCLM.comp (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) w)).comp V.subtypeL) w :=
      (ofRealCLM.hasFDerivAt.comp (w : EuclideanSpace ℝ (Fin 2))
        ((φ.contDiff.differentiable (by simp) _).hasFDerivAt)).comp w V.subtypeL.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  simp_rw [hderiv_eq]
  rw [TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (hg_smooth.of_le (by simp)) hg_cpt v₀, neg_zero]

/-- Consequently, `WF(∂_{e_0} T_V) = ∅` for the surface distribution along
`ℝ ∙ EuclideanSpace.single 0 (1 : ℝ)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem waveFrontSet_lineDeriv_e0_surface_eq_empty :
    (constDiffOp (k := fun _ : Unit ↦ 1) {()}
      (fun _ (_ : Fin 1) ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (fun _ ↦ 1)
      (ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (1 : EuclideanSpace ℝ (Fin 2) → ℂ)
        (volume.map ((↑) : (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) →
          EuclideanSpace ℝ (Fin 2))) ⊤)).waveFrontSet = ∅ := by
  have hop : constDiffOp (k := fun _ : Unit ↦ 1) {()} (fun _ (_ : Fin 1) ↦ planeE0) (fun _ ↦ 1)
      (ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (1 : EuclideanSpace ℝ (Fin 2) → ℂ)
        (volume.map ((↑) : (ℝ ∙ planeE0) → EuclideanSpace ℝ (Fin 2))) ⊤) = 0 := by
    rw [constDiffOp_apply, Finset.sum_singleton, one_smul, iteratedLineDerivOp_one]
    exact lineDeriv_e0_surface_eq_zero
  change (constDiffOp (k := fun _ : Unit ↦ 1) {()} (fun _ (_ : Fin 1) ↦ planeE0) (fun _ ↦ 1)
    _).waveFrontSet = ∅
  rw [hop, waveFrontSet_zero]

/-- Exact conormal wavefront set `WF(T_V) = (ℝ ∙ e_0) × ((ℝ ∙ e_1) \ {0})` of the surface
distribution along `V = ℝ ∙ EuclideanSpace.single 0 (1 : ℝ)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem waveFrontSet_surface_e0 :
    (ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (1 : EuclideanSpace ℝ (Fin 2) → ℂ)
      (volume.map ((↑) : (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) →
        EuclideanSpace ℝ (Fin 2))) ⊤).waveFrontSet =
      ((ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ
        (((ℝ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :
          Set (EuclideanSpace ℝ (Fin 2))) \ {0}) := by
  rw [waveFrontSet_ofFun_one_map_subtype, Opens.coe_top, univ_inter,
    show (ℝ ∙ planeE0)ᗮ = ℝ ∙ planeE1 from orthogonal_span_planeE0]

/-- Consequently, `(0, e_1) ∈ WF(T_V)`, witnessing sharpness of `Char_m(P, Ω)` in
`waveFrontSet_subset_constDiffOp_union_charSet`. -/
theorem waveFrontSet_surface_e0_nonempty :
    ((0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 1 (1 : ℝ)) ∈
      (ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (1 : EuclideanSpace ℝ (Fin 2) → ℂ)
        (volume.map ((↑) : (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) →
          EuclideanSpace ℝ (Fin 2))) ⊤).waveFrontSet := by
  rw [waveFrontSet_surface_e0]
  exact ⟨Submodule.zero_mem _, Submodule.mem_span_singleton_self planeE1, planeE1_ne_zero⟩
end PlaneCharacteristicWitness
end Witnesses
end Distribution
