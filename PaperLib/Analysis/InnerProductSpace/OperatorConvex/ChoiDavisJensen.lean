module

public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Kantorovich
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Bernstein
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining

/-!
# Isometric Compressions, Choi–Davis–Jensen, and Reverse Operator Inequalities

Operator Jensen and reverse operator Jensen inequalities on complex Hilbert spaces:

1. **Hansen–Pedersen isometric compression and finite POVM operator Jensen**:
   `PaperLib.ContinuousLinearMap.conjAdjointPositiveLinearMap`, spectral preservation under linear
   isometries ($V^* V = \mathbf{1}$), $f(V^* D V) \le V^* f(D) V$ for operator convex $f$, and
   $f(\sum_i t_i P_i) \le \sum_i f(t_i) P_i$ for $\sum_i P_i = \mathbf{1}$, $P_i \ge 0$.
2. **Choi–Davis–Jensen and positive-map vector Jensen**:
   for unital positive $\Phi \colon \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{K})$,
   $f(\Phi(A)) \le \Phi(f(A))$ for operator convex $f$ (via Bernstein operator partitions of unity)
   and $f(\mathrm{Re}\langle \Phi(A) x, x \rangle) \le \mathrm{Re}\langle \Phi(f(A)) x, x \rangle$
   for continuous scalar-convex $f$ and $\|x\| = 1$.
3. **Mićić–Pečarić–Seo–Tominaga reverse bounds, operator Kantorovich, and Furuta's inequality**:
   secant and power-chord (`PaperLib.ContinuousLinearMap.powerChord`) bounds on $[m, M]$, additive
   and two-sided multiplicative Mićić–Pečarić reverse bounds, generalized Kantorovich power bounds,
   the classic operator Kantorovich inequality
   $\Phi(A)^{-1} \le \Phi(A^{-1}) \le \frac{(M + m)^2}{4 M m} \Phi(A)^{-1}$, and Furuta's
   order-preserving power inequality $A^r \le K(m, M, r) B^r$.

## Main definitions

- `PaperLib.ContinuousLinearMap.conjAdjointPositiveLinearMap`: adjoint-compression positive linear
  map $X \mapsto V^* X V$.
- `PaperLib.ContinuousLinearMap.powerChord`: power-chord operator $W_{f, t}(A)$ interpolating
  between $f(A)$ and the affine secant operator on $[m, M]$.

## Main results

- `PaperLib.ContinuousLinearMap.conjAdjointPositiveLinearMap_def`,
  `PaperLib.ContinuousLinearMap.conjAdjointPositiveLinearMap_apply`,
  `PaperLib.ContinuousLinearMap.isSelfAdjoint_adjoint_comp`,
  `PaperLib.ContinuousLinearMap.spectrum_adjoint_comp_subset`,
  `PaperLib.ContinuousLinearMap.IsOperatorConvexOn.cfc_adjoint_comp_le`,
  `PaperLib.ContinuousLinearMap.isSelfAdjoint_sum_smul`,
  `PaperLib.ContinuousLinearMap.spectrum_sum_smul_subset`,
  `PaperLib.ContinuousLinearMap.IsOperatorConvexOn.cfc_sum_smul_le`.
- `PaperLib.PositiveLinearMap.cfc_apply_le`,
  `PaperLib.PositiveLinearMap.apply_re_inner_le_re_inner_apply_cfc`.
- `PaperLib.ContinuousLinearMap.powerChord_def`,
  `PaperLib.ContinuousLinearMap.cfc_le_secant`,
  `PaperLib.ContinuousLinearMap.cfc_le_powerChord`,
  `PaperLib.ContinuousLinearMap.powerChord_le_secant`.
- `PaperLib.PositiveLinearMap.apply_cfc_le_secant`,
  `PaperLib.PositiveLinearMap.secant_apply_le_sSup_add_smul`,
  `PaperLib.PositiveLinearMap.apply_cfc_le_sSup_add_smul`,
  `PaperLib.PositiveLinearMap.apply_cfc_le_apply_powerChord`,
  `PaperLib.PositiveLinearMap.apply_powerChord_le_secant`,
  `PaperLib.PositiveLinearMap.apply_powerChord_le_sSup_add_smul`,
  `PaperLib.PositiveLinearMap.micic_pecaric_bounds`,
  `PaperLib.PositiveLinearMap.apply_rpow_le_kantorovichConstant_smul`,
  `PaperLib.PositiveLinearMap.apply_rpow_le_kantorovichDiffConstant_add`,
  `PaperLib.PositiveLinearMap.apply_powerChord_rpow_le_kantorovichConstant_smul`,
  `PaperLib.PositiveLinearMap.apply_powerChord_rpow_le_kantorovichDiffConstant_add`,
  `PaperLib.PositiveLinearMap.inverse_apply_le_apply_inverse`,
  `PaperLib.PositiveLinearMap.apply_inverse_le_kantorovich`.
- `PaperLib.ContinuousLinearMap.secant_le_sSup_add_smul_cfc_of_le`,
  `PaperLib.ContinuousLinearMap.cfc_le_sSup_add_smul_cfc_of_le`,
  `PaperLib.ContinuousLinearMap.powerChord_le_sSup_add_smul_cfc_of_le`,
  `PaperLib.ContinuousLinearMap.rpow_le_kantorovichConstant_smul_rpow`,
  `PaperLib.ContinuousLinearMap.rpow_le_ite_kantorovichConstant_smul_rpow`,
  `PaperLib.ContinuousLinearMap.rpow_le_kantorovichDiffConstant_add_rpow`,
  `PaperLib.ContinuousLinearMap.powerChord_rpow_le_kantorovichConstant_smul_rpow`,
  `PaperLib.ContinuousLinearMap.powerChord_rpow_le_kantorovichDiffConstant_add_rpow`.

## References

- Man-Duen Choi, *A Schwarz inequality for positive linear maps on $C^*$-algebras*, Illinois J.
  Math. 18 (1974), 565–574 (DOI: 10.1215/ijm/1256051007).
- Chandler Davis, *A Schwarz inequality for convex operator functions*, Proc. Amer. Math. Soc. 8
  (1957), 42–44 (DOI: 10.1090/s0002-9939-1957-0084120-4).
- Jadranka Mićić, Josip Pečarić, and Yuki Seo, *Complementary inequalities to inequalities of
  Jensen and Ando based on the Mond–Pečarić method*, Linear Algebra Appl. 318 (2000), 87–107
  (DOI: 10.1016/s0024-3795(00)00160-9).
* Seyyed Saeid Hashemi Karouei, Mohammad Sadegh Asgari, Mohsen Shah Hosseini, *On Reversing
  Operator Choi-Davis-Jensen inequality*, arXiv:2104.02350 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace ComplexOrder Topology unitInterval

namespace PaperLib

/-! ### Real CFC helpers and intertwining across complex Hilbert spaces -/

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

private lemma re_inner_real_smul_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (r : ℝ) (u v : E) :
    RCLike.re ⟪r • u, v⟫_ℂ = r * RCLike.re ⟪u, v⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r u, inner_smul_left]
  simp

private lemma spectrum_smul_one_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (r : ℝ) :
    spectrum ℝ (r • (1 : E →L[ℂ] E)) ⊆ {r} := by
  rw [← Algebra.algebraMap_eq_smul_one]
  intro x hx
  rw [spectrum.mem_iff] at hx
  rw [Set.mem_singleton_iff]
  by_contra hne
  apply hx
  rw [← map_sub]
  exact (IsUnit.mk0 (x - r) (sub_ne_zero.mpr hne)).map (algebraMap ℝ (E →L[ℂ] E))

private lemma cfc_smul_one_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (f : ℝ → ℝ) (r : ℝ) :
    cfc f (r • (1 : E →L[ℂ] E)) = f r • (1 : E →L[ℂ] E) := by
  have hsub : spectrum ℝ (r • (1 : E →L[ℂ] E)) ⊆ {r} := spectrum_smul_one_subset r
  have heq : (spectrum ℝ (r • (1 : E →L[ℂ] E))).EqOn f (fun _ ↦ f r) :=
    fun x hx ↦ congr_arg f (Set.mem_singleton_iff.mp (hsub hx))
  have hsa : IsSelfAdjoint (r • (1 : E →L[ℂ] E)) :=
    (IsSelfAdjoint.all r).smul (IsSelfAdjoint.one _)
  rw [cfc_congr heq, cfc_const (f r) _ hsa, Algebra.algebraMap_eq_smul_one]

private lemma cfc_affine_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (a b : ℝ) {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) :
    cfc (fun s : ℝ ↦ a * s + b) A = a • A + b • (1 : E →L[ℂ] E) := by
  rw [cfc_add (fun s : ℝ ↦ a * s) (fun _ : ℝ ↦ b) (a := A) (by fun_prop) continuousOn_const,
    cfc_const_mul_id a A hA, cfc_const b A hA, Algebra.algebraMap_eq_smul_one]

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

private lemma nontrivial_dom_of_unital
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [Nontrivial K] (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1) : Nontrivial H := by
  by_contra hHsub
  rw [not_nontrivial_iff_subsingleton] at hHsub
  have h10 : (1 : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
  have hK10 : (1 : K →L[ℂ] K) = 0 := by rw [← hΦ, h10, map_zero]
  exact one_ne_zero hK10

/-! ### Hansen–Pedersen isometric compression and finite POVM operator Jensen inequalities -/

section Compression

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- Adjoint-compression positive $\mathbb{C}$-linear map
$X \mapsto V^* X V$ from $\mathcal{B}(\widehat{\mathcal{K}})$ to $\mathcal{B}(\mathcal{K})$
associated with a bounded operator $V \in \mathcal{B}(\mathcal{K}, \widehat{\mathcal{K}})$. -/
@[expose] def conjAdjointPositiveLinearMap (V : K →L[ℂ] K') :
    (K' →L[ℂ] K') →ₚ[ℂ] (K →L[ℂ] K) :=
  _root_.PositiveLinearMap.mk₀
    { toFun := fun X ↦ V.adjoint.comp (X.comp V)
      map_add' := fun X Y ↦ by simp only [add_comp, comp_add]
      map_smul' := fun c X ↦ by simp only [smul_comp, comp_smul, RingHom.id_apply] }
    fun X hX ↦ by
      let S : K' →L[ℂ] K' := CFC.sqrt X
      have hS_pos := nonneg_iff_isPositive.mp (CFC.sqrt_nonneg X)
      have hSS : S.comp S = X := CFC.sqrt_mul_sqrt_self X hX
      rw [nonneg_iff_isPositive, isPositive_def']
      refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun ξ ζ ↦ ?_, fun ξ ↦ ?_⟩
      · change ⟪V.adjoint (X (V ξ)), ζ⟫_ℂ = ⟪ξ, V.adjoint (X (V ζ))⟫_ℂ
        rw [adjoint_inner_left, adjoint_inner_right]
        exact (isSelfAdjoint_iff_isSymmetric.mp
          (IsSelfAdjoint.of_nonneg hX)) (V ξ) (V ζ)
      · rw [reApplyInnerSelf_apply]
        change 0 ≤ RCLike.re ⟪V.adjoint (X (V ξ)), ξ⟫_ℂ
        rw [adjoint_inner_left, ← hSS, comp_apply, hS_pos.inner_left_eq_inner_right (S (V ξ)) (V ξ),
          inner_self_eq_norm_sq]
        exact sq_nonneg _

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.conjAdjointPositiveLinearMap` on
elements. -/
theorem conjAdjointPositiveLinearMap_def (V : K →L[ℂ] K') (X : K' →L[ℂ] K') :
    conjAdjointPositiveLinearMap V X = V.adjoint.comp (X.comp V) := rfl

@[simp, grind =]
theorem conjAdjointPositiveLinearMap_apply (V : K →L[ℂ] K') (X : K' →L[ℂ] K') :
    conjAdjointPositiveLinearMap V X = V.adjoint.comp (X.comp V) := rfl

/-- Compressing a self-adjoint operator $D \in \mathcal{B}(\widehat{\mathcal{K}})$ by any bounded
linear operator $V \in \mathcal{B}(\mathcal{K}, \widehat{\mathcal{K}})$ yields a self-adjoint
operator $V^* D V \in \mathcal{B}(\mathcal{K})$. -/
theorem isSelfAdjoint_adjoint_comp (V : K →L[ℂ] K') {D : K' →L[ℂ] K'} (hD : IsSelfAdjoint D) :
    IsSelfAdjoint (V.adjoint.comp (D.comp V)) :=
  PositiveLinearMap.isSelfAdjoint_apply (conjAdjointPositiveLinearMap V) hD

/-- If $V \in \mathcal{B}(\mathcal{K}, \widehat{\mathcal{K}})$ is a linear isometry
($V^* V = \mathbf{1}_{\mathcal{K}}$) and $D \in \mathcal{B}(\widehat{\mathcal{K}})$ is self-adjoint
with $\sigma_{\mathbb{R}}(D) \subseteq J$ for a convex set $J \subseteq \mathbb{R}$, then
$\sigma_{\mathbb{R}}(V^* D V) \subseteq J$. -/
theorem spectrum_adjoint_comp_subset {J : Set ℝ} (hJ : Convex ℝ J)
    {V : K →L[ℂ] K'} (hV : V.adjoint.comp V = 1)
    {D : K' →L[ℂ] K'} (hD : IsSelfAdjoint D) (hsD : spectrum ℝ D ⊆ J) :
    spectrum ℝ (V.adjoint.comp (D.comp V)) ⊆ J := by
  have hunital : conjAdjointPositiveLinearMap V 1 = 1 := by
    rw [conjAdjointPositiveLinearMap_apply, one_def, id_comp, hV]
  exact PositiveLinearMap.spectrum_apply_subset_of_convex (conjAdjointPositiveLinearMap V)
    hunital hJ hD hsD

end Compression

universe u v

/-- **Hansen–Pedersen isometric compression inequality**: if $J \subseteq \mathbb{R}$ is convex,
$f \colon \mathbb{R} \to \mathbb{R}$ is operator convex on $J$ at Hilbert-space universe level `v`,
$V \in \mathcal{B}(\mathcal{K}, \widehat{\mathcal{K}})$ satisfies $V^* V = \mathbf{1}_{\mathcal{K}}$
with $\widehat{\mathcal{K}}$ in `Type v`, and $D \in \mathcal{B}(\widehat{\mathcal{K}})$ is
self-adjoint with $\sigma_{\mathbb{R}}(D) \subseteq J$, then
$f(V^* D V) \le V^* f(D) V$ in the Loewner partial order on $\mathcal{B}(\mathcal{K})$. -/
theorem IsOperatorConvexOn.cfc_adjoint_comp_le {J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn.{v} J f) (hJ : Convex ℝ J)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {K' : Type v} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {V : K →L[ℂ] K'} (hV : V.adjoint.comp V = 1)
    {D : K' →L[ℂ] K'} (hD : IsSelfAdjoint D) (hsD : spectrum ℝ D ⊆ J) :
    cfc f (V.adjoint.comp (D.comp V)) ≤ V.adjoint.comp ((cfc f D).comp V) := by
  let P : K' →L[ℂ] K' := V.comp V.adjoint
  have hP_mul : P * P = P := by
    change (V.comp V.adjoint).comp (V.comp V.adjoint) = V.comp V.adjoint
    rw [comp_assoc, ← comp_assoc V.adjoint V, hV, one_def, id_comp]
  have hP_sa : IsSelfAdjoint P := by
    rw [IsSelfAdjoint]
    change (V.comp V.adjoint).adjoint = V.comp V.adjoint
    rw [adjoint_comp, adjoint_adjoint]
  let U : K' →L[ℂ] K' := P + P - 1
  have hU_sa : IsSelfAdjoint U := (hP_sa.add hP_sa).sub (IsSelfAdjoint.one _)
  have hUU : U * U = 1 := by
    dsimp only [U]
    simp only [sub_mul, mul_sub, add_mul, mul_add, hP_mul, mul_one, one_mul]
    abel
  have hUV : U.comp V = V := by
    have hPV : P.comp V = V := by
      dsimp only [P]
      rw [comp_assoc, hV, one_def, comp_id]
    dsimp only [U]
    rw [sub_comp, add_comp, one_def, id_comp, hPV, add_sub_cancel_right]
  have hVU : V.adjoint.comp U = V.adjoint := by
    have hVP : V.adjoint.comp P = V.adjoint := by
      dsimp only [P]
      rw [← comp_assoc, hV, one_def, id_comp]
    dsimp only [U]
    rw [comp_sub, comp_add, one_def, comp_id, hVP, add_sub_cancel_right]
  let conjU : (K' →L[ℂ] K') ≃ₐ[ℝ] (K' →L[ℂ] K') :=
    { toFun := fun X ↦ U * X * U
      invFun := fun X ↦ U * X * U
      left_inv := fun X ↦ by
        calc U * (U * X * U) * U = (U * U) * X * (U * U) := by simp only [mul_assoc]
          _ = X := by rw [hUU, one_mul, mul_one]
      right_inv := fun X ↦ by
        calc U * (U * X * U) * U = (U * U) * X * (U * U) := by simp only [mul_assoc]
          _ = X := by rw [hUU, one_mul, mul_one]
      map_mul' := fun X Y ↦ by
        calc U * (X * Y) * U = U * X * (U * U) * Y * U := by
              rw [hUU, mul_one]; simp only [mul_assoc]
          _ = (U * X * U) * (U * Y * U) := by simp only [mul_assoc]
      map_add' := fun X Y ↦ by simp only [mul_add, add_mul]
      map_smul' := fun r X ↦ by
        simp only [mul_smul_comm, smul_mul_assoc] }
  have hUDU_sa : IsSelfAdjoint (U * D * U) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hU_sa.star_eq, hD.star_eq, mul_assoc]
  have hsUDU : spectrum ℝ (U * D * U) ⊆ J := by
    have hsp : spectrum ℝ (conjU D) = spectrum ℝ D := AlgEquiv.spectrum_eq conjU D
    exact hsp ▸ hsD
  have hU_intertwine : U ∘L (U * D * U) = D ∘L U := by
    change U * (U * D * U) = D * U
    calc U * (U * D * U) = (U * U) * D * U := by simp only [mul_assoc]
      _ = D * U := by rw [hUU, one_mul]
  have hcfc_UDU : cfc f (U * D * U) = U * cfc f D * U := by
    have hint := comp_cfc_real_eq_cfc_comp U hUDU_sa hD hU_intertwine f
      (hf.continuousOn.mono hsUDU) (hf.continuousOn.mono hsD)
    change U * cfc f (U * D * U) = cfc f D * U at hint
    calc cfc f (U * D * U) = (U * U) * cfc f (U * D * U) := by rw [hUU, one_mul]
      _ = U * (U * cfc f (U * D * U)) := by rw [mul_assoc]
      _ = U * cfc f D * U := by rw [hint, mul_assoc]
  let A : K →L[ℂ] K := V.adjoint.comp (D.comp V)
  have hA_sa : IsSelfAdjoint A := isSelfAdjoint_adjoint_comp V hD
  have hsA : spectrum ℝ A ⊆ J := spectrum_adjoint_comp_subset hJ hV hD hsD
  let T : K' →L[ℂ] K' := (1 - (1 / 2 : ℝ)) • D + (1 / 2 : ℝ) • (U * D * U)
  have hT_sa : IsSelfAdjoint T :=
    ((IsSelfAdjoint.all (1 - (1 / 2 : ℝ))).smul hD).add
      ((IsSelfAdjoint.all (1 / 2 : ℝ)).smul hUDU_sa)
  have hsT : spectrum ℝ T ⊆ J :=
    spectrum_convex_combo_subset hJ hD hUDU_sa hsD hsUDU (by norm_num) (by norm_num)
  have hV_intertwine : V ∘L A = T ∘L V := by
    have hUDUV : (U * D * U).comp V = P.comp (D.comp V) + P.comp (D.comp V) - D.comp V := by
      change U.comp (D.comp (U.comp V)) = P.comp (D.comp V) + P.comp (D.comp V) - D.comp V
      rw [hUV]; dsimp only [U]; rw [sub_comp, add_comp, one_def, id_comp]
    have hVA : V.comp A = P.comp (D.comp V) := by dsimp only [A, P]; rw [comp_assoc]
    dsimp only [T]
    rw [add_comp, smul_comp, smul_comp, hUDUV, hVA]
    ext ξ; simp only [add_apply, sub_apply, smul_apply]; module
  have hcfc_intertwine := comp_cfc_real_eq_cfc_comp V hA_sa hT_sa hV_intertwine f
    (hf.continuousOn.mono hsA) (hf.continuousOn.mono hsT)
  have hcfc_A : cfc f A = V.adjoint.comp ((cfc f T).comp V) := by
    calc cfc f A = (V.adjoint.comp V).comp (cfc f A) := by rw [hV, one_def, id_comp]
      _ = V.adjoint.comp (V ∘L cfc f A) := by rw [comp_assoc]
      _ = V.adjoint.comp ((cfc f T).comp V) := by rw [hcfc_intertwine]
  have hop : cfc f T ≤ (1 - (1 / 2 : ℝ)) • cfc f D + (1 / 2 : ℝ) • cfc f (U * D * U) :=
    hf.apply_le hD hUDU_sa hsD hsUDU (by norm_num) (by norm_num)
  have hmon := OrderHomClass.mono (conjAdjointPositiveLinearMap V) hop
  rw [conjAdjointPositiveLinearMap_apply, conjAdjointPositiveLinearMap_apply, ← hcfc_A,
    hcfc_UDU] at hmon
  have hRHS : V.adjoint.comp
      (((1 - (1 / 2 : ℝ)) • cfc f D + (1 / 2 : ℝ) • (U * cfc f D * U)).comp V) =
      V.adjoint.comp ((cfc f D).comp V) := by
    have hconj_U : V.adjoint.comp ((U * cfc f D * U).comp V) =
        V.adjoint.comp ((cfc f D).comp V) := by
      change V.adjoint.comp ((U.comp ((cfc f D).comp U)).comp V) =
        V.adjoint.comp ((cfc f D).comp V)
      rw [comp_assoc, comp_assoc, hUV, ← comp_assoc V.adjoint U, hVU]
    have hlin : V.adjoint.comp
        (((1 - (1 / 2 : ℝ)) • cfc f D + (1 / 2 : ℝ) • (U * cfc f D * U)).comp V) =
        (1 - (1 / 2 : ℝ)) • V.adjoint.comp ((cfc f D).comp V) +
          (1 / 2 : ℝ) • V.adjoint.comp ((U * cfc f D * U).comp V) := by
      ext ξ
      simp only [comp_apply, add_apply, smul_apply, map_add, map_smul_of_tower]
    rw [hlin, hconj_U, ← add_smul]
    norm_num
  rwa [hRHS] at hmon

section FinitePOVM

/-- Any finite real linear combination $\sum_i t_i P_i$ of self-adjoint operators
$P_i \in \mathcal{B}(\mathcal{K})$ is self-adjoint. -/
theorem isSelfAdjoint_sum_smul
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} [Fintype ι] {P : ι → K →L[ℂ] K} (hP : ∀ i, IsSelfAdjoint (P i))
    (t : ι → ℝ) : IsSelfAdjoint (∑ i, t i • P i) := by
  rw [IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ((IsSelfAdjoint.all (t i)).smul (hP i)).star_eq

/-- Real spectral containment for a finite positive-operator partition of unity: if
$P_1, \dots, P_n \ge 0$ satisfy $\sum_i P_i = \mathbf{1}_{\mathcal{K}}$ and $t_i \in J$ for a
convex set $J \subseteq \mathbb{R}$, then $\sigma_{\mathbb{R}}(\sum_i t_i P_i) \subseteq J$. -/
theorem spectrum_sum_smul_subset
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {P : Fin n → K →L[ℂ] K} (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    {J : Set ℝ} (hJ : Convex ℝ J) {t : Fin n → ℝ} (ht : ∀ i, t i ∈ J) :
    spectrum ℝ (∑ i, t i • P i) ⊆ J := by
  obtain hK | hK := subsingleton_or_nontrivial K
  · intro x hx
    exact (hx (isUnit_of_subsingleton _)).elim
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h10 : (1 : K →L[ℂ] K) = 0 := by rw [← hsum, hempty, Finset.sum_empty]
      exact one_ne_zero h10
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ t hne
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ t hne
    have hsa : IsSelfAdjoint (∑ i, t i • P i) :=
      isSelfAdjoint_sum_smul (fun i ↦ IsSelfAdjoint.of_nonneg (hP i)) t
    have hlow : t i_min • (1 : K →L[ℂ] K) ≤ ∑ i, t i • P i := by
      rw [← hsum, Finset.smul_sum]
      exact Finset.sum_le_sum fun i _ ↦ smul_le_smul_of_nonneg_right (hi_min i (Finset.mem_univ i))
        (hP i)
    have hhigh : ∑ i, t i • P i ≤ t i_max • (1 : K →L[ℂ] K) := by
      rw [← hsum, Finset.smul_sum]
      exact Finset.sum_le_sum fun i _ ↦ smul_le_smul_of_nonneg_right (hi_max i (Finset.mem_univ i))
        (hP i)
    exact ((spectrum_subset_Icc_iff hsa).mpr ⟨hlow, hhigh⟩).trans
      (hJ.ordConnected.out (ht i_min) (ht i_max))

/-- **Finite POVM operator Jensen inequality**: if $J \subseteq \mathbb{R}$ is convex, $f$ is
operator convex on $J$ at Hilbert-space universe level `v`,
$P_1, \dots, P_n \in \mathcal{B}(\mathcal{K})$ satisfy $P_i \ge 0$ and
$\sum_i P_i = \mathbf{1}_{\mathcal{K}}$, and $t_1, \dots, t_n \in J$, then
$f(\sum_i t_i P_i) \le \sum_i f(t_i) P_i$. -/
theorem IsOperatorConvexOn.cfc_sum_smul_le {J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn.{v} J f) (hJ : Convex ℝ J)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {P : Fin n → K →L[ℂ] K} (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    {t : Fin n → ℝ} (ht : ∀ i, t i ∈ J) :
    cfc f (∑ i, t i • P i) ≤ ∑ i, f (t i) • P i := by
  rcases n with _ | m
  · have h10 : (1 : K →L[ℂ] K) = 0 := by simpa using hsum.symm
    have : Subsingleton (K →L[ℂ] K) := subsingleton_of_zero_eq_one h10.symm
    exact le_of_eq (Subsingleton.elim _ _)
  · let K' : Type v := PiLp 2 (fun _ : Fin (m + 1) ↦ K)
    let e : K' ≃L[ℂ] (Fin (m + 1) → K) := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (m + 1) ↦ K)
    let V : K →L[ℂ] K' := e.symm.toContinuousLinearMap.comp
      (_root_.ContinuousLinearMap.pi fun i : Fin (m + 1) ↦ CFC.sqrt (P i))
    have hV_apply (ξ : K) (i : Fin (m + 1)) : (V ξ) i = CFC.sqrt (P i) ξ := rfl
    let diagOp (c : Fin (m + 1) → ℝ) : K' →L[ℂ] K' :=
      e.symm.toContinuousLinearMap.comp
        (_root_.ContinuousLinearMap.pi fun i : Fin (m + 1) ↦
          (c i • (1 : K →L[ℂ] K)).comp (PiLp.proj 2 (fun _ : Fin (m + 1) ↦ K) i))
    have hdiag_apply (c : Fin (m + 1) → ℝ) (η : K') (i : Fin (m + 1)) :
        (diagOp c η) i = c i • η i := rfl
    have hdiag_sa (c : Fin (m + 1) → ℝ) : IsSelfAdjoint (diagOp c) := by
      rw [isSelfAdjoint_iff_isSymmetric]
      intro η ζ
      change ⟪diagOp c η, ζ⟫_ℂ = ⟪η, diagOp c ζ⟫_ℂ
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdiag_apply, hdiag_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
        RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right,
        RCLike.conj_ofReal]
    have hV_adj_diag (c : Fin (m + 1) → ℝ) :
        V.adjoint.comp ((diagOp c).comp V) = ∑ i, c i • P i := by
      refine _root_.ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun ζ ↦ ?_
      rw [comp_apply, comp_apply, adjoint_inner_left, PiLp.inner_apply, sum_apply, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdiag_apply, hV_apply, hV_apply, smul_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
        inner_smul_left, inner_smul_left]
      have hsq : ⟪CFC.sqrt (P i) ξ, CFC.sqrt (P i) ζ⟫_ℂ = ⟪P i ξ, ζ⟫_ℂ := by
        have hpos := nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (P i))
        rw [← hpos.inner_left_eq_inner_right, ← mul_apply_eq_comp,
          CFC.sqrt_mul_sqrt_self (P i) (hP i)]
      rw [hsq]
    have hV_iso : V.adjoint.comp V = 1 := by
      have h1 := hV_adj_diag (fun _ ↦ 1)
      have hdiag1 : diagOp (fun _ ↦ 1) = 1 := by ext η i; simp [hdiag_apply]
      rw [hdiag1, one_def, id_comp] at h1
      simpa [hsum] using h1
    let D : K' →L[ℂ] K' := diagOp t
    have hD_sa : IsSelfAdjoint D := hdiag_sa t
    have hsD : spectrum ℝ D ⊆ J := by
      have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ t hne
      obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ t hne
      have hlow : t i_min • (1 : K' →L[ℂ] K') ≤ D := by
        rw [le_iff_re_inner_le ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)) hD_sa]
        intro η
        rw [smul_apply, one_apply_eq_self, re_inner_real_smul_left, PiLp.inner_apply,
          PiLp.inner_apply, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hdiag_apply, re_inner_real_smul_left]
        exact mul_le_mul_of_nonneg_right (hi_min i (Finset.mem_univ i))
          (by rw [inner_self_eq_norm_sq]; positivity)
      have hhigh : D ≤ t i_max • (1 : K' →L[ℂ] K') := by
        rw [le_iff_re_inner_le hD_sa ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))]
        intro η
        rw [smul_apply, one_apply_eq_self, re_inner_real_smul_left, PiLp.inner_apply,
          PiLp.inner_apply, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hdiag_apply, re_inner_real_smul_left]
        exact mul_le_mul_of_nonneg_right (hi_max i (Finset.mem_univ i))
          (by rw [inner_self_eq_norm_sq]; positivity)
      exact ((spectrum_subset_Icc_iff hD_sa).mpr ⟨hlow, hhigh⟩).trans
        (hJ.ordConnected.out (ht i_min) (ht i_max))
    have hcfc_D : cfc f D = diagOp (fun i ↦ f (t i)) := by
      ext η i
      have hproj_int : (PiLp.proj 2 (fun _ : Fin (m + 1) ↦ K) i) ∘L D =
          (t i • (1 : K →L[ℂ] K)) ∘L (PiLp.proj 2 (fun _ : Fin (m + 1) ↦ K) i) := by
        ext ζ; rfl
      have hti_sa : IsSelfAdjoint (t i • (1 : K →L[ℂ] K)) :=
        (IsSelfAdjoint.all (t i)).smul (IsSelfAdjoint.one _)
      have hti_spec : spectrum ℝ (t i • (1 : K →L[ℂ] K)) ⊆ J :=
        (spectrum_smul_one_subset (t i)).trans (Set.singleton_subset_iff.mpr (ht i))
      have hint := comp_cfc_real_eq_cfc_comp (PiLp.proj 2 (fun _ : Fin (m + 1) ↦ K) i)
        hD_sa hti_sa hproj_int f (hf.continuousOn.mono hsD) (hf.continuousOn.mono hti_spec)
      have hpt := congr_arg (fun T : K' →L[ℂ] K ↦ T η) hint
      rw [comp_apply, comp_apply, cfc_smul_one_real, smul_apply, one_apply_eq_self] at hpt
      exact hpt
    have hcomp := hf.cfc_adjoint_comp_le hJ hV_iso hD_sa hsD
    rw [hV_adj_diag t, hcfc_D, hV_adj_diag (fun i ↦ f (t i))] at hcomp
    exact hcomp

end FinitePOVM

end ContinuousLinearMap

/-! ### Choi–Davis–Jensen inequality and positive-map vector Jensen inequality -/

namespace PositiveLinearMap

universe u v

private lemma sum_bernstein_eval {n : ℕ} (hn : n ≠ 0) (u : ℝ) :
    ∑ k : Fin (n + 1), (k : ℝ) / (n : ℝ) *
      ((n.choose (k : ℕ) : ℝ) * u ^ (k : ℕ) * (1 - u) ^ (n - (k : ℕ))) = u := by
  have h1 := congr_arg (Polynomial.aeval u) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [map_sum, nsmul_eq_mul, Polynomial.coe_aeval_eq_eval, Polynomial.eval_X,
    bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one] at h1
  have h2 : ∑ k : Fin (n + 1), (k : ℝ) *
      ((n.choose (k : ℕ) : ℝ) * u ^ (k : ℕ) * (1 - u) ^ (n - (k : ℕ))) = (n : ℝ) * u := by
    rwa [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) *
      ((n.choose k : ℝ) * u ^ k * (1 - u) ^ (n - k)))]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc ∑ k : Fin (n + 1), (k : ℝ) / (n : ℝ) *
        ((n.choose (k : ℕ) : ℝ) * u ^ (k : ℕ) * (1 - u) ^ (n - (k : ℕ)))
      = (∑ k : Fin (n + 1), (k : ℝ) *
          ((n.choose (k : ℕ) : ℝ) * u ^ (k : ℕ) * (1 - u) ^ (n - (k : ℕ)))) / (n : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ((n : ℝ) * u) / (n : ℝ) := by rw [h2]
    _ = u := mul_div_cancel_left₀ u hnR

private lemma sum_bernstein_one (n : ℕ) (u : ℝ) :
    ∑ k : Fin (n + 1),
      ((n.choose (k : ℕ) : ℝ) * u ^ (k : ℕ) * (1 - u) ^ (n - (k : ℕ))) = 1 := by
  have h1 := congr_arg (Polynomial.aeval u) (bernsteinPolynomial.sum ℝ n)
  simp only [map_sum, map_one, Polynomial.coe_aeval_eq_eval, bernsteinPolynomial,
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X] at h1
  rwa [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    (n.choose k : ℝ) * u ^ k * (1 - u) ^ (n - k))]

/-- **Choi–Davis–Jensen inequality**: for any unital positive $\mathbb{C}$-linear map
$\Phi \colon \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{K})$ between complex Hilbert spaces,
any convex set $J \subseteq \mathbb{R}$, any operator convex function $f \colon \mathbb{R} \to
\mathbb{R}$ on $J$ (at Hilbert-space universe level `v` of $\mathcal{K}$), and any self-adjoint
operator $A \in \mathcal{B}(\mathcal{H})$ with $\sigma_{\mathbb{R}}(A) \subseteq J$, one has
$f(\Phi(A)) \le \Phi(f(A))$. -/
theorem cfc_apply_le
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ContinuousLinearMap.IsOperatorConvexOn.{v} J f)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ J) :
    cfc f (Φ A) ≤ Φ (cfc f A) := by
  obtain hK | hK := subsingleton_or_nontrivial K
  · have : Subsingleton (K →L[ℂ] K) := inferInstance
    exact le_of_eq (Subsingleton.elim _ _)
  · have hH : Nontrivial H := ContinuousLinearMap.nontrivial_dom_of_unital Φ hΦ
    have hKA_cpct : IsCompact (spectrum ℝ A) := ContinuousFunctionalCalculus.isCompact_spectrum A
    have hKA_ne : (spectrum ℝ A).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty A hA
    let m₀ : ℝ := sInf (spectrum ℝ A)
    let M₀ : ℝ := sSup (spectrum ℝ A)
    have hm₀_mem : m₀ ∈ spectrum ℝ A := hKA_cpct.sInf_mem hKA_ne
    have hM₀_mem : M₀ ∈ spectrum ℝ A := hKA_cpct.sSup_mem hKA_ne
    have hsub_Icc : spectrum ℝ A ⊆ Set.Icc m₀ M₀ :=
      fun s hs ↦ ⟨csInf_le hKA_cpct.bddBelow hs, le_csSup hKA_cpct.bddAbove hs⟩
    have hIcc_J : Set.Icc m₀ M₀ ⊆ J := hJ.ordConnected.out (hspec hm₀_mem) (hspec hM₀_mem)
    rcases eq_or_lt_of_le (hsub_Icc hm₀_mem).2 with hEq | hLt
    · have hIcc_le : m₀ • (1 : H →L[ℂ] H) ≤ A ∧ A ≤ m₀ • (1 : H →L[ℂ] H) :=
        (ContinuousLinearMap.spectrum_subset_Icc_iff hA).mp (hEq ▸ hsub_Icc)
      have hA_eq : A = m₀ • (1 : H →L[ℂ] H) := le_antisymm hIcc_le.2 hIcc_le.1
      rw [hA_eq, Φ.map_smul_of_tower, hΦ, ContinuousLinearMap.cfc_smul_one_real,
        ContinuousLinearMap.cfc_smul_one_real, Φ.map_smul_of_tower, hΦ]
    · have hMm : 0 < M₀ - m₀ := sub_pos.mpr hLt
      let uMap : ℝ → ℝ := fun s ↦ (s - m₀) / (M₀ - m₀)
      have huMap_mem : ∀ s ∈ Set.Icc m₀ M₀, uMap s ∈ I := fun s hs ↦
        ⟨div_nonneg (sub_nonneg.mpr hs.1) hMm.le, (div_le_one hMm).mpr (by linarith [hs.2])⟩
      let p (n : ℕ) (k : Fin (n + 1)) : ℝ → ℝ := fun s ↦
        (n.choose (k : ℕ) : ℝ) * (uMap s) ^ (k : ℕ) * (1 - uMap s) ^ (n - (k : ℕ))
      let t (n : ℕ) (k : Fin (n + 1)) : ℝ := m₀ + ((k : ℝ) / (n : ℝ)) * (M₀ - m₀)
      have ht_mem (n : ℕ) (hn : n ≠ 0) (k : Fin (n + 1)) : t n k ∈ J := by
        apply hIcc_J
        have hk0 : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hk1 : (k : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (Nat.cast_le.mpr k.is_le)
        exact ⟨by nlinarith, by nlinarith⟩
      have hp_cont (n : ℕ) (k : Fin (n + 1)) : Continuous (p n k) := by
        dsimp only [p, uMap]; fun_prop
      let B (n : ℕ) : ℝ → ℝ := fun s ↦ ∑ k : Fin (n + 1), f (t n k) * p n k s
      have hB_cont (n : ℕ) : Continuous (B n) := by
        dsimp only [B]
        fun_prop
      have hineq (n : ℕ) (hn : n ≠ 0) : cfc f (Φ A) ≤ Φ (cfc (B n) A) := by
        let E (k : Fin (n + 1)) : H →L[ℂ] H := cfc (p n k) A
        have hE_nonneg (k : Fin (n + 1)) : 0 ≤ E k := by
          refine cfc_nonneg fun s hs ↦ ?_
          have huI : uMap s ∈ I := huMap_mem s (hsub_Icc hs)
          have hu0 : 0 ≤ uMap s := huI.1
          have hu1 : 0 ≤ 1 - uMap s := sub_nonneg.mpr huI.2
          dsimp only [p]; positivity
        have hE_sum : ∑ k : Fin (n + 1), E k = 1 := by
          rw [← cfc_sum_univ (fun k ↦ p n k) A (fun k ↦ (hp_cont n k).continuousOn)]
          have hcongr : (spectrum ℝ A).EqOn (∑ k : Fin (n + 1), p n k) (fun _ ↦ 1) := by
            intro s _
            simp only [Finset.sum_apply]
            exact sum_bernstein_one n (uMap s)
          rw [cfc_congr hcongr, cfc_const_one ℝ A hA]
        have hE_lin : ∑ k : Fin (n + 1), t n k • E k = A := by
          have hterm (k : Fin (n + 1)) : t n k • E k = cfc (fun s ↦ t n k * p n k s) A :=
            (cfc_const_mul (t n k) (p n k) A (hp_cont n k).continuousOn).symm
          simp_rw [hterm]
          rw [← cfc_sum_univ (fun k s ↦ t n k * p n k s) A
            (fun k ↦ (continuous_const.mul (hp_cont n k)).continuousOn)]
          have hcongr :
              (spectrum ℝ A).EqOn (∑ k : Fin (n + 1), fun s ↦ t n k * p n k s) id := by
            intro s _
            simp only [Finset.sum_apply, id]
            have h1 := sum_bernstein_one n (uMap s)
            have h2 := sum_bernstein_eval hn (uMap s)
            have hexp : ∑ k : Fin (n + 1), t n k * p n k s =
                m₀ * (∑ k : Fin (n + 1), p n k s) +
                  (M₀ - m₀) * (∑ k : Fin (n + 1), ((k : ℝ) / (n : ℝ)) * p n k s) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [t]; ring
            rw [hexp, h1, h2]
            dsimp only [uMap]
            field_simp [hMm.ne']; ring
          rw [cfc_congr hcongr, cfc_id ℝ A hA]
        let P (k : Fin (n + 1)) : K →L[ℂ] K := Φ (E k)
        have hP_nonneg (k : Fin (n + 1)) : 0 ≤ P k := Φ.map_nonneg (hE_nonneg k)
        have hP_sum : ∑ k : Fin (n + 1), P k = 1 := by rw [← map_sum, hE_sum, hΦ]
        have hP_lin : ∑ k : Fin (n + 1), t n k • P k = Φ A := by
          have hterm (k : Fin (n + 1)) : t n k • P k = Φ (t n k • E k) :=
            (Φ.map_smul_of_tower (t n k) (E k)).symm
          simp_rw [hterm]
          rw [← map_sum, hE_lin]
        have hPOVM := hf.cfc_sum_smul_le hJ hP_nonneg hP_sum (ht_mem n hn)
        rw [hP_lin] at hPOVM
        have hB_eq : ∑ k : Fin (n + 1), f (t n k) • P k = Φ (cfc (B n) A) := by
          have hterm (k : Fin (n + 1)) :
              f (t n k) • P k = Φ (cfc (fun s ↦ f (t n k) * p n k s) A) := by
            rw [cfc_const_mul (f (t n k)) (p n k) A (hp_cont n k).continuousOn,
              Φ.map_smul_of_tower]
          simp_rw [hterm]
          rw [← map_sum, ← cfc_sum_univ (fun k s ↦ f (t n k) * p n k s) A
            (fun k ↦ (continuous_const.mul (hp_cont n k)).continuousOn)]
          refine congr_arg Φ (cfc_congr fun s _ ↦ ?_)
          simp only [Finset.sum_apply, B]
        rwa [hB_eq] at hPOVM
      let g : C(I, ℝ) :=
        ⟨fun u ↦ f (m₀ + (u : ℝ) * (M₀ - m₀)),
          (hf.continuousOn.mono hIcc_J).comp_continuous
            (continuous_const.add (continuous_subtypeVal.mul continuous_const)) fun u ↦ by
            have hu0 : (0 : ℝ) ≤ u := u.property.1
            have hu1 : (u : ℝ) ≤ 1 := u.property.2
            exact ⟨by nlinarith, by nlinarith⟩⟩
      let ι : C(spectrum ℝ A, I) :=
        ⟨fun s ↦ ⟨uMap s.val, huMap_mem s.val (hsub_Icc s.property)⟩,
          Continuous.subtype_mk (by dsimp only [uMap]; fun_prop) _⟩
      have htend_spec :
          Tendsto (fun n : ℕ ↦ (bernsteinApproximation n g).comp ι) atTop (𝓝 (g.comp ι)) :=
        ((ContinuousMap.continuous_precomp ι).tendsto g).comp (bernsteinApproximation_uniform g)
      have : CompactSpace (spectrum ℝ A) := isCompact_iff_compactSpace.mp hKA_cpct
      have htend_Φ :
          Tendsto (fun n : ℕ ↦ Φ (cfcHom hA ((bernsteinApproximation n g).comp ι))) atTop
            (𝓝 (Φ (cfcHom hA (g.comp ι)))) :=
        ((map_continuous Φ).tendsto _).comp
          (((cfcHom_continuous hA).tendsto (g.comp ι)).comp htend_spec)
      have hcfc_g : cfcHom hA (g.comp ι) = cfc f A := by
        rw [cfc_apply f A hA (hf.continuousOn.mono hspec)]
        refine congr_arg (cfcHom hA) (ContinuousMap.ext fun s ↦ ?_)
        change f (m₀ + uMap s.val * (M₀ - m₀)) = f s.val
        dsimp only [uMap]
        rw [div_mul_cancel₀ _ hMm.ne', add_sub_cancel]
      have hcfc_Bn (n : ℕ) : cfcHom hA ((bernsteinApproximation n g).comp ι) = cfc (B n) A := by
        rw [cfc_apply (B n) A hA (hB_cont n).continuousOn]
        refine congr_arg (cfcHom hA) (ContinuousMap.ext fun s ↦ ?_)
        change (bernsteinApproximation n g) (ι s) = B n s.val
        rw [bernsteinApproximation.apply]
        dsimp only [B, p]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [bernstein_apply, smul_eq_mul, mul_comm]; rfl
      rw [hcfc_g] at htend_Φ
      simp_rw [hcfc_Bn] at htend_Φ
      exact ge_of_tendsto htend_Φ ((eventually_ne_atTop 0).mono fun n hn ↦ hineq n hn)

private lemma affine_lower_re_inner_apply_cfc
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {A : H →L[ℂ] H} {f : ℝ → ℝ} {x : K}
    (hA : IsSelfAdjoint A) (hfc : ContinuousOn f (spectrum ℝ A)) (hx : ‖x‖ = 1)
    (b s : ℝ) (hsupp : ∀ t ∈ spectrum ℝ A, b + s * (t - RCLike.re ⟪Φ A x, x⟫_ℂ) ≤ f t) :
    b ≤ RCLike.re ⟪Φ (cfc f A) x, x⟫_ℂ := by
  let c : ℝ := RCLike.re ⟪Φ A x, x⟫_ℂ
  have hΦA_sa : IsSelfAdjoint (Φ A) := isSelfAdjoint_apply Φ hA
  have hxx : RCLike.re ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq, hx, one_pow]
  have hcfc_le : cfc (fun t : ℝ ↦ s * t + (b - s * c)) A ≤ cfc f A :=
    cfc_mono (hf := by fun_prop) (hg := hfc) fun t ht ↦ by linarith [hsupp t ht]
  rw [ContinuousLinearMap.cfc_affine_real s (b - s * c) hA] at hcfc_le
  have hΦ_le := OrderHomClass.mono Φ hcfc_le
  rw [map_add, Φ.map_smul_of_tower, Φ.map_smul_of_tower, hΦ] at hΦ_le
  have hlin_sa : IsSelfAdjoint (s • Φ A + (b - s * c) • (1 : K →L[ℂ] K)) :=
    ((IsSelfAdjoint.all s).smul hΦA_sa).add ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
  have hpair := (ContinuousLinearMap.le_iff_re_inner_le hlin_sa
    (isSelfAdjoint_apply Φ (cfc_predicate f A))).mp hΦ_le x
  rw [add_apply, smul_apply, smul_apply, one_apply_eq_self, inner_add_left, map_add,
    ContinuousLinearMap.re_inner_real_smul_left, ContinuousLinearMap.re_inner_real_smul_left,
    hxx] at hpair
  change s * c + (b - s * c) * 1 ≤ RCLike.re ⟪Φ (cfc f A) x, x⟫_ℂ at hpair
  linarith

/-- Unit-vector state Jensen inequality for a unital positive linear map: for any unital positive
$\mathbb{C}$-linear map $\Phi \colon \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{K})$,
self-adjoint $A \in \mathcal{B}(\mathcal{H})$ with $\sigma_{\mathbb{R}}(A) \subseteq J$,
continuous scalar-convex $f \colon \mathbb{R} \to \mathbb{R}$ on $J$, and unit vector
$x \in \mathcal{K}$ ($\|x\| = 1$), one has
$f(\mathrm{Re}\langle \Phi(A) x, x \rangle) \le \mathrm{Re}\langle \Phi(f(A)) x, x \rangle$. -/
theorem apply_re_inner_le_re_inner_apply_cfc
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {A : H →L[ℂ] H} {J : Set ℝ} {f : ℝ → ℝ} {x : K}
    (hA : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ J)
    (hfc : ContinuousOn f J) (hf : ConvexOn ℝ J f) (hx : ‖x‖ = 1) :
    f (RCLike.re ⟪Φ A x, x⟫_ℂ) ≤ RCLike.re ⟪Φ (cfc f A) x, x⟫_ℂ := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hK : Nontrivial K := ⟨⟨x, 0, hx0⟩⟩
  have hH : Nontrivial H := ContinuousLinearMap.nontrivial_dom_of_unital Φ hΦ
  have hKA_cpct : IsCompact (spectrum ℝ A) := ContinuousFunctionalCalculus.isCompact_spectrum A
  have hKA_ne : (spectrum ℝ A).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty A hA
  let m₀ := sInf (spectrum ℝ A)
  let M₀ := sSup (spectrum ℝ A)
  have hm₀_mem : m₀ ∈ J := hs (hKA_cpct.sInf_mem hKA_ne)
  have hM₀_mem : M₀ ∈ J := hs (hKA_cpct.sSup_mem hKA_ne)
  have hsub_Icc : spectrum ℝ A ⊆ Set.Icc m₀ M₀ :=
    fun t ht ↦ ⟨csInf_le hKA_cpct.bddBelow ht, le_csSup hKA_cpct.bddAbove ht⟩
  have hIcc_J : Set.Icc m₀ M₀ ⊆ J := hf.1.ordConnected.out hm₀_mem hM₀_mem
  have hΦA_sa : IsSelfAdjoint (Φ A) := isSelfAdjoint_apply Φ hA
  have hΦA_Icc : spectrum ℝ (Φ A) ⊆ Set.Icc m₀ M₀ := spectrum_apply_subset_Icc Φ hΦ hA hsub_Icc
  let c : ℝ := RCLike.re ⟪Φ A x, x⟫_ℂ
  have hc_Icc : c ∈ Set.Icc m₀ M₀ :=
    ContinuousLinearMap.re_inner_mem_of_spectrum_subset hΦA_sa hΦA_Icc (convex_Icc m₀ M₀) hx
  have hc_J : c ∈ J := hIcc_J hc_Icc
  change f c ≤ RCLike.re ⟪Φ (cfc f A) x, x⟫_ℂ
  have hendpoint (hdir : (∀ t ∈ Set.Icc m₀ M₀, 0 ≤ t - c) ∨ (∀ t ∈ Set.Icc m₀ M₀, 0 ≤ c - t)) :
      f c ≤ RCLike.re ⟪Φ (cfc f A) x, x⟫_ℂ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmM_le : m₀ ≤ M₀ := hc_Icc.1.trans hc_Icc.2
    have hcont_c : ContinuousWithinAt f (Set.Icc m₀ M₀) c := (hfc.mono hIcc_J) c hc_Icc
    rw [Metric.continuousWithinAt_iff] at hcont_c
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_c ε hε
    obtain ⟨t_min, _, ht_min⟩ := (isCompact_Icc (a := m₀) (b := M₀)).exists_isMinOn
      (nonempty_Icc.mpr hmM_le) (hfc.mono hIcc_J)
    let K_val : ℝ := max 0 ((f c - f t_min) / δ)
    have hK_nonneg : 0 ≤ K_val := le_max_left _ _
    have hbound : ∀ t ∈ Set.Icc m₀ M₀, f c - ε - K_val * |t - c| ≤ f t := by
      intro t htIcc
      by_cases htd : |t - c| < δ
      · have hf_close := hδ htIcc (by rwa [_root_.Real.dist_eq])
        rw [_root_.Real.dist_eq, abs_lt] at hf_close
        have hKt : 0 ≤ K_val * |t - c| := mul_nonneg hK_nonneg (abs_nonneg _)
        linarith
      · push Not at htd
        have hmin_le : f t_min ≤ f t := ht_min htIcc
        have hK_ge : (f c - f t_min) / δ ≤ K_val := le_max_right _ _
        have hK_mul : f c - f t_min ≤ K_val * |t - c| := by
          calc f c - f t_min = ((f c - f t_min) / δ) * δ := (div_mul_cancel₀ _ hδ_pos.ne').symm
            _ ≤ K_val * δ := mul_le_mul_of_nonneg_right hK_ge hδ_pos.le
            _ ≤ K_val * |t - c| := mul_le_mul_of_nonneg_left htd hK_nonneg
        linarith
    rcases hdir with hpos | hneg
    · have hle := affine_lower_re_inner_apply_cfc Φ hΦ hA (hfc.mono hs) hx (f c - ε) (-K_val)
        fun t ht ↦ by
          have htI := hsub_Icc ht
          have hb := hbound t htI
          rw [abs_of_nonneg (hpos t htI)] at hb
          change f c - ε + -K_val * (t - c) ≤ f t
          linarith
      linarith
    · have hle := affine_lower_re_inner_apply_cfc Φ hΦ hA (hfc.mono hs) hx (f c - ε) K_val
        fun t ht ↦ by
          have htI := hsub_Icc ht
          have hb := hbound t htI
          rw [abs_sub_comm, abs_of_nonneg (hneg t htI)] at hb
          change f c - ε + K_val * (t - c) ≤ f t
          linarith
      linarith
  rcases eq_or_lt_of_le hc_Icc.1 with hcm₀ | hm₀_lt_c
  · exact hendpoint (Or.inl fun t ht ↦ sub_nonneg.mpr (hcm₀ ▸ ht.1))
  · rcases eq_or_lt_of_le hc_Icc.2 with hcM₀ | hc_lt_M₀
    · exact hendpoint (Or.inr fun t ht ↦ sub_nonneg.mpr (hcM₀ ▸ ht.2))
    · let q : ℝ → ℝ := fun t ↦ (f t - f c) / (t - c)
      let Sset : Set ℝ := q '' Set.Ioc c M₀
      have hS_ne : Sset.Nonempty := ⟨q M₀, ⟨M₀, ⟨hc_lt_M₀, le_rfl⟩, rfl⟩⟩
      have hS_bdd : BddBelow Sset := by
        refine ⟨q m₀, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        exact hf.secant_mono hc_J hm₀_mem (hIcc_J ⟨hm₀_lt_c.le.trans ht.1.le, ht.2⟩)
          hm₀_lt_c.ne ht.1.ne' (hm₀_lt_c.trans ht.1).le
      let s : ℝ := sInf Sset
      refine affine_lower_re_inner_apply_cfc Φ hΦ hA (hfc.mono hs) hx (f c) s fun t htA ↦ ?_
      change f c + s * (t - c) ≤ f t
      have htIcc : t ∈ Set.Icc m₀ M₀ := hsub_Icc htA
      have htJ : t ∈ J := hs htA
      rcases lt_trichotomy t c with htc | rfl | hct
      · have hle_s : q t ≤ s := by
          refine le_csInf hS_ne ?_
          rintro _ ⟨u, hu, rfl⟩
          exact hf.secant_mono hc_J htJ (hIcc_J ⟨hm₀_lt_c.le.trans hu.1.le, hu.2⟩)
            htc.ne hu.1.ne' (htc.trans hu.1).le
        have htc_neg : t - c < 0 := sub_neg.mpr htc
        have hmul := mul_le_mul_of_nonpos_right hle_s htc_neg.le
        rw [div_mul_cancel₀ _ htc_neg.ne] at hmul
        linarith
      · simp
      · have hs_le : s ≤ q t := csInf_le hS_bdd ⟨t, ⟨hct, htIcc.2⟩, rfl⟩
        have hct_pos : 0 < t - c := sub_pos.mpr hct
        have hmul := (le_div_iff₀ hct_pos).mp hs_le
        linarith

end PositiveLinearMap

/-! ### Power-chord operators, Mićić–Pečarić–Seo–Tominaga reverse bounds, Kantorovich, and Furuta -/

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section PowerChord

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Power-chord operator $W_{f, t}(A) = \bigl(\frac{M \mathbf{1} - A}{M - m} f(m)^t
+ \frac{A - m \mathbf{1}}{M - m} f(M)^t\bigr)^{1/t}$ interpolating between $f(A)$ and the affine
secant operator $a_f A + b_f \mathbf{1}$ on $[m, M]$. -/
@[expose] def powerChord (f : ℝ → ℝ) (m M t : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (((f m ^ t / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
    (f M ^ t / (M - m)) • (A - m • (1 : H →L[ℂ] H))) : H →L[ℂ] H) ^ (1 / t)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.powerChord`. -/
theorem powerChord_def (f : ℝ → ℝ) (m M t : ℝ) (A : H →L[ℂ] H) :
    powerChord f m M t A =
      (((f m ^ t / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (f M ^ t / (M - m)) • (A - m • (1 : H →L[ℂ] H))) : H →L[ℂ] H) ^ (1 / t) := rfl

private lemma powerChord_eq_cfc {f : ℝ → ℝ} {m M t : ℝ} (hmM : m < M)
    (hfm : 0 < f m) (hfM : 0 < f M)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    powerChord f m M t A =
      cfc (fun s : ℝ ↦
        (((M - s) / (M - m)) * f m ^ t + ((s - m) / (M - m)) * f M ^ t) ^ (1 / t)) A := by
  have hMm : 0 < M - m := sub_pos.mpr hmM
  let g : ℝ → ℝ := fun s ↦ ((M - s) / (M - m)) * f m ^ t + ((s - m) / (M - m)) * f M ^ t
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_pos : ∀ s ∈ spectrum ℝ A, 0 < g s := by
    intro s hs
    have hsI : s ∈ Set.Icc m M := hspec hs
    have hu : 0 ≤ (M - s) / (M - m) := div_nonneg (sub_nonneg.mpr hsI.2) hMm.le
    have hv : 0 ≤ (s - m) / (M - m) := div_nonneg (sub_nonneg.mpr hsI.1) hMm.le
    have huv : (M - s) / (M - m) + (s - m) / (M - m) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hMm.ne']
    have hfm_pos : 0 < f m ^ t := _root_.Real.rpow_pos_of_pos hfm t
    have hfM_pos : 0 < f M ^ t := _root_.Real.rpow_pos_of_pos hfM t
    rcases eq_or_lt_of_le hu with hu0 | hu_pos
    · have hv1 : (s - m) / (M - m) = 1 := by linarith
      dsimp only [g]; rw [← hu0, hv1, zero_mul, zero_add, one_mul]; exact hfM_pos
    · dsimp only [g]
      exact add_pos_of_pos_of_nonneg (mul_pos hu_pos hfm_pos) (mul_nonneg hv hfM_pos.le)
  have hbase : (f m ^ t / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
      (f M ^ t / (M - m)) • (A - m • (1 : H →L[ℂ] H)) = cfc g A := by
    let a : ℝ := (f M ^ t - f m ^ t) / (M - m)
    let b : ℝ := (M * f m ^ t - m * f M ^ t) / (M - m)
    have hg_aff : g = fun s : ℝ ↦ a * s + b := by
      ext s; dsimp only [g, a, b]; field_simp [hMm.ne']; ring
    rw [hg_aff, cfc_affine_real a b hA]
    ext ξ
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]
    have hcoeffA : f M ^ t / (M - m) - f m ^ t / (M - m) = a := by
      dsimp only [a]; rw [sub_div]
    have hcoeff1 : f m ^ t / (M - m) * M - f M ^ t / (M - m) * m = b := by
      dsimp only [b]; field_simp [hMm.ne']
    rw [← hcoeffA, ← hcoeff1]
    module
  rw [powerChord_def, hbase]
  exact CFC.cfc_rpow hg_pos hg_cont.continuousOn hA

/-- Single-operator secant upper bound: for a self-adjoint operator $A \in \mathcal{B}(\mathcal{H})$
with $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($m < M$) and a continuous convex function $f$ on
$[m, M]$, $f(A) \le a_f A + b_f \mathbf{1}_{\mathcal{H}}$. -/
theorem cfc_le_secant {m M : ℝ} (hmM : m < M) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc m M)) (hf : ConvexOn ℝ (Set.Icc m M) f)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    cfc f A ≤ Real.secantSlope f m M • A + Real.secantIntercept f m M • (1 : H →L[ℂ] H) := by
  rw [← cfc_affine_real (Real.secantSlope f m M) (Real.secantIntercept f m M) hA]
  refine cfc_mono (hf := hfc.mono hspec) (hg := by fun_prop) fun s hs ↦ ?_
  have hsI : s ∈ Set.Icc m M := hspec hs
  have hMm : 0 < M - m := sub_pos.mpr hmM
  have hu : 0 ≤ (M - s) / (M - m) := div_nonneg (sub_nonneg.mpr hsI.2) hMm.le
  have hv : 0 ≤ (s - m) / (M - m) := div_nonneg (sub_nonneg.mpr hsI.1) hMm.le
  have huv : (M - s) / (M - m) + (s - m) / (M - m) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hMm.ne']
  have hs_eq : ((M - s) / (M - m)) * m + ((s - m) / (M - m)) * M = s := by
    field_simp [hMm.ne']; ring
  rw [Real.secantSlope_mul_add_secantIntercept]
  have hconv := hf.2 (left_mem_Icc.mpr hmM.le) (right_mem_Icc.mpr hmM.le) hu hv huv
  simpa only [smul_eq_mul, hs_eq] using hconv

/-- Single-operator lower power-chord bound: when $f > 0$ and $f^t$ is convex on $[m, M]$ for
$t \in (0, 1)$, $f(A) \le W_{f, t}(A)$. -/
theorem cfc_le_powerChord {m M t : ℝ} (hmM : m < M) (ht : t ∈ Set.Ioo 0 1) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc m M)) (hfpos : ∀ s ∈ Set.Icc m M, 0 < f s)
    (hft : ConvexOn ℝ (Set.Icc m M) (fun s ↦ f s ^ t))
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    cfc f A ≤ powerChord f m M t A := by
  have hfm : 0 < f m := hfpos m (left_mem_Icc.mpr hmM.le)
  have hfM : 0 < f M := hfpos M (right_mem_Icc.mpr hmM.le)
  rw [powerChord_eq_cfc hmM hfm hfM hA hspec]
  have hcont_rhs : ContinuousOn
      (fun s : ℝ ↦ (((M - s) / (M - m)) * f m ^ t + ((s - m) / (M - m)) * f M ^ t) ^ (1 / t))
      (spectrum ℝ A) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (one_div_nonneg.mpr ht.1.le)
  exact cfc_mono (hf := hfc.mono hspec) (hg := hcont_rhs) fun s hs ↦
    (Real.apply_le_rpow_inv_secant_Icc hmM ht (fun x hx ↦ (hfpos x hx).le) hft (hspec hs)).1

/-- Single-operator upper power-chord bound: when $f > 0$ and $f^t$ is convex on $[m, M]$ for
$t \in (0, 1)$, $W_{f, t}(A) \le a_f A + b_f \mathbf{1}_{\mathcal{H}}$. -/
theorem powerChord_le_secant {m M t : ℝ} (hmM : m < M) (ht : t ∈ Set.Ioo 0 1) {f : ℝ → ℝ}
    (hfpos : ∀ s ∈ Set.Icc m M, 0 < f s) (hft : ConvexOn ℝ (Set.Icc m M) (fun s ↦ f s ^ t))
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    powerChord f m M t A ≤
      Real.secantSlope f m M • A + Real.secantIntercept f m M • (1 : H →L[ℂ] H) := by
  have hfm : 0 < f m := hfpos m (left_mem_Icc.mpr hmM.le)
  have hfM : 0 < f M := hfpos M (right_mem_Icc.mpr hmM.le)
  rw [powerChord_eq_cfc hmM hfm hfM hA hspec,
    ← cfc_affine_real (Real.secantSlope f m M) (Real.secantIntercept f m M) hA]
  have hcont_lhs : ContinuousOn
      (fun s : ℝ ↦ (((M - s) / (M - m)) * f m ^ t + ((s - m) / (M - m)) * f M ^ t) ^ (1 / t))
      (spectrum ℝ A) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (one_div_nonneg.mpr ht.1.le)
  exact cfc_mono (hf := hcont_lhs) (hg := by fun_prop) fun s hs ↦
    (Real.apply_le_rpow_inv_secant_Icc hmM ht (fun x hx ↦ (hfpos x hx).le) hft (hspec hs)).2

end PowerChord

end ContinuousLinearMap

namespace PositiveLinearMap

section ReverseCDJBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Secant upper bound under a unital positive linear map: for $m < M$, self-adjoint $A$ with
$\sigma_{\mathbb{R}}(A) \subseteq [m, M]$, and continuous convex $f$ on $[m, M]$,
$\Phi(f(A)) \le a_f \Phi(A) + b_f \mathbf{1}_{\mathcal{K}}$. -/
theorem apply_cfc_le_secant (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {m M : ℝ} (hmM : m < M) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc m M)) (hf : ConvexOn ℝ (Set.Icc m M) f)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (cfc f A) ≤ Real.secantSlope f m M • Φ A + Real.secantIntercept f m M • 1 := by
  have h := OrderHomClass.mono Φ (ContinuousLinearMap.cfc_le_secant hmM hfc hf hA hspec)
  simpa only [map_add, Φ.map_smul_of_tower, hΦ] using h

/-- Power-chord refinement (lower link): $\Phi(f(A)) \le \Phi(W_{f, t}(A))$ when $f > 0$ and $f^t$
is convex on $[m, M]$ for $t \in (0, 1)$. -/
theorem apply_cfc_le_apply_powerChord (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))
    {m M t : ℝ} (hmM : m < M) (ht : t ∈ Set.Ioo 0 1) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc m M)) (hfpos : ∀ s ∈ Set.Icc m M, 0 < f s)
    (hft : ConvexOn ℝ (Set.Icc m M) (fun s ↦ f s ^ t))
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (cfc f A) ≤ Φ (ContinuousLinearMap.powerChord f m M t A) :=
  OrderHomClass.mono Φ (ContinuousLinearMap.cfc_le_powerChord hmM ht hfc hfpos hft hA hspec)

/-- Power-chord refinement (upper link to secant): $\Phi(W_{f, t}(A)) \le a_f \Phi(A) + b_f
\mathbf{1}_{\mathcal{K}}$ when $f > 0$ and $f^t$ is convex on $[m, M]$ for $t \in (0, 1)$. -/
theorem apply_powerChord_le_secant (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {m M t : ℝ} (hmM : m < M) (ht : t ∈ Set.Ioo 0 1) {f : ℝ → ℝ}
    (hfpos : ∀ s ∈ Set.Icc m M, 0 < f s) (hft : ConvexOn ℝ (Set.Icc m M) (fun s ↦ f s ^ t))
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (ContinuousLinearMap.powerChord f m M t A) ≤
      Real.secantSlope f m M • Φ A + Real.secantIntercept f m M • 1 := by
  have h := OrderHomClass.mono Φ
    (ContinuousLinearMap.powerChord_le_secant hmM ht hfpos hft hA hspec)
  simpa only [map_add, Φ.map_smul_of_tower, hΦ] using h

end ReverseCDJBasic

section ReverseCDJ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Comparison of the affine secant operator with $\beta_\alpha \mathbf{1} + \alpha f(\Phi(A))$:
for any $\alpha \in \mathbb{R}$,
$a_f \Phi(A) + b_f \mathbf{1}_{\mathcal{K}} \le
\bigl(\sup_{s \in [m, M]} (a_f s + b_f - \alpha f(s))\bigr) \mathbf{1}_{\mathcal{K}}
+ \alpha f(\Phi(A))$. -/
theorem secant_apply_le_sSup_add_smul (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {m M : ℝ} {f : ℝ → ℝ} (hfc : ContinuousOn f (Set.Icc m M)) (α : ℝ)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Real.secantSlope f m M • Φ A + Real.secantIntercept f m M • (1 : K →L[ℂ] K) ≤
      sSup ((fun s : ℝ ↦
        Real.secantSlope f m M * s + Real.secantIntercept f m M - α * f s) '' Set.Icc m M) •
          (1 : K →L[ℂ] K) + α • cfc f (Φ A) := by
  have hΦA_sa : IsSelfAdjoint (Φ A) := isSelfAdjoint_apply Φ hA
  have hΦA_spec : spectrum ℝ (Φ A) ⊆ Set.Icc m M := spectrum_apply_subset_Icc Φ hΦ hA hspec
  let φ : ℝ → ℝ := fun s ↦ Real.secantSlope f m M * s + Real.secantIntercept f m M - α * f s
  have hφ_cont : ContinuousOn φ (Set.Icc m M) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.sub
      (continuousOn_const.mul hfc)
  have hbdd : BddAbove (φ '' Set.Icc m M) := (isCompact_Icc.image_of_continuousOn hφ_cont).bddAbove
  let β : ℝ := sSup (φ '' Set.Icc m M)
  have hpt : ∀ s ∈ spectrum ℝ (Φ A),
      Real.secantSlope f m M * s + Real.secantIntercept f m M ≤ β + α * f s := by
    intro s hs
    have hle : φ s ≤ β := le_csSup hbdd ⟨s, hΦA_spec hs, rfl⟩
    dsimp only [φ] at hle; linarith
  have hcfc_le :
      cfc (fun s : ℝ ↦ Real.secantSlope f m M * s + Real.secantIntercept f m M) (Φ A) ≤
        cfc (fun s : ℝ ↦ β + α * f s) (Φ A) :=
    cfc_mono (hf := by fun_prop)
      (hg := continuousOn_const.add (continuousOn_const.mul (hfc.mono hΦA_spec))) hpt
  rw [ContinuousLinearMap.cfc_affine_real (Real.secantSlope f m M)
      (Real.secantIntercept f m M) hΦA_sa,
    cfc_const_add β (fun s : ℝ ↦ α * f s) (Φ A) (continuousOn_const.mul (hfc.mono hΦA_spec))
      hΦA_sa,
    cfc_const_mul α f (Φ A) (hfc.mono hΦA_spec), Algebra.algebraMap_eq_smul_one] at hcfc_le
  exact hcfc_le

/-- **Mićić–Pečarić–Seo–Tominaga general affine reverse Choi–Davis–Jensen bound**: for $m < M$,
self-adjoint $A$ with $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$, continuous convex $f$ on $[m, M]$,
and any $\alpha \in \mathbb{R}$,
$\Phi(f(A)) \le \bigl(\sup_{s \in [m, M]} (a_f s + b_f - \alpha f(s))\bigr) \mathbf{1}_{\mathcal{K}}
+ \alpha f(\Phi(A))$. -/
theorem apply_cfc_le_sSup_add_smul (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {m M : ℝ} (hmM : m < M) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc m M)) (hf : ConvexOn ℝ (Set.Icc m M) f) (α : ℝ)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (cfc f A) ≤
      sSup ((fun s : ℝ ↦
        Real.secantSlope f m M * s + Real.secantIntercept f m M - α * f s) '' Set.Icc m M) •
          (1 : K →L[ℂ] K) + α • cfc f (Φ A) :=
  (apply_cfc_le_secant Φ hΦ hmM hfc hf hA hspec).trans
    (secant_apply_le_sSup_add_smul Φ hΦ hfc α hA hspec)

/-- Power-chord refinement of the Mićić–Pečarić–Seo–Tominaga affine reverse bound:
$\Phi(W_{f, t}(A)) \le \bigl(\sup_{s \in [m, M]} (a_f s + b_f - \alpha f(s))\bigr)
\mathbf{1}_{\mathcal{K}} + \alpha f(\Phi(A))$. -/
theorem apply_powerChord_le_sSup_add_smul (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {m M t : ℝ} (hmM : m < M) (ht : t ∈ Set.Ioo 0 1) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc m M)) (hfpos : ∀ s ∈ Set.Icc m M, 0 < f s)
    (hft : ConvexOn ℝ (Set.Icc m M) (fun s ↦ f s ^ t)) (α : ℝ)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (ContinuousLinearMap.powerChord f m M t A) ≤
      sSup ((fun s : ℝ ↦
        Real.secantSlope f m M * s + Real.secantIntercept f m M - α * f s) '' Set.Icc m M) •
          (1 : K →L[ℂ] K) + α • cfc f (Φ A) :=
  (apply_powerChord_le_secant Φ hΦ hmM ht hfpos hft hA hspec).trans
    (secant_apply_le_sSup_add_smul Φ hΦ hfc α hA hspec)

/-- **Two-sided Mićić–Pečarić–Seo–Tominaga multiplicative bounds**: for $m < M$, continuous
strictly positive convex $f$ on $[m, M]$, self-adjoint $A$ with $\sigma_{\mathbb{R}}(A) \subseteq
[m, M]$, and unital positive $\Phi$, letting
$\alpha = \sup_{s \in [m, M]} \frac{\frac{M - s}{M - m} f(m) + \frac{s - m}{M - m} f(M)}{f(s)}$,
one has $1 \le \alpha$ together with both operator inequalities
$\alpha^{-1} \Phi(f(A)) \le f(\Phi(A)) \le \alpha \Phi(f(A))$. -/
theorem micic_pecaric_bounds (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {m M : ℝ} (hmM : m < M) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc m M)) (hf : ConvexOn ℝ (Set.Icc m M) f)
    (hfpos : ∀ s ∈ Set.Icc m M, 0 < f s)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    let α : ℝ := sSup ((fun s : ℝ ↦
      (((M - s) / (M - m)) * f m + ((s - m) / (M - m)) * f M) / f s) '' Set.Icc m M)
    1 ≤ α ∧ (1 / α) • Φ (cfc f A) ≤ cfc f (Φ A) ∧ cfc f (Φ A) ≤ α • Φ (cfc f A) := by
  intro α
  let q : ℝ → ℝ := fun s ↦
    (((M - s) / (M - m)) * f m + ((s - m) / (M - m)) * f M) / f s
  have hq_cont : ContinuousOn q (Set.Icc m M) :=
    ContinuousOn.div (by fun_prop) hfc fun s hs ↦ (hfpos s hs).ne'
  have hq_bdd : BddAbove (q '' Set.Icc m M) :=
    (isCompact_Icc.image_of_continuousOn hq_cont).bddAbove
  have hq_m : q m = 1 := by
    have hMm : M - m ≠ 0 := (sub_pos.mpr hmM).ne'
    dsimp only [q]
    rw [sub_self, zero_div, zero_mul, add_zero, div_self hMm, one_mul,
      div_self (hfpos m (left_mem_Icc.mpr hmM.le)).ne']
  have h1_le_α : 1 ≤ α := hq_m ▸ le_csSup hq_bdd ⟨m, left_mem_Icc.mpr hmM.le, rfl⟩
  have hα_pos : 0 < α := zero_lt_one.trans_le h1_le_α
  have hchord_le : ∀ s ∈ Set.Icc m M,
      Real.secantSlope f m M * s + Real.secantIntercept f m M ≤ α * f s := by
    intro s hs
    have hle : q s ≤ α := le_csSup hq_bdd ⟨s, hs, rfl⟩
    rw [Real.secantSlope_mul_add_secantIntercept]
    exact (div_le_iff₀ (hfpos s hs)).mp hle
  have hΦ_le : Φ (cfc f A) ≤ α • cfc f (Φ A) := by
    let β : ℝ := sSup ((fun s : ℝ ↦
      Real.secantSlope f m M * s + Real.secantIntercept f m M - α * f s) '' Set.Icc m M)
    have hβ_le : β ≤ 0 := by
      refine csSup_le ((nonempty_Icc.mpr hmM.le).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact sub_nonpos.mpr (hchord_le s hs)
    have hrev : Φ (cfc f A) ≤ β • (1 : K →L[ℂ] K) + α • cfc f (Φ A) :=
      apply_cfc_le_sSup_add_smul Φ hΦ hmM hfc hf α hA hspec
    have hβ_op : β • (1 : K →L[ℂ] K) ≤ 0 := by
      simpa only [zero_smul] using
        smul_le_smul_of_nonneg_right hβ_le (zero_le_one : (0 : K →L[ℂ] K) ≤ 1)
    have hadd : β • (1 : K →L[ℂ] K) + α • cfc f (Φ A) ≤ 0 + α • cfc f (Φ A) :=
      add_le_add_left hβ_op (α • cfc f (Φ A))
    rw [zero_add] at hadd
    exact hrev.trans hadd
  have hlower : (1 / α) • Φ (cfc f A) ≤ cfc f (Φ A) := by
    have hsmul := smul_le_smul_of_nonneg_left hΦ_le (one_div_nonneg.mpr hα_pos.le)
    rwa [smul_smul, one_div_mul_cancel hα_pos.ne', one_smul] at hsmul
  have hΦA_sa : IsSelfAdjoint (Φ A) := isSelfAdjoint_apply Φ hA
  have hΦA_spec : spectrum ℝ (Φ A) ⊆ Set.Icc m M := spectrum_apply_subset_Icc Φ hΦ hA hspec
  have hupper : cfc f (Φ A) ≤ α • Φ (cfc f A) := by
    rw [ContinuousLinearMap.le_iff_re_inner_le_of_norm_eq_one (cfc_predicate f (Φ A))
      ((IsSelfAdjoint.all α).smul (isSelfAdjoint_apply Φ (cfc_predicate f A)))]
    intro x hx
    have hxx : RCLike.re ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq, hx, one_pow]
    let c : ℝ := RCLike.re ⟪Φ A x, x⟫_ℂ
    have hc_Icc : c ∈ Set.Icc m M :=
      ContinuousLinearMap.re_inner_mem_of_spectrum_subset hΦA_sa hΦA_spec (convex_Icc m M) hx
    have hsec_op : cfc f (Φ A) ≤
        Real.secantSlope f m M • Φ A + Real.secantIntercept f m M • (1 : K →L[ℂ] K) :=
      ContinuousLinearMap.cfc_le_secant hmM hfc hf hΦA_sa hΦA_spec
    have hsec_sa : IsSelfAdjoint
        (Real.secantSlope f m M • Φ A + Real.secantIntercept f m M • (1 : K →L[ℂ] K)) :=
      ((IsSelfAdjoint.all _).smul hΦA_sa).add ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
    have hstep1 : RCLike.re ⟪cfc f (Φ A) x, x⟫_ℂ ≤
        Real.secantSlope f m M * c + Real.secantIntercept f m M := by
      have hpair := (ContinuousLinearMap.le_iff_re_inner_le (cfc_predicate f (Φ A)) hsec_sa).mp
        hsec_op x
      rw [add_apply, smul_apply, smul_apply, one_apply_eq_self, inner_add_left, map_add,
        ContinuousLinearMap.re_inner_real_smul_left, ContinuousLinearMap.re_inner_real_smul_left,
        hxx, mul_one] at hpair
      exact hpair
    have hstep3 : f c ≤ RCLike.re ⟪Φ (cfc f A) x, x⟫_ℂ :=
      apply_re_inner_le_re_inner_apply_cfc Φ hΦ hA hspec hfc hf hx
    rw [smul_apply, ContinuousLinearMap.re_inner_real_smul_left]
    calc RCLike.re ⟪cfc f (Φ A) x, x⟫_ℂ
        ≤ Real.secantSlope f m M * c + Real.secantIntercept f m M := hstep1
      _ ≤ α * f c := hchord_le c hc_Icc
      _ ≤ α * RCLike.re ⟪Φ (cfc f A) x, x⟫_ℂ := mul_le_mul_of_nonneg_left hstep3 hα_pos.le
  exact ⟨h1_le_α, hlower, hupper⟩

/-! ### Power reverse bounds and the classic operator Kantorovich inequality -/

private lemma continuousOn_rpow_Icc_of_pos {m M r : ℝ} (hm : 0 < m) :
    ContinuousOn (fun s : ℝ ↦ s ^ r) (Set.Icc m M) :=
  continuousOn_id.rpow_const fun _ hs ↦ Or.inl (hm.trans_le hs.1).ne'

private lemma rpow_eq_cfc_of_spectrum_subset_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {m M r : ℝ} (hm : 0 < m)
    {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    A ^ r = cfc (fun s : ℝ ↦ s ^ r) A :=
  CFC.rpow_eq_cfc_real
    (ContinuousLinearMap.isStrictlyPositive_of_spectrum_subset_Icc hm hA hspec).nonneg

private lemma ringInverse_eq_cfc_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hTsp : IsStrictlyPositive T) :
    Ring.inverse T = cfc (fun s : ℝ ↦ s⁻¹) T := by
  rw [CFC.inverse_eq_rpow_neg_one hTsp, CFC.rpow_eq_cfc_real hTsp.nonneg]
  exact cfc_congr fun s _ ↦ _root_.Real.rpow_neg_one s

private lemma apply_rpow_le_sSup_add_smul (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {m M r α : ℝ} (hm : 0 < m) (hmM : m < M) (hr : 1 < r ∨ r < 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (A ^ r) ≤ sSup ((fun s : ℝ ↦
      Real.secantSlope (· ^ r) m M * s + Real.secantIntercept (· ^ r) m M - α * s ^ r) ''
        Set.Icc m M) • (1 : K →L[ℂ] K) + α • (Φ A ^ r) := by
  rw [rpow_eq_cfc_of_spectrum_subset_Icc hm hA hspec,
    rpow_eq_cfc_of_spectrum_subset_Icc hm (isSelfAdjoint_apply Φ hA)
      (spectrum_apply_subset_Icc Φ hΦ hA hspec)]
  exact apply_cfc_le_sSup_add_smul Φ hΦ hmM (continuousOn_rpow_Icc_of_pos hm)
    (Real.convexOn_rpow_Icc hm (hr.imp le_of_lt le_of_lt)) α hA hspec

private lemma apply_powerChord_rpow_le_sSup_add_smul (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))
    (hΦ : Φ 1 = 1) {m M r t α : ℝ} (hm : 0 < m) (hmM : m < M) (ht : t ∈ Set.Ioo 0 1)
    (hrt : 1 / t ≤ r ∨ r ≤ 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (A ^ r) ≤ Φ (ContinuousLinearMap.powerChord (· ^ r) m M t A) ∧
      Φ (ContinuousLinearMap.powerChord (· ^ r) m M t A) ≤ sSup ((fun s : ℝ ↦
        Real.secantSlope (· ^ r) m M * s + Real.secantIntercept (· ^ r) m M - α * s ^ r) ''
          Set.Icc m M) • (1 : K →L[ℂ] K) + α • (Φ A ^ r) := by
  have hfc := continuousOn_rpow_Icc_of_pos (M := M) (r := r) hm
  have hfpos : ∀ s ∈ Set.Icc m M, 0 < s ^ r :=
    fun _ hs ↦ _root_.Real.rpow_pos_of_pos (hm.trans_le hs.1) r
  have hft := Real.convexOn_rpow_rpow_Icc (M := M) hm ht.1 hrt
  rw [rpow_eq_cfc_of_spectrum_subset_Icc hm hA hspec,
    rpow_eq_cfc_of_spectrum_subset_Icc hm (isSelfAdjoint_apply Φ hA)
      (spectrum_apply_subset_Icc Φ hΦ hA hspec)]
  exact ⟨apply_cfc_le_apply_powerChord Φ hmM ht hfc hfpos hft hA hspec,
    apply_powerChord_le_sSup_add_smul Φ hΦ hmM ht hfc hfpos hft α hA hspec⟩

/-- Multiplicative power reverse Choi–Davis–Jensen bound: for $0 < m < M$,
$r \in (-\infty, 0) \cup (1, \infty)$, self-adjoint $A$ with $\sigma_{\mathbb{R}}(A) \subseteq
[m, M]$, and unital positive $\Phi$, $\Phi(A^r) \le K(m, M, r) \, \Phi(A)^r$. -/
theorem apply_rpow_le_kantorovichConstant_smul (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {m M r : ℝ} (hm : 0 < m) (hmM : m < M) (hr : 1 < r ∨ r < 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (A ^ r) ≤ Real.kantorovichConstant m M r • (Φ A ^ r) := by
  have h := apply_rpow_le_sSup_add_smul Φ hΦ (α := Real.kantorovichConstant m M r)
    hm hmM hr hA hspec
  rwa [Real.sSup_secant_sub_kantorovichConstant_rpow hm hmM hr, zero_smul, zero_add] at h

/-- Additive power reverse Choi–Davis–Jensen bound: for $0 < m < M$,
$r \in (-\infty, 0) \cup (1, \infty)$, self-adjoint $A$ with $\sigma_{\mathbb{R}}(A) \subseteq
[m, M]$, and unital positive $\Phi$,
$\Phi(A^r) \le C(m, M, r)\mathbf{1}_{\mathcal{K}} + \Phi(A)^r$. -/
theorem apply_rpow_le_kantorovichDiffConstant_add (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))
    (hΦ : Φ 1 = 1) {m M r : ℝ} (hm : 0 < m) (hmM : m < M) (hr : 1 < r ∨ r < 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (A ^ r) ≤ Real.kantorovichDiffConstant m M r • (1 : K →L[ℂ] K) + (Φ A ^ r) := by
  have h := apply_rpow_le_sSup_add_smul Φ hΦ (α := 1) hm hmM hr hA hspec
  simpa only [one_mul, one_smul, Real.sSup_secant_sub_rpow_eq_kantorovichDiffConstant hm hmM hr]
    using h

/-- Power-chord refinement of the multiplicative Kantorovich bound: for $0 < m < M$,
$r \in (-\infty, 0) \cup (1, \infty)$, and $t \in (0, 1)$ with $1/t \le r$ or $r \le 0$,
$\Phi(A^r) \le \Phi(W_{x^r, t}(A)) \le K(m, M, r) \, \Phi(A)^r$. -/
theorem apply_powerChord_rpow_le_kantorovichConstant_smul (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))
    (hΦ : Φ 1 = 1) {m M r t : ℝ} (hm : 0 < m) (hmM : m < M) (hr : 1 < r ∨ r < 0)
    (ht : t ∈ Set.Ioo 0 1) (hrt : 1 / t ≤ r ∨ r ≤ 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (A ^ r) ≤ Φ (ContinuousLinearMap.powerChord (· ^ r) m M t A) ∧
      Φ (ContinuousLinearMap.powerChord (· ^ r) m M t A) ≤
        Real.kantorovichConstant m M r • (Φ A ^ r) := by
  obtain ⟨h1, h2⟩ := apply_powerChord_rpow_le_sSup_add_smul Φ hΦ
    (α := Real.kantorovichConstant m M r) hm hmM ht hrt hA hspec
  rw [Real.sSup_secant_sub_kantorovichConstant_rpow hm hmM hr, zero_smul, zero_add] at h2
  exact ⟨h1, h2⟩

/-- Power-chord refinement of the additive Kantorovich difference bound: for $0 < m < M$,
$r \in (-\infty, 0) \cup (1, \infty)$, and $t \in (0, 1)$ with $1/t \le r$ or $r \le 0$,
$\Phi(A^r) \le \Phi(W_{x^r, t}(A)) \le C(m, M, r)\mathbf{1}_{\mathcal{K}} + \Phi(A)^r$. -/
theorem apply_powerChord_rpow_le_kantorovichDiffConstant_add (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))
    (hΦ : Φ 1 = 1) {m M r t : ℝ} (hm : 0 < m) (hmM : m < M) (hr : 1 < r ∨ r < 0)
    (ht : t ∈ Set.Ioo 0 1) (hrt : 1 / t ≤ r ∨ r ≤ 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (A ^ r) ≤ Φ (ContinuousLinearMap.powerChord (· ^ r) m M t A) ∧
      Φ (ContinuousLinearMap.powerChord (· ^ r) m M t A) ≤
        Real.kantorovichDiffConstant m M r • (1 : K →L[ℂ] K) + (Φ A ^ r) := by
  obtain ⟨h1, h2⟩ := apply_powerChord_rpow_le_sSup_add_smul Φ hΦ (α := 1) hm hmM ht hrt hA hspec
  simp only [one_mul, one_smul, Real.sSup_secant_sub_rpow_eq_kantorovichDiffConstant hm hmM hr]
    at h2
  exact ⟨h1, h2⟩

/-- Operator Kadison–Schwarz / Choi–Davis–Jensen reciprocal lower bound: for any strictly positive
operator $A \in \mathcal{B}(\mathcal{H})$ with $\sigma_{\mathbb{R}}(A) \subseteq (0, \infty)$ and
any unital positive linear map $\Phi \colon \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{K})$,
$(\Phi(A))^{-1} \le \Phi(A^{-1})$ in `Ring.inverse`. -/
theorem inverse_apply_le_apply_inverse (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Ioi 0) :
    Ring.inverse (Φ A) ≤ Φ (Ring.inverse A) := by
  have hAsp : IsStrictlyPositive A :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA).mpr hspec
  have hΦA_sa : IsSelfAdjoint (Φ A) := isSelfAdjoint_apply Φ hA
  have hΦA_spec : spectrum ℝ (Φ A) ⊆ Set.Ioi 0 :=
    spectrum_apply_subset_of_convex Φ hΦ (convex_Ioi 0) hA hspec
  have hΦAsp : IsStrictlyPositive (Φ A) :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (Φ A) hΦA_sa).mpr hΦA_spec
  rw [ringInverse_eq_cfc_inv hAsp, ringInverse_eq_cfc_inv hΦAsp]
  exact cfc_apply_le Φ hΦ (convex_Ioi 0) ContinuousLinearMap.isOperatorConvexOn_inv hA hspec

/-- **Classic operator Kantorovich inequality**: for $0 < m < M$, self-adjoint $A$ with
$\sigma_{\mathbb{R}}(A) \subseteq [m, M]$, and unital positive $\Phi$, both $A$ and $\Phi(A)$ are
invertible and
$(\Phi(A))^{-1} \le \Phi(A^{-1}) \le \frac{(M + m)^2}{4 M m} (\Phi(A))^{-1}$
(in `Ring.inverse`). -/
theorem apply_inverse_le_kantorovich (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Ring.inverse (Φ A) ≤ Φ (Ring.inverse A) ∧
      Φ (Ring.inverse A) ≤ ((M + m) ^ 2 / (4 * M * m)) • Ring.inverse (Φ A) := by
  have hAsp : IsStrictlyPositive A :=
    ContinuousLinearMap.isStrictlyPositive_of_spectrum_subset_Icc hm hA hspec
  have hΦA_sa : IsSelfAdjoint (Φ A) := isSelfAdjoint_apply Φ hA
  have hΦA_spec : spectrum ℝ (Φ A) ⊆ Set.Icc m M := spectrum_apply_subset_Icc Φ hΦ hA hspec
  have hΦAsp : IsStrictlyPositive (Φ A) :=
    ContinuousLinearMap.isStrictlyPositive_of_spectrum_subset_Icc hm hΦA_sa hΦA_spec
  refine ⟨inverse_apply_le_apply_inverse Φ hΦ hA (fun _ hs ↦ hm.trans_le (hspec hs).1), ?_⟩
  rw [CFC.inverse_eq_rpow_neg_one hAsp, CFC.inverse_eq_rpow_neg_one hΦAsp,
    ← Real.kantorovichConstant_neg_one hm hmM]
  exact apply_rpow_le_kantorovichConstant_smul Φ hΦ hm hmM (Or.inr (by norm_num)) hA hspec

end ReverseCDJ

end PositiveLinearMap

/-! ### Monotone Mond–Pečarić operator bounds and Furuta's order-preserving power inequality -/

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section Furuta

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Monotone Mond–Pečarić secant comparison: if $A \le B$ are self-adjoint operators with
$\sigma_{\mathbb{R}}(A), \sigma_{\mathbb{R}}(B) \subseteq [m, M]$, $f$ is continuous, convex, and
nondecreasing on $[m, M]$, and $\alpha \ge 0$, then
$a_f A + b_f \mathbf{1}_{\mathcal{H}} \le
\bigl(\sup_{s \in [m, M]} (a_f s + b_f - \alpha f(s))\bigr)\mathbf{1}_{\mathcal{H}}
+ \alpha f(B)$. -/
theorem secant_le_sSup_add_smul_cfc_of_le {m M : ℝ} {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc m M)) (hf : ConvexOn ℝ (Set.Icc m M) f)
    (hf_mono : MonotoneOn f (Set.Icc m M)) {α : ℝ} (hα : 0 ≤ α)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Icc m M) (hsB : spectrum ℝ B ⊆ Set.Icc m M) (hAB : A ≤ B) :
    Real.secantSlope f m M • A + Real.secantIntercept f m M • (1 : H →L[ℂ] H) ≤
      sSup ((fun s : ℝ ↦
        Real.secantSlope f m M * s + Real.secantIntercept f m M - α * f s) '' Set.Icc m M) •
          (1 : H →L[ℂ] H) + α • cfc f B := by
  let φ : ℝ → ℝ := fun s ↦ Real.secantSlope f m M * s + Real.secantIntercept f m M - α * f s
  have hφ_cont : ContinuousOn φ (Set.Icc m M) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.sub
      (continuousOn_const.mul hfc)
  have hbdd : BddAbove (φ '' Set.Icc m M) := (isCompact_Icc.image_of_continuousOn hφ_cont).bddAbove
  let β : ℝ := sSup (φ '' Set.Icc m M)
  have hlhs_sa : IsSelfAdjoint
      (Real.secantSlope f m M • A + Real.secantIntercept f m M • (1 : H →L[ℂ] H)) :=
    ((IsSelfAdjoint.all _).smul hA).add ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
  have hrhs_sa : IsSelfAdjoint (β • (1 : H →L[ℂ] H) + α • cfc f B) :=
    ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).add
      ((IsSelfAdjoint.all _).smul (cfc_predicate f B))
  rw [le_iff_re_inner_le_of_norm_eq_one hlhs_sa hrhs_sa]
  intro x hx
  have hxx : RCLike.re ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq, hx, one_pow]
  let cA : ℝ := RCLike.re ⟪A x, x⟫_ℂ
  let cB : ℝ := RCLike.re ⟪B x, x⟫_ℂ
  have hcA : cA ∈ Set.Icc m M := re_inner_mem_of_spectrum_subset hA hsA (convex_Icc m M) hx
  have hcB : cB ∈ Set.Icc m M := re_inner_mem_of_spectrum_subset hB hsB (convex_Icc m M) hx
  have hcAB : cA ≤ cB := (le_iff_re_inner_le hA hB).mp hAB x
  have hsec_le : Real.secantSlope f m M * cA + Real.secantIntercept f m M ≤ β + α * f cA := by
    have hle : φ cA ≤ β := le_csSup hbdd ⟨cA, hcA, rfl⟩
    dsimp only [φ] at hle; linarith
  have hmono_step : α * f cA ≤ α * f cB := mul_le_mul_of_nonneg_left (hf_mono hcA hcB hcAB) hα
  have hjensen : f cB ≤ RCLike.re ⟪cfc f B x, x⟫_ℂ :=
    apply_re_inner_le_re_inner_cfc hB hsB hfc hf hx
  rw [add_apply, smul_apply, smul_apply, one_apply_eq_self, inner_add_left, map_add,
    re_inner_real_smul_left, re_inner_real_smul_left, hxx, mul_one,
    add_apply, smul_apply, smul_apply, one_apply_eq_self, inner_add_left, map_add,
    re_inner_real_smul_left, re_inner_real_smul_left, hxx, mul_one]
  change Real.secantSlope f m M * cA + Real.secantIntercept f m M ≤
    β + α * RCLike.re ⟪cfc f B x, x⟫_ℂ
  linarith [mul_le_mul_of_nonneg_left hjensen hα]

/-- Monotone Mond–Pečarić operator inequality: if $m < M$, $A \le B$ are self-adjoint with spectra
in $[m, M]$, $f$ is continuous, convex, and nondecreasing on $[m, M]$, and $\alpha \ge 0$, then
$f(A) \le \bigl(\sup_{s \in [m, M]} (a_f s + b_f - \alpha f(s))\bigr)\mathbf{1}_{\mathcal{H}}
+ \alpha f(B)$. -/
theorem cfc_le_sSup_add_smul_cfc_of_le {m M : ℝ} (hmM : m < M) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc m M)) (hf : ConvexOn ℝ (Set.Icc m M) f)
    (hf_mono : MonotoneOn f (Set.Icc m M)) {α : ℝ} (hα : 0 ≤ α)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Icc m M) (hsB : spectrum ℝ B ⊆ Set.Icc m M) (hAB : A ≤ B) :
    cfc f A ≤
      sSup ((fun s : ℝ ↦
        Real.secantSlope f m M * s + Real.secantIntercept f m M - α * f s) '' Set.Icc m M) •
          (1 : H →L[ℂ] H) + α • cfc f B :=
  (cfc_le_secant hmM hfc hf hA hsA).trans
    (secant_le_sSup_add_smul_cfc_of_le hfc hf hf_mono hα hA hB hsA hsB hAB)

/-- Power-chord refinement of the monotone Mond–Pečarić operator inequality: when $f > 0$ and
$f^t$ is convex on $[m, M]$ for $t \in (0, 1)$,
$f(A) \le W_{f, t}(A) \le \bigl(\sup_{s \in [m, M]} (a_f s + b_f - \alpha f(s))\bigr)
\mathbf{1}_{\mathcal{H}} + \alpha f(B)$. -/
theorem powerChord_le_sSup_add_smul_cfc_of_le {m M t : ℝ} (hmM : m < M) (ht : t ∈ Set.Ioo 0 1)
    {f : ℝ → ℝ} (hfc : ContinuousOn f (Set.Icc m M)) (hfpos : ∀ s ∈ Set.Icc m M, 0 < f s)
    (hft : ConvexOn ℝ (Set.Icc m M) (fun s ↦ f s ^ t))
    (hf_mono : MonotoneOn f (Set.Icc m M)) {α : ℝ} (hα : 0 ≤ α)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Icc m M) (hsB : spectrum ℝ B ⊆ Set.Icc m M) (hAB : A ≤ B) :
    cfc f A ≤ powerChord f m M t A ∧
      powerChord f m M t A ≤
        sSup ((fun s : ℝ ↦
          Real.secantSlope f m M * s + Real.secantIntercept f m M - α * f s) '' Set.Icc m M) •
            (1 : H →L[ℂ] H) + α • cfc f B := by
  have hf : ConvexOn ℝ (Set.Icc m M) f :=
    ConvexOn.of_rpow_convexOn hft ht fun s hs ↦ (hfpos s hs).le
  exact ⟨cfc_le_powerChord hmM ht hfc hfpos hft hA hsA,
    (powerChord_le_secant hmM ht hfpos hft hA hsA).trans
      (secant_le_sSup_add_smul_cfc_of_le hfc hf hf_mono hα hA hB hsA hsB hAB)⟩

private lemma monotoneOn_rpow_Icc_of_pos {m M r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) :
    MonotoneOn (fun s : ℝ ↦ s ^ r) (Set.Icc m M) := fun _ hx _ _ hxy ↦
  _root_.Real.rpow_le_rpow (hm.trans_le hx.1).le hxy hr

private lemma rpow_le_sSup_add_smul_rpow_of_le {m M r α : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r) (hα : 0 ≤ α) {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Icc m M) (hsB : spectrum ℝ B ⊆ Set.Icc m M) (hAB : A ≤ B) :
    A ^ r ≤ sSup ((fun s : ℝ ↦
      Real.secantSlope (· ^ r) m M * s + Real.secantIntercept (· ^ r) m M - α * s ^ r) ''
        Set.Icc m M) • (1 : H →L[ℂ] H) + α • (B ^ r) := by
  rw [CFC.rpow_eq_cfc_real (isStrictlyPositive_of_spectrum_subset_Icc hm hA hsA).nonneg,
    CFC.rpow_eq_cfc_real (isStrictlyPositive_of_spectrum_subset_Icc hm hB hsB).nonneg]
  exact cfc_le_sSup_add_smul_cfc_of_le hmM
    (continuousOn_id.rpow_const fun _ hs ↦ Or.inl (hm.trans_le hs.1).ne')
    (Real.convexOn_rpow_Icc hm (Or.inl hr.le))
    (monotoneOn_rpow_Icc_of_pos hm (zero_lt_one.trans hr).le) hα hA hB hsA hsB hAB

private lemma powerChord_rpow_le_sSup_add_smul_rpow_of_le {m M r t α : ℝ} (hm : 0 < m)
    (hmM : m < M) (hr : 1 < r) (ht : t ∈ Set.Ioo 0 1) (hrt : 1 / t ≤ r) (hα : 0 ≤ α)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Icc m M) (hsB : spectrum ℝ B ⊆ Set.Icc m M) (hAB : A ≤ B) :
    A ^ r ≤ powerChord (· ^ r) m M t A ∧
      powerChord (· ^ r) m M t A ≤ sSup ((fun s : ℝ ↦
        Real.secantSlope (· ^ r) m M * s + Real.secantIntercept (· ^ r) m M - α * s ^ r) ''
          Set.Icc m M) • (1 : H →L[ℂ] H) + α • (B ^ r) := by
  rw [CFC.rpow_eq_cfc_real (isStrictlyPositive_of_spectrum_subset_Icc hm hA hsA).nonneg,
    CFC.rpow_eq_cfc_real (isStrictlyPositive_of_spectrum_subset_Icc hm hB hsB).nonneg]
  exact powerChord_le_sSup_add_smul_cfc_of_le hmM ht
    (continuousOn_id.rpow_const fun _ hs ↦ Or.inl (hm.trans_le hs.1).ne')
    (fun _ hs ↦ _root_.Real.rpow_pos_of_pos (hm.trans_le hs.1) r)
    (Real.convexOn_rpow_rpow_Icc hm ht.1 (Or.inl hrt))
    (monotoneOn_rpow_Icc_of_pos hm (zero_lt_one.trans hr).le) hα hA hB hsA hsB hAB

/-- **Furuta's order-preserving power inequality** ($r > 1$): if $0 < m < M$, $r > 1$, and
self-adjoint operators $A \le B$ have spectra in $[m, M]$, then
$A^r \le K(m, M, r) B^r$. -/
theorem rpow_le_kantorovichConstant_smul_rpow {m M r : ℝ} (hm : 0 < m) (hmM : m < M) (hr : 1 < r)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Icc m M) (hsB : spectrum ℝ B ⊆ Set.Icc m M) (hAB : A ≤ B) :
    A ^ r ≤ Real.kantorovichConstant m M r • (B ^ r) := by
  have hstep := rpow_le_sSup_add_smul_rpow_of_le hm hmM hr
    (Real.kantorovichConstant_pos hm hmM (Or.inl hr)).le hA hB hsA hsB hAB
  rw [Real.sSup_secant_sub_kantorovichConstant_rpow hm hmM (Or.inl hr), zero_smul, zero_add]
    at hstep
  exact hstep

/-- **Furuta's order-preserving power inequality** for all $r \ge 1$ (with the convention
$K(m, M, 1) = 1$): if $0 < m < M$, $r \ge 1$, and self-adjoint $A \le B$ have spectra in $[m, M]$,
then $A^r \le (\text{if } r = 1 \text{ then } 1 \text{ else } K(m, M, r)) B^r$. -/
theorem rpow_le_ite_kantorovichConstant_smul_rpow {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 ≤ r) {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Icc m M) (hsB : spectrum ℝ B ⊆ Set.Icc m M) (hAB : A ≤ B) :
    A ^ r ≤ (if r = 1 then (1 : ℝ) else Real.kantorovichConstant m M r) • (B ^ r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · have hAsp : IsStrictlyPositive A := isStrictlyPositive_of_spectrum_subset_Icc hm hA hsA
    have hBsp : IsStrictlyPositive B := isStrictlyPositive_of_spectrum_subset_Icc hm hB hsB
    simpa [CFC.rpow_one A hAsp.nonneg, CFC.rpow_one B hBsp.nonneg] using hAB
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr_gt.ne']
    exact rpow_le_kantorovichConstant_smul_rpow hm hmM hr_gt hA hB hsA hsB hAB

/-- Additive Furuta power inequality: if $0 < m < M$, $r > 1$, and self-adjoint $A \le B$ have
spectra in $[m, M]$, then $A^r \le C(m, M, r)\mathbf{1}_{\mathcal{H}} + B^r$. -/
theorem rpow_le_kantorovichDiffConstant_add_rpow {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r) {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Icc m M) (hsB : spectrum ℝ B ⊆ Set.Icc m M) (hAB : A ≤ B) :
    A ^ r ≤ Real.kantorovichDiffConstant m M r • (1 : H →L[ℂ] H) + (B ^ r) := by
  have hstep := rpow_le_sSup_add_smul_rpow_of_le hm hmM hr zero_le_one hA hB hsA hsB hAB
  simp only [one_mul, one_smul,
    Real.sSup_secant_sub_rpow_eq_kantorovichDiffConstant hm hmM (Or.inl hr)] at hstep
  exact hstep

/-- Power-chord refinement of Furuta's multiplicative power inequality: if $0 < m < M$, $r > 1$,
$t \in (0, 1)$ with $1/t \le r$, and self-adjoint $A \le B$ have spectra in $[m, M]$, then
$A^r \le W_{x^r, t}(A) \le K(m, M, r) B^r$. -/
theorem powerChord_rpow_le_kantorovichConstant_smul_rpow {m M r t : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r) (ht : t ∈ Set.Ioo 0 1) (hrt : 1 / t ≤ r)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Icc m M) (hsB : spectrum ℝ B ⊆ Set.Icc m M) (hAB : A ≤ B) :
    A ^ r ≤ powerChord (· ^ r) m M t A ∧
      powerChord (· ^ r) m M t A ≤ Real.kantorovichConstant m M r • (B ^ r) := by
  obtain ⟨h1, h2⟩ := powerChord_rpow_le_sSup_add_smul_rpow_of_le hm hmM hr ht hrt
    (Real.kantorovichConstant_pos hm hmM (Or.inl hr)).le hA hB hsA hsB hAB
  rw [Real.sSup_secant_sub_kantorovichConstant_rpow hm hmM (Or.inl hr), zero_smul, zero_add] at h2
  exact ⟨h1, h2⟩

/-- Power-chord refinement of the additive Furuta power inequality: if $0 < m < M$, $r > 1$,
$t \in (0, 1)$ with $1/t \le r$, and self-adjoint $A \le B$ have spectra in $[m, M]$, then
$A^r \le W_{x^r, t}(A) \le C(m, M, r)\mathbf{1}_{\mathcal{H}} + B^r$. -/
theorem powerChord_rpow_le_kantorovichDiffConstant_add_rpow {m M r t : ℝ} (hm : 0 < m)
    (hmM : m < M) (hr : 1 < r) (ht : t ∈ Set.Ioo 0 1) (hrt : 1 / t ≤ r)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hsA : spectrum ℝ A ⊆ Set.Icc m M) (hsB : spectrum ℝ B ⊆ Set.Icc m M) (hAB : A ≤ B) :
    A ^ r ≤ powerChord (· ^ r) m M t A ∧
      powerChord (· ^ r) m M t A ≤
        Real.kantorovichDiffConstant m M r • (1 : H →L[ℂ] H) + (B ^ r) := by
  obtain ⟨h1, h2⟩ := powerChord_rpow_le_sSup_add_smul_rpow_of_le hm hmM hr ht hrt
    zero_le_one hA hB hsA hsB hAB
  simp only [one_mul, one_smul,
    Real.sSup_secant_sub_rpow_eq_kantorovichDiffConstant hm hmM (Or.inl hr)] at h2
  exact ⟨h1, h2⟩

end Furuta

end ContinuousLinearMap

end PaperLib
