module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RepresentationTheory.Induced
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Module.Projective
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.Algebra.MonoidAlgebra.CosetBasis
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.TNilpotent

/-!
# Characteristic-Zero Character Kernels and Villamayor's Coprime-Index Radical Theorem

This module establishes two bridge principles between ordinary and modular group representations:

1. **Characteristic-zero character detection of representation kernels on torsion elements**:
   over any characteristic-zero field `K`, a finite-order endomorphism (`f ^ n = 1`, `n ≠ 0`) on a
   finite-dimensional `K`-vector space `V` has trace `Module.finrank K V` iff `f = 1`, proved via
   scalar extension to `AlgebraicClosure K` and cyclotomic embedding over `ℚ` into `ℂ`. Hence for
   any finite-dimensional representation `ρ` over `K` and torsion element `g`, `g ∈ ρ.ker` iff
   `ρ.character g = ρ.character 1`.
2. **Villamayor's coprime-index radical theorem and projective-cover restriction**:
   for `H ≤ G` with `IsUnit (H.index : R)`, coset averaging upgrades `R[H]`-linear left/right
   inverses to `R[G]`-linear ones, gives relative `H`-projectivity (`Rep` counit section and module
   lifting), and reflects module semisimplicity, while restriction preserves projectivity for any
   subgroup. For `N ⊲ G`, the left ideal `R[G] · rad(R[N])` is two-sided and equals the right ideal
   `rad(R[N]) · R[G]`; when `G` is finite and `IsUnit (N.index : F)` over a field `F`, it equals
   `Ring.jacobson F[G]`, radical-top submodules agree on restriction, and `F[G]`-projective covers
   restrict to `F[N]`-projective covers.

## Main declarations

- `Module.End.trace_eq_finrank_iff_of_charZero`, `Representation.char_eq_finrank_iff_of_charZero`,
  `Representation.char_eq_finrank_iff_of_pow_eq_one_of_charZero`,
  `Representation.mem_ker_iff_char_eq_of_charZero`, `FDRep.mem_ker_iff_char_eq_of_charZero`,
  `FDRep.coe_iInf_ker_of_charZero`.
- `MonoidAlgebra.exists_leftInverse_of_restrictScalars`,
  `MonoidAlgebra.exists_rightInverse_of_restrictScalars`,
  `MonoidAlgebra.exists_lift_of_restrictScalars_rightInverse`,
  `Rep.exists_section_indRes_counit_of_isUnit_index`,
  `MonoidAlgebra.projective_restrictScalars_of_subgroup`,
  `MonoidAlgebra.isSemisimpleModule_of_restrictScalars`.
- `MonoidAlgebra.isTwoSided_span_mapDomain_jacobson`,
  `MonoidAlgebra.span_mapDomain_jacobson_eq_span_mulOpposite`,
  `MonoidAlgebra.jacobson_eq_span_map_jacobson_of_normal`,
  `MonoidAlgebra.coe_jacobson_eq_span_mulOpposite_of_normal`,
  `MonoidAlgebra.jacobson_smul_top_restrictScalars_of_normal`,
  `TauCeti.IsProjectiveCover.restrictScalars_monoidAlgebra_of_normal`.
- `Representation.ratCyclicTwoSign_ker_and_char`,
  `MonoidAlgebra.villamayor_perm_fin_three_zmod_three`,
  `MonoidAlgebra.jacobson_ne_span_map_jacobson_bot_zmod_two`.
-/

@[expose] public section

open CategoryTheory
open scoped MonoidAlgebra TensorProduct

universe u v w

/-! ### 1. Characteristic-Zero Character Kernels on Torsion Elements -/

namespace Module.End

/-- Over any field $K$ of characteristic zero, an endomorphism $f$ of finite order ($f^n = 1$,
$n \neq 0$) on a finite-dimensional $K$-vector space $V$ has trace equal to $\dim_K V$ iff
$f = 1$. -/
theorem trace_eq_finrank_iff_of_charZero {K : Type u} {V : Type v} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {f : Module.End K V} {n : ℕ}
    (hn : n ≠ 0) (hf : f ^ n = 1) :
    LinearMap.trace K V f = (Module.finrank K V : K) ↔ f = 1 := by
  refine ⟨fun htr ↦ ?_, fun h1 ↦ by rw [h1, LinearMap.trace_one]⟩
  classical
  let L := AlgebraicClosure K
  let fL : Module.End L (L ⊗[K] V) := f.baseChange L
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfL : fL ^ n = 1 := by rw [← LinearMap.baseChange_pow, hf, LinearMap.baseChange_one]
  have htrL : LinearMap.trace L (L ⊗[K] V) fL = (Module.finrank L (L ⊗[K] V) : L) := by
    rw [LinearMap.trace_baseChange, htr, Module.finrank_tensorProduct, Module.finrank_self,
      one_mul, map_natCast]
  let S : Finset L := (Module.End.finite_hasEigenvalue fL).toFinset
  have htr_sum : LinearMap.trace L (L ⊗[K] V) fL =
      ∑ μ ∈ S, (Module.finrank L (fL.eigenspace μ) : L) * μ := by
    simpa [S, pow_one] using fL.trace_pow_eq_sum_eigenvalue_pow hnL hfL 1
  have hdim_sum : (Module.finrank L (L ⊗[K] V) : L) =
      ∑ μ ∈ S, (Module.finrank L (fL.eigenspace μ) : L) := by
    simpa [S] using fL.trace_pow_eq_sum_eigenvalue_pow hnL hfL 0
  have hμ_pow : ∀ μ ∈ S, μ ^ n = 1 := fun μ hμ ↦
    Module.End.pow_eq_one_of_hasEigenvalue hfL
      ((Module.End.finite_hasEigenvalue fL).mem_toFinset.mp hμ)
  have hint : ∀ x ∈ (↑S : Set L), IsIntegral ℚ x := fun μ hμ ↦
    IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
      (by rw [hμ_pow μ (Finset.mem_coe.mp hμ)]; exact isIntegral_one)
  let E : IntermediateField ℚ L := IntermediateField.adjoin ℚ (↑S : Set L)
  have : Algebra.IsAlgebraic ℚ E := IntermediateField.isAlgebraic_adjoin hint
  let φ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  let μE : ∀ μ ∈ S, E := fun μ hμ ↦ ⟨μ, IntermediateField.subset_adjoin ℚ (↑S : Set L) hμ⟩
  have hsumE : ∑ μ ∈ S.attach, (Module.finrank L (fL.eigenspace μ.val) : E) * μE μ.val μ.property =
      ∑ μ ∈ S.attach, (Module.finrank L (fL.eigenspace μ.val) : E) := by
    apply (FaithfulSMul.algebraMap_injective E L).eq_iff.mp
    simp only [map_sum, map_mul, map_natCast]
    have hL1 : ∑ x ∈ S.attach, (Module.finrank L (fL.eigenspace x.val) : L) *
        algebraMap E L (μE x.val x.property) =
          ∑ μ ∈ S, (Module.finrank L (fL.eigenspace μ) : L) * μ :=
      Finset.sum_attach S fun μ ↦ (Module.finrank L (fL.eigenspace μ) : L) * μ
    have hL2 : ∑ x ∈ S.attach, (Module.finrank L (fL.eigenspace x.val) : L) =
        ∑ μ ∈ S, (Module.finrank L (fL.eigenspace μ) : L) :=
      Finset.sum_attach S fun μ ↦ (Module.finrank L (fL.eigenspace μ) : L)
    rw [hL1, hL2, ← htr_sum, htrL, hdim_sum]
  have hsumC := congrArg φ hsumE; simp only [map_sum, map_mul, map_natCast] at hsumC
  have hre_sum : ∑ x ∈ S.attach,
      (Module.finrank L (fL.eigenspace x.val) : ℝ) * (φ (μE x.val x.property)).re =
      ∑ x ∈ S.attach, (Module.finrank L (fL.eigenspace x.val) : ℝ) := by
    simpa [← Complex.ofReal_natCast, Complex.re_ofReal_mul] using congrArg Complex.re hsumC
  have hnorm : ∀ x ∈ S.attach, ‖φ (μE x.val x.property)‖ = 1 := fun x _ ↦ by
    have hx1 : (μE x.val x.property) ^ n = 1 := Subtype.ext (hμ_pow x.val x.property)
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hx1, map_one]) hn
  have hterm_le : ∀ x ∈ S.attach,
      (Module.finrank L (fL.eigenspace x.val) : ℝ) * (φ (μE x.val x.property)).re ≤
        (Module.finrank L (fL.eigenspace x.val) : ℝ) := fun x hx ↦ by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank L (fL.eigenspace x.val)),
      (Complex.re_le_norm (φ (μE x.val x.property))).trans_eq (hnorm x hx)]
  have hdiff : ∑ x ∈ S.attach,
      ((Module.finrank L (fL.eigenspace x.val) : ℝ) -
        (Module.finrank L (fL.eigenspace x.val) : ℝ) * (φ (μE x.val x.property)).re) = 0 := by
    rw [Finset.sum_sub_distrib, hre_sum, sub_self]
  have hterm_eq := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
    sub_nonneg.mpr (hterm_le x hx)).mp hdiff
  have hμ_eq_one : ∀ μ ∈ S, μ = 1 := fun μ hμ ↦ by
    let x : S := ⟨μ, hμ⟩
    have hne := Module.End.hasEigenvalue_iff.mp
      ((Module.End.finite_hasEigenvalue fL).mem_toFinset.mp hμ)
    have hposR : (0 : ℝ) < (Module.finrank L (fL.eigenspace μ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa [Submodule.finrank_eq_zero] using hne))
    have hzero := hterm_eq x (Finset.mem_attach S x)
    have hre_eq : (φ (μE μ hμ)).re = 1 := by nlinarith
    have hsq :
        (φ (μE μ hμ)).re * (φ (μE μ hμ)).re + (φ (μE μ hμ)).im * (φ (μE μ hμ)).im = 1 := by
      have hsq' : ‖φ (μE μ hμ)‖ ^ 2 = 1 := by rw [hnorm x (Finset.mem_attach S x), one_pow]
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq'
    have him_eq : (φ (μE μ hμ)).im = 0 := by nlinarith [mul_self_nonneg (φ (μE μ hμ)).im]
    have hC1 : φ (μE μ hμ) = 1 := Complex.ext hre_eq (by simpa using him_eq)
    exact congrArg Subtype.val (φ.injective (hC1.trans φ.map_one.symm))
  have hfL1 : fL = 1 := by
    have hspan := (Module.End.isSemisimple_of_pow_eq_one hnL hfL).iSup_eigenspace_eq_top
    have hker : LinearMap.ker (fL - 1) = ⊤ := by
      rw [← top_le_iff, ← hspan, iSup_le_iff]; intro μ z hz
      by_cases hz0 : z = 0
      · simp [hz0]
      · have hμS : μ ∈ S := (Module.End.finite_hasEigenvalue fL).mem_toFinset.mpr
          (Module.End.hasEigenvalue_iff.mpr fun hbot ↦
            hz0 (by rwa [hbot, Submodule.mem_bot] at hz))
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self,
          Module.End.mem_eigenspace_iff.mp hz, hμ_eq_one μ hμS, one_smul, sub_self]
    exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp hker)
  ext v
  have hv := LinearMap.congr_fun hfL1 ((1 : L) ⊗ₜ[K] v)
  simp only [fL, LinearMap.baseChange_tmul, one_apply_eq_self] at hv
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := V)
    (Algebra.linearMap K L) (RingHom.injective (algebraMap K L))
  have h1 : (1 : K) ⊗ₜ[K] f v = (1 : K) ⊗ₜ[K] v :=
    hinj (by simpa [LinearMap.rTensor_tmul] using hv)
  simpa using congrArg (TensorProduct.lid K V) h1

end Module.End

namespace Representation

variable {K : Type u} {G : Type v} {V : Type w} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over a characteristic-zero field $K$, $\chi_\rho(g) = \dim_K V$ iff $\rho(g) = 1$ when
$g^n = 1$ ($n \neq 0$). -/
theorem char_eq_finrank_iff_of_pow_eq_one_of_charZero [Monoid G] (ρ : Representation K G V)
    {g : G} {n : ℕ} (hn : n ≠ 0) (hg : g ^ n = 1) :
    ρ.character g = (Module.finrank K V : K) ↔ ρ g = 1 :=
  Module.End.trace_eq_finrank_iff_of_charZero hn (by rw [← map_pow, hg, map_one])

/-- Over a characteristic-zero field $K$, $\chi_\rho(g) = \dim_K V$ iff $\rho(g) = 1$ for any
torsion element $g$. -/
theorem char_eq_finrank_iff_of_charZero [Monoid G] (ρ : Representation K G V) {g : G}
    (hg : IsOfFinOrder g) :
    ρ.character g = (Module.finrank K V : K) ↔ ρ g = 1 :=
  char_eq_finrank_iff_of_pow_eq_one_of_charZero ρ hg.orderOf_pos.ne' (pow_orderOf_eq_one g)

/-- Over a characteristic-zero field $K$, a torsion element $g \in G$ lies in $\ker \rho$ iff
$\chi_\rho(g) = \chi_\rho(1)$. -/
theorem mem_ker_iff_char_eq_of_charZero [Group G] (ρ : Representation K G V) {g : G}
    (hg : IsOfFinOrder g) :
    g ∈ ρ.ker ↔ ρ.character g = ρ.character 1 := by
  rw [MonoidHom.mem_ker, char_one, char_eq_finrank_iff_of_charZero ρ hg]

end Representation

namespace FDRep

variable {K : Type u} {G : Type v} [Field K] [CharZero K] [Group G]

/-- Over a characteristic-zero field $K$, a torsion element $g \in G$ lies in `V.ρ.ker` iff
`V.character g = V.character 1`. -/
theorem mem_ker_iff_char_eq_of_charZero (V : FDRep K G) {g : G} (hg : IsOfFinOrder g) :
    g ∈ V.ρ.ker ↔ V.character g = V.character 1 :=
  Representation.mem_ker_iff_char_eq_of_charZero V.ρ hg

/-- Over a characteristic-zero field $K$ and a torsion group $G$, the common kernel of a family of
finite-dimensional representations is the common identity-value locus of their characters. -/
theorem coe_iInf_ker_of_charZero {ι : Type*} (V : ι → FDRep K G) (hG : IsMulTorsion G) :
    ((⨅ i, (V i).ρ.ker : Subgroup G) : Set G) =
      {g | ∀ i, (V i).character g = (V i).character 1} := by
  ext g; simp only [Subgroup.coe_iInf, Set.mem_iInter, SetLike.mem_coe, Set.mem_ofPred_eq]
  exact forall_congr' fun i ↦ mem_ker_iff_char_eq_of_charZero (V i) (hG g)

end FDRep

/-! ### 2. Relative Projectivity, Projective Restriction, and Semisimplicity Reflection -/

namespace MonoidAlgebra

section RelativeProjectivity

private theorem exists_cosetTrace_linearMap {R : Type u} {G : Type v} {V : Type w} {W : Type*}
    [CommRing R] [Group G] (H : Subgroup G) [H.FiniteIndex]
    [AddCommGroup V] [Module R[G] V] [AddCommGroup W] [Module R[G] W] :
    let : Module R[H] V := Module.compHom V (mapDomainRingHom R H.subtype)
    let : Module R[H] W := Module.compHom W (mapDomainRingHom R H.subtype)
    ∀ (s₀ : W →ₗ[R[H]] V),
      ∃ Φ : W →ₗ[R[G]] V, ∀ w : W,
        Φ w = @Finset.sum (G ⧸ H) V _ (@Finset.univ (G ⧸ H) H.fintypeQuotientOfFiniteIndex)
          (fun x ↦ single x.out (1 : R) • s₀ (single (x.out : G)⁻¹ (1 : R) • w)) := by
  intro instV instW s₀
  let := H.fintypeQuotientOfFiniteIndex
  let : Module R V := Module.compHom V (algebraMap R R[G])
  let : Module R W := Module.compHom W (algebraMap R R[G])
  have : IsScalarTower R R[G] V := IsScalarTower.of_compHom R R[G] V
  have : IsScalarTower R R[G] W := IsScalarTower.of_compHom R R[G] W
  have hs_R : ∀ (c : R) (w : W), s₀ (c • w) = c • s₀ w := fun c w ↦ by
    have hc1 : (c • w : W) = (single (1 : H) c : R[H]) • w := by
      change (single (1 : G) c : R[G]) • w = (mapDomain H.subtype (single (1 : H) c) : R[G]) • w
      simp
    have hc2 : (c • s₀ w : V) = (single (1 : H) c : R[H]) • s₀ w := by
      change (single (1 : G) c : R[G]) • s₀ w =
        (mapDomain H.subtype (single (1 : H) c) : R[G]) • s₀ w
      simp
    rw [hc1, hc2, s₀.map_smul]
  have hs_H : ∀ (n : H) (w : W),
      s₀ (single (n : G) (1 : R) • w) = single (n : G) (1 : R) • s₀ w := fun n w ↦ by
    have h1 : single (n : G) (1 : R) • w = (single n (1 : R) : R[H]) • w := by
      change single (n : G) (1 : R) • w = mapDomain H.subtype (single n (1 : R)) • w; simp
    have h2 : single (n : G) (1 : R) • s₀ w = (single n (1 : R) : R[H]) • s₀ w := by
      change single (n : G) (1 : R) • s₀ w = mapDomain H.subtype (single n (1 : R)) • s₀ w; simp
    rw [h1, h2]; exact s₀.map_smul (single n (1 : R)) w
  let conjS (g : G) : W →ₗ[R] V :=
    { toFun := fun w ↦ single g (1 : R) • s₀ (single g⁻¹ (1 : R) • w)
      map_add' := fun x y ↦ by simp [smul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        rw [smul_comm (single g⁻¹ (1 : R)) c x, hs_R, smul_comm (single g (1 : R)) c] }
  have hconj_eq : ∀ {g₁ g₂ : G}, (g₁ : G ⧸ H) = (g₂ : G ⧸ H) → conjS g₁ = conjS g₂ := by
    intro g₁ g₂ hmk
    let n : H := ⟨g₁⁻¹ * g₂, QuotientGroup.eq.mp hmk⟩
    have hg₂ : g₂ = g₁ * (n : G) := by simp [n]
    ext w; simp only [conjS, LinearMap.coe_mk, AddHom.coe_mk, hg₂]
    have hinv : (g₁ * (n : G))⁻¹ = ((n⁻¹ : H) : G) * g₁⁻¹ := by simp
    have hmul1 : single (g₁ * (n : G)) (1 : R) = single g₁ (1 : R) * single (n : G) (1 : R) := by
      simp [single_mul_single]
    have hmul2 : single (((n⁻¹ : H) : G) * g₁⁻¹) (1 : R) =
        single ((n⁻¹ : H) : G) (1 : R) * single g₁⁻¹ (1 : R) := by simp [single_mul_single]
    rw [hinv, hmul1, hmul2, mul_smul, mul_smul, hs_H n⁻¹, ← mul_smul (single (n : G) (1 : R))]
    simp [single_mul_single, ← one_def]
  let sumF : W →ₗ[R] V := ∑ x : G ⧸ H, conjS x.out
  have hequiv : ∀ (h : G) (w : W),
      sumF (single h (1 : R) • w) = single h (1 : R) • sumF w := fun h w ↦ by
    simp only [sumF, LinearMap.sum_apply, Finset.smul_sum]
    refine (Fintype.sum_equiv (MulAction.toPerm h) _ _ fun x ↦ ?_).symm
    have hmk : ((h * x.out : G) : G ⧸ H) = ((h • x).out : G ⧸ H) := by
      rw [← QuotientGroup.mk_out_smul, QuotientGroup.out_eq']
    change single h (1 : R) • conjS x.out w = conjS (h • x).out (single h (1 : R) • w)
    rw [LinearMap.congr_fun (hconj_eq hmk).symm (single h (1 : R) • w)]
    simp only [conjS, LinearMap.coe_mk, AddHom.coe_mk, mul_inv_rev, ← mul_smul,
      single_mul_single, one_mul, inv_mul_cancel_right]
  exact ⟨equivariantOfLinearOfComm sumF hequiv, fun w ↦ LinearMap.sum_apply _ _ w⟩

/-- **Relative Maschke retraction principle**: if `IsUnit (H.index : R)`, any `R[G]`-linear map
`i : V → W` admitting an `R[H]`-linear left inverse admits an `R[G]`-linear left inverse. -/
theorem exists_leftInverse_of_restrictScalars {R : Type u} {G : Type v}
    {V : Type w} {W : Type*} [CommRing R] [Group G] (H : Subgroup G) [H.FiniteIndex]
    (hcop : IsUnit (H.index : R)) [AddCommGroup V] [Module R[G] V]
    [AddCommGroup W] [Module R[G] W] (i : V →ₗ[R[G]] W) :
    let : Module R[H] V := Module.compHom V (mapDomainRingHom R H.subtype)
    let : Module R[H] W := Module.compHom W (mapDomainRingHom R H.subtype)
    (∃ s₀ : W →ₗ[R[H]] V, Function.LeftInverse s₀ i) →
      ∃ s : W →ₗ[R[G]] V, s.comp i = LinearMap.id := by
  intro instV instW ⟨s₀, hs₀⟩
  let := H.fintypeQuotientOfFiniteIndex
  let : Module R V := Module.compHom V (algebraMap R R[G])
  have : IsScalarTower R R[G] V := IsScalarTower.of_compHom R R[G] V
  obtain ⟨u, hu⟩ := hcop
  obtain ⟨Φ, hΦ⟩ := exists_cosetTrace_linearMap H s₀
  refine ⟨(↑u⁻¹ : R) • Φ, LinearMap.ext fun v ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, hΦ]
  have hterm : ∀ x : G ⧸ H,
      single x.out (1 : R) • s₀ (single (x.out : G)⁻¹ (1 : R) • i v) = v := fun x ↦ by
    rw [← i.map_smul, hs₀, ← mul_smul, single_mul_single, one_mul, mul_inv_cancel, ← one_def,
      one_smul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Subgroup.index_eq_card, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← hu, Units.inv_mul, one_smul]

/-- **Relative Maschke section principle**: if `IsUnit (H.index : R)`, any `R[G]`-linear map
`p : V → W` admitting an `R[H]`-linear right inverse admits an `R[G]`-linear right inverse. -/
theorem exists_rightInverse_of_restrictScalars {R : Type u} {G : Type v}
    {V : Type w} {W : Type*} [CommRing R] [Group G] (H : Subgroup G) [H.FiniteIndex]
    (hcop : IsUnit (H.index : R)) [AddCommGroup V] [Module R[G] V]
    [AddCommGroup W] [Module R[G] W] (p : V →ₗ[R[G]] W) :
    let : Module R[H] V := Module.compHom V (mapDomainRingHom R H.subtype)
    let : Module R[H] W := Module.compHom W (mapDomainRingHom R H.subtype)
    (∃ s₀ : W →ₗ[R[H]] V, Function.RightInverse s₀ p) →
      ∃ s : W →ₗ[R[G]] V, p.comp s = LinearMap.id := by
  intro instV instW ⟨s₀, hs₀⟩
  let := H.fintypeQuotientOfFiniteIndex
  let : Module R V := Module.compHom V (algebraMap R R[G])
  let : Module R W := Module.compHom W (algebraMap R R[G])
  have : IsScalarTower R R[G] V := IsScalarTower.of_compHom R R[G] V
  have : IsScalarTower R R[G] W := IsScalarTower.of_compHom R R[G] W
  obtain ⟨u, hu⟩ := hcop
  obtain ⟨Φ, hΦ⟩ := exists_cosetTrace_linearMap H s₀
  refine ⟨(↑u⁻¹ : R) • Φ, LinearMap.ext fun w ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, hΦ]
  have hpR : ∀ (c : R) (v : V), p (c • v) = c • p v := (p.restrictScalars R).map_smul
  rw [hpR, map_sum]
  have hterm : ∀ x : G ⧸ H,
      p (single x.out (1 : R) • s₀ (single (x.out : G)⁻¹ (1 : R) • w)) = w := fun x ↦ by
    rw [p.map_smul, hs₀, ← mul_smul, single_mul_single, one_mul, mul_inv_cancel, ← one_def,
      one_smul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Subgroup.index_eq_card, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← hu, Units.inv_mul, one_smul]

/-- **Relative $H$-projective lifting property**: if `IsUnit (H.index : R)`, every `R[G]`-linear
map `f : M → W` lifts across any `R[G]`-linear `p : V → W` admitting an `R[H]`-linear section. -/
theorem exists_lift_of_restrictScalars_rightInverse {R : Type u} {G : Type v}
    {M : Type w} {V W : Type*} [CommRing R] [Group G] (H : Subgroup G) [H.FiniteIndex]
    (hcop : IsUnit (H.index : R)) [AddCommGroup M] [Module R[G] M]
    [AddCommGroup V] [Module R[G] V] [AddCommGroup W] [Module R[G] W]
    (p : V →ₗ[R[G]] W) (f : M →ₗ[R[G]] W) :
    let : Module R[H] V := Module.compHom V (mapDomainRingHom R H.subtype)
    let : Module R[H] W := Module.compHom W (mapDomainRingHom R H.subtype)
    (∃ s₀ : W →ₗ[R[H]] V, Function.RightInverse s₀ p) →
      ∃ g : M →ₗ[R[G]] V, p.comp g = f := by
  intro instV instW hs₀
  obtain ⟨s, hs⟩ := exists_rightInverse_of_restrictScalars H hcop p hs₀
  exact ⟨s.comp f, by rw [← LinearMap.comp_assoc, hs, LinearMap.id_comp]⟩

/-- **Restriction preserves projective modules** for any subgroup `H ≤ G` and semiring `R`. -/
theorem projective_restrictScalars_of_subgroup {R : Type u} {G : Type v} {P : Type w}
    [Semiring R] [Group G] (H : Subgroup G) [AddCommMonoid P] [Module R[G] P]
    [Module.Projective R[G] P] :
    let : Module R[H] P := Module.compHom P (mapDomainRingHom R H.subtype)
    Module.Projective R[H] P := by
  intro instP
  let : Module R[H] R[G] := (mapDomainRingHom R H.subtype).toModule
  have : IsScalarTower R[H] R[G] R[G] := ⟨fun r y z ↦ mul_assoc (mapDomain H.subtype r) y z⟩
  have : IsScalarTower R[H] R[G] P := ⟨fun r y p ↦ mul_smul (mapDomain H.subtype r) y p⟩
  have : Module.Free R[H] R[G] :=
    Module.Free.of_basis (TauCeti.MonoidAlgebra.basisCosets R H.subtype H.subtype_injective)
  exact Module.Projective.trans R[H] R[G] P

/-- **Coprime-index semisimplicity reflection**: if `IsUnit (H.index : R)`, any `R[G]`-module
semisimple upon restriction to `R[H]` is semisimple over `R[G]`. -/
theorem isSemisimpleModule_of_restrictScalars {R : Type u} {G : Type v} {M : Type w}
    [CommRing R] [Group G] (H : Subgroup G) [H.FiniteIndex] (hcop : IsUnit (H.index : R))
    [AddCommGroup M] [Module R[G] M] :
    let : Module R[H] M := Module.compHom M (mapDomainRingHom R H.subtype)
    IsSemisimpleModule R[H] M → IsSemisimpleModule R[G] M := by
  intro instM hsemi
  let : Module R[H] R[G] := (mapDomainRingHom R H.subtype).toModule
  have : IsScalarTower R[H] R[G] M := ⟨fun r y m ↦ mul_smul (mapDomain H.subtype r) y m⟩
  rw [isSemisimpleModule_iff, complementedLattice_iff]; intro U
  let UH : Submodule R[H] M := U.restrictScalars R[H]
  obtain ⟨WH, hUWH⟩ := exists_isCompl UH
  let : Module R[H] U := Module.compHom U (mapDomainRingHom R H.subtype)
  let s₀ : M →ₗ[R[H]] U := UH.projectionOnto WH hUWH
  have hs₀ : Function.LeftInverse s₀ U.subtype :=
    fun u ↦ Subtype.ext (congrArg Subtype.val (UH.projectionOnto_apply_left hUWH ⟨u.val,
      u.property⟩))
  obtain ⟨s, hs⟩ := exists_leftInverse_of_restrictScalars H hcop U.subtype ⟨s₀, hs₀⟩
  exact ⟨LinearMap.ker s, LinearMap.isCompl_of_proj (DFunLike.congr_fun hs)⟩

end RelativeProjectivity

end MonoidAlgebra

namespace Rep

/-- **Categorical relative $H$-projectivity at invertible index**: if `IsUnit (H.index : R)`, the
induction–restriction counit of every `M : Rep R G` admits a `G`-equivariant section. -/
theorem exists_section_indRes_counit_of_isUnit_index {R : Type u} {G : Type v}
    [CommRing R] [Group G] (H : Subgroup G) [H.FiniteIndex] (hcop : IsUnit (H.index : R))
    (M : Rep.{max u v w} R G) :
    ∃ σ : M ⟶ Rep.ind H.subtype (Rep.res H.subtype M),
      σ ≫ (Rep.indResAdjunction R H.subtype).counit.app M = 𝟙 M := by
  let := H.fintypeQuotientOfFiniteIndex
  obtain ⟨u, hu⟩ := hcop
  let adj := Rep.indResAdjunction.{max u v w} R H.subtype
  let I := Rep.ind H.subtype (Rep.res H.subtype M)
  let u₀ := adj.unit.app (Rep.res H.subtype M); let ε := adj.counit.app M
  have htri : u₀ ≫ (Rep.resFunctor H.subtype).map ε = 𝟙 (Rep.res H.subtype M) :=
    adj.right_triangle_components M
  have hsummand : ∀ {t₁ t₂ : G}, (t₁ : G ⧸ H) = (t₂ : G ⧸ H) → ∀ m : M,
      I.ρ t₁ (u₀.hom (M.ρ t₁⁻¹ m)) = I.ρ t₂ (u₀.hom (M.ρ t₂⁻¹ m)) := by
    intro t₁ t₂ ht m
    let s : H := ⟨t₁⁻¹ * t₂, QuotientGroup.eq.mp ht⟩
    have ht₂ : t₂ = t₁ * (s : G) := by simp [s]
    have hcomm : u₀.hom (M.ρ (s⁻¹ : G) (M.ρ t₁⁻¹ m)) =
        I.ρ (s⁻¹ : G) (u₀.hom (M.ρ t₁⁻¹ m)) := Rep.hom_comm_apply u₀ s⁻¹ (M.ρ t₁⁻¹ m)
    rw [ht₂, mul_inv_rev, map_mul I.ρ, mul_apply_eq_comp, map_mul M.ρ, mul_apply_eq_comp,
      hcomm, ← mul_apply_eq_comp (I.ρ (s : G)), ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  let σ : M ⟶ I := Rep.ofHom
    { toFun := fun m ↦ (↑u⁻¹ : R) • ∑ q : G ⧸ H, I.ρ q.out (u₀.hom (M.ρ (q.out : G)⁻¹ m))
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib, smul_add]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, smul_comm r (↑u⁻¹ : R)]; congr 1; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, map_smul, map_smul]
      isIntertwining' := fun g ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, map_smul, map_sum]
        refine congrArg ((↑u⁻¹ : R) • ·)
          (Fintype.sum_bijective (g⁻¹ • ·) (MulAction.bijective g⁻¹) _ _ fun q ↦ ?_)
        have hq : ((g * (g⁻¹ • q).out : G) : G ⧸ H) = (q.out : G ⧸ H) := by
          rw [← QuotientGroup.mk_out_smul, smul_inv_smul, QuotientGroup.out_eq']
        rw [← hsummand hq (M.ρ g m), mul_inv_rev, map_mul I.ρ, mul_apply_eq_comp, map_mul M.ρ,
          mul_apply_eq_comp, ← mul_apply_eq_comp (M.ρ g⁻¹), ← map_mul, inv_mul_cancel, map_one,
          one_apply_eq_self] }
  refine ⟨σ, Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))⟩
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, Rep.hom_id, Representation.IntertwiningMap.id_apply]
  change ε.hom ((↑u⁻¹ : R) • ∑ q : G ⧸ H, I.ρ q.out (u₀.hom (M.ρ (q.out : G)⁻¹ m))) = m
  rw [map_smul, map_sum]
  have hterm : ∀ q : G ⧸ H, ε.hom (I.ρ q.out (u₀.hom (M.ρ (q.out : G)⁻¹ m))) = m := fun q ↦ by
    have hc : ε.hom (I.ρ q.out (u₀.hom (M.ρ (q.out : G)⁻¹ m))) =
        M.ρ q.out (ε.hom (u₀.hom (M.ρ (q.out : G)⁻¹ m))) :=
      Rep.hom_comm_apply ε q.out (u₀.hom (M.ρ (q.out : G)⁻¹ m))
    rw [hc]
    have huε := congrArg (fun f ↦ f.hom (M.ρ (q.out : G)⁻¹ m)) htri
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at huε
    change ε.hom (u₀.hom (M.ρ (q.out : G)⁻¹ m)) = M.ρ (q.out : G)⁻¹ m at huε
    rw [huε, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Subgroup.index_eq_card, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← hu, Units.inv_mul, one_smul]

end Rep

/-! ### 3. Villamayor's Coprime-Index Radical Theorem and Projective Cover Restriction -/

namespace MonoidAlgebra

section NormalConjugation

variable {R : Type u} {G : Type v} [CommRing R] [Group G]

private theorem domCongr_conjNormal_mem_jacobson (N : Subgroup G) [N.Normal] (g : G) {x : R[N]}
    (hx : x ∈ Ring.jacobson R[N]) :
    domCongr R R (MulAut.conjNormal g) x ∈ Ring.jacobson R[N] := by
  let e := (domCongr R R (MulAut.conjNormal (H := N) g)).toRingEquiv
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  exact Ring.map_jacobson_le e.toRingHom ⟨x, hx, rfl⟩

private theorem domCongr_conjNormal_mem_jacobson_pow (N : Subgroup G) [N.Normal] (g : G) (m : ℕ)
    {x : R[N]} (hx : x ∈ Ring.jacobson R[N] ^ m) :
    domCongr R R (MulAut.conjNormal g) x ∈ Ring.jacobson R[N] ^ m := by
  let φ : R[N] ≃ₐ[R] R[N] := domCongr R R (MulAut.conjNormal (H := N) g)
  change φ x ∈ Ring.jacobson R[N] ^ m
  induction m generalizing x with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ m ih =>
    rw [Submodule.pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx
      (fun u hu v hv ↦ by
        rw [map_mul φ]; exact Ideal.mul_mem_mul (ih hu) (domCongr_conjNormal_mem_jacobson N g hv))
      (fun u v hu hv ↦ by rw [map_add φ]; exact add_mem hu hv)

private theorem mapDomain_subtype_mul_single (N : Subgroup G) [N.Normal] (g : G) (c : R)
    (x : R[N]) :
    mapDomain N.subtype x * single g c =
      single g c * mapDomain N.subtype (domCongr R R (MulAut.conjNormal g⁻¹) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, mapDomain_add, add_mul, mul_add, ha, hb]
  | single n d =>
    simp only [mapDomain_single, domCongr_single, single_mul_single]
    exact congrArg₂ single
      (by change (n : G) * g = g * ↑(MulAut.conjNormal g⁻¹ n); simp [mul_assoc]) (mul_comm d c)

private theorem single_mul_mapDomain_subtype (N : Subgroup G) [N.Normal] (g : G) (c : R)
    (x : R[N]) :
    single g c * mapDomain N.subtype x =
      mapDomain N.subtype (domCongr R R (MulAut.conjNormal g) x) * single g c := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, mapDomain_add, mul_add, add_mul, ha, hb]
  | single n d =>
    simp only [mapDomain_single, domCongr_single, single_mul_single]
    exact congrArg₂ single
      (by change g * (n : G) = ↑(MulAut.conjNormal g n) * g; simp [mul_assoc]) (mul_comm c d)

/-- For `N ⊲ G`, the left ideal of `R[G]` generated by the image of `rad(R[N])` is two-sided. -/
instance isTwoSided_span_mapDomain_jacobson (N : Subgroup G) [N.Normal] :
    (Ideal.span (mapDomain N.subtype '' (Ring.jacobson R[N] : Set R[N])) :
      Ideal R[G]).IsTwoSided := by
  let I : Ideal R[G] := Ideal.span (mapDomain N.subtype '' (Ring.jacobson R[N] : Set R[N]))
  refine ⟨fun {a b} ha ↦ ?_⟩
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [add_mul]; exact I.add_mem hx hy)
    (fun r x _ hx ↦ by rw [smul_eq_mul, mul_assoc]; exact I.mul_mem_left r hx) ha
  obtain ⟨x, hx, rfl⟩ := hz
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [mul_add]; exact I.add_mem hu hv
  | single g c =>
    rw [mapDomain_subtype_mul_single N g c x]
    exact I.mul_mem_left (single g c)
      (Ideal.subset_span ⟨_, domCongr_conjNormal_mem_jacobson N g⁻¹ hx, rfl⟩)

/-- **Left-right symmetry of the normal-subgroup radical span**: for `N ⊲ G`, the left ideal
`R[G] · rad(R[N])` and right ideal `rad(R[N]) · R[G]` have the same underlying set. -/
theorem span_mapDomain_jacobson_eq_span_mulOpposite (N : Subgroup G) [N.Normal] :
    (Ideal.span (mapDomain N.subtype '' (Ring.jacobson R[N] : Set R[N])) : Set R[G]) =
      (Submodule.span R[G]ᵐᵒᵖ (mapDomain N.subtype '' (Ring.jacobson R[N] : Set R[N])) :
        Set R[G]) := by
  let S : Set R[G] := mapDomain N.subtype '' (Ring.jacobson R[N] : Set R[N])
  have hR : ∀ s ∈ S, ∀ r : R[G], r * s ∈ Submodule.span R[G]ᵐᵒᵖ S := by
    rintro _ ⟨u, hu, rfl⟩ r
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ hr₁ hr₂ => rw [add_mul]; exact Submodule.add_mem _ hr₁ hr₂
    | single g c =>
      rw [single_mul_mapDomain_subtype N g c u]
      change MulOpposite.op (single g c) •
        mapDomain N.subtype (domCongr R R (MulAut.conjNormal g) u) ∈ Submodule.span R[G]ᵐᵒᵖ S
      exact (Submodule.span R[G]ᵐᵒᵖ S).smul_mem (MulOpposite.op (single g c))
        (Submodule.subset_span ⟨_, domCongr_conjNormal_mem_jacobson N g hu, rfl⟩)
  ext x; simp only [SetLike.mem_coe]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · refine Submodule.span_induction (fun s hs ↦ Submodule.subset_span hs) (by simp)
      (fun a b _ _ ha hb ↦ Submodule.add_mem _ ha hb) (fun r a _ ha ↦ ?_) hx
    rw [smul_eq_mul]
    refine Submodule.span_induction (p := fun a _ ↦ r * a ∈ Submodule.span R[G]ᵐᵒᵖ S)
      (fun s hs ↦ hR s hs r) (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ ?_) ha
    change r * (a * c.unop) ∈ Submodule.span R[G]ᵐᵒᵖ S
    rw [← mul_assoc]; exact (Submodule.span R[G]ᵐᵒᵖ S).smul_mem c ha
  · exact Submodule.span_induction (fun s hs ↦ Ideal.subset_span hs) (by simp)
      (fun a b _ _ ha hb ↦ Ideal.add_mem _ ha hb)
      (fun c a _ ha ↦ Ideal.mul_mem_right c.unop (Ideal.span S) ha) hx

private theorem span_mapDomain_jacobson_pow_le (N : Subgroup G) [N.Normal] (m : ℕ) :
    (Ideal.span (mapDomain N.subtype '' (Ring.jacobson R[N] : Set R[N])) : Ideal R[G]) ^ m ≤
      Ideal.span (mapDomain N.subtype '' ((Ring.jacobson R[N] ^ m : Ideal R[N]) : Set R[N])) := by
  induction m with
  | zero =>
    rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, top_le_iff,
      Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨1, Submodule.mem_top, mapDomain_one N.subtype⟩
  | succ m ih =>
    rw [Submodule.pow_succ, Submodule.pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    let T : Ideal R[G] := Ideal.span (mapDomain N.subtype ''
      ((Ring.jacobson R[N] ^ m * Ring.jacobson R[N] : Ideal R[N]) : Set R[N]))
    have hmul_mem : ∀ b ∈ Ideal.span (mapDomain N.subtype '' (Ring.jacobson R[N] : Set R[N])),
        ∀ x ∈ Ring.jacobson R[N] ^ m, mapDomain N.subtype x * b ∈ T := fun b hb ↦ by
      refine Submodule.span_induction (fun v hv x hx ↦ ?_) (fun _ _ ↦ by simp)
        (fun p q _ _ hp hq x hx ↦ by rw [mul_add]; exact T.add_mem (hp x hx) (hq x hx))
        (fun r q _ hq ↦ ?_) hb
      · obtain ⟨y, hy, rfl⟩ := hv
        rw [← mapDomain_mul N.subtype x y]
        exact Ideal.subset_span ⟨x * y, Ideal.mul_mem_mul hx hy, rfl⟩
      · rw [smul_eq_mul]
        induction r using MonoidAlgebra.induction_linear with
        | zero => intro _ _; simp
        | add r₁ r₂ hr₁ hr₂ =>
          intro x hx; rw [add_mul, mul_add]; exact T.add_mem (hr₁ x hx) (hr₂ x hx)
        | single g c =>
          intro x hx; rw [← mul_assoc, mapDomain_subtype_mul_single N g c x, mul_assoc]
          exact T.mul_mem_left (single g c)
            (hq _ (domCongr_conjNormal_mem_jacobson_pow N g⁻¹ m hx))
    refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_mul]; exact T.add_mem hx hy)
      (fun r x _ hx ↦ by rw [smul_eq_mul, mul_assoc]; exact T.mul_mem_left r hx) ha
    obtain ⟨x, hx, rfl⟩ := hu; exact hmul_mem b hb x hx

end NormalConjugation

section VillamayorField

variable {F : Type u} {G : Type v} [Field F] [Group G] [Finite G] (N : Subgroup G) [N.Normal]

/-- **Villamayor's coprime-index radical theorem** (left-ideal form): for `N ⊲ G` finite with
`IsUnit (N.index : F)`, `Ring.jacobson F[G]` is generated by the image of `Ring.jacobson F[N]`. -/
theorem jacobson_eq_span_map_jacobson_of_normal (hcop : IsUnit (N.index : F)) :
    Ring.jacobson F[G] =
      Ideal.span (mapDomain N.subtype '' (Ring.jacobson F[N] : Set F[N])) := by
  let I : Ideal F[G] := Ideal.span (mapDomain N.subtype '' (Ring.jacobson F[N] : Set F[N]))
  have : IsArtinianRing F[N] := isArtinian_of_tower F inferInstance
  obtain ⟨m, hm⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson F[N]))
  have hmI : I ^ m = ⊥ := by
    refine eq_bot_iff.mpr ((span_mapDomain_jacobson_pow_le N m).trans ?_)
    rw [hm, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩; rw [Ideal.mem_bot.mp hx, mapDomain_zero]; exact Submodule.zero_mem _
  refine le_antisymm ?_ fun x hx ↦
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
      ⟨m, Ideal.mem_bot.mp (hmI ▸ Ideal.pow_mem_pow (I.mul_mem_left y hx) m)⟩
  let Q := F[G] ⧸ I
  let : Module F[N] Q := Module.compHom Q (mapDomainRingHom F N.subtype)
  have hJN_zero : Ring.jacobson F[N] • (⊤ : Submodule F[N] Q) = ⊥ := by
    rw [eq_bot_iff]; refine Submodule.smul_le.mpr fun r hr q _ ↦ ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk I (mapDomain N.subtype r * y) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right y I (Ideal.subset_span ⟨r, hr, rfl⟩))
  have : IsSemisimpleModule F[N] (Q ⧸ Ring.jacobson F[N] • (⊤ : Submodule F[N] Q)) :=
    TauCeti.isSemisimpleModule_quotient_jacobson_smul_top F[N] Q
  let eBot : Q ≃ₗ[F[N]] Q ⧸ Ring.jacobson F[N] • (⊤ : Submodule F[N] Q) :=
    LinearEquiv.ofBijective (Submodule.mkQ _)
      ⟨LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_mkQ, hJN_zero]), Submodule.mkQ_surjective _⟩
  have hQ_semiG : IsSemisimpleModule F[G] Q :=
    isSemisimpleModule_of_restrictScalars N hcop (IsSemisimpleModule.congr eBot)
  let subIsoQ : Submodule Q Q ≃o Submodule F[G] Q :=
    { toFun := fun U ↦
        { U.toAddSubgroup with smul_mem' := fun r _ hx ↦ U.smul_mem (Ideal.Quotient.mk I r) hx }
      invFun := fun W ↦
        { W.toAddSubgroup with
          smul_mem' := fun q _ hx ↦ by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q; exact W.smul_mem r hx }
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have : IsSemisimpleRing Q :=
    (isSemisimpleModule_iff Q Q).mpr
      (subIsoQ.symm.complementedLattice_iff.mp hQ_semiG.toComplementedLattice)
  have hjacQ : Ring.jacobson Q = ⊥ := IsSemisimpleRing.jacobson_eq_bot Q
  have : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  intro z hz
  have hmk : Ideal.Quotient.mk I z ∈ Ring.jacobson Q :=
    Ring.map_jacobson_le (Ideal.Quotient.mk I) ⟨z, hz, rfl⟩
  rwa [hjacQ, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmk

/-- **Villamayor's coprime-index radical theorem** (right-ideal form): under `IsUnit (N.index : F)`,
`Ring.jacobson F[G]` coincides as a set with the right ideal `rad(F[N]) · F[G]`. -/
theorem coe_jacobson_eq_span_mulOpposite_of_normal (hcop : IsUnit (N.index : F)) :
    (Ring.jacobson F[G] : Set F[G]) =
      (Submodule.span F[G]ᵐᵒᵖ (mapDomain N.subtype '' (Ring.jacobson F[N] : Set F[N])) :
        Set F[G]) := by
  rw [jacobson_eq_span_map_jacobson_of_normal N hcop,
    span_mapDomain_jacobson_eq_span_mulOpposite N]

/-- Under `IsUnit (N.index : F)`, `rad(F[G]) • ⊤` restricts to `rad(F[N]) • ⊤` on any `F[G]`-module
`P`. -/
theorem jacobson_smul_top_restrictScalars_of_normal (hcop : IsUnit (N.index : F)) {P : Type w}
    [AddCommGroup P] [Module F[G] P] :
    let : Module F[N] F[G] := (mapDomainRingHom F N.subtype).toModule
    let : Module F[N] P := Module.compHom P (mapDomainRingHom F N.subtype)
    have : IsScalarTower F[N] F[G] P := ⟨fun r y p ↦ mul_smul (mapDomain N.subtype r) y p⟩
    (Ring.jacobson F[G] • (⊤ : Submodule F[G] P)).restrictScalars F[N] =
      Ring.jacobson F[N] • (⊤ : Submodule F[N] P) := by
  intro instFG instP instTower
  have hsmulN : ∀ (u : F[N]) (w : P), u • w = (mapDomain N.subtype u : F[G]) • w := fun _ _ ↦ rfl
  ext p; simp only [Submodule.restrictScalars_mem]
  rw [jacobson_eq_span_map_jacobson_of_normal N hcop]
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · refine Submodule.smul_induction_on hp (fun a ha q _ ↦ ?_) (fun _ _ ↦ Submodule.add_mem _)
    refine Submodule.span_induction
      (p := fun a _ ↦ a • q ∈ Ring.jacobson F[N] • (⊤ : Submodule F[N] P))
      (fun z hz ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_smul]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ ?_) ha
    · obtain ⟨u, hu, rfl⟩ := hz; rw [← hsmulN]; exact Submodule.smul_mem_smul hu Submodule.mem_top
    · rw [smul_eq_mul]
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ hr₁ hr₂ => rw [add_mul, add_smul]; exact Submodule.add_mem _ hr₁ hr₂
      | single g c =>
        rw [mul_smul]
        refine Submodule.smul_induction_on hx (fun u hu w _ ↦ ?_)
          (fun u v hu hv ↦ by rw [smul_add]; exact Submodule.add_mem _ hu hv)
        rw [hsmulN, ← mul_smul, single_mul_mapDomain_subtype N g c u, mul_smul, ← hsmulN]
        exact Submodule.smul_mem_smul (domCongr_conjNormal_mem_jacobson N g hu) Submodule.mem_top
  · refine Submodule.smul_induction_on hp (fun u hu w _ ↦ ?_) (fun _ _ ↦ Submodule.add_mem _)
    rw [hsmulN]; exact Submodule.smul_mem_smul (Ideal.subset_span ⟨u, hu, rfl⟩) Submodule.mem_top

end VillamayorField

end MonoidAlgebra

/-- **Projective cover restriction along a coprime-index normal subgroup**: under
`IsUnit (N.index : F)`, restricting an `F[G]`-projective cover along `F[N] → F[G]` yields an
`F[N]`-projective cover. -/
theorem TauCeti.IsProjectiveCover.restrictScalars_monoidAlgebra_of_normal {F : Type u}
    {G : Type v} [Field F] [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hcop : IsUnit (N.index : F)) {P S : Type*} [AddCommGroup P] [Module F[G] P]
    [AddCommGroup S] [Module F[G] S] {f : P →ₗ[F[G]] S} (hf : TauCeti.IsProjectiveCover f) :
    let : Module F[N] F[G] := (MonoidAlgebra.mapDomainRingHom F N.subtype).toModule
    let : Module F[N] P := Module.compHom P (MonoidAlgebra.mapDomainRingHom F N.subtype)
    let : Module F[N] S := Module.compHom S (MonoidAlgebra.mapDomainRingHom F N.subtype)
    have : IsScalarTower F[N] F[G] P :=
      ⟨fun r y p ↦ mul_smul (MonoidAlgebra.mapDomain N.subtype r) y p⟩
    have : IsScalarTower F[N] F[G] S :=
      ⟨fun r y s ↦ mul_smul (MonoidAlgebra.mapDomain N.subtype r) y s⟩
    TauCeti.IsProjectiveCover (f.restrictScalars F[N]) := by
  intro instFG instP instS instTP instTS
  have : Module.Projective F[G] P := hf.projective
  have hprojN : Module.Projective F[N] P := MonoidAlgebra.projective_restrictScalars_of_subgroup N
  have : IsArtinianRing F[N] := isArtinian_of_tower F inferInstance
  have hnilN : IsNilpotent (Ring.jacobson F[N]) := IsSemiprimaryRing.isNilpotent
  refine ⟨hprojN, hf.surjective, (TauCeti.isSuperfluous_smul_top_of_isNilpotent hnilN).mono ?_⟩
  rw [← MonoidAlgebra.jacobson_smul_top_restrictScalars_of_normal N hcop]
  have : IsArtinianRing F[G] := isArtinian_of_tower F inferInstance
  have : IsSemisimpleModule F[G] (P ⧸ Ring.jacobson F[G] • (⊤ : Submodule F[G] P)) :=
    TauCeti.isSemisimpleModule_quotient_jacobson_smul_top F[G] P
  have hkerG : LinearMap.ker f ≤ Ring.jacobson F[G] • (⊤ : Submodule F[G] P) := by
    have h2 := IsSemisimpleModule.jacobson_le_ker F[G] F[G] P
      (P ⧸ Ring.jacobson F[G] • (⊤ : Submodule F[G] P)) (Submodule.mkQ _)
    rw [Submodule.ker_mkQ] at h2; exact hf.ker_le_jacobson.trans h2
  exact fun _ hp ↦ hkerG hp

/-! ### 4. Domain-Authentic Nontrivial Witnesses -/

namespace Representation

/-- **Nontrivial characteristic-zero kernel witness**: on `Multiplicative (ZMod 2)` over `ℚ`, the
sign representation has `χ(1) = 1` and `χ(ofAdd 1) = -1 ≠ 1`, and `mem_ker_iff_char_eq_of_charZero`
detects `ker ρ = ⊥`. -/
theorem ratCyclicTwoSign_ker_and_char :
    let ρ := Representation.ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)
    Nontrivial (Multiplicative (ZMod 2)) ∧ ρ.character 1 = 1 ∧
      ρ.character (Multiplicative.ofAdd 1) = -1 ∧ (1 : Multiplicative (ZMod 2)) ∈ ρ.ker ∧
      Multiplicative.ofAdd (1 : ZMod 2) ∉ ρ.ker ∧ ρ.ker = ⊥ := by
  intro ρ
  have h1 : ρ.character 1 = 1 := by rw [ρ.char_one, Module.finrank_self, Nat.cast_one]
  have hgen : ρ.character (Multiplicative.ofAdd 1) = -1 := by
    rw [Representation.char_ofLinearCharacter]
    change (((TauCeti.cyclicTwoSign ℚˣ) (Multiplicative.ofAdd 1) : ℚˣ) : ℚ) = -1
    have hu : (TauCeti.cyclicTwoSign ℚˣ) (Multiplicative.ofAdd 1) = -1 := by
      ext; simp [TauCeti.cyclicTwoSign_apply, ZMod.val_one]
    rw [hu, Units.val_neg, Units.val_one]
  have hnot_ker : Multiplicative.ofAdd (1 : ZMod 2) ∉ ρ.ker := by
    rw [mem_ker_iff_char_eq_of_charZero ρ (isOfFinOrder_of_finite _), hgen, h1]; norm_num
  have hker_bot : ρ.ker = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    have hall : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
    intro g hg; rcases hall g with rfl | rfl; · rfl
    · exact False.elim (hnot_ker hg)
  exact ⟨inferInstance, h1, hgen, ρ.ker.one_mem, hnot_ker, hker_bot⟩

end Representation

namespace MonoidAlgebra

private theorem zmod_natCast_eq_zero {n : ℕ} {M : Type*} [Monoid M] :
    ((n : ℕ) : (ZMod n)[M]) = 0 := by
  have h0 : (algebraMap (ZMod n) (ZMod n)[M]) n = 0 := by rw [ZMod.natCast_self, map_zero]
  rwa [map_natCast] at h0

/-- **Nontrivial modular witness for Villamayor's radical theorem and projective cover
restriction**: for `A₃ ⊲ S₃` over `𝔽₃ = ZMod 3`, `[S₃ : A₃] = 2` is a unit in `𝔽₃`,
`rad(𝔽₃[S₃]) = 𝔽₃[S₃] · rad(𝔽₃[A₃])` contains `finRotate 3 - 1` while excluding `swap 0 1 - 1`
(`⊥ < rad(𝔽₃[S₃]) < ⊤`), and `(rad 𝔽₃[S₃]).mkQ` restricts to an `𝔽₃[A₃]`-projective cover. -/
theorem villamayor_perm_fin_three_zmod_three :
    let N : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
    let : Module (ZMod 3)[N] (ZMod 3)[Equiv.Perm (Fin 3)] :=
      (mapDomainRingHom (ZMod 3) N.subtype).toModule
    let : Module (ZMod 3)[N]
        ((ZMod 3)[Equiv.Perm (Fin 3)] ⧸ Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)]) :=
      Module.compHom _ (mapDomainRingHom (ZMod 3) N.subtype)
    have : IsScalarTower (ZMod 3)[N] (ZMod 3)[Equiv.Perm (Fin 3)]
        (ZMod 3)[Equiv.Perm (Fin 3)] := ⟨fun r y p ↦ mul_assoc (mapDomain N.subtype r) y p⟩
    have : IsScalarTower (ZMod 3)[N] (ZMod 3)[Equiv.Perm (Fin 3)]
        ((ZMod 3)[Equiv.Perm (Fin 3)] ⧸ Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)]) :=
      ⟨fun r y s ↦ mul_smul (mapDomain N.subtype r) y s⟩
    Nontrivial (Equiv.Perm (Fin 3)) ∧ Nontrivial N ∧ IsUnit (N.index : ZMod 3) ∧
      Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)] =
        Ideal.span (mapDomain N.subtype '' (Ring.jacobson (ZMod 3)[N] : Set (ZMod 3)[N])) ∧
      single (finRotate 3) (1 : ZMod 3) - 1 ∈ Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)] ∧
      single (Equiv.swap (0 : Fin 3) 1) (1 : ZMod 3) - 1 ∉
        Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)] ∧
      Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)] ≠ ⊥ ∧
      Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)] ≠ ⊤ ∧
      TauCeti.IsProjectiveCover
        ((Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)]).mkQ.restrictScalars (ZMod 3)[N]) := by
  intro N instFG instQ instTG instTQ
  have hcop : IsUnit (N.index : ZMod 3) := by rw [alternatingGroup.index_eq_two]; decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hntN : Nontrivial N :=
    ⟨⟨1, ⟨finRotate 3, Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 1)⟩, by decide⟩⟩
  have hjac := jacobson_eq_span_map_jacobson_of_normal (F := ZMod 3) N hcop
  have h3N : (3 : (ZMod 3)[N]) = 0 := zmod_natCast_eq_zero (n := 3)
  have h3G : (3 : (ZMod 3)[Equiv.Perm (Fin 3)]) = 0 := zmod_natCast_eq_zero (n := 3)
  have hmem_rot :
      single (finRotate 3) (1 : ZMod 3) - 1 ∈ Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)] := by
    rw [hjac]
    let σN : N := ⟨finRotate 3, Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 1)⟩
    let zN : (ZMod 3)[N] := single σN 1 - 1
    have hσ3 : σN ^ 3 = 1 := by decide
    have hz3 : zN ^ 3 = 0 := by
      have hs3 : (single σN (1 : ZMod 3)) ^ 3 = 1 := by rw [single_pow, one_pow, hσ3, one_def]
      have hexp : zN ^ 3 = (single σN (1 : ZMod 3)) ^ 3 -
          3 * (single σN (1 : ZMod 3)) ^ 2 + 3 * single σN (1 : ZMod 3) - 1 := by
        dsimp only [zN]; noncomm_ring
      rw [hexp, hs3, h3N]; simp
    have hcommN : ∀ a : N, a * σN = σN * a := by decide
    have hcommZ : ∀ y : (ZMod 3)[N], Commute y zN := fun y ↦ by
      induction y using MonoidAlgebra.induction_linear with
      | zero => exact Commute.zero_left zN
      | add a b ha hb => exact ha.add_left hb
      | single a c =>
        refine Commute.sub_right ?_ (Commute.one_right _)
        rw [Commute, SemiconjBy, single_mul_single, single_mul_single, hcommN a, mul_one, one_mul]
    have hz_jac : zN ∈ Ring.jacobson (ZMod 3)[N] :=
      TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
        ⟨3, by rw [(hcommZ y).mul_pow, hz3, mul_zero]⟩
    have hmap : mapDomain N.subtype zN = single (finRotate 3) (1 : ZMod 3) - 1 := by
      change mapDomainRingHom (ZMod 3) N.subtype zN = _; dsimp only [zN, σN]
      rw [map_sub, mapDomainRingHom_apply, mapDomain_single, map_one]; rfl
    rw [← hmap]; exact Ideal.subset_span ⟨zN, hz_jac, rfl⟩
  have hnot_swap :
      single (Equiv.swap (0 : Fin 3) 1) (1 : ZMod 3) - 1 ∉
        Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)] := fun hmem ↦ by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hmem
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let x : (ZMod 3)[Equiv.Perm (Fin 3)] := single τ 1 - 1
    obtain ⟨u, hu⟩ := hmem (-1)
    have htau2 : τ * τ = 1 := by decide
    have hprod : (1 + (-1) * x) * x = 0 := by
      have h1 : 1 + (-1) * x = -(single τ (1 : ZMod 3) + 1) :=
        eq_neg_of_add_eq_zero_left <| by
          have hsum : (1 + (-1) * x) + (single τ (1 : ZMod 3) + 1) = 3 := by
            dsimp only [x]; noncomm_ring; exact (nsmul_one 3).trans Nat.cast_ofNat
          rw [hsum, h3G]
      have hsq : (single τ (1 : ZMod 3) + 1) * (single τ (1 : ZMod 3) - 1) =
          single τ (1 : ZMod 3) * single τ (1 : ZMod 3) - 1 := by noncomm_ring
      rw [h1]; dsimp only [x]
      rw [neg_mul, hsq, single_mul_single, htau2, one_mul, ← one_def, sub_self, neg_zero]
    have hu' : (u : (ZMod 3)[Equiv.Perm (Fin 3)]) = 1 + (-1) * x := hu
    have hx0 : x = 0 := by rw [← Units.inv_mul_cancel_left u x, hu', hprod, mul_zero]
    have hcoeff := congrArg (fun f : (ZMod 3)[Equiv.Perm (Fin 3)] ↦ coeff f 1) hx0
    have hne : τ ≠ 1 := by decide
    simp [x, coeff_single, hne.symm] at hcoeff
  have hne_bot : Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)] ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hmem_rot
    have hcoeff := congrArg (fun f : (ZMod 3)[Equiv.Perm (Fin 3)] ↦ coeff f 1) hmem_rot
    have hne : finRotate 3 ≠ 1 := by decide
    simp [coeff_single, hne.symm] at hcoeff
  have hne_top : Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)] ≠ ⊤ :=
    fun htop ↦ hnot_swap (htop ▸ Submodule.mem_top)
  have : IsArtinianRing (ZMod 3)[Equiv.Perm (Fin 3)] := isArtinian_of_tower (ZMod 3) inferInstance
  have hnilG : IsNilpotent (Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)]) :=
    IsSemiprimaryRing.isNilpotent
  have hsupG :=
    TauCeti.isSuperfluous_smul_top_of_isNilpotent (M := (ZMod 3)[Equiv.Perm (Fin 3)]) hnilG
  rw [smul_eq_mul, Ideal.mul_top] at hsupG
  have hcovG : TauCeti.IsProjectiveCover (Ring.jacobson (ZMod 3)[Equiv.Perm (Fin 3)]).mkQ :=
    TauCeti.isProjectiveCover_mkQ_iff.mpr hsupG
  exact ⟨inferInstance, hntN, hcop, hjac, hmem_rot, hnot_swap, hne_bot, hne_top,
    hcovG.restrictScalars_monoidAlgebra_of_normal N hcop⟩

/-- **Sharpness of the coprime-index hypothesis in Villamayor's theorem**: for `⊥ ⊲ C₂` over
`𝔽₂ = ZMod 2`, `[C₂ : ⊥] = 2` is not a unit in `𝔽₂` and `rad(𝔽₂[C₂]) ≠ 𝔽₂[C₂] · rad(𝔽₂[⊥]) = ⊥`. -/
theorem jacobson_ne_span_map_jacobson_bot_zmod_two :
    let B : Subgroup (Multiplicative (ZMod 2)) := ⊥
    ¬ IsUnit (B.index : ZMod 2) ∧
      Ring.jacobson (ZMod 2)[Multiplicative (ZMod 2)] ≠
        Ideal.span (mapDomain B.subtype '' (Ring.jacobson (ZMod 2)[B] : Set (ZMod 2)[B])) := by
  intro B
  have hnot_unit : ¬ IsUnit (B.index : ZMod 2) := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    decide
  refine ⟨hnot_unit, fun heq ↦ ?_⟩
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let z : (ZMod 2)[Multiplicative (ZMod 2)] := single g 1 - 1
  have hz_sq : z ^ 2 = 0 := by
    have hg2 : g * g = 1 := by decide
    have h2 : (2 : (ZMod 2)[Multiplicative (ZMod 2)]) = 0 := zmod_natCast_eq_zero (n := 2)
    have hexp : z ^ 2 = single g (1 : ZMod 2) * single g 1 - 2 * single g 1 + 1 := by
      dsimp only [z]; noncomm_ring
    rw [hexp, single_mul_single, hg2, one_mul, ← one_def, h2, zero_mul, sub_zero,
      one_add_one_eq_two, h2]
  have hz_jac : z ∈ Ring.jacobson (ZMod 2)[Multiplicative (ZMod 2)] :=
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
      ⟨2, by rw [mul_pow, hz_sq, mul_zero]⟩
  have hjacB : Ring.jacobson (ZMod 2)[B] = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; by_contra hx0
    have hc0 : coeff x (1 : B) ≠ 0 := fun h0 ↦
      hx0 (by ext; rw [Subsingleton.elim default (1 : B)]; simpa using h0)
    have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have hc1 : coeff x (1 : B) = 1 := (hcases (coeff x (1 : B))).resolve_left hc0
    have hx1 : x = 1 := by ext; rw [Subsingleton.elim default (1 : B)]; simpa [one_def] using hc1
    exact (Ring.jacobson_lt_top (ZMod 2)[B]).ne ((Ideal.eq_top_iff_one _).mpr (hx1 ▸ hx))
  have hbot : Ideal.span (mapDomain B.subtype '' (Ring.jacobson (ZMod 2)[B] : Set (ZMod 2)[B])) =
      (⊥ : Ideal (ZMod 2)[Multiplicative (ZMod 2)]) := by
    rw [hjacB, eq_bot_iff, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩; rw [Ideal.mem_bot.mp hx, mapDomain_zero]; exact Submodule.zero_mem _
  rw [hbot] at heq; rw [heq, Submodule.mem_bot] at hz_jac
  have hcoeff := congrArg (fun f : (ZMod 2)[Multiplicative (ZMod 2)] ↦ coeff f 1) hz_jac
  have hne : g ≠ 1 := by decide
  simp [z, coeff_single, hne.symm] at hcoeff

end MonoidAlgebra

end

