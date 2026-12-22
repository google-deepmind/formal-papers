module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.PontryaginDual

import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Divisible
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.UrysohnsLemma

/-!
# Harmonic Analysis, Character Extension, and Pontryagin Biduality for Compact Abelian Groups

For a compact commutative topological group $G$, continuous circle-valued characters
$\chi \in \widehat{G}$ (`PontryaginDual G`) form the complete system of one-dimensional unitary
characters. Building on the unitary skeleton `TauCeti.isIrrepSkeleton_irrepModelOfPontryaginDual`
and the normalized Haar probability measure `TauCeti.haarProb G`, this module develops the
self-contained Fourier-analytic and duality toolkit for compact and discrete abelian groups and
arbitrary product tori $\mathbb{T}^\iota = (\iota \to \mathrm{Circle})$:

1. **Character embeddings, orthogonality, Hilbert basis, and Parseval's identity**:
   continuous-map embedding `PontryaginDual.toContinuousMap`, Haar orthogonality
   (`PontryaginDual.integral_eq_ite`, `PontryaginDual.integral_conj_mul_eq_ite`), $L^2$ embedding
   `PontryaginDual.toLp`, the canonical `HilbertBasis` `PontryaginDual.hilbertBasis` of
   $L^2(G, \mu_G)$, scalar Fourier coefficients `PontryaginDual.fourierCoeff`, Parseval's identity
   (`PontryaginDual.hasSum_norm_sq_fourierCoeff`, `PontryaginDual.tsum_norm_sq_fourierCoeff`), and
   Fourier uniqueness for continuous functions (`PontryaginDual.eq_of_forall_fourierCoeff_eq`).
2. **Point separation, trigonometric density, and closed-subgroup character extension**:
   point separation by continuous characters on compact Hausdorff abelian groups
   (`PontryaginDual.exists_apply_ne_one`, `PontryaginDual.exists_apply_ne`), Stone–Weierstrass
   uniform density of `PontryaginDual.trigPolySubalgebra` and character spans in $C(G, \mathbb{C})$,
   and extension of every continuous character of a closed subgroup $H \le G$ to $G$
   (`PontryaginDual.exists_restrict_eq_of_isClosed`, `PontryaginDual.surjective_map_subtype`).
3. **Pontryagin biduality for compact and discrete abelian groups**:
   the evaluation homomorphism `PontryaginDual.evalHom : G →ₜ* PontryaginDual (PontryaginDual G)`
   and topological group isomorphisms `PontryaginDual.evalContinuousMulEquiv` for compact Hausdorff
   abelian groups and `PontryaginDual.evalContinuousMulEquivOfDiscrete` for discrete abelian
   groups.
4. **Classification of Pontryagin duals of circle and arbitrary product tori**:
   `PontryaginDual.zpowHom` and `PontryaginDual.zpowEquiv` for `Circle`, together with finitely
   supported monomial characters `PontryaginDual.piCircleMonomial` and the isomorphism
   `PontryaginDual.finsuppIntEquivPiCircle` between `Multiplicative (ι →₀ ℤ)` and
   `PontryaginDual (ι → Circle)` for arbitrary index types $\iota$, accompanied by `[Nontrivial]`
   positive and negative witnesses.

## Main declarations

- `PontryaginDual.toContinuousMap`, `PontryaginDual.trigPolySubalgebra`, `PontryaginDual.toLp`,
  `PontryaginDual.hilbertBasis`, `PontryaginDual.fourierCoeff`
- `PontryaginDual.integral_eq_ite`, `PontryaginDual.integral_conj_mul_eq_ite`,
  `PontryaginDual.hasSum_norm_sq_fourierCoeff`, `PontryaginDual.tsum_norm_sq_fourierCoeff`,
  `PontryaginDual.eq_of_forall_fourierCoeff_eq`
- `PontryaginDual.exists_apply_ne_one`, `PontryaginDual.exists_apply_ne`,
  `PontryaginDual.trigPolySubalgebra_topologicalClosure_eq_top`,
  `PontryaginDual.dense_span_toContinuousMap`,
  `PontryaginDual.exists_restrict_eq_of_isClosed`, `PontryaginDual.surjective_map_subtype`
- `PontryaginDual.evalHom`, `PontryaginDual.evalContinuousMulEquiv`,
  `PontryaginDual.evalContinuousMulEquivOfDiscrete`
- `PontryaginDual.zpowHom`, `PontryaginDual.zpowEquiv`, `PontryaginDual.piCircleMonomial`,
  `PontryaginDual.finsuppIntEquivPiCircle`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace PontryaginDual

/-! ### 1. Continuous-Map Embedding, Haar Orthogonality, Hilbert Basis, and Parseval -/

section ContinuousMapAndFourier

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Pointwise division of continuous characters in `PontryaginDual G`. -/
@[simp, grind =]
theorem div_apply (χ ψ : PontryaginDual G) (g : G) : (χ / ψ) g = χ g / ψ g := by
  rfl

/-- Pointwise natural power of a continuous character in `PontryaginDual G`. -/
@[simp, grind =]
theorem pow_apply (χ : PontryaginDual G) (n : ℕ) (g : G) : (χ ^ n) g = χ g ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply, ih, pow_succ]

/-- Continuous complex-valued map $g \mapsto (\chi(g) : \mathbb{C})$ attached to
$\chi \in \widehat{G}$. -/
def toContinuousMap (χ : PontryaginDual G) : C(G, ℂ) :=
  ⟨fun g ↦ (χ g : ℂ), continuous_subtypeVal.comp (map_continuous χ)⟩

/-- Definitional unfolding of `PontryaginDual.toContinuousMap`. -/
theorem toContinuousMap_def (χ : PontryaginDual G) :
    toContinuousMap χ = ⟨fun g ↦ (χ g : ℂ), continuous_subtypeVal.comp (map_continuous χ)⟩ := by
  rfl

/-- Evaluation of `PontryaginDual.toContinuousMap` at a group element. -/
@[simp, grind =]
theorem toContinuousMap_apply (χ : PontryaginDual G) (g : G) :
    toContinuousMap χ g = (χ g : ℂ) := by
  rfl

@[simp]
theorem toContinuousMap_one : toContinuousMap (1 : PontryaginDual G) = 1 := by ext g; simp

@[simp]
theorem toContinuousMap_mul (χ ψ : PontryaginDual G) :
    toContinuousMap (χ * ψ) = toContinuousMap χ * toContinuousMap ψ := by ext g; simp

@[simp]
theorem toContinuousMap_inv (χ : PontryaginDual G) :
    toContinuousMap χ⁻¹ = star (toContinuousMap χ) := by
  ext g
  rw [toContinuousMap_apply, inv_apply, Circle.coe_inv_eq_conj]
  rfl

theorem norm_toContinuousMap_apply (χ : PontryaginDual G) (g : G) :
    ‖toContinuousMap χ g‖ = 1 := Circle.norm_coe (χ g)

/-- Embedding continuous characters into `C(G, ℂ)` is injective. -/
theorem toContinuousMap_injective : Function.Injective (toContinuousMap (G := G)) := fun _ _ h ↦
  PontryaginDual.ext fun g ↦ Circle.ext (congrFun (congrArg DFunLike.coe h) g)

/-- Bundled monoid homomorphism $\widehat{G} \to C(G, \mathbb{C})$ sending $\chi$ to
`toContinuousMap χ`. -/
def toContinuousMapMonoidHom : PontryaginDual G →* C(G, ℂ) where
  toFun := toContinuousMap
  map_one' := toContinuousMap_one
  map_mul' := toContinuousMap_mul

@[simp]
theorem toContinuousMapMonoidHom_apply (χ : PontryaginDual G) :
    toContinuousMapMonoidHom χ = toContinuousMap χ := by
  rfl

private lemma starAlgebra_adjoin_toSubmodule_eq_span {X : Type*} [TopologicalSpace X]
    (R : Set C(X, ℂ)) (hone : (1 : C(X, ℂ)) ∈ R)
    (hmul : ∀ ⦃a b : C(X, ℂ)⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hstar : ∀ ⦃a : C(X, ℂ)⦄, a ∈ R → star a ∈ R) :
    (StarAlgebra.adjoin ℂ R).toSubmodule = Submodule.span ℂ R := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hf ↦ StarAlgebra.subset_adjoin ℂ R hf)
  let M : Submodule ℂ C(X, ℂ) := Submodule.span ℂ R
  let S : StarSubalgebra ℂ C(X, ℂ) :=
    { carrier := M
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      mul_mem' := fun {a b} ha hb ↦ by
        change a ∈ M at ha; change b ∈ M at hb
        induction ha using Submodule.span_induction with
        | mem x hx =>
          induction hb using Submodule.span_induction with
          | mem y hy => exact Submodule.subset_span (hmul hx hy)
          | zero => simp
          | add u v _ _ hu hv => rw [mul_add]; exact M.add_mem hu hv
          | smul c u _ hu => rw [mul_smul_comm]; exact M.smul_mem c hu
        | zero => simp
        | add u v _ _ hu hv => rw [add_mul]; exact M.add_mem hu hv
        | smul c u _ hu => rw [smul_mul_assoc]; exact M.smul_mem c hu
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem c (Submodule.subset_span hone)
      star_mem' := fun {a} ha ↦ by
        change a ∈ M at ha
        induction ha using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span (hstar hx)
        | zero => simp
        | add u v _ _ hu hv => rw [star_add]; exact M.add_mem hu hv
        | smul c u _ hu => rw [star_smul]; exact M.smul_mem (star c) hu }
  have hle : StarAlgebra.adjoin ℂ R ≤ S :=
    StarAlgebra.adjoin_le fun _ hf ↦ Submodule.subset_span hf
  exact fun f hf ↦ hle hf

variable (G) in
/-- The unital $*$-subalgebra of trigonometric polynomials on $G$, generated inside
$C(G, \mathbb{C})$ by the range of `PontryaginDual.toContinuousMap`. -/
def trigPolySubalgebra : StarSubalgebra ℂ C(G, ℂ) :=
  StarAlgebra.adjoin ℂ (Set.range (toContinuousMap (G := G)))

theorem trigPolySubalgebra_def :
    trigPolySubalgebra G = StarAlgebra.adjoin ℂ (Set.range (toContinuousMap (G := G))) := by
  rfl

/-- Every continuous character belongs to `trigPolySubalgebra G`. -/
theorem toContinuousMap_mem_trigPolySubalgebra (χ : PontryaginDual G) :
    toContinuousMap χ ∈ trigPolySubalgebra G :=
  StarAlgebra.subset_adjoin ℂ _ ⟨χ, rfl⟩

/-- As a `ℂ`-submodule, `trigPolySubalgebra G` equals the linear span of continuous characters. -/
theorem trigPolySubalgebra_toSubmodule_eq_span :
    (trigPolySubalgebra G).toSubmodule = Submodule.span ℂ (Set.range (toContinuousMap (G := G))) :=
  starAlgebra_adjoin_toSubmodule_eq_span _ ⟨1, toContinuousMap_one⟩
    (fun _ _ ⟨χ, hχ⟩ ⟨ψ, hψ⟩ ↦ ⟨χ * ψ, by rw [toContinuousMap_mul, hχ, hψ]⟩)
    (fun _ ⟨χ, hχ⟩ ↦ ⟨χ⁻¹, by rw [toContinuousMap_inv, hχ]⟩)

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Haar character orthogonality (single character).** With respect to normalized Haar probability
measure `TauCeti.haarProb G`, $\int_G \chi(g)\,d\mu_G(g)$ equals $1$ when $\chi = 1$ and $0$
otherwise. -/
theorem integral_eq_ite (χ : PontryaginDual G) [Decidable (χ = 1)] :
    ∫ g : G, (χ g : ℂ) ∂TauCeti.haarProb G = if χ = 1 then 1 else 0 := by
  split_ifs with hχ
  · subst hχ; simp
  · have hne : ∃ g₀ : G, χ g₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact hχ (PontryaginDual.ext hall)
    obtain ⟨g₀, hg₀⟩ := hne
    have hshift : ∫ g : G, (χ (g₀ * g) : ℂ) ∂TauCeti.haarProb G =
        ∫ g : G, (χ g : ℂ) ∂TauCeti.haarProb G :=
      integral_mul_left_eq_self (fun g : G ↦ (χ g : ℂ)) g₀
    have hmul : ∫ g : G, (χ (g₀ * g) : ℂ) ∂TauCeti.haarProb G =
        (χ g₀ : ℂ) * ∫ g : G, (χ g : ℂ) ∂TauCeti.haarProb G := by
      simp_rw [MulHomClass.map_mul χ g₀, Circle.coe_mul]
      exact integral_const_mul (χ g₀ : ℂ) _
    have hsub : ((χ g₀ : ℂ) - 1) * ∫ g : G, (χ g : ℂ) ∂TauCeti.haarProb G = 0 := by
      linear_combination hmul.symm.trans hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun hc ↦ hg₀ (Circle.ext hc))

/-- **Haar character orthonormality.** For $\chi, \psi \in \widehat{G}$,
$\int_G \overline{\chi(g)}\,\psi(g)\,d\mu_G(g) = \delta_{\chi, \psi}$. -/
theorem integral_conj_mul_eq_ite (χ ψ : PontryaginDual G) [Decidable (χ = ψ)] :
    ∫ g : G, star (χ g : ℂ) * (ψ g : ℂ) ∂TauCeti.haarProb G = if χ = ψ then 1 else 0 := by
  classical
  have heq : (fun g : G ↦ star (χ g : ℂ) * (ψ g : ℂ)) = fun g : G ↦ ((χ⁻¹ * ψ) g : ℂ) := by
    ext g
    rw [mul_apply, Circle.coe_mul, inv_apply, Circle.coe_inv_eq_conj]
    rfl
  rw [heq, integral_eq_ite]
  by_cases h : χ = ψ
  · subst h; simp
  · have h1 : χ⁻¹ * ψ ≠ 1 := fun hc ↦ h (inv_mul_eq_one.mp hc)
    simp [h, h1]

/-- The $L^2(G, \mu_G)$ equivalence class of a continuous character $\chi \in \widehat{G}$. -/
def toLp (χ : PontryaginDual G) : Lp ℂ 2 (TauCeti.haarProb G) :=
  ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (toContinuousMap χ)

theorem toLp_def (χ : PontryaginDual G) :
    toLp χ = ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (toContinuousMap χ) := by
  rfl

/-- `toLp χ` agrees almost everywhere under `haarProb G` with `g ↦ (χ g : ℂ)`. -/
theorem coeFn_toLp (χ : PontryaginDual G) :
    (toLp χ : G → ℂ) =ᵐ[TauCeti.haarProb G] fun g ↦ (χ g : ℂ) :=
  ContinuousMap.coeFn_toAEEqFun (TauCeti.haarProb G) (toContinuousMap χ)

@[simp, grind =]
theorem inner_toLp_eq_ite (χ ψ : PontryaginDual G) [Decidable (χ = ψ)] :
    ⟪toLp χ, toLp ψ⟫_ℂ = if χ = ψ then 1 else 0 := by
  rw [L2.inner_def, ← integral_conj_mul_eq_ite χ ψ]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLp χ, coeFn_toLp ψ] with g hχ hψ
  rw [hχ, hψ, RCLike.inner_apply, mul_comm]; rfl

/-- Continuous characters form an orthonormal family in `Lp ℂ 2 (TauCeti.haarProb G)`. -/
theorem orthonormal_toLp : Orthonormal ℂ (toLp (G := G)) := by
  classical
  exact orthonormal_iff_ite.mpr fun χ ψ ↦ inner_toLp_eq_ite χ ψ

private lemma orthogonal_span_toLp_eq_bot :
    (Submodule.span ℂ (Set.range (toLp (G := G))))ᗮ = ⊥ := by
  have hbot := (TauCeti.isIrrepSkeleton_irrepModelOfPontryaginDual
    (G := G)).orthogonal_span_peterWeylFamily_eq_bot
  suffices hsub :
      Submodule.span ℂ (Set.range (TauCeti.peterWeylFamily
        (TauCeti.irrepModelOfPontryaginDual (G := G)))) ≤
      Submodule.span ℂ (Set.range (toLp (G := G))) by
    exact le_bot_iff.mp ((Submodule.orthogonal_le hsub).trans hbot.le)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨χ, i, j⟩, rfl⟩
  have hd : (TauCeti.irrepModelOfPontryaginDual χ).dim = 1 :=
    TauCeti.irrepModelOfPontryaginDual_dim χ
  have hij : i = j := Fin.ext (by omega)
  subst hij
  have heq : TauCeti.peterWeylFamily (TauCeti.irrepModelOfPontryaginDual (G := G)) ⟨χ, i, i⟩ =
      toLp χ⁻¹ := by
    rw [TauCeti.peterWeylFamily_eq_toLp, toLp_def]
    congr 1; ext g
    simp only [smul_apply, ContRepresentation.matrixCoeff_apply,
      TauCeti.irrepModelOfPontryaginDual_dim, Nat.cast_one, Real.sqrt_one,
      TauCeti.irrepModelOfPontryaginDual_rep_apply, inner_smul_left,
      inner_self_eq_norm_sq_to_K, ((TauCeti.irrepModelOfPontryaginDual χ).basis).norm_eq_one,
      toContinuousMap_apply, inv_apply, Circle.coe_inv_eq_conj]
    norm_num
  rw [heq]
  exact Submodule.subset_span ⟨χ⁻¹, rfl⟩

variable (G) in
/-- **Canonical Pontryagin–Peter–Weyl Hilbert basis** of $L^2(G, \mu_G)$ indexed directly by the
Pontryagin dual $\widehat{G}$. -/
def hilbertBasis : HilbertBasis (PontryaginDual G) ℂ (Lp ℂ 2 (TauCeti.haarProb G)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_toLp orthogonal_span_toLp_eq_bot

@[simp, grind =]
theorem coe_hilbertBasis (χ : PontryaginDual G) :
    hilbertBasis G χ = toLp χ := by
  rw [hilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- `hilbertBasis G χ` agrees almost everywhere under `haarProb G` with `g ↦ (χ g : ℂ)`. -/
theorem coeFn_hilbertBasis (χ : PontryaginDual G) :
    (hilbertBasis G χ : G → ℂ) =ᵐ[TauCeti.haarProb G] fun g ↦ (χ g : ℂ) := by
  rw [coe_hilbertBasis]; exact coeFn_toLp χ

/-- Scalar Fourier coefficient $\widehat{f}(\chi) = \int_G \overline{\chi(g)}\,f(g)\,d\mu_G(g)$. -/
def fourierCoeff (f : G → ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ g : G, star (χ g : ℂ) * f g ∂TauCeti.haarProb G

theorem fourierCoeff_def (f : G → ℂ) (χ : PontryaginDual G) :
    fourierCoeff f χ = ∫ g : G, star (χ g : ℂ) * f g ∂TauCeti.haarProb G := by
  rfl

@[simp, grind =]
theorem fourierCoeff_zero (χ : PontryaginDual G) : fourierCoeff (0 : G → ℂ) χ = 0 := by
  simp [fourierCoeff_def]

@[simp]
theorem fourierCoeff_smul (c : ℂ) (f : G → ℂ) (χ : PontryaginDual G) :
    fourierCoeff (c • f) χ = c * fourierCoeff f χ := by
  simp only [fourierCoeff_def, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Additivity of `fourierCoeff` for Haar-integrable functions on `G`. -/
theorem fourierCoeff_add {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ (TauCeti.haarProb G)) (hf₂ : Integrable f₂ (TauCeti.haarProb G))
    (χ : PontryaginDual G) :
    fourierCoeff (f₁ + f₂) χ = fourierCoeff f₁ χ + fourierCoeff f₂ χ := by
  have hmeas : AEStronglyMeasurable (fun g : G ↦ star (χ g : ℂ)) (TauCeti.haarProb G) :=
    (continuous_star.comp (continuous_subtypeVal.comp (map_continuous χ))).aestronglyMeasurable
  have hi₁ : Integrable (fun g ↦ star (χ g : ℂ) * f₁ g) (TauCeti.haarProb G) :=
    hf₁.norm.mono' (hmeas.mul hf₁.aestronglyMeasurable)
      (Eventually.of_forall fun g ↦ by rw [norm_mul, norm_star, Circle.norm_coe, one_mul])
  have hi₂ : Integrable (fun g ↦ star (χ g : ℂ) * f₂ g) (TauCeti.haarProb G) :=
    hf₂.norm.mono' (hmeas.mul hf₂.aestronglyMeasurable)
      (Eventually.of_forall fun g ↦ by rw [norm_mul, norm_star, Circle.norm_coe, one_mul])
  simp only [fourierCoeff_def, Pi.add_apply, mul_add]
  exact integral_add hi₁ hi₂

/-- Every Fourier coefficient of `f : C(G, ℂ)` has norm bounded by the uniform norm `‖f‖`. -/
theorem norm_fourierCoeff_continuousMap_le (f : C(G, ℂ)) (χ : PontryaginDual G) :
    ‖fourierCoeff f χ‖ ≤ ‖f‖ := by
  rw [fourierCoeff_def]
  calc ‖∫ g : G, star (χ g : ℂ) * f g ∂TauCeti.haarProb G‖
      ≤ ∫ g : G, ‖star (χ g : ℂ) * f g‖ ∂TauCeti.haarProb G := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : G, ‖f‖ ∂TauCeti.haarProb G := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun g ↦ ?_)
        change ‖star (χ g : ℂ) * f g‖ ≤ ‖f‖
        rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
        exact ContinuousMap.norm_coe_le_norm f g
    _ = ‖f‖ := by simp

@[simp, grind =]
theorem fourierCoeff_toContinuousMap (χ ψ : PontryaginDual G) [Decidable (ψ = χ)] :
    fourierCoeff (toContinuousMap χ) ψ = if ψ = χ then 1 else 0 :=
  integral_conj_mul_eq_ite ψ χ

@[simp, grind =]
theorem hilbertBasis_repr_apply (F : Lp ℂ 2 (TauCeti.haarProb G)) (χ : PontryaginDual G) :
    (hilbertBasis G).repr F χ = fourierCoeff F χ := by
  rw [HilbertBasis.repr_apply_apply, coe_hilbertBasis, L2.inner_def, fourierCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLp χ] with g hχ
  rw [hχ, RCLike.inner_apply, mul_comm]; rfl

/-- Unconditional $L^2(G, \mu_G)$ Fourier expansion of any `F : Lp ℂ 2 (TauCeti.haarProb G)`. -/
theorem hasSum_fourierCoeff_toLp (F : Lp ℂ 2 (TauCeti.haarProb G)) :
    HasSum (fun χ : PontryaginDual G ↦ fourierCoeff F χ • toLp χ) F := by
  simpa [hilbertBasis_repr_apply, coe_hilbertBasis] using (hilbertBasis G).hasSum_repr F

/-- **Parseval's identity (`HasSum` form)** for $f \in C(G, \mathbb{C})$ on a compact abelian group:
$\sum_{\chi \in \widehat{G}} \|\widehat{f}(\chi)\|^2 = \int_G \|f(g)\|^2\,d\mu_G(g)$. -/
theorem hasSum_norm_sq_fourierCoeff (f : C(G, ℂ)) :
    HasSum (fun χ : PontryaginDual G ↦ ‖fourierCoeff f χ‖ ^ 2)
      (∫ g : G, ‖f g‖ ^ 2 ∂TauCeti.haarProb G) := by
  let F : Lp ℂ 2 (TauCeti.haarProb G) := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ f
  have hF_ae : (F : G → ℂ) =ᵐ[TauCeti.haarProb G] f :=
    ContinuousMap.coeFn_toAEEqFun (TauCeti.haarProb G) f
  have hcoeff : ∀ χ : PontryaginDual G, fourierCoeff F χ = fourierCoeff f χ := fun χ ↦ by
    rw [fourierCoeff_def, fourierCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [hF_ae] with g hg
    rw [hg]
  have hparseval := (hilbertBasis G).hasSum_inner_mul_inner F F
  have hinner : ⟪F, F⟫_ℂ = ((∫ g : G, ‖f g‖ ^ 2 ∂TauCeti.haarProb G : ℝ) : ℂ) := by
    rw [L2.inner_def]
    calc ∫ g : G, ⟪(F : G → ℂ) g, (F : G → ℂ) g⟫_ℂ ∂TauCeti.haarProb G
        = ∫ g : G, ((‖f g‖ ^ 2 : ℝ) : ℂ) ∂TauCeti.haarProb G := by
          refine integral_congr_ae ?_
          filter_upwards [hF_ae] with g hg
          rw [hg, inner_self_eq_norm_sq_to_K]; norm_cast
      _ = ((∫ g : G, ‖f g‖ ^ 2 ∂TauCeti.haarProb G : ℝ) : ℂ) := integral_ofReal
  rw [hinner] at hparseval
  have hterm : ∀ χ : PontryaginDual G,
      ⟪F, hilbertBasis G χ⟫_ℂ * ⟪hilbertBasis G χ, F⟫_ℂ = ((‖fourierCoeff f χ‖ ^ 2 : ℝ) : ℂ) := by
    intro χ
    have h1 : ⟪hilbertBasis G χ, F⟫_ℂ = fourierCoeff f χ := by
      rw [← HilbertBasis.repr_apply_apply, hilbertBasis_repr_apply, hcoeff]
    have h2 : ⟪F, hilbertBasis G χ⟫_ℂ = star (fourierCoeff f χ) := by
      rw [← inner_conj_symm, h1]; rfl
    rw [h1, h2, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hterm] at hparseval
  exact Complex.hasSum_ofReal.mp hparseval

/-- **Parseval's identity (`tsum` form)** for $f \in C(G, \mathbb{C})$ on a compact abelian group:
$\sum_{\chi \in \widehat{G}} \|\widehat{f}(\chi)\|^2 = \int_G \|f(g)\|^2\,d\mu_G(g)$. -/
theorem tsum_norm_sq_fourierCoeff (f : C(G, ℂ)) :
    ∑' χ : PontryaginDual G, ‖fourierCoeff f χ‖ ^ 2 =
      ∫ g : G, ‖f g‖ ^ 2 ∂TauCeti.haarProb G :=
  (hasSum_norm_sq_fourierCoeff f).tsum_eq

/-- Summability of `χ ↦ ‖fourierCoeff f χ‖ ^ 2` over `PontryaginDual G` for any `f : C(G, ℂ)`. -/
theorem summable_norm_sq_fourierCoeff (f : C(G, ℂ)) :
    Summable fun χ : PontryaginDual G ↦ ‖fourierCoeff f χ‖ ^ 2 :=
  (hasSum_norm_sq_fourierCoeff f).summable

/-- **Fourier uniqueness on $C(G, \mathbb{C})$**: continuous functions with identical Fourier
coefficients at all $\chi \in \widehat{G}$ coincide everywhere. -/
theorem eq_of_forall_fourierCoeff_eq {f₁ f₂ : C(G, ℂ)}
    (h : ∀ χ : PontryaginDual G, fourierCoeff f₁ χ = fourierCoeff f₂ χ) :
    f₁ = f₂ := by
  have hdiff : ∀ χ : PontryaginDual G, fourierCoeff ((f₁ - f₂ : C(G, ℂ)) : G → ℂ) χ = 0 :=
    fun χ ↦ by
      have hi₁ : Integrable f₁ (TauCeti.haarProb G) :=
        f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi₂ : Integrable (-f₂ : C(G, ℂ)) (TauCeti.haarProb G) :=
        (-f₂ : C(G, ℂ)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hneg : fourierCoeff (-f₂ : C(G, ℂ)) χ = -fourierCoeff f₂ χ := by
        simpa using fourierCoeff_smul (-1 : ℂ) f₂ χ
      have hcoe : ((f₁ - f₂ : C(G, ℂ)) : G → ℂ) = (f₁ : G → ℂ) + ((-f₂ : C(G, ℂ)) : G → ℂ) := by
        ext g; exact sub_eq_add_neg (f₁ g) (f₂ g)
      rw [hcoe, fourierCoeff_add hi₁ hi₂ χ, hneg, h χ, add_neg_cancel]
  have hint0 : ∫ g : G, ‖(f₁ - f₂ : C(G, ℂ)) g‖ ^ 2 ∂TauCeti.haarProb G = 0 := by
    rw [← tsum_norm_sq_fourierCoeff (f₁ - f₂ : C(G, ℂ))]
    simp_rw [hdiff]; simp
  have hcont_norm : Continuous fun g : G ↦ ‖(f₁ - f₂ : C(G, ℂ)) g‖ ^ 2 :=
    ((f₁ - f₂).continuous.norm).pow 2
  have hae : (fun g : G ↦ ‖(f₁ - f₂ : C(G, ℂ)) g‖ ^ 2) =ᵐ[TauCeti.haarProb G] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hcont_norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint0
  have heq0 : (fun g : G ↦ ‖(f₁ - f₂ : C(G, ℂ)) g‖ ^ 2) = 0 :=
    hcont_norm.ae_eq_iff_eq (μ := TauCeti.haarProb G) continuous_const |>.mp hae
  ext g
  simpa [sub_eq_zero] using sq_eq_zero_iff.mp (congrFun heq0 g)

/-- **Stone–Weierstrass exhaustion criterion for subgroups of $\widehat{G}$**: if a group
homomorphism $\varphi : \Gamma \to \widehat{G}$ into the Pontryagin dual of a compact abelian
group $G$ separates points of $G$, then $\varphi$ is surjective. -/
private lemma surjective_of_separatesPoints {Γ H : Type*} [CommGroup Γ] [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (φ : Γ →* PontryaginDual H) (hsep : ∀ ⦃x y : H⦄, x ≠ y → ∃ γ : Γ, φ γ x ≠ φ γ y) :
    Function.Surjective φ := by
  classical
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let R : Set C(H, ℂ) := Set.range fun γ : Γ ↦ toContinuousMap (φ γ)
  let A : StarSubalgebra ℂ C(H, ℂ) := StarAlgebra.adjoin ℂ R
  have hA_sep : A.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨γ, hγ⟩ := hsep hxy
    exact ⟨toContinuousMap (φ γ),
      ⟨toContinuousMap (φ γ), StarAlgebra.subset_adjoin ℂ R ⟨γ, rfl⟩, rfl⟩,
      fun hc ↦ hγ (Circle.ext hc)⟩
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hspan : A.toSubmodule = Submodule.span ℂ R :=
    starAlgebra_adjoin_toSubmodule_eq_span R
      ⟨1, by dsimp; rw [OneHomClass.map_one φ, toContinuousMap_one]⟩
      (fun _ _ ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ ↦
        ⟨γ₁ * γ₂, by
          change toContinuousMap (φ (γ₁ * γ₂)) = _
          rw [MulHomClass.map_mul φ, toContinuousMap_mul, ← h₁, ← h₂]⟩)
      (fun _ ⟨γ, h₁⟩ ↦
        ⟨γ⁻¹, by
          change toContinuousMap (φ γ⁻¹) = _
          rw [map_inv φ, toContinuousMap_inv, ← h₁]⟩)
  intro ψ
  by_contra hno
  push Not at hno
  have horth : ∀ f ∈ A, fourierCoeff f ψ = 0 := by
    intro f hf
    change f ∈ A.toSubmodule at hf
    rw [hspan] at hf
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨γ, rfl⟩
      rw [fourierCoeff_toContinuousMap]
      have hne : ψ ≠ φ γ := Ne.symm (hno γ)
      simp [hne]
    | zero => exact fourierCoeff_zero ψ
    | add u v _ _ hu hv =>
      have hiu : Integrable u (TauCeti.haarProb H) :=
        u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hiv : Integrable v (TauCeti.haarProb H) :=
        v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change fourierCoeff ((u : H → ℂ) + (v : H → ℂ)) ψ = 0
      rw [fourierCoeff_add hiu hiv ψ, hu, hv, add_zero]
    | smul c u _ hu =>
      change fourierCoeff (c • (u : H → ℂ)) ψ = 0
      rw [fourierCoeff_smul, hu, mul_zero]
  have hmem : toContinuousMap ψ ∈ (⊤ : StarSubalgebra ℂ C(H, ℂ)) := trivial
  rw [← htop] at hmem
  obtain ⟨f, hfA, hdist⟩ := Metric.mem_closure_iff.mp hmem (1 / 2) (by norm_num)
  have hdiff := norm_fourierCoeff_continuousMap_le (toContinuousMap ψ - f) ψ
  have hiu : Integrable (toContinuousMap ψ) (TauCeti.haarProb H) :=
    (toContinuousMap ψ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiv : Integrable (-f : C(H, ℂ)) (TauCeti.haarProb H) :=
    (-f : C(H, ℂ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcalc : fourierCoeff (toContinuousMap ψ - f : C(H, ℂ)) ψ = 1 := by
    have hcoe : ((toContinuousMap ψ - f : C(H, ℂ)) : H → ℂ) =
        (toContinuousMap ψ : H → ℂ) + ((-f : C(H, ℂ)) : H → ℂ) := by
      ext h; exact sub_eq_add_neg _ _
    have hneg : fourierCoeff (-f : C(H, ℂ)) ψ = -fourierCoeff f ψ := by
      simpa using fourierCoeff_smul (-1 : ℂ) f ψ
    have hself : fourierCoeff (toContinuousMap ψ) ψ = 1 := by simp
    rw [hcoe, fourierCoeff_add hiu hiv ψ, hself, hneg, horth f hfA, neg_zero, add_zero]
  rw [hcalc, norm_one] at hdiff
  rw [dist_eq_norm] at hdist
  linarith

end ContinuousMapAndFourier

/-! ### 2. Point Separation, Trigonometric Density, and Closed-Subgroup Character Extension -/

section SeparationAndExtension

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- **Pontryagin character separation from the identity.** For any $g \ne 1$ in a compact Hausdorff
abelian group $G$, there exists $\chi \in \widehat{G}$ with $\chi(g) \ne 1$. -/
theorem exists_apply_ne_one {g : G} (hg : g ≠ 1) :
    ∃ χ : PontryaginDual G, χ g ≠ 1 := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  by_contra hall
  push Not at hall
  obtain ⟨u, hu1, hug, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := g)) (isClosed_singleton (x := (1 : G)))
    (Set.disjoint_singleton.mpr hg)
  have hmul_g : Continuous fun x : G ↦ g * x := continuous_const.mul continuous_id
  let F : C(G, ℂ) := ⟨fun x ↦ ((u x : ℝ) : ℂ) - ((u (g * x) : ℝ) : ℂ),
    (Complex.continuous_ofReal.comp u.continuous).sub
      (Complex.continuous_ofReal.comp (u.continuous.comp hmul_g))⟩
  have hF_four : ∀ χ : PontryaginDual G, fourierCoeff F χ = 0 := by
    intro χ
    rw [fourierCoeff_def]
    have hi1 : Integrable (fun x : G ↦ star (χ x : ℂ) * ((u x : ℝ) : ℂ)) (TauCeti.haarProb G) :=
      ((continuous_star.comp (toContinuousMap χ).continuous).mul
        (Complex.continuous_ofReal.comp u.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x : G ↦ star (χ x : ℂ) * ((u (g * x) : ℝ) : ℂ))
        (TauCeti.haarProb G) :=
      ((continuous_star.comp (toContinuousMap χ).continuous).mul
        (Complex.continuous_ofReal.comp
          (u.continuous.comp hmul_g))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have heq : (fun x : G ↦ star (χ x : ℂ) * F x) =
        fun x : G ↦ star (χ x : ℂ) * ((u x : ℝ) : ℂ) -
          star (χ x : ℂ) * ((u (g * x) : ℝ) : ℂ) := by ext x; simp [F, mul_sub]
    rw [heq, integral_sub hi1 hi2, sub_eq_zero]
    have hshift := integral_mul_left_eq_self
      (μ := TauCeti.haarProb G) (fun y : G ↦ star (χ y : ℂ) * ((u y : ℝ) : ℂ)) g
    refine hshift.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    change star ((χ (g * x) : Circle) : ℂ) * ((u (g * x) : ℝ) : ℂ) =
      star ((χ x : Circle) : ℂ) * ((u (g * x) : ℝ) : ℂ)
    rw [MulHomClass.map_mul χ g x, hall χ, one_mul]
  have hF0 : F = 0 := eq_of_forall_fourierCoeff_eq fun χ ↦ by
    rw [hF_four χ, FunLike.coe_zero, fourierCoeff_zero]
  have hF1 : F 1 = 1 := by simp [F, hug (Set.mem_singleton (1 : G)), hu1 (Set.mem_singleton g)]
  have := congrFun (congrArg DFunLike.coe hF0) 1
  simp [hF1] at this

/-- **Pontryagin character point separation.** Distinct points of a compact Hausdorff abelian group
are separated by a continuous character. -/
theorem exists_apply_ne {x y : G} (hxy : x ≠ y) :
    ∃ χ : PontryaginDual G, χ x ≠ χ y := by
  obtain ⟨χ, hχ⟩ := exists_apply_ne_one (div_ne_one.mpr hxy)
  exact ⟨χ, fun heq ↦ hχ (by rw [map_div, heq, div_self'])⟩

/-- **Stone–Weierstrass density of trigonometric polynomials.** -/
theorem trigPolySubalgebra_topologicalClosure_eq_top :
    (trigPolySubalgebra G).topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro x y hxy
  obtain ⟨χ, hχ⟩ := exists_apply_ne hxy
  exact ⟨toContinuousMap χ, ⟨toContinuousMap χ, toContinuousMap_mem_trigPolySubalgebra χ, rfl⟩,
    fun hc ↦ hχ (Circle.ext hc)⟩

/-- **Uniform density of the $\mathbb{C}$-linear span of continuous characters** in
$C(G, \mathbb{C})$. -/
theorem dense_span_toContinuousMap :
    Dense ((Submodule.span ℂ (Set.range (toContinuousMap (G := G))) : Submodule ℂ C(G, ℂ)) :
      Set C(G, ℂ)) := by
  rw [← trigPolySubalgebra_toSubmodule_eq_span]
  intro f
  have hmem : f ∈ (⊤ : StarSubalgebra ℂ C(G, ℂ)) := trivial
  rw [← trigPolySubalgebra_topologicalClosure_eq_top] at hmem
  exact hmem

/-- **Closed-subgroup character extension** for compact Hausdorff abelian groups: every continuous
character $\psi \in \widehat{H}$ of a closed subgroup $H \le G$ extends to
$\chi \in \widehat{G}$. -/
theorem exists_restrict_eq_of_isClosed (H : Subgroup G) (hH : IsClosed (H : Set G))
    (ψ : PontryaginDual H) :
    ∃ χ : PontryaginDual G, ∀ h : H, χ h.val = ψ h := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let ι : H →ₜ* G := ⟨H.subtype, continuous_subtypeVal⟩
  obtain ⟨χ, hχ⟩ := surjective_of_separatesPoints (map ι).toMonoidHom
    (fun x y hxy ↦ exists_apply_ne (Subtype.coe_ne_coe.mpr hxy)) ψ
  exact ⟨χ, fun h ↦ congrArg (fun φ : PontryaginDual H ↦ φ h) hχ⟩

/-- Contravariant restriction `PontryaginDual.map` along a closed subgroup inclusion is
surjective. -/
theorem surjective_map_subtype (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    Function.Surjective (map ⟨H.subtype, continuous_subtypeVal⟩) := fun ψ ↦ by
  obtain ⟨χ, hχ⟩ := exists_restrict_eq_of_isClosed H hH ψ
  exact ⟨χ, PontryaginDual.ext hχ⟩

end SeparationAndExtension

/-! ### 3. Pontryagin Biduality for Compact and Discrete Abelian Groups -/

section PontryaginBiduality

/-- Canonical evaluation homomorphism $G \to \widehat{\widehat{G}}$ sending $g \in G$ to the
evaluation character $\chi \mapsto \chi(g)$ on a locally compact abelian group $G$. -/
def evalHom (G : Type*) [CommGroup G] [TopologicalSpace G] [LocallyCompactSpace G] :
    G →ₜ* PontryaginDual (PontryaginDual G) where
  toFun g :=
    { toFun := fun χ ↦ χ g
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun :=
        (continuous_eval_const g : Continuous fun f : C(G, Circle) ↦ f g).comp
          (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous }
  map_one' := PontryaginDual.ext fun χ ↦ OneHomClass.map_one χ
  map_mul' g₁ g₂ := PontryaginDual.ext fun χ ↦ MulHomClass.map_mul χ g₁ g₂
  continuous_toFun := by
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
    exact (continuous_eval : Continuous fun p : C(G, Circle) × G ↦ p.1 p.2).comp
      (((ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous.comp
        continuous_snd).prodMk continuous_fst)

@[simp, grind =]
theorem evalHom_apply {G : Type*} [CommGroup G] [TopologicalSpace G] [LocallyCompactSpace G]
    (g : G) (χ : PontryaginDual G) :
    evalHom G g χ = χ g := by
  rfl

section CompactDuality

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma norm_le_of_forall_pow_l2_le {P : C(G, ℂ)} {M : ℝ} (hM : 0 ≤ M)
    [MeasurableSpace G] [BorelSpace G]
    (hpow : ∀ m : ℕ, 1 ≤ m →
      ∫ g : G, ‖P g‖ ^ (2 * m) ∂TauCeti.haarProb G ≤ M ^ (2 * m)) :
    ‖P‖ ≤ M := by
  by_contra hlt
  push Not at hlt
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, M < ‖P g₀‖ := by
    by_contra hall; push Not at hall
    exact hlt.not_ge ((ContinuousMap.norm_le P hM).mpr hall)
  set δ : ℝ := (‖P g₀‖ - M) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let U : Set G := {g : G | M + δ < ‖P g‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const P.continuous.norm
  have hg₀U : g₀ ∈ U := by change M + δ < ‖P g₀‖; dsimp [δ]; linarith
  have hμU_pos : 0 < (TauCeti.haarProb G) U :=
    hU_open.measure_pos (TauCeti.haarProb G) ⟨g₀, hg₀U⟩
  have hμU_ne_top : (TauCeti.haarProb G) U ≠ ⊤ := measure_ne_top _ _
  set μU : ℝ := ((TauCeti.haarProb G) U).toReal
  have hμU : 0 < μU := ENNReal.toReal_pos hμU_pos.ne' hμU_ne_top
  have hMpos : 0 < M + δ := by linarith
  by_cases hM0 : M = 0
  · subst hM0
    have h1 := hpow 1 le_rfl
    have hlow : μU * δ ^ 2 ≤ ∫ g : G, ‖P g‖ ^ (2 * 1) ∂TauCeti.haarProb G := by
      calc μU * δ ^ 2
          = ∫ _ in U, δ ^ 2 ∂TauCeti.haarProb G := by rw [setIntegral_const, smul_eq_mul]; rfl
        _ ≤ ∫ g in U, ‖P g‖ ^ 2 ∂TauCeti.haarProb G := by
              refine setIntegral_mono_on (integrableOn_const hμU_ne_top)
                ((P.continuous.norm.pow 2).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).integrableOn hU_open.measurableSet
                fun g hg ↦ pow_le_pow_left₀ hδ.le (by have := hg; simp [U] at this; linarith) 2
        _ ≤ ∫ g : G, ‖P g‖ ^ (2 * 1) ∂TauCeti.haarProb G := by
              simpa using setIntegral_le_integral
                ((P.continuous.norm.pow 2).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (Eventually.of_forall fun _ ↦ sq_nonneg _)
    simp only [mul_one, zero_pow (by decide : 2 ≠ 0)] at h1
    nlinarith [pow_pos hδ 2]
  · have hM_gt : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    have hrat : (1 : ℝ) < ((M + δ) / M) ^ 2 := by
      have : 1 < (M + δ) / M := (one_lt_div hM_gt).mpr (by linarith)
      nlinarith
    have hinv_lt : ((((M + δ) / M) ^ 2)⁻¹ : ℝ) < 1 := inv_lt_one_of_one_lt₀ hrat
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hμU hinv_lt
    have hpm := hpow (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have hlow : μU * (M + δ) ^ (2 * (m + 1)) ≤
        ∫ g : G, ‖P g‖ ^ (2 * (m + 1)) ∂TauCeti.haarProb G := by
      calc μU * (M + δ) ^ (2 * (m + 1))
          = ∫ _ in U, (M + δ) ^ (2 * (m + 1)) ∂TauCeti.haarProb G := by
              rw [setIntegral_const, smul_eq_mul]; rfl
        _ ≤ ∫ g in U, ‖P g‖ ^ (2 * (m + 1)) ∂TauCeti.haarProb G :=
              setIntegral_mono_on (integrableOn_const hμU_ne_top)
                ((P.continuous.norm.pow _).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).integrableOn hU_open.measurableSet
                fun g hg ↦ pow_le_pow_left₀ hMpos.le (le_of_lt hg) _
        _ ≤ ∫ g : G, ‖P g‖ ^ (2 * (m + 1)) ∂TauCeti.haarProb G :=
              setIntegral_le_integral
                ((P.continuous.norm.pow _).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)
    have hm' : (((M + δ) / M) ^ 2)⁻¹ ^ (m + 1) < μU := by
      rw [pow_succ]
      exact (mul_lt_of_lt_one_right (by positivity) hinv_lt).trans hm
    have hpos_pow : 0 < (M + δ) ^ (2 * (m + 1)) := pow_pos hMpos _
    have heq_inv : (((M + δ) / M) ^ 2)⁻¹ ^ (m + 1) * (M + δ) ^ (2 * (m + 1)) =
        M ^ (2 * (m + 1)) := by
      rw [inv_pow, ← pow_mul, div_pow, inv_div, div_mul_cancel₀ _ hpos_pow.ne']
    nlinarith [mul_lt_mul_of_pos_right hm' hpos_pow]

variable [T2Space G]

/-- Every group homomorphism $\Phi : \widehat{G} \to \mathbb{T}$ on the Pontryagin dual of a
compact Hausdorff abelian group $G$ is evaluation at a point of $G$. -/
theorem surjective_evalHom : Function.Surjective (evalHom G) := by
  classical
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  intro Φ
  let φ : MonoidAlgebra ℂ (PontryaginDual G) →ₐ[ℂ] C(G, ℂ) :=
    MonoidAlgebra.lift ℂ C(G, ℂ) (PontryaginDual G) toContinuousMapMonoidHom
  let ψΦ : PontryaginDual G →* C(G, ℂ) :=
    { toFun := fun χ ↦ (Φ χ : ℂ) • toContinuousMap χ
      map_one' := by simp
      map_mul' := fun χ₁ χ₂ ↦ by
        ext g
        rw [MulHomClass.map_mul Φ χ₁ χ₂, Circle.coe_mul, smul_apply,
          toContinuousMap_mul, _root_.mul_apply, _root_.mul_apply,
          smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
        ring }
  let φΦ : MonoidAlgebra ℂ (PontryaginDual G) →ₐ[ℂ] C(G, ℂ) :=
    MonoidAlgebra.lift ℂ C(G, ℂ) (PontryaginDual G) ψΦ
  have hfour_φ : ∀ (c : MonoidAlgebra ℂ (PontryaginDual G)) (χ : PontryaginDual G),
      fourierCoeff (φ c) χ = c.coeff χ := by
    intro c χ
    induction c using MonoidAlgebra.induction_on with
    | of η =>
      change fourierCoeff (φ (MonoidAlgebra.single η 1)) χ = (MonoidAlgebra.single η 1).coeff χ
      simp only [φ, MonoidAlgebra.lift_single, one_smul, toContinuousMapMonoidHom_apply,
        fourierCoeff_toContinuousMap, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    | add a b ha hb =>
      rw [map_add]
      have hia : Integrable (φ a) (TauCeti.haarProb G) :=
        (φ a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hib : Integrable (φ b) (TauCeti.haarProb G) :=
        (φ b).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change fourierCoeff ((φ a : G → ℂ) + (φ b : G → ℂ)) χ = a.coeff χ + b.coeff χ
      rw [fourierCoeff_add hia hib χ, ha, hb]
    | smul z a ha =>
      rw [map_smul]
      change fourierCoeff (z • (φ a : G → ℂ)) χ = z * a.coeff χ
      rw [fourierCoeff_smul, ha]
  have hfour_φΦ : ∀ (c : MonoidAlgebra ℂ (PontryaginDual G)) (χ : PontryaginDual G),
      fourierCoeff (φΦ c) χ = c.coeff χ * (Φ χ : ℂ) := by
    intro c χ
    induction c using MonoidAlgebra.induction_on with
    | of η =>
      change fourierCoeff (φΦ (MonoidAlgebra.single η 1)) χ =
        (MonoidAlgebra.single η 1).coeff χ * (Φ χ : ℂ)
      simp only [φΦ, MonoidAlgebra.lift_single, one_smul, ψΦ, MonoidHom.coe_mk, OneHom.coe_mk,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]
      change fourierCoeff ((Φ η : ℂ) • (toContinuousMap η : G → ℂ)) χ = _
      rw [fourierCoeff_smul, fourierCoeff_toContinuousMap]
      by_cases h : χ = η <;> simp [h]
    | add a b ha hb =>
      rw [map_add]
      have hia : Integrable (φΦ a) (TauCeti.haarProb G) :=
        (φΦ a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hib : Integrable (φΦ b) (TauCeti.haarProb G) :=
        (φΦ b).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change fourierCoeff ((φΦ a : G → ℂ) + (φΦ b : G → ℂ)) χ =
        (a.coeff χ + b.coeff χ) * (Φ χ : ℂ)
      rw [fourierCoeff_add hia hib χ, ha, hb, add_mul]
    | smul z a ha =>
      rw [map_smul]
      change fourierCoeff (z • (φΦ a : G → ℂ)) χ = (z * a.coeff χ) * (Φ χ : ℂ)
      rw [fourierCoeff_smul, ha, mul_assoc]
  have hl2_eq : ∀ c : MonoidAlgebra ℂ (PontryaginDual G),
      ∫ g : G, ‖φΦ c g‖ ^ 2 ∂TauCeti.haarProb G =
        ∫ g : G, ‖φ c g‖ ^ 2 ∂TauCeti.haarProb G := fun c ↦ by
    rw [← tsum_norm_sq_fourierCoeff (φΦ c), ← tsum_norm_sq_fourierCoeff (φ c)]
    exact tsum_congr fun χ ↦ by rw [hfour_φΦ, hfour_φ, norm_mul, Circle.norm_coe, mul_one]
  have hnorm_le : ∀ c : MonoidAlgebra ℂ (PontryaginDual G), ‖φΦ c‖ ≤ ‖φ c‖ := fun c ↦ by
    refine norm_le_of_forall_pow_l2_le (norm_nonneg (φ c)) fun m _ ↦ ?_
    have hpm : (fun g : G ↦ ‖φΦ c g‖ ^ (2 * m)) = fun g : G ↦ ‖φΦ (c ^ m) g‖ ^ 2 := by
      ext g; rw [map_pow, FunLike.coe_pow, Pi.pow_apply, norm_pow, pow_mul']
    have hpm' : ∀ g : G, ‖φ (c ^ m) g‖ ^ 2 ≤ ‖φ c‖ ^ (2 * m) := fun g ↦ by
      rw [map_pow, FunLike.coe_pow, Pi.pow_apply, norm_pow, ← pow_mul']
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (φ c) g) (2 * m)
    simp_rw [hpm]; rw [hl2_eq (c ^ m)]
    calc ∫ g : G, ‖φ (c ^ m) g‖ ^ 2 ∂TauCeti.haarProb G
        ≤ ∫ _ : G, ‖φ c‖ ^ (2 * m) ∂TauCeti.haarProb G :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const _) (Eventually.of_forall hpm')
      _ = ‖φ c‖ ^ (2 * m) := by simp
  have hker : ∀ c : MonoidAlgebra ℂ (PontryaginDual G), φ c = 0 → (φΦ c) 1 = 0 := fun c hc ↦ by
    have hc0 : φΦ c = 0 := norm_le_zero_iff.mp ((hnorm_le c).trans (by rw [hc, norm_zero]))
    simp [hc0]
  have hrange : Set.range φ = (trigPolySubalgebra G : Set C(G, ℂ)) := by
    ext f; constructor
    · rintro ⟨c, rfl⟩
      induction c using MonoidAlgebra.induction_on with
      | of χ =>
        change φ (MonoidAlgebra.single χ 1) ∈ trigPolySubalgebra G
        simpa [φ] using toContinuousMap_mem_trigPolySubalgebra χ
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | smul z a ha =>
        rw [map_smul]
        exact (trigPolySubalgebra G).toSubalgebra.toSubmodule.smul_mem z ha
    · intro hf
      change f ∈ (trigPolySubalgebra G).toSubmodule at hf
      rw [trigPolySubalgebra_toSubmodule_eq_span] at hf
      induction hf using Submodule.span_induction with
      | mem _ hx => rcases hx with ⟨χ, rfl⟩; exact ⟨MonoidAlgebra.single χ 1, by simp [φ]⟩
      | zero => exact ⟨0, map_zero φ⟩
      | add _ _ _ _ hu hv =>
        rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩; exact ⟨a + b, map_add φ a b⟩
      | smul z _ _ hu => rcases hu with ⟨a, rfl⟩; exact ⟨z • a, map_smul φ z a⟩
  have hdense_set : Dense (Set.range φ) := fun f ↦ by
    rw [hrange]
    have hf := dense_span_toContinuousMap (G := G) f
    rwa [← trigPolySubalgebra_toSubmodule_eq_span] at hf
  let ω₀ : Set.range φ → ℂ := fun x ↦ (φΦ x.property.choose) 1
  have hunif : UniformContinuous ω₀ := by
    rw [Metric.uniformContinuous_iff]
    refine fun ε hε ↦ ⟨ε, hε, fun x y hxy ↦ ?_⟩
    have heq : ω₀ x - ω₀ y = (φΦ (x.property.choose - y.property.choose)) 1 := by
      dsimp [ω₀]; rw [map_sub]; rfl
    rw [dist_eq_norm, heq]
    calc ‖(φΦ (x.property.choose - y.property.choose)) 1‖
        ≤ ‖φΦ (x.property.choose - y.property.choose)‖ := ContinuousMap.norm_coe_le_norm _ 1
      _ ≤ ‖φ (x.property.choose - y.property.choose)‖ := hnorm_le _
      _ = dist x y := by
          rw [Subtype.dist_eq, dist_eq_norm, map_sub, x.property.choose_spec,
              y.property.choose_spec]
      _ < ε := hxy
  let ω : C(G, ℂ) → ℂ := hdense_set.extend ω₀
  have hω_cont : Continuous ω := (hdense_set.uniformContinuous_extend hunif).continuous
  have hω_φ : ∀ c : MonoidAlgebra ℂ (PontryaginDual G), ω (φ c) = (φΦ c) 1 := fun c ↦ by
    have hval := hdense_set.extend_of_ind hunif ⟨φ c, c, rfl⟩
    change ω (φ c) = ω₀ ⟨φ c, c, rfl⟩ at hval
    rw [hval]; dsimp [ω₀]
    have hsub : φ ((⟨φ c, c, rfl⟩ : Set.range φ).property.choose - c) = 0 := by
      rw [map_sub, (⟨φ c, c, rfl⟩ : Set.range φ).property.choose_spec, sub_self]
    exact sub_eq_zero.mp (by rw [← sub_apply, ← map_sub]; exact hker _ hsub)
  have hω_one : ω 1 = 1 := by simpa [φ, φΦ] using hω_φ 1
  have hd_prod : Dense (Set.range fun q : MonoidAlgebra ℂ (PontryaginDual G) ×
      MonoidAlgebra ℂ (PontryaginDual G) ↦ (φ q.1, φ q.2)) := by
    have heq : (Set.range fun q : MonoidAlgebra ℂ (PontryaginDual G) ×
        MonoidAlgebra ℂ (PontryaginDual G) ↦ (φ q.1, φ q.2)) =
        Set.range φ ×ˢ Set.range φ := by
      ext ⟨u, v⟩
      simp only [Set.mem_range, Set.mem_prod, Prod.exists, Prod.mk.injEq]
      exact ⟨fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha, hb⟩⟩
    rw [heq]; exact hdense_set.prod hdense_set
  have hω_add : ∀ f₁ f₂ : C(G, ℂ), ω (f₁ + f₂) = ω f₁ + ω f₂ := by
    have hcl : IsClosed {p : C(G, ℂ) × C(G, ℂ) | ω (p.1 + p.2) = ω p.1 + ω p.2} :=
      isClosed_eq (hω_cont.comp (continuous_fst.add continuous_snd))
        ((hω_cont.comp continuous_fst).add (hω_cont.comp continuous_snd))
    refine fun f₁ f₂ ↦ hcl.closure_subset_iff.mpr ?_ (hd_prod (f₁, f₂))
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change ω (φ a + φ b) = ω (φ a) + ω (φ b)
    rw [← map_add φ, hω_φ, hω_φ, hω_φ, map_add φΦ, add_apply]
  have hω_smul : ∀ (z : ℂ) (f : C(G, ℂ)), ω (z • f) = z * ω f := fun z ↦ by
    have hcl : IsClosed {f : C(G, ℂ) | ω (z • f) = z * ω f} :=
      isClosed_eq (hω_cont.comp (continuous_const_smul z)) (continuous_const.mul hω_cont)
    refine fun f ↦ hcl.closure_subset_iff.mpr ?_ (hdense_set f)
    rintro _ ⟨a, rfl⟩
    change ω (z • φ a) = z * ω (φ a)
    rw [← map_smul φ, hω_φ, hω_φ, map_smul φΦ, smul_apply, smul_eq_mul]
  have hω_mul : ∀ f₁ f₂ : C(G, ℂ), ω (f₁ * f₂) = ω f₁ * ω f₂ := by
    have hcl : IsClosed {p : C(G, ℂ) × C(G, ℂ) | ω (p.1 * p.2) = ω p.1 * ω p.2} :=
      isClosed_eq (hω_cont.comp (continuous_fst.mul continuous_snd))
        ((hω_cont.comp continuous_fst).mul (hω_cont.comp continuous_snd))
    refine fun f₁ f₂ ↦ hcl.closure_subset_iff.mpr ?_ (hd_prod (f₁, f₂))
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change ω (φ a * φ b) = ω (φ a) * ω (φ b)
    rw [← _root_.map_mul φ, hω_φ, hω_φ, hω_φ, _root_.map_mul φΦ, _root_.mul_apply]
  have hex_pt : ∃ g₀ : G, ∀ f : C(G, ℂ), ω f = 0 → f g₀ = 0 := by
    by_contra hall; push Not at hall
    choose fg hωfg hfg_ne using hall
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun g : G ↦ {x : G | fg g x ≠ 0})
      (fun g ↦ isOpen_ne_fun (fg g).continuous continuous_const)
      (fun g _ ↦ Set.mem_iUnion.mpr ⟨g, hfg_ne g⟩)
    let F : C(G, ℂ) := ∑ g ∈ t, star (fg g) * fg g
    have hωF : ω F = 0 := by
      have hω_sum : ∀ s : Finset G, ω (∑ g ∈ s, star (fg g) * fg g) = 0 := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using hω_smul 0 1
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, hω_add, hω_mul, hωfg a, mul_zero, zero_add, ih]
      exact hω_sum t
    have hF_ne : ∀ x : G, F x ≠ 0 := fun x hFx ↦ by
      obtain ⟨g, hgt, hxg⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      have hpos : 0 < ∑ h ∈ t, ‖fg h x‖ ^ 2 :=
        Finset.sum_pos' (fun h _ ↦ sq_nonneg _)
          ⟨g, hgt, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hxg)⟩
      have hre : (F x).re = ∑ h ∈ t, ‖fg h x‖ ^ 2 := by
        simp only [F, FunLike.coe_sum, Finset.sum_apply, _root_.mul_apply,
          ContinuousMap.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        change (star (fg h x) * fg h x).re = ‖fg h x‖ ^ 2
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hFx, Complex.zero_re] at hre
      linarith
    let Finv : C(G, ℂ) := ⟨fun x ↦ (F x)⁻¹, Continuous.inv₀ F.continuous hF_ne⟩
    have hmul1 : F * Finv = 1 := by ext x; exact mul_inv_cancel₀ (hF_ne x)
    have h10 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = ω 1 := hω_one.symm
        _ = ω (F * Finv) := by rw [hmul1]
        _ = ω F * ω Finv := hω_mul F Finv
        _ = 0 := by rw [hωF, zero_mul]
    exact one_ne_zero h10
  obtain ⟨g₀, hg₀⟩ := hex_pt
  refine ⟨g₀, PontryaginDual.ext fun χ ↦ Circle.ext ?_⟩
  have hsub : ω (toContinuousMap χ - ω (toContinuousMap χ) • 1) = 0 := by
    have hneg : ω (- (ω (toContinuousMap χ) • (1 : C(G, ℂ)))) = -ω (toContinuousMap χ) := by
      rw [show -(ω (toContinuousMap χ) • (1 : C(G, ℂ))) = (-ω (toContinuousMap χ)) • 1 by ext; simp,
        hω_smul, hω_one, mul_one]
    rw [sub_eq_add_neg, hω_add, hneg, add_neg_cancel]
  have hev := hg₀ _ hsub
  simp only [sub_apply, smul_apply, _root_.one_apply,
    smul_eq_mul, mul_one, sub_eq_zero, toContinuousMap_apply] at hev
  have hχ : ω (toContinuousMap χ) = (Φ χ : ℂ) := by
    simpa [φ, φΦ, ψΦ] using hω_φ (MonoidAlgebra.single χ 1)
  rw [evalHom_apply]
  exact hev.trans hχ

variable (G) in
private theorem bijective_evalHom : Function.Bijective (evalHom G) :=
  ⟨fun x y hxy ↦ by
    by_contra hne
    obtain ⟨χ, hχ⟩ := exists_apply_ne hne
    exact hχ (by simpa using congrArg (fun Φ : PontryaginDual (PontryaginDual G) ↦ Φ χ) hxy),
   surjective_evalHom⟩

variable (G) in
/-- **Pontryagin biduality for compact Hausdorff abelian groups**: the evaluation map
$G \to \widehat{\widehat{G}}$ is a topological group isomorphism. -/
def evalContinuousMulEquiv : G ≃ₜ* PontryaginDual (PontryaginDual G) :=
  let e : G ≃* PontryaginDual (PontryaginDual G) :=
    MulEquiv.ofBijective (evalHom G) (bijective_evalHom G)
  { toMulEquiv := e
    continuous_toFun := (evalHom G).continuous
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
      (evalHom G).continuous).symm.continuous }

@[simp, grind =]
theorem evalContinuousMulEquiv_apply (g : G) (χ : PontryaginDual G) :
    evalContinuousMulEquiv G g χ = χ g := by
  rfl

end CompactDuality

section DiscreteDuality

private lemma exists_hom_apply_ne_one_of_commGroup {D : Type*} [CommGroup D] {d₀ : D}
    (hd₀ : d₀ ≠ 1) :
    ∃ χ : D →* Circle, χ d₀ ≠ 1 := by
  have hdivNat : IsDivisibleBy (Additive Circle) ℕ :=
    ⟨fun z {n} hn ↦ by
      let w : Circle := Additive.toMul z
      refine ⟨Additive.ofMul (Circle.exp (Complex.arg (w : ℂ) / n)), ?_⟩
      change Additive.ofMul (Circle.exp (Complex.arg (w : ℂ) / n) ^ n) = z
      have hpow : Circle.exp (Complex.arg (w : ℂ) / n) ^ n = w := by
        apply Circle.ext
        rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_natCast_mul]
        have hmul : (n : ℂ) * (((Complex.arg (w : ℂ) / n : ℝ) : ℂ) * Complex.I) =
            (Complex.arg (w : ℂ) : ℂ) * Complex.I := by
          have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          push_cast; field_simp [hnC]
        rw [hmul]
        have hnorm := Circle.norm_coe w
        have hexp := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
        rw [hnorm, Complex.ofReal_one, one_mul] at hexp
        exact hexp
      rw [hpow]
      rfl⟩
  have hdivInt : IsDivisibleBy (Additive Circle) ℤ :=
    AddGroup.isDivisibleBy_int_iff_isDivisibleBy_nat.mpr hdivNat
  have hbaer : Module.Baer ℤ (Additive Circle) := fun I g ↦ by
    rcases IsPrincipalIdealRing.principal I with ⟨m, rfl⟩
    obtain rfl | hm0 := eq_or_ne m 0
    · refine ⟨0, fun n hn ↦ ?_⟩
      rw [Submodule.span_zero_singleton] at hn
      subst hn; exact (map_zero g).symm
    · let gₘ := g ⟨m, Submodule.subset_span (Set.mem_singleton _)⟩
      obtain ⟨y, hy⟩ := hdivInt.exists_div gₘ hm0
      refine ⟨LinearMap.toSpanSingleton ℤ (Additive Circle) y, fun n hn ↦ ?_⟩
      rcases Submodule.mem_span_singleton.mp hn with ⟨k, rfl⟩
      rw [map_zsmul, LinearMap.toSpanSingleton_apply, hy,
        ← map_zsmul g, SetLike.mk_smul_mk]
  let H : Subgroup D := Subgroup.zpowers d₀
  let expX : H → ℤ := fun x ↦ (Subgroup.mem_zpowers_iff.mp x.property).choose
  have hexpX : ∀ x : H, d₀ ^ expX x = x.val := fun x ↦
    (Subgroup.mem_zpowers_iff.mp x.property).choose_spec
  have hex_H : ∃ φ : H →* Circle, φ ⟨d₀, Subgroup.mem_zpowers d₀⟩ ≠ 1 := by
    by_cases hfin : IsOfFinOrder d₀
    · set k : ℕ := orderOf d₀
      have hk_pos : 0 < k := hfin.orderOf_pos
      have hk_ne1 : k ≠ 1 := fun h1 ↦ hd₀ (orderOf_eq_one_iff.mp h1)
      have hk_ge2 : 2 ≤ k := by omega
      let ζ : Circle := Circle.exp (2 * Real.pi / k)
      have hζ_pow : ζ ^ (k : ℤ) = 1 := by
        apply Circle.ext
        rw [zpow_natCast, Circle.coe_pow, Circle.coe_exp, ← Complex.exp_natCast_mul]
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        have : (k : ℂ) * (((2 * Real.pi / k : ℝ) : ℂ) * Complex.I) =
            (2 * Real.pi : ℂ) * Complex.I := by push_cast; field_simp [hkC]
        rw [this, Complex.exp_two_pi_mul_I]; rfl
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        have hC : Complex.exp (((2 * Real.pi / k : ℝ) : ℂ) * Complex.I) = 1 :=
          congrArg Subtype.val h1
        rw [Complex.exp_eq_one_iff] at hC
        obtain ⟨r, hr⟩ := hC
        have hreal : 2 * Real.pi / k = r * (2 * Real.pi) := by
          apply Complex.ofReal_injective
          refine mul_right_cancel₀ Complex.I_ne_zero ?_
          rw [hr]; push_cast; ring
        have hdiv : (1 : ℝ) / k = r := by
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
          field_simp [h2pi] at hreal ⊢; linarith
        have hlt1 : (1 : ℝ) / k < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hk_ge2)
        have hr_pos : 0 < r := by
          have : (0 : ℝ) < r := by linarith [show (0 : ℝ) < 1 / k by positivity]
          exact_mod_cast this
        have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
        linarith
      have hwd : ∀ m n : ℤ, d₀ ^ m = d₀ ^ n → ζ ^ m = ζ ^ n := fun m n hmn ↦ by
        have hz1 : d₀ ^ (m - n) = 1 := by
          rw [sub_eq_add_neg, zpow_add, hmn, zpow_neg, mul_inv_cancel]
        rcases orderOf_dvd_iff_zpow_eq_one.mpr hz1 with ⟨q, hq⟩
        have hm : m = n + k * q := by dsimp [k]; linarith
        rw [hm, zpow_add, zpow_mul, hζ_pow, one_zpow, mul_one]
      let φ : H →* Circle :=
        { toFun := fun x ↦ ζ ^ expX x
          map_one' := by
            simpa using hwd (expX 1) 0 ((hexpX 1).trans (zpow_zero d₀).symm)
          map_mul' := fun x y ↦ by
            have hm := hwd (expX (x * y)) (expX x + expX y) <| by
              rw [hexpX (x * y), Subgroup.coe_mul, zpow_add, hexpX x, hexpX y]
            rw [hm, zpow_add] }
      refine ⟨φ, ?_⟩
      have h1 := hwd (expX ⟨d₀, Subgroup.mem_zpowers d₀⟩) 1 <| by
        rw [hexpX ⟨d₀, Subgroup.mem_zpowers d₀⟩, zpow_one]
      change ζ ^ expX ⟨d₀, Subgroup.mem_zpowers d₀⟩ ≠ 1
      rwa [h1, zpow_one]
    · have hinj_zpow : Function.Injective fun n : ℤ ↦ d₀ ^ n := fun m n hmn ↦ by
        by_contra hne
        have hmn_eq : d₀ ^ m = d₀ ^ n := hmn
        have hz : d₀ ^ |m - n| = 1 := by
          rcases le_or_gt 0 (m - n) with hpos | hneg
          · rw [abs_of_nonneg hpos, sub_eq_add_neg, zpow_add, hmn_eq, zpow_neg, mul_inv_cancel]
          · rw [abs_of_neg hneg, neg_sub, sub_eq_add_neg, zpow_add, ← hmn_eq, zpow_neg,
              mul_inv_cancel]
        have hpow1 : d₀ ^ |m - n|.toNat = 1 := by
          rwa [← zpow_natCast, Int.toNat_of_nonneg (abs_nonneg _)]
        have hpos_nat : 0 < |m - n|.toNat := by
          have habs : 0 < |m - n| := abs_pos.mpr (sub_ne_zero.mpr hne)
          omega
        exact hfin (isOfFinOrder_iff_pow_eq_one.mpr ⟨|m - n|.toNat, hpos_nat, hpow1⟩)
      let φ : H →* Circle :=
        { toFun := fun x ↦ (-1 : Circle) ^ expX x
          map_one' := by
            have h0 : expX 1 = 0 := hinj_zpow ((hexpX 1).trans (zpow_zero d₀).symm)
            simp [h0]
          map_mul' := fun x y ↦ by
            have hm : expX (x * y) = expX x + expX y := hinj_zpow <| by
              change d₀ ^ expX (x * y) = d₀ ^ (expX x + expX y)
              rw [hexpX (x * y), Subgroup.coe_mul, zpow_add, hexpX x, hexpX y]
            rw [hm, zpow_add] }
      refine ⟨φ, ?_⟩
      have h1 : expX ⟨d₀, Subgroup.mem_zpowers d₀⟩ = 1 := hinj_zpow <| by
        change d₀ ^ expX ⟨d₀, Subgroup.mem_zpowers d₀⟩ = d₀ ^ (1 : ℤ)
        rw [hexpX ⟨d₀, Subgroup.mem_zpowers d₀⟩, zpow_one]
      change (-1 : Circle) ^ expX ⟨d₀, Subgroup.mem_zpowers d₀⟩ ≠ 1
      rw [h1, zpow_one]
      intro hc
      have hval : ((-1 : Circle) : ℂ) = 1 := congrArg Subtype.val hc
      norm_num at hval
  obtain ⟨φ, hφ⟩ := hex_H
  let ι_lin : Additive H →ₗ[ℤ] Additive D := H.subtype.toAdditive.toIntLinearMap
  let φ_lin : Additive H →ₗ[ℤ] Additive Circle := φ.toAdditive.toIntLinearMap
  obtain ⟨ψ_lin, hψ_ext⟩ := hbaer.extension_property ι_lin
    (fun x y hxy ↦ Subtype.ext (Additive.toMul.injective hxy)) φ_lin
  let χ : D →* Circle := ψ_lin.toAddMonoidHom.toMultiplicative
  refine ⟨χ, ?_⟩
  have heval := congrArg (fun L : Additive H →ₗ[ℤ] Additive Circle ↦
    (Additive.toMul (L (Additive.ofMul ⟨d₀, Subgroup.mem_zpowers d₀⟩)) : Circle)) hψ_ext
  exact fun hc ↦ hφ (heval.symm.trans hc)

private theorem bijective_evalHom_of_discrete (D : Type*) [CommGroup D] [TopologicalSpace D]
    [DiscreteTopology D] :
    Function.Bijective (evalHom D) :=
  ⟨fun x y hxy ↦ by
    by_contra hne
    obtain ⟨χ₀, hχ₀⟩ := exists_hom_apply_ne_one_of_commGroup (div_ne_one.mpr hne)
    let χ : PontryaginDual D := ⟨χ₀, continuous_of_discreteTopology⟩
    have heval : χ x = χ y := by
      simpa using congrArg (fun Φ : PontryaginDual (PontryaginDual D) ↦ Φ χ) hxy
    exact hχ₀ (by change χ (x / y) = 1; rw [map_div, heval, div_self']),
   surjective_of_separatesPoints (evalHom D).toMonoidHom fun χ₁ χ₂ hne ↦ by
    by_contra hall; push Not at hall
    exact hne (PontryaginDual.ext fun d ↦ hall d)⟩

/-- **Pontryagin biduality for discrete abelian groups**: when $D$ carries the discrete topology,
the evaluation map $D \to \widehat{\widehat{D}}$ is a topological group isomorphism. -/
def evalContinuousMulEquivOfDiscrete (D : Type*) [CommGroup D] [TopologicalSpace D]
    [DiscreteTopology D] :
    D ≃ₜ* PontryaginDual (PontryaginDual D) :=
  { toMulEquiv := MulEquiv.ofBijective (evalHom D) (bijective_evalHom_of_discrete D)
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

@[simp, grind =]
theorem evalContinuousMulEquivOfDiscrete_apply {D : Type*} [CommGroup D] [TopologicalSpace D]
    [DiscreteTopology D] (d : D) (χ : PontryaginDual D) :
    evalContinuousMulEquivOfDiscrete D d χ = χ d := by
  rfl

end DiscreteDuality

end PontryaginBiduality

/-! ### 4. Pontryagin Dual of `Circle` and Arbitrary Product Tori `ι → Circle` -/

section ProductTori

/-- Integer-power character $z \mapsto z^n$ on `Circle`. -/
def zpowHom (n : ℤ) : PontryaginDual Circle where
  toFun z := z ^ n
  map_one' := one_zpow n
  map_mul' z₁ z₂ := mul_zpow z₁ z₂ n
  continuous_toFun := continuous_zpow n

theorem zpowHom_def (n : ℤ) :
    zpowHom n = ⟨⟨⟨fun z ↦ z ^ n, one_zpow n⟩, fun z₁ z₂ ↦ mul_zpow z₁ z₂ n⟩, continuous_zpow n⟩ :=
  by rfl

@[simp, grind =]
theorem zpowHom_apply (n : ℤ) (z : Circle) : zpowHom n z = z ^ n := by rfl

@[simp]
theorem zpowHom_zero : zpowHom 0 = 1 := by ext z; simp

@[simp]
theorem zpowHom_add (m n : ℤ) : zpowHom (m + n) = zpowHom m * zpowHom n := by
  ext z; rw [mul_apply, zpowHom_apply, zpowHom_apply, zpowHom_apply, zpow_add]

@[simp]
theorem zpowHom_neg (n : ℤ) : zpowHom (-n) = (zpowHom n)⁻¹ := by
  ext z; rw [inv_apply, zpowHom_apply, zpowHom_apply, zpow_neg]

/-- `PontryaginDual.zpowHom` is injective on $\mathbb{Z}$. -/
theorem zpowHom_injective : Function.Injective zpowHom := by
  intro m n hmn
  by_contra hne
  let k : ℤ := m - n
  have hk0 : k ≠ 0 := sub_ne_zero.mpr hne
  let θ : ℝ := 1 / (|(k : ℝ)| + 1)
  have hθ_pos : 0 < θ := by positivity
  have hkθ : |(k : ℝ) * θ| < Real.pi := by
    rw [abs_mul, abs_of_pos hθ_pos]
    have hlt1 : |(k : ℝ)| * (1 / (|(k : ℝ)| + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith [Real.two_le_pi]
  have heq := congrArg (fun χ : PontryaginDual Circle ↦ χ (Circle.exp θ)) hmn
  simp only [zpowHom_apply] at heq
  have hzpow : Circle.exp θ ^ k = 1 := by
    dsimp [k]; rw [sub_eq_add_neg, zpow_add, heq, zpow_neg, mul_inv_cancel]
  have hexpC : Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) = 1 := by
    have hval : ((Circle.exp θ ^ k : Circle) : ℂ) = 1 := congrArg Subtype.val hzpow
    rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_intCast_mul] at hval
    convert hval using 2; push_cast; ring
  rw [Complex.exp_eq_one_iff] at hexpC
  obtain ⟨r, hr⟩ := hexpC
  have hreal : (k : ℝ) * θ = r * (2 * Real.pi) := by
    apply Complex.ofReal_injective
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    rw [hr]; push_cast; ring
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [Int.cast_zero, zero_mul, mul_eq_zero] at hreal
    rcases hreal with hk | hθ0
    · exact hk0 (Int.cast_eq_zero.mp hk)
    · linarith
  · have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr0
    have hge : 2 * Real.pi ≤ |(k : ℝ) * θ| := by
      rw [hreal, abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]

/-- Every continuous character of `Circle` is of the form $z \mapsto z^n$ for some
$n \in \mathbb{Z}$. -/
theorem surjective_zpowHom : Function.Surjective zpowHom := by
  let φ : Multiplicative ℤ →* PontryaginDual Circle :=
    { toFun := fun m ↦ zpowHom (Multiplicative.toAdd m)
      map_one' := zpowHom_zero
      map_mul' := fun m n ↦ zpowHom_add (Multiplicative.toAdd m) (Multiplicative.toAdd n) }
  intro ψ
  obtain ⟨m, hm⟩ := surjective_of_separatesPoints φ
    (fun x y hxy ↦ ⟨Multiplicative.ofAdd 1, by simpa [φ] using hxy⟩) ψ
  exact ⟨Multiplicative.toAdd m, hm⟩

private def zpowMulHom : Multiplicative ℤ →* PontryaginDual Circle where
  toFun m := zpowHom (Multiplicative.toAdd m)
  map_one' := zpowHom_zero
  map_mul' m n := zpowHom_add (Multiplicative.toAdd m) (Multiplicative.toAdd n)

private theorem bijective_zpowMulHom : Function.Bijective zpowMulHom :=
  ⟨fun _ _ h ↦ Multiplicative.toAdd.injective (zpowHom_injective h),
   fun χ ↦ let ⟨n, hn⟩ := surjective_zpowHom χ; ⟨Multiplicative.ofAdd n, hn⟩⟩

/-- Canonical topological group isomorphism
$\mathrm{Multiplicative}\,\mathbb{Z} \simeq_{\mathrm{top}} \widehat{\mathbb{T}}$. -/
def zpowEquiv : Multiplicative ℤ ≃ₜ* PontryaginDual Circle :=
  { toMulEquiv := MulEquiv.ofBijective zpowMulHom bijective_zpowMulHom
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

@[simp, grind =]
theorem zpowEquiv_apply (m : Multiplicative ℤ) (z : Circle) :
    zpowEquiv m z = z ^ Multiplicative.toAdd m := by
  rfl

/-- Finitely supported integer-exponent monomial character
$z \mapsto \prod_{i \in \mathrm{supp}(e)} z_i^{e(i)}$ on an arbitrary product torus
$\iota \to \mathrm{Circle}$. -/
def piCircleMonomial {ι : Type*} (e : ι →₀ ℤ) : PontryaginDual (ι → Circle) where
  toFun z := e.prod fun i k ↦ z i ^ k
  map_one' := by simp only [Finsupp.prod, Pi.one_apply, one_zpow, Finset.prod_const_one]
  map_mul' z₁ z₂ := by simp only [Finsupp.prod, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  continuous_toFun := by
    classical
    simp only [Finsupp.prod]
    have hfin : ∀ s : Finset ι, Continuous fun z : ι → Circle ↦ ∏ i ∈ s, z i ^ e i := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((continuous_zpow (e a)).comp (continuous_apply a)).mul ih
    exact hfin e.support

theorem piCircleMonomial_def {ι : Type*} (e : ι →₀ ℤ) :
    (piCircleMonomial e : (ι → Circle) → Circle) = fun z ↦ e.prod fun i k ↦ z i ^ k := by
  rfl

@[simp, grind =]
theorem piCircleMonomial_apply {ι : Type*} (e : ι →₀ ℤ) (z : ι → Circle) :
    piCircleMonomial e z = e.prod fun i k ↦ z i ^ k := by
  rfl

@[simp]
theorem piCircleMonomial_zero {ι : Type*} : piCircleMonomial (0 : ι →₀ ℤ) = 1 := by ext z; simp

@[simp]
theorem piCircleMonomial_add {ι : Type*} (e₁ e₂ : ι →₀ ℤ) :
    piCircleMonomial (e₁ + e₂) = piCircleMonomial e₁ * piCircleMonomial e₂ := by
  refine PontryaginDual.ext fun z ↦ ?_
  rw [mul_apply, piCircleMonomial_apply, piCircleMonomial_apply, piCircleMonomial_apply]
  exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun i a b ↦ zpow_add (z i) a b)

theorem piCircleMonomial_single_apply {ι : Type*} (i : ι) (k : ℤ) (z : ι → Circle) :
    piCircleMonomial (Finsupp.single i k) z = z i ^ k := by
  simp [piCircleMonomial_apply]

/-- `PontryaginDual.piCircleMonomial` is injective for every index type $\iota$. -/
theorem piCircleMonomial_injective {ι : Type*} :
    Function.Injective (piCircleMonomial (ι := ι)) := by
  classical
  intro e₁ e₂ h
  ext i
  refine zpowHom_injective (PontryaginDual.ext fun w ↦ ?_)
  have heval := congrArg (fun χ : PontryaginDual (ι → Circle) ↦ χ (Function.update 1 i w)) h
  have hprod : ∀ e : ι →₀ ℤ, piCircleMonomial e (Function.update 1 i w) = w ^ e i := fun e ↦ by
    rw [piCircleMonomial_apply, Finsupp.prod]
    by_cases hi : i ∈ e.support
    · rw [← Finset.mul_prod_erase e.support _ hi, Function.update_self]
      have hrest : ∏ j ∈ e.support.erase i, Function.update (1 : ι → Circle) i w j ^ e j = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Pi.one_apply, one_zpow]
      rw [hrest, mul_one]
    · rw [Finsupp.notMem_support_iff.mp hi, zpow_zero]
      exact Finset.prod_eq_one fun j hj ↦ by
        have hji : j ≠ i := fun hjeq ↦ hi (by subst hjeq; exact hj)
        rw [Function.update_of_ne hji, Pi.one_apply, one_zpow]
  simpa [zpowHom_apply, hprod e₁, hprod e₂] using heval

/-- Every continuous character of an arbitrary product torus $\iota \to \mathrm{Circle}$ is a
finitely supported integer-exponent monomial (`PontryaginDual.piCircleMonomial`). -/
theorem surjective_piCircleMonomial {ι : Type*} :
    Function.Surjective (piCircleMonomial (ι := ι)) := by
  classical
  intro χ
  have hnhds : χ ⁻¹' Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : ι → Circle) :=
    (map_continuous χ).continuousAt.preimage_mem_nhds <|
      (Circle.isOpen_centeredArc (Real.pi / 2)).mem_nhds <| by
        rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]; simp [Real.pi_pos]
  rw [nhds_pi, Filter.mem_pi] at hnhds
  obtain ⟨F, hF_fin, t, ht_nhds, ht_sub⟩ := hnhds
  let S : Finset ι := hF_fin.toFinset
  have hkill : ∀ z : ι → Circle, (∀ i ∈ S, z i = 1) → χ z = 1 := fun z hz ↦ by
    refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun m _ ↦ ?_
    have hzm : z ^ m ∈ Set.pi F t := fun i hi ↦ by
      rw [Pi.pow_apply, hz i (hF_fin.mem_toFinset.mpr hi), one_pow]
      exact mem_of_mem_nhds (ht_nhds i)
    have hmem : χ (z ^ m) ∈ Circle.centeredArc (Real.pi / 2) := ht_sub hzm
    rwa [map_pow] at hmem
  let coordHom : ∀ i : ι, PontryaginDual Circle := fun i ↦
    { toFun := fun w ↦ χ (Function.update (1 : ι → Circle) i w)
      map_one' := by
        have h1 : Function.update (1 : ι → Circle) i 1 = 1 := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [h1, OneHomClass.map_one χ]
      map_mul' := fun w₁ w₂ ↦ by
        have hupd : Function.update (1 : ι → Circle) i (w₁ * w₂) =
            Function.update (1 : ι → Circle) i w₁ * Function.update (1 : ι → Circle) i w₂ := by
          ext j; by_cases hji : j = i <;> simp [hji]
        rw [hupd, MulHomClass.map_mul χ]
      continuous_toFun :=
        (map_continuous χ).comp
          ((continuous_const : Continuous fun _ : Circle ↦ (1 : ι → Circle)).update
            i continuous_id) }
  choose expOf hexpOf using fun i : ι ↦ surjective_zpowHom (coordHom i)
  let e : ι →₀ ℤ := ∑ i ∈ S, Finsupp.single i (expOf i)
  refine ⟨e, PontryaginDual.ext fun z ↦ ?_⟩
  let zS : ι → Circle := ∏ i ∈ S, Function.update (1 : ι → Circle) i (z i)
  let zR : ι → Circle := fun i ↦ if i ∈ S then 1 else z i
  have hprod_zS : ∀ j : ι, zS j = if j ∈ S then z j else 1 := fun j ↦ by
    simp only [zS, Finset.prod_apply]
    split_ifs with hj
    · rw [← Finset.mul_prod_erase S _ hj, Function.update_self]
      have h1 : ∏ k ∈ S.erase j, Function.update (1 : ι → Circle) k (z k) j = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          rw [Function.update_of_ne (Ne.symm (Finset.ne_of_mem_erase hk)), Pi.one_apply]
      rw [h1, mul_one]
    · exact Finset.prod_eq_one fun k hk ↦ by
        have hjk : j ≠ k := fun heq ↦ hj (by subst heq; exact hk)
        rw [Function.update_of_ne hjk, Pi.one_apply]
  have hdecomp : z = zS * zR := by
    ext j; rw [Pi.mul_apply, hprod_zS j]; by_cases hj : j ∈ S <;> simp [zR, hj]
  have hzR_one : χ zR = 1 := hkill zR fun i hi ↦ by simp [zR, hi]
  have hzS_eval : χ zS = ∏ i ∈ S, z i ^ expOf i := by
    rw [show χ zS = ∏ i ∈ S, χ (Function.update (1 : ι → Circle) i (z i)) from map_prod χ _ S]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change coordHom i (z i) = z i ^ expOf i
    rw [← hexpOf i, zpowHom_apply]
  have hmono_eval : piCircleMonomial e z = ∏ i ∈ S, z i ^ expOf i := by
    have he_map : piCircleMonomial e = ∏ i ∈ S, piCircleMonomial (Finsupp.single i (expOf i)) := by
      dsimp only [e]
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, piCircleMonomial_add, Finset.prod_insert ha, ih]
    rw [he_map]
    have hprod_apply : ∀ (T : Finset ι) (f : ι → PontryaginDual (ι → Circle)),
        (∏ i ∈ T, f i) z = ∏ i ∈ T, f i z := fun T f ↦ by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, mul_apply, Finset.prod_insert ha, ih]
    rw [hprod_apply]
    exact Finset.prod_congr rfl fun i _ ↦ piCircleMonomial_single_apply i (expOf i) z
  rw [hmono_eval, ← hzS_eval, hdecomp, MulHomClass.map_mul χ zS zR, hzR_one, mul_one]

private def piCircleMonomialMulHom (ι : Type*) :
    Multiplicative (ι →₀ ℤ) →* PontryaginDual (ι → Circle) where
  toFun m := piCircleMonomial (Multiplicative.toAdd m)
  map_one' := piCircleMonomial_zero
  map_mul' m₁ m₂ := piCircleMonomial_add (Multiplicative.toAdd m₁) (Multiplicative.toAdd m₂)

private theorem bijective_piCircleMonomialMulHom (ι : Type*) :
    Function.Bijective (piCircleMonomialMulHom ι) :=
  ⟨fun _ _ h ↦ Multiplicative.toAdd.injective (piCircleMonomial_injective h),
   fun χ ↦ let ⟨v, hv⟩ := surjective_piCircleMonomial χ; ⟨Multiplicative.ofAdd v, hv⟩⟩

/-- **Classification of the Pontryagin dual of an arbitrary product torus**
$\iota \to \mathrm{Circle}$: when `Multiplicative (ι →₀ ℤ)` carries the discrete topology,
`piCircleMonomial` induces a topological group isomorphism
$\mathrm{Multiplicative}\,(\iota \to_0 \mathbb{Z}) \simeq_{\mathrm{top}}
\widehat{\mathbb{T}^\iota}$. -/
def finsuppIntEquivPiCircle (ι : Type*)
    [TopologicalSpace (Multiplicative (ι →₀ ℤ))] [DiscreteTopology (Multiplicative (ι →₀ ℤ))] :
    Multiplicative (ι →₀ ℤ) ≃ₜ* PontryaginDual (ι → Circle) :=
  { toMulEquiv :=
      MulEquiv.ofBijective (piCircleMonomialMulHom ι) (bijective_piCircleMonomialMulHom ι)
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

@[simp, grind =]
theorem finsuppIntEquivPiCircle_apply {ι : Type*}
    [TopologicalSpace (Multiplicative (ι →₀ ℤ))] [DiscreteTopology (Multiplicative (ι →₀ ℤ))]
    (m : Multiplicative (ι →₀ ℤ)) (z : ι → Circle) :
    finsuppIntEquivPiCircle ι m z = (Multiplicative.toAdd m).prod fun i k ↦ z i ^ k := by
  rfl

/-! ### 5. Nontriviality and Separating Witnesses -/

/-- `PontryaginDual Circle` is nontrivial, witnessed by `zpowHom 0 ≠ zpowHom 1`. -/
instance nontrivial_pontryaginDual_circle : Nontrivial (PontryaginDual Circle) :=
  ⟨⟨zpowHom 0, zpowHom 1, fun h ↦ zero_ne_one (zpowHom_injective h)⟩⟩

/-- `[Nontrivial]` witness for `PontryaginDual (ι → Circle)` whenever `ι` is nonempty. -/
instance nontrivial_pontryaginDual_pi_circle {ι : Type*} [Nonempty ι] :
    Nontrivial (PontryaginDual (ι → Circle)) :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  ⟨⟨1, piCircleMonomial (Finsupp.single i₀ 1), fun h ↦ by
    have h0 : Finsupp.single i₀ (1 : ℤ) = 0 :=
      piCircleMonomial_injective (h.symm.trans piCircleMonomial_zero.symm)
    simpa using congrArg (fun f : ι →₀ ℤ ↦ f i₀) h0⟩⟩

/-- Concrete positive and negative separating witness for `zpowHom` at `-1 : Circle`:
`zpowHom 2 (-1) = 1` whereas `zpowHom 1 (-1) ≠ 1`. -/
theorem zpowHom_witness_neg_one :
    zpowHom 2 (-1 : Circle) = 1 ∧ zpowHom 1 (-1 : Circle) ≠ 1 := by
  refine ⟨by ext; norm_num, fun h ↦ ?_⟩
  rw [zpowHom_apply, zpow_one] at h
  have hval : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg (fun z : Circle ↦ (z : ℂ)) h
  norm_num at hval

end ProductTori

end PontryaginDual

end
