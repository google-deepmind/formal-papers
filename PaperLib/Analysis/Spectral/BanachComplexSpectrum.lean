module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.Normed.Lp.MapCLM
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Three-Term Banach Complexes, Taylor Spectrum, and Słodkowski's Lemma

Three-term topological/Banach cochain complexes $0 \to X_0 \xrightarrow{d^0} X_1
\xrightarrow{d^1} X_2 \to 0$, cohomology $H^0, H^1, H^2$, exactness, Fredholmness, closed range,
complex isomorphisms, Słodkowski spectra $\sigma^{\pi, n}, \sigma^{\delta, n}$, Taylor and
essential spectra, Taylor's stability theorem, and Słodkowski's lemma (standard Lean axioms).

## References

* Anar Dosi, *Taylor spectrum of a Banach module over the quantum plane*, arXiv:2412.04824
  (2024) (source licensed under CC BY 4.0).
-/

public section
open Filter Topology
namespace BanachComplex

section
section
variable (𝕜 X₀ X₁ X₂ : Type*) [Ring 𝕜] [AddCommGroup X₀] [Module 𝕜 X₀] [TopologicalSpace X₀]
  [AddCommGroup X₁] [Module 𝕜 X₁] [TopologicalSpace X₁]
  [AddCommGroup X₂] [Module 𝕜 X₂] [TopologicalSpace X₂]
/-- Three-term topological cochain complex $0 \to X_0 \xrightarrow{d^0} X_1
\xrightarrow{d^1} X_2 \to 0$ with $d^1 \circ d^0 = 0$. -/
@[ext] structure ThreeTermComplex where
  /-- First differential $d^0 : X_0 \to X_1$. -/ d0 : X₀ →L[𝕜] X₁
  /-- Second differential $d^1 : X_1 \to X_2$. -/ d1 : X₁ →L[𝕜] X₂
  /-- Cochain identity $d^1 \circ d^0 = 0$. -/ d1_comp_d0 : d1.comp d0 = 0
end

variable {Ω 𝕜 X₀ X₁ X₂ : Type*} [Ring 𝕜] [AddCommGroup X₀] [Module 𝕜 X₀] [TopologicalSpace X₀]
  [AddCommGroup X₁] [Module 𝕜 X₁] [TopologicalSpace X₁]
  [AddCommGroup X₂] [Module 𝕜 X₂] [TopologicalSpace X₂]

section
variable (K : ThreeTermComplex 𝕜 X₀ X₁ X₂)
@[simp] theorem ThreeTermComplex.d1_d0 (x : X₀) : K.d1 (K.d0 x) = 0 :=
  DFunLike.congr_fun K.d1_comp_d0 x

/-- The range of `d0` is contained in the kernel of `d1`. -/
theorem ThreeTermComplex.range_d0_le_ker_d1 :
    LinearMap.range K.d0.toLinearMap ≤ LinearMap.ker K.d1.toLinearMap :=
  fun _ ⟨x, hx⟩ ↦ hx ▸ K.d1_d0 x

/-- Zeroth cohomology $H^0(K) = \ker d^0$. -/
abbrev ThreeTermComplex.H0 : Type _ := LinearMap.ker K.d0.toLinearMap

/-- Coboundaries $\mathrm{ran}(d^0)$ inside $\ker d^1$. -/
abbrev ThreeTermComplex.H1Submodule : Submodule 𝕜 (LinearMap.ker K.d1.toLinearMap) :=
  (LinearMap.range K.d0.toLinearMap).comap (LinearMap.ker K.d1.toLinearMap).subtype

/-- First cohomology $H^1(K) = \ker d^1 / \mathrm{ran}(d^0)$. -/
abbrev ThreeTermComplex.H1 : Type _ := (LinearMap.ker K.d1.toLinearMap) ⧸ K.H1Submodule

/-- Second cohomology $H^2(K) = X_2 / \mathrm{ran}(d^1)$. -/
abbrev ThreeTermComplex.H2 : Type _ := X₂ ⧸ LinearMap.range K.d1.toLinearMap

theorem ThreeTermComplex.mem_h1Submodule_iff (x : LinearMap.ker K.d1.toLinearMap) :
    x ∈ K.H1Submodule ↔ (x : X₁) ∈ LinearMap.range K.d0.toLinearMap := Iff.rfl

theorem ThreeTermComplex.mk_h1_eq_zero_iff (x : LinearMap.ker K.d1.toLinearMap) :
    (Submodule.Quotient.mk x : K.H1) = 0 ↔ (x : X₁) ∈ LinearMap.range K.d0.toLinearMap :=
  Submodule.Quotient.mk_eq_zero _

/-- Vanishing of `H0` is equivalent to injectivity of `d0`. -/
theorem ThreeTermComplex.subsingleton_h0_iff_injective :
    Subsingleton K.H0 ↔ Function.Injective K.d0 :=
  Submodule.subsingleton_iff_eq_bot.trans LinearMap.ker_eq_bot

/-- Vanishing of `H1` is equivalent to $\mathrm{ran}(d^0) = \ker d^1$. -/
theorem ThreeTermComplex.subsingleton_h1_iff_range_eq_ker :
    Subsingleton K.H1 ↔ LinearMap.range K.d0.toLinearMap = LinearMap.ker K.d1.toLinearMap := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  exact ⟨fun h ↦ le_antisymm K.range_d0_le_ker_d1 fun y hy ↦ h (x := ⟨y, hy⟩) trivial,
    fun h ⟨y, hy⟩ _ ↦ show y ∈ LinearMap.range K.d0.toLinearMap from h ▸ hy⟩

/-- Vanishing of `H2` is equivalent to surjectivity of `d1`. -/
theorem ThreeTermComplex.subsingleton_h2_iff_surjective :
    Subsingleton K.H2 ↔ Function.Surjective K.d1 :=
  Submodule.Quotient.subsingleton_iff.trans LinearMap.range_eq_top

/-- Exactness of a three-term complex. -/
def ThreeTermComplex.IsExact : Prop := Function.Injective K.d0 ∧
  LinearMap.range K.d0.toLinearMap = LinearMap.ker K.d1.toLinearMap ∧ Function.Surjective K.d1

theorem ThreeTermComplex.isExact_def : K.IsExact ↔ Function.Injective K.d0 ∧
    LinearMap.range K.d0.toLinearMap = LinearMap.ker K.d1.toLinearMap ∧
      Function.Surjective K.d1 := Iff.rfl

/-- Exactness is equivalent to vanishing of all three cohomology spaces. -/
theorem ThreeTermComplex.isExact_iff_subsingleton_cohomology :
    K.IsExact ↔ Subsingleton K.H0 ∧ Subsingleton K.H1 ∧ Subsingleton K.H2 := by
  rw [isExact_def, K.subsingleton_h0_iff_injective, K.subsingleton_h1_iff_range_eq_ker,
    K.subsingleton_h2_iff_surjective]
end

variable {Y₀ Y₁ Y₂ : Type*} [AddCommGroup Y₀] [Module 𝕜 Y₀] [TopologicalSpace Y₀]
  [AddCommGroup Y₁] [Module 𝕜 Y₁] [TopologicalSpace Y₁]
  [AddCommGroup Y₂] [Module 𝕜 Y₂] [TopologicalSpace Y₂]

/-- A topological linear isomorphism between two three-term complexes. -/
@[ext] structure ThreeTermComplexIso
    (K : ThreeTermComplex 𝕜 X₀ X₁ X₂) (K' : ThreeTermComplex 𝕜 Y₀ Y₁ Y₂) where
  /-- Isomorphism in degree 0. -/ e0 : X₀ ≃L[𝕜] Y₀
  /-- Isomorphism in degree 1. -/ e1 : X₁ ≃L[𝕜] Y₁
  /-- Isomorphism in degree 2. -/ e2 : X₂ ≃L[𝕜] Y₂
  /-- Commutativity in degree 0. -/
  comm0 : (e1 : X₁ →L[𝕜] Y₁).comp K.d0 = K'.d0.comp (e0 : X₀ →L[𝕜] Y₀)
  /-- Commutativity in degree 1. -/
  comm1 : (e2 : X₂ →L[𝕜] Y₂).comp K.d1 = K'.d1.comp (e1 : X₁ →L[𝕜] Y₁)

namespace ThreeTermComplexIso
section
private def continuousQuotientEquiv (e : X₀ ≃L[𝕜] Y₀) (P : Submodule 𝕜 X₀) (Q : Submodule 𝕜 Y₀)
    (hmap : P.map (e : X₀ →ₗ[𝕜] Y₀) = Q) : (X₀ ⧸ P) ≃L[𝕜] (Y₀ ⧸ Q) :=
  let eLin := Submodule.Quotient.equiv P Q e.toLinearEquiv hmap
  { eLin with
    continuous_toFun := (Submodule.isQuotientMap_mkQ P).continuous_iff.mpr
      ((Submodule.continuous_mkQ Q).comp e.continuous)
    continuous_invFun := (Submodule.isQuotientMap_mkQ Q).continuous_iff.mpr <|
      (show (eLin.invFun ∘ ⇑Q.mkQ) = fun y ↦ P.mkQ (e.symm y) from funext fun y ↦ by
        change eLin.symm (Submodule.Quotient.mk y) = _; rw [Submodule.Quotient.equiv_symm]; rfl)
        ▸ (Submodule.continuous_mkQ P).comp e.symm.continuous }

private lemma continuousQuotientEquiv_mk (e : X₀ ≃L[𝕜] Y₀) (P : Submodule 𝕜 X₀)
    (Q : Submodule 𝕜 Y₀) (hmap : P.map (e : X₀ →ₗ[𝕜] Y₀) = Q) (x : X₀) :
    continuousQuotientEquiv e P Q hmap (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e x) := by
  change Submodule.Quotient.equiv P Q e.toLinearEquiv hmap (Submodule.Quotient.mk x) = _
  rw [Submodule.Quotient.equiv_apply]; rfl

private lemma ker_mem_map_of_comm (d : X₀ →L[𝕜] X₁) (d' : Y₀ →L[𝕜] Y₁) (eA : X₀ ≃L[𝕜] Y₀)
    (eB : X₁ ≃L[𝕜] Y₁) (hcomm : ∀ x, eB (d x) = d' (eA x)) (x : LinearMap.ker d.toLinearMap) :
    eA x.val ∈ LinearMap.ker d'.toLinearMap := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hcomm, show d x.val =
    0 from x.property, map_zero]

private lemma ker_mem_symm_of_comm (d : X₀ →L[𝕜] X₁) (d' : Y₀ →L[𝕜] Y₁) (eA : X₀ ≃L[𝕜] Y₀)
    (eB : X₁ ≃L[𝕜] Y₁) (hcomm : ∀ x, eB (d x) = d' (eA x)) (y : LinearMap.ker d'.toLinearMap) :
    eA.symm y.val ∈ LinearMap.ker d.toLinearMap := by
  apply eB.injective; change eB (d (eA.symm y.val)) = eB 0
  rw [hcomm, eA.apply_symm_apply, show d' y.val = 0 from y.property, map_zero]

private def equivKer (d : X₀ →L[𝕜] X₁) (d' : Y₀ →L[𝕜] Y₁) (eA : X₀ ≃L[𝕜] Y₀) (eB : X₁ ≃L[𝕜] Y₁)
    (hcomm : ∀ x, eB (d x) = d' (eA x)) :
    LinearMap.ker d.toLinearMap ≃L[𝕜] LinearMap.ker d'.toLinearMap where
  toFun x := ⟨eA x.val, ker_mem_map_of_comm d d' eA eB hcomm x⟩
  invFun y := ⟨eA.symm y.val, ker_mem_symm_of_comm d d' eA eB hcomm y⟩
  left_inv x := Subtype.ext (eA.symm_apply_apply x.val)
  right_inv y := Subtype.ext (eA.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (eA.map_add x.val y.val)
  map_smul' c x := Subtype.ext (eA.map_smul c x.val)
  continuous_toFun := (eA.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (eA.symm.continuous.comp continuous_subtypeVal).subtype_mk _

private lemma isClosed_range_of_comm (d : X₀ →L[𝕜] X₁) (d' : Y₀ →L[𝕜] Y₁) (eA : X₀ ≃L[𝕜] Y₀)
    (eB : X₁ ≃L[𝕜] Y₁) (hcomm : ∀ x, eB (d x) = d' (eA x)) :
    IsClosed (LinearMap.range d.toLinearMap : Set X₁) ↔
      IsClosed (LinearMap.range d'.toLinearMap : Set Y₁) := by
  suffices (eB : X₁ → Y₁) '' (LinearMap.range d.toLinearMap : Set X₁) =
      (LinearMap.range d'.toLinearMap : Set Y₁) from this ▸ eB.toHomeomorph.isClosed_image.symm
  ext y; simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨_, ⟨x, hx⟩, hy⟩ ↦ ⟨eA x, by rw [← hcomm, hx, hy]⟩,
    fun ⟨u, hu⟩ ↦ ⟨d (eA.symm u), ⟨eA.symm u, rfl⟩, by rw [hcomm, eA.apply_symm_apply, hu]⟩⟩
end

variable {K : ThreeTermComplex 𝕜 X₀ X₁ X₂} {K' : ThreeTermComplex 𝕜 Y₀ Y₁ Y₂}
@[simp] theorem comm0_apply (e : ThreeTermComplexIso K K') (x : X₀) :
    e.e1 (K.d0 x) = K'.d0 (e.e0 x) := DFunLike.congr_fun e.comm0 x

@[simp] theorem comm1_apply (e : ThreeTermComplexIso K K') (x : X₁) :
    e.e2 (K.d1 x) = K'.d1 (e.e1 x) := DFunLike.congr_fun e.comm1 x

/-- Identity isomorphism of a three-term complex. -/
def refl (K : ThreeTermComplex 𝕜 X₀ X₁ X₂) : ThreeTermComplexIso K K where
  e0 := .refl 𝕜 X₀; e1 := .refl 𝕜 X₁; e2 := .refl 𝕜 X₂
  comm0 := (by ext; rfl); comm1 := (by ext; rfl)

/-- Composition of complex isomorphisms. -/
def trans {Z₀ Z₁ Z₂ : Type*} [AddCommGroup Z₀] [Module 𝕜 Z₀] [TopologicalSpace Z₀]
    [AddCommGroup Z₁] [Module 𝕜 Z₁] [TopologicalSpace Z₁] [AddCommGroup Z₂] [Module 𝕜 Z₂]
    [TopologicalSpace Z₂] {K'' : ThreeTermComplex 𝕜 Z₀ Z₁ Z₂}
    (e : ThreeTermComplexIso K K') (f : ThreeTermComplexIso K' K'') :
    ThreeTermComplexIso K K'' where
  e0 := e.e0.trans f.e0; e1 := e.e1.trans f.e1; e2 := e.e2.trans f.e2
  comm0 := (by ext x; simp); comm1 := (by ext x; simp)

section
variable (e : ThreeTermComplexIso K K')
include e
/-- Inverse of a three-term complex isomorphism. -/
def symm : ThreeTermComplexIso K' K where
  e0 := e.e0.symm; e1 := e.e1.symm; e2 := e.e2.symm
  comm0 := (by ext y; apply e.e1.injective; simp)
  comm1 := (by ext y; apply e.e2.injective; simp)

/-- Induced continuous linear equivalence on `H0`. -/
def equivH0 : K.H0 ≃L[𝕜] K'.H0 := equivKer K.d0 K'.d0 e.e0 e.e1 e.comm0_apply

@[simp] theorem equivH0_apply (x : K.H0) : ((e.equivH0 x : K'.H0) : Y₀) = e.e0 (x : X₀) := (rfl)

/-- Induced continuous linear equivalence on `H1`. -/
def equivH1 : K.H1 ≃L[𝕜] K'.H1 :=
  continuousQuotientEquiv (equivKer K.d1 K'.d1 e.e1 e.e2 e.comm1_apply) K.H1Submodule
    K'.H1Submodule (by
      ext ⟨y, hy⟩; simp only [Submodule.mem_map, LinearMap.mem_range,
        ContinuousLinearMap.coe_coe, K.mem_h1Submodule_iff, K'.mem_h1Submodule_iff]
      refine ⟨fun ⟨_, ⟨u, hu⟩, h⟩ ↦ ⟨e.e0 u, by rw [← e.comm0_apply, hu]; exact congrArg (·.val) h⟩,
        fun ⟨v, hv⟩ ↦ ⟨⟨e.e1.symm y, ker_mem_symm_of_comm K.d1 K'.d1 e.e1 e.e2 e.comm1_apply
            ⟨y, hy⟩⟩, ⟨e.e0.symm v, e.e1.injective (by simp [hv])⟩,
          Subtype.ext (e.e1.apply_symm_apply y)⟩⟩)

@[simp] theorem equivH1_mk (x : LinearMap.ker K.d1.toLinearMap) :
    e.equivH1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨e.e1 x.val, by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← e.comm1_apply,
        show K.d1 x.val = 0 from x.property, map_zero]⟩ :=
  continuousQuotientEquiv_mk _ _ _ _ x

/-- Induced continuous linear equivalence on `H2`. -/
def equivH2 : K.H2 ≃L[𝕜] K'.H2 :=
  continuousQuotientEquiv e.e2 (LinearMap.range K.d1.toLinearMap)
    (LinearMap.range K'.d1.toLinearMap) (by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      exact ⟨fun ⟨_, ⟨x, hx⟩, hy⟩ ↦ ⟨e.e1 x, by rw [← e.comm1_apply, hx]; exact hy⟩,
        fun ⟨u, hu⟩ ↦ ⟨K.d1 (e.e1.symm u), ⟨e.e1.symm u, rfl⟩, by
          change e.e2 (K.d1 (e.e1.symm u)) = y; rw [e.comm1_apply, e.e1.apply_symm_apply, hu]⟩⟩)

@[simp] theorem equivH2_mk (x : X₂) :
    e.equivH2 (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e.e2 x) :=
  continuousQuotientEquiv_mk _ _ _ _ x

/-- Isomorphic complexes are simultaneously exact. -/
theorem isExact_iff : K.IsExact ↔ K'.IsExact :=
  (K.isExact_iff_subsingleton_cohomology.trans <| and_congr e.equivH0.toEquiv.subsingleton_congr
    (and_congr e.equivH1.toEquiv.subsingleton_congr e.equivH2.toEquiv.subsingleton_congr)).trans
    K'.isExact_iff_subsingleton_cohomology.symm

/-- Isomorphic complexes simultaneously have closed range in degree 0. -/
theorem isClosed_range_d0_iff : IsClosed (LinearMap.range K.d0.toLinearMap : Set X₁) ↔
    IsClosed (LinearMap.range K'.d0.toLinearMap : Set Y₁) :=
  isClosed_range_of_comm K.d0 K'.d0 e.e0 e.e1 e.comm0_apply

/-- Isomorphic complexes simultaneously have closed range in degree 1. -/
theorem isClosed_range_d1_iff : IsClosed (LinearMap.range K.d1.toLinearMap : Set X₂) ↔
    IsClosed (LinearMap.range K'.d1.toLinearMap : Set Y₂) :=
  isClosed_range_of_comm K.d1 K'.d1 e.e1 e.e2 e.comm1_apply
end
end ThreeTermComplexIso

section
section
variable (K : Ω → ThreeTermComplex 𝕜 X₀ X₁ X₂)
/-- The $n$-th cohomology support $\Sigma^n(K) = \{\omega : H^n(K(\omega)) \neq 0\}$. -/
def cohomologySupport : ℕ → Set Ω
  | 0 => {ω | Nontrivial (K ω).H0} | 1 => {ω | Nontrivial (K ω).H1}
  | 2 => {ω | Nontrivial (K ω).H2} | _ + 3 => ∅

@[simp] theorem cohomologySupport_zero :
    cohomologySupport K 0 = {ω | Nontrivial (K ω).H0} := (rfl)

@[simp] theorem cohomologySupport_one : cohomologySupport K 1 = {ω | Nontrivial (K ω).H1} := (rfl)

@[simp] theorem cohomologySupport_two : cohomologySupport K 2 = {ω | Nontrivial (K ω).H2} := (rfl)

@[simp] theorem cohomologySupport_of_two_lt {n : ℕ} (hn : 2 < n) :
    cohomologySupport K n = ∅ := by rcases n with _ | _ | _ | k <;> first | omega | rfl

/-- Słodkowski's lower spectrum $\sigma^{\pi, n}(K)$. -/
def slodkowskiPi : ℕ → Set Ω
  | 0 => {ω | Nontrivial (K ω).H0 ∨ ¬ IsClosed (LinearMap.range (K ω).d0.toLinearMap : Set X₁)}
  | 1 => {ω | Nontrivial (K ω).H0 ∨ Nontrivial (K ω).H1 ∨
      ¬ IsClosed (LinearMap.range (K ω).d1.toLinearMap : Set X₂)}
  | _ + 2 => {ω | ¬ (K ω).IsExact}

@[simp] theorem slodkowskiPi_zero : slodkowskiPi K 0 = {ω | Nontrivial (K ω).H0 ∨
    ¬ IsClosed (LinearMap.range (K ω).d0.toLinearMap : Set X₁)} := (rfl)

@[simp] theorem slodkowskiPi_one : slodkowskiPi K 1 = {ω | Nontrivial (K ω).H0 ∨
    Nontrivial (K ω).H1 ∨ ¬ IsClosed (LinearMap.range (K ω).d1.toLinearMap : Set X₂)} := (rfl)

@[simp] theorem slodkowskiPi_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    slodkowskiPi K n = {ω | ¬ (K ω).IsExact} := by rcases n with _ | _ | k <;> first | omega | rfl

/-- Słodkowski's upper spectrum $\sigma^{\delta, n}(K)$. -/
def slodkowskiDelta : ℕ → Set Ω
  | 0 => {ω | ¬ (K ω).IsExact} | 1 => {ω | Nontrivial (K ω).H1 ∨ Nontrivial (K ω).H2}
  | 2 => {ω | Nontrivial (K ω).H2} | _ + 3 => ∅

@[simp] theorem slodkowskiDelta_zero : slodkowskiDelta K 0 = {ω | ¬ (K ω).IsExact} := (rfl)

@[simp] theorem slodkowskiDelta_one :
    slodkowskiDelta K 1 = {ω | Nontrivial (K ω).H1 ∨ Nontrivial (K ω).H2} := (rfl)

@[simp] theorem slodkowskiDelta_two : slodkowskiDelta K 2 = {ω | Nontrivial (K ω).H2} := (rfl)

@[simp] theorem slodkowskiDelta_of_two_lt {n : ℕ} (hn : 2 < n) :
    slodkowskiDelta K n = ∅ := by rcases n with _ | _ | _ | k <;> first | omega | rfl

/-- The Taylor spectrum of a parametrized three-term complex: the locus of non-exactness. -/
def taylorSpectrum : Set Ω := {ω | ¬ (K ω).IsExact}

theorem taylorSpectrum_def : taylorSpectrum K = {ω | ¬ (K ω).IsExact} := (rfl)

@[simp] theorem mem_taylorSpectrum_iff (ω : Ω) : ω ∈ taylorSpectrum K ↔ ¬ (K ω).IsExact := Iff.rfl

/-- $\sigma_T(K) = \sigma^{\pi, 2}(K)$. -/
theorem taylorSpectrum_eq_slodkowskiPi_two : taylorSpectrum K = slodkowskiPi K 2 :=
  taylorSpectrum_def K ▸ (slodkowskiPi_of_two_le K le_rfl).symm

/-- $\sigma_T(K) = \sigma^{\delta, 0}(K)$. -/
theorem taylorSpectrum_eq_slodkowskiDelta_zero : taylorSpectrum K = slodkowskiDelta K 0 :=
  taylorSpectrum_def K ▸ (slodkowskiDelta_zero K).symm

/-- $\sigma_T(K) = \bigcup_n \Sigma^n(K)$. -/
theorem taylorSpectrum_eq_iUnion_cohomologySupport :
    taylorSpectrum K = ⋃ n : ℕ, cohomologySupport K n := by
  ext ω; simp only [mem_taylorSpectrum_iff, ThreeTermComplex.isExact_iff_subsingleton_cohomology,
    Set.mem_iUnion, not_and_or, not_subsingleton_iff_nontrivial]
  exact ⟨fun h ↦ by rcases h with h | h | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩], fun ⟨n, hn⟩ ↦ by
    rcases n with _ | _ | _ | k <;> [exact .inl hn; exact .inr (.inl hn);
      exact .inr (.inr hn); exact hn.elim]⟩

/-- Monotonicity of $\sigma^{\pi, n}(K)$ when $X_2$ is $T_1$. -/
theorem slodkowskiPi_mono [T1Space X₂] : Monotone (slodkowskiPi K) := by
  have h01 : slodkowskiPi K 0 ⊆ slodkowskiPi K 1 := fun ω h0 ↦ by
    by_contra h1; simp only [slodkowskiPi_one, Set.mem_ofPred_eq, not_or, not_not] at h1
    rcases h1 with ⟨hH0, hH1, _⟩; rw [not_nontrivial_iff_subsingleton] at hH0 hH1
    exact h0.elim (not_nontrivial_iff_subsingleton.mpr hH0) fun h ↦
      h ((K ω).subsingleton_h1_iff_range_eq_ker.mp hH1 ▸ (K ω).d1.isClosed_ker)
  have h12 : slodkowskiPi K 1 ⊆ slodkowskiPi K 2 := fun ω h1 hex ↦ by
    rcases (K ω).isExact_iff_subsingleton_cohomology.mp hex with ⟨h0, h1', h2⟩
    have hr : (LinearMap.range (K ω).d1.toLinearMap : Set X₂) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun y ↦ (K ω).subsingleton_h2_iff_surjective.mp h2 y
    rcases h1 with h | h | h <;> [exact (not_nontrivial_iff_subsingleton.mpr h0) h;
      exact (not_nontrivial_iff_subsingleton.mpr h1') h; exact h (hr ▸ isClosed_univ)]
  intro m n hmn; match m, n with
  | 0, 0 | 1, 1 | _ + 2, _ + 2 => exact .rfl
  | 0, 1 => exact h01 | 0, _ + 2 => exact h01.trans h12 | 1, _ + 2 => exact h12
  | _ + 1, 0 | _ + 2, 1 => omega

/-- Antitonicity of $\sigma^{\delta, n}(K)$. -/
theorem slodkowskiDelta_antitone : Antitone (slodkowskiDelta K) := by
  have h10 : slodkowskiDelta K 1 ⊆ slodkowskiDelta K 0 := fun ω hω hex ↦ by
    have ⟨_, h1, h2⟩ := (K ω).isExact_iff_subsingleton_cohomology.mp hex
    rcases hω with h | h <;> [exact (not_nontrivial_iff_subsingleton.mpr h1) h;
      exact (not_nontrivial_iff_subsingleton.mpr h2) h]
  intro m n hmn; match m, n with
  | 0, 0 | 1, 1 | 2, 2 => exact .rfl | 0, 1 => exact h10
  | 0, 2 => exact Set.Subset.trans (fun _ h ↦ Or.inr h) h10
  | 1, 2 => exact fun _ h ↦ Or.inr h | _, _ + 3 => exact Set.empty_subset _
  | _ + 1, 0 | _ + 2, 1 | _ + 3, 2 => omega

/-- Every cohomology support lies inside the Taylor spectrum. -/
theorem cohomologySupport_subset_taylorSpectrum (n : ℕ) :
    cohomologySupport K n ⊆ taylorSpectrum K :=
  (taylorSpectrum_eq_iUnion_cohomologySupport K).symm ▸ Set.subset_iUnion _ n

/-- Every Słodkowski $\delta$-spectrum lies inside the Taylor spectrum. -/
theorem slodkowskiDelta_subset_taylorSpectrum (n : ℕ) :
    slodkowskiDelta K n ⊆ taylorSpectrum K :=
  (taylorSpectrum_eq_slodkowskiDelta_zero K).symm ▸ slodkowskiDelta_antitone K (Nat.zero_le n)

/-- Every Słodkowski $\pi$-spectrum lies inside the Taylor spectrum when $X_2$ is $T_1$. -/
theorem slodkowskiPi_subset_taylorSpectrum [T1Space X₂] (n : ℕ) :
    slodkowskiPi K n ⊆ taylorSpectrum K := by
  rcases le_or_gt n 2 with hn | hn
  · exact (taylorSpectrum_eq_slodkowskiPi_two K).symm ▸ slodkowskiPi_mono K hn
  · rw [taylorSpectrum_def, slodkowskiPi_of_two_le K (by omega)]
end

section
variable {K : Ω → ThreeTermComplex 𝕜 X₀ X₁ X₂} {K' : Ω → ThreeTermComplex 𝕜 Y₀ Y₁ Y₂}
  (e : ∀ ω, ThreeTermComplexIso (K ω) (K' ω))
include e
/-- Invariance of cohomology supports under pointwise complex isomorphism. -/
theorem cohomologySupport_eq_of_iso (n : ℕ) : cohomologySupport K n = cohomologySupport K' n := by
  ext ω; rcases n with _ | _ | _ | k <;> [exact (e ω).equivH0.toEquiv.nontrivial_congr;
    exact (e ω).equivH1.toEquiv.nontrivial_congr;
    exact (e ω).equivH2.toEquiv.nontrivial_congr; rfl]

/-- Invariance of Słodkowski $\pi$-spectra under pointwise complex isomorphism. -/
theorem slodkowskiPi_eq_of_iso (n : ℕ) : slodkowskiPi K n = slodkowskiPi K' n := by
  ext ω; rcases n with _ | _ | k <;> [exact or_congr (e ω).equivH0.toEquiv.nontrivial_congr
      (not_congr (e ω).isClosed_range_d0_iff);
    exact or_congr (e ω).equivH0.toEquiv.nontrivial_congr
      (or_congr (e ω).equivH1.toEquiv.nontrivial_congr (not_congr (e ω).isClosed_range_d1_iff));
    exact not_congr (e ω).isExact_iff]

/-- Invariance of Słodkowski $\delta$-spectra under pointwise complex isomorphism. -/
theorem slodkowskiDelta_eq_of_iso (n : ℕ) : slodkowskiDelta K n = slodkowskiDelta K' n := by
  ext ω; rcases n with _ | _ | _ | k <;> [exact not_congr (e ω).isExact_iff;
    exact or_congr (e ω).equivH1.toEquiv.nontrivial_congr (e ω).equivH2.toEquiv.nontrivial_congr;
    exact (e ω).equivH2.toEquiv.nontrivial_congr; rfl]

/-- Invariance of the Taylor spectrum under pointwise complex isomorphism. -/
theorem taylorSpectrum_eq_of_iso : taylorSpectrum K = taylorSpectrum K' :=
  Set.ext fun ω ↦ not_congr (e ω).isExact_iff
end
end
end

section
section
variable {Ω 𝕜 X₀ X₁ X₂ Y₀ Y₁ Y₂ : Type*} [DivisionRing 𝕜]
  [AddCommGroup X₀] [Module 𝕜 X₀] [TopologicalSpace X₀] [AddCommGroup X₁] [Module 𝕜 X₁]
  [TopologicalSpace X₁] [AddCommGroup X₂] [Module 𝕜 X₂] [TopologicalSpace X₂]
  [AddCommGroup Y₀] [Module 𝕜 Y₀] [TopologicalSpace Y₀] [AddCommGroup Y₁] [Module 𝕜 Y₁]
  [TopologicalSpace Y₁] [AddCommGroup Y₂] [Module 𝕜 Y₂] [TopologicalSpace Y₂]
/-- A three-term complex is Fredholm if `H0`, `H1`, `H2` are finite dimensional. -/
def ThreeTermComplex.IsFredholmComplex (K : ThreeTermComplex 𝕜 X₀ X₁ X₂) : Prop :=
  FiniteDimensional 𝕜 K.H0 ∧ FiniteDimensional 𝕜 K.H1 ∧ FiniteDimensional 𝕜 K.H2

theorem ThreeTermComplex.isFredholmComplex_def (K : ThreeTermComplex 𝕜 X₀ X₁ X₂) :
    K.IsFredholmComplex ↔
      FiniteDimensional 𝕜 K.H0 ∧ FiniteDimensional 𝕜 K.H1 ∧ FiniteDimensional 𝕜 K.H2 := Iff.rfl

/-- Every exact three-term complex is Fredholm. -/
theorem ThreeTermComplex.IsExact.isFredholmComplex {K : ThreeTermComplex 𝕜 X₀ X₁ X₂}
    (h : K.IsExact) : K.IsFredholmComplex :=
  let ⟨_, _, _⟩ := K.isExact_iff_subsingleton_cohomology.mp h
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Isomorphic complexes over a division ring are simultaneously Fredholm. -/
theorem ThreeTermComplexIso.isFredholmComplex_iff {K : ThreeTermComplex 𝕜 X₀ X₁ X₂}
    {K' : ThreeTermComplex 𝕜 Y₀ Y₁ Y₂} (e : ThreeTermComplexIso K K') :
    K.IsFredholmComplex ↔ K'.IsFredholmComplex :=
  ⟨fun ⟨a, b, c⟩ ↦ ⟨a.equiv e.equivH0.toLinearEquiv, b.equiv e.equivH1.toLinearEquiv,
      c.equiv e.equivH2.toLinearEquiv⟩, fun ⟨a, b, c⟩ ↦ ⟨a.equiv e.equivH0.symm.toLinearEquiv,
      b.equiv e.equivH1.symm.toLinearEquiv, c.equiv e.equivH2.symm.toLinearEquiv⟩⟩

/-- The essential spectrum of a parametrized three-term complex: the non-Fredholm locus. -/
def essentialSpectrum (K : Ω → ThreeTermComplex 𝕜 X₀ X₁ X₂) : Set Ω :=
  {ω | ¬ (K ω).IsFredholmComplex}

theorem essentialSpectrum_def (K : Ω → ThreeTermComplex 𝕜 X₀ X₁ X₂) :
    essentialSpectrum K = {ω | ¬ (K ω).IsFredholmComplex} := (rfl)

@[simp] theorem mem_essentialSpectrum_iff (K : Ω → ThreeTermComplex 𝕜 X₀ X₁ X₂) (ω : Ω) :
    ω ∈ essentialSpectrum K ↔ ¬ (K ω).IsFredholmComplex := Iff.rfl

/-- $\sigma_{\mathrm{ess}}(K) \subseteq \sigma_T(K)$. -/
theorem essentialSpectrum_subset_taylorSpectrum (K : Ω → ThreeTermComplex 𝕜 X₀ X₁ X₂) :
    essentialSpectrum K ⊆ taylorSpectrum K := fun _ hω hex ↦ hω hex.isFredholmComplex

/-- Invariance of the essential spectrum under pointwise complex isomorphism. -/
theorem essentialSpectrum_eq_of_iso {K : Ω → ThreeTermComplex 𝕜 X₀ X₁ X₂}
    {K' : Ω → ThreeTermComplex 𝕜 Y₀ Y₁ Y₂} (e : ∀ ω, ThreeTermComplexIso (K ω) (K' ω)) :
    essentialSpectrum K = essentialSpectrum K' :=
  Set.ext fun ω ↦ not_congr (e ω).isFredholmComplex_iff
end

/-- For a Fredholm three-term Banach complex, both differentials have closed range. -/
theorem ThreeTermComplex.IsFredholmComplex.isClosed_range {𝕜 X₀ X₁ X₂ : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    [CompleteSpace X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂] [CompleteSpace X₂]
    {K : ThreeTermComplex 𝕜 X₀ X₁ X₂} (hK : K.IsFredholmComplex) :
    IsClosed (LinearMap.range K.d0.toLinearMap : Set X₁) ∧
      IsClosed (LinearMap.range K.d1.toLinearMap : Set X₂) := by
  obtain ⟨_, _, _⟩ := hK
  refine ⟨?_, ContinuousLinearMap.isClosed_range_of_finite_coker K.d1⟩
  let Z := LinearMap.ker K.d1.toLinearMap
  have : CompleteSpace Z := K.d1.isClosed_ker.completeSpace_coe
  let d0' : X₀ →L[𝕜] Z := K.d0.codRestrict Z K.d1_d0
  have hreq : LinearMap.range d0'.toLinearMap = K.H1Submodule := by
    ext ⟨y, _⟩; exact ⟨fun ⟨x, h⟩ ↦ ⟨x, congrArg (·.val) h⟩, fun ⟨x, h⟩ ↦ ⟨x, Subtype.ext h⟩⟩
  have : FiniteDimensional 𝕜 (Z ⧸ LinearMap.range d0'.toLinearMap) :=
    (Submodule.quotEquivOfEq _ _ hreq).symm.finiteDimensional
  have him : Subtype.val '' (LinearMap.range d0'.toLinearMap : Set Z) =
      (LinearMap.range K.d0.toLinearMap : Set X₁) := Set.ext fun y ↦
    ⟨fun ⟨_, ⟨x, h⟩, hy⟩ ↦ ⟨x, hy ▸ congrArg (·.val) h⟩,
      fun ⟨x, h⟩ ↦ ⟨⟨K.d0 x, K.d1_d0 x⟩, ⟨x, rfl⟩, h⟩⟩
  exact him ▸ K.d1.isClosed_ker.isClosedEmbedding_subtypeVal.isClosedMap _
    d0'.isClosed_range_of_finite_coker
end

section
variable {Ω 𝕜 X₀ X₁ X₂ : Type*} [TopologicalSpace Ω] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂] [CompleteSpace X₂]

/-- **Taylor's Exactness Stability Theorem**: for a norm-continuous family of three-term Banach
complexes, the locus of exact parameters is open. -/
theorem isOpen_isExact_of_continuous (K : Ω → ThreeTermComplex 𝕜 X₀ X₁ X₂)
    (hd0 : Continuous fun ω ↦ (K ω).d0) (hd1 : Continuous fun ω ↦ (K ω).d1) :
    IsOpen {ω | (K ω).IsExact} := by
  rw [isOpen_iff_mem_nhds]; intro ω₀ hω₀
  let d₀ := (K ω₀).d0; let d₁ := (K ω₀).d1; let Z₀ := LinearMap.ker d₁.toLinearMap
  have : CompleteSpace Z₀ := d₁.isClosed_ker.completeSpace_coe
  let d₀' : X₀ →L[𝕜] Z₀ := d₀.codRestrict Z₀ (K ω₀).d1_d0
  obtain ⟨C₀, hC₀, hpre₀⟩ := d₀'.exists_preimage_norm_le fun ⟨y, hy⟩ ↦
    (show y ∈ LinearMap.range d₀.toLinearMap from hω₀.2.1.symm ▸ hy).elim fun x hx ↦
      ⟨x, Subtype.ext hx⟩
  obtain ⟨C₁, hC₁, hpre₁⟩ := d₁.exists_preimage_norm_le hω₀.2.2
  have h0_nhds : ∀ᶠ ω in 𝓝 ω₀, ‖(K ω).d0 - d₀‖ < 1 / (5 * C₀) := ((hd0.sub continuous_const).norm
    |>.tendsto ω₀).eventually (gt_mem_nhds (by simpa [d₀] using by positivity))
  have h1_nhds : ∀ᶠ ω in 𝓝 ω₀, ‖(K ω).d1 - d₁‖ < 1 / (4 * C₁) := ((hd1.sub continuous_const).norm
    |>.tendsto ω₀).eventually (gt_mem_nhds (by simpa [d₁] using by positivity))
  filter_upwards [h0_nhds, h1_nhds] with ω hδ₀ hδ₁
  let d₀ω := (K ω).d0; let d₁ω := (K ω).d1
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_,
    le_antisymm (K ω).range_d0_le_ker_d1 fun v hv ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨u, hu, hux⟩ := hpre₀ (d₀' x); rw [hω₀.1 (congrArg (·.val) hu)] at hux
    have hnorm : ‖d₀ x‖ ≤ ‖d₀ω - d₀‖ * ‖x‖ := by
      rw [show d₀ x = -(d₀ω - d₀) x by simp [d₀ω, hx], norm_neg]; exact (d₀ω - d₀).le_opNorm x
    have : ‖x‖ ≤ 1 / 5 * ‖x‖ := (hux.trans (mul_le_mul_of_nonneg_left (hnorm.trans
      (mul_le_mul_of_nonneg_right hδ₀.le (norm_nonneg _))) hC₀.le)).trans_eq (by field_simp)
    exact norm_eq_zero.mp (by linarith [norm_nonneg x])
  · obtain ⟨u, hu, -⟩ := (d₀ω.codRestrict _ (K ω).d1_d0).exists_preimage_norm_le_of_approx
      (r := 1 / 2) (C := 5 / 4 * C₀) (by norm_num) (fun z ↦ by
      have hdz : ‖d₁ z.val‖ ≤ ‖d₁ω - d₁‖ * ‖z‖ := by
        simpa [sub_apply, LinearMap.mem_ker.mp z.property] using (d₁ω - d₁).le_opNorm z.val
      obtain ⟨w, hw, hwn⟩ := hpre₁ (d₁ z.val)
      have hwbd : ‖w‖ ≤ 1 / 4 * ‖z‖ := (hwn.trans (mul_le_mul_of_nonneg_left (hdz.trans
        (mul_le_mul_of_nonneg_right hδ₁.le (norm_nonneg _))) hC₁.le)).trans_eq (by field_simp)
      obtain ⟨u, hu, hun⟩ := hpre₀ ⟨z.val - w, by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hw, sub_self]⟩
      have hubd : ‖u‖ ≤ 5 / 4 * C₀ * ‖z‖ := (hun.trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (Submodule.norm_coe z).le hwbd)) hC₀.le)).trans_eq
        (by ring)
      have hle : ‖d₀ω u - z.val‖ ≤ 1 / 2 * ‖z‖ := by
        rw [show d₀ω u - z.val = (d₀ω - d₀) u - w by
          simp [d₀ω, show d₀ u = z.val - w from congrArg (·.val) hu]; abel]
        exact (norm_sub_le _ _).trans ((add_le_add (((d₀ω - d₀).le_opNorm u).trans
          (mul_le_mul hδ₀.le hubd (norm_nonneg _) (by positivity))) hwbd).trans_eq
          (by field_simp; ring))
      exact ⟨u, by rwa [Subtype.dist_eq, dist_eq_norm], hubd⟩) ⟨v, hv⟩
    exact ⟨u, congrArg (·.val) hu⟩
  · refine (d₁ω.exists_preimage_norm_le_of_approx (r := 1 / 2) (C := C₁) (by norm_num)
      (fun z ↦ ?_) y).elim fun x h ↦ ⟨x, h.1⟩
    obtain ⟨x, hx, hxz⟩ := hpre₁ z
    exact ⟨x, by rw [dist_eq_norm, show d₁ω x - z = (d₁ω - d₁) x by simp [d₁ω, hx]]; exact
      ((d₁ω - d₁).le_opNorm x).trans ((mul_le_mul hδ₁.le hxz (norm_nonneg _)
        (by positivity)).trans (by field_simp; linarith [norm_nonneg z])), hxz⟩

/-- For a norm-continuous family of three-term Banach complexes, the Taylor spectrum is closed. -/
theorem isClosed_taylorSpectrum_of_continuous (K : Ω → ThreeTermComplex 𝕜 X₀ X₁ X₂)
    (hd0 : Continuous fun ω ↦ (K ω).d0) (hd1 : Continuous fun ω ↦ (K ω).d1) :
    IsClosed (taylorSpectrum K) := (isOpen_isExact_of_continuous K hd0 hd1).isClosed_compl
end

section
noncomputable section

section
section
variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- Closed subspace $c_0(\mathbb{N}, E) \subseteq \ell^\infty(\mathbb{N}, E)$. -/
def c0Submodule : Submodule 𝕜 (lp (fun _ : ℕ ↦ E) ⊤) where
  carrier := {f | Tendsto (fun n ↦ f n) atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds; add_mem' hf hg := by simpa using hf.add hg
  smul_mem' c _ hf := by simpa using hf.const_smul c

/-- `c0Submodule` is closed inside $\ell^\infty(\mathbb{N}, E)$. -/
theorem isClosed_c0Submodule : IsClosed (c0Submodule 𝕜 E : Set (lp (fun _ : ℕ ↦ E) ⊤)) := by
  rw [← closure_subset_iff_isClosed]; intro f hf
  rw [SetLike.mem_coe]; change Tendsto (fun n ↦ f n) atTop (𝓝 0); rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (show Tendsto _ _ _ from hg) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_zero_right]
  exact (norm_le_norm_sub_add (f n) (g n)).trans_lt ((add_lt_add
    (by simpa [FunLike.coe_sub] using (lp.norm_apply_le_norm ENNReal.top_ne_zero
      (f - g) n).trans_lt (dist_eq_norm f g ▸ hfg))
    (by simpa [dist_zero_right] using hN n hn)).trans_eq (add_halves ε))
end

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
@[simp] theorem mem_c0Submodule_iff (f : lp (fun _ : ℕ ↦ E) ⊤) :
    f ∈ c0Submodule 𝕜 E ↔ Tendsto (fun n ↦ f n) atTop (𝓝 0) := Iff.rfl

/-- `lp.ampliation ℕ ⊤ L` preserves `c0Submodule`. -/
theorem ampliation_maps_c0 (L : E →L[𝕜] F) {f : lp (fun _ : ℕ ↦ E) ⊤}
    (hf : f ∈ c0Submodule 𝕜 E) : lp.ampliation ℕ ⊤ L f ∈ c0Submodule 𝕜 F := by
  simpa only [mem_c0Submodule_iff, lp.ampliation_apply_apply, Function.comp_def, ← map_zero L] using
    (L.continuous.tendsto 0).comp ((mem_c0Submodule_iff f).mp hf)

/-- Induced bounded linear map on $\ell^\infty / c_0$. -/
def lpQuotMap (L : E →L[𝕜] F) : (lp (fun _ : ℕ ↦ E) ⊤ ⧸ c0Submodule 𝕜 E) →L[𝕜]
    (lp (fun _ : ℕ ↦ F) ⊤ ⧸ c0Submodule 𝕜 F) :=
  LinearMap.mkContinuous ((c0Submodule 𝕜 E).liftQ ((c0Submodule 𝕜 F).mkQ.comp
      (lp.ampliation ℕ ⊤ L).toLinearMap) fun _ hf ↦
        (Submodule.Quotient.mk_eq_zero _).mpr (ampliation_maps_c0 L hf))
    ‖L‖ (fun x ↦ le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨f, rfl, hf⟩ :=
        Submodule.Quotient.norm_mk_lt x (ε := ε / (‖L‖ + 1)) (div_pos hε (by positivity))
      have h1 := (Submodule.Quotient.norm_mk_le (c0Submodule 𝕜 F)
          (lp.ampliation ℕ ⊤ L f)).trans
        (((lp.ampliation ℕ ⊤ L).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right (lp.norm_ampliation_le L) (norm_nonneg f)))
      change ‖(Submodule.Quotient.mk (lp.ampliation ℕ ⊤ L f) : _ ⧸ c0Submodule 𝕜 F)‖ ≤ _
      nlinarith [mul_le_mul_of_nonneg_left hf.le (norm_nonneg L),
        div_nonneg hε.le (by positivity : 0 ≤ ‖L‖ + 1),
        mul_div_cancel₀ ε (by positivity : ‖L‖ + 1 ≠ 0)])

@[simp] theorem lpQuotMap_mk (L : E →L[𝕜] F) (f : lp (fun _ : ℕ ↦ E) ⊤) :
    lpQuotMap L (Submodule.Quotient.mk f) = Submodule.Quotient.mk (lp.ampliation ℕ ⊤ L f) := (rfl)

private lemma lpQuotMap_ext {L₁ L₂ : (lp (fun _ : ℕ ↦ E) ⊤ ⧸ c0Submodule 𝕜 E) →L[𝕜]
    (lp (fun _ : ℕ ↦ F) ⊤ ⧸ c0Submodule 𝕜 F)}
    (h : ∀ f, L₁ (Submodule.Quotient.mk f) = L₂ (Submodule.Quotient.mk f)) : L₁ = L₂ :=
  ContinuousLinearMap.ext fun x ↦ let ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ x; hf ▸ h f

/-- Functoriality of `lpQuotMap` under composition. -/
theorem lpQuotMap_comp (L₂ : F →L[𝕜] G) (L₁ : E →L[𝕜] F) :
    lpQuotMap (L₂.comp L₁) = (lpQuotMap L₂).comp (lpQuotMap L₁) :=
  lpQuotMap_ext fun f ↦ by simp [lp.ampliation_comp]

@[simp] theorem lpQuotMap_id : lpQuotMap (ContinuousLinearMap.id 𝕜 E) =
    ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ E) ⊤ ⧸ c0Submodule 𝕜 E) :=
  lpQuotMap_ext fun f ↦ by simp [lp.ampliation_id]

@[simp] theorem lpQuotMap_smul (c : 𝕜) (L : E →L[𝕜] F) : lpQuotMap (c • L) = c • lpQuotMap L :=
  lpQuotMap_ext fun f ↦ by simp [← Submodule.Quotient.mk_smul]

@[simp] theorem lpQuotMap_sub (L₁ L₂ : E →L[𝕜] F) :
    lpQuotMap (L₁ - L₂) = lpQuotMap L₁ - lpQuotMap L₂ :=
  lpQuotMap_ext fun f ↦ by simp [← Submodule.Quotient.mk_sub]
end

section
/-- Separated normed additive commutative group structure on `ℓ^∞(ℕ, E) / c₀(ℕ, E)`. -/
local instance instBanachComplexLpQuotC0 {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    NormedAddCommGroup (lp (fun _ : ℕ ↦ E) ⊤ ⧸ c0Submodule 𝕜 E) :=
  NormedAddCommGroup.ofSeparation fun x hx ↦ @eq_of_dist_eq_zero _
    (Submodule.Quotient.normedAddCommGroup (c0Submodule 𝕜 E)
      (hS := isClosed_c0Submodule 𝕜 E)).toMetricSpace x 0 (by simpa [dist_zero_right] using hx)

section
variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A non-surjective operator admits unit codomain functionals vanishing in norm along `T`. -/
theorem exists_unit_dual_tendsto_zero_comp [IsRCLikeNormedField 𝕜]
    (T : X →L[𝕜] Y) (hsurj : ¬ Function.Surjective T) :
    ∃ φ : ℕ → StrongDual 𝕜 Y, (∀ n, ‖φ n‖ = 1) ∧
      Tendsto (fun n ↦ ‖(φ n).comp T‖) atTop (𝓝 0) := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  choose g hg using fun n : ℕ ↦ show ∃ g : StrongDual 𝕜 Y, ((n + 1 : ℝ)) * ‖g.comp T‖ < ‖g‖ by
    by_contra hle; push Not at hle
    exact hsurj (T.surjective_of_norm_le_norm_comp (K := ⟨(n : ℝ) + 1, by positivity⟩) hle)
  have hgpos n : 0 < ‖g n‖ := lt_of_le_of_lt (by positivity) (hg n)
  refine ⟨fun n ↦ ((‖g n‖⁻¹ : ℝ) : 𝕜) • g n,
    fun n ↦ by simp [norm_smul, inv_mul_cancel₀ (hgpos n).ne'],
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))⟩
  rw [ContinuousLinearMap.smul_comp, norm_smul, RCLike.norm_ofReal,
    abs_of_pos (inv_pos.mpr (hgpos n)), inv_mul_eq_div, div_le_div_iff₀ (hgpos n) (by positivity)]
  nlinarith [hg n]

/-- An approximate joint eigenvector sequence in the dual yields $\mu \in \sigma(B)$ with
$\mathrm{ran}(T) + \mathrm{ran}(\mu I - B) \neq Y$. -/
theorem mem_spectrum_and_not_surjective_add_of_dual_approx [CompleteSpace Y]
    (T : X →L[𝕜] Y) (B : Y →L[𝕜] Y) (μ : 𝕜) (χ : ℕ → StrongDual 𝕜 Y)
    (hnorm : ∀ n, ‖χ n‖ = 1) (hT : Tendsto (fun n ↦ ‖(χ n).comp T‖) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ ‖(χ n).comp B - μ • χ n‖) atTop (𝓝 0)) :
    μ ∈ spectrum 𝕜 B ∧ LinearMap.range T.toLinearMap ⊔
        LinearMap.range ((μ • 1 - B) : Y →L[𝕜] Y).toLinearMap ≠ ⊤ := by
  have hnot_top : LinearMap.range T.toLinearMap ⊔
      LinearMap.range ((μ • 1 - B) : Y →L[𝕜] Y).toLinearMap ≠ ⊤ := fun htop ↦ by
    obtain ⟨C, hC, hpre⟩ := (T.coprod (μ • 1 - B)).exists_preimage_norm_le <|
      LinearMap.range_eq_top.mp <| by simpa [LinearMap.range_coprod] using htop
    have hbound (k : ℕ) : 1 ≤ C * (‖(χ k).comp T‖ + ‖(χ k).comp B - μ • χ k‖) := by
      rw [← hnorm k]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      obtain ⟨⟨x, w⟩, hxw, hxw_norm⟩ := hpre y
      have hx := ((χ k).comp T).le_opNorm x |>.trans <|
        mul_le_mul_of_nonneg_left ((le_max_left ‖x‖ ‖w‖).trans hxw_norm) (norm_nonneg _)
      have hw := ((χ k).comp B - μ • χ k).le_opNorm w |>.trans <|
        mul_le_mul_of_nonneg_left ((le_max_right ‖x‖ ‖w‖).trans hxw_norm) (norm_nonneg _)
      rw [show χ k y = (χ k).comp T x - ((χ k).comp B - μ • χ k) w by rw [← hxw]; simp; abel]
      exact (norm_sub_le _ _).trans ((add_le_add hx hw).trans_eq (by ring))
    exact absurd (ge_of_tendsto (by simpa using tendsto_const_nhds.mul (hT.add hB))
      (Eventually.of_forall hbound)) (by norm_num)
  refine ⟨?_, hnot_top⟩; rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hu
  exact hnot_top <| eq_top_iff.mpr fun y _ ↦ Submodule.mem_sup_right <|
    LinearMap.range_eq_top.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2 ▸
      Submodule.mem_top
end

private lemma frontier_spectrum_nonempty_of_nonempty {𝕜 A : Type*} [RCLike 𝕜] [ProperSpace 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a : A}
    (ha : (spectrum 𝕜 a).Nonempty) : (frontier (spectrum 𝕜 a)).Nonempty := by
  obtain ⟨μ, hμ, hrad⟩ := exists_eNorm_spectrum_eq_spectralRadius_of_nonempty ha
  have hout {z : 𝕜} (hz : ‖μ‖ < ‖z‖) : z ∉ spectrum 𝕜 a := fun h ↦ (spectrum.mem_iff.mp h)
    (spectrum.mem_resolventSet_iff.mp <| spectrum.mem_resolventSet_of_spectralRadius_lt <|
      hrad ▸ ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hz))
  rw [frontier_eq_closure_inter_closure]
  refine ⟨μ, subset_closure hμ, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  rcases eq_or_ne μ 0 with rfl | hμ0
  · exact ⟨((ε / 2 : ℝ) : 𝕜),
      hout (by simpa [RCLike.norm_ofReal, abs_of_pos hε] using half_pos hε),
      by simpa [dist_zero_right, RCLike.norm_ofReal, abs_of_pos hε] using half_lt_self hε⟩
  · have hμpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0; let r := ε / (2 * ‖μ‖)
    refine ⟨((1 + r : ℝ) : 𝕜) • μ, hout ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
      nlinarith [div_mul_cancel₀ ε (by positivity : 2 * ‖μ‖ ≠ 0)]
    · rw [dist_comm, dist_eq_norm, show ((1 + r : ℝ) : 𝕜) • μ - μ = ((r : ℝ) : 𝕜) • μ by
          push_cast; rw [add_smul, one_smul, add_sub_cancel_left], norm_smul,
        RCLike.norm_ofReal, abs_of_pos (by positivity)]
      dsimp [r]; rw [div_mul_eq_mul_div, mul_div_mul_right ε 2 hμpos.ne']; exact half_lt_self hε

private lemma extract_unit_dual_of_lp_quot {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) (B : Y →L[ℂ] Y) (μ : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (z : lp (fun _ : ℕ ↦ StrongDual ℂ Y) ⊤ ⧸ c0Submodule ℂ (StrongDual ℂ Y))
    (hznorm : ‖z‖ = 1) (hzT : lpQuotMap (ContinuousLinearMap.precomp ℂ T) z = 0)
    (hzB : ‖lpQuotMap (ContinuousLinearMap.precomp ℂ B) z - μ • z‖ < δ) :
    ∃ χ : StrongDual ℂ Y, ‖χ‖ = 1 ∧ ‖χ.comp T‖ < 2 * δ ∧ ‖χ.comp B - μ • χ‖ < 4 * δ := by
  let Q := lp (fun _ : ℕ ↦ StrongDual ℂ Y) ⊤ ⧸ c0Submodule ℂ (StrongDual ℂ Y)
  let Tstar : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X := .precomp ℂ T
  let Bstar : StrongDual ℂ Y →L[ℂ] StrongDual ℂ Y := .precomp ℂ B
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (c0Submodule ℂ (StrongDual ℂ Y)) z
  let r := lp.ampliation ℕ ⊤ Bstar f - μ • f; let rq : Q := Submodule.Quotient.mk r
  have hmk : ‖rq‖ < δ := by
    simpa [rq, r, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul] using hzB
  obtain ⟨m, hm_eq, hm_norm⟩ := Submodule.Quotient.norm_mk_lt rq (ε := δ - ‖rq‖) (by linarith)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ((mem_c0Submodule_iff _).mp <|
    (Submodule.Quotient.mk_eq_zero _).mp (lpQuotMap_mk Tstar f ▸ hzT)) δ hδ
  have hrm : (Submodule.Quotient.mk (r - m) : Q) = 0 := by
    rw [Submodule.Quotient.mk_sub, hm_eq, sub_self]
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ((mem_c0Submodule_iff _).mp <|
    (Submodule.Quotient.mk_eq_zero _).mp hrm) δ hδ
  have htail : ∃ n ≥ max N₁ N₂, 1 / 2 < ‖f n‖ := by
    by_contra hnone; push Not at hnone; let N := max N₁ N₂
    have hgbd n : ‖if n < N then (0 : StrongDual ℂ Y) else f n‖ ≤ 1 / 2 := by
      split_ifs with hn <;> [simp; exact hnone n (not_lt.mp hn)]
    let ft : lp (fun _ : ℕ ↦ StrongDual ℂ Y) ⊤ :=
      ⟨_, memℓp_infty ⟨1 / 2, by rintro _ ⟨n, rfl⟩; exact hgbd n⟩⟩
    have hq : (Submodule.Quotient.mk ft : Q) = Submodule.Quotient.mk f :=
      (Submodule.Quotient.eq _).mpr <| (mem_c0Submodule_iff _).mpr <|
        tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
          change (if n < N then (0 : StrongDual ℂ Y) else f n) - f n = 0; simp [not_lt.mpr hn]
    have hmk' := Submodule.Quotient.norm_mk_le (c0Submodule ℂ (StrongDual ℂ Y)) ft
    rw [hq, hznorm] at hmk'; linarith [lp.norm_le_of_forall_le (f := ft) (by norm_num) hgbd]
  obtain ⟨n, hn, hfn⟩ := htail; have hfpos : 0 < ‖f n‖ := by linarith
  have hinv_norm : ‖((‖f n‖⁻¹ : ℝ) : ℂ)‖ = ‖f n‖⁻¹ := by simp
  refine ⟨((‖f n‖⁻¹ : ℝ) : ℂ) • f n,
    by rw [norm_smul, hinv_norm, inv_mul_cancel₀ hfpos.ne'], ?_, ?_⟩
  · have h1 : ‖(f n).comp T‖ < δ := by
      simpa [Tstar, lp.ampliation_apply_apply, dist_zero_right] using
        hN₁ n ((le_max_left _ _).trans hn)
    rw [ContinuousLinearMap.smul_comp, norm_smul, hinv_norm, inv_mul_eq_div, div_lt_iff₀ hfpos]
    nlinarith
  · have h2 := dist_zero_right ((r - m) n) ▸ hN₂ n ((le_max_right _ _).trans hn)
    have hres_n : ‖(f n).comp B - μ • f n‖ < 2 * δ := ((show (f n).comp B - μ • f n =
      m n + (r - m) n by
        have hrn : r n = (f n).comp B - μ • f n := by
          simp [r, Bstar, lp.ampliation_apply_apply]
        rw [← hrn]; change r n = (m + (r - m)) n; rw [add_sub_cancel]) ▸
      norm_add_le _ _).trans_lt (by linarith [lp.norm_apply_le_norm ENNReal.top_ne_zero m n])
    rw [show (((‖f n‖⁻¹ : ℝ) : ℂ) • f n).comp B - μ • (((‖f n‖⁻¹ : ℝ) : ℂ) • f n) =
        ((‖f n‖⁻¹ : ℝ) : ℂ) • ((f n).comp B - μ • f n) by ext x; simp; ring,
      norm_smul, hinv_norm, inv_mul_eq_div, div_lt_iff₀ hfpos]; nlinarith

/-- **Słodkowski's Lemma**: For bounded operators $T : X \to Y$, $A : X \to X$, $B : Y \to Y$
between complex Banach spaces satisfying $T A = B T$, if $T$ is not surjective then there
exists $\mu \in \sigma(B)$ such that $\mathrm{ran}(T) + \mathrm{ran}(\mu I - B) \neq Y$. -/
theorem exists_mem_spectrum_not_surjective_add {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (T : X →L[ℂ] Y) (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (hcomm : T.comp A = B.comp T) (hsurj : ¬ Function.Surjective T) :
    ∃ μ ∈ spectrum ℂ B, LinearMap.range T.toLinearMap ⊔
        LinearMap.range ((μ • 1 - B) : Y →L[ℂ] Y).toLinearMap ≠ ⊤ := by
  let DX := StrongDual ℂ X; let DY := StrongDual ℂ Y
  let Tstar : DY →L[ℂ] DX := .precomp ℂ T; let Bstar : DY →L[ℂ] DY := .precomp ℂ B
  let Astar : DX →L[ℂ] DX := .precomp ℂ A
  let Ttil := lpQuotMap Tstar; let Btil := lpQuotMap Bstar
  have hcomm_til : (lpQuotMap Astar).comp Ttil = Ttil.comp Btil := by
    simp only [Ttil, Btil, ← lpQuotMap_comp]; congr 1
    ext ψ x; exact congrArg ψ (DFunLike.congr_fun hcomm x)
  let Z := LinearMap.ker Ttil.toLinearMap
  have : CompleteSpace Z := Ttil.isClosed_ker.completeSpace_coe
  let BZ : Z →L[ℂ] Z := (Btil.comp Z.subtypeL).codRestrict Z fun z ↦ by
    have hz : Ttil z.val = 0 := z.property; change (Ttil.comp Btil) z.val = 0
    rw [← hcomm_til, ContinuousLinearMap.comp_apply, hz, map_zero]
  obtain ⟨φ, hφ_norm, hφ_lim⟩ := exists_unit_dual_tendsto_zero_comp T hsurj
  let z₀ : lp (fun _ : ℕ ↦ DY) ⊤ ⧸ c0Submodule ℂ DY :=
    Submodule.Quotient.mk ⟨φ, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact (hφ_norm n).le⟩⟩
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ one_ne_zero <| tendsto_nhds_unique
    (show Tendsto (fun n ↦ ‖φ n‖) atTop (𝓝 1) by simp [hφ_norm])
    (tendsto_zero_iff_norm_tendsto_zero.mp <| by
      simpa [z₀, Submodule.Quotient.mk_eq_zero, mem_c0Submodule_iff] using h0)
  have : Nontrivial Z := ⟨⟨⟨z₀, by
    change Ttil z₀ = 0; rw [lpQuotMap_mk, Submodule.Quotient.mk_eq_zero,
      mem_c0Submodule_iff, tendsto_zero_iff_norm_tendsto_zero]
    exact hφ_lim.congr fun n ↦ by rw [lp.ampliation_apply_apply]; rfl⟩, 0,
    fun h ↦ hz₀_ne (congrArg (·.val) h)⟩⟩
  obtain ⟨μ, hμ⟩ := frontier_spectrum_nonempty_of_nonempty (spectrum.nonempty BZ)
  have hμ_approx := (ContinuousLinearMap.mem_approximatePointSpectrum_iff_forall_pos BZ μ).mp
    (ContinuousLinearMap.frontier_spectrum_subset_approximatePointSpectrum BZ hμ)
  choose χ hχ using fun k : ℕ ↦
    let ⟨zk, hzk_norm, hzk_res⟩ := hμ_approx (1 / ((k : ℝ) + 1)) (by positivity)
    extract_unit_dual_of_lp_quot T B μ (by positivity) zk.val hzk_norm
      (LinearMap.mem_ker.mp zk.property) hzk_res
  have hlim (c : ℝ) : Tendsto (fun k : ℕ ↦ c * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨μ, mem_spectrum_and_not_surjective_add_of_dual_approx T B μ χ (fun k ↦ (hχ k).1)
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hχ k).2.1.le) (hlim 2))
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hχ k).2.2.le) (hlim 4))⟩

/-- Real counterexample: Słodkowski's lemma fails over `ℝ` because the rotation on
$\mathbb{R}^2$ has empty real spectrum. -/
theorem real_slodkowski_counterexample :
    ∃ (T : ℝ →L[ℝ] (Fin 2 → ℝ)) (A : ℝ →L[ℝ] ℝ) (B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)),
      T.comp A = B.comp T ∧ ¬ Function.Surjective T ∧ spectrum ℝ B = ∅ := by
  let rot : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![-v 1, v 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  refine ⟨0, 0, rot, by ext; simp, fun h ↦ ?_, Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_⟩
  · obtain ⟨_, hx⟩ := h ![1, 0]; have h0 := congrFun hx 0; norm_num at h0
  · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.isUnit_iff_bijective] at hμ
    have hinj : Function.Injective ((μ • 1 - rot).toLinearMap) :=
      (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
        have h0 : μ * v 0 + v 1 = 0 := by simpa [rot] using congrFun hv 0
        have h1 : μ * v 1 - v 0 = 0 := by simpa [rot] using congrFun hv 1
        have hv0 : v 0 = 0 := (mul_eq_zero.mp (by linear_combination μ * h0 - h1 :
          (μ ^ 2 + 1) * v 0 = 0)).resolve_left (by positivity)
        ext i; fin_cases i <;> [exact hv0; simpa [hv0] using h0]
    exact hμ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
end
end
end

section
/-- Three-term Koszul complex $0 \to E \xrightarrow{(A, B)} E \times E \xrightarrow{(u, v) \mapsto
Bu - Av} E \to 0$ for commuting bounded operators $A, B$. -/
def koszulComplex {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (A B : E →L[𝕜] E)
    (hcomm : A.comp B = B.comp A) : ThreeTermComplex 𝕜 E (E × E) E where
  d0 := A.prod B; d1 := B.comp (.fst 𝕜 E E) - A.comp (.snd 𝕜 E E)
  d1_comp_d0 := by
    ext x
    simp only [ContinuousLinearMap.sub_comp, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_apply]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hcomm x).symm

/-- Parametrized Koszul family $(z_1, z_2) \mapsto K(z_1 I - A, z_2 I - B)$. -/
def koszulFamily {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A B : E →L[𝕜] E) (hcomm : A.comp B = B.comp A) :
    𝕜 × 𝕜 → ThreeTermComplex 𝕜 E (E × E) E :=
  fun z ↦ koszulComplex (z.1 • 1 - A) (z.2 • 1 - B) (by
    ext x
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, one_apply_eq_self,
      DFunLike.congr_fun hcomm x, smul_sub]
    rw [smul_comm z.2 z.1 x]; abel)

/-- For commuting Banach-space operators, the Taylor spectrum of `koszulFamily` is closed. -/
theorem isClosed_taylorSpectrum_koszulFamily {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (A B : E →L[𝕜] E) (hcomm : A.comp B = B.comp A) :
    IsClosed (taylorSpectrum (koszulFamily A B hcomm)) :=
  have h1 : Continuous fun z : 𝕜 × 𝕜 ↦ z.1 • (1 : E →L[𝕜] E) - A :=
    (continuous_fst.smul continuous_const).sub continuous_const
  have h2 : Continuous fun z : 𝕜 × 𝕜 ↦ z.2 • (1 : E →L[𝕜] E) - B :=
    (continuous_snd.smul continuous_const).sub continuous_const
  isClosed_taylorSpectrum_of_continuous _
    ((ContinuousLinearMap.prodL 𝕜).continuous.comp (h1.prodMk h2))
    ((((ContinuousLinearMap.compL 𝕜 (E × E) E E).flip (.fst 𝕜 E E)).continuous.comp h2).sub
      (((ContinuousLinearMap.compL 𝕜 (E × E) E E).flip (.snd 𝕜 E E)).continuous.comp h1))

/-- Exact Koszul witness: `(1, 0) ∉ taylorSpectrum (koszulFamily 0 0)`. -/
theorem isExact_koszulFamily_zero_one_zero :
    ((1 : ℂ), (0 : ℂ)) ∉ taylorSpectrum (koszulFamily (0 : ℂ →L[ℂ] ℂ) 0 rfl) := by
  rw [mem_taylorSpectrum_iff, not_not, ThreeTermComplex.isExact_def]
  exact ⟨fun _ _ h ↦ by simpa [koszulFamily, koszulComplex] using congrArg Prod.fst h,
    le_antisymm (koszulFamily (0 : ℂ →L[ℂ] ℂ) 0 rfl (1, 0)).range_d0_le_ker_d1 fun ⟨u, _⟩ h ↦
      ⟨u, by simp_all [koszulFamily, koszulComplex]⟩,
    fun y ↦ ⟨(0, -y), by simp [koszulFamily, koszulComplex]⟩⟩

/-- Non-exact Fredholm witness: `(0, 0) ∈ taylorSpectrum \ essentialSpectrum` on `ℂ`. -/
theorem mem_taylor_not_essential_koszulFamily_zero :
    ((0 : ℂ), (0 : ℂ)) ∈ taylorSpectrum (koszulFamily (0 : ℂ →L[ℂ] ℂ) 0 rfl) ∧
      ((0 : ℂ), (0 : ℂ)) ∉ essentialSpectrum (koszulFamily (0 : ℂ →L[ℂ] ℂ) 0 rfl) :=
  ⟨fun ⟨hinj, _, _⟩ ↦ one_ne_zero <|
      hinj (a₁ := (1 : ℂ)) (a₂ := 0) (by simp [koszulFamily, koszulComplex]),
   by rw [mem_essentialSpectrum_iff, not_not, ThreeTermComplex.isFredholmComplex_def]
      exact ⟨inferInstance, inferInstance, inferInstance⟩⟩

private def shiftSeq (f : ℕ → ℂ) : ℕ → ℂ | 0 => 0 | n + 1 => f n

private lemma memℓp_shiftSeq (f : lp (fun _ : ℕ ↦ ℂ) 2) : Memℓp (shiftSeq f) 2 := by
  refine memℓp_gen ?_; rw [ENNReal.toReal_ofNat, ← summable_nat_add_iff 1]
  simpa [shiftSeq] using (lp.memℓp f).summable (by norm_num)

/-- The unilateral right shift on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def unilateralShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun f ↦ ⟨shiftSeq f, memℓp_shiftSeq f⟩
      map_add' := fun _ _ ↦ by
        ext n; simp only [FunLike.coe_add, Pi.add_apply]; cases n <;> simp [shiftSeq]
      map_smul' := fun _ _ ↦ by
        ext n; simp only [FunLike.coe_smul, Pi.smul_apply]; cases n <;> simp [shiftSeq]
      norm_map' := fun f ↦ by
        rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num),
          ENNReal.toReal_ofNat]
        congr 1; exact (Summable.tsum_eq_zero_add
          ((memℓp_shiftSeq f).summable (by norm_num))).trans (by simp [shiftSeq]) }

@[simp] theorem unilateralShift_apply_zero (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    unilateralShift f 0 = 0 := (rfl)

@[simp] theorem unilateralShift_apply_succ (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    unilateralShift f (n + 1) = f n := (rfl)

/-- Unilateral shift witness for Słodkowski's lemma at `μ = 0`. -/
theorem unilateralShift_witness :
    ¬ Function.Surjective unilateralShift ∧ (0 : ℂ) ∈ spectrum ℂ unilateralShift ∧
      LinearMap.range unilateralShift.toLinearMap ⊔
        LinearMap.range (((0 : ℂ) • 1 - unilateralShift) :
          lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).toLinearMap ≠ ⊤ := by
  have hnot : ¬ Function.Surjective unilateralShift := fun h ↦
    let ⟨_, hf⟩ := h (lp.single 2 0 1)
    by simpa using congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g 0) hf
  have heq : LinearMap.range (((0 : ℂ) • 1 - unilateralShift) : _ →L[ℂ] _).toLinearMap =
      LinearMap.range unilateralShift.toLinearMap := by
    ext y; exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩⟩
  refine ⟨hnot, ?_, by rw [heq, sup_idem, ne_eq, LinearMap.range_eq_top]; exact hnot⟩
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hu
  exact hnot <| LinearMap.range_eq_top.mp <| heq ▸ LinearMap.range_eq_top.mpr
    (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2

/-- Non-Fredholm witness: `(0, 0)` in `essentialSpectrum` on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem mem_essentialSpectrum_koszulFamily_zero_l2 :
    ((0 : ℂ), (0 : ℂ)) ∈
      essentialSpectrum (koszulFamily (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] _) 0 rfl) := by
  rw [mem_essentialSpectrum_iff, ThreeTermComplex.isFredholmComplex_def]; intro ⟨h0, _, _⟩
  have : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := h0.equiv ((LinearEquiv.ofEq _ _ (by
    ext x; simp [koszulFamily, koszulComplex])).trans Submodule.topEquiv)
  have hli : LinearIndependent ℂ (fun i : Fin (Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) + 1) ↦
      (lp.single 2 (i : ℕ) (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)) :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      simpa only [FunLike.coe_sum, FunLike.coe_smul, lp.coeFn_single, Finset.sum_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul, Fin.val_inj, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply] using
        congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g (i : ℕ)) hc
  have := hli.fintype_card_le_finrank; simp at this
end
end BanachComplex
