module

public import PaperLib.Analysis.Meromorphic.GermValuation
public import Mathlib.Analysis.Meromorphic.NormalForm
public import TauCeti.Order.Filter.Germ

import PaperLib.Analysis.Meromorphic.WeierstrassFactorization
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-!
# Codiscrete Meromorphic Function Algebras, Normal Forms, Divisors, and Differential Wronskians

On an open subset `U ⊆ 𝕜` of a nontrivially normed field `𝕜`, pointwise values of meromorphic
functions at poles or removable singularities carry arbitrary junk data, whereas two meromorphic
functions represent the same global meromorphic section precisely when they agree along the
codiscrete filter `Filter.codiscreteWithin U` of subsets whose complement in `U` is locally finite
within `U`.

This module constructs the codiscrete meromorphic `𝕜`-algebra
`TauCeti.meromorphicCodiscrete 𝕜 U`, its stalk homomorphisms to `TauCeti.meromorphicGerms 𝕜 x`,
its canonical normal-form representative lift `TauCeti.meromorphicCodiscrete.toNF`, its regular
subalgebra `TauCeti.meromorphicCodiscrete.regularSubalgebra`, its multiplicative divisor
homomorphism `TauCeti.meromorphicCodiscrete.divisorHom`, its field structure on connected nonempty
open domains alongside a disconnected zero-divisor counterexample on `ℂ`, its codiscrete
`𝕜`-derivation and Wronskian linear-independence criterion, and the global Weierstrass
fraction-field identification of `TauCeti.meromorphicCodiscrete ℂ Set.univ` as the fraction field
of entire functions.

## Main declarations

- `TauCeti.meromorphicCodiscrete`: the `𝕜`-subalgebra of `Filter.Germ (codiscreteWithin U) 𝕜`
  consisting of codiscrete equivalence classes of functions meromorphic on `U`, equipped with
  pointwise inversion.
- `TauCeti.meromorphicCodiscrete.stalkAlgHom`, `TauCeti.meromorphicCodiscrete.toNF`,
  `TauCeti.meromorphicCodiscrete.eq_toNF_iff`, `TauCeti.meromorphicCodiscrete.toNF_injective`:
  stalk `𝕜`-algebra homomorphisms and the unique normal-form right-inverse section vanishing off
  `U`.
- `TauCeti.meromorphicCodiscrete.regularSubalgebra`,
  `TauCeti.meromorphicCodiscrete.mem_regularSubalgebra_iff_analyticOnNhd`,
  `TauCeti.meromorphicCodiscrete.mem_regularSubalgebra_iff_exists_analyticOnNhd`: regular
  codiscrete subalgebra characterized by analyticity of `toNF` and by analytic representatives.
- `TauCeti.meromorphicCodiscrete.isUnit_iff_forall_order_ne_top`,
  `TauCeti.meromorphicCodiscrete.divisorHom`,
  `TauCeti.meromorphicCodiscrete.mem_ker_divisorHom_iff`: unit characterization via finite
  meromorphic order, multiplicative divisor homomorphism, and exact kernel `(regularSubalgebra)ˣ`.
- `TauCeti.meromorphicCodiscrete.fieldOfIsConnected`,
  `TauCeti.meromorphicCodiscrete.instFieldUniv`,
  `TauCeti.meromorphicCodiscrete.stalkAlgHom_injective_of_isConnected`,
  `TauCeti.meromorphicCodiscrete.exists_idempotent_zeroDivisors_union_balls`,
  `TauCeti.meromorphicCodiscrete.not_isDomain_union_balls`: field structure and injective stalks
  on connected nonempty open sets, contrasted with idempotent zero-divisors on `B(0,1) ∪ B(3,1)`.
- `TauCeti.meromorphicCodiscrete.derivation`,
  `TauCeti.meromorphicCodiscrete.derivation_eq_zero_iff_exists_algebraMap`,
  `TauCeti.meromorphicCodiscrete.wronskian_derivation_ne_zero_iff`: codiscrete
  `𝕜`-derivation, constant kernel, and Wronskian linear-independence equivalence.
- `TauCeti.meromorphicCodiscrete.instIsFractionRingUnivComplex`: `meromorphicCodiscrete ℂ Set.univ`
  is the fraction field of its regular subalgebra of entire functions.
-/

public noncomputable section

open Filter Function Metric Set Topology

namespace TauCeti

/-! ### Codiscrete Meromorphic Algebra, Stalks, Normal-Form Section, and Regular Subalgebra -/

section AlgebraAndNormalForm

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]

/-- The `𝕜`-subalgebra of `Filter.Germ (Filter.codiscreteWithin U) 𝕜` consisting of codiscrete
equivalence classes of functions `f : 𝕜 → 𝕜` that are meromorphic on `U`. -/
def meromorphicCodiscrete (U : Set 𝕜) : Subalgebra 𝕜 (Germ (codiscreteWithin U) 𝕜) where
  carrier := {Φ | ∃ f : 𝕜 → 𝕜, MeromorphicOn f U ∧ (f : Germ (codiscreteWithin U) 𝕜) = Φ}
  mul_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f * g, hf.mul hg, rfl⟩
  one_mem' := ⟨1, analyticOnNhd_const.meromorphicOn, rfl⟩
  add_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, hf.add hg, rfl⟩
  zero_mem' := ⟨0, analyticOnNhd_const.meromorphicOn, rfl⟩
  algebraMap_mem' c := ⟨fun _ ↦ c, analyticOnNhd_const.meromorphicOn, rfl⟩

variable {𝕜} {U : Set 𝕜}

/-- Definitional carrier characterization of `TauCeti.meromorphicCodiscrete`. -/
theorem mem_meromorphicCodiscrete_iff {Φ : Germ (codiscreteWithin U) 𝕜} :
    Φ ∈ meromorphicCodiscrete 𝕜 U ↔
      ∃ f : 𝕜 → 𝕜, MeromorphicOn f U ∧ (f : Germ (codiscreteWithin U) 𝕜) = Φ := by
  rw [meromorphicCodiscrete]; rfl

/-- On an open set `U`, the codiscrete germ of `f : 𝕜 → 𝕜` belongs to `meromorphicCodiscrete 𝕜 U`
if and only if `f` is meromorphic on `U`. -/
@[simp, grind =]
theorem coe_mem_meromorphicCodiscrete_iff (hU : IsOpen U) {f : 𝕜 → 𝕜} :
    (f : Germ (codiscreteWithin U) 𝕜) ∈ meromorphicCodiscrete 𝕜 U ↔ MeromorphicOn f U :=
  ⟨fun h ↦ let ⟨_, hg, hgf⟩ := mem_meromorphicCodiscrete_iff.mp h
    hg.congr_codiscreteWithin (Germ.coe_eq.mp hgf) hU,
    fun hf ↦ mem_meromorphicCodiscrete_iff.mpr ⟨f, hf, rfl⟩⟩

namespace meromorphicCodiscrete

/-- The codiscrete equivalence class in `meromorphicCodiscrete 𝕜 U` of a function meromorphic on
`U`. -/
def mk (f : 𝕜 → 𝕜) (hf : MeromorphicOn f U) : meromorphicCodiscrete 𝕜 U :=
  ⟨(f : Germ (codiscreteWithin U) 𝕜), mem_meromorphicCodiscrete_iff.mpr ⟨f, hf, rfl⟩⟩

/-- The underlying codiscrete germ of `mk f hf` is `f`. -/
@[simp, grind =]
theorem coe_mk (f : 𝕜 → 𝕜) (hf : MeromorphicOn f U) :
    ((mk f hf : meromorphicCodiscrete 𝕜 U) : Germ (codiscreteWithin U) 𝕜) = f := (rfl)

/-- Two meromorphic representatives on `U` define the same element of `meromorphicCodiscrete 𝕜 U`
iff they agree along `Filter.codiscreteWithin U`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {f g : 𝕜 → 𝕜} {hf : MeromorphicOn f U} {hg : MeromorphicOn g U} :
    mk f hf = mk g hg ↔ f =ᶠ[codiscreteWithin U] g := by
  rw [Subtype.ext_iff, coe_mk, coe_mk, Germ.coe_eq]

/-- Every element of `meromorphicCodiscrete 𝕜 U` admits a meromorphic representative on `U`. -/
theorem exists_mk (Φ : meromorphicCodiscrete 𝕜 U) :
    ∃ (f : 𝕜 → 𝕜) (hf : MeromorphicOn f U), mk f hf = Φ := by
  obtain ⟨f, hf, hΦ⟩ := mem_meromorphicCodiscrete_iff.mp Φ.property
  exact ⟨f, hf, Subtype.ext ((coe_mk f hf).trans hΦ)⟩

/-- The codiscrete class of the constant function `c` equals `algebraMap 𝕜 _ c`. -/
@[simp] theorem mk_const (c : 𝕜) :
    mk (fun _ ↦ c) (analyticOnNhd_const (s := U)).meromorphicOn =
      algebraMap 𝕜 (meromorphicCodiscrete 𝕜 U) c :=
  Subtype.ext ((coe_mk _ _).trans (Germ.algebraMap_eq c).symm)

/-- The codiscrete class of the zero function equals `0`. -/
theorem mk_zero : mk (fun _ ↦ (0 : 𝕜)) (analyticOnNhd_const (s := U)).meromorphicOn = 0 :=
  Subtype.ext ((coe_mk _ _).trans Germ.coe_zero)

/-- The codiscrete class of the constant function `1` equals `1`. -/
theorem mk_one : mk (fun _ ↦ (1 : 𝕜)) (analyticOnNhd_const (s := U)).meromorphicOn = 1 :=
  Subtype.ext ((coe_mk _ _).trans Germ.coe_one)

/-- Taking codiscrete meromorphic classes commutes with pointwise addition. -/
@[simp] theorem mk_add {f g : 𝕜 → 𝕜} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) :
    mk (f + g) (hf.add hg) = mk f hf + mk g hg :=
  Subtype.ext (by rw [coe_mk, Subalgebra.coe_add, coe_mk, coe_mk, Germ.coe_add])

/-- Taking codiscrete meromorphic classes commutes with pointwise multiplication. -/
@[simp] theorem mk_mul {f g : 𝕜 → 𝕜} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) :
    mk (f * g) (hf.mul hg) = mk f hf * mk g hg :=
  Subtype.ext (by rw [coe_mk, Subalgebra.coe_mul, coe_mk, coe_mk, Germ.coe_mul])

/-- Taking codiscrete meromorphic classes commutes with pointwise negation. -/
@[simp] theorem mk_neg {f : 𝕜 → 𝕜} (hf : MeromorphicOn f U) :
    mk (-f) hf.neg = -mk f hf :=
  Subtype.ext (by rw [coe_mk, NegMemClass.coe_neg, coe_mk, Germ.coe_neg])

/-- Taking codiscrete meromorphic classes commutes with pointwise subtraction. -/
@[simp] theorem mk_sub {f g : 𝕜 → 𝕜} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) :
    mk (f - g) (hf.sub hg) = mk f hf - mk g hg :=
  Subtype.ext (by rw [coe_mk, AddSubgroupClass.coe_sub, coe_mk, coe_mk, Germ.coe_sub])

/-- Taking codiscrete meromorphic classes commutes with scalar multiplication. -/
@[simp] theorem mk_smul (c : 𝕜) {f : 𝕜 → 𝕜} (hf : MeromorphicOn f U) :
    mk (c • f) (hf.const_smul c) = c • mk f hf :=
  Subtype.ext (by rw [coe_mk, SetLike.val_smul, coe_mk, Germ.coe_smul])

/-- Pointwise inversion `[f]⁻¹ := [f⁻¹]` on `meromorphicCodiscrete 𝕜 U`. -/
instance instInv : Inv (meromorphicCodiscrete 𝕜 U) where
  inv Φ := ⟨(Φ : Germ (codiscreteWithin U) 𝕜)⁻¹, by
    obtain ⟨f, hf, hΦ⟩ := mem_meromorphicCodiscrete_iff.mp Φ.property
    exact mem_meromorphicCodiscrete_iff.mpr ⟨f⁻¹, hf.inv, by rw [← hΦ, Germ.coe_inv]⟩⟩

/-- Coercion to `Filter.Germ (codiscreteWithin U) 𝕜` commutes with inversion. -/
@[simp, norm_cast] theorem coe_inv (Φ : meromorphicCodiscrete 𝕜 U) :
    ((Φ⁻¹ : meromorphicCodiscrete 𝕜 U) : Germ (codiscreteWithin U) 𝕜) =
      (Φ : Germ (codiscreteWithin U) 𝕜)⁻¹ := rfl

/-- Taking codiscrete meromorphic classes commutes with pointwise inversion. -/
@[simp] theorem mk_inv {f : 𝕜 → 𝕜} (hf : MeromorphicOn f U) :
    mk f⁻¹ hf.inv = (mk f hf)⁻¹ :=
  Subtype.ext (by rw [coe_mk, coe_inv, coe_mk, Germ.coe_inv])

/-- On an open set `U`, the punctured neighborhood filter at any `x ∈ U` is finer than
`Filter.codiscreteWithin U`. -/
theorem nhdsNE_le_codiscreteWithin_of_isOpen (hU : IsOpen U) {x : 𝕜} (hx : x ∈ U) :
    𝓝[≠] x ≤ codiscreteWithin U := by
  have h1 : 𝓝[U \ {x}] x = 𝓝[{x}ᶜ] x := by
    rw [Set.sdiff_eq]
    exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hU.mem_nhds hx))
  exact h1 ▸ nhdsWithin_le_codiscreteWithin hx

/-- For `x ∈ U` in an open set `U`, the stalk `𝕜`-algebra homomorphism
`meromorphicCodiscrete 𝕜 U →ₐ[𝕜] meromorphicGerms 𝕜 x` restricting codiscrete equivalence classes
on `U` to punctured neighborhoods of `x`. -/
def stalkAlgHom (hU : IsOpen U) {x : 𝕜} (hx : x ∈ U) :
    meromorphicCodiscrete 𝕜 U →ₐ[𝕜] meromorphicGerms 𝕜 x where
  __ := ((Germ.compTendstoRingHom (R := 𝕜) id
      (tendsto_id.mono_left (nhdsNE_le_codiscreteWithin_of_isOpen hU hx))).comp
    (meromorphicCodiscrete 𝕜 U).val.toRingHom).codRestrict (meromorphicGerms 𝕜 x) fun Φ ↦ by
      obtain ⟨f, hf, hΦ⟩ := mem_meromorphicCodiscrete_iff.mp Φ.property
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val,
        Germ.compTendstoRingHom_apply, ← hΦ, Germ.coe_compTendsto, Function.comp_id,
        coe_mem_meromorphicGerms]
      exact hf x hx
  commutes' c := Subtype.ext <| by
    change Germ.compTendstoRingHom (R := 𝕜) id
        (tendsto_id.mono_left (nhdsNE_le_codiscreteWithin_of_isOpen hU hx))
        (algebraMap 𝕜 (meromorphicCodiscrete 𝕜 U) c) =
      (algebraMap 𝕜 (meromorphicGerms 𝕜 x) c : Germ (𝓝[≠] x) 𝕜)
    rw [Germ.compTendstoRingHom_apply, Subalgebra.coe_algebraMap, meromorphicGerms.coe_algebraMap,
      Germ.algebraMap_eq]
    exact Germ.const_compTendsto c
      (tendsto_id.mono_left (nhdsNE_le_codiscreteWithin_of_isOpen hU hx))

/-- Definitional unfolding of `TauCeti.meromorphicCodiscrete.stalkAlgHom` on underlying germs. -/
theorem stalkAlgHom_def (hU : IsOpen U) {x : 𝕜} (hx : x ∈ U) (Φ : meromorphicCodiscrete 𝕜 U) :
    (stalkAlgHom hU hx Φ : Germ (𝓝[≠] x) 𝕜) =
      (Φ : Germ (codiscreteWithin U) 𝕜).compTendsto id
        (tendsto_id.mono_left (nhdsNE_le_codiscreteWithin_of_isOpen hU hx)) := by
  exact Germ.compTendstoRingHom_apply id
    (tendsto_id.mono_left (nhdsNE_le_codiscreteWithin_of_isOpen hU hx))
    (Φ : Germ (codiscreteWithin U) 𝕜)

/-- Applying `stalkAlgHom hU hx` to `mk f hf` yields the meromorphic germ of `f` at `x`. -/
@[simp, grind =]
theorem stalkAlgHom_mk (hU : IsOpen U) {x : 𝕜} (hx : x ∈ U) (f : 𝕜 → 𝕜) (hf : MeromorphicOn f U) :
    stalkAlgHom hU hx (mk f hf) = meromorphicGerms.mk f (hf x hx) :=
  Subtype.ext (by rw [stalkAlgHom_def, coe_mk, Germ.coe_compTendsto, Function.comp_id,
    meromorphicGerms.coe_mk])

/-- The stalk homomorphism `stalkAlgHom hU hx` commutes with pointwise inversion. -/
@[simp]
theorem stalkAlgHom_inv (hU : IsOpen U) {x : 𝕜} (hx : x ∈ U) (Φ : meromorphicCodiscrete 𝕜 U) :
    stalkAlgHom hU hx Φ⁻¹ = (stalkAlgHom hU hx Φ)⁻¹ := by
  obtain ⟨f, hf, rfl⟩ := exists_mk Φ
  rw [← mk_inv, stalkAlgHom_mk, stalkAlgHom_mk, meromorphicGerms.mk_inv]

/-- On an open set `U`, two meromorphic functions define the same codiscrete class iff they define
the same punctured germ in `meromorphicGerms 𝕜 x` at every point `x ∈ U`. -/
theorem mk_eq_mk_iff_forall_stalk (hU : IsOpen U) {f g : 𝕜 → 𝕜}
    {hf : MeromorphicOn f U} {hg : MeromorphicOn g U} :
    mk f hf = mk g hg ↔
      ∀ (x : 𝕜) (hx : x ∈ U),
        meromorphicGerms.mk f (hf x hx) = meromorphicGerms.mk g (hg x hx) := by
  rw [mk_eq_mk_iff, eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [meromorphicGerms.mk_eq_mk_iff]
    exact (hf x hx).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect (hg x hx) hx
      hU.preperfect (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mpr h)
  · exact (meromorphicGerms.mk_eq_mk_iff.mp (h x hx)).mono fun _ hy _ ↦ hy

/-- Two elements of `meromorphicCodiscrete 𝕜 U` on an open set `U` are equal iff all their stalks
at points of `U` agree. -/
theorem ext_iff_stalkAlgHom (hU : IsOpen U) {Φ Ψ : meromorphicCodiscrete 𝕜 U} :
    Φ = Ψ ↔ ∀ (x : 𝕜) (hx : x ∈ U), stalkAlgHom hU hx Φ = stalkAlgHom hU hx Ψ := by
  obtain ⟨f, hf, rfl⟩ := exists_mk Φ
  obtain ⟨g, hg, rfl⟩ := exists_mk Ψ
  simp_rw [stalkAlgHom_mk]
  exact mk_eq_mk_iff_forall_stalk hU

/-- On an open set `U`, two meromorphic functions define the same codiscrete class iff their
canonical normal forms `toMeromorphicNFOn · U` agree pointwise on `U`. -/
theorem mk_eq_mk_iff_eqOn_toMeromorphicNFOn (hU : IsOpen U) {f g : 𝕜 → 𝕜}
    {hf : MeromorphicOn f U} {hg : MeromorphicOn g U} :
    mk f hf = mk g hg ↔ Set.EqOn (toMeromorphicNFOn f U) (toMeromorphicNFOn g U) U := by
  rw [mk_eq_mk_iff_forall_stalk hU]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hne := (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hx).trans
      ((meromorphicGerms.mk_eq_mk_iff.mp (h x hx)).trans
        (hg.toMeromorphicNFOn_eq_self_on_nhdsNE hx).symm)
    exact (((meromorphicNFOn_toMeromorphicNFOn f U hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (meromorphicNFOn_toMeromorphicNFOn g U hx)).mp hne).eq_of_nhds
  · rw [meromorphicGerms.mk_eq_mk_iff]
    have hev : toMeromorphicNFOn f U =ᶠ[𝓝 x] toMeromorphicNFOn g U := by
      filter_upwards [hU.mem_nhds hx] with y hy using h hy
    exact (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hx).symm.trans
      ((hev.filter_mono nhdsWithin_le_nhds).trans (hg.toMeromorphicNFOn_eq_self_on_nhdsNE hx))

private def nfIndicator (U : Set 𝕜) (f : 𝕜 → 𝕜) (z : 𝕜) : 𝕜 := by
  classical exact if z ∈ U then toMeromorphicNFOn f U z else 0

private lemma nfIndicator_of_mem {U : Set 𝕜} (f : 𝕜 → 𝕜) {z : 𝕜} (hz : z ∈ U) :
    nfIndicator U f z = toMeromorphicNFOn f U z := by classical simp [nfIndicator, hz]

private lemma nfIndicator_of_notMem {U : Set 𝕜} (f : 𝕜 → 𝕜) {z : 𝕜} (hz : z ∉ U) :
    nfIndicator U f z = 0 := by classical simp [nfIndicator, hz]

/-- Canonical normal-form representative `toNF hU Φ : 𝕜 → 𝕜` of a codiscrete meromorphic class
`Φ : meromorphicCodiscrete 𝕜 U` on an open set `U`, agreeing with `toMeromorphicNFOn f U` on `U`
for any representative `f` and taking the value `0` outside `U`. -/
def toNF (hU : IsOpen U) (Φ : meromorphicCodiscrete 𝕜 U) : 𝕜 → 𝕜 :=
  Germ.liftOn (Φ : Germ (codiscreteWithin U) 𝕜) (nfIndicator U) fun f g hfg ↦ by
    ext z
    by_cases hz : z ∈ U
    · rw [nfIndicator_of_mem f hz, nfIndicator_of_mem g hz]
      by_cases hf : MeromorphicOn f U
      · have hg : MeromorphicOn g U := hf.congr_codiscreteWithin hfg hU
        exact (mk_eq_mk_iff_eqOn_toMeromorphicNFOn hU (hf := hf) (hg := hg)).mp
          (mk_eq_mk_iff.mpr hfg) hz
      · have hg : ¬ MeromorphicOn g U :=
          (meromorphicOn_congr_codiscreteWithin hfg hU).not.mp hf
        simp [hf, hg]
    · rw [nfIndicator_of_notMem f hz, nfIndicator_of_notMem g hz]

/-- Definitional unfolding of `TauCeti.meromorphicCodiscrete.toNF` on `mk f hf`. -/
theorem toNF_mk_def (hU : IsOpen U) {f : 𝕜 → 𝕜} (hf : MeromorphicOn f U) (z : 𝕜) :
    toNF hU (mk f hf) z = (by classical exact if z ∈ U then toMeromorphicNFOn f U z else 0) := by
  rw [toNF, coe_mk]; rfl

/-- On `U`, `toNF hU (mk f hf)` evaluates to `toMeromorphicNFOn f U z`. -/
@[simp]
theorem toNF_mk_apply_of_mem (hU : IsOpen U) {f : 𝕜 → 𝕜} (hf : MeromorphicOn f U)
    {z : 𝕜} (hz : z ∈ U) : toNF hU (mk f hf) z = toMeromorphicNFOn f U z := by
  rw [toNF, coe_mk]
  exact nfIndicator_of_mem f hz

/-- Outside `U`, `toNF hU Φ` vanishes identically. -/
@[simp]
theorem toNF_apply_of_notMem (hU : IsOpen U) (Φ : meromorphicCodiscrete 𝕜 U)
    {z : 𝕜} (hz : z ∉ U) : toNF hU Φ z = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_mk Φ
  rw [toNF, coe_mk]
  exact nfIndicator_of_notMem f hz

/-- For every `Φ : meromorphicCodiscrete 𝕜 U`, `toNF hU Φ` is meromorphic in normal form on `U`. -/
theorem meromorphicNFOn_toNF (hU : IsOpen U) (Φ : meromorphicCodiscrete 𝕜 U) :
    MeromorphicNFOn (toNF hU Φ) U := by
  obtain ⟨f, hf, rfl⟩ := exists_mk Φ
  intro x hx
  have hev : toNF hU (mk f hf) =ᶠ[𝓝 x] toMeromorphicNFOn f U := by
    filter_upwards [hU.mem_nhds hx] with z hz using toNF_mk_apply_of_mem hU hf hz
  exact (meromorphicNFAt_congr hev).mpr (meromorphicNFOn_toMeromorphicNFOn f U hx)

/-- `toNF hU` is a right-inverse section to `mk`: the codiscrete class of `toNF hU Φ` is `Φ`. -/
@[simp]
theorem mk_toNF (hU : IsOpen U) (Φ : meromorphicCodiscrete 𝕜 U) :
    mk (toNF hU Φ) (meromorphicNFOn_toNF hU Φ).meromorphicOn = Φ := by
  obtain ⟨f, hf, rfl⟩ := exists_mk Φ
  rw [mk_eq_mk_iff]
  filter_upwards [Filter.self_mem_codiscreteWithin U, (toMeromorphicNFOn_eqOn_codiscrete hf).symm]
    with z hz hnf
  exact (toNF_mk_apply_of_mem hU hf hz).trans hnf

/-- **Uniqueness of the canonical normal-form representative.** A function `F : 𝕜 → 𝕜` equals
`toNF hU Φ` if and only if `F` is in meromorphic normal form on `U`, vanishes outside `U`, and
represents `Φ` along `codiscreteWithin U`. -/
theorem eq_toNF_iff (hU : IsOpen U) {Φ : meromorphicCodiscrete 𝕜 U} {F : 𝕜 → 𝕜} :
    F = toNF hU Φ ↔
      ∃ hF : MeromorphicNFOn F U, (∀ z ∉ U, F z = 0) ∧ mk F hF.meromorphicOn = Φ := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨meromorphicNFOn_toNF hU Φ, fun _ hz ↦ toNF_apply_of_notMem hU Φ hz, mk_toNF hU Φ⟩
  · rintro ⟨hF, hF_out, rfl⟩
    ext z
    by_cases hz : z ∈ U
    · rw [toNF_mk_apply_of_mem hU hF.meromorphicOn hz, toMeromorphicNFOn_eq_self.mpr hF]
    · rw [hF_out z hz, toNF_apply_of_notMem hU _ hz]

/-- The canonical normal-form representative lift `toNF hU` is injective. -/
theorem toNF_injective (hU : IsOpen U) : Injective (toNF (𝕜 := 𝕜) hU) := by
  intro Φ Ψ h
  rw [← mk_toNF hU Φ, ← mk_toNF hU Ψ]
  exact mk_eq_mk_iff.mpr (.of_forall fun z ↦ congrFun h z)

/-- The regular codiscrete `𝕜`-subalgebra `regularSubalgebra hU` consisting of classes
`Φ : meromorphicCodiscrete 𝕜 U` whose stalk at every `x ∈ U` lies in
`meromorphicGerms.regularSubalgebra x`. -/
def regularSubalgebra (hU : IsOpen U) : Subalgebra 𝕜 (meromorphicCodiscrete 𝕜 U) where
  carrier := {Φ | ∀ (x : 𝕜) (hx : x ∈ U),
    stalkAlgHom hU hx Φ ∈ meromorphicGerms.regularSubalgebra x}
  mul_mem' hΦ hΨ x hx := by rw [map_mul]; exact Subalgebra.mul_mem _ (hΦ x hx) (hΨ x hx)
  one_mem' x hx := by rw [map_one]; exact Subalgebra.one_mem _
  add_mem' hΦ hΨ x hx := by rw [map_add]; exact Subalgebra.add_mem _ (hΦ x hx) (hΨ x hx)
  zero_mem' x hx := by rw [map_zero]; exact Subalgebra.zero_mem _
  algebraMap_mem' c x hx := by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c

/-- Definitional carrier characterization of `TauCeti.meromorphicCodiscrete.regularSubalgebra`. -/
theorem regularSubalgebra_def (hU : IsOpen U) :
    (regularSubalgebra (𝕜 := 𝕜) hU : Set (meromorphicCodiscrete 𝕜 U)) =
      {Φ | ∀ (x : 𝕜) (hx : x ∈ U),
        stalkAlgHom hU hx Φ ∈ meromorphicGerms.regularSubalgebra x} := by
  rw [regularSubalgebra]; rfl

/-- A codiscrete meromorphic class lies in `regularSubalgebra hU` iff every stalk at `x ∈ U` is
regular. -/
@[simp, grind =]
theorem mem_regularSubalgebra_iff (hU : IsOpen U) {Φ : meromorphicCodiscrete 𝕜 U} :
    Φ ∈ regularSubalgebra hU ↔
      ∀ (x : 𝕜) (hx : x ∈ U), stalkAlgHom hU hx Φ ∈ meromorphicGerms.regularSubalgebra x := by
  rw [← SetLike.mem_coe, regularSubalgebra_def, Set.mem_ofPred_eq]

/-- An element `Φ` belongs to `regularSubalgebra hU` iff its canonical normal form `toNF hU Φ` is
analytic on `U`. -/
theorem mem_regularSubalgebra_iff_analyticOnNhd (hU : IsOpen U) {Φ : meromorphicCodiscrete 𝕜 U} :
    Φ ∈ regularSubalgebra hU ↔ AnalyticOnNhd 𝕜 (toNF hU Φ) U := by
  rw [mem_regularSubalgebra_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hnf := meromorphicNFOn_toNF hU Φ
  conv_lhs => rw [← mk_toNF hU Φ, stalkAlgHom_mk]
  rw [meromorphicGerms.mem_regularSubalgebra_iff, meromorphicGerms.mem_orderGE,
    meromorphicGerms.order_mk, WithTop.coe_zero,
    (hnf hx).meromorphicOrderAt_nonneg_iff_analyticAt]

/-- An element `Φ` belongs to `regularSubalgebra hU` iff `Φ` is represented along
`codiscreteWithin U` by a function analytic on `U`. -/
theorem mem_regularSubalgebra_iff_exists_analyticOnNhd (hU : IsOpen U)
    {Φ : meromorphicCodiscrete 𝕜 U} :
    Φ ∈ regularSubalgebra hU ↔
      ∃ (g : 𝕜 → 𝕜) (hg : AnalyticOnNhd 𝕜 g U), mk g hg.meromorphicOn = Φ := by
  rw [mem_regularSubalgebra_iff_analyticOnNhd]
  refine ⟨fun h ↦ ⟨toNF hU Φ, h, mk_toNF hU Φ⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩ x hx
  have hev : toNF hU (mk g hg.meromorphicOn) =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with z hz
    rw [toNF_mk_apply_of_mem hU hg.meromorphicOn hz,
      toMeromorphicNFOn_eq_self.mpr hg.meromorphicNFOn]
  exact (analyticAt_congr hev).mpr (hg x hx)

/-- On any nonempty open set `U`, scalar constants embed injectively into
`meromorphicCodiscrete 𝕜 U`. -/
theorem algebraMap_injective_of_nonempty (hU : IsOpen U) (hne : U.Nonempty) :
    Injective (algebraMap 𝕜 (meromorphicCodiscrete 𝕜 U)) := by
  obtain ⟨x, hx⟩ := hne
  intro a b hab
  have hst := congrArg (stalkAlgHom hU hx) hab
  rw [AlgHom.commutes, AlgHom.commutes] at hst
  exact (algebraMap 𝕜 (meromorphicGerms 𝕜 x)).injective hst

/-! ### Units and the Multiplicative Divisor Homomorphism -/

private lemma mul_inv_cancel_of_forall_order_ne_top (hU : IsOpen U)
    {Φ : meromorphicCodiscrete 𝕜 U} (hord : ∀ x ∈ U, meromorphicOrderAt (toNF hU Φ) x ≠ ⊤) :
    Φ * Φ⁻¹ = 1 := by
  let F := toNF hU Φ
  have hF : MeromorphicOn F U := (meromorphicNFOn_toNF hU Φ).meromorphicOn
  have hne : ∀ᶠ z in codiscreteWithin U, F z ≠ 0 := hF.codiscreteWithin_setOfPred_ne_zero hord
  conv_lhs => rw [← mk_toNF hU Φ, ← mk_inv]
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_mk, coe_mk, Subalgebra.coe_one, ← Germ.coe_mul, ← Germ.coe_one,
    Germ.coe_eq]
  filter_upwards [hne] with z hz using mul_inv_cancel₀ hz

/-- An element `Φ : meromorphicCodiscrete 𝕜 U` is a unit iff every stalk `stalkAlgHom hU hx Φ`
(`x ∈ U`) is nonzero. -/
theorem isUnit_iff_forall_stalk_ne_zero (hU : IsOpen U) {Φ : meromorphicCodiscrete 𝕜 U} :
    IsUnit Φ ↔ ∀ (x : 𝕜) (hx : x ∈ U), stalkAlgHom hU hx Φ ≠ 0 := by
  refine ⟨fun h x hx ↦ (h.map (stalkAlgHom hU hx)).ne_zero, fun h ↦ ?_⟩
  have hord : ∀ x ∈ U, meromorphicOrderAt (toNF hU Φ) x ≠ ⊤ := by
    intro x hx
    have hF : MeromorphicOn (toNF hU Φ) U := (meromorphicNFOn_toNF hU Φ).meromorphicOn
    rw [← meromorphicGerms.order_mk _ (hF x hx), Ne, meromorphicGerms.order_eq_top_iff,
      ← stalkAlgHom_mk hU hx _ hF, mk_toNF]
    exact h x hx
  exact isUnit_iff_exists_inv.mpr ⟨Φ⁻¹, mul_inv_cancel_of_forall_order_ne_top hU hord⟩

/-- An element `Φ : meromorphicCodiscrete 𝕜 U` is a unit iff its normal form `toNF hU Φ` has finite
meromorphic order at every point of `U`. -/
theorem isUnit_iff_forall_order_ne_top (hU : IsOpen U) (Φ : meromorphicCodiscrete 𝕜 U) :
    IsUnit Φ ↔ ∀ x ∈ U, meromorphicOrderAt (toNF hU Φ) x ≠ ⊤ := by
  rw [isUnit_iff_forall_stalk_ne_zero hU]
  refine forall₂_congr fun x hx ↦ ?_
  have hF : MeromorphicOn (toNF hU Φ) U := (meromorphicNFOn_toNF hU Φ).meromorphicOn
  have hst : stalkAlgHom hU hx Φ = meromorphicGerms.mk (toNF hU Φ) (hF x hx) := by
    conv_lhs => rw [← mk_toNF hU Φ]
    exact stalkAlgHom_mk hU hx _ hF
  rw [hst, Ne, ← meromorphicGerms.order_eq_top_iff, meromorphicGerms.order_mk]

/-- For any unit `Φ` in `meromorphicCodiscrete 𝕜 U`, its multiplicative inverse in the unit group
coincides with the pointwise inverse `Φ⁻¹`. -/
theorem coe_inv_unit (hU : IsOpen U) {Φ : meromorphicCodiscrete 𝕜 U} (h : IsUnit Φ) :
    ((h.unit⁻¹ : (meromorphicCodiscrete 𝕜 U)ˣ) : meromorphicCodiscrete 𝕜 U) = Φ⁻¹ :=
  Units.inv_eq_of_mul_eq_one_right
    (mul_inv_cancel_of_forall_order_ne_top hU ((isUnit_iff_forall_order_ne_top hU Φ).mp h))

/-- The multiplicative divisor homomorphism `Additive (meromorphicCodiscrete 𝕜 U)ˣ →+ Div(U)`
assigning to each unit `u` the divisor `MeromorphicOn.divisor (toNF hU u.val) U`. -/
def divisorHom (hU : IsOpen U) :
    Additive (meromorphicCodiscrete 𝕜 U)ˣ →+ Function.locallyFinsuppWithin U ℤ where
  toFun u := MeromorphicOn.divisor (toNF hU (Additive.toMul u).val) U
  map_zero' := by
    have hmk1 : mk (toNF hU (1 : meromorphicCodiscrete 𝕜 U))
        (meromorphicNFOn_toNF hU 1).meromorphicOn =
        mk (fun _ ↦ (1 : 𝕜)) analyticOnNhd_const.meromorphicOn :=
      (mk_toNF hU 1).trans mk_one.symm
    have h1 : toNF hU (1 : meromorphicCodiscrete 𝕜 U) =ᶠ[codiscreteWithin U] (fun _ ↦ (1 : 𝕜)) :=
      mk_eq_mk_iff.mp hmk1
    rw [toMul_zero, Units.val_one,
      MeromorphicOn.divisor_congr_codiscreteWithin h1 hU, MeromorphicOn.divisor_const]
  map_add' u v := by
    rw [toMul_add, Units.val_mul]
    let fu := toNF hU (Additive.toMul u).val
    let fv := toNF hU (Additive.toMul v).val
    have hfu : MeromorphicOn fu U := (meromorphicNFOn_toNF hU _).meromorphicOn
    have hfv : MeromorphicOn fv U := (meromorphicNFOn_toNF hU _).meromorphicOn
    have hu_ord := (isUnit_iff_forall_order_ne_top hU _).mp (Additive.toMul u).isUnit
    have hv_ord := (isUnit_iff_forall_order_ne_top hU _).mp (Additive.toMul v).isUnit
    have heq : toNF hU ((Additive.toMul u).val * (Additive.toMul v).val) =ᶠ[codiscreteWithin U]
        fu * fv := by
      have hmk : mk (toNF hU ((Additive.toMul u).val * (Additive.toMul v).val))
          (meromorphicNFOn_toNF hU _).meromorphicOn = mk (fu * fv) (hfu.mul hfv) := by
        rw [mk_toNF, mk_mul hfu hfv, mk_toNF, mk_toNF]
      exact mk_eq_mk_iff.mp hmk
    rw [MeromorphicOn.divisor_congr_codiscreteWithin heq hU,
      MeromorphicOn.divisor_mul hfu hfv hu_ord hv_ord]

/-- Definitional unfolding of `TauCeti.meromorphicCodiscrete.divisorHom`. -/
theorem divisorHom_def (hU : IsOpen U) (u : Additive (meromorphicCodiscrete 𝕜 U)ˣ) :
    divisorHom hU u = MeromorphicOn.divisor (toNF hU (Additive.toMul u).val) U := by
  rw [divisorHom]; rfl

/-- Evaluating `divisorHom hU` on `Additive.ofMul u` yields the divisor of `toNF hU u.val` on
`U`. -/
@[simp, grind =]
theorem divisorHom_ofMul (hU : IsOpen U) (u : (meromorphicCodiscrete 𝕜 U)ˣ) :
    divisorHom hU (Additive.ofMul u) = MeromorphicOn.divisor (toNF hU u.val) U :=
  divisorHom_def hU (Additive.ofMul u)

/-- A unit `u` lies in the kernel of `divisorHom hU` iff both `u` and `u⁻¹` lie in
`regularSubalgebra hU` (i.e., `u` comes from `(regularSubalgebra hU)ˣ`). -/
theorem mem_ker_divisorHom_iff (hU : IsOpen U) (u : Additive (meromorphicCodiscrete 𝕜 U)ˣ) :
    u ∈ AddMonoidHom.ker (divisorHom hU) ↔
      (Additive.toMul u).val ∈ regularSubalgebra hU ∧
        ((Additive.toMul u)⁻¹).val ∈ regularSubalgebra hU := by
  let v := Additive.toMul u
  rw [AddMonoidHom.mem_ker]
  have hnf_v := meromorphicNFOn_toNF hU v.val
  have hnf_inv := meromorphicNFOn_toNF hU (v⁻¹).val
  have hneg : divisorHom hU (-u) = -divisorHom hU u := (divisorHom hU).map_neg u
  have hneg_def : divisorHom hU (-u) = MeromorphicOn.divisor (toNF hU (v⁻¹).val) U := by
    rw [divisorHom_def, toMul_neg]
  refine ⟨fun hdiv ↦ ?_, fun ⟨hreg, hreg_inv⟩ ↦ ?_⟩
  · have hpos : AnalyticOnNhd 𝕜 (toNF hU v.val) U := by
      rw [← hnf_v.divisor_nonneg_iff_analyticOnNhd, ← divisorHom_def hU u, hdiv]
    have hdiv_inv : MeromorphicOn.divisor (toNF hU (v⁻¹).val) U = 0 := by
      rw [← hneg_def, hneg, hdiv, neg_zero]
    have hpos_inv : AnalyticOnNhd 𝕜 (toNF hU (v⁻¹).val) U := by
      rw [← hnf_inv.divisor_nonneg_iff_analyticOnNhd, hdiv_inv]
    exact ⟨(mem_regularSubalgebra_iff_analyticOnNhd hU).mpr hpos,
      (mem_regularSubalgebra_iff_analyticOnNhd hU).mpr hpos_inv⟩
  · have hpos : 0 ≤ divisorHom hU u := by
      rw [divisorHom_def]
      exact hnf_v.divisor_nonneg_iff_analyticOnNhd.mpr
        ((mem_regularSubalgebra_iff_analyticOnNhd hU).mp hreg)
    have hpos_inv : 0 ≤ divisorHom hU (-u) := by
      rw [hneg_def]
      exact hnf_inv.divisor_nonneg_iff_analyticOnNhd.mpr
        ((mem_regularSubalgebra_iff_analyticOnNhd hU).mp hreg_inv)
    rw [hneg] at hpos_inv
    exact le_antisymm (neg_nonneg.mp hpos_inv) hpos

/-- A unit `u` lies in the kernel of `divisorHom hU` iff its canonical normal form is analytic and
nowhere vanishing on `U`. -/
theorem mem_ker_divisorHom_iff_analyticOnNhd_and_ne_zero (hU : IsOpen U)
    (u : Additive (meromorphicCodiscrete 𝕜 U)ˣ) :
    u ∈ AddMonoidHom.ker (divisorHom hU) ↔
      AnalyticOnNhd 𝕜 (toNF hU (Additive.toMul u).val) U ∧
        ∀ x ∈ U, toNF hU (Additive.toMul u).val x ≠ 0 := by
  let v := Additive.toMul u
  have hnf := meromorphicNFOn_toNF hU v.val
  have hv_ord := (isUnit_iff_forall_order_ne_top hU v.val).mp v.isUnit
  rw [AddMonoidHom.mem_ker, divisorHom_def]
  refine ⟨fun hdiv ↦ ?_, fun ⟨_, hne⟩ ↦ ?_⟩
  · refine ⟨hnf.divisor_nonneg_iff_analyticOnNhd.mp hdiv.symm.le, fun x hx ↦ ?_⟩
    rw [← (hnf hx).meromorphicOrderAt_eq_zero_iff]
    have hx_div : MeromorphicOn.divisor (toNF hU v.val) U x = 0 := by rw [hdiv]; rfl
    rw [hnf.meromorphicOn.divisor_apply hx] at hx_div
    exact (WithTop.coe_untop₀_of_ne_top (hv_ord x hx)).symm.trans (by rw [hx_div, WithTop.coe_zero])
  · ext x
    by_cases hx : x ∈ U
    · rw [hnf.meromorphicOn.divisor_apply hx,
        (hnf hx).meromorphicOrderAt_eq_zero_iff.mpr (hne x hx)]
      rfl
    · simp [hx]

/-! ### Connected Open Domains and Disconnected Counterexample -/

/-- On a connected open set `U`, every nonzero `Φ : meromorphicCodiscrete 𝕜 U` has finite
meromorphic order at every point of `U`. -/
theorem order_toNF_ne_top_of_isConnected (hU : IsOpen U) (hconn : IsConnected U)
    {Φ : meromorphicCodiscrete 𝕜 U} (hΦ : Φ ≠ 0) {x : 𝕜} (hx : x ∈ U) :
    meromorphicOrderAt (toNF hU Φ) x ≠ ⊤ := by
  intro htop
  apply hΦ
  let F := toNF hU Φ
  have hF : MeromorphicOn F U := (meromorphicNFOn_toNF hU Φ).meromorphicOn
  rw [← mk_toNF hU Φ]
  have h0m : MeromorphicOn (fun _ : 𝕜 ↦ (0 : 𝕜)) U := analyticOnNhd_const.meromorphicOn
  have hzero : mk F hF = mk (fun _ : 𝕜 ↦ (0 : 𝕜)) h0m := by
    rw [mk_eq_mk_iff_forall_stalk hU]
    intro y hy
    rw [meromorphicGerms.mk_eq_mk_iff]
    exact meromorphicOrderAt_eq_top_iff.mp
      (hF.meromorphicOrderAt_eq_top_of_isPreconnected hconn.isPreconnected hx hy htop)
  exact hzero.trans mk_zero

/-- On any nonempty connected open set `U ⊆ 𝕜`, `meromorphicCodiscrete 𝕜 U` is a field. -/
@[instance_reducible]
def fieldOfIsConnected (hU : IsOpen U) (hconn : IsConnected U) :
    Field (meromorphicCodiscrete 𝕜 U) where
  exists_pair_ne := ⟨0, 1, fun h01 ↦ zero_ne_one <|
    algebraMap_injective_of_nonempty hU hconn.nonempty
      (by simpa only [map_zero, map_one] using h01)⟩
  mul_inv_cancel Φ hΦ :=
    mul_inv_cancel_of_forall_order_ne_top hU fun _ hx ↦
      order_toNF_ne_top_of_isConnected hU hconn hΦ hx
  inv_zero := Subtype.ext <| by
    rw [coe_inv, ZeroMemClass.coe_zero, ← Germ.coe_zero, ← Germ.coe_inv]
    exact Germ.coe_eq.mpr (.of_forall fun _ ↦ inv_zero)
  nnratCast q := algebraMap 𝕜 _ (q : 𝕜)
  nnratCast_def q := by
    apply Subtype.ext; apply Germ.coe_eq.mpr
    exact .of_forall fun _ ↦ by simpa [div_eq_mul_inv] using (NNRat.cast_def q : (q : 𝕜) = _)
  ratCast q := algebraMap 𝕜 _ (q : 𝕜)
  ratCast_def q := by
    apply Subtype.ext; apply Germ.coe_eq.mpr
    exact .of_forall fun _ ↦ by simpa [div_eq_mul_inv] using (Rat.cast_def q : (q : 𝕜) = _)
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

/-- Over any connected nontrivially normed field `𝕜` (in particular `ℝ` and `ℂ`), the whole-space
codiscrete meromorphic algebra `meromorphicCodiscrete 𝕜 Set.univ` is a field. -/
instance instFieldUniv [ConnectedSpace 𝕜] :
    Field (meromorphicCodiscrete 𝕜 (Set.univ : Set 𝕜)) :=
  fieldOfIsConnected isOpen_univ isConnected_univ

/-- Over any nontrivially normed field `𝕜`, scalars act faithfully on
`meromorphicCodiscrete 𝕜 Set.univ`. -/
instance instFaithfulSMulUniv :
    FaithfulSMul 𝕜 (meromorphicCodiscrete 𝕜 (Set.univ : Set 𝕜)) :=
  (faithfulSMul_iff_algebraMap_injective 𝕜 _).mpr
    (algebraMap_injective_of_nonempty isOpen_univ univ_nonempty)

/-- On a connected open set `U`, every stalk homomorphism `stalkAlgHom hU hx` (`x ∈ U`) is
injective. -/
theorem stalkAlgHom_injective_of_isConnected (hU : IsOpen U) (hconn : IsConnected U)
    {x : 𝕜} (hx : x ∈ U) : Injective (stalkAlgHom hU hx) := by
  let _ : Field (meromorphicCodiscrete 𝕜 U) := fieldOfIsConnected hU hconn
  exact RingHom.injective (stalkAlgHom hU hx).toRingHom

end meromorphicCodiscrete

end AlgebraAndNormalForm

namespace meromorphicCodiscrete

private lemma analyticOnNhd_indicator_of_disjoint_open {A B : Set ℂ}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) :
    AnalyticOnNhd ℂ (by classical exact A.indicator (1 : ℂ → ℂ)) (A ∪ B) := by
  classical
  rintro z (hz | hz)
  · have hev : A.indicator (1 : ℂ → ℂ) =ᶠ[𝓝 z] (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hA.mem_nhds hz] with w hw using Set.indicator_of_mem hw 1
    exact (analyticAt_congr hev).mpr analyticAt_const
  · have hev : A.indicator (1 : ℂ → ℂ) =ᶠ[𝓝 z] (fun _ ↦ (0 : ℂ)) := by
      filter_upwards [hB.mem_nhds hz] with w hw
        using Set.indicator_of_notMem (Set.disjoint_right.mp hAB hw) 1
    exact (analyticAt_congr hev).mpr analyticAt_const

private lemma mk_indicator_ne_zero_of_mem_open {A U : Set ℂ} (hA : IsOpen A) (hU : IsOpen U)
    {c : ℂ} (hcA : c ∈ A) (hcU : c ∈ U)
    (hm : MeromorphicOn (by classical exact A.indicator (1 : ℂ → ℂ)) U) :
    mk (by classical exact A.indicator (1 : ℂ → ℂ)) hm ≠ 0 := by
  classical
  intro h0
  have hst := congrArg (stalkAlgHom hU hcU) h0
  rw [stalkAlgHom_mk, map_zero, ← meromorphicGerms.mk_zero, meromorphicGerms.mk_eq_mk_iff] at hst
  have hev1 : A.indicator (1 : ℂ → ℂ) =ᶠ[𝓝[≠] c] 1 := by
    filter_upwards [nhdsWithin_le_nhds (hA.mem_nhds hcA)] with w hw using Set.indicator_of_mem hw 1
  obtain ⟨w, hw1, hw0⟩ := (hev1.and hst).exists
  exact one_ne_zero (hw1.symm.trans hw0)

/-- **Disconnected domain counterexample.** On the disconnected open union
`U = ball (0 : ℂ) 1 ∪ ball (3 : ℂ) 1`, `meromorphicCodiscrete ℂ U` contains two nonzero idempotents
whose product vanishes. -/
theorem exists_idempotent_zeroDivisors_union_balls :
    let U : Set ℂ := ball (0 : ℂ) 1 ∪ ball (3 : ℂ) 1
    ∃ Φ₁ Φ₂ : meromorphicCodiscrete ℂ U,
      Φ₁ ≠ 0 ∧ Φ₂ ≠ 0 ∧ Φ₁ ^ 2 = Φ₁ ∧ Φ₂ ^ 2 = Φ₂ ∧ Φ₁ * Φ₂ = 0 := by
  intro U
  have hU : IsOpen U := isOpen_ball.union isOpen_ball
  have hdisj : Disjoint (ball (0 : ℂ) 1) (ball (3 : ℂ) 1) :=
    Metric.ball_disjoint_ball (by rw [dist_zero_left]; norm_num)
  classical
  have han₁ : AnalyticOnNhd ℂ ((ball (0 : ℂ) 1).indicator (1 : ℂ → ℂ)) U :=
    analyticOnNhd_indicator_of_disjoint_open isOpen_ball isOpen_ball hdisj
  have han₂ : AnalyticOnNhd ℂ ((ball (3 : ℂ) 1).indicator (1 : ℂ → ℂ)) U := by
    rw [show U = ball (3 : ℂ) 1 ∪ ball (0 : ℂ) 1 from Set.union_comm _ _]
    exact analyticOnNhd_indicator_of_disjoint_open isOpen_ball isOpen_ball hdisj.symm
  let Φ₁ : meromorphicCodiscrete ℂ U := mk _ han₁.meromorphicOn
  let Φ₂ : meromorphicCodiscrete ℂ U := mk _ han₂.meromorphicOn
  refine ⟨Φ₁, Φ₂,
    mk_indicator_ne_zero_of_mem_open isOpen_ball hU (mem_ball_self zero_lt_one)
      (Or.inl (mem_ball_self zero_lt_one)) han₁.meromorphicOn,
    mk_indicator_ne_zero_of_mem_open isOpen_ball hU (mem_ball_self zero_lt_one)
      (Or.inr (mem_ball_self zero_lt_one)) han₂.meromorphicOn, ?_, ?_, ?_⟩
  · apply Subtype.ext; rw [SubmonoidClass.coe_pow, sq, coe_mk, ← Germ.coe_mul]
    exact Germ.coe_eq.mpr (.of_forall fun z ↦ by by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [hz])
  · apply Subtype.ext; rw [SubmonoidClass.coe_pow, sq, coe_mk, ← Germ.coe_mul]
    exact Germ.coe_eq.mpr (.of_forall fun z ↦ by by_cases hz : z ∈ ball (3 : ℂ) 1 <;> simp [hz])
  · apply Subtype.ext
    rw [Subalgebra.coe_mul, coe_mk, coe_mk, ZeroMemClass.coe_zero, ← Germ.coe_mul, ← Germ.coe_zero]
    refine Germ.coe_eq.mpr (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [hz, Set.disjoint_left.mp hdisj hz]
    · simp [hz]

/-- On the disconnected open set `ball (0 : ℂ) 1 ∪ ball (3 : ℂ) 1`, the codiscrete meromorphic
algebra is not an integral domain. -/
theorem not_isDomain_union_balls :
    ¬ IsDomain (meromorphicCodiscrete ℂ (ball (0 : ℂ) 1 ∪ ball (3 : ℂ) 1)) := by
  intro hdom
  obtain ⟨Φ₁, Φ₂, h1, h2, _, _, hmul⟩ := exists_idempotent_zeroDivisors_union_balls
  exact h2 (hdom.mul_left_cancel_of_ne_zero h1 (hmul.trans (mul_zero Φ₁).symm))

/-! ### Codiscrete Derivation, Constant Kernel, and Differential Wronskians -/

section DerivationHelper

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private def derivGermFun (U : Set 𝕜) (f : 𝕜 → 𝕜) : Germ (codiscreteWithin U) 𝕜 := by
  classical exact if MeromorphicOn f U then (deriv f : Germ (codiscreteWithin U) 𝕜) else 0

private lemma derivGermFun_of_meromorphicOn {U : Set 𝕜} {f : 𝕜 → 𝕜} (hf : MeromorphicOn f U) :
    derivGermFun U f = (deriv f : Germ (codiscreteWithin U) 𝕜) := by
  classical simp [derivGermFun, hf]

private lemma derivGermFun_of_not_meromorphicOn {U : Set 𝕜} {f : 𝕜 → 𝕜}
    (hf : ¬ MeromorphicOn f U) : derivGermFun U f = 0 := by
  classical simp [derivGermFun, hf]

private lemma derivGermFun_congr {U : Set 𝕜} (hU : IsOpen U) {f g : 𝕜 → 𝕜}
    (hfg : f =ᶠ[codiscreteWithin U] g) : derivGermFun U f = derivGermFun U g := by
  by_cases hf : MeromorphicOn f U
  · have hg : MeromorphicOn g U := hf.congr_codiscreteWithin hfg hU
    rw [derivGermFun_of_meromorphicOn hf, derivGermFun_of_meromorphicOn hg, Germ.coe_eq]
    exact hf.deriv_eventuallyEq_codiscreteWithin hg hfg
  · have hg : ¬ MeromorphicOn g U := (meromorphicOn_congr_codiscreteWithin hfg hU).not.mp hf
    rw [derivGermFun_of_not_meromorphicOn hf, derivGermFun_of_not_meromorphicOn hg]

end DerivationHelper

section Derivation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {U : Set 𝕜}

private def differentiate (hU : IsOpen U) (Φ : meromorphicCodiscrete 𝕜 U) :
    meromorphicCodiscrete 𝕜 U :=
  ⟨Germ.liftOn (Φ : Germ (codiscreteWithin U) 𝕜) (derivGermFun U)
    (fun _ _ hfg ↦ derivGermFun_congr hU hfg), by
      obtain ⟨f, hf, hΦ⟩ := mem_meromorphicCodiscrete_iff.mp Φ.property
      rw [← hΦ]
      change derivGermFun U f ∈ meromorphicCodiscrete 𝕜 U
      rw [derivGermFun_of_meromorphicOn hf]
      exact mem_meromorphicCodiscrete_iff.mpr ⟨deriv f, hf.deriv, rfl⟩⟩

private lemma differentiate_mk (hU : IsOpen U) {f : 𝕜 → 𝕜} (hf : MeromorphicOn f U) :
    differentiate hU (mk f hf) = mk (deriv f) hf.deriv := by
  apply Subtype.ext
  have hval : ((differentiate hU (mk f hf) : meromorphicCodiscrete 𝕜 U) :
      Germ (codiscreteWithin U) 𝕜) =
      Germ.liftOn (mk f hf : Germ (codiscreteWithin U) 𝕜) (derivGermFun U)
        (fun _ _ hfg ↦ derivGermFun_congr hU hfg) := by rw [differentiate]
  rw [hval, coe_mk, coe_mk]
  exact derivGermFun_of_meromorphicOn hf

/-- The `𝕜`-derivation on `meromorphicCodiscrete 𝕜 U` induced by differentiating meromorphic
representatives on an open set `U` over a complete nontrivially normed field `𝕜`. -/
def derivation (hU : IsOpen U) :
    Derivation 𝕜 (meromorphicCodiscrete 𝕜 U) (meromorphicCodiscrete 𝕜 U) where
  toFun := differentiate hU
  map_add' Φ Ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_mk Φ
    obtain ⟨g, hg, rfl⟩ := exists_mk Ψ
    rw [← mk_add, differentiate_mk, differentiate_mk, differentiate_mk, ← mk_add,
      mk_eq_mk_iff_forall_stalk hU]
    intro x hx
    rw [meromorphicGerms.mk_eq_mk_iff]
    filter_upwards [(hf x hx).eventually_analyticAt, (hg x hx).eventually_analyticAt]
      with z hfz hgz using deriv_add hfz.differentiableAt hgz.differentiableAt
  map_smul' c Φ := by
    obtain ⟨f, hf, rfl⟩ := exists_mk Φ
    rw [RingHom.id_apply, ← mk_smul, differentiate_mk, differentiate_mk, ← mk_smul, mk_eq_mk_iff]
    exact .of_forall fun z ↦ deriv_const_smul_field c f
  map_one_eq_zero' := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mk_one, differentiate_mk, ← mk_zero, mk_eq_mk_iff]
    exact .of_forall fun z ↦ deriv_const z (1 : 𝕜)
  leibniz' Φ Ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_mk Φ
    obtain ⟨g, hg, rfl⟩ := exists_mk Ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [← mk_mul, differentiate_mk, differentiate_mk, differentiate_mk, ← mk_mul, ← mk_mul,
      ← mk_add, mk_eq_mk_iff_forall_stalk hU]
    intro x hx
    rw [meromorphicGerms.mk_eq_mk_iff]
    filter_upwards [(hf x hx).eventually_analyticAt, (hg x hx).eventually_analyticAt]
      with z hfz hgz
    rw [deriv_mul hfz.differentiableAt hgz.differentiableAt]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring

/-- Applying `derivation hU` to `mk f hf` yields the codiscrete class of `deriv f`. -/
@[simp, grind =]
theorem derivation_mk (hU : IsOpen U) {f : 𝕜 → 𝕜} (hf : MeromorphicOn f U) :
    derivation hU (mk f hf) = mk (deriv f) hf.deriv :=
  differentiate_mk hU hf

/-- Definitional characterization of `derivation hU` on underlying germs of meromorphic
representatives. -/
theorem derivation_def (hU : IsOpen U) {Φ : meromorphicCodiscrete 𝕜 U} {f : 𝕜 → 𝕜}
    (hf : MeromorphicOn f U) (hΦ : (Φ : Germ (codiscreteWithin U) 𝕜) = f) :
    ((derivation hU Φ : meromorphicCodiscrete 𝕜 U) : Germ (codiscreteWithin U) 𝕜) = deriv f := by
  have hmk : Φ = mk f hf := Subtype.ext (hΦ.trans (coe_mk f hf).symm)
  rw [hmk, derivation_mk, coe_mk]

/-- Stalk homomorphisms intertwine the domain derivation `derivation hU` with the local germ
derivation `meromorphicGerms.derivation`. -/
@[simp]
theorem stalkAlgHom_derivation (hU : IsOpen U) {x : 𝕜} (hx : x ∈ U)
    (Φ : meromorphicCodiscrete 𝕜 U) :
    stalkAlgHom hU hx (derivation hU Φ) =
      meromorphicGerms.derivation (stalkAlgHom hU hx Φ) := by
  obtain ⟨f, hf, rfl⟩ := exists_mk Φ
  rw [derivation_mk, stalkAlgHom_mk, stalkAlgHom_mk, meromorphicGerms.derivation_mk]

/-- Over a complete characteristic-zero nontrivially normed field `𝕜`, on any nonempty connected
open set `U`, the kernel of `derivation hU` consists precisely of scalar constants. -/
theorem derivation_eq_zero_iff_exists_algebraMap [CharZero 𝕜] (hU : IsOpen U)
    (hconn : IsConnected U) {Φ : meromorphicCodiscrete 𝕜 U} :
    derivation hU Φ = 0 ↔ ∃ c : 𝕜, algebraMap 𝕜 (meromorphicCodiscrete 𝕜 U) c = Φ := by
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hinj := stalkAlgHom_injective_of_isConnected hU hconn hx
  rw [← map_eq_zero_iff (stalkAlgHom hU hx) hinj, stalkAlgHom_derivation,
    meromorphicGerms.derivation_eq_zero_iff_exists_algebraMap]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, hinj (by rw [AlgHom.commutes, hc])⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc, AlgHom.commutes]⟩⟩

/-- **Wronskian linear-independence criterion on connected open domains.** Over a complete
characteristic-zero nontrivially normed field `𝕜` and a nonempty connected open set `U ⊆ 𝕜`, the
Wronskian of `Φ : Fin m → meromorphicCodiscrete 𝕜 U` is nonzero iff `Φ` is `𝕜`-linearly
independent. -/
theorem wronskian_derivation_ne_zero_iff [CharZero 𝕜] (hU : IsOpen U) (hconn : IsConnected U)
    {m : ℕ} (Φ : Fin m → meromorphicCodiscrete 𝕜 U) :
    (derivation hU).wronskian Φ ≠ 0 ↔ LinearIndependent 𝕜 Φ := by
  have _ : FaithfulSMul 𝕜 (meromorphicCodiscrete 𝕜 U) :=
    (faithfulSMul_iff_algebraMap_injective 𝕜 (meromorphicCodiscrete 𝕜 U)).mpr
      (algebraMap_injective_of_nonempty hU hconn.nonempty)
  let _ : Field (meromorphicCodiscrete 𝕜 U) := fieldOfIsConnected hU hconn
  exact (derivation hU).wronskian_ne_zero_iff
    (fun _ hy ↦ (derivation_eq_zero_iff_exists_algebraMap hU hconn).mp hy) Φ

end Derivation


/-! ### Global Holomorphic Fraction-Field Identification and Non-Vacuity Witnesses on `ℂ` -/

/-- **Global quotient representation as a fraction field on `ℂ`.** The whole-plane codiscrete
meromorphic field `meromorphicCodiscrete ℂ Set.univ` is the fraction field of its regular
subalgebra `regularSubalgebra (isOpen_univ : IsOpen (Set.univ : Set ℂ))` of entire functions. -/
instance instIsFractionRingUnivComplex :
    IsFractionRing (regularSubalgebra (isOpen_univ : IsOpen (Set.univ : Set ℂ)))
      (meromorphicCodiscrete ℂ (Set.univ : Set ℂ)) := by
  refine IsFractionRing.of_field (regularSubalgebra (isOpen_univ : IsOpen (Set.univ : Set ℂ)))
    (meromorphicCodiscrete ℂ (Set.univ : Set ℂ)) fun Φ ↦ ?_
  obtain ⟨f, hf, rfl⟩ := exists_mk Φ
  obtain ⟨g, h, hg, hh, hh_ne, _, hcod, _⟩ :=
    Meromorphic.exists_entire_div_codiscrete (meromorphicOn_univ.mp hf)
  have hg_an : AnalyticOnNhd ℂ g Set.univ := fun z _ ↦ hg.analyticAt z
  have hh_an : AnalyticOnNhd ℂ h Set.univ := fun z _ ↦ hh.analyticAt z
  let G : regularSubalgebra (isOpen_univ : IsOpen (Set.univ : Set ℂ)) :=
    ⟨mk g hg_an.meromorphicOn,
      (mem_regularSubalgebra_iff_exists_analyticOnNhd isOpen_univ).mpr ⟨g, hg_an, rfl⟩⟩
  let H : regularSubalgebra (isOpen_univ : IsOpen (Set.univ : Set ℂ)) :=
    ⟨mk h hh_an.meromorphicOn,
      (mem_regularSubalgebra_iff_exists_analyticOnNhd isOpen_univ).mpr ⟨h, hh_an, rfl⟩⟩
  have hH_ne : (H : meromorphicCodiscrete ℂ (Set.univ : Set ℂ)) ≠ 0 := by
    obtain ⟨z₀, hz₀⟩ := hh_ne
    intro h0
    have hst := congrArg (stalkAlgHom isOpen_univ (mem_univ z₀)) h0
    rw [stalkAlgHom_mk, map_zero, ← meromorphicGerms.mk_zero, meromorphicGerms.mk_eq_mk_iff] at hst
    have hcont : h =ᶠ[𝓝 z₀] 0 :=
      (hh.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        continuousAt_const).mp hst
    exact hz₀ hcont.eq_of_nhds
  refine ⟨G, H, ?_⟩
  change mk f hf = (G : meromorphicCodiscrete ℂ Set.univ) / (H : meromorphicCodiscrete ℂ Set.univ)
  rw [eq_div_iff hH_ne]
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_mk, coe_mk, coe_mk, ← Germ.coe_mul, Germ.coe_eq]
  have hh_cod : ∀ᶠ z in Filter.codiscreteWithin (Set.univ : Set ℂ), h z ≠ 0 := by
    have hh_fin : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt h z ≠ ⊤ := fun z _ ↦
      hh_an.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
        (let ⟨w, hw⟩ := hh_ne; ⟨w, mem_univ w, hw⟩) (mem_univ z)
    exact hh_an.meromorphicOn.codiscreteWithin_setOfPred_ne_zero hh_fin
  have hcod' : f =ᶠ[Filter.codiscreteWithin (Set.univ : Set ℂ)] g / h := hcod
  filter_upwards [hcod', hh_cod] with z hfz hhz
  simp only [Pi.mul_apply, Pi.div_apply] at hfz ⊢
  rw [hfz, div_mul_cancel₀ _ hhz]

/-- Every element of `meromorphicCodiscrete ℂ Set.univ` is a quotient `G / H` of two elements of
`regularSubalgebra isOpen_univ` with `H ≠ 0`. -/
theorem exists_regularSubalgebra_div_univ_complex
    (Φ : meromorphicCodiscrete ℂ (Set.univ : Set ℂ)) :
    ∃ (G H : regularSubalgebra (isOpen_univ : IsOpen (Set.univ : Set ℂ))),
      H ≠ 0 ∧
        Φ = (G : meromorphicCodiscrete ℂ Set.univ) / (H : meromorphicCodiscrete ℂ Set.univ) := by
  obtain ⟨G, H, hH_mem, hdiv⟩ := IsFractionRing.div_surjective
    (A := regularSubalgebra (isOpen_univ : IsOpen (Set.univ : Set ℂ))) Φ
  exact ⟨G, H, nonZeroDivisors.ne_zero hH_mem, hdiv.symm⟩

/-- Concrete positive Wronskian witness on `meromorphicCodiscrete ℂ Set.univ`: the pair
`![1, [id]]` has Wronskian `1 ≠ 0` and is `ℂ`-linearly independent. -/
theorem wronskian_one_id_univ_complex :
    let zId : meromorphicCodiscrete ℂ (Set.univ : Set ℂ) :=
      mk (id : ℂ → ℂ) analyticOnNhd_id.meromorphicOn
    (derivation (isOpen_univ : IsOpen (Set.univ : Set ℂ))).wronskian ![1, zId] = 1 ∧
      LinearIndependent ℂ ![1, zId] := by
  intro zId
  have hderiv_id : derivation (isOpen_univ : IsOpen (Set.univ : Set ℂ)) zId = 1 := by
    rw [derivation_mk, ← mk_one, mk_eq_mk_iff]
    exact .of_forall fun _ ↦ deriv_id _
  have hw : (derivation (isOpen_univ : IsOpen (Set.univ : Set ℂ))).wronskian ![1, zId] = 1 := by
    rw [Derivation.wronskian_def, Matrix.det_fin_two]
    simp [hderiv_id]
  refine ⟨hw, (wronskian_derivation_ne_zero_iff isOpen_univ isConnected_univ _).mp ?_⟩
  rw [hw]
  exact one_ne_zero

/-- Concrete negative Wronskian witness on `meromorphicCodiscrete ℂ Set.univ`: the linearly
dependent pair `![[id], 2 • [id]]` has vanishing Wronskian and is not `ℂ`-linearly independent. -/
theorem wronskian_id_two_smul_univ_complex_eq_zero :
    let zId : meromorphicCodiscrete ℂ (Set.univ : Set ℂ) :=
      mk (id : ℂ → ℂ) analyticOnNhd_id.meromorphicOn
    (derivation (isOpen_univ : IsOpen (Set.univ : Set ℂ))).wronskian ![zId, (2 : ℂ) • zId] = 0 ∧
      ¬ LinearIndependent ℂ ![zId, (2 : ℂ) • zId] := by
  intro zId
  have hderiv_id : derivation (isOpen_univ : IsOpen (Set.univ : Set ℂ)) zId = 1 := by
    rw [derivation_mk, ← mk_one, mk_eq_mk_iff]
    exact .of_forall fun _ ↦ deriv_id _
  have hw :
      (derivation (isOpen_univ : IsOpen (Set.univ : Set ℂ))).wronskian
        ![zId, (2 : ℂ) • zId] = 0 := by
    rw [Derivation.wronskian_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.iterate_zero_apply,
      Function.iterate_one]
    rw [Derivation.map_smul, hderiv_id, Algebra.smul_def, Algebra.smul_def]
    ring
  exact ⟨hw, fun hli ↦
    (wronskian_derivation_ne_zero_iff isOpen_univ isConnected_univ _).mpr hli hw⟩

end meromorphicCodiscrete

end TauCeti
