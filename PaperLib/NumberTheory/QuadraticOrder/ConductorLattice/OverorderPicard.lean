module

public import TauCeti.NumberTheory.NumberField.Global.Orders.NarrowPic.RayClass
public import TauCeti.NumberTheory.NumberField.Global.Orders.Overorder
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral

/-!
# Functorial Overorder Picard Surjections and Relative Class Number Formula

This module establishes functoriality and surjectivity of the wide and narrow Picard extension
homomorphisms $\mathrm{Pic}(\mathcal{O}) \twoheadrightarrow \mathrm{Pic}(\mathcal{O}')$ and
$\mathrm{Pic}^+(\mathcal{O}) \twoheadrightarrow \mathrm{Pic}^+(\mathcal{O}')$ along arbitrary
inclusions $\mathcal{O} \subseteq \mathcal{O}'$ of orders in a number field $K$ (building on
`TauCeti.NumberTheory.NumberField.Global.Orders.Overorder`), introduces the
order unit subgroup `orderUnitRange` inside $\mathcal{O}_K^\times$ with its multiplicative index
tower, and proves the relative Picard cardinality formula connecting $|\mathrm{Pic}(\mathcal{O}_f)|$
and $|\mathrm{Pic}(\mathcal{O}_g)|$ for $g \mid f$ in a quadratic number field.

## Main declarations

- `TauCeti.GlobalNumberFields.NumberFieldOrder.mapInvertible_ofLE_contraction`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.narrowConductorModulus_dvd_narrowConductorModulus`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.mapNarrowPic_ofLE_narrowPicClass`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.mapNarrowPic_ofLE_comp_rayClassToNarrowPic`:
  compatibility of ideal contraction and narrow ray class surjections along $\mathcal{O} \subseteq
  \mathcal{O}'$.
- `TauCeti.GlobalNumberFields.NumberFieldOrder.mapNarrowPic_ofLE_surjective`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.Hom.ofLE_comp`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.mapPic_ofLE_comp`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.mapNarrowPic_ofLE_comp`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_pic_dvd_of_le`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_narrowPic_dvd_of_le`: functorial Picard
  surjectivity and class-number divisibility along order inclusions.
- `TauCeti.GlobalNumberFields.NumberFieldOrder.orderUnitRange`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.orderUnitRange_mono`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.relIndex_orderUnitRange_mul_index`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_pic_intAddMulOrder_mul_relIndex_mul_prod_eq`:
  unit-index tower and relative Picard cardinality identity for quadratic overorders.
-/

@[expose] public section

open scoped _root_.NumberField

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

section OverorderPicard

variable {K : Type*} [Field K] [NumberField K]

/-- Along an inclusion $\mathcal{O} \subseteq \mathcal{O}'$ of orders in an arbitrary number field
$K$, extending the contraction $J \cap \mathcal{O}$ of any maximal-order ideal $J$ coprime to
$\mathfrak{f}(\mathcal{O})$ recovers $J \cap \mathcal{O}'$ as an invertible fractional
$\mathcal{O}'$-ideal. -/
theorem mapInvertible_ofLE_contraction {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra)
    (J : integralIdealsPrimeTo O.conductorModulus) :
    (Hom.ofLE h).mapInvertible
      (O.integralIdealsAwayConductorToInvertible
        (O.integralIdealsAwayConductorEquiv.symm J)) =
      O'.integralIdealsAwayConductorToInvertible
        (O'.integralIdealsAwayConductorEquiv.symm
          (integralIdealsPrimeToInclusion (conductorModulus_dvd_conductorModulus h) J)) := by
  ext x : 2
  rw [Hom.coe_mapInvertible, Hom.mem_mapFractionalIdeal_iff,
    O'.coe_integralIdealsAwayConductorToInvertible_apply,
    mem_coeIdeal_map_toRingOfIntegersEquiv]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      rw [SetLike.mem_coe, O.coe_integralIdealsAwayConductorToInvertible_apply,
        mem_coeIdeal_map_toRingOfIntegersEquiv] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [coe_integralIdealsAwayConductorEquiv_symm_apply, Ideal.mem_comap] at hz
      refine ⟨⟨z.val, toRingOfIntegers_le_toRingOfIntegers_iff.mpr h z.property⟩, ?_, by simp⟩
      rw [coe_integralIdealsAwayConductorEquiv_symm_apply,
        coe_integralIdealsPrimeToInclusion, Ideal.mem_comap]
      exact hz
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ hy₁ hy₂ =>
      obtain ⟨z₁, hz₁, rfl⟩ := hy₁; obtain ⟨z₂, hz₂, rfl⟩ := hy₂
      exact ⟨z₁ + z₂, add_mem hz₁ hz₂, by simp⟩
    | smul a _ _ hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨O'.toRingOfIntegersEquiv.symm a * z, Ideal.mul_mem_left _ _ hz,
        by simp [Subalgebra.smul_def]⟩
  · rintro ⟨z, hz, rfl⟩
    rw [coe_integralIdealsAwayConductorEquiv_symm_apply,
      coe_integralIdealsPrimeToInclusion, Ideal.mem_comap] at hz
    have hcop := ((O.mem_integralIdealsAwayConductor_iff).mp
      (O.integralIdealsAwayConductorEquiv.symm J).property).2
    obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hcop)
    rw [Ideal.mem_comap] at hc
    set S := Submodule.span O'.toSubalgebra
      (Hom.ofLE h ''
        (O.integralIdealsAwayConductorToInvertible
          (O.integralIdealsAwayConductorEquiv.symm J) : Set K))
    have hzu : ((z : 𝓞 K) : K) * ((u : 𝓞 K) : K) ∈ S := by
      have hm := Submodule.smul_mem S (O'.toRingOfIntegersEquiv z)
        (Submodule.subset_span ⟨((u : 𝓞 K) : K), by
          rw [SetLike.mem_coe, O.coe_integralIdealsAwayConductorToInvertible_apply,
            mem_coeIdeal_map_toRingOfIntegersEquiv]
          exact ⟨u, hu, rfl⟩, Hom.ofLE_apply h _⟩)
      simpa [Subalgebra.smul_def] using hm
    have hzc_memO : (z : 𝓞 K) * (c : 𝓞 K) ∈ O.toRingOfIntegers := by
      rw [mem_toRingOfIntegers, mul_comm]
      exact (O.mem_conductor_iff (c : 𝓞 K)).mp hc (z : 𝓞 K)
    have hzc : ((z : 𝓞 K) : K) * ((c : 𝓞 K) : K) ∈ S := by
      refine Submodule.subset_span ⟨((z : 𝓞 K) : K) * ((c : 𝓞 K) : K), ?_, Hom.ofLE_apply h _⟩
      rw [SetLike.mem_coe, O.coe_integralIdealsAwayConductorToInvertible_apply,
        mem_coeIdeal_map_toRingOfIntegersEquiv]
      refine ⟨⟨(z : 𝓞 K) * (c : 𝓞 K), hzc_memO⟩, ?_, by simp⟩
      rw [coe_integralIdealsAwayConductorEquiv_symm_apply, Ideal.mem_comap]
      exact (J : Ideal (𝓞 K)).mul_mem_right (c : 𝓞 K) hz
    have h1 : ((u : 𝓞 K) : K) + ((c : 𝓞 K) : K) = 1 := by
      simpa using congrArg (fun t : O.toRingOfIntegers ↦ ((t : 𝓞 K) : K)) huc
    have hsum : ((z : 𝓞 K) : K) =
        ((z : 𝓞 K) : K) * ((u : 𝓞 K) : K) + ((z : 𝓞 K) : K) * ((c : 𝓞 K) : K) := by
      linear_combination ((z : 𝓞 K) : K) * h1.symm
    rw [hsum]; exact add_mem hzu hzc

/-- Narrow conductor modulus divisibility along an order inclusion $\mathcal{O} \subseteq
\mathcal{O}'$. -/
theorem narrowConductorModulus_dvd_narrowConductorModulus {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    O'.narrowConductorModulus ∣ O.narrowConductorModulus := by
  refine Modulus.dvd_iff.mpr ⟨Ideal.dvd_iff_le.mpr ?_, fun w _ ↦
    O.mem_narrowConductorModulus_infinitePart w⟩
  rw [narrowConductorModulus_finitePart, narrowConductorModulus_finitePart]
  exact conductor_mono h

/-- Extension on narrow Picard classes commutes with contraction of conductor-coprime ideals along
$\mathcal{O} \subseteq \mathcal{O}'$. -/
theorem mapNarrowPic_ofLE_narrowPicClass {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra)
    (J : integralIdealsPrimeTo O.narrowConductorModulus) :
    (Hom.ofLE h).mapNarrowPic (O.narrowPicClass J) =
      O'.narrowPicClass
        (integralIdealsPrimeToInclusion
          (narrowConductorModulus_dvd_narrowConductorModulus h) J) := by
  rw [O.narrowPicClass_apply, Hom.mapNarrowPic_mk,
    mapInvertible_ofLE_contraction h
      (integralIdealsPrimeToInclusion O.conductorModulus_dvd_narrowConductorModulus J),
    O'.narrowPicClass_apply]
  congr 3; ext1; simp only [coe_integralIdealsPrimeToInclusion]

/-- Compatibility of `rayClassToNarrowPic` with the ray class transition map along an inclusion of
orders $\mathcal{O} \subseteq \mathcal{O}'$. -/
theorem mapNarrowPic_ofLE_comp_rayClassToNarrowPic {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    (Hom.ofLE h).mapNarrowPic.comp O.rayClassToNarrowPic =
      O'.rayClassToNarrowPic.comp
        (classMap (narrowConductorModulus_dvd_narrowConductorModulus h)) := by
  refine MonoidHom.ext fun r ↦ ?_
  obtain ⟨J, rfl⟩ := idealClass_surjective O.narrowConductorModulus r
  rw [MonoidHom.comp_apply, O.rayClassToNarrowPic_idealClass,
    mapNarrowPic_ofLE_narrowPicClass h J, MonoidHom.comp_apply, classMap_idealClass,
    O'.rayClassToNarrowPic_idealClass]

/-- For any inclusion $\mathcal{O} \subseteq \mathcal{O}'$ of orders in an arbitrary number field
$K$, the induced homomorphism $\mathrm{Pic}^+(\mathcal{O}) \to \mathrm{Pic}^+(\mathcal{O}')$ is
surjective. -/
theorem mapNarrowPic_ofLE_surjective {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    Function.Surjective (Hom.ofLE h).mapNarrowPic := by
  intro c
  obtain ⟨r, rfl⟩ := O'.rayClassToNarrowPic_surjective c
  obtain ⟨r₀, rfl⟩ := classMap_surjective (narrowConductorModulus_dvd_narrowConductorModulus h) r
  exact ⟨O.rayClassToNarrowPic r₀,
    DFunLike.congr_fun (mapNarrowPic_ofLE_comp_rayClassToNarrowPic h) r₀⟩

/-- Composition of inclusion morphisms `Hom.ofLE` equals the inclusion morphism of the transitive
inclusion. -/
@[simp]
theorem Hom.ofLE_comp {O O' O'' : NumberFieldOrder K}
    (h₁ : O.toSubalgebra ≤ O'.toSubalgebra) (h₂ : O'.toSubalgebra ≤ O''.toSubalgebra) :
    (Hom.ofLE h₂).comp (Hom.ofLE h₁) = Hom.ofLE (h₁.trans h₂) := by ext x; simp

/-- Composition compatibility of wide Picard extension maps along $\mathcal{O} \subseteq
\mathcal{O}' \subseteq \mathcal{O}''$. -/
@[simp]
theorem mapPic_ofLE_comp {O O' O'' : NumberFieldOrder K}
    (h₁ : O.toSubalgebra ≤ O'.toSubalgebra) (h₂ : O'.toSubalgebra ≤ O''.toSubalgebra) :
    (Hom.ofLE h₂).mapPic.comp (Hom.ofLE h₁).mapPic = (Hom.ofLE (h₁.trans h₂)).mapPic := by
  rw [← Hom.mapPic_comp, Hom.ofLE_comp]

/-- Composition compatibility of narrow Picard extension maps along $\mathcal{O} \subseteq
\mathcal{O}' \subseteq \mathcal{O}''$. -/
@[simp]
theorem mapNarrowPic_ofLE_comp {O O' O'' : NumberFieldOrder K}
    (h₁ : O.toSubalgebra ≤ O'.toSubalgebra) (h₂ : O'.toSubalgebra ≤ O''.toSubalgebra) :
    (Hom.ofLE h₂).mapNarrowPic.comp (Hom.ofLE h₁).mapNarrowPic =
      (Hom.ofLE (h₁.trans h₂)).mapNarrowPic := by
  rw [← Hom.mapNarrowPic_comp, Hom.ofLE_comp]

/-- For any inclusion $\mathcal{O} \subseteq \mathcal{O}'$ of orders in a number field $K$, the
wide Picard number $|\mathrm{Pic}(\mathcal{O}')|$ divides $|\mathrm{Pic}(\mathcal{O})|$. -/
theorem card_pic_dvd_of_le {O O' : NumberFieldOrder K} (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    Nat.card (Pic O') ∣ Nat.card (Pic O) :=
  ⟨Nat.card (Hom.ofLE h).mapPic.ker, (card_pic_eq_card_ker_mapPic_ofLE_mul h).trans (mul_comm _ _)⟩

/-- For any inclusion $\mathcal{O} \subseteq \mathcal{O}'$ of orders in a number field $K$, the
narrow Picard number $|\mathrm{Pic}^+(\mathcal{O}')|$ divides $|\mathrm{Pic}^+(\mathcal{O})|$. -/
theorem card_narrowPic_dvd_of_le {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    Nat.card (NarrowPic O') ∣ Nat.card (NarrowPic O) := by
  refine ⟨Nat.card (Hom.ofLE h).mapNarrowPic.ker, ?_⟩
  rw [mul_comm, ← (Hom.ofLE h).mapNarrowPic.ker.card_mul_index, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (mapNarrowPic_ofLE_surjective h), Subgroup.card_top]

/-- The subgroup $\mathcal{O}^\times \subseteq \mathcal{O}_K^\times$ of maximal-order units lying
in the order $\mathcal{O}$. -/
def orderUnitRange (O : NumberFieldOrder K) : Subgroup (𝓞 K)ˣ :=
  (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range

/-- Definitional unfolding of `orderUnitRange`. -/
theorem orderUnitRange_def (O : NumberFieldOrder K) :
    O.orderUnitRange =
      (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range := rfl

/-- Membership criterion for `orderUnitRange`: a unit $u \in \mathcal{O}_K^\times$ lies in
$\mathcal{O}^\times$ if and only if both $u$ and $u^{-1}$ belong to $\mathcal{O}$. -/
@[simp, grind =]
theorem mem_orderUnitRange_iff (O : NumberFieldOrder K) {u : (𝓞 K)ˣ} :
    u ∈ O.orderUnitRange ↔
      (u : 𝓞 K) ∈ O.toRingOfIntegers ∧ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∈ O.toRingOfIntegers := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(w : O.toRingOfIntegers).property,
      ((w⁻¹ : O.toRingOfIntegersˣ) : O.toRingOfIntegers).property⟩
  · rintro ⟨hu, hinv⟩
    exact ⟨⟨⟨(u : 𝓞 K), hu⟩, ⟨((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K), hinv⟩,
      Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, Units.ext rfl⟩

/-- The unit subgroup `orderUnitRange` of the maximal order $\mathcal{O}_K$ is the full unit
group $\mathcal{O}_K^\times$. -/
@[simp]
theorem orderUnitRange_maximal : (maximalNumberFieldOrder K).orderUnitRange = ⊤ := by
  rw [eq_top_iff]; intro u _; rw [mem_orderUnitRange_iff]
  have hmem (x : 𝓞 K) : x ∈ (maximalNumberFieldOrder K).toRingOfIntegers := by
    rw [mem_toRingOfIntegers, maximalNumberFieldOrder_toSubalgebra]; exact x.isIntegral_coe
  exact ⟨hmem (u : 𝓞 K), hmem ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)⟩

/-- Monotonicity of unit subgroups: $\mathcal{O} \subseteq \mathcal{O}' \implies
\mathcal{O}^\times \subseteq (\mathcal{O}')^\times$ inside $\mathcal{O}_K^\times$. -/
theorem orderUnitRange_mono {O O' : NumberFieldOrder K} (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    O.orderUnitRange ≤ O'.orderUnitRange := by
  have hle := toRingOfIntegers_le_toRingOfIntegers_iff.mpr h
  intro u hu; rw [mem_orderUnitRange_iff] at hu ⊢; exact ⟨hle hu.1, hle hu.2⟩

/-- For every order $\mathcal{O}$ in a number field $K$, $\mathcal{O}^\times$ has finite index in
$\mathcal{O}_K^\times$. -/
instance instFiniteIndexOrderUnitRange (O : NumberFieldOrder K) :
    O.orderUnitRange.FiniteIndex := by
  have : Finite (𝓞 K ⧸ O.conductor) := Ideal.finiteQuotientOfFreeOfNeBot _ O.conductor_ne_bot
  rw [orderUnitRange_def, ← O.comap_orderResidueUnits]
  infer_instance

/-- The unit index $[\mathcal{O}_K^\times : \mathcal{O}^\times]$ is nonzero. -/
theorem index_orderUnitRange_ne_zero (O : NumberFieldOrder K) : O.orderUnitRange.index ≠ 0 :=
  Subgroup.index_ne_zero_of_finite

/-- The unit index $[\mathcal{O}_K^\times : \mathcal{O}^\times]$ is strictly positive. -/
theorem index_orderUnitRange_pos (O : NumberFieldOrder K) : 0 < O.orderUnitRange.index :=
  Nat.pos_of_ne_zero O.index_orderUnitRange_ne_zero

/-- Multiplicative tower of unit indices along an inclusion of orders $\mathcal{O} \subseteq
\mathcal{O}'$: $[(\mathcal{O}')^\times : \mathcal{O}^\times] \cdot [\mathcal{O}_K^\times :
(\mathcal{O}')^\times] = [\mathcal{O}_K^\times : \mathcal{O}^\times]$. -/
theorem relIndex_orderUnitRange_mul_index {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    (O.orderUnitRange.relIndex O'.orderUnitRange) * O'.orderUnitRange.index =
      O.orderUnitRange.index :=
  Subgroup.relIndex_mul_index (orderUnitRange_mono h)

/-- Along any order inclusion $\mathcal{O} \subseteq \mathcal{O}'$, the relative unit index
$[(\mathcal{O}')^\times : \mathcal{O}^\times]$ is strictly positive. -/
theorem relIndex_orderUnitRange_pos {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    0 < O.orderUnitRange.relIndex O'.orderUnitRange := by
  by_contra h0
  have hmul := relIndex_orderUnitRange_mul_index h
  rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmul
  exact O.index_orderUnitRange_ne_zero hmul.symm

/-- Relative Picard cardinality identity for overorders in a quadratic number field $K$: for all
positive integers $g \mid f$,
\[
  |\mathrm{Pic}(\mathcal{O}_f)| \cdot [\mathcal{O}_g^\times : \mathcal{O}_f^\times] \cdot
    \prod_{p \mid g} p^{v_p(g) - 1} (p - \chi_{D_K}(p))
  = |\mathrm{Pic}(\mathcal{O}_g)| \cdot
    \prod_{p \mid f} p^{v_p(f) - 1} (p - \chi_{D_K}(p)).
\] -/
theorem card_pic_intAddMulOrder_mul_relIndex_mul_prod_eq (hK : Module.finrank ℚ K = 2)
    {f g : ℕ} [NeZero f] [NeZero g] (hgf : g ∣ f) :
    (Nat.card (Pic (intAddMulOrder K f)) : ℤ) *
        ((intAddMulOrder K f).orderUnitRange.relIndex
          (intAddMulOrder K g).orderUnitRange : ℤ) *
        ∏ p ∈ g.primeFactors, (p : ℤ) ^ (g.factorization p - 1) *
          ((p : ℤ) - TauCeti.Multiquadratic.fundamentalDiscriminantChar
            (_root_.NumberField.discr K)
            (@_root_.NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p) =
      (Nat.card (Pic (intAddMulOrder K g)) : ℤ) *
        ∏ p ∈ f.primeFactors, (p : ℤ) ^ (f.factorization p - 1) *
          ((p : ℤ) - TauCeti.Multiquadratic.fundamentalDiscriminantChar
            (_root_.NumberField.discr K)
            (@_root_.NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p) := by
  have hle : (intAddMulOrder K f).toSubalgebra ≤ (intAddMulOrder K g).toSubalgebra :=
    (intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr hgf
  have htower := congrArg (Nat.cast : ℕ → ℤ) (relIndex_orderUnitRange_mul_index hle)
  push_cast at htower
  have hf := card_pic_intAddMulOrder_mul_index_eq hK f
  have hg := card_pic_intAddMulOrder_mul_index_eq hK g
  rw [← orderUnitRange_def] at hf hg
  have hidxg : ((intAddMulOrder K g).orderUnitRange.index : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (intAddMulOrder K g).index_orderUnitRange_ne_zero
  refine mul_right_cancel₀ hidxg ?_
  set Ψg := ∏ p ∈ g.primeFactors, (p : ℤ) ^ (g.factorization p - 1) *
    ((p : ℤ) - TauCeti.Multiquadratic.fundamentalDiscriminantChar (_root_.NumberField.discr K)
      (@_root_.NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p)
  set Ψf := ∏ p ∈ f.primeFactors, (p : ℤ) ^ (f.factorization p - 1) *
    ((p : ℤ) - TauCeti.Multiquadratic.fundamentalDiscriminantChar (_root_.NumberField.discr K)
      (@_root_.NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p)
  linear_combination
    (Nat.card (Pic (intAddMulOrder K f)) : ℤ) * Ψg * htower + Ψg * hf - Ψf * hg

end OverorderPicard

end TauCeti.GlobalNumberFields.NumberFieldOrder
