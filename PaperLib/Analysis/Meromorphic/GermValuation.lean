module

public import PaperLib.Analysis.Analytic.GermRing
public import TauCeti.Analysis.Meromorphic.Derivation
public import TauCeti.Analysis.Meromorphic.LaurentSeries
public import TauCeti.Analysis.Meromorphic.ResiduePairing
public import TauCeti.RingTheory.Derivation.Wronskian.Basic
public import TauCeti.RingTheory.LaurentSeries.ResiduePairing
public import TauCeti.RingTheory.Valuation.Discrete.Order

import PaperLib.Analysis.Analytic.TaylorHadamard
import TauCeti.Analysis.Contour.Residue.PrincipalPart
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Discrete Valuation, Laurent Intertwining, and Differential Calculus of Meromorphic Germs

Discrete valuation structure, scalar analytic germ identification, trailing-coefficient and
regular-evaluation calculus, characteristic-free Laurent derivative intertwining (via
`AnalyticAt.derivative_taylorSeries`), logarithmic-derivative order and principal-part laws,
Wronskian linear-independence criteria, and complex differential residue pairings on
`TauCeti.meromorphicGerms 𝕜 a`, building directly on `TauCeti.meromorphicGerms`,
`TauCeti.analyticGerms`, `TauCeti.taylorSeries`,
`Valuation.valuationSubring_isDiscreteValuationRing_of_surjective`, `Derivation.wronskian`, and
`LaurentSeries.residuePairing`.

## Main declarations

- `TauCeti.meromorphicGerms.valuation`, `regularSubalgebra`, `trailingCoeff`, `evalRegular`,
  `residueFieldEquiv`, `instIsDiscreteValuationRingValuationSubring`,
  `maximalIdeal_valuationSubring_eq_span_coordinate`, `irreducible_coordinate_valuationSubring`.
- `TauCeti.analyticGerms.range_toMeromorphicGerms_eq_regularSubalgebra`,
  `analyticGermsEquivRegularSubalgebra`, `analyticGermsRingEquivValuationSubring`.
- `TauCeti.meromorphicGerms.valuation_laurentSeries`, `coeff_laurentSeries_order`,
  `leadingCoeff_laurentSeries`, `laurentSeries_derivation`, `order_le_order_derivation_add_one`,
  `order_derivation_eq_sub_one_of_cast_ne_zero`, `trailingCoeff_derivation_of_cast_ne_zero`,
  `derivation_eq_zero_iff_exists_algebraMap`, `wronskian_derivation_ne_zero_iff`.
- `TauCeti.meromorphicGerms.logDeriv`, `logDeriv_sub_smul_coordinate_inv_mem_orderGE_zero`,
  `logDeriv_mem_orderGE_zero_iff`, `order_logDeriv_of_order_eq`,
  `principalPart_logDeriv_of_order_eq`, `residue_eq_coeff_laurentSeries_neg_one`,
  `diffResiduePairing`, `diffResiduePairing_eq_laurentSeries_residuePairing`,
  `residue_derivation`, `residue_logDeriv_of_order_eq`,
  `diffResiduePairing_eq_zero_of_mem_orderGE_zero`.

## References

* Cristhian Garay-López, Johana Luviano-Flores, Carla Valencia-Negrete, *Elementary solutions of
  ordinary tropical differential equations, and vanishing orders of solutions of algebraic
  differential equations*, arXiv:2606.21829 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function HahnSeries Polynomial Topology
open scoped WithZero LaurentSeries PowerSeries

namespace TauCeti.meromorphicGerms

/-! ### Multiplicative order valuation, regular subalgebra, and DVR structure -/

section Valuation
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

private theorem order_one : order (1 : meromorphicGerms 𝕜 a) = ((0 : ℤ) : WithTop ℤ) := by
  simpa only [zpow_zero] using order_coordinate_zpow a 0

/-- The multiplicative order valuation $v_a : \mathcal{M}_a(\Bbbk) \to \mathbb{Z}_{m_0}$ sending
$0 \mapsto 0$ and a germ $\varphi$ of finite meromorphic order $n \in \mathbb{Z}$ to $\exp(-n)$. -/
def valuation (a : 𝕜) : Valuation (meromorphicGerms 𝕜 a) ℤᵐ⁰ where
  toFun φ := (order φ).recTopCoe 0 fun n ↦ WithZero.exp (-n)
  map_zero' := by simp
  map_one' := by rw [order_one, WithTop.recTopCoe_coe, neg_zero, WithZero.exp_zero]
  map_mul' φ ψ := by
    rw [order_mul]
    cases order φ <;> cases order ψ <;> simp [← WithTop.coe_add, WithZero.exp_add, mul_comm]
  map_add_le_max' φ ψ := by
    have hmin := min_order_le_order_add φ ψ
    cases hsum : order (φ + ψ) with
    | top => simp
    | coe k =>
      cases hφ : order φ with
      | top =>
        cases hψ : order ψ with
        | top => rw [hsum, hφ, hψ, top_inf_eq] at hmin; exact (WithTop.not_top_le_coe _ hmin).elim
        | coe n =>
          rw [hsum, hφ, hψ, top_inf_eq, WithTop.coe_le_coe] at hmin
          simp [WithZero.exp_le_exp, neg_le_neg hmin]
      | coe m =>
        cases hψ : order ψ with
        | top =>
          rw [hsum, hφ, hψ, inf_top_eq, WithTop.coe_le_coe] at hmin
          simp [WithZero.exp_le_exp, neg_le_neg hmin]
        | coe n =>
          rw [hsum, hφ, hψ, ← WithTop.coe_min, WithTop.coe_le_coe] at hmin
          simp only [WithTop.recTopCoe_coe, le_max_iff, WithZero.exp_le_exp]
          rcases min_cases m n with ⟨_, hle⟩ | ⟨_, hle⟩ <;> [left; right] <;> omega

/-- Definitional unfolding of the multiplicative order valuation `valuation a`. -/
theorem valuation_def (a : 𝕜) (φ : meromorphicGerms 𝕜 a) :
    valuation a φ = (order φ).recTopCoe 0 fun n ↦ WithZero.exp (-n) := by rw [valuation]; rfl

/-- A meromorphic germ of finite order `n : ℤ` has valuation `WithZero.exp (-n)`. -/
theorem valuation_of_order_eq {φ : meromorphicGerms 𝕜 a} {n : ℤ} (h : order φ = n) :
    valuation a φ = WithZero.exp (-n) := by rw [valuation_def, h, WithTop.recTopCoe_coe]

/-- The local coordinate $\varpi_a = [z \mapsto z - a]$ has valuation $\exp(-1)$. -/
@[simp, grind =] theorem valuation_coordinate (a : 𝕜) :
    valuation a (coordinate a) = WithZero.exp (-1) := valuation_of_order_eq (order_coordinate a)

/-- Integer powers $\varpi_a^n$ of the local coordinate have valuation $\exp(-n)$. -/
@[grind =] theorem valuation_coordinate_zpow (a : 𝕜) (n : ℤ) :
    valuation a (coordinate a ^ n) = WithZero.exp (-n) :=
  valuation_of_order_eq (order_coordinate_zpow a n)

/-- The order valuation $v_a : \mathcal{M}_a(\Bbbk) \to \mathbb{Z}_{m_0}$ is surjective. -/
theorem valuation_surjective (a : 𝕜) : Surjective (valuation (𝕜 := 𝕜) a) :=
  Valuation.surjective_of_map_eq_exp_neg_one (valuation a) (valuation_coordinate a)

/-- The additive valuation `(valuation a).ord` agrees with the finite meromorphic order `n`. -/
@[simp] theorem ord_valuation_of_order_eq {φ : meromorphicGerms 𝕜 a} {n : ℤ} (h : order φ = n) :
    (valuation a).ord φ = n := by
  rw [Valuation.ord_def, valuation_of_order_eq h, WithZero.log_exp, neg_neg]

/-- The valuation subring $R_a$ coincides setwise with $\mathcal{F}^0 \mathcal{M}_a(\Bbbk)$. -/
@[grind =] theorem mem_valuationSubring_iff_mem_orderGE {φ : meromorphicGerms 𝕜 a} :
    φ ∈ (valuation a).valuationSubring ↔ φ ∈ orderGE a 0 := by
  rw [Valuation.mem_valuationSubring_iff, mem_orderGE, valuation_def]
  cases order φ with
  | top => simp
  | coe n =>
    rw [WithTop.recTopCoe_coe, ← WithZero.exp_zero, WithZero.exp_le_exp, WithTop.coe_le_coe]; omega

/-- A meromorphic germ lies in $R_a$ if and only if its principal part at $a$ vanishes. -/
theorem mem_valuationSubring_iff_principalPart_eq_zero {φ : meromorphicGerms 𝕜 a} :
    φ ∈ (valuation a).valuationSubring ↔ principalPart φ = 0 := by
  rw [mem_valuationSubring_iff_mem_orderGE]; obtain ⟨f, hf, rfl⟩ := exists_mk φ
  rw [mem_orderGE, order_mk, WithTop.coe_zero, principalPart_mk_eq_zero_iff]

/-- An element of $R_a$ lies in $\mathfrak{m}_a$ iff its meromorphic order at $a$ is $\ge 1$. -/
@[grind =] theorem mem_maximalIdeal_valuationSubring_iff {φ : (valuation a).valuationSubring} :
    φ ∈ IsLocalRing.maximalIdeal (valuation a).valuationSubring ↔ φ.val ∈ orderGE a 1 := by
  rw [Valuation.mem_maximalIdeal_iff, mem_orderGE, valuation_def]
  cases order φ.val with
  | top => simp
  | coe n =>
    rw [WithTop.recTopCoe_coe, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithTop.coe_le_coe]; omega

/-- The $\Bbbk$-subalgebra $\mathcal{O}_a^{\mathrm{mero}}(\Bbbk)$ of regular meromorphic germs. -/
def regularSubalgebra (a : 𝕜) : Subalgebra 𝕜 (meromorphicGerms 𝕜 a) where
  carrier := {φ | φ ∈ orderGE a 0}
  mul_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, ← mem_valuationSubring_iff_mem_orderGE] at hφ hψ ⊢
    exact Subring.mul_mem _ hφ hψ
  one_mem' := by
    rw [Set.mem_ofPred_eq, ← mem_valuationSubring_iff_mem_orderGE]; exact Subring.one_mem _
  add_mem' {φ ψ} hφ hψ := (orderGE a 0).add_mem hφ hψ
  zero_mem' := (orderGE a 0).zero_mem
  algebraMap_mem' c := by
    rw [Set.mem_ofPred_eq, mem_orderGE, ← mk_const, order_mk]
    exact analyticAt_const.meromorphicOrderAt_nonneg

/-- Definitional carrier characterization of `regularSubalgebra a`. -/
theorem regularSubalgebra_def (a : 𝕜) :
    (regularSubalgebra a : Set (meromorphicGerms 𝕜 a)) = {φ | φ ∈ orderGE a 0} := by
  rw [regularSubalgebra]; rfl

/-- A meromorphic germ lies in `regularSubalgebra a` iff it has non-negative order at `a`. -/
@[simp, grind =] theorem mem_regularSubalgebra_iff {φ : meromorphicGerms 𝕜 a} :
    φ ∈ regularSubalgebra a ↔ φ ∈ orderGE a 0 := by
  rw [← SetLike.mem_coe, regularSubalgebra_def, Set.mem_ofPred_eq]

/-- The underlying subring of `regularSubalgebra a` equals `(valuation a).valuationSubring`. -/
theorem regularSubalgebra_toSubring_eq_valuationSubring (a : 𝕜) :
    (regularSubalgebra a).toSubring = (valuation a).valuationSubring.toSubring := by
  ext φ
  rw [Subalgebra.mem_toSubring, mem_regularSubalgebra_iff, ValuationSubring.mem_toSubring,
    mem_valuationSubring_iff_mem_orderGE]

/-- The valuation subring $R_a \subseteq \mathcal{M}_a(\Bbbk)$ is a discrete valuation ring. -/
instance instIsDiscreteValuationRingValuationSubring (a : 𝕜) :
    IsDiscreteValuationRing (valuation (𝕜 := 𝕜) a).valuationSubring :=
  Valuation.valuationSubring_isDiscreteValuationRing_of_surjective (valuation a)
    (valuation_surjective a)

/-- The local coordinate $\varpi_a = [z \mapsto z - a]$ belongs to the valuation subring $R_a$. -/
theorem coordinate_mem_valuationSubring (a : 𝕜) :
    coordinate a ∈ (valuation a).valuationSubring := by
  rw [mem_valuationSubring_iff_mem_orderGE, mem_orderGE, order_coordinate]
  exact WithTop.coe_le_coe.mpr zero_le_one

/-- Active non-unit witness: $\varpi_a$ lies in the maximal ideal $\mathfrak{m}_a$ of $R_a$. -/
theorem coordinate_mem_maximalIdeal_valuationSubring (a : 𝕜) :
    (⟨coordinate a, coordinate_mem_valuationSubring a⟩ :
      (valuation (𝕜 := 𝕜) a).valuationSubring) ∈
        IsLocalRing.maximalIdeal (valuation a).valuationSubring := by
  rw [mem_maximalIdeal_valuationSubring_iff, mem_orderGE, order_coordinate, WithTop.coe_one]

/-- Negative membership witness: $\varpi_a^{-1} \notin \mathcal{O}_a^{\mathrm{mero}}(\Bbbk)$. -/
theorem coordinate_inv_notMem_regularSubalgebra (a : 𝕜) :
    (coordinate (𝕜 := 𝕜) a)⁻¹ ∉ regularSubalgebra a := by
  rw [mem_regularSubalgebra_iff, mem_orderGE, ← zpow_neg_one, order_coordinate_zpow,
    WithTop.coe_le_coe]; omega

/-- The maximal ideal $\mathfrak{m}_a$ of $R_a$ is generated by the local coordinate $\varpi_a$. -/
theorem maximalIdeal_valuationSubring_eq_span_coordinate (a : 𝕜) :
    IsLocalRing.maximalIdeal (valuation (𝕜 := 𝕜) a).valuationSubring =
      Ideal.span {⟨coordinate a, coordinate_mem_valuationSubring a⟩} :=
  Valuation.maximalIdeal_eq_span_of_map_eq_exp_neg_one (valuation a) (valuation_coordinate a)

/-- Viewed in $R_a$, the local coordinate $\varpi_a$ is an irreducible uniformizer. -/
theorem irreducible_coordinate_valuationSubring (a : 𝕜) :
    Irreducible (⟨coordinate a, coordinate_mem_valuationSubring a⟩ :
      (valuation (𝕜 := 𝕜) a).valuationSubring) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (maximalIdeal_valuationSubring_eq_span_coordinate a)

end Valuation
end TauCeti.meromorphicGerms

/-! ### Scalar analytic germs: regular-subalgebra and valuation-subring identifications -/

namespace TauCeti.analyticGerms

section PuncturedRestriction
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

/-- The image of $\rho_a : \mathcal{O}_a(\Bbbk) \to \mathcal{M}_a(\Bbbk)$ is
$\mathcal{O}_a^{\mathrm{mero}}(\Bbbk)$. -/
theorem range_toMeromorphicGerms_eq_regularSubalgebra (a : 𝕜) :
    (toMeromorphicGerms (𝕜 := 𝕜) a).range = meromorphicGerms.regularSubalgebra a := by
  ext φ; rw [AlgHom.mem_range, meromorphicGerms.mem_regularSubalgebra_iff]
  obtain ⟨f, hf, rfl⟩ := meromorphicGerms.exists_mk φ
  rw [meromorphicGerms.mem_orderGE, meromorphicGerms.order_mk, WithTop.coe_zero,
    hf.meromorphicOrderAt_nonneg_iff]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun ⟨g, hg, hfg⟩ ↦ ⟨ofAnalyticAt g hg, ?_⟩⟩
  · obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    rw [toMeromorphicGerms_ofAnalyticAt, meromorphicGerms.mk_eq_mk_iff] at hψ
    exact ⟨g, hg, hψ.symm⟩
  · rw [toMeromorphicGerms_ofAnalyticAt, meromorphicGerms.mk_eq_mk_iff]; exact hfg.symm

/-- Canonical $\Bbbk$-algebra isomorphism between analytic and regular meromorphic germs at $a$. -/
def analyticGermsEquivRegularSubalgebra (a : 𝕜) :
    analyticGerms 𝕜 a ≃ₐ[𝕜] meromorphicGerms.regularSubalgebra a :=
  (AlgEquiv.ofInjective (toMeromorphicGerms a) (toMeromorphicGerms_injective a)).trans
    (Subalgebra.equivOfEq _ _ (range_toMeromorphicGerms_eq_regularSubalgebra a))

/-- Coercion of `analyticGermsEquivRegularSubalgebra a φ` to `meromorphicGerms 𝕜 a` equals
`toMeromorphicGerms a φ`. -/
@[simp] theorem coe_analyticGermsEquivRegularSubalgebra (φ : analyticGerms 𝕜 a) :
    (analyticGermsEquivRegularSubalgebra a φ : meromorphicGerms 𝕜 a) = toMeromorphicGerms a φ := by
  rw [analyticGermsEquivRegularSubalgebra]; rfl

/-- Applying `toMeromorphicGerms a` to the inverse of `analyticGermsEquivRegularSubalgebra a`
recovers the underlying meromorphic germ. -/
@[simp] theorem toMeromorphicGerms_analyticGermsEquivRegularSubalgebra_symm
    (φ : meromorphicGerms.regularSubalgebra (𝕜 := 𝕜) a) :
    toMeromorphicGerms a ((analyticGermsEquivRegularSubalgebra a).symm φ) = φ.val := by
  rw [← coe_analyticGermsEquivRegularSubalgebra, AlgEquiv.apply_symm_apply]

/-- Canonical ring isomorphism $\mathcal{O}_a(\Bbbk) \simeq R_a$ with the valuation subring. -/
def analyticGermsRingEquivValuationSubring (a : 𝕜) :
    analyticGerms 𝕜 a ≃+* (meromorphicGerms.valuation (𝕜 := 𝕜) a).valuationSubring :=
  (analyticGermsEquivRegularSubalgebra a).toRingEquiv.trans
    (RingEquiv.subringCongr (meromorphicGerms.regularSubalgebra_toSubring_eq_valuationSubring a))

/-- Coercion of `analyticGermsRingEquivValuationSubring a φ` to `meromorphicGerms 𝕜 a` equals
`toMeromorphicGerms a φ`. -/
@[simp] theorem coe_analyticGermsRingEquivValuationSubring (φ : analyticGerms 𝕜 a) :
    (analyticGermsRingEquivValuationSubring a φ : meromorphicGerms 𝕜 a) =
      toMeromorphicGerms a φ := by
  rw [analyticGermsRingEquivValuationSubring]; exact coe_analyticGermsEquivRegularSubalgebra φ

/-- Applying `toMeromorphicGerms a` to the inverse of `analyticGermsRingEquivValuationSubring a`
recovers the underlying meromorphic germ. -/
@[simp] theorem toMeromorphicGerms_analyticGermsRingEquivValuationSubring_symm
    (φ : (meromorphicGerms.valuation (𝕜 := 𝕜) a).valuationSubring) :
    toMeromorphicGerms a ((analyticGermsRingEquivValuationSubring a).symm φ) = φ.val := by
  simpa only [coe_analyticGermsRingEquivValuationSubring] using
    congrArg Subtype.val ((analyticGermsRingEquivValuationSubring a).apply_symm_apply φ)

end PuncturedRestriction
end TauCeti.analyticGerms

/-! ### Trailing coefficient, regular evaluation, and residue field identification -/

namespace TauCeti.meromorphicGerms

section TrailingCoeffAndEval
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

/-- Trailing (leading nonzero Laurent) coefficient $\mathrm{lc}_a(\varphi) \in \Bbbk$. -/
def trailingCoeff (φ : meromorphicGerms 𝕜 a) : 𝕜 :=
  Germ.liftOn φ.val (fun f ↦ meromorphicTrailingCoeffAt f a)
    fun _ _ h ↦ meromorphicTrailingCoeffAt_congr_nhdsNE h

/-- Definitional unfolding of `trailingCoeff` via `Filter.Germ.liftOn`. -/
theorem trailingCoeff_def (φ : meromorphicGerms 𝕜 a) :
    trailingCoeff φ = Germ.liftOn φ.val (fun f ↦ meromorphicTrailingCoeffAt f a)
      (fun _ _ h ↦ meromorphicTrailingCoeffAt_congr_nhdsNE h) := by rw [trailingCoeff]

/-- The trailing coefficient of `mk f hf` equals `meromorphicTrailingCoeffAt f a`. -/
@[simp, grind =] theorem trailingCoeff_mk (f : 𝕜 → 𝕜) (hf : MeromorphicAt f a) :
    trailingCoeff (mk f hf) = meromorphicTrailingCoeffAt f a := by
  rw [trailingCoeff_def, coe_mk]; rfl

/-- The trailing coefficient of the zero germ is `0`. -/
@[simp] theorem trailingCoeff_zero : trailingCoeff (0 : meromorphicGerms 𝕜 a) = 0 := by
  rw [← mk_zero, trailingCoeff_mk, meromorphicTrailingCoeffAt_const]

/-- The trailing coefficient $\mathrm{lc}_a(\varphi)$ vanishes if and only if $\varphi = 0$. -/
@[simp] theorem trailingCoeff_eq_zero_iff {φ : meromorphicGerms 𝕜 a} :
    trailingCoeff φ = 0 ↔ φ = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_mk φ
  rw [trailingCoeff_mk, ← order_eq_top_iff, order_mk]
  refine ⟨fun h ↦ ?_, fun h ↦ MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top h⟩
  by_contra hne; exact hf.meromorphicTrailingCoeffAt_ne_zero hne h

/-- Multiplicativity: $\mathrm{lc}_a(\varphi \psi) = \mathrm{lc}_a(\varphi) \mathrm{lc}_a(\psi)$. -/
theorem trailingCoeff_mul (φ ψ : meromorphicGerms 𝕜 a) :
    trailingCoeff (φ * ψ) = trailingCoeff φ * trailingCoeff ψ := by
  obtain ⟨f, hf, rfl⟩ := exists_mk φ; obtain ⟨g, hg, rfl⟩ := exists_mk ψ
  rw [← mk_mul, trailingCoeff_mk, trailingCoeff_mk, trailingCoeff_mk]
  exact hf.meromorphicTrailingCoeffAt_mul hg

/-- Inversion rule: $\mathrm{lc}_a(\varphi^{-1}) = \mathrm{lc}_a(\varphi)^{-1}$. -/
theorem trailingCoeff_inv (φ : meromorphicGerms 𝕜 a) :
    trailingCoeff φ⁻¹ = (trailingCoeff φ)⁻¹ := by
  obtain ⟨f, hf, rfl⟩ := exists_mk φ
  rw [← mk_inv, trailingCoeff_mk, trailingCoeff_mk]; exact meromorphicTrailingCoeffAt_inv

/-- Integer-power rule: $\mathrm{lc}_a(\varphi^n) = \mathrm{lc}_a(\varphi)^n$. -/
theorem trailingCoeff_zpow (φ : meromorphicGerms 𝕜 a) (n : ℤ) :
    trailingCoeff (φ ^ n) = trailingCoeff φ ^ n := by
  obtain ⟨f, hf, rfl⟩ := exists_mk φ
  have hmk : mk f hf ^ n = mk (f ^ n) (hf.zpow n) := Subtype.ext <| by
    rw [coe_zpow, coe_mk, coe_mk]; exact (Germ.coe_pow f n).symm
  rw [hmk, trailingCoeff_mk, trailingCoeff_mk]; exact hf.meromorphicTrailingCoeffAt_zpow

/-- The trailing coefficient of a constant germ `algebraMap 𝕜 _ c` is `c`. -/
@[simp] theorem trailingCoeff_algebraMap (c : 𝕜) :
    trailingCoeff (algebraMap 𝕜 (meromorphicGerms 𝕜 a) c) = c := by
  rw [← mk_const, trailingCoeff_mk, meromorphicTrailingCoeffAt_const]

/-- The local coordinate $\varpi_a = [z \mapsto z - a]$ has trailing coefficient `1`. -/
@[simp] theorem trailingCoeff_coordinate (a : 𝕜) : trailingCoeff (coordinate a) = 1 := by
  classical
  have hc : coordinate a = mk (fun z ↦ z - a) ((MeromorphicAt.id a).sub (.const a a)) :=
    Subtype.ext (coe_coordinate.trans (coe_mk _ _).symm)
  rw [hc, trailingCoeff_mk, meromorphicTrailingCoeffAt_id_sub_const, ite_eq_left rfl]

/-- Every integer power $\varpi_a^n$ of the local coordinate has trailing coefficient `1`. -/
@[simp] theorem trailingCoeff_coordinate_zpow (a : 𝕜) (n : ℤ) :
    trailingCoeff (coordinate a ^ n) = 1 := by
  rw [trailingCoeff_zpow, trailingCoeff_coordinate, one_zpow]

/-- Evaluation $\mathrm{ev}_a : \mathcal{O}_a^{\mathrm{mero}}(\Bbbk) \to \Bbbk$ at $a$. -/
def evalRegular (a : 𝕜) : regularSubalgebra (𝕜 := 𝕜) a →ₐ[𝕜] 𝕜 :=
  (analyticGerms.eval a).comp (analyticGerms.analyticGermsEquivRegularSubalgebra a).symm.toAlgHom

/-- Definitional unfolding of `evalRegular a` through `analyticGerms.eval a`. -/
theorem evalRegular_def (a : 𝕜) (φ : regularSubalgebra (𝕜 := 𝕜) a) :
    evalRegular a φ =
      analyticGerms.eval a ((analyticGerms.analyticGermsEquivRegularSubalgebra a).symm φ) := by
  rw [evalRegular]; rfl

/-- Evaluating a regular germ coming from an analytic germ `ψ` recovers `analyticGerms.eval a ψ`. -/
@[simp, grind =] theorem evalRegular_analyticGermsEquivRegularSubalgebra (ψ : analyticGerms 𝕜 a) :
    evalRegular a (analyticGerms.analyticGermsEquivRegularSubalgebra a ψ) =
      analyticGerms.eval a ψ := by rw [evalRegular_def, AlgEquiv.symm_apply_apply]

/-- Evaluating the regular germ of a function `g` analytic at `a` yields `g a`. -/
@[simp] theorem evalRegular_mk_of_analyticAt {g : 𝕜 → 𝕜} (hg : AnalyticAt 𝕜 g a)
    (hmem : mk g hg.meromorphicAt ∈ regularSubalgebra a) :
    evalRegular a ⟨mk g hg.meromorphicAt, hmem⟩ = g a := by
  have heq : (⟨mk g hg.meromorphicAt, hmem⟩ : regularSubalgebra a) =
      analyticGerms.analyticGermsEquivRegularSubalgebra a (analyticGerms.ofAnalyticAt g hg) :=
    Subtype.ext (by rw [analyticGerms.coe_analyticGermsEquivRegularSubalgebra,
      analyticGerms.toMeromorphicGerms_ofAnalyticAt])
  rw [heq, evalRegular_analyticGermsEquivRegularSubalgebra, analyticGerms.eval_ofAnalyticAt]

/-- Regular evaluation $\mathrm{ev}_a$ onto $\Bbbk$ is surjective. -/
theorem evalRegular_surjective (a : 𝕜) : Surjective (evalRegular (𝕜 := 𝕜) a) :=
  (analyticGerms.eval_surjective a).comp
    (analyticGerms.analyticGermsEquivRegularSubalgebra a).symm.surjective

/-- A regular meromorphic germ lies in $\ker(\mathrm{ev}_a)$ iff its order at $a$ is $\ge 1$. -/
@[simp, grind =] theorem evalRegular_eq_zero_iff {φ : regularSubalgebra (𝕜 := 𝕜) a} :
    evalRegular a φ = 0 ↔ φ.val ∈ orderGE a 1 := by
  obtain ⟨ψ, rfl⟩ := (analyticGerms.analyticGermsEquivRegularSubalgebra a).surjective φ
  obtain ⟨g, hg, rfl⟩ := analyticGerms.exists_ofAnalyticAt ψ
  rw [evalRegular_analyticGermsEquivRegularSubalgebra, analyticGerms.eval_ofAnalyticAt,
    analyticGerms.coe_analyticGermsEquivRegularSubalgebra,
    analyticGerms.toMeromorphicGerms_ofAnalyticAt, mem_orderGE, order_mk]
  have hpos : ((1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g a ↔ 0 < meromorphicOrderAt g a := by
    cases meromorphicOrderAt g a with
    | top => simp
    | coe n => rw [← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_lt_coe]; omega
  rw [hpos, ← tendsto_zero_iff_meromorphicOrderAt_pos hg.meromorphicAt]
  exact ⟨fun hga ↦ by simpa only [hga] using hg.continuousAt.continuousWithinAt.tendsto,
    fun ht ↦ tendsto_nhds_unique hg.continuousAt.continuousWithinAt.tendsto ht⟩

/-- A regular meromorphic germ lies in $\ker(\mathrm{ev}_a)$ iff its order at $a$ is $\ge 1$. -/
@[grind =] theorem mem_ker_evalRegular_iff {φ : regularSubalgebra (𝕜 := 𝕜) a} :
    φ ∈ RingHom.ker (evalRegular a).toRingHom ↔ φ.val ∈ orderGE a 1 :=
  RingHom.mem_ker.trans evalRegular_eq_zero_iff

/-- When $\mathrm{ord}_a(\varphi) = 0$, $\mathrm{ev}_a(\varphi) = \mathrm{lc}_a(\varphi)$. -/
theorem evalRegular_eq_trailingCoeff_of_order_eq_zero {φ : regularSubalgebra (𝕜 := 𝕜) a}
    (hord : order φ.val = 0) : evalRegular a φ = trailingCoeff φ.val := by
  have hga : evalRegular a φ ≠ 0 := fun h0 ↦ by
    have hmem : φ.val ∈ orderGE a 1 := mem_ker_evalRegular_iff.mp (RingHom.mem_ker.mpr h0)
    rw [mem_orderGE, hord, ← WithTop.coe_zero, WithTop.coe_le_coe] at hmem; omega
  obtain ⟨ψ, rfl⟩ := (analyticGerms.analyticGermsEquivRegularSubalgebra a).surjective φ
  obtain ⟨g, hg, rfl⟩ := analyticGerms.exists_ofAnalyticAt ψ
  rw [evalRegular_analyticGermsEquivRegularSubalgebra, analyticGerms.eval_ofAnalyticAt] at hga ⊢
  rw [analyticGerms.coe_analyticGermsEquivRegularSubalgebra,
    analyticGerms.toMeromorphicGerms_ofAnalyticAt, trailingCoeff_mk,
    hg.meromorphicTrailingCoeffAt_of_ne_zero hga]

/-- When $\varphi \in \mathcal{F}^1 \mathcal{M}_a(\Bbbk)$, $\mathrm{ev}_a(\varphi) = 0$. -/
theorem evalRegular_eq_zero_of_mem_orderGE_one {φ : regularSubalgebra (𝕜 := 𝕜) a}
    (hφ : φ.val ∈ orderGE a 1) : evalRegular a φ = 0 :=
  evalRegular_eq_zero_iff.mpr hφ

/-- Canonical ring isomorphism $R_a / \mathfrak{m}_a \simeq \Bbbk$ via evaluation at $a$. -/
def residueFieldEquiv (a : 𝕜) :
    IsLocalRing.ResidueField (valuation (𝕜 := 𝕜) a).valuationSubring ≃+* 𝕜 :=
  (IsLocalRing.ResidueField.mapEquiv
    (analyticGerms.analyticGermsRingEquivValuationSubring (𝕜 := 𝕜) a).symm).trans
    (analyticGerms.residueFieldEquiv a)

/-- Applying `residueFieldEquiv a` to the residue class of `φ ∈ R_a` evaluates `φ` at `a`. -/
@[simp] theorem residueFieldEquiv_residue (φ : (valuation (𝕜 := 𝕜) a).valuationSubring) :
    residueFieldEquiv a (IsLocalRing.residue _ φ) =
      evalRegular a ⟨φ.val, mem_regularSubalgebra_iff.mpr
        (mem_valuationSubring_iff_mem_orderGE.mp φ.property)⟩ := by
  rw [residueFieldEquiv, RingEquiv.trans_apply, IsLocalRing.ResidueField.mapEquiv_apply,
    IsLocalRing.ResidueField.map_residue, analyticGerms.residueFieldEquiv_residue, evalRegular_def]
  rfl

/-- The inverse of `residueFieldEquiv a` sends a scalar `c : 𝕜` to the residue class of the
constant germ `c`. -/
@[simp] theorem residueFieldEquiv_symm_apply (c : 𝕜) :
    (residueFieldEquiv (𝕜 := 𝕜) a).symm c =
      IsLocalRing.residue _ ⟨algebraMap 𝕜 (meromorphicGerms 𝕜 a) c, by
        rw [mem_valuationSubring_iff_mem_orderGE, ← mem_regularSubalgebra_iff]
        exact (regularSubalgebra a).algebraMap_mem c⟩ :=
  (residueFieldEquiv a).injective <| by
    rw [RingEquiv.apply_symm_apply, residueFieldEquiv_residue]
    exact (AlgHom.commutes (evalRegular (𝕜 := 𝕜) a) c).symm

end TrailingCoeffAndEval
end TauCeti.meromorphicGerms

/-! ### Laurent order/trailing compatibility, derivation intertwining, Wronskian, and `logDeriv` -/

namespace TauCeti.meromorphicGerms

section LaurentOrderCompat
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

private theorem laurentSeries_eq_single_mul_of_order_eq {φ : meromorphicGerms 𝕜 a} {n : ℤ}
    {g : 𝕜 → 𝕜} (hg : AnalyticAt 𝕜 g a)
    (hφg : (φ : Germ (𝓝[≠] a) 𝕜) = (fun z ↦ (z - a) ^ n * g z : 𝕜 → 𝕜)) :
    laurentSeries a φ = single n 1 * ofPowerSeries ℤ 𝕜 (taylorSeries g a) := by
  have hφ : φ = coordinate a ^ n * mk g hg.meromorphicAt := Subtype.ext <| by
    rw [Subring.coe_mul, coe_zpow, coe_coordinate, coe_mk, hφg, ← Germ.coe_pow, ← Germ.coe_mul]; rfl
  have hcoord : laurentSeries a (coordinate a ^ n) = single n 1 := by
    rw [map_zpow₀, laurentSeries_coordinate, ← RatFunc.single_zpow]
  rw [hφ, map_mul, hcoord, laurentSeries_mk_of_analyticAt hg]

private theorem order_laurentSeries_eq_of_order_eq {φ : meromorphicGerms 𝕜 a} {n : ℤ}
    (hord : order φ = n) : (laurentSeries a φ).order = n := by
  have hφ : φ ≠ 0 := fun h0 ↦ by simp [h0] at hord
  have hl : laurentSeries a φ ≠ 0 :=
    (map_ne_zero_iff _ (laurentSeries_injective (𝕜 := 𝕜) (a := a))).mpr hφ
  exact WithTop.coe_inj.mp
    ((order_eq_orderTop_of_ne_zero hl).trans (orderTop_laurentSeries φ ▸ hord))

/-- Formal Laurent expansion preserves valuation: $v_X(\mathcal{L}_a(\varphi)) = v_a(\varphi)$. -/
@[simp] theorem valuation_laurentSeries (φ : meromorphicGerms 𝕜 a) :
    Valued.v (laurentSeries a φ) = valuation a φ := by
  rcases eq_or_ne φ 0 with rfl | hφ; · simp
  have hl : laurentSeries a φ ≠ 0 :=
    (map_ne_zero_iff _ (laurentSeries_injective (𝕜 := 𝕜) (a := a))).mpr hφ
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((order_eq_top_iff φ).not.mpr hφ)
  rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hl,
    order_laurentSeries_eq_of_order_eq hn.symm, valuation_def, ← hn, WithTop.recTopCoe_coe]

/-- For finite order $n$, the $n$-th Laurent coefficient equals $\mathrm{lc}_a(\varphi)$. -/
theorem coeff_laurentSeries_order {φ : meromorphicGerms 𝕜 a} {n : ℤ} (hord : order φ = n) :
    (laurentSeries a φ).coeff n = trailingCoeff φ := by
  obtain ⟨f, hf, rfl⟩ := exists_mk φ; rw [order_mk] at hord
  obtain ⟨g, hg, hga, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hord
  have hφg : ((mk f hf : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) =
      (fun z ↦ (z - a) ^ n * g z : 𝕜 → 𝕜) :=
    (coe_mk f hf).trans (Germ.coe_eq.mpr (hfg.mono fun _ hz ↦ by simpa [smul_eq_mul] using hz))
  rw [laurentSeries_eq_single_mul_of_order_eq hg hφg, coeff_single_mul, sub_self, one_mul,
    ← Nat.cast_zero, ofPowerSeries_apply_coeff, coeff_taylorSeries, Function.iterate_zero_apply,
    trailingCoeff_mk, hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hga hfg]

/-- Hahn-series leading coefficient of $\mathcal{L}_a(\varphi)$ equals $\mathrm{lc}_a(\varphi)$. -/
@[simp] theorem leadingCoeff_laurentSeries (φ : meromorphicGerms 𝕜 a) :
    (laurentSeries a φ).leadingCoeff = trailingCoeff φ := by
  cases hord : order φ with
  | top =>
    rw [(order_eq_top_iff φ).mp hord, map_zero, HahnSeries.leadingCoeff_zero, trailingCoeff_zero]
  | coe n =>
    rw [leadingCoeff_eq, order_laurentSeries_eq_of_order_eq hord, coeff_laurentSeries_order hord]

/-- A germ lies in $R_a$ iff $\mathcal{L}_a(\varphi) \in \Bbbk\llbracket X \rrbracket$. -/
theorem mem_powerSeries_as_subring_laurentSeries_iff {φ : meromorphicGerms 𝕜 a} :
    laurentSeries a φ ∈ LaurentSeries.powerSeries_as_subring 𝕜 ↔
      φ ∈ (valuation a).valuationSubring := by
  rw [Subring.mem_map]; simp only [Subring.mem_top, true_and]
  rw [← LaurentSeries.val_le_one_iff_eq_coe, valuation_laurentSeries,
    Valuation.mem_valuationSubring_iff]

end LaurentOrderCompat

section DerivationAndLogDeriv
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {a : 𝕜}

private theorem laurentSeries_derivation_coordinate_zpow (n : ℤ) :
    laurentSeries a (derivation (coordinate (𝕜 := 𝕜) a ^ n)) =
      LaurentSeries.derivative 𝕜 (laurentSeries a (coordinate a ^ n)) := by
  have hcoord (m : ℤ) : laurentSeries a (coordinate (𝕜 := 𝕜) a ^ m) = single m 1 := by
    rw [map_zpow₀, laurentSeries_coordinate, ← RatFunc.single_zpow]
  have hd : derivation (coordinate (𝕜 := 𝕜) a ^ n) =
      algebraMap 𝕜 (meromorphicGerms 𝕜 a) (n : 𝕜) * coordinate a ^ (n - 1) := by
    have h1 := derivation.leibniz_zpow (coordinate (𝕜 := 𝕜) a) n
    rwa [derivation_coordinate, smul_eq_mul, mul_one, zsmul_eq_mul,
      ← map_intCast (algebraMap 𝕜 (meromorphicGerms 𝕜 a))] at h1
  have hrhs : LaurentSeries.derivative 𝕜 (single n (1 : 𝕜)) = single (n - 1) (n : 𝕜) := by
    have h1 := LaurentSeries.derivative_single_mul n (1 : 𝕜) 1
    have hd1 : LaurentSeries.derivative 𝕜 (1 : LaurentSeries 𝕜) = 0 := by
      rw [← TauCeti.laurentSeriesDerivation_apply]
      exact (TauCeti.laurentSeriesDerivation 𝕜).map_one_eq_zero
    rwa [mul_one, mul_one, mul_one, hd1, mul_zero, add_zero] at h1
  have hcast : algebraMap 𝕜 (LaurentSeries 𝕜) (n : 𝕜) * single (n - 1) (1 : 𝕜) =
      single (n - 1) (n : 𝕜) := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, single_mul_single, zero_add, mul_one]
  rw [hd, map_mul, AlgHom.commutes, hcoord, hcoord, hrhs, hcast]

/-- Over a complete nontrivially normed field $\Bbbk$, $\mathcal{L}_a$ intertwines $\partial_a$
with $\frac{d}{dX}$: $\mathcal{L}_a(\partial_a \varphi) = \frac{d}{dX} \mathcal{L}_a(\varphi)$. -/
@[simp] theorem laurentSeries_derivation (φ : meromorphicGerms 𝕜 a) :
    laurentSeries a (derivation φ) = LaurentSeries.derivative 𝕜 (laurentSeries a φ) := by
  obtain ⟨f, ⟨N, hN⟩, hφ⟩ := mem_meromorphicGerms_iff.1 φ.property
  have hφ_eq : φ = coordinate a ^ (-(N : ℤ)) * mk _ hN.meromorphicAt := Subtype.ext <| by
    rw [Subring.coe_mul, coe_zpow, coe_coordinate, coe_mk, ← hφ, ← Germ.coe_pow, ← Germ.coe_mul,
      Germ.coe_eq]
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
    simp only [Pi.mul_apply, zpow_neg, zpow_natCast, Pi.inv_apply, Pi.pow_apply, smul_eq_mul]
    rw [inv_mul_cancel_left₀ (pow_ne_zero N (sub_ne_zero.2 hz))]
  rw [hφ_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
    LaurentSeries.derivative_mul, laurentSeries_derivation_coordinate_zpow, derivation_mk,
    laurentSeries_mk_of_analyticAt hN, laurentSeries_mk_of_analyticAt hN.deriv,
    hN.derivative_taylorSeries.symm, PowerSeries.coe_derivative]; ring

/-- Order bound: $\mathrm{ord}_a(\varphi) \le \mathrm{ord}_a(\partial_a \varphi) + 1$. -/
theorem order_le_order_derivation_add_one (φ : meromorphicGerms 𝕜 a) :
    order φ ≤ order (derivation φ) + 1 := by
  rw [← orderTop_laurentSeries φ, ← orderTop_laurentSeries (derivation φ),
    laurentSeries_derivation]
  exact LaurentSeries.orderTop_le_orderTop_derivative_add_one (laurentSeries a φ)

/-- The derivation $\partial_a$ preserves regular meromorphic germs ($\mathcal{F}^0$). -/
theorem derivation_mem_orderGE_zero {φ : meromorphicGerms 𝕜 a} (hφ : φ ∈ orderGE a 0) :
    derivation φ ∈ orderGE a 0 := by
  have h0 : 0 ≤ (laurentSeries a φ).orderTop := by
    rw [orderTop_laurentSeries]; simpa only [mem_orderGE, WithTop.coe_zero] using hφ
  have hd := LaurentSeries.zero_le_orderTop_derivative (R := 𝕜) h0
  rw [← laurentSeries_derivation, orderTop_laurentSeries] at hd
  simpa only [mem_orderGE, WithTop.coe_zero] using hd

/-- If $\mathrm{ord}_a(\varphi) = n \in \mathbb{Z}$ with $n \cdot 1_\Bbbk \neq 0$ in $\Bbbk$, then
$\mathrm{ord}_a(\partial_a \varphi) = n - 1$. -/
theorem order_derivation_eq_sub_one_of_cast_ne_zero {φ : meromorphicGerms 𝕜 a} {n : ℤ}
    (hord : order φ = n) (hn : (n : 𝕜) ≠ 0) : order (derivation φ) = (n - 1 : ℤ) := by
  have hlord := order_laurentSeries_eq_of_order_eq hord
  rw [← orderTop_laurentSeries, laurentSeries_derivation,
    LaurentSeries.orderTop_derivative_eq_order_sub_one_of_cast_ne_zero (hlord ▸ hn), hlord]

/-- If $\mathrm{ord}_a(\varphi) = n \in \mathbb{Z}$ with $n \cdot 1_\Bbbk \neq 0$ in $\Bbbk$, then
$\mathrm{lc}_a(\partial_a \varphi) = n \, \mathrm{lc}_a(\varphi)$. -/
theorem trailingCoeff_derivation_of_cast_ne_zero {φ : meromorphicGerms 𝕜 a} {n : ℤ}
    (hord : order φ = n) (hn : (n : 𝕜) ≠ 0) :
    trailingCoeff (derivation φ) = (n : 𝕜) * trailingCoeff φ := by
  have hlord := order_laurentSeries_eq_of_order_eq hord
  have hd_ord := order_derivation_eq_sub_one_of_cast_ne_zero hord hn
  rw [← coeff_laurentSeries_order hd_ord, laurentSeries_derivation, ← hlord,
    LaurentSeries.coeff_derivative_order_sub_one, leadingCoeff_laurentSeries, hlord, zsmul_eq_mul]

/-- Concrete positive Wronskian witness: $(1, \varpi_a)$ has Wronskian $1 \neq 0$. -/
theorem wronskian_one_coordinate (a : 𝕜) :
    (derivation (𝕜 := 𝕜) (a := a)).wronskian ![1, coordinate a] = 1 := by
  rw [Derivation.wronskian_def, Matrix.det_fin_two]; simp

/-- Concrete negative Wronskian witness: $(\varpi_a, 2 \cdot \varpi_a)$ has Wronskian $0$. -/
theorem wronskian_coordinate_two_smul_eq_zero (a : 𝕜) :
    (derivation (𝕜 := 𝕜) (a := a)).wronskian ![coordinate a, (2 : 𝕜) • coordinate a] = 0 := by
  rw [Derivation.wronskian_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Function.iterate_zero_apply, Function.iterate_one]
  rw [derivation.map_smul, derivation_coordinate, Algebra.smul_def, Algebra.smul_def]; ring

section CharZeroWronskian
variable [CharZero 𝕜]

/-- Over a complete nontrivially normed field $\Bbbk$ of characteristic zero,
$\ker(\partial_a) = \Bbbk \cdot 1_{\mathcal{M}_a(\Bbbk)}$ consists precisely of constant germs. -/
theorem derivation_eq_zero_iff_exists_algebraMap {φ : meromorphicGerms 𝕜 a} :
    derivation φ = 0 ↔ ∃ c : 𝕜, algebraMap 𝕜 (meromorphicGerms 𝕜 a) c = φ := by
  rw [← map_eq_zero_iff (laurentSeries a) (laurentSeries_injective (𝕜 := 𝕜) (a := a)),
    laurentSeries_derivation, LaurentSeries.derivative_eq_zero_iff_exists_C]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, laurentSeries_injective
      (by rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, hc])⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, hc ▸ (LaurentSeries.algebraMap_apply (K := 𝕜) (a := c)).symm.trans
      ((laurentSeries a).commutes c).symm⟩⟩

/-- Over a complete nontrivially normed field $\Bbbk$ of characteristic zero, the Wronskian
$\mathrm{Wr}_{\partial_a}(\Phi) \in \mathcal{M}_a(\Bbbk)$ is nonzero iff $\Phi$ is $\Bbbk$-linearly
independent. -/
theorem wronskian_derivation_ne_zero_iff {m : ℕ} (Φ : Fin m → meromorphicGerms 𝕜 a) :
    (derivation (𝕜 := 𝕜) (a := a)).wronskian Φ ≠ 0 ↔ LinearIndependent 𝕜 Φ :=
  (derivation (𝕜 := 𝕜) (a := a)).wronskian_ne_zero_iff
    (fun _ hy ↦ derivation_eq_zero_iff_exists_algebraMap.mp hy) Φ

end CharZeroWronskian

/-! ### Logarithmic derivative on meromorphic germs -/

/-- The logarithmic derivative $\mathrm{dlog}_a(\varphi) := \partial_a(\varphi) / \varphi \in
\mathcal{M}_a(\Bbbk)$ of a meromorphic germ, taking value $0$ at $\varphi = 0$. -/
def logDeriv (φ : meromorphicGerms 𝕜 a) : meromorphicGerms 𝕜 a := derivation φ / φ

/-- Definitional unfolding of `logDeriv φ` as `derivation φ / φ`. -/
theorem logDeriv_def (φ : meromorphicGerms 𝕜 a) : logDeriv φ = derivation φ / φ := by rw [logDeriv]

/-- The logarithmic derivative of the zero germ is `0`. -/
@[simp] theorem logDeriv_zero : logDeriv (0 : meromorphicGerms 𝕜 a) = 0 := by
  rw [logDeriv_def, div_zero]

/-- The logarithmic derivative of the unit germ `1` is `0`. -/
@[simp] theorem logDeriv_one : logDeriv (1 : meromorphicGerms 𝕜 a) = 0 := by
  rw [logDeriv_def, Derivation.map_one_eq_zero, zero_div]

/-- The logarithmic derivative of `mk f hf` equals the meromorphic germ of `_root_.logDeriv f`. -/
@[simp, grind =] theorem logDeriv_mk {f : 𝕜 → 𝕜} (hf : MeromorphicAt f a) :
    logDeriv (mk f hf) =
      mk (_root_.logDeriv f) (by rw [_root_.logDeriv]; exact hf.deriv.div hf) := by
  apply Subtype.ext
  rw [logDeriv_def, coe_div, derivation_mk, coe_mk, coe_mk, coe_mk, ← Germ.coe_div]; rfl

/-- Logarithmic derivative of a product of nonzero meromorphic germs. -/
theorem logDeriv_mul {φ ψ : meromorphicGerms 𝕜 a} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    logDeriv (φ * ψ) = logDeriv φ + logDeriv ψ := by
  rw [logDeriv_def, logDeriv_def, logDeriv_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp; ring

/-- Inversion rule for the logarithmic derivative: $\mathrm{dlog}_a(\varphi^{-1}) =
-\mathrm{dlog}_a(\varphi)$. -/
@[simp] theorem logDeriv_inv (φ : meromorphicGerms 𝕜 a) : logDeriv φ⁻¹ = -logDeriv φ := by
  rcases eq_or_ne φ 0 with rfl | hφ; · simp
  rw [logDeriv_def, logDeriv_def, Derivation.leibniz_inv, smul_eq_mul]; field_simp

/-- Unconditional integer-power law $\mathrm{dlog}_a(\varphi^k) = k \, \mathrm{dlog}_a(\varphi)$. -/
theorem logDeriv_zpow (φ : meromorphicGerms 𝕜 a) (k : ℤ) :
    logDeriv (φ ^ k) = (k : 𝕜) • logDeriv φ := by
  rcases eq_or_ne k 0 with rfl | hk; · simp
  rcases eq_or_ne φ 0 with rfl | hφ; · rw [zero_zpow k hk, logDeriv_zero, smul_zero]
  rw [logDeriv_def, logDeriv_def, Derivation.leibniz_zpow, smul_eq_mul, zsmul_eq_mul,
    Algebra.smul_def, map_intCast, mul_div_assoc]
  congr 1; rw [zpow_sub_one₀ hφ]; field_simp [zpow_ne_zero k hφ]

/-- The logarithmic derivative of the local coordinate $\varpi_a$ is $\varpi_a^{-1}$. -/
@[simp] theorem logDeriv_coordinate (a : 𝕜) :
    logDeriv (coordinate (𝕜 := 𝕜) a) = (coordinate a)⁻¹ := by
  rw [logDeriv_def, derivation_coordinate, one_div]

/-- Characteristic-free logarithmic-derivative splitting: if $\mathrm{ord}_a(\varphi) = n \in
\mathbb{Z}$, then $\mathrm{dlog}_a(\varphi) - n \, \varpi_a^{-1} \in \mathcal{F}^0$. -/
theorem logDeriv_sub_smul_coordinate_inv_mem_orderGE_zero {φ : meromorphicGerms 𝕜 a} {n : ℤ}
    (hord : order φ = n) : logDeriv φ - (n : 𝕜) • (coordinate a)⁻¹ ∈ orderGE a 0 := by
  have hφ : φ ≠ 0 := fun h0 ↦ by simp [h0] at hord
  let u : meromorphicGerms 𝕜 a := φ * coordinate a ^ (-n)
  have hu_ne : u ≠ 0 := mul_ne_zero hφ (zpow_ne_zero (-n) (coordinate_ne_zero a))
  have hu_ord : order u = (0 : ℤ) := by
    rw [order_mul, hord, order_coordinate_zpow, ← WithTop.coe_add, add_neg_cancel]
  have hu_reg : u ∈ orderGE a 0 := by rw [mem_orderGE, hu_ord]
  have hu_inv_reg : u⁻¹ ∈ orderGE a 0 := by
    have hmul := order_mul u u⁻¹
    rw [mul_inv_cancel₀ hu_ne, hu_ord, order_one, WithTop.coe_zero, zero_add] at hmul
    rw [mem_orderGE, ← hmul, WithTop.coe_zero]
  have hφ_eq : φ = coordinate a ^ n * u := by
    simp only [u]
    rw [mul_comm φ, ← mul_assoc, ← zpow_add₀ (coordinate_ne_zero a), add_neg_cancel, zpow_zero,
      one_mul]
  have hlog : logDeriv φ - (n : 𝕜) • (coordinate a)⁻¹ = logDeriv u := by
    rw [hφ_eq, logDeriv_mul (zpow_ne_zero n (coordinate_ne_zero a)) hu_ne, logDeriv_zpow,
      logDeriv_coordinate, add_sub_cancel_left]
  rw [hlog, logDeriv_def, div_eq_mul_inv, ← mem_valuationSubring_iff_mem_orderGE]
  exact Subring.mul_mem _
    (mem_valuationSubring_iff_mem_orderGE.mpr (derivation_mem_orderGE_zero hu_reg))
    (mem_valuationSubring_iff_mem_orderGE.mpr hu_inv_reg)

/-- Characteristic-free principal part of $\mathrm{dlog}_a(\varphi)$: if $\mathrm{ord}_a(\varphi) =
n \in \mathbb{Z}$, then $\mathrm{pp}_a(\mathrm{dlog}_a(\varphi)) = n X \in \Bbbk[X]$. -/
theorem principalPart_logDeriv_of_order_eq {φ : meromorphicGerms 𝕜 a} {n : ℤ}
    (hord : order φ = n) :
    principalPart (logDeriv φ) = Polynomial.C (n : 𝕜) * Polynomial.X := by
  have hpp0 : principalPart (logDeriv φ - (n : 𝕜) • (coordinate a)⁻¹) = 0 :=
    mem_valuationSubring_iff_principalPart_eq_zero.mp
      (mem_valuationSubring_iff_mem_orderGE.mpr
        (logDeriv_sub_smul_coordinate_inv_mem_orderGE_zero hord))
  have heval : evalInvSub a (Polynomial.C (n : 𝕜) * Polynomial.X) = (n : 𝕜) • (coordinate a)⁻¹ := by
    apply Subtype.ext
    rw [coe_evalInvSub, coe_smul, coe_inv, coe_coordinate, ← Germ.coe_inv, ← Germ.coe_smul]
    congr 1; funext z; simp [smul_eq_mul]
  have hsplit : logDeriv φ = evalInvSub a (Polynomial.C (n : 𝕜) * Polynomial.X) +
      (logDeriv φ - (n : 𝕜) • (coordinate a)⁻¹) := by rw [heval, add_sub_cancel]
  rw [hsplit, map_add, hpp0, add_zero, principalPart_evalInvSub_of_coeff_zero]; simp

section CharZeroLogDeriv
variable [CharZero 𝕜]

/-- If $\mathrm{char}(\Bbbk) = 0$ and $\mathrm{ord}_a(\varphi) = n \neq 0$, then
$\mathrm{ord}_a(\mathrm{dlog}_a(\varphi)) = -1$. -/
theorem order_logDeriv_of_order_eq {φ : meromorphicGerms 𝕜 a} {n : ℤ}
    (hord : order φ = n) (hn : n ≠ 0) : order (logDeriv φ) = (-1 : ℤ) := by
  set ψ := logDeriv φ - (n : 𝕜) • (coordinate a)⁻¹
  have hψ : ψ ∈ orderGE a 0 := logDeriv_sub_smul_coordinate_inv_mem_orderGE_zero hord
  have hsplit : logDeriv φ = (n : 𝕜) • (coordinate a)⁻¹ + ψ := by simp only [ψ, add_sub_cancel]
  have hmain_ord : order ((n : 𝕜) • (coordinate (𝕜 := 𝕜) a)⁻¹) = (-1 : ℤ) := by
    rw [order_smul_of_ne_zero (Int.cast_ne_zero.mpr hn), ← zpow_neg_one, order_coordinate_zpow]
  have hlt : order ((n : 𝕜) • (coordinate (𝕜 := 𝕜) a)⁻¹) < order ψ :=
    hmain_ord.symm ▸ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (-1 : ℤ) < 0))
      ((mem_orderGE _ _).mp hψ)
  obtain ⟨f, hf, hf_eq⟩ := exists_mk ((n : 𝕜) • (coordinate (𝕜 := 𝕜) a)⁻¹)
  obtain ⟨g, hg, hg_eq⟩ := exists_mk ψ
  rw [hsplit, ← hf_eq, ← hg_eq, ← mk_add, order_mk]
  rw [← hf_eq, order_mk] at hmain_ord hlt; rw [← hg_eq, order_mk] at hlt
  exact (meromorphicOrderAt_add_eq_left_of_lt hg hlt).trans hmain_ord

/-- If $\mathrm{char}(\Bbbk) = 0$ and $\varphi \neq 0$, then $\mathrm{dlog}_a(\varphi)$ is regular
at $a$ if and only if $\mathrm{ord}_a(\varphi) = 0$. -/
theorem logDeriv_mem_orderGE_zero_iff {φ : meromorphicGerms 𝕜 a} (hφ : φ ≠ 0) :
    logDeriv φ ∈ orderGE a 0 ↔ order φ = 0 := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((order_eq_top_iff φ).not.mpr hφ)
  have hord : order φ = n := hn.symm
  refine ⟨fun hreg ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hne
    have hl := order_logDeriv_of_order_eq hord (fun h ↦ hne (by simp [hord, h]))
    rw [mem_orderGE, hl, WithTop.coe_le_coe] at hreg; omega
  · have hn0 : n = 0 := WithTop.coe_inj.mp (hord.symm.trans h0)
    simpa [hn0] using logDeriv_sub_smul_coordinate_inv_mem_orderGE_zero hord

end CharZeroLogDeriv
end DerivationAndLogDeriv

/-! ### Complex residue intertwining and differential residue pairing -/

section ComplexResiduePairing
variable {a : ℂ}

/-- Over $\mathbb{C}$, $\mathrm{Res}_a(\varphi) = \mathrm{coeff}_{-1}(\mathcal{L}_a(\varphi))$. -/
theorem residue_eq_coeff_laurentSeries_neg_one (φ : meromorphicGerms ℂ a) :
    residue a φ = (laurentSeries a φ).coeff (-1) := by
  obtain ⟨f, hf, rfl⟩ := exists_mk φ
  have h1 := coeff_laurentSeries_neg (mk f hf) one_ne_zero; rw [Nat.cast_one] at h1
  rw [h1, coeff_principalPart_one_eq_residue (coe_mk f hf), residue_mk]

/-- Differential residue pairing $(\varphi, \psi) \mapsto \mathrm{Res}_a(\varphi \psi')$. -/
def diffResiduePairing (a : ℂ) : LinearMap.BilinForm ℂ (meromorphicGerms ℂ a) :=
  ((LinearMap.mul ℂ (meromorphicGerms ℂ a)).compl₂ derivation.toLinearMap).compr₂ (residue a)

/-- Definitional unfolding of `diffResiduePairing a` as a bilinear form. -/
theorem diffResiduePairing_def (a : ℂ) :
    diffResiduePairing a =
      ((LinearMap.mul ℂ (meromorphicGerms ℂ a)).compl₂ derivation.toLinearMap).compr₂
        (residue a) := by rw [diffResiduePairing]

/-- Evaluating `diffResiduePairing a` on `(φ, ψ)` yields `residue a (φ * derivation ψ)`. -/
@[simp, grind =] theorem diffResiduePairing_apply (φ ψ : meromorphicGerms ℂ a) :
    diffResiduePairing a φ ψ = residue a (φ * derivation ψ) := by rw [diffResiduePairing_def]; rfl

/-- `laurentSeries` pulls back `LaurentSeries.residuePairing ℂ` to `diffResiduePairing a`. -/
theorem diffResiduePairing_eq_laurentSeries_residuePairing (φ ψ : meromorphicGerms ℂ a) :
    diffResiduePairing a φ ψ =
      LaurentSeries.residuePairing ℂ (laurentSeries a φ) (laurentSeries a ψ) := by
  rw [diffResiduePairing_apply, residue_eq_coeff_laurentSeries_neg_one, map_mul,
    laurentSeries_derivation, LaurentSeries.residuePairing_apply]

/-- Alternation: $B_a^{\mathrm{diff}}(\varphi, \varphi) = 0$. -/
theorem diffResiduePairing_self (φ : meromorphicGerms ℂ a) :
    diffResiduePairing a φ φ = 0 := by
  rw [diffResiduePairing_eq_laurentSeries_residuePairing, LaurentSeries.residuePairing_self]

/-- Skew-symmetry: $B_a^{\mathrm{diff}}(\varphi, \psi) = -B_a^{\mathrm{diff}}(\psi, \varphi)$. -/
theorem diffResiduePairing_eq_neg_swap (φ ψ : meromorphicGerms ℂ a) :
    diffResiduePairing a φ ψ = -diffResiduePairing a ψ φ := by
  rw [diffResiduePairing_eq_laurentSeries_residuePairing,
    diffResiduePairing_eq_laurentSeries_residuePairing, LaurentSeries.residuePairing_eq_neg_swap]

/-- Vanishing against the unit germ: $B_a^{\mathrm{diff}}(\partial_a \varphi, 1) = 0$. -/
theorem diffResiduePairing_derivation_one (φ : meromorphicGerms ℂ a) :
    diffResiduePairing a (derivation φ) 1 = 0 := by simp

/-- Exact derivatives have zero residue: $\mathrm{Res}_a(\partial_a \varphi) = 0$. -/
@[simp] theorem residue_derivation (φ : meromorphicGerms ℂ a) : residue a (derivation φ) = 0 := by
  rw [residue_eq_coeff_laurentSeries_neg_one, laurentSeries_derivation,
    LaurentSeries.coeff_neg_one_derivative]

/-- Local residue form of the argument principle on meromorphic germs: if $\mathrm{ord}_a(\varphi)
= n \in \mathbb{Z}$, then $\mathrm{Res}_a(\mathrm{dlog}_a(\varphi)) = n$. -/
theorem residue_logDeriv_of_order_eq {φ : meromorphicGerms ℂ a} {n : ℤ} (hord : order φ = n) :
    residue a (logDeriv φ) = (n : ℂ) := by
  have h1 := coeff_laurentSeries_neg (logDeriv φ) one_ne_zero; rw [Nat.cast_one] at h1
  rw [residue_eq_coeff_laurentSeries_neg_one, h1, principalPart_logDeriv_of_order_eq hord]
  simp

/-- Vanishing on regular germs: $B_a^{\mathrm{diff}}(R_a, R_a) = \{0\}$. -/
theorem diffResiduePairing_eq_zero_of_mem_orderGE_zero {φ ψ : meromorphicGerms ℂ a}
    (hφ : φ ∈ orderGE a 0) (hψ : ψ ∈ orderGE a 0) : diffResiduePairing a φ ψ = 0 := by
  rw [diffResiduePairing_apply]
  exact residue_mul_eq_zero_of_mem_orderGE hφ (derivation_mem_orderGE_zero hψ) (by omega)

end ComplexResiduePairing
end TauCeti.meromorphicGerms
