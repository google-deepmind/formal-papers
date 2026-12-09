module

public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

import PaperLib.FieldTheory.FunctionField.LinearSeries
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Conorm
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch
import TauCeti.FieldTheory.FunctionField.Different.Separating
import TauCeti.FieldTheory.FunctionField.Differential.LocalOrder
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
import TauCeti.FieldTheory.Separable.Regular

/-!
# Normalized Canonical Differentials, Mumford Normal Generation, and Goppa Star Products

For an algebraic function field `F / k` with exact constant field `k`, this module establishes
three foundational results on canonical Weil differentials, multiplicative generation of
Riemann–Roch spaces, and componentwise star products of algebraic-geometry Goppa codes:

1. **Normalized canonical Weil differentials and functional-differential Goppa duality**:
   given finitely many distinct rational places `P : ι → Place k F`, weak approximation constructs
   a nonzero Weil differential `ω ∈ Ω_F` with simple poles `v_{P_i}(ω) = -1` and normalized local
   residues `ω_{P_i}(1) = 1` at every `P_i`. Writing `W = (ω)`, the differential Goppa code
   `C_Ω(P, G)` and the Euclidean dual `C_L(P, G)^⊥` coincide with the functional Goppa code
   `C_L(P, W + D_P - G)`.
2. **Mumford's normal-generation theorem for Riemann–Roch spaces**:
   for a geometrically reduced function field `F / k` of genus `g` with exact constant field `k`
   (including every function field over a perfect constant field) and divisors `A, B` satisfying
   `2 * g ≤ deg A` and `2 * g + 1 ≤ deg B`, the product of Riemann–Roch spaces fills the full
   ambient Riemann–Roch space:
   `riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B)`.
   The proof is characteristic-free, combining finite separable constant-field descent with an
   inductive general-position divisor construction and the nonspecial repartition decomposition
   `A_F(A - D) + F = A_F`.
3. **Componentwise star product of functional Goppa codes**:
   evaluating products of sections shows `C_L(P, A) * C_L(P, B) ≤ C_L(P, A + B)` unconditionally,
   with equality `C_L(P, A) * C_L(P, B) = C_L(P, A + B)` (and iterated power equalities
   `C_L(P, A) * C_L(P, B) ^ m = C_L(P, A + m • B)`) whenever Mumford's degree bounds hold,
   accompanied by concrete Reed–Solomon star-product and degree-sharpness witnesses on `RatFunc ℚ`.

## Main declarations

- `TauCeti.Divisor.exists_weilDifferential_order_neg_one_residue_one`,
  `TauCeti.Divisor.coeff_add_goppaEvalDivisor_sub_eq_zero`,
  `TauCeti.Divisor.coeff_weilDifferentialDivisor_add_goppaEvalDivisor_sub`,
  `TauCeti.Divisor.goppaDiffCode_eq_goppaEvalCode_of_weilDifferential`,
  `TauCeti.Divisor.euclideanDual_goppaEvalCode_eq_goppaEvalCode`,
  `TauCeti.Divisor.exists_canonical_divisor_euclideanDual_goppaEvalCode`:
  normalized canonical Weil differentials and functional realization of `C_Ω(P, G)` and
  `C_L(P, G)^⊥`.
- `TauCeti.Divisor.riemannRochSpace_pow_le`,
  `TauCeti.Divisor.riemannRochSpace_mul_eq_of_encard_rational_places`,
  `TauCeti.Divisor.riemannRochSpace_mul_eq_of_two_mul_genus_le_degree`,
  `TauCeti.Divisor.riemannRochSpace_mul_eq_of_two_mul_genus_add_one_le_degree`,
  `TauCeti.Divisor.riemannRochSpace_mul_pow_eq_of_two_mul_genus_add_one_le_degree`,
  `TauCeti.Divisor.riemannRochSpace_mul_pow_eq_of_two_mul_genus_le_degree`,
  `TauCeti.Divisor.riemannRochSpace_pow_eq_nsmul`,
  `TauCeti.Divisor.riemannRochSpace_mul_eq_of_perfectField`,
  `TauCeti.Divisor.riemannRochSpace_pow_eq_nsmul_of_perfectField`:
  Mumford's normal-generation theorem and iterated power corollaries.
- `TauCeti.Divisor.goppaEvalLinearMap_mul`, `TauCeti.Divisor.goppaEvalCode_mul_le`,
  `TauCeti.Divisor.goppaEvalCode_pow_le`,
  `TauCeti.Divisor.goppaEvalCode_mul_eq_of_riemannRochSpace_mul_eq`,
  `TauCeti.Divisor.goppaEvalCode_mul_eq_of_two_mul_genus_le_degree`,
  `TauCeti.Divisor.goppaEvalCode_mul_eq_of_two_mul_genus_add_one_le_degree`,
  `TauCeti.Divisor.goppaEvalCode_mul_pow_eq_of_two_mul_genus_add_one_le_degree`,
  `TauCeti.Divisor.goppaEvalCode_mul_pow_eq_of_two_mul_genus_le_degree`,
  `TauCeti.Divisor.goppaEvalCode_pow_eq_nsmul`,
  `TauCeti.Divisor.goppaEvalCode_mul_eq_of_perfectField`,
  `TauCeti.Divisor.ratReedSolomonEvalCodeFin4_mul_self`,
  `TauCeti.Divisor.riemannRochSpace_mul_ne_of_degree_lt_two_mul_genus_ratFunc`:
  componentwise star products of functional Goppa codes and concrete `RatFunc ℚ` witnesses.

## References

- D. Mumford, *Varieties defined by quadratic equations*, in *Questions on Algebraic Varieties*
  (C.I.M.E., Varenna, 1969), Edizioni Cremonese, Rome, 1970, pp. 29–100.
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer, 2009.
- A. Couvreur, I. Márquez-Corbella, and R. Pellikaan, *Cryptanalysis of McEliece cryptosystem
  based on algebraic geometry codes and their subcodes*, IEEE Trans. Inform. Theory 63 (2017),
  5404–5418.
-/

public section

open scoped IntermediateField WithZero
open TauCeti TauCeti.AlgebraicGeometry Polynomial

namespace TauCeti.Divisor

/-- Module-local `AddCommGroup (Module.Dual R M)` instance forwarding `LinearMap.addCommGroup`
across the `module` boundary. -/
local instance instAddCommGroupModuleDualMumford {R M : Type*} [Ring R] [AddCommMonoid M]
    [Module R M] : AddCommGroup (Module.Dual R M) := LinearMap.addCommGroup

/-! ### Part 1: Normalized Canonical Weil Differential and Goppa Duality -/

section CanonicalDifferentialDuality

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

private theorem valuation_le_exp_neg_one_of_lt_one' {Q : Place k F} {x : F}
    (hlt : Q.valuation x < 1) : Q.valuation x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos := (Q.valuation_lt_one_iff_ord_pos hx).mp hlt
    rw [Q.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp]; omega

private theorem repartitionDualComponent_apply_eq_evalAtRational_mul'
    {D : Divisor k F} {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialFiltration D) {Q : Place k F} (hQ : Q.degree = 1)
    (hDQ : D.coeff Q = -1) (z : Q.integers) :
    repartitionDualComponent ω Q (z : F) =
      Q.evalAtRational hQ z * repartitionDualComponent ω Q 1 := by
  set c : k := Q.evalAtRational hQ z
  have hle : Q.valuation ((z : F) - algebraMap k F c) ≤ WithZero.exp (D.coeff Q) :=
    hDQ ▸ valuation_le_exp_neg_one_of_lt_one' (Q.valuation_sub_evalAtRational_lt_one hQ z)
  have hkill := repartitionDualComponent_apply_eq_zero_of_le hω Q hle
  have hsmul : algebraMap k F c = c • (1 : F) := by rw [Algebra.smul_def, mul_one]
  rw [map_sub, hsmul, map_smul, smul_eq_mul, sub_eq_zero] at hkill
  exact hkill

/-- **Normalized canonical Weil differential along rational places**: for any finite injective
family `P : ι → Place k F` of rational places over an exact constant field `k`, there exists a
nonzero Weil differential `ω ∈ Ω_F` satisfying `v_{P_i}(ω) = -1` and `ω_{P_i}(1) = 1` for every
`i : ι`. -/
theorem exists_weilDifferential_order_neg_one_residue_one [Finite ι] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) :
    ∃ (ω : Module.Dual k ↥(repartitionSpace k F)) (hωmem : ω ∈ weilDifferentialSpace k F)
      (hω0 : ω ≠ 0),
      (∀ i, weilDifferentialOrder hF hex hωmem hω0 (P i) = -1) ∧
      ∀ i, repartitionDualComponent ω (P i) 1 = 1 := by
  obtain ⟨ω₀, hω₀mem, hω₀0⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF)
  by_cases hι : IsEmpty ι
  · exact ⟨ω₀, hω₀mem, hω₀0, fun i ↦ hι.elim i, fun i ↦ hι.elim i⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
  let r : ι → ℤ := fun i ↦ weilDifferentialOrder hF hex hω₀mem hω₀0 (P i)
  let m : ι → ℤ := fun i ↦ -r i - 1
  choose t htunif using fun i : ι ↦ (P i).exists_isUniformizer
  have htord (i : ι) : (P i).ord (t i) = 1 := ((P i).isUniformizer_iff_ord_eq_one).mp (htunif i)
  have ht0 (i : ι) : t i ≠ 0 := by
    rintro h0; have := htord i; rw [h0, Place.ord_zero] at this; omega
  let c : ι → k := fun i ↦ repartitionDualComponent ω₀ (P i) (t i ^ m i)
  have hc0 (i : ι) : c i ≠ 0 :=
    repartitionDualComponent_uniformizer_zpow_ne_zero hF hex hω₀mem hω₀0 (hP i) (htunif i)
  let f : ι → F := fun i ↦ (c i)⁻¹ • (t i ^ m i)
  have hf0 (i : ι) : f i ≠ 0 :=
    smul_ne_zero (inv_ne_zero (hc0 i)) (zpow_ne_zero _ (ht0 i))
  have hford (i : ι) : (P i).ord (f i) = m i := by
    have h1 : algebraMap k F (c i)⁻¹ ≠ 0 := (_root_.map_ne_zero _).mpr (inv_ne_zero (hc0 i))
    have h2 : t i ^ m i ≠ 0 := zpow_ne_zero _ (ht0 i)
    rw [show f i = algebraMap k F (c i)⁻¹ * t i ^ m i from Algebra.smul_def _ _,
      (P i).ord_mul h1 h2, Place.ord_algebraMap, zero_add, Place.ord_zpow, htord i, mul_one]
  have hfcomp (i : ι) : repartitionDualComponent ω₀ (P i) (f i) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hc0 i)]
  obtain ⟨z, hz⟩ := Place.exists_forall_ord_sub_eq hPinj f (fun i ↦ -r i)
  have hz_prop (i : ι) : z ≠ 0 ∧ (P i).ord z = m i ∧
      repartitionDualComponent ω₀ (P i) (z - f i) = 0 := by
    have hm_def : m i = -r i - 1 := rfl
    rcases eq_or_ne (z - f i) 0 with hsub0 | hsub0
    · have hzf : z = f i := sub_eq_zero.mp hsub0
      exact ⟨hzf ▸ hf0 i, hzf ▸ hford i, by rw [hsub0, map_zero]⟩
    · have hord_ne : (P i).ord (z - f i) ≠ (P i).ord (f i) := by
        rw [hz i, hford i, hm_def]; omega
      have hz_add : z = (z - f i) + f i := (sub_add_cancel z (f i)).symm
      have hz0 : z ≠ 0 := by
        intro h0
        have := hz i
        rw [h0, zero_sub, Place.ord_neg, hford i, hm_def] at this
        omega
      have hordz : (P i).ord z = m i := by
        rw [hz_add, (P i).ord_add_eq_min_of_ord_ne hsub0 (hf0 i) hord_ne, hz i, hford i]
        omega
      have hval : (P i).valuation (z - f i) ≤ WithZero.exp (r i) := by
        rw [(P i).valuation_eq_exp_neg_ord hsub0, hz i, neg_neg]
      exact ⟨hz0, hordz, (isGreatest_weilDifferentialOrder hF hex hω₀mem hω₀0 (P i)).1 _ hval⟩
  have hz0 : z ≠ 0 := (hz_prop i₀).1
  let ω := repartitionDualMul hF z ω₀
  have hωmem : ω ∈ weilDifferentialSpace k F :=
    repartitionDualMul_mem_weilDifferentialSpace hF z hω₀mem
  have hω0 : ω ≠ 0 := repartitionDualMul_ne_zero hF hz0 hω₀0
  refine ⟨ω, hωmem, hω0, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hord := weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul hF hex
      hωmem hω0 hω₀mem hω₀0 (z := z) rfl (P i)
    have hzi := (hz_prop i).2.1
    have hm_def : m i = -r i - 1 := rfl
    have hr_def : r i = weilDifferentialOrder hF hex hω₀mem hω₀0 (P i) := rfl
    omega
  · rw [repartitionDualComponent_repartitionDualMul, mul_one,
      show z = f i + (z - f i) by ring, map_add, hfcomp i, (hz_prop i).2.2, add_zero]

variable [Fintype ι]

/-- If `W` has coefficient `-1` at every `P i` and `G` has coefficient `0` at every `P i` for an
injective family `P`, then `W + goppaEvalDivisor P - G` has coefficient `0` at every `P i`. -/
theorem coeff_add_goppaEvalDivisor_sub_eq_zero {P : ι → Place k F} (hPinj : Function.Injective P)
    {W G : Divisor k F} (hW : ∀ i, W.coeff (P i) = -1) (hG : ∀ i, G.coeff (P i) = 0) (i : ι) :
    (W + goppaEvalDivisor P - G).coeff (P i) = 0 := by
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, hW i, coeff_goppaEvalDivisor_apply hPinj i,
    hG i]
  omega

/-- Support-disjointness of the dual divisor `(ω) + D_P - G` along an injective family `P` of
places where `v_{P_i}(ω) = -1` and `G(P_i) = 0`. -/
theorem coeff_weilDifferentialDivisor_add_goppaEvalDivisor_sub (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    {ω : Module.Dual k ↥(repartitionSpace k F)} {hωmem : ω ∈ weilDifferentialSpace k F}
    {hω0 : ω ≠ 0} (hW : ∀ i, weilDifferentialOrder hF hex hωmem hω0 (P i) = -1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (i : ι) :
    (weilDifferentialDivisor hF hex hωmem hω0 + goppaEvalDivisor P - G).coeff (P i) = 0 :=
  coeff_add_goppaEvalDivisor_sub_eq_zero hPinj
    (fun j ↦ (coeff_weilDifferentialDivisor hF hex hωmem hω0 (P j)).trans (hW j)) hG i

/-- **Functional realization of a differential Goppa code**: if `ω ∈ Ω_F \ {0}` has divisor
`W = (ω)` with `v_{P_i}(ω) = -1` and `ω_{P_i}(1) = 1` at every `P_i`, then
`C_Ω(P, G) = C_L(P, W + D_P - G)`. -/
theorem goppaDiffCode_eq_goppaEvalCode_of_weilDifferential (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hωmem : ω ∈ weilDifferentialSpace k F)
    (hω0 : ω ≠ 0) (hW : ∀ i, weilDifferentialOrder hF hex hωmem hω0 (P i) = -1)
    (hres : ∀ i, repartitionDualComponent ω (P i) 1 = 1)
    {G : Divisor k F}
    (hWDG : ∀ i,
      (weilDifferentialDivisor hF hex hωmem hω0 + goppaEvalDivisor P - G).coeff (P i) = 0) :
    goppaDiffCode P G = goppaEvalCode hP hWDG := by
  set W := weilDifferentialDivisor hF hex hωmem hω0
  have hgreat := isGreatest_weilDifferentialDivisor hF hex hωmem hω0
  have hab : W - (G - goppaEvalDivisor P) = W + goppaEvalDivisor P - G := by abel
  let e := riemannRochSpaceEquivWeilDifferentialFiltration hF hex hgreat (G - goppaEvalDivisor P)
  have hcomp (f : riemannRochSpace (W + goppaEvalDivisor P - G)) :
      goppaDiffLinearMap P G (e ⟨f.1, hab.symm ▸ f.2⟩) = goppaEvalLinearMap hP hWDG f := by
    ext i
    rw [goppaDiffLinearMap_apply, riemannRochSpaceEquivWeilDifferentialFiltration_apply,
      repartitionDualComponent_repartitionDualMul, mul_one, goppaEvalLinearMap_apply]
    have hWi : W.coeff (P i) = -1 :=
      (coeff_weilDifferentialDivisor hF hex hωmem hω0 (P i)).trans (hW i)
    have heval := repartitionDualComponent_apply_eq_evalAtRational_mul' hgreat.1 (hP i) hWi
      ⟨f.1, mem_integers_of_mem_riemannRochSpace (hWDG i) f.2⟩
    rw [heval, hres i, mul_one]
  ext v
  rw [mem_goppaDiffCode_iff, mem_goppaEvalCode_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨η, rfl⟩
    obtain ⟨f₀, rfl⟩ := e.surjective η
    exact ⟨⟨f₀.1, hab ▸ f₀.2⟩, (hcomp ⟨f₀.1, hab ▸ f₀.2⟩).symm⟩
  · rintro ⟨f, rfl⟩
    exact ⟨e ⟨f.1, hab.symm ▸ f.2⟩, hcomp f⟩

/-- **Euclidean dual of a functional Goppa code via a normalized canonical differential**: under a
Weil differential `ω` with `v_{P_i}(ω) = -1` and `ω_{P_i}(1) = 1`, the Euclidean dual of
`C_L(P, G)` equals `C_L(P, (ω) + D_P - G)`. -/
theorem euclideanDual_goppaEvalCode_eq_goppaEvalCode (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hωmem : ω ∈ weilDifferentialSpace k F) (hω0 : ω ≠ 0)
    (hW : ∀ i, weilDifferentialOrder hF hex hωmem hω0 (P i) = -1)
    (hres : ∀ i, repartitionDualComponent ω (P i) 1 = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hWDG : ∀ i,
      (weilDifferentialDivisor hF hex hωmem hω0 + goppaEvalDivisor P - G).coeff (P i) = 0) :
    Submodule.euclideanDual (goppaEvalCode hP hG) = goppaEvalCode hP hWDG :=
  (goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex hPinj hP hG).symm.trans
    (goppaDiffCode_eq_goppaEvalCode_of_weilDifferential hF hex hP hωmem hω0 hW hres hWDG)

/-- **Existence of a canonical divisor realizing Euclidean Goppa duality**: for any injective
family `P : ι → Place k F` of rational places and any divisor `G` avoiding `P`, there exists a
canonical (Riemann–Roch) divisor `W` with `W(P_i) = -1` for all `i` such that both `C_Ω(P, G)` and
`C_L(P, G)^⊥` equal `C_L(P, W + D_P - G)`. -/
theorem exists_canonical_divisor_euclideanDual_goppaEvalCode (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    ∃ (W : Divisor k F) (hWDG : ∀ i, (W + goppaEvalDivisor P - G).coeff (P i) = 0),
      W.IsRiemannRochDivisor (genus k F) ∧
      (∀ i, W.coeff (P i) = -1) ∧
      goppaDiffCode P G = goppaEvalCode hP hWDG ∧
      Submodule.euclideanDual (goppaEvalCode hP hG) = goppaEvalCode hP hWDG := by
  obtain ⟨ω, hωmem, hω0, hW, hres⟩ :=
    exists_weilDifferential_order_neg_one_residue_one hF hex hPinj hP
  have hWDG := coeff_weilDifferentialDivisor_add_goppaEvalDivisor_sub hF hex hPinj hW hG
  refine ⟨weilDifferentialDivisor hF hex hωmem hω0, hWDG,
    isRiemannRochDivisor_weilDifferentialDivisor hF hex hωmem hω0,
    fun i ↦ (coeff_weilDifferentialDivisor hF hex hωmem hω0 (P i)).trans (hW i),
    goppaDiffCode_eq_goppaEvalCode_of_weilDifferential hF hex hP hωmem hω0 hW hres hWDG,
    euclideanDual_goppaEvalCode_eq_goppaEvalCode hF hex hPinj hP hωmem hω0 hW hres hG hWDG⟩

end CanonicalDifferentialDuality

/-! ### Part 2: Mumford's Normal-Generation Theorem for Riemann–Roch Spaces -/

section MumfordNormalGeneration

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma finiteDimensional_of_le_sub {M : Type*} [AddCommGroup M] [Module k M]
    {S T : Submodule k M} (h : S ≤ T) [FiniteDimensional k T] : FiniteDimensional k S :=
  Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- The `m`-th power of `L(A)` is contained in `L(m • A)` for every `m : ℕ`. -/
theorem riemannRochSpace_pow_le (A : Divisor k F) :
    ∀ m : ℕ, riemannRochSpace A ^ m ≤ riemannRochSpace (m • A)
  | 0 => by
    rw [pow_zero, zero_nsmul, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact one_mem_riemannRochSpace_iff.mpr le_rfl
  | m + 1 => by
    rw [pow_succ, succ_nsmul]
    exact (Submodule.mul_le.mpr fun _ hx _ hy ↦
      Submodule.mul_mem_mul (riemannRochSpace_pow_le A m hx) hy).trans
        (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add (m • A) A)

/-- For any divisor `C` with `1 ≤ ℓ(C)`, at most `deg C` places fail to drop `ℓ(C)` when
subtracted. -/
private lemma exists_finset_card_le_degree_forall_dim_sub_lt (hF : IsFunctionField k F)
    {C : Divisor k F} (hC : 1 ≤ C.dim) :
    ∃ S : Finset (Place k F), (S.card : ℤ) ≤ C.degree ∧
      ∀ Q : Place k F, Q ∉ S → (C - WeilDivisor.ofPoint Q).dim < C.dim := by
  have hne : riemannRochSpace C ≠ ⊥ := (one_le_dim_iff_riemannRochSpace_ne_bot hF C).mp hC
  obtain ⟨u, huC, hu0⟩ := (Submodule.ne_bot_iff _).mp hne
  let zu : Fˣ := Units.mk0 u hu0
  let Z : Divisor k F := principal hF zu + C
  have hZ0 : 0 ≤ Z := (mem_riemannRochSpace_units_iff hF).mp huC
  have hZdeg : Z.degree = C.degree := by rw [map_add, degree_principal, zero_add]
  refine ⟨Z.support, hZdeg ▸ card_support_le_degree hF hZ0, fun Q hQ ↦ ?_⟩
  rw [← not_isBasepoint_iff_dim_lt hF, isBasepoint_iff_forall_mem]
  intro hall
  have hZQ : 0 ≤ principal hF zu + (C - WeilDivisor.ofPoint Q) :=
    (mem_riemannRochSpace_units_iff hF).mp (hall u huC)
  have hcoeff := WeilDivisor.coeff_nonneg hZQ Q
  have hZ0Q : Z.coeff Q = 0 := by rwa [WeilDivisor.mem_support_iff, not_not] at hQ
  have hcalc : (principal hF zu + (C - WeilDivisor.ofPoint Q)).coeff Q = Z.coeff Q - 1 := by
    change (principal hF zu + (C - WeilDivisor.ofPoint Q)).coeff Q =
      (principal hF zu + C).coeff Q - 1
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
      WeilDivisor.coeff_ofPoint_self]
    ring
  rw [hcalc, hZ0Q] at hcoeff; omega

/-- Subtracting a rational place that strictly drops `ℓ(C)` decreases `ℓ(C)` by exactly `1`. -/
private lemma dim_sub_ofPoint_eq_sub_one_of_lt (hF : IsFunctionField k F) {C : Divisor k F}
    {Q : Place k F} (hQ : Q.degree = 1) (hlt : (C - WeilDivisor.ofPoint Q).dim < C.dim) :
    (C - WeilDivisor.ofPoint Q).dim = C.dim - 1 := by
  have hle := dim_le_dim_add_degree_sub hF (sub_le_self C (WeilDivisor.ofPoint_nonneg Q))
  rw [degree_sub, degree_ofPoint, hQ] at hle; omega

/-- One-step basepoint-free degree-raising: if `L(A - P) * L(B) = L(A - P + B)` at a rational
place `P` with `2g ≤ deg A`, `2g ≤ deg B`, and `2g - 1 ≤ deg (A + B - P)`, then
`L(A) * L(B) = L(A + B)`. -/
private lemma riemannRochSpace_mul_eq_step_left (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A B : Divisor k F} {P : Place k F} (hP : P.degree = 1)
    (hA : 2 * (genus k F : ℤ) ≤ A.degree) (hB : 2 * (genus k F : ℤ) ≤ B.degree)
    (hAB : 2 * (genus k F : ℤ) - 1 ≤ (A + B - WeilDivisor.ofPoint P).degree)
    (hih : riemannRochSpace (A - WeilDivisor.ofPoint P) * riemannRochSpace B =
      riemannRochSpace (A - WeilDivisor.ofPoint P + B)) :
    riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B) := by
  have := finiteDimensional_riemannRochSpace hF (A + B)
  have := finiteDimensional_of_le_sub (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add A B)
  obtain ⟨f, hfA, hf0, hford⟩ := (not_isBasepoint_iff_exists_ord_eq_neg_coeff).mp
    ((isBasepointFree_iff.mp (isBasepointFree_of_two_mul_genus_le_degree hF hex hA)) P)
  obtain ⟨b, hbB, hb0, hbord⟩ := (not_isBasepoint_iff_exists_ord_eq_neg_coeff).mp
    ((isBasepointFree_iff.mp (isBasepointFree_of_two_mul_genus_le_degree hF hex hB)) P)
  have hab_eq : A - WeilDivisor.ofPoint P + B = A + B - WeilDivisor.ofPoint P := by abel
  have hsub_le : riemannRochSpace (A + B - WeilDivisor.ofPoint P) ≤
      riemannRochSpace A * riemannRochSpace B := by
    rw [← hab_eq, ← hih]
    exact Submodule.mul_le.mpr fun _ hx _ hy ↦
      Submodule.mul_mem_mul
        (riemannRochSpace_mono (sub_le_self A (WeilDivisor.ofPoint_nonneg P)) hx) hy
  have hfb_mem : f * b ∈ riemannRochSpace A * riemannRochSpace B := Submodule.mul_mem_mul hfA hbB
  have hfb_not : f * b ∉ riemannRochSpace (A + B - WeilDivisor.ofPoint P) := by
    intro hmem
    have hord := (mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hf0 hb0)).mp hmem P
    rw [P.ord_mul hf0 hb0, hford, hbord, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
      WeilDivisor.coeff_ofPoint_self] at hord
    omega
  have hlt : Module.finrank k (riemannRochSpace (A + B - WeilDivisor.ofPoint P)) <
      Module.finrank k ↥(riemannRochSpace A * riemannRochSpace B) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hsub_le fun heq ↦ hfb_not (heq ▸ hfb_mem))
  have hle : Module.finrank k ↥(riemannRochSpace A * riemannRochSpace B) ≤
      Module.finrank k (riemannRochSpace (A + B)) :=
    Submodule.finrank_mono (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add A B)
  have hdim1 := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hAB
  have hAB_deg : (A + B - WeilDivisor.ofPoint P).degree = (A + B).degree - 1 := by
    rw [degree_sub, degree_ofPoint, hP, Nat.cast_one]
  have hdim2 := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := A + B) (by omega)
  rw [← dim_def] at hlt hle
  exact Submodule.eq_of_le_of_finrank_eq
    (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add A B)
    (by rw [← dim_def]; omega)

/-- Base case `g = 0`, `deg A = 0`, `deg B = 1` of Mumford's normal-generation theorem. -/
private lemma riemannRochSpace_mul_eq_genus_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0) {A B : Divisor k F}
    (hA : A.degree = 0) (hB : B.degree = 1) :
    riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B) := by
  have := finiteDimensional_riemannRochSpace hF B
  have := finiteDimensional_riemannRochSpace hF (A + B)
  have := finiteDimensional_of_le_sub (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add A B)
  have hdimA := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := A) (by omega)
  have hdimB := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := B) (by omega)
  have hdimAB := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := A + B) (by rw [map_add]; omega)
  rw [map_add] at hdimAB
  have hAne : riemannRochSpace A ≠ ⊥ :=
    (one_le_dim_iff_riemannRochSpace_ne_bot hF A).mp (by omega)
  obtain ⟨f, hfA, hf0⟩ := (Submodule.ne_bot_iff _).mp hAne
  let φ : riemannRochSpace B →ₗ[k] ↥(riemannRochSpace A * riemannRochSpace B) :=
    { toFun := fun b ↦ ⟨f * b.1, Submodule.mul_mem_mul hfA b.2⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext (mul_add f b₁.1 b₂.1)
      map_smul' := fun c b ↦ Subtype.ext (by simp [Algebra.smul_def, mul_left_comm]) }
  have hφinj : Function.Injective φ := fun b₁ b₂ h ↦ Subtype.ext <|
    mul_left_cancel₀ hf0 (congrArg Subtype.val h)
  have hle1 : B.dim ≤ Module.finrank k ↥(riemannRochSpace A * riemannRochSpace B) := by
    rw [dim_def]; exact LinearMap.finrank_le_finrank_of_injective hφinj
  have hle2 : Module.finrank k ↥(riemannRochSpace A * riemannRochSpace B) ≤ (A + B).dim := by
    rw [dim_def]
    exact Submodule.finrank_mono (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add A B)
  exact Submodule.eq_of_le_of_finrank_eq
    (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add A B)
    (by rw [← dim_def]; omega)

/-- General-position selection of `g` distinct rational places `Q_0, …, Q_{g-1}` for the base case
`g ≥ 1`, `deg A = 2g`, `deg B = 2g + 1`. -/
private lemma exists_general_position_places (hF : IsFunctionField k F)
    {K A B : Divisor k F} {g r : ℕ}
    (hKdeg : K.degree = 2 * (g : ℤ) - 2) (hKdim : K.dim = g)
    (hAdeg : A.degree = 2 * (g : ℤ)) (hAdim : A.dim = g + 1)
    (hBdeg : B.degree = 2 * (g : ℤ) + 1) (hr : (K - B + A).dim = r)
    (hcard : ((2 ^ g * (2 * g) + 5 * g + 2 : ℕ) : ℕ∞) ≤
      {P : Place k F | P.degree = 1}.encard) :
    ∃ Q : ℕ → Place k F,
      (∀ i < g, (Q i).degree = 1) ∧
      Set.InjOn Q (Finset.range g) ∧
      (K - ∑ i ∈ Finset.range g, WeilDivisor.ofPoint (Q i)).dim = 0 ∧
      (A - ∑ i ∈ Finset.range g, WeilDivisor.ofPoint (Q i)).dim = 1 ∧
      ∀ T ⊆ Finset.range g, T.card ≤ r →
        (K - B + A - ∑ i ∈ T, WeilDivisor.ofPoint (Q i)).dim = r - T.card := by
  classical
  suffices hrec : ∀ m ≤ g, ∃ Q : ℕ → Place k F,
      (∀ i < m, (Q i).degree = 1) ∧
      Set.InjOn Q (Finset.range m) ∧
      (K - ∑ i ∈ Finset.range m, WeilDivisor.ofPoint (Q i)).dim = g - m ∧
      (A - ∑ i ∈ Finset.range m, WeilDivisor.ofPoint (Q i)).dim = g + 1 - m ∧
      ∀ T ⊆ Finset.range m, T.card ≤ r →
        (K - B + A - ∑ i ∈ T, WeilDivisor.ofPoint (Q i)).dim = r - T.card by
    obtain ⟨Q, hQ1, hQ2, hQ3, hQ4, hQ5⟩ := hrec g le_rfl
    exact ⟨Q, hQ1, hQ2, by simpa using hQ3, by omega, hQ5⟩
  intro m hm
  induction m with
  | zero =>
    obtain ⟨P₀⟩ := Place.nonempty hF
    refine ⟨fun _ ↦ P₀, by simp, by simp, by simpa using hKdim, by simpa using hAdim, ?_⟩
    intro T hT _; rw [Finset.subset_empty.mp hT]; simpa using hr
  | succ m ih =>
    obtain ⟨Q, hQdeg, hQinj, hKQ, hAQ, hTQ⟩ := ih (Nat.le_of_succ_le hm)
    set Em : Divisor k F := ∑ i ∈ Finset.range m, WeilDivisor.ofPoint (Q i)
    have hEm_deg : Em.degree = m := by
      rw [map_sum, Finset.sum_congr rfl fun i hi ↦ by
        rw [degree_ofPoint, hQdeg i (Finset.mem_range.mp hi)]]
      simp
    obtain ⟨S₁, hS₁card, hS₁⟩ := exists_finset_card_le_degree_forall_dim_sub_lt hF
      (C := K - Em) (by omega)
    obtain ⟨S₂, hS₂card, hS₂⟩ := exists_finset_card_le_degree_forall_dim_sub_lt hF
      (C := A - Em) (by omega)
    let ℱ : Finset (Finset ℕ) := (Finset.range m).powerset.filter fun T ↦ T.card < r
    have hℱ_dim (T : Finset ℕ) (hT : T ∈ ℱ) :
        1 ≤ (K - B + A - ∑ i ∈ T, WeilDivisor.ofPoint (Q i)).dim := by
      obtain ⟨hTsub, hTlt⟩ := Finset.mem_filter.mp hT
      have := hTQ T (Finset.mem_powerset.mp hTsub) hTlt.le; omega
    choose S₃ hS₃card hS₃ using fun (T : ℱ) ↦
      exists_finset_card_le_degree_forall_dim_sub_lt hF (hℱ_dim T.1 T.2)
    let Bad : Finset (Place k F) :=
      (Finset.range m).image Q ∪ S₁ ∪ S₂ ∪ ℱ.attach.biUnion S₃
    have hS₁le : S₁.card ≤ 2 * g := by rw [degree_sub, hKdeg, hEm_deg] at hS₁card; omega
    have hS₂le : S₂.card ≤ 2 * g := by rw [degree_sub, hAdeg, hEm_deg] at hS₂card; omega
    have hS₃le (T : ℱ) : (S₃ T).card ≤ 2 * g := by
      have h1 := hS₃card T
      have hdegT : 0 ≤ Divisor.degree (∑ i ∈ T.1, WeilDivisor.ofPoint (Q i)) :=
        degree_nonneg (Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg _)
      rw [degree_sub, degree_add, degree_sub, hKdeg, hBdeg, hAdeg] at h1; omega
    have hℱcard : ℱ.attach.card ≤ 2 ^ g := by
      calc ℱ.attach.card = ℱ.card := Finset.card_attach
        _ ≤ (Finset.range m).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ m := by rw [Finset.card_powerset, Finset.card_range]
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by omega) (Nat.le_of_succ_le hm)
    have hbi_le : (ℱ.attach.biUnion S₃).card ≤ 2 ^ g * (2 * g) :=
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_card_nsmul ℱ.attach (fun T ↦ (S₃ T).card) (2 * g)
          fun T _ ↦ hS₃le T).trans (by simpa using Nat.mul_le_mul_right (2 * g) hℱcard)
    have hBad_lt : Bad.card < 2 ^ g * (2 * g) + 5 * g + 2 := by
      have himg : ((Finset.range m).image Q).card ≤ m :=
        Finset.card_image_le.trans (by rw [Finset.card_range])
      have hunion : Bad.card ≤ ((Finset.range m).image Q).card + S₁.card + S₂.card +
          (ℱ.attach.biUnion S₃).card :=
        (Finset.card_union_le _ _).trans <| Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans <| Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      omega
    obtain ⟨q, hqdeg, hqnot⟩ : ∃ q : Place k F, q.degree = 1 ∧ q ∉ Bad := by
      by_contra hall; push Not at hall
      have hsub : {P : Place k F | P.degree = 1} ⊆ (Bad : Set (Place k F)) := fun P hP ↦ hall P hP
      have hle : ((2 ^ g * (2 * g) + 5 * g + 2 : ℕ) : ℕ∞) ≤ (Bad.card : ℕ∞) :=
        hcard.trans ((Set.encard_le_encard hsub).trans (Set.encard_coe_eq_coe_finsetCard Bad).le)
      exact absurd (Nat.cast_le.mp hle) (by omega)
    simp only [Bad, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_attach, true_and, not_or, not_exists, not_and] at hqnot
    obtain ⟨⟨⟨hqQ, hqS₁⟩, hqS₂⟩, hqS₃⟩ := hqnot
    let Q' : ℕ → Place k F := fun i ↦ if i = m then q else Q i
    have hQ'm : Q' m = q := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hQ'eq (i : ℕ) (hi : i < m) : Q' i = Q i := ite_eq_right_iff.mpr fun h ↦ by omega
    have hsum_succ : ∑ i ∈ Finset.range (m + 1), WeilDivisor.ofPoint (Q' i) =
        Em + WeilDivisor.ofPoint q := by
      rw [Finset.sum_range_succ, hQ'm]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [hQ'eq i (Finset.mem_range.mp hi)]
    refine ⟨Q', ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases him : i = m
      · subst him; rwa [hQ'm]
      · rw [hQ'eq i (by omega)]; exact hQdeg i (by omega)
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_cases him : i = m <;> by_cases hjm : j = m
      · exact him.trans hjm.symm
      · exfalso; rw [him, hQ'm, hQ'eq j (by omega)] at hij; exact hqQ j (by omega) hij.symm
      · exfalso; rw [hjm, hQ'm, hQ'eq i (by omega)] at hij; exact hqQ i (by omega) hij
      · rw [hQ'eq i (by omega), hQ'eq j (by omega)] at hij
        exact hQinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hij
    · rw [hsum_succ, ← sub_sub, dim_sub_ofPoint_eq_sub_one_of_lt hF hqdeg (hS₁ q hqS₁), hKQ]; omega
    · rw [hsum_succ, ← sub_sub, dim_sub_ofPoint_eq_sub_one_of_lt hF hqdeg (hS₂ q hqS₂), hAQ]; omega
    · intro T hT hTr
      by_cases hmT : m ∈ T
      · let T₀ : Finset ℕ := T.erase m
        have hT₀sub : T₀ ⊆ Finset.range m := fun i hi ↦ by
          obtain ⟨him, hiT⟩ := Finset.mem_erase.mp hi
          have := Finset.mem_range.mp (hT hiT); exact Finset.mem_range.mpr (by omega)
        have hTcard : T₀.card + 1 = T.card := Finset.card_erase_add_one hmT
        have hT₀mem : T₀ ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT₀sub, by omega⟩
        have hsumT : ∑ i ∈ T, WeilDivisor.ofPoint (Q' i) =
            (∑ i ∈ T₀, WeilDivisor.ofPoint (Q i)) + WeilDivisor.ofPoint q := by
          rw [← Finset.add_sum_erase _ _ hmT, hQ'm, add_comm]
          congr 1; exact Finset.sum_congr rfl fun i hi ↦
            by rw [hQ'eq i (Finset.mem_range.mp (hT₀sub hi))]
        rw [hsumT, ← sub_sub,
          dim_sub_ofPoint_eq_sub_one_of_lt hF hqdeg (hS₃ ⟨T₀, hT₀mem⟩ q (hqS₃ ⟨T₀, hT₀mem⟩)),
          hTQ T₀ hT₀sub (by omega)]
        omega
      · have hTsub : T ⊆ Finset.range m := fun i hi ↦ by
          have hlt := Finset.mem_range.mp (hT hi)
          have hne : i ≠ m := fun h ↦ hmT (h ▸ hi)
          exact Finset.mem_range.mpr (by omega)
        have hsumT : ∑ i ∈ T, WeilDivisor.ofPoint (Q' i) = ∑ i ∈ T, WeilDivisor.ofPoint (Q i) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hQ'eq i (Finset.mem_range.mp (hTsub hi))]
        rw [hsumT]; exact hTQ T hTsub hTr

/-- Repartition pole-matching step: if `i(A - D) = 0`, `0 ≤ D`, `B` is basepoint-free, and
`L(A + B - D) ≤ L(A) * L(B)`, then `L(A + B) = L(A) * L(B)`. -/
private lemma riemannRochSpace_mul_eq_of_indexOfSpecialty_sub_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A B D : Divisor k F} (hD0 : 0 ≤ D)
    (hB : B.IsBasepointFree) (hiAD : (A - D).indexOfSpecialty = 0)
    (hsub : riemannRochSpace (A + B - D) ≤ riemannRochSpace A * riemannRochSpace B) :
    riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B) := by
  classical
  refine le_antisymm (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add A B) fun w hw ↦ ?_
  have hsup : adeleFiltration (A - D) ⊔ diagonalRepartitions k F = repartitionSpace k F :=
    (weilDifferentialFiltration_eq_bot_iff hF (A - D)).mp
      ((weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hF hex (A - D)).mpr hiAD)
  choose b hbB hb0 hbord using fun P : Place k F ↦
    (not_isBasepoint_iff_exists_ord_eq_neg_coeff).mp ((isBasepointFree_iff.mp hB) P)
  have hbval (P : Place k F) : P.valuation (b P) = WithZero.exp (B.coeff P) := by
    rw [P.valuation_eq_exp_neg_ord (hb0 P), hbord P, neg_neg]
  have hwdiv (P : Place k F) : P.valuation (w / b P) ≤ WithZero.exp (A.coeff P) := by
    rw [map_div₀, hbval P]
    have hwP := mem_riemannRochSpace_iff.mp hw P
    rw [WeilDivisor.coeff_add, WithZero.exp_add] at hwP
    exact div_le_of_le_mul₀ (by simp) (by simp) hwP
  have hex_decomp (P : Place k F) :
      ∃ u ∈ adeleFiltration (A - D), ∃ f : F,
        ∀ Q : Place k F, u Q + f = (singleRepartition P (w / b P) : Place k F → F) Q := by
    have hmem : (singleRepartition P (w / b P) : Place k F → F) ∈
        adeleFiltration (A - D) ⊔ diagonalRepartitions k F := by
      rw [hsup]; exact (singleRepartition P (w / b P)).2
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨f, rfl⟩ := mem_diagonalRepartitions_iff.mp hv
    exact ⟨u, hu, f, fun Q ↦ congrFun huv Q⟩
  choose u hu f hf_eq using hex_decomp
  have hfA (P : Place k F) : f P ∈ riemannRochSpace A := mem_riemannRochSpace_iff.mpr fun Q ↦ by
    have huQ : Q.valuation (u P Q) ≤ WithZero.exp ((A - D).coeff Q) :=
      mem_adeleFiltration_iff.mp (hu P) Q
    have hAD_le : WithZero.exp ((A - D).coeff Q) ≤ WithZero.exp (A.coeff Q) :=
      WithZero.exp_le_exp.mpr (by
        rw [WeilDivisor.coeff_sub]; have := WeilDivisor.coeff_nonneg hD0 Q; omega)
    by_cases hQP : Q = P
    · subst hQP
      have h1 := hf_eq Q Q
      rw [singleRepartition_self] at h1
      have hfeq : f Q = w / b Q - u Q Q := eq_sub_of_add_eq' h1
      rw [hfeq]
      exact (Q.valuation.map_sub _ _).trans (max_le (hwdiv Q) (huQ.trans hAD_le))
    · have h1 := hf_eq P Q
      rw [singleRepartition_of_ne hQP] at h1
      have hfeq : f P = -u P Q := eq_neg_of_add_eq_zero_right h1
      rw [hfeq, Valuation.map_neg]
      exact huQ.trans hAD_le
  have hexp_eq (Q : Place k F) :
      WithZero.exp ((A - D).coeff Q) * WithZero.exp (B.coeff Q) =
        WithZero.exp ((A + B - D).coeff Q) := by
    rw [← WithZero.exp_add]
    congr 1
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_add]; ring
  let v : F := ∑ P ∈ D.support, f P * b P
  have hv_mem : v ∈ riemannRochSpace A * riemannRochSpace B :=
    Submodule.sum_mem _ fun P _ ↦ Submodule.mul_mem_mul (hfA P) (hbB P)
  have hdiff : w - v ∈ riemannRochSpace (A + B - D) := mem_riemannRochSpace_iff.mpr fun Q ↦ by
    by_cases hQ : Q ∈ D.support
    · have hhead : Q.valuation (w - f Q * b Q) ≤ WithZero.exp ((A + B - D).coeff Q) := by
        have h1 := hf_eq Q Q
        rw [singleRepartition_self] at h1
        have hdiff_eq : w - f Q * b Q = u Q Q * b Q := by
          have hu_eq : w / b Q - f Q = u Q Q := sub_eq_of_eq_add h1.symm
          calc w - f Q * b Q = (w / b Q - f Q) * b Q := by
                rw [sub_mul, div_mul_cancel₀ w (hb0 Q)]
            _ = u Q Q * b Q := by rw [hu_eq]
        rw [hdiff_eq, map_mul, hbval Q]
        exact (mul_le_mul' (mem_adeleFiltration_iff.mp (hu Q) Q) le_rfl).trans_eq (hexp_eq Q)
      have htail (P : Place k F) (hPQ : Q ≠ P) :
          Q.valuation (f P * b P) ≤ WithZero.exp ((A + B - D).coeff Q) := by
        have h1 := hf_eq P Q
        rw [singleRepartition_of_ne hPQ] at h1
        have hfeq : f P = -u P Q := eq_neg_of_add_eq_zero_right h1
        rw [hfeq, neg_mul, Valuation.map_neg, map_mul]
        exact (mul_le_mul' (mem_adeleFiltration_iff.mp (hu P) Q)
          (mem_riemannRochSpace_iff.mp (hbB P) Q)).trans_eq (hexp_eq Q)
      have hv_split : w - v = (w - f Q * b Q) - ∑ P ∈ D.support.erase Q, f P * b P := by
        dsimp only [v]; rw [← Finset.add_sum_erase _ _ hQ]; ring
      have hsum_le : Q.valuation (∑ P ∈ D.support.erase Q, f P * b P) ≤
          WithZero.exp ((A + B - D).coeff Q) :=
        Finset.sum_induction _ (fun z ↦ Q.valuation z ≤ WithZero.exp ((A + B - D).coeff Q))
          (fun x y hx hy ↦ (Q.valuation.map_add x y).trans (max_le hx hy)) (by simp)
          fun P hP ↦ htail P (Finset.mem_erase.mp hP).1.symm
      rw [hv_split]
      exact (Q.valuation.map_sub _ _).trans (max_le hhead hsum_le)
    · have hDQ : D.coeff Q = 0 := by rwa [WeilDivisor.mem_support_iff, not_not] at hQ
      have hwv : w - v ∈ riemannRochSpace (A + B) :=
        sub_mem hw (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add A B hv_mem)
      have hval := mem_riemannRochSpace_iff.mp hwv Q
      rwa [WeilDivisor.coeff_sub, hDQ, sub_zero]
  have hw_eq : w = (w - v) + v := (sub_add_cancel w v).symm
  rw [hw_eq]; exact add_mem (hsub hdiff) hv_mem

/-- Base case `g ≥ 1`, `deg A = 2g`, `deg B = 2g + 1` over a function field having sufficiently
many rational places. -/
private lemma riemannRochSpace_mul_eq_positive_genus_exact_degrees (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F) {A B : Divisor k F}
    (hA : A.degree = 2 * (genus k F : ℤ)) (hB : B.degree = 2 * (genus k F : ℤ) + 1)
    (hcard : ((2 ^ genus k F * (2 * genus k F) + 5 * genus k F + 2 : ℕ) : ℕ∞) ≤
      {P : Place k F | P.degree = 1}.encard) :
    riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B) := by
  classical
  set g := genus k F
  obtain ⟨K, hK⟩ := exists_isRiemannRochDivisor hF hex
  have hKdeg : K.degree = 2 * (g : ℤ) - 2 := hK.degree_eq hF hex
  have hKdim : K.dim = g := hK.dim_eq hF hex
  have hAdim : A.dim = g + 1 := by
    have := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (D := A) (by omega)
    omega
  set r := (K - B + A).dim
  have hr_le : r ≤ g - 1 := by
    have hdegKBA : (K - B + A).degree = 2 * (g : ℤ) - 3 := by
      rw [degree_add, degree_sub, hKdeg, hB, hA]; ring
    by_cases hg1 : g = 1
    · have h0 := dim_eq_zero_of_degree_neg hF (D := K - B + A) (by omega); omega
    · have hcliff := two_mul_dim_le_degree_add_two hF hex (D := K - B + A) (by omega) (by omega)
      omega
  obtain ⟨Q, hQdeg, hQinj, hKE, hAE, hTE⟩ :=
    exists_general_position_places hF hKdeg hKdim hA hAdim hB rfl hcard
  set E : Divisor k F := ∑ i ∈ Finset.range g, WeilDivisor.ofPoint (Q i)
  have hEdeg : E.degree = g := by
    rw [map_sum, Finset.sum_congr rfl fun i hi ↦ by
      rw [degree_ofPoint, hQdeg i (Finset.mem_range.mp hi)]]
    simp
  have hAE_ne : riemannRochSpace (A - E) ≠ ⊥ :=
    (one_le_dim_iff_riemannRochSpace_ne_bot hF (A - E)).mp (by omega)
  obtain ⟨s, hsAE, hs0⟩ := (Submodule.ne_bot_iff _).mp hAE_ne
  let zs : Fˣ := Units.mk0 s hs0
  let D : Divisor k F := principal hF zs + (A - E)
  have hD0 : 0 ≤ D := (mem_riemannRochSpace_units_iff hF).mp hsAE
  have hDdeg : D.degree = g := by
    dsimp only [D]; rw [map_add, degree_principal, zero_add, degree_sub, hA, hEdeg]; omega
  have hAD_lin : (Place.orderSystem hF).LinearlyEquivalent (A - D) E :=
    (linearlyEquivalent_iff hF).mpr ⟨zs⁻¹, by dsimp only [D]; rw [principal_inv]; abel⟩
  have hiE : E.indexOfSpecialty = 0 := by
    have hRR := isRiemannRochDivisor_iff.mp hK E
    have hdimE : E.dim = 1 := by omega
    rw [indexOfSpecialty_def, hEdeg, hdimE]; omega
  have hiAD : (A - D).indexOfSpecialty = 0 := by
    rw [indexOfSpecialty_def, dim_eq_of_linearlyEquivalent hF hAD_lin,
      show (A - D).degree = E.degree by rw [degree_sub, hA, hDdeg, hEdeg]; omega,
      ← indexOfSpecialty_def, hiE]
  have hex_at (j : ℕ) (hj : j < g) :
      ∃ a t : F, a ∈ riemannRochSpace (A - (E - WeilDivisor.ofPoint (Q j))) ∧
        a ∈ riemannRochSpace A ∧ a ≠ 0 ∧ (Q j).ord a = -A.coeff (Q j) ∧
        t ∈ riemannRochSpace (B - D) ∧ t ∈ riemannRochSpace B ∧ t ≠ 0 ∧
        (Q j).ord t = -(B - D).coeff (Q j) := by
    have hj_mem : j ∈ Finset.range g := Finset.mem_range.mpr hj
    let Tj : Finset ℕ := (Finset.range g).erase j
    have hTj_card : Tj.card = g - 1 := by
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_range]
    obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq (s := Tj) (n := r) (by omega)
    have hT₀range : T₀ ⊆ Finset.range g := hT₀sub.trans (Finset.erase_subset j _)
    have hT₀0 : (K - B + A - ∑ i ∈ T₀, WeilDivisor.ofPoint (Q i)).dim = 0 := by
      rw [hTE T₀ hT₀range hT₀card.le, hT₀card, Nat.sub_self]
    have hEj_eq : E - WeilDivisor.ofPoint (Q j) = ∑ i ∈ Tj, WeilDivisor.ofPoint (Q i) := by
      dsimp only [E, Tj]; rw [← Finset.add_sum_erase _ _ hj_mem]; abel
    have hT₀le : K - B + A - (E - WeilDivisor.ofPoint (Q j)) ≤
        K - B + A - ∑ i ∈ T₀, WeilDivisor.ofPoint (Q i) := by
      rw [hEj_eq]
      exact sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hT₀sub
        fun i _ _ ↦ WeilDivisor.ofPoint_nonneg _) _
    have hKBAj0 : (K - B + A - (E - WeilDivisor.ofPoint (Q j))).dim = 0 :=
      Nat.eq_zero_of_le_zero (hT₀0 ▸ dim_mono hF hT₀le)
    have hlin_BDj : (Place.orderSystem hF).LinearlyEquivalent
        (K - (B - D - WeilDivisor.ofPoint (Q j)))
        (K - B + A - (E - WeilDivisor.ofPoint (Q j))) :=
      (linearlyEquivalent_iff hF).mpr ⟨zs, by dsimp only [D]; abel⟩
    have hKBDj0 : (K - (B - D - WeilDivisor.ofPoint (Q j))).dim = 0 :=
      (dim_eq_of_linearlyEquivalent hF hlin_BDj).trans hKBAj0
    have hKBD0 : (K - (B - D)).dim = 0 :=
      Nat.eq_zero_of_le_zero (hKBDj0 ▸ dim_mono hF
        (sub_le_sub_left (sub_le_self _ (WeilDivisor.ofPoint_nonneg _)) K))
    have hRR_BD := isRiemannRochDivisor_iff.mp hK (B - D)
    have hRR_BDj := isRiemannRochDivisor_iff.mp hK (B - D - WeilDivisor.ofPoint (Q j))
    rw [degree_sub, hB, hDdeg, hKBD0] at hRR_BD
    rw [degree_sub, degree_sub, hB, hDdeg, degree_ofPoint, hQdeg j hj, hKBDj0] at hRR_BDj
    obtain ⟨t, htBD, ht0, htord⟩ := (not_isBasepoint_iff_exists_ord_eq_neg_coeff).mp
      ((not_isBasepoint_iff_dim_lt hF).mpr (by omega : (B - D - WeilDivisor.ofPoint (Q j)).dim <
        (B - D).dim))
    have hAEj_ge := degree_add_one_sub_genus_le_dim hF (A - (E - WeilDivisor.ofPoint (Q j)))
    rw [degree_sub, degree_sub, hA, hEdeg, degree_ofPoint, hQdeg j hj] at hAEj_ge
    have hAE_sub : A - (E - WeilDivisor.ofPoint (Q j)) - WeilDivisor.ofPoint (Q j) = A - E := by
      abel
    obtain ⟨a, haAEj, ha0, haord⟩ := (not_isBasepoint_iff_exists_ord_eq_neg_coeff).mp
      ((not_isBasepoint_iff_dim_lt hF).mpr (by rw [hAE_sub, hAE]; omega))
    have hEj_nonneg : 0 ≤ E - WeilDivisor.ofPoint (Q j) := by
      rw [hEj_eq]; exact Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg _
    have hEj_coeff0 : (E - WeilDivisor.ofPoint (Q j)).coeff (Q j) = 0 := by
      rw [hEj_eq, WeilDivisor.coeff, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ WeilDivisor.coeff_ofPoint_of_ne ?_
      obtain ⟨hij, hi_mem⟩ := Finset.mem_erase.mp hi
      exact fun h ↦ hij (hQinj hj_mem hi_mem h).symm
    rw [WeilDivisor.coeff_sub, hEj_coeff0, sub_zero] at haord
    exact ⟨a, t, haAEj, riemannRochSpace_mono (sub_le_self A hEj_nonneg) haAEj, ha0, haord,
      htBD, riemannRochSpace_mono (sub_le_self B hD0) htBD, ht0, htord⟩
  have hchain : ∀ m ≤ g,
      riemannRochSpace (A + B - D - E + ∑ i ∈ Finset.range m, WeilDivisor.ofPoint (Q i)) ≤
        riemannRochSpace A * riemannRochSpace B := by
    intro m hm
    induction m with
    | zero =>
      rw [Finset.sum_range_zero, add_zero]
      intro w hw
      have hABDE : A + B - D - E = B - principal hF zs := by dsimp only [D]; abel
      rw [hABDE] at hw
      let e := riemannRochSpaceEquivSubPrincipal hF zs B
      let b0 := e.symm ⟨w, hw⟩
      have hb0_eq : (zs : F) * b0.1 = w := by
        calc (zs : F) * b0.1 = (e b0 : F) :=
              (riemannRochSpaceEquivSubPrincipal_apply hF zs B b0).symm
          _ = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
      rw [← hb0_eq]
      exact Submodule.mul_mem_mul
        (riemannRochSpace_mono (sub_le_self A (Finset.sum_nonneg fun i _ ↦
          WeilDivisor.ofPoint_nonneg _)) hsAE) b0.2
    | succ m ihm =>
      set Dm := A + B - D - E + ∑ i ∈ Finset.range m, WeilDivisor.ofPoint (Q i)
      have hDm1 : A + B - D - E + ∑ i ∈ Finset.range (m + 1), WeilDivisor.ofPoint (Q i) =
          Dm + WeilDivisor.ofPoint (Q m) := by rw [Finset.sum_range_succ, add_assoc]
      rw [hDm1]
      have := finiteDimensional_riemannRochSpace hF (Dm + WeilDivisor.ofPoint (Q m))
      obtain ⟨a, t, haAEj, haA, ha0, haord, htBD, htB, ht0, htord⟩ := hex_at m hm
      have hat_AB : a * t ∈ riemannRochSpace A * riemannRochSpace B :=
        Submodule.mul_mem_mul haA htB
      have hat_Dm1 : a * t ∈ riemannRochSpace (Dm + WeilDivisor.ofPoint (Q m)) := by
        refine riemannRochSpace_mono ?_ (mul_mem_riemannRochSpace_add haAEj htBD)
        have hle_sum : (0 : Divisor k F) ≤ ∑ i ∈ Finset.range m, WeilDivisor.ofPoint (Q i) :=
          Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg _
        have htarget : A - (E - WeilDivisor.ofPoint (Q m)) + (B - D) =
            A + B - D - E + WeilDivisor.ofPoint (Q m) := by abel
        rw [htarget]
        dsimp only [Dm]
        calc A + B - D - E + WeilDivisor.ofPoint (Q m)
            = A + B - D - E + 0 + WeilDivisor.ofPoint (Q m) := by abel
          _ ≤ A + B - D - E + (∑ i ∈ Finset.range m, WeilDivisor.ofPoint (Q i)) +
              WeilDivisor.ofPoint (Q m) :=
              add_le_add_left (add_le_add_right hle_sum _) _
      have hEm_coeff : E.coeff (Q m) = 1 := by
        dsimp only [E]
        rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single m]
        · exact WeilDivisor.coeff_ofPoint_self (Q m)
        · exact fun i hi him ↦ WeilDivisor.coeff_ofPoint_of_ne
            fun h ↦ him (hQinj hi (Finset.mem_range.mpr hm) h.symm)
        · exact fun h ↦ absurd (Finset.mem_range.mpr hm) h
      have hsum_m_coeff : (∑ i ∈ Finset.range m, WeilDivisor.ofPoint (Q i)).coeff (Q m) = 0 := by
        rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun i hi ↦ WeilDivisor.coeff_ofPoint_of_ne fun h ↦ ?_
        have hlt : i < m := Finset.mem_range.mp hi
        have him : m = i := hQinj (Finset.mem_range.mpr hm)
          (Finset.mem_range.mpr (lt_trans hlt hm)) h
        omega
      have hat_not_Dm : a * t ∉ riemannRochSpace Dm := by
        intro hmem
        have hord := (mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero ha0 ht0)).mp hmem (Q m)
        rw [(Q m).ord_mul ha0 ht0, haord, htord] at hord
        have hDm_coeff : Dm.coeff (Q m) = A.coeff (Q m) + (B - D).coeff (Q m) - 1 := by
          dsimp only [Dm]
          rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
            WeilDivisor.coeff_add, hEm_coeff, hsum_m_coeff, WeilDivisor.coeff_sub]
          ring
        rw [hDm_coeff] at hord; omega
      let Wsub : Submodule k F := riemannRochSpace Dm ⊔ Submodule.span k {a * t}
      have hWsub_le_AB : Wsub ≤ riemannRochSpace A * riemannRochSpace B :=
        sup_le (ihm (Nat.le_of_succ_le hm))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hat_AB))
      have hWsub_le_Dm1 : Wsub ≤ riemannRochSpace (Dm + WeilDivisor.ofPoint (Q m)) :=
        sup_le (riemannRochSpace_mono (le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg _)))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hat_Dm1))
      have := finiteDimensional_of_le_sub hWsub_le_Dm1
      have hlt_W : Module.finrank k (riemannRochSpace Dm) < Module.finrank k Wsub :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun heq ↦
          hat_not_Dm (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      have hle_W : Module.finrank k Wsub ≤
          Module.finrank k (riemannRochSpace (Dm + WeilDivisor.ofPoint (Q m))) :=
        Submodule.finrank_mono hWsub_le_Dm1
      have hdim_step := dim_le_dim_add_degree_sub hF
        (le_add_of_nonneg_right (a := Dm) (WeilDivisor.ofPoint_nonneg (Q m)))
      rw [map_add, add_sub_cancel_left, degree_ofPoint, hQdeg m hm] at hdim_step
      rw [← dim_def] at hlt_W hle_W
      have hWeq : Wsub = riemannRochSpace (Dm + WeilDivisor.ofPoint (Q m)) :=
        Submodule.eq_of_le_of_finrank_eq hWsub_le_Dm1 (by rw [← dim_def]; omega)
      exact hWeq ▸ hWsub_le_AB
  have hABD : riemannRochSpace (A + B - D) ≤ riemannRochSpace A * riemannRochSpace B := by
    have := hchain g le_rfl
    rwa [show A + B - D - E + E = A + B - D by abel] at this
  exact riemannRochSpace_mul_eq_of_indexOfSpecialty_sub_eq_zero hF hex hD0
    (isBasepointFree_of_two_mul_genus_le_degree hF hex (by omega)) hiAD hABD

/-- **Mumford's normal-generation theorem over function fields with enough rational places**:
if `F / k` has exact constant field `k` and at least `max 1 (2^g (2g) + 5g + 2)` rational places,
then `riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B)` whenever
`2 * g ≤ deg A` and `2 * g + 1 ≤ deg B` (with no geometric-reducedness assumption). -/
theorem riemannRochSpace_mul_eq_of_encard_rational_places (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F)
    (hcard : ((max 1 (2 ^ genus k F * (2 * genus k F) + 5 * genus k F + 2) : ℕ) : ℕ∞) ≤
      {P : Place k F | P.degree = 1}.encard)
    {A B : Divisor k F} (hA : 2 * (genus k F : ℤ) ≤ A.degree)
    (hB : 2 * (genus k F : ℤ) + 1 ≤ B.degree) :
    riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B) := by
  have hne : {P : Place k F | P.degree = 1}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.encard_empty] at hcard
    have h1 : (1 : ℕ∞) ≤ 0 := le_trans (by exact_mod_cast le_max_left 1 _) hcard
    exact absurd h1 (by simp)
  obtain ⟨P₀, hP₀⟩ := hne
  have hbase : ∀ {A₀ B₀ : Divisor k F}, A₀.degree = 2 * (genus k F : ℤ) →
      B₀.degree = 2 * (genus k F : ℤ) + 1 →
      riemannRochSpace A₀ * riemannRochSpace B₀ = riemannRochSpace (A₀ + B₀) := by
    intro A₀ B₀ hA₀ hB₀
    rcases eq_or_ne (genus k F) 0 with hg0 | hgpos
    · exact riemannRochSpace_mul_eq_genus_zero hF hex hg0 (by omega) (by omega)
    · exact riemannRochSpace_mul_eq_positive_genus_exact_degrees hF hex (by omega) hA₀ hB₀
        (le_trans (by exact_mod_cast le_max_right 1 _) hcard)
  have hstepB : ∀ (n : ℕ) {A₀ B₀ : Divisor k F}, A₀.degree = 2 * (genus k F : ℤ) →
      B₀.degree = 2 * (genus k F : ℤ) + 1 + n →
      riemannRochSpace A₀ * riemannRochSpace B₀ = riemannRochSpace (A₀ + B₀) := by
    intro n
    induction n with
    | zero => intro A₀ B₀ hA₀ hB₀; exact hbase hA₀ (by omega)
    | succ n ihn =>
      intro A₀ B₀ hA₀ hB₀
      rw [mul_comm, add_comm]
      refine riemannRochSpace_mul_eq_step_left hF hex hP₀ (by omega) (by omega)
        (by rw [degree_sub, map_add, degree_ofPoint, hP₀]; omega) ?_
      rw [mul_comm, add_comm]
      exact ihn hA₀ (by rw [degree_sub, degree_ofPoint, hP₀]; omega)
  have hstepAB : ∀ (m : ℕ) {A₀ B₀ : Divisor k F}, A₀.degree = 2 * (genus k F : ℤ) + m →
      2 * (genus k F : ℤ) + 1 ≤ B₀.degree →
      riemannRochSpace A₀ * riemannRochSpace B₀ = riemannRochSpace (A₀ + B₀) := by
    intro m
    induction m with
    | zero =>
      intro A₀ B₀ hA₀ hB₀
      exact hstepB (B₀.degree - (2 * (genus k F : ℤ) + 1)).toNat (by omega) (by omega)
    | succ m ihm =>
      intro A₀ B₀ hA₀ hB₀
      refine riemannRochSpace_mul_eq_step_left hF hex hP₀ (by omega) (by omega)
        (by rw [degree_sub, map_add, degree_ofPoint, hP₀]; omega) ?_
      exact ihm (by rw [degree_sub, degree_ofPoint, hP₀]; omega) hB₀
  exact hstepAB (A.degree - 2 * (genus k F : ℤ)).toNat (by omega) hB

/-- Descent of `riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B)` along a finite
separable algebraic constant-field extension `F' = F · k'`. -/
private lemma riemannRochSpace_mul_eq_of_conorm {k' F' : Type*} [Field k'] [Field F']
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [Algebra.IsSeparable k k'] [Algebra.IsIntegral F F']
    [∀ P : Place k F, Finite {P' : Place k' F' // P'.restrict k F = P}]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (htop : constantCompositum F k' F' = ⊤) {A B : Divisor k F}
    (hcon : riemannRochSpace (conorm k' F' A) * riemannRochSpace (conorm k' F' B) =
      riemannRochSpace (conorm k' F' (A + B))) :
    riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B) := by
  set V : Submodule k F := riemannRochSpace A * riemannRochSpace B
  have := finiteDimensional_riemannRochSpace hF (A + B)
  have := finiteDimensional_of_le_sub (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add A B)
  have hle_span : riemannRochSpace (conorm k' F' (A + B)) ≤
      Submodule.span k' (algebraMap F F' '' (V : Set F)) := by
    rw [← hcon, riemannRochSpace_conorm_eq_span hex htop hF A,
      riemannRochSpace_conorm_eq_span hex htop hF B, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, Submodule.mul_mem_mul ha hb, map_mul (algebraMap F F') a b⟩
  let bV := Module.finBasis k V
  have hspan_basis : Submodule.span k' (algebraMap F F' '' (V : Set F)) =
      Submodule.span k' (Set.range fun i ↦ algebraMap F F' (bV i)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨v, hv, rfl⟩
      lift v to V using hv
      induction bV.mem_span v using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => simpa using add_mem hx hy
      | smul c x _ hx =>
        rw [Submodule.coe_smul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
          ← Algebra.smul_def]
        exact Submodule.smul_of_tower_mem _ c hx
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨(bV i).1, (bV i).2, rfl⟩
  have hfin_span : Module.Finite k' (Submodule.span k' (algebraMap F F' '' (V : Set F))) := by
    rw [hspan_basis]; exact Module.Finite.span_of_finite k' (Set.finite_range _)
  have hdim_con := dim_conorm hex htop hF (A + B)
  have hle1 : (A + B).dim ≤
      Module.finrank k' (Submodule.span k' (algebraMap F F' '' (V : Set F))) := by
    rw [← hdim_con, dim_def]; exact Submodule.finrank_mono hle_span
  have hle2 : Module.finrank k' (Submodule.span k' (algebraMap F F' '' (V : Set F))) ≤
      Module.finrank k V := by
    classical
    rw [hspan_basis]
    exact (finrank_span_le_card _).trans <| by
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
  have hle3 : Module.finrank k V ≤ (A + B).dim := by
    rw [dim_def]
    exact Submodule.finrank_mono (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add A B)
  exact Submodule.eq_of_le_of_finrank_eq
    (TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add A B)
    (by rw [← dim_def]; omega)

/-- **Mumford's normal-generation theorem**: in any geometrically reduced algebraic function field
`F / k` with exact constant field `k`, if `2 * g ≤ deg A` and `2 * g + 1 ≤ deg B`, then
`riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B)`. -/
theorem riemannRochSpace_mul_eq_of_two_mul_genus_le_degree
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A B : Divisor k F}
    (hA : 2 * (genus k F : ℤ) ≤ A.degree) (hB : 2 * (genus k F : ℤ) + 1 ≤ B.degree) :
    riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B) := by
  obtain ⟨x, -, _⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
  let M : ℕ := max 1 (2 ^ genus k F * (2 * genus k F) + 5 * genus k F + 2)
  obtain ⟨T, hTsub, hTcard⟩ :=
    (Place.infinite_setOf_isSeparable_residueField hF (x := x)).exists_subset_card_eq M
  obtain ⟨F', k', _, _, _, htop, hTemb, _⟩ :=
    Place.exists_constantCompositum_eq_top_nonempty_algHom hF hF T ∅ (fun R hR ↦ hTsub hR) (by simp)
  have := finiteDimensional_of_constantCompositum_eq_top (k := k) htop
  let (P : Place k F) : Finite {P' : Place k' F' // P'.restrict k F = P} :=
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF htop P).to_subtype
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top htop
  have hex' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top (hex := hex) (h := htop)
  have hg' : genus k' F' = genus k F := genus_eq_genus_of_constantCompositum_eq_top hF hex htop
  have hcard' : ((max 1 (2 ^ genus k' F' * (2 * genus k' F') + 5 * genus k' F' + 2) : ℕ) : ℕ∞) ≤
      {P' : Place k' F' | P'.degree = 1}.encard := by
    rw [hg']
    simpa [M, hTcard] using
      Place.card_le_encard_setOf_degree_eq_one_of_constantCompositum_eq_top hF hex htop hTemb
  have hdegA' : 2 * (genus k' F' : ℤ) ≤ (conorm k' F' A).degree := by
    rwa [hg', degree_conorm_of_constantCompositum_eq_top hF hex htop]
  have hdegB' : 2 * (genus k' F' : ℤ) + 1 ≤ (conorm k' F' B).degree := by
    rwa [hg', degree_conorm_of_constantCompositum_eq_top hF hex htop]
  have hcon := riemannRochSpace_mul_eq_of_encard_rational_places hF' hex' hcard' hdegA' hdegB'
  rw [← map_add] at hcon
  exact riemannRochSpace_mul_eq_of_conorm hF hex htop hcon

/-- Symmetric form of Mumford's normal-generation theorem when `2 * g + 1 ≤ deg A` and
`2 * g ≤ deg B`. -/
theorem riemannRochSpace_mul_eq_of_two_mul_genus_add_one_le_degree
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A B : Divisor k F}
    (hA : 2 * (genus k F : ℤ) + 1 ≤ A.degree) (hB : 2 * (genus k F : ℤ) ≤ B.degree) :
    riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B) := by
  rw [mul_comm, add_comm]
  exact riemannRochSpace_mul_eq_of_two_mul_genus_le_degree hF hex hB hA

/-- Iterated product `L(A) * L(B)^m = L(A + m • B)` for every `m : ℕ` when `2 * g + 1 ≤ deg A`
and `2 * g ≤ deg B`. -/
theorem riemannRochSpace_mul_pow_eq_of_two_mul_genus_add_one_le_degree
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A B : Divisor k F}
    (hA : 2 * (genus k F : ℤ) + 1 ≤ A.degree) (hB : 2 * (genus k F : ℤ) ≤ B.degree) :
    ∀ m : ℕ, riemannRochSpace A * riemannRochSpace B ^ m = riemannRochSpace (A + m • B)
  | 0 => by rw [pow_zero, mul_one, zero_nsmul, add_zero]
  | m + 1 => by
    rw [pow_succ, ← mul_assoc,
      riemannRochSpace_mul_pow_eq_of_two_mul_genus_add_one_le_degree hF hex hA hB m]
    have hAmB : 2 * (genus k F : ℤ) + 1 ≤ (A + m • B).degree := by
      have h0 : 0 ≤ (m : ℤ) * B.degree := mul_nonneg (Nat.cast_nonneg m) (by omega)
      rw [map_add, map_nsmul, nsmul_eq_mul]; linarith
    rw [riemannRochSpace_mul_eq_of_two_mul_genus_add_one_le_degree hF hex hAmB hB,
      succ_nsmul, add_assoc]

/-- Iterated product `L(A) * L(B)^m = L(A + m • B)` when `1 ≤ m`, `2 * g ≤ deg A`, and
`2 * g + 1 ≤ deg B`. -/
theorem riemannRochSpace_mul_pow_eq_of_two_mul_genus_le_degree
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A B : Divisor k F}
    (hA : 2 * (genus k F : ℤ) ≤ A.degree) (hB : 2 * (genus k F : ℤ) + 1 ≤ B.degree)
    {m : ℕ} (hm : 1 ≤ m) :
    riemannRochSpace A * riemannRochSpace B ^ m = riemannRochSpace (A + m • B) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_succ', ← mul_assoc, riemannRochSpace_mul_eq_of_two_mul_genus_le_degree hF hex hA hB]
  have hAB : 2 * (genus k F : ℤ) + 1 ≤ (A + B).degree := by rw [map_add]; omega
  rw [riemannRochSpace_mul_pow_eq_of_two_mul_genus_add_one_le_degree hF hex hAB (by omega) n,
    add_assoc, ← succ_nsmul']

/-- Projective normal generation of powers: `L(A)^m = L(m • A)` for `1 ≤ m` whenever
`2 * g + 1 ≤ deg A`. -/
theorem riemannRochSpace_pow_eq_nsmul [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {A : Divisor k F}
    (hA : 2 * (genus k F : ℤ) + 1 ≤ A.degree) {m : ℕ} (hm : 1 ≤ m) :
    riemannRochSpace A ^ m = riemannRochSpace (m • A) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_succ', succ_nsmul']
  exact riemannRochSpace_mul_pow_eq_of_two_mul_genus_add_one_le_degree hF hex hA (by omega) n

/-- Mumford's normal-generation theorem over a perfect constant field `k` (including every finite
field and every field of characteristic zero). -/
theorem riemannRochSpace_mul_eq_of_perfectField [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A B : Divisor k F}
    (hA : 2 * (genus k F : ℤ) ≤ A.degree) (hB : 2 * (genus k F : ℤ) + 1 ≤ B.degree) :
    riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B) := by
  obtain ⟨x, hx, _⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  have := isGeometricallyReduced_of_separating hx
  exact riemannRochSpace_mul_eq_of_two_mul_genus_le_degree hF hex hA hB

/-- Projective normal generation of powers `L(A)^m = L(m • A)` over a perfect constant field `k`
for `1 ≤ m` and `2 * g + 1 ≤ deg A`. -/
theorem riemannRochSpace_pow_eq_nsmul_of_perfectField [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A : Divisor k F}
    (hA : 2 * (genus k F : ℤ) + 1 ≤ A.degree) {m : ℕ} (hm : 1 ≤ m) :
    riemannRochSpace A ^ m = riemannRochSpace (m • A) := by
  obtain ⟨x, hx, _⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  have := isGeometricallyReduced_of_separating hx
  exact riemannRochSpace_pow_eq_nsmul hF hex hA hm

end MumfordNormalGeneration

/-! ### Part 3: Componentwise Star Product of Functional Goppa Codes -/

section GoppaStarProduct

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

private lemma goppaEvalCode_congr_divisor {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {D₁ D₂ : Divisor k F} (h : D₁ = D₂)
    (h₁ : ∀ i, D₁.coeff (P i) = 0) (h₂ : ∀ i, D₂.coeff (P i) = 0) :
    goppaEvalCode hP h₁ = goppaEvalCode hP h₂ := by
  subst h; rfl

/-- Componentwise multiplication of evaluated sections equals evaluation of the product section in
`L(A + B)`. -/
theorem goppaEvalLinearMap_mul {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAB : ∀ i, (A + B).coeff (P i) = 0)
    (f : riemannRochSpace A) (b : riemannRochSpace B) :
    goppaEvalLinearMap hP hA f * goppaEvalLinearMap hP hB b =
      goppaEvalLinearMap hP hAB ⟨f.1 * b.1, mul_mem_riemannRochSpace_add f.2 b.2⟩ := by
  ext i
  rw [Pi.mul_apply, goppaEvalLinearMap_apply, goppaEvalLinearMap_apply, goppaEvalLinearMap_apply,
    ← map_mul]
  rfl

/-- **Unconditional star-product inclusion for functional Goppa codes**:
`C_L(P, A) * C_L(P, B) ≤ C_L(P, A + B)` without any finiteness or degree assumptions. -/
theorem goppaEvalCode_mul_le {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAB : ∀ i, (A + B).coeff (P i) = 0) :
    goppaEvalCode hP hA * goppaEvalCode hP hB ≤ goppaEvalCode hP hAB := by
  refine Submodule.mul_le.mpr fun c hc d hd ↦ ?_
  obtain ⟨f, rfl⟩ := mem_goppaEvalCode_iff.mp hc
  obtain ⟨b, rfl⟩ := mem_goppaEvalCode_iff.mp hd
  rw [goppaEvalLinearMap_mul hP hA hB hAB f b]
  exact mem_goppaEvalCode_iff.mpr ⟨_, rfl⟩

/-- **Unconditional power inclusion for functional Goppa codes**: `C_L(P, A)^m ≤ C_L(P, m • A)`
for every `m : ℕ` with `0`-divisor-avoidance at `P`. -/
theorem goppaEvalCode_pow_le {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A : Divisor k F} (hA : ∀ i, A.coeff (P i) = 0)
    (hmA : ∀ (m : ℕ) (i : ι), (m • A).coeff (P i) = 0 :=
      fun m i ↦ by rw [WeilDivisor.coeff_nsmul, hA i, mul_zero]) :
    ∀ m : ℕ, goppaEvalCode hP hA ^ m ≤ goppaEvalCode hP (hmA m)
  | 0 => by
    rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    change (1 : ι → k) ∈ goppaEvalCode hP (hmA 0)
    rw [mem_goppaEvalCode_iff]
    refine ⟨⟨1, by rw [zero_nsmul]; exact one_mem_riemannRochSpace_iff.mpr le_rfl⟩, ?_⟩
    ext i
    rw [Pi.one_apply, goppaEvalLinearMap_apply]
    exact map_one ((P i).evalAtRational (hP i))
  | m + 1 => by
    rw [pow_succ]
    refine (Submodule.mul_le.mpr fun _ hx _ hy ↦
      Submodule.mul_mem_mul (goppaEvalCode_pow_le hP hA hmA m hx) hy).trans ?_
    have hsum : ∀ i, (m • A + A).coeff (P i) = 0 := fun i ↦ by
      rw [WeilDivisor.coeff_add, hmA m i, hA i, add_zero]
    exact (goppaEvalCode_mul_le hP (hmA m) hA hsum).trans_eq
      (goppaEvalCode_congr_divisor hP (succ_nsmul A m).symm hsum (hmA (m + 1)))

/-- Surjectivity of `L(A) ⊗ L(B) → L(A + B)` transfers directly to componentwise star-product
equality `C_L(P, A) * C_L(P, B) = C_L(P, A + B)` for functional Goppa codes. -/
theorem goppaEvalCode_mul_eq_of_riemannRochSpace_mul_eq {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) {A B : Divisor k F}
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAB : ∀ i, (A + B).coeff (P i) = 0)
    (hmul : riemannRochSpace A * riemannRochSpace B = riemannRochSpace (A + B)) :
    goppaEvalCode hP hA * goppaEvalCode hP hB = goppaEvalCode hP hAB := by
  refine le_antisymm (goppaEvalCode_mul_le hP hA hB hAB) fun c hc ↦ ?_
  obtain ⟨⟨w, hw⟩, rfl⟩ := mem_goppaEvalCode_iff.mp hc
  rw [← hmul] at hw
  refine Submodule.mul_induction_on'
    (C := fun w (hw : w ∈ riemannRochSpace A * riemannRochSpace B) ↦
      goppaEvalLinearMap hP hAB ⟨w, hmul ▸ hw⟩ ∈ goppaEvalCode hP hA * goppaEvalCode hP hB)
    (fun f hf b hb ↦ ?_) (fun x hx y hy hpx hpy ↦ ?_) hw
  · rw [← goppaEvalLinearMap_mul hP hA hB hAB ⟨f, hf⟩ ⟨b, hb⟩]
    exact Submodule.mul_mem_mul (mem_goppaEvalCode_iff.mpr ⟨⟨f, hf⟩, rfl⟩)
      (mem_goppaEvalCode_iff.mpr ⟨⟨b, hb⟩, rfl⟩)
  · have hadd : (⟨x + y, hmul ▸ add_mem hx hy⟩ : riemannRochSpace (A + B)) =
        ⟨x, hmul ▸ hx⟩ + ⟨y, hmul ▸ hy⟩ := rfl
    rw [hadd, map_add]; exact add_mem hpx hpy

/-- **Star-product equality for functional Goppa codes**: over a geometrically reduced function
field `F / k` with exact constant field `k`, if `2 * g ≤ deg A` and `2 * g + 1 ≤ deg B`, then
`C_L(P, A) * C_L(P, B) = C_L(P, A + B)`. -/
theorem goppaEvalCode_mul_eq_of_two_mul_genus_le_degree [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) {A B : Divisor k F}
    (hAdeg : 2 * (genus k F : ℤ) ≤ A.degree) (hBdeg : 2 * (genus k F : ℤ) + 1 ≤ B.degree)
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAB : ∀ i, (A + B).coeff (P i) = 0) :
    goppaEvalCode hP hA * goppaEvalCode hP hB = goppaEvalCode hP hAB :=
  goppaEvalCode_mul_eq_of_riemannRochSpace_mul_eq hP hA hB hAB
    (riemannRochSpace_mul_eq_of_two_mul_genus_le_degree hF hex hAdeg hBdeg)

/-- Symmetric star-product equality `C_L(P, A) * C_L(P, B) = C_L(P, A + B)` when
`2 * g + 1 ≤ deg A` and `2 * g ≤ deg B`. -/
theorem goppaEvalCode_mul_eq_of_two_mul_genus_add_one_le_degree
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hAdeg : 2 * (genus k F : ℤ) + 1 ≤ A.degree)
    (hBdeg : 2 * (genus k F : ℤ) ≤ B.degree)
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAB : ∀ i, (A + B).coeff (P i) = 0) :
    goppaEvalCode hP hA * goppaEvalCode hP hB = goppaEvalCode hP hAB :=
  goppaEvalCode_mul_eq_of_riemannRochSpace_mul_eq hP hA hB hAB
    (riemannRochSpace_mul_eq_of_two_mul_genus_add_one_le_degree hF hex hAdeg hBdeg)

/-- Iterated star-product equality `C_L(P, A) * C_L(P, B)^m = C_L(P, A + m • B)` for every `m : ℕ`
when `2 * g + 1 ≤ deg A` and `2 * g ≤ deg B`. -/
theorem goppaEvalCode_mul_pow_eq_of_two_mul_genus_add_one_le_degree
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hAdeg : 2 * (genus k F : ℤ) + 1 ≤ A.degree)
    (hBdeg : 2 * (genus k F : ℤ) ≤ B.degree)
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (m : ℕ) (hAmB : ∀ i, (A + m • B).coeff (P i) = 0) :
    goppaEvalCode hP hA * goppaEvalCode hP hB ^ m = goppaEvalCode hP hAmB := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    exact goppaEvalCode_congr_divisor hP (by rw [zero_nsmul, add_zero]) hA hAmB
  | succ m ihm =>
    have hAmB₀ : ∀ i, (A + m • B).coeff (P i) = 0 := fun i ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, hA i, hB i, mul_zero, add_zero]
    have hsum : ∀ i, (A + m • B + B).coeff (P i) = 0 := fun i ↦ by
      rw [WeilDivisor.coeff_add, hAmB₀ i, hB i, add_zero]
    have hAmB_deg : 2 * (genus k F : ℤ) + 1 ≤ (A + m • B).degree := by
      have h0 : 0 ≤ (m : ℤ) * B.degree := mul_nonneg (Nat.cast_nonneg m) (by omega)
      rw [map_add, map_nsmul, nsmul_eq_mul]; linarith
    rw [pow_succ, ← mul_assoc, ihm hAmB₀,
      goppaEvalCode_mul_eq_of_two_mul_genus_add_one_le_degree hF hex hP hAmB_deg hBdeg
        hAmB₀ hB hsum]
    exact goppaEvalCode_congr_divisor hP (by rw [succ_nsmul, add_assoc]) hsum hAmB

/-- Iterated star-product equality `C_L(P, A) * C_L(P, B)^m = C_L(P, A + m • B)` when `1 ≤ m`,
`2 * g ≤ deg A`, and `2 * g + 1 ≤ deg B`. -/
theorem goppaEvalCode_mul_pow_eq_of_two_mul_genus_le_degree
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hAdeg : 2 * (genus k F : ℤ) ≤ A.degree)
    (hBdeg : 2 * (genus k F : ℤ) + 1 ≤ B.degree)
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    {m : ℕ} (hm : 1 ≤ m) (hAmB : ∀ i, (A + m • B).coeff (P i) = 0) :
    goppaEvalCode hP hA * goppaEvalCode hP hB ^ m = goppaEvalCode hP hAmB := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hAB : ∀ i, (A + B).coeff (P i) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_add, hA i, hB i, add_zero]
  have hABnB : ∀ i, (A + B + n • B).coeff (P i) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, hAB i, hB i, mul_zero, add_zero]
  have hABdeg : 2 * (genus k F : ℤ) + 1 ≤ (A + B).degree := by rw [map_add]; omega
  rw [pow_succ', ← mul_assoc,
    goppaEvalCode_mul_eq_of_two_mul_genus_le_degree hF hex hP hAdeg hBdeg hA hB hAB,
    goppaEvalCode_mul_pow_eq_of_two_mul_genus_add_one_le_degree hF hex hP hABdeg (by omega)
      hAB hB n hABnB]
  exact goppaEvalCode_congr_divisor hP (by rw [add_assoc, ← succ_nsmul']) hABnB hAmB

/-- Star-product power equality `C_L(P, A)^m = C_L(P, m • A)` for `1 ≤ m` and
`2 * g + 1 ≤ deg A`. -/
theorem goppaEvalCode_pow_eq_nsmul [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) {A : Divisor k F}
    (hAdeg : 2 * (genus k F : ℤ) + 1 ≤ A.degree) (hA : ∀ i, A.coeff (P i) = 0)
    {m : ℕ} (hm : 1 ≤ m) (hmA : ∀ i, (m • A).coeff (P i) = 0) :
    goppaEvalCode hP hA ^ m = goppaEvalCode hP hmA := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hAnA : ∀ i, (A + n • A).coeff (P i) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, hA i, mul_zero, add_zero]
  rw [pow_succ',
    goppaEvalCode_mul_pow_eq_of_two_mul_genus_add_one_le_degree hF hex hP hAdeg (by omega)
      hA hA n hAnA]
  exact goppaEvalCode_congr_divisor hP (succ_nsmul' A n).symm hAnA hmA

/-- Star-product equality `C_L(P, A) * C_L(P, B) = C_L(P, A + B)` over a perfect constant field
`k` (including every finite field). -/
theorem goppaEvalCode_mul_eq_of_perfectField [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hAdeg : 2 * (genus k F : ℤ) ≤ A.degree)
    (hBdeg : 2 * (genus k F : ℤ) + 1 ≤ B.degree)
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAB : ∀ i, (A + B).coeff (P i) = 0) :
    goppaEvalCode hP hA * goppaEvalCode hP hB = goppaEvalCode hP hAB := by
  obtain ⟨x, hx, _⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  have := isGeometricallyReduced_of_separating hx
  exact goppaEvalCode_mul_eq_of_two_mul_genus_le_degree hF hex hP hAdeg hBdeg hA hB hAB

end GoppaStarProduct

/-! ### Concrete Non-Vacuity and Degree-Sharpness Witnesses on `RatFunc ℚ` -/

section ConcreteWitnesses

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

/-- Concrete star-product witness on `RatFunc ℚ` (`g = 0`, `ι = Fin 4`): the `[4, 2, 3]`
Reed–Solomon functional Goppa code satisfies `C_1 * C_1 = C_2`, where `dim_ℚ C_1 = 2` and
`dim_ℚ C_2 = 3`. -/
theorem ratReedSolomonEvalCodeFin4_mul_self :
    ratFuncReedSolomonCode ratReedSolomonPointsFin4 1 *
        ratFuncReedSolomonCode ratReedSolomonPointsFin4 1 =
      ratFuncReedSolomonCode ratReedSolomonPointsFin4 2 ∧
    Module.finrank ℚ (ratFuncReedSolomonCode ratReedSolomonPointsFin4 2) = 3 := by
  refine ⟨?_, finrank_ratFuncReedSolomonCode ratReedSolomonPointsFin4_injective (by decide)⟩
  rw [ratFuncReedSolomonCode_def, ratFuncReedSolomonCode_def]
  have hdeg1 : Divisor.degree ((1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ)) = 1 := by
    rw [degree_zsmul, degree_ofPoint, Place.degree_infty, Nat.cast_one, mul_one]
  have h12 : (1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ) +
      (1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ) =
      ((2 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ) := by
    rw [← add_zsmul]; norm_num
  have hAB : ∀ i, ((1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ) +
      (1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ)).coeff
      (ratFuncReedSolomonPlace ratReedSolomonPointsFin4 i) = 0 := fun i ↦ by
    rw [h12]; exact coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace _ _ i
  rw [goppaEvalCode_mul_eq_of_perfectField (IsFunctionField.ratFunc ℚ) isIntegrallyClosedIn_ratFunc
      (degree_ratFuncReedSolomonPlace ratReedSolomonPointsFin4)
      (by rw [genus_ratFunc, hdeg1]; omega) (by rw [genus_ratFunc, hdeg1]; omega) _ _ hAB]
  exact goppaEvalCode_congr_divisor (degree_ratFuncReedSolomonPlace ratReedSolomonPointsFin4) h12
    hAB (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace _ _)

/-- Sharpness of the lower bound `2 * g ≤ deg A` on `RatFunc ℚ` (`g = 0`): taking
`A = -P_∞` (`deg A = -1 < 0 = 2 * g`) and `B = P_∞` (`deg B = 1 = 2 * g + 1`) gives
`L(A) * L(B) = ⊥ ≠ L(A + B)`. -/
theorem riemannRochSpace_mul_ne_of_degree_lt_two_mul_genus_ratFunc :
    let A : Divisor ℚ (RatFunc ℚ) := (-1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ)
    let B : Divisor ℚ (RatFunc ℚ) := (1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ)
    Divisor.degree A = 2 * (genus ℚ (RatFunc ℚ) : ℤ) - 1 ∧
      Divisor.degree B = 2 * (genus ℚ (RatFunc ℚ) : ℤ) + 1 ∧
      riemannRochSpace A * riemannRochSpace B ≠ riemannRochSpace (A + B) := by
  dsimp only
  have hdegA : Divisor.degree ((-1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ)) = -1 := by
    rw [degree_zsmul, degree_ofPoint, Place.degree_infty, Nat.cast_one, mul_one]
  have hdegB : Divisor.degree ((1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ)) = 1 := by
    rw [degree_zsmul, degree_ofPoint, Place.degree_infty, Nat.cast_one, mul_one]
  refine ⟨by rw [genus_ratFunc, hdegA]; omega, by rw [genus_ratFunc, hdegB]; omega, fun heq ↦ ?_⟩
  have hbot : riemannRochSpace ((-1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ)) = ⊥ :=
    riemannRochSpace_eq_bot_of_degree_neg (IsFunctionField.ratFunc ℚ) (by omega)
  have hAB0 : (-1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ) +
      (1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ) = 0 := by
    rw [← add_zsmul, neg_add_cancel, zero_zsmul]
  rw [hbot, Submodule.bot_mul, hAB0] at heq
  have h1 : (1 : RatFunc ℚ) ∈ (⊥ : Submodule ℚ (RatFunc ℚ)) :=
    heq.symm ▸ one_mem_riemannRochSpace_iff.mpr le_rfl
  exact one_ne_zero ((Submodule.mem_bot ℚ).mp h1)

end ConcreteWitnesses

end TauCeti.Divisor
