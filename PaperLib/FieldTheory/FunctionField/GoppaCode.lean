module

public import PaperLib.InformationTheory.Coding.SingletonBound
public import TauCeti.FieldTheory.FunctionField.Differential.Residue

import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Differential.TraceResidue

/-!
# Algebraic-Geometry Goppa Evaluation and Differential Codes

For an algebraic function field `F / k`, a finite family of rational places `P : ι → Place k F`,
and a divisor `G : Divisor k F` avoiding `{P i | i : ι}`, Goppa's construction attaches the
functional code `TauCeti.Divisor.goppaEvalCode` and the differential code
`TauCeti.Divisor.goppaDiffCode` in `LinearCode k ι = Submodule k (ι → k)`. We prove exact kernels,
quotient equivalences, dimension formulas, designed minimum Hamming distances, Euclidean duality
`C_Ω(P, G) = C_L(P, G)^⊥`, nonspecial dimensions, the Goppa–Singleton sandwich, rational
Reed–Solomon MDS realization on `RatFunc k`, and `[Nontrivial]` `RatFunc ℚ` witnesses on `Fin 4`.

## Main declarations

- `TauCeti.Place.evalAtRational`: `k`-algebra evaluation `P.integers →ₐ[k] k` at a rational place.
- `TauCeti.Divisor.goppaEvalDivisor`, `TauCeti.Divisor.goppaEvalLinearMap`,
  `TauCeti.Divisor.goppaEvalCode`, `TauCeti.Divisor.goppaDiffLinearMap`,
  `TauCeti.Divisor.goppaDiffCode`: evaluation divisor `D_P = ∑ i, P_i` and Goppa linear codes.
- `TauCeti.Divisor.ker_goppaEvalLinearMap`, `TauCeti.Divisor.goppaEvalQuotientEquiv`,
  `TauCeti.Divisor.finrank_goppaEvalCode`,
  `TauCeti.Divisor.sub_degree_le_hammingMinDist_goppaEvalCode`,
  `TauCeti.Divisor.ker_goppaDiffLinearMap`, `TauCeti.Divisor.goppaDiffQuotientEquiv`,
  `TauCeti.Divisor.finrank_goppaDiffCode`,
  `TauCeti.Divisor.degree_sub_two_mul_genus_sub_two_le_hammingMinDist_goppaDiffCode`: exact kernels,
  quotient equivalences, dimensions, and designed minimum Hamming distances.
- `TauCeti.Divisor.goppaDiffCode_eq_euclideanDual_goppaEvalCode`,
  `TauCeti.Divisor.goppaEvalCode_eq_euclideanDual_goppaDiffCode`,
  `TauCeti.Divisor.card_add_one_sub_genus_le_finrank_add_hammingMinDist_goppaEvalCode`,
  `TauCeti.Divisor.ratFuncReedSolomonCode`, `TauCeti.Divisor.hammingMinDist_ratFuncReedSolomonCode`,
  `TauCeti.Divisor.isMDS_ratFuncReedSolomonCode`:
  Euclidean duality, Singleton/Goppa–Singleton bounds, and Reed–Solomon MDS realization.

## References

* Sven Puchinger, Johan Rosenkilde, Grigory Solomatov, *Improved Power Decoding of Algebraic
  Geometry Codes*, arXiv:2105.00178 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped IntermediateField WithZero
open TauCeti.AlgebraicGeometry Polynomial

/-! ### Evaluation at rational places -/

namespace TauCeti.Place
section RationalEval
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
/-- Evaluation `𝒪_P →ₐ[k] k` at a rational place `P` (`P.degree = 1`) via `P.ResidueField`. -/
noncomputable def evalAtRational {P : Place k F} (hP : P.degree = 1) : P.integers →ₐ[k] k :=
  (P.residueFieldEquivOfDegreeEqOne hP).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom k P.integers P.ResidueField)

/-- Definitional formula for `TauCeti.Place.evalAtRational`. -/
theorem evalAtRational_def {P : Place k F} (hP : P.degree = 1) :
    P.evalAtRational hP = (P.residueFieldEquivOfDegreeEqOne hP).symm.toAlgHom.comp
      (IsScalarTower.toAlgHom k P.integers P.ResidueField) := (rfl)

/-- Evaluation formula for `P.evalAtRational hP` via `residueFieldEquivOfDegreeEqOne` and
`IsLocalRing.residue`. -/
theorem evalAtRational_apply {P : Place k F} (hP : P.degree = 1) (z : P.integers) :
    P.evalAtRational hP z =
      (P.residueFieldEquivOfDegreeEqOne hP).symm (IsLocalRing.residue P.integers z) := by
  rw [evalAtRational_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    IsScalarTower.toAlgHom_apply, IsLocalRing.ResidueField.algebraMap_eq]

/-- Mapping `P.evalAtRational hP z` into `P.ResidueField` recovers the residue of `z`. -/
@[simp, grind =]
theorem algebraMap_evalAtRational {P : Place k F} (hP : P.degree = 1) (z : P.integers) :
    algebraMap k P.ResidueField (P.evalAtRational hP z) = IsLocalRing.residue P.integers z := by
  rw [evalAtRational_apply, ← P.residueFieldEquivOfDegreeEqOne_apply hP, AlgEquiv.apply_symm_apply]

/-- Evaluating a constant `c : k` at a rational place returns `c`. -/
@[grind =]
theorem evalAtRational_algebraMap {P : Place k F} (hP : P.degree = 1) (c : k) :
    P.evalAtRational hP (algebraMap k P.integers c) = c := AlgHom.commutes (P.evalAtRational hP) c

/-- Every `z ∈ 𝒪_P` at a rational place `P` satisfies `v_P(z - P.evalAtRational hP z) < 1`. -/
theorem valuation_sub_evalAtRational_lt_one {P : Place k F} (hP : P.degree = 1) (z : P.integers) :
    P.valuation ((z : F) - algebraMap k F (P.evalAtRational hP z)) < 1 := by
  have hcoe : ((z - algebraMap k P.integers (P.evalAtRational hP z) : P.integers) : F) =
      (z : F) - algebraMap k F (P.evalAtRational hP z) := by
    rw [AddSubgroupClass.coe_sub, P.coe_algebraMap_constants]
  rw [← hcoe, ← P.residue_eq_zero_iff_valuation_lt_one, map_sub, sub_eq_zero,
    ← P.algebraMap_residueField, P.algebraMap_evalAtRational hP]

/-- Additive form of `valuation_sub_evalAtRational_lt_one` when `(z : F) - c ≠ 0`. -/
theorem one_le_ord_sub_evalAtRational {P : Place k F} (hP : P.degree = 1) {z : P.integers}
    (hz : (z : F) - algebraMap k F (P.evalAtRational hP z) ≠ 0) :
    1 ≤ P.ord ((z : F) - algebraMap k F (P.evalAtRational hP z)) := by
  have hpos := (P.valuation_lt_one_iff_ord_pos hz).mp (P.valuation_sub_evalAtRational_lt_one hP z)
  omega

/-- Uniqueness characterization: `P.evalAtRational hP z = c ↔ v_P(z - c) < 1`. -/
theorem evalAtRational_eq_iff_valuation_sub_lt_one {P : Place k F} (hP : P.degree = 1)
    (z : P.integers) (c : k) :
    P.evalAtRational hP z = c ↔ P.valuation ((z : F) - algebraMap k F c) < 1 :=
  ⟨fun h ↦ h ▸ P.valuation_sub_evalAtRational_lt_one hP z, fun hc ↦
    P.eq_of_valuation_sub_lt_one (P.valuation_sub_evalAtRational_lt_one hP z) hc⟩

/-- Unique existence of `c ∈ k` satisfying `v_P(z - c) < 1` for `z ∈ 𝒪_P` at a rational place. -/
theorem existsUnique_valuation_sub_lt_one {P : Place k F} (hP : P.degree = 1) (z : P.integers) :
    ∃! c : k, P.valuation ((z : F) - algebraMap k F c) < 1 :=
  ⟨P.evalAtRational hP z, P.valuation_sub_evalAtRational_lt_one hP z, fun c hc ↦
    ((P.evalAtRational_eq_iff_valuation_sub_lt_one hP z c).mpr hc).symm⟩

/-- `P.evalAtRational hP z = 0` iff `z` belongs to the maximal ideal of `P.integers`. -/
@[simp, grind =]
theorem evalAtRational_eq_zero_iff {P : Place k F} (hP : P.degree = 1) (z : P.integers) :
    P.evalAtRational hP z = 0 ↔ z ∈ IsLocalRing.maximalIdeal P.integers := by
  rw [P.evalAtRational_eq_iff_valuation_sub_lt_one hP z 0, map_zero, sub_zero,
    P.mem_maximalIdeal_iff_valuation_lt_one]

/-- `P.evalAtRational hP z = 0` iff `P.valuation (z : F) < 1`. -/
theorem evalAtRational_eq_zero_iff_valuation_lt_one {P : Place k F} (hP : P.degree = 1)
    (z : P.integers) : P.evalAtRational hP z = 0 ↔ P.valuation (z : F) < 1 := by
  rw [P.evalAtRational_eq_zero_iff hP, P.mem_maximalIdeal_iff_valuation_lt_one]

/-- Evaluating `RatFunc.X` at the finite rational place `P_{X - a}` returns `a`. -/
@[simp, grind =]
theorem evalAtRational_X_adicOfIrreducible_X_sub_C (a : k) :
    (adicOfIrreducible (irreducible_X_sub_C a)).evalAtRational
        (degree_adicOfIrreducible_X_sub_C a) ⟨RatFunc.X, X_mem_integers_adicOfIrreducible _⟩ = a :=
  (algebraMap k (adicOfIrreducible (irreducible_X_sub_C a)).ResidueField).injective <| by
    rw [algebraMap_evalAtRational, residue_X_adicOfIrreducible_X_sub_C]

/-- Evaluating any polynomial `p ∈ k[X]` (in `RatFunc k`) at `P_{X - a}` computes `p.eval a`. -/
@[grind =]
theorem evalAtRational_algebraMap_polynomial_adicOfIrreducible_X_sub_C (a : k) (p : k[X]) :
    (adicOfIrreducible (irreducible_X_sub_C a)).evalAtRational
        (degree_adicOfIrreducible_X_sub_C a)
        ⟨algebraMap k[X] (RatFunc k) p,
          (adicOfIrreducible (irreducible_X_sub_C a)).algebraMap_polynomial_mem_integers
            (X_mem_integers_adicOfIrreducible _) RatFunc.algebraMap_X.symm p⟩ = p.eval a := by
  set P := adicOfIrreducible (irreducible_X_sub_C a)
  set xP : P.integers := ⟨RatFunc.X, X_mem_integers_adicOfIrreducible _⟩
  have hp : (⟨algebraMap k[X] (RatFunc k) p, P.algebraMap_polynomial_mem_integers
      (X_mem_integers_adicOfIrreducible _) RatFunc.algebraMap_X.symm p⟩ : P.integers) =
      Polynomial.aeval xP p := by
    apply Subtype.ext; rw [P.coe_aeval_integers]
    change algebraMap k[X] (RatFunc k) p = Polynomial.aeval (RatFunc.X : RatFunc k) p
    rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
  rw [hp, ← Polynomial.aeval_algHom_apply (P.evalAtRational (degree_adicOfIrreducible_X_sub_C a)),
    evalAtRational_X_adicOfIrreducible_X_sub_C, Polynomial.coe_aeval_eq_eval]
end RationalEval
end TauCeti.Place

/-! ### Goppa evaluation divisor, evaluation codes, and differential codes -/

namespace TauCeti.Divisor
/-- File-local `AddCommGroup (Module.Dual R M)` instance forwarding `LinearMap.addCommGroup`
when `Module.Dual` is unexposed across the `module` boundary. -/
local instance instAddCommGroupModuleDual {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M] :
    AddCommGroup (Module.Dual R M) := LinearMap.addCommGroup

section EvalMap
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]
/-- A section `f ∈ L(G)` is regular at any place `Q` where `G(Q) = 0`. -/
theorem mem_integers_of_mem_riemannRochSpace {G : Divisor k F} {Q : Place k F}
    (hG : G.coeff Q = 0) {f : F} (hf : f ∈ riemannRochSpace G) : f ∈ Q.integers := by
  rw [Place.mem_integers_iff]
  have h := mem_riemannRochSpace_iff.mp hf Q; rwa [hG, WithZero.exp_zero] at h

/-- **Goppa functional evaluation map** `ev_{P, G} : L(G) →ₗ[k] (ι → k)`, `f ↦ (ev_{P_i}(f))_i`. -/
noncomputable def goppaEvalLinearMap {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) : riemannRochSpace G →ₗ[k] (ι → k) where
  toFun f i := (P i).evalAtRational (hP i) ⟨f.val, mem_integers_of_mem_riemannRochSpace
      (hG i) f.property⟩
  map_add' f g := funext fun i ↦ by
    have hadd : (⟨(f + g).val, mem_integers_of_mem_riemannRochSpace (hG i) (f + g).property⟩ :
        (P i).integers) = ⟨f.val, mem_integers_of_mem_riemannRochSpace (hG i) f.property⟩ +
          ⟨g.val, mem_integers_of_mem_riemannRochSpace (hG i) g.property⟩ := rfl
    rw [Pi.add_apply, hadd, map_add]
  map_smul' c f := funext fun i ↦ by
    have hsmul : (⟨(c • f).val, mem_integers_of_mem_riemannRochSpace (hG i) (c • f).property⟩ :
        (P i).integers) = c • ⟨f.val, mem_integers_of_mem_riemannRochSpace (hG i) f.property⟩ :=
      Subtype.ext (by simp [Algebra.smul_def])
    rw [RingHom.id_apply, Pi.smul_apply, hsmul, AlgHom.map_smul_of_tower]

/-- Coordinatewise evaluation formula for `goppaEvalLinearMap`. -/
@[simp, grind =]
theorem goppaEvalLinearMap_apply {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (f : riemannRochSpace G) (i : ι) :
    goppaEvalLinearMap hP hG f i =
      (P i).evalAtRational (hP i) ⟨f.val, mem_integers_of_mem_riemannRochSpace
          (hG i) f.property⟩ := (rfl)

/-- The **functional Goppa code** `C_L(P, G) = im(ev_{P, G}) : LinearCode k ι`. -/
noncomputable def goppaEvalCode {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) : LinearCode k ι :=
  LinearMap.range (goppaEvalLinearMap hP hG)

/-- Definitional formula for `TauCeti.Divisor.goppaEvalCode`. -/
theorem goppaEvalCode_def {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    goppaEvalCode hP hG = LinearMap.range (goppaEvalLinearMap hP hG) := (rfl)

/-- Membership in `goppaEvalCode hP hG` is existence of a preimage in `riemannRochSpace G`. -/
@[simp, grind =]
theorem mem_goppaEvalCode_iff {P : ι → Place k F} {hP : ∀ i, (P i).degree = 1}
    {G : Divisor k F} {hG : ∀ i, G.coeff (P i) = 0} {c : ι → k} :
    c ∈ goppaEvalCode hP hG ↔ ∃ f : riemannRochSpace G, goppaEvalLinearMap hP hG f = c :=
  LinearMap.mem_range

private theorem coeff_sum_ofPoint_eq_one {P : ι → Place k F} (hPinj : Function.Injective P)
    {S : Finset ι} {i : ι} (hi : i ∈ S) :
    (∑ j ∈ S, WeilDivisor.ofPoint (P j)).coeff (P i) = 1 := by
  rw [WeilDivisor.coeff, sum_apply, Finset.sum_eq_single i]
  · exact WeilDivisor.coeff_ofPoint_self (P i)
  · exact fun j _ hji ↦ WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm)
  · exact fun h ↦ absurd hi h

private theorem coeff_sum_ofPoint_eq_zero {P : ι → Place k F} {S : Finset ι} {Q : Place k F}
    (hQ : ∀ i ∈ S, Q ≠ P i) : (∑ j ∈ S, WeilDivisor.ofPoint (P j)).coeff Q = 0 := by
  rw [WeilDivisor.coeff, sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ WeilDivisor.coeff_ofPoint_of_ne (hQ i hi)
end EvalMap
section Definitions
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
/-- The **Goppa evaluation divisor** `D_P = ∑ i : ι, P_i` associated to `P : ι → Place k F`. -/
noncomputable def goppaEvalDivisor (P : ι → Place k F) : Divisor k F :=
  ∑ i : ι, WeilDivisor.ofPoint (P i)

/-- Definitional formula for `TauCeti.Divisor.goppaEvalDivisor`. -/
theorem goppaEvalDivisor_def (P : ι → Place k F) :
    goppaEvalDivisor P = ∑ i : ι, WeilDivisor.ofPoint (P i) := (rfl)

/-- The Goppa evaluation divisor `goppaEvalDivisor P` is effective (`0 ≤ D_P`). -/
@[simp]
theorem goppaEvalDivisor_nonneg (P : ι → Place k F) : 0 ≤ goppaEvalDivisor P :=
  Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (P i)

/-- For `P` injective, `goppaEvalDivisor P = WeilDivisor.ofFinset (Finset.univ.image P)`. -/
theorem goppaEvalDivisor_eq_ofFinset [DecidableEq (Place k F)] {P : ι → Place k F}
    (hPinj : Function.Injective P) :
    goppaEvalDivisor P = WeilDivisor.ofFinset (Finset.univ.image P) := by
  rw [goppaEvalDivisor_def, WeilDivisor.ofFinset_eq_sum,
    Finset.sum_image fun i _ j _ hij ↦ hPinj hij]

/-- For injective `P`, the coefficient of `goppaEvalDivisor P` at `P i` is `1`. -/
@[simp]
theorem coeff_goppaEvalDivisor_apply {P : ι → Place k F} (hPinj : Function.Injective P) (i : ι) :
    (goppaEvalDivisor P).coeff (P i) = 1 :=
  coeff_sum_ofPoint_eq_one hPinj (Finset.mem_univ i)

/-- Outside `{P i | i : ι}`, `goppaEvalDivisor P` has coefficient `0`. -/
theorem coeff_goppaEvalDivisor_of_forall_ne {P : ι → Place k F} {Q : Place k F}
    (hQ : ∀ i, Q ≠ P i) : (goppaEvalDivisor P).coeff Q = 0 :=
  coeff_sum_ofPoint_eq_zero fun i _ ↦ hQ i

private lemma coeff_sub_goppaEvalDivisor_apply {P : ι → Place k F} (hPinj : Function.Injective P)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (i : ι) :
    (G - goppaEvalDivisor P).coeff (P i) = -1 := by
  rw [WeilDivisor.coeff_sub, hG i, coeff_goppaEvalDivisor_apply hPinj i, zero_sub]

/-- Coefficient of `goppaEvalDivisor P` for injective `P`: `1` on `Set.range P`, `0` elsewhere. -/
theorem coeff_goppaEvalDivisor {P : ι → Place k F} [DecidablePred (· ∈ Set.range P)]
    (hPinj : Function.Injective P) (Q : Place k F) :
    (goppaEvalDivisor P).coeff Q = if Q ∈ Set.range P then 1 else 0 := by
  split_ifs with hQ
  · obtain ⟨i, rfl⟩ := hQ; exact coeff_goppaEvalDivisor_apply hPinj i
  · exact coeff_goppaEvalDivisor_of_forall_ne fun i h ↦ hQ ⟨i, h.symm⟩

/-- A place `Q` belongs to `(goppaEvalDivisor P).support` iff `Q = P i` for some `i : ι`. -/
@[grind =]
theorem mem_support_goppaEvalDivisor {P : ι → Place k F} {Q : Place k F} :
    Q ∈ (goppaEvalDivisor P).support ↔ ∃ i : ι, P i = Q := by
  rw [WeilDivisor.mem_support_iff]
  refine ⟨fun hne ↦ ?_, ?_⟩
  · by_contra h; push Not at h
    exact hne (coeff_goppaEvalDivisor_of_forall_ne fun i hQP ↦ h i hQP.symm)
  · rintro ⟨i, rfl⟩
    have hpos : 1 ≤ (goppaEvalDivisor P).coeff (P i) := by
      rw [goppaEvalDivisor_def, WeilDivisor.coeff, sum_apply,
        ← WeilDivisor.coeff_ofPoint_self (P i)]
      exact Finset.single_le_sum (f := fun j : ι ↦ (WeilDivisor.ofPoint (P j)).coeff (P i))
        (fun j _ ↦ WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg (P j)) (P i))
        (Finset.mem_univ i)
    omega

/-- Weighted degree of `goppaEvalDivisor P`: the sum of the degrees of the places `P i`. -/
theorem degree_goppaEvalDivisor_eq_sum (P : ι → Place k F) :
    Divisor.degree (goppaEvalDivisor P) = ∑ i : ι, ((P i).degree : ℤ) := by
  rw [goppaEvalDivisor_def, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ degree_ofPoint (P i)

/-- When every `P i` is rational (`(P i).degree = 1`), `goppaEvalDivisor P` has degree `|ι|`. -/
@[simp, grind =]
theorem degree_goppaEvalDivisor {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) :
    Divisor.degree (goppaEvalDivisor P) = Fintype.card ι := by
  rw [degree_goppaEvalDivisor_eq_sum]; simp [hP]

/-- **Goppa differential map** `res_{P, G} : Ω_F(G - D_P) →ₗ[k] (ι → k)`, `ω ↦ (ω_{P_i}(1))_i`. -/
noncomputable def goppaDiffLinearMap (P : ι → Place k F) (G : Divisor k F) :
    ↥(weilDifferentialFiltration (G - goppaEvalDivisor P)) →ₗ[k] (ι → k) where
  toFun ω i := repartitionDualComponent ω.val (P i) 1
  map_add' ω η := funext fun i ↦ by simp
  map_smul' c ω := funext fun i ↦ by simp

/-- Coordinatewise formula for `goppaDiffLinearMap` via local repartition dual components. -/
@[simp, grind =]
theorem goppaDiffLinearMap_apply (P : ι → Place k F) (G : Divisor k F)
    (ω : ↥(weilDifferentialFiltration (G - goppaEvalDivisor P))) (i : ι) :
    goppaDiffLinearMap P G ω i = repartitionDualComponent ω.val (P i) 1 := (rfl)

/-- The **differential Goppa code** `C_Ω(P, G) = im(res_{P, G}) : LinearCode k ι`. -/
noncomputable def goppaDiffCode (P : ι → Place k F) (G : Divisor k F) : LinearCode k ι :=
  LinearMap.range (goppaDiffLinearMap P G)

/-- Definitional formula for `TauCeti.Divisor.goppaDiffCode`. -/
theorem goppaDiffCode_def (P : ι → Place k F) (G : Divisor k F) :
    goppaDiffCode P G = LinearMap.range (goppaDiffLinearMap P G) := (rfl)

/-- Membership in `goppaDiffCode P G` is existence of a preimage in `Ω_F(G - D_P)`. -/
@[simp, grind =]
theorem mem_goppaDiffCode_iff {P : ι → Place k F} {G : Divisor k F} {w : ι → k} :
    w ∈ goppaDiffCode P G ↔
      ∃ ω : ↥(weilDifferentialFiltration (G - goppaEvalDivisor P)),
        goppaDiffLinearMap P G ω = w := LinearMap.mem_range

/-- Bridge from Weil local components to Laurent residues: writing a Weil differential as
`z_i · dt_i` for a separating uniformizer `t_i` at a rational place `Q` identifies
`(z_i · dt_i)_Q(1)` with `res_{Q, t_i}(z_i)`. -/
theorem repartitionDualComponent_one_repartitionDualMul_weilDifferentialOfSeparating
    (hF : IsFunctionField k F) {Q : Place k F} (hQ : Q.degree = 1) {t : F}
    (ht : Q.ord t = 1) [Algebra.IsSeparable k⟮t⟯ F] (z : F) :
    let htr : Transcendental k t := Q.transcendental_of_ord_ne_zero (by simp [ht])
    repartitionDualComponent
      (repartitionDualMul hF z (weilDifferentialOfSeparating hF htr :
        Module.Dual k ↥(repartitionSpace k F))) Q 1 = Q.residue hQ ht z := by
  dsimp only; let htr : Transcendental k t := Q.transcendental_of_ord_ne_zero (by simp [ht])
  have ht₀ : Q.ord (t - algebraMap k F 0) = 1 := by simpa using ht
  have hres : Q.residue hQ ht₀ = Q.residue hQ ht := by simp only [map_zero, sub_zero]
  rw [repartitionDualComponent_repartitionDualMul, mul_one,
    repartitionDualComponent_weilDifferentialOfSeparating hF htr hQ ht₀, hres]

/-- Residue bridge for `goppaDiffLinearMap` at a rational place `P i` with uniformizer `t`. -/
theorem goppaDiffLinearMap_apply_eq_residue (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} {G : Divisor k F}
    (ω : ↥(weilDifferentialFiltration (G - goppaEvalDivisor P))) (i : ι) (hPi : (P i).degree = 1)
    {t : F} (ht : (P i).ord t = 1) [Algebra.IsSeparable k⟮t⟯ F] :
    let htr : Transcendental k t := (P i).transcendental_of_ord_ne_zero (by simp [ht])
    let ωS : ↥(weilDifferentialSpace k F) :=
      ⟨ω.val, weilDifferentialFiltration_le_weilDifferentialSpace _ ω.property⟩
    let _ := weilDifferentialSpaceModule hF
    goppaDiffLinearMap P G ω i =
      (P i).residue hPi ht ((weilDifferentialBasisOfSeparating hF hex htr).coord () ωS) := by
  let _ := weilDifferentialSpaceModule hF
  have := (P i).isSeparable_residueField_of_degree_eq_one hPi
  dsimp only
  let htr : Transcendental k t := (P i).transcendental_of_ord_ne_zero (by simp [ht])
  let ωS : ↥(weilDifferentialSpace k F) :=
    ⟨ω.val, weilDifferentialFiltration_le_weilDifferentialSpace _ ω.property⟩
  rw [goppaDiffLinearMap_apply]
  change repartitionDualComponent (ωS : Module.Dual k ↥(repartitionSpace k F)) (P i) 1 = _
  rw [repartitionDualComponent_eq_traceResidue_coord hF hex ht ωS 1, mul_one,
    (P i).traceResidue_eq_residue ht hPi]
end Definitions

/-! ### Kernel exactness and designed minimum distance of functional Goppa codes -/

section FunctionalKernelAndDistance
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
private theorem valuation_le_exp_neg_one_of_lt_one {Q : Place k F} {x : F}
    (hlt : Q.valuation x < 1) : Q.valuation x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos := (Q.valuation_lt_one_iff_ord_pos hx).mp hlt
    rw [Q.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp]; omega

/-- `f ∈ L(G)` vanishes under `goppaEvalLinearMap hP hG` if and only if `f ∈ L(G - D_P)`. -/
theorem goppaEvalLinearMap_eq_zero_iff {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (f : riemannRochSpace G) :
    goppaEvalLinearMap hP hG f = 0 ↔ f.val ∈ riemannRochSpace (G - goppaEvalDivisor P) := by
  rw [funext_iff, mem_riemannRochSpace_iff]
  refine ⟨fun hf Q ↦ ?_, fun hf i ↦ ?_⟩
  · by_cases hQ : ∃ i : ι, P i = Q
    · obtain ⟨i, rfl⟩ := hQ
      have h0 : (P i).evalAtRational (hP i)
          ⟨f.val, mem_integers_of_mem_riemannRochSpace (hG i) f.property⟩ = 0 := by
        simpa [Pi.zero_apply] using hf i
      rw [coeff_sub_goppaEvalDivisor_apply hPinj hG i]
      exact valuation_le_exp_neg_one_of_lt_one
        (((P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i) _).mp h0)
    · push Not at hQ
      rw [WeilDivisor.coeff_sub, coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hQ i).symm, sub_zero]
      exact mem_riemannRochSpace_iff.mp f.property Q
  · rw [Pi.zero_apply, goppaEvalLinearMap_apply,
      (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i)]
    have h := hf (P i)
    rw [coeff_sub_goppaEvalDivisor_apply hPinj hG i] at h
    exact h.trans_lt (WithZero.exp_lt_exp.mpr (by omega))

/-- The kernel of `goppaEvalLinearMap hP hG : L(G) →ₗ[k] (ι → k)` is `L(G - D_P)` inside `L(G)`. -/
theorem ker_goppaEvalLinearMap {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    LinearMap.ker (goppaEvalLinearMap hP hG) =
      (riemannRochSpace (G - goppaEvalDivisor P)).submoduleOf (riemannRochSpace G) := by
  ext f
  rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply]
  exact goppaEvalLinearMap_eq_zero_iff hPinj hP hG f

/-- Canonical `k`-linear isomorphism `L(G) ⧸ L(G - D_P) ≃ₗ[k] C_L(P, G)`. -/
noncomputable def goppaEvalQuotientEquiv {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    (↥(riemannRochSpace G) ⧸
        (riemannRochSpace (G - goppaEvalDivisor P)).submoduleOf (riemannRochSpace G)) ≃ₗ[k]
      goppaEvalCode hP hG :=
  (Submodule.quotEquivOfEq _ _ (ker_goppaEvalLinearMap hPinj hP hG).symm).trans
    (LinearMap.quotKerEquivRange (goppaEvalLinearMap hP hG))

/-- `goppaEvalQuotientEquiv` acts on quotient classes by applying `goppaEvalLinearMap`. -/
@[simp]
theorem goppaEvalQuotientEquiv_mk {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (f : riemannRochSpace G) :
    (goppaEvalQuotientEquiv hPinj hP hG (Submodule.Quotient.mk f) : ι → k) =
      goppaEvalLinearMap hP hG f := (rfl)

/-- Exact dimension formula `dim_k C_L(P, G) = ℓ(G) - ℓ(G - D_P)` (with `ℓ(G - D_P) ≤ ℓ(G)`). -/
theorem finrank_goppaEvalCode (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) :
    Module.finrank k (goppaEvalCode hP hG) = G.dim - (G - goppaEvalDivisor P).dim := by
  have := finiteDimensional_riemannRochSpace hF G
  have hsub : Module.finrank k
      ((riemannRochSpace (G - goppaEvalDivisor P)).submoduleOf (riemannRochSpace G)) =
      (G - goppaEvalDivisor P).dim :=
    (Submodule.submoduleOfEquivOfLe
      (riemannRochSpace_mono (sub_le_self G (goppaEvalDivisor_nonneg P)))).finrank_eq.trans
      (dim_def (G - goppaEvalDivisor P)).symm
  have hquot := Submodule.finrank_quotient_add_finrank
    ((riemannRochSpace (G - goppaEvalDivisor P)).submoduleOf (riemannRochSpace G))
  rw [(goppaEvalQuotientEquiv hPinj hP hG).finrank_eq, hsub, ← dim_def G] at hquot; omega

/-- Integer-cast form `(dim_k C_L(P, G) : ℤ) = ℓ(G) - ℓ(G - D_P)`. -/
theorem intCast_finrank_goppaEvalCode (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) :
    (Module.finrank k (goppaEvalCode hP hG) : ℤ) =
      (G.dim : ℤ) - ((G - goppaEvalDivisor P).dim : ℤ) := by
  rw [finrank_goppaEvalCode hF hPinj hP hG,
    Nat.cast_sub (dim_mono hF (sub_le_self G (goppaEvalDivisor_nonneg P)))]

/-- When `deg G < |ι|`, `L(G - D_P) = ⊥` and `goppaEvalLinearMap hP hG` is injective. -/
theorem goppaEvalLinearMap_injective_of_degree_lt (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hdeg : Divisor.degree G < Fintype.card ι) :
    Function.Injective (goppaEvalLinearMap hP hG) := by
  have hneg : Divisor.degree (G - goppaEvalDivisor P) < 0 := by
    rw [degree_sub, degree_goppaEvalDivisor hP]; omega
  rw [← LinearMap.ker_eq_bot, ker_goppaEvalLinearMap hPinj hP hG,
    riemannRochSpace_eq_bot_of_degree_neg hF hneg, Submodule.submoduleOf, Submodule.comap_bot,
    Submodule.ker_subtype]

/-- When `deg G < |ι|`, the functional Goppa code has dimension `ℓ(G)`. -/
theorem finrank_goppaEvalCode_of_degree_lt (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hdeg : Divisor.degree G < Fintype.card ι) :
    Module.finrank k (goppaEvalCode hP hG) = G.dim := by
  have hneg : Divisor.degree (G - goppaEvalDivisor P) < 0 := by
    rw [degree_sub, degree_goppaEvalDivisor hP]; omega
  rw [finrank_goppaEvalCode hF hPinj hP hG, dim_eq_zero_of_degree_neg hF hneg, Nat.sub_zero]

/-- **Designed weight lower bound**: every nonzero `c ∈ C_L(P, G)` has `|ι| - deg G ≤ wt(c)`. -/
theorem sub_degree_le_hammingNorm_of_mem_goppaEvalCode [DecidableEq k] (hF : IsFunctionField k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) {c : ι → k}
    (hc : c ∈ goppaEvalCode hP hG) (hc0 : c ≠ 0) :
    (Fintype.card ι : ℤ) - Divisor.degree G ≤ hammingNorm c := by
  classical
  obtain ⟨f, rfl⟩ := mem_goppaEvalCode_iff.mp hc
  have hf0 : f.val ≠ 0 := fun h ↦ hc0 (by rw [show f = 0 from Subtype.ext h, map_zero])
  let Z : Finset ι := Finset.univ.filter fun i ↦ goppaEvalLinearMap hP hG f i = 0
  let DZ : Divisor k F := ∑ i ∈ Z, WeilDivisor.ofPoint (P i)
  have hDZ_deg : Divisor.degree DZ = Z.card := by rw [map_sum]; simp [hP]
  have hfDZ : f.val ∈ riemannRochSpace (G - DZ) := mem_riemannRochSpace_iff.mpr fun Q ↦ by
    by_cases hQ : ∃ i ∈ Z, P i = Q
    · obtain ⟨i, hiZ, rfl⟩ := hQ
      rw [WeilDivisor.coeff_sub, hG i, coeff_sum_ofPoint_eq_one hPinj hiZ, zero_sub]
      exact valuation_le_exp_neg_one_of_lt_one
        (((P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i) _).mp
          (Finset.mem_filter.mp hiZ).2)
    · push Not at hQ
      rw [WeilDivisor.coeff_sub, coeff_sum_ofPoint_eq_zero fun i hiZ ↦ (hQ i hiZ).symm, sub_zero]
      exact mem_riemannRochSpace_iff.mp f.property Q
  have hdeg_nonneg : 0 ≤ Divisor.degree (G - DZ) := by
    by_contra hneg; push Not at hneg
    exact hf0 (by simpa [riemannRochSpace_eq_bot_of_degree_neg hF hneg] using hfDZ)
  rw [degree_sub, hDZ_deg] at hdeg_nonneg
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i ↦ goppaEvalLinearMap hP hG f i = 0)
  rw [Finset.card_univ] at hpart
  have hnorm : hammingNorm (goppaEvalLinearMap hP hG f) =
      (Finset.univ.filter fun i ↦ ¬ goppaEvalLinearMap hP hG f i = 0).card := rfl
  have hZcard : Z.card + hammingNorm (goppaEvalLinearMap hP hG f) = Fintype.card ι := by
    simpa [Z, hnorm] using hpart
  omega

private lemma le_hammingMinDist_of_forall_le_hammingNorm [DecidableEq k] {C : LinearCode k ι}
    (hne : C ≠ ⊥) {b : ℤ} (hb : ∀ c ∈ C, c ≠ 0 → b ≤ hammingNorm c) :
    b ≤ (Set.hammingMinDist (C : Set (ι → k)) : ℤ) := by
  obtain ⟨c, hc, hc0, hcd⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (E := C.toAddSubgroup) (fun h ↦ hne (Submodule.toAddSubgroup_injective h))
  rw [Submodule.coe_toAddSubgroup] at hcd
  exact hcd ▸ hb c hc hc0

/-- **Designed minimum distance of `goppaEvalCode`**: `|ι| - deg G ≤ d(C_L(P, G))` when `≠ ⊥`. -/
theorem sub_degree_le_hammingMinDist_goppaEvalCode [DecidableEq k] (hF : IsFunctionField k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (hne : goppaEvalCode hP hG ≠ ⊥) :
    (Fintype.card ι : ℤ) - Divisor.degree G ≤
      (Set.hammingMinDist (goppaEvalCode hP hG : Set (ι → k)) : ℤ) :=
  le_hammingMinDist_of_forall_le_hammingNorm hne fun _ hc hc0 ↦
    sub_degree_le_hammingNorm_of_mem_goppaEvalCode hF hPinj hP hG hc hc0
end FunctionalKernelAndDistance

/-! ### Kernel exactness and designed minimum distance of differential Goppa codes -/

section DifferentialKernelAndDistance
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
private theorem repartitionDualComponent_apply_eq_evalAtRational_mul
    {D : Divisor k F} {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialFiltration D) {Q : Place k F} (hQ : Q.degree = 1)
    (hDQ : D.coeff Q = -1) (z : Q.integers) :
    repartitionDualComponent ω Q (z : F) =
      Q.evalAtRational hQ z * repartitionDualComponent ω Q 1 := by
  set c : k := Q.evalAtRational hQ z
  have hle : Q.valuation ((z : F) - algebraMap k F c) ≤ WithZero.exp (D.coeff Q) :=
    hDQ ▸ valuation_le_exp_neg_one_of_lt_one (Q.valuation_sub_evalAtRational_lt_one hQ z)
  have hkill := repartitionDualComponent_apply_eq_zero_of_le hω Q hle
  have hsmul : algebraMap k F c = c • (1 : F) := by rw [Algebra.smul_def, mul_one]
  rw [map_sub, hsmul, map_smul, smul_eq_mul, sub_eq_zero] at hkill; exact hkill

/-- `ω ∈ Ω_F(G - D_P)` vanishes under `goppaDiffLinearMap P G` if and only if `ω ∈ Ω_F(G)`. -/
theorem goppaDiffLinearMap_eq_zero_iff {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (ω : ↥(weilDifferentialFiltration (G - goppaEvalDivisor P))) :
    goppaDiffLinearMap P G ω = 0 ↔ ω.val ∈ weilDifferentialFiltration G := by
  have hωS := weilDifferentialFiltration_le_weilDifferentialSpace _ ω.property
  rw [funext_iff, mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero hωS]
  refine ⟨fun h0 Q z hz ↦ ?_, fun hωG i ↦ ?_⟩
  · by_cases hQ : ∃ i : ι, P i = Q
    · obtain ⟨i, rfl⟩ := hQ
      rw [hG i, WithZero.exp_zero, ← Place.mem_integers_iff] at hz
      rw [repartitionDualComponent_apply_eq_evalAtRational_mul ω.property (hP i)
          (coeff_sub_goppaEvalDivisor_apply hPinj hG i) ⟨z, hz⟩,
        show repartitionDualComponent ω.val (P i) 1 =
            0 by simpa [Pi.zero_apply] using h0 i, mul_zero]
    · push Not at hQ
      have hcoeff : (G - goppaEvalDivisor P).coeff Q = G.coeff Q := by
        rw [WeilDivisor.coeff_sub, coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hQ i).symm,
          sub_zero]
      exact repartitionDualComponent_apply_eq_zero_of_le ω.property Q (hcoeff ▸ hz)
  · rw [Pi.zero_apply, goppaDiffLinearMap_apply]
    exact hωG (P i) 1 (by rw [hG i, WithZero.exp_zero, map_one])

/-- The kernel of `goppaDiffLinearMap P G` is `Ω_F(G)` inside `Ω_F(G - D_P)`. -/
theorem ker_goppaDiffLinearMap {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    LinearMap.ker (goppaDiffLinearMap P G) =
      (weilDifferentialFiltration G).submoduleOf
        (weilDifferentialFiltration (G - goppaEvalDivisor P)) := by
  ext ω
  rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply]
  exact goppaDiffLinearMap_eq_zero_iff hPinj hP hG ω

/-- Canonical `k`-linear isomorphism `Ω_F(G - D_P) ⧸ Ω_F(G) ≃ₗ[k] C_Ω(P, G)`. -/
noncomputable def goppaDiffQuotientEquiv {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    (↥(weilDifferentialFiltration (G - goppaEvalDivisor P)) ⧸
        (weilDifferentialFiltration G).submoduleOf
          (weilDifferentialFiltration (G - goppaEvalDivisor P))) ≃ₗ[k]
      goppaDiffCode P G :=
  (Submodule.quotEquivOfEq _ _ (ker_goppaDiffLinearMap hPinj hP hG).symm).trans
    (LinearMap.quotKerEquivRange (goppaDiffLinearMap P G))

/-- `goppaDiffQuotientEquiv` acts on quotient classes by applying `goppaDiffLinearMap`. -/
@[simp]
theorem goppaDiffQuotientEquiv_mk {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (ω : ↥(weilDifferentialFiltration (G - goppaEvalDivisor P))) :
    (goppaDiffQuotientEquiv hPinj hP hG (Submodule.Quotient.mk ω) : ι → k) =
      goppaDiffLinearMap P G ω := (rfl)

/-- Exact dimension `(dim_k C_Ω(P, G) : ℤ) = i(G - D_P) - i(G)` over an exact constant field. -/
theorem intCast_finrank_goppaDiffCode (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    (Module.finrank k (goppaDiffCode P G) : ℤ) =
      (G - goppaEvalDivisor P).indexOfSpecialty - G.indexOfSpecialty := by
  have := finiteDimensional_weilDifferentialFiltration hF (G - goppaEvalDivisor P)
  have hsub : Module.finrank k
      ((weilDifferentialFiltration G).submoduleOf
        (weilDifferentialFiltration (G - goppaEvalDivisor P))) =
      Module.finrank k ↥(weilDifferentialFiltration G) :=
    (Submodule.submoduleOfEquivOfLe
      (weilDifferentialFiltration_antitone (sub_le_self G (goppaEvalDivisor_nonneg P)))).finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank
    ((weilDifferentialFiltration G).submoduleOf
      (weilDifferentialFiltration (G - goppaEvalDivisor P)))
  rw [(goppaDiffQuotientEquiv hPinj hP hG).finrank_eq, hsub] at hquot
  have h1 := finrank_weilDifferentialFiltration hF hex (G - goppaEvalDivisor P)
  have h2 := finrank_weilDifferentialFiltration hF hex G
  omega

/-- Natural-number dimension formula `dim_k C_Ω(P, G) = (i(G - D_P) - i(G)).toNat`. -/
theorem finrank_goppaDiffCode (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    Module.finrank k (goppaDiffCode P G) =
      ((G - goppaEvalDivisor P).indexOfSpecialty - G.indexOfSpecialty).toNat := by
  have h := intCast_finrank_goppaDiffCode hF hex hPinj hP hG; omega

/-- When `2g - 2 < deg G`, `Ω_F(G) = ⊥` and `goppaDiffLinearMap P G` is injective. -/
theorem goppaDiffLinearMap_injective_of_two_mul_genus_sub_two_lt_degree
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hdeg : 2 * (genus k F : ℤ) - 2 < Divisor.degree G) :
    Function.Injective (goppaDiffLinearMap P G) := by
  have hiG := indexOfSpecialty_eq_zero_of_two_mul_genus_sub_one_le_degree hF hex (D := G) (by omega)
  have hbot := (weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hF hex G).mpr hiG
  rw [← LinearMap.ker_eq_bot, ker_goppaDiffLinearMap hPinj hP hG, hbot,
    Submodule.submoduleOf, Submodule.comap_bot, Submodule.ker_subtype]

/-- When `2g - 2 < deg G`, `dim_k C_Ω(P, G) = (G - goppaEvalDivisor P).indexOfSpecialty.toNat`. -/
theorem finrank_goppaDiffCode_of_two_mul_genus_sub_two_lt_degree
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hdeg : 2 * (genus k F : ℤ) - 2 < Divisor.degree G) :
    Module.finrank k (goppaDiffCode P G) = (G - goppaEvalDivisor P).indexOfSpecialty.toNat := by
  rw [finrank_goppaDiffCode hF hex hPinj hP hG,
    indexOfSpecialty_eq_zero_of_two_mul_genus_sub_one_le_degree hF hex (D := G) (by omega),
    sub_zero]

/-- When `2g - 2 < deg G`, `(dim_k C_Ω(P, G) : ℤ) = |ι| - deg G + g - 1 + ℓ(G - D_P)`. -/
theorem intCast_finrank_goppaDiffCode_of_two_mul_genus_sub_two_lt_degree
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hdeg : 2 * (genus k F : ℤ) - 2 < Divisor.degree G) :
    (Module.finrank k (goppaDiffCode P G) : ℤ) =
      (Fintype.card ι : ℤ) - Divisor.degree G + genus k F - 1 + (G - goppaEvalDivisor P).dim := by
  rw [intCast_finrank_goppaDiffCode hF hex hPinj hP hG,
    indexOfSpecialty_eq_zero_of_two_mul_genus_sub_one_le_degree hF hex (D := G) (by omega),
    sub_zero, indexOfSpecialty_def, degree_sub, degree_goppaEvalDivisor hP]; ring

/-- **Designed weight bound**: every nonzero `w ∈ C_Ω(P, G)` has `deg G - (2g - 2) ≤ wt(w)`. -/
theorem degree_sub_two_mul_genus_sub_two_le_hammingNorm_of_mem_goppaDiffCode [DecidableEq k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) {w : ι → k} (hw : w ∈ goppaDiffCode P G) (hw0 : w ≠ 0) :
    Divisor.degree G - (2 * (genus k F : ℤ) - 2) ≤ hammingNorm w := by
  classical
  obtain ⟨ω, rfl⟩ := mem_goppaDiffCode_iff.mp hw
  have hω0 : ω.val ≠ 0 := fun h ↦ hw0 (by rw [show ω = 0 from Subtype.ext h, map_zero])
  have hωS := weilDifferentialFiltration_le_weilDifferentialSpace _ ω.property
  let S : Finset ι := Finset.univ.filter fun i ↦ goppaDiffLinearMap P G ω i ≠ 0
  let DS : Divisor k F := ∑ i ∈ S, WeilDivisor.ofPoint (P i)
  have hDS_deg : Divisor.degree DS = S.card := by rw [map_sum]; simp [hP]
  have hωDS : ω.val ∈ weilDifferentialFiltration (G - DS) :=
    (mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero hωS).mpr fun Q z hz ↦ by
      by_cases hQ : ∃ i : ι, P i = Q
      · obtain ⟨i, rfl⟩ := hQ
        by_cases hiS : i ∈ S
        · have hcoeff : (G - DS).coeff (P i) = (G - goppaEvalDivisor P).coeff (P i) := by
            rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, coeff_sum_ofPoint_eq_one hPinj hiS,
              coeff_goppaEvalDivisor_apply hPinj i]
          exact repartitionDualComponent_apply_eq_zero_of_le ω.property (P i) (hcoeff ▸ hz)
        · have hDS0 := coeff_sum_ofPoint_eq_zero (P := P) (S := S) (Q := P i)
            fun j hjS ↦ hPinj.ne fun hji ↦ hiS (hji ▸ hjS)
          rw [WeilDivisor.coeff_sub, hG i, hDS0, sub_zero, WithZero.exp_zero,
            ← Place.mem_integers_iff] at hz
          rw [repartitionDualComponent_apply_eq_evalAtRational_mul ω.property (hP i)
              (coeff_sub_goppaEvalDivisor_apply hPinj hG i) ⟨z, hz⟩,
            show repartitionDualComponent ω.val (P i) 1 = 0 by simpa [S] using hiS, mul_zero]
      · push Not at hQ
        have hcoeff : (G - DS).coeff Q = (G - goppaEvalDivisor P).coeff Q := by
          rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
            coeff_sum_ofPoint_eq_zero fun i _ ↦ (hQ i).symm,
            coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hQ i).symm]
        exact repartitionDualComponent_apply_eq_zero_of_le ω.property Q (hcoeff ▸ hz)
  have hdegle := degree_le_of_le
    ((mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hωS hω0 _).mp hωDS)
  rw [degree_sub, hDS_deg, degree_weilDifferentialDivisor hF hex hωS hω0] at hdegle
  have hnorm : hammingNorm (goppaDiffLinearMap P G ω) = S.card := rfl
  omega

/-- **Designed minimum distance**: `deg G - (2g - 2) ≤ d(C_Ω(P, G))` when `C_Ω(P, G) ≠ ⊥`. -/
theorem degree_sub_two_mul_genus_sub_two_le_hammingMinDist_goppaDiffCode [DecidableEq k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hne : goppaDiffCode P G ≠ ⊥) :
    Divisor.degree G - (2 * (genus k F : ℤ) - 2) ≤
      (Set.hammingMinDist (goppaDiffCode P G : Set (ι → k)) : ℤ) :=
  le_hammingMinDist_of_forall_le_hammingNorm hne fun _ hw hw0 ↦
    degree_sub_two_mul_genus_sub_two_le_hammingNorm_of_mem_goppaDiffCode hF hex hPinj hP hG hw hw0
end DifferentialKernelAndDistance

/-! ### Euclidean duality, nonspecial dimensions, and Goppa–Singleton sandwich -/

section DualityAndSingleton
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
/-- Global-residue orthogonality: every evaluated section in `C_L(P, G)` has zero dot product with
every local-component vector in `C_Ω(P, G)`. -/
theorem dotProduct_goppaEvalLinearMap_goppaDiffLinearMap (hF : IsFunctionField k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (f : riemannRochSpace G) (ω : ↥(weilDifferentialFiltration (G - goppaEvalDivisor P))) :
    goppaEvalLinearMap hP hG f ⬝ᵥ goppaDiffLinearMap P G ω = 0 := by
  classical
  have hωS := weilDifferentialFiltration_le_weilDifferentialSpace _ ω.property
  have hres := finsum_repartitionDualComponent_eq_zero hF hωS f.val
  have hsupp : Function.support (fun Q ↦ repartitionDualComponent ω.val Q f.val) ⊆
      Finset.univ.image P := fun Q hQ ↦ by
    rw [Function.mem_support] at hQ; by_contra hnot
    rw [Finset.mem_coe, Finset.mem_image] at hnot; push Not at hnot
    have hcoeff : (G - goppaEvalDivisor P).coeff Q = G.coeff Q := by
      rw [WeilDivisor.coeff_sub,
        coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hnot i (Finset.mem_univ i)).symm, sub_zero]
    exact hQ (repartitionDualComponent_apply_eq_zero_of_le ω.property Q
      (hcoeff ▸ mem_riemannRochSpace_iff.mp f.property Q))
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image (fun i _ j _ hij ↦ hPinj hij)]
    at hres
  rw [← hres, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (repartitionDualComponent_apply_eq_evalAtRational_mul ω.property (hP i)
    (coeff_sub_goppaEvalDivisor_apply hPinj hG i)
    ⟨f.val, mem_integers_of_mem_riemannRochSpace (hG i) f.property⟩).symm

/-- Inclusion half of Goppa duality: `C_Ω(P, G) ≤ C_L(P, G)^⊥`. -/
theorem goppaDiffCode_le_euclideanDual_goppaEvalCode (hF : IsFunctionField k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    goppaDiffCode P G ≤ Submodule.euclideanDual (goppaEvalCode hP hG) := by
  rintro w ⟨ω, rfl⟩; rw [Submodule.mem_euclideanDual]; rintro c ⟨f, rfl⟩
  exact dotProduct_goppaEvalLinearMap_goppaDiffLinearMap hF hPinj hP hG f ω

/-- Complementary dimensions `dim_k C_L(P, G) + dim_k C_Ω(P, G) = |ι|`. -/
theorem finrank_goppaEvalCode_add_finrank_goppaDiffCode (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    Module.finrank k (goppaEvalCode hP hG) + Module.finrank k (goppaDiffCode P G) =
      Fintype.card ι := by
  have hsum : (Module.finrank k (goppaEvalCode hP hG) : ℤ) +
      (Module.finrank k (goppaDiffCode P G) : ℤ) = Fintype.card ι := by
    rw [intCast_finrank_goppaEvalCode hF hPinj hP hG,
      intCast_finrank_goppaDiffCode hF hex hPinj hP hG, indexOfSpecialty_def, indexOfSpecialty_def,
      degree_sub, degree_goppaEvalDivisor hP]; ring
  exact_mod_cast hsum

/-- **Euclidean duality of Goppa codes**: `C_Ω(P, G) = C_L(P, G)^⊥`. -/
theorem goppaDiffCode_eq_euclideanDual_goppaEvalCode (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    goppaDiffCode P G = Submodule.euclideanDual (goppaEvalCode hP hG) := by
  apply Submodule.eq_of_le_of_finrank_eq
    (goppaDiffCode_le_euclideanDual_goppaEvalCode hF hPinj hP hG)
  have h1 := finrank_goppaEvalCode_add_finrank_goppaDiffCode hF hex hPinj hP hG
  have h2 := Submodule.finrank_add_finrank_euclideanDual (goppaEvalCode hP hG)
  omega

/-- **Euclidean biduality of Goppa codes**: `C_L(P, G) = C_Ω(P, G)^⊥`. -/
theorem goppaEvalCode_eq_euclideanDual_goppaDiffCode (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    goppaEvalCode hP hG = Submodule.euclideanDual (goppaDiffCode P G) := by
  rw [goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex hPinj hP hG,
    Submodule.euclideanDual_euclideanDual]

/-- **Nonspecial dimension of `goppaEvalCode`**: when `2g - 2 < deg G < |ι|`,
`(dim_k C_L(P, G) : ℤ) = deg G + 1 - g`. -/
theorem finrank_goppaEvalCode_of_nonspecial (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hlow : 2 * (genus k F : ℤ) - 2 < Divisor.degree G)
    (hhigh : Divisor.degree G < Fintype.card ι) :
    (Module.finrank k (goppaEvalCode hP hG) : ℤ) = Divisor.degree G + 1 - genus k F := by
  rw [finrank_goppaEvalCode_of_degree_lt hF hPinj hP hG hhigh,
    dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex (by omega)]

/-- **Nonspecial dimension of `goppaDiffCode`**: when `2g - 2 < deg G < |ι|`,
`(dim_k C_Ω(P, G) : ℤ) = |ι| - deg G + g - 1`. -/
theorem finrank_goppaDiffCode_of_nonspecial (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hlow : 2 * (genus k F : ℤ) - 2 < Divisor.degree G)
    (hhigh : Divisor.degree G < Fintype.card ι) :
    (Module.finrank k (goppaDiffCode P G) : ℤ) =
      Fintype.card ι - Divisor.degree G + genus k F - 1 := by
  have hsumZ : (Module.finrank k (goppaEvalCode hP hG) : ℤ) +
      (Module.finrank k (goppaDiffCode P G) : ℤ) = Fintype.card ι := by
    exact_mod_cast finrank_goppaEvalCode_add_finrank_goppaDiffCode hF hex hPinj hP hG
  linarith [finrank_goppaEvalCode_of_nonspecial hF hex hPinj hP hG hlow hhigh]

/-- **Goppa–Singleton lower bound**: whenever `C_L(P, G) ≠ ⊥` and `deg G < |ι|`,
`|ι| + 1 - g ≤ dim_k C_L(P, G) + d(C_L(P, G))`. -/
theorem card_add_one_sub_genus_le_finrank_add_hammingMinDist_goppaEvalCode [DecidableEq k]
    (hF : IsFunctionField k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hne : goppaEvalCode hP hG ≠ ⊥) (hdeg : Divisor.degree G < Fintype.card ι) :
    (Fintype.card ι : ℤ) + 1 - genus k F ≤
      (Module.finrank k (goppaEvalCode hP hG) : ℤ) +
        (Set.hammingMinDist (goppaEvalCode hP hG : Set (ι → k)) : ℤ) := by
  rw [finrank_goppaEvalCode_of_degree_lt hF hPinj hP hG hdeg]
  linarith [degree_add_one_sub_genus_le_dim hF G,
    sub_degree_le_hammingMinDist_goppaEvalCode hF hPinj hP hG hne]

/-- Combined **Goppa–Singleton double sandwich** in `ℤ`: whenever `C_L(P, G) ≠ ⊥` and
`deg G < |ι|`, `|ι| + 1 - g ≤ dim_k C_L(P, G) + d(C_L(P, G)) ≤ |ι| + 1`. -/
theorem goppaEvalCode_singleton_sandwich [DecidableEq k] (hF : IsFunctionField k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hne : goppaEvalCode hP hG ≠ ⊥) (hdeg : Divisor.degree G < Fintype.card ι) :
    (Fintype.card ι : ℤ) + 1 - genus k F ≤
        (Module.finrank k (goppaEvalCode hP hG) : ℤ) +
          (Set.hammingMinDist (goppaEvalCode hP hG : Set (ι → k)) : ℤ) ∧
      (Module.finrank k (goppaEvalCode hP hG) : ℤ) +
          (Set.hammingMinDist (goppaEvalCode hP hG : Set (ι → k)) : ℤ) ≤
        (Fintype.card ι : ℤ) + 1 :=
  ⟨card_add_one_sub_genus_le_finrank_add_hammingMinDist_goppaEvalCode hF hPinj hP hG hne hdeg,
    by exact_mod_cast TauCeti.finrank_add_hammingMinDist_le_card_add_one hne⟩
end DualityAndSingleton

/-! ### Rational Reed–Solomon MDS realization on `RatFunc k` and concrete witnesses -/

section ReedSolomonPlaces
variable {k ι : Type*} [Field k]
/-- Finite rational places `P_i = P_{X - a_i}` on `RatFunc k` attached to `a : ι → k`. -/
noncomputable def ratFuncReedSolomonPlace (a : ι → k) (i : ι) : Place k (RatFunc k) :=
  Place.adicOfIrreducible (irreducible_X_sub_C (a i))

/-- Definitional formula for `TauCeti.Divisor.ratFuncReedSolomonPlace`. -/
theorem ratFuncReedSolomonPlace_def (a : ι → k) (i : ι) :
    ratFuncReedSolomonPlace a i = Place.adicOfIrreducible (irreducible_X_sub_C (a i)) := (rfl)

/-- Every finite Reed–Solomon evaluation place `ratFuncReedSolomonPlace a i` has degree `1`. -/
@[simp, grind =]
theorem degree_ratFuncReedSolomonPlace (a : ι → k) (i : ι) :
    (ratFuncReedSolomonPlace a i).degree = 1 := Place.degree_adicOfIrreducible_X_sub_C (a i)

/-- Distinct evaluation points `a : ι → k` yield distinct finite rational places on `RatFunc k`. -/
theorem ratFuncReedSolomonPlace_injective {a : ι → k} (ha : Function.Injective a) :
    Function.Injective (ratFuncReedSolomonPlace a) :=
  Place.adicOfIrreducible_X_sub_C_injective.comp ha

/-- Every finite Reed–Solomon place `P_{X - a_i}` avoids the support of `m • P_∞`. -/
theorem coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace (a : ι → k) (m : ℤ) (i : ι) :
    (m • WeilDivisor.ofPoint (Place.infty k)).coeff (ratFuncReedSolomonPlace a i) = 0 := by
  rw [ratFuncReedSolomonPlace_def, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_of_ne (Place.adicOfIrreducible_ne_infty _), mul_zero]

/-- The **rational Reed–Solomon Goppa code** `C_L(P_a, m P_∞)` on `RatFunc k`. -/
noncomputable def ratFuncReedSolomonCode (a : ι → k) (m : ℕ) : LinearCode k ι :=
  goppaEvalCode (degree_ratFuncReedSolomonPlace a)
    (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace a (m : ℤ))

/-- Definitional formula for `TauCeti.Divisor.ratFuncReedSolomonCode`. -/
theorem ratFuncReedSolomonCode_def (a : ι → k) (m : ℕ) :
    ratFuncReedSolomonCode a m = goppaEvalCode (degree_ratFuncReedSolomonPlace a)
      (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace a (m : ℤ)) := (rfl)

/-- Membership in `ratFuncReedSolomonCode a m` is polynomial evaluation `(p.eval (a i))_{i : ι}`
for polynomials `p ∈ k[X]` of degree at most `m`. -/
theorem mem_ratFuncReedSolomonCode_iff (a : ι → k) (m : ℕ) {c : ι → k} :
    c ∈ ratFuncReedSolomonCode a m ↔
      ∃ p : k[X], p.degree ≤ (m : WithBot ℕ) ∧ (fun i ↦ p.eval (a i)) = c := by
  rw [ratFuncReedSolomonCode_def, mem_goppaEvalCode_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨p, hpdeg, hpf⟩ := mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mp f.property
    refine ⟨p, hpdeg, funext fun i ↦ ?_⟩; rw [goppaEvalLinearMap_apply]
    have hsub : (⟨f.val, mem_integers_of_mem_riemannRochSpace
        (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace a (m : ℤ) i) f.property⟩ :
        (ratFuncReedSolomonPlace a i).integers) =
        ⟨algebraMap k[X] (RatFunc k) p,
          (Place.adicOfIrreducible (irreducible_X_sub_C (a i))).algebraMap_polynomial_mem_integers
            (Place.X_mem_integers_adicOfIrreducible _) RatFunc.algebraMap_X.symm p⟩ :=
      Subtype.ext hpf.symm
    rw [hsub]
    exact (Place.evalAtRational_algebraMap_polynomial_adicOfIrreducible_X_sub_C (a i) p).symm
  · rintro ⟨p, hpdeg, rfl⟩
    refine ⟨⟨algebraMap k[X] (RatFunc k) p,
      mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mpr ⟨p, hpdeg, rfl⟩⟩, funext fun i ↦ ?_⟩
    exact Place.evalAtRational_algebraMap_polynomial_adicOfIrreducible_X_sub_C (a i) p
end ReedSolomonPlaces
section ReedSolomonMDS
variable {k ι : Type*} [Field k] [Fintype ι]
/-- **Dimension of the rational Reed–Solomon Goppa code**: for `a : ι → k` injective and
`m < Fintype.card ι`, `dim_k C_L(P_a, m P_∞) = m + 1`. -/
theorem finrank_ratFuncReedSolomonCode {a : ι → k} (ha : Function.Injective a) {m : ℕ}
    (hm : m < Fintype.card ι) : Module.finrank k (ratFuncReedSolomonCode a m) = m + 1 := by
  have hdeg : Divisor.degree ((m : ℤ) • WeilDivisor.ofPoint (Place.infty k)) < Fintype.card ι := by
    rw [degree_zsmul, degree_ofPoint, Place.degree_infty, Nat.cast_one, mul_one]; exact_mod_cast hm
  rw [ratFuncReedSolomonCode_def,
    finrank_goppaEvalCode_of_degree_lt (IsFunctionField.ratFunc k)
      (ratFuncReedSolomonPlace_injective ha) (degree_ratFuncReedSolomonPlace a) _ hdeg,
    dim_natCast_zsmul_ofPoint_infty]

/-- Whenever `m < Fintype.card ι` and `a : ι → k` is injective, `ratFuncReedSolomonCode a m ≠ ⊥`. -/
theorem ratFuncReedSolomonCode_ne_bot {a : ι → k} (ha : Function.Injective a) {m : ℕ}
    (hm : m < Fintype.card ι) : ratFuncReedSolomonCode a m ≠ ⊥ := by
  have hdim := finrank_ratFuncReedSolomonCode ha hm
  intro hbot; rw [hbot, finrank_bot] at hdim; omega

/-- **Exact minimum Hamming distance of the rational Reed–Solomon Goppa code**: for `a : ι → k`
injective and `m < Fintype.card ι`, `d(C_L(P_a, m P_∞)) = |ι| - m`. -/
theorem hammingMinDist_ratFuncReedSolomonCode [DecidableEq k] {a : ι → k}
    (ha : Function.Injective a) {m : ℕ} (hm : m < Fintype.card ι) :
    Set.hammingMinDist (ratFuncReedSolomonCode a m : Set (ι → k)) = Fintype.card ι - m := by
  have hne := ratFuncReedSolomonCode_ne_bot ha hm
  have hdim := finrank_ratFuncReedSolomonCode ha hm
  have hdeg : Divisor.degree ((m : ℤ) • WeilDivisor.ofPoint (Place.infty k)) = m := by
    rw [degree_zsmul, degree_ofPoint, Place.degree_infty, Nat.cast_one, mul_one]
  have hlow := card_add_one_sub_genus_le_finrank_add_hammingMinDist_goppaEvalCode
    (IsFunctionField.ratFunc k) (ratFuncReedSolomonPlace_injective ha)
    (degree_ratFuncReedSolomonPlace a)
    (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace a (m : ℤ))
    hne (by rw [hdeg]; exact_mod_cast hm)
  have hhigh := TauCeti.finrank_add_hammingMinDist_le_card_add_one hne
  rw [genus_ratFunc, Nat.cast_zero, sub_zero, ← ratFuncReedSolomonCode_def, hdim] at hlow
  rw [hdim] at hhigh; omega

/-- **MDS Singleton equality for the rational Reed–Solomon Goppa code**: for `a : ι → k` injective
and `m < Fintype.card ι`, `dim_k C + d(C) = |ι| + 1`. -/
theorem finrank_add_hammingMinDist_ratFuncReedSolomonCode [DecidableEq k] {a : ι → k}
    (ha : Function.Injective a) {m : ℕ} (hm : m < Fintype.card ι) :
    Module.finrank k (ratFuncReedSolomonCode a m) +
      Set.hammingMinDist (ratFuncReedSolomonCode a m : Set (ι → k)) = Fintype.card ι + 1 := by
  rw [finrank_ratFuncReedSolomonCode ha hm, hammingMinDist_ratFuncReedSolomonCode ha hm]; omega

/-- Every rational Reed–Solomon Goppa code `C_L(P_a, m P_∞)` with `m < Fintype.card ι` is MDS. -/
theorem isMDS_ratFuncReedSolomonCode [DecidableEq k] {a : ι → k}
    (ha : Function.Injective a) {m : ℕ} (hm : m < Fintype.card ι) :
    TauCeti.IsMDS (ratFuncReedSolomonCode a m) :=
  (TauCeti.isMDS_def _).mpr ⟨ratFuncReedSolomonCode_ne_bot ha hm,
    finrank_add_hammingMinDist_ratFuncReedSolomonCode ha hm⟩
end ReedSolomonMDS

/-! ### Concrete `[Nontrivial]` witnesses on `RatFunc ℚ` with `ι = Fin 4`, `m = 1` -/

section ConcreteWitness
attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial
/-- Concrete injective evaluation family `i ↦ (i : ℚ)` on `Fin 4`. -/
def ratReedSolomonPointsFin4 (i : Fin 4) : ℚ := (i : ℕ)

/-- Injectivity of the concrete evaluation family `ratReedSolomonPointsFin4` on `Fin 4`. -/
theorem ratReedSolomonPointsFin4_injective : Function.Injective ratReedSolomonPointsFin4 :=
  fun _ _ hij ↦ Fin.ext (Nat.cast_injective (R := ℚ) hij)

/-- Concrete `[4, 2, 3]` Reed–Solomon functional Goppa code on `RatFunc ℚ`. -/
noncomputable def ratReedSolomonEvalCodeFin4 : LinearCode ℚ (Fin 4) :=
  ratFuncReedSolomonCode ratReedSolomonPointsFin4 1

/-- Dual `[4, 2, 3]` differential Goppa code on `RatFunc ℚ` for `1 • P_∞`. -/
noncomputable def ratReedSolomonDiffCodeFin4 : LinearCode ℚ (Fin 4) :=
  goppaDiffCode (ratFuncReedSolomonPlace ratReedSolomonPointsFin4)
    ((1 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ))

/-- The concrete Reed–Solomon Goppa code on `RatFunc ℚ` (`ι = Fin 4`, `m = 1`) has dimension `2`. -/
theorem finrank_ratReedSolomonEvalCodeFin4 : Module.finrank ℚ ratReedSolomonEvalCodeFin4 = 2 :=
  finrank_ratFuncReedSolomonCode ratReedSolomonPointsFin4_injective (by decide)

/-- Concrete Reed–Solomon code `ratReedSolomonEvalCodeFin4` has minimum Hamming distance `3`. -/
theorem hammingMinDist_ratReedSolomonEvalCodeFin4 :
    Set.hammingMinDist (ratReedSolomonEvalCodeFin4 : Set (Fin 4 → ℚ)) = 3 :=
  hammingMinDist_ratFuncReedSolomonCode ratReedSolomonPointsFin4_injective (by decide)

/-- The concrete differential Goppa code on `RatFunc ℚ` (`ι = Fin 4`, `m = 1`) has dimension `2`. -/
theorem finrank_ratReedSolomonDiffCodeFin4 : Module.finrank ℚ ratReedSolomonDiffCodeFin4 = 2 := by
  have h := finrank_goppaDiffCode_of_nonspecial (IsFunctionField.ratFunc ℚ)
    isIntegrallyClosedIn_ratFunc
    (ratFuncReedSolomonPlace_injective ratReedSolomonPointsFin4_injective)
    (degree_ratFuncReedSolomonPlace ratReedSolomonPointsFin4)
    (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace ratReedSolomonPointsFin4 1)
    (by simp) (by simp)
  rw [genus_ratFunc, degree_zsmul, degree_ofPoint, Place.degree_infty, Fintype.card_fin] at h
  change (Module.finrank ℚ ratReedSolomonDiffCodeFin4 : ℤ) = _ at h; omega

/-- Both the concrete functional Goppa code and the concrete differential Goppa code on `RatFunc ℚ`
(`ι = Fin 4`, `m = 1`) are `[Nontrivial]` proper subspaces of `Fin 4 → ℚ` and exact Euclidean duals
of one another. -/
theorem nontrivial_ratReedSolomonEvalAndDiffCodeFin4 :
    Nontrivial ratReedSolomonEvalCodeFin4 ∧ Nontrivial ratReedSolomonDiffCodeFin4 ∧
      ratReedSolomonEvalCodeFin4 ≠ ⊤ ∧ ratReedSolomonDiffCodeFin4 ≠ ⊤ ∧
      ratReedSolomonDiffCodeFin4 = Submodule.euclideanDual ratReedSolomonEvalCodeFin4 := by
  have heval_dim := finrank_ratReedSolomonEvalCodeFin4
  have hdiff_dim := finrank_ratReedSolomonDiffCodeFin4
  refine ⟨Module.nontrivial_of_finrank_pos (R := ℚ) (by omega),
    Module.nontrivial_of_finrank_pos (R := ℚ) (by omega),
    fun htop ↦ by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at heval_dim
      omega,
    fun htop ↦ by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdiff_dim
      omega,
    goppaDiffCode_eq_euclideanDual_goppaEvalCode (IsFunctionField.ratFunc ℚ)
      isIntegrallyClosedIn_ratFunc
      (ratFuncReedSolomonPlace_injective ratReedSolomonPointsFin4_injective)
      (degree_ratFuncReedSolomonPlace ratReedSolomonPointsFin4)
      (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace ratReedSolomonPointsFin4 1)⟩
end ConcreteWitness
end TauCeti.Divisor
