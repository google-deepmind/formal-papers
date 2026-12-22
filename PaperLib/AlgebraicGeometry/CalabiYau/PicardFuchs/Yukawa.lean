module

public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.MirrorMap
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Yukawa Couplings, Gopakumar–Vafa Möbius Integrality, and the Candelas Mirror Match

A-model instanton prepotentials `F_inst(N)`, Yukawa coupling power series
`Y(κ, N) = κ + θ³(F_inst(N))`, the `A`-linear Möbius equivalence `gopakumarVafaLinearEquiv` between
genus-`0` Gopakumar–Vafa BPS counts and Gromov–Witten invariants, the formal Lambert
multiple-cover formula, and the Candelas–de la Ossa–Green–Parkes mirror Yukawa match for the Dwork
quintic threefold recovering `n₁ = 2875` lines and `n₂ = 609250` conics.

## Main declarations

- `AlgebraicGeometry.instantonPrepotential`, `AlgebraicGeometry.yukawaSeries`,
  `AlgebraicGeometry.gopakumarVafaToGW`, `AlgebraicGeometry.gwToGopakumarVafa`,
  `AlgebraicGeometry.gopakumarVafaLinearEquiv`,
  `AlgebraicGeometry.gopakumarVafaLinearEquiv_toLinearMap_ne_id`,
  `AlgebraicGeometry.gopakumarVafaToGW_ne_id`,
  `AlgebraicGeometry.coeff_yukawaSeries_gopakumarVafaToGW`,
  `AlgebraicGeometry.coeff_yukawaSeries_gopakumarVafaToGW_eq_lambert`,
  `AlgebraicGeometry.mem_intRange_coeff_yukawaSeries_gopakumarVafaToGW`.
- `AlgebraicGeometry.quinticBYukawa`, `AlgebraicGeometry.quinticMirrorInv`,
  `AlgebraicGeometry.quinticMirrorYukawa`, `AlgebraicGeometry.quinticGromovWittenSeq`,
  `AlgebraicGeometry.quinticGopakumarVafaSeq`,
  `AlgebraicGeometry.quinticGopakumarVafaSeq_one`,
  `AlgebraicGeometry.quinticGopakumarVafaSeq_two`.

## References

* You-Cheng Chou, Y. -P. Lee, *Quantum K-invariants and Gopakumar-Vafa invariants II. Calabi-Yau
  threefolds at genus zero*, arXiv:2305.08480 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped PowerSeries

namespace AlgebraicGeometry

/-! ### 1. Instanton prepotential, Yukawa coupling, and Gopakumar–Vafa Möbius bijection -/

section YukawaAndGopakumarVafa

/-- Pointwise additive group structure on sequences `{f : ℕ → A // f 0 = 0}` vanishing at `0`. -/
scoped instance instAddCommGroupZeroAtZero (A : Type*) [CommRing A] :
    AddCommGroup {f : ℕ → A // f 0 = 0} where
  zero := ⟨0, rfl⟩
  add f g := ⟨f.val + g.val, by simp [f.property, g.property]⟩
  neg f := ⟨-f.val, by simp [f.property]⟩
  sub f g := ⟨f.val - g.val, by simp [f.property, g.property]⟩
  nsmul n f := ⟨n • f.val, by simp [f.property]⟩
  zsmul z f := ⟨z • f.val, by simp [f.property]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_smul _ _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul _ _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Pointwise `A`-module structure on sequences `{f : ℕ → A // f 0 = 0}` vanishing at `0`. -/
scoped instance instModuleZeroAtZero (A : Type*) [CommRing A] :
    Module A {f : ℕ → A // f 0 = 0} where
  smul c f := ⟨c • f.val, by simp [f.property]⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul _ _)

/-- Coercion of the zero element of `{f : ℕ → A // f 0 = 0}` to `ℕ → A`. -/
@[scoped simp]
theorem coe_zero_zeroAtZero (A : Type*) [CommRing A] :
    ((0 : {f : ℕ → A // f 0 = 0}) : ℕ → A) = 0 := rfl

/-- Coercion of a sum in `{f : ℕ → A // f 0 = 0}` to `ℕ → A`. -/
@[scoped simp]
theorem coe_add_zeroAtZero {A : Type*} [CommRing A] (f g : {f : ℕ → A // f 0 = 0}) :
    ((f + g : {f : ℕ → A // f 0 = 0}) : ℕ → A) = f.val + g.val := rfl

/-- Coercion of a scalar multiple in `{f : ℕ → A // f 0 = 0}` to `ℕ → A`. -/
@[scoped simp]
theorem coe_smul_zeroAtZero {A : Type*} [CommRing A] (c : A) (f : {f : ℕ → A // f 0 = 0}) :
    ((c • f : {f : ℕ → A // f 0 = 0}) : ℕ → A) = c • f.val := rfl

/-- The A-model instanton prepotential formal power series `F_inst(N) = ∑_{d ≥ 1} N_d q^d ∈ A⟦X⟧`
associated to an instanton sequence `N : ℕ → A` over a commutative ring `A`. -/
def instantonPrepotential {A : Type*} [CommRing A] (N : ℕ → A) : A⟦X⟧ :=
  PowerSeries.mk fun d ↦ if d = 0 then 0 else N d

/-- Definitional power-series construction of `instantonPrepotential`. -/
theorem instantonPrepotential_def {A : Type*} [CommRing A] (N : ℕ → A) :
    instantonPrepotential N = PowerSeries.mk fun d ↦ if d = 0 then 0 else N d := rfl

/-- The instanton prepotential has constant term `0`. -/
@[simp, grind =]
theorem constantCoeff_instantonPrepotential {A : Type*} [CommRing A] (N : ℕ → A) :
    (instantonPrepotential N).constantCoeff = 0 := by simp [instantonPrepotential]

/-- The degree-`0` coefficient of `instantonPrepotential N` vanishes. -/
@[simp, grind =]
theorem coeff_zero_instantonPrepotential {A : Type*} [CommRing A] (N : ℕ → A) :
    (instantonPrepotential N).coeff 0 = 0 := by simp [instantonPrepotential]

/-- For every `d ≠ 0`, the degree-`d` coefficient of `instantonPrepotential N` is `N d`. -/
@[simp, grind =]
theorem coeff_instantonPrepotential_of_ne_zero {A : Type*} [CommRing A] (N : ℕ → A) {d : ℕ}
    (hd : d ≠ 0) :
    (instantonPrepotential N).coeff d = N d := by
  simp [instantonPrepotential, hd]

/-- The A-model Yukawa coupling formal power series
`Y(κ, N) = κ + θ³(F_inst(N)) = κ + ∑_{d ≥ 1} d³ N_d q^d ∈ A⟦X⟧`. -/
noncomputable def yukawaSeries {A : Type*} [CommRing A] (κ : A) (N : ℕ → A) : A⟦X⟧ :=
  PowerSeries.C κ + (PowerSeries.eulerTheta A ^ 3) (instantonPrepotential N)

/-- Definitional formula `yukawaSeries κ N = C κ + θ³(instantonPrepotential N)`. -/
theorem yukawaSeries_def {A : Type*} [CommRing A] (κ : A) (N : ℕ → A) :
    yukawaSeries κ N =
      PowerSeries.C κ + (PowerSeries.eulerTheta A ^ 3) (instantonPrepotential N) :=
  rfl

/-- The constant term of `yukawaSeries κ N` is the classical triple-intersection scalar `κ`. -/
@[simp, grind =]
theorem constantCoeff_yukawaSeries {A : Type*} [CommRing A] (κ : A) (N : ℕ → A) :
    (yukawaSeries κ N).constantCoeff = κ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, yukawaSeries, map_add]
  simp

/-- The degree-`0` coefficient of `yukawaSeries κ N` is `κ`. -/
@[simp, grind =]
theorem coeff_zero_yukawaSeries {A : Type*} [CommRing A] (κ : A) (N : ℕ → A) :
    (yukawaSeries κ N).coeff 0 = κ := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_yukawaSeries]

/-- For every `d ≠ 0`, the degree-`d` coefficient of `yukawaSeries κ N` is `d³ • N d`. -/
@[simp, grind =]
theorem coeff_yukawaSeries_of_ne_zero {A : Type*} [CommRing A] (κ : A) (N : ℕ → A) {d : ℕ}
    (hd : d ≠ 0) :
    (yukawaSeries κ N).coeff d = (d ^ 3) • N d := by
  rw [yukawaSeries, map_add, PowerSeries.coeff_C, ite_eq_right hd, zero_add,
    PowerSeries.coeff_pow_eulerTheta, coeff_instantonPrepotential_of_ne_zero N hd]

/-- The Gopakumar–Vafa multiple-cover transform `GV(n)_d = ∑_{k ∣ d} k⁻³ n_{d/k}` sending genus-`0`
BPS curve counts `n : ℕ → A` to Gromov–Witten invariants over a commutative `ℚ`-algebra `A`
(taking value `0` at `d = 0` since `Nat.divisors 0 = ∅`). -/
def gopakumarVafaToGW {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ → A) (d : ℕ) : A :=
  ∑ k ∈ d.divisors, algebraMap ℚ A (1 / (k : ℚ) ^ 3) * n (d / k)

/-- Definitional divisor-sum formula for `gopakumarVafaToGW`. -/
theorem gopakumarVafaToGW_def {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ → A) (d : ℕ) :
    gopakumarVafaToGW n d = ∑ k ∈ d.divisors, algebraMap ℚ A (1 / (k : ℚ) ^ 3) * n (d / k) := rfl

/-- The Gopakumar–Vafa multiple-cover transform vanishes at degree `0`. -/
@[simp, grind =]
theorem gopakumarVafaToGW_zero {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ → A) :
    gopakumarVafaToGW n 0 = 0 := by simp [gopakumarVafaToGW]

/-- The inverse Möbius Gopakumar–Vafa transform `GV⁻¹(N)_d = ∑_{k ∣ d} (μ(k) / k³) N_{d/k}` over a
commutative `ℚ`-algebra `A` (taking value `0` at `d = 0` since `Nat.divisors 0 = ∅`). -/
def gwToGopakumarVafa {A : Type*} [CommRing A] [Algebra ℚ A] (N : ℕ → A) (d : ℕ) : A :=
  ∑ k ∈ d.divisors,
    algebraMap ℚ A ((ArithmeticFunction.moebius k : ℚ) / (k : ℚ) ^ 3) * N (d / k)

/-- Definitional Möbius divisor-sum formula for `gwToGopakumarVafa`. -/
theorem gwToGopakumarVafa_def {A : Type*} [CommRing A] [Algebra ℚ A] (N : ℕ → A) (d : ℕ) :
    gwToGopakumarVafa N d =
      ∑ k ∈ d.divisors,
        algebraMap ℚ A ((ArithmeticFunction.moebius k : ℚ) / (k : ℚ) ^ 3) * N (d / k) :=
  rfl

/-- The inverse Möbius Gopakumar–Vafa transform vanishes at degree `0`. -/
@[simp, grind =]
theorem gwToGopakumarVafa_zero {A : Type*} [CommRing A] [Algebra ℚ A] (N : ℕ → A) :
    gwToGopakumarVafa N 0 = 0 := by simp [gwToGopakumarVafa]

/-- Arithmetic function `k ↦ k⁻³` for `k ≥ 1` in the Dirichlet ring `ArithmeticFunction ℚ`. -/
private def invCubeArith : ArithmeticFunction ℚ :=
  ⟨fun k ↦ if k = 0 then 0 else 1 / (k : ℚ) ^ 3, rfl⟩

/-- Möbius-twisted arithmetic function `k ↦ μ(k) k⁻³` in `ArithmeticFunction ℚ`. -/
private def moebiusInvCubeArith : ArithmeticFunction ℚ :=
  ⟨fun k ↦ if k = 0 then 0 else (ArithmeticFunction.moebius k : ℚ) / (k : ℚ) ^ 3, rfl⟩

private lemma moebiusInvCubeArith_mul_invCubeArith :
    moebiusInvCubeArith * invCubeArith = 1 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ m.divisorsAntidiagonal,
        moebiusInvCubeArith x.1 * invCubeArith x.2 =
          (1 / (m : ℚ) ^ 3) * (ArithmeticFunction.moebius x.1 : ℚ) := by
      intro x hx
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hm0⟩
      have hx1 : x.1 ≠ 0 := left_ne_zero_of_mul (hprod ▸ hm0)
      have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (hprod ▸ hm0)
      simp only [moebiusInvCubeArith, invCubeArith, ArithmeticFunction.coe_mk, hx1, hx2,
        ↓reduceIte, ← hprod]
      push_cast
      have hx1q : (x.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx1
      have hx2q : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx2
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hmoeb : (∑ x ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ)) =
        ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℚ)) m) := by
      rw [ArithmeticFunction.coe_mul_zeta_apply,
        Nat.sum_divisorsAntidiagonal (fun a _ ↦ (ArithmeticFunction.moebius a : ℚ))]
      simp
    rw [hmoeb, ArithmeticFunction.coe_moebius_mul_coe_zeta]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · simp [ArithmeticFunction.one_apply_ne hm1]

private lemma invCubeArith_mul_moebiusInvCubeArith :
    invCubeArith * moebiusInvCubeArith = 1 := by rw [mul_comm, moebiusInvCubeArith_mul_invCubeArith]

private def seqToArith {A : Type*} [CommRing A] (f : ℕ → A) : ArithmeticFunction A :=
  ⟨fun d ↦ if d = 0 then 0 else f d, rfl⟩

private lemma seqToArith_apply {A : Type*} [CommRing A] {f : ℕ → A} (hf : f 0 = 0) (m : ℕ) :
    seqToArith f m = f m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [seqToArith, hf]
  · simp [seqToArith, hm]

private lemma divisorConv_eq_smul {A : Type*} [CommRing A] [Algebra ℚ A]
    (α : ArithmeticFunction ℚ) {f : ℕ → A} (hf : f 0 = 0) (d : ℕ) :
    (∑ k ∈ d.divisors, algebraMap ℚ A (α k) * f (d / k)) = (α • seqToArith f) d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [ArithmeticFunction.smul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b ↦ α a • seqToArith f b)]
    simp [Algebra.smul_def, seqToArith_apply hf]

private lemma gopakumarVafaToGW_eq_smul {A : Type*} [CommRing A] [Algebra ℚ A]
    {n : ℕ → A} (hn : n 0 = 0) (d : ℕ) :
    gopakumarVafaToGW n d = (invCubeArith • seqToArith n) d := by
  rw [← divisorConv_eq_smul invCubeArith hn d, gopakumarVafaToGW]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [invCubeArith, (Nat.pos_of_mem_divisors hk).ne']

private lemma gwToGopakumarVafa_eq_smul {A : Type*} [CommRing A] [Algebra ℚ A]
    {N : ℕ → A} (hN : N 0 = 0) (d : ℕ) :
    gwToGopakumarVafa N d = (moebiusInvCubeArith • seqToArith N) d := by
  rw [← divisorConv_eq_smul moebiusInvCubeArith hN d, gwToGopakumarVafa]
  exact Finset.sum_congr rfl fun k hk ↦ by
    simp [moebiusInvCubeArith, (Nat.pos_of_mem_divisors hk).ne']

/-- Möbius inversion for Gopakumar–Vafa invariants: `GV⁻¹(GV(n)) = n` for every sequence
`n : ℕ → A` with `n 0 = 0`. -/
theorem gwToGopakumarVafa_gopakumarVafaToGW {A : Type*} [CommRing A] [Algebra ℚ A]
    {n : ℕ → A} (hn : n 0 = 0) :
    gwToGopakumarVafa (gopakumarVafaToGW n) = n := by
  have hseq_eq : seqToArith (gopakumarVafaToGW n) = invCubeArith • seqToArith n := by
    ext d; rw [seqToArith_apply (gopakumarVafaToGW_zero n), gopakumarVafaToGW_eq_smul hn]
  ext d
  rw [gwToGopakumarVafa_eq_smul (gopakumarVafaToGW_zero n), hseq_eq, ← mul_smul,
    moebiusInvCubeArith_mul_invCubeArith, one_smul, seqToArith_apply hn]

/-- Forward reconstruction from Gopakumar–Vafa invariants: `GV(GV⁻¹(N)) = N` for every sequence
`N : ℕ → A` with `N 0 = 0`. -/
theorem gopakumarVafaToGW_gwToGopakumarVafa {A : Type*} [CommRing A] [Algebra ℚ A]
    {N : ℕ → A} (hN : N 0 = 0) :
    gopakumarVafaToGW (gwToGopakumarVafa N) = N := by
  have hseq_eq : seqToArith (gwToGopakumarVafa N) = moebiusInvCubeArith • seqToArith N := by
    ext d; rw [seqToArith_apply (gwToGopakumarVafa_zero N), gwToGopakumarVafa_eq_smul hN]
  ext d
  rw [gopakumarVafaToGW_eq_smul (gwToGopakumarVafa_zero N), hseq_eq, ← mul_smul,
    invCubeArith_mul_moebiusInvCubeArith, one_smul, seqToArith_apply hN]

/-- The `A`-linear automorphism between BPS Gopakumar–Vafa sequences and Gromov–Witten instanton
sequences vanishing at `0` over any commutative `ℚ`-algebra `A`. -/
noncomputable def gopakumarVafaLinearEquiv (A : Type*) [CommRing A] [Algebra ℚ A] :
    {f : ℕ → A // f 0 = 0} ≃ₗ[A] {f : ℕ → A // f 0 = 0} where
  toFun f := ⟨gopakumarVafaToGW f.val, gopakumarVafaToGW_zero f.val⟩
  invFun g := ⟨gwToGopakumarVafa g.val, gwToGopakumarVafa_zero g.val⟩
  map_add' f g := Subtype.ext <| funext fun d ↦ by
    simp [gopakumarVafaToGW, mul_add, Finset.sum_add_distrib]
  map_smul' c f := Subtype.ext <| funext fun d ↦ by
    simp only [RingHom.id_apply, coe_smul_zeroAtZero, Pi.smul_apply, smul_eq_mul,
      gopakumarVafaToGW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  left_inv f := Subtype.ext (gwToGopakumarVafa_gopakumarVafaToGW f.property)
  right_inv g := Subtype.ext (gopakumarVafaToGW_gwToGopakumarVafa g.property)

/-- Pointwise evaluation of `gopakumarVafaLinearEquiv A` as `gopakumarVafaToGW`. -/
@[simp, grind =]
theorem gopakumarVafaLinearEquiv_apply {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : {f : ℕ → A // f 0 = 0}) (d : ℕ) :
    (gopakumarVafaLinearEquiv A f).val d = gopakumarVafaToGW f.val d :=
  rfl

/-- Pointwise evaluation of `(gopakumarVafaLinearEquiv A).symm` as `gwToGopakumarVafa`. -/
@[simp, grind =]
theorem gopakumarVafaLinearEquiv_symm_apply {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : {f : ℕ → A // f 0 = 0}) (d : ℕ) :
    ((gopakumarVafaLinearEquiv A).symm g).val d = gwToGopakumarVafa g.val d :=
  rfl

/-- Non-triviality witness for `gopakumarVafaLinearEquiv`: over any nontrivial commutative
`ℚ`-algebra `A`, its underlying `A`-linear endomorphism is not `LinearMap.id`, since on the
degree-`1` indicator `δ₁` its degree-`2` entry is `1 / 8 ≠ 0 = δ₁(2)`. -/
theorem gopakumarVafaLinearEquiv_toLinearMap_ne_id (A : Type*) [CommRing A] [Algebra ℚ A]
    [Nontrivial A] :
    (gopakumarVafaLinearEquiv A).toLinearMap ≠ LinearMap.id := by
  intro h
  let f : {f : ℕ → A // f 0 = 0} := ⟨fun n ↦ if n = 1 then 1 else 0, by simp⟩
  have h2 : gopakumarVafaToGW f.val 2 = f.val 2 := by
    have hf := congrArg (fun g : {f : ℕ → A // f 0 = 0} ↦ g.val 2) (DFunLike.congr_fun h f)
    simpa using hf
  have hdiv : (2 : ℕ).divisors = ({1, 2} : Finset ℕ) := by decide
  rw [gopakumarVafaToGW_def, hdiv, Finset.sum_insert (by decide), Finset.sum_singleton] at h2
  simp only [f, Nat.div_one, Nat.div_self (by decide : 0 < 2), OfNat.ofNat_ne_one, ↓reduceIte,
    mul_zero, zero_add, mul_one] at h2
  norm_num at h2

/-- Non-triviality witness for `gopakumarVafaToGW`: over any nontrivial commutative `ℚ`-algebra
`A`, the Gopakumar–Vafa multiple-cover transform is not the identity map on sequences `ℕ → A`. -/
theorem gopakumarVafaToGW_ne_id (A : Type*) [CommRing A] [Algebra ℚ A] [Nontrivial A] :
    gopakumarVafaToGW (A := A) ≠ id := fun h ↦
  gopakumarVafaLinearEquiv_toLinearMap_ne_id A <|
    LinearMap.ext fun f ↦ Subtype.ext (congrFun h f.val)

/-- Divisor-sum multiple-cover identity `d³ GV(n)_d = ∑_{r ∣ d} r³ n_r` over any commutative
`ℚ`-algebra `A`. -/
theorem nsmul_pow_three_gopakumarVafaToGW {A : Type*} [CommRing A] [Algebra ℚ A]
    (n : ℕ → A) (d : ℕ) :
    (d ^ 3) • gopakumarVafaToGW n d = ∑ r ∈ d.divisors, (r ^ 3) • n r := by
  simp only [gopakumarVafaToGW, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ d / k) ?_ ?_ ?_ ?_
  · intro k hk
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk),
      (Nat.mem_divisors.mp hk).2⟩
  · intro k₁ hk₁ k₂ hk₂ h
    have hd1 := Nat.dvd_of_mem_divisors hk₁
    have hd2 := Nat.dvd_of_mem_divisors hk₂
    have hd0 := (Nat.mem_divisors.mp hk₁).2
    rw [← Nat.div_div_self hd1 hd0, h, Nat.div_div_self hd2 hd0]
  · intro r hr
    refine ⟨d / r, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr),
      (Nat.mem_divisors.mp hr).2⟩, ?_⟩
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hr) (Nat.mem_divisors.mp hr).2
  · intro k hk
    have hkd : k * (d / k) = d := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hk).ne'
    have hrat : ((d ^ 3 : ℕ) : ℚ) * (1 / (k : ℚ) ^ 3) = (((d / k) ^ 3 : ℕ) : ℚ) := by
      nth_rw 1 [← hkd]
      push_cast
      field_simp
    have halg := congrArg (algebraMap ℚ A) hrat
    simp only [map_mul, map_natCast] at halg
    rw [← mul_assoc, halg]

/-- Yukawa divisor-sum formula: for `d ≥ 1`, `[q^d](Y(κ, GV(n))) = ∑_{r ∣ d} r³ n_r`. -/
theorem coeff_yukawaSeries_gopakumarVafaToGW {A : Type*} [CommRing A] [Algebra ℚ A]
    (κ : A) (n : ℕ → A) {d : ℕ} (hd : 1 ≤ d) :
    (yukawaSeries κ (gopakumarVafaToGW n)).coeff d = ∑ r ∈ d.divisors, (r ^ 3) • n r := by
  rw [coeff_yukawaSeries_of_ne_zero κ _ (by omega), nsmul_pow_three_gopakumarVafaToGW]

/-- Integrality of Yukawa instanton coefficients: if every BPS invariant `n r` (`r ≥ 1`) lies in
the image of `ℤ →+* A`, then `d³ GV(n)_d` lies in the image of `ℤ →+* A` for every `d ≥ 1`. -/
theorem mem_intRange_coeff_yukawaSeries_gopakumarVafaToGW {A : Type*} [CommRing A] [Algebra ℚ A]
    (κ : A) {n : ℕ → A} (hn : ∀ r ≥ 1, n r ∈ (Int.castRingHom A).range) {d : ℕ} (hd : 1 ≤ d) :
    (yukawaSeries κ (gopakumarVafaToGW n)).coeff d ∈ (Int.castRingHom A).range := by
  rw [coeff_yukawaSeries_gopakumarVafaToGW κ n hd]
  refine Subring.sum_mem _ fun r hr ↦ ?_
  have hr1 : 1 ≤ r := Nat.pos_of_mem_divisors hr
  rw [nsmul_eq_mul]
  exact Subring.mul_mem _ ⟨(r ^ 3 : ℕ), by simp⟩ (hn r hr1)

/-- Coefficient expansion of the multiple-cover Lambert kernel `X^r / (1 - X^r) = ∑_{m ≥ 1} X^{mr}`
for `r ≥ 1`. -/
theorem coeff_X_pow_mul_invOfUnit_one_sub_X_pow {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (d : ℕ) :
    PowerSeries.coeff d
        ((PowerSeries.X : R⟦X⟧) ^ r *
          PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ r) 1) =
      if d ≠ 0 ∧ r ∣ d then 1 else 0 := by
  classical
  have h1 : (1 - (PowerSeries.X : R⟦X⟧) ^ r).constantCoeff = 1 := by simp [show r ≠ 0 by omega]
  let h : R⟦X⟧ := PowerSeries.mk fun n ↦ if n ≠ 0 ∧ r ∣ n then (1 : R) else 0
  have hshift : ∀ n, PowerSeries.coeff n ((PowerSeries.X : R⟦X⟧) ^ r * (1 + h)) =
      PowerSeries.coeff n h := by
    intro n
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hle : r ≤ n
    · have hn0 : n ≠ 0 := by omega
      have hdvd_iff : r ∣ n - r ↔ r ∣ n :=
        ⟨fun hd ↦ by simpa [Nat.sub_add_cancel hle] using Nat.dvd_add hd (dvd_refl r),
         fun hd ↦ Nat.dvd_sub hd (dvd_refl r)⟩
      rcases eq_or_ne (n - r) 0 with hnr0 | hnr0
      · have hnr : n = r := by omega
        simp [h, hnr, show r ≠ 0 by omega]
      · simp [h, hle, hn0, hnr0, hdvd_iff, PowerSeries.coeff_one]
    · have hnot : ¬ (n ≠ 0 ∧ r ∣ n) := fun ⟨hn0, hdvd⟩ ↦
        hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
      simp [h, hle, hnot]
  have hmul : (1 - (PowerSeries.X : R⟦X⟧) ^ r) * (1 + h) = 1 := by
    ext n; rw [sub_mul, one_mul, map_sub, map_add, hshift]; ring
  have heq : (PowerSeries.X : R⟦X⟧) ^ r *
      PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ r) 1 = h := by
    have hinv : PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ r) 1 = 1 + h := by
      calc
        PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ r) 1
          = PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ r) 1 *
              ((1 - (PowerSeries.X : R⟦X⟧) ^ r) * (1 + h)) := by rw [hmul, mul_one]
        _ = 1 + h := by rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 h1, one_mul]
    rw [hinv]; ext n; exact hshift n
  rw [heq]; simp [h]

/-- Formal Lambert-series multiple-cover formula: for every `d ≥ 1`, `[q^d](Y(κ, GV(n)))` equals
the `d`-th coefficient of `κ + ∑_{r=1}^d r³ n_r · X^r / (1 - X^r)`. -/
theorem coeff_yukawaSeries_gopakumarVafaToGW_eq_lambert {A : Type*} [CommRing A] [Algebra ℚ A]
    (κ : A) (n : ℕ → A) {d : ℕ} (hd : 1 ≤ d) :
    (yukawaSeries κ (gopakumarVafaToGW n)).coeff d =
      PowerSeries.coeff d
        (PowerSeries.C κ +
          ∑ r ∈ Finset.Icc 1 d,
            (r ^ 3) • n r •
              ((PowerSeries.X : A⟦X⟧) ^ r *
                PowerSeries.invOfUnit (1 - (PowerSeries.X : A⟦X⟧) ^ r) 1)) := by
  classical
  have hd0 : d ≠ 0 := by omega
  rw [coeff_yukawaSeries_gopakumarVafaToGW κ n hd, map_add, PowerSeries.coeff_C,
    ite_eq_right hd0, zero_add, map_sum]
  have hterm : ∀ r ∈ Finset.Icc 1 d,
      PowerSeries.coeff d
          ((r ^ 3) • n r •
            ((PowerSeries.X : A⟦X⟧) ^ r *
              PowerSeries.invOfUnit (1 - (PowerSeries.X : A⟦X⟧) ^ r) 1)) =
        if r ∣ d then (r ^ 3) • n r else 0 := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [map_nsmul, LinearMap.map_smul, coeff_X_pow_mul_invOfUnit_one_sub_X_pow hr1 d]
    by_cases hdvd : r ∣ d <;> simp [hd0, hdvd]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext r
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hrd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hrd (by omega),
    Nat.le_of_dvd (by omega) hrd⟩, hrd⟩, fun ⟨_, hrd⟩ ↦ ⟨hrd, hd0⟩⟩

end YukawaAndGopakumarVafa

/-! ### 2. Candelas–de la Ossa–Green–Parkes mirror Yukawa match for the quintic -/

section CandelasMirrorMatch

/-- Normalized B-model Griffiths–Yukawa coupling of the Dwork mirror quintic in coordinate `X = z`:
`Y_B(z) = 5 / ((1 - 3125 z) · ϖ₀(z)² · (1 + θ(g₁ / ϖ₀)(z))³) ∈ ℚ⟦X⟧`. -/
noncomputable def quinticBYukawa : ℚ⟦X⟧ := (5 : ℚ) • PowerSeries.invOfUnit
    ((1 - 3125 * PowerSeries.X) * quinticPeriodSeries ℚ ^ 2 *
      (1 + PowerSeries.eulerTheta ℚ quinticMirrorRatio) ^ 3) 1

/-- Definitional formula for `quinticBYukawa`. -/
theorem quinticBYukawa_def :
    quinticBYukawa =
      (5 : ℚ) • PowerSeries.invOfUnit
        ((1 - 3125 * PowerSeries.X) * quinticPeriodSeries ℚ ^ 2 *
          (1 + PowerSeries.eulerTheta ℚ quinticMirrorRatio) ^ 3) 1 :=
  rfl

/-- The linear coefficient `[z¹](q_mir) = 1` of the canonical mirror map is a unit in `ℚ`. -/
theorem isUnit_coeff_one_quinticMirrorCoord :
    IsUnit (quinticMirrorCoord.coeff 1) := by
  rw [coeff_one_quinticMirrorCoord]
  exact isUnit_one

/-- Compositional inverse `z_mir(q) = q - 770 q² + ⋯ ∈ ℚ⟦X⟧` of `quinticMirrorCoord`. -/
noncomputable def quinticMirrorInv : ℚ⟦X⟧ :=
  quinticMirrorCoord.substInvOfIsUnit isUnit_coeff_one_quinticMirrorCoord

/-- Definitional formula for `quinticMirrorInv`. -/
theorem quinticMirrorInv_def :
    quinticMirrorInv = quinticMirrorCoord.substInvOfIsUnit isUnit_coeff_one_quinticMirrorCoord :=
  rfl

/-- The inverse mirror coordinate `z_mir(q)` has constant term `0`. -/
@[simp, grind =]
theorem constantCoeff_quinticMirrorInv : quinticMirrorInv.constantCoeff = 0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit _ _

/-- Right-inverse substitution identity `q_mir(z_mir(q)) = q`. -/
@[simp]
theorem subst_quinticMirrorInv_right :
    quinticMirrorCoord.subst quinticMirrorInv = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_right _ constantCoeff_quinticMirrorCoord _

/-- Left-inverse substitution identity `z_mir(q_mir(z)) = z`. -/
@[simp]
theorem subst_quinticMirrorInv_left :
    quinticMirrorInv.subst quinticMirrorCoord = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_left _ constantCoeff_quinticMirrorCoord _

/-- Degree-`0` coefficient `[q⁰](z_mir) = 0`. -/
@[simp, grind =]
theorem coeff_zero_quinticMirrorInv : quinticMirrorInv.coeff 0 = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_quinticMirrorInv]

/-- Degree-`1` coefficient `[q¹](z_mir) = 1`. -/
@[simp, grind =]
theorem coeff_one_quinticMirrorInv : quinticMirrorInv.coeff 1 = 1 := by
  obtain ⟨_, hs1, _⟩ :=
    coeff_subst_of_constantCoeff_zero (f := quinticMirrorCoord) constantCoeff_quinticMirrorInv
  have hx1 := congrArg (PowerSeries.coeff 1) subst_quinticMirrorInv_right
  rw [hs1, coeff_one_quinticMirrorCoord, one_mul, PowerSeries.coeff_X] at hx1
  simpa using hx1

/-- Degree-`2` coefficient `[q²](z_mir) = -770`. -/
@[simp, grind =]
theorem coeff_two_quinticMirrorInv : quinticMirrorInv.coeff 2 = -770 := by
  obtain ⟨_, _, hs2⟩ :=
    coeff_subst_of_constantCoeff_zero (f := quinticMirrorCoord) constantCoeff_quinticMirrorInv
  have hx2 := congrArg (PowerSeries.coeff 2) subst_quinticMirrorInv_right
  rw [hs2, coeff_one_quinticMirrorCoord, coeff_two_quinticMirrorCoord,
    coeff_one_quinticMirrorInv, PowerSeries.coeff_X] at hx2
  simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hx2
  linarith

/-- Leading B-model Yukawa coefficients `[z⁰, z¹, z²](Y_B) = (5, 2875, 7090625)`. -/
theorem coeff_quinticBYukawa_initial :
    quinticBYukawa.coeff 0 = 5 ∧
    quinticBYukawa.coeff 1 = 2875 ∧
    quinticBYukawa.coeff 2 = 7090625 := by
  set D : ℚ⟦X⟧ := (1 - 3125 * PowerSeries.X) * quinticPeriodSeries ℚ ^ 2 *
    (1 + PowerSeries.eulerTheta ℚ quinticMirrorRatio) ^ 3
  have hD0 : D.constantCoeff = 1 := by simp [D]
  have hmul : PowerSeries.invOfUnit D 1 * D = 1 := PowerSeries.invOfUnit_mul D 1 hD0
  set A : ℚ⟦X⟧ := 1 - 3125 * PowerSeries.X
  set B : ℚ⟦X⟧ := quinticPeriodSeries ℚ
  set J : ℚ⟦X⟧ := 1 + PowerSeries.eulerTheta ℚ quinticMirrorRatio
  have hA : A.coeff 0 = 1 ∧ A.coeff 1 = -3125 ∧ A.coeff 2 = 0 :=
    ⟨by simp [A], by simp [A, PowerSeries.coeff_X], by simp [A, PowerSeries.coeff_X]⟩
  have hB : B.coeff 0 = 1 ∧ B.coeff 1 = 120 ∧ B.coeff 2 = 113400 :=
    ⟨by simp [B], by simp [B], by simp [B]⟩
  have hJ : J.coeff 0 = 1 ∧ J.coeff 1 = 770 ∧ J.coeff 2 = 1435650 :=
    ⟨by simp [J], by simp [J], by simp [J]; norm_num⟩
  have hB2 := coeff_mul_three B B
  have hJ2 := coeff_mul_three J J
  have hJ3 := coeff_mul_three (J * J) J
  have hAB2 := coeff_mul_three A (B * B)
  have hDc := coeff_mul_three (A * (B * B)) ((J * J) * J)
  have hD_eq : D = (A * (B * B)) * ((J * J) * J) := by dsimp only [D, A, B, J]; ring
  rw [← hD_eq] at hDc
  simp only [hB.1, hB.2.1, hB.2.2, hJ.1, hJ.2.1, hJ.2.2] at hB2 hJ2
  simp only [hJ2.1, hJ2.2.1, hJ2.2.2, hJ.1, hJ.2.1, hJ.2.2] at hJ3
  simp only [hA.1, hA.2.1, hA.2.2, hB2.1, hB2.2.1, hB2.2.2] at hAB2
  simp only [hAB2.1, hAB2.2.1, hAB2.2.2, hJ3.1, hJ3.2.1, hJ3.2.2] at hDc
  obtain ⟨hi0, hi1, hi2⟩ := coeff_of_mul_eq hmul hD0
  simp only [PowerSeries.coeff_one, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
    hDc.2.1, hDc.2.2] at hi0 hi1 hi2
  rw [hi0] at hi1; rw [hi0, hi1] at hi2
  have hby : quinticBYukawa = (5 : ℚ) • PowerSeries.invOfUnit D 1 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [hby, LinearMap.map_smul, smul_eq_mul]
  · rw [hi0]; norm_num
  · rw [hi1]; norm_num
  · rw [hi2]; norm_num

/-- Mirror-transformed Yukawa coupling `Y_mir(q) = Y_B(z_mir(q)) ∈ ℚ⟦X⟧` in the flat A-model
coordinate `q`. -/
noncomputable def quinticMirrorYukawa : ℚ⟦X⟧ := quinticBYukawa.subst quinticMirrorInv

/-- Definitional substitution formula `quinticMirrorYukawa = quinticBYukawa.subst quinticMirrorInv`.
-/
theorem quinticMirrorYukawa_def :
    quinticMirrorYukawa = quinticBYukawa.subst quinticMirrorInv := rfl

/-- Classical quintic triple-intersection number `[q⁰](Y_mir) = 5`. -/
@[simp, grind =]
theorem coeff_zero_quinticMirrorYukawa : quinticMirrorYukawa.coeff 0 = 5 := by
  obtain ⟨hs0, _, _⟩ :=
    coeff_subst_of_constantCoeff_zero (f := quinticBYukawa) constantCoeff_quinticMirrorInv
  rw [quinticMirrorYukawa, hs0, coeff_quinticBYukawa_initial.1]

/-- Degree-`1` Candelas mirror Yukawa coefficient `[q¹](Y_mir) = 2875`. -/
@[simp, grind =]
theorem coeff_one_quinticMirrorYukawa : quinticMirrorYukawa.coeff 1 = 2875 := by
  obtain ⟨_, hs1, _⟩ :=
    coeff_subst_of_constantCoeff_zero (f := quinticBYukawa) constantCoeff_quinticMirrorInv
  rw [quinticMirrorYukawa, hs1, coeff_quinticBYukawa_initial.2.1, coeff_one_quinticMirrorInv,
    mul_one]

/-- Degree-`2` Candelas mirror Yukawa coefficient `[q²](Y_mir) = 4876875`. -/
@[simp, grind =]
theorem coeff_two_quinticMirrorYukawa : quinticMirrorYukawa.coeff 2 = 4876875 := by
  obtain ⟨_, _, hs2⟩ :=
    coeff_subst_of_constantCoeff_zero (f := quinticBYukawa) constantCoeff_quinticMirrorInv
  obtain ⟨_, hy1, hy2⟩ := coeff_quinticBYukawa_initial
  rw [quinticMirrorYukawa, hs2, hy1, hy2, coeff_one_quinticMirrorInv, coeff_two_quinticMirrorInv]
  norm_num

/-- Extracted rational genus-`0` Gromov–Witten invariants `N_d = [q^d](Y_mir) / d³` (`0` at `d = 0`)
of the quintic Calabi–Yau threefold from the mirror Yukawa series. -/
noncomputable def quinticGromovWittenSeq (d : ℕ) : ℚ :=
  if d = 0 then 0 else quinticMirrorYukawa.coeff d / (d : ℚ) ^ 3

/-- Definitional formula for `quinticGromovWittenSeq`. -/
theorem quinticGromovWittenSeq_def (d : ℕ) :
    quinticGromovWittenSeq d =
      if d = 0 then 0 else quinticMirrorYukawa.coeff d / (d : ℚ) ^ 3 :=
  rfl

/-- Degree-`0` entry of `quinticGromovWittenSeq` vanishes by convention. -/
@[simp, grind =]
theorem quinticGromovWittenSeq_zero : quinticGromovWittenSeq 0 = 0 := rfl

/-- Degree-`1` rational Gromov–Witten invariant `N₁ = 2875` of the quintic threefold. -/
@[simp, grind =]
theorem quinticGromovWittenSeq_one : quinticGromovWittenSeq 1 = 2875 := by
  simp [quinticGromovWittenSeq]

/-- Degree-`2` rational Gromov–Witten invariant `N₂ = 4876875 / 8` of the quintic threefold. -/
@[simp, grind =]
theorem quinticGromovWittenSeq_two : quinticGromovWittenSeq 2 = 4876875 / 8 := by
  rw [quinticGromovWittenSeq]
  norm_num [coeff_two_quinticMirrorYukawa]

/-- Extracted genus-`0` Gopakumar–Vafa curve-counting sequence `n_d = GV⁻¹(N)_d` of the quintic
Calabi–Yau threefold. -/
noncomputable def quinticGopakumarVafaSeq : ℕ → ℚ := gwToGopakumarVafa quinticGromovWittenSeq

/-- Definitional formula `quinticGopakumarVafaSeq = gwToGopakumarVafa quinticGromovWittenSeq`. -/
theorem quinticGopakumarVafaSeq_def :
    quinticGopakumarVafaSeq = gwToGopakumarVafa quinticGromovWittenSeq := rfl

/-- Degree-`0` entry of `quinticGopakumarVafaSeq` vanishes. -/
@[simp, grind =]
theorem quinticGopakumarVafaSeq_zero : quinticGopakumarVafaSeq 0 = 0 := gwToGopakumarVafa_zero _

/-- Number of lines on a generic quintic threefold: `n₁ = GV⁻¹(N)₁ = 2875`. -/
@[simp, grind =]
theorem quinticGopakumarVafaSeq_one : quinticGopakumarVafaSeq 1 = 2875 := by
  rw [quinticGopakumarVafaSeq, gwToGopakumarVafa]
  have hd : (1 : ℕ).divisors = ({1} : Finset ℕ) := by decide
  rw [hd, Finset.sum_singleton]
  simp

/-- Number of conics on a generic quintic threefold:
`n₂ = GV⁻¹(N)₂ = N₂ - N₁ / 8 = 609250`. -/
@[simp, grind =]
theorem quinticGopakumarVafaSeq_two : quinticGopakumarVafaSeq 2 = 609250 := by
  rw [quinticGopakumarVafaSeq, gwToGopakumarVafa]
  have hd : (2 : ℕ).divisors = ({1, 2} : Finset ℕ) := by decide
  rw [hd, Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num [quinticGromovWittenSeq_one, quinticGromovWittenSeq_two]

end CandelasMirrorMatch

end AlgebraicGeometry
