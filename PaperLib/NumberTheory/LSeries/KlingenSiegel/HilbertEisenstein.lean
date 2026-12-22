module

public import PaperLib.NumberTheory.LSeries.KlingenSiegel.HeckeFourier
public import PaperLib.NumberTheory.LSeries.KlingenSiegel.TotallyRealPoisson
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.FractionalIdeal.Norm

import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial

/-!
# Hecke–Hilbert Eisenstein Series, `SL(2, ℤ)`-Invariance, and Orbit Decomposition

For a totally real number field `K` and an integer `m ≥ 1`, this module defines the
Hecke-regularized diagonal Hilbert Eisenstein series `G_{m, I}(τ, s)` attached to a nonzero
fractional ideal `I`, proves its weight-`2md` `SL(2, ℤ)`-invariance, establishes the bijection
between `𝓞_Kˣ`-orbits in `I \ {0}` and integral ideals in `[I⁻¹]`, and proves the absolute-sum
orbit splitting of `G_{m, I}(τ, s)` into `c = 0` and `c ≠ 0` parts for `s > 0` under standard Lean
axioms.

## Main declarations

* `PaperLib.KlingenSiegel.heckeEisensteinSeries`: the Hecke-regularized Hilbert Eisenstein series
  `G_{m, I}(τ, s)` on the upper half-plane `ℍ`.
* `PaperLib.KlingenSiegel.heckeEisensteinSeries_slash`: weight-`2md` `SL(2, ℤ)`-invariance of
  `heckeEisensteinSeries`.
* `PaperLib.KlingenSiegel.IdealClassSet`: the subtype of nonzero integral ideals in a given ideal
  class `g : ClassGroup (𝓞 K)`.
* `PaperLib.KlingenSiegel.integralDifferentMul`: for `ν ∈ 𝔡_K⁻¹ \ {0}`, the nonzero integral
  ideal `ν 𝔡_K`.
* `PaperLib.KlingenSiegel.heckeEisensteinSeries_split_orbit`: absolute-sum decomposition of
  `G_{m, I}(τ, s)` for `m ≥ 1` and `s > 0` into the `c = 0` partial zeta sum and the `c ≠ 0`
  iterated sum over ideal-class representatives and `d ∈ I`.

## References

* E. Hecke, *Analytische Funktionen und algebraische Zahlen. Zweiter Teil*, Abh. Math. Sem.
  Univ. Hamburg 3 (1924), 213–236. DOI: 10.1007/BF02954625.
* H. Klingen, *Über die Werte der Dedekindschen Zetafunktion*, Math. Ann. 145 (1962), 265–272,
  Satz 1. DOI: 10.1007/BF01451369.
* C. L. Siegel, *Berechnung von Zetafunktionen an ganzzahligen Stellen*, Nachr. Akad. Wiss.
  Göttingen Math.-Phys. Kl. II (1969), no. 10, 87–102.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer-Verlag, Berlin, 1999, Chapter VII, §9, Theorem 9.9. ISBN: 978-3-540-65399-8.
* Diksha Rani Bansal, Bibekananda Maji, *A Number Field Analogue of Ramanujan's identity for
  $ζ(2m+1)$*, arXiv:2407.03660 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.KlingenSiegel

open Complex Real Filter MeasureTheory NumberField NumberField.InfinitePlace UpperHalfPlane
open ModularForm
open scoped Topology MatrixGroups UpperHalfPlane nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]

/-! ### Orbit space and Hecke-regularized Hilbert Eisenstein series -/

private abbrev NonzeroPair (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  {p : K × K // p.1 ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ∧
    p.2 ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ∧ p ≠ 0}

private def pairSetoid (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Setoid (NonzeroPair K I) where
  r p q := ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) * p.val.1 = q.val.1 ∧ ((u : 𝓞 K) : K) * p.val.2 = q.val.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp, by simp⟩
      symm := fun ⟨u, h1, h2⟩ ↦ ⟨u⁻¹, by
        have hu : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (((u : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
          norm_cast
          exact Units.inv_mul u
        rw [← h1, ← mul_assoc, hu, one_mul], by
        have hu : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (((u : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
          norm_cast
          exact Units.inv_mul u
        rw [← h2, ← mul_assoc, hu, one_mul]⟩
      trans := fun ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩ ↦ ⟨v * u, by
        have huv : (((v * u : (𝓞 K)ˣ) : 𝓞 K) : K) =
            (((v : (𝓞 K)ˣ) : 𝓞 K) : K) * (((u : (𝓞 K)ˣ) : 𝓞 K) : K) := by
          push_cast; rfl
        rw [huv, mul_assoc, hu1, hv1], by
        have huv : (((v * u : (𝓞 K)ˣ) : 𝓞 K) : K) =
            (((v : (𝓞 K)ˣ) : 𝓞 K) : K) * (((u : (𝓞 K)ˣ) : 𝓞 K) : K) := by
          push_cast; rfl
        rw [huv, mul_assoc, hu2, hv2]⟩ }

private abbrev PairOrbit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := Quotient (pairSetoid K I)

/-- A single summand `∏_w (c_w τ + d_w)^(-2m) |c_w τ + d_w|^(-2s)` of the Hecke–Hilbert Eisenstein
series. -/
def eisensteinTerm (m : ℕ) (s : ℝ) (τ : ℍ) (c d : K) : ℂ :=
  ∏ w : InfinitePlace K,
    ((realPlaceHom K w c : ℂ) * (τ : ℂ) + (realPlaceHom K w d : ℂ)) ^ (-(2 * (m : ℤ))) *
      ((‖(realPlaceHom K w c : ℂ) * (τ : ℂ) + (realPlaceHom K w d : ℂ)‖ ^ (-2 * s) : ℝ) : ℂ)

/-- Definitional expansion of `eisensteinTerm`. -/
theorem eisensteinTerm_eq (m : ℕ) (s : ℝ) (τ : ℍ) (c d : K) :
    eisensteinTerm K m s τ c d =
      ∏ w : InfinitePlace K,
        ((realPlaceHom K w c : ℂ) * (τ : ℂ) + (realPlaceHom K w d : ℂ)) ^ (-(2 * (m : ℤ))) *
          ((‖(realPlaceHom K w c : ℂ) * (τ : ℂ) +
            (realPlaceHom K w d : ℂ)‖ ^ (-2 * s) : ℝ) : ℂ) := by
  rfl

omit [IsTotallyReal K] in
private lemma abs_norm_unit_eq_one (u : (𝓞 K)ˣ) :
    |(Algebra.norm ℚ (((u : 𝓞 K) : K)) : ℝ)| = 1 := by
  have h1 : Algebra.norm ℚ (((u : 𝓞 K) : K)) = (Algebra.norm ℤ (u : 𝓞 K) : ℚ) :=
    Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (u : 𝓞 K)
  have hu : IsUnit (Algebra.norm ℤ (u : 𝓞 K)) :=
    u.isUnit.map (Algebra.norm ℤ)
  have h2 : |(Algebra.norm ℤ (u : 𝓞 K) : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]
  simpa [h1] using h2

omit [IsTotallyReal K] in
private lemma norm_unit_sq_eq_one (u : (𝓞 K)ˣ) :
    (Algebra.norm ℚ (((u : 𝓞 K) : K)) : ℝ) ^ 2 = 1 := by
  rw [← sq_abs, abs_norm_unit_eq_one K u, one_pow]

private lemma eisensteinTerm_unit_mul (m : ℕ) (s : ℝ) (τ : ℍ) (u : (𝓞 K)ˣ) (c d : K) :
    eisensteinTerm K m s τ (((u : 𝓞 K) : K) * c) (((u : 𝓞 K) : K) * d) =
      eisensteinTerm K m s τ c d := by
  dsimp only [eisensteinTerm]
  have hfac : ∀ w : InfinitePlace K,
      ((realPlaceHom K w (((u : 𝓞 K) : K) * c) : ℂ) * (τ : ℂ) +
        (realPlaceHom K w (((u : 𝓞 K) : K) * d) : ℂ)) =
      (realPlaceHom K w ((u : 𝓞 K) : K) : ℂ) *
        ((realPlaceHom K w c : ℂ) * (τ : ℂ) + (realPlaceHom K w d : ℂ)) := fun w ↦ by
    simp only [map_mul, Complex.ofReal_mul]
    ring
  simp_rw [hfac, mul_zpow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _), Complex.ofReal_mul]
  have hsplit : ∀ w : InfinitePlace K,
      ((realPlaceHom K w ((u : 𝓞 K) : K) : ℂ) ^ (-(2 * (m : ℤ))) *
        ((realPlaceHom K w c : ℂ) * (τ : ℂ) + (realPlaceHom K w d : ℂ)) ^ (-(2 * (m : ℤ)))) *
      ((|realPlaceHom K w ((u : 𝓞 K) : K)| ^ (-2 * s) : ℝ) *
        (‖(realPlaceHom K w c : ℂ) * (τ : ℂ) + (realPlaceHom K w d : ℂ)‖ ^ (-2 * s) : ℝ) : ℂ) =
      ((realPlaceHom K w ((u : 𝓞 K) : K) : ℂ) ^ (-(2 * (m : ℤ))) *
        ((|realPlaceHom K w ((u : 𝓞 K) : K)| ^ (-2 * s) : ℝ) : ℂ)) *
      (((realPlaceHom K w c : ℂ) * (τ : ℂ) + (realPlaceHom K w d : ℂ)) ^ (-(2 * (m : ℤ))) *
        ((‖(realPlaceHom K w c : ℂ) * (τ : ℂ) + (realPlaceHom K w d : ℂ)‖ ^ (-2 * s) : ℝ) : ℂ)) :=
    fun _ ↦ by ring
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  suffices h1 : ∏ w : InfinitePlace K,
      ((realPlaceHom K w ((u : 𝓞 K) : K) : ℂ) ^ (-(2 * (m : ℤ))) *
        ((|realPlaceHom K w ((u : 𝓞 K) : K)| ^ (-2 * s) : ℝ) : ℂ)) = 1 by
    rw [h1, one_mul]
  rw [Finset.prod_mul_distrib]
  have hA : ∏ w : InfinitePlace K, (realPlaceHom K w ((u : 𝓞 K) : K) : ℂ) ^ (-(2 * (m : ℤ))) =
      1 := by
    have hz : ∀ w : InfinitePlace K,
        (realPlaceHom K w ((u : 𝓞 K) : K) : ℂ) ^ (-(2 * (m : ℤ))) =
          ((realPlaceHom K w ((u : 𝓞 K) : K) : ℂ) ^ (2 * m))⁻¹ := fun w ↦ by
      rw [zpow_neg, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    simp_rw [hz]
    rw [Finset.prod_inv_distrib, Finset.prod_pow, ← Complex.ofReal_prod,
      prod_realPlaceHom_eq_norm, pow_mul, ← Complex.ofReal_pow, norm_unit_sq_eq_one K u,
      Complex.ofReal_one, one_pow, inv_one]
  have hB : ∏ w : InfinitePlace K, ((|realPlaceHom K w ((u : 𝓞 K) : K)| ^ (-2 * s) : ℝ) : ℂ) =
      1 := by
    rw [← Complex.ofReal_prod]
    have hpos : ∀ w : InfinitePlace K, 0 < |realPlaceHom K w ((u : 𝓞 K) : K)| := fun w ↦ by
      have hu0 : ((u : 𝓞 K) : K) ≠ 0 :=
        (map_ne_zero_iff (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective _ _)).mpr
          u.ne_zero
      exact abs_pos.mpr ((map_ne_zero_iff (realPlaceHom K w) (realPlaceHom K w).injective).mpr hu0)
    have hprod_rpow : ∏ w : InfinitePlace K, |realPlaceHom K w ((u : 𝓞 K) : K)| ^ (-2 * s) =
        (∏ w : InfinitePlace K, |realPlaceHom K w ((u : 𝓞 K) : K)|) ^ (-2 * s) := by
      rw [Real.rpow_def_of_pos (Finset.prod_pos fun w _ ↦ hpos w),
        Real.log_prod fun w _ ↦ (hpos w).ne', Finset.sum_mul, Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Real.rpow_def_of_pos (hpos w)]
    rw [hprod_rpow, prod_abs_realPlaceHom_eq_abs_norm, abs_norm_unit_eq_one K u, Real.one_rpow,
      Complex.ofReal_one]
  rw [hA, hB, one_mul]

private def eisensteinTermQuot (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : ℕ) (s : ℝ) (τ : ℍ) :
    PairOrbit K I → ℂ :=
  Quotient.lift (fun p : NonzeroPair K I ↦ eisensteinTerm K m s τ p.val.1 p.val.2)
    fun p q ⟨u, h1, h2⟩ ↦ by
      rw [← h1, ← h2]
      exact (eisensteinTerm_unit_mul K m s τ u p.val.1 p.val.2).symm

/-- **Hecke-regularized Hilbert Eisenstein series**: for a fractional ideal unit `I`, integer `m`,
real parameter `s`, and `τ ∈ ℍ`,
`G_{m, I}(τ, s) = (Im τ)^(sd) ∑_{[(c, d)]} ∏_w (c_w τ + d_w)^(-2m) |c_w τ + d_w|^(-2s)`. -/
def heckeEisensteinSeries (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : ℕ) (s : ℝ) (τ : ℍ) : ℂ :=
  ((τ.im ^ (s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) *
    ∑' p : PairOrbit K I, eisensteinTermQuot K I m s τ p

/-! ### `SL(2, ℤ)`-invariance -/

omit [NumberField K] [IsTotallyReal K] in
private lemma int_mul_mem_fractionalIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (n : ℤ) {x : K} (hx : x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    (n : K) * x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  have h : (n : K) * x = (n : 𝓞 K) • x := by
    rw [Algebra.smul_def, map_intCast]
  rw [h]
  exact Submodule.smul_mem _ (n : 𝓞 K) hx

private def slActionPair (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (γ : SL(2, ℤ)) :
    NonzeroPair K I → NonzeroPair K I :=
  fun p ↦
    ⟨((γ 0 0 : K) * p.val.1 + (γ 1 0 : K) * p.val.2, (γ 0 1 : K) * p.val.1 + (γ 1 1 : K) * p.val.2),
      ⟨Submodule.add_mem _ (int_mul_mem_fractionalIdeal K I (γ 0 0) p.property.1)
          (int_mul_mem_fractionalIdeal K I (γ 1 0) p.property.2.1),
       Submodule.add_mem _ (int_mul_mem_fractionalIdeal K I (γ 0 1) p.property.1)
          (int_mul_mem_fractionalIdeal K I (γ 1 1) p.property.2.1), by
        intro h0
        have hdet : (γ 0 0 : K) * (γ 1 1 : K) - (γ 0 1 : K) * (γ 1 0 : K) = 1 := by
          have hd := γ.prop
          rw [Matrix.det_fin_two] at hd
          exact_mod_cast hd
        have h1 : (γ 0 0 : K) * p.val.1 + (γ 1 0 : K) * p.val.2 = 0 := congr_arg Prod.fst h0
        have h2 : (γ 0 1 : K) * p.val.1 + (γ 1 1 : K) * p.val.2 = 0 := congr_arg Prod.snd h0
        have hp1 : p.val.1 = 0 := by
          calc
            p.val.1 = ((γ 0 0 : K) * (γ 1 1 : K) - (γ 0 1 : K) * (γ 1 0 : K)) * p.val.1 := by
              rw [hdet, one_mul]
            _ = (γ 1 1 : K) * ((γ 0 0 : K) * p.val.1 + (γ 1 0 : K) * p.val.2) -
                  (γ 1 0 : K) * ((γ 0 1 : K) * p.val.1 + (γ 1 1 : K) * p.val.2) := by ring
            _ = 0 := by rw [h1, h2]; ring
        have hp2 : p.val.2 = 0 := by
          calc
            p.val.2 = ((γ 0 0 : K) * (γ 1 1 : K) - (γ 0 1 : K) * (γ 1 0 : K)) * p.val.2 := by
              rw [hdet, one_mul]
            _ = (γ 0 0 : K) * ((γ 0 1 : K) * p.val.1 + (γ 1 1 : K) * p.val.2) -
                  (γ 0 1 : K) * ((γ 0 0 : K) * p.val.1 + (γ 1 0 : K) * p.val.2) := by ring
            _ = 0 := by rw [h1, h2]; ring
        exact p.property.2.2 (Prod.ext hp1 hp2)⟩⟩

private def slActionOrbitEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (γ : SL(2, ℤ)) :
    PairOrbit K I ≃ PairOrbit K I where
  toFun := Quotient.map (slActionPair K I γ) fun p q ⟨u, h1, h2⟩ ↦ ⟨u, by
    dsimp only [slActionPair]
    rw [← h1, ← h2]; ring, by
    dsimp only [slActionPair]
    rw [← h1, ← h2]; ring⟩
  invFun := Quotient.map (slActionPair K I γ⁻¹) fun p q ⟨u, h1, h2⟩ ↦ ⟨u, by
    dsimp only [slActionPair]
    rw [← h1, ← h2]; ring, by
    dsimp only [slActionPair]
    rw [← h1, ← h2]; ring⟩
  left_inv := by
    intro q
    refine Quotient.inductionOn q fun p ↦ ?_
    apply congrArg (Quotient.mk (pairSetoid K I))
    apply Subtype.ext
    have hmul' : γ.val * (γ⁻¹ : SL(2, ℤ)).val = (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
      congrArg Subtype.val (mul_inv_cancel γ)
    have k00 : γ 0 0 * γ⁻¹ 0 0 + γ 0 1 * γ⁻¹ 1 0 = 1 := by
      have := congr_fun (congr_fun hmul' 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have k01 : γ 0 0 * γ⁻¹ 0 1 + γ 0 1 * γ⁻¹ 1 1 = 0 := by
      have := congr_fun (congr_fun hmul' 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have k10 : γ 1 0 * γ⁻¹ 0 0 + γ 1 1 * γ⁻¹ 1 0 = 0 := by
      have := congr_fun (congr_fun hmul' 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have k11 : γ 1 0 * γ⁻¹ 0 1 + γ 1 1 * γ⁻¹ 1 1 = 1 := by
      have := congr_fun (congr_fun hmul' 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have k00K : (γ⁻¹ 0 0 : K) * γ 0 0 + (γ⁻¹ 1 0 : K) * γ 0 1 = 1 := by
      have h : (γ 0 0 : K) * γ⁻¹ 0 0 + (γ 0 1 : K) * γ⁻¹ 1 0 = 1 := by exact_mod_cast k00
      linear_combination h
    have k10K : (γ⁻¹ 0 0 : K) * γ 1 0 + (γ⁻¹ 1 0 : K) * γ 1 1 = 0 := by
      have h : (γ 1 0 : K) * γ⁻¹ 0 0 + (γ 1 1 : K) * γ⁻¹ 1 0 = 0 := by exact_mod_cast k10
      linear_combination h
    have k01K : (γ⁻¹ 0 1 : K) * γ 0 0 + (γ⁻¹ 1 1 : K) * γ 0 1 = 0 := by
      have h : (γ 0 0 : K) * γ⁻¹ 0 1 + (γ 0 1 : K) * γ⁻¹ 1 1 = 0 := by exact_mod_cast k01
      linear_combination h
    have k11K : (γ⁻¹ 0 1 : K) * γ 1 0 + (γ⁻¹ 1 1 : K) * γ 1 1 = 1 := by
      have h : (γ 1 0 : K) * γ⁻¹ 0 1 + (γ 1 1 : K) * γ⁻¹ 1 1 = 1 := by exact_mod_cast k11
      linear_combination h
    dsimp only [slActionPair]
    apply Prod.ext
    · calc
        (γ⁻¹ 0 0 : K) * ((γ 0 0 : K) * p.val.1 + (γ 1 0 : K) * p.val.2) +
            (γ⁻¹ 1 0 : K) * ((γ 0 1 : K) * p.val.1 + (γ 1 1 : K) * p.val.2)
            = ((γ⁻¹ 0 0 : K) * γ 0 0 + (γ⁻¹ 1 0 : K) * γ 0 1) * p.val.1 +
                ((γ⁻¹ 0 0 : K) * γ 1 0 + (γ⁻¹ 1 0 : K) * γ 1 1) * p.val.2 := by ring
        _ = p.val.1 := by rw [k00K, k10K]; ring
    · calc
        (γ⁻¹ 0 1 : K) * ((γ 0 0 : K) * p.val.1 + (γ 1 0 : K) * p.val.2) +
            (γ⁻¹ 1 1 : K) * ((γ 0 1 : K) * p.val.1 + (γ 1 1 : K) * p.val.2)
            = ((γ⁻¹ 0 1 : K) * γ 0 0 + (γ⁻¹ 1 1 : K) * γ 0 1) * p.val.1 +
                ((γ⁻¹ 0 1 : K) * γ 1 0 + (γ⁻¹ 1 1 : K) * γ 1 1) * p.val.2 := by ring
        _ = p.val.2 := by rw [k01K, k11K]; ring
  right_inv := by
    intro q
    refine Quotient.inductionOn q fun p ↦ ?_
    apply congrArg (Quotient.mk (pairSetoid K I))
    apply Subtype.ext
    have hmul : (γ⁻¹ : SL(2, ℤ)).val * γ.val = (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
      congrArg Subtype.val (inv_mul_cancel γ)
    have h00 : (γ 0 0 : K) * γ⁻¹ 0 0 + (γ 1 0 : K) * γ⁻¹ 0 1 = 1 := by
      have hz : γ⁻¹ 0 0 * γ 0 0 + γ⁻¹ 0 1 * γ 1 0 = 1 := by
        have := congr_fun (congr_fun hmul 0) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
      have hk : (γ⁻¹ 0 0 : K) * γ 0 0 + (γ⁻¹ 0 1 : K) * γ 1 0 = 1 := by exact_mod_cast hz
      linear_combination hk
    have h10 : (γ 0 0 : K) * γ⁻¹ 1 0 + (γ 1 0 : K) * γ⁻¹ 1 1 = 0 := by
      have hz : γ⁻¹ 1 0 * γ 0 0 + γ⁻¹ 1 1 * γ 1 0 = 0 := by
        have := congr_fun (congr_fun hmul 1) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
      have hk : (γ⁻¹ 1 0 : K) * γ 0 0 + (γ⁻¹ 1 1 : K) * γ 1 0 = 0 := by exact_mod_cast hz
      linear_combination hk
    have h01 : (γ 0 1 : K) * γ⁻¹ 0 0 + (γ 1 1 : K) * γ⁻¹ 0 1 = 0 := by
      have hz : γ⁻¹ 0 0 * γ 0 1 + γ⁻¹ 0 1 * γ 1 1 = 0 := by
        have := congr_fun (congr_fun hmul 0) 1
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
      have hk : (γ⁻¹ 0 0 : K) * γ 0 1 + (γ⁻¹ 0 1 : K) * γ 1 1 = 0 := by exact_mod_cast hz
      linear_combination hk
    have h11 : (γ 0 1 : K) * γ⁻¹ 1 0 + (γ 1 1 : K) * γ⁻¹ 1 1 = 1 := by
      have hz : γ⁻¹ 1 0 * γ 0 1 + γ⁻¹ 1 1 * γ 1 1 = 1 := by
        have := congr_fun (congr_fun hmul 1) 1
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
      have hk : (γ⁻¹ 1 0 : K) * γ 0 1 + (γ⁻¹ 1 1 : K) * γ 1 1 = 1 := by exact_mod_cast hz
      linear_combination hk
    dsimp only [slActionPair]
    apply Prod.ext
    · calc
        (γ 0 0 : K) * ((γ⁻¹ 0 0 : K) * p.val.1 + (γ⁻¹ 1 0 : K) * p.val.2) +
            (γ 1 0 : K) * ((γ⁻¹ 0 1 : K) * p.val.1 + (γ⁻¹ 1 1 : K) * p.val.2)
            = ((γ 0 0 : K) * γ⁻¹ 0 0 + (γ 1 0 : K) * γ⁻¹ 0 1) * p.val.1 +
                ((γ 0 0 : K) * γ⁻¹ 1 0 + (γ 1 0 : K) * γ⁻¹ 1 1) * p.val.2 := by ring
        _ = p.val.1 := by rw [h00, h10]; ring
    · calc
        (γ 0 1 : K) * ((γ⁻¹ 0 0 : K) * p.val.1 + (γ⁻¹ 1 0 : K) * p.val.2) +
            (γ 1 1 : K) * ((γ⁻¹ 0 1 : K) * p.val.1 + (γ⁻¹ 1 1 : K) * p.val.2)
            = ((γ 0 1 : K) * γ⁻¹ 0 0 + (γ 1 1 : K) * γ⁻¹ 0 1) * p.val.1 +
                ((γ 0 1 : K) * γ⁻¹ 1 0 + (γ 1 1 : K) * γ⁻¹ 1 1) * p.val.2 := by ring
        _ = p.val.2 := by rw [h01, h11]; ring

/-- **Weight-`2md` `SL(2, ℤ)`-invariance of `heckeEisensteinSeries`**: for every nonzero fractional
ideal `I`, `m : ℕ`, `s : ℝ`, and `γ ∈ SL(2, ℤ)`, `G_{m, I}(·, s) ∣[2md] γ = G_{m, I}(·, s)`. -/
theorem heckeEisensteinSeries_slash (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : ℕ) (s : ℝ)
    (γ : SL(2, ℤ)) :
    (heckeEisensteinSeries K I m s ∣[(2 * m * Module.finrank ℚ K : ℤ)] γ) =
      heckeEisensteinSeries K I m s := by
  ext τ
  rw [ModularForm.SL_slash_apply]
  dsimp only [heckeEisensteinSeries]
  let g : GL (Fin 2) ℝ := γ
  let δ : ℂ := denom g τ
  have hδ_ne : δ ≠ 0 := denom_ne_zero g τ
  have hδ_norm_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ_ne
  have hdet : g.det.val = 1 :=
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).prop
  have hγτ : ((γ • τ : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / δ := by
    change ((g • τ : ℍ) : ℂ) = _
    rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [hdet]; exact zero_lt_one)]
    simp [δ, num, denom, g]
  have hδ_eq : δ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
    simp [δ, denom, g]
  have him : (γ • τ).im = τ.im / ‖δ‖ ^ 2 := by
    change (g • τ).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq, hdet, abs_one, one_mul, Complex.normSq_eq_norm_sq]
  have hterm : ∀ p : PairOrbit K I,
      eisensteinTermQuot K I m s (γ • τ) p =
        δ ^ (2 * m * Module.finrank ℚ K) *
          ((‖δ‖ ^ (2 * s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) *
          eisensteinTermQuot K I m s τ (slActionOrbitEquiv K I γ p) := by
    intro q
    refine Quotient.inductionOn q fun p ↦ ?_
    change eisensteinTerm K m s (γ • τ) p.val.1 p.val.2 =
      δ ^ (2 * m * Module.finrank ℚ K) *
        ((‖δ‖ ^ (2 * s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) *
        eisensteinTerm K m s τ (slActionPair K I γ p).val.1 (slActionPair K I γ p).val.2
    dsimp only [eisensteinTerm, slActionPair]
    have hlin : ∀ w : InfinitePlace K,
        (realPlaceHom K w p.val.1 : ℂ) * ((γ • τ : ℍ) : ℂ) + (realPlaceHom K w p.val.2 : ℂ) =
        ((realPlaceHom K w ((γ 0 0 : K) * p.val.1 + (γ 1 0 : K) * p.val.2) : ℂ) * (τ : ℂ) +
          (realPlaceHom K w ((γ 0 1 : K) * p.val.1 + (γ 1 1 : K) * p.val.2) : ℂ)) / δ := fun w ↦ by
      rw [hγτ]
      simp only [map_add, map_mul, map_intCast, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_intCast]
      field_simp [hδ_ne]
      rw [hδ_eq]
      ring
    have hcoord : ∀ w : InfinitePlace K,
        ((realPlaceHom K w p.val.1 : ℂ) * ((γ • τ : ℍ) : ℂ) + (realPlaceHom K w p.val.2 : ℂ)) ^
            (-(2 * (m : ℤ))) *
          ((‖(realPlaceHom K w p.val.1 : ℂ) * ((γ • τ : ℍ) : ℂ) +
            (realPlaceHom K w p.val.2 : ℂ)‖ ^ (-2 * s) : ℝ) : ℂ) =
        (δ ^ (2 * m) * ((‖δ‖ ^ (2 * s) : ℝ) : ℂ)) *
          (((realPlaceHom K w ((γ 0 0 : K) * p.val.1 + (γ 1 0 : K) * p.val.2) : ℂ) * (τ : ℂ) +
            (realPlaceHom K w ((γ 0 1 : K) * p.val.1 + (γ 1 1 : K) * p.val.2) : ℂ)) ^
              (-(2 * (m : ℤ))) *
            ((‖(realPlaceHom K w ((γ 0 0 : K) * p.val.1 + (γ 1 0 : K) * p.val.2) : ℂ) * (τ : ℂ) +
              (realPlaceHom K w ((γ 0 1 : K) * p.val.1 + (γ 1 1 : K) * p.val.2) : ℂ)‖ ^
                (-2 * s) : ℝ) : ℂ)) := fun w ↦ by
      rw [hlin w, div_zpow, norm_div, Real.div_rpow (norm_nonneg _) hδ_norm_pos.le,
        Complex.ofReal_div]
      have h1 : δ ^ (-(2 * (m : ℤ))) = (δ ^ (2 * m))⁻¹ := by
        rw [zpow_neg, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      have h2 : ‖δ‖ ^ (-2 * s) = (‖δ‖ ^ (2 * s))⁻¹ := by
        rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hδ_norm_pos.le]
      rw [h1, h2, Complex.ofReal_inv, div_inv_eq_mul, div_inv_eq_mul]
      ring
    simp_rw [hcoord]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_infinitePlace,
      mul_pow, ← pow_mul, ← Complex.ofReal_pow, ← Real.rpow_natCast (‖δ‖ ^ (2 * s)),
      ← Real.rpow_mul hδ_norm_pos.le]
  simp_rw [hterm]
  rw [tsum_mul_left, Equiv.tsum_eq (slActionOrbitEquiv K I γ)]
  have him_rpow : (γ • τ).im ^ (s * (Module.finrank ℚ K : ℝ)) =
      τ.im ^ (s * (Module.finrank ℚ K : ℝ)) * (‖δ‖ ^ (2 * s * (Module.finrank ℚ K : ℝ)))⁻¹ := by
    rw [him, Real.div_rpow τ.im_pos.le (sq_nonneg ‖δ‖), div_eq_mul_inv,
      ← Real.rpow_natCast ‖δ‖ 2, ← Real.rpow_mul hδ_norm_pos.le]
    congr 3
    push_cast; ring
  have hnorm_cancel : ((‖δ‖ ^ (2 * s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ)⁻¹ *
      ((‖δ‖ ^ (2 * s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity),
      Complex.ofReal_one]
  have hδ_cancel : δ ^ (2 * m * Module.finrank ℚ K) *
      (denom γ τ) ^ (-(2 * m * Module.finrank ℚ K : ℤ)) = 1 := by
    change δ ^ (2 * m * Module.finrank ℚ K) * δ ^ (-(2 * m * Module.finrank ℚ K : ℤ)) = 1
    rw [zpow_neg, show ((2 * m * Module.finrank ℚ K : ℤ)) =
        ((2 * m * Module.finrank ℚ K : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hδ_ne)]
  rw [him_rpow, Complex.ofReal_mul, Complex.ofReal_inv]
  calc
    (((τ.im ^ (s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) *
        ((‖δ‖ ^ (2 * s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ)⁻¹) *
      (δ ^ (2 * m * Module.finrank ℚ K) *
        ((‖δ‖ ^ (2 * s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) *
        ∑' p : PairOrbit K I, eisensteinTermQuot K I m s τ p) *
      (denom γ τ) ^ (-(2 * m * Module.finrank ℚ K : ℤ))
        = ((τ.im ^ (s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) *
          (((‖δ‖ ^ (2 * s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ)⁻¹ *
            ((‖δ‖ ^ (2 * s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ)) *
          (δ ^ (2 * m * Module.finrank ℚ K) *
            (denom γ τ) ^ (-(2 * m * Module.finrank ℚ K : ℤ))) *
          ∑' p : PairOrbit K I, eisensteinTermQuot K I m s τ p := by ring
    _ = ((τ.im ^ (s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) *
          ∑' p : PairOrbit K I, eisensteinTermQuot K I m s τ p := by
          rw [hnorm_cancel, hδ_cancel, mul_one, mul_one]

/-! ### Nonzero orbits, ideal classes, and Dedekind zeta identities -/

private abbrev NonzeroElem (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  {c : K // c ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ∧ c ≠ 0}

private def nonzeroSetoid (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Setoid (NonzeroElem K I) where
  r c₁ c₂ := ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) * c₁.val = c₂.val
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by
        have h : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (((u : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
          norm_cast; exact Units.inv_mul u
        rw [← hu, ← mul_assoc, h, one_mul]⟩
      trans := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨v * u, by
        have huv : (((v * u : (𝓞 K)ˣ) : 𝓞 K) : K) =
            (((v : (𝓞 K)ˣ) : 𝓞 K) : K) * (((u : (𝓞 K)ˣ) : 𝓞 K) : K) := by
          push_cast; rfl
        rw [huv, mul_assoc, hu, hv]⟩ }

private abbrev NonzeroOrbit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := Quotient (nonzeroSetoid K I)

/-- The subtype of nonzero integral ideals of `𝓞 K` lying in ideal class `g`. -/
abbrev IdealClassSet (g : ClassGroup (𝓞 K)) :=
  {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = g}

omit [IsTotallyReal K] in
private lemma exists_coeIdeal_eq_span_mul_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {c : K} (hcI : c ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) (hc0 : c ≠ 0) :
    ∃ 𝔟 : (Ideal (𝓞 K))⁰,
      (𝔟.val : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ c * ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) := by
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
      ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    have hsp : FractionalIdeal.spanSingleton (𝓞 K)⁰ c ≤ (I : FractionalIdeal (𝓞 K)⁰ K) :=
      FractionalIdeal.spanSingleton_le_iff_mem.mpr hcI
    calc
      FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
          ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
          ≤ (I : FractionalIdeal (𝓞 K)⁰ K) *
              ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by gcongr
      _ = 1 := by exact_mod_cast Units.mul_inv I
  obtain ⟨𝔟, h𝔟⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have h𝔟_ne : 𝔟 ≠ 0 := by
    intro h0
    rw [h0, Ideal.zero_eq_bot, FractionalIdeal.coeIdeal_bot] at h𝔟
    have hne : FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
        ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc0) I⁻¹.ne_zero
    exact hne h𝔟.symm
  exact ⟨⟨𝔟, mem_nonZeroDivisors_of_ne_zero h𝔟_ne⟩, h𝔟⟩

omit [IsTotallyReal K] in
private lemma classGroup_mk0_of_coeIdeal_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {c : K} (hc0 : c ≠ 0) {𝔟 : (Ideal (𝓞 K))⁰}
    (h𝔟 : (𝔟.val : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ c * ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K)) :
    ClassGroup.mk0 𝔟 = (ClassGroup.mk K I)⁻¹ := by
  rw [← ClassGroup.mk_mk0 (K := K)]
  let u_c : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ c)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc0)
  have hu_eq : FractionalIdeal.mk0 K 𝔟 = u_c * I⁻¹ := by
    apply Units.ext
    simpa [u_c] using h𝔟
  rw [hu_eq, map_mul, map_inv]
  have hprinc : ClassGroup.mk K u_c = 1 := by
    apply (ClassGroup.equiv (R := 𝓞 K) K).injective
    rw [map_one, ClassGroup.equiv_mk, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
    simp [u_c, coe_toPrincipalIdeal, FractionalIdeal.canonicalEquiv_self]
  rw [hprinc, one_mul]

omit [IsTotallyReal K] in
private lemma spanSingleton_eq_iff_exists_unit {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ c₁ = FractionalIdeal.spanSingleton (𝓞 K)⁰ c₂ ↔
      ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) * c₁ = c₂ := by
  constructor
  · intro h
    have hmem2 : c₂ ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ c₁ := by
      rw [h]; exact FractionalIdeal.mem_spanSingleton_self _ _
    have hmem1 : c₁ ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ c₂ := by
      rw [← h]; exact FractionalIdeal.mem_spanSingleton_self _ _
    rw [FractionalIdeal.mem_spanSingleton] at hmem2 hmem1
    rcases hmem2 with ⟨a, ha⟩
    rcases hmem1 with ⟨b, hb⟩
    have hba : (b : K) * (a : K) = 1 := by
      have hmul : ((b : K) * (a : K)) * c₁ = 1 * c₁ := by
        rw [one_mul, mul_assoc]
        have ha' : (a : K) * c₁ = c₂ := by simpa [Algebra.smul_def] using ha
        have hb' : (b : K) * c₂ = c₁ := by simpa [Algebra.smul_def] using hb
        rw [ha', hb']
      exact mul_right_cancel₀ hc₁ hmul
    have hba_int : b * a = 1 :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using hba)
    have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨b, mul_comm b a ▸ hba_int⟩
    refine ⟨hu.unit, ?_⟩
    simpa [Algebra.smul_def] using ha
  · rintro ⟨u, rfl⟩
    ext x
    simp only [FractionalIdeal.mem_spanSingleton, Algebra.smul_def]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a * u⁻¹, ?_⟩
      have hu : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (((u : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
        norm_cast; exact Units.inv_mul u
      push_cast
      calc
        (a : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((((u : (𝓞 K)ˣ) : 𝓞 K) : K) * c₁)
            = (a : K) * ((((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (((u : (𝓞 K)ˣ) : 𝓞 K) : K)) * c₁ := by
              ring
        _ = (a : K) * c₁ := by rw [hu, mul_one]
    · rintro ⟨a, rfl⟩
      refine ⟨a * u, ?_⟩
      push_cast; ring

private def orbitToIdealClassFun (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    NonzeroOrbit K I → IdealClassSet K (ClassGroup.mk K I)⁻¹ :=
  Quotient.lift
    (fun c : NonzeroElem K I ↦
      ⟨Classical.choose (exists_coeIdeal_eq_span_mul_inv K I c.property.1 c.property.2),
        classGroup_mk0_of_coeIdeal_eq K I c.property.2
          (Classical.choose_spec (exists_coeIdeal_eq_span_mul_inv K I c.property.1 c.property.2))⟩)
    fun c₁ c₂ ⟨u, hu⟩ ↦ by
      apply Subtype.ext
      apply Subtype.ext
      apply FractionalIdeal.coeIdeal_injective (K := K)
      dsimp only
      rw [Classical.choose_spec (exists_coeIdeal_eq_span_mul_inv K I c₁.property.1 c₁.property.2),
        Classical.choose_spec (exists_coeIdeal_eq_span_mul_inv K I c₂.property.1 c₂.property.2)]
      congr 1
      exact (spanSingleton_eq_iff_exists_unit K c₁.property.2 c₂.property.2).mpr ⟨u, hu⟩

omit [IsTotallyReal K] in
private lemma orbitToIdealClassFun_bijective (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Function.Bijective (orbitToIdealClassFun K I) := by
  constructor
  · intro q₁ q₂ h
    refine Quotient.inductionOn₂ q₁ q₂ (fun c₁ c₂ h ↦ ?_) h
    apply Quotient.sound
    have heq : (Classical.choose
        (exists_coeIdeal_eq_span_mul_inv K I c₁.property.1 c₁.property.2)).val =
        (Classical.choose (exists_coeIdeal_eq_span_mul_inv K I c₂.property.1 c₂.property.2)).val :=
      congr_arg (fun x : IdealClassSet K (ClassGroup.mk K I)⁻¹ ↦ x.val.val) h
    have hfrac : FractionalIdeal.spanSingleton (𝓞 K)⁰ c₁.val *
          ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ c₂.val *
          ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← Classical.choose_spec (exists_coeIdeal_eq_span_mul_inv K I c₁.property.1 c₁.property.2),
        ← Classical.choose_spec
            (exists_coeIdeal_eq_span_mul_inv K I c₂.property.1 c₂.property.2), heq]
    have hsp : FractionalIdeal.spanSingleton (𝓞 K)⁰ c₁.val =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ c₂.val := by
      have := congr_arg (· * (I : FractionalIdeal (𝓞 K)⁰ K)) hfrac
      simpa [mul_assoc, show ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
        (I : FractionalIdeal (𝓞 K)⁰ K) = 1 by exact_mod_cast Units.inv_mul I] using this
    exact (spanSingleton_eq_iff_exists_unit K c₁.property.2 c₂.property.2).mp hsp
  · intro 𝔟
    have hmk : ClassGroup.mk K (FractionalIdeal.mk0 K 𝔟.val * I) = 1 := by
      rw [map_mul, ClassGroup.mk_mk0, 𝔟.property, inv_mul_cancel]
    have hprinc : FractionalIdeal.mk0 K 𝔟.val * I ∈ (toPrincipalIdeal (𝓞 K) K).range := by
      have := congr_arg (ClassGroup.equiv (R := 𝓞 K) K) hmk
      rw [map_one, ClassGroup.equiv_mk, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
      simpa [FractionalIdeal.canonicalEquiv_self] using this
    rcases hprinc with ⟨c, hc⟩
    have hc_eq : (𝔟.val.val : FractionalIdeal (𝓞 K)⁰ K) * (I : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (c : K) := by
      have := congr_arg Units.val hc
      simpa [coe_toPrincipalIdeal] using this.symm
    have hc_mem : (c : K) ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
      have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ (c : K) ≤
          (I : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← hc_eq]
        calc
          (𝔟.val.val : FractionalIdeal (𝓞 K)⁰ K) * (I : FractionalIdeal (𝓞 K)⁰ K)
              ≤ 1 * (I : FractionalIdeal (𝓞 K)⁰ K) := by
                have h1 : (𝔟.val.val : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 :=
                  FractionalIdeal.coeIdeal_le_one
                gcongr
          _ = (I : FractionalIdeal (𝓞 K)⁰ K) := one_mul _
      exact FractionalIdeal.spanSingleton_le_iff_mem.mp hle
    refine ⟨Quotient.mk (nonzeroSetoid K I) ⟨c.val, hc_mem, c.ne_zero⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply FractionalIdeal.coeIdeal_injective (K := K)
    change (Classical.choose (exists_coeIdeal_eq_span_mul_inv K I hc_mem c.ne_zero)).val =
      (𝔟.val.val : FractionalIdeal (𝓞 K)⁰ K)
    rw [Classical.choose_spec (exists_coeIdeal_eq_span_mul_inv K I hc_mem c.ne_zero), ← hc_eq,
      mul_assoc, show (I : FractionalIdeal (𝓞 K)⁰ K) *
        ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = 1 by
        exact_mod_cast Units.mul_inv I, mul_one]

private def orbitToIdealClass (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    NonzeroOrbit K I ≃ IdealClassSet K (ClassGroup.mk K I)⁻¹ :=
  Equiv.ofBijective (orbitToIdealClassFun K I) (orbitToIdealClassFun_bijective K I)

omit [IsTotallyReal K] in
private lemma coeIdeal_orbitToIdealClass (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (c : NonzeroElem K I) :
    ((orbitToIdealClass K I (Quotient.mk (nonzeroSetoid K I) c)).val.val :
      FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ c.val *
        ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
  exact Classical.choose_spec (exists_coeIdeal_eq_span_mul_inv K I c.property.1 c.property.2)

omit [IsTotallyReal K] in
/-- The absolute norm of a fractional ideal unit is strictly positive. -/
theorem absNorm_fractionalIdeal_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (0 : ℝ) < (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  have hne : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero
  have hpos : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) hne.symm
  exact_mod_cast hpos

omit [IsTotallyReal K] in
private lemma abs_norm_eq_absNorm_mul_orbitIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (c : NonzeroElem K I) :
    |(Algebra.norm ℚ c.val : ℝ)| =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (Ideal.absNorm (orbitToIdealClass K I (Quotient.mk
            (nonzeroSetoid K I) c)).val.val : ℝ) := by
  have hcoe := coeIdeal_orbitToIdealClass K I c
  have hq := congr_arg (FractionalIdeal.absNorm (R := 𝓞 K) (K := K)) hcoe
  rw [FractionalIdeal.coeIdeal_absNorm, map_mul, FractionalIdeal.absNorm_span_singleton] at hq
  have hinv : FractionalIdeal.absNorm ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) *
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
    rw [← map_mul, show ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
      (I : FractionalIdeal (𝓞 K)⁰ K) = 1 by exact_mod_cast Units.inv_mul I,
      FractionalIdeal.absNorm_one]
  have hmul : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) *
      (Ideal.absNorm (orbitToIdealClass K I (Quotient.mk (nonzeroSetoid K I) c)).val.val : ℚ) =
      |Algebra.norm ℚ c.val| := by
    rw [hq]
    calc
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) *
          (|Algebra.norm ℚ c.val| *
            FractionalIdeal.absNorm ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K))
          = |Algebra.norm ℚ c.val| *
              (FractionalIdeal.absNorm ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K) *
              FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) := by ring
      _ = |Algebra.norm ℚ c.val| := by rw [hinv, mul_one]
  have hreal : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) *
      ((Ideal.absNorm (orbitToIdealClass K I (Quotient.mk
          (nonzeroSetoid K I) c)).val.val : ℚ) : ℝ) =
      ((|Algebra.norm ℚ c.val| : ℚ) : ℝ) := by exact_mod_cast hmul
  simpa [Rat.cast_abs] using hreal.symm

omit [IsTotallyReal K] in
/-- Every nonzero integral ideal has absolute norm at least `1`. -/
theorem ideal_absNorm_ge_one (𝔟 : (Ideal (𝓞 K))⁰) :
    (1 : ℝ) ≤ (Ideal.absNorm 𝔟.val : ℝ) := by
  have hne : Ideal.absNorm 𝔟.val ≠ 0 :=
    Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔟.property
  have h1 : 1 ≤ Ideal.absNorm 𝔟.val := Nat.one_le_iff_ne_zero.mpr hne
  exact_mod_cast h1

private lemma summable_of_finite_real {α : Type*} [Finite α] (f : α → ℝ) : Summable f :=
  Summable.of_finite

private lemma tsum_fintype_real {α : Type*} [Fintype α] (f : α → ℝ) :
    ∑' x, f x = ∑ x, f x :=
  tsum_fintype f

omit [IsTotallyReal K] in
/-- For real `σ > 1`, the sum of `N(𝔟)^(-σ)` over nonzero integral ideals converges and equals
`NumberField.dedekindZeta K σ`. -/
theorem summable_and_tsum_ideals_eq_dedekindZeta {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun 𝔟 : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm 𝔟.val : ℝ) ^ (-σ)) ∧
      ((∑' 𝔟 : (Ideal (𝓞 K))⁰, (Ideal.absNorm 𝔟.val : ℝ) ^ (-σ) : ℝ) : ℂ) =
        NumberField.dedekindZeta K (σ : ℂ) := by
  classical
  have hLs : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) (σ : ℂ) :=
    (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by simpa using hσ)
  have hnorm_sum : Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else (TauCeti.dedekindZetaCoeff K n : ℝ) * (n : ℝ) ^ (-σ)) := by
    refine hLs.norm.congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
      rw [Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n)]
  let e : (Ideal (𝓞 K))⁰ ≃ Σ n : ℕ, {𝔟 : (Ideal (𝓞 K))⁰ // Ideal.absNorm 𝔟.val = n} :=
    (Equiv.sigmaFiberEquiv (fun 𝔟 : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm 𝔟.val)).symm
  have hfin : ∀ n : ℕ, Finite {𝔟 : (Ideal (𝓞 K))⁰ // Ideal.absNorm 𝔟.val = n} := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      refine @Finite.of_subsingleton _ ⟨fun a b ↦ False.elim ?_⟩
      exact (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr a.val.property) a.property
    · have hset : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
        (Ring.HasFiniteQuotients.finite_absNorm_eq n).to_subtype
      exact @Finite.of_injective _ _ hset
        (fun x : {𝔟 : (Ideal (𝓞 K))⁰ // Ideal.absNorm 𝔟.val = n} ↦
          (⟨x.val.val, x.property⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}))
        (fun a b h ↦ Subtype.ext (Subtype.ext (by simpa using congr_arg Subtype.val h)))
  have hfiber_sum : ∀ n : ℕ,
      ∑' x : {𝔟 : (Ideal (𝓞 K))⁰ // Ideal.absNorm 𝔟.val = n}, (Ideal.absNorm x.val.val : ℝ) ^ (-σ) =
        if n = 0 then 0 else (TauCeti.dedekindZetaCoeff K n : ℝ) * (n : ℝ) ^ (-σ) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      have hemp : IsEmpty {𝔟 : (Ideal (𝓞 K))⁰ // Ideal.absNorm 𝔟.val = 0} :=
        ⟨fun x ↦ (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr x.val.property) x.property⟩
      simp
    · rw [ite_eq_right hn]
      let ft : Fintype {𝔟 : (Ideal (𝓞 K))⁰ // Ideal.absNorm 𝔟.val = n} :=
        @Fintype.ofFinite _ (hfin n)
      rw [@tsum_fintype_real _ ft]
      have hconst : ∀ x : {𝔟 : (Ideal (𝓞 K))⁰ // Ideal.absNorm 𝔟.val = n},
          (Ideal.absNorm x.val.val : ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) := fun x ↦ by rw [x.property]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      have hcard : @Fintype.card _ ft = TauCeti.dedekindZetaCoeff K n := by
        rw [← @Nat.card_eq_fintype_card _ ft,
          ← TauCeti.card_absNormFiber_eq_dedekindZetaCoeff K hn, ← Nat.card_eq_finsetCard]
        refine Nat.card_congr
          { toFun := fun x ↦ ⟨x.val, Ideal.mem_absNormFiber.mpr x.property⟩
            invFun := fun x ↦ ⟨x.val, Ideal.mem_absNormFiber.mp x.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      exact_mod_cast hcard
  have hsigma : Summable (fun p : Σ n : ℕ, {𝔟 : (Ideal (𝓞 K))⁰ // Ideal.absNorm 𝔟.val = n} ↦
      (Ideal.absNorm p.2.val.val : ℝ) ^ (-σ)) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun n ↦ @summable_of_finite_real _ (hfin n) _, ?_⟩
    simpa [hfiber_sum] using hnorm_sum
  have hsum : Summable (fun 𝔟 : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm 𝔟.val : ℝ) ^ (-σ)) :=
    (e.summable_iff (f := fun p : Σ n : ℕ, {𝔟 : (Ideal (𝓞 K))⁰ // Ideal.absNorm 𝔟.val = n} ↦
      (Ideal.absNorm p.2.val.val : ℝ) ^ (-σ))).mpr hsigma
  refine ⟨hsum, ?_⟩
  have htsum_e : ∑' 𝔟 : (Ideal (𝓞 K))⁰, (Ideal.absNorm 𝔟.val : ℝ) ^ (-σ) =
      ∑' p : Σ n : ℕ, {𝔟 : (Ideal (𝓞 K))⁰ // Ideal.absNorm 𝔟.val = n},
        (Ideal.absNorm p.2.val.val : ℝ) ^ (-σ) :=
    e.tsum_eq (fun p : Σ n : ℕ, {𝔟 : (Ideal (𝓞 K))⁰ // Ideal.absNorm 𝔟.val = n} ↦
      (Ideal.absNorm p.2.val.val : ℝ) ^ (-σ))
  rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries, htsum_e,
    hsigma.tsum_sigma' (fun n ↦ @summable_of_finite_real _ (hfin n) _)]
  simp_rw [hfiber_sum]
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.ofReal_natCast,
      Complex.cpow_neg, div_eq_mul_inv]

omit [IsTotallyReal K] in
/-- For real `σ > 1`, the partial zeta series over a single ideal class `g` is summable. -/
theorem summable_idealClassSet {g : ClassGroup (𝓞 K)} {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun 𝔟 : IdealClassSet K g ↦ (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-σ)) :=
  (summable_and_tsum_ideals_eq_dedekindZeta K hσ).1.comp_injective Subtype.val_injective

omit [IsTotallyReal K] in
/-- Summing the partial ideal-class zeta series over `ClassGroup (𝓞 K)` recovers the full ideal
Dirichlet series for `σ > 1`. -/
theorem sum_classGroup_tsum_idealClassSet {σ : ℝ} (hσ : 1 < σ) :
    ∑ g : ClassGroup (𝓞 K),
        ∑' 𝔟 : IdealClassSet K g, (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-σ) =
      ∑' 𝔟 : (Ideal (𝓞 K))⁰, (Ideal.absNorm 𝔟.val : ℝ) ^ (-σ) := by
  let e : (Ideal (𝓞 K))⁰ ≃ Σ g : ClassGroup (𝓞 K), IdealClassSet K g :=
    (Equiv.sigmaFiberEquiv (fun 𝔟 : (Ideal (𝓞 K))⁰ ↦ ClassGroup.mk0 𝔟)).symm
  have hsig : Summable (fun p : Σ g : ClassGroup (𝓞 K), IdealClassSet K g ↦
      (Ideal.absNorm p.2.val.val : ℝ) ^ (-σ)) :=
    (e.summable_iff (f := fun p : Σ g : ClassGroup (𝓞 K), IdealClassSet K g ↦
      (Ideal.absNorm p.2.val.val : ℝ) ^ (-σ))).mp
      (summable_and_tsum_ideals_eq_dedekindZeta K hσ).1
  have htsum_e : ∑' 𝔟 : (Ideal (𝓞 K))⁰, (Ideal.absNorm 𝔟.val : ℝ) ^ (-σ) =
      ∑' p : Σ g : ClassGroup (𝓞 K), IdealClassSet K g,
        (Ideal.absNorm p.2.val.val : ℝ) ^ (-σ) :=
    e.tsum_eq (fun p : Σ g : ClassGroup (𝓞 K), IdealClassSet K g ↦
      (Ideal.absNorm p.2.val.val : ℝ) ^ (-σ))
  rw [htsum_e, hsig.tsum_sigma' (fun _ ↦ summable_idealClassSet K hσ), tsum_fintype]

omit [IsTotallyReal K] in
/-- For real `σ > 1`, `NumberField.dedekindZeta K σ` is a strictly positive real number. -/
theorem dedekindZeta_real_pos {σ : ℝ} (hσ : 1 < σ) :
    0 < (NumberField.dedekindZeta K (σ : ℂ)).re ∧
      (NumberField.dedekindZeta K (σ : ℂ)).im = 0 := by
  obtain ⟨hsum, heq⟩ := summable_and_tsum_ideals_eq_dedekindZeta K hσ
  rw [← heq, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  let b1 : (Ideal (𝓞 K))⁰ :=
    ⟨⊤, mem_nonZeroDivisors_of_ne_zero (by rw [← Ideal.one_eq_top]; exact one_ne_zero)⟩
  have hle : (Ideal.absNorm b1.val : ℝ) ^ (-σ) ≤
      ∑' 𝔟 : (Ideal (𝓞 K))⁰, (Ideal.absNorm 𝔟.val : ℝ) ^ (-σ) :=
    hsum.le_tsum b1 (fun _ _ ↦ by positivity)
  have h1 : (Ideal.absNorm b1.val : ℝ) ^ (-σ) = 1 := by
    simp [b1]
  linarith

/-! ### Orbit decomposition and absolute summability for `s > 0` -/

private lemma balancedRep (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (c₀ : ℝ) (rep : NonzeroOrbit K I → NonzeroElem K I),
      0 < c₀ ∧
      (∀ q : NonzeroOrbit K I, Quotient.mk (nonzeroSetoid K I) (rep q) = q) ∧
      ∀ (q : NonzeroOrbit K I) (w : InfinitePlace K),
        c₀ * |(Algebra.norm ℚ (rep q).val : ℝ)| ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
          |realPlaceHom K w (rep q).val| := by
  classical
  obtain ⟨c₀, hc₀_pos, hbal⟩ := exists_pos_forall_ne_zero_exists_unit_mul_ge K
  have hpick : ∀ q : NonzeroOrbit K I, ∃ x : NonzeroElem K I,
      Quotient.mk (nonzeroSetoid K I) x = q ∧
      ∀ w : InfinitePlace K,
        c₀ * |(Algebra.norm ℚ x.val : ℝ)| ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
          |realPlaceHom K w x.val| := by
    intro q
    refine Quotient.inductionOn q fun c ↦ ?_
    obtain ⟨u, hu⟩ := hbal c.val c.property.2
    have hmem : ((u : 𝓞 K) : K) * c.val ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [show ((u : 𝓞 K) : K) * c.val = (u : 𝓞 K) • c.val from (Algebra.smul_def _ _).symm]
      exact Submodule.smul_mem _ _ c.property.1
    have hne : ((u : 𝓞 K) : K) * c.val ≠ 0 := by
      have hu0 : ((u : 𝓞 K) : K) ≠ 0 :=
        (map_ne_zero_iff (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective _ _)).mpr
          u.ne_zero
      exact mul_ne_zero hu0 c.property.2
    refine ⟨⟨((u : 𝓞 K) : K) * c.val, hmem, hne⟩, Quotient.sound ⟨u⁻¹, by
      have hinv : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (((u : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
        norm_cast; exact Units.inv_mul u
      rw [← mul_assoc, hinv, one_mul]⟩, fun w ↦ ?_⟩
    have hnorm_eq : |(Algebra.norm ℚ (((u : 𝓞 K) : K) * c.val) : ℝ)| =
        |(Algebra.norm ℚ c.val : ℝ)| := by
      rw [map_mul, Rat.cast_mul, abs_mul, abs_norm_unit_eq_one K u, one_mul]
    dsimp only
    rw [hnorm_eq]
    exact hu w
  choose rep hrep_mk hrep_ge using hpick
  exact ⟨c₀, rep, hc₀_pos, hrep_mk, hrep_ge⟩

private def pairOrbitSplitInv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (rep : NonzeroOrbit K I → NonzeroElem K I) :
    NonzeroOrbit K I ⊕ (NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K)) → PairOrbit K I :=
  Sum.elim
    (Quotient.lift
      (fun d : NonzeroElem K I ↦
        Quotient.mk (pairSetoid K I) ⟨(0, d.val), Submodule.zero_mem _, d.property.1,
          fun h ↦ d.property.2 (congr_arg Prod.snd h)⟩)
      fun d₁ d₂ ⟨u, hu⟩ ↦ Quotient.sound ⟨u, by simp, hu⟩)
    (fun ⟨q, d⟩ ↦
      Quotient.mk (pairSetoid K I) ⟨((rep q).val, d.val), (rep q).property.1, d.property,
        fun h ↦ (rep q).property.2 (congr_arg Prod.fst h)⟩)

omit [NumberField K] [IsTotallyReal K] in
private lemma pairOrbitSplitInv_bijective (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (rep : NonzeroOrbit K I → NonzeroElem K I)
    (hrep : ∀ q, Quotient.mk (nonzeroSetoid K I) (rep q) = q) :
    Function.Bijective (pairOrbitSplitInv K I rep) := by
  classical
  constructor
  · intro x y h
    rcases x with q₁ | ⟨q₁, d₁⟩ <;> rcases y with q₂ | ⟨q₂, d₂⟩
    · refine congr_arg Sum.inl ?_
      refine Quotient.inductionOn₂ q₁ q₂ (fun c₁ c₂ h ↦ ?_) h
      rcases Quotient.exact h with ⟨u, _, h2⟩
      exact Quotient.sound ⟨u, h2⟩
    · exfalso
      refine Quotient.inductionOn q₁ (fun c₁ h ↦ ?_) h
      rcases Quotient.exact h with ⟨u, h1, _⟩
      simp only [mul_zero] at h1
      exact (rep q₂).property.2 h1.symm
    · exfalso
      refine Quotient.inductionOn q₂ (fun c₂ h ↦ ?_) h
      rcases Quotient.exact h with ⟨u, h1, _⟩
      have hu0 : ((u : 𝓞 K) : K) ≠ 0 :=
        (map_ne_zero_iff (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective _ _)).mpr
          u.ne_zero
      exact mul_ne_zero hu0 (rep q₁).property.2 h1
    · refine congr_arg Sum.inr ?_
      rcases Quotient.exact h with ⟨u, h1, h2⟩
      have hq : q₁ = q₂ := by
        rw [← hrep q₁, ← hrep q₂]
        exact Quotient.sound ⟨u, h1⟩
      subst hq
      have hu1 : ((u : 𝓞 K) : K) = 1 :=
        mul_right_cancel₀ (rep q₁).property.2 (by simpa using h1)
      have hd : d₁ = d₂ := Subtype.ext (by simpa [hu1] using h2)
      exact Prod.ext rfl hd
  · intro p
    refine Quotient.inductionOn p fun x ↦ ?_
    by_cases hc : x.val.1 = 0
    · have hd0 : x.val.2 ≠ 0 := fun hd ↦ x.property.2.2 (Prod.ext hc hd)
      refine ⟨Sum.inl (Quotient.mk (nonzeroSetoid K I) ⟨x.val.2, x.property.2.1, hd0⟩), ?_⟩
      apply Quotient.sound
      exact ⟨1, by simp [hc], by simp⟩
    · let q : NonzeroOrbit K I := Quotient.mk (nonzeroSetoid K I) ⟨x.val.1, x.property.1, hc⟩
      have hrel : Quotient.mk (nonzeroSetoid K I) (rep q) =
          Quotient.mk (nonzeroSetoid K I) ⟨x.val.1, x.property.1, hc⟩ := hrep q
      rcases Quotient.exact hrel with ⟨u, hu⟩
      have hmem : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * x.val.2 ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [show (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * x.val.2 = ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) • x.val.2 from
          (Algebra.smul_def _ _).symm]
        exact Submodule.smul_mem _ _ x.property.2.1
      refine ⟨Sum.inr (q, ⟨(((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * x.val.2, hmem⟩), ?_⟩
      apply Quotient.sound
      refine ⟨u, hu, ?_⟩
      have hinv : (((u : (𝓞 K)ˣ) : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
        norm_cast; exact Units.mul_inv u
      rw [← mul_assoc, hinv, one_mul]

private def pairOrbitSplit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (rep : NonzeroOrbit K I → NonzeroElem K I)
    (hrep : ∀ q, Quotient.mk (nonzeroSetoid K I) (rep q) = q) :
    PairOrbit K I ≃ NonzeroOrbit K I ⊕ (NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K)) :=
  (Equiv.ofBijective (pairOrbitSplitInv K I rep) (pairOrbitSplitInv_bijective K I rep hrep)).symm

private lemma norm_eisensteinTerm_eq (m : ℕ) (s : ℝ) (τ : ℍ) {c d : K}
    (hcd : c ≠ 0 ∨ d ≠ 0) :
    ‖eisensteinTerm K m s τ c d‖ =
      ∏ w : InfinitePlace K,
        ((realPlaceHom K w c * τ.re + realPlaceHom K w d) ^ 2 +
          (realPlaceHom K w c * τ.im) ^ 2) ^ (-(m : ℝ) - s) := by
  dsimp only [eisensteinTerm]
  rw [norm_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  let z : ℂ := (realPlaceHom K w c : ℂ) * (τ : ℂ) + (realPlaceHom K w d : ℂ)
  have hre : z.re = realPlaceHom K w c * τ.re + realPlaceHom K w d := by simp [z]
  have him : z.im = realPlaceHom K w c * τ.im := by simp [z]
  have hnormSq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hz_ne : z ≠ 0 := by
    intro h0
    rcases hcd with hc | hd
    · have hc0 : realPlaceHom K w c ≠ 0 :=
        (map_ne_zero_iff (realPlaceHom K w) (realPlaceHom K w).injective).mpr hc
      have him0 : realPlaceHom K w c * τ.im = 0 := by
        rw [← him, h0, Complex.zero_im]
      exact mul_ne_zero hc0 τ.im_pos.ne' him0
    · by_cases hc : c = 0
      · subst hc
        have hd0 : realPlaceHom K w d ≠ 0 :=
          (map_ne_zero_iff (realPlaceHom K w) (realPlaceHom K w).injective).mpr hd
        have hre0 : realPlaceHom K w d = 0 := by
          have := hre
          rw [h0, Complex.zero_re, map_zero, zero_mul, zero_add] at this
          exact this.symm
        exact hd0 hre0
      · have hc0 : realPlaceHom K w c ≠ 0 :=
          (map_ne_zero_iff (realPlaceHom K w) (realPlaceHom K w).injective).mpr hc
        have him0 : realPlaceHom K w c * τ.im = 0 := by
          rw [← him, h0, Complex.zero_im]
        exact mul_ne_zero hc0 τ.im_pos.ne' him0
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  rw [← hre, ← him, hnormSq, norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← Real.rpow_intCast ‖z‖, ← Real.rpow_add hz_pos,
    ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz_pos.le]
  congr 1
  push_cast; ring

/-! ### Inverse different ideals and Poisson decomposition for `0 < s ≤ 1` -/

/-- The subtype of nonzero elements of the inverse different `𝔡_K⁻¹`. -/
abbrev NonzeroInvDifferent :=
  {ν : ↥(((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) //
    ν.val ≠ 0}

omit [IsTotallyReal K] in
private lemma exists_coeIdeal_eq_span_mul_different (ν : NonzeroInvDifferent K) :
    ∃ 𝔄 : (Ideal (𝓞 K))⁰,
      (𝔄.val : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ ν.val.val *
          (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) := by
  have hsp : FractionalIdeal.spanSingleton (𝓞 K)⁰ ν.val.val ≤
      ((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr ν.val.property
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ ν.val.val *
      (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    calc
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ν.val.val * (differentUnit K : FractionalIdeal (𝓞 K)⁰ K)
          ≤ (((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
              (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) := by gcongr
      _ = 1 := by exact_mod_cast Units.inv_mul (differentUnit K)
  obtain ⟨𝔄, h𝔄⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have h𝔄_ne : 𝔄 ≠ 0 := by
    intro h0
    rw [h0, Ideal.zero_eq_bot, FractionalIdeal.coeIdeal_bot] at h𝔄
    have hne : FractionalIdeal.spanSingleton (𝓞 K)⁰ ν.val.val *
        (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ν.property)
          (differentUnit K).ne_zero
    exact hne h𝔄.symm
  exact ⟨⟨𝔄, mem_nonZeroDivisors_of_ne_zero h𝔄_ne⟩, h𝔄⟩

/-- For a nonzero element `ν ∈ 𝔡_K⁻¹`, the nonzero integral ideal `ν 𝔡_K` of `𝓞 K`. -/
def integralDifferentMul (ν : NonzeroInvDifferent K) : (Ideal (𝓞 K))⁰ :=
  Classical.choose (exists_coeIdeal_eq_span_mul_different K ν)

omit [IsTotallyReal K] in
/-- As a fractional ideal, `integralDifferentMul K ν` equals `(ν) * 𝔡_K`. -/
@[simp]
theorem coeIdeal_integralDifferentMul (ν : NonzeroInvDifferent K) :
    ((integralDifferentMul K ν).val : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ν.val.val *
        (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) :=
  Classical.choose_spec (exists_coeIdeal_eq_span_mul_different K ν)

omit [IsTotallyReal K] in
/-- The absolute norm of `ν 𝔡_K` equals `|N(ν)| * N(𝔡_K)`. -/
@[simp]
theorem absNorm_integralDifferentMul (ν : NonzeroInvDifferent K) :
    (Ideal.absNorm (integralDifferentMul K ν).val : ℝ) =
      |(Algebra.norm ℚ ν.val.val : ℝ)| *
        (FractionalIdeal.absNorm (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  have hq := congr_arg (FractionalIdeal.absNorm (R := 𝓞 K) (K := K))
    (coeIdeal_integralDifferentMul K ν)
  rw [FractionalIdeal.coeIdeal_absNorm, map_mul, FractionalIdeal.absNorm_span_singleton] at hq
  have hr : ((Ideal.absNorm (integralDifferentMul K ν).val : ℚ) : ℝ) =
      ((|Algebra.norm ℚ ν.val.val| *
        FractionalIdeal.absNorm (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) := by
    exact_mod_cast hq
  simpa [Rat.cast_abs] using hr

private lemma eisensteinTerm_zero_left (m : ℕ) (s : ℝ) (τ : ℍ) {d : K} (hd : d ≠ 0) :
    eisensteinTerm K m s τ 0 d =
      ((|(Algebra.norm ℚ d : ℝ)| ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) := by
  dsimp only [eisensteinTerm]
  have hterm : ∀ w : InfinitePlace K,
      ((realPlaceHom K w 0 : ℂ) * (τ : ℂ) + (realPlaceHom K w d : ℂ)) ^ (-(2 * (m : ℤ))) *
        ((‖(realPlaceHom K w 0 : ℂ) * (τ : ℂ) + (realPlaceHom K w d : ℂ)‖ ^ (-2 * s) : ℝ) : ℂ) =
      ((|realPlaceHom K w d| ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) := fun w ↦ by
    have hdw_ne : realPlaceHom K w d ≠ 0 :=
      (map_ne_zero_iff (realPlaceHom K w) (realPlaceHom K w).injective).mpr hd
    have habs_pos : 0 < |realPlaceHom K w d| := abs_pos.mpr hdw_ne
    simp only [map_zero, Complex.ofReal_zero, zero_mul, zero_add, Complex.norm_real,
      Real.norm_eq_abs]
    have hpow : (realPlaceHom K w d : ℂ) ^ (-(2 * (m : ℤ))) =
        ((|realPlaceHom K w d| ^ (-(2 * (m : ℝ))) : ℝ) : ℂ) := by
      rw [zpow_neg, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        ← Complex.ofReal_pow, Real.rpow_neg habs_pos.le,
        show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
        show (realPlaceHom K w d) ^ (2 * m) = |realPlaceHom K w d| ^ (2 * m) by
          rw [pow_mul, pow_mul, sq_abs], Complex.ofReal_inv]
    rw [hpow, ← Complex.ofReal_mul, ← Real.rpow_add habs_pos, sub_eq_add_neg, neg_mul]
  simp_rw [hterm]
  rw [← Complex.ofReal_prod]
  congr 1
  have hpos : ∀ w : InfinitePlace K, 0 < |realPlaceHom K w d| := fun w ↦
    abs_pos.mpr ((map_ne_zero_iff (realPlaceHom K w) (realPlaceHom K w).injective).mpr hd)
  rw [← prod_abs_realPlaceHom_eq_abs_norm,
    Real.rpow_def_of_pos (Finset.prod_pos fun w _ ↦ hpos w),
    Real.log_prod fun w _ ↦ (hpos w).ne', Finset.sum_mul, Real.exp_sum]
  refine Finset.prod_congr rfl fun w _ ↦ Real.rpow_def_of_pos (hpos w) _

private lemma summable_eisensteinTerm_rep0 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) (τ : ℍ)
    (c₀ : ℝ) (hc₀_pos : 0 < c₀)
    (rep0 : NonzeroOrbit K I → NonzeroElem K I)
    (hrep_mk : ∀ q : NonzeroOrbit K I, Quotient.mk (nonzeroSetoid K I) (rep0 q) = q)
    (hrep_ge : ∀ (q : NonzeroOrbit K I) (w : InfinitePlace K),
      c₀ * |(Algebra.norm ℚ (rep0 q).val : ℝ)| ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
        |realPlaceHom K w (rep0 q).val|) :
    Summable (fun x : NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K) ↦
      eisensteinTerm K m s τ (rep0 x.1).val x.2.val) := by
  let dK := Module.finrank ℚ K
  let NI : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
  have hNI_pos : 0 < NI := absNorm_fractionalIdeal_pos K I
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hσ : 1 < 2 * (m : ℝ) + 2 * s - 1 := by linarith
  let b₀ : ℝ := c₀ * NI ^ ((dK : ℝ)⁻¹) * τ.im
  have hb₀ : 0 < b₀ := by positivity
  obtain ⟨C, _, hC⟩ := tsum_prod_quad_rpow_le_mul_norm K I hm hs0.le τ.re τ.im_pos hb₀
  have hbal_q : ∀ q : NonzeroOrbit K I, ∀ w : InfinitePlace K,
      b₀ ≤ |realPlaceHom K w (rep0 q).val| * τ.im := fun q w ↦ by
    have hnorm_ge : NI ≤ |(Algebra.norm ℚ (rep0 q).val : ℝ)| := by
      rw [abs_norm_eq_absNorm_mul_orbitIdeal K I (rep0 q)]
      calc NI = NI * 1 := (mul_one NI).symm
        _ ≤ NI * _ := mul_le_mul_of_nonneg_left (ideal_absNorm_ge_one K _) hNI_pos.le
    calc
      b₀ = c₀ * NI ^ ((dK : ℝ)⁻¹) * τ.im := rfl
      _ ≤ c₀ * |(Algebra.norm ℚ (rep0 q).val : ℝ)| ^ ((dK : ℝ)⁻¹) * τ.im := by gcongr
      _ ≤ |realPlaceHom K w (rep0 q).val| * τ.im := by gcongr; exact hrep_ge q w
  have hnorm_prod : Summable (fun x : NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K) ↦
      ‖eisensteinTerm K m s τ (rep0 x.1).val x.2.val‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun q ↦ ?_, ?_⟩
    · exact (hC _ (hbal_q q)).1.congr fun d ↦
        (norm_eisensteinTerm_eq K m s τ (Or.inl (rep0 q).property.2)).symm
    · have hdom_q : Summable (fun q : NonzeroOrbit K I ↦
          C * NI ^ (1 - 2 * (m : ℝ) - 2 * s) *
            (Ideal.absNorm (orbitToIdealClass K I q).val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s)) := by
        have h1 : Summable (fun q : NonzeroOrbit K I ↦
            (Ideal.absNorm (orbitToIdealClass K I q).val.val : ℝ) ^ (-(2 * (m : ℝ) + 2 * s - 1))) :=
          (orbitToIdealClass K I).summable_iff.mpr
            (summable_idealClassSet K (g := (ClassGroup.mk K I)⁻¹) hσ)
        exact (h1.congr fun q ↦ by congr 1; ring).mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun q ↦ ?_) hdom_q
      have hts_eq : ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K),
          ‖eisensteinTerm K m s τ (rep0 q).val d.val‖ =
          ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), ∏ w : InfinitePlace K,
            ((realPlaceHom K w (rep0 q).val * τ.re + realPlaceHom K w d.val) ^ 2 +
              (realPlaceHom K w (rep0 q).val * τ.im) ^ 2) ^ (-(m : ℝ) - s) :=
        tsum_congr fun d ↦ norm_eisensteinTerm_eq K m s τ (Or.inl (rep0 q).property.2)
      calc
        ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K),
            ‖eisensteinTerm K m s τ (rep0 q).val d.val‖
            ≤ C * |(Algebra.norm ℚ (rep0 q).val : ℝ)| ^ (1 - 2 * (m : ℝ) - 2 * s) := by
              rw [hts_eq]; exact (hC _ (hbal_q q)).2
        _ = C * NI ^ (1 - 2 * (m : ℝ) - 2 * s) *
              (Ideal.absNorm (orbitToIdealClass K I q).val.val : ℝ) ^ (1 - 2 * (m : ℝ) -
                  2 * s) := by
              rw [abs_norm_eq_absNorm_mul_orbitIdeal K I (rep0 q), hrep_mk q,
                Real.mul_rpow hNI_pos.le (Nat.cast_nonneg _), mul_assoc]
  exact hnorm_prod.of_norm

/-- **Orbit splitting of `heckeEisensteinSeries` for `s > 0`**: for `m ≥ 1` and `s > 0`, there
exist representatives `rep 𝔟 ∈ I \ {0}` for each integral ideal `𝔟` in the class `[I⁻¹]` with
`(𝔟) = (rep 𝔟) I⁻¹` and `|N(rep 𝔟)| = N(I) N(𝔟)` such that `G_{m, I}(τ, s)` splits absolutely into
the `c = 0` partial zeta sum and the `c ≠ 0` iterated sum over `𝔟` and `d ∈ I`. -/
theorem heckeEisensteinSeries_split_orbit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) (τ : ℍ) :
    ∃ rep : IdealClassSet K (ClassGroup.mk K I)⁻¹ → K,
      (∀ 𝔟, rep 𝔟 ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) ∧
      (∀ 𝔟, rep 𝔟 ≠ 0) ∧
      (∀ 𝔟, (𝔟.val.val : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟) *
          ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) ∧
      (∀ 𝔟, |(Algebra.norm ℚ (rep 𝔟) : ℝ)| =
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          (Ideal.absNorm 𝔟.val.val : ℝ)) ∧
      heckeEisensteinSeries K I m s τ =
        ((τ.im ^ (s * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) *
          ((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^
              (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) *
            ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹,
              (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) +
          ∑' 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹,
            ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K),
              eisensteinTerm K m s τ (rep 𝔟) d.val) := by
  let NI : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
  have hNI_pos : 0 < NI := absNorm_fractionalIdeal_pos K I
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  obtain ⟨c₀, rep0, hc₀_pos, hrep_mk, hrep_ge⟩ := balancedRep K I
  let eOrb := orbitToIdealClass K I
  let rep : IdealClassSet K (ClassGroup.mk K I)⁻¹ → K := fun 𝔟 ↦ (rep0 (eOrb.symm 𝔟)).val
  have hrep_mem : ∀ 𝔟, rep 𝔟 ∈ (I : FractionalIdeal (𝓞 K)⁰ K) :=
      fun 𝔟 ↦ (rep0 (eOrb.symm 𝔟)).property.1
  have hrep_ne : ∀ 𝔟, rep 𝔟 ≠ 0 := fun 𝔟 ↦ (rep0 (eOrb.symm 𝔟)).property.2
  have hrep_coe : ∀ 𝔟, (𝔟.val.val : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟) *
        ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := fun 𝔟 ↦ by
    have h1 := coeIdeal_orbitToIdealClass K I (rep0 (eOrb.symm 𝔟))
    rw [hrep_mk (eOrb.symm 𝔟), eOrb.apply_symm_apply 𝔟] at h1
    exact h1
  have hrep_norm : ∀ 𝔟,
      |(Algebra.norm ℚ (rep 𝔟) : ℝ)| = NI * (Ideal.absNorm 𝔟.val.val : ℝ) := fun 𝔟 ↦ by
    have h1 := abs_norm_eq_absNorm_mul_orbitIdeal K I (rep0 (eOrb.symm 𝔟))
    rw [hrep_mk (eOrb.symm 𝔟), eOrb.apply_symm_apply 𝔟] at h1
    exact h1
  refine ⟨rep, hrep_mem, hrep_ne, hrep_coe, hrep_norm, ?_⟩
  let eSplit := pairOrbitSplit K I rep0 hrep_mk
  have htsum_split : ∑' p : PairOrbit K I, eisensteinTermQuot K I m s τ p =
      ∑' x : NonzeroOrbit K I ⊕ (NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K)),
        eisensteinTermQuot K I m s τ (eSplit.symm x) :=
    (eSplit.symm.tsum_eq (fun p ↦ eisensteinTermQuot K I m s τ p)).symm
  have hinl_eq : ∀ q : NonzeroOrbit K I,
      eisensteinTermQuot K I m s τ (eSplit.symm (Sum.inl q)) =
        ((NI ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) *
          (((Ideal.absNorm (eOrb q).val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) := fun q ↦ by
    refine Quotient.inductionOn q fun d ↦ ?_
    change eisensteinTerm K m s τ 0 d.val = _
    rw [eisensteinTerm_zero_left K m s τ d.property.2, abs_norm_eq_absNorm_mul_orbitIdeal K I d,
      Real.mul_rpow hNI_pos.le (Nat.cast_nonneg _), Complex.ofReal_mul]
  have hinl_sum : Summable (fun q : NonzeroOrbit K I ↦
      eisensteinTermQuot K I m s τ (eSplit.symm (Sum.inl q))) := by
    simp_rw [hinl_eq]
    have hσ : 1 < 2 * (m : ℝ) + 2 * s := by linarith
    have hs_real : Summable (fun q : NonzeroOrbit K I ↦
        (Ideal.absNorm (eOrb q).val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s)) := by
      have h1 : Summable (fun q : NonzeroOrbit K I ↦
          (Ideal.absNorm (eOrb q).val.val : ℝ) ^ (-(2 * (m : ℝ) + 2 * s))) :=
        eOrb.summable_iff.mpr (summable_idealClassSet K (g := (ClassGroup.mk K I)⁻¹) hσ)
      exact h1.congr fun q ↦ by congr 1; ring
    exact (Complex.summable_ofReal.mpr hs_real).mul_left _
  have hinr_eq : ∀ x : NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K),
      eisensteinTermQuot K I m s τ (eSplit.symm (Sum.inr x)) =
        eisensteinTerm K m s τ (rep0 x.1).val x.2.val := fun _ ↦ rfl
  have hinr_direct_sum :=
    summable_eisensteinTerm_rep0 K I hm hs0 τ c₀ hc₀_pos rep0 hrep_mk hrep_ge
  have hinr_sum : Summable (fun x : NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K) ↦
      eisensteinTermQuot K I m s τ (eSplit.symm (Sum.inr x))) :=
    hinr_direct_sum.congr fun x ↦ (hinr_eq x).symm
  have hsum_split : (∑' x : NonzeroOrbit K I ⊕
        (NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K)),
      eisensteinTermQuot K I m s τ (eSplit.symm x)) =
      (∑' q : NonzeroOrbit K I, eisensteinTermQuot K I m s τ (eSplit.symm (Sum.inl q))) +
      (∑' x : NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K),
        eisensteinTermQuot K I m s τ (eSplit.symm (Sum.inr x))) :=
    Summable.tsum_sum (f := fun x ↦ eisensteinTermQuot K I m s τ (eSplit.symm x))
      hinl_sum hinr_sum
  have hpart1 : (∑' q : NonzeroOrbit K I,
        eisensteinTermQuot K I m s τ (eSplit.symm (Sum.inl q))) =
      ((NI ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) *
        ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹,
          (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) := by
    calc
      ∑' q : NonzeroOrbit K I, eisensteinTermQuot K I m s τ (eSplit.symm (Sum.inl q))
          = ∑' q : NonzeroOrbit K I, ((NI ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) *
              (((Ideal.absNorm (eOrb q).val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) :=
            tsum_congr hinl_eq
      _ = ((NI ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) *
            ∑' q : NonzeroOrbit K I,
              (((Ideal.absNorm (eOrb q).val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) :=
            tsum_mul_left
      _ = ((NI ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) *
            ((∑' q : NonzeroOrbit K I,
              (Ideal.absNorm (eOrb q).val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) := by
            rw [Complex.ofReal_tsum]
      _ = ((NI ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) *
            ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹,
              (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) := by
            rw [eOrb.tsum_eq (fun 𝔟 ↦ (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s))]
  have hpart2 : (∑' x : NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K),
        eisensteinTermQuot K I m s τ (eSplit.symm (Sum.inr x))) =
      ∑' 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹,
        ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K),
          eisensteinTerm K m s τ (rep 𝔟) d.val := by
    calc
      ∑' x : NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K),
          eisensteinTermQuot K I m s τ (eSplit.symm (Sum.inr x))
          = ∑' x : NonzeroOrbit K I × ↥(I : FractionalIdeal (𝓞 K)⁰ K),
              eisensteinTerm K m s τ (rep0 x.1).val x.2.val :=
            tsum_congr hinr_eq
      _ = ∑' q : NonzeroOrbit K I, ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K),
            eisensteinTerm K m s τ (rep0 q).val d.val :=
            hinr_direct_sum.tsum_prod'
              (fun q ↦ hinr_direct_sum.comp_injective (Prod.mk_right_injective q))
      _ = ∑' 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹,
            ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K),
              eisensteinTerm K m s τ (rep 𝔟) d.val :=
            (eOrb.symm.tsum_eq (fun q ↦
              ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), eisensteinTerm K m s τ
                  (rep0 q).val d.val)).symm
  dsimp only [heckeEisensteinSeries]
  rw [htsum_split, hsum_split, hpart1, hpart2]

end PaperLib.KlingenSiegel
