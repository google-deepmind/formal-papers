module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Common-Root, Complex Poisson, and Modular Reduction Theory of Resultants

This module develops reusable Layer 3 resultant infrastructure connecting common roots over
algebraic closures, Poisson's complex absolute-value product formula, and modular prime-divisibility
reductions over `ℤ[X]`:

1. **Common-root characterization over fields**: for polynomials `f, g : K[X]` over a field `K`
   that are not both zero, `f.resultant g = 0` holds if and only if `f` and `g` share a root in an
   algebraically closed extension `L` of `K`
   (`Polynomial.resultant_eq_zero_iff_exists_aeval_eq_zero_of_isAlgClosed`), specialized to
   `AlgebraicClosure K` (`Polynomial.resultant_eq_zero_iff_exists_aeval_eq_zero`) and to `K`
   itself when `K` is algebraically closed (`Polynomial.resultant_eq_zero_iff_exists_isRoot`).
2. **Complex Poisson absolute-value product formulas**: over any algebraically closed normed field
   `L`, `‖f.resultant g‖ = ‖g.leadingCoeff‖ ^ f.natDegree * (g.roots.map fun α ↦ ‖f.eval α‖).prod`
   (`Polynomial.norm_resultant_eq_norm_leadingCoeff_pow_mul_prod_norm_eval`), specializing over
   `ℂ` for monic `g` to `‖f.resultant g‖ = (g.roots.map fun α ↦ ‖f.eval α‖).prod`
   (`Polynomial.norm_resultant_eq_prod_norm_eval`), for arbitrary coefficient homomorphisms into `L`
   with monic `g` (`Polynomial.norm_map_resultant_eq_prod_norm_eval`), and for integer polynomials
   (`Polynomial.abs_resultant_int_eq_abs_leadingCoeff_pow_mul_prod_norm_eval`,
   `Polynomial.abs_resultant_int_eq_prod_norm_eval`).
3. **Modular reduction of resultants**: if `φ : R →+* F` maps into a field `F`, `f, g : R[X]`
   satisfy `0 < f.natDegree ∨ 0 < g.natDegree`, and `f.map φ` and `g.map φ` share a root in a
   field extension `K` of `F`, then `φ (f.resultant g) = 0`
   (`Polynomial.map_resultant_eq_zero_of_common_root`). Specializing to `ℤ →+* ZMod p` yields
   `(p : ℤ) ∣ f.resultant g` (`Polynomial.prime_dvd_resultant_of_common_root`,
   `Polynomial.prime_dvd_resultant_of_exists_aeval_eq_zero`), together with a full equivalence when
   `p` does not divide at least one leading coefficient
   (`Polynomial.prime_dvd_resultant_iff_exists_aeval_eq_zero_of_not_dvd_leadingCoeff`).
4. **Witnesses and boundary sharpness**: concrete verification of `3 ∣ (X - 2).resultant (X^2 - 7)`
   via the shared root `2` in `ZMod 3` (`Polynomial.prime_three_dvd_resultant_witness`), failure of
   divisibility for constants `f = C 2, g = C 2` at `p = 2` despite shared root `0` mod `2`
   (`Polynomial.not_prime_dvd_resultant_C_two`), nonvanishing of `(0 : ℚ[X]).resultant 0`, common
   roots at infinity when both leading coefficients vanish mod `2`, and a concrete complex Poisson
   witness.

## Main declarations

- `Polynomial.resultant_eq_zero_iff_exists_aeval_eq_zero_of_isAlgClosed`,
  `Polynomial.resultant_eq_zero_iff_exists_aeval_eq_zero`,
  `Polynomial.resultant_eq_zero_iff_exists_isRoot`.
- `Polynomial.norm_resultant_eq_norm_leadingCoeff_pow_mul_prod_norm_eval`,
  `Polynomial.norm_resultant_eq_prod_norm_eval`,
  `Polynomial.norm_map_resultant_eq_prod_norm_eval`,
  `Polynomial.abs_resultant_int_eq_abs_leadingCoeff_pow_mul_prod_norm_eval`,
  `Polynomial.abs_resultant_int_eq_prod_norm_eval`.
- `Polynomial.map_resultant_eq_zero_of_common_root`,
  `Polynomial.prime_dvd_resultant_of_common_root`,
  `Polynomial.prime_dvd_resultant_of_exists_aeval_eq_zero`,
  `Polynomial.prime_dvd_resultant_iff_exists_aeval_eq_zero_of_not_dvd_leadingCoeff`.
- `Polynomial.prime_three_dvd_resultant_witness`,
  `Polynomial.not_prime_dvd_resultant_C_two`,
  `Polynomial.not_resultant_zero_zero_eq_zero`,
  `Polynomial.prime_two_dvd_resultant_without_affine_root`,
  `Polynomial.abs_resultant_int_poisson_witness`.

## References

* Giulio Malavolta, Alon Rosen, *Uncertainty Principles for the Number Theoretic Transform*,
  arXiv:2606.08662 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

/-! ### Common-Root Characterization over Fields -/

section CommonRoot

/-- Over a field `K`, if `f, g : K[X]` are not both zero, then `f.resultant g = 0` if and only
if `f` and `g` share a root in a given algebraically closed field extension `L` of `K`. -/
theorem resultant_eq_zero_iff_exists_aeval_eq_zero_of_isAlgClosed
    {K : Type*} [Field K] (L : Type*) [Field L] [IsAlgClosed L] [Algebra K L]
    {f g : K[X]} (h : f ≠ 0 ∨ g ≠ 0) :
    f.resultant g = 0 ↔ ∃ α : L, aeval α f = 0 ∧ aeval α g = 0 := by
  classical
  rw [resultant_eq_zero_iff, and_iff_right h]
  constructor
  · intro hnc
    let d := EuclideanDomain.gcd f g
    have hd_nunit : ¬ IsUnit d := by
      rwa [EuclideanDomain.gcd_isUnit_iff]
    have hd_deg : d.degree ≠ 0 := fun hd0 ↦ hd_nunit (isUnit_iff_degree_eq_zero.mpr hd0)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero L d hd_deg
    exact ⟨α, root_left_of_root_gcd hα, root_right_of_root_gcd hα⟩
  · rintro ⟨α, hfα, hgα⟩ ⟨a, b, hab⟩
    have h1 := congrArg (aeval α) hab
    simp only [map_add, map_mul, hfα, hgα, mul_zero, add_zero, map_one] at h1
    exact zero_ne_one h1

/-- Over a field `K`, if `f, g : K[X]` are not both zero, then `f.resultant g = 0` if and only
if `f` and `g` share a root in `AlgebraicClosure K`. -/
theorem resultant_eq_zero_iff_exists_aeval_eq_zero
    {K : Type*} [Field K] {f g : K[X]} (h : f ≠ 0 ∨ g ≠ 0) :
    f.resultant g = 0 ↔ ∃ α : AlgebraicClosure K, aeval α f = 0 ∧ aeval α g = 0 :=
  resultant_eq_zero_iff_exists_aeval_eq_zero_of_isAlgClosed (AlgebraicClosure K) h

/-- Over an algebraically closed field `K`, if `f, g : K[X]` are not both zero, then
`f.resultant g = 0` if and only if `f` and `g` have a common root in `K`. -/
theorem resultant_eq_zero_iff_exists_isRoot
    {K : Type*} [Field K] [IsAlgClosed K] {f g : K[X]} (h : f ≠ 0 ∨ g ≠ 0) :
    f.resultant g = 0 ↔ ∃ α : K, f.IsRoot α ∧ g.IsRoot α := by
  simpa [IsRoot, aeval_def, eval₂_id] using
    resultant_eq_zero_iff_exists_aeval_eq_zero_of_isAlgClosed K h

end CommonRoot

/-! ### Complex Poisson Absolute-Value Product Formulas -/

section Poisson

/-- Over any algebraically closed normed field `L`, the norm of `f.resultant g` equals
`‖g.leadingCoeff‖ ^ f.natDegree` times the product of `‖f.eval α‖` over the roots `α` of `g`
counted with multiplicity. -/
theorem norm_resultant_eq_norm_leadingCoeff_pow_mul_prod_norm_eval
    {L : Type*} [NormedField L] [IsAlgClosed L] (f g : L[X]) :
    ‖f.resultant g‖ =
      ‖g.leadingCoeff‖ ^ f.natDegree * (g.roots.map fun α ↦ ‖f.eval α‖).prod := by
  rw [resultant_comm, resultant_eq_prod_eval g f f.natDegree le_rfl (IsAlgClosed.splits g)]
  simp [norm_mul, norm_pow, Multiset.norm_prod_map]

/-- **Poisson's complex product formula**: for `f, g : ℂ[X]` with `g` monic, `‖f.resultant g‖`
equals the product of `‖f.eval α‖` over the complex roots `α` of `g` counted with multiplicity. -/
theorem norm_resultant_eq_prod_norm_eval {f g : ℂ[X]} (hg : g.Monic) :
    ‖f.resultant g‖ = (g.roots.map fun α ↦ ‖f.eval α‖).prod := by
  rw [norm_resultant_eq_norm_leadingCoeff_pow_mul_prod_norm_eval, hg.leadingCoeff, norm_one,
    one_pow, one_mul]

/-- For a ring homomorphism `φ : R →+* L` into an algebraically closed normed field `L` and
polynomials `f, g : R[X]` with `g` monic, `‖φ (f.resultant g)‖` equals the product of
`‖(f.map φ).eval α‖` over the roots `α` of `g.map φ` in `L`, even if `φ` drops the degree of
`f`. -/
theorem norm_map_resultant_eq_prod_norm_eval {R L : Type*} [CommRing R] [NormedField L]
    [IsAlgClosed L] (φ : R →+* L) {f g : R[X]} (hg : g.Monic) :
    ‖φ (f.resultant g)‖ = ((g.map φ).roots.map fun α ↦ ‖(f.map φ).eval α‖).prod := by
  rw [← resultant_map_map, resultant_comm, ← hg.natDegree_map φ,
    (hg.map φ).resultant_of_le natDegree_map_le,
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    (hg.map φ).leadingCoeff]
  simp [Multiset.norm_prod_map]

/-- For arbitrary integer polynomials `f, g : ℤ[X]`, `|(f.resultant g : ℝ)|` equals
`|(g.leadingCoeff : ℝ)| ^ f.natDegree` times the product of `‖(f.map (Int.castRingHom ℂ)).eval α‖`
over the complex roots `α` of `g.map (Int.castRingHom ℂ)` counted with multiplicity. -/
theorem abs_resultant_int_eq_abs_leadingCoeff_pow_mul_prod_norm_eval (f g : ℤ[X]) :
    |(f.resultant g : ℝ)| =
      |(g.leadingCoeff : ℝ)| ^ f.natDegree *
        ((g.map (Int.castRingHom ℂ)).roots.map
          fun α ↦ ‖(f.map (Int.castRingHom ℂ)).eval α‖).prod := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  rw [← Complex.norm_intCast, ← eq_intCast (Int.castRingHom ℂ),
    ← resultant_map_of_natDegree_eq (Int.castRingHom ℂ)
      (natDegree_map_eq_of_injective hinj f) (natDegree_map_eq_of_injective hinj g),
    norm_resultant_eq_norm_leadingCoeff_pow_mul_prod_norm_eval,
    leadingCoeff_map_of_injective hinj, natDegree_map_eq_of_injective hinj,
    eq_intCast, Complex.norm_intCast]

/-- **Poisson's product formula for integer polynomials**: for `f, g : ℤ[X]` with `g` monic,
`|(f.resultant g : ℝ)|` equals the product of `‖(f.map (Int.castRingHom ℂ)).eval α‖` over the
complex roots `α` of `g.map (Int.castRingHom ℂ)` counted with multiplicity. -/
theorem abs_resultant_int_eq_prod_norm_eval {f g : ℤ[X]} (hg : g.Monic) :
    |(f.resultant g : ℝ)| =
      ((g.map (Int.castRingHom ℂ)).roots.map
        fun α ↦ ‖(f.map (Int.castRingHom ℂ)).eval α‖).prod := by
  rw [← Complex.norm_intCast, ← eq_intCast (Int.castRingHom ℂ)]
  exact norm_map_resultant_eq_prod_norm_eval (Int.castRingHom ℂ) hg

end Poisson

/-! ### Modular Reduction of Resultants -/

section ModularReduction

/-- If `φ : R →+* F` maps into a field `F`, `f, g : R[X]` satisfy
`0 < f.natDegree ∨ 0 < g.natDegree`, and `f.map φ` and `g.map φ` share a root `α` in a field
extension `K` of `F`, then `φ (f.resultant g) = 0`. -/
theorem map_resultant_eq_zero_of_common_root
    {R F K : Type*} [CommRing R] [Field F] [Field K] [Algebra F K]
    (φ : R →+* F) {f g : R[X]} (hdeg : 0 < f.natDegree ∨ 0 < g.natDegree)
    {α : K} (hf : aeval α (f.map φ) = 0) (hg : aeval α (g.map φ) = 0) :
    φ (f.resultant g) = 0 := by
  rw [← resultant_map_map]
  set f' := f.map φ
  set g' := g.map φ
  have hdeg_pos_of_ne : ∀ {p : R[X]},
      p.map φ ≠ 0 → aeval α (p.map φ) = 0 → 0 < (p.map φ).natDegree := by
    intro p hp hα
    by_contra! hp0
    have hpz : (p.map φ).natDegree = 0 := Nat.le_zero.mp hp0
    rw [eq_C_of_natDegree_eq_zero hpz, aeval_C, map_eq_zero] at hα
    exact hp (by rw [eq_C_of_natDegree_eq_zero hpz, hα, map_zero])
  by_cases hf0 : f' = 0 <;> by_cases hg0 : g' = 0
  · rw [hf0, hg0, resultant_zero_zero, zero_pow (by omega)]
  · have hg_pos : 0 < g'.natDegree := hdeg_pos_of_ne hg0 hg
    have hgn_ne : g.natDegree ≠ 0 := by
      have hle : g'.natDegree ≤ g.natDegree := natDegree_map_le
      omega
    rw [hf0, resultant_zero_left, zero_pow hgn_ne, zero_mul]
  · have hf_pos : 0 < f'.natDegree := hdeg_pos_of_ne hf0 hf
    have hfn_ne : f.natDegree ≠ 0 := by
      have hle : f'.natDegree ≤ f.natDegree := natDegree_map_le
      omega
    rw [hg0, resultant_zero_right, zero_pow hfn_ne, zero_mul]
  · have hnc : ¬ IsCoprime f' g' := by
      rintro ⟨a, b, hab⟩
      have h1 := congrArg (aeval α) hab
      simp only [map_add, map_mul, hf, hg, mul_zero, add_zero, map_one] at h1
      exact zero_ne_one h1
    have hres0 : f'.resultant g' = 0 :=
      resultant_eq_zero_iff.mpr ⟨Or.inl hf0, hnc⟩
    have hf_le : f'.natDegree ≤ f.natDegree := natDegree_map_le
    have hg_le : g'.natDegree ≤ g.natDegree := natDegree_map_le
    rw [← Nat.add_sub_of_le hf_le, resultant_add_left_deg _ _ _ _ _ le_rfl,
      ← Nat.add_sub_of_le hg_le, resultant_add_right_deg _ _ _ _ _ le_rfl, hres0]
    ring

/-- **Modular reduction of integer resultants**: for `f, g : ℤ[X]` with
`0 < f.natDegree ∨ 0 < g.natDegree` and a prime `p`, if the reductions of `f` and `g` modulo `p`
share a root in some field extension `K` of `ZMod p`, then `(p : ℤ) ∣ f.resultant g`. -/
theorem prime_dvd_resultant_of_common_root {f g : ℤ[X]} (p : ℕ) [Fact p.Prime]
    (hdeg : 0 < f.natDegree ∨ 0 < g.natDegree)
    {K : Type*} [Field K] [Algebra (ZMod p) K] {α : K}
    (hf : aeval α (f.map (Int.castRingHom (ZMod p))) = 0)
    (hg : aeval α (g.map (Int.castRingHom (ZMod p))) = 0) :
    (p : ℤ) ∣ f.resultant g := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact map_resultant_eq_zero_of_common_root (Int.castRingHom (ZMod p)) hdeg hf hg

/-- Specialization of `Polynomial.prime_dvd_resultant_of_common_root` to common roots in
`AlgebraicClosure (ZMod p)`. -/
theorem prime_dvd_resultant_of_exists_aeval_eq_zero {f g : ℤ[X]} (p : ℕ) [Fact p.Prime]
    (hdeg : 0 < f.natDegree ∨ 0 < g.natDegree)
    (hroot : ∃ α : AlgebraicClosure (ZMod p),
      aeval α (f.map (Int.castRingHom (ZMod p))) = 0 ∧
      aeval α (g.map (Int.castRingHom (ZMod p))) = 0) :
    (p : ℤ) ∣ f.resultant g := by
  obtain ⟨α, hf, hg⟩ := hroot
  exact prime_dvd_resultant_of_common_root p hdeg hf hg

private lemma prime_dvd_resultant_iff_of_not_dvd_left {f g : ℤ[X]} (p : ℕ) [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    (p : ℤ) ∣ f.resultant g ↔
      ∃ α : AlgebraicClosure (ZMod p),
        aeval α (f.map (Int.castRingHom (ZMod p))) = 0 ∧
        aeval α (g.map (Int.castRingHom (ZMod p))) = 0 := by
  set φ := Int.castRingHom (ZMod p)
  have hlc' : φ f.leadingCoeff ≠ 0 := by
    simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using hlc
  have hfdeg : (f.map φ).natDegree = f.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φ hlc'
  have hfne : f.map φ ≠ 0 := by
    intro h0
    apply hlc'
    change φ (f.coeff f.natDegree) = 0
    rw [← coeff_map, h0, coeff_zero]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast φ, ← resultant_map_map,
    ← hfdeg, ← Nat.add_sub_of_le (natDegree_map_le : (g.map φ).natDegree ≤ g.natDegree),
    resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree, mul_eq_zero]
  have hpow : (f.map φ).leadingCoeff ^ (g.natDegree - (g.map φ).natDegree) ≠ 0 :=
    pow_ne_zero _ (leadingCoeff_ne_zero.mpr hfne)
  rw [or_iff_right hpow]
  exact resultant_eq_zero_iff_exists_aeval_eq_zero (Or.inl hfne)

/-- If a prime `p` does not divide at least one of the leading coefficients of `f, g : ℤ[X]`
(in particular, if either `f` or `g` is monic), then `(p : ℤ) ∣ f.resultant g` if and only if the
reductions of `f` and `g` modulo `p` share a root in `AlgebraicClosure (ZMod p)`. -/
theorem prime_dvd_resultant_iff_exists_aeval_eq_zero_of_not_dvd_leadingCoeff
    {f g : ℤ[X]} (p : ℕ) [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff ∨ ¬ (p : ℤ) ∣ g.leadingCoeff) :
    (p : ℤ) ∣ f.resultant g ↔
      ∃ α : AlgebraicClosure (ZMod p),
        aeval α (f.map (Int.castRingHom (ZMod p))) = 0 ∧
        aeval α (g.map (Int.castRingHom (ZMod p))) = 0 := by
  rcases hlc with hlf | hlg
  · exact prime_dvd_resultant_iff_of_not_dvd_left p hlf
  · have hcomm : (p : ℤ) ∣ f.resultant g ↔ (p : ℤ) ∣ g.resultant f := by
      rw [resultant_comm]
      exact (isUnit_one.neg.pow _).dvd_mul_left
    rw [hcomm, prime_dvd_resultant_iff_of_not_dvd_left p hlg]
    constructor <;> rintro ⟨α, h1, h2⟩ <;> exact ⟨α, h2, h1⟩

end ModularReduction

/-! ### Positive and Boundary Sharpness Witnesses -/

section Witnesses

/-- Positive modular resultant witness: `X - 2` and `X ^ 2 - 7` over `ℤ` share the root `2`
modulo `3`, and `(3 : ℤ) ∣ (X - 2 : ℤ[X]).resultant (X ^ 2 - 7)`. -/
theorem prime_three_dvd_resultant_witness :
    (∃ α : AlgebraicClosure (ZMod 3),
      aeval α ((X - 2 : ℤ[X]).map (Int.castRingHom (ZMod 3))) = 0 ∧
      aeval α ((X ^ 2 - 7 : ℤ[X]).map (Int.castRingHom (ZMod 3))) = 0) ∧
    (3 : ℤ) ∣ (X - 2 : ℤ[X]).resultant (X ^ 2 - 7) := by
  have h3 : (2 ^ 2 - 7 : ZMod 3) = 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let α : AlgebraicClosure (ZMod 3) := algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)) 2
  have hf : aeval α ((X - 2 : ℤ[X]).map (Int.castRingHom (ZMod 3))) = 0 := by
    rw [Polynomial.map_sub, map_X, ← coe_mapRingHom, map_ofNat, map_sub, aeval_X, map_ofNat,
      show α = 2 from map_ofNat _ 2, sub_self]
  have hg : aeval α ((X ^ 2 - 7 : ℤ[X]).map (Int.castRingHom (ZMod 3))) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, ← coe_mapRingHom, map_ofNat, map_sub,
      map_pow, aeval_X, map_ofNat]
    have halg : α ^ 2 - 7 = algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)) (2 ^ 2 - 7) := by
      simp only [α, map_sub, map_pow, map_ofNat]
    rw [halg, h3, map_zero]
  have hdeg : 0 < (X - 2 : ℤ[X]).natDegree ∨ 0 < (X ^ 2 - 7 : ℤ[X]).natDegree := by
    left
    rw [show (2 : ℤ[X]) = C (2 : ℤ) from rfl, natDegree_X_sub_C]
    exact Nat.zero_lt_one
  exact ⟨⟨α, hf, hg⟩, prime_dvd_resultant_of_common_root 3 hdeg hf hg⟩

/-- Boundary sharpness witness for `Polynomial.prime_dvd_resultant_of_common_root`: the constant
polynomials `C 2` and `C 2` in `ℤ[X]` share the root `0` in `AlgebraicClosure (ZMod 2)` (both
reduce to `0` mod `2`), yet `¬ (2 : ℤ) ∣ (C (2 : ℤ)).resultant (C (2 : ℤ))` since their
resultant equals `1`. Thus the hypothesis `0 < f.natDegree ∨ 0 < g.natDegree` is sharp. -/
theorem not_prime_dvd_resultant_C_two :
    aeval (0 : AlgebraicClosure (ZMod 2)) ((C (2 : ℤ)).map (Int.castRingHom (ZMod 2))) = 0 ∧
      ¬ (2 : ℤ) ∣ (C (2 : ℤ)).resultant (C (2 : ℤ)) := by
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  refine ⟨?_, by simp⟩
  rw [map_C, eq_intCast, h2, map_zero, map_zero]

/-- Boundary sharpness witness for `Polynomial.resultant_eq_zero_iff_exists_aeval_eq_zero`: the
zero polynomials over `ℚ` share `0 : AlgebraicClosure ℚ` as a root, yet
`(0 : ℚ[X]).resultant (0 : ℚ[X]) ≠ 0`. -/
theorem not_resultant_zero_zero_eq_zero :
    (0 : ℚ[X]).resultant (0 : ℚ[X]) ≠ 0 ∧
      ∃ α : AlgebraicClosure ℚ, aeval α (0 : ℚ[X]) = 0 ∧ aeval α (0 : ℚ[X]) = 0 := by
  refine ⟨by simp, 0, map_zero _, map_zero _⟩

/-- Boundary sharpness witness for leading-coefficient drop: `2 * X + 1` and `2 * X + 3` in `ℤ[X]`
have resultant divisible by `2` despite reducing to `1` and `1` mod `2` with no common root in
`AlgebraicClosure (ZMod 2)`. -/
theorem prime_two_dvd_resultant_without_affine_root :
    (2 : ℤ) ∣ (2 * X + 1 : ℤ[X]).resultant (2 * X + 3) ∧
      ¬ ∃ α : AlgebraicClosure (ZMod 2),
        aeval α ((2 * X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))) = 0 ∧
        aeval α ((2 * X + 3 : ℤ[X]).map (Int.castRingHom (ZMod 2))) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h3 : (3 : ZMod 2) = 1 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2p : (2 : (ZMod 2)[X]) = 0 := by rw [← map_ofNat C 2, h2, map_zero]
  have h3p : (3 : (ZMod 2)[X]) = 1 := by rw [← map_ofNat C 3, h3, map_one]
  have hm1 : (2 * X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = 1 := by
    rw [Polynomial.map_add, Polynomial.map_mul, map_X, Polynomial.map_one,
      ← coe_mapRingHom, map_ofNat, h2p, zero_mul, zero_add]
  have hm2 : (2 * X + 3 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = 1 := by
    rw [Polynomial.map_add, Polynomial.map_mul, map_X, ← coe_mapRingHom, map_ofNat,
      map_ofNat, h2p, h3p, zero_mul, zero_add]
  refine ⟨?_, ?_⟩
  · have hdeg1 : (2 * X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
    have hdeg2 : (2 * X + 3 : ℤ[X]).natDegree = 1 := by compute_degree!
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← eq_intCast (Int.castRingHom (ZMod 2)), ← resultant_map_map, hdeg1, hdeg2, hm1, hm2,
      resultant_one_left, coeff_one]
    simp
  · rintro ⟨α, hf, _⟩
    rw [hm1, map_one] at hf
    exact one_ne_zero hf

/-- Concrete complex Poisson witness: `f = X - 2` and `g = X ^ 2 + 1` in `ℤ[X]` satisfy
`|(f.resultant g : ℝ)| = 5` matching `∏_{α ∈ {i, -i}} ‖α - 2‖ = 5`. -/
theorem abs_resultant_int_poisson_witness :
    |((X - 2 : ℤ[X]).resultant (X ^ 2 + 1) : ℝ)| = 5 ∧
      (((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℂ)).roots.map
          fun α ↦ ‖((X - 2 : ℤ[X]).map (Int.castRingHom ℂ)).eval α‖).prod = 5 := by
  have hg : (X ^ 2 + 1 : ℤ[X]).Monic := by monicity!
  have hres : (X - 2 : ℤ[X]).resultant (X ^ 2 + 1) = 5 := by
    have hdeg1 : (X - 2 : ℤ[X]).natDegree = 1 := by compute_degree!
    have hdeg2 : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [hdeg1, hdeg2, show (2 : ℤ[X]) = C (2 : ℤ) from rfl,
      resultant_X_sub_C_left _ _ _ hdeg2.le]
    norm_num
  have h1 : |((X - 2 : ℤ[X]).resultant (X ^ 2 + 1) : ℝ)| = 5 := by
    rw [hres]
    norm_num
  refine ⟨h1, ?_⟩
  rw [← abs_resultant_int_eq_prod_norm_eval hg, h1]

end Witnesses

end Polynomial
