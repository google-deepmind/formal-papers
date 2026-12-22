module

public import PaperLib.NumberTheory.Diophantine.PosExistential
public import PaperLib.NumberTheory.Diophantine.Shlapentokh.HasseMinkowski
public import PaperLib.NumberTheory.Diophantine.Shlapentokh.ImaginaryQuadraticInt
public import PaperLib.NumberTheory.Diophantine.Shlapentokh.ShlapentokhPredicate
public import PaperLib.NumberTheory.Diophantine.Shlapentokh.ValuationDescent
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive-Existential Definability of `ℤ` in Rings of Integers with at Most One Complex Place

This module proves that for any number field `K` with at most one complex place
(`NumberField.InfinitePlace.nrComplexPlaces K ≤ 1`), the subring `ℤ ⊆ 𝓞 K` is parameter-free
positive-existentially definable in `(𝓞 K, FirstOrder.Language.ring)` under standard Lean axioms.

The proof splits into three exhaustive cases:
1. `[K : ℚ] = 1`: `ℤ = 𝓞 K`, trivially definable as `Set.univ`.
2. `nrRealPlaces K = 0` and `nrComplexPlaces K ≤ 1` (imaginary quadratic fields): proved in
   `PaperLib.NumberTheory.Diophantine.Shlapentokh.ImaginaryQuadraticInt` via the `K(√3)`
   unit-rank-1 method of Denef–Lipshitz (1978).
3. `nrComplexPlaces K ≤ 1`, `1 ≤ nrRealPlaces K`, and `2 ≤ [K : ℚ]` (totally real fields of
   degree `≥ 2` and fields with exactly one complex place and at least one real place):
   - Choose `w₀ : InfinitePlace K` such that every `w ≠ w₀` is real.
   - Choose a primitive algebraic integer `θ` (`TauCeti.NumberField.IntegralPrimitiveElement`).
   - For each real place `w ≠ w₀`, express the quadratic-form certificate `b_w ∈ 𝓞 K` from
     `exists_realPlace_pos_quadForm` as `N_w ^ 2 * b_w = P_w(θ)` for `P_w : Polynomial ℤ`, giving
     a ring-language positive-existential characterization of `0 < σ_w(x)` in `𝓞 K`.
   - Existentially quantify a root `θ'` of `minpoly ℤ θ.val` together with the 14 witnesses of
     `ShlapentokhIntPred`, replacing each real-place positivity condition with the `P_w(θ')`
     quadratic form. Any solution transfers via `RingOfIntegers.mapRingEquiv τ.toRingEquiv` (with
     `τ θ = θ'`) to `ShlapentokhIntPred`, forcing `z ∈ ℤ`; conversely every `4 * t + 1` (`t ≥ 1`)
     is accepted (taking `θ' = θ`).
   - Finally, `z ∈ ℤ ↔ ∃ w : 𝓞 K, Ψ w ∧ Ψ (w + 4 * z)` yields all of `ℤ`.

## Main declarations

- `NumberField.posExistDefinable₁_int_ringOfIntegers`

## References

- J. Denef, *Diophantine sets over algebraic integer rings II*, Trans. Amer. Math. Soc. **257**
  (1980), 227–236.
- T. Pheidas, *Hilbert's tenth problem for a class of rings of algebraic integers*,
  Proc. Amer. Math. Soc. **104** (1988), 611–620.
- A. Shlapentokh, *Extension of Hilbert's tenth problem to some algebraic number fields*,
  Comm. Pure Appl. Math. **42** (1989), 939–962.
- A. Shlapentokh, *Hilbert's Tenth Problem: Diophantine Classes and Extensions to Global Fields*,
  New Mathematical Monographs, vol. 7, Cambridge University Press, 2007.
* Natalia Hormazábal, Carlos Martínez-Ranero, *The Diophantine problem for addition and
  divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*,
  arXiv:2510.15758 (2025) (source licensed under CC BY 4.0).
-/

public section

open FirstOrder FirstOrder.Language

namespace PaperLib.Shlapentokh

open NumberField

/-! ### 1. Integrality Over `ℤ` of Rational Elements of `𝓞 K` -/

private lemma mem_range_intCast_of_eq_rat {K : Type*} [Field K] [NumberField K]
    {x : 𝓞 K} {q : ℚ} (hq : (x : K) = algebraMap ℚ K q) :
    x ∈ Set.range (Int.cast : ℤ → 𝓞 K) := by
  have hq_int : IsIntegral ℤ q := by
    have hK_int : IsIntegral ℤ (algebraMap ℚ K q) := hq ▸ x.property
    exact isIntegral_algebraMap_iff.mp hK_int
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨n, ?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  change ((n : 𝓞 K) : K) = (x : K)
  rw [hq, ← hn]
  simp

/-! ### 2. Degree-1 Case (`[K : ℚ] = 1`) -/

private theorem posExistDefinable₁_int_of_finrank_eq_one {K : Type*} [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) [FirstOrder.Ring.CompatibleRing (𝓞 K)] :
    (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring
      (Set.range (Int.cast : ℤ → 𝓞 K)) := by
  refine (Set.posExistDefinable_univ :
    (∅ : Set (𝓞 K)).PosExistDefinable Language.ring (Set.univ : Set (Fin 1 → 𝓞 K))).congr ?_
  ext v
  simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
  have hsurj : Function.Surjective (Algebra.linearMap ℚ K) := by
    have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
    have hrank : Module.finrank ℚ ℚ = Module.finrank ℚ K := by
      rw [Module.finrank_self, hdim]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  obtain ⟨q, hq⟩ := hsurj (v 0 : K)
  exact mem_range_intCast_of_eq_rat hq.symm

/-! ### 3. Integral Quadratic-Form Real-Place Positivity -/

section RealPos

variable {K : Type*} [Field K] [NumberField K]

/-- Integral quadratic-form positivity predicate parameterized by an integer polynomial `P`
evaluated at `θ' : 𝓞 K`. -/
private def realPosPred (P : Polynomial ℤ) (θ' x : 𝓞 K) : Prop :=
  x ≠ 0 ∧ ∃ y₁ y₂ y₃ y₄ t : 𝓞 K, t ≠ 0 ∧
    y₁ ^ 2 + Polynomial.eval₂ (Int.castRingHom (𝓞 K)) θ' P * y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 =
      x * t ^ 2

omit [NumberField K] in
private lemma eval₂_ringEquiv (e : 𝓞 K ≃+* 𝓞 K) (θ' : 𝓞 K) (P : Polynomial ℤ) :
    e (Polynomial.eval₂ (Int.castRingHom (𝓞 K)) θ' P) =
      Polynomial.eval₂ (Int.castRingHom (𝓞 K)) (e θ') P := by
  change e.toRingHom (Polynomial.eval₂ (Int.castRingHom (𝓞 K)) θ' P) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

omit [NumberField K] in
private lemma realPosPred_ringEquiv (e : 𝓞 K ≃+* 𝓞 K) (P : Polynomial ℤ) (θ' x : 𝓞 K) :
    realPosPred P (e θ') (e x) ↔ realPosPred P θ' x := by
  unfold realPosPred
  constructor
  · rintro ⟨hx_ne, y₁, y₂, y₃, y₄, t, ht_ne, heq⟩
    refine ⟨fun h0 => hx_ne (by simp [h0]), e.symm y₁, e.symm y₂, e.symm y₃, e.symm y₄,
      e.symm t, fun h0 => ht_ne (e.symm.injective (by simpa using h0)), ?_⟩
    have hmap := congrArg e.symm heq
    simp only [map_add, map_mul, map_pow, e.symm_apply_apply] at hmap
    rw [eval₂_ringEquiv e.symm, e.symm_apply_apply] at hmap
    exact hmap
  · rintro ⟨hx_ne, y₁, y₂, y₃, y₄, t, ht_ne, heq⟩
    refine ⟨fun h0 => hx_ne (e.injective (by simpa using h0)), e y₁, e y₂, e y₃, e y₄,
      e t, fun h0 => ht_ne (e.injective (by simpa using h0)), ?_⟩
    have hmap := congrArg e heq
    simp only [map_add, map_mul, map_pow] at hmap
    rw [eval₂_ringEquiv e] at hmap
    exact hmap

/-- For any integral primitive element `θ` of `K` and any real place `w` of `K`, there exists a
polynomial `P : Polynomial ℤ` such that `0 < σ_w(x)` is equivalent to `realPosPred P θ.val x` for
all `x : 𝓞 K`. -/
private lemma exists_poly_realPosPred (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (w : {w : InfinitePlace K // w.IsReal}) :
    ∃ P : Polynomial ℤ, ∀ x : 𝓞 K,
      0 < InfinitePlace.embedding_of_isReal w.property (x : K) ↔ realPosPred P θ.val x := by
  obtain ⟨b₀, _, _, _, hb₀_iff⟩ := exists_realPlace_pos_quadForm w
  obtain ⟨N, g, hN_pos, hNg⟩ := exists_nat_mul_eq_poly_eval θ b₀
  let P : Polynomial ℤ := Polynomial.C (N : ℤ) * g
  let pθ : 𝓞 K := Polynomial.eval₂ (Int.castRingHom (𝓞 K)) θ.val P
  have hP_eval : (pθ : K) = (N : K) ^ 2 * (b₀ : K) := by
    have h1 : (pθ : K) = Polynomial.eval₂ (Int.castRingHom K) (θ.val : K) P := by
      change algebraMap (𝓞 K) K (Polynomial.eval₂ (Int.castRingHom (𝓞 K)) θ.val P) = _
      rw [Polynomial.hom_eval₂,
        RingHom.ext_int ((algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K))) (Int.castRingHom K)]
    rw [h1]
    simp only [P, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [← hNg]
    simp only [eq_intCast, Int.cast_natCast]
    ring
  have hNK_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
  refine ⟨P, fun x => ?_⟩
  rw [hb₀_iff (x : K)]
  unfold realPosPred
  constructor
  · rintro ⟨hxK_ne, y₁, y₂, y₃, y₄, heq⟩
    refine ⟨fun h0 => hxK_ne (by simp [h0]), ?_⟩
    obtain ⟨r₁, s₁, hs₁, h₁⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y₁
    obtain ⟨r₂, s₂, hs₂, h₂⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (y₂ / (N : K))
    obtain ⟨r₃, s₃, hs₃, h₃⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y₃
    obtain ⟨r₄, s₄, hs₄, h₄⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y₄
    have hs₁_ne : (s₁ : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
        (nonZeroDivisors.ne_zero hs₁)
    have hs₂_ne : (s₂ : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
        (nonZeroDivisors.ne_zero hs₂)
    have hs₃_ne : (s₃ : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
        (nonZeroDivisors.ne_zero hs₃)
    have hs₄_ne : (s₄ : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
        (nonZeroDivisors.ne_zero hs₄)
    let t : 𝓞 K := s₁ * s₂ * s₃ * s₄
    have ht_ne : t ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero hs₁)
        (nonZeroDivisors.ne_zero hs₂)) (nonZeroDivisors.ne_zero hs₃))
        (nonZeroDivisors.ne_zero hs₄)
    refine ⟨r₁ * s₂ * s₃ * s₄, s₁ * r₂ * s₃ * s₄, s₁ * s₂ * r₃ * s₄, s₁ * s₂ * s₃ * r₄,
      t, ht_ne, ?_⟩
    have hy₂ : y₂ = (N : K) * ((r₂ : K) / (s₂ : K)) := by
      change (r₂ : K) / (s₂ : K) = y₂ / (N : K) at h₂
      rw [h₂]
      field_simp [hNK_ne]
    rw [← h₁, hy₂, ← h₃, ← h₄] at heq
    apply IsFractionRing.injective (𝓞 K) K
    have hK_eq : ((r₁ * s₂ * s₃ * s₄ : 𝓞 K) : K) ^ 2 +
        (pθ : K) * ((s₁ * r₂ * s₃ * s₄ : 𝓞 K) : K) ^ 2 +
        ((s₁ * s₂ * r₃ * s₄ : 𝓞 K) : K) ^ 2 +
        ((s₁ * s₂ * s₃ * r₄ : 𝓞 K) : K) ^ 2 = (x : K) * (t : K) ^ 2 := by
      rw [hP_eval]
      push_cast [t]
      field_simp [hs₁_ne, hs₂_ne, hs₃_ne, hs₄_ne] at heq
      linear_combination heq
    simpa [pθ] using hK_eq
  · rintro ⟨hx_ne, y₁, y₂, y₃, y₄, t, ht_ne, heq⟩
    have hxK_ne : (x : K) ≠ 0 :=
      fun h0 => hx_ne (IsFractionRing.injective (𝓞 K) K (by simpa using h0))
    have htK_ne : (t : K) ≠ 0 :=
      fun h0 => ht_ne (IsFractionRing.injective (𝓞 K) K (by simpa using h0))
    refine ⟨hxK_ne, (y₁ : K) / (t : K), (N : K) * (y₂ : K) / (t : K),
      (y₃ : K) / (t : K), (y₄ : K) / (t : K), ?_⟩
    have hK := congrArg (algebraMap (𝓞 K) K) heq
    have hK' : (y₁ : K) ^ 2 + ((N : K) ^ 2 * (b₀ : K)) * (y₂ : K) ^ 2 +
        (y₃ : K) ^ 2 + (y₄ : K) ^ 2 = (x : K) * (t : K) ^ 2 := by
      have h1 : (y₁ : K) ^ 2 + (pθ : K) * (y₂ : K) ^ 2 +
          (y₃ : K) ^ 2 + (y₄ : K) ^ 2 = (x : K) * (t : K) ^ 2 := by
        simpa [pθ] using hK
      rwa [hP_eval] at h1
    field_simp [htK_ne]
    linear_combination hK'

/-- Lift a univariate polynomial `P : Polynomial ℤ` to `MvPolynomial α ℤ` at variable `θIdx`. -/
private noncomputable def mvPolyOfUni {α : Type*} (θIdx : α) (P : Polynomial ℤ) :
    MvPolynomial α ℤ :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X θIdx) P

private lemma eval₂_mvPolyOfUni {R α : Type*} [CommRing R] (v : α → R) (θIdx : α)
    (P : Polynomial ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom R) v (mvPolyOfUni θIdx P) =
      Polynomial.eval₂ (Int.castRingHom R) (v θIdx) P := by
  change MvPolynomial.eval₂Hom (Int.castRingHom R) v
    (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X θIdx) P) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

omit [NumberField K] in
/-- Parameter-free positive-existential definability of a single `realPosPred` condition applied
to a multivariate polynomial expression `q(v)`. -/
private lemma empty_posExistDefinable_realPos_cond {α : Type*}
    [FirstOrder.Ring.CompatibleRing (𝓞 K)]
    (h_ne : (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring {x : 𝓞 K | x ≠ 0})
    (θIdx : α) (P : Polynomial ℤ) (q : MvPolynomial α ℤ) :
    (∅ : Set (𝓞 K)).PosExistDefinable Language.ring
      {v : α → 𝓞 K |
        realPosPred P (v θIdx) (MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) v q)} := by
  have hq_ne := empty_posExistDefinable_mvPolynomial_ne_zero (R := 𝓞 K) h_ne q
  let Y1 : MvPolynomial (α ⊕ Fin 5) ℤ := MvPolynomial.X (.inr 0)
  let Y2 : MvPolynomial (α ⊕ Fin 5) ℤ := MvPolynomial.X (.inr 1)
  let Y3 : MvPolynomial (α ⊕ Fin 5) ℤ := MvPolynomial.X (.inr 2)
  let Y4 : MvPolynomial (α ⊕ Fin 5) ℤ := MvPolynomial.X (.inr 3)
  let T : MvPolynomial (α ⊕ Fin 5) ℤ := MvPolynomial.X (.inr 4)
  let eqPoly : MvPolynomial (α ⊕ Fin 5) ℤ :=
    Y1 ^ 2 + MvPolynomial.rename Sum.inl (mvPolyOfUni θIdx P) * Y2 ^ 2 + Y3 ^ 2 + Y4 ^ 2 -
      MvPolynomial.rename Sum.inl q * T ^ 2
  have ht_ne : (∅ : Set (𝓞 K)).PosExistDefinable Language.ring
      {w : α ⊕ Fin 5 → 𝓞 K | w (.inr 4) ≠ 0} := by
    refine (h_ne.preimage_comp (fun _ : Fin 1 => (.inr 4 : α ⊕ Fin 5))).congr ?_
    ext w
    rfl
  have heq_def := empty_posExistDefinable_mvPolynomial_eq (R := 𝓞 K) eqPoly
  have hex_def := (ht_ne.inter heq_def).exists_of_finite
  refine (hq_ne.inter hex_def).congr ?_
  ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, realPosPred]
  refine and_congr Iff.rfl ?_
  have hev : ∀ u : Fin 5 → 𝓞 K,
      MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) eqPoly = 0 ↔
        u 0 ^ 2 + Polynomial.eval₂ (Int.castRingHom (𝓞 K)) (v θIdx) P * u 1 ^ 2 +
          u 2 ^ 2 + u 3 ^ 2 = MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) v q * u 4 ^ 2 := by
    intro u
    have hP : MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u)
        (MvPolynomial.rename Sum.inl (mvPolyOfUni θIdx P)) =
        Polynomial.eval₂ (Int.castRingHom (𝓞 K)) (v θIdx) P := by
      rw [MvPolynomial.eval₂_rename]
      exact eval₂_mvPolyOfUni v θIdx P
    have hq : MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u)
        (MvPolynomial.rename Sum.inl q) =
        MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) v q := by
      rw [MvPolynomial.eval₂_rename]
      rfl
    change MvPolynomial.eval₂Hom (Int.castRingHom (𝓞 K)) (Sum.elim v u) eqPoly = 0 ↔ _
    simp only [eqPoly, map_sub, map_add, map_mul, map_pow, Y1, Y2, Y3, Y4, T,
      MvPolynomial.eval₂Hom_X', Sum.elim_inr, sub_eq_zero]
    change u 0 ^ 2 + MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u)
        (MvPolynomial.rename Sum.inl (mvPolyOfUni θIdx P)) * u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 =
      MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u)
        (MvPolynomial.rename Sum.inl q) * u 4 ^ 2 ↔ _
    rw [hP, hq]
  simp_rw [Sum.elim_inr, hev]
  constructor
  · rintro ⟨u, ht, he⟩
    exact ⟨u 0, u 1, u 2, u 3, u 4, ht, he⟩
  · rintro ⟨y₁, y₂, y₃, y₄, t, ht, he⟩
    exact ⟨![y₁, y₂, y₃, y₄, t], ht, he⟩

end RealPos

/-! ### 4. Main Case (`nrComplexPlaces K ≤ 1`, `1 ≤ nrRealPlaces K`, `2 ≤ [K : ℚ]`) -/

section MainCase

variable {K : Type*} [Field K] [NumberField K]

private lemma exists_infPlace_compl_isReal (hK : InfinitePlace.nrComplexPlaces K ≤ 1) :
    ∃ w₀ : InfinitePlace K, ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal := by
  classical
  by_cases h0 : InfinitePlace.nrComplexPlaces K = 0
  · obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    refine ⟨w₀, fun w _ => ?_⟩
    by_contra hnr
    have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hnr
    have hpos : 0 < InfinitePlace.nrComplexPlaces K := by
      rw [InfinitePlace.nrComplexPlaces]
      exact Fintype.card_pos_iff.mpr ⟨⟨w, hc⟩⟩
    omega
  · have hpos : 0 < Fintype.card {w : InfinitePlace K // w.IsComplex} := by
      have h1 : 0 < InfinitePlace.nrComplexPlaces K := by omega
      rwa [InfinitePlace.nrComplexPlaces] at h1
    obtain ⟨⟨w₀, hw₀⟩⟩ := Fintype.card_pos_iff.mp hpos
    refine ⟨w₀, fun w hne => ?_⟩
    by_contra hnr
    have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hnr
    have hcard : Fintype.card {v : InfinitePlace K // v.IsComplex} ≤ 1 := by
      rwa [InfinitePlace.nrComplexPlaces] at hK
    have hsub : Subsingleton {v : InfinitePlace K // v.IsComplex} :=
      Fintype.card_le_one_iff_subsingleton.mp hcard
    have heq : (⟨w, hc⟩ : {v : InfinitePlace K // v.IsComplex}) = ⟨w₀, hw₀⟩ :=
      Subsingleton.elim _ _
    exact hne (congrArg Subtype.val heq)

private noncomputable def shlEqPoly (minp : Polynomial ℤ) :
    Fin 10 → MvPolynomial (Fin 1 ⊕ Fin 15) ℤ
  | ⟨0, _⟩ => mvPolyOfUni (.inr 0) minp
  | ⟨1, _⟩ => MvPolynomial.X (.inr 1) - MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr 2)
  | ⟨2, _⟩ => MvPolynomial.X (.inr 3) ^ 2 -
      (MvPolynomial.X (.inr 1) ^ 2 - 1) * MvPolynomial.X (.inr 4) ^ 2 - 1
  | ⟨3, _⟩ => MvPolynomial.X (.inr 5) ^ 2 -
      (MvPolynomial.X (.inr 1) ^ 2 - 1) * MvPolynomial.X (.inr 6) ^ 2 - 1
  | ⟨4, _⟩ => MvPolynomial.X (.inr 6) - MvPolynomial.X (.inr 4) ^ 2 * MvPolynomial.X (.inr 7)
  | ⟨5, _⟩ => MvPolynomial.X (.inr 8) - MvPolynomial.X (.inr 1) -
      MvPolynomial.X (.inr 5) * MvPolynomial.X (.inr 9)
  | ⟨6, _⟩ => MvPolynomial.X (.inr 8) - 1 - MvPolynomial.X (.inr 4) * MvPolynomial.X (.inr 10)
  | ⟨7, _⟩ => MvPolynomial.X (.inr 11) ^ 2 -
      (MvPolynomial.X (.inr 8) ^ 2 - 1) * MvPolynomial.X (.inr 12) ^ 2 - 1
  | ⟨8, _⟩ => MvPolynomial.X (.inr 12) - MvPolynomial.X (.inr 4) -
      MvPolynomial.X (.inr 5) * MvPolynomial.X (.inr 13)
  | ⟨9, _⟩ => MvPolynomial.X (.inr 12) - MvPolynomial.X (.inl 0) -
      MvPolynomial.X (.inr 4) * MvPolynomial.X (.inr 14)

private noncomputable def shlNePoly : Fin 7 → MvPolynomial (Fin 1 ⊕ Fin 15) ℤ
  | ⟨0, _⟩ => MvPolynomial.X (.inl 0)
  | ⟨1, _⟩ => MvPolynomial.X (.inr 1)
  | ⟨2, _⟩ => MvPolynomial.X (.inr 4)
  | ⟨3, _⟩ => MvPolynomial.X (.inr 4) - 1
  | ⟨4, _⟩ => MvPolynomial.X (.inr 4) + 1
  | ⟨5, _⟩ => MvPolynomial.X (.inr 6)
  | ⟨6, _⟩ => MvPolynomial.X (.inr 8)

private noncomputable def shlPosPoly (B : ℕ) : Fin 7 → MvPolynomial (Fin 1 ⊕ Fin 15) ℤ
  | ⟨0, _⟩ => MvPolynomial.X (.inl 0) - 1
  | ⟨1, _⟩ => 1 - MvPolynomial.C (B : ℤ) * MvPolynomial.X (.inl 0) ^ 2 * MvPolynomial.X (.inr 1)
  | ⟨2, _⟩ => 1 + MvPolynomial.C (B : ℤ) * MvPolynomial.X (.inl 0) ^ 2 * MvPolynomial.X (.inr 1)
  | ⟨3, _⟩ => 2 * MvPolynomial.X (.inr 4) - 1
  | ⟨4, _⟩ => 2 * MvPolynomial.X (.inr 5) - 1
  | ⟨5, _⟩ => 1 - MvPolynomial.C (B : ℤ) * MvPolynomial.X (.inr 8)
  | ⟨6, _⟩ => 1 + MvPolynomial.C (B : ℤ) * MvPolynomial.X (.inr 8)

private def shlWit {R : Type*} (θ b c x₁ y₁ X_L Y_L t₁ a t₂ t₃ u v t₄ t₅ : R) : Fin 15 → R
  | ⟨0, _⟩ => θ
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => x₁
  | ⟨4, _⟩ => y₁
  | ⟨5, _⟩ => X_L
  | ⟨6, _⟩ => Y_L
  | ⟨7, _⟩ => t₁
  | ⟨8, _⟩ => a
  | ⟨9, _⟩ => t₂
  | ⟨10, _⟩ => t₃
  | ⟨11, _⟩ => u
  | ⟨12, _⟩ => v
  | ⟨13, _⟩ => t₄
  | ⟨14, _⟩ => t₅

private lemma shl_eval₂_eq_sub {R : Type*} [CommRing R] (v : Fin 1 ⊕ Fin 15 → R)
    (p : MvPolynomial (Fin 1 ⊕ Fin 15) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom R) v p =
      MvPolynomial.eval₂Hom (Int.castRingHom R) v p := rfl

private lemma shl_sound
    (hdeg : 2 ≤ Module.finrank ℚ K) (hr1 : 1 ≤ InfinitePlace.nrRealPlaces K)
    {w₀ : InfinitePlace K} (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (P : {w : InfinitePlace K // w ≠ w₀} → Polynomial ℤ)
    (hP : ∀ w : {w : InfinitePlace K // w ≠ w₀}, ∀ x : 𝓞 K,
      0 < InfinitePlace.embedding_of_isReal (hreal w.val w.property) (x : K) ↔
        realPosPred (P w) θ.val x)
    {z : 𝓞 K} {u : Fin 15 → 𝓞 K}
    (hmem_eq : ∀ i : Fin 10,
      MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim ![z] u)
        (shlEqPoly (minpoly ℤ θ.val) i) = 0)
    (hmem_ne : ∀ i : Fin 7,
      MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim ![z] u) (shlNePoly i) ≠ 0)
    (hmem_pos : ∀ w : {w : InfinitePlace K // w ≠ w₀}, ∀ i : Fin 7,
      realPosPred (P w) (u 0)
        (MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim ![z] u)
          (shlPosPoly (shlapentokhBound K) i))) :
    z ∈ Set.range (Int.cast : ℤ → 𝓞 K) := by
  let env : Fin 1 ⊕ Fin 15 → 𝓞 K := Sum.elim ![z] u
  have hrootO : Polynomial.eval₂ (Int.castRingHom (𝓞 K)) (u 0) (minpoly ℤ θ.val) = 0 := by
    have h0 := hmem_eq ⟨0, by decide⟩
    rw [shlEqPoly, eval₂_mvPolyOfUni] at h0
    exact h0
  have hrootK : Polynomial.eval₂ (Int.castRingHom K) ((u 0 : 𝓞 K) : K) (minpoly ℤ θ.val) = 0 := by
    have hmap := congrArg (algebraMap (𝓞 K) K) hrootO
    rw [Polynomial.hom_eval₂, map_zero] at hmap
    have hcomp : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) = Int.castRingHom K :=
      RingHom.ext_int _ _
    rwa [hcomp] at hmap
  obtain ⟨τ, hτ⟩ := exists_algEquiv_of_minpoly_root θ hrootK
  let e : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv τ.toRingEquiv
  have heθ : e θ.val = u 0 := by
    apply IsFractionRing.injective (𝓞 K) K
    change ((RingOfIntegers.mapRingEquiv τ.toRingEquiv θ.val : 𝓞 K) : K) = (u 0 : K)
    rw [RingOfIntegers.mapRingEquiv_apply]
    exact hτ
  have hesymm_u0 : e.symm (u 0) = θ.val := by rw [← heθ, e.symm_apply_apply]
  let env' : Fin 1 ⊕ Fin 15 → 𝓞 K := e.symm ∘ env
  have hmap_eval : ∀ p : MvPolynomial (Fin 1 ⊕ Fin 15) ℤ,
      e.symm (MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) env p) =
        MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) env' p := fun p => by
    change e.symm.toRingHom (MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) env p) = _
    rw [MvPolynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  have hmeq' : ∀ i : Fin 10,
      MvPolynomial.eval₂Hom (Int.castRingHom (𝓞 K)) env' (shlEqPoly (minpoly ℤ θ.val) i) = 0 :=
    fun i => by
      rw [← shl_eval₂_eq_sub, ← hmap_eval, hmem_eq i, map_zero]
  have hmne' : ∀ i : Fin 7,
      MvPolynomial.eval₂Hom (Int.castRingHom (𝓞 K)) env' (shlNePoly i) ≠ 0 :=
    fun i h0 => by
      rw [← shl_eval₂_eq_sub, ← hmap_eval] at h0
      exact hmem_ne i (e.symm.injective (by simpa using h0))
  have hmpos' : ∀ (w : InfinitePlace K) (hw : w ≠ w₀) (i : Fin 7),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw)
        ((MvPolynomial.eval₂Hom (Int.castRingHom (𝓞 K)) env'
          (shlPosPoly (shlapentokhBound K) i) : 𝓞 K) : K) := fun w hw i => by
    rw [← shl_eval₂_eq_sub, hP ⟨w, hw⟩, ← hesymm_u0, ← hmap_eval]
    exact (realPosPred_ringEquiv e.symm (P ⟨w, hw⟩) (u 0) _).mpr (hmem_pos ⟨w, hw⟩ i)
  have hpred : ShlapentokhIntPred w₀ hreal (e.symm z) := by
    rw [shlapentokhIntPred_iff]
    refine ⟨e.symm (u 1), e.symm (u 2), e.symm (u 3), e.symm (u 4), e.symm (u 5),
      e.symm (u 6), e.symm (u 7), e.symm (u 8), e.symm (u 9), e.symm (u 10),
      e.symm (u 11), e.symm (u 12), e.symm (u 13), e.symm (u 14),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [shlNePoly, env', env] using hmne' ⟨0, by decide⟩
    · intro w hw
      simpa [shlPosPoly, env', env] using hmpos' w hw ⟨0, by decide⟩
    · simpa [shlNePoly, env', env] using hmne' ⟨1, by decide⟩
    · simpa [shlEqPoly, env', env, sub_eq_zero] using hmeq' ⟨1, by decide⟩
    · intro w hw
      exact ⟨by simpa [shlPosPoly, env', env] using hmpos' w hw ⟨1, by decide⟩,
        by simpa [shlPosPoly, env', env] using hmpos' w hw ⟨2, by decide⟩⟩
    · simpa [shlEqPoly, env', env, sub_eq_zero] using hmeq' ⟨2, by decide⟩
    · simpa [shlNePoly, env', env] using hmne' ⟨2, by decide⟩
    · simpa [shlNePoly, env', env] using hmne' ⟨3, by decide⟩
    · simpa [shlNePoly, env', env] using hmne' ⟨4, by decide⟩
    · intro w hw
      simpa [shlPosPoly, env', env] using hmpos' w hw ⟨3, by decide⟩
    · simpa [shlEqPoly, env', env, sub_eq_zero] using hmeq' ⟨3, by decide⟩
    · simpa [shlNePoly, env', env] using hmne' ⟨5, by decide⟩
    · simpa [shlEqPoly, env', env, sub_eq_zero] using hmeq' ⟨4, by decide⟩
    · intro w hw
      simpa [shlPosPoly, env', env] using hmpos' w hw ⟨4, by decide⟩
    · simpa [shlNePoly, env', env] using hmne' ⟨6, by decide⟩
    · intro w hw
      exact ⟨by simpa [shlPosPoly, env', env] using hmpos' w hw ⟨5, by decide⟩,
        by simpa [shlPosPoly, env', env] using hmpos' w hw ⟨6, by decide⟩⟩
    · simpa [shlEqPoly, env', env, sub_eq_zero] using hmeq' ⟨5, by decide⟩
    · simpa [shlEqPoly, env', env, sub_eq_zero] using hmeq' ⟨6, by decide⟩
    · simpa [shlEqPoly, env', env, sub_eq_zero] using hmeq' ⟨7, by decide⟩
    · simpa [shlEqPoly, env', env, sub_eq_zero] using hmeq' ⟨8, by decide⟩
    · simpa [shlEqPoly, env', env, sub_eq_zero] using hmeq' ⟨9, by decide⟩
  obtain ⟨m, hm⟩ := ShlapentokhIntPred.mem_range_intCast hdeg hr1 hreal hpred
  refine ⟨m, ?_⟩
  have := congrArg e hm
  simpa using this

private lemma shl_complete
    (hdeg : 2 ≤ Module.finrank ℚ K) (hr1 : 1 ≤ InfinitePlace.nrRealPlaces K)
    {w₀ : InfinitePlace K} (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {θ : 𝓞 K}
    (P : {w : InfinitePlace K // w ≠ w₀} → Polynomial ℤ)
    (hP : ∀ w : {w : InfinitePlace K // w ≠ w₀}, ∀ x : 𝓞 K,
      0 < InfinitePlace.embedding_of_isReal (hreal w.val w.property) (x : K) ↔
        realPosPred (P w) θ x)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ u : Fin 15 → 𝓞 K,
      (∀ i : Fin 10, MvPolynomial.eval₂ (Int.castRingHom (𝓞 K))
        (Sum.elim ![(((4 * t + 1 : ℕ) : ℤ) : 𝓞 K)] u)
        (shlEqPoly (minpoly ℤ θ) i) = 0) ∧
      (∀ i : Fin 7, MvPolynomial.eval₂ (Int.castRingHom (𝓞 K))
        (Sum.elim ![(((4 * t + 1 : ℕ) : ℤ) : 𝓞 K)] u) (shlNePoly i) ≠ 0) ∧
      (∀ w : {w : InfinitePlace K // w ≠ w₀}, ∀ i : Fin 7,
        realPosPred (P w) (u 0)
          (MvPolynomial.eval₂ (Int.castRingHom (𝓞 K))
            (Sum.elim ![(((4 * t + 1 : ℕ) : ℤ) : 𝓞 K)] u)
            (shlPosPoly (shlapentokhBound K) i))) := by
  obtain ⟨b, c, x₁, y₁, X_L, Y_L, t₁, a, t₂, t₃, u, v, t₄, t₅,
    hz_ne, hz_pos, hb_ne, hb_eq, hb_bd, hpx₁, hy₁_ne, hy₁_m1, hy₁_p1, hy₁_pos,
    hpXL, hYL_ne, hYL_eq, hXL_pos, ha_ne, ha_bd, hab_eq, ha1_eq, hpu, hvy_eq, hvz_eq⟩ :=
    (shlapentokhIntPred_iff w₀ hreal _).mp (shlapentokhIntPred_four_mul_add_one hdeg hr1 hreal ht)
  let z : 𝓞 K := (((4 * t + 1 : ℕ) : ℤ) : 𝓞 K)
  let wit : Fin 15 → 𝓞 K := shlWit θ b c x₁ y₁ X_L Y_L t₁ a t₂ t₃ u v t₄ t₅
  refine ⟨wit, ?_, ?_, ?_⟩
  · intro i
    rw [shl_eval₂_eq_sub]
    fin_cases i
    · rw [shlEqPoly, ← shl_eval₂_eq_sub, eval₂_mvPolyOfUni]
      have hmin : Polynomial.eval₂ (Int.castRingHom (𝓞 K)) θ (minpoly ℤ θ) = 0 := by
        have h := minpoly.aeval ℤ θ
        rw [Polynomial.aeval_def,
          RingHom.ext_int (algebraMap ℤ (𝓞 K)) (Int.castRingHom (𝓞 K))] at h
        exact h
      simpa [wit, shlWit] using hmin
    · simpa [shlEqPoly, wit, shlWit, z, sub_eq_zero] using hb_eq
    · simpa [shlEqPoly, wit, shlWit, sub_eq_zero] using hpx₁
    · simpa [shlEqPoly, wit, shlWit, sub_eq_zero] using hpXL
    · simpa [shlEqPoly, wit, shlWit, sub_eq_zero] using hYL_eq
    · simpa [shlEqPoly, wit, shlWit, sub_eq_zero] using hab_eq
    · simpa [shlEqPoly, wit, shlWit, sub_eq_zero] using ha1_eq
    · simpa [shlEqPoly, wit, shlWit, sub_eq_zero] using hpu
    · simpa [shlEqPoly, wit, shlWit, sub_eq_zero] using hvy_eq
    · simpa [shlEqPoly, wit, shlWit, z, sub_eq_zero] using hvz_eq
  · intro i
    rw [shl_eval₂_eq_sub]
    fin_cases i
    · simpa [shlNePoly, wit, shlWit, z] using hz_ne
    · simpa [shlNePoly, wit, shlWit] using hb_ne
    · simpa [shlNePoly, wit, shlWit] using hy₁_ne
    · simpa [shlNePoly, wit, shlWit] using hy₁_m1
    · simpa [shlNePoly, wit, shlWit] using hy₁_p1
    · simpa [shlNePoly, wit, shlWit] using hYL_ne
    · simpa [shlNePoly, wit, shlWit] using ha_ne
  · intro w i
    have hθ0 : wit 0 = θ := rfl
    rw [hθ0, ← hP w, shl_eval₂_eq_sub]
    fin_cases i
    · simpa [shlPosPoly, wit, shlWit, z] using hz_pos w.val w.property
    · simpa [shlPosPoly, wit, shlWit, z] using (hb_bd w.val w.property).1
    · simpa [shlPosPoly, wit, shlWit, z] using (hb_bd w.val w.property).2
    · simpa [shlPosPoly, wit, shlWit] using hy₁_pos w.val w.property
    · simpa [shlPosPoly, wit, shlWit] using hXL_pos w.val w.property
    · simpa [shlPosPoly, wit, shlWit] using (ha_bd w.val w.property).1
    · simpa [shlPosPoly, wit, shlWit] using (ha_bd w.val w.property).2

omit [NumberField K] in
private lemma posExistDefinable₁_exists_fin15 [FirstOrder.Ring.CompatibleRing (𝓞 K)]
    {S : Set ((Fin 1 ⊕ Fin 15) → 𝓞 K)}
    (hS : (∅ : Set (𝓞 K)).PosExistDefinable Language.ring S) :
    (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring
      {z : 𝓞 K | ∃ u : Fin 15 → 𝓞 K, Sum.elim ![z] u ∈ S} := by
  refine hS.exists_of_finite.congr ?_
  ext v
  have hv : ![v 0] = v := funext fun i => by fin_cases i; rfl
  change (∃ u : Fin 15 → 𝓞 K, Sum.elim v u ∈ S) ↔
    ∃ u : Fin 15 → 𝓞 K, Sum.elim ![v 0] u ∈ S
  rw [hv]

private lemma posExistDefinable₁_int_of_four_mul_add_one [FirstOrder.Ring.CompatibleRing (𝓞 K)]
    {Ψ : Set (𝓞 K)}
    (hΨ_def : (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring Ψ)
    (hΨ_sub_int : ∀ z ∈ Ψ, z ∈ Set.range (Int.cast : ℤ → 𝓞 K))
    (hΨ_four : ∀ t : ℕ, 1 ≤ t → (((4 * t + 1 : ℕ) : ℤ) : 𝓞 K) ∈ Ψ) :
    (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring
      (Set.range (Int.cast : ℤ → 𝓞 K)) := by
  have h1 : (∅ : Set (𝓞 K)).PosExistDefinable Language.ring
      {v : Fin 1 ⊕ Fin 2 → 𝓞 K | v (.inr 0) ∈ Ψ} := by
    refine (hΨ_def.preimage_comp (fun _ : Fin 1 => (.inr 0 : Fin 1 ⊕ Fin 2))).congr ?_
    ext v; rfl
  have h2 : (∅ : Set (𝓞 K)).PosExistDefinable Language.ring
      {v : Fin 1 ⊕ Fin 2 → 𝓞 K | v (.inr 1) ∈ Ψ} := by
    refine (hΨ_def.preimage_comp (fun _ : Fin 1 => (.inr 1 : Fin 1 ⊕ Fin 2))).congr ?_
    ext v; rfl
  let shiftPoly : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ :=
    MvPolynomial.X (.inr 1) - MvPolynomial.X (.inr 0) - 4 * MvPolynomial.X (.inl 0)
  have h3 := empty_posExistDefinable_mvPolynomial_eq (R := 𝓞 K) shiftPoly
  refine ((h1.inter (h2.inter h3)).exists_of_finite).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inr, Set.mem_range]
  set z : 𝓞 K := v 0
  have hev_shift : ∀ u : Fin 2 → 𝓞 K,
      MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) (Sum.elim v u) shiftPoly = 0 ↔
        u 1 = u 0 + 4 * z := fun u => by
    change MvPolynomial.eval₂Hom (Int.castRingHom (𝓞 K)) (Sum.elim v u) shiftPoly = 0 ↔ _
    simp only [shiftPoly, map_sub, map_mul, map_ofNat, MvPolynomial.eval₂Hom_X',
      Sum.elim_inl, Sum.elim_inr]
    constructor <;> intro h <;> linear_combination h
  simp_rw [hev_shift]
  constructor
  · rintro ⟨u, hu0, hu1, hshift⟩
    obtain ⟨m₁, hm₁⟩ := hΨ_sub_int (u 0) hu0
    obtain ⟨m₂, hm₂⟩ := hΨ_sub_int (u 1) hu1
    have h4z : (4 : 𝓞 K) * z = ((m₂ - m₁ : ℤ) : 𝓞 K) := by
      push_cast
      rw [hm₁, hm₂, hshift]
      ring
    have hz_rat : (z : K) = algebraMap ℚ K ((m₂ - m₁ : ℚ) / 4) := by
      have hK := congrArg (algebraMap (𝓞 K) K) h4z
      have hK' : (4 : K) * (z : K) = (m₂ : K) - (m₁ : K) := by
        simpa [map_mul, map_ofNat, map_intCast] using hK
      have h4_ne : (4 : K) ≠ 0 := by norm_num
      rw [map_div₀, map_sub, map_intCast, map_intCast, map_ofNat]
      field_simp [h4_ne]
      linear_combination hK'
    exact mem_range_intCast_of_eq_rat hz_rat
  · rintro ⟨n, hn⟩
    let t : ℕ := n.natAbs + 1
    have ht : 1 ≤ t := by omega
    have htn_nonneg : 0 ≤ (t : ℤ) + n := by
      have h1 : -(n.natAbs : ℤ) ≤ n := by
        have := neg_abs_le n
        simpa using this
      omega
    let t' : ℕ := ((t : ℤ) + n).toNat
    have ht'_eq : (t' : ℤ) = (t : ℤ) + n := Int.toNat_of_nonneg htn_nonneg
    have ht' : 1 ≤ t' := by
      have h1 : (1 : ℤ) ≤ (t' : ℤ) := by
        rw [ht'_eq]
        have h2 : -(n.natAbs : ℤ) ≤ n := by
          have := neg_abs_le n
          simpa using this
        omega
      exact_mod_cast h1
    refine ⟨![(((4 * t + 1 : ℕ) : ℤ) : 𝓞 K), (((4 * t' + 1 : ℕ) : ℤ) : 𝓞 K)],
      hΨ_four t ht, hΨ_four t' ht', ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hZ : ((4 * t' + 1 : ℕ) : ℤ) = ((4 * t + 1 : ℕ) : ℤ) + 4 * n := by
      push_cast
      linarith [ht'_eq]
    have := congrArg (Int.castRingHom (𝓞 K)) hZ
    simpa [← hn] using this

private theorem posExistDefinable₁_int_of_nrRealPlaces_pos
    (hK : InfinitePlace.nrComplexPlaces K ≤ 1)
    (hr1 : 1 ≤ InfinitePlace.nrRealPlaces K)
    (hdeg : 2 ≤ Module.finrank ℚ K)
    [FirstOrder.Ring.CompatibleRing (𝓞 K)] :
    (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring
      (Set.range (Int.cast : ℤ → 𝓞 K)) := by
  classical
  obtain ⟨w₀, hreal⟩ := exists_infPlace_compl_isReal (K := K) hK
  obtain ⟨θ⟩ := (inferInstance : Nonempty (TauCeti.NumberField.IntegralPrimitiveElement K))
  let RealIdx := {w : InfinitePlace K // w ≠ w₀}
  have hP_ex : ∀ w : RealIdx, ∃ P : Polynomial ℤ, ∀ x : 𝓞 K,
      0 < InfinitePlace.embedding_of_isReal (hreal w.val w.property) (x : K) ↔
        realPosPred P θ.val x :=
    fun w => exists_poly_realPosPred θ ⟨w.val, hreal w.val w.property⟩
  choose P hP using hP_ex
  have h_ne : (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring {x : 𝓞 K | x ≠ 0} :=
    posExistDefinable₁_ne_zero_ringOfIntegers
  have hS_eq := Set.posExistDefinable_biInter_finset
    (fun i : Fin 10 => empty_posExistDefinable_mvPolynomial_eq (R := 𝓞 K)
      (shlEqPoly (minpoly ℤ θ.val) i)) (Finset.univ : Finset (Fin 10))
  have hS_ne := Set.posExistDefinable_biInter_finset
    (fun i : Fin 7 => empty_posExistDefinable_mvPolynomial_ne_zero (R := 𝓞 K) h_ne
      (shlNePoly i)) (Finset.univ : Finset (Fin 7))
  have hS_pos := Set.posExistDefinable_biInter_finset (fun w : RealIdx =>
    Set.posExistDefinable_biInter_finset (fun i : Fin 7 =>
      empty_posExistDefinable_realPos_cond (α := Fin 1 ⊕ Fin 15) h_ne (.inr 0) (P w)
        (shlPosPoly (shlapentokhBound K) i)) (Finset.univ : Finset (Fin 7)))
    (Finset.univ : Finset RealIdx)
  refine posExistDefinable₁_int_of_four_mul_add_one
    (posExistDefinable₁_exists_fin15 (hS_eq.inter (hS_ne.inter hS_pos))) ?_ ?_
  · rintro z ⟨u, heq_mem, hne_mem, hpos_mem⟩
    exact shl_sound hdeg hr1 hreal θ P hP
      (fun i => Set.mem_iInter₂.mp heq_mem i (Finset.mem_univ i))
      (fun i => Set.mem_iInter₂.mp hne_mem i (Finset.mem_univ i))
      (fun w i => Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hpos_mem w (Finset.mem_univ w)) i
        (Finset.mem_univ i))
  · intro t ht
    obtain ⟨u, heq_u, hne_u, hpos_u⟩ := shl_complete hdeg hr1 hreal P hP ht
    refine ⟨u, ?_, ?_, ?_⟩
    · exact Set.mem_iInter₂.mpr fun i _ => heq_u i
    · exact Set.mem_iInter₂.mpr fun i _ => hne_u i
    · exact Set.mem_iInter₂.mpr fun w _ => Set.mem_iInter₂.mpr fun i _ => hpos_u w i

end MainCase

/-! ### 5. Unified Theorem for All Number Fields with `nrComplexPlaces K ≤ 1` -/

/-- **Parameter-free positive-existential definability of `ℤ` in `𝓞 K`** for every number field
`K` with at most one complex place (`NumberField.InfinitePlace.nrComplexPlaces K ≤ 1`), proved
unconditionally under standard Lean axioms. -/
theorem posExistDefinable₁_int_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    (hK : NumberField.InfinitePlace.nrComplexPlaces K ≤ 1)
    [FirstOrder.Ring.CompatibleRing (𝓞 K)] :
    (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring
      (Set.range (Int.cast : ℤ → 𝓞 K)) := by
  by_cases hdim : Module.finrank ℚ K = 1
  · exact posExistDefinable₁_int_of_finrank_eq_one hdim
  · by_cases hr1 : InfinitePlace.nrRealPlaces K = 0
    · exact posExistDefinable₁_int_ringOfIntegers_of_nrRealPlaces_eq_zero hr1 hK
    · have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      exact posExistDefinable₁_int_of_nrRealPlaces_pos hK (Nat.pos_of_ne_zero hr1) (by omega)

end PaperLib.Shlapentokh
