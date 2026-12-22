module

public import PaperLib.Algebra.MvPolynomial.Content
public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Extended Ideals, Snapper's Radical Theorem, Primary Extension, and Generic Prime Fibers

This module develops extended ideals, radical and Jacobson formulas, primary extension, and
generic-fiber localization for `MvPolynomial σ R` along `MvPolynomial.C`:

1. **Extended ideals**: coefficientwise and
   content-ideal membership, `Ideal.mapMvPolynomialCOrderEmbedding`, and commutation with infima,
   suprema, products, powers, and ideal colons.
2. **Snapper & primary extension**: nilradical commutation
   over commutative semirings, general radical commutation over commutative rings, Snapper's
   Jacobson theorem (`[Nonempty σ]`), and prime, primary, and `P`-primary extension via McCoy's
   theorem.
3. **Uppers & generic fiber** (
 ): `Ideal.IsMvUpperTo`,
   `MvPolynomial.nonZeroConstantSubmonoid`,
   `MvPolynomial.genericFiberOrderIso`, and `MvPolynomial.mvUpperToBotEquivPrimeNeBot`.
4. **Separation & sharpness witnesses**: witnesses on
   `MvPolynomial (Fin 2) ℤ`, `[IsEmpty σ]` Jacobson sharpness, and semiring radical sharpness.

## Main declarations

* `Ideal.mem_map_mvPolynomial_C_iff`,
  `Ideal.comap_mvPolynomial_C_map_C`, `Ideal.map_mvPolynomial_C_injective`,
  `Ideal.mapMvPolynomialCOrderEmbedding`,
  `Ideal.map_mvPolynomial_C_colon_set`, `Ideal.map_mvPolynomial_C_colon_ideal`
* `Ideal.radical_bot_mvPolynomial`, `Ideal.radical_map_mvPolynomial_C`,
  `Ideal.jacobson_map_mvPolynomial_C_eq_radical`, `Ideal.jacobson_map_mvPolynomial_C`,
  `Ideal.isPrime_map_mvPolynomial_C_iff`, `Ideal.isPrimary_map_mvPolynomial_C_iff`,
  `Ideal.isPPrimary_map_mvPolynomial_C_iff`
* `Ideal.IsMvUpperTo`, `MvPolynomial.nonZeroConstantSubmonoid`,
  `MvPolynomial.genericFiberOrderIso`, `MvPolynomial.mvUpperToBotEquivPrimeNeBot`
* `Ideal.idealOfVars_isMvUpperTo_bot_fin_two_int`,
  `Ideal.isPPrimary_map_C_span_four_span_two_fin_two_int`,
  `Ideal.jacobson_bot_mvPolynomial_empty_ne_localization_two`,
  `Ideal.exists_radical_map_mvPolynomial_C_ne_nat`

## References

* Violeta Leoreanu-Fotea, Ece Yetkin Celikel, Tarik Arabaci, Unsal Tekir, *Quasi sdf-absorbing
  ideals in commutative rings*, arXiv:2605.05279 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MvPolynomial

namespace Ideal

/-! ### Extended multivariate polynomial ideals and lattice-multiplicative calculus -/
section CommSemiring
variable {R σ : Type*} [CommSemiring R]

/-- Over a commutative semiring `R`, `f : MvPolynomial σ R` belongs to `I.map MvPolynomial.C` if
and only if every coefficient of `f` lies in `I`. -/
theorem mem_map_mvPolynomial_C_iff {I : Ideal R} {f : MvPolynomial σ R} :
    f ∈ I.map (C : R →+* MvPolynomial σ R) ↔ ∀ m : σ →₀ ℕ, f.coeff m ∈ I := by
  classical
  constructor
  · intro hf; refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨x, hx, rfl⟩ m; rw [coeff_C]; split_ifs; exacts [hx, I.zero_mem]
    · intro m; simp
    · intro p q _ _ hp hq m; simp [I.add_mem (hp m) (hq m)]
    · intro p q _ hq m; rw [smul_eq_mul, coeff_mul]
      exact I.sum_mem fun c _ ↦ I.mul_mem_left (p.coeff c.1) (hq c.2)
  · intro hf; rw [f.as_sum]
    refine (I.map (C : R →+* MvPolynomial σ R)).sum_mem fun m _ ↦ ?_
    rw [← mul_one (f.coeff m), ← C_mul_monomial]
    exact Ideal.mul_mem_right _ _ (mem_map_of_mem _ (hf m))

/-- Membership in `I.map MvPolynomial.C` is equivalent to `f.contentIdeal ≤ I`. -/
theorem mem_map_mvPolynomial_C_iff_contentIdeal_le {I : Ideal R} {f : MvPolynomial σ R} :
    f ∈ I.map (C : R →+* MvPolynomial σ R) ↔ f.contentIdeal ≤ I :=
  mem_map_mvPolynomial_C_iff.trans MvPolynomial.contentIdeal_le_iff.symm

/-- Contracting `I.map MvPolynomial.C` back along `MvPolynomial.C` recovers `I`. -/
@[scoped simp] theorem comap_mvPolynomial_C_map_C (I : Ideal R) :
    (I.map (C : R →+* MvPolynomial σ R)).comap (C : R →+* MvPolynomial σ R) = I := by
  classical
  ext r; simp only [mem_comap, mem_map_mvPolynomial_C_iff, coeff_C]
  refine ⟨fun h ↦ by simpa using h 0, fun hr m ↦ ?_⟩; split_ifs; exacts [hr, I.zero_mem]

/-- Ideal extension `I ↦ I.map MvPolynomial.C` from `R` to `MvPolynomial σ R` is injective. -/
theorem map_mvPolynomial_C_injective :
    Function.Injective (Ideal.map (C : R →+* MvPolynomial σ R)) :=
  Function.LeftInverse.injective comap_mvPolynomial_C_map_C

/-- Extension along `MvPolynomial.C` reflects ideal inclusion: `I.map C ≤ I'.map C ↔ I ≤ I'`. -/
@[scoped simp] theorem map_mvPolynomial_C_le_iff {I I' : Ideal R} :
    I.map (C : R →+* MvPolynomial σ R) ≤ I'.map (C : R →+* MvPolynomial σ R) ↔ I ≤ I' :=
  ⟨fun h ↦ by simpa using comap_mono (f := (C : R →+* MvPolynomial σ R)) h, fun h ↦ map_mono h⟩

/-- Extension along `MvPolynomial.C` reflects ideal equality: `I.map C = I'.map C ↔ I = I'`. -/
@[scoped simp] theorem map_mvPolynomial_C_inj {I I' : Ideal R} :
    I.map (C : R →+* MvPolynomial σ R) = I'.map C ↔ I = I' := map_mvPolynomial_C_injective.eq_iff

/-- Extension along `MvPolynomial.C` reflects strict ideal inclusion:
`I.map C < I'.map C ↔ I < I'`. -/
@[scoped simp] theorem map_mvPolynomial_C_lt_iff {I I' : Ideal R} :
    I.map (C : R →+* MvPolynomial σ R) < I'.map C ↔ I < I' :=
  lt_iff_lt_of_le_iff_le' map_mvPolynomial_C_le_iff map_mvPolynomial_C_le_iff

/-- An extended ideal `I.map MvPolynomial.C` equals `⊤` if and only if `I = ⊤`. -/
@[scoped simp] theorem map_mvPolynomial_C_eq_top_iff {I : Ideal R} :
    I.map (C : R →+* MvPolynomial σ R) = ⊤ ↔ I = ⊤ := by
  rw [← map_top (C : R →+* MvPolynomial σ R), map_mvPolynomial_C_inj]

/-- An extended ideal `I.map MvPolynomial.C` equals `⊥` if and only if `I = ⊥`. -/
@[scoped simp] theorem map_mvPolynomial_C_eq_bot_iff {I : Ideal R} :
    I.map (C : R →+* MvPolynomial σ R) = ⊥ ↔ I = ⊥ := by
  rw [← map_bot (f := (C : R →+* MvPolynomial σ R)), map_mvPolynomial_C_inj]

variable (σ) in
/-- The order embedding `Ideal R ↪o Ideal (MvPolynomial σ R)` given by extension along `C`. -/
@[expose] def mapMvPolynomialCOrderEmbedding : Ideal R ↪o Ideal (MvPolynomial σ R) where
  toFun := Ideal.map (C : R →+* MvPolynomial σ R)
  inj' := map_mvPolynomial_C_injective
  map_rel_iff' := map_mvPolynomial_C_le_iff

variable (σ) in
/-- Definitional unfolding of `Ideal.mapMvPolynomialCOrderEmbedding`. -/
theorem mapMvPolynomialCOrderEmbedding_def :
    mapMvPolynomialCOrderEmbedding (R := R) σ =
      ⟨⟨Ideal.map (C : R →+* MvPolynomial σ R), map_mvPolynomial_C_injective⟩,
        map_mvPolynomial_C_le_iff⟩ := rfl

/-- Evaluation formula for `Ideal.mapMvPolynomialCOrderEmbedding`. -/
@[simp, grind =] theorem mapMvPolynomialCOrderEmbedding_apply (I : Ideal R) :
    mapMvPolynomialCOrderEmbedding σ I = I.map (C : R →+* MvPolynomial σ R) := rfl

/-- Multivariate polynomial ideal extension commutes with binary intersections. -/
theorem map_mvPolynomial_C_inf (I I' : Ideal R) :
    (I ⊓ I').map (C : R →+* MvPolynomial σ R) = I.map C ⊓ I'.map C := by
  ext f; simp [mem_map_mvPolynomial_C_iff, forall_and]

/-- Multivariate polynomial ideal extension commutes with arbitrary indexed infima. -/
theorem map_mvPolynomial_C_iInf {ι : Sort*} (I : ι → Ideal R) :
    (⨅ i, I i).map (C : R →+* MvPolynomial σ R) = ⨅ i, (I i).map C := by
  ext f; simp only [mem_map_mvPolynomial_C_iff, Submodule.mem_iInf]; exact forall_comm

/-- Multivariate polynomial ideal extension commutes with set infima. -/
theorem map_mvPolynomial_C_sInf (S : Set (Ideal R)) :
    (sInf S).map (C : R →+* MvPolynomial σ R) = sInf (Ideal.map C '' S) := by
  rw [sInf_eq_iInf, map_mvPolynomial_C_iInf, sInf_image]; simp only [map_mvPolynomial_C_iInf]

/-- Multivariate polynomial ideal extension commutes with binary suprema. -/
theorem map_mvPolynomial_C_sup (I I' : Ideal R) :
    (I ⊔ I').map (C : R →+* MvPolynomial σ R) = I.map C ⊔ I'.map C :=
  map_sup I I' (C : R →+* MvPolynomial σ R)

/-- Multivariate polynomial ideal extension commutes with arbitrary indexed suprema. -/
theorem map_mvPolynomial_C_iSup {ι : Sort*} (I : ι → Ideal R) :
    (⨆ i, I i).map (C : R →+* MvPolynomial σ R) = ⨆ i, (I i).map C :=
  map_iSup (C : R →+* MvPolynomial σ R) I

/-- Multivariate polynomial ideal extension commutes with binary ideal products. -/
theorem map_mvPolynomial_C_mul (I I' : Ideal R) :
    (I * I').map (C : R →+* MvPolynomial σ R) =
      I.map (C : R →+* MvPolynomial σ R) * I'.map (C : R →+* MvPolynomial σ R) := by
  classical
  refine le_antisymm (map_le_iff_le_comap.mpr <| mul_le.mpr fun a ha b hb ↦ ?_)
    (mul_le.mpr fun f hf g hg ↦ ?_)
  · rw [mem_comap, map_mul]; exact mul_mem_mul (mem_map_of_mem _ ha) (mem_map_of_mem _ hb)
  · rw [mem_map_mvPolynomial_C_iff] at hf hg ⊢
    exact fun m ↦ coeff_mul f g m ▸ (I * I').sum_mem fun c _ ↦ mul_mem_mul (hf c.1) (hg c.2)

/-- Multivariate polynomial ideal extension commutes with ideal powers. -/
theorem map_mvPolynomial_C_pow (I : Ideal R) (n : ℕ) :
    (I ^ n).map (C : R →+* MvPolynomial σ R) = I.map (C : R →+* MvPolynomial σ R) ^ n := by
  induction n with
  | zero => rw [Submodule.pow_zero, one_eq_top, map_top, Submodule.pow_zero, one_eq_top]
  | succ n ih => rw [Submodule.pow_succ, map_mvPolynomial_C_mul, ih, Submodule.pow_succ]

/-- Commutation of multivariate polynomial ideal extension with set colons over a commutative
semiring: `(I :_R S) R[X_σ] = (I R[X_σ] :_{R[X_σ]} C(S))`. -/
theorem map_mvPolynomial_C_colon_set (I : Ideal R) (S : Set R) :
    (I.colon S).map (C : R →+* MvPolynomial σ R) =
      (I.map (C : R →+* MvPolynomial σ R)).colon ((C : R →+* MvPolynomial σ R) '' S) := by
  ext f
  simp only [mem_map_mvPolynomial_C_iff, Submodule.mem_colon, Set.forall_mem_image, smul_eq_mul]
  refine ⟨fun h s hs m ↦ ?_, fun h m s hs ↦ ?_⟩
  · rw [mul_comm, coeff_C_mul, mul_comm]; exact h m s hs
  · have hm := h hs m; rwa [mul_comm, coeff_C_mul, mul_comm] at hm

/-- Commutation of multivariate polynomial ideal extension with ideal colons over a commutative
semiring: `(I :_R K) R[X_σ] = (I R[X_σ] :_{R[X_σ]} K R[X_σ])`. -/
theorem map_mvPolynomial_C_colon_ideal (I K : Ideal R) :
    (I.colon (K : Set R)).map (C : R →+* MvPolynomial σ R) =
      (I.map (C : R →+* MvPolynomial σ R)).colon
        (K.map (C : R →+* MvPolynomial σ R) : Set (MvPolynomial σ R)) :=
  (map_mvPolynomial_C_colon_set I K).trans Submodule.colon_span.symm

end CommSemiring

/-! ### Multivariate Snapper radical, Jacobson, and primary extension theorems -/
section SemiringRadical
variable {R σ : Type*} [CommSemiring R]

/-- Over any commutative semiring `R`, `I.radical.map MvPolynomial.C ≤ (I.map C).radical`. -/
theorem map_mvPolynomial_C_radical_le (I : Ideal R) :
    I.radical.map (C : R →+* MvPolynomial σ R) ≤ (I.map (C : R →+* MvPolynomial σ R)).radical := by
  classical
  intro f hf; rw [f.as_sum]
  refine (I.map (C : R →+* MvPolynomial σ R)).radical.sum_mem fun m _ ↦ ?_
  obtain ⟨k, hk⟩ := mem_radical_iff.mp (mem_map_mvPolynomial_C_iff.mp hf m)
  rw [← mul_one (f.coeff m), ← C_mul_monomial]
  exact Ideal.mul_mem_right _ _ ⟨k, map_pow C (f.coeff m) k ▸ mem_map_of_mem _ hk⟩

private lemma isNilpotent_of_add_isNilpotent {A : Type*} [CommSemiring A] {a b : A}
    (ha : IsNilpotent a) (hab : IsNilpotent (a + b)) : IsNilpotent b := by
  obtain ⟨m, hm⟩ := ha; obtain ⟨k, hk⟩ := hab
  suffices ∀ s : ℕ, s ≤ m → a ^ (m - s) * b ^ (k * s) = 0 from ⟨k * m, by simpa using this m le_rfl⟩
  intro s hs; induction s with
  | zero => simp [hm]
  | succ s ih =>
    have ⟨u, hu⟩ : ∃ u : A, (a + b) ^ k = u * a + b ^ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact ⟨0, by simp⟩
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.choose_zero_right,
          Nat.cast_one, mul_one, Nat.sub_zero]
        refine ⟨∑ x ∈ Finset.range (k' + 1),
          a ^ x * b ^ (k' + 1 - (x + 1)) * (Nat.choose (k' + 1) (x + 1) : A), ?_⟩
        congr 1; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ]; ring
    have hmul : a ^ (m - (s + 1)) * b ^ (k * s) * (u * a + b ^ k) = 0 := by rw [← hu, hk, mul_zero]
    have hsub : m - s = m - (s + 1) + 1 := by omega
    have h1 : a ^ (m - (s + 1)) * b ^ (k * s) * (u * a) = u * (a ^ (m - s) * b ^ (k * s)) := by
      rw [hsub, pow_succ]; ring
    have h2 : a ^ (m - (s + 1)) * b ^ (k * s) * b ^ k = a ^ (m - (s + 1)) * b ^ (k * (s + 1)) := by
      rw [mul_add, mul_one, pow_add, mul_assoc]
    rwa [mul_add, h1, ih (Nat.le_of_succ_le hs), mul_zero, zero_add, h2] at hmul

private lemma coeff_isNilpotent_of_isNilpotent_polynomial :
    ∀ (d : ℕ) (p : Polynomial R), p.natDegree ≤ d → IsNilpotent p → ∀ n : ℕ, IsNilpotent (p.coeff n)
  | 0, p, hd, ⟨k, hpk⟩, n => by
    rcases eq_or_ne n 0 with rfl | hn0
    · have hpC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
      have hc : (p ^ k).coeff 0 = p.coeff 0 ^ k := by
        conv_lhs => rw [hpC, ← map_pow, Polynomial.coeff_C_zero]
      exact ⟨k, by rwa [hpk, Polynomial.coeff_zero, eq_comm] at hc⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (Nat.pos_of_ne_zero hn0))]
      exact IsNilpotent.zero
  | d + 1, p, hd, hp, n => by
    by_cases hle : p.natDegree ≤ d
    · exact coeff_isNilpotent_of_isNilpotent_polynomial d p hle hp n
    · have hdeg : p.natDegree = d + 1 := by omega
      have hlead : IsNilpotent (p.coeff (d + 1)) := by
        obtain ⟨k, hpk⟩ := hp
        have hc : (p ^ k).coeff (k * (d + 1)) = p.coeff (d + 1) ^ k := by
          conv_rhs => rw [← hdeg, ← Polynomial.leadingCoeff]
          simpa [hdeg, mul_comm] using Polynomial.coeff_pow_mul_natDegree p k
        exact ⟨k, by rwa [hpk, Polynomial.coeff_zero, eq_comm] at hc⟩
      rcases lt_trichotomy n (d + 1) with hlt | rfl | hgt
      · let g : Polynomial R := p.erase (d + 1)
        have hp_eq : p = Polynomial.monomial (d + 1) (p.coeff (d + 1)) + g :=
          (Polynomial.monomial_add_erase p (d + 1)).symm
        have hg_deg : g.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hj'
          · dsimp only [g]; rw [Polynomial.coeff_erase, ite_eq_left rfl]
          · dsimp only [g]; rw [Polynomial.coeff_erase, ite_eq_right hj'.ne']
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hj')
        obtain ⟨m, hm⟩ := hlead
        have hmon_nil : IsNilpotent (Polynomial.monomial (d + 1) (p.coeff (d + 1))) :=
          ⟨m, by rw [Polynomial.monomial_pow, hm, Polynomial.monomial_zero_right]⟩
        have hgn : g.coeff n = p.coeff n := by
          dsimp only [g]; rw [Polynomial.coeff_erase, ite_eq_right hlt.ne]
        rw [← hgn]
        exact coeff_isNilpotent_of_isNilpotent_polynomial d g hg_deg
          (isNilpotent_of_add_isNilpotent hmon_nil (hp_eq ▸ hp)) n
      · exact hlead
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]; exact IsNilpotent.zero

/-- Over any commutative semiring `R`, `(⊥ : Ideal (MvPolynomial σ R)).radical` equals
`(⊥ : Ideal R).radical.map MvPolynomial.C`. -/
theorem radical_bot_mvPolynomial :
    (⊥ : Ideal (MvPolynomial σ R)).radical =
      (⊥ : Ideal R).radical.map (C : R →+* MvPolynomial σ R) := by
  refine le_antisymm ?_ (by simpa only [map_bot] using map_mvPolynomial_C_radical_le (σ := σ) ⊥)
  intro f hf; rw [mem_map_mvPolynomial_C_iff]
  obtain ⟨k, hfk⟩ := mem_radical_iff.mp hf; rw [mem_bot] at hfk
  classical
  intro m; let T : Finset (σ →₀ ℕ) := insert m f.support
  obtain ⟨w, hw⟩ := Finsupp.exists_injOn_weight T
  let K : MvPolynomial σ R →ₐ[R] Polynomial R := aeval fun i ↦ (Polynomial.X : Polynomial R) ^ w i
  have hfT : (f.support : Set (σ →₀ ℕ)) ⊆ (T : Set (σ →₀ ℕ)) := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))
  have hmT : m ∈ (T : Set (σ →₀ ℕ)) := Finset.mem_coe.mpr (Finset.mem_insert_self m f.support)
  obtain ⟨n, hn⟩ := coeff_isNilpotent_of_isNilpotent_polynomial (K f).natDegree (K f) le_rfl
    ⟨k, by rw [← map_pow, hfk, map_zero]⟩ (Finsupp.weight w m)
  exact ⟨n, MvPolynomial.coeff_aeval_X_pow_weight hw hfT hmT ▸ hn⟩

end SemiringRadical

section SnapperAndPrimary
variable {R σ : Type*} [CommRing R]

/-- **Multivariate radical commutation**: for every ideal `I` of a commutative ring `R`,
`√(I R[X_σ]) = √I R[X_σ]`. -/
@[scoped simp] theorem radical_map_mvPolynomial_C (I : Ideal R) :
    (I.map (C : R →+* MvPolynomial σ R)).radical =
      I.radical.map (C : R →+* MvPolynomial σ R) := by
  ext f; rw [mem_map_mvPolynomial_C_iff]
  have hrad : f ∈ (I.map (C : R →+* MvPolynomial σ R)).radical ↔
      IsNilpotent (f.map (Ideal.Quotient.mk I)) :=
    mem_radical_iff.trans <| exists_congr fun k ↦ by
      rw [← map_pow, ← RingHom.mem_ker, MvPolynomial.ker_map, Ideal.mk_ker]
  rw [hrad, MvPolynomial.isNilpotent_iff]
  refine forall_congr' fun m ↦ ?_
  rw [coeff_map, mem_radical_iff]
  simp only [IsNilpotent, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]

/-- Over a commutative ring `R`, `I.map MvPolynomial.C` is radical if and only if `I` is radical. -/
@[scoped simp] theorem isRadical_map_mvPolynomial_C_iff {I : Ideal R} :
    (I.map (C : R →+* MvPolynomial σ R)).IsRadical ↔ I.IsRadical := by
  rw [← radical_eq_iff, ← radical_eq_iff, radical_map_mvPolynomial_C, map_mvPolynomial_C_inj]

/-- If `I` is a radical ideal of `R`, then `I.map MvPolynomial.C` is a radical ideal. -/
theorem IsRadical.map_mvPolynomial_C {I : Ideal R} (hI : I.IsRadical) :
    (I.map (C : R →+* MvPolynomial σ R)).IsRadical :=
  isRadical_map_mvPolynomial_C_iff.mpr hI

/-- **Multivariate Snapper Jacobson theorem**: over a commutative ring `R`, whenever `σ` is
nonempty, `(I.map MvPolynomial.C).jacobson = (I.map MvPolynomial.C).radical`. -/
theorem jacobson_map_mvPolynomial_C_eq_radical [Nonempty σ] (I : Ideal R) :
    (I.map (C : R →+* MvPolynomial σ R)).jacobson =
      (I.map (C : R →+* MvPolynomial σ R)).radical := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  refine le_antisymm (fun f hf ↦ ?_) radical_le_jacobson
  obtain ⟨z, hz⟩ := mem_jacobson_iff.mp hf (X i₀)
  have hker : (z * X i₀ * f + z - 1).map (Ideal.Quotient.mk I) = 0 := by
    rwa [← RingHom.mem_ker, MvPolynomial.ker_map, Ideal.mk_ker]
  have hmul : (1 + X i₀ * f.map (Ideal.Quotient.mk I)) * z.map (Ideal.Quotient.mk I) = 1 := by
    apply sub_eq_zero.mp; convert hker using 1
    simp only [map_sub, map_add, map_mul, map_one, map_X]; ring
  have hu : IsUnit (1 + X i₀ * f.map (Ideal.Quotient.mk I)) := .of_mul_eq_one _ hmul
  have hnil : IsNilpotent (f.map (Ideal.Quotient.mk I)) :=
    MvPolynomial.isNilpotent_iff.mpr fun m ↦ by
      have hm0 : m + Finsupp.single i₀ 1 ≠ 0 := fun h ↦ by
        have hi := Finsupp.ext_iff.mp h i₀; simp at hi
      have hcoeff :
          (1 + X i₀ * f.map (Ideal.Quotient.mk I)).coeff (m + Finsupp.single i₀ 1) =
            (f.map (Ideal.Quotient.mk I)).coeff m := by
        rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_one,
          ite_eq_right hm0, zero_add, add_comm m, coeff_X_mul]
      exact hcoeff ▸ (MvPolynomial.isUnit_iff.mp hu).2 _ hm0
  obtain ⟨k, hk⟩ := hnil
  exact ⟨k, by rwa [← Ideal.mk_ker (I := I), ← MvPolynomial.ker_map, RingHom.mem_ker, map_pow]⟩

/-- **Multivariate Snapper Jacobson formula**: whenever `σ` is nonempty,
`(I.map MvPolynomial.C).jacobson = I.radical.map MvPolynomial.C`. -/
@[scoped simp] theorem jacobson_map_mvPolynomial_C [Nonempty σ] (I : Ideal R) :
    (I.map (C : R →+* MvPolynomial σ R)).jacobson =
      I.radical.map (C : R →+* MvPolynomial σ R) := by
  rw [jacobson_map_mvPolynomial_C_eq_radical, radical_map_mvPolynomial_C]

/-- Whenever `σ` is nonempty, `(⊥ : Ideal (MvPolynomial σ R)).jacobson` equals
`(⊥ : Ideal R).radical.map MvPolynomial.C`. -/
theorem jacobson_bot_mvPolynomial [Nonempty σ] :
    (⊥ : Ideal (MvPolynomial σ R)).jacobson =
      (⊥ : Ideal R).radical.map (C : R →+* MvPolynomial σ R) := by
  simpa only [map_bot] using jacobson_map_mvPolynomial_C (σ := σ) (⊥ : Ideal R)

/-- Over a commutative ring `R` with `[Nonempty σ]`, `(I.map C).jacobson = I.map C` iff `I` is
radical. -/
theorem jacobson_map_mvPolynomial_C_eq_self_iff [Nonempty σ] {I : Ideal R} :
    (I.map (C : R →+* MvPolynomial σ R)).jacobson =
      I.map (C : R →+* MvPolynomial σ R) ↔ I.IsRadical := by
  rw [jacobson_map_mvPolynomial_C, map_mvPolynomial_C_inj, radical_eq_iff]

/-- Over a commutative ring `R`, `P.map MvPolynomial.C` is prime iff `P` is prime. -/
@[scoped simp] theorem isPrime_map_mvPolynomial_C_iff {P : Ideal R} :
    (P.map (C : R →+* MvPolynomial σ R)).IsPrime ↔ P.IsPrime := by
  refine ⟨fun hP ↦ comap_mvPolynomial_C_map_C (σ := σ) P ▸ hP.comap C, fun hP ↦ ?_⟩
  rw [← Ideal.Quotient.isDomain_iff_prime] at hP ⊢
  have : IsDomain (MvPolynomial σ (R ⧸ P)) := inferInstance
  exact (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ) P).symm.toMulEquiv.isDomain _

/-- If `P` is prime in `R`, then `P.map MvPolynomial.C` is prime in `MvPolynomial σ R`. -/
theorem IsPrime.map_mvPolynomial_C {P : Ideal R} (hP : P.IsPrime) :
    (P.map (C : R →+* MvPolynomial σ R)).IsPrime :=
  isPrime_map_mvPolynomial_C_iff.mpr hP

/-- **Multivariate primary ideal extension**: over a commutative ring `R`, `Q.map MvPolynomial.C` is
primary iff `Q` is primary. -/
@[scoped simp] theorem isPrimary_map_mvPolynomial_C_iff {Q : Ideal R} :
    (Q.map (C : R →+* MvPolynomial σ R)).IsPrimary ↔ Q.IsPrimary := by
  refine ⟨fun h ↦ comap_mvPolynomial_C_map_C (σ := σ) Q ▸ h.comap C, fun hQ ↦ ?_⟩
  rw [Ideal.isPrimary_iff] at hQ ⊢
  refine ⟨fun htop ↦ hQ.1 (map_mvPolynomial_C_eq_top_iff.mp htop), fun {f g} hfg ↦ ?_⟩
  by_cases hf : f ∈ Q.map (C : R →+* MvPolynomial σ R)
  · exact Or.inl hf
  · refine Or.inr ?_
    rw [radical_map_mvPolynomial_C, mem_map_mvPolynomial_C_iff]
    have hf0 : f.map (Ideal.Quotient.mk Q) ≠ 0 := by
      rwa [ne_eq, ← RingHom.mem_ker, MvPolynomial.ker_map, Ideal.mk_ker]
    have hgf0 : g.map (Ideal.Quotient.mk Q) * f.map (Ideal.Quotient.mk Q) = 0 := by
      rw [← map_mul, mul_comm, ← RingHom.mem_ker, MvPolynomial.ker_map, Ideal.mk_ker]; exact hfg
    obtain ⟨u, hu0, hug⟩ :=
      MvPolynomial.exists_ne_zero_mul_eq_zero_iff_smul.mp ⟨f.map (Ideal.Quotient.mk Q), hf0, hgf0⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    have haQ : a ∉ Q := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem] at hu0
    intro m
    have ham : a * g.coeff m ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      have hm := congr_arg (fun p ↦ p.coeff m) hug
      simpa [smul_eq_mul, coeff_map] using hm
    exact (hQ.2 ham).resolve_left haQ

/-- If `Q` is primary in `R`, then `Q.map MvPolynomial.C` is primary in `MvPolynomial σ R`. -/
theorem IsPrimary.map_mvPolynomial_C {Q : Ideal R} (hQ : Q.IsPrimary) :
    (Q.map (C : R →+* MvPolynomial σ R)).IsPrimary :=
  isPrimary_map_mvPolynomial_C_iff.mpr hQ

/-- **Multivariate `P`-primary ideal extension**: `Q.map MvPolynomial.C` is
`(P.map MvPolynomial.C)`-primary iff `Q` is `P`-primary. -/
theorem isPPrimary_map_mvPolynomial_C_iff {Q P : Ideal R} :
    (Q.map (C : R →+* MvPolynomial σ R)).IsPPrimary (P.map (C : R →+* MvPolynomial σ R)) ↔
      Q.IsPPrimary P := by
  rw [isPPrimary_iff, isPPrimary_iff, isPrimary_map_mvPolynomial_C_iff,
    radical_map_mvPolynomial_C, map_mvPolynomial_C_inj]

/-- If `Q` is `P`-primary in `R`, then `Q.map C` is `(P.map C)`-primary in `MvPolynomial σ R`. -/
theorem IsPPrimary.map_mvPolynomial_C {Q P : Ideal R} (h : Q.IsPPrimary P) :
    (Q.map (C : R →+* MvPolynomial σ R)).IsPPrimary (P.map (C : R →+* MvPolynomial σ R)) :=
  isPPrimary_map_mvPolynomial_C_iff.mpr h

end SnapperAndPrimary

/-! ### Multivariate uppers to prime ideals -/
section UpperToPrime
variable {R σ : Type*} [CommSemiring R]

/-- Over a commutative semiring `R`, an ideal `Q` of `MvPolynomial σ R` is an *upper to* an ideal
`p` of `R` if `Q` is prime, `Q ∩ R = p`, and `Q ≠ p R[X_σ]`. -/
@[expose] def IsMvUpperTo (Q : Ideal (MvPolynomial σ R)) (p : Ideal R) : Prop :=
  Q.IsPrime ∧ Q.comap (C : R →+* MvPolynomial σ R) = p ∧ Q ≠ p.map (C : R →+* MvPolynomial σ R)

/-- Definitional unfolding of `Ideal.IsMvUpperTo`. -/
theorem isMvUpperTo_def (Q : Ideal (MvPolynomial σ R)) (p : Ideal R) :
    Q.IsMvUpperTo p = (Q.IsPrime ∧ Q.comap (C : R →+* MvPolynomial σ R) = p ∧
      Q ≠ p.map (C : R →+* MvPolynomial σ R)) := rfl

/-- Logical unfolding of `Ideal.IsMvUpperTo`. -/
@[grind =] theorem isMvUpperTo_iff {Q : Ideal (MvPolynomial σ R)} {p : Ideal R} :
    Q.IsMvUpperTo p ↔ Q.IsPrime ∧ Q.comap (C : R →+* MvPolynomial σ R) = p ∧
      Q ≠ p.map (C : R →+* MvPolynomial σ R) := Iff.rfl

/-- Every upper `Q` to `p` is a prime ideal of `MvPolynomial σ R`. -/
theorem IsMvUpperTo.isPrime {Q : Ideal (MvPolynomial σ R)} {p : Ideal R} (h : Q.IsMvUpperTo p) :
    Q.IsPrime := h.1

/-- Every upper `Q` to `p` contracts along `MvPolynomial.C` to `p`. -/
theorem IsMvUpperTo.comap_C_eq {Q : Ideal (MvPolynomial σ R)} {p : Ideal R} (h : Q.IsMvUpperTo p) :
    Q.comap (C : R →+* MvPolynomial σ R) = p := h.2.1

/-- Every upper `Q` to `p` is distinct from the extended ideal `p.map MvPolynomial.C`. -/
theorem IsMvUpperTo.ne_map_C {Q : Ideal (MvPolynomial σ R)} {p : Ideal R} (h : Q.IsMvUpperTo p) :
    Q ≠ p.map (C : R →+* MvPolynomial σ R) := h.2.2

/-- If `Q` is an upper to `p`, then the base ideal `p` is prime in `R`. -/
theorem IsMvUpperTo.isPrime_base {Q : Ideal (MvPolynomial σ R)} {p : Ideal R}
    (h : Q.IsMvUpperTo p) : p.IsPrime :=
  have _ : Q.IsPrime := h.isPrime; h.comap_C_eq ▸ IsPrime.comap (C : R →+* MvPolynomial σ R)

/-- Every upper `Q` to `p` strictly contains `p.map MvPolynomial.C`. -/
theorem IsMvUpperTo.map_C_lt {Q : Ideal (MvPolynomial σ R)} {p : Ideal R} (h : Q.IsMvUpperTo p) :
    p.map (C : R →+* MvPolynomial σ R) < Q :=
  lt_of_le_of_ne (h.comap_C_eq ▸ map_comap_le) h.ne_map_C.symm

/-- Every upper `Q` to `p` is nonzero. -/
theorem IsMvUpperTo.ne_bot {Q : Ideal (MvPolynomial σ R)} {p : Ideal R} (h : Q.IsMvUpperTo p) :
    Q ≠ ⊥ := (bot_le.trans_lt h.map_C_lt).ne'

/-- Every upper `Q` to `p` lies over `p`. -/
theorem IsMvUpperTo.liesOver {Q : Ideal (MvPolynomial σ R)} {p : Ideal R} (h : Q.IsMvUpperTo p) :
    Q.LiesOver p := ⟨h.comap_C_eq.symm⟩

/-- Characterization of `Ideal.IsMvUpperTo` via strict containment `p R[X_σ] < Q`. -/
theorem isMvUpperTo_iff_map_C_lt {Q : Ideal (MvPolynomial σ R)} {p : Ideal R} :
    Q.IsMvUpperTo p ↔ Q.IsPrime ∧ Q.comap (C : R →+* MvPolynomial σ R) = p ∧
      p.map (C : R →+* MvPolynomial σ R) < Q :=
  ⟨fun h ↦ ⟨h.isPrime, h.comap_C_eq, h.map_C_lt⟩, fun ⟨hQ, hc, hlt⟩ ↦ ⟨hQ, hc, hlt.ne'⟩⟩

/-- No extended ideal `I.map MvPolynomial.C` is an upper to any ideal `I'` of `R`. -/
theorem not_isMvUpperTo_map_C (I I' : Ideal R) :
    ¬ (I.map (C : R →+* MvPolynomial σ R)).IsMvUpperTo I' := by
  rintro ⟨_, hcomap, hne⟩; rw [comap_mvPolynomial_C_map_C] at hcomap; exact hne (congr_arg _ hcomap)

/-- For every ideal `I` of `R`, `I.map MvPolynomial.C` is not an upper to `I`. -/
theorem not_map_C_isMvUpperTo_self (I : Ideal R) :
    ¬ (I.map (C : R →+* MvPolynomial σ R)).IsMvUpperTo I := not_isMvUpperTo_map_C I I

/-- **Multivariate prime fiber dichotomy**: any prime ideal `Q` of `MvPolynomial σ R` contracting
to `p` is either `p.map MvPolynomial.C` or an upper to `p`. -/
theorem eq_map_C_or_isMvUpperTo_of_comap_C_eq {Q : Ideal (MvPolynomial σ R)} {p : Ideal R}
    [Q.IsPrime] (hcomap : Q.comap (C : R →+* MvPolynomial σ R) = p) :
    Q = p.map (C : R →+* MvPolynomial σ R) ∨ Q.IsMvUpperTo p :=
  if hEq : Q = p.map (C : R →+* MvPolynomial σ R) then Or.inl hEq else Or.inr ⟨‹_›, hcomap, hEq⟩

/-- For a prime ideal `Q` contracting to `p`, `Q.IsMvUpperTo p ↔ Q ≠ p.map MvPolynomial.C`. -/
theorem isMvUpperTo_iff_ne_map_C {Q : Ideal (MvPolynomial σ R)} {p : Ideal R} [Q.IsPrime]
    (hcomap : Q.comap (C : R →+* MvPolynomial σ R) = p) :
    Q.IsMvUpperTo p ↔ Q ≠ p.map (C : R →+* MvPolynomial σ R) :=
  ⟨IsMvUpperTo.ne_map_C, fun hne ↦ ⟨‹_›, hcomap, hne⟩⟩

/-- `Q` is an upper to `⊥` iff `Q` is a nonzero prime ideal with `Q ∩ R = ⊥`. -/
theorem isMvUpperTo_bot_iff {Q : Ideal (MvPolynomial σ R)} :
    Q.IsMvUpperTo (⊥ : Ideal R) ↔ Q.IsPrime ∧ Q.comap (C : R →+* MvPolynomial σ R) = ⊥ ∧ Q ≠ ⊥ := by
  rw [isMvUpperTo_iff, map_bot]

end UpperToPrime
end Ideal

/-! ### Generic-fiber localization and prime correspondence over an integral domain -/
namespace MvPolynomial

section NonZeroConstantSubmonoid

/-- The multiplicative submonoid `C(R⁰) ⊆ MvPolynomial σ R` of scalar constant polynomials attached
to non-zero-divisors of `R`. -/
@[expose] def nonZeroConstantSubmonoid (σ R : Type*) [CommSemiring R] :
    Submonoid (MvPolynomial σ R) :=
  (nonZeroDivisors R).map (C (σ := σ) (R := R)).toMonoidHom

/-- Definitional unfolding of `MvPolynomial.nonZeroConstantSubmonoid`. -/
theorem nonZeroConstantSubmonoid_def (σ R : Type*) [CommSemiring R] :
    nonZeroConstantSubmonoid σ R = (nonZeroDivisors R).map (C (σ := σ) (R := R)).toMonoidHom := rfl

/-- A polynomial `f : MvPolynomial σ R` belongs to `MvPolynomial.nonZeroConstantSubmonoid σ R` if
and only if `f = C d` for some `d ∈ nonZeroDivisors R`. -/
@[grind =]
theorem mem_nonZeroConstantSubmonoid_iff {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R} :
    f ∈ nonZeroConstantSubmonoid σ R ↔ ∃ d ∈ nonZeroDivisors R, C d = f := Submonoid.mem_map

/-- `C d ∈ nonZeroConstantSubmonoid σ R ↔ d ∈ nonZeroDivisors R`. -/
theorem C_mem_nonZeroConstantSubmonoid_iff {σ R : Type*} [CommSemiring R] {d : R} :
    (C d : MvPolynomial σ R) ∈ nonZeroConstantSubmonoid σ R ↔ d ∈ nonZeroDivisors R := by
  simp only [mem_nonZeroConstantSubmonoid_iff, C_inj, exists_eq_right]

/-- Over a nontrivial commutative semiring without zero divisors,
`nonZeroConstantSubmonoid σ R = C(R \ {0})`. -/
theorem mem_nonZeroConstantSubmonoid_iff_exists_ne_zero {σ R : Type*} [CommSemiring R]
    [NoZeroDivisors R] [Nontrivial R] {f : MvPolynomial σ R} :
    f ∈ nonZeroConstantSubmonoid σ R ↔ ∃ d : R, d ≠ 0 ∧ C d = f := by
  simp [mem_nonZeroConstantSubmonoid_iff, mem_nonZeroDivisors_iff_ne_zero]

/-- Over a nontrivial commutative semiring without zero divisors, `I` is disjoint from
`nonZeroConstantSubmonoid σ R` iff `I ∩ R = ⊥`. -/
theorem disjoint_nonZeroConstantSubmonoid_iff (σ R : Type*) [CommSemiring R] [NoZeroDivisors R]
    [Nontrivial R] {I : Ideal (MvPolynomial σ R)} :
    Disjoint (nonZeroConstantSubmonoid σ R : Set (MvPolynomial σ R)) (I : Set (MvPolynomial σ R)) ↔
      I.comap (C : R →+* MvPolynomial σ R) = ⊥ := by
  rw [Set.disjoint_left, Submodule.eq_bot_iff]
  refine ⟨fun h d hd ↦ by_contra fun hd0 ↦
    h (mem_nonZeroConstantSubmonoid_iff.mpr ⟨d, mem_nonZeroDivisors_of_ne_zero hd0, rfl⟩) hd,
    fun h f hf hdI ↦ ?_⟩
  obtain ⟨d, hd, rfl⟩ := mem_nonZeroConstantSubmonoid_iff.mp hf
  exact nonZeroDivisors.ne_zero hd (h d hdI)

end NonZeroConstantSubmonoid

section Localization
variable (σ R K : Type*) [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- If `K` is a fraction ring of `R`, then `MvPolynomial σ K` is a localization of
`MvPolynomial σ R` at `MvPolynomial.nonZeroConstantSubmonoid σ R` along
`MvPolynomial.map (algebraMap R K)`. -/
theorem isLocalization_nonZeroConstantSubmonoid :
    @IsLocalization (MvPolynomial σ R) _ (nonZeroConstantSubmonoid σ R) (MvPolynomial σ K) _
      (MvPolynomial.map (algebraMap R K)).toAlgebra := by
  let _ : Algebra (MvPolynomial σ R) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
  exact MvPolynomial.isLocalization (nonZeroDivisors R) K

/-- `MvPolynomial.map (algebraMap R K)` is a localization map for
`MvPolynomial.nonZeroConstantSubmonoid σ R`. -/
theorem isLocalizationMap_nonZeroConstantSubmonoid :
    (nonZeroConstantSubmonoid σ R).IsLocalizationMap
      (MvPolynomial.map (σ := σ) (algebraMap R K)) := by
  let _ : Algebra (MvPolynomial σ R) (MvPolynomial σ K) :=
    (MvPolynomial.map (algebraMap R K)).toAlgebra
  exact (isLocalization_iff_isLocalizationMap (nonZeroConstantSubmonoid σ R)
    (MvPolynomial σ K)).mp (isLocalization_nonZeroConstantSubmonoid σ R K)

end Localization

section GenericFiber

/-- Canonical `IsLocalization` bridge from `MvPolynomial σ R` at
`MvPolynomial.nonZeroConstantSubmonoid σ R` to `MvPolynomial σ (FractionRing R)`. -/
theorem isLocalization_nonZeroConstantSubmonoid_fractionRing (σ R : Type*) [CommRing R] :
    @IsLocalization (MvPolynomial σ R) _ (nonZeroConstantSubmonoid σ R)
      (MvPolynomial σ (FractionRing R)) _
      (MvPolynomial.map (algebraMap R (FractionRing R))).toAlgebra :=
  isLocalization_nonZeroConstantSubmonoid σ R (FractionRing R)

/-- Over an integral domain `R`, the generic fiber
`{Q ∈ Spec(MvPolynomial σ R) | Q ∩ R = ⊥}` has bottom element `⊥`. -/
scoped instance instOrderBotGenericFiber (σ R : Type*) [CommRing R] [IsDomain R] :
    OrderBot {Q : PrimeSpectrum (MvPolynomial σ R) //
      Q.asIdeal.comap (C : R →+* MvPolynomial σ R) = ⊥} where
  bot := ⟨⊥, Ideal.comap_bot_of_injective (C : R →+* MvPolynomial σ R) (C_injective σ R)⟩
  bot_le Q := bot_le (a := Q.val)

/-- Coercion of `⊥` in the generic fiber `{Q ∈ Spec(MvPolynomial σ R) | Q ∩ R = ⊥}` to
`PrimeSpectrum (MvPolynomial σ R)` is `⊥`. -/
@[scoped simp] theorem coe_bot_genericFiber (σ R : Type*) [CommRing R] [IsDomain R] :
    ((⊥ : {Q : PrimeSpectrum (MvPolynomial σ R) //
      Q.asIdeal.comap (C : R →+* MvPolynomial σ R) = ⊥}) :
      PrimeSpectrum (MvPolynomial σ R)) = ⊥ := rfl

/-- For any proper ideal `P` of `MvPolynomial σ₀ K₀` over a fraction field `K₀` of a commutative
ring `R₀`, its contraction to `MvPolynomial σ₀ R₀` meets `R₀` only in `⊥`. -/
theorem comap_C_comap_map_eq_bot (σ₀ R₀ K₀ : Type*) [CommRing R₀] [Field K₀]
    [Algebra R₀ K₀] [IsFractionRing R₀ K₀] {P : Ideal (MvPolynomial σ₀ K₀)} (hP : P ≠ ⊤) :
    (P.comap (MvPolynomial.map (algebraMap R₀ K₀))).comap (C : R₀ →+* MvPolynomial σ₀ R₀) = ⊥ := by
  have hcomp : (MvPolynomial.map (σ := σ₀) (algebraMap R₀ K₀)).comp C =
      C.comp (algebraMap R₀ K₀) := by ext r; simp
  rw [Ideal.comap_comap, hcomp, ← Ideal.comap_comap,
    (Ideal.eq_bot_or_top _).resolve_right (Ideal.comap_ne_top _ hP)]
  exact Ideal.comap_bot_of_injective (algebraMap R₀ K₀) (IsFractionRing.injective R₀ K₀)

variable (σ R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over an integral domain `R` with fraction field `K`, if `Q` is prime in `MvPolynomial σ R` with
`Q ∩ R = ⊥`, then `Q.map (MvPolynomial.map (algebraMap R K))` is prime in `MvPolynomial σ K`. -/
theorem isPrime_map_of_comap_C_eq_bot {Q : Ideal (MvPolynomial σ R)} (hQ : Q.IsPrime)
    (hbot : Q.comap (C : R →+* MvPolynomial σ R) = ⊥) :
    (Q.map (MvPolynomial.map (algebraMap R K))).IsPrime := by
  let _ : Algebra (MvPolynomial σ R) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
  have _ : IsLocalization (nonZeroConstantSubmonoid σ R) (MvPolynomial σ K) :=
    isLocalization_nonZeroConstantSubmonoid σ R K
  exact IsLocalization.isPrime_of_isPrime_disjoint (nonZeroConstantSubmonoid σ R)
    (MvPolynomial σ K) Q hQ ((disjoint_nonZeroConstantSubmonoid_iff σ R).mpr hbot)

/-- Over an integral domain `R` with fraction field `K`, contracting the extension of a
generic-fiber prime `Q` along `MvPolynomial.map (algebraMap R K)` recovers `Q`. -/
theorem comap_map_of_comap_C_eq_bot {Q : Ideal (MvPolynomial σ R)} (hQ : Q.IsPrime)
    (hbot : Q.comap (C : R →+* MvPolynomial σ R) = ⊥) :
    (Q.map (MvPolynomial.map (algebraMap R K))).comap (MvPolynomial.map (algebraMap R K)) = Q := by
  let _ : Algebra (MvPolynomial σ R) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
  have _ : IsLocalization (nonZeroConstantSubmonoid σ R) (MvPolynomial σ K) :=
    isLocalization_nonZeroConstantSubmonoid σ R K
  exact IsLocalization.under_map_of_isPrime_disjoint (nonZeroConstantSubmonoid σ R)
    (MvPolynomial σ K) hQ ((disjoint_nonZeroConstantSubmonoid_iff σ R).mpr hbot)

/-- **Generic-fiber localization order isomorphism**: over an integral domain `R` with fraction
field `K`, extension and contraction along `MvPolynomial.map (algebraMap R K)` define an order
isomorphism between `{Q ∈ Spec(MvPolynomial σ R) | Q ∩ R = ⊥}` and `Spec(MvPolynomial σ K)`. -/
@[expose] def genericFiberOrderIso :
    {Q : PrimeSpectrum (MvPolynomial σ R) //
      Q.asIdeal.comap (C : R →+* MvPolynomial σ R) = ⊥} ≃o
      PrimeSpectrum (MvPolynomial σ K) where
  toFun Q :=
    ⟨Q.val.asIdeal.map (MvPolynomial.map (algebraMap R K)),
      isPrime_map_of_comap_C_eq_bot σ R K Q.val.isPrime Q.property⟩
  invFun P :=
    ⟨PrimeSpectrum.comap (MvPolynomial.map (algebraMap R K)) P,
      comap_C_comap_map_eq_bot σ R K P.isPrime.ne_top⟩
  left_inv Q := Subtype.ext <| PrimeSpectrum.ext <|
    comap_map_of_comap_C_eq_bot σ R K Q.val.isPrime Q.property
  right_inv P := by
    let _ : Algebra (MvPolynomial σ R) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
    have _ : IsLocalization (nonZeroConstantSubmonoid σ R) (MvPolynomial σ K) :=
      isLocalization_nonZeroConstantSubmonoid σ R K
    exact PrimeSpectrum.ext
      (IsLocalization.map_under (nonZeroConstantSubmonoid σ R) (MvPolynomial σ K) P.asIdeal)
  map_rel_iff' {Q₁ Q₂} :=
    ⟨fun h ↦ by
      change Q₁.val.asIdeal ≤ Q₂.val.asIdeal
      rw [← comap_map_of_comap_C_eq_bot σ R K Q₁.val.isPrime Q₁.property,
        ← comap_map_of_comap_C_eq_bot σ R K Q₂.val.isPrime Q₂.property]
      exact Ideal.comap_mono h, fun h ↦ Ideal.map_mono h⟩

/-- Definitional characterization of `MvPolynomial.genericFiberOrderIso`. -/
theorem genericFiberOrderIso_def
    (Q : {Q : PrimeSpectrum (MvPolynomial σ R) // Q.asIdeal.comap C = ⊥}) :
    genericFiberOrderIso σ R K Q = ⟨Q.val.asIdeal.map (MvPolynomial.map (algebraMap R K)),
      isPrime_map_of_comap_C_eq_bot σ R K Q.val.isPrime Q.property⟩ := rfl

/-- Underlying ideal of `MvPolynomial.genericFiberOrderIso σ R K Q`. -/
@[simp, grind =] theorem genericFiberOrderIso_apply_asIdeal
    (Q : {Q : PrimeSpectrum (MvPolynomial σ R) // Q.asIdeal.comap C = ⊥}) :
    (genericFiberOrderIso σ R K Q).asIdeal =
      Q.val.asIdeal.map (MvPolynomial.map (algebraMap R K)) := rfl

/-- Underlying prime spectrum point of `(MvPolynomial.genericFiberOrderIso σ R K).symm P`. -/
@[simp, grind =] theorem coe_genericFiberOrderIso_symm_apply
    (P : PrimeSpectrum (MvPolynomial σ K)) :
    ((genericFiberOrderIso σ R K).symm P : PrimeSpectrum (MvPolynomial σ R)) =
      PrimeSpectrum.comap (MvPolynomial.map (algebraMap R K)) P := rfl

/-- Contraction description of `(MvPolynomial.genericFiberOrderIso σ R K).symm` on ideals. -/
theorem genericFiberOrderIso_symm_apply_asIdeal (P : PrimeSpectrum (MvPolynomial σ K)) :
    ((genericFiberOrderIso σ R K).symm P).val.asIdeal =
      P.asIdeal.comap (MvPolynomial.map (algebraMap R K)) := rfl

/-- `MvPolynomial.genericFiberOrderIso` maps `⊥` to `⊥`. -/
theorem genericFiberOrderIso_bot : genericFiberOrderIso σ R K ⊥ = ⊥ :=
  OrderIso.map_bot (genericFiberOrderIso σ R K)

/-- `(MvPolynomial.genericFiberOrderIso σ R K).symm` maps `⊥` to `⊥`. -/
theorem genericFiberOrderIso_symm_bot : (genericFiberOrderIso σ R K).symm ⊥ = ⊥ :=
  OrderIso.map_bot (genericFiberOrderIso σ R K).symm

/-- Every upper `Q` to `⊥` in `MvPolynomial σ R` extends to a nonzero ideal over `K`. -/
theorem map_ne_bot_of_isMvUpperTo_bot {Q : Ideal (MvPolynomial σ R)}
    (hQ : Q.IsMvUpperTo (⊥ : Ideal R)) : Q.map (MvPolynomial.map (algebraMap R K)) ≠ ⊥ := by
  obtain ⟨hPrime, hcomap, hne⟩ := Ideal.isMvUpperTo_bot_iff.mp hQ; intro hbot
  have heq : genericFiberOrderIso σ R K ⟨⟨Q, hPrime⟩, hcomap⟩ = genericFiberOrderIso σ R K ⊥ :=
    (genericFiberOrderIso_bot σ R K).symm ▸ PrimeSpectrum.ext hbot
  exact hne (congr_arg (fun x ↦ x.val.asIdeal) ((genericFiberOrderIso σ R K).injective heq))

/-- Every nonzero prime `P` of `MvPolynomial σ K` contracts to an upper to `⊥` in
`MvPolynomial σ R`. -/
theorem isMvUpperTo_bot_comap_of_ne_bot {P : Ideal (MvPolynomial σ K)} (hP : P.IsPrime)
    (hne : P ≠ ⊥) : (P.comap (MvPolynomial.map (algebraMap R K))).IsMvUpperTo (⊥ : Ideal R) := by
  rw [Ideal.isMvUpperTo_bot_iff]
  refine ⟨hP.comap _, comap_C_comap_map_eq_bot σ R K hP.ne_top, fun hbot ↦ hne ?_⟩
  have heq : (genericFiberOrderIso σ R K).symm ⟨P, hP⟩ = (genericFiberOrderIso σ R K).symm ⊥ :=
    (genericFiberOrderIso_symm_bot σ R K).symm ▸ Subtype.ext (PrimeSpectrum.ext hbot)
  exact congr_arg PrimeSpectrum.asIdeal ((genericFiberOrderIso σ R K).symm.injective heq)

/-- Canonical equivalence matching uppers to `(0)` in `MvPolynomial σ R` with nonzero prime ideals
of `MvPolynomial σ K`. -/
@[expose] def mvUpperToBotEquivPrimeNeBot :
    {Q : Ideal (MvPolynomial σ R) // Q.IsMvUpperTo (⊥ : Ideal R)} ≃
      {P : PrimeSpectrum (MvPolynomial σ K) // P.asIdeal ≠ ⊥} where
  toFun Q :=
    ⟨⟨Q.val.map (MvPolynomial.map (algebraMap R K)),
        isPrime_map_of_comap_C_eq_bot σ R K Q.property.isPrime Q.property.comap_C_eq⟩,
      map_ne_bot_of_isMvUpperTo_bot σ R K Q.property⟩
  invFun P :=
    ⟨P.val.asIdeal.comap (MvPolynomial.map (algebraMap R K)),
      isMvUpperTo_bot_comap_of_ne_bot σ R K P.val.isPrime P.property⟩
  left_inv Q := Subtype.ext <| congr_arg (fun x ↦ x.val.asIdeal) <|
    (genericFiberOrderIso σ R K).left_inv ⟨⟨Q.val, Q.property.isPrime⟩, Q.property.comap_C_eq⟩
  right_inv P := Subtype.ext <| PrimeSpectrum.ext <| congr_arg PrimeSpectrum.asIdeal <|
    (genericFiberOrderIso σ R K).right_inv P.val

/-- Underlying ideal of `MvPolynomial.mvUpperToBotEquivPrimeNeBot σ R K Q`. -/
@[simp, grind =] theorem mvUpperToBotEquivPrimeNeBot_apply_asIdeal
    (Q : {Q : Ideal (MvPolynomial σ R) // Q.IsMvUpperTo ⊥}) :
    (mvUpperToBotEquivPrimeNeBot σ R K Q).val.asIdeal =
      Q.val.map (MvPolynomial.map (algebraMap R K)) := rfl

/-- Underlying ideal of `(MvPolynomial.mvUpperToBotEquivPrimeNeBot σ R K).symm P`. -/
@[simp, grind =] theorem mvUpperToBotEquivPrimeNeBot_symm_apply_coe
    (P : {P : PrimeSpectrum (MvPolynomial σ K) // P.asIdeal ≠ ⊥}) :
    ((mvUpperToBotEquivPrimeNeBot σ R K).symm P : Ideal (MvPolynomial σ R)) =
      P.val.asIdeal.comap (MvPolynomial.map (algebraMap R K)) := rfl

end GenericFiber
end MvPolynomial

/-! ### Separation and sharpness witnesses -/
namespace Ideal
section Witnesses

/-- In `ℤ[X₀, X₁]`, `(X₀, X₁)` (`MvPolynomial.idealOfVars (Fin 2) ℤ`) is an upper to `(0) ⊆ ℤ`. -/
theorem idealOfVars_isMvUpperTo_bot_fin_two_int :
    (MvPolynomial.idealOfVars (Fin 2) ℤ).IsMvUpperTo (⊥ : Ideal ℤ) := by
  rw [isMvUpperTo_bot_iff]
  refine ⟨MvPolynomial.isPrime_idealOfVars (Fin 2) ℤ, ?_, fun hbot ↦ ?_⟩
  · rw [← MvPolynomial.ker_constantCoeff]; ext n
    simp only [mem_comap, RingHom.mem_ker, constantCoeff_C, mem_bot]
  · have hX0 : (X 0 : MvPolynomial (Fin 2) ℤ) ∈ MvPolynomial.idealOfVars (Fin 2) ℤ :=
      subset_span (Set.mem_range_self 0)
    exact MvPolynomial.X_ne_zero (0 : Fin 2) (mem_bot.mp (hbot ▸ hX0))

/-- In `ℤ[X₀, X₁]`, `(X₀, X₁)` is not extended from any ideal of `ℤ`. -/
theorem not_exists_eq_map_C_idealOfVars_fin_two_int :
    ¬ ∃ I₀ : Ideal ℤ,
      MvPolynomial.idealOfVars (Fin 2) ℤ = I₀.map (C : ℤ →+* MvPolynomial (Fin 2) ℤ) := by
  rintro ⟨I₀, hEq⟩; exact not_isMvUpperTo_map_C I₀ ⊥ (hEq ▸ idealOfVars_isMvUpperTo_bot_fin_two_int)

/-- In `ℤ[X₀, X₁]`, the extended ideal `2 ℤ[X₀, X₁]` is prime. -/
theorem isPrime_map_C_span_two_fin_two_int :
    ((Ideal.span {(2 : ℤ)}).map (C : ℤ →+* MvPolynomial (Fin 2) ℤ)).IsPrime :=
  isPrime_map_mvPolynomial_C_iff.mpr Ideal.isPPrimary_span_four_span_two_int.isPrime

/-- In `ℤ[X₀, X₁]`, the extended prime ideal `2 ℤ[X₀, X₁]` is not an upper to `(2)`. -/
theorem not_isMvUpperTo_map_C_span_two_fin_two_int :
    ¬ ((Ideal.span {(2 : ℤ)}).map (C : ℤ →+* MvPolynomial (Fin 2) ℤ)).IsMvUpperTo
      (Ideal.span {(2 : ℤ)}) :=
  not_map_C_isMvUpperTo_self (Ideal.span {(2 : ℤ)})

/-- Non-vacuity witness: there exists a prime ideal of `MvPolynomial (Fin 2) ℤ` that is an upper to
`(0) ⊆ ℤ`. -/
theorem exists_isMvUpperTo_fin_two_int :
    ∃ Q : Ideal (MvPolynomial (Fin 2) ℤ), Q.IsMvUpperTo (⊥ : Ideal ℤ) :=
  ⟨MvPolynomial.idealOfVars (Fin 2) ℤ, idealOfVars_isMvUpperTo_bot_fin_two_int⟩

/-- Non-tautology witness: there exists a prime ideal of `MvPolynomial (Fin 2) ℤ` contracting to
`(2) ⊆ ℤ` that is not an upper to `(2)`. -/
theorem exists_isPrime_not_isMvUpperTo_fin_two_int :
    ∃ Q : Ideal (MvPolynomial (Fin 2) ℤ),
      Q.IsPrime ∧ Q.comap (C : ℤ →+* MvPolynomial (Fin 2) ℤ) = Ideal.span {(2 : ℤ)} ∧
        ¬ Q.IsMvUpperTo (Ideal.span {(2 : ℤ)}) :=
  ⟨(Ideal.span {(2 : ℤ)}).map (C : ℤ →+* MvPolynomial (Fin 2) ℤ),
    isPrime_map_C_span_two_fin_two_int, comap_mvPolynomial_C_map_C _,
    not_isMvUpperTo_map_C_span_two_fin_two_int⟩

/-- In `ℤ[X₀, X₁]`, the extended ideal `4 ℤ[X₀, X₁]` is `(2 ℤ[X₀, X₁])`-primary. -/
theorem isPPrimary_map_C_span_four_span_two_fin_two_int :
    ((Ideal.span {(4 : ℤ)}).map (C : ℤ →+* MvPolynomial (Fin 2) ℤ)).IsPPrimary
      ((Ideal.span {(2 : ℤ)}).map (C : ℤ →+* MvPolynomial (Fin 2) ℤ)) :=
  Ideal.isPPrimary_span_four_span_two_int.map_mvPolynomial_C

/-- In `ℤ[X₀, X₁]`, the primary ideal `4 ℤ[X₀, X₁]` is not prime. -/
theorem not_isPrime_map_C_span_four_fin_two_int :
    ¬ ((Ideal.span {(4 : ℤ)}).map (C : ℤ →+* MvPolynomial (Fin 2) ℤ)).IsPrime := by
  rw [isPrime_map_mvPolynomial_C_iff]; intro hp
  have h22 : (2 : ℤ) * 2 ∈ Ideal.span {(4 : ℤ)} := Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
  rcases hp.mem_or_mem h22 with h2 | h2 <;>
    { obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2; omega }

/-- In `ℤ[X₀, X₁]`, the primary ideal `4 ℤ[X₀, X₁]` is not radical. -/
theorem not_isRadical_map_C_span_four_fin_two_int :
    ¬ ((Ideal.span {(4 : ℤ)}).map (C : ℤ →+* MvPolynomial (Fin 2) ℤ)).IsRadical := by
  rw [isRadical_map_mvPolynomial_C_iff]; intro hrad
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
    (hrad ⟨2, Ideal.mem_span_singleton.mpr ⟨1, by ring⟩⟩ : (2 : ℤ) ∈ _)
  omega

/-- **Sharpness of `[Nonempty σ]` in Snapper's multivariate Jacobson theorem**: over any prime
ideal `p` of `ℤ` containing `2` (e.g. `p = Ideal.span {(2 : ℤ)}`), when `σ = Empty`, the Jacobson
radical of `⊥ : Ideal (MvPolynomial Empty (Localization.AtPrime p))` does not equal
`(⊥ : Ideal (Localization.AtPrime p)).radical.map MvPolynomial.C`. -/
theorem jacobson_bot_mvPolynomial_empty_ne_localization_two
    {p : Ideal ℤ} [p.IsPrime] (hp2 : (2 : ℤ) ∈ p) :
    (⊥ : Ideal (MvPolynomial Empty (Localization.AtPrime p))).jacobson ≠
      (⊥ : Ideal (Localization.AtPrime p)).radical.map C := by
  let R := Localization.AtPrime p
  let e : MvPolynomial Empty R ≃+* R := isEmptyRingEquiv R Empty
  intro hEq
  have h2_mem : (C (algebraMap ℤ R 2) : MvPolynomial Empty R) ∈
      (⊥ : Ideal (MvPolynomial Empty R)).jacobson :=
    Ideal.mem_jacobson_iff.mpr fun y ↦ by
      have hy : y = C (e y) := e.injective (RingEquiv.apply_symm_apply e (e y)).symm
      have hmul_max : e y * algebraMap ℤ R 2 ∈ IsLocalRing.maximalIdeal R :=
        Ideal.mul_mem_left _ _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff R p 2).mpr hp2)
      obtain ⟨u, hu_eq⟩ : IsUnit (1 + e y * algebraMap ℤ R 2) :=
        IsLocalRing.notMem_maximalIdeal.mp fun h1 ↦ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
          ((Ideal.eq_top_iff_one _).mpr
            (by simpa using (IsLocalRing.maximalIdeal R).sub_mem h1 hmul_max))
      refine ⟨C (↑u⁻¹ : R), ?_⟩
      rw [Ideal.mem_bot, hy, ← map_mul, ← map_mul, ← map_add, ← map_one C, ← map_sub]
      have hcalc : (↑u⁻¹ : R) * (e y * algebraMap ℤ R 2) + ↑u⁻¹ - 1 =
          ↑u⁻¹ * (1 + e y * algebraMap ℤ R 2) - 1 := by ring
      rw [mul_assoc, hcalc, ← hu_eq, Units.inv_mul, sub_self, map_zero]
  rw [hEq, mem_map_mvPolynomial_C_iff] at h2_mem
  obtain ⟨k, hk⟩ := h2_mem 0
  rw [coeff_C, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Ideal.mem_bot, ← map_pow] at hk
  exact pow_ne_zero k (by decide : (2 : ℤ) ≠ 0)
    (IsLocalization.injective R p.primeCompl_le_nonZeroDivisors (hk.trans (map_zero _).symm))

/-- Existential witness for `[IsEmpty σ]` sharpness of Snapper's Jacobson theorem on
`Localization.AtPrime (Ideal.span {(2 : ℤ)})`. -/
theorem exists_jacobson_bot_mvPolynomial_empty_ne :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
      (⊥ : Ideal (MvPolynomial Empty R)).jacobson ≠
        (⊥ : Ideal R).radical.map (C : R →+* MvPolynomial Empty R) := by
  let _ : (Ideal.span {(2 : ℤ)}).IsPrime := Ideal.isPPrimary_span_four_span_two_int.isPrime
  exact ⟨Localization.AtPrime (Ideal.span {(2 : ℤ)}), inferInstance,
    IsLocalization.isDomain_localization (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors,
    jacobson_bot_mvPolynomial_empty_ne_localization_two (Ideal.mem_span_singleton_self 2)⟩

private def natIdealNoOne : Ideal ℕ where
  carrier := {n : ℕ | n = 0 ∨ 2 ≤ n}
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> simp <;> omega
  zero_mem' := Or.inl rfl
  smul_mem' r {x} hx := by
    simp only [smul_eq_mul, Set.mem_ofPred_eq] at hx ⊢
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Or.inl (zero_mul x)
    · rcases hx with rfl | hx2
      · exact Or.inl (mul_zero r)
      · exact Or.inr (le_trans hx2 (Nat.le_mul_of_pos_left x (Nat.pos_of_ne_zero hr0)))

/-- **Sharpness of `[CommRing R]` for general radical commutation**: over `ℕ`, the ideal
`I = {0} ∪ {n | 2 ≤ n}` satisfies `(I.map C).radical ≠ I.radical.map C` in `MvPolynomial Unit ℕ`. -/
theorem exists_radical_map_mvPolynomial_C_ne_nat :
    ∃ I : Ideal ℕ,
      (I.map (C : ℕ →+* MvPolynomial Unit ℕ)).radical ≠
        I.radical.map (C : ℕ →+* MvPolynomial Unit ℕ) := by
  refine ⟨natIdealNoOne, fun hEq ↦ ?_⟩
  let f : MvPolynomial Unit ℕ := C 2 + X () + C 2 * X () ^ 2
  have hsq : f ^ 2 = C 4 + C 4 * X () + C 9 * X () ^ 2 + C 4 * X () ^ 3 + C 4 * X () ^ 4 := by
    have h441 : (C (4 : ℕ) : MvPolynomial Unit ℕ) + 1 + C 4 = C 9 := by
      rw [← C_1, ← map_add, ← map_add]; rfl
    calc (C (2 : ℕ) + X () + C 2 * X () ^ 2) ^ 2
      _ = C 2 * C 2 + (C 2 + C 2) * X () + (C 2 * C 2 + 1 + C 2 * C 2) * X () ^ 2 +
          (C 2 + C 2) * X () ^ 3 + (C 2 * C 2) * X () ^ 4 := by ring
      _ = C 4 + C 4 * X () + C 9 * X () ^ 2 + C 4 * X () ^ 3 + C 4 * X () ^ 4 := by
          rw [← map_mul, ← map_add]; exact congrArg (fun z ↦ C 4 + C 4 * X () + z * X () ^ 2 +
            C 4 * X () ^ 3 + C 4 * X () ^ 4) h441
  have h4 : (4 : ℕ) ∈ natIdealNoOne := Or.inr (by decide)
  have h9 : (9 : ℕ) ∈ natIdealNoOne := Or.inr (by decide)
  have hf_rad : f ∈ (natIdealNoOne.map (C : ℕ →+* MvPolynomial Unit ℕ)).radical :=
    ⟨2, hsq ▸ Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.add_mem _ (mem_map_of_mem _ h4) (Ideal.mul_mem_right _ _ (mem_map_of_mem _ h4)))
      (Ideal.mul_mem_right _ _ (mem_map_of_mem _ h9)))
      (Ideal.mul_mem_right _ _ (mem_map_of_mem _ h4)))
      (Ideal.mul_mem_right _ _ (mem_map_of_mem _ h4))⟩
  have h1 := (mem_map_mvPolynomial_C_iff.mp (hEq ▸ hf_rad)) (Finsupp.single () 1)
  have hne0 : Finsupp.single () 1 ≠ (0 : Unit →₀ ℕ) := by simp [Finsupp.ext_iff]
  have hne2 : Finsupp.single () 1 ≠ Finsupp.single () 2 := by simp [Finsupp.ext_iff]
  have hcoeff1 : f.coeff (Finsupp.single () 1) = 1 := by
    change (C (2 : ℕ) + X () + C 2 * X () ^ 2 : MvPolynomial Unit ℕ).coeff (Finsupp.single () 1) = 1
    rw [AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_add,
      add_apply, coeff_C, ite_eq_right hne0, zero_add, coeff_X,
      coeff_C_mul, X_pow_eq_monomial, coeff_monomial, ite_eq_right hne2,
      mul_zero, add_zero]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  obtain ⟨k, hk⟩ := hcoeff1 ▸ h1
  rw [one_pow] at hk; rcases hk with h0 | h2 <;> omega
end Witnesses
end Ideal
end
