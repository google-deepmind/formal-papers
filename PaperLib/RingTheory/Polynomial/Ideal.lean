module

public import TauCeti.RingTheory.Polynomial.HeightOneSpectrum

import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Extended Ideals, Snapper's Radical Theorem, and Prime Fibers in Polynomial Rings

This module develops the ideal-theoretic, radical-theoretic, and prime-fiber calculus of univariate
polynomial rings $R[X]$ along `Polynomial.C`:

1. **Extended ideals**: coefficientwise membership, `Ideal.mapPolynomialCOrderEmbedding`,
   and commutation with infima, suprema, products, powers, two-sidedness, and colons.
2. **Leading-coefficient rigidity**: $L_0(J) = J \cap R$, degree-by-degree rigidity, constancy on
   extended ideals, and the four-way equivalence `Ideal.isExtended_polynomial_tfae`.
3. **Snapper & primary extension**: radical commutation, $\mathrm{jac}(I R[X]) = \sqrt{I}\,R[X]$,
   and primary ideal extension via McCoy's zero-divisor theorem.
4. **Uppers & Kaplansky's three-prime theorem**: `Ideal.IsUpperTo`, generic-fiber localization and
   `Polynomial.genericFiberOrderIso`, fiber maximality, three-prime theorem, and $\mathbb{Z}[X]$
   witnesses.

## Main declarations

* `Ideal.mem_map_polynomial_C_iff`, `Ideal.comap_C_map_C`, `Ideal.mapPolynomialCOrderEmbedding`,
  `Ideal.map_C_inf`, `Ideal.map_C_iInf`, `Ideal.map_C_sup`, `Ideal.map_C_iSup`,
  `Ideal.instIsTwoSidedMapC`, `Ideal.map_C_mul`,
  `Ideal.map_C_colon_set`, `Ideal.map_C_colon_ideal`
* `Ideal.leadingCoeffNth_zero_eq_comap_C`, `Ideal.eq_of_le_of_leadingCoeffNth_eq`,
  `Ideal.map_C_leadingCoeffNth`, `Ideal.isExtended_polynomial_tfae`
* `Ideal.radical_map_C`, `Ideal.jacobson_map_C_eq_radical_map_C`, `Ideal.jacobson_map_C`,
  `Ideal.isPrimary_map_C_iff`
* `Ideal.IsUpperTo`, `Polynomial.nonZeroConstantSubmonoid`, `Polynomial.genericFiberOrderIso`,
  `Polynomial.upperToBotEquivHeightOneSpectrum`, `Polynomial.upperToBotEquivMaximalIdeal`,
  `Polynomial.upperToBotEquivMonicIrreducible`, `Ideal.IsUpperTo.eq_of_le`,
  `Ideal.comap_C_lt_of_lt_of_lt`

## References

* Violeta Leoreanu-Fotea, Ece Yetkin Celikel, Tarik Arabaci, Unsal Tekir, *Quasi sdf-absorbing
  ideals in commutative rings*, arXiv:2605.05279 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace Ideal

/-! ### Lattice and colon calculus of extended polynomial ideals -/
section Semiring
variable {R : Type*} [Semiring R]

/-- Over an arbitrary semiring $R$, a polynomial $f \in R[X]$ belongs to $I R[X]$ if and only if
every coefficient of $f$ belongs to $I$. -/
theorem mem_map_polynomial_C_iff {I : Ideal R} {f : R[X]} :
    f ∈ I.map (C : R →+* R[X]) ↔ ∀ n : ℕ, f.coeff n ∈ I := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨x, hx, rfl⟩ n; rw [coeff_C]; split_ifs; exacts [hx, I.zero_mem]
    · intro n; simp
    · intro p q _ _ hp hq n; simp [I.add_mem (hp n) (hq n)]
    · intro p q _ hq n
      rw [smul_eq_mul, coeff_mul]
      exact I.sum_mem fun c _ ↦ I.mul_mem_left (p.coeff c.1) (hq c.2)
  · intro hf
    rw [← sum_monomial_eq f]
    refine (I.map (C : R →+* R[X])).sum_mem fun n _ ↦ ?_
    simp only [← C_mul_X_pow_eq_monomial, ← X_pow_mul_C]
    exact (I.map (C : R →+* R[X])).mul_mem_left (X ^ n) (mem_map_of_mem _ (hf n))

/-- Contracting the extended ideal $I R[X]$ back to $R$ recovers $I$: $(I R[X]) \cap R = I$. -/
@[simp]
theorem comap_C_map_C (I : Ideal R) : (I.map (C : R →+* R[X])).comap (C : R →+* R[X]) = I := by
  ext r
  simp only [mem_comap, mem_map_polynomial_C_iff, coeff_C]
  refine ⟨fun h ↦ by simpa using h 0, fun hr n ↦ ?_⟩
  split_ifs; exacts [hr, I.zero_mem]

/-- Extension $I \mapsto I R[X]$ of ideals from a semiring $R$ to $R[X]$ is injective. -/
theorem map_C_injective : Function.Injective (Ideal.map (C : R →+* R[X])) :=
  Function.LeftInverse.injective comap_C_map_C

/-- Extension $I \mapsto I R[X]$ reflects and preserves inclusion of ideals. -/
@[simp] theorem map_C_le_map_C_iff {I I' : Ideal R} :
    I.map (C : R →+* R[X]) ≤ I'.map (C : R →+* R[X]) ↔ I ≤ I' :=
  ⟨fun h ↦ by simpa only [comap_C_map_C] using comap_mono (f := (C : R →+* R[X])) h,
    fun h ↦ map_mono h⟩

/-- Extension $I \mapsto I R[X]$ is injective as an equivalence of ideal equalities. -/
@[simp]
theorem map_C_inj {I I' : Ideal R} : I.map (C : R →+* R[X]) = I'.map (C : R →+* R[X]) ↔ I = I' :=
  map_C_injective.eq_iff

/-- Extension $I \mapsto I R[X]$ reflects and preserves strict inclusion of ideals. -/
@[simp] theorem map_C_lt_map_C_iff {I I' : Ideal R} :
    I.map (C : R →+* R[X]) < I'.map (C : R →+* R[X]) ↔ I < I' :=
  lt_iff_lt_of_le_iff_le' map_C_le_map_C_iff map_C_le_map_C_iff

/-- An extended ideal $I R[X]$ equals $\top$ if and only if $I = \top$. -/
@[simp] theorem map_C_eq_top_iff {I : Ideal R} : I.map (C : R →+* R[X]) = ⊤ ↔ I = ⊤ := by
  rw [← map_top (C : R →+* R[X]), map_C_inj]

/-- An extended ideal $I R[X]$ equals $\bot$ if and only if $I = \bot$. -/
@[simp] theorem map_C_eq_bot_iff {I : Ideal R} : I.map (C : R →+* R[X]) = ⊥ ↔ I = ⊥ := by
  rw [← map_bot (f := (C : R →+* R[X])), map_C_inj]

variable (R) in
/-- The order embedding `Ideal R ↪o Ideal R[X]` given by polynomial extension $I \mapsto I R[X]$. -/
def mapPolynomialCOrderEmbedding : Ideal R ↪o Ideal R[X] where
  toFun := Ideal.map (C : R →+* R[X])
  inj' := map_C_injective
  map_rel_iff' := map_C_le_map_C_iff

variable (R) in
/-- Definitional unfolding of `Ideal.mapPolynomialCOrderEmbedding`. -/
theorem mapPolynomialCOrderEmbedding_def :
    mapPolynomialCOrderEmbedding R =
      ⟨⟨Ideal.map (C : R →+* R[X]), map_C_injective⟩, map_C_le_map_C_iff⟩ := by rfl

/-- Evaluation of `Ideal.mapPolynomialCOrderEmbedding` on an ideal $I \subseteq R$. -/
@[simp, grind =] theorem mapPolynomialCOrderEmbedding_apply (I : Ideal R) :
    mapPolynomialCOrderEmbedding R I = I.map (C : R →+* R[X]) := by rfl

/-- Extension $I \mapsto I R[X]$ commutes with binary intersections of ideals. -/
theorem map_C_inf (I I' : Ideal R) :
    (I ⊓ I').map (C : R →+* R[X]) = I.map (C : R →+* R[X]) ⊓ I'.map (C : R →+* R[X]) := by
  ext f; simp [mem_map_polynomial_C_iff, forall_and]

/-- Extension $I \mapsto I R[X]$ commutes with arbitrary indexed infima of ideals. -/
theorem map_C_iInf {ι : Sort*} (I : ι → Ideal R) :
    (⨅ i, I i).map (C : R →+* R[X]) = ⨅ i, (I i).map (C : R →+* R[X]) := by
  ext f; simp only [mem_map_polynomial_C_iff, Submodule.mem_iInf]; exact forall_comm

/-- Extension $I \mapsto I R[X]$ commutes with set infima of ideals. -/
theorem map_C_sInf (S : Set (Ideal R)) :
    (sInf S).map (C : R →+* R[X]) = sInf (Ideal.map (C : R →+* R[X]) '' S) := by
  rw [sInf_eq_iInf, map_C_iInf, sInf_image]; simp only [map_C_iInf]

/-- Extension $I \mapsto I R[X]$ commutes with binary sums of ideals. -/
theorem map_C_sup (I I' : Ideal R) :
    (I ⊔ I').map (C : R →+* R[X]) = I.map (C : R →+* R[X]) ⊔ I'.map (C : R →+* R[X]) :=
  map_sup I I' (C : R →+* R[X])

/-- Extension $I \mapsto I R[X]$ commutes with arbitrary indexed suprema of ideals. -/
theorem map_C_iSup {ι : Sort*} (I : ι → Ideal R) :
    (⨆ i, I i).map (C : R →+* R[X]) = ⨆ i, (I i).map (C : R →+* R[X]) :=
  map_iSup (C : R →+* R[X]) I

/-- If $I$ is a two-sided ideal of $R$, then $I R[X]$ is a two-sided ideal of $R[X]$. -/
instance instIsTwoSidedMapC (I : Ideal R) [I.IsTwoSided] :
    (I.map (C : R →+* R[X])).IsTwoSided where
  mul_mem_of_left {f} g hf := by
    rw [mem_map_polynomial_C_iff] at hf ⊢
    exact fun n ↦ coeff_mul f g n ▸ I.sum_mem fun c _ ↦ I.mul_mem_right (g.coeff c.2) (hf c.1)

/-- The extended ideal $I R[X]$ is two-sided if and only if $I$ is two-sided in $R$. -/
@[simp] theorem isTwoSided_map_C_iff {I : Ideal R} :
    (I.map (C : R →+* R[X])).IsTwoSided ↔ I.IsTwoSided := by
  refine ⟨fun h ↦ ⟨fun {a} b ha ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hmul : C a * C b ∈ I.map (C : R →+* R[X]) :=
    @Ideal.mul_mem_right _ _ (C b) _ _ h (mem_map_of_mem _ ha)
  rwa [← map_mul, ← mem_comap, comap_C_map_C] at hmul

/-- Over an arbitrary semiring $R$, extension commutes with ideal products:
$(I I') R[X] = (I R[X])(I' R[X])$. -/
theorem map_C_mul (I I' : Ideal R) :
    (I * I').map (C : R →+* R[X]) = I.map (C : R →+* R[X]) * I'.map (C : R →+* R[X]) := by
  refine le_antisymm (map_le_iff_le_comap.mpr <| mul_le.mpr fun a ha b hb ↦ ?_)
    (mul_le.mpr fun f hf g hg ↦ ?_)
  · rw [mem_comap, map_mul]
    exact mul_mem_mul (mem_map_of_mem _ ha) (mem_map_of_mem _ hb)
  · rw [mem_map_polynomial_C_iff] at hf hg ⊢
    exact fun n ↦ coeff_mul f g n ▸ (I * I').sum_mem fun c _ ↦ mul_mem_mul (hf c.1) (hg c.2)

/-- Extension commutes with powers of an ideal over any semiring $R$. -/
theorem map_C_pow (I : Ideal R) (n : ℕ) :
    (I ^ n).map (C : R →+* R[X]) = I.map (C : R →+* R[X]) ^ n := by
  induction n with
  | zero => rw [Submodule.pow_zero, one_eq_top, map_top, Submodule.pow_zero, one_eq_top]
  | succ n ih => rw [Submodule.pow_succ, map_C_mul, ih, Submodule.pow_succ]

/-! ### Kaplansky–Hilbert leading-coefficient equality and extended ideal criterion -/
/-- For any ideal $J \subseteq R[X]$, the $0$-th leading-coefficient ideal $L_0(J)$ equals
$J \cap R$. -/
theorem leadingCoeffNth_zero_eq_comap_C (J : Ideal R[X]) :
    J.leadingCoeffNth 0 = J.comap (C : R →+* R[X]) := by
  ext r
  simp only [leadingCoeffNth, degreeLE, Submodule.mem_map, Submodule.mem_inf,
    Polynomial.mem_degreeLE, Nat.cast_zero, mem_ofPolynomial, lcoeff_apply, mem_comap]
  refine ⟨fun ⟨p, ⟨hpdeg, hpJ⟩, hpr⟩ ↦ ?_, fun hr ↦ ⟨C r, ⟨degree_C_le, hr⟩, coeff_C_zero⟩⟩
  rwa [← hpr, ← eq_C_of_degree_le_zero hpdeg]

/-- For every ideal $I_0 \subseteq R$ and every $n \in \mathbb{N}$, $L_n(I_0 R[X]) = I_0$. -/
@[simp] theorem map_C_leadingCoeffNth (I₀ : Ideal R) (n : ℕ) :
    (I₀.map (C : R →+* R[X])).leadingCoeffNth n = I₀ := by
  ext r
  simp only [leadingCoeffNth, degreeLE, Submodule.mem_map, Submodule.mem_inf,
    Polynomial.mem_degreeLE, mem_ofPolynomial, mem_map_polynomial_C_iff, lcoeff_apply]
  refine ⟨fun ⟨f, ⟨_, hf⟩, hfn⟩ ↦ hfn ▸ hf n, fun hr ↦ ?_⟩
  refine ⟨monomial n r, ⟨degree_monomial_le n r, fun m ↦ ?_⟩, coeff_monomial_same n r⟩
  rw [coeff_monomial, Finsupp.single_apply]; split_ifs; exacts [hr, I₀.zero_mem]

private theorem leadingCoeffNth_zero_le (J : Ideal R[X]) (n : ℕ) :
    J.leadingCoeffNth 0 ≤ J.leadingCoeffNth n := by
  rw [leadingCoeffNth_zero_eq_comap_C]
  intro r hr
  refine ⟨monomial n r, ⟨Polynomial.mem_degreeLE.mpr (degree_monomial_le n r), ?_⟩,
    coeff_monomial_same n r⟩
  rw [SetLike.mem_coe, mem_ofPolynomial, ← C_mul_X_pow_eq_monomial, ← X_pow_mul_C]
  exact J.mul_mem_left (X ^ n) hr
end Semiring

section CommSemiringColon
variable {R : Type*} [CommSemiring R]

/-- Unconditional commutation of polynomial ideal extension with set colons over a commutative
semiring: $(I :_R S) R[X] = (I R[X] :_{R[X]} C(S))$. -/
theorem map_C_colon_set (I : Ideal R) (S : Set R) :
    (I.colon S).map (C : R →+* R[X]) =
      (I.map (C : R →+* R[X])).colon ((C : R →+* R[X]) '' S) := by
  ext f
  simp only [mem_map_C_iff, Submodule.mem_colon, Set.forall_mem_image, smul_eq_mul, coeff_mul_C]
  exact ⟨fun h s hs n ↦ h n s hs, fun h n s hs ↦ h hs n⟩

/-- Unconditional commutation of polynomial ideal extension with ideal colons over a commutative
semiring: $(I :_R I') R[X] = (I R[X] :_{R[X]} I' R[X])$. -/
theorem map_C_colon_ideal (I I' : Ideal R) :
    (I.colon (I' : Set R)).map (C : R →+* R[X]) =
      (I.map (C : R →+* R[X])).colon (I'.map (C : R →+* R[X]) : Set R[X]) :=
  (map_C_colon_set I I').trans Submodule.colon_span.symm
end CommSemiringColon

section Ring
variable {R : Type*} [Ring R]

/-- **Kaplansky–Hilbert degree-by-degree rigidity**: if $I \le J$ are ideals of $R[X]$ over a ring
$R$ with $L_n(I) = L_n(J)$ for every $n \in \mathbb{N}$, then $I = J$. -/
theorem eq_of_le_of_leadingCoeffNth_eq {I J : Ideal R[X]} (hIJ : I ≤ J)
    (hL : ∀ n : ℕ, I.leadingCoeffNth n = J.leadingCoeffNth n) : I = J := by
  refine le_antisymm hIJ fun g hg ↦ ?_
  suffices ∀ m : ℕ, ∀ p : R[X], p ∈ J → p.degree ≤ m → p ∈ I by
    by_cases hg0 : g = 0
    · exact hg0 ▸ I.zero_mem
    · exact this g.natDegree g hg degree_le_natDegree
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hp hpdeg
    by_cases hp0 : p = 0
    · exact hp0 ▸ I.zero_mem
    · have hk_le : p.natDegree ≤ m := natDegree_le_of_degree_le hpdeg
      have hmem : p.coeff p.natDegree ∈ I.leadingCoeffNth p.natDegree := by
        rw [hL p.natDegree]
        exact ⟨p, ⟨Polynomial.mem_degreeLE.mpr degree_le_natDegree, hp⟩, rfl⟩
      obtain ⟨f, ⟨hfdeg, hfI⟩, hfc⟩ := hmem
      change f.coeff p.natDegree = p.coeff p.natDegree at hfc
      have hfdeg' : f.degree ≤ p.natDegree := Polynomial.mem_degreeLE.mp hfdeg
      have hdiff_lt : (p - f).degree < (p.natDegree : WithBot ℕ) := by
        rw [degree_lt_iff_coeff_zero]
        intro i hi; rw [coeff_sub]
        rcases eq_or_lt_of_le hi with rfl | hgt
        · rw [hfc, sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt hgt,
            coeff_eq_zero_of_degree_lt (hfdeg'.trans_lt (Nat.cast_lt.mpr hgt)), sub_zero]
      rcases Nat.eq_zero_or_pos p.natDegree with hk0 | hkpos
      · rw [hk0, Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hdiff_lt
        exact sub_eq_zero.mp hdiff_lt ▸ hfI
      · have hdeg_le : (p - f).degree ≤ ((p.natDegree - 1 : ℕ) : WithBot ℕ) := by
          by_cases hsub0 : p - f = 0
          · simp [hsub0]
          · rw [degree_eq_natDegree hsub0, Nat.cast_le]
            rw [degree_eq_natDegree hsub0, Nat.cast_lt] at hdiff_lt; omega
        have hsubI : p - f ∈ I :=
          ih (p.natDegree - 1) (by omega) (p - f) (J.sub_mem hp (hIJ hfI)) hdeg_le
        simpa using I.add_mem hfI hsubI

/-- **Four-way characterization of extended polynomial ideals**: for an ideal $J \subseteq R[X]$
over a ring $R$, $J = I_0 R[X]$ for some $I_0$, $J = (J \cap R) R[X]$, $L(J) = J \cap R$, and
$\forall n,\; L_n(J) = L_0(J)$ are equivalent. -/
theorem isExtended_polynomial_tfae (J : Ideal R[X]) :
    List.TFAE
      [∃ I₀ : Ideal R, J = I₀.map (C : R →+* R[X]),
       J = (J.comap (C : R →+* R[X])).map (C : R →+* R[X]),
       J.leadingCoeff = J.comap (C : R →+* R[X]),
       ∀ n : ℕ, J.leadingCoeffNth n = J.leadingCoeffNth 0] := by
  tfae_have 1 → 2 := by rintro ⟨I₀, rfl⟩; rw [comap_C_map_C]
  tfae_have 2 → 4
  | hJ => fun n ↦ by
    conv_lhs => rw [hJ]
    rw [map_C_leadingCoeffNth, leadingCoeffNth_zero_eq_comap_C]
  tfae_have 4 → 3
  | hL => by
    rw [leadingCoeff, ← leadingCoeffNth_zero_eq_comap_C]
    exact le_antisymm (iSup_le fun n ↦ (hL n).le) (le_iSup (fun n ↦ J.leadingCoeffNth n) 0)
  tfae_have 3 → 4
  | hL => fun n ↦ le_antisymm
    (by rw [leadingCoeffNth_zero_eq_comap_C, ← hL, leadingCoeff]; exact le_iSup _ n)
    (leadingCoeffNth_zero_le J n)
  tfae_have 4 → 2
  | hL => (eq_of_le_of_leadingCoeffNth_eq map_comap_le fun n ↦ by
    rw [map_C_leadingCoeffNth, ← leadingCoeffNth_zero_eq_comap_C, hL n]).symm
  tfae_have 2 → 1
  | hJ => ⟨J.comap (C : R →+* R[X]), hJ⟩
  tfae_finish

/-- An ideal $J \subseteq R[X]$ equals $(J \cap R) R[X]$ if and only if $L(J) = J \cap R$. -/
theorem eq_map_C_comap_C_iff_leadingCoeff_eq {J : Ideal R[X]} :
    J = (J.comap (C : R →+* R[X])).map (C : R →+* R[X]) ↔
      J.leadingCoeff = J.comap (C : R →+* R[X]) :=
  (isExtended_polynomial_tfae J).out 2 3

/-- An ideal $J \subseteq R[X]$ equals $(J \cap R) R[X]$ if and only if $L_n(J) = L_0(J)$ for all
$n \in \mathbb{N}$. -/
theorem eq_map_C_comap_C_iff_leadingCoeffNth_eq {J : Ideal R[X]} :
    J = (J.comap (C : R →+* R[X])).map (C : R →+* R[X]) ↔
      ∀ n : ℕ, J.leadingCoeffNth n = J.leadingCoeffNth 0 :=
  (isExtended_polynomial_tfae J).out 2 4
end Ring

/-! ### Snapper's radical, Jacobson, and primary extension theorems -/
section SnapperAndPrimary
variable {R : Type*} [CommRing R]

/-- **Radical commutation**: for every ideal $I$ of a commutative ring $R$,
$\sqrt{I R[X]} = \sqrt{I}\,R[X]$. -/
@[simp] theorem radical_map_C (I : Ideal R) :
    (I.map (C : R →+* R[X])).radical = I.radical.map (C : R →+* R[X]) := by
  ext f; rw [mem_map_C_iff]
  have hrad : f ∈ (I.map (C : R →+* R[X])).radical ↔
      IsNilpotent (f.map (Ideal.Quotient.mk I)) :=
    mem_radical_iff.trans <| exists_congr fun k ↦ by
      rw [← Polynomial.map_pow, ← coe_mapRingHom, ← RingHom.mem_ker,
        Polynomial.ker_mapRingHom, Ideal.mk_ker]
  rw [hrad, Polynomial.isNilpotent_iff]
  refine forall_congr' fun n ↦ ?_
  rw [coeff_map, mem_radical_iff]
  simp only [IsNilpotent, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]

/-- An extended ideal $I R[X]$ is radical if and only if $I$ is a radical ideal of $R$. -/
@[simp] theorem isRadical_map_C_iff {I : Ideal R} :
    (I.map (C : R →+* R[X])).IsRadical ↔ I.IsRadical := by
  rw [← radical_eq_iff, ← radical_eq_iff, radical_map_C, map_C_inj]

/-- If $I$ is a radical ideal of $R$, then $I R[X]$ is a radical ideal of $R[X]$. -/
theorem IsRadical.map_C {I : Ideal R} (hI : I.IsRadical) : (I.map (C : R →+* R[X])).IsRadical :=
  isRadical_map_C_iff.mpr hI

/-- **Snapper's Jacobson theorem**: for every ideal $I$ of a commutative ring $R$,
$\mathrm{jac}(I R[X]) = \sqrt{I R[X]}$. -/
theorem jacobson_map_C_eq_radical_map_C (I : Ideal R) :
    (I.map (C : R →+* R[X])).jacobson = (I.map (C : R →+* R[X])).radical := by
  refine le_antisymm (fun f hf ↦ ?_) radical_le_jacobson
  rw [radical_map_C, mem_map_C_iff]
  obtain ⟨z, hz⟩ := mem_jacobson_iff.mp hf X
  have hker : ((z * X * f + z - 1).map (Ideal.Quotient.mk I)) = 0 := by
    rwa [← coe_mapRingHom, ← RingHom.mem_ker, Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hmul : (C (1 : R ⧸ I) + X * f.map (Ideal.Quotient.mk I)) * z.map (Ideal.Quotient.mk I) =
      1 := by
    apply sub_eq_zero.mp; convert hker using 1
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      map_X, map_one]; ring
  have hnil : IsNilpotent (f.map (Ideal.Quotient.mk I)) :=
    (Polynomial.isUnit_C_add_X_mul_iff.mp (.of_mul_eq_one _ hmul)).2
  intro n
  obtain ⟨k, hk⟩ := Polynomial.isNilpotent_iff.mp hnil n
  rw [coeff_map, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
  exact ⟨k, hk⟩

/-- **Snapper's Jacobson formula**: $\mathrm{jac}(I R[X]) = \sqrt{I}\,R[X]$. -/
@[simp] theorem jacobson_map_C (I : Ideal R) :
    (I.map (C : R →+* R[X])).jacobson = I.radical.map (C : R →+* R[X]) := by
  rw [jacobson_map_C_eq_radical_map_C, radical_map_C]

/-- $\mathrm{jac}(I R[X]) = I R[X]$ if and only if $I$ is a radical ideal of $R$. -/
theorem jacobson_map_C_eq_self_iff {I : Ideal R} :
    (I.map (C : R →+* R[X])).jacobson = I.map (C : R →+* R[X]) ↔ I.IsRadical := by
  rw [jacobson_map_C, map_C_inj, radical_eq_iff]

/-- **Atiyah–Macdonald primary extension**: $Q R[X]$ is primary in $R[X]$ if and only if $Q$ is
primary in $R$. -/
@[simp] theorem isPrimary_map_C_iff {Q : Ideal R} :
    (Q.map (C : R →+* R[X])).IsPrimary ↔ Q.IsPrimary := by
  refine ⟨fun h ↦ comap_C_map_C Q ▸ h.comap (C : R →+* R[X]), fun hQ ↦ ?_⟩
  rw [Ideal.isPrimary_iff] at hQ ⊢
  refine ⟨fun htop ↦ hQ.1 (map_C_eq_top_iff.mp htop), fun {f g} hfg ↦ ?_⟩
  by_cases hf : f ∈ Q.map (C : R →+* R[X])
  · exact Or.inl hf
  · refine Or.inr ?_
    rw [radical_map_C, mem_map_C_iff]
    let e := polynomialQuotientEquivQuotientPolynomial Q
    have hf0 : e.symm (Ideal.Quotient.mk _ f) ≠ 0 := fun h0 ↦
      hf (Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff e.symm e.symm.injective).mp h0))
    have hfg0 : e.symm (Ideal.Quotient.mk _ f) * e.symm (Ideal.Quotient.mk _ g) = 0 := by
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hfg, map_zero]
    rw [polynomialQuotientEquivQuotientPolynomial_symm_mk] at hf0 hfg0
    have hg_nzd : g.map (Ideal.Quotient.mk Q) ∉ nonZeroDivisors (R ⧸ Q)[X] :=
      fun hg_mem ↦ hf0 (hg_mem.2 _ hfg0)
    obtain ⟨u, hu0, hug⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp hg_nzd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    have haQ : a ∉ Q := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem] at hu0
    intro n
    have han : a * g.coeff n ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      simpa [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using
        congr(AddMonoidAlgebra.coeff $hug n)
    exact (hQ.2 han).resolve_left haQ

/-- If $Q$ is a primary ideal of $R$, then $Q R[X]$ is a primary ideal of $R[X]$. -/
theorem IsPrimary.map_C {Q : Ideal R} (hQ : Q.IsPrimary) : (Q.map (C : R →+* R[X])).IsPrimary :=
  isPrimary_map_C_iff.mpr hQ
end SnapperAndPrimary

/-! ### Uppers to prime ideals in polynomial rings -/
section UpperToPrime
variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring $R$, an ideal $P \subseteq R[X]$ is an *upper to* an ideal
$\mathfrak{p} \subseteq R$ if $\mathfrak{p}$ is prime in $R$, $P$ is prime in $R[X]$,
$P \cap R = \mathfrak{p}$, and $\mathfrak{p} R[X] \subsetneq P$. -/
def IsUpperTo (P : Ideal R[X]) (p : Ideal R) : Prop :=
  p.IsPrime ∧ P.IsPrime ∧ P.comap (C : R →+* R[X]) = p ∧ p.map (C : R →+* R[X]) < P

/-- Definitional unfolding of `Ideal.IsUpperTo`. -/
theorem isUpperTo_def (P : Ideal R[X]) (p : Ideal R) :
    P.IsUpperTo p =
      (p.IsPrime ∧ P.IsPrime ∧ P.comap (C : R →+* R[X]) = p ∧ p.map (C : R →+* R[X]) < P) := by
  rfl

/-- Logical unfolding of `Ideal.IsUpperTo`. -/
@[grind =] theorem isUpperTo_iff {P : Ideal R[X]} {p : Ideal R} :
    P.IsUpperTo p ↔
      p.IsPrime ∧ P.IsPrime ∧ P.comap (C : R →+* R[X]) = p ∧ p.map (C : R →+* R[X]) < P :=
  Iff.rfl

/-- If $P$ is an upper to $\mathfrak{p}$, then $\mathfrak{p}$ is prime in $R$. -/
theorem IsUpperTo.isPrime_base {P : Ideal R[X]} {p : Ideal R} (h : P.IsUpperTo p) : p.IsPrime := h.1

/-- If $P$ is an upper to $\mathfrak{p}$, then $P$ is prime in $R[X]$. -/
theorem IsUpperTo.isPrime {P : Ideal R[X]} {p : Ideal R} (h : P.IsUpperTo p) : P.IsPrime := h.2.1

/-- If $P$ is an upper to $\mathfrak{p}$, then $P$ contracts to $\mathfrak{p}$ in $R$. -/
theorem IsUpperTo.comap_C_eq {P : Ideal R[X]} {p : Ideal R} (h : P.IsUpperTo p) :
    P.comap (C : R →+* R[X]) = p := h.2.2.1

/-- If $P$ is an upper to $\mathfrak{p}$, then $\mathfrak{p} R[X] < P$. -/
theorem IsUpperTo.map_C_lt {P : Ideal R[X]} {p : Ideal R} (h : P.IsUpperTo p) :
    p.map (C : R →+* R[X]) < P := h.2.2.2

/-- If $P$ is an upper to $\mathfrak{p}$, then $P \neq \mathfrak{p} R[X]$. -/
theorem IsUpperTo.ne_map_C {P : Ideal R[X]} {p : Ideal R} (h : P.IsUpperTo p) :
    P ≠ p.map (C : R →+* R[X]) := h.map_C_lt.ne'

/-- Every upper $P$ to $\mathfrak{p}$ is a nonzero ideal of $R[X]$. -/
theorem IsUpperTo.ne_bot {P : Ideal R[X]} {p : Ideal R} (h : P.IsUpperTo p) : P ≠ ⊥ :=
  (bot_le.trans_lt h.map_C_lt).ne'

/-- If $P$ is an upper to $\mathfrak{p}$, then $P$ lies over $\mathfrak{p}$ along `C`. -/
theorem IsUpperTo.liesOver {P : Ideal R[X]} {p : Ideal R} (h : P.IsUpperTo p) : P.LiesOver p :=
  ⟨h.comap_C_eq.symm⟩

/-- No extended ideal $I R[X]$ is an upper to any ideal $I'$ of $R$. -/
theorem not_isUpperTo_map_C (I I' : Ideal R) : ¬ (I.map (C : R →+* R[X])).IsUpperTo I' := by
  rintro ⟨_, _, hcomap, hlt⟩; rw [comap_C_map_C] at hcomap; exact (hcomap ▸ hlt).false

/-- For every ideal $I$ of $R$, the extended ideal $I R[X]$ is not an upper to $I$. -/
theorem not_map_C_isUpperTo_self (I : Ideal R) : ¬ (I.map (C : R →+* R[X])).IsUpperTo I :=
  not_isUpperTo_map_C I I

/-- **Prime fiber dichotomy**: any prime ideal $P \subseteq R[X]$ contracting to $\mathfrak{p}$ is
either $\mathfrak{p} R[X]$ or an upper to $\mathfrak{p}$. -/
theorem eq_map_C_or_isUpperTo_of_comap_C_eq {P : Ideal R[X]} {p : Ideal R} [P.IsPrime]
    (hcomap : P.comap (C : R →+* R[X]) = p) :
    P = p.map (C : R →+* R[X]) ∨ P.IsUpperTo p := by
  have hp : p.IsPrime := hcomap ▸ IsPrime.comap (C : R →+* R[X])
  rcases (hcomap ▸ map_comap_le : p.map (C : R →+* R[X]) ≤ P).eq_or_lt with hEq | hlt
  · exact Or.inl hEq.symm
  · exact Or.inr ⟨hp, ‹_›, hcomap, hlt⟩

/-- For a prime ideal $P \subseteq R[X]$ with $P \cap R = \mathfrak{p}$, $P$ is an upper to
$\mathfrak{p}$ if and only if $P \neq \mathfrak{p} R[X]$. -/
theorem isUpperTo_iff_ne_map_C {P : Ideal R[X]} {p : Ideal R} [P.IsPrime]
    (hcomap : P.comap (C : R →+* R[X]) = p) :
    P.IsUpperTo p ↔ P ≠ p.map (C : R →+* R[X]) :=
  ⟨IsUpperTo.ne_map_C, fun hne ↦ (eq_map_C_or_isUpperTo_of_comap_C_eq hcomap).resolve_left hne⟩
end UpperToPrime

section UpperToBot
variable {D : Type*} [CommRing D] [IsDomain D]

/-- Over an integral domain $D$, $P \subseteq D[X]$ is an upper to $(0)$ if and only if $P$ is a
nonzero prime ideal with $P \cap D = (0)$. -/
theorem isUpperTo_bot_iff {P : Ideal D[X]} :
    P.IsUpperTo (⊥ : Ideal D) ↔ P.IsPrime ∧ P.comap (C : D →+* D[X]) = ⊥ ∧ P ≠ ⊥ := by
  rw [isUpperTo_iff, map_bot, bot_lt_iff_ne_bot]
  exact ⟨fun ⟨_, hP, hc, hne⟩ ↦ ⟨hP, hc, hne⟩, fun ⟨hP, hc, hne⟩ ↦ ⟨isPrime_bot, hP, hc, hne⟩⟩
end UpperToBot
end Ideal

/-! ### Generic-fiber localization and prime correspondence over an integral domain -/
namespace Polynomial

section NonZeroConstantSubmonoid

/-- The multiplicative submonoid $C(D^{\bullet}) \subseteq D[X]$ of constant polynomials attached
to non-zero-divisors of a semiring $D$. -/
def nonZeroConstantSubmonoid (D : Type*) [Semiring D] : Submonoid D[X] :=
  (nonZeroDivisors D).map (C : D →+* D[X]).toMonoidHom

/-- Definitional unfolding of `Polynomial.nonZeroConstantSubmonoid`. -/
theorem nonZeroConstantSubmonoid_def (D : Type*) [Semiring D] :
    nonZeroConstantSubmonoid D = (nonZeroDivisors D).map (C : D →+* D[X]).toMonoidHom := by rfl

/-- A polynomial $f \in D[X]$ lies in `Polynomial.nonZeroConstantSubmonoid D` if and only if
$f = C(d)$ for some non-zero-divisor $d \in D^{\bullet}$. -/
@[grind =] theorem mem_nonZeroConstantSubmonoid_iff {D : Type*} [Semiring D] {f : D[X]} :
    f ∈ nonZeroConstantSubmonoid D ↔ ∃ d ∈ nonZeroDivisors D, C d = f :=
  Submonoid.mem_map

/-- A constant polynomial $C(d)$ belongs to `Polynomial.nonZeroConstantSubmonoid D` if and only if
$d$ is a non-zero-divisor of $D$. -/
theorem C_mem_nonZeroConstantSubmonoid_iff {D : Type*} [Semiring D] {d : D} :
    C d ∈ nonZeroConstantSubmonoid D ↔ d ∈ nonZeroDivisors D := by
  simp only [mem_nonZeroConstantSubmonoid_iff, C_inj, exists_eq_right]

/-- Over a nontrivial semiring without zero divisors, $S_0 = C(D \setminus \{0\})$. -/
theorem mem_nonZeroConstantSubmonoid_iff_exists_ne_zero {D : Type*} [Semiring D]
    [NoZeroDivisors D] [Nontrivial D] {f : D[X]} :
    f ∈ nonZeroConstantSubmonoid D ↔ ∃ d : D, d ≠ 0 ∧ C d = f := by
  simp [mem_nonZeroConstantSubmonoid_iff, mem_nonZeroDivisors_iff_ne_zero]

/-- Over a nontrivial semiring without zero divisors, an ideal $I \subseteq D[X]$ is disjoint from
$C(D \setminus \{0\})$ if and only if $I \cap D = (0)$. -/
theorem disjoint_nonZeroConstantSubmonoid_iff (D : Type*) [Semiring D] [NoZeroDivisors D]
    [Nontrivial D] {I : Ideal D[X]} :
    Disjoint (nonZeroConstantSubmonoid D : Set D[X]) (I : Set D[X]) ↔
      I.comap (C : D →+* D[X]) = ⊥ := by
  rw [Set.disjoint_left, Submodule.eq_bot_iff]
  refine ⟨fun h d hd ↦ ?_, fun h f hf hdI ↦ ?_⟩
  · by_contra hd0
    exact h (mem_nonZeroConstantSubmonoid_iff.mpr ⟨d, mem_nonZeroDivisors_of_ne_zero hd0, rfl⟩) hd
  · obtain ⟨d, hd, rfl⟩ := mem_nonZeroConstantSubmonoid_iff.mp hf
    exact nonZeroDivisors.ne_zero hd (h d hdI)
end NonZeroConstantSubmonoid

section Localization
variable (D K : Type*) [CommRing D] [CommRing K] [Algebra D K] [IsFractionRing D K]

/-- If $K$ is a fraction ring of $D$, then $K[X]$ is a localization of $D[X]$ at
`Polynomial.nonZeroConstantSubmonoid D` with respect to `Polynomial.mapRingHom (algebraMap D K)`. -/
theorem isLocalization_nonZeroConstantSubmonoid :
    @IsLocalization D[X] _ (nonZeroConstantSubmonoid D) K[X] _
      (Polynomial.mapRingHom (algebraMap D K)).toAlgebra := by
  let _ : Algebra D[X] K[X] := Polynomial.algebra D K
  exact Polynomial.isLocalization (nonZeroDivisors D) K

/-- `Polynomial.mapRingHom (algebraMap D K)` is a localization map for
`Polynomial.nonZeroConstantSubmonoid D`. -/
theorem isLocalizationMap_nonZeroConstantSubmonoid :
    (nonZeroConstantSubmonoid D).IsLocalizationMap (Polynomial.mapRingHom (algebraMap D K)) := by
  let _ : Algebra D[X] K[X] := (Polynomial.mapRingHom (algebraMap D K)).toAlgebra
  exact (isLocalization_iff_isLocalizationMap (nonZeroConstantSubmonoid D) K[X]).mp
    (isLocalization_nonZeroConstantSubmonoid D K)
end Localization

section GenericFiber

/-- The generic fiber $\{P \in \mathrm{Spec}(D[X]) \mid P \cap D = (0)\}$ over an integral domain
$D$ has bottom element $(0)$. -/
instance instOrderBotGenericFiber (D : Type*) [CommRing D] [IsDomain D] :
    OrderBot {P : PrimeSpectrum D[X] // P.asIdeal.comap (C : D →+* D[X]) = ⊥} where
  bot := ⟨⊥, Ideal.comap_bot_of_injective (C : D →+* D[X]) C_injective⟩
  bot_le P := bot_le (a := P.val)

/-- The bottom element of the generic fiber coerces to `⊥` in `PrimeSpectrum D[X]`. -/
@[simp] theorem coe_bot_genericFiber (D : Type*) [CommRing D] [IsDomain D] :
    ((⊥ : {P : PrimeSpectrum D[X] // P.asIdeal.comap (C : D →+* D[X]) = ⊥}) :
      PrimeSpectrum D[X]) = ⊥ := by rfl

variable (D K : Type*) [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]

/-- Over an integral domain $D$ with fraction field $K$, if $P$ is a prime ideal of $D[X]$ with
$P \cap D = (0)$, then $P K[X]$ is a prime ideal of $K[X]$. -/
theorem isPrime_map_of_comap_C_eq_bot {P : Ideal D[X]} (hP : P.IsPrime)
    (hbot : P.comap (C : D →+* D[X]) = ⊥) :
    (P.map (Polynomial.mapRingHom (algebraMap D K))).IsPrime := by
  let _ : Algebra D[X] K[X] := Polynomial.algebra D K
  have _ : IsLocalization (nonZeroConstantSubmonoid D) K[X] :=
    isLocalization_nonZeroConstantSubmonoid D K
  exact IsLocalization.isPrime_of_isPrime_disjoint (nonZeroConstantSubmonoid D) K[X] P hP
    ((disjoint_nonZeroConstantSubmonoid_iff D).mpr hbot)

private theorem comap_map_genericFiber {P : Ideal D[X]} (hP : P.IsPrime)
    (hbot : P.comap (C : D →+* D[X]) = ⊥) :
    (P.map (Polynomial.mapRingHom (algebraMap D K))).comap
      (Polynomial.mapRingHom (algebraMap D K)) = P := by
  let _ : Algebra D[X] K[X] := Polynomial.algebra D K
  have _ : IsLocalization (nonZeroConstantSubmonoid D) K[X] :=
    isLocalization_nonZeroConstantSubmonoid D K
  exact IsLocalization.under_map_of_isPrime_disjoint (nonZeroConstantSubmonoid D) K[X] hP
    ((disjoint_nonZeroConstantSubmonoid_iff D).mpr hbot)

private theorem comap_C_comap_mapRingHom_eq_bot {A B : Type*} [CommRing A] [Field B] [Algebra A B]
    (hinj : Function.Injective (algebraMap A B)) (Q : Ideal B[X]) (hQ : Q ≠ ⊤) :
    (Q.comap (Polynomial.mapRingHom (algebraMap A B))).comap (C : A →+* A[X]) = ⊥ := by
  rw [Ideal.comap_comap, mapRingHom_comp_C, ← Ideal.comap_comap,
    (Ideal.eq_bot_or_top _).resolve_right (Ideal.comap_ne_top _ hQ)]
  exact Ideal.comap_bot_of_injective (algebraMap A B) hinj

/-- **Kaplansky's generic-fiber order isomorphism**: extension and contraction along
$D[X] \hookrightarrow K[X]$ restrict to an order isomorphism between
$\{P \in \mathrm{Spec}(D[X]) \mid P \cap D = (0)\}$ and $\mathrm{Spec}(K[X])$. -/
def genericFiberOrderIso :
    {P : PrimeSpectrum D[X] // P.asIdeal.comap (C : D →+* D[X]) = ⊥} ≃o PrimeSpectrum K[X] where
  toFun P :=
    ⟨P.val.asIdeal.map (Polynomial.mapRingHom (algebraMap D K)),
      isPrime_map_of_comap_C_eq_bot D K P.val.isPrime P.property⟩
  invFun Q :=
    ⟨PrimeSpectrum.comap (Polynomial.mapRingHom (algebraMap D K)) Q,
      comap_C_comap_mapRingHom_eq_bot (IsFractionRing.injective D K) Q.asIdeal Q.isPrime.ne_top⟩
  left_inv P :=
    Subtype.ext <| PrimeSpectrum.ext <| comap_map_genericFiber D K P.val.isPrime P.property
  right_inv Q := by
    let _ : Algebra D[X] K[X] := Polynomial.algebra D K
    have _ : IsLocalization (nonZeroConstantSubmonoid D) K[X] :=
      isLocalization_nonZeroConstantSubmonoid D K
    exact PrimeSpectrum.ext (IsLocalization.map_under (nonZeroConstantSubmonoid D) K[X] Q.asIdeal)
  map_rel_iff' {P₁ P₂} :=
    ⟨fun h ↦ by
      change P₁.val.asIdeal ≤ P₂.val.asIdeal
      rw [← comap_map_genericFiber D K P₁.val.isPrime P₁.property,
        ← comap_map_genericFiber D K P₂.val.isPrime P₂.property]
      exact Ideal.comap_mono h, fun h ↦ Ideal.map_mono h⟩

/-- Definitional characterization of `Polynomial.genericFiberOrderIso`. -/
theorem genericFiberOrderIso_def
    (P : {P : PrimeSpectrum D[X] // P.asIdeal.comap (C : D →+* D[X]) = ⊥}) :
    genericFiberOrderIso D K P =
      ⟨P.val.asIdeal.map (Polynomial.mapRingHom (algebraMap D K)),
        isPrime_map_of_comap_C_eq_bot D K P.val.isPrime P.property⟩ := by rfl

/-- Underlying ideal of `Polynomial.genericFiberOrderIso D K P`. -/
@[simp, grind =] theorem genericFiberOrderIso_apply_asIdeal
    (P : {P : PrimeSpectrum D[X] // P.asIdeal.comap (C : D →+* D[X]) = ⊥}) :
    (genericFiberOrderIso D K P).asIdeal =
      P.val.asIdeal.map (Polynomial.mapRingHom (algebraMap D K)) := by rfl

/-- Underlying prime point of `(Polynomial.genericFiberOrderIso D K).symm Q`. -/
@[simp, grind =] theorem coe_genericFiberOrderIso_symm_apply (Q : PrimeSpectrum K[X]) :
    ((genericFiberOrderIso D K).symm Q : PrimeSpectrum D[X]) =
      PrimeSpectrum.comap (Polynomial.mapRingHom (algebraMap D K)) Q := by rfl

/-- Contraction description of `(Polynomial.genericFiberOrderIso D K).symm` on ideals. -/
theorem genericFiberOrderIso_symm_apply_asIdeal (Q : PrimeSpectrum K[X]) :
    ((genericFiberOrderIso D K).symm Q).val.asIdeal =
      Q.asIdeal.comap (Polynomial.mapRingHom (algebraMap D K)) := by rfl

/-- `Polynomial.genericFiberOrderIso` maps $(0) \subseteq D[X]$ to $(0) \subseteq K[X]$. -/
theorem genericFiberOrderIso_bot : genericFiberOrderIso D K ⊥ = ⊥ :=
  OrderIso.map_bot (genericFiberOrderIso D K)

/-- `(Polynomial.genericFiberOrderIso D K).symm` maps $(0) \subseteq K[X]$ to
$(0) \subseteq D[X]$. -/
theorem genericFiberOrderIso_symm_bot : (genericFiberOrderIso D K).symm ⊥ = ⊥ :=
  OrderIso.map_bot (genericFiberOrderIso D K).symm

private theorem map_ne_bot_of_isUpperTo_bot {P : Ideal D[X]} (hP : P.IsUpperTo (⊥ : Ideal D)) :
    P.map (Polynomial.mapRingHom (algebraMap D K)) ≠ ⊥ := by
  obtain ⟨hPrime, hcomap, hne⟩ := Ideal.isUpperTo_bot_iff.mp hP
  intro hbot
  have heq : genericFiberOrderIso D K ⟨⟨P, hPrime⟩, hcomap⟩ = genericFiberOrderIso D K ⊥ :=
    (genericFiberOrderIso_bot D K).symm ▸ PrimeSpectrum.ext hbot
  exact hne (congrArg (fun x ↦ x.val.asIdeal) ((genericFiberOrderIso D K).injective heq))

private theorem isUpperTo_bot_comap_of_ne_bot {Q : Ideal K[X]} (hQ : Q.IsPrime) (hne : Q ≠ ⊥) :
    (Q.comap (Polynomial.mapRingHom (algebraMap D K))).IsUpperTo (⊥ : Ideal D) := by
  rw [Ideal.isUpperTo_bot_iff]
  refine ⟨hQ.comap _,
    comap_C_comap_mapRingHom_eq_bot (IsFractionRing.injective D K) Q hQ.ne_top, fun hbot ↦ hne ?_⟩
  have heq : (genericFiberOrderIso D K).symm ⟨Q, hQ⟩ = (genericFiberOrderIso D K).symm ⊥ :=
    (genericFiberOrderIso_symm_bot D K).symm ▸ Subtype.ext (PrimeSpectrum.ext hbot)
  exact congrArg PrimeSpectrum.asIdeal ((genericFiberOrderIso D K).symm.injective heq)

/-- Bijection matching uppers to $(0)$ in $D[X]$ with height-one primes of $K[X]$. -/
def upperToBotEquivHeightOneSpectrum :
    {P : Ideal D[X] // P.IsUpperTo (⊥ : Ideal D)} ≃ IsDedekindDomain.HeightOneSpectrum K[X] where
  toFun P := ⟨P.val.map (Polynomial.mapRingHom (algebraMap D K)),
    isPrime_map_of_comap_C_eq_bot D K P.property.isPrime P.property.comap_C_eq,
    map_ne_bot_of_isUpperTo_bot D K P.property⟩
  invFun Q := ⟨Q.asIdeal.comap (Polynomial.mapRingHom (algebraMap D K)),
    isUpperTo_bot_comap_of_ne_bot D K Q.isPrime Q.ne_bot⟩
  left_inv P := Subtype.ext <| congrArg (fun x ↦ x.val.asIdeal) <|
    (genericFiberOrderIso D K).left_inv ⟨⟨P.val, P.property.isPrime⟩, P.property.comap_C_eq⟩
  right_inv Q := IsDedekindDomain.HeightOneSpectrum.ext <| congrArg PrimeSpectrum.asIdeal <|
    (genericFiberOrderIso D K).right_inv ⟨Q.asIdeal, Q.isPrime⟩

/-- Action of `Polynomial.upperToBotEquivHeightOneSpectrum` on underlying ideals. -/
@[simp, grind =] theorem upperToBotEquivHeightOneSpectrum_apply_asIdeal
    (P : {P : Ideal D[X] // P.IsUpperTo (⊥ : Ideal D)}) :
    (upperToBotEquivHeightOneSpectrum D K P).asIdeal =
      P.val.map (Polynomial.mapRingHom (algebraMap D K)) := by rfl

/-- Contraction description of `(Polynomial.upperToBotEquivHeightOneSpectrum D K).symm` on
ideals. -/
@[simp, grind =] theorem upperToBotEquivHeightOneSpectrum_symm_apply_coe
    (Q : IsDedekindDomain.HeightOneSpectrum K[X]) :
    ((upperToBotEquivHeightOneSpectrum D K).symm Q : Ideal D[X]) =
      Q.asIdeal.comap (Polynomial.mapRingHom (algebraMap D K)) := by rfl

/-- Bijection matching uppers to $(0)$ in $D[X]$ with maximal ideals of $K[X]$. -/
def upperToBotEquivMaximalIdeal :
    {P : Ideal D[X] // P.IsUpperTo (⊥ : Ideal D)} ≃ {M : Ideal K[X] // M.IsMaximal} :=
  (upperToBotEquivHeightOneSpectrum D K).trans
    { toFun := fun Q ↦ ⟨Q.asIdeal, Q.isPrime.isMaximal Q.ne_bot⟩
      invFun := fun M ↦
        ⟨M.val, M.property.isPrime,
          Ring.ne_bot_of_isMaximal_of_not_isField M.property (Polynomial.not_isField K)⟩
      left_inv := fun _ ↦ by ext1; rfl
      right_inv := fun _ ↦ by ext1; rfl }

/-- Action of `Polynomial.upperToBotEquivMaximalIdeal` on underlying ideals. -/
@[simp, grind =]
theorem upperToBotEquivMaximalIdeal_apply_coe (P : {P : Ideal D[X] // P.IsUpperTo (⊥ : Ideal D)}) :
    (upperToBotEquivMaximalIdeal D K P : Ideal K[X]) =
      P.val.map (Polynomial.mapRingHom (algebraMap D K)) := by rfl

/-- Contraction description of `(Polynomial.upperToBotEquivMaximalIdeal D K).symm` on ideals. -/
@[simp, grind =]
theorem upperToBotEquivMaximalIdeal_symm_apply_coe (M : {M : Ideal K[X] // M.IsMaximal}) :
    ((upperToBotEquivMaximalIdeal D K).symm M : Ideal D[X]) =
      M.val.comap (Polynomial.mapRingHom (algebraMap D K)) := by rfl

/-- Bijection matching uppers to $(0)$ in $D[X]$ with monic irreducible polynomials in $K[X]$. -/
def upperToBotEquivMonicIrreducible :
    {P : Ideal D[X] // P.IsUpperTo (⊥ : Ideal D)} ≃ {q : K[X] // q.Monic ∧ Irreducible q} :=
  (upperToBotEquivHeightOneSpectrum D K).trans
    IsDedekindDomain.HeightOneSpectrum.monicIrreducibleEquiv.symm

/-- Definitional unfolding of `Polynomial.upperToBotEquivMonicIrreducible`. -/
theorem upperToBotEquivMonicIrreducible_def :
    upperToBotEquivMonicIrreducible D K =
      (upperToBotEquivHeightOneSpectrum D K).trans
        IsDedekindDomain.HeightOneSpectrum.monicIrreducibleEquiv.symm := by rfl

/-- The monic irreducible polynomial in $K[X]$ associated to an upper $P$ to $(0)$ generates
$P K[X]$. -/
@[simp] theorem span_upperToBotEquivMonicIrreducible_apply
    (P : {P : Ideal D[X] // P.IsUpperTo (⊥ : Ideal D)}) :
    Ideal.span {(upperToBotEquivMonicIrreducible D K P : K[X])} =
      P.val.map (Polynomial.mapRingHom (algebraMap D K)) := by
  rw [upperToBotEquivMonicIrreducible_def, Equiv.trans_apply,
    IsDedekindDomain.HeightOneSpectrum.span_monicIrreducibleEquiv_symm,
    upperToBotEquivHeightOneSpectrum_apply_asIdeal]

/-- Ideal corresponding to a monic irreducible polynomial under
`(Polynomial.upperToBotEquivMonicIrreducible D K).symm`. -/
@[simp, grind =] theorem upperToBotEquivMonicIrreducible_symm_apply_coe
    (q : {q : K[X] // q.Monic ∧ Irreducible q}) :
    ((upperToBotEquivMonicIrreducible D K).symm q : Ideal D[X]) =
      (Ideal.span {(q : K[X])}).comap (Polynomial.mapRingHom (algebraMap D K)) := by
  rw [upperToBotEquivMonicIrreducible_def, Equiv.symm_trans_apply, Equiv.symm_symm,
    IsDedekindDomain.HeightOneSpectrum.monicIrreducibleEquiv_apply,
    upperToBotEquivHeightOneSpectrum_symm_apply_coe,
    IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal]
end GenericFiber
end Polynomial

/-! ### Fiber maximality of uppers, Kaplansky's three-prime theorem, and fibers in `ℤ[X]` -/
namespace Ideal
section KaplanskyThreePrime
variable {R : Type*} [CommRing R]

/-- **Fiber maximality of uppers**: over an arbitrary commutative ring $R$, if $P_1 \subseteq P_2$
are prime ideals of $R[X]$ contracting to $\mathfrak{p} \subseteq R$ and $P_1$ is an upper to
$\mathfrak{p}$, then $P_1 = P_2$. -/
theorem IsUpperTo.eq_of_le {P₁ P₂ : Ideal R[X]} {p : Ideal R} (h₁ : P₁.IsUpperTo p)
    [P₂.IsPrime] (hle : P₁ ≤ P₂) (h₂ : P₂.comap (C : R →+* R[X]) = p) : P₁ = P₂ := by
  have _ : p.IsPrime := h₁.isPrime_base
  have _ : P₁.IsPrime := h₁.isPrime
  let π : R[X] →+* (R ⧸ p)[X] := Polynomial.mapRingHom (Ideal.Quotient.mk p)
  have hπ_surj : Function.Surjective π := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = p.map (C : R →+* R[X]) := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hker₁ : RingHom.ker π ≤ P₁ := hker.trans_le h₁.map_C_lt.le
  have hker₂ : RingHom.ker π ≤ P₂ := hker₁.trans hle
  have hQ₁_prime : (P₁.map π).IsPrime := P₁.map_isPrime_of_surjective hπ_surj hker₁
  have hQ₂_prime : (P₂.map π).IsPrime := P₂.map_isPrime_of_surjective hπ_surj hker₂
  have hcomap_π₁ : (P₁.map π).comap π = P₁ :=
    (P₁.comap_map_of_surjective π hπ_surj).trans (sup_eq_left.mpr hker₁)
  have hcomap_π₂ : (P₂.map π).comap π = P₂ :=
    (P₂.comap_map_of_surjective π hπ_surj).trans (sup_eq_left.mpr hker₂)
  have hbot_aux : ∀ {P : Ideal R[X]}, (P.map π).comap π = P → P.comap (C : R →+* R[X]) = p →
      (P.map π).comap (C : (R ⧸ p) →+* (R ⧸ p)[X]) = ⊥ := fun hPπ hPc ↦
    Ideal.comap_injective_of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective <| by
      rw [Ideal.comap_comap, ← mapRingHom_comp_C, ← Ideal.comap_comap, hPπ, hPc,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hQ₁_bot := hbot_aux hcomap_π₁ h₁.comap_C_eq
  have hQ₂_bot := hbot_aux hcomap_π₂ h₂
  have hQ₁_ne_bot : P₁.map π ≠ ⊥ := fun heq ↦
    h₁.ne_map_C (by rw [← hcomap_π₁, heq, ← RingHom.ker_eq_comap_bot, hker])
  have hU : (P₁.map π).IsUpperTo (⊥ : Ideal (R ⧸ p)) :=
    Ideal.isUpperTo_bot_iff.mpr ⟨hQ₁_prime, hQ₁_bot, hQ₁_ne_bot⟩
  let K := FractionRing (R ⧸ p)
  have hmax_inst : ((P₁.map π).map (Polynomial.mapRingHom (algebraMap (R ⧸ p) K))).IsMaximal :=
    (Polynomial.upperToBotEquivMaximalIdeal (R ⧸ p) K ⟨P₁.map π, hU⟩).property
  let S₁ : {Q : PrimeSpectrum (R ⧸ p)[X] // Q.asIdeal.comap C = ⊥} :=
    ⟨⟨P₁.map π, hQ₁_prime⟩, hQ₁_bot⟩
  let S₂ : {Q : PrimeSpectrum (R ⧸ p)[X] // Q.asIdeal.comap C = ⊥} :=
    ⟨⟨P₂.map π, hQ₂_prime⟩, hQ₂_bot⟩
  have hK_eq : Polynomial.genericFiberOrderIso (R ⧸ p) K S₁ =
      Polynomial.genericFiberOrderIso (R ⧸ p) K S₂ :=
    PrimeSpectrum.ext <| hmax_inst.eq_of_le
      (Polynomial.genericFiberOrderIso (R ⧸ p) K S₂).isPrime.ne_top
      (Ideal.map_mono (Ideal.map_mono hle))
  have hS_eq : P₁.map π = P₂.map π :=
    congrArg (fun x ↦ x.val.asIdeal) ((Polynomial.genericFiberOrderIso (R ⧸ p) K).injective hK_eq)
  rw [← hcomap_π₁, hS_eq, hcomap_π₂]

/-- **Kaplansky's three-prime theorem**: for any chain $P_1 \subsetneq P_2 \subsetneq P_3$ of
ideals in $R[X]$ over a commutative ring $R$ with $P_2$ and $P_3$ prime,
$P_1 \cap R \subsetneq P_3 \cap R$. -/
theorem comap_C_lt_of_lt_of_lt {P₁ P₂ P₃ : Ideal R[X]} [P₂.IsPrime] [P₃.IsPrime]
    (h₁₂ : P₁ < P₂) (h₂₃ : P₂ < P₃) :
    P₁.comap (C : R →+* R[X]) < P₃.comap (C : R →+* R[X]) := by
  refine (comap_mono (h₁₂.trans h₂₃).le).lt_of_ne fun hEq ↦ ?_
  let p : Ideal R := P₁.comap (C : R →+* R[X])
  have hp₂ : P₂.comap (C : R →+* R[X]) = p :=
    le_antisymm ((comap_mono h₂₃.le).trans_eq hEq.symm) (comap_mono h₁₂.le)
  have hup : P₂.IsUpperTo p :=
    ⟨hp₂ ▸ IsPrime.comap (C : R →+* R[X]), ‹_›, hp₂, map_comap_le.trans_lt h₁₂⟩
  exact h₂₃.ne (hup.eq_of_le h₂₃.le hEq.symm)

/-- **Kaplansky's three-prime non-coincidence**: no chain $P_1 \subsetneq P_2 \subsetneq P_3$ in
$R[X]$ with $P_2, P_3$ prime can contract to the same ideal of $R$. -/
theorem not_comap_C_eq_of_lt_of_lt {P₁ P₂ P₃ : Ideal R[X]} [P₂.IsPrime] [P₃.IsPrime]
    (h₁₂ : P₁ < P₂) (h₂₃ : P₂ < P₃) :
    P₁.comap (C : R →+* R[X]) ≠ P₃.comap (C : R →+* R[X]) :=
  (comap_C_lt_of_lt_of_lt h₁₂ h₂₃).ne
end KaplanskyThreePrime
end Ideal

namespace PrimeSpectrum
section KaplanskyThreePrime
variable {R : Type*} [CommRing R]

/-- **Kaplansky's three-prime theorem on `PrimeSpectrum`**: if $P_1 < P_2 < P_3$ in
$\mathrm{Spec}(R[X])$, then $P_1 \cap R < P_3 \cap R$ in $\mathrm{Spec}(R)$. -/
theorem comap_C_lt_of_lt_of_lt {P₁ P₂ P₃ : PrimeSpectrum R[X]} (h₁₂ : P₁ < P₂) (h₂₃ : P₂ < P₃) :
    PrimeSpectrum.comap (C : R →+* R[X]) P₁ < PrimeSpectrum.comap (C : R →+* R[X]) P₃ :=
  Ideal.comap_C_lt_of_lt_of_lt h₁₂ h₂₃

/-- No strictly ascending chain of three points in $\mathrm{Spec}(R[X])$ lies in a single fiber of
`PrimeSpectrum.comap C`. -/
theorem not_comap_C_eq_of_lt_of_lt {P₁ P₂ P₃ : PrimeSpectrum R[X]} (h₁₂ : P₁ < P₂)
    (h₂₃ : P₂ < P₃) :
    PrimeSpectrum.comap (C : R →+* R[X]) P₁ ≠ PrimeSpectrum.comap (C : R →+* R[X]) P₃ :=
  (comap_C_lt_of_lt_of_lt h₁₂ h₂₃).ne
end KaplanskyThreePrime
end PrimeSpectrum

namespace Ideal

section IntWitnesses

/-- In $\mathbb{Z}[X]$, $(0) \subsetneq (X)$. -/
theorem bot_lt_span_X_int : (⊥ : Ideal ℤ[X]) < Ideal.span {(X : ℤ[X])} := by
  rw [bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact X_ne_zero

/-- In $\mathbb{Z}[X]$, $(X)$ is an upper to $(0) \subseteq \mathbb{Z}$. -/
theorem span_X_isUpperTo_bot_int : (Ideal.span {(X : ℤ[X])}).IsUpperTo (⊥ : Ideal ℤ) := by
  have hspan : (Ideal.span {(X : ℤ[X])} : Ideal ℤ[X]) = Ideal.span {X - C (0 : ℤ)} := by simp
  have hdom : IsDomain (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])}) := by
    rw [hspan]
    exact MulEquiv.isDomain ℤ
      (Polynomial.quotientSpanXSubCAlgEquiv (0 : ℤ)).toRingEquiv.toMulEquiv
  refine ⟨Ideal.isPrime_bot, (Ideal.Quotient.isDomain_iff_prime _).mp hdom, ?_, ?_⟩
  · rw [← Polynomial.ker_constantCoeff]
    ext n
    simp only [Ideal.mem_comap, RingHom.mem_ker, constantCoeff_apply, coeff_C_zero, Ideal.mem_bot]
  · rw [Ideal.map_bot]; exact bot_lt_span_X_int

/-- In $\mathbb{Z}[X]$, $(X)$ is not extended from any ideal of $\mathbb{Z}$. -/
theorem not_exists_eq_map_C_span_X_int :
    ¬ ∃ I₀ : Ideal ℤ, Ideal.span {(X : ℤ[X])} = I₀.map (C : ℤ →+* ℤ[X]) := by
  rintro ⟨I₀, hEq⟩; exact not_isUpperTo_map_C I₀ ⊥ (hEq ▸ span_X_isUpperTo_bot_int)

/-- In $\mathbb{Z}[X]$, $2\mathbb{Z}[X] \subsetneq (2, X)$. -/
theorem map_C_span_two_lt_span_two_X_int :
    (Ideal.span {(2 : ℤ)}).map (C : ℤ →+* ℤ[X]) < Ideal.span {(2 : ℤ[X]), X} := by
  refine lt_of_le_not_ge ?_ ?_
  · rw [Ideal.map_span, Set.image_singleton, map_ofNat]; exact Ideal.span_mono (by simp)
  · intro hle
    have hX : (X : ℤ[X]) ∈ (Ideal.span {(2 : ℤ)}).map (C : ℤ →+* ℤ[X]) :=
      hle (Ideal.subset_span (by simp))
    have hc1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by simpa using (Ideal.mem_map_C_iff.mp hX) 1
    rw [Ideal.mem_span_singleton] at hc1; omega

/-- In $\mathbb{Z}[X]$, the maximal ideal $(2, X)$ is an upper to $(2) \subseteq \mathbb{Z}$. -/
theorem span_two_X_isUpperTo_span_two_int :
    (Ideal.span {(2 : ℤ[X]), X}).IsUpperTo (Ideal.span {(2 : ℤ)}) := by
  have hp2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  have hspan_eq : (Ideal.span {(2 : ℤ[X]), X} : Ideal ℤ[X]) =
      Ideal.span {C (2 : ℤ), X - C (0 : ℤ)} := by simp
  have hdom : IsDomain (ℤ[X] ⧸ Ideal.span {(2 : ℤ[X]), X}) := by
    rw [hspan_eq]
    have : IsDomain (ℤ ⧸ Ideal.span {(2 : ℤ)}) := Ideal.Quotient.isDomain _
    exact MulEquiv.isDomain (ℤ ⧸ Ideal.span {(2 : ℤ)})
      (Polynomial.quotientSpanCXSubCAlgEquiv (2 : ℤ) (0 : ℤ)).toRingEquiv.toMulEquiv
  refine ⟨hp2, (Ideal.Quotient.isDomain_iff_prime _).mp hdom, ?_, map_C_span_two_lt_span_two_X_int⟩
  refine le_antisymm (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · rw [Ideal.mem_comap, Ideal.mem_span_pair] at hn
    obtain ⟨a, b, hab⟩ := hn
    have hc0 := congr(AddMonoidAlgebra.coeff $hab 0)
    have hmul2 : (a * (2 : ℤ[X])).coeff 0 = 2 * a.coeff 0 := by
      rw [mul_comm, ← C_ofNat, coeff_C_mul]
    have hmulX : (b * (X : ℤ[X])).coeff 0 = 0 := by rw [mul_comm, coeff_X_mul_zero]
    rw [coeff_add, hmul2, hmulX, add_zero, coeff_C_zero] at hc0
    exact Ideal.mem_span_singleton.mpr ⟨a.coeff 0, hc0.symm⟩
  · obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hn
    rw [Ideal.mem_comap, map_mul, map_ofNat]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

/-- In $\mathbb{Z}[X]$, the extended prime $2\mathbb{Z}[X]$ is not an upper to $(2)$. -/
theorem not_map_C_span_two_isUpperTo_int :
    ¬ ((Ideal.span {(2 : ℤ)}).map (C : ℤ →+* ℤ[X])).IsUpperTo (Ideal.span {(2 : ℤ)}) :=
  not_map_C_isUpperTo_self (Ideal.span {(2 : ℤ)})

/-- Non-vacuity witness: there exists a prime ideal of $\mathbb{Z}[X]$ that is an upper to
$(2) \subseteq \mathbb{Z}$. -/
theorem exists_isUpperTo_int :
    ∃ P : Ideal ℤ[X], P.IsUpperTo (Ideal.span {(2 : ℤ)}) :=
  ⟨Ideal.span {(2 : ℤ[X]), X}, span_two_X_isUpperTo_span_two_int⟩

/-- Non-tautology witness: there exists a prime ideal of $\mathbb{Z}[X]$ lying over
$(2) \subseteq \mathbb{Z}$ that is not an upper to $(2)$. -/
theorem exists_isPrime_liesOver_not_isUpperTo_int :
    ∃ P : Ideal ℤ[X], P.IsPrime ∧ P.comap (C : ℤ →+* ℤ[X]) = Ideal.span {(2 : ℤ)} ∧
      ¬ P.IsUpperTo (Ideal.span {(2 : ℤ)}) :=
  ⟨(Ideal.span {(2 : ℤ)}).map (C : ℤ →+* ℤ[X]),
    (isPrime_map_C_iff_isPrime _).mpr span_two_X_isUpperTo_span_two_int.isPrime_base,
    comap_C_map_C _,
    not_map_C_span_two_isUpperTo_int⟩
end IntWitnesses
end Ideal

end
